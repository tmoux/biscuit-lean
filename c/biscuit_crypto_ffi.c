#include <lean/lean.h>
#include <sodium.h>
#include <openssl/bn.h>
#include <openssl/core_names.h>
#include <openssl/crypto.h>
#include <openssl/ec.h>
#include <openssl/err.h>
#include <openssl/evp.h>
#include <openssl/obj_mac.h>
#include <openssl/opensslv.h>
#include <openssl/param_build.h>
#include <pthread.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* ---------------- Lean value helpers ---------------- */

static inline lean_obj_res mk_byte_array(const uint8_t *src, size_t len) {
    lean_obj_res arr = lean_alloc_sarray(1, len, len);
    if (len > 0) {
        memcpy(lean_sarray_cptr(arr), src, len);
    }
    return arr;
}

static inline lean_obj_res mk_pair(lean_obj_arg a, lean_obj_arg b) {
    lean_obj_res p = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p, 0, a);
    lean_ctor_set(p, 1, b);
    return p;
}

static inline lean_obj_res mk_except_ok(lean_obj_arg val) {
    lean_obj_res r = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(r, 0, val);
    return r;
}

static inline lean_obj_res mk_except_err(const char *msg) {
    lean_obj_res r = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(r, 0, lean_mk_string(msg));
    return r;
}

static inline lean_obj_res mk_io_err(const char *msg) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

/* ---------------- libsodium (Ed25519) ---------------- */

static pthread_once_t g_sodium_once = PTHREAD_ONCE_INIT;
static int g_sodium_init_rc = -1;

static void init_sodium_once(void) {
    g_sodium_init_rc = (sodium_init() < 0) ? -1 : 0;
}

static int ensure_sodium(void) {
    if (pthread_once(&g_sodium_once, init_sodium_once) != 0) {
        return -1;
    }
    return g_sodium_init_rc;
}

LEAN_EXPORT lean_obj_res biscuit_ed25519_keygen(void) {
    if (ensure_sodium() != 0) {
        return mk_io_err("sodium_init failed");
    }
    uint8_t seed[crypto_sign_ed25519_SEEDBYTES];
    uint8_t pk[crypto_sign_ed25519_PUBLICKEYBYTES];
    uint8_t sk64[crypto_sign_ed25519_SECRETKEYBYTES];

    randombytes_buf(seed, sizeof(seed));
    if (crypto_sign_ed25519_seed_keypair(pk, sk64, seed) != 0) {
        sodium_memzero(seed, sizeof(seed));
        sodium_memzero(sk64, sizeof(sk64));
        return mk_io_err("crypto_sign_ed25519_seed_keypair failed");
    }

    lean_obj_res pk_obj = mk_byte_array(pk, sizeof(pk));
    lean_obj_res sk_obj = mk_byte_array(seed, sizeof(seed));
    sodium_memzero(seed, sizeof(seed));
    sodium_memzero(sk64, sizeof(sk64));
    return lean_io_result_mk_ok(mk_pair(pk_obj, sk_obj));
}

LEAN_EXPORT lean_obj_res biscuit_ed25519_public_from_sk(b_lean_obj_arg seed_obj) {
    if (ensure_sodium() != 0) {
        return mk_except_err("sodium_init failed");
    }
    if (lean_sarray_size(seed_obj) != crypto_sign_ed25519_SEEDBYTES) {
        return mk_except_err("expected 32-byte Ed25519 seed");
    }
    uint8_t pk[crypto_sign_ed25519_PUBLICKEYBYTES];
    uint8_t sk64[crypto_sign_ed25519_SECRETKEYBYTES];

    int rc = crypto_sign_ed25519_seed_keypair(pk, sk64, lean_sarray_cptr(seed_obj));
    sodium_memzero(sk64, sizeof(sk64));
    if (rc != 0) {
        return mk_except_err("crypto_sign_ed25519_seed_keypair failed");
    }
    return mk_except_ok(mk_byte_array(pk, sizeof(pk)));
}

LEAN_EXPORT lean_obj_res biscuit_ed25519_sign(b_lean_obj_arg seed_obj, b_lean_obj_arg msg_obj) {
    if (ensure_sodium() != 0) {
        return mk_io_err("sodium_init failed");
    }
    if (lean_sarray_size(seed_obj) != crypto_sign_ed25519_SEEDBYTES) {
        return mk_io_err("expected 32-byte Ed25519 seed");
    }
    uint8_t pk[crypto_sign_ed25519_PUBLICKEYBYTES];
    uint8_t sk64[crypto_sign_ed25519_SECRETKEYBYTES];
    uint8_t sig[crypto_sign_ed25519_BYTES];
    unsigned long long sig_len = 0;

    if (crypto_sign_ed25519_seed_keypair(pk, sk64, lean_sarray_cptr(seed_obj)) != 0) {
        sodium_memzero(sk64, sizeof(sk64));
        return mk_io_err("crypto_sign_ed25519_seed_keypair failed");
    }
    int rc = crypto_sign_ed25519_detached(
        sig, &sig_len,
        lean_sarray_cptr(msg_obj),
        (unsigned long long)lean_sarray_size(msg_obj),
        sk64
    );
    sodium_memzero(sk64, sizeof(sk64));
    if (rc != 0 || sig_len != crypto_sign_ed25519_BYTES) {
        return mk_io_err("crypto_sign_ed25519_detached failed");
    }
    return lean_io_result_mk_ok(mk_byte_array(sig, sizeof(sig)));
}

LEAN_EXPORT lean_obj_res biscuit_ed25519_verify(
    b_lean_obj_arg pk_obj,
    b_lean_obj_arg msg_obj,
    b_lean_obj_arg sig_obj
) {
    if (ensure_sodium() != 0) {
        return mk_except_err("sodium_init failed");
    }
    if (lean_sarray_size(pk_obj) != crypto_sign_ed25519_PUBLICKEYBYTES) {
        return mk_except_err("expected 32-byte Ed25519 public key");
    }
    if (lean_sarray_size(sig_obj) != crypto_sign_ed25519_BYTES) {
        return mk_except_err("expected 64-byte Ed25519 signature");
    }
    int rc = crypto_sign_ed25519_verify_detached(
        lean_sarray_cptr(sig_obj),
        lean_sarray_cptr(msg_obj),
        (unsigned long long)lean_sarray_size(msg_obj),
        lean_sarray_cptr(pk_obj)
    );
    return mk_except_ok(lean_box(rc == 0 ? 1 : 0));
}

/* ---------------- OpenSSL 3 (ECDSA P-256 / P-384 + SHA-256) ---------------- */

typedef struct {
    int nid;
    const char *group_name;
    const char *md_name;
    size_t scalar_len;
    size_t pubkey_len;
} ec_curve_spec_t;

static int get_curve_spec(uint8_t curve_id, ec_curve_spec_t *out) {
    if (curve_id == 1) {
        out->nid = NID_X9_62_prime256v1;
        out->group_name = "prime256v1";
        out->md_name = "SHA256";
        out->scalar_len = 32;
        out->pubkey_len = 33;
        return 1;
    }
    if (curve_id == 2) {
        out->nid = NID_secp384r1;
        out->group_name = "secp384r1";
        out->md_name = "SHA384";
        out->scalar_len = 48;
        out->pubkey_len = 49;
        return 1;
    }
    return 0;
}

static int ec_derive_compressed_pk(
    const ec_curve_spec_t *spec,
    const uint8_t *sk_bytes,
    uint8_t *pk_out
) {
    int ok = 0;
    EC_GROUP *group = EC_GROUP_new_by_curve_name(spec->nid);
    BN_CTX *bn_ctx = BN_CTX_new();
    BIGNUM *d = BN_bin2bn(sk_bytes, (int)spec->scalar_len, NULL);
    EC_POINT *pt = group ? EC_POINT_new(group) : NULL;

    if (!group || !bn_ctx || !d || !pt) {
        goto cleanup;
    }
    const BIGNUM *order = EC_GROUP_get0_order(group);
    if (!order || BN_is_zero(d) || BN_cmp(d, order) >= 0) {
        goto cleanup;
    }
    if (EC_POINT_mul(group, pt, d, NULL, NULL, bn_ctx) != 1) {
        goto cleanup;
    }
    size_t written = EC_POINT_point2oct(
        group, pt, POINT_CONVERSION_COMPRESSED, pk_out, spec->pubkey_len, bn_ctx
    );
    if (written == spec->pubkey_len && (pk_out[0] == 0x02 || pk_out[0] == 0x03)) {
        ok = 1;
    }

cleanup:
    EC_POINT_free(pt);
    BN_clear_free(d);
    BN_CTX_free(bn_ctx);
    EC_GROUP_free(group);
    if (!ok) {
        ERR_clear_error();
    }
    return ok;
}

static EVP_PKEY *ec_pkey_from_sk(const ec_curve_spec_t *spec, const uint8_t *sk_bytes) {
    uint8_t pk_buf[49];
    if (!ec_derive_compressed_pk(spec, sk_bytes, pk_buf)) {
        return NULL;
    }
    EVP_PKEY *pkey = NULL;
    BIGNUM *d = BN_bin2bn(sk_bytes, (int)spec->scalar_len, NULL);
    OSSL_PARAM_BLD *bld = OSSL_PARAM_BLD_new();
    OSSL_PARAM *params = NULL;
    EVP_PKEY_CTX *ctx = NULL;

    if (!d || !bld) {
        goto cleanup;
    }
    if (!OSSL_PARAM_BLD_push_utf8_string(bld, OSSL_PKEY_PARAM_GROUP_NAME, spec->group_name, 0) ||
        !OSSL_PARAM_BLD_push_BN(bld, OSSL_PKEY_PARAM_PRIV_KEY, d) ||
        !OSSL_PARAM_BLD_push_octet_string(bld, OSSL_PKEY_PARAM_PUB_KEY, pk_buf, spec->pubkey_len)) {
        goto cleanup;
    }
    params = OSSL_PARAM_BLD_to_param(bld);
    ctx = EVP_PKEY_CTX_new_from_name(NULL, "EC", NULL);
    if (!params || !ctx ||
        EVP_PKEY_fromdata_init(ctx) <= 0 ||
        EVP_PKEY_fromdata(ctx, &pkey, EVP_PKEY_KEYPAIR, params) <= 0) {
        EVP_PKEY_free(pkey);
        pkey = NULL;
    }

cleanup:
    EVP_PKEY_CTX_free(ctx);
    if (params) {
        OSSL_PARAM *priv_param = OSSL_PARAM_locate(params, OSSL_PKEY_PARAM_PRIV_KEY);
        if (priv_param && priv_param->data && priv_param->data_size > 0) {
            OPENSSL_cleanse(priv_param->data, priv_param->data_size);
        }
        OSSL_PARAM_free(params);
    }
    OSSL_PARAM_BLD_free(bld);
    BN_clear_free(d);
    if (!pkey) {
        ERR_clear_error();
    }
    return pkey;
}

static EVP_PKEY *ec_pkey_from_pk(const ec_curve_spec_t *spec, const uint8_t *pk_bytes) {
    if (pk_bytes[0] != 0x02 && pk_bytes[0] != 0x03) {
        return NULL;
    }
    EVP_PKEY *pkey = NULL;
    OSSL_PARAM_BLD *bld = OSSL_PARAM_BLD_new();
    OSSL_PARAM *params = NULL;
    EVP_PKEY_CTX *ctx = NULL;
    EVP_PKEY_CTX *chk = NULL;

    if (!bld) {
        goto cleanup;
    }
    if (!OSSL_PARAM_BLD_push_utf8_string(bld, OSSL_PKEY_PARAM_GROUP_NAME, spec->group_name, 0) ||
        !OSSL_PARAM_BLD_push_octet_string(bld, OSSL_PKEY_PARAM_PUB_KEY, pk_bytes, spec->pubkey_len)) {
        goto cleanup;
    }
    params = OSSL_PARAM_BLD_to_param(bld);
    ctx = EVP_PKEY_CTX_new_from_name(NULL, "EC", NULL);
    if (!params || !ctx ||
        EVP_PKEY_fromdata_init(ctx) <= 0 ||
        EVP_PKEY_fromdata(ctx, &pkey, EVP_PKEY_PUBLIC_KEY, params) <= 0) {
        EVP_PKEY_free(pkey);
        pkey = NULL;
        goto cleanup;
    }
    chk = EVP_PKEY_CTX_new_from_pkey(NULL, pkey, NULL);
    if (!chk || EVP_PKEY_public_check(chk) != 1) {
        EVP_PKEY_free(pkey);
        pkey = NULL;
    }

cleanup:
    EVP_PKEY_CTX_free(chk);
    EVP_PKEY_CTX_free(ctx);
    OSSL_PARAM_free(params);
    OSSL_PARAM_BLD_free(bld);
    if (!pkey) {
        ERR_clear_error();
    }
    return pkey;
}

LEAN_EXPORT lean_obj_res biscuit_ecdsa_keygen(uint8_t curve_id) {
    ec_curve_spec_t spec;
    if (!get_curve_spec(curve_id, &spec)) {
        return mk_io_err("unsupported ECDSA curve id");
    }

    EVP_PKEY_CTX *ctx = EVP_PKEY_CTX_new_from_name(NULL, "EC", NULL);
    EVP_PKEY *pkey = NULL;
    BIGNUM *d = NULL;
    uint8_t sk_buf[48];
    uint8_t pk_buf[49];

    OSSL_PARAM params[2] = {
        OSSL_PARAM_construct_utf8_string(OSSL_PKEY_PARAM_GROUP_NAME, (char *)spec.group_name, 0),
        OSSL_PARAM_construct_end()
    };

    if (!ctx ||
        EVP_PKEY_keygen_init(ctx) <= 0 ||
        EVP_PKEY_CTX_set_params(ctx, params) <= 0 ||
        EVP_PKEY_generate(ctx, &pkey) <= 0 ||
        !EVP_PKEY_get_bn_param(pkey, OSSL_PKEY_PARAM_PRIV_KEY, &d) ||
        BN_bn2binpad(d, sk_buf, (int)spec.scalar_len) != (int)spec.scalar_len ||
        !ec_derive_compressed_pk(&spec, sk_buf, pk_buf)) {
        OPENSSL_cleanse(sk_buf, sizeof(sk_buf));
        BN_clear_free(d);
        EVP_PKEY_free(pkey);
        EVP_PKEY_CTX_free(ctx);
        ERR_clear_error();
        return mk_io_err("OpenSSL ECDSA keygen failed");
    }

    lean_obj_res pk_obj = mk_byte_array(pk_buf, spec.pubkey_len);
    lean_obj_res sk_obj = mk_byte_array(sk_buf, spec.scalar_len);
    OPENSSL_cleanse(sk_buf, sizeof(sk_buf));
    BN_clear_free(d);
    EVP_PKEY_free(pkey);
    EVP_PKEY_CTX_free(ctx);
    return lean_io_result_mk_ok(mk_pair(pk_obj, sk_obj));
}

LEAN_EXPORT lean_obj_res biscuit_ecdsa_public_from_sk(uint8_t curve_id, b_lean_obj_arg sk_obj) {
    ec_curve_spec_t spec;
    if (!get_curve_spec(curve_id, &spec)) {
        return mk_except_err("unsupported ECDSA curve id");
    }
    if (lean_sarray_size(sk_obj) != spec.scalar_len) {
        return mk_except_err("invalid ECDSA secret scalar length");
    }
    uint8_t pk_buf[49];
    if (!ec_derive_compressed_pk(&spec, lean_sarray_cptr(sk_obj), pk_buf)) {
        return mk_except_err("invalid ECDSA secret scalar");
    }
    return mk_except_ok(mk_byte_array(pk_buf, spec.pubkey_len));
}

LEAN_EXPORT lean_obj_res biscuit_ecdsa_sign(
    uint8_t curve_id,
    b_lean_obj_arg sk_obj,
    b_lean_obj_arg msg_obj
) {
    ec_curve_spec_t spec;
    if (!get_curve_spec(curve_id, &spec)) {
        return mk_io_err("unsupported ECDSA curve id");
    }
    if (lean_sarray_size(sk_obj) != spec.scalar_len) {
        return mk_io_err("invalid ECDSA secret scalar length");
    }
    EVP_PKEY *pkey = ec_pkey_from_sk(&spec, lean_sarray_cptr(sk_obj));
    if (!pkey) {
        return mk_io_err("invalid ECDSA secret key");
    }

    EVP_MD_CTX *mctx = EVP_MD_CTX_new();
    EVP_PKEY_CTX *pctx = NULL;
    uint8_t *sig_buf = NULL;
    size_t sig_len = 0;

    if (!mctx ||
        EVP_DigestSignInit_ex(mctx, &pctx, spec.md_name, NULL, NULL, pkey, NULL) != 1) {
        goto fail;
    }

    /* RFC 6979 deterministic ECDSA nonce (requires OpenSSL 3.2+). */
#if !defined(OSSL_SIGNATURE_PARAM_NONCE_TYPE) || OPENSSL_VERSION_NUMBER < 0x30200000L
#error "OpenSSL >= 3.2 with OSSL_SIGNATURE_PARAM_NONCE_TYPE is required for RFC 6979 deterministic ECDSA"
#endif
    unsigned int nonce_type = 1;
    OSSL_PARAM sig_params[2] = {
        OSSL_PARAM_construct_uint(OSSL_SIGNATURE_PARAM_NONCE_TYPE, &nonce_type),
        OSSL_PARAM_construct_end()
    };
    if (EVP_PKEY_CTX_set_params(pctx, sig_params) != 1) {
        goto fail;
    }

    const uint8_t *msg_ptr = lean_sarray_cptr(msg_obj);
    size_t msg_len = lean_sarray_size(msg_obj);
    if (EVP_DigestSign(mctx, NULL, &sig_len, msg_ptr, msg_len) != 1 || sig_len == 0) {
        goto fail;
    }
    sig_buf = (uint8_t *)malloc(sig_len);
    if (!sig_buf) {
        goto fail;
    }
    if (EVP_DigestSign(mctx, sig_buf, &sig_len, msg_ptr, msg_len) != 1) {
        goto fail;
    }

    lean_obj_res sig_obj = mk_byte_array(sig_buf, sig_len);
    free(sig_buf);
    EVP_MD_CTX_free(mctx);
    EVP_PKEY_free(pkey);
    return lean_io_result_mk_ok(sig_obj);

fail:
    free(sig_buf);
    EVP_MD_CTX_free(mctx);
    EVP_PKEY_free(pkey);
    ERR_clear_error();
    return mk_io_err("OpenSSL ECDSA sign failed");
}

LEAN_EXPORT lean_obj_res biscuit_ecdsa_verify(
    uint8_t curve_id,
    b_lean_obj_arg pk_obj,
    b_lean_obj_arg msg_obj,
    b_lean_obj_arg sig_obj
) {
    ec_curve_spec_t spec;
    if (!get_curve_spec(curve_id, &spec)) {
        return mk_except_err("unsupported ECDSA curve id");
    }
    if (lean_sarray_size(pk_obj) != spec.pubkey_len) {
        return mk_except_err("invalid ECDSA public key length");
    }
    EVP_PKEY *pkey = ec_pkey_from_pk(&spec, lean_sarray_cptr(pk_obj));
    if (!pkey) {
        return mk_except_err("invalid ECDSA public key");
    }

    EVP_MD_CTX *mctx = EVP_MD_CTX_new();
    if (!mctx ||
        EVP_DigestVerifyInit_ex(mctx, NULL, spec.md_name, NULL, NULL, pkey, NULL) != 1) {
        EVP_MD_CTX_free(mctx);
        EVP_PKEY_free(pkey);
        ERR_clear_error();
        return mk_except_err("OpenSSL ECDSA verify init failed");
    }

    /* OpenSSL accepts both low-s and high-s DER signatures as required by Biscuit. */
    int rc = EVP_DigestVerify(
        mctx,
        lean_sarray_cptr(sig_obj), lean_sarray_size(sig_obj),
        lean_sarray_cptr(msg_obj), lean_sarray_size(msg_obj)
    );
    EVP_MD_CTX_free(mctx);
    EVP_PKEY_free(pkey);
    if (rc == 1) {
        return mk_except_ok(lean_box(1));
    }
    if (rc == 0) {
        ERR_clear_error();
        return mk_except_ok(lean_box(0));
    }
    ERR_clear_error();
    return mk_except_err("OpenSSL ECDSA verify error");
}

LEAN_EXPORT lean_obj_res biscuit_sha256(b_lean_obj_arg data_obj) {
    lean_obj_res out = lean_alloc_sarray(1, 32, 32);
    unsigned int out_len = 0;
    int ok = EVP_Digest(
        lean_sarray_cptr(data_obj),
        lean_sarray_size(data_obj),
        lean_sarray_cptr(out),
        &out_len,
        EVP_sha256(),
        NULL
    );
    if (ok != 1 || out_len != 32) {
        lean_dec_ref(out);
        ERR_clear_error();
        lean_internal_panic("OpenSSL EVP_Digest(SHA-256) failed");
    }
    return out;
}
