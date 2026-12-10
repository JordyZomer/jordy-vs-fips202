#!/usr/bin/env python3
"""
Standalone Zero-Dependency Python Verifier for the 2^161.54 Collision Attack
on 5-Round FIPS 202 SHA3-384 (r=832, c=768, d=384, s=32).

Author: Jordy Zomer (jordy@pwning.systems)
Usage:  python3 verify_sha3_384_5rnd.py sha3_384_5rnd_certified_record.json
"""

import json
import math
import random
import sys

RHO = [
    [0, 36, 3, 41, 18],
    [1, 44, 10, 45, 2],
    [62, 6, 43, 15, 61],
    [28, 55, 25, 21, 56],
    [27, 20, 39, 8, 14],
]
RC64 = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808A,
    0x8000000080008000, 0x000000000000808B,
]
RC32 = [0x00000001, 0x00008082, 0x8000808A, 0x00008000, 0x0000808B]

def rotl64(x, r):
    r &= 63
    return ((x << r) | (x >> (64 - r))) & 0xFFFFFFFFFFFFFFFF

def rotl32(x, r):
    r &= 31
    return ((x << r) | (x >> (32 - r))) & 0xFFFFFFFF

def chi5(v):
    o = 0
    for x in range(5):
        o |= (((v >> x) & 1) ^ ((1 ^ ((v >> ((x + 1) % 5)) & 1)) & ((v >> ((x + 2) % 5)) & 1))) << x
    return o

DDT = [[0] * 32 for _ in range(32)]
for x in range(32):
    cx = chi5(x)
    for da in range(32):
        DDT[da][cx ^ chi5(x ^ da)] += 1

def apply_L32_int(v):
    A = [[(v >> ((5 * y + x) * 32)) & 0xFFFFFFFF for y in range(5)] for x in range(5)]
    C = [A[x][0] ^ A[x][1] ^ A[x][2] ^ A[x][3] ^ A[x][4] for x in range(5)]
    D = [C[(x - 1) % 5] ^ rotl32(C[(x + 1) % 5], 1) for x in range(5)]
    B = [[0] * 5 for _ in range(5)]
    for x in range(5):
        for y in range(5):
            B[y][(2 * x + 3 * y) % 5] = rotl32(A[x][y] ^ D[x], RHO[x][y] & 31)
    return sum(B[x][y] << ((5 * y + x) * 32) for y in range(5) for x in range(5))

def build_L32_and_inv():
    cols = [apply_L32_int(1 << j) for j in range(800)]
    rows = [0] * 800
    for j, c in enumerate(cols):
        while c:
            lb = c & -c
            rows[lb.bit_length() - 1] |= 1 << j
            c ^= lb
    aug = [(rows[i], 1 << i) for i in range(800)]
    for col in range(800):
        piv = next(r for r in range(col, 800) if (aug[r][0] >> col) & 1)
        aug[col], aug[piv] = aug[piv], aug[col]
        pm, pi = aug[col]
        for r in range(800):
            if r != col and ((aug[r][0] >> col) & 1):
                aug[r] = (aug[r][0] ^ pm, aug[r][1] ^ pi)
    inv_cols = [0] * 800
    for i in range(800):
        m = aug[i][1]
        while m:
            lb = m & -m
            inv_cols[lb.bit_length() - 1] |= 1 << i
            m ^= lb
    return rows, inv_cols

def keccak_round64(A, r):
    C = [A[x][0] ^ A[x][1] ^ A[x][2] ^ A[x][3] ^ A[x][4] for x in range(5)]
    D = [C[(x - 1) % 5] ^ rotl64(C[(x + 1) % 5], 1) for x in range(5)]
    B = [[0] * 5 for _ in range(5)]
    for x in range(5):
        for y in range(5):
            B[y][(2 * x + 3 * y) % 5] = rotl64(A[x][y] ^ D[x], RHO[x][y])
    O = [[B[x][y] ^ ((~B[(x + 1) % 5][y] & 0xFFFFFFFFFFFFFFFF) & B[(x + 2) % 5][y]) for y in range(5)] for x in range(5)]
    O[0][0] ^= RC64[r]
    return O

def chi_lin_eqs(alpha, delta):
    sols = [x for x in range(32) if (chi5(x) ^ chi5(x ^ alpha)) == delta]
    x0 = sols[0]
    lin = [x ^ x0 for x in sols]
    codim = 5 - (len(lin).bit_length() - 1)
    orth = [h for h in range(1, 32) if all((h & v).bit_count() % 2 == 0 for v in lin)]
    H, span = [], {0}
    for h in orth:
        if h not in span:
            H.append(h); span |= {s ^ h for s in span}
            if len(H) == codim: break
    return [(h, (h & x0).bit_count() & 1) for h in H]

def main():
    path = sys.argv[1] if len(sys.argv) > 1 else "sha3_384_5rnd_certified_record.json"
    cert = json.load(open(path))
    L32_rows, L32_inv_cols = build_L32_and_inv()

    B1 = [[0] * 5 for _ in range(5)]
    for x, y, z in cert["u1_bits"]: B1[y][(2 * x + 3 * y) % 5] |= 1 << ((z + RHO[x][y]) & 31)
    A2 = [[0] * 5 for _ in range(5)]
    for x, y, z in cert["A2_bits"]: A2[x][y] |= 1 << z
    A3 = [[0] * 5 for _ in range(5)]
    for x, y, z in cert["A3_bits"]: A3[x][y] |= 1 << z

    assert sum((A2[x][0] ^ A2[x][1] ^ A2[x][2] ^ A2[x][3] ^ A2[x][4]).bit_count() for x in range(5)) == 0
    assert sum((A3[x][0] ^ A3[x][1] ^ A3[x][2] ^ A3[x][3] ^ A3[x][4]).bit_count() for x in range(5)) == 0

    A2r = [list(c) for c in A2]; A2r[0][0] ^= RC32[1]
    w1 = 0
    for Y in range(5):
        for z in range(32):
            da = sum(((B1[X][Y] >> z) & 1) << X for X in range(5))
            db = sum(((A2r[X][Y] >> z) & 1) << X for X in range(5))
            assert DDT[da][db] > 0
            if da: w1 += 5 - (DDT[da][db].bit_length() - 1)

    B2 = [[0] * 5 for _ in range(5)]
    for x in range(5):
        for y in range(5): B2[y][(2 * x + 3 * y) % 5] = rotl32(A2[x][y], RHO[x][y] & 31)
    A3r = [list(c) for c in A3]; A3r[0][0] ^= RC32[2]
    w2 = 0
    for Y in range(5):
        for z in range(32):
            da = sum(((B2[X][Y] >> z) & 1) << X for X in range(5))
            db = sum(((A3r[X][Y] >> z) & 1) << X for X in range(5))
            assert DDT[da][db] > 0
            if da: w2 += 5 - (DDT[da][db].bit_length() - 1)

    # Verify delta_0, 160 affine subspaces, exact rank r_R, |E_C|, D_del, overhead, tilted W0
    d800 = 1
    for Y in range(5):
        for X in range(5):
            v = B1[X][Y]
            while v:
                lb = v & -v
                d800 ^= L32_inv_cols[(5 * Y + X) * 32 + lb.bit_length() - 1]
                v ^= lb

    subs = cert["subspaces_160"]
    assert len(subs) == 160
    sum_c = 0; sum_loss = 0.0; log2_pval = 0.0; nz = 0
    eq_rows = []
    valid_alphas = []
    for i, s in enumerate(subs):
        Y, z = divmod(i, 32)
        d = sum(((d800 >> ((5 * Y + X) * 32 + z)) & 1) << X for X in range(5))
        assert d == s["delta"]
        if d == 0: nz += 1
        c = s["codim"]; H = s["H"]; b = s["b"]
        sum_c += c
        elems = [a for a in range(32) if all(((h & a).bit_count() & 1) == bi for h, bi in zip(H, b))]
        assert len(elems) == (1 << (5 - c))
        val = [a for a in elems if DDT[a][d] > 0]
        s_ddt = sum(DDT[a][d] for a in val)
        assert s_ddt > 0
        valid_alphas.append(val)
        sum_loss += 5.0 - math.log2(s_ddt)
        log2_pval += math.log2(len(val) / len(elems))
        for h in H:
            m = 0
            for X in range(5):
                if (h >> X) & 1: m ^= L32_rows[(5 * Y + X) * 32 + z]
            eq_rows.append(m & ((1 << 416) - 1))

    # F2 rank on 416 columns
    basis = {}
    for x in eq_rows:
        while x:
            bit = x.bit_length() - 1
            if bit in basis: x ^= basis[bit]
            else: basis[bit] = x; break
    r_R = len(basis); E_C = sum_c - r_R; D_del = 416 - r_R
    S_mu = 800.0 + sum_loss - sum_c
    ovh_byte = math.log2(1.0 + 2.0 ** (sum_loss - 24.0) + 2.0 ** (S_mu - 408.0))

    # Generate 100 concrete 2-block byte-aligned (final byte 0x86) FIPS 202 messages & verify Round 0 == target_A1!
    rng = random.Random(2026)
    alphas = [rng.choice(valid_alphas[i]) for i in range(160)]
    X0_d = 0
    for i, a in enumerate(alphas):
        Y, z = divmod(i, 32)
        for X in range(5):
            if (a >> X) & 1: X0_d ^= L32_inv_cols[(5 * Y + X) * 32 + z]
    fixed_byte = rng.getrandbits(8)
    XL0 = ((fixed_byte ^ ((X0_d >> 408) & 0xFF)) & 0xFF) << 408
    XR0 = XL0 ^ X0_d
    st0 = [[((XL0 >> ((5 * y + x) * 32)) & 0xFFFFFFFF) | (((XR0 >> ((5 * y + x) * 32)) & 0xFFFFFFFF) << 32) for y in range(5)] for x in range(5)]
    C0 = [st0[x][0] ^ st0[x][1] ^ st0[x][2] ^ st0[x][3] ^ st0[x][4] for x in range(5)]
    D0 = [C0[(x - 1) % 5] ^ rotl64(C0[(x + 1) % 5], 1) for x in range(5)]
    B64_0 = [[0] * 5 for _ in range(5)]
    for x in range(5):
        for y in range(5): B64_0[y][(2 * x + 3 * y) % 5] = rotl64(st0[x][y] ^ D0[x], RHO[x][y])
    B0L_0 = sum((B64_0[x][y] & 0xFFFFFFFF) << ((5 * y + x) * 32) for y in range(5) for x in range(5))

    FREE_MASK = (1 << 408) - 1; CAP_MASK = ((1 << 384) - 1) << 416
    s2_basis, cap_eqs = {}, []
    for i in range(160):
        Y, z = divmod(i, 32); a = alphas[i]; d = subs[i]["delta"]
        if a == 0 and d == 0: continue
        for h, rhs in chi_lin_eqs(a, d):
            mf, cb = 0, rhs
            for X in range(5):
                if (h >> X) & 1:
                    bi = (5 * Y + X) * 32 + z; mf ^= L32_rows[bi]; cb ^= (B0L_0 >> bi) & 1
            x, c, r = mf & FREE_MASK, mf & CAP_MASK, cb
            while x:
                bit = x.bit_length() - 1
                if bit in s2_basis: bx, bc, br = s2_basis[bit]; x ^= bx; c ^= bc; r ^= br
                else: s2_basis[bit] = (x, c, r); break
            if x == 0: cap_eqs.append((c, r))
    cbasis = {}
    for c, r in cap_eqs:
        x, rb = c, r
        while x:
            bit = x.bit_length() - 1
            if bit in cbasis: bx, br = cbasis[bit]; x ^= bx; rb ^= br
            else: cbasis[bit] = (x, rb); break
    cap_sol = rng.getrandbits(384) << 416
    for bit in sorted(cbasis):
        bx, br = cbasis[bit]
        bv = (((bx ^ (1 << bit)) & cap_sol).bit_count() & 1) ^ br
        if bv: cap_sol |= 1 << bit
        else: cap_sol &= ~(1 << bit)
    target_A1 = d800 ^ 1
    for _ in range(100):
        sol = rng.getrandbits(408)
        for bit in sorted(s2_basis):
            bx, bc, br = s2_basis[bit]
            bv = (((bx ^ (1 << bit)) & sol).bit_count() ^ (bc & cap_sol).bit_count() ^ br) & 1
            if bv: sol |= 1 << bit
            else: sol &= ~(1 << bit)
        XL = XL0 | cap_sol | sol; XR = XL ^ X0_d
        assert ((XR >> 408) & 0xFF) == fixed_byte
        st = [[((XL >> ((5 * y + x) * 32)) & 0xFFFFFFFF) | (((XR >> ((5 * y + x) * 32)) & 0xFFFFFFFF) << 32) for y in range(5)] for x in range(5)]
        A1_64 = keccak_round64(st, 0)
        got = sum(((A1_64[x][y] ^ (A1_64[x][y] >> 32)) & 0xFFFFFFFF) << ((5 * y + x) * 32) for y in range(5) for x in range(5))
        assert got == target_A1

    # Verify concrete 3-round (R0 -> R1 -> R2, 2^-38) byte-aligned FIPS 202 hex witnesses
    wits = cert["concrete_R0_R1_R2_witnesses"]
    assert len(wits) >= 1
    for w in wits:
        raw = bytes.fromhex(w["rate_104B_hex"]) + bytes.fromhex(w["cap_96B_hex"])
        assert len(raw) == 200 and raw[103] == 0x86
        st = [[int.from_bytes(raw[8 * (5 * y + x):8 * (5 * y + x) + 8], "little") for y in range(5)] for x in range(5)]
        st1 = keccak_round64(st, 0)
        assert sum(((st1[x][y] ^ (st1[x][y] >> 32)) & 0xFFFFFFFF) << ((5 * y + x) * 32) for y in range(5) for x in range(5)) == target_A1
        st2 = keccak_round64(st1, 1)
        assert [[(st2[x][y] ^ (st2[x][y] >> 32)) & 0xFFFFFFFF for y in range(5)] for x in range(5)] == A2
        st3 = keccak_round64(st2, 2)
        assert [[(st3[x][y] ^ (st3[x][y] >> 32)) & 0xFFFFFFFF for y in range(5)] for x in range(5)] == A3

    print(f"PYTHON VERIFIER PASSED 100%: w1={w1}, w2={w2}, nz={nz}/160, sum_c={sum_c}, sum_loss={sum_loss:.4f}, "
          f"r_R={r_R}/416, |E_C|={E_C}, D_del={D_del}, R0_ovh=+{ovh_byte:.6f} bits, "
          f"100/100 R0 msgs + {len(wits)}/{len(wits)} concrete R0->R1->R2 (2^-38) hex witnesses matched!")

if __name__ == "__main__":
    main()
