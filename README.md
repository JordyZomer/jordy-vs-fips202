# 5-Round FIPS 202 SHA3-384 Collision Record (2<sup>145.28</sup>)

Improved collision attack on **5-round FIPS 202 SHA3-384** (`r = 832`, `c = 768`, `d = 384`, byte-aligned two-block padding `0x86`) cutting **18.83 bits (>400,000×)** off the SAC 2026 record.

> **Obligatory disclaimer:** Full FIPS 202 SHA3-384 uses **24 rounds**. Production SHA-3 is completely safe. Relax.

---

## Verify in 5 Seconds

Zero-dependency ANSI C verifier (no shared code with the search engine, compiles clean under `-Wall -Wextra -Werror`):

```bash
cc -O3 -Wall -Wextra -Werror verify_sha3_384_5rnd.c -lm -o verify_sha3_384_5rnd
./verify_sha3_384_5rnd sha3_384_5rnd_certified_record.json
```

There is also an independent zero-dependency Python verifier:

```bash
python3 verify_sha3_384_5rnd.py sha3_384_5rnd_certified_record.json
```

---

## Scoreboard (5-Round FIPS 202 SHA3-384 Collisions)

| Attack | Time (log<sub>2</sub>) | \|E<sub>C</sub>\| | Improvement vs. Prior |
| :--- | :---: | :---: | :--- |
| Generic birthday bound | 2<sup>192.00</sup> | — | — |
| Zhang, Hou, Liu (CRYPTO 2024) | 2<sup>170.73</sup> | — | — |
| Yan, Bao, Li (SAC 2026, SA-PIDS) | 2<sup>164.11</sup> | ≈ 85 | — |
| **This work — Single trail (A<sub>4</sub>\*, no hull)** | **2<sup>151.50</sup>** | **71** | **−12.61 bits vs. SAC 2026** |
| **This work — Exact bijective hull (unweighted Stage 2)** | **2<sup>146.22</sup>** | **71** | **−17.89 bits vs. SAC 2026** |
| **This work — Exact bijective hull (full PL-TIDA)** | **2<sup>145.28</sup>** | **71** | **−18.83 bits vs. SAC 2026; −25.45 bits vs. CRYPTO 2024** |

---

## What the Verifier Checks

1. **Exact L<sub>32</sub> / L<sub>32</sub><sup>−1</sup> & χ<sub>5</sub> bijectivity:** Cross-checks the 800×800 F<sub>2</sub> linear layer 500/500 against real 64-bit FIPS 202 `Keccak-f[1600]` and verifies zero `Y = 0` cross-overlap for χ<sub>5</sub>.
2. **Trail & CP-kernel:** Verifies `odd2 = odd3 = 0`, `w1 = 19`, `w2 = 19`, and all 8 active rows of B<sub>3</sub>.
3. **Round-0 PL-TIDA & SA-PIDS:** Recomputes all 160 affine subspaces (`sum_c = 417`, `r_R = 346/416`, `|E_C| = 71`, `D_del = 70`, `+0.000211` bits byte-aligned overhead).
4. **1,000-trial Stage-2 rank-defect audit:** 500 unweighted + 500 tilted trials (`0/1,000` contradictions, exact `C_1-val` and `M/val`).
5. **Exact bijective χ<sub>4</sub> hull:** Enumerates all 65,536 A<sub>4</sub> ∈ χ<sub>3</sub>(B<sub>3</sub>) states, groups them into 32,768 exact size-2 B<sub>4,0</sub> buckets, and computes `T_from_B3 = 2^107.2827` (and `2^113.5000` single-trail).
6. **Live 64-bit FIPS 202 empirical checks + actual collisions:**
   - R<sub>0</sub> + R<sub>1</sub> inside a single Stage-2 subspace (16M real 64-bit byte-aligned messages with `0x86` preserved)
   - R<sub>2</sub> (16M states) and R<sub>3</sub> (4M states)
   - **Direct 36-bit actual hash collisions** (B<sub>3</sub> → R<sub>3</sub> → R<sub>4</sub> → H, 400k states = 80B pairs) matching dynamically computed bijective hull theory (2<sup>−27.3675</sup> empirical vs. 2<sup>−27.3561</sup> exact theory).
7. **Concrete 200-byte R<sub>0</sub> → R<sub>1</sub> → R<sub>2</sub> (2<sup>−38</sup>) witnesses:** Found via a 61.3-second 2<sup>40</sup>-message Metal GPU sweep on an M5 Max (17.94B evals/sec, exact 2<sup>21</sup> R<sub>1</sub> survivors, 2 full R<sub>0</sub> → R<sub>1</sub> → R<sub>2</sub> hits). Both concrete 200-byte witnesses (104B rate ending in `0x86` + 96B Stage-1 capacity) are embedded in the JSON certificate and verified across all 25/25 lanes of Δ<sub>32</sub>(A<sub>1</sub>), Δ<sub>32</sub>(A<sub>2</sub>), Δ<sub>32</sub>(A<sub>3</sub>).

---

## How It Works (TL;DR)

* **Goldilocks θ<sub>32</sub><sup>−1</sup> SAT coupling:** Jointly optimizes B<sub>1</sub> → A<sub>2</sub> → A<sub>3</sub> and the Round-0 zero-row count (`n_zero = 70/160`) in Briar so Stage 2 fits cleanly inside the 408 byte-aligned free bits while keeping Stage 1 well below the birthday bound.
* **Exact 2,451-subspace DP + C SA-PIDS:** Global dynamic programming over all 2,451 affine subspaces of F<sub>2</sub><sup>5</sup> plus 416-bit Gaussian elimination over tied-loss subspaces drops `|E_C|` from ≈ 85 (SAC 2026) to `71` and collapses Round-0 amortized overhead to `+0.000211` bits.
* **Exact bijective χ<sub>4</sub> hull:** Because χ<sub>5</sub> is a bijection on the 320 digest bits of row `Y = 0`, collision entropy beyond 2<sup>−192</sup> comes strictly from the 64 bits of `(X = 0, Y = 1)`, grouping all 65,536 A<sub>4</sub> states into 32,768 exact size-2 B<sub>4,0</sub> buckets.

---

## Files & Integrity

* `verify_sha3_384_5rnd.c` — Standalone ANSI C verifier
* `verify_sha3_384_5rnd.py` — Standalone Python verifier
* `sha3_384_5rnd_certified_record.json` — Complete 5-round trail, all 160 affine subspaces, and both concrete 200B R<sub>0</sub> → R<sub>1</sub> → R<sub>2</sub> witnesses
  - SHA-256: `5bdda08d75761e2b1ee63cf3dadde4dc9e9e51585b814375f7a1a3b245348970`

---

## Author

Jordy Zomer (@pwningsystems)
