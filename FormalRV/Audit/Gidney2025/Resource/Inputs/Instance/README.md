# The RSA-2048 instance of the repaired program

2026-10-10. `rsa2048.inputs` is the RSA-2048 instance of `Gidney2025.prog` after the repair of soundness
finding S2 ([audit](../../../../../../docs/maintenance/SOUNDNESS_AUDIT_2026-10-10.md#s2-assumption2gap-appears-false-where-it-is-used)).
It is the single source of the point's values: the resource VM reads it as `--inputs`, and Lean's paper
point states the same values (`Semantic/Validation/PaperPointTables.params`, with `dim = recTop + 2*2^64 + 1`,
which this file does not bind). `PaperPointRequires.paper_point_satisfies_parsed_requires` proves all 65
conjuncts of `main`'s parsed `requires` at them, the table conjuncts included.

The file uses the VM's `--inputs` format (`ftq_vm/SYMBOLIC_OCAML.md`): one `key=value` binding per line,
LF line endings. Its keys are those of [`../PaperMachine_q1M/execution.inputs`](../PaperMachine_q1M/README.md)
in the same order, and nothing else: the VM requires its inputs to bind exactly the program's parameters, so `maskBits` is not here (it is a specialization, in `spec.args`). md5 `93f5c785d4855f9e91f16c7be37bebf7`.

## What it states

The repaired `main` `requires` (program text of this change) needs, at the point:

- `trunc = Mtrunc(modN, shT)` with `shT = len N − f = 2015` (the paper's t), so the accumulator is the paper's
  register modulo N≫t;
- `modN^W1 ≤ resProd(P)` (L ≥ N^214, owner decision) and `2^f * bmodAbs(resProd(P), modN) < modN`
  (Δ_N(L) < 2^-33, the paper's condition on the residue system);
- `powMod(baseG, ehLogD, modN) * baseH % modN = 1`, so `baseH = g^-d` (owner decision);
- `2^maskBits ≤ trunc ≤ 2^f`, with `maskBits = 28` (owner decision).

| Item | Previous instance | This instance |
|---|---:|---:|
| `P` (21-bit primes) | 21,640 | 21,696 (1,048,583 … 1,394,131) |
| `Pmod`, `Pm1` | 21,640 entries | 21,696 entries |
| `trunc` | 8,589,934,592 (2^33) | 4,753,864,465 (N≫2015, 33 bits) |
| `shT` | 2032 | 2015 |
| `baseH` | g^(+d) mod N | g^(−d) mod N |
| `maskBits` | 26 (`spec.args` only) | 28 (`spec.args` only) |
| `cb` | 1,052,770,178 | 1,055,494,466 |
| `recBase` | 1,052,812,771 | 1,055,537,059 |
| `recTop` | 1,053,613,451 | 1,056,339,811 |
| `Tanf` | `bound[709113216,0,17179869183]` | `bound[710948224,0,17179869183]` |
| `Tbar` | `bound[2904471633920,0,255]` | `bound[2911987826688,0,255]` |

Unchanged: `modN`, `baseG`, `ehLogD`, `primeStride`, `offL1/3a/3b/3c/4`, `tSynth`, `synthAnc`, `synthBits`. The
specialization is `../PaperMachine_q1M/spec.args` with `maskBits=28`; no other base or width changes. log_N L =
214.0062, and dropping the largest prime breaks L ≥ N^214. Δ_N(L) = 1.748e-11 = 2^-35.74 (L mod N lies just
below N).

The Lucas certificates of this prime set are `FormalRV/Shor/Witness/RSA2048Residue/Chunk00..10.lean` (generated as
`lean/RSA2048Residue/Chunk00..10.lean` in the stage-1 folder named below). `RSA2048Residue/Primes.lean` proves
`N^214 ≤ L` and `2^33·|L bmod N| < N` from them, and `Multipliers.lean` the instance relation and the windowed
prime condition. The window logs `DLW` (about 2.97e8 discrete logs) are not materialised: the VM bounds `Tanf` and
`Tbar` by `bound[...]`, and Lean chooses them by `Classical.choose` (`RSA2048Residue/Logs.lean`, `dwT`).

## How it was computed

Stage 1 of the repair, in `D:/formalrv_work/soundness-20261010/s2instance/` (scripts, logs and intermediate
data; not in the repository, see its `README.md`):

1. Candidates: the primes in (2^20, 2^21) whose p − 1 has every prime factor below 823², the bound of the
   `TrialLucas.lucas2` certificates.
2. Windowed prime condition: no prime divides `winProd(w1, mx, j, a)` for any j < 214, a < 64 (C + GMP).
3. Start set: the previous 21,640 primes, less the 233 that fail the windowed condition with h = g^-d, plus
   the 289 next valid primes, the fewest for L ≥ N^214.
4. Δ search: random disjoint swaps of two extension primes for two larger valid primes until
   2^33 · bmodAbs(L, N) < N (first hit after 1.40e10 trials, 3,497 s on 8 threads).
5. Assembly: Lucas certificates in the existing chunk format, this file and the specialization.

## Verification

`verify_instance.py` (same folder as above; shares no code with steps 1–5) recomputes every prime's
`lucas2 22` certificate, Miller–Rabin and least primitive root, the windowed and per-bit prime conditions,
L ≥ N^214, Δ_N(L) < 2^-33 and g^d·h ≡ 1 (mod N), and evaluates every conjunct of `main`'s `requires` that does
not read the tables, each checked to occur verbatim in the program text.

- Run on the repaired program text (2026-10-10, 103 s), it reports one failure: the removed no-wrap conjunct
  `2^maskBits + P*W4*(Mtrunc(modN, shT) - 1) ≤ trunc` is no longer in the text, as intended (the instance
  violates it: 5.16e14 against trunc 4.75e9). Every other check passes. The new conjuncts listed above hold,
  and a separate text check finds each of them verbatim in the joined program, with the removed per-bit and
  no-wrap texts absent.
- Sampled, not exhaustive: the loop3 law `pyLoop3(…) = powMod(gpAt(i), x0, pAt(i))`, 303,744 pairs (i, x0)
  with 0 failures.
- Not checked: the conjuncts that read `DLW`, `Tanf` or `Tbar` (the window-dlog laws, of which only
  solvability is checked, the `dlogAfter` bound and tail, and the lookup-table clauses).

Reproduce from Git Bash in the stage-1 folder, with `T` the repository root:

    python verify_instance.py $T 8

The compiled stages and the listing at this point are not regenerated yet, so no VM verdict exists for it.
