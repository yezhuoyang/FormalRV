# GE2021 Canonical Objects — which circuit is which, and why the "duplicates" exist

This audit has several near-duplicate circuit objects. **Most are NOT accidental duplication** — they are
proof-necessary proxies (a coherent twin used to prove a measured circuit correct; a conservative resource
estimate; a staging object in a proof chain) each connected to the canonical object by a *proven* bridge.
This file names the canonical object per family so the tree is navigable. Merging these would force reproofs
and is deliberately NOT done. Genuinely-dead variants have been deleted (see git history / the gap map).

## 1. The windowed modular-multiply fold (`ehTwoBaseWindowedInPlaceReducedFoldAtMul` family)

- **CANONICAL (arithmetic):** `ehTwoBaseWindowedInPlaceReducedFoldAtMul` — `Modexp/MulFold/EHMulFoldTwoBase.lean:212`.
  The reversible two-base windowed reduced-pass fold; the correctness+count reference.
- **Proxies (KEEP — each has a proven role):**
  - `…_Gray` (`Oracle/GrayOracle/EHGrayOracle.lean`) / `…_GrayMeas` (`Oracle/GrayOracle/EHGrayMeasOracle.lean`)
    — Gray-code unary-lookup oracle; **conservative** Toffoli estimate (`4w·2^w ≥` Babbush `2·(2^w−1)`), lets the
    audit bound the constant honestly.
  - `…_GrayBennett` (`Oracle/GrayBennett/EHGrayBennettOracleChannel.lean:848`) — Bennett-**reversible** Gray twin;
    the measured density channel = conjugation by this twin (proven in `EHGrayBennettOracleChannel`).
  - `…MeasuredUnary*` (`Oracle/Measured/…`, `Oracle/MeasuredPC/EHMeasuredUnaryPC.lean`) — the MEASURED architecture
    (measure-feed-forward), split-PC variant is the one the fused capstone uses.

## 2. The from-|0…0⟩ success capstones (what actually "factors")

- **Measured-density success (CANONICAL success object):** `ehMul_from_zero_measured_density_success_BennettRev`
  in `Oracle/GrayBennett/EHGrayBennettMeasuredDensity.lean` — the LITERAL measured Bennett pipeline from |0…0⟩,
  good-outcome Born mass ≥ 1/8 − ε. Kernel-clean modulo `EHNoWrap`.
- **Fused ~4n object:** `phiTwin` (same file) built on `liftedTwoRegQFT` — the coherent fused object; `phiTwin_success`.
- **Packaged/canonical schedule:** `ge2021_from_zero_success_canonical` (`Oracle/OracleWeld/EHPackagedCapstone.lean`).
- The `P_meas → P_meas_PC → P_meas_PC_SC → P_fused` chain (Oracle/Measured*, MeasuredPC) is a **proof staging DAG**:
  only `P_fused` is load-bearing; the intermediates are the proven stepping stones (do NOT delete piecemeal).

## 3. The ~3n recycled circuit (INC-3, `Recycled/Interleaved/`)

- **The real circuit:** `interleavedPerWindowRecycledFF` (`RecycledEHInterleaved.lean:541`) — one reused window
  register, per-window measuring `scIQFTAt` read + cross-window feed-forward + per-bit recycle. Folds `perWindowBody`.
- **Coherent-cross-FF twin:** `interleavedPerWindowRecycledFFCoh` (`RecycledEHInterleavedDeferral.lean`) — differs
  ONLY by coherentizing the cross-window feed-forward (read stays the measuring `scIQFTAt`). This is a **legitimate
  proxy**: `interleavedFF_eq_coh_fromZero` PROVES the two are equal (full density, from |0…0⟩), kernel-clean.
- **Per-window twins** `perWindowBody` / `perWindowBodyCoh` (same file) — the induction step objects; bridged by
  `perWindowBody_eq_perWindowBodyCoh`.
- **Tier-4:** `interleavedRecycled_success_fromZero_of_marginal` (`RecycledEHInterleavedTier4.lean`) — the ~3n
  circuit's ≥ 1/8 − ε success from |0…0⟩, MODULO the one named identity `RecycledPhiTwinMarginal` (recycled-twin
  good marginal = `phiTwin` good marginal; numerically validated δ≈9e-16, formally open — the ~3n↔~4n phase-transfer).

## Named assumptions (preserved as hypotheses, never axioms)
`EHNoWrap` (paper Assumption 1), `RecycledPhiTwinMarginal` (the one open recycled↔fused identity),
`EHMultiSeparatingFractionBound` (Ekerå Lemma 2), `EkeraDLPSuccess` (amplification witness).

## Rule of thumb
Count/resource claims → the CANONICAL arithmetic fold. Success/factoring → the measured-density capstone
(`…_BennettRev`) or the packaged canonical. The coherent twins exist ONLY to carry a proven equivalence; they are
not separate results. When in doubt, follow the bridge lemma named above.
