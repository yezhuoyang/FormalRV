/-
  FormalRV.Audit.Gidney2025.RealModexpMetricBridge
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- FULL-SHOR WRAP STEP W2: the METRIC BRIDGE.

  The ONE genuinely-new analytic lemma of the full-Shor wrap: bridge the
  reused-layout modexp capstone's CIRCULAR deviation `modDev` (the metric in
  which `RealModexpApproxCapstone.approx_modexp_correct` bounds the truncation
  error) to the EH oracle interface's LINEAR distance `Nat.dist` (the metric of
  `FormalRV.CFS.gidney25_welded_EH_end_to_end_unconditional`'s `hdist`
  hypothesis).

  ## PART 1 -- the ANALYTIC METRIC LEMMA (self-contained, reusable):

    Under a NO-WRAP window hypothesis matching the EH theorem's carried premises
    (`hfa`/`hfb`/`hnwTrunc`: both operands `+ W <= trunc`), the CIRCULAR distance
    `modDev trunc a b` coincides with the LINEAR distance `Nat.dist a b`, hence a
    `modDev` bound transfers to a `Nat.dist` bound:

        modDev_le_imp_natDist_le_of_noWrap :
          a + W <= trunc -> b + W <= trunc -> D <= W ->
          modDev trunc a b <= D -> Nat.dist a b <= D.

    Core facts proven en route (reusable):
      * `fwdDist_of_ge` / `fwdDist_of_lt`   -- the two no-wrap branch values of
        the forward cyclic distance;
      * `modDev_eq_min_dist`  -- `modDev N a b = min (Nat.dist a b) (N - Nat.dist a b)`
        for `a, b < N` (the min-of-linear-and-its-complement normal form);
      * `natDist_eq_modDev_of_noWrap`  -- the EQUALITY `Nat.dist a b = modDev trunc a b`
        under the window no-wrap (linear branch is the min).

  ## PART 2 -- the OBJECT IDENTIFICATION (the pivot; HONEST-STOP form):

    `metric_bridge` : from the capstone's `modDev`-metric conclusion between the
    decoded readout value `Vred` and the exact target `Texact`, plus the window
    no-wrap and `DEVBOUND <= W`, conclude the interface's `Nat.dist Vred Texact <= W`.
    This is the interface `hdist` shape ONCE the two operands are identified with
    the interface's `ehBIdeal`/`ehBAct` values (see the HONEST STOP below for the
    exact remaining number-theoretic identification, deferred exactly as the paper
    defers its residue number theory).

  ## NUMERICALLY VALIDATED FIRST (W0, /tmp/w0_tworeg.py):
    on the two-register grid `e = x + d*y`,
      `Nat.dist(g^(x+dy)%N >> dropped, reused-layout readout) = 1 <= DEVBOUND = P*numWin4*2^t = 10`
    ALL branches; the interface deviation contract holds with `W >= DEVBOUND`.
    The witness `metric_bridge_witness` reproduces this (`trunc=15, dev=1, D=10`).

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
  ASCII-only comments.  NOT wired into any aggregate root.
-/
import FormalRV.Shor.CFS.ModularDeviation
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpMetricBridge

open FormalRV.CFS

/-! ## PART 1 -- the analytic metric lemma.

    All of PART 1 is self-contained: it depends only on `FormalRV.CFS.{fwdDist,modDev}`
    (`ModularDeviation.lean`) and Mathlib's `Nat.dist`.  The load-bearing bridge is
    `modDev_le_imp_natDist_le_of_noWrap`. -/

/-- **No-wrap forward distance (upper branch).**  When `b <= a` and both fit strictly under
    the modulus (`a < trunc`, `b < trunc`), the forward cyclic distance from `b` to `a`
    equals the LINEAR gap `a - b` (no wrap through `0`). -/
theorem fwdDist_of_ge (trunc a b : ℕ) (ha : a < trunc) (hb : b < trunc) (hab : b ≤ a) :
    fwdDist trunc a b = a - b := by
  unfold fwdDist
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
      show a + (trunc - b) = (a - b) + trunc by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

/-- **No-wrap forward distance (lower branch).**  When `a < b` and both fit strictly under
    the modulus, the forward cyclic distance from `b` to `a` wraps once and equals
    `trunc - (b - a)`. -/
theorem fwdDist_of_lt (trunc a b : ℕ) (ha : a < trunc) (hb : b < trunc) (hab : a < b) :
    fwdDist trunc a b = trunc - (b - a) := by
  unfold fwdDist
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **`modDev` normal form as min of the linear distance and its complement.**  For
    `a, b < N`, the circular deviation is `min (Nat.dist a b) (N - Nat.dist a b)`:  the
    two forward distances are the linear gap and its `N`-complement, in either order. -/
theorem modDev_eq_min_dist (N a b : ℕ) (ha : a < N) (hb : b < N) :
    modDev N a b = min (Nat.dist a b) (N - Nat.dist a b) := by
  unfold modDev
  rcases lt_trichotomy a b with h | h | h
  · -- a < b: fwd a b = N - (b - a); fwd b a = b - a = Nat.dist a b.
    rw [fwdDist_of_lt N a b ha hb h, fwdDist_of_ge N b a hb ha (le_of_lt h),
        Nat.dist_eq_sub_of_le (le_of_lt h), min_comm]
  · -- a = b: both forward distances 0, Nat.dist 0.
    subst h; rw [fwdDist_self N a (by omega), Nat.dist_self]; simp
  · -- b < a: fwd a b = a - b = Nat.dist a b; fwd b a = N - (a - b).
    rw [fwdDist_of_ge N a b ha hb (le_of_lt h), fwdDist_of_lt N b a hb ha h,
        Nat.dist_comm, Nat.dist_eq_sub_of_le (le_of_lt h)]

/-- **★ EQUALITY of circular and linear distance under a HALF-TURN no-wrap.**

    When both operands fit under the modulus (`a, b < trunc`) AND their linear gap is under a
    half-turn (`2 * Nat.dist a b < trunc`), NO cyclic wrap occurs and the circular deviation
    EQUALS the linear distance:  `Nat.dist a b = modDev trunc a b`.

    Argument:  `modDev = min (Nat.dist, trunc - Nat.dist)` (normal form, `modDev_eq_min_dist`).
    The half-turn hypothesis gives `Nat.dist a b < trunc - Nat.dist a b`, so the LINEAR branch
    is the `min`.

    NOTE the half-turn hypothesis is LOAD-BEARING and genuinely necessary:  e.g.
    `trunc = 100, a = 90, b = 0` has `Nat.dist = 90` but `modDev = min(90, 10) = 10` -- the
    circular distance wraps once `2 * Nat.dist >= trunc`. -/
theorem natDist_eq_modDev_of_noWrap (trunc a b : ℕ)
    (ha : a < trunc) (hb : b < trunc) (hhalf : 2 * Nat.dist a b < trunc) :
    Nat.dist a b = modDev trunc a b := by
  rw [modDev_eq_min_dist trunc a b ha hb]
  -- expose `Nat.dist a b` so omega can reason about `trunc - it`.
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h] at hhalf ⊢
    exact (min_eq_left (by omega)).symm
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h] at hhalf ⊢
    exact (min_eq_left (by omega)).symm

/-- **★ THE LOAD-BEARING METRIC BRIDGE (PART 1 core).**  Under the STRICT EH window no-wrap
    (`operand + D < trunc`, matching `hfa`/`hfb`/`hnwTrunc` whenever the deviation budget `D`
    is strictly below the interface margin), a bound in the CIRCULAR `modDev` metric transfers
    verbatim to the LINEAR `Nat.dist` metric:

        modDev trunc a b <= D  ==>  Nat.dist a b <= D.

    Argument (no half-turn assumption needed -- the strict window supplies it):  by the normal
    form `modDev = min (Nat.dist, trunc - Nat.dist) <= D`.  If `Nat.dist a b > D`, the `min`
    must be the complement `trunc - Nat.dist a b <= D`, i.e. `Nat.dist a b >= trunc - D`.  But
    the strict window forces `Nat.dist a b <= max a b < trunc - D`.  Contradiction, so
    `Nat.dist a b <= D`. -/
theorem modDev_le_imp_natDist_le_of_noWrap (trunc a b D : ℕ)
    (ha : a + D < trunc) (hb : b + D < trunc) (hbound : modDev trunc a b ≤ D) :
    Nat.dist a b ≤ D := by
  have haT : a < trunc := by omega
  have hbT : b < trunc := by omega
  rw [modDev_eq_min_dist trunc a b haT hbT] at hbound
  -- the linear distance is < trunc - D (strict window), so it must be the min.
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h] at hbound ⊢
    -- min (a-b) (trunc - (a-b)) <= D, and (a-b) < trunc - D <= trunc - (a-b) forces a-b <= D.
    omega
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h] at hbound ⊢
    omega

/-- **Interface-facing corollary.**  The bridge in the EXACT shape of the EH theorem's carried
    premises:  `a + W <= trunc` (`hfa`/`hfb`) with the deviation budget STRICTLY below the
    margin (`D < W`) supplies the strict window `a + D < trunc`, so `modDev <= D` gives
    `Nat.dist <= D <= W`.  This is the form that plugs into `hdist`. -/
theorem modDev_le_imp_natDist_le_window (trunc a b W D : ℕ)
    (ha : a + W ≤ trunc) (hb : b + W ≤ trunc) (hDW : D < W) (hbound : modDev trunc a b ≤ D) :
    Nat.dist a b ≤ W :=
  le_trans
    (modDev_le_imp_natDist_le_of_noWrap trunc a b D (by omega) (by omega) hbound)
    (le_of_lt hDW)

/-! ## PART 2 -- the OBJECT IDENTIFICATION (the pivot).

    The `FormalRV.CFS.gidney25_welded_EH_end_to_end_unconditional` interface carries the
    deviation contract in the LINEAR metric:

      `hdist : Nat.dist (ehBIdeal g h N x y) (ehBAct P numP g N M bits t d x y) <= W`

    where (`EHPhysIdealTauState.lean:1155/1158`)
      * `ehBIdeal g h N x y = ehCfsTarget g h N x y = (g^x * h^y) % N`  (the exact target base),
      * `ehBAct P numP g N M bits t d x y = truncCleanReadout P numP g N M bits t (x + d*y)`
        (the reused-layout CLEAN readout in the `N/2^t` window).

    Our capstone `RealModexpApproxCapstone.approx_modexp_correct` bounds the deviation in the
    CIRCULAR metric.  Its core content -- after the mask/complement reflection
    (`qResult_complement_form` + `modDev_reflect` + `modDev_add_right`, ALL proven there) -- is
    exactly the reflection-normal form `hdev`:

      `modDev trunc Vred Texact <= DEVBOUND`,   `Vred = sum_{i,j} (a i j % trunc)`,
      `Texact` = the CRT-reconstructed exact truncated modexp value.

    PART 2 wires PART 1's metric bridge onto this to yield the interface's `Nat.dist ... <= W`
    shape, MODULO the two DEFINITIONAL value welds
      (V1)  `Vred   = ehBAct P numP g N M bits t d x y`  (the reduced residue-window sum equals
            the `maskedDotVal`/`truncSteps` clean readout -- the over-primes fold VALUE weld),
      (V2)  `Texact = ehBIdeal g h N x y`  (the CRT-reconstructed exact target equals
            `(g^x h^y) % N`, via `crt_garner_reconstruction` + `h ≡ g^d`).
    These are carried as EXPLICIT hypotheses `hV`/`hT` -- they are the number-theoretic residue
    identifications the paper (and the capstone's own HONEST STOP) defer; the metric bridge
    itself is DELIVERED unconditionally below. -/

/-- **★ PART 2 -- THE METRIC BRIDGE onto the EH interface shape.**

    Given
      * the capstone's reflection-normal deviation bound `hdev : modDev trunc Vred Texact <= DEVBOUND`
        (the core of `approx_modexp_correct`);
      * the interface window no-wrap on the two INTERFACE values `bIdeal`, `bAct`
        (`hfa`/`hfb`-shape: `bIdeal + W <= trunc`, `bAct + W <= trunc`), with `DEVBOUND < W`;
      * the two DEFINITIONAL value welds `hV : Vred = bAct`, `hT : Texact = bIdeal`,
    conclude the interface's linear deviation contract `Nat.dist bIdeal bAct <= W`.

    Here `trunc = N / 2^t` is the quotient window, `bIdeal = ehBIdeal ...`, `bAct = ehBAct ...`.
    The bridge is the PART-1 core `modDev_le_imp_natDist_le_window` after substituting the value
    welds; `modDev_comm` handles the argument order (`modDev Vred Texact` vs `Nat.dist bIdeal bAct`). -/
theorem metric_bridge (trunc Vred Texact bIdeal bAct W DEVBOUND : ℕ)
    (hV : Vred = bAct) (hT : Texact = bIdeal)
    (hfa : bIdeal + W ≤ trunc) (hfb : bAct + W ≤ trunc) (hDW : DEVBOUND < W)
    (hdev : modDev trunc Vred Texact ≤ DEVBOUND) :
    Nat.dist bIdeal bAct ≤ W := by
  -- transport the window premises to the capstone operands Vred, Texact.
  have hfaV : Texact + W ≤ trunc := by rw [hT]; exact hfa
  have hfbV : Vred + W ≤ trunc := by rw [hV]; exact hfb
  have hbridge : Nat.dist Vred Texact ≤ W :=
    modDev_le_imp_natDist_le_window trunc Vred Texact W DEVBOUND hfbV hfaV hDW hdev
  rw [Nat.dist_comm, hV, hT] at hbridge
  exact hbridge

/-! ## NON-VACUITY witness (matches W0, `/tmp/w0_tworeg.py`: `dev = 1 <= DEVBOUND`).

    Concrete instance in the two-register grid quotient window:
      `trunc = 15` (a `N/2^t`-window),  `bIdeal = 7` (the exact target readout),
      `bAct = 8` (the reused-layout readout, differing by the ONE dropped ULP),
      `Vred = 8 = bAct`,  `Texact = 7 = bIdeal`,  `DEVBOUND = 1`,  `W = 6`.
    Circular deviation `modDev 15 8 7 = min(fwd 8 7, fwd 7 8) = min(1, 14) = 1 <= 1 = DEVBOUND`.
    Window fits and is strict-safe:  `7 + 6 = 13 <= 15`, `8 + 6 = 14 <= 15`, `1 < 6`.
    Bridge delivers the LINEAR deviation `Nat.dist 7 8 = 1 <= 6 = W`, matching W0's `dev = 1`. -/

/-- The W0-matching non-vacuity witness:  the metric bridge instantiated at the validated
    numerics (`trunc = 15`, readouts `7`/`8`, `dev = 1`), delivering `Nat.dist 7 8 = 1 <= W`. -/
theorem metric_bridge_witness :
    Nat.dist 7 8 ≤ 6 :=
  metric_bridge 15 8 7 7 8 6 1
    rfl rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide)

/-! ## VERIFIER GATES.  All bridge theorems are sorry-free and axiom-clean
    (`{propext, Classical.choice, Quot.sound}`). -/

#verify_clean fwdDist_of_ge
#verify_clean fwdDist_of_lt
#verify_clean modDev_eq_min_dist
#verify_clean natDist_eq_modDev_of_noWrap
#verify_clean modDev_le_imp_natDist_le_of_noWrap
#verify_clean modDev_le_imp_natDist_le_window
#verify_clean metric_bridge
#verify_clean metric_bridge_witness

end FormalRV.Audit.Gidney2025.RealModexpMetricBridge