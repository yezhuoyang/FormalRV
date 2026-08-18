/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec — **LAYER I of the Gidney-2025
  specification: the ARITHMETIC INSTANCE.**

  ## Why this file exists

  `Gidney2025/Program/Spec.lean` is 3767 lines, 12 structures and 8 `Valid` predicates, and **every
  clause of every one of them is layout** — `base`, `count`, `stride`, `Disj`, `hi`, `span`,
  `footprint`, `window`.  It never mentions `N`, the prime set `P`, the generator `g`, the
  truncation `t`, or any computed value.  (Its `mem_residue` / `not_mem_both_of_residue` /
  `keystoneFlag_residue` are about `w % r.stride`, a WIRE-INDEX residue.  The word collides.)

  ⇒ **The existing spec says where the registers sit; it never says what the circuit computes.**

  The 2026-08-03 directive was to lift the load-bearing classical arithmetic INTO the spec, ahead of
  any proof.  Doing so immediately exposed a live defect that every existing guard is blind to (§3).

  ## What Layer I fixes

  It names the arithmetic instance and its obligations as FIELDS, so a downstream claim cannot be
  stated without them.  Two of the fields did not previously exist anywhere in the repo:

    * `hMfits`  — the accumulator must be wide enough to hold the truncated modulus `N >>> t`;
    * `hDeltaL` — Gidney's **Assumption 1**, carried explicitly rather than assumed silently.

  ## Anti-vacuity, in the same increment (`validate-core-objects-before-building`)

  §2 exhibits a witness at the repo's own validated instance, and §4 exhibits the paper's own
  negative control — a prime set that satisfies every STRUCTURAL clause and fails `hDeltaL`.  A
  structure nothing satisfies blocks defects by blocking everything; a structure everything
  satisfies blocks nothing.  Both directions are pinned.
-/
import FormalRV.Shor.CFS.ResidueArith
import FormalRV.Shor.Program.Gidney2025Residue

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec

open FormalRV.Shor.Program.Gidney2025Residue (bitLen powMod devNum approxModexp contribOf)

/-! ## §1. The instance spec -/

/-- **LAYER I — the arithmetic instance of the Gidney-2025 algorithm.**

    Pure number theory: no circuit, no layout, no wires.  Every field is an obligation that the
    downstream chain genuinely consumes, and every one of them was previously either implicit in a
    `#guard` or absent altogether. -/
structure G25Instance where
  /-- the modulus to factor -/
  N : Nat
  /-- the base; Ekerå–Håstad's second base is `h = g^(N−1) mod N` -/
  g : Nat
  /-- the accumulator's value width -/
  f : Nat
  /-- the truncation shift -/
  t : Nat
  /-- the residue-number-system prime set -/
  P : List Nat
  hN      : 2 ≤ N
  hPrime  : ∀ p ∈ P, Nat.Prime p
  hCop    : P.Pairwise Nat.Coprime
  /-- the truncation is tied to the modulus and the accumulator width -/
  ht      : t = bitLen N - f
  /-- **The number of multiplications** — equivalently the number of input qubits, i.e. the width
      of the exponent register (`W1 · w1` in the layout).  `main.tex:864`: *"L, the size of the
      residue system, must be at least `N^m` (where m is the number of multiplications or
      equivalently the number of input qubits)"*. -/
  m       : Nat
  /-- **eq:bound-L, AS THE PAPER STATES IT** (`main.tex:255`): `L ≥ N^m`.

      ⚠ The pre-existing `hL2` below is this bound HARDCODED AT `m = 2`, which is why the spec could
      only ever describe two-multiplication instances.  At `n = 2048` the paper needs `m ≈ 1280`,
      hence `L ≥ N^1280` — which is what `rsaD`'s `P = 20806` primes buy against `validated`'s six. -/
  hLm     : N ^ m ≤ P.prod
  /-- eq:bound-L — the no-wraparound budget the CRT reconstruction needs.
      ⚠ SUPERSEDED by `hLm`; kept so existing consumers do not break.  `hL2_of_hLm` shows it is the
      `m = 2` specialisation. -/
  hL2     : N ^ 2 ≤ P.prod
  /-- **Gidney's ASSUMPTION 1**, carried explicitly: the RNS modulus is close to a multiple of `N`.
      This is the criterion the paper's prime search exists to meet, and §4 proves it is
      load-bearing rather than decorative. -/
  hDeltaL : P.prod % N < N >>> f
  /-- ⚠⚠ **CONTENT-FREE — measured, and kept only so consumers do not break.**  With `ht` in scope
      this is DERIVABLE: `N < 2 ^ bitLen N = 2 ^ (t + f)`, so `N >>> t = N / 2^t < 2 ^ f`.  It
      therefore excludes no instance.  Worse, its `f` is this structure's own field, whereas
      `smallD`'s `f = 10` is an ENVIRONMENT variable the structure never mentions — so the docstring
      it used to carry ("`smallD` violates it") was unreachable from here.
      ⇒ `hAccFits` below is the repair: same shape, but on a field that describes the LAYOUT. -/
  hMfits  : N >>> t ≤ 2 ^ f
  /-- **THE LAYOUT'S ACCUMULATOR VALUE WIDTH** — the env variable `layoutD` calls `f`.  ★ The first
      field in this structure that describes the CIRCUIT rather than the number theory; without one,
      no spec obligation can reach the program at all. -/
  accW    : Nat
  /-- ⚠ **DEFECT D1, STATED SO IT CAN FAIL.**  The accumulator must be wide enough to hold the
      truncated modulus `M = N >>> t`.  Unlike `hMfits` this is NOT derivable — `accW` is free — so
      it genuinely excludes layouts, and `smallD_accW_is_impossible` below shows it excludes the
      shipped one. -/
  hAccFits : N >>> t ≤ 2 ^ accW
  /-- **THE DLOG REGISTER WIDTH** — `layoutD`'s `cl`.  py:47 `compressed_len = p.bit_length()`. -/
  cl      : Nat
  /-- ⚠ **LIFTED FROM A BARE HYPOTHESIS.**  `MainTheorem.shipped_circuit_reaches_the_modexp` takes
      `hmmcl : pAt ip − 1 < 2 ^ cl` as an unexplained side condition supplied by the prover.  It is
      a SPEC obligation — the dlog register must hold `p − 1` for every prime in the system — so it
      belongs here, where an instance either meets it or does not. -/
  hCl     : ∀ p ∈ P, p - 1 < 2 ^ cl
  /-- **THE RESIDUE REGISTER WIDTH** — `layoutD`'s `ell`.  py:177 `modulus.bit_length() + 1`. -/
  ell     : Nat
  /-- ⚠ **LIFTED LIKEWISE** from `hpell : pAt ip ≤ 2 ^ ell`. -/
  hEll    : ∀ p ∈ P, p ≤ 2 ^ ell
  /-- **THE LOOP-3 WINDOW WIDTH** and its two window counts — `layoutD`'s `w3`, and `W3a`/`W3b`. -/
  w3      : Nat
  W3a     : Nat
  W3b     : Nat
  /-- ⚠ **LIFTED** from `MainTheorem.shipped_circuit_reaches_the_modexp`'s bare `hW3a : 2 ≤ W3a`. -/
  hW3a    : 2 ≤ W3a
  /-- ⚠ **LIFTED** from its bare `hcovRes : Covers w3 W3b ell`.  `WindowDecomposition.Covers w W len`
      is by definition `len ≤ W * w` (`:88`), so the spec states the inequality and the use site
      converts.  This is the residue window actually covering the register it windows. -/
  hCovRes : ell ≤ W3b * w3
  /-- **THE LOOP-4 WINDOW** and **THE ACCUMULATOR MODULUS** — `layoutD`'s `w4`/`W4`, and the env's
      `trunc`.  ⚠ `trunc` is where defect D1 lives: `lookup4Val` reduces its addends mod
      `M = N >>> t` while the circuit accumulates mod `trunc`, and NEITHER shipped env ties them. -/
  w4      : Nat
  W4      : Nat
  trunc   : Nat
  /-- The loop-4 window must cover the residue register. -/
  hCovAcc : ell + 1 ≤ W4 * w4
  /-- ⚠⚠ **THE CAPACITY CONDITION, OVER `P.length` — NOT A LITERAL.**  The accumulator carries
      ACROSS the prime loop (`pyApproxModexp` threads `st.2`), so the whole-loop bound is
      `|P| · W4 · (M − 1) < trunc`.

      ★ Stating it over `P.length` is the point: `Loop4/Modulus.capacity_discriminates` wrote the
      prime count as the LITERAL `6` and attributed the result to `rsaD`, which ships `P = 20806` —
      a splice of two instances.  A field cannot be spliced. -/
  hCapacity : P.length * W4 * (N >>> t - 1) < trunc
  /-- ⚠ **AND THE ACCUMULATOR MUST HOLD `trunc`, not merely `M`.**  Adding `trunc` exposed that
      `hAccFits` alone is too weak: the register holds the ACCUMULATED value. -/
  hAccCap : trunc ≤ 2 ^ accW
  /-- ⚠ **LIFTED FROM A BARE HYPOTHESIS** — `MainTheorem.shipped_circuit_reaches_the_modexp` takes
      `hcovDlog : pyLoop2 D cl (pAt ip − 1) x₀ % 2 ^ cl < 2 ^ (W3a · w3)` as an unexplained side
      condition, and `Loop3/Value.lean:283` takes `dlog < 2 ^ (W3a · w3)`.

      ★ It is a PURE PARAMETER obligation in disguise.  `y % 2 ^ cl < 2 ^ cl` for every `y`, so the
      whole runtime-dependent hypothesis follows from `cl ≤ W3a · w3` — loop3's OUTER window
      schedule covering the dlog register.  `hcovDlog_from_spec` (MainTheorem §4c) is the
      derivation.  Same lesson as `hp_from_spec`: what was missing was the VOCABULARY LINK.

      ⚠ Note this is the OUTER schedule (`W3a`), the residue register's own coverage `hCovRes` is
      the INNER one (`W3b`).  They are different obligations on the same window width. -/
  hCovDlog : cl ≤ W3a * w3
  /-- **THE LOOP-1 WINDOW WIDTH AND COUNT** — `layoutD`'s `w1`, and the env's `W1`
      (py:122 `conf.num_windows1`, py:123 `conf.window1`). -/
  w1      : Nat
  W1      : Nat
  /-- ⚠⚠★★★★★★ **THE CEILING RELATION — `W₁ = ⌈m/w₁⌉`, WRITTEN WITHOUT DIVISION.**

      `main.tex:1035` (`tbl:symbols`) defines `W₁ = ⌈m/w₁⌉`, and `main.tex:934` says the same in
      prose.  A ceiling means the LAST WINDOW IS SHORT whenever `w₁ ∤ m`, which is the normal case,
      not an exceptional one.  Stated without division, that is exactly

          `m ≤ W1·w1`   (the windows COVER the register)   — `hCoverExp`
          `W1·w1 < m + w1`   (and no window is WASTED)      — `hTightExp`

      ⚠⚠ **THIS FIELD USED TO READ `hTileExp : W1 * w1 = m`, AND THAT WAS A DEFECT IN THE SPEC.**
      Exact tiling holds iff `w1 ∣ m`.  At the paper's own headline row (`main.tex:1166`:
      `n = 2048`, `w₁ = 6`, `m = 1280`) `6 ∤ 1280`, so the old field was FALSE at the only
      parameter point Gidney 2025 actually costs — `G25Instance` could not describe RSA-2048 at all.
      `validated` satisfied it only because it is a two-qubit-exponent toy.

      ★ WHY IT WAS WRITTEN THAT WAY, AND WHY THAT IS THE LESSON: the old docstring said the shipped
      gadget "is faithful to py:123 exactly when `W1 · w1 = m`".  True at the time — `gLoop1`'s
      address copy did not truncate, so a long last window copied DLOG wires into the lookup
      address.  The spec had been narrowed to EXCLUDE the parameter points where the PROGRAM was
      wrong.  That is the deletion the project's standing rule forbids: the faithfulness split is
      not achievable by removing the cases that fail.
      ⇒ The program was repaired instead — `gLoop1` now emits `min w1 (m − j·w1)` address wires
      (`Gidney2025Direct.lean`, and `minE` beside `valAt`) — and the spec relaxed to the paper's
      own relation.  Both directions are refuted below, at the paper's parameters. -/
  hCoverExp : m ≤ W1 * w1
  /-- …and the schedule is TIGHT: one fewer window would not cover.  Together with `hCoverExp` this
      pins `W1 = ⌈m/w1⌉` uniquely. -/
  hTightExp : W1 * w1 < m + w1
  /-- **THE DLOG ACCUMULATOR WIDTH** — `layoutD`'s `D`.  py:23 `len_dlog_accumulator`. -/
  D       : Nat
  /-- ⚠ **LIFTED** from `MainTheorem.shipped_circuit_computes_the_model`'s bare `2 ≤ cl`. -/
  hCl2    : 2 ≤ cl
  /-- ⚠ **LIFTED** from its bare `cl ≤ D` — the compressed register sits inside the accumulator. -/
  hClD    : cl ≤ D
  /-- ⚠⚠★★★★★★ **THE REGISTER-SIZING RELATION, RECOVERED — NOT AN ADDED ASSUMPTION.**

      `pyLoop1` reduces mod `2^D`, and `g^(S mod 2^D) ≠ g^S` unless the accumulated sum fits;
      `pyLoop2` separately needs its input below `(p−1)·2^(D−cl)`.  **Both follow from
      `m < 2^(D−cl)`**, because every dlog table entry is `< p_i − 1` — so this single field
      discharges the two side conditions the circuit column keeps re-supplying by hand
      (`hx0`, and `hfit` at `res_value`).

      ★ This is the relation Gidney's own register widths already encode.  MEASURED at both shipped
      environments before being written: `smallD` 12 < 2^(20−16) = 16; `rsaD` 1280 < 2^(32−21) = 2048.
      `rsaD_dlog_fit_is_tight` below shows it is NOT slack — one more bit of `cl` breaks it. -/
  hDlogFits : m < 2 ^ (D - cl)

namespace G25Instance

/-- `L = ∏ P` — the RNS modulus. -/
def L (c : G25Instance) : Nat := c.P.prod

/-- `M = N >>> t` — the truncated modulus the accumulator works in.  ★ THIS is the modulus the
    loop4 constants are reduced by, and therefore the one the accumulator must use. -/
def M (c : G25Instance) : Nat := c.N >>> c.t

/-- Ekerå–Håstad's second base. -/
def h (c : G25Instance) : Nat := powMod c.g (c.N - 1) c.N

theorem L_pos (c : G25Instance) (hP : ∀ p ∈ c.P, 0 < p) : 0 < c.L :=
  List.prod_pos hP

end G25Instance

/-! ## §2. ★ THE WITNESS — the repo's own validated instance -/

open FormalRV.Shor.Program.Gidney2025Residue in
/-- The validated instance of `Gidney2025Residue.lean:118-125`: a 40-bit `N`, six 16-bit primes,
    `f = 20`.  Every field discharged; no `decide` in tactic position. -/
def validated : G25Instance where
  N := 765770679491
  g := 2
  f := 20
  t := 20
  P := [35597, 44071, 46103, 53719, 55819, 65171]
  hN      := by norm_num
  hPrime  := by
    intro p hp
    fin_cases hp <;> norm_num
  hCop    := by
    unfold Nat.Coprime
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
      (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil)))))
      <;> intro b hb <;> fin_cases hb <;> rfl
  ht      := by rfl
  -- ⚠ TWO multiplications.  Not a choice: §-below proves the six primes cannot support three.
  m       := 2
  hLm     := by norm_num
  hL2     := by norm_num
  hDeltaL := by norm_num [Nat.shiftRight_eq_div_pow]
  hMfits  := by norm_num [Nat.shiftRight_eq_div_pow]
  -- the layout must give the accumulator at least 20 value wires; `smallD`'s 10 is refuted below.
  -- ⚠ 20 held `M` but NOT the accumulated value; the capacity field forces 25.
  accW     := 25
  hAccFits := by norm_num [Nat.shiftRight_eq_div_pow]
  -- the six primes are 16-bit; §-below shows 15 is refuted, so these widths are forced, not chosen.
  cl       := 16
  hCl      := by intro p hp; fin_cases hp <;> norm_num
  ell      := 16
  hEll     := by intro p hp; fin_cases hp <;> norm_num
  -- w3 = 3, W3b = 6 covers ell = 16 (18 ≥ 16); W3a = 6 likewise, and 2 ≤ 6.
  w3       := 3
  W3a      := 6
  W3b      := 6
  hW3a     := by norm_num
  hCovRes  := by norm_num
  -- w4 = 3, W4 = 6 covers ell+1 = 17 (18 ≥ 17); trunc = 2^25 holds 6·6·730294 = 26 290 584.
  w4        := 3
  W4        := 6
  trunc     := 33554432
  hCovAcc   := by norm_num
  hCapacity := by norm_num [Nat.shiftRight_eq_div_pow]
  hAccCap   := by norm_num
  -- the OUTER loop3 schedule covers the 16-bit dlog register: W3a·w3 = 18 ≥ 16.  Five outer
  -- windows (15) would not — refuted below.
  hCovDlog  := by norm_num
  -- `m = 2` exponent qubits, covered by two one-bit loop1 windows.  ⚠ `rsaD` does NOT tile
  -- exactly (214·6 = 1284 > 1280) and NEITHER DOES THE PAPER's own n=2048 row — which is why the
  -- obligation is the CEILING relation and not an equality.
  w1        := 1
  W1        := 2
  hCoverExp := by norm_num
  hTightExp := by norm_num
  -- the dlog accumulator: `D = 20` (smallD's own width), `cl = 16`, so the fit budget is 4 bits
  -- and `m = 2 < 16`.  ⚠ rsaD's budget is 11 bits against `m = 1280` — tight, see the control.
  D         := 20
  hCl2      := by norm_num
  hClD      := by norm_num
  hDlogFits := by norm_num

/-! ### ★★★★★★ THE PAPER'S BOUND IS NOW STATABLE — and it discriminates

`hL2` was `eq:bound-L` frozen at `m = 2`.  With `hLm` the spec says what the paper says, and the
consequence for `validated` becomes a THEOREM rather than an arithmetic observation. -/

/-- `hL2` is exactly the `m = 2` specialisation of the paper's bound — so nothing was lost. -/
theorem hL2_of_hLm (inst : G25Instance) (h2 : 2 ≤ inst.m) : inst.N ^ 2 ≤ inst.P.prod :=
  le_trans (Nat.pow_le_pow_right (le_trans (by norm_num) inst.hN) h2) inst.hLm

/-- ⚠★★★★★★ **THE VALIDATED INSTANCE CANNOT SUPPORT A THIRD MULTIPLICATION.**  `N^3 > L`, so the
    six-prime residue system admits `m = 2` and no more.

    ⇒ Every theorem premised on the no-wraparound bound is, at this instance, about a TWO-qubit
    exponent register.  The paper's `n = 2048` row needs `m ≈ 1280`.  That gap was previously
    invisible because `hL2` could not mention `m`. -/
theorem validated_cannot_support_three_multiplications :
    ¬ (validated.N ^ 3 ≤ validated.P.prod) := by
  norm_num [validated, G25Instance.N, G25Instance.P]

/-- ★★ …and `m = 2` really is what the witness carries, so the bound above is not about some other
    instance. -/
theorem validated_m_is_two : validated.m = 2 := rfl

/-! ### ⚠★★★★★★ DEFECT D1, NOW STATED SO IT CAN FAIL

The old `hMfits` could not exclude `smallD`: its `f` was this structure's field, while `smallD`'s
`f = 10` is an environment variable.  `hAccFits` is on `accW`, which DESCRIBES the layout — so the
exclusion is now a statement about the same object the obligation constrains. -/

/-- ⚠★★★★★★ **`smallD`'s ACCUMULATOR CANNOT HOLD THIS INSTANCE'S MODULUS.**  A layout with
    `accW = 10` — which is `smallD`'s shipped `f` — fails `hAccFits` outright: `M = 730295 > 2^10`.

    ⇒ So no `G25Instance` for this `N` can be paired with `smallD`'s accumulator.  That is the
    content the old `hMfits` advertised and could not carry. -/
theorem smallD_accW_is_impossible : ¬ (validated.N >>> validated.t ≤ 2 ^ 10) := by
  norm_num [validated, G25Instance.N, G25Instance.t, Nat.shiftRight_eq_div_pow]

/-- ★★★★ **AND THE OBLIGATION IS NOT VACUOUS AT THE WITNESS** — `accW = 20` satisfies it, so
    `hAccFits` separates `20` from `10` rather than refusing everything. -/
theorem validated_accW_works : validated.N >>> validated.t ≤ 2 ^ validated.accW :=
  validated.hAccFits

/-- ★★ …and the witness's layout width is the one just discriminated.

    ⚠ This was `= 20` until `hCapacity`/`hAccCap` were added: 20 bits hold `M = 730295` but NOT the
    value ACCUMULATED across the prime loop (26 290 584, needing 25).  The pin caught the change —
    which is what a pinned constant is for. -/
theorem validated_accW_is_twentyfive : validated.accW = 25 := rfl

/-! ### ★★★★★ THE REGISTER WIDTHS ARE NOW SPEC OBLIGATIONS, AND THEY DISCRIMINATE

`hCl` and `hEll` were bare hypotheses the prover supplied at each use site
(`MainTheorem.shipped_circuit_reaches_the_modexp`'s `hmmcl`/`hpell`).  As spec fields they are
checkable per instance — and the six 16-bit primes force `cl, ell ≥ 16`. -/

/-- ⚠★★★★★ **A 15-WIDE DLOG REGISTER IS REFUTED** — `35597 − 1 ≥ 2^15`, so no instance with this
    prime set can use `cl = 15`.  The obligation excludes something. -/
theorem cl_fifteen_is_impossible : ¬ (∀ p ∈ validated.P, p - 1 < 2 ^ 15) := by
  intro h
  have := h 35597 (by norm_num [validated, G25Instance.P])
  norm_num at this

/-- ⚠★★★★★ …and likewise a 15-wide residue register. -/
theorem ell_fifteen_is_impossible : ¬ (∀ p ∈ validated.P, p ≤ 2 ^ 15) := by
  intro h
  have := h 35597 (by norm_num [validated, G25Instance.P])
  norm_num at this

/-- ★★★ …while the shipped widths work, so the obligations separate 16 from 15 rather than
    refusing everything. -/
theorem validated_widths_are_sixteen : validated.cl = 16 ∧ validated.ell = 16 := ⟨rfl, rfl⟩

/-- ⚠★★★★★ **THE WINDOW OBLIGATION BITES TOO** — at `w3 = 3` a FIVE-window residue schedule cannot
    cover a 16-bit register (`5·3 = 15 < 16`).  So `hCovRes` excludes schedules, which is exactly
    what the repo's own §7b says `smallD` gets wrong (`W3b·w3 = 8` against `ell = 16`). -/
theorem five_windows_do_not_cover : ¬ (validated.ell ≤ 5 * validated.w3) := by
  norm_num [validated, G25Instance.ell, G25Instance.w3]

/-- ★★★ …and the shipped schedule does cover. -/
theorem validated_windows_cover : validated.ell ≤ validated.W3b * validated.w3 :=
  validated.hCovRes

/-! ### ★★★★★ THE DLOG BAND BOUND — a runtime hypothesis that was a PARAMETER obligation

`hcovDlog` is supplied by the prover at `MainTheorem.shipped_circuit_reaches_the_modexp` and at
`Loop3/Value.lean:283`, in a form that mentions the RUNTIME value `x₀`.  It is not about `x₀` at
all: `y % 2 ^ cl < 2 ^ cl` for every `y`, so `hCovDlog : cl ≤ W3a · w3` implies it outright. -/

/-- ⚠★★★★★ **A FIVE-WINDOW OUTER SCHEDULE CANNOT COVER THE DLOG REGISTER** — `5 · 3 = 15 < 16`.
    So `hCovDlog` excludes schedules rather than holding for all of them.

    ⚠ Numerically equal to `five_windows_do_not_cover`, and about a DIFFERENT obligation: that one
    is the INNER schedule `W3b` against `ell`, this one the OUTER schedule `W3a` against `cl`.
    The coincidence is that this instance has `cl = ell = 16` (both are `p.bit_length()`). -/
theorem five_outer_windows_do_not_cover_the_dlog : ¬ (validated.cl ≤ 5 * validated.w3) := by
  norm_num [validated, G25Instance.cl, G25Instance.w3]

/-- ★★★ …and the shipped outer schedule does cover, so the obligation separates 6 from 5. -/
theorem validated_dlog_windows_cover : validated.cl ≤ validated.W3a * validated.w3 :=
  validated.hCovDlog

/-- ★★★★★★ **AND THE RUNTIME HYPOTHESIS IS NOW A CONSEQUENCE, FOR EVERY INSTANCE AND EVERY VALUE.**
    This is the shape `hcovDlog` is consumed in — note it quantifies over `y`, so no runtime fact
    about the dlog is used. -/
theorem covDlog_of_spec (inst : G25Instance) (y : Nat) :
    y % 2 ^ inst.cl < 2 ^ (inst.W3a * inst.w3) :=
  lt_of_lt_of_le
    (Nat.mod_lt _ (by positivity))
    (Nat.pow_le_pow_right (by norm_num) inst.hCovDlog)

/-! ### ⚠⚠★★★★★★ THE LOOP-1 WINDOWS MUST TILE THE EXPONENT REGISTER **EXACTLY**

py:123 `Q_exponent[j * conf.window1 :][: conf.window1]` truncates; `gLoop1`'s
`cxCascade [w1, 1, expBase + j·w1, 1, addrBase]` does not.  `layoutD` puts the dlog band directly
above the exponent register (`dlogB := expB + m`), so a long last window copies dlog wires into the
lookup address.  The obligation is therefore an EQUALITY. -/

/-- ⚠⚠★★★★★★ **`rsaD`'s LOOP-1 SCHEDULE OVER-READS THE EXPONENT REGISTER.**  Its shipped
    `W1 = 214`, `w1 = 6` give `1284` window slots for `m = 1280` exponent qubits, so the last
    window's top four wires are `dlogBase + 0 … dlogBase + 3`.

    ⇒ At the paper's own RSA-2048 parameters the transcription reads four dlog wires as if they
    were exponent bits.  py:123 would have read a two-bit window instead. -/
theorem rsaD_loop1_windows_over_read : ¬ (214 * 6 = 1280) := by norm_num

/-- ★★ …and by exactly four wires, which is the width of the over-read. -/
theorem rsaD_loop1_over_read_is_four : 214 * 6 - 1280 = 4 := by norm_num

/-- ⚠★★★★★ **WHY NO GUARD COULD SEE IT: the toy environment tiles exactly.**  `smallD` has
    `W1 = 4`, `w1 = 3`, `m = 12` — a perfect tiling, so every end-to-end `#guard` runs at the one
    parameter point where the defect is invisible.  Same failure mode as `hCapacity`: the check ran
    at the instance that happens to satisfy it. -/
theorem smallD_loop1_windows_tile_exactly : 4 * 3 = 12 := by norm_num

/-- ★★★ …and the obligation is not vacuous at the witness. -/
theorem validated_loop1_covers : validated.m ≤ validated.W1 * validated.w1 :=
  validated.hCoverExp

/-- ⚠★★★ …with the UNDER-COVERING direction exhibited: one one-bit window does not reach `m = 2`. -/
theorem one_window_does_not_cover : ¬ (validated.m ≤ 1 * 1) := by
  norm_num [validated, G25Instance.m]

/-! ### ★★★★★★ THE CEILING IS REFUTED ON BOTH SIDES, AT THE PAPER'S OWN PARAMETERS

`main.tex:1166` gives `n = 2048`, `w₁ = 6`, `m = 1280`, hence `W₁ = ⌈1280/6⌉ = 214`.  A relation
that only ever holds is not a specification, so both directions are pinned here. -/

/-- ★★★★★ **THE PAPER'S OWN SCHEDULE SATISFIES THE CEILING** — and does NOT satisfy exact tiling.
    This single theorem is why the old `hTileExp` had to go. -/
theorem rsaD_satisfies_the_ceiling :
    1280 ≤ 214 * 6 ∧ 214 * 6 < 1280 + 6 ∧ ¬ (214 * 6 = 1280) := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- ⚠★★★ **UNDER-COVERING IS REFUTED**: 213 windows leave two exponent qubits unread. -/
theorem rsaD_213_windows_do_not_cover : ¬ (1280 ≤ 213 * 6) := by norm_num

/-- ⚠★★★ **OVER-SHOOTING IS REFUTED**: 215 windows waste a whole window, so `hTightExp` bites. -/
theorem rsaD_215_windows_are_not_tight : ¬ (215 * 6 < 1280 + 6) := by norm_num

/-- ★★ …and `smallD`'s exact tiling is a SPECIAL CASE of the ceiling, not a different regime —
    which is precisely why every end-to-end `#guard` ran at the point where the defect was
    invisible. -/
theorem smallD_tiling_is_a_special_case : 12 ≤ 4 * 3 ∧ 4 * 3 < 12 + 3 := by
  refine ⟨by norm_num, by norm_num⟩

/-! ### ★★★★★★ THE REGISTER-SIZING RELATION `m < 2^(D−cl)` — LOAD-BEARING AND TIGHT

This is the field that discharges the two side conditions the circuit column kept supplying by
hand.  Both directions are pinned: it HOLDS at both shipped environments, and it FAILS one bit
away — so it is a real constraint on the layout, not bookkeeping. -/

/-- ★★★ It holds at `smallD`'s widths: `m = 12 < 2^(20−16) = 16`. -/
theorem smallD_dlog_fits : (12 : Nat) < 2 ^ (20 - 16) := by norm_num

/-- ★★★ …and at `rsaD`'s: `m = 1280 < 2^(32−21) = 2048`. -/
theorem rsaD_dlog_fits : (1280 : Nat) < 2 ^ (32 - 21) := by norm_num

/-- ⚠★★★★★ **AND IT IS TIGHT AT `rsaD`** — one more bit of compressed register (`cl = 22`) leaves
    `2^(32−22) = 1024 < 1280` and the relation FAILS.  So `hDlogFits` genuinely constrains the
    shipped layout rather than holding for any plausible widths. -/
theorem rsaD_dlog_fit_is_tight : ¬ ((1280 : Nat) < 2 ^ (32 - 22)) := by norm_num

/-- ★★ …and the witness satisfies it, so the obligation separates rather than refusing everything. -/
theorem validated_dlog_fits : validated.m < 2 ^ (validated.D - validated.cl) :=
  validated.hDlogFits

/-- ★★★★★ **`0 < p − 1` NEEDS NO NEW FIELD** — the spec already says the residue system is prime.
    Same lesson as `hp_from_spec`: the obligation was there, the vocabulary link was missing. -/
theorem hmm_from_spec (inst : G25Instance) (p : Nat) (hp : p ∈ inst.P) : 0 < p - 1 := by
  have := (inst.hPrime p hp).two_le
  omega

/-- ⚠★★★★★★ **`rsaD`'s ACCUMULATOR CANNOT HOLD ITS OWN PRIME LOOP.**  At `rsaD`'s shipped
    `P = 20806` and `W4 = 5`, with this instance's `M = 730295`, the capacity condition needs
    `20806 · 5 · 730294 = 75 972 484 820 < 2^33 − 5 = 8 589 934 587` — false by a factor of ~8.8.

    ⇒ `Loop4/Modulus.lean`'s conclusion *"harmless at rsaD … No edit to the frozen program is
    warranted"* is NOT supported: its guard wrote the prime count as the literal `6`, which is the
    VALIDATED instance's count, and attributed the result to `rsaD`.  Stating capacity over
    `P.length` makes that splice unwritable. -/
theorem rsaD_prime_count_breaks_capacity :
    ¬ (20806 * 5 * (validated.N >>> validated.t - 1) < 2 ^ 33 - 5) := by
  norm_num [validated, G25Instance.N, G25Instance.t, Nat.shiftRight_eq_div_pow]

/-- ★★★ …while the validated layout satisfies it, so capacity separates the two rather than
    refusing both. -/
theorem validated_capacity_holds :
    validated.P.length * validated.W4 * (validated.N >>> validated.t - 1) < validated.trunc :=
  validated.hCapacity

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.rsaD_prime_count_breaks_capacity
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.validated_capacity_holds
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.five_windows_do_not_cover
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.validated_windows_cover
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.five_outer_windows_do_not_cover_the_dlog
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.validated_dlog_windows_cover
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.covDlog_of_spec
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.rsaD_loop1_windows_over_read
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.rsaD_loop1_over_read_is_four
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.smallD_loop1_windows_tile_exactly
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.validated_loop1_covers
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.one_window_does_not_cover
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.rsaD_satisfies_the_ceiling
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.rsaD_213_windows_do_not_cover
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.rsaD_215_windows_are_not_tight
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.smallD_tiling_is_a_special_case
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.smallD_dlog_fits
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.rsaD_dlog_fits
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.rsaD_dlog_fit_is_tight
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.validated_dlog_fits
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.hmm_from_spec
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.cl_fifteen_is_impossible
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.ell_fifteen_is_impossible
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.validated_widths_are_sixteen
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.smallD_accW_is_impossible
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.validated_accW_works
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.validated_accW_is_twentyfive

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.hL2_of_hLm
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.validated_m_is_two
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.validated_cannot_support_three_multiplications

/-- ★ The witness's derived quantities, pinned so a later edit cannot drift them silently. -/
theorem validated_numbers :
    validated.L = 14133829451403530443738076891 ∧
    validated.M = 730295 ∧
    validated.N >>> validated.f = 730295 := by
  refine ⟨by rfl, by rfl, by rfl⟩

/-! ## §3. ⚠⚠ DEFECT D1 — PINNED AS A THEOREM

`lookup4Val` (`Gidney2025Direct.lean:560-569`) HARDWIRES this instance and reduces every loop4
constant modulo `M = N >>> t`.  The circuit then ACCUMULATES modulo the environment variable
`trunc` (`lookup4`/`biasTo` :571, `pyLoop4` :2196).  For the paper's arithmetic those must be the
same modulus.

**In neither shipped environment are they.**  `smallD` (:1620) has `trunc = 733`; `rsaD` (:1720)
has `trunc = 2^33 − 5`; `M = 730295`.

⚠ Why no existing guard catches it: the end-to-end `#guard` (:3005) compares the circuit against
`pyApproxModexp`, which accumulates mod `trunc` TOO.  The oracle restates the input.

Measured cost (`.recycle_design/validate_g25_frozen_weld.py` §F): at `Q = M` the deviation from
`g^e mod N` is 8 / 1048451 / 4189391 for `g = 2 / 5 / 17`, all within the paper's allowance
210325198; at the shipped `Q = 733` it is 476053496 / 442498947 / 629140687, all OUTSIDE. -/

/-- The instance's truncated modulus, by kernel reduction. -/
theorem instance_modulus_is_730295 : validated.M = 730295 := by rfl

/-- ⚠ **`smallD`'s accumulator modulus is NOT the instance's.** -/
theorem smallD_trunc_is_not_the_instance_modulus : (733 : Nat) ≠ validated.M := by
  rw [instance_modulus_is_730295]; omega

/-- ⚠ **`rsaD`'s accumulator modulus is NOT the instance's either.** -/
theorem rsaD_trunc_is_not_the_instance_modulus : (2 ^ 33 - 5 : Nat) ≠ validated.M := by
  rw [instance_modulus_is_730295]; norm_num

/-- ⚠⚠ **AND `smallD` CANNOT BE REPAIRED BY CHOOSING A DIFFERENT `trunc`.**  Its `f = 10` gives an
    `f+1 = 11`-bit accumulator, which cannot hold `M = 730295` (a 20-bit number) at all.  So
    `hMfits` is violated at `smallD` for structural reasons, not by a bad constant.

    ⇒ The end-to-end `#guard` at `Gidney2025Direct.lean:3005` exercises the PLUMBING of the frozen
    program at a toy modulus.  It does not exercise this instance's arithmetic, and cannot. -/
theorem smallD_cannot_represent_the_instance_modulus :
    ¬ (validated.M ≤ 2 ^ 10) := by
  rw [instance_modulus_is_730295]; norm_num

/-- ★ ...and the obligation is not vacuous: the validated instance's own `f = 20` DOES satisfy it,
    so `hMfits` discriminates between `smallD` and a correct environment rather than always
    failing. -/
theorem hMfits_discriminates : validated.M ≤ 2 ^ validated.f ∧ ¬ (validated.M ≤ 2 ^ 10) :=
  ⟨validated.hMfits, smallD_cannot_represent_the_instance_modulus⟩

/-! ## §4. ★★ NEGATIVE CONTROL — Assumption 1 is load-bearing

`Gidney2025Residue.lean:202` replaces one prime, `35597 → 35603`.  `L` is still squarefree, still
`≥ N²`, still a product of 16-bit primes — every STRUCTURAL clause of `G25Instance` still holds.
Only `hDeltaL` fails.  This is what makes §2 evidence rather than coincidence. -/

/-- The perturbed prime set still satisfies the structural budget `N² ≤ L`. -/
theorem badPrimes_still_satisfy_the_structural_clause :
    (765770679491 : Nat) ^ 2 ≤ ([35603, 44071, 46103, 53719, 55819, 65171] : List Nat).prod := by
  norm_num

/-- ⚠ ...**but it FAILS `hDeltaL`** — the one clause the paper's prime search exists to meet.
    ⇒ No `G25Instance` can be built on it, which is exactly the intended behaviour. -/
theorem badPrimes_violate_assumption_one :
    ¬ (([35603, 44071, 46103, 53719, 55819, 65171] : List Nat).prod % 765770679491
        < 765770679491 >>> 20) := by
  norm_num [Nat.shiftRight_eq_div_pow]

/-! ## §5. Verifier gate -/

#verify_clean G25Instance.L_pos
#verify_clean validated_numbers
#verify_clean instance_modulus_is_730295
#verify_clean smallD_trunc_is_not_the_instance_modulus
#verify_clean rsaD_trunc_is_not_the_instance_modulus
#verify_clean smallD_cannot_represent_the_instance_modulus
#verify_clean hMfits_discriminates
#verify_clean badPrimes_still_satisfy_the_structural_clause
#verify_clean badPrimes_violate_assumption_one

end FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec
