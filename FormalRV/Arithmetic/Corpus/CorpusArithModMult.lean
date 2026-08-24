/-
  FormalRV.QParamSpec.CorpusArithModMult — ★★★★★
  **`FormalRV/Arithmetic/ModMult/modmult.prog`, BOUND TO LEAN.**

  ★ ⚠ THIS FILE SITS ON THE **CUCCARO** LAYOUT, NOT THE GIDNEY ONE.  `modmult.prog` opens with
  `use ../Cuccaro/cuccaro.prog` and its steps call `ccCtrlModAddConst`, so the register is
  **stride-2** (base = carry-in, `base+2i+1` = target, `base+2i+2` = read) — NOT the stride-3
  layout of `CorpusArithModularAdder`.  Reading a band here against that file's `3*k` convention
  would silently be about different wires.

  ★★ `CorpusRail` §S WAS WRITTEN FOR THIS FILE.  Its own banner names `swapAccMult` as one of the
  three rows that are "the same loop of three-CNOT swaps over DIFFERENT wire maps".  So the swap
  cell and the swap fold are already on the rail and must not be re-derived here.

  ⚠ REBUILD MARKER: a `.prog` edit does NOT invalidate this olean.  After editing
  `modmult.prog`, change THIS file or the constants below keep the OLD parse.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Arithmetic.Corpus.CorpusArithCuccaro

namespace FormalRV.QParamSpec.CorpusArithModMult

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.CorpusShor
open FormalRV.QParamSpec.CorpusArithCuccaro
open FormalRV.BQAlgo

/-! ## §1 THE FILE, AS A PARSE -/

prog_env mmGadgets from "FormalRV/Arithmetic/ModMult/modmult.prog"
qparmspec_defs mmDefs from "FormalRV/Arithmetic/ModMult/modmult.prog"

qparmspec_def mmQubitSwapReq from
  "FormalRV/Arithmetic/ModMult/modmult.prog" for "mmQubitSwap"

/-- ⚠ ANTI-DRIFT: 5 own gadgets plus the 23 read through `use ../Cuccaro/cuccaro.prog`.
    A gadget added on either side breaks the build HERE rather than silently changing a row. -/
theorem mmGadgets_count : mmGadgets.length = 28 := rfl

theorem mmQubitSwapReq_present :
    (mmQubitSwapReq.assumes.isSome && mmQubitSwapReq.ensures.isSome) = true := rfl

/-! ## §2 `mmQubitSwap` — THE THREE-CNOT SWAP, and its action is §S's `swapAct`

★ The `.prog` writes `CX(x,y) ; CX(y,x) ; CX(x,y)`, which is the textbook swap.  §S already has
`swapAct` (the assignment) and `swapCell_basis` (the `c_eval` fact) — this section supplies the
`Gate.applyNat` form that §12c needs, and nothing else. -/

def mmSwapG (x y : Nat) : Gate :=
  Gate.seq (Gate.CX x y) (Gate.seq (Gate.CX y x) (Gate.CX x y))

theorem mmQubitSwap_lower (dim x y : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt mmGadgets [] 2 env
        (Circ.call "mmQubitSwap" [GExpr.lit x, GExpr.lit y] MapExpr.idM)).toBaseCom
          [] dim venv 0
      = some (gateCom dim (mmSwapG x y)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := mmGadgets) (aenv := []) (f := 1) (env := env)
        (n := "mmQubitSwap") rfl [GExpr.lit x, GExpr.lit y] rfl]
  exact congrArg some (by simp only [Nat.zero_add]; rfl)

/-- ★★★★★ **THE PARSE OF `mmQubitSwap` ACTS AS §S's `swapAct`.**
⚠ `x ≠ y` is REQUIRED and the spec supplies it.  At `x = y` the three CNOTs are self-loops and the
gate is not a swap at all — the same `CX(q,q)` degeneracy that `gidLast` had at `i = 0`. -/
theorem mmSwapG_applyNat (x y : Nat) (hne : x ≠ y) (f : BasisFn) :
    Gate.applyNat (mmSwapG x y) f = swapAct x y f := by
  funext w
  -- `applyNat (CX c t) f = update f t (xor (f t) (f c))` (`Arithmetic/Correctness.lean:193`),
  -- and `update` is an `if … = …`, so after unfolding everything is a nest of decidable `if`s.
  -- ⚠ HAND-DRIVING THE `if`s DOES NOT WORK: `simp only [update]` rewrites `w = w` to `True` but
  --   leaves `if True then …`, so every `if_pos rfl` written against it fails to match.  The
  --   three-wire case split plus `simp_all` is what closes it; the residue is one `Bool` identity,
  --   `f x ^^ (f y ^^ f x) = f y`, which the `cases` tail discharges.
  simp only [mmSwapG, Gate.applyNat, update, swapAct]
  by_cases hwx : w = x <;> by_cases hwy : w = y <;> simp_all <;>
    cases f x <;> cases f y <;> simp_all

/-- ⚠⚠ ANTI-VACUITY: the swap COMPUTES and actually EXCHANGES — a witness where both wires held
    the same bit would be met by the identity and would prove nothing. -/
theorem mmSwapG_applyNat_is_satisfiable :
    Gate.applyNat (mmSwapG 0 1) (fun k => k == 0) 0 = false
    ∧ Gate.applyNat (mmSwapG 0 1) (fun k => k == 0) 1 = true := by
  constructor <;> rw [mmSwapG_applyNat 0 1 (by decide)] <;> rfl

/-! ## §3 `mmSwapAccMult` — THE SWAP FOLD, which is §S's whole reason for existing

★★ The loop is `for 0 ≤ k < bits: mmQubitSwap(2*k + 3, 2*bits + 3 + k)` — a STRIDED map paired
with a CONTIGUOUS one, exactly the case §S's banner names.  So the shape is §12b′'s `ascGate` and
the action is §S's `swapFold`, and this section is only the join between them.

⚠ THE TWO MAPS ARE DISJOINT BY ARITHMETIC, and that is what `mmSwapG_applyNat` needs at every
cell: for `r < bits`, `2*r + 3 ≤ 2*bits + 1 < 2*bits + 3 ≤ 2*bits + 3 + r`.  At `r = bits` it would
FAIL — `2*bits + 3` is exactly `wb 0` — so the bound is not slack. -/

abbrev mmAccW (k : Nat) : Nat := 2*k + 3
abbrev mmMulW (bits k : Nat) : Nat := 2*bits + 3 + k

def mmSwapAccMultG (bits : Nat) : Gate :=
  ascGate (fun k => mmSwapG (mmAccW k) (mmMulW bits k)) bits

/-- ★★★★★ **THE PARSE OF THE LOOP ACTS AS §S's `swapFold`.**

⚠ Stated over ARBITRARY `wa`/`wb` rather than the two concrete maps: the induction shrinks the
LOOP COUNT while `bits` — which `mmMulW` closes over — must stay FIXED.  Specialising first would
have made the induction hypothesis mention `mmMulW (m+1)` where the goal has `mmMulW bits`. -/
theorem applyNat_ascGate_swapFold (wa wb : Nat → Nat) :
    ∀ (n : Nat), (∀ r, r < n → wa r ≠ wb r) → ∀ (f : BasisFn),
      Gate.applyNat (ascGate (fun k => mmSwapG (wa k) (wb k)) n) f = swapFold wa wb n f := by
  intro n
  induction n with
  | zero => intro _ f; rfl
  | succ m ih =>
      intro hne f
      show Gate.applyNat (mmSwapG (wa m) (wb m))
        (Gate.applyNat (ascGate (fun k => mmSwapG (wa k) (wb k)) m) f) = _
      rw [ih (fun r hr => hne r (by omega)) f,
          mmSwapG_applyNat (wa m) (wb m) (hne m (by omega)), swapFold_succ]

theorem mmSwapAccMultG_applyNat (bits : Nat) (f : BasisFn) :
    Gate.applyNat (mmSwapAccMultG bits) f
      = swapFold mmAccW (mmMulW bits) bits f :=
  applyNat_ascGate_swapFold _ _ bits (fun r hr => by
    show 2*r + 3 ≠ 2*bits + 3 + r
    omega) f

/-- ⚠ THE CELL NEEDS ITS OWN LOWERING, at the body's ACTUAL argument shape.  `mmQubitSwap_lower`
is stated over `GExpr.lit`s, but a loop body passes EXPRESSIONS (`2*k + 3`, `2*bits + 3 + k`) that
`elabAt` literalises only as it makes the call — so the `lit` form does not apply inside the loop
and this is the version `toBaseCom_unrollAsc_gate` can consume. -/
theorem mmSwapCell_lower (dim bits k : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt mmGadgets [] 3 (("k", k) :: env)
        (Circ.call "mmQubitSwap"
          [GExpr.add (GExpr.mul (GExpr.lit 2) (GExpr.var "k")) (GExpr.lit 3),
           GExpr.add (GExpr.add (GExpr.mul (GExpr.lit 2) (GExpr.lit bits)) (GExpr.lit 3))
             (GExpr.var "k")]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (mmSwapG (mmAccW k) (mmMulW bits k))) := by
  rw [FormalRV.QParam.elab_call_idM (genv := mmGadgets) (aenv := []) (f := 2)
        (env := (("k", k) :: env)) (n := "mmQubitSwap") rfl
        [GExpr.add (GExpr.mul (GExpr.lit 2) (GExpr.var "k")) (GExpr.lit 3),
         GExpr.add (GExpr.add (GExpr.mul (GExpr.lit 2) (GExpr.lit bits)) (GExpr.lit 3))
           (GExpr.var "k")] rfl]
  -- ⚠⚠ THE FUEL MUST BE A NUMERAL.  Stated at `F+3` this does NOT close: `elabAt` recurses on the
  --   fuel, so under a variable it unfolds a few steps and STICKS — the same wall
  --   `gidAdder_env_agrees_at17` hit.  Every lowering in this file is therefore at a numeral.
  exact congrArg some (by simp only [Nat.zero_add]; rfl)

/-- ★★ the loop, LOWERED — §12b′'s `toBaseCom_unrollAsc_gate` over the swap cell. -/
theorem mmSwapAccMult_lower (dim bits : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt mmGadgets [] 5 env
        (Circ.call "mmSwapAccMult" [GExpr.lit bits] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (mmSwapAccMultG bits)) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt mmGadgets [] 3 (("k", 0+k) :: env)
            (Circ.call "mmQubitSwap"
              [GExpr.add (GExpr.mul (GExpr.lit 2) (GExpr.var "k")) (GExpr.lit 3),
               GExpr.add (GExpr.add (GExpr.mul (GExpr.lit 2) (GExpr.lit bits)) (GExpr.lit 3))
                 (GExpr.var "k")]
              MapExpr.idM)) bits).toBaseCom [] dim venv 0 = _
  exact toBaseCom_unrollAsc_gate [] venv 0 _ (fun k => mmSwapG (mmAccW k) (mmMulW bits k))
    (fun k => by
      rw [Nat.zero_add]
      exact mmSwapCell_lower dim bits k env venv) bits

/-- ⚠⚠ ANTI-VACUITY: the fold actually MOVES data at `bits = 2` — wire 3 ends up holding what wire
    7 held.  A `bits = 0` witness would be the identity and would prove nothing. -/
theorem mmSwapAccMultG_applyNat_is_satisfiable :
    Gate.applyNat (mmSwapAccMultG 2) (fun k => k == 7) 3 = true := by
  rw [mmSwapAccMultG_applyNat 2 _]
  have h := (swapFold_at mmAccW (mmMulW 2) (fun k => k == 7) 2
    (fun i j hi hj h => by simp only [mmAccW] at h; omega)
    (fun i j hi hj h => by simp only [mmMulW] at h; omega)
    (fun i j hi hj => by show 2*i + 3 ≠ 2*2 + 3 + j; omega) 2 (le_refl _) 0 (by omega)).1
  simpa using h

/-! ## §4 `mmStep` — and the ENVIRONMENT question again

⚠⚠ `mmGadgets` IS NOT `ccGadgets`.  Every Cuccaro lowering is stated over `ccGadgets`; this file
parses `mmGadgets` (5 own + the 23 read through `use ../Cuccaro/cuccaro.prog`), and `elabAt` recurses
with the WHOLE list, so `ccCtrlModAddConst_lower` does not transfer for free.  Same question
`gidAdder_env_agrees_at17` settled on the Gidney side, and the same answer: `rfl`-TRUE at a
CONCRETE fuel, NOT provable under a variable, because `elabAt` recurses on the fuel. -/

theorem ccCtrlModAddConst_env_agrees_at19 (bits B N C ctl flag : Nat)
    (env : List (String × Nat)) :
    FormalRV.QParam.elabAt mmGadgets [] 19 env
        (Circ.call "ccCtrlModAddConst"
          [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit C, GExpr.lit ctl, GExpr.lit flag]
          MapExpr.idM)
      = FormalRV.QParam.elabAt ccGadgets [] 19 env
        (Circ.call "ccCtrlModAddConst"
          [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit C, GExpr.lit ctl, GExpr.lit flag]
          MapExpr.idM) := rfl

/-- ★ `mmStep` fixes the Cuccaro register at `base = 2` and the flag at wire `1`, and puts the
    control on the multiplier qubit `2*bits + 3 + j`.  The constant is `(a * 2^j) % N` — the
    argument that can be ZERO, which is why `ccCtrlModAddConst`'s guard exists. -/
def mmStepG (bits N a j : Nat) : Gate :=
  ccCtrlModAddConstG bits 2 N ((a * 2^j) % N) (2*bits + 3 + j) 1

theorem mmStep_lower (dim bits N a j : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt mmGadgets [] 20 env
        (Circ.call "mmStep" [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit j]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (mmStepG bits N a j)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := mmGadgets) (aenv := []) (f := 19) (env := env)
        (n := "mmStep") rfl
        [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit j] rfl]
  show (FormalRV.QParam.elabAt mmGadgets [] 19 env
      (Circ.call "ccCtrlModAddConst"
        [GExpr.lit bits, GExpr.lit 2, GExpr.lit N, GExpr.lit ((a * 2^j) % N),
         GExpr.lit (2*bits + 3 + j), GExpr.lit 1] MapExpr.idM)).toBaseCom [] dim venv 0 = _
  rw [ccCtrlModAddConst_env_agrees_at19]
  exact ccCtrlModAddConst_lower dim bits 2 N ((a * 2^j) % N) (2*bits + 3 + j) 1 0 env venv

/-! ## §5 `mmConstGate` — the loop over `mmStep`

★ One `for` over `mmStep`, so §12b′'s `ascGate` again and ONE cell fuel serves every iteration —
unlike a straight-line body, where each position needs its own.  Outer 22 ⇒ call 1 + `for` 1 ⇒
cells at 20, exactly `mmStep_lower`'s fuel. -/

def mmConstGateG (bits N a : Nat) : Gate := ascGate (fun j => mmStepG bits N a j) bits

theorem mmConstGate_lower (dim bits N a : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt mmGadgets [] 22 env
        (Circ.call "mmConstGate" [GExpr.lit bits, GExpr.lit N, GExpr.lit a]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (mmConstGateG bits N a)) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt mmGadgets [] 20 (("j", 0+k) :: env)
            (Circ.call "mmStep"
              [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.var "j"]
              MapExpr.idM)) bits).toBaseCom [] dim venv 0 = _
  exact toBaseCom_unrollAsc_gate [] venv 0 _ (fun j => mmStepG bits N a j)
    (fun k => by
      rw [Nat.zero_add]
      exact mmStep_lower dim bits N a k _ venv) bits

/-! ## §6 `mmInPlace` — ✅ **THE LOWERING IS PROVED.  THE FUEL WALL IS GONE.**

★ THE MATHEMATICS IS THE POINT OF THE FILE: multiply-accumulate by `a`, swap accumulator and
multiplier, then multiply-accumulate by `(N - ainv) % N` — which UNDOES the multiplier register
because `a * ainv ≡ 1 (mod N)`.  That is why the spec's `requires` carries `(a * ainv) % N = 1`;
without it the third statement subtracts the wrong multiple and the block leaks.

⚠⚠ **A CORRECTION, LEFT VISIBLE BECAUSE THE MISTAKE BLOCKED A ROW FOR A WHOLE SESSION.**  This
section used to read *"the lowering is BLOCKED and the reason is structural, not effort"*, on the
grounds that three statements put the callees at `G-2`, `G-3`, `G-3` while `mmConstGate_lower` is
pinned to the numeral 22 and `mmSwapAccMult_lower` to 5 — and that the rail lemma which would lift
a numeral pin **did not exist and had two FALSE formulations**.

**The diagnosis was right and the conclusion was wrong.**  The lemma is `QParam/Elab.lean` §7b
`elab_ge_of_ground`, added 2026-08-24: *if elaboration has REACHED the ground form at fuel `f`,
every larger fuel gives the literally identical circuit* — with NO hypothesis on the circuit, so
calls, recursion and placements are all in scope.  Both refuted shapes are refuted for the same
reason (a term can be a fixed point at fuel `f` because its subterms got fuel `0`), and both are
killed by the same repair: hypothesise that the RESULT is ground, not that the SOURCE is simple.

★★ **TWO ROUTES TO THE HYPOTHESIS, AND THE CHOICE IS FORCED BY THE GADGET, NOT BY TASTE:**

* **COMPOSITE** — `elab_ge_of_groundAfter` with §7b′'s certificate, discharged by `rfl` *at
  symbolic `bits`, `N`, `a`*.  `groundAfter` never evaluates an index, a loop bound or a predicate,
  so a symbolic trip count cannot stall it.  `mmConstGate_lower_ge` is two lines.
* **LEAF** — `mmSwapAccMult`'s cell is `mmQubitSwap`, whose params ARE its wire indices, so
  `substE` grounds it the moment it is inlined (measured: ground at fuel **1**).  `groundAfter` is
  deliberately blind to substitution and only certifies it at 6, so this one takes the direct
  `isGround` route through §6's `isGround_unrollAsc`.  Sound-but-incomplete, by design.

MEASURED ground fuels for this file: `mmQubitSwap` 1, `mmSwapAccMult` 3, `mmStep` 16,
`mmConstGate` 18, `mmInPlace` 21 — so every pin already written here (5, 20, 22) was ALREADY above
its ground fuel.  Nothing had to be re-pinned; only lifted. -/

def mmInPlaceG (bits N a ainv : Nat) : Gate :=
  Gate.seq (mmConstGateG bits N a)
    (Gate.seq (mmSwapAccMultG bits) (mmConstGateG bits N ((N - ainv) % N)))

/-- ⚠ ANTI-VACUITY for the definition: `mmInPlaceG` is NOT a fold of `Gate.I` — at `bits = 1` its
    middle factor already moves data (wire 3 takes what wire 5 held), so the composition below is
    about a real three-part tree. -/
theorem mmInPlaceG_middle_is_not_trivial :
    Gate.applyNat (mmSwapAccMultG 1) (fun k => k == 5) 3 = true := by
  rw [mmSwapAccMultG_applyNat 1 _]
  have h := (swapFold_at mmAccW (mmMulW 1) (fun k => k == 5) 1
    (fun i j hi hj h => by simp only [mmAccW] at h; omega)
    (fun i j hi hj h => by simp only [mmMulW] at h; omega)
    (fun i j hi hj => by show 2*i + 3 ≠ 2*1 + 3 + j; omega) 1 (le_refl _) 0 (by omega)).1
  simpa using h

/-! ### §6a THE TWO FUEL LIFTS -/

/-- **THE LEAF ROUTE.**  `groundAfter` cannot certify this (it is substitution-blind and the cell's
    wire indices arrive BY substitution), so groundness is proved directly: §6's
    `isGround_unrollAsc` over a cell that is ground by `rfl` because `elab_call_idM` literalises
    every argument before substituting it. -/
theorem mmSwapAccMult_ground_at5 (bits : Nat) (env : List (String × Nat)) :
    FormalRV.QParam.isGround (FormalRV.QParam.elabAt mmGadgets [] 5 env
        (Circ.call "mmSwapAccMult" [GExpr.lit bits] MapExpr.idM)) = true := by
  show FormalRV.QParam.isGround (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt mmGadgets [] 3 (("k", 0+k) :: env)
            (Circ.call "mmQubitSwap"
              [GExpr.add (GExpr.mul (GExpr.lit 2) (GExpr.var "k")) (GExpr.lit 3),
               GExpr.add (GExpr.add (GExpr.mul (GExpr.lit 2) (GExpr.lit bits)) (GExpr.lit 3))
                 (GExpr.var "k")]
              MapExpr.idM)) bits) = true
  exact FormalRV.QParam.isGround_unrollAsc (fun k => rfl) bits

theorem mmSwapAccMult_lower_ge (dim bits F : Nat) (hF : 5 ≤ F)
    (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt mmGadgets [] F env
        (Circ.call "mmSwapAccMult" [GExpr.lit bits] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (mmSwapAccMultG bits)) := by
  rw [FormalRV.QParam.elab_ge_of_ground mmGadgets [] 5 _ env
        (mmSwapAccMult_ground_at5 bits env) F hF]
  exact mmSwapAccMult_lower dim bits env venv

/-- ★★★ **THE COMPOSITE ROUTE, AND THE `rfl` IS THE POINT.**  `bits`, `N` and `a` are VARIABLES
    here.  `isGround` could not be decided at this statement — `elabAt` leaves
    `unrollAsc … (bits - 0)`, a fold over `List.range` of a stuck term — but `groundAfter` walks the
    gadget graph only, so it never meets the stuck term. -/
theorem mmConstGate_lower_ge (dim bits N a F : Nat) (hF : 22 ≤ F)
    (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt mmGadgets [] F env
        (Circ.call "mmConstGate" [GExpr.lit bits, GExpr.lit N, GExpr.lit a]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (mmConstGateG bits N a)) := by
  rw [FormalRV.QParam.elab_ge_of_groundAfter mmGadgets [] 22 env _ rfl hF]
  exact mmConstGate_lower dim bits N a env venv

/-! ### §6b THE ROW THAT WAS OWED

★ Outer 25 ⇒ call 1 + outer seq 1 ⇒ s₁ at 23; inner seq 1 ⇒ s₂, s₃ at 22.  So the two
`mmConstGate` calls land at 23 and 22 — the DIFFERENT depths that were the whole obstruction — and
s₃ lands exactly on `mmConstGate_lower`'s own pin, needing no lift at all.

⚠ The third argument is written `GExpr.lit ((N - ainv) % N)` although the parse carries the
UNEVALUATED `mod (sub (var N) (var ainv)) (var N)`.  That is sound and is this file's idiom
(`mmStep_lower` does the same): `elab_call_idM` maps every argument through
`fun e => .lit (e.eval env aenv)` BEFORE substituting, so the two forms agree after one unfolding.
It is a `show`, so the kernel checks it. -/

theorem mmInPlace_lower (dim bits N a ainv : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt mmGadgets [] 25 env
        (Circ.call "mmInPlace" [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (mmInPlaceG bits N a ainv)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := mmGadgets) (aenv := []) (f := 24) (env := env)
        (n := "mmInPlace") rfl
        [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv] rfl]
  show ((FormalRV.QParam.elabAt mmGadgets [] 23 env
            (Circ.call "mmConstGate" [GExpr.lit bits, GExpr.lit N, GExpr.lit a] MapExpr.idM))
        ⨾ ((FormalRV.QParam.elabAt mmGadgets [] 22 env
              (Circ.call "mmSwapAccMult" [GExpr.lit bits] MapExpr.idM))
           ⨾ (FormalRV.QParam.elabAt mmGadgets [] 22 env
              (Circ.call "mmConstGate"
                [GExpr.lit bits, GExpr.lit N, GExpr.lit ((N - ainv) % N)]
                MapExpr.idM)))).toBaseCom [] dim venv 0 = _
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (mmConstGate_lower_ge dim bits N a 23 (by omega) env venv)
    (toBaseCom_seq [] venv 0 _ _ _ _
      (mmSwapAccMult_lower_ge dim bits 22 (by omega) env venv)
      (mmConstGate_lower dim bits N ((N - ainv) % N) env venv))

/-! ## §6c ⚠⚠⚠ **WHAT `mmInPlace_lower` DOES *NOT* SAY — THE CHAIN IS NOT PINNED TO `Arithmetic/`**

★ Found while trying to make the ledger count this row, and it is the reason it still does not.

`mmInPlace_lower` pins the parse to **`mmInPlaceG`**, a gate DEFINED IN THIS FILE.  `PROGS.md`'s
gadget table reads `mmInPlace` ↦ `modmult_inplace_candidate` (`ModMultDef.lean:72`) without
qualification, and the two definitions look identical — same three factors, same order.  **They are
not equal as terms, and the witnesses below prove it**, at `bits = 2, N = 3, a = 1, ainv = 1`, where
every constant the chain sees (`1, 2, 2, 2, 1`) is NONZERO so the `if C = 0 then Gate.I` guard
cannot make the two sides agree trivially.

⚠ **MY FIRST WITNESS WAS `1 1 1 1` AND IT WAS VACUOUS** — there `(a * 2^j) % N = 0`, both sides
collapse to `Gate.I`, and `decide` reported the disequality FALSE.  The guard is exactly the
degeneracy an anti-vacuity witness has to dodge.

★★ **THE DIVERGENCE IS A SINGLE RE-ASSOCIATION, AND IT IS IN THE CUCCARO FILE, NOT HERE.**
`ccCompareConstG` (`CorpusArithCuccaro:705`) is `seq (compareConstForwardGate) (seq CX (seq
majChainInv prepConstRead))` — four factors whose head is itself `seq prep majChain`
(`CuccaroCompare.lean:102`) — while the legacy `sqir_style_compareConst_candidate`
(`CuccaroSQIRStyle.lean:257`) is the same five factors nested to the RIGHT throughout.  Same
circuit, different tree.  It propagates: `ccCtrlModAddConstG` → `mmStepG` → `mmConstGateG` →
`mmInPlaceG`.

★ THE OTHER THREE LINKS ARE FINE — `ccCtrlCompareConstG` and `mmSwapG` are term-equal to their
legacy defs by `rfl` (proved below, and stated here because nothing in the tree stated them), and
`ccCondAddG_eq` already exists.  So exactly ONE re-association blocks the whole chain.

⚠⚠ **CONSEQUENCE FOR THE SPEC HALF, WHICH IS THE POINT.**  `modmult_inplace_candidate_state_eq`
(`InverseAndInPlace.lean:87`) is stated about `modmult_inplace_candidate`, so it CANNOT be quoted
for `mmInPlaceG` through a `gateCom` equality — the equality does not exist.  The route is an
`applyNat`-level bridge, where associativity vanishes, exactly as
`CorpusArithGidney` §2b records for the three `RippleCarryAdder` cascades.  **This is the same
class of obstruction, newly found on the Cuccaro side.** -/

theorem ccCtrlCompareConstG_eq (bits B C ctl flag : Nat) :
    ccCtrlCompareConstG bits B C ctl flag = sqir_controlledCompareConst bits B C ctl flag := rfl

theorem mmSwapG_eq (x y : Nat) : mmSwapG x y = qubit_swap x y := rfl

/-- ⚠ **THE RE-ASSOCIATION, REFUTED AT A WITNESS** rather than asserted from reading the two
    definitions. `rfl` also fails at symbolic parameters, but a failed tactic is not a theorem —
    this is. -/
theorem ccCompareConstG_ne_legacy :
    ccCompareConstG 1 0 1 5 ≠ sqir_style_compareConst_candidate 1 0 1 5 := by decide

theorem mmStepG_ne_legacy : mmStepG 2 3 1 0 ≠ modmult_step_gate 2 3 1 0 := by decide

theorem mmConstGateG_ne_legacy : mmConstGateG 2 3 1 ≠ modmult_const_gate 2 3 1 := by decide

/-- ★ THE ONE THAT DECIDES WHETHER THIS ROW COUNTS. -/
theorem mmInPlaceG_ne_legacy :
    mmInPlaceG 2 3 1 1 ≠ modmult_inplace_candidate 2 3 1 1 := by decide

/-- ⚠ ANTI-VACUITY FOR THE WITNESS ITSELF: at these parameters every constant the chain branches on
    is nonzero, so none of the four disequalities above is about a pair of `Gate.I`s. -/
theorem mmInPlaceG_ne_legacy_witness_is_not_degenerate :
    ((1 * 2^0) % 3, (1 * 2^1) % 3, ((3 - 1) % 3 * 2^0) % 3, ((3 - 1) % 3 * 2^1) % 3)
      = (1, 2, 2, 1) := rfl

end FormalRV.QParamSpec.CorpusArithModMult
