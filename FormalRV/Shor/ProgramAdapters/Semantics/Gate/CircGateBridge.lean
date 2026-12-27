import FormalRV.QParam.GateLang
import FormalRV.Arithmetic.GateShift
import FormalRV.Verifier.ProofGate

/-!
# Action bridge from `Circ` to the reversible `Gate` IR

This module proves `applyNat_eq_toGate`: on the basis-defined, classical-free and control-free
fragment, `Circ.applyNat env c = Gate.applyNat (Circ.toGate env c)` for every circuit and every
parameter tuple, by structural induction over the eighteen constructors. It replaces single-tuple
`#guard` welds, which use the untrusted evaluator, and the `partial def` normaliser `flatC`, which
has no equation lemmas; at the level of actions `seq` association, `skip` versus `Gate.I`, and
`setBit` versus `update` are definitionally irrelevant. It provides the fold rules
`applyNat_foldl_seq` and `applyNat_foldr_seq`, the shift identification `gateShift_eq_shiftGate`,
fixed-body loop rules with arbitrary bounds (`toGate_forRange_fixed`, `toGate_forRangeH_fixed`, with
`lo_normalisation_is_false` recording a refuted variant), and the consumer form
`applyNat_eq_of_toGate_eq`.

## The three hypotheses

- `Circ.basisDefined` rules out `H`, `prim` and an un-inlined `call`, which have no bit-value meaning;
  `Circ.applyNat` returns the input unchanged on them, so without it the theorem would describe a
  silent identity.
- `Circ.classicalFree` rules out `measure` and `cif`: `Circ.applyNat` has no classical register, and
  the semantics for a measured gadget is `Circ.denote`.
- `Circ.ctrlFree` is the one mathematical hypothesis. `Gate.ctrlBy` distributes a control over a
  `Gate.seq` componentwise, whereas `Circ`'s `ctrl` tests the control wire once and then runs the
  body; they agree exactly when the body never writes the control wire. Every Cuccaro chain and QROM
  leaf in the library is control-free outright.

## Scope

`Circ.applyNat` evaluates index expressions at an empty `ArrEnv`, so a gadget reading a lookup table
is inside the statement but outside its usefulness: both sides read the table as `0`. With
`Circ.classicalFree` this excludes every GE2021 gadget from the QROM upward (`unaryQROMSeg` has a table
read and a measured reset). What it covers is the pure-arithmetic core: the Cuccaro MAJ/UMA chains,
`cuccaroAdder`, `copyWindowTo`, `cxCascade`, `powerProduct`, and hence `gRunwayAdd`, the leaf of
GE2021's carry-runway adder.
-/

namespace FormalRV.Shor.ProgramAdapters.CircGateBridge

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework (Gate)
open FormalRV.Arithmetic
open FormalRV.Arithmetic (shiftGate applyNat_shiftGate)

/-! ## §1. Plumbing -/

/-- `GateLang`'s own shift is the arithmetic layer's `shiftGate` (they differ only in the order of
the two summands). -/
theorem gateShift_eq_shiftGate (off : Nat) : ∀ g : Gate, gateShift off g = shiftGate off g := by
  intro g; induction g with
  | I => rfl
  | X _ => simp only [gateShift, shiftGate, Nat.add_comm]
  | CX _ _ => simp only [gateShift, shiftGate, Nat.add_comm]
  | CCX _ _ _ => simp only [gateShift, shiftGate, Nat.add_comm]
  | seq _ _ ih₁ ih₂ => simp only [gateShift, shiftGate, ih₁, ih₂]

/-- `Gate.applyNat` distributes over a LEFT fold of `Gate.seq` — the ACCUMULATE loop shape
(`forRange`, `forRangeDown`). -/
theorem applyNat_foldl_seq (h : Nat → Gate) :
    ∀ (ks : List Nat) (g0 : Gate) (f : Nat → Bool),
      Gate.applyNat (ks.foldl (fun acc k => Gate.seq acc (h k)) g0) f
        = ks.foldl (fun acc k => Gate.applyNat (h k) acc) (Gate.applyNat g0 f) := by
  intro ks
  induction ks with
  | nil => intro g0 f; rfl
  | cons k ks ih => intro g0 f; simpa using! ih (Gate.seq g0 (h k)) f

/-- `Gate.applyNat` distributes over a RIGHT fold of `Gate.seq` — the HEAD-FIRST loop shape
(`forRangeH`).  Note the right-hand side is the SAME left fold as above: the two association shapes
have the same action, which is the whole point. -/
theorem applyNat_foldr_seq (h : Nat → Gate) :
    ∀ (ks : List Nat) (f : Nat → Bool),
      Gate.applyNat (ks.foldr (fun k acc => Gate.seq (h k) acc) Gate.I) f
        = ks.foldl (fun acc k => Gate.applyNat (h k) acc) f := by
  intro ks
  induction ks with
  | nil => intro f; rfl
  | cons k ks ih => intro f; simpa using! ih (Gate.applyNat (h k) f)

/-! ## §2. The bridge -/

/-- **THE BRIDGE.**  On the reversible, control-free fragment, the program language's
basis-state semantics IS the repo `Gate`'s.

This is the statement every weld in `Shor/Program/` was trying to express, obtained as a `Prop`
quantified over ALL parameters rather than as a `#guard` at one tuple — and provable precisely
because it never mentions `flatC`. -/
theorem applyNat_eq_toGate :
    ∀ (c : Circ), c.basisDefined = true → c.classicalFree = true → c.ctrlFree = true →
      ∀ (env : VarEnv), Circ.applyNat env c = Gate.applyNat (Circ.toGate env c) := by
  intro c
  induction c with
  | skip => intro _ _ _ _; rfl
  | X q => intro _ _ _ _; rfl
  | CX a b => intro _ _ _ _; rfl
  | CCX a b c => intro _ _ _ _; rfl
  | H q => intro hb _ _ _; simp [Circ.basisDefined] at hb
  | Rz q k => intro _ _ _ _; rfl
  | measure q c => intro _ hc _ _; simp [Circ.classicalFree] at hc
  | cif c b _ => intro _ hc _ _; simp [Circ.classicalFree] at hc
  | cifPar _ _ _ _ _ _ => intro _ hc _ _; simp [Circ.classicalFree] at hc
  | prim n args => intro hb _ _ _; simp [Circ.basisDefined] at hb
  | call n args => intro hb _ _ _; simp [Circ.basisDefined] at hb
  | ctrl c b _ => intro _ _ hf _; simp [Circ.ctrlFree] at hf
  | embed o b ih =>
      intro hb hc hf env
      funext f i
      show (if o.eval env ≤ i then Circ.applyNat env b (fun j => f (j + o.eval env)) (i - o.eval env)
              else f i)
             = Gate.applyNat (gateShift (o.eval env) (Circ.toGate env b)) f i
      rw [gateShift_eq_shiftGate, applyNat_shiftGate, congrFun (ih hb hc hf env)]
  | ite p a b iha ihb =>
      intro hb hc hf env
      simp only [Circ.basisDefined, Circ.classicalFree, Circ.ctrlFree, Bool.and_eq_true]
        at hb hc hf
      by_cases h : p.eval env = true
      · have hL : Circ.applyNat env (.ite p a b) = Circ.applyNat env a := by
          funext f; show (if p.eval env then _ else _) = _; rw [ite_eq_left h]
        have hR : Circ.toGate env (.ite p a b) = Circ.toGate env a := by
          show (if p.eval env then _ else _) = _; rw [ite_eq_left h]
        rw [hL, hR]; exact iha hb.1 hc.1 hf.1 env
      · have hL : Circ.applyNat env (.ite p a b) = Circ.applyNat env b := by
          funext f; show (if p.eval env then _ else _) = _; rw [ite_eq_right h]
        have hR : Circ.toGate env (.ite p a b) = Circ.toGate env b := by
          show (if p.eval env then _ else _) = _; rw [ite_eq_right h]
        rw [hL, hR]; exact ihb hb.2 hc.2 hf.2 env
  | seq a b iha ihb =>
      intro hb hc hf env
      simp only [Circ.basisDefined, Circ.classicalFree, Circ.ctrlFree, Bool.and_eq_true]
        at hb hc hf
      funext f
      show Circ.applyNat env b (Circ.applyNat env a f)
             = Gate.applyNat (Circ.toGate env b) (Gate.applyNat (Circ.toGate env a) f)
      rw [← congrFun (iha hb.1 hc.1 hf.1 env) f, ← congrFun (ihb hb.2 hc.2 hf.2 env)]
  | forRange v lo hi b ih =>
      intro hb hc hf env
      funext f
      show (List.range (hi.eval env - lo.eval env)).foldl
              (fun acc k => Circ.applyNat ((v, lo.eval env + k) :: env) b acc) f
            = Gate.applyNat ((List.range (hi.eval env - lo.eval env)).foldl
              (fun acc k => Gate.seq acc (Circ.toGate ((v, lo.eval env + k) :: env) b)) Gate.I) f
      rw [applyNat_foldl_seq]
      have hstep : (fun (acc : Nat → Bool) (k : Nat) =>
                      Circ.applyNat ((v, lo.eval env + k) :: env) b acc)
                 = (fun (acc : Nat → Bool) (k : Nat) =>
                      Gate.applyNat (Circ.toGate ((v, lo.eval env + k) :: env) b) acc) := by
        funext acc k
        exact congrFun (ih hb hc hf ((v, lo.eval env + k) :: env)) acc
      rw [hstep]; rfl
  | forRangeH v lo hi b ih =>
      intro hb hc hf env
      funext f
      show (List.range (hi.eval env - lo.eval env)).foldl
              (fun acc k => Circ.applyNat ((v, lo.eval env + k) :: env) b acc) f
            = Gate.applyNat ((List.range (hi.eval env - lo.eval env)).foldr
              (fun k acc => Gate.seq (Circ.toGate ((v, lo.eval env + k) :: env) b) acc) Gate.I) f
      rw [applyNat_foldr_seq]
      have hstep : (fun (acc : Nat → Bool) (k : Nat) =>
                      Circ.applyNat ((v, lo.eval env + k) :: env) b acc)
                 = (fun (acc : Nat → Bool) (k : Nat) =>
                      Gate.applyNat (Circ.toGate ((v, lo.eval env + k) :: env) b) acc) := by
        funext acc k
        exact congrFun (ih hb hc hf ((v, lo.eval env + k) :: env)) acc
      rw [hstep]
  | forRangeDown v hi b ih =>
      intro hb hc hf env
      funext f
      show ((List.range (hi.eval env)).reverse).foldl
              (fun acc k => Circ.applyNat ((v, k) :: env) b acc) f
            = Gate.applyNat (((List.range (hi.eval env)).reverse).foldl
              (fun acc k => Gate.seq acc (Circ.toGate ((v, k) :: env) b)) Gate.I) f
      rw [applyNat_foldl_seq]
      have hstep : (fun (acc : Nat → Bool) (k : Nat) => Circ.applyNat ((v, k) :: env) b acc)
                 = (fun (acc : Nat → Bool) (k : Nat) =>
                      Gate.applyNat (Circ.toGate ((v, k) :: env) b) acc) := by
        funext acc k
        exact congrFun (ih hb hc hf ((v, k) :: env)) acc
      rw [hstep]; rfl

/-! ## §2b. Loop rules for a fixed body — what a gadget library actually needs

`ProgramAdapters.Equiv`'s loop rules take the body as `bodyOf : Nat → Circ` and demand the body
equation for EVERY base `q`.  A gadget library cannot supply that: its loop body is ONE fixed term
whose base is whatever expression the caller passed.  These are the same inductions with the body
fixed and the base supplied once — the form `cuccaroMajChain` and `gRunwayAdd` have.

They also accept NON-LITERAL bounds.  `Equiv.toGate_forRangeH` requires `.lit n`, but a program's
loop bound is an expression (`gRunwayAdd`'s is `(bits + gSep - 1) / gSep`), so the literal-only form
does not apply to the shipped object at all. -/

/-- Loop BOUNDS normalise to literals: `toGate` only ever uses `hi.eval env`.

Only `hi`.  `lo` must be left alone — the loop binder is `lo.eval env + k`, so rewriting `lo` to
`.lit 0` changes the circuit.  `lo_normalisation_is_false` below is the counterexample, kept as a
theorem so the mistake cannot be re-proposed. -/
theorem toGate_forRangeH_hi (env : VarEnv) (v : String) (lo hi : GExpr) (b : Circ) :
    Circ.toGate env (.forRangeH v lo hi b)
      = Circ.toGate env (.forRangeH v lo (.lit (hi.eval env)) b) := rfl

theorem toGate_forRange_hi (env : VarEnv) (v : String) (lo hi : GExpr) (b : Circ) :
    Circ.toGate env (.forRange v lo hi b)
      = Circ.toGate env (.forRange v lo (.lit (hi.eval env)) b) := rfl

theorem toGate_forRangeDown_hi (env : VarEnv) (v : String) (hi : GExpr) (b : Circ) :
    Circ.toGate env (.forRangeDown v hi b)
      = Circ.toGate env (.forRangeDown v (.lit (hi.eval env)) b) := rfl

/-- **The `lo`-normalisation is FALSE** — machine-checked, so it stays refuted.  At
`lo = 1, hi = 2` the binder is `k := 1`; at `lo = 0, hi = 1` it is `k := 0`. -/
theorem lo_normalisation_is_false :
    Circ.toGate [] (.forRangeH "k" (.lit 1) (.lit 2) (.X (.var "k")))
      ≠ Circ.toGate [] (.forRangeH "k" (.lit 0) (.lit 1) (.X (.var "k"))) := by decide

/-- The head-first fold core, extracted from `Equiv.toGate_forRangeH`'s induction so it can be
reused with a fixed body.  Mirror of `Equiv.foldr_range_stride2_desc`. -/
theorem foldr_range_stride2_head (cell : Nat → Gate) (rec : Nat → Nat → Gate)
    (h0 : ∀ q, rec 0 q = Gate.I)
    (hS : ∀ n q, rec (n+1) q = Gate.seq (cell q) (rec n (q+2))) :
    ∀ n q, (List.range n).foldr (fun k acc => Gate.seq (cell (q + 2*k)) acc) Gate.I = rec n q := by
  intro n
  induction n with
  | zero => intro q; rw [h0]; rfl
  | succ m ih =>
      intro q
      rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map, hS]
      have e1 : (fun (j : Nat) (acc : Gate) => Gate.seq (cell (q + 2 * (j+1))) acc)
              = (fun (j : Nat) (acc : Gate) => Gate.seq (cell ((q+2) + 2*j)) acc) := by
        funext j acc
        have hq : q + 2 * (j+1) = (q+2) + 2*j := by omega
        rw [hq]
      show Gate.seq (cell (q + 2*0)) ((List.range m).foldr
              (fun (j : Nat) (acc : Gate) => Gate.seq (cell (q + 2 * (j+1))) acc) Gate.I) = _
      rw [e1, ih (q+2)]
      norm_num

/-- **Head-first loop rule, fixed body, arbitrary bounds.**  This is the form the Cuccaro MAJ chain
needs: one body term, one base, and a bound that is an expression rather than a literal. -/
theorem toGate_forRangeH_fixed (env : VarEnv) (v : String) (lo hi : GExpr) (b : Circ)
    (rec : Nat → Nat → Gate) (cell : Nat → Gate) (q : Nat)
    (h0 : ∀ q, rec 0 q = Gate.I)
    (hS : ∀ n p, rec (n+1) p = Gate.seq (cell p) (rec n (p+2)))
    (hbody : ∀ k, Circ.toGate ((v, lo.eval env + k) :: env) b = cell (q + 2*k)) :
    Circ.toGate env (.forRangeH v lo hi b) = rec (hi.eval env - lo.eval env) q := by
  show (List.range _).foldr
        (fun k acc => Gate.seq (Circ.toGate ((v, lo.eval env + k) :: env) b) acc) Gate.I = _
  have hf : (fun (k : Nat) (acc : Gate) =>
              Gate.seq (Circ.toGate ((v, lo.eval env + k) :: env) b) acc)
          = (fun (k : Nat) (acc : Gate) => Gate.seq (cell (q + 2*k)) acc) := by
    funext k acc; rw [hbody k]
  rw [hf]
  exact foldr_range_stride2_head cell rec h0 hS _ q

/-- **Accumulate loop rule, fixed body, arbitrary bounds** — the OUTER loop shape.  `gRunwayAdd`'s
piece loop is exactly this, and `RunwayAdderFunctional.KSegment.runwayAddK` is exactly the `rec` it
wants (`rec 0 = I`, `rec (k+1) = seq (rec k) (cell k)`), with `h0`/`hS` by `rfl`. -/
theorem toGate_forRange_fixed (env : VarEnv) (v : String) (lo hi : GExpr) (b : Circ)
    (rec : Nat → Gate) (cell : Nat → Gate)
    (h0 : rec 0 = Gate.I)
    (hS : ∀ n, rec (n+1) = Gate.seq (rec n) (cell n))
    (hbody : ∀ k, Circ.toGate ((v, lo.eval env + k) :: env) b = cell k) :
    Circ.toGate env (.forRange v lo hi b) = rec (hi.eval env - lo.eval env) := by
  show (List.range _).foldl
        (fun acc k => Gate.seq acc (Circ.toGate ((v, lo.eval env + k) :: env) b)) Gate.I = _
  have hf : (fun (acc : Gate) (k : Nat) =>
              Gate.seq acc (Circ.toGate ((v, lo.eval env + k) :: env) b))
          = (fun (acc : Gate) (k : Nat) => Gate.seq acc (cell k)) := by
    funext acc k; rw [hbody k]
  rw [hf]
  have key : ∀ (n : Nat), (List.range n).foldl (fun acc k => Gate.seq acc (cell k)) Gate.I
      = rec n := by
    intro n
    induction n with
    | zero => rw [h0]; rfl
    | succ m ih => rw [List.range_succ, List.foldl_append, ih, hS]; rfl
  exact key _

/-! ## §3. The forms a consumer actually wants

`ProgramAdapters.Equiv.Represents env c g` is `∀ f, Circ.applyNat env c f = Gate.applyNat g f`,
which is exactly the `hact` hypothesis of `AdderContract.functionalCorrect_transport` and of
`Contract.SameAction`.  §2 delivers it for any term-level lowering theorem. -/

/-- **Term-level lowering ⟹ action agreement.**  Feed this any `Circ.toGate` equation — e.g.
`ProgramAdapters.Equiv.adder_toGate` — and it returns the pointwise agreement that
`Contract.SameAction` and `AdderContract.functionalCorrect_transport` consume. -/
theorem applyNat_eq_of_toGate_eq {env : VarEnv} {c : Circ} {g : Gate}
    (hb : c.basisDefined = true) (hc : c.classicalFree = true) (hf : c.ctrlFree = true)
    (hg : Circ.toGate env c = g) :
    ∀ f, Circ.applyNat env c f = Gate.applyNat g f := by
  intro f
  rw [congrFun (applyNat_eq_toGate c hb hc hf env) f, hg]

end FormalRV.Shor.ProgramAdapters.CircGateBridge

-- Axiom-cleanliness gates.  These are the FIRST proof gates anywhere on the `Circ`↔`Gate` seam:
-- `Shor/Program/` carries zero `#verify_clean` (and zero theorems), so until now a `sorry` on this
-- seam would have built green.  A `#guard` cannot be gated — it creates no declaration for
-- `collectAxioms` to inspect — which is exactly why the guards could never have played this role.
#verify_clean FormalRV.Shor.ProgramAdapters.CircGateBridge.gateShift_eq_shiftGate
#verify_clean FormalRV.Shor.ProgramAdapters.CircGateBridge.applyNat_foldl_seq
#verify_clean FormalRV.Shor.ProgramAdapters.CircGateBridge.applyNat_foldr_seq
#verify_clean FormalRV.Shor.ProgramAdapters.CircGateBridge.applyNat_eq_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.CircGateBridge.toGate_forRangeH_hi
#verify_clean FormalRV.Shor.ProgramAdapters.CircGateBridge.lo_normalisation_is_false
#verify_clean FormalRV.Shor.ProgramAdapters.CircGateBridge.foldr_range_stride2_head
#verify_clean FormalRV.Shor.ProgramAdapters.CircGateBridge.toGate_forRangeH_fixed
#verify_clean FormalRV.Shor.ProgramAdapters.CircGateBridge.toGate_forRange_fixed
#verify_clean FormalRV.Shor.ProgramAdapters.CircGateBridge.applyNat_eq_of_toGate_eq
