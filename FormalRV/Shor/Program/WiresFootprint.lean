import FormalRV.QParam.GateLang
import FormalRV.Verifier.ProofGate

/-!
# Parametric `Circ.wires` calculus: footprints without a full traversal

`Circ.wires` is a list-valued fold, and reducing it to a literal does not scale (the GE2021 stage-4
modular exponentiation at `numWinMul = 8` has a 16,800-entry wire list). This module proves the
structural facts that let a footprint claim peel a deep program down to the one leaf touching a
wire: `seq` is an append (`Circ.wires_seq`), a `forRange` is the union over its index
(`Circ.mem_wires_forRange_iff`, `Circ.mem_wires_forRangeDown_iff`), and `Circ.instantiate` unfolds
loops into left-folded `seq` chains and calls into substituted bodies
(`Circ.mem_wires_instantiate_forRange_iff`, `Circ.instantiate_call_eq`,
`Circ.mem_wires_instantiate_call`, `Circ.mem_wires_instantiate_embed`). Coverage uses these as
membership transfers, and confinement runs them backwards (`Circ.not_mem_wires_instantiate_seq`,
`Circ.not_mem_wires_instantiate_forRange`, `Circ.not_mem_wires_instantiate_call`). Because
`Circ.wires` has no `.call` arm (`Circ.wires_call_is_empty`), the calculus is stated on
`Circ.instantiate`, and `Circ.control_forRange_touches_twelve` and
`Circ.control_forRange_misses_thirteen` are non-vacuity controls; reversed calls are not covered.

## Why peel instead of reduce

A single `rfl` over the 16,800-entry list exceeds the project's `-M 8000` kernel budget, and a
larger budget does not help: the cost is the size of the normal form, not the heartbeat count. A
coverage claim (`q` is touched) needs only one branch of the fold, and a confinement claim (only
these wires are touched) needs the fold's characterisation but not its value, so the only thing ever
evaluated is the leaf that touches the wire in question.

## Scope

`Circ.wires` reports `[]` on an un-instantiated `.call`, so there every coverage claim is false and
every confinement claim vacuously true; the calculus is therefore stated on `Circ.instantiate …`,
never on a raw `.call`, and `Circ.instantiate_call_eq` is the only lemma that crosses that boundary,
given a `genv.find` witness. It requires `isRev n = false`: a reversed call is instantiated as
`Circ.reverse` of the inlined body, which is not a structural congruence for `wires` in the shape
these lemmas use, so a footprint claim under a reversed call must reduce it.
-/

namespace FormalRV.Shor.Program.GateLang

set_option autoImplicit false

/-! ## §1. The generic fold lemmas.

    `Circ.wires` accumulates with `acc ++ …`; `Circ.instantiate` accumulates with `.seq acc …`.
    Both are left folds over `List.range`, so both need the same shape of lemma. -/

/-- **Membership in a left fold of appends.**  The `init` disjunct is what makes this an `iff`
rather than a one-way inclusion: at `init = []` it collapses, which is exactly how `Circ.wires`
uses it. -/
theorem mem_foldl_append_iff (g : Nat → List Nat) (x : Nat) :
    ∀ (ks : List Nat) (init : List Nat),
      (x ∈ ks.foldl (fun acc k => acc ++ g k) init) ↔ (x ∈ init ∨ ∃ k ∈ ks, x ∈ g k) := by
  intro ks
  induction ks with
  | nil => intro init; simp
  | cons a t ih =>
    intro init
    rw [List.foldl_cons, ih]
    constructor
    · rintro (h | ⟨k, hk, hx⟩)
      · rcases List.mem_append.mp h with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨a, List.mem_cons_self .., h'⟩
      · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hx⟩
    · rintro (h | ⟨k, hk, hx⟩)
      · exact Or.inl (List.mem_append.mpr (Or.inl h))
      · rcases List.mem_cons.mp hk with rfl | hk'
        · exact Or.inl (List.mem_append.mpr (Or.inr hx))
        · exact Or.inr ⟨k, hk', hx⟩

/-! ## §2. `seq` — the append arm. -/

/-- `Circ.wires` of a `seq` is the append.  Definitional; carried as a lemma so `rw` can use it. -/
theorem Circ.wires_seq (env : VarEnv) (aenv : ArrEnv) (a b : Circ) :
    Circ.wires env aenv (Circ.seq a b)
      = Circ.wires env aenv a ++ Circ.wires env aenv b := rfl

/-- The same for `Circ.writeWires`. -/
theorem Circ.writeWires_seq (env : VarEnv) (aenv : ArrEnv) (a b : Circ) :
    Circ.writeWires env aenv (Circ.seq a b)
      = Circ.writeWires env aenv a ++ Circ.writeWires env aenv b := rfl

theorem Circ.mem_wires_seq_left {x : Nat} (env : VarEnv) (aenv : ArrEnv) (a b : Circ)
    (h : x ∈ Circ.wires env aenv a) : x ∈ Circ.wires env aenv (Circ.seq a b) := by
  rw [Circ.wires_seq]; exact List.mem_append.mpr (Or.inl h)

theorem Circ.mem_wires_seq_right {x : Nat} (env : VarEnv) (aenv : ArrEnv) (a b : Circ)
    (h : x ∈ Circ.wires env aenv b) : x ∈ Circ.wires env aenv (Circ.seq a b) := by
  rw [Circ.wires_seq]; exact List.mem_append.mpr (Or.inr h)

/-- **Membership in a left-folded `seq` chain** — the shape `Circ.instantiate` builds from a
`forRange`.  `init` is `Circ.skip` in every instantiated loop, and `Circ.wires … skip = []`, so
the first disjunct vanishes at the use site. -/
theorem Circ.mem_wires_foldl_seq_iff (env : VarEnv) (aenv : ArrEnv) (f : Nat → Circ) (x : Nat) :
    ∀ (ks : List Nat) (init : Circ),
      (x ∈ Circ.wires env aenv (ks.foldl (fun acc k => Circ.seq acc (f k)) init))
        ↔ (x ∈ Circ.wires env aenv init ∨ ∃ k ∈ ks, x ∈ Circ.wires env aenv (f k)) := by
  intro ks
  induction ks with
  | nil => intro init; simp
  | cons a t ih =>
    intro init
    rw [List.foldl_cons, ih, Circ.wires_seq]
    constructor
    · rintro (h | ⟨k, hk, hx⟩)
      · rcases List.mem_append.mp h with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨a, List.mem_cons_self .., h'⟩
      · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hx⟩
    · rintro (h | ⟨k, hk, hx⟩)
      · exact Or.inl (List.mem_append.mpr (Or.inl h))
      · rcases List.mem_cons.mp hk with rfl | hk'
        · exact Or.inl (List.mem_append.mpr (Or.inr hx))
        · exact Or.inr ⟨k, hk', hx⟩

/-! ## §3. `forRange` uninstantiated — the wire set is the union over the loop index. -/

/-- The defining fold of `Circ.wires` on a `forRange`. -/
theorem Circ.wires_forRange (env : VarEnv) (aenv : ArrEnv) (v : String) (lo hi : GExpr) (b : Circ) :
    Circ.wires env aenv (Circ.forRange v lo hi b)
      = (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun acc k => acc ++ Circ.wires ((v, lo.eval env aenv + k) :: env) aenv b) [] := rfl

/-- **The lemma the footprint calculus is built on.**  A wire is touched by a `forRange`
exactly when some trip of the loop touches it.  An `iff`: the `←` direction is coverage, the `→`
direction is confinement, and a repo that only ever proves one of them has been caught shipping the
vacuous one. -/
theorem Circ.mem_wires_forRange_iff (env : VarEnv) (aenv : ArrEnv) (v : String) (lo hi : GExpr)
    (b : Circ) (x : Nat) :
    x ∈ Circ.wires env aenv (Circ.forRange v lo hi b)
      ↔ ∃ k < hi.eval env aenv - lo.eval env aenv,
          x ∈ Circ.wires ((v, lo.eval env aenv + k) :: env) aenv b := by
  rw [Circ.wires_forRange, mem_foldl_append_iff]
  simp only [List.not_mem_nil, false_or, List.mem_range]

/-- `forRangeH` has the same `Circ.wires` arm as `forRange` (they share a match branch), so the same
characterisation holds. They differ under `Circ.instantiate` (`foldl` vs `foldr`), not here. -/
theorem Circ.mem_wires_forRangeH_iff (env : VarEnv) (aenv : ArrEnv) (v : String) (lo hi : GExpr)
    (b : Circ) (x : Nat) :
    x ∈ Circ.wires env aenv (Circ.forRangeH v lo hi b)
      ↔ ∃ k < hi.eval env aenv - lo.eval env aenv,
          x ∈ Circ.wires ((v, lo.eval env aenv + k) :: env) aenv b := by
  show x ∈ (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun acc k => acc ++ Circ.wires ((v, lo.eval env aenv + k) :: env) aenv b) [] ↔ _
  rw [mem_foldl_append_iff]
  simp only [List.not_mem_nil, false_or, List.mem_range]

theorem Circ.wires_forRangeDown (env : VarEnv) (aenv : ArrEnv) (v : String) (hi : GExpr)
    (b : Circ) : Circ.wires env aenv (Circ.forRangeDown v hi b)
      = ((List.range (hi.eval env aenv)).reverse).foldl
          (fun acc k => acc ++ Circ.wires ((v, k) :: env) aenv b) [] := rfl

theorem Circ.mem_wires_forRangeDown_iff (env : VarEnv) (aenv : ArrEnv) (v : String) (hi : GExpr)
    (b : Circ) (x : Nat) :
    x ∈ Circ.wires env aenv (Circ.forRangeDown v hi b)
      ↔ ∃ k < hi.eval env aenv, x ∈ Circ.wires ((v, k) :: env) aenv b := by
  rw [Circ.wires_forRangeDown, mem_foldl_append_iff]
  simp only [List.not_mem_nil, false_or, List.mem_reverse, List.mem_range]

/-! ## §4. The `Circ.instantiate` unfoldings.

    Fuel is not uniform down a nest: `instantiate` at `fuel+1` recurses at `fuel`, so every peel
    step below spends one unit.  Assuming a uniform fuel is a silent vacuity source. -/

theorem Circ.instantiate_seq' (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (a b : Circ) :
    Circ.instantiate genv aenv (fuel + 1) env (Circ.seq a b)
      = Circ.seq (Circ.instantiate genv aenv fuel env a)
                 (Circ.instantiate genv aenv fuel env b) := rfl

theorem Circ.instantiate_forRange (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (v : String) (lo hi : GExpr) (b : Circ) :
    Circ.instantiate genv aenv (fuel + 1) env (Circ.forRange v lo hi b)
      = (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun acc k =>
            Circ.seq acc (Circ.instantiate genv aenv fuel ((v, lo.eval env aenv + k) :: env) b))
          Circ.skip := rfl

theorem Circ.instantiate_forRangeDown (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat)
    (env : VarEnv) (v : String) (hi : GExpr) (b : Circ) :
    Circ.instantiate genv aenv (fuel + 1) env (Circ.forRangeDown v hi b)
      = ((List.range (hi.eval env aenv)).reverse).foldl
          (fun acc k => Circ.seq acc (Circ.instantiate genv aenv fuel ((v, k) :: env) b))
          Circ.skip := rfl

/-- **The only lemma that crosses the `.call` boundary.**  It demands a `genv.find` witness, so it
cannot be applied to a gadget the environment does not resolve — which is the failure mode that
makes `Circ.wires` report `[]` and every footprint claim vacuous. -/
theorem Circ.instantiate_call_eq (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (n : String) (args : List GExpr) (d : GadgetDef) (hfind : genv.find n = some d)
    (hr : isRev n = false := by rfl) :
    Circ.instantiate genv aenv (fuel + 1) env (Circ.call n args MapExpr.idM)
      = Circ.instantiate genv aenv fuel env
          (d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval env aenv))))) := by
  -- The arm now carries a direction.  `isRev n = false` is `rfl` at any literal gadget name
  -- (the marker is a `List Char` precisely so it reduces — `String.startsWith` does not), so this
  -- hypothesis costs a caller nothing while making the forward reading explicit.
  simp only [Circ.instantiate, hr, Bool.false_eq_true, ite_false, hfind]
  rfl

/-! ## §5. The membership transfer lemmas — the peel steps. -/

/-- **The instantiated-loop union.**  A wire is touched by an instantiated `forRange`
exactly when it is touched by the instantiation of some trip.  This is the lemma that replaces a
16800-entry `rfl` with one trip's worth of evaluation. -/
theorem Circ.mem_wires_instantiate_forRange_iff (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat)
    (env wenv : VarEnv) (v : String) (lo hi : GExpr) (b : Circ) (x : Nat) :
    x ∈ Circ.wires wenv aenv (Circ.instantiate genv aenv (fuel + 1) env (Circ.forRange v lo hi b))
      ↔ ∃ k < hi.eval env aenv - lo.eval env aenv,
          x ∈ Circ.wires wenv aenv
                (Circ.instantiate genv aenv fuel ((v, lo.eval env aenv + k) :: env) b) := by
  rw [Circ.instantiate_forRange, Circ.mem_wires_foldl_seq_iff]
  simp only [List.mem_range]
  constructor
  · rintro (h | ⟨k, hk, hx⟩)
    · exact absurd h (by simp [Circ.wires])
    · exact ⟨k, hk, hx⟩
  · rintro ⟨k, hk, hx⟩
    exact Or.inr ⟨k, hk, hx⟩

/-- The coverage direction, as a one-step `apply`. -/
theorem Circ.mem_wires_instantiate_forRange_at (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat)
    (env wenv : VarEnv) (v : String) (lo hi : GExpr) (b : Circ) (x k : Nat)
    (hk : k < hi.eval env aenv - lo.eval env aenv)
    (h : x ∈ Circ.wires wenv aenv
          (Circ.instantiate genv aenv fuel ((v, lo.eval env aenv + k) :: env) b)) :
    x ∈ Circ.wires wenv aenv
          (Circ.instantiate genv aenv (fuel + 1) env (Circ.forRange v lo hi b)) :=
  (Circ.mem_wires_instantiate_forRange_iff genv aenv fuel env wenv v lo hi b x).mpr ⟨k, hk, h⟩

/-- The same, with the trip bound in BOOL form so a caller discharges it by a kernel `rfl` on a
`Nat.blt` rather than by `decide`.  The loop bound is a `GExpr` that has to be evaluated at the
use site; `rfl` on the Bool does that inside the kernel. -/
theorem Circ.mem_wires_instantiate_forRange_at_blt (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat)
    (env wenv : VarEnv) (v : String) (lo hi : GExpr) (b : Circ) (x k : Nat)
    (hk : Nat.blt k (hi.eval env aenv - lo.eval env aenv) = true)
    (h : x ∈ Circ.wires wenv aenv
          (Circ.instantiate genv aenv fuel ((v, lo.eval env aenv + k) :: env) b)) :
    x ∈ Circ.wires wenv aenv
          (Circ.instantiate genv aenv (fuel + 1) env (Circ.forRange v lo hi b)) :=
  Circ.mem_wires_instantiate_forRange_at genv aenv fuel env wenv v lo hi b x k
    (by simpa using hk) h

theorem Circ.mem_wires_instantiate_forRangeDown_iff (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat)
    (env wenv : VarEnv) (v : String) (hi : GExpr) (b : Circ) (x : Nat) :
    x ∈ Circ.wires wenv aenv (Circ.instantiate genv aenv (fuel + 1) env (Circ.forRangeDown v hi b))
      ↔ ∃ k < hi.eval env aenv,
          x ∈ Circ.wires wenv aenv (Circ.instantiate genv aenv fuel ((v, k) :: env) b) := by
  rw [Circ.instantiate_forRangeDown, Circ.mem_wires_foldl_seq_iff]
  simp only [List.mem_reverse, List.mem_range]
  constructor
  · rintro (h | ⟨k, hk, hx⟩)
    · exact absurd h (by simp [Circ.wires])
    · exact ⟨k, hk, hx⟩
  · rintro ⟨k, hk, hx⟩
    exact Or.inr ⟨k, hk, hx⟩

theorem Circ.mem_wires_instantiate_forRangeDown_at (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat)
    (env wenv : VarEnv) (v : String) (hi : GExpr) (b : Circ) (x k : Nat)
    (hk : k < hi.eval env aenv)
    (h : x ∈ Circ.wires wenv aenv (Circ.instantiate genv aenv fuel ((v, k) :: env) b)) :
    x ∈ Circ.wires wenv aenv
          (Circ.instantiate genv aenv (fuel + 1) env (Circ.forRangeDown v hi b)) :=
  (Circ.mem_wires_instantiate_forRangeDown_iff genv aenv fuel env wenv v hi b x).mpr ⟨k, hk, h⟩

theorem Circ.mem_wires_instantiate_seq_left {x : Nat} (genv : GadgetEnv) (aenv : ArrEnv)
    (fuel : Nat) (env wenv : VarEnv) (a b : Circ)
    (h : x ∈ Circ.wires wenv aenv (Circ.instantiate genv aenv fuel env a)) :
    x ∈ Circ.wires wenv aenv (Circ.instantiate genv aenv (fuel + 1) env (Circ.seq a b)) := by
  rw [Circ.instantiate_seq']; exact Circ.mem_wires_seq_left _ _ _ _ h

theorem Circ.mem_wires_instantiate_seq_right {x : Nat} (genv : GadgetEnv) (aenv : ArrEnv)
    (fuel : Nat) (env wenv : VarEnv) (a b : Circ)
    (h : x ∈ Circ.wires wenv aenv (Circ.instantiate genv aenv fuel env b)) :
    x ∈ Circ.wires wenv aenv (Circ.instantiate genv aenv (fuel + 1) env (Circ.seq a b)) := by
  rw [Circ.instantiate_seq']; exact Circ.mem_wires_seq_right _ _ _ _ h

/-- The peel step across a gadget call. -/
theorem Circ.mem_wires_instantiate_call {x : Nat} (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat)
    (env wenv : VarEnv) (n : String) (args : List GExpr) (d : GadgetDef)
    (hfind : genv.find n = some d) (hr : isRev n = false := by rfl)
    (h : x ∈ Circ.wires wenv aenv (Circ.instantiate genv aenv fuel env
          (d.body.substE (d.params.zip
          (args.map (fun e : GExpr => GExpr.lit (e.eval env aenv))))))) :
    x ∈ Circ.wires wenv aenv
      (Circ.instantiate genv aenv (fuel + 1) env (Circ.call n args MapExpr.idM)) := by
  rw [Circ.instantiate_call_eq genv aenv fuel env n args d hfind hr]; exact h

/-- `.embed` shifts: the body's wire `w` appears as `o + w`.  Stated so a footprint claim under an
embed cannot silently drop the offset. -/
theorem Circ.mem_wires_instantiate_embed {x : Nat} (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat)
    (env wenv : VarEnv) (o : GExpr) (b : Circ)
    (h : x ∈ Circ.wires wenv aenv (Circ.instantiate genv aenv fuel env b)) :
    (o.eval env aenv) + x ∈ Circ.wires wenv aenv
      (Circ.instantiate genv aenv (fuel + 1) env (Circ.embed o b)) := by
  show (o.eval env aenv) + x ∈
    (Circ.wires wenv aenv (Circ.instantiate genv aenv fuel env b)).map
      (fun w => (GExpr.lit (o.eval env aenv)).eval wenv aenv + w)
  exact List.mem_map.mpr ⟨x, h, rfl⟩

/-- The Bool → `Prop` landing pad for the one leaf that is actually evaluated.  `rfl` on the Bool
side is the kernel, not `decide` and not `#guard`. -/
theorem Circ.mem_wires_of_elem (env : VarEnv) (aenv : ArrEnv) (c : Circ) (x : Nat)
    (h : (Circ.wires env aenv c).elem x = true) : x ∈ Circ.wires env aenv c :=
  List.mem_of_elem_eq_true h

/-! ## §6. The confinement side — the same peel run backwards.

    These are the lemmas a refutation needs, and they are strictly harder to use than §5:
    coverage picks one branch, confinement must discharge every branch.  That asymmetry is the whole
    reason a repo can accumulate coverage theorems and never notice it has no confinement one.

    What they buy in practice is not a cheaper total — it is a split one.  A 16800-entry
    `Circ.wires` `rfl` exceeds an 8 GB kernel budget as a single normal form; the same traversal cut
    into the 48 leaves of the loop nest by these lemmas is 48 independent ~350-entry `rfl`s, and
    fits. -/

theorem Circ.not_mem_wires_of_elem_eq_false (env : VarEnv) (aenv : ArrEnv) (c : Circ) (x : Nat)
    (h : (Circ.wires env aenv c).elem x = false) : x ∉ Circ.wires env aenv c := by
  intro hmem
  rw [List.elem_eq_true_of_mem hmem] at h
  exact Bool.noConfusion h

theorem Circ.not_mem_wires_instantiate_seq {x : Nat} (genv : GadgetEnv) (aenv : ArrEnv)
    (fuel : Nat) (env wenv : VarEnv) (a b : Circ)
    (ha : x ∉ Circ.wires wenv aenv (Circ.instantiate genv aenv fuel env a))
    (hb : x ∉ Circ.wires wenv aenv (Circ.instantiate genv aenv fuel env b)) :
    x ∉ Circ.wires wenv aenv (Circ.instantiate genv aenv (fuel + 1) env (Circ.seq a b)) := by
  rw [Circ.instantiate_seq', Circ.wires_seq]
  intro h
  rcases List.mem_append.mp h with h' | h'
  · exact ha h'
  · exact hb h'

theorem Circ.not_mem_wires_instantiate_call {x : Nat} (genv : GadgetEnv) (aenv : ArrEnv)
    (fuel : Nat) (env wenv : VarEnv) (n : String) (args : List GExpr) (d : GadgetDef)
    (hfind : genv.find n = some d) (hr : isRev n = false := by rfl)
    (h : x ∉ Circ.wires wenv aenv (Circ.instantiate genv aenv fuel env
          (d.body.substE (d.params.zip
          (args.map (fun e : GExpr => GExpr.lit (e.eval env aenv))))))) :
    x ∉ Circ.wires wenv aenv
      (Circ.instantiate genv aenv (fuel + 1) env (Circ.call n args MapExpr.idM)) := by
  rw [Circ.instantiate_call_eq genv aenv fuel env n args d hfind hr]; exact h

/-- **Confinement across a loop** — every trip must miss the wire.  The converse direction of
`Circ.mem_wires_instantiate_forRange_at`, and the one that makes a refutation attributable. -/
theorem Circ.not_mem_wires_instantiate_forRange {x : Nat} (genv : GadgetEnv) (aenv : ArrEnv)
    (fuel : Nat) (env wenv : VarEnv) (v : String) (lo hi : GExpr) (b : Circ)
    (h : ∀ k < hi.eval env aenv - lo.eval env aenv,
          x ∉ Circ.wires wenv aenv
                (Circ.instantiate genv aenv fuel ((v, lo.eval env aenv + k) :: env) b)) :
    x ∉ Circ.wires wenv aenv
          (Circ.instantiate genv aenv (fuel + 1) env (Circ.forRange v lo hi b)) := by
  intro hmem
  obtain ⟨k, hk, hx⟩ :=
    (Circ.mem_wires_instantiate_forRange_iff genv aenv fuel env wenv v lo hi b x).mp hmem
  exact h k hk hx

theorem Circ.not_mem_wires_instantiate_forRangeDown {x : Nat} (genv : GadgetEnv) (aenv : ArrEnv)
    (fuel : Nat) (env wenv : VarEnv) (v : String) (hi : GExpr) (b : Circ)
    (h : ∀ k < hi.eval env aenv,
          x ∉ Circ.wires wenv aenv (Circ.instantiate genv aenv fuel ((v, k) :: env) b)) :
    x ∉ Circ.wires wenv aenv
          (Circ.instantiate genv aenv (fuel + 1) env (Circ.forRangeDown v hi b)) := by
  intro hmem
  obtain ⟨k, hk, hx⟩ :=
    (Circ.mem_wires_instantiate_forRangeDown_iff genv aenv fuel env wenv v hi b x).mp hmem
  exact h k hk hx

/-! ## §7. The trap, as a theorem — and a non-vacuity control for the calculus.

    Every lemma above is `Prop`-level plumbing and would be just as provable of a `Circ.wires` that
    always returned `[]`.  §7 is what stops that reading: `wires_call_is_empty` records the actual
    degeneracy the calculus is designed around, and the worked example exercises both directions of
    `mem_wires_forRange_iff` on a loop small enough to check by eye. -/

/-- **`Circ.wires` has no `.call` arm.**  On an un-instantiated gadget leaf it reports the
empty list — so a coverage spec is false there and a confinement spec is vacuously true.  This is
why every lemma in §4–§6 is stated on `Circ.instantiate …` and never on a raw `.call`. -/
theorem Circ.wires_call_is_empty (env : VarEnv) (aenv : ArrEnv) (n : String) (args : List GExpr) :
    Circ.wires env aenv (Circ.call n args MapExpr.idM) = [] := rfl

/-- The non-vacuity control, positive half: `forRange "i" 0 3 (X (10 + i))` touches wire `12`,
proved through `mem_wires_forRange_iff` and not by reducing the whole loop. -/
theorem Circ.control_forRange_touches_twelve (aenv : ArrEnv) :
    (12 : Nat) ∈ Circ.wires [] aenv
      (Circ.forRange "i" (GExpr.lit 0) (GExpr.lit 3)
        (Circ.X (GExpr.add (GExpr.lit 10) (GExpr.var "i")))) :=
  (Circ.mem_wires_forRange_iff _ _ _ _ _ _ _).mpr
    ⟨2, show (2 : Nat) < 3 by omega, Circ.mem_wires_of_elem _ _ _ _ rfl⟩

/-- …and the negative half: it does not touch wire `13`.  This is the direction that fails on a
degenerate `wires`, and it is proved through the same `iff`: every trip is refuted, none skipped. -/
theorem Circ.control_forRange_misses_thirteen (aenv : ArrEnv) :
    (13 : Nat) ∉ Circ.wires [] aenv
      (Circ.forRange "i" (GExpr.lit 0) (GExpr.lit 3)
        (Circ.X (GExpr.add (GExpr.lit 10) (GExpr.var "i")))) := by
  intro h
  obtain ⟨k, hk, hx⟩ := (Circ.mem_wires_forRange_iff _ _ _ _ _ _ _).mp h
  have hk3 : k < 3 := hk
  rcases k with _ | _ | _ | k
  · exact absurd hx (Circ.not_mem_wires_of_elem_eq_false _ _ _ _ rfl)
  · exact absurd hx (Circ.not_mem_wires_of_elem_eq_false _ _ _ _ rfl)
  · exact absurd hx (Circ.not_mem_wires_of_elem_eq_false _ _ _ _ rfl)
  · omega

/-! ## §8. The `#verify_clean` gate — every declaration in this module. -/

#verify_clean FormalRV.Shor.Program.GateLang.mem_foldl_append_iff
#verify_clean FormalRV.Shor.Program.GateLang.Circ.wires_seq
#verify_clean FormalRV.Shor.Program.GateLang.Circ.writeWires_seq
#verify_clean FormalRV.Shor.Program.GateLang.Circ.mem_wires_seq_left
#verify_clean FormalRV.Shor.Program.GateLang.Circ.mem_wires_seq_right
#verify_clean FormalRV.Shor.Program.GateLang.Circ.mem_wires_foldl_seq_iff
#verify_clean FormalRV.Shor.Program.GateLang.Circ.wires_forRange
#verify_clean FormalRV.Shor.Program.GateLang.Circ.mem_wires_forRange_iff
#verify_clean FormalRV.Shor.Program.GateLang.Circ.mem_wires_forRangeH_iff
#verify_clean FormalRV.Shor.Program.GateLang.Circ.wires_forRangeDown
#verify_clean FormalRV.Shor.Program.GateLang.Circ.mem_wires_forRangeDown_iff
#verify_clean FormalRV.Shor.Program.GateLang.Circ.instantiate_seq'
#verify_clean FormalRV.Shor.Program.GateLang.Circ.instantiate_forRange
#verify_clean FormalRV.Shor.Program.GateLang.Circ.instantiate_forRangeDown
#verify_clean FormalRV.Shor.Program.GateLang.Circ.instantiate_call_eq
#verify_clean FormalRV.Shor.Program.GateLang.Circ.mem_wires_instantiate_forRange_iff
#verify_clean FormalRV.Shor.Program.GateLang.Circ.mem_wires_instantiate_forRange_at
#verify_clean FormalRV.Shor.Program.GateLang.Circ.mem_wires_instantiate_forRange_at_blt
#verify_clean FormalRV.Shor.Program.GateLang.Circ.mem_wires_instantiate_forRangeDown_iff
#verify_clean FormalRV.Shor.Program.GateLang.Circ.mem_wires_instantiate_forRangeDown_at
#verify_clean FormalRV.Shor.Program.GateLang.Circ.mem_wires_instantiate_seq_left
#verify_clean FormalRV.Shor.Program.GateLang.Circ.mem_wires_instantiate_seq_right
#verify_clean FormalRV.Shor.Program.GateLang.Circ.mem_wires_instantiate_call
#verify_clean FormalRV.Shor.Program.GateLang.Circ.mem_wires_instantiate_embed
#verify_clean FormalRV.Shor.Program.GateLang.Circ.mem_wires_of_elem
#verify_clean FormalRV.Shor.Program.GateLang.Circ.not_mem_wires_of_elem_eq_false
#verify_clean FormalRV.Shor.Program.GateLang.Circ.not_mem_wires_instantiate_seq
#verify_clean FormalRV.Shor.Program.GateLang.Circ.not_mem_wires_instantiate_call
#verify_clean FormalRV.Shor.Program.GateLang.Circ.not_mem_wires_instantiate_forRange
#verify_clean FormalRV.Shor.Program.GateLang.Circ.not_mem_wires_instantiate_forRangeDown
#verify_clean FormalRV.Shor.Program.GateLang.Circ.wires_call_is_empty
#verify_clean FormalRV.Shor.Program.GateLang.Circ.control_forRange_touches_twelve
#verify_clean FormalRV.Shor.Program.GateLang.Circ.control_forRange_misses_thirteen

theorem wires_skip (env : VarEnv) (aenv : ArrEnv) : Circ.wires env aenv Circ.skip = [] := rfl

end FormalRV.Shor.Program.GateLang
