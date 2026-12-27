import FormalRV.Examples.Grover.Depth.SupportsLedgers

/-!
# Grover depth: the assembly of `grover_R_depth`

This part assembles the ledgers into `grover_R_depth_holds`. `opSupports_env_irrel` shows that the
supports walk does not read the environment on a ground elaborate, `opSupports_mem_wires` that every
wire of a support entry is a wire of the circuit, `groverM_ripple` and `grover_kLoop_ripple` cover the
`mcz` block and the `k`-loop at Grover's parameters, and `grover_supports_value` gives the whole
program's supports. `grover_hrip` discharges the hypothesis of `groverRdepthFixed_of_ripple`, giving
`groverRdepthFixed_holds` and `grover_R_depth_holds`, and `grover_R_depth_on_the_accepted_walk` routes
the depth column onto the canonical walk. The part ends with the `#verify_clean` gate over all three
parts.
-/

open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Grover.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Shor.Program.Layering
open FormalRV.Shor.Program.Layering.Serial

set_option maxRecDepth 40000

/-! ### §24.1  The supports walk does not read the environment on a ground elaborate. -/

theorem eval_lit_env_irrel (aenv : ArrEnv) (env env' : VarEnv) (q : GExpr)
    (h : FormalRV.QParam.isLitE q = true) : q.eval env aenv = q.eval env' aenv := by
  cases q <;> first | rfl | (simp [FormalRV.QParam.isLitE] at h)

theorem opSupports_env_irrel (aenv : ArrEnv) (env env' : VarEnv) : ∀ (c : Circ),
    FormalRV.QParam.isGround c = true → ∀ (off : Nat) (ctrls deps : List Nat),
      opSupports env aenv off ctrls deps c = opSupports env' aenv off ctrls deps c := by
  intro c
  induction c generalizing env env' with
  | skip => intro _ _ _ _; rfl
  | X q =>
      intro h off ctrls deps
      simp only [opSupports, eval_lit_env_irrel aenv env env' q h]
  | CX a b =>
      intro h off ctrls deps
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      simp only [opSupports, eval_lit_env_irrel aenv env env' a h.1,
        eval_lit_env_irrel aenv env env' b h.2]
  | CCX a b c =>
      intro h off ctrls deps
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      simp only [opSupports, eval_lit_env_irrel aenv env env' a h.1.1,
        eval_lit_env_irrel aenv env env' b h.1.2, eval_lit_env_irrel aenv env env' c h.2]
  | H q =>
      intro h off ctrls deps
      simp only [opSupports, eval_lit_env_irrel aenv env env' q h]
  | Rz q r =>
      intro h off ctrls deps
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      simp only [opSupports, eval_lit_env_irrel aenv env env' q h.1]
  | measure q c =>
      intro h off ctrls deps
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      simp only [opSupports, eval_lit_env_irrel aenv env env' q h.1,
        eval_lit_env_irrel aenv env env' c h.2]
  | prim _ _ => intro _ _ _ _; rfl
  | cif ce b ih =>
      intro h off ctrls deps
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      simp only [opSupports, eval_lit_env_irrel aenv env env' ce h.1, ih env env' h.2]
  | ctrl q b ih =>
      intro h off ctrls deps
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      simp only [opSupports, eval_lit_env_irrel aenv env env' q h.1, ih env env' h.2]
  | embed o b ih =>
      intro h off ctrls deps
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      simp only [opSupports, eval_lit_env_irrel aenv env env' o h.1, ih env env' h.2]
  | seq a b iha ihb =>
      intro h off ctrls deps
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      simp only [opSupports, iha env env' h.1, ihb env env' h.2]
  -- a ground record parity: literal count, tables reading only the binder, a ground body
  | cifPar v n c q b ih =>
      intro h off ctrls deps
      obtain ⟨hn, hc, hq, -, hb⟩ := FormalRV.QParam.isGround_cifPar_parts h
      have hqk : ∀ j : Nat, q.eval ((v, j) :: env) aenv = q.eval ((v, j) :: env') aenv :=
        fun j ↦ (hq j env aenv).trans (hq j env' aenv).symm
      have hck : ∀ j : Nat, c.eval ((v, j) :: env) aenv = c.eval ((v, j) :: env') aenv :=
        fun j ↦ (hc j env aenv).trans (hc j env' aenv).symm
      have hbk : ∀ (x off : Nat) (ctrls deps : List Nat),
          opSupports ((v, x) :: env) aenv off ctrls deps b
            = opSupports ((v, x) :: env') aenv off ctrls deps b :=
        fun x ↦ ih _ _ hb
      simp only [opSupports, eval_lit_env_irrel aenv env env' n hn,
        eval_lit_env_irrel aenv env env' (GExpr.lit 0) rfl, hqk, hck, hbk]
  | call _ _ _ | ite _ _ _ _ _ | forRange _ _ _ _ _ | forRangeH _ _ _ _ _
  | forRangeDown _ _ _ _ => intro h; simp [FormalRV.QParam.isGround] at h

/-! ### §24.2  The missing rung: every wire of a support entry is a wire of the circuit. -/

theorem opSupports_mem_wires (env : VarEnv) (aenv : ArrEnv) : ∀ (c : Circ),
    FormalRV.QParam.isGround c = true → ∀ (off : Nat) (ctrls deps : List Nat)
      (L : List (Bool × List Nat)), opSupports env aenv off ctrls deps c = some L →
      ∀ e ∈ L, ∀ w ∈ e.2,
        (∃ x, x ∈ Circ.wires env aenv c ∧ w = off + x) ∨ w ∈ ctrls ∨ w ∈ deps := by
  intro c
  induction c generalizing env with
  | skip =>
      intro _ off ctrls deps L hL e he _ _
      obtain rfl : ([] : List (Bool × List Nat)) = L := Option.some_inj.mp hL
      exact absurd he (by simp)
  | X q =>
      intro _ off ctrls deps L hL e he w hw
      have hs : e.2 = (off + q.eval env aenv) :: (ctrls ++ deps) := by
        rcases ctrls with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, ct⟩⟩⟩ <;>
          first
            | (obtain rfl := Option.some_inj.mp hL
               simp only [List.mem_singleton] at he
               rw [he]
               try simp)
            | (obtain rfl := Option.some_inj.mp hL
               exact FormalRV.Shor.Program.Layering.mem_blockSupports_snd he)
            | (have hnone : (none : Option (List (Bool × List Nat))) = some L := hL
               simp at hnone)
      rw [hs] at hw
      rcases List.mem_cons.mp hw with rfl | h
      · exact Or.inl ⟨q.eval env aenv, by simp [Circ.wires], rfl⟩
      · rcases List.mem_append.mp h with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h')
  | CX a b =>
      intro _ off ctrls deps L hL e he w hw
      have hs : e.2 = (off + a.eval env aenv) :: (off + b.eval env aenv) :: (ctrls ++ deps) := by
        rcases ctrls with _ | ⟨c1, _ | ⟨c2, ct⟩⟩ <;>
          first
            | (obtain rfl := Option.some_inj.mp hL
               simp only [List.mem_singleton] at he
               rw [he]
               try simp)
            | (obtain rfl := Option.some_inj.mp hL
               exact FormalRV.Shor.Program.Layering.mem_blockSupports_snd he)
            | (have hnone : (none : Option (List (Bool × List Nat))) = some L := hL
               simp at hnone)
      rw [hs] at hw
      rcases List.mem_cons.mp hw with rfl | h
      · exact Or.inl ⟨a.eval env aenv, by simp [Circ.wires], rfl⟩
      · rcases List.mem_cons.mp h with rfl | h2
        · exact Or.inl ⟨b.eval env aenv, by simp [Circ.wires], rfl⟩
        · rcases List.mem_append.mp h2 with h' | h'
          · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr h')
  | CCX a b c =>
      intro _ off ctrls deps L hL e he w hw
      have hs : e.2 = (off + a.eval env aenv) :: (off + b.eval env aenv)
          :: (off + c.eval env aenv) :: (ctrls ++ deps) := by
        rcases ctrls with _ | ⟨c1, ct⟩ <;>
          first
            | (obtain rfl := Option.some_inj.mp hL
               simp only [List.mem_singleton] at he
               rw [he]
               try simp)
            | (obtain rfl := Option.some_inj.mp hL
               exact FormalRV.Shor.Program.Layering.mem_blockSupports_snd he)
            | (have hnone : (none : Option (List (Bool × List Nat))) = some L := hL
               simp at hnone)
      rw [hs] at hw
      rcases List.mem_cons.mp hw with rfl | h
      · exact Or.inl ⟨a.eval env aenv, by simp [Circ.wires], rfl⟩
      · rcases List.mem_cons.mp h with rfl | h2
        · exact Or.inl ⟨b.eval env aenv, by simp [Circ.wires], rfl⟩
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact Or.inl ⟨c.eval env aenv, by simp [Circ.wires], rfl⟩
          · rcases List.mem_append.mp h3 with h' | h'
            · exact Or.inr (Or.inl h')
            · exact Or.inr (Or.inr h')
  -- `opSupports`' `.H` arm is total: above depth 0 the accumulated controls appear in the support
  -- like every other gate's, and `[] ++ deps` is `deps`, so the uniform `ctrls ++ deps` covers
  -- the uncontrolled case.
  | H q =>
      intro _ off ctrls deps L hL e he w hw
      have hs : e.2 = (off + q.eval env aenv) :: (ctrls ++ deps) := by
        rcases ctrls with _ | ⟨c1, _ | ⟨c2, ct⟩⟩ <;>
          first
            | (obtain rfl := Option.some_inj.mp hL
               simp only [List.mem_singleton] at he
               rw [he]
               try simp)
            | (obtain rfl := Option.some_inj.mp hL
               exact FormalRV.Shor.Program.Layering.mem_blockSupports_snd he)
            | (have hnone : (none : Option (List (Bool × List Nat))) = some L := hL
               simp at hnone)
      rw [hs] at hw
      rcases List.mem_cons.mp hw with rfl | h
      · exact Or.inl ⟨q.eval env aenv, by simp [Circ.wires], rfl⟩
      · rcases List.mem_append.mp h with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h')
  | Rz q r =>
      intro _ off ctrls deps L hL e he w hw
      have hs : e.2 = (off + q.eval env aenv) :: (ctrls ++ deps) := by
        rcases ctrls with _ | ⟨c1, _ | ⟨c2, ct⟩⟩ <;>
          first
            | (obtain rfl := Option.some_inj.mp hL
               simp only [List.mem_singleton] at he
               rw [he]
               try simp)
            | (obtain rfl := Option.some_inj.mp hL
               exact FormalRV.Shor.Program.Layering.mem_blockSupports_snd he)
            | (have hnone : (none : Option (List (Bool × List Nat))) = some L := hL
               simp at hnone)
      rw [hs] at hw
      rcases List.mem_cons.mp hw with rfl | h
      · exact Or.inl ⟨q.eval env aenv, by simp [Circ.wires], rfl⟩
      · rcases List.mem_append.mp h with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h')
  | measure q c =>
      intro _ off ctrls deps L hL e he w hw
      have hs : e.2 = (off + q.eval env aenv) :: (off + c.eval env aenv) :: deps := by
        rcases ctrls with _ | ⟨c1, ct⟩ <;>
          first
            | (obtain rfl := Option.some_inj.mp hL
               simp only [List.mem_singleton] at he
               rw [he]
               try simp)
            | (obtain rfl := Option.some_inj.mp hL
               exact FormalRV.Shor.Program.Layering.mem_blockSupports_snd he)
            | (have hnone : (none : Option (List (Bool × List Nat))) = some L := hL
               simp at hnone)
      rw [hs] at hw
      rcases List.mem_cons.mp hw with rfl | h
      · exact Or.inl ⟨q.eval env aenv, by simp [Circ.wires], rfl⟩
      · rcases List.mem_cons.mp h with rfl | h2
        · exact Or.inl ⟨c.eval env aenv, by simp [Circ.wires], rfl⟩
        · exact Or.inr (Or.inr h2)
  | prim _ _ =>
      intro _ _ _ _ L hL
      have hnone : (none : Option (List (Bool × List Nat))) = some L := hL
      simp at hnone
  | cif ce b ih =>
      intro h off ctrls deps L hL e he w hw
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      have hL' : opSupports env aenv off [] ((off + ce.eval env aenv) :: deps) b = some L := by
        rcases ctrls with _ | ⟨c1, ct⟩
        · exact hL
        · have hnone : (none : Option (List (Bool × List Nat))) = some L := hL
          simp at hnone
      rcases ih env h.2 off [] ((off + ce.eval env aenv) :: deps) L hL' e he w hw with
        ⟨x, hx, rfl⟩ | hc | hd
      · exact Or.inl ⟨x, by simp [Circ.wires]; exact Or.inr hx, rfl⟩
      · exact absurd hc (by simp)
      · rcases List.mem_cons.mp hd with rfl | h'
        · exact Or.inl ⟨ce.eval env aenv, by simp [Circ.wires], rfl⟩
        · exact Or.inr (Or.inr h')
  | ctrl q b ih =>
      intro h off ctrls deps L hL e he w hw
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      have hL' : opSupports env aenv off ((off + q.eval env aenv) :: ctrls) deps b = some L := hL
      rcases ih env h.2 off ((off + q.eval env aenv) :: ctrls) deps L hL' e he w hw with
        ⟨x, hx, rfl⟩ | hc | hd
      · exact Or.inl ⟨x, by simp [Circ.wires]; exact Or.inr hx, rfl⟩
      · rcases List.mem_cons.mp hc with rfl | h'
        · exact Or.inl ⟨q.eval env aenv, by simp [Circ.wires], rfl⟩
        · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr hd)
  | embed o b ih =>
      intro h off ctrls deps L hL e he w hw
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      have hL' : opSupports env aenv (off + o.eval env aenv) ctrls deps b = some L := hL
      rcases ih env h.2 (off + o.eval env aenv) ctrls deps L hL' e he w hw with
        ⟨x, hx, rfl⟩ | hc | hd
      · refine Or.inl ⟨o.eval env aenv + x, ?_, by omega⟩
        show o.eval env aenv + x ∈ (b.wires env aenv).map (fun w => o.eval env aenv + w)
        exact List.mem_map_of_mem hx
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr hd)
  | seq a b iha ihb =>
      intro h off ctrls deps L hL e he w hw
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      have hL' : (match opSupports env aenv off ctrls deps a,
                        opSupports env aenv off ctrls deps b with
                  | some x, some y => some (x ++ y)
                  | _, _ => none) = some L := hL
      cases hA : opSupports env aenv off ctrls deps a with
      | none =>
          rw [hA] at hL'
          have hnone : (none : Option (List (Bool × List Nat))) = some L := hL'
          simp at hnone
      | some x =>
          cases hB : opSupports env aenv off ctrls deps b with
          | none =>
              rw [hA, hB] at hL'
              have hnone : (none : Option (List (Bool × List Nat))) = some L := hL'
              simp at hnone
          | some y =>
              have hxy : x ++ y = L := by
                rw [hA, hB] at hL'; exact Option.some_inj.mp hL'
              rw [← hxy] at he
              rcases List.mem_append.mp he with h1 | h1
              · rcases iha env h.1 off ctrls deps x hA e h1 w hw with ⟨z, hz, rfl⟩ | hc | hd
                · exact Or.inl ⟨z, List.mem_append_left _ hz, rfl⟩
                · exact Or.inr (Or.inl hc)
                · exact Or.inr (Or.inr hd)
              · rcases ihb env h.2 off ctrls deps y hB e h1 w hw with ⟨z, hz, rfl⟩ | hc | hd
                · exact Or.inl ⟨z, List.mem_append_right _ hz, rfl⟩
                · exact Or.inr (Or.inl hc)
                · exact Or.inr (Or.inr hd)
  -- a ground record parity: the body is walked once under the binder, and a parity's footprint
  -- holds the body at `v = 0`; the body is ground, so its wires do not depend on the binder
  | cifPar v n c q b ih =>
      intro h off ctrls deps L hL e he w hw
      obtain ⟨-, -, -, hkp, hb⟩ := FormalRV.QParam.isGround_cifPar_parts h
      have hpb : Circ.parBody b = true := by
        simp only [FormalRV.QParam.parKeeps, Bool.and_eq_true] at hkp; exact hkp.1
      simp only [opSupports, List.range_one, List.foldl_cons, List.foldl_nil] at hL
      obtain ⟨Y, hY, hLY⟩ : ∃ Y, opSupports ((v, (GExpr.lit 0).eval env aenv + 0) :: env) aenv
          off ctrls ((List.range (n.eval env aenv)).filterMap (fun j =>
            if q.eval ((v, j) :: env) aenv then some (off + c.eval ((v, j) :: env) aenv)
            else none) ++ deps) b = some Y ∧ L = [] ++ Y := by
        cases hB : opSupports ((v, (GExpr.lit 0).eval env aenv + 0) :: env) aenv off ctrls
            ((List.range (n.eval env aenv)).filterMap (fun j =>
              if q.eval ((v, j) :: env) aenv then some (off + c.eval ((v, j) :: env) aenv)
              else none) ++ deps) b with
        | none => rw [hB] at hL; simp at hL
        | some Y => rw [hB] at hL; exact ⟨Y, rfl, (Option.some.inj hL).symm⟩
      rw [hLY, List.nil_append] at he
      rcases ih _ hb off ctrls _ Y hY e he w hw with ⟨x, hx, rfl⟩ | hc' | hd
      · refine Or.inl ⟨x, (FormalRV.Contract.CircIR.mem_wires_cifPar env aenv v n c q b x).mpr
          (Or.inl ?_), rfl⟩
        rwa [FormalRV.QParam.parLeaf_wires_env aenv _
          ((v, (GExpr.lit 0).eval env aenv + 0) :: env) b hpb hb]
      · exact Or.inr (Or.inl hc')
      · rcases List.mem_append.mp hd with hd | hd
        · obtain ⟨j, hj, hjw⟩ := List.mem_filterMap.mp hd
          by_cases hqj : q.eval ((v, j) :: env) aenv = true
          · rw [ite_eq_left hqj, Option.some.injEq] at hjw
            exact Or.inl ⟨c.eval ((v, j) :: env) aenv,
              (FormalRV.Contract.CircIR.mem_wires_cifPar env aenv v n c q b _).mpr
                (Or.inr ⟨j, List.mem_range.mp hj, hqj, Or.inl rfl⟩), hjw.symm⟩
          · rw [ite_eq_right hqj] at hjw; exact absurd hjw (by simp)
        · exact Or.inr (Or.inr hd)
  | call _ _ _ | ite _ _ _ _ _ | forRange _ _ _ _ _ | forRangeH _ _ _ _ _
  | forRangeDown _ _ _ _ => intro h; simp [FormalRV.QParam.isGround] at h

/-- **A SUPPORT WIRE IS BELOW THE BOARD**, at the top of the walk.  This is the rung the four
    block lanes left open: every `w < bound` side condition in the ledger is discharged from it. -/
theorem supports_wire_succ_le_wireBound (env : VarEnv) (aenv : ArrEnv) (c : Circ)
    (hg : FormalRV.QParam.isGround c = true) (L : List (Bool × List Nat))
    (hL : opSupports env aenv 0 [] [] c = some L) (e : Bool × List Nat) (he : e ∈ L)
    (w : Nat) (hw : w ∈ e.2) : w + 1 ≤ Circ.wireBound env aenv c := by
  rcases opSupports_mem_wires env aenv c hg 0 [] [] L hL e he w hw with ⟨x, hx, hwx⟩ | hc | hd
  · have : w = x := by omega
    subst this
    exact mem_le_foldl_max (fun v => v + 1) (Circ.wires env aenv c) 0 w hx
  · exact absurd hc (by simp)
  · exact absurd hd (by simp)

/-! ### §24.3  Frontier of a Clifford-wrapped block. -/

theorem firstTagged_of_all_cliff : ∀ (L : List (Bool × List Nat)),
    CliffOnly L → firstTagged L = none := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons a t ih =>
      intro hall
      obtain ⟨b, s⟩ := a
      cases b
      · exact ih (fun op hop => hall op (List.mem_cons_of_mem _ hop))
      · exact absurd (hall (true, s) (List.mem_cons_self ..)) (by simp)

theorem firstTagged_cliff_wrap (A M B : List (Bool × List Nat))
    (hA : CliffOnly A) (hB : CliffOnly B) :
    firstTagged (A ++ (M ++ B)) = firstTagged M := by
  rw [firstTagged_append, firstTagged_append, firstTagged_of_all_cliff A hA,
    firstTagged_of_all_cliff B hB]
  cases firstTagged M <;> rfl

/-! ### §24.4  The `mcz` block at grover's parameters. -/

/-- The supports of ONE `mcz` at Grover's layout: the AND chain, the Clifford phase kick, the
    chain reversed.  Both `mcz` calls of an iteration — the oracle's and the diffusion's — produce
    this SAME list, which is what makes the block-to-block seam uniform. -/
def groverM (n anc : Nat) : List (Bool × List Nat) :=
  andChainSups 0 n anc []
    ++ ([(false, mczKickSup 0 n anc [])] ++ (andChainSups 0 n anc []).reverse)

theorem groverM_firstTagged (n anc : Nat) :
    firstTagged (groverM n anc) = some (andChainSeed 0 anc []) := by
  rw [groverM, firstTagged_append, andChain_firstTagged]
  rfl

theorem groverM_lastTagged (n anc : Nat) (p : Option (List Nat)) :
    lastTagged p (groverM n anc) = some (andChainSeed 0 anc []) := by
  rw [groverM, lastTagged_palindrome_mid _ _ p rfl, andChain_firstTagged]
  rfl

theorem groverM_kick_mem (n anc : Nat) : (false, mczKickSup 0 n anc []) ∈ groverM n anc := by
  refine List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_self ..))

theorem groverM_ripple (bound n anc : Nat) (hb : anc + (n - 2) < bound) (p : Option (List Nat))
    (hp : ∀ l, p = some l → ∃ w, w ∈ l ∧ w ∈ andChainSeed 0 anc [] ∧ w < bound) :
    Ripple bound p (groverM n anc) := by
  have hb0 : 0 + anc + (n - 2) < bound := by omega
  exact (mcz_ripple_pos bound (andChainSups 0 n anc []) (andChainSeed 0 anc [])
    (mczKickSup 0 n anc []) p (andChain_firstTagged 0 n anc [])
    (andChain_ripple_none bound 0 n anc [] hb0)
    (andChain_lastTagged_mem bound 0 n anc [] hb0 none) hp).1

theorem groverM_ripple_none (bound n anc : Nat) (hb : anc + (n - 2) < bound) :
    Ripple bound none (groverM n anc) :=
  groverM_ripple bound n anc hb none (fun _ hl => absurd hl (by simp))

theorem groverM_ripple_seed (bound n anc : Nat) (hb : anc + (n - 2) < bound) :
    Ripple bound (some (andChainSeed 0 anc [])) (groverM n anc) := by
  refine groverM_ripple bound n anc hb (some (andChainSeed 0 anc [])) ?_
  intro l hl
  obtain rfl : andChainSeed 0 anc [] = l := Option.some_inj.mp hl
  exact ⟨0, List.mem_cons_self .., List.mem_cons_self .., by omega⟩

/-! ### §24.5  One `k`-loop trip. -/

theorem groverEnv_n (n k s anc rec j : Nat) :
    (GExpr.var "n").eval (("t", j) :: groverEnv n k s anc rec) [] = n := rfl

theorem groverEnv_anc (n k s anc rec j : Nat) :
    (GExpr.var "anc").eval (("t", j) :: groverEnv n k s anc rec) [] = anc := rfl

/-- The supports of ONE iteration of the `k`-loop, named. -/
def groverIterSups (n k s anc rec j : Nat) : List (Bool × List Nat) :=
  (opSupports (groverEnv n k s anc rec) [] 0 [] []
    (elabAt groverGenv [] 29 (("t", j) :: groverEnv n k s anc rec) groverIterBody)).getD []

/-- **ONE GROVER ITERATION: VALUE, FRONTIERS, THE KICK ENTRY, AND — GIVEN THE BOARD WIDTH —
    THE RIPPLE.**  Mirrors `iter_cost` (§13.7) block for block, at the same fuel offsets, and
    carries the two-environment split the same way: the body elaborates under the loop binder and
    the walk runs at the OUTER environment, reconciled by `opSupports_env_irrel`. -/
theorem grover_iter_block (n k s anc rec j : Nat) (h3 : 3 ≤ n) :
    opSupports (groverEnv n k s anc rec) [] 0 [] []
        (elabAt groverGenv [] 29 (("t", j) :: groverEnv n k s anc rec) groverIterBody)
      = some (groverIterSups n k s anc rec j)
    ∧ firstTagged (groverIterSups n k s anc rec j) = some (andChainSeed 0 anc [])
    ∧ lastTagged none (groverIterSups n k s anc rec j) = some (andChainSeed 0 anc [])
    ∧ (false, mczKickSup 0 n anc []) ∈ groverIterSups n k s anc rec j
    ∧ ∀ bound : Nat, anc + (n - 2) < bound →
        Ripple bound none (groverIterSups n k s anc rec j) := by
  have hMo : opSupports (("t", j) :: groverEnv n k s anc rec) [] 0 [] []
      (elabAt groverGenv [] 25 (("t", j) :: groverEnv n k s anc rec)
        (Circ.call "mcz" [GExpr.lit n, GExpr.lit anc] MapExpr.idM))
      = some (groverM n anc) :=
    mcz_supports_pos [] (("t", j) :: groverEnv n k s anc rec) 16 (.lit n) (.lit anc) 0 []
      (andChainSups 0 n anc []) h3
      (fun g => andChain_supports [] (("t", j) :: groverEnv n k s anc rec) g
        (.lit n) (.lit anc) 0 [])
  have hMd : opSupports (("t", j) :: groverEnv n k s anc rec) [] 0 [] []
      (elabAt groverGenv [] 25 (("t", j) :: groverEnv n k s anc rec)
        (Circ.call "mcz" [GExpr.var "n", GExpr.var "anc"] MapExpr.idM))
      = some (groverM n anc) :=
    mcz_supports_pos [] (("t", j) :: groverEnv n k s anc rec) 16 (.var "n") (.var "anc") 0 []
      (andChainSups 0 n anc []) h3
      (fun g => andChain_supports [] (("t", j) :: groverEnv n k s anc rec) g
        (.lit n) (.lit anc) 0 [])
  obtain ⟨A1, B1, hOval, hA1c, hB1c⟩ :=
    groverOracle_supports [] (("t", j) :: groverEnv n k s anc rec) 16 0 []
      (.var "n") (.var "s") (.var "anc") (groverM n anc) hMo
  obtain ⟨A2, B2, hDval, hA2c, hB2c⟩ :=
    groverDiffusion_supports [] (("t", j) :: groverEnv n k s anc rec) 16 0 []
      (groverM n anc) hMd
  have hSE : opSupports (("t", j) :: groverEnv n k s anc rec) [] 0 [] []
      (elabAt groverGenv [] 29 (("t", j) :: groverEnv n k s anc rec) groverIterBody)
      = some ((A1 ++ (groverM n anc ++ B1)) ++ (A2 ++ (groverM n anc ++ B2))) := by
    show opSupports (("t", j) :: groverEnv n k s anc rec) [] 0 [] []
      (elabAt groverGenv [] (28 + 1) (("t", j) :: groverEnv n k s anc rec)
        (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
          ⨾ FormalRV.QParamSpec.Programs.groverDiffusion)) = _
    rw [FormalRV.QParam.elab_seq]
    exact opSupports_seq_eq _ [] 0 [] [] _ _ _ _ hOval hDval
  have hground : FormalRV.QParam.isGround
      (elabAt groverGenv [] 29 (("t", j) :: groverEnv n k s anc rec) groverIterBody) = true := by
    show FormalRV.QParam.isGround (elabAt groverGenv [] (28 + 1)
      (("t", j) :: groverEnv n k s anc rec)
      (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
        ⨾ FormalRV.QParamSpec.Programs.groverDiffusion)) = true
    rw [FormalRV.QParam.elab_seq]
    simp only [FormalRV.QParam.isGround, Bool.and_eq_true]
    exact ⟨groverOracle_elab_isGround [] (("t", j) :: groverEnv n k s anc rec) 16 _ _ _,
      groverDiffusion_elab_isGround [] (("t", j) :: groverEnv n k s anc rec) 15⟩
  have hS : opSupports (groverEnv n k s anc rec) [] 0 [] []
      (elabAt groverGenv [] 29 (("t", j) :: groverEnv n k s anc rec) groverIterBody)
      = some ((A1 ++ (groverM n anc ++ B1)) ++ (A2 ++ (groverM n anc ++ B2))) := by
    rw [opSupports_env_irrel [] (groverEnv n k s anc rec)
      (("t", j) :: groverEnv n k s anc rec) _ hground 0 [] []]
    exact hSE
  have hEq : groverIterSups n k s anc rec j
      = (A1 ++ (groverM n anc ++ B1)) ++ (A2 ++ (groverM n anc ++ B2)) := by
    show (opSupports (groverEnv n k s anc rec) [] 0 [] [] _).getD [] = _
    rw [hS]; rfl
  refine ⟨by rw [hEq]; exact hS, ?_, ?_, ?_, ?_⟩
  · rw [hEq, firstTagged_append, firstTagged_cliff_wrap A1 _ B1 hA1c hB1c,
      groverM_firstTagged]
    rfl
  · rw [hEq, lastTagged_append, lastTagged_cliff_wrap A1 _ B1 none hA1c hB1c,
      groverM_lastTagged, lastTagged_cliff_wrap A2 _ B2 _ hA2c hB2c, groverM_lastTagged]
  · rw [hEq]
    exact List.mem_append_left _
      (List.mem_append_right _ (List.mem_append_left _ (groverM_kick_mem n anc)))
  · intro bound hb
    rw [hEq]
    refine (Ripple_append bound _ _ none).mpr ⟨?_, ?_⟩
    · exact (Ripple_cliff_wrap bound A1 _ B1 none hA1c hB1c).mpr
        (groverM_ripple_none bound n anc hb)
    · rw [lastTagged_cliff_wrap A1 _ B1 none hA1c hB1c, groverM_lastTagged]
      exact (Ripple_cliff_wrap bound A2 _ B2 _ hA2c hB2c).mpr
        (groverM_ripple_seed bound n anc hb)

/-! ### §24.6  The whole program. -/

theorem groverEnv_top_n (n k s anc rec : Nat) :
    (GExpr.var "n").eval (groverEnv n k s anc rec) [] = n := rfl

theorem groverEnv_top_k (n k s anc rec : Nat) :
    (GExpr.var "k").eval (groverEnv n k s anc rec) [] = k := rfl

/-- The `k`-loop's supports: `k` trips, concatenated. -/
def groverKLoopSups (n k s anc rec : Nat) : List (Bool × List Nat) :=
  (List.range k).foldl (fun a j => a ++ groverIterSups n k s anc rec j) []

theorem grover_kLoop_value (n k s anc rec : Nat) (h3 : 3 ≤ n) :
    opSupports (groverEnv n k s anc rec) [] 0 [] []
        (elabAt groverGenv [] 30 (groverEnv n k s anc rec)
          (Circ.forRange "t" (.lit 0) (.var "k") groverIterBody))
      = some (groverKLoopSups n k s anc rec) := by
  show opSupports (groverEnv n k s anc rec) [] 0 [] []
    (elabAt groverGenv [] (29 + 1) (groverEnv n k s anc rec)
      (Circ.forRange "t" (.lit 0) (.var "k") groverIterBody)) = _
  rw [FormalRV.QParam.elab_forRange]
  have h0 : (GExpr.lit 0).eval (groverEnv n k s anc rec) [] = 0 := rfl
  have hk : (GExpr.var "k").eval (groverEnv n k s anc rec) [] = k := rfl
  rw [h0, hk, Nat.sub_zero]
  have hfun : (fun j => elabAt groverGenv [] 29 (("t", 0 + j) :: groverEnv n k s anc rec)
        groverIterBody)
      = (fun j => elabAt groverGenv [] 29 (("t", j) :: groverEnv n k s anc rec)
        groverIterBody) := by
    funext j; rw [Nat.zero_add]
  rw [hfun]
  exact opSupports_unrollAsc (groverEnv n k s anc rec) [] 0 [] [] _
    (groverIterSups n k s anc rec) k (fun j _ => (grover_iter_block n k s anc rec j h3).1)

theorem grover_kLoop_ripple (bound n k s anc rec : Nat) (h3 : 3 ≤ n)
    (hb : anc + (n - 2) < bound) :
    Ripple bound none (groverKLoopSups n k s anc rec) := by
  refine (Ripple_foldl_range bound (groverIterSups n k s anc rec)
    (fun _ q => q = none ∨ q = some (andChainSeed 0 anc [])) none []
    (Ripple_nil bound none) (Or.inl rfl) k ?_).1
  intro j _ q hq
  obtain ⟨-, hf, hl, -, hr⟩ := grover_iter_block n k s anc rec j h3
  refine ⟨?_, Or.inr (lastTagged_none_some _ q _ hl)⟩
  refine Ripple_refront bound _ none q (hr bound hb) ?_
  intro e he l hl'
  obtain rfl : andChainSeed 0 anc [] = e := Option.some_inj.mp (hf.symm.trans he)
  rcases hq with rfl | rfl
  · exact absurd hl' (by simp)
  · obtain rfl : andChainSeed 0 anc [] = l := Option.some_inj.mp hl'
    exact ⟨0, List.mem_cons_self .., List.mem_cons_self .., by omega⟩

/-- **THE WHOLE PROGRAM'S SUPPORTS LIST** — the opening `H` band, the `k`-loop, the record
    band.  Mirrors `groverProg_cost` (§13.7) block for block, at the same fuel offsets. -/
theorem grover_supports_value (n k s anc rec : Nat) (h3 : 3 ≤ n) :
    ∃ H R, opSupports (groverEnv n k s anc rec) [] 0 [] [] (groverElab n k s anc rec)
        = some (H ++ (groverKLoopSups n k s anc rec ++ R))
      ∧ CliffOnly H ∧ CliffOnly R := by
  obtain ⟨H, hHval, hHc⟩ := hBand_supports [] (groverEnv n k s anc rec) 29 0 [] (.var "n")
  obtain ⟨R, hRval, hRc⟩ :=
    recordBand_supports [] (groverEnv n k s anc rec) 25 0 [] (.var "n")
      ((GExpr.var "rec").add (.var "n"))
  refine ⟨H, R, ?_, hHc, hRc⟩
  show opSupports (groverEnv n k s anc rec) [] 0 [] []
    (elabAt groverGenv [] (30 + 1 + 1) (groverEnv n k s anc rec)
      (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
        ⨾ Circ.forRange "t" (.lit 0) (.var "k") groverIterBody
        ⨾ Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.mzInto (.var "i") (((GExpr.var "rec").add (.var "n")).add (.var "i"))))) = _
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
  exact opSupports_seq_eq _ [] 0 [] [] _ _ H _ hHval
    (opSupports_seq_eq _ [] 0 [] [] _ _ _ R (grover_kLoop_value n k s anc rec h3) hRval)

/-! ### §24.7  The board is wide enough — the wire-range side condition, discharged. -/

/-- **`anc + (n−2)` IS BELOW THE BOARD** whenever the chain actually exists (`3 ≤ n`,
    `1 ≤ k`).  Proved, not assumed: the `mcz` phase kick reads wire `anc + n − 3`, its support
    entry IS a member of the whole program's supports list, and `opSupports_mem_wires` puts that
    wire in `Circ.wires`, whence `mem_le_foldl_max`.

    It is FALSE at `k = 0` — there is no chain in the program then — which is exactly why the
    `k = 0` slice is closed separately (and is content-free). -/
theorem grover_anc_lt_bound (n k s anc rec : Nat) (h3 : 3 ≤ n) (hk : 1 ≤ k) :
    anc + (n - 2)
      < Circ.wireBound (groverEnv n k s anc rec) [] (groverElab n k s anc rec) + 1 := by
  obtain ⟨H, R, hWval, -, -⟩ := grover_supports_value n k s anc rec h3
  obtain ⟨-, -, -, hkick, -⟩ := grover_iter_block n k s anc rec 0 h3
  have hmemK : (false, mczKickSup 0 n anc []) ∈ groverKLoopSups n k s anc rec :=
    mem_foldl_append_of_mem (groverIterSups n k s anc rec) _ (List.range k) [] 0
      (List.mem_range.mpr hk) hkick
  have hmem : (false, mczKickSup 0 n anc [])
      ∈ H ++ (groverKLoopSups n k s anc rec ++ R) :=
    List.mem_append_right _ (List.mem_append_left _ hmemK)
  have hg : FormalRV.QParam.isGround (groverElab n k s anc rec) = true :=
    groverProg_elab_isGround (groverEnv n k s anc rec) 15
  have hle := supports_wire_succ_le_wireBound (groverEnv n k s anc rec) []
    (groverElab n k s anc rec) hg _ hWval _ hmem (0 + (anc + n - 3))
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  omega

/-! ### §24.8  `hrip` — the hypothesis of `groverRdepthFixed_of_ripple`, discharged. -/

theorem grover_ripple_core (n k s anc rec : Nat) (h3 : 3 ≤ n) (hk : 1 ≤ k) :
    Ripple (Circ.wireBound (groverEnv n k s anc rec) [] (groverElab n k s anc rec) + 1) none
      (supportsOf (groverEnv n k s anc rec) [] (groverElab n k s anc rec)) := by
  obtain ⟨H, R, hWval, hHc, hRc⟩ := grover_supports_value n k s anc rec h3
  have hsup : supportsOf (groverEnv n k s anc rec) [] (groverElab n k s anc rec)
      = H ++ (groverKLoopSups n k s anc rec ++ R) := by
    show (opSupports (groverEnv n k s anc rec) [] 0 [] [] _).getD [] = _
    rw [hWval]; rfl
  rw [hsup]
  exact (Ripple_cliff_wrap _ H _ R none hHc hRc).mpr
    (grover_kLoop_ripple _ n k s anc rec h3 (grover_anc_lt_bound n k s anc rec h3 hk))

/-- **`hrip` — PROVED, AT ABSTRACT `n`, `k`, `s`, `anc`, `rec`.**

    Three regimes, and only one of them has content:
    * `n = 2` — `mcz`'s compile-time `ite` erases the chain, no Toffoli survives
      (`grover_ripple_at_n_two`);
    * `k = 0` — the loop has no trips, no Toffoli survives (`grover_ripple_at_k_zero`);
    * `3 ≤ n ∧ 1 ≤ k` — the real claim (`grover_ripple_core`).

    The first two are discharged FROM THE TOFFOLI COUNT ALONE and therefore constrain no
    schedule; they are stated separately rather than folded in so that the vacuity is visible. -/
theorem grover_hrip : ∀ n k s anc rec : Nat, 2 ≤ n →
    Ripple (Circ.wireBound (groverEnv n k s anc rec) [] (groverElab n k s anc rec) + 1) none
      (supportsOf (groverEnv n k s anc rec) [] (groverElab n k s anc rec)) := by
  intro n k s anc rec hn
  by_cases h3 : 3 ≤ n
  · by_cases hk : 1 ≤ k
    · exact grover_ripple_core n k s anc rec h3 hk
    · obtain rfl : k = 0 := by omega
      exact grover_ripple_at_k_zero n s anc rec hn
  · obtain rfl : n = 2 := by omega
    exact grover_ripple_at_n_two k s anc rec

/-! ### §24.9  The obligation. -/

/-- **`groverRdepthFixed` — DISCHARGED.**  All three conjuncts, at every parameter point
    with `2 ≤ n`. -/
theorem groverRdepthFixed_holds : groverRdepthFixed := groverRdepthFixed_of_ripple grover_hrip

/-- **`grover_R_depth` — DISCHARGED.**  The shipped field, verbatim and unweakened:
    Toffoli depth `= 4·k·(n−2)` and `maxLayerWidth ≤ 1`, at every `n ≥ 2`, every `k`, every `s`,
    every ancilla and record base — including the DEGENERATE layouts `groverW` forbids. -/
theorem grover_R_depth_holds : grover_R_depth := by
  intro n k s anc rec hn
  obtain ⟨-, hd, hw⟩ := groverRdepthFixed_holds n k s anc rec hn
  exact ⟨hd, hw⟩

/-- **THE FIELD'S SHAPE, LITERALLY** — `grover_R_depth` unfolded, so that a later edit that
    weakened either conjunct would be a type error here. -/
theorem grover_R_depth_unfolded (n k s anc rec : Nat) (hn : 2 ≤ n) :
    toffoliDepth (groverEnv n k s anc rec) [] (groverElab n k s anc rec) = 4 * k * (n - 2)
      ∧ maxLayerWidth (groverEnv n k s anc rec) [] (groverElab n k s anc rec) ≤ 1 :=
  grover_R_depth_holds n k s anc rec hn

/-! ### §24.10  The depth column, routed onto the canonical walk.

What this section does, and what it cannot do.

`FormalRV/QParam/DepthOne.lean` establishes ONE depth path and names `Layering.circDepth?` canonical
*because it REFUSES*: `toffoliDepth`, `maxLayerWidth` and `supportsOf` all end in `.getD []`, so on a
program the walk cannot analyse they read `0`, `0` and `[]` — the `supportsof-getd` class.

For MeasAdder, `measAdder_R_depth_canonical` (`MeasAdder/Depth.lean` §D5) states the depth as
`circDepth? … = some (12n − 5)` and the `ExH.circDepth` equation is derived from it.

For Grover that is not possible, because of the metric.  `groverRdepth`'s number is Toffoli
depth — Cliffords propagate ready-times but occupy no layer — while `circDepth?` is the all-gate
depth.  They are two readings of one walk (`Layering` §2 versus §5), and `Layering` has no
refusing reading of the Toffoli metric.  Restating `4k(n−2)` on `circDepth?` would be a false claim
about a different number, and defining a refusing Toffoli depth here would fork the depth layer,
which `DepthOne` exists to prevent.

So what is routed here is the part common to both readings: the walk.
`grover_supportsOf_is_the_accepted_walk` shows the `.getD []` in `toffoliDepth`/`maxLayerWidth`
never fires, and `grover_circDepth_canonical` shows the canonical refusing object accepts this
program and computes the ASAP depth of that same list.  No depth number is re-proved and none is
added. -/

/-- **THE `.getD []` NEVER FIRES ON GROVER.**  `supportsOf` is what `toffoliDepth` and
    `maxLayerWidth` fold, and here it IS the walk's value, not the `[]` default — so both shipped
    conjuncts are readings of a walk that succeeded.  Transported from `grover_R_depth_sups`. -/
theorem grover_supportsOf_is_the_accepted_walk (n k s anc rec : Nat) (hn : 2 ≤ n) :
    opSupports (groverEnv n k s anc rec) [] 0 [] [] (groverElab n k s anc rec)
      = some (supportsOf (groverEnv n k s anc rec) [] (groverElab n k s anc rec)) := by
  obtain ⟨sups, h⟩ := grover_R_depth_sups n k s anc rec hn
  show _ = some ((opSupports (groverEnv n k s anc rec) [] 0 [] []
    (groverElab n k s anc rec)).getD [])
  rw [h]
  rfl

/-- **THE CANONICAL DEPTH OBJECT ACCEPTS GROVER**, and its value is the ASAP depth of the very
    list `toffoliDepth` folds.  This is NOT `4k(n−2)`: that is the Toffoli-layer count, this is
    the all-gate depth.  Stating it keeps Grover on `Layering.circDepth?` without inventing a
    number nobody proved. -/
theorem grover_circDepth_canonical (n k s anc rec : Nat) (hn : 2 ≤ n) :
    circDepth? (groverEnv n k s anc rec) [] (groverElab n k s anc rec)
      = some (asapDepth ((supportsOf (groverEnv n k s anc rec) []
          (groverElab n k s anc rec)).map Prod.snd)) := by
  show (opSupports (groverEnv n k s anc rec) [] 0 [] [] (groverElab n k s anc rec)).map _ = _
  rw [grover_supportsOf_is_the_accepted_walk n k s anc rec hn]
  rfl

/-- **`grover_R_depth`, WITH ITS WALK.**  The shipped pair, plus the two facts that say the
    pair is about an analysed circuit: the walk accepted (so `supportsOf` is its value) and the
    canonical refusing depth object does not refuse.  `groverRdepthFixed`'s conjunct 1 is the same
    content in `∃`-form; this is the version stated on `Layering.circDepth?`. -/
theorem grover_R_depth_on_the_accepted_walk (n k s anc rec : Nat) (hn : 2 ≤ n) :
    opSupports (groverEnv n k s anc rec) [] 0 [] [] (groverElab n k s anc rec)
        = some (supportsOf (groverEnv n k s anc rec) [] (groverElab n k s anc rec))
      ∧ (circDepth? (groverEnv n k s anc rec) [] (groverElab n k s anc rec)).isSome = true
      ∧ toffoliDepth (groverEnv n k s anc rec) [] (groverElab n k s anc rec) = 4 * k * (n - 2)
      ∧ maxLayerWidth (groverEnv n k s anc rec) [] (groverElab n k s anc rec) ≤ 1 := by
  refine ⟨grover_supportsOf_is_the_accepted_walk n k s anc rec hn, ?_,
    (grover_R_depth_holds n k s anc rec hn).1, (grover_R_depth_holds n k s anc rec hn).2⟩
  rw [grover_circDepth_canonical n k s anc rec hn]
  rfl


end FormalRV.Examples.Grover.Spec

/-! ### The gate. -/

#verify_clean FormalRV.Shor.Program.Layering.Serial.mem_foldl_append_acc
#verify_clean FormalRV.Shor.Program.Layering.Serial.mem_foldl_append_of_mem
#verify_clean FormalRV.Shor.Program.Layering.Serial.Ripple_refront
#verify_clean FormalRV.Shor.Program.Layering.Serial.Ripple_repeat
#verify_clean FormalRV.Shor.Program.Layering.Serial.Ripple_repeat_gen
#verify_clean FormalRV.Shor.Program.Layering.Serial.Ripple_unrollAsc
#verify_clean FormalRV.Shor.Program.Layering.Serial.Ripple_foldl_range
#verify_clean FormalRV.Shor.Program.Layering.Serial.lastTagged_of_all_cliff
#verify_clean FormalRV.Examples.Grover.Spec.opSupports_reverse
#verify_clean FormalRV.Examples.Grover.Spec.andChain_supports
#verify_clean FormalRV.Examples.Grover.Spec.andChain_ripple
#verify_clean FormalRV.Examples.Grover.Spec.mcz_supports_pos
#verify_clean FormalRV.Examples.Grover.Spec.mcz_ripple_pos
#verify_clean FormalRV.Examples.Grover.Spec.groverOracle_supports
#verify_clean FormalRV.Examples.Grover.Spec.groverDiffusion_supports
#verify_clean FormalRV.Examples.Grover.Spec.Ripple_cliff_wrap
#verify_clean FormalRV.Examples.Grover.Spec.lastTagged_cliff_wrap
#verify_clean FormalRV.Examples.Grover.Spec.hBand_supports
#verify_clean FormalRV.Examples.Grover.Spec.recordBand_supports
#verify_clean FormalRV.Examples.Grover.Spec.eval_lit_env_irrel
#verify_clean FormalRV.Examples.Grover.Spec.opSupports_env_irrel
#verify_clean FormalRV.Examples.Grover.Spec.opSupports_mem_wires
#verify_clean FormalRV.Examples.Grover.Spec.supports_wire_succ_le_wireBound
#verify_clean FormalRV.Examples.Grover.Spec.firstTagged_of_all_cliff
#verify_clean FormalRV.Examples.Grover.Spec.firstTagged_cliff_wrap
#verify_clean FormalRV.Examples.Grover.Spec.groverM_firstTagged
#verify_clean FormalRV.Examples.Grover.Spec.groverM_lastTagged
#verify_clean FormalRV.Examples.Grover.Spec.groverM_kick_mem
#verify_clean FormalRV.Examples.Grover.Spec.groverM_ripple
#verify_clean FormalRV.Examples.Grover.Spec.groverM_ripple_none
#verify_clean FormalRV.Examples.Grover.Spec.groverM_ripple_seed
#verify_clean FormalRV.Examples.Grover.Spec.groverEnv_n
#verify_clean FormalRV.Examples.Grover.Spec.groverEnv_anc
#verify_clean FormalRV.Examples.Grover.Spec.grover_iter_block
#verify_clean FormalRV.Examples.Grover.Spec.groverEnv_top_n
#verify_clean FormalRV.Examples.Grover.Spec.groverEnv_top_k
#verify_clean FormalRV.Examples.Grover.Spec.grover_kLoop_value
#verify_clean FormalRV.Examples.Grover.Spec.grover_kLoop_ripple
#verify_clean FormalRV.Examples.Grover.Spec.grover_supports_value
#verify_clean FormalRV.Examples.Grover.Spec.grover_anc_lt_bound
#verify_clean FormalRV.Examples.Grover.Spec.grover_ripple_core
#verify_clean FormalRV.Examples.Grover.Spec.grover_hrip
#verify_clean FormalRV.Examples.Grover.Spec.groverRdepthFixed_holds
#verify_clean FormalRV.Examples.Grover.Spec.grover_R_depth_holds
#verify_clean FormalRV.Examples.Grover.Spec.grover_R_depth_unfolded
#verify_clean FormalRV.Examples.Grover.Spec.grover_supportsOf_is_the_accepted_walk
#verify_clean FormalRV.Examples.Grover.Spec.grover_circDepth_canonical
#verify_clean FormalRV.Examples.Grover.Spec.grover_R_depth_on_the_accepted_walk
