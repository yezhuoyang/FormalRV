import FormalRV.Examples.Grover.Depth.SerialRungs

/-!
# Grover depth: the per-block supports ledgers

This part gives the supports ledger of each Grover block in `FormalRV.Examples.Grover.Spec`.
`opSupports_reverse` shows that `Circ.reverse` reverses the supports list; `andChain_supports` and
`andChain_ripple` cover the AND chain, `mcz_supports_pos` and `mcz_ripple_pos` the
compute/kick/uncompute block of `mcz`, `cliffBand_supports`, `groverOracle_supports` and
`groverDiffusion_supports` the Clifford bands, the oracle and the diffusion, and `kLoop_ripple` the
`k`-loop. The Toffoli-free slices are `grover_ripple_at_k_zero` and `grover_ripple_at_n_two`.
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

/-! ## §13.2′  `Circ.reverse` reverses the supports list.  (foundation lane, bonus rung) -/

/-- **`ctrls` is pinned to `[]`; the ∀-`ctrls` form is false.**

    A leaf under `n` controls emits one entry per emitted block — `blockSupports s (ctrlBlocks …)`,
    which is `replicate x (true, s) ++ replicate r (false, s)` — and that list is not equal to its
    own reverse whenever `r > 0` and `x > 0`.  Counterexample to the ∀-`ctrls` form:
    `c = Circ.CCX a b d`, `ctrls = [w]`.  `c.reverse = c`, so the left side is
    `blockSupports s (6, 9)` — six `true` then nine `false` — and the right side is its reverse,
    nine `false` then six `true`.

    Pinning costs nothing.  `cRev` is `false` on `.ctrl` (see the refuted group at the end of the
    induction), so `ctrls` never grows inside this induction, and the only call site
    (`mcz_supports_*`, below) passes `[]`.  `deps` stays universally quantified: it grows only at
    `.cif`, which `cRev` also refuses, but it costs nothing to keep. -/
theorem opSupports_reverse (env : VarEnv) (aenv : ArrEnv) :
    ∀ (c : Circ) (off : Nat) (deps : List Nat), cRev c = true →
      opSupports env aenv off [] deps c.reverse
        = (opSupports env aenv off [] deps c).map List.reverse := by
  intro c
  induction c with
  | skip => intro off deps _; rfl
  | X _ => intro off deps _; rfl
  | CX _ _ => intro off deps _; rfl
  | CCX _ _ _ => intro off deps _; rfl
  | H _ => intro off deps _; rfl
  | Rz _ _ => intro off deps _; rfl
  | measure _ _ => intro off deps _; rfl
  | seq a b iha ihb =>
      intro off deps h
      simp only [cRev, Bool.and_eq_true] at h
      show (match opSupports env aenv off [] deps b.reverse,
                  opSupports env aenv off [] deps a.reverse with
            | some x, some y => some (x ++ y) | _, _ => none)
          = (match opSupports env aenv off [] deps a,
                  opSupports env aenv off [] deps b with
            | some x, some y => some (x ++ y) | _, _ => none).map List.reverse
      rw [iha off deps h.1, ihb off deps h.2]
      cases hA : opSupports env aenv off [] deps a <;>
        cases hB : opSupports env aenv off [] deps b <;>
        simp [List.reverse_append]
  | prim _ _ | call _ _ _ | cif _ _ _ | ctrl _ _ _ | embed _ _ _ | ite _ _ _ _ _
  | forRange _ _ _ _ _ | forRangeH _ _ _ _ _ | forRangeDown _ _ _ _ | cifPar _ _ _ _ _ _ =>
      intro _ _ h; simp [cRev] at h

/-! ## §23. The per-gadget supports ledger — block 1: the and chain.  (andchain lane) -/

def andChainSeed (off anc : Nat) (deps : List Nat) : List Nat :=
  off :: (off + 1) :: (off + anc) :: deps

def andChainCellS (off anc : Nat) (deps : List Nat) (k : Nat) : List Nat :=
  (off + (k + 2)) :: (off + (anc + k)) :: (off + (anc + k + 1)) :: deps

def andChainCell (off anc : Nat) (deps : List Nat) (k : Nat) : Bool × List Nat :=
  (true, andChainCellS off anc deps k)

def andChainSups (off n anc : Nat) (deps : List Nat) : List (Bool × List Nat) :=
  (true, andChainSeed off anc deps) :: (List.range (n - 3)).map (andChainCell off anc deps)

theorem andChainSups_6_6 :
    andChainSups 0 6 6 [] = [(true, [0,1,6]), (true, [2,6,7]), (true, [3,7,8]), (true, [4,8,9])] :=
  rfl

theorem andChainSups_8_0_degenerate :
    andChainSups 0 8 0 []
      = [(true, [0,1,0]), (true, [2,0,1]), (true, [3,1,2]), (true, [4,2,3]), (true, [5,3,4]),
         (true, [6,4,5])] := rfl

theorem andChainSups_3_3 : andChainSups 0 3 3 [] = [(true, [0,1,3])] := rfl

theorem andChain_cell_supports (aenv : ArrEnv) (env : VarEnv) (f : Nat) (anc off : Nat)
    (deps : List Nat) (k : Nat) :
    opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 1) (("j", (GExpr.lit 1).eval env aenv + k) :: env)
          (Circ.CCX ((GExpr.var "j").add (.lit 1))
            (((GExpr.lit anc).add (GExpr.var "j")).sub (.lit 1))
            ((GExpr.lit anc).add (GExpr.var "j"))))
      = some [andChainCell off anc deps k] := by
  rw [FormalRV.QParam.elab_CCX]
  show some [((true : Bool), (off + (1 + k + 1)) :: (off + (anc + (1 + k) - 1))
    :: (off + (anc + (1 + k))) :: deps)] = _
  have e1 : 1 + k + 1 = k + 2 := by omega
  have e2 : anc + (1 + k) - 1 = anc + k := by omega
  have e3 : anc + (1 + k) = anc + k + 1 := by omega
  rw [e1, e2, e3]
  rfl

theorem andChain_supports (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE ancE : GExpr)
    (off : Nat) (deps : List Nat) :
    opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 4) env (Circ.call "andChain" [nE, ancE] MapExpr.idM))
      = some (andChainSups off (nE.eval env aenv) (ancE.eval env aenv) deps) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := andChain_defines
  show opSupports env aenv off [] deps (elabAt groverGenv aenv (f + 1 + 1 + 1 + 1) env
    (Circ.call "andChain" [nE, ancE] MapExpr.idM)) = _
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (f + 1 + 1 + 1) env hfind [nE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show opSupports env aenv off [] deps (elabAt groverGenv aenv (f + 1 + 1 + 1) env
    (Circ.CCX (.lit 0) (.lit 1) (.lit (ancE.eval env aenv))
      ⨾ Circ.forRange "j" (.lit 1) ((GExpr.lit (nE.eval env aenv)).sub (.lit 2))
          (Circ.CCX ((GExpr.var "j").add (.lit 1))
            (((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j")).sub (.lit 1))
            ((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j"))))) = _
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_CCX, FormalRV.QParam.elab_forRange]
  have hseed : ∀ (a b c : Nat), opSupports env aenv off [] deps
      (Circ.CCX (.lit a) (.lit b) (.lit c))
      = some [((true : Bool), (off + a) :: (off + b) :: (off + c) :: deps)] :=
    fun _ _ _ => rfl
  have hloop := opSupports_unrollAsc_map env aenv off [] deps
    (g := fun k => elabAt groverGenv aenv (f + 1)
      (("j", (GExpr.lit 1).eval env aenv + k) :: env)
      (Circ.CCX ((GExpr.var "j").add (.lit 1))
        (((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j")).sub (.lit 1))
        ((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j"))))
    (e := andChainCell off (ancE.eval env aenv) deps)
    (m := nE.eval env aenv - 3)
    (fun k _ => andChain_cell_supports aenv env f (ancE.eval env aenv) off deps k)
  exact opSupports_seq_eq env aenv off [] deps _ _
    [((true : Bool), andChainSeed off (ancE.eval env aenv) deps)]
    ((List.range (nE.eval env aenv - 3)).map (andChainCell off (ancE.eval env aenv) deps))
    (hseed _ _ _) hloop

theorem andChain_firstTagged (off n anc : Nat) (deps : List Nat) :
    firstTagged (andChainSups off n anc deps) = some (andChainSeed off anc deps) := rfl

theorem andChain_ripple (bound off n anc : Nat) (deps : List Nat)
    (hb : off + anc + (n - 2) < bound) (p : Option (List Nat))
    (hp : ∀ l, p = some l → ∃ v, v ∈ l ∧ v ∈ andChainSeed off anc deps ∧ v < bound) :
    Ripple bound p (andChainSups off n anc deps) := by
  refine ⟨hp, ?_⟩
  have hsh : ∀ k, k + 1 < n - 3 →
      off + (anc + k + 1) ∈ andChainCellS off anc deps k
        ∧ off + (anc + k + 1) ∈ andChainCellS off anc deps (k + 1)
        ∧ off + (anc + k + 1) < bound := by
    intro k hk
    refine ⟨?_, ?_, by omega⟩
    · show off + (anc + k + 1)
        ∈ (off + (k + 2)) :: (off + (anc + k)) :: (off + (anc + k + 1)) :: deps
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · show off + (anc + k + 1)
        ∈ (off + (k + 1 + 2)) :: (off + (anc + (k + 1))) :: (off + (anc + (k + 1) + 1)) :: deps
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  refine Ripple_map_range_chain bound (n - 3) (andChainCellS off anc deps)
    (fun k => off + (anc + k + 1)) hsh (some (andChainSeed off anc deps)) ?_
  intro _ l hl
  obtain rfl : andChainSeed off anc deps = l := Option.some_inj.mp hl
  refine ⟨off + anc, ?_, ?_, by omega⟩
  · show off + anc ∈ off :: (off + 1) :: (off + anc) :: deps
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · show off + anc ∈ (off + (0 + 2)) :: (off + (anc + 0)) :: (off + (anc + 0 + 1)) :: deps
    exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

theorem andChain_ripple_none (bound off n anc : Nat) (deps : List Nat)
    (hb : off + anc + (n - 2) < bound) :
    Ripple bound none (andChainSups off n anc deps) :=
  andChain_ripple bound off n anc deps hb none (fun _ hl => absurd hl (by simp))

theorem andChain_lastTagged_short (off n anc : Nat) (deps : List Nat) (p : Option (List Nat))
    (hn : n ≤ 3) :
    lastTagged p (andChainSups off n anc deps) = some (andChainSeed off anc deps) := by
  have h : n - 3 = 0 := by omega
  show lastTagged (some (andChainSeed off anc deps))
      ((List.range (n - 3)).map (andChainCell off anc deps)) = _
  rw [h]
  rfl

theorem andChain_lastTagged_long (off n anc : Nat) (deps : List Nat) (p : Option (List Nat))
    (hn : 4 ≤ n) :
    lastTagged p (andChainSups off n anc deps) = some (andChainCellS off anc deps (n - 4)) := by
  have h : n - 3 = (n - 4) + 1 := by omega
  show lastTagged (some (andChainSeed off anc deps))
      ((List.range (n - 3)).map (andChainCell off anc deps)) = _
  rw [h]
  exact lastTagged_map_range_true_succ (andChainCellS off anc deps) (n - 4) _

theorem andChain_lastTagged_mem (bound off n anc : Nat) (deps : List Nat)
    (hb : off + anc + (n - 2) < bound) (p : Option (List Nat)) :
    ∀ l, lastTagged p (andChainSups off n anc deps) = some l → ∃ v, v ∈ l ∧ v < bound := by
  intro l hl
  by_cases hn : 4 ≤ n
  · rw [andChain_lastTagged_long off n anc deps p hn] at hl
    obtain rfl : andChainCellS off anc deps (n - 4) = l := Option.some_inj.mp hl
    exact ⟨off + (anc + (n - 4)), List.mem_cons_of_mem _ (List.mem_cons_self ..), by omega⟩
  · rw [andChain_lastTagged_short off n anc deps p (by omega)] at hl
    obtain rfl : andChainSeed off anc deps = l := Option.some_inj.mp hl
    exact ⟨off + anc, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
      by omega⟩

theorem andChain_ripple_palindrome (bound off n anc : Nat) (deps : List Nat)
    (hb : off + anc + (n - 2) < bound) (p : Option (List Nat))
    (hp : ∀ l, p = some l → ∃ v, v ∈ l ∧ v ∈ andChainSeed off anc deps ∧ v < bound) :
    Ripple bound p (andChainSups off n anc deps ++ (andChainSups off n anc deps).reverse) :=
  Ripple_append_reverse bound _ p (andChain_ripple bound off n anc deps hb p hp)
    (andChain_lastTagged_mem bound off n anc deps hb none)

theorem andChain_palindrome_lastTagged (off n anc : Nat) (deps : List Nat)
    (p : Option (List Nat)) :
    lastTagged p (andChainSups off n anc deps ++ (andChainSups off n anc deps).reverse)
      = some (andChainSeed off anc deps) :=
  lastTagged_append_reverse _ p _ (andChain_firstTagged off n anc deps)

theorem andChain_ripple_reverse (bound off n anc : Nat) (deps : List Nat)
    (hb : off + anc + (n - 2) < bound) (p q : Option (List Nat))
    (hp : ∀ l, p = some l → ∃ v, v ∈ l ∧ v ∈ andChainSeed off anc deps ∧ v < bound)
    (hq : ∀ l, lastTagged none (andChainSups off n anc deps) = some l →
            ∀ l', q = some l' → ∃ v, v ∈ l' ∧ v ∈ l ∧ v < bound) :
    Ripple bound q (andChainSups off n anc deps).reverse :=
  Ripple_reverse_gen bound _ p q (andChain_ripple bound off n anc deps hb p hp) hq

theorem andChain_countP (off n anc : Nat) (deps : List Nat) :
    (andChainSups off n anc deps).countP (fun op => op.1) = (n - 3) + 1 := by
  rw [List.countP_eq_length.mpr]
  · simp only [andChainSups, List.length_cons, List.length_map, List.length_range]
  · intro op hop
    simp only [andChainSups, List.mem_cons, List.mem_map] at hop
    rcases hop with rfl | ⟨k, -, rfl⟩ <;> rfl

theorem andChain_countP_of_three_le (off n anc : Nat) (deps : List Nat) (hn : 3 ≤ n) :
    (andChainSups off n anc deps).countP (fun op => op.1) = n - 2 := by
  rw [andChain_countP]; omega

theorem andChain_supports_countP_eq_cost_toff (aenv : ArrEnv) (env : VarEnv) (f : Nat)
    (nE ancE : GExpr) (hn : 3 ≤ nE.eval env aenv) :
    (andChainSups 0 (nE.eval env aenv) (ancE.eval env aenv) []).countP (fun op => op.1)
      = ({ t := 7 * (nE.eval env aenv - 2),
           toff := nE.eval env aenv - 2 } : Cost).toff := by
  have h := opSupports_countP_eq_costN_toff
    (elabAt groverGenv aenv (f + 4) env (Circ.call "andChain" [nE, ancE] MapExpr.idM))
    env aenv 0 [] []
  simp only [List.length_nil] at h
  rw [andChain_supports aenv env f nE ancE 0 [], andChain_cost aenv env f nE ancE hn] at h
  simpa using h

/-! Under a quantum control the AND chain has a supports list and a real Toffoli depth: 6 Toffoli
blocks per `CCX` (`Layering.blockSupports`, matching what `Circ.toBaseCom` emits).  The general
statement is `FormalRV.Examples.Grover.Spec.opSupports_isSome_iff_costN_isSome` composed with
`xCtrlCost`'s totality, so a controlled Grover block does not report the vacuous
`toffoliDepth = 0` that `supportsOf`'s `(opSupports …).getD []` gives on a refused walk. -/

theorem andChain_ripple_needs_bound :
    Ripple 5 none (andChainSups 0 4 2 []) ∧ ¬ Ripple 2 none (andChainSups 0 4 2 [])
      ∧ layerWidthsOf 5 (andChainSups 0 4 2 []) = [1, 1]
      ∧ layerWidthsOf 2 (andChainSups 0 4 2 []) = [2] := by
  refine ⟨andChain_ripple_none 5 0 4 2 [] (by omega), ?_, ?_, rfl⟩
  · intro h
    obtain ⟨w, hw1, hw2, hw3⟩ := h.2.1 [0, 1, 2] rfl
    have hw2' : w ∈ [2, 2, 3] := hw2
    simp at hw1 hw2'
    omega
  · rw [layerWidthsOf_ripple 5 _ (andChain_ripple_none 5 0 4 2 [] (by omega))]
    rfl

theorem andChain_supports_6_6_measured :
    opSupports [] [] 0 [] []
        (elabAt groverGenv [] 4 [] (Circ.call "andChain" [.lit 6, .lit 6] MapExpr.idM))
      = some [(true, [0,1,6]), (true, [2,6,7]), (true, [3,7,8]), (true, [4,8,9])] :=
  (andChain_supports [] [] 0 (.lit 6) (.lit 6) 0 []).trans rfl

theorem andChain_supports_8_0_measured :
    opSupports [] [] 0 [] []
        (elabAt groverGenv [] 4 [] (Circ.call "andChain" [.lit 8, .lit 0] MapExpr.idM))
      = some [(true, [0,1,0]), (true, [2,0,1]), (true, [3,1,2]), (true, [4,2,3]), (true, [5,3,4]),
              (true, [6,4,5])] :=
  (andChain_supports [] [] 0 (.lit 8) (.lit 0) 0 []).trans rfl

theorem andChain_supports_3_3_measured :
    opSupports [] [] 0 [] []
        (elabAt groverGenv [] 4 [] (Circ.call "andChain" [.lit 3, .lit 3] MapExpr.idM))
      = some [(true, [0,1,3])] :=
  (andChain_supports [] [] 0 (.lit 3) (.lit 3) 0 []).trans rfl

/-! ## §13S.4  `mcz`'s supports ledger.  (mcz lane) -/

def mczKickSup (off nv ancv : Nat) (deps : List Nat) : List Nat :=
  (off + (nv - 1)) :: (off + (ancv + nv - 3)) :: deps

theorem mczKick_isCliff (off nv ancv : Nat) (deps : List Nat) :
    firstTagged [(false, mczKickSup off nv ancv deps)] = none := rfl

theorem mcz_supports_pos (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE ancE : GExpr)
    (off : Nat) (deps : List Nat) (A : List (Bool × List Nat))
    (hn3 : 3 ≤ nE.eval env aenv)
    (hchain : ∀ g : Nat, opSupports env aenv off [] deps
      (elabAt groverGenv aenv (g + 4) env
        (Circ.call "andChain" [GExpr.lit (nE.eval env aenv), GExpr.lit (ancE.eval env aenv)]
          MapExpr.idM)) = some A) :
    opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 9) env (Circ.call "mcz" [nE, ancE] MapExpr.idM))
      = some (A ++ ([(false, mczKickSup off (nE.eval env aenv) (ancE.eval env aenv) deps)]
                ++ A.reverse)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := mcz_defines
  show opSupports env aenv off [] deps
    (elabAt groverGenv aenv (f + 8 + 1) env (Circ.call "mcz" [nE, ancE] MapExpr.idM)) = _
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (f + 8) env hfind [nE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show opSupports env aenv off [] deps (elabAt groverGenv aenv (f + 7 + 1) env
    (Circ.ite (GPred.nonzero ((GExpr.lit (nE.eval env aenv)).sub (.lit 2)))
      (Circ.call "andChain" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM
        ⨾ Circ.ctrl (((GExpr.lit (ancE.eval env aenv)).add
              (GExpr.lit (nE.eval env aenv))).sub (.lit 3))
            (Circ.Z ((GExpr.lit (nE.eval env aenv)).sub (.lit 1)))
        ⨾ Circ.callRev "andChain"
            [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM)
      (Circ.CZ (.lit 0) (.lit 1)))) = _
  rw [FormalRV.QParam.elab_ite]
  have hb : (GPred.nonzero ((GExpr.lit (nE.eval env aenv)).sub (.lit 2))).eval env aenv = true := by
    simp only [GPred.eval, nexpr_eval, bne_iff_ne, ne_eq]
    omega
  rw [if_pos hb, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
  have hA : opSupports env aenv off [] deps
      (elabAt groverGenv aenv (f + 6) env
        (Circ.call "andChain" [GExpr.lit (nE.eval env aenv), GExpr.lit (ancE.eval env aenv)]
          MapExpr.idM)) = some A := hchain (f + 2)
  have hB : opSupports env aenv off [] deps
      (elabAt groverGenv aenv (f + 5) env
        (Circ.ctrl (((GExpr.lit (ancE.eval env aenv)).add
            (GExpr.lit (nE.eval env aenv))).sub (.lit 3))
          (Circ.Z ((GExpr.lit (nE.eval env aenv)).sub (.lit 1)))))
      = some [(false, mczKickSup off (nE.eval env aenv) (ancE.eval env aenv) deps)] := rfl
  have hC : opSupports env aenv off [] deps
      (elabAt groverGenv aenv (f + 5) env
        (Circ.callRev "andChain"
          [GExpr.lit (nE.eval env aenv), GExpr.lit (ancE.eval env aenv)] MapExpr.idM))
      = some A.reverse := by
    -- FUEL SHIFTED BY ONE: `elab_inv` consumed a level (the node was a node); `elab_callRev`
    -- peels a NAME and leaves the call at the same fuel, so both helpers move up one.
    rw [FormalRV.QParam.elab_callRev groverGenv aenv _ env rfl,
      opSupports_reverse env aenv _ off deps (andChain_elab_cRev aenv env (f + 1) _ _),
      hchain (f + 1)]
    rfl
  exact opSupports_seq_eq env aenv off [] deps _ _ A _ hA
    (opSupports_seq_eq env aenv off [] deps _ _ _ _ hB hC)

theorem mcz_supports_two (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE ancE : GExpr)
    (off : Nat) (deps : List Nat) (hn2 : nE.eval env aenv = 2) :
    opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 9) env (Circ.call "mcz" [nE, ancE] MapExpr.idM))
      = some [(false, (off + 1) :: off :: deps)] := by
  obtain ⟨d, hfind, hparams, hbody⟩ := mcz_defines
  show opSupports env aenv off [] deps
    (elabAt groverGenv aenv (f + 8 + 1) env (Circ.call "mcz" [nE, ancE] MapExpr.idM)) = _
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (f + 8) env hfind [nE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show opSupports env aenv off [] deps (elabAt groverGenv aenv (f + 7 + 1) env
    (Circ.ite (GPred.nonzero ((GExpr.lit (nE.eval env aenv)).sub (.lit 2)))
      (Circ.call "andChain" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM
        ⨾ Circ.ctrl (((GExpr.lit (ancE.eval env aenv)).add
              (GExpr.lit (nE.eval env aenv))).sub (.lit 3))
            (Circ.Z ((GExpr.lit (nE.eval env aenv)).sub (.lit 1)))
        ⨾ Circ.callRev "andChain"
            [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM)
      (Circ.CZ (.lit 0) (.lit 1)))) = _
  rw [FormalRV.QParam.elab_ite]
  have hb : ¬ (GPred.nonzero ((GExpr.lit (nE.eval env aenv)).sub (.lit 2))).eval env aenv = true := by
    simp only [GPred.eval, nexpr_eval, bne_iff_ne, ne_eq, not_not]
    omega
  rw [if_neg hb]
  rfl

theorem mcz_two_no_toffoli (off : Nat) (deps : List Nat) :
    ([(false, (off + 1) :: off :: deps)] : List (Bool × List Nat)).countP (fun op => op.1) = 0 :=
  rfl

theorem mcz_ripple_two (bound : Nat) (off : Nat) (deps : List Nat) (p : Option (List Nat)) :
    Ripple bound p [(false, (off + 1) :: off :: deps)]
      ∧ lastTagged p [(false, (off + 1) :: off :: deps)] = p
      ∧ firstTagged [(false, (off + 1) :: off :: deps)] = none :=
  ⟨trivial, rfl, rfl⟩

theorem mcz_ripple_pos (bound : Nat) (A : List (Bool × List Nat)) (Aseed kick : List Nat)
    (p : Option (List Nat))
    (hAfirst : firstTagged A = some Aseed)
    (hArip : Ripple bound none A)
    (hAturn : ∀ l, lastTagged none A = some l → ∃ w, w ∈ l ∧ w < bound)
    (hp : ∀ l, p = some l → ∃ w, w ∈ l ∧ w ∈ Aseed ∧ w < bound) :
    Ripple bound p (A ++ ([(false, kick)] ++ A.reverse))
      ∧ lastTagged p (A ++ ([(false, kick)] ++ A.reverse)) = some Aseed
      ∧ firstTagged (A ++ ([(false, kick)] ++ A.reverse)) = some Aseed := by
  have hripA : Ripple bound p A := by
    refine Ripple_refront bound A none p hArip ?_
    intro e he l hl
    obtain rfl : Aseed = e := Option.some_inj.mp (hAfirst.symm.trans he)
    exact hp l hl
  refine ⟨Ripple_palindrome_mid bound A [(false, kick)] p rfl hripA hAturn, ?_, ?_⟩
  · rw [lastTagged_palindrome_mid A [(false, kick)] p rfl, hAfirst]; rfl
  · rw [firstTagged_append, hAfirst]; rfl

theorem mcz_ripple_seam (bound : Nat) (A : List (Bool × List Nat)) (Aseed kick : List Nat)
    (hAfirst : firstTagged A = some Aseed)
    (hArip : Ripple bound none A)
    (hAturn : ∀ l, lastTagged none A = some l → ∃ w, w ∈ l ∧ w < bound)
    (hseed : ∃ w, w ∈ Aseed ∧ w < bound) :
    Ripple bound (some Aseed) (A ++ ([(false, kick)] ++ A.reverse))
      ∧ lastTagged (some Aseed) (A ++ ([(false, kick)] ++ A.reverse)) = some Aseed := by
  obtain ⟨w, hw, hwb⟩ := hseed
  obtain ⟨h1, h2, -⟩ := mcz_ripple_pos bound A Aseed kick (some Aseed) hAfirst hArip hAturn
    (fun l hl => by obtain rfl : Aseed = l := Option.some_inj.mp hl; exact ⟨w, hw, hw, hwb⟩)
  exact ⟨h1, h2⟩

theorem mcz_supports_countP (A : List (Bool × List Nat)) (kick : List Nat) :
    (A ++ ([(false, kick)] ++ A.reverse)).countP (fun op => op.1)
      = 2 * A.countP (fun op => op.1) := by
  rw [List.countP_append, List.countP_append, List.countP_reverse]
  have h0 : ([(false, kick)] : List (Bool × List Nat)).countP (fun op => op.1) = 0 := rfl
  rw [h0]
  omega

theorem mcz_supports_ledger (bound : Nat) (aenv : ArrEnv) (env : VarEnv) (f : Nat)
    (nE ancE : GExpr) (off : Nat) (deps : List Nat)
    (hn : 2 ≤ nE.eval env aenv)
    (hchain : 3 ≤ nE.eval env aenv →
      ∃ A : List (Bool × List Nat),
        (∀ g : Nat, opSupports env aenv off [] deps
            (elabAt groverGenv aenv (g + 4) env
              (Circ.call "andChain"
                [GExpr.lit (nE.eval env aenv), GExpr.lit (ancE.eval env aenv)] MapExpr.idM))
          = some A)
        ∧ Ripple bound none A
        ∧ (∃ s, firstTagged A = some s)
        ∧ (∀ l, lastTagged none A = some l → ∃ w, w ∈ l ∧ w < bound)) :
    ∃ S : List (Bool × List Nat),
      opSupports env aenv off [] deps
          (elabAt groverGenv aenv (f + 9) env (Circ.call "mcz" [nE, ancE] MapExpr.idM)) = some S
      ∧ ∀ p : Option (List Nat),
          (∀ l, p = some l → ∀ e, firstTagged S = some e → ∃ w, w ∈ l ∧ w ∈ e ∧ w < bound) →
          Ripple bound p S ∧ lastTagged p S = Option.or (firstTagged S) p := by
  by_cases h3 : 3 ≤ nE.eval env aenv
  · obtain ⟨A, hAval, hArip, ⟨s, hAfirst⟩, hAturn⟩ := hchain h3
    refine ⟨_, mcz_supports_pos aenv env f nE ancE off deps A h3 hAval, ?_⟩
    intro p hp
    have hfS : firstTagged (A ++ ([(false,
        mczKickSup off (nE.eval env aenv) (ancE.eval env aenv) deps)] ++ A.reverse))
        = some s := by
      rw [firstTagged_append, hAfirst]; rfl
    obtain ⟨h1, h2, -⟩ := mcz_ripple_pos bound A s
      (mczKickSup off (nE.eval env aenv) (ancE.eval env aenv) deps) p hAfirst hArip hAturn
      (fun l hl => hp l hl s hfS)
    exact ⟨h1, by rw [h2, hfS]; rfl⟩
  · have hn2 : nE.eval env aenv = 2 := by omega
    refine ⟨_, mcz_supports_two aenv env f nE ancE off deps hn2, ?_⟩
    intro p _
    exact ⟨trivial, rfl⟩

theorem mcz_mid_cliff_negative_control :
    Ripple 10 none [(true, [0, 1, 4])]
      ∧ (∀ l, lastTagged none [(true, [0, 1, 4])] = some l → ∃ w, w ∈ l ∧ w < 10)
      ∧ ¬ Ripple 10 none ([(true, [0, 1, 4])] ++ ([(true, [7, 8, 9])] ++ [(true, [0, 1, 4])])) := by
  refine ⟨⟨fun l hl => absurd hl (by simp), trivial⟩, ?_, ?_⟩
  · intro l hl
    obtain rfl : [0, 1, 4] = l := Option.some_inj.mp hl
    exact ⟨0, by simp, by omega⟩
  · intro h
    have hcat : ([(true, [0, 1, 4])] ++ ([(true, [7, 8, 9])] ++ [(true, [0, 1, 4])]))
        = [(true, [0, 1, 4]), (true, [7, 8, 9]), (true, [0, 1, 4])] := rfl
    rw [hcat] at h
    obtain ⟨w, hw1, hw2, -⟩ := h.2.1 [0, 1, 4] rfl
    simp at hw1 hw2
    omega

theorem mcz_supports_evidence_6 :
    opSupports [] [] 0 [] []
        (elabAt groverGenv [] (8 + 9) [] (Circ.call "mcz" [GExpr.lit 6, GExpr.lit 6] MapExpr.idM))
      = some ([(true, [0,1,6]), (true, [2,6,7]), (true, [3,7,8]), (true, [4,8,9])]
          ++ ([(false, mczKickSup 0 6 6 [])]
              ++ [(true, [0,1,6]), (true, [2,6,7]), (true, [3,7,8]), (true, [4,8,9])].reverse)) :=
  rfl

theorem mcz_supports_evidence_6_off :
    opSupports [] [] 100 [] [88]
        (elabAt groverGenv [] (8 + 9) [] (Circ.call "mcz" [GExpr.lit 6, GExpr.lit 6] MapExpr.idM))
      = some ([(true, [100,101,106,88]), (true, [102,106,107,88]), (true, [103,107,108,88]),
               (true, [104,108,109,88])]
          ++ ([(false, mczKickSup 100 6 6 [88])]
              ++ [(true, [100,101,106,88]), (true, [102,106,107,88]), (true, [103,107,108,88]),
                  (true, [104,108,109,88])].reverse)) :=
  rfl

theorem mcz_supports_evidence_3 :
    opSupports [] [] 0 [] []
        (elabAt groverGenv [] (8 + 9) [] (Circ.call "mcz" [GExpr.lit 3, GExpr.lit 3] MapExpr.idM))
      = some ([(true, [0,1,3])] ++ ([(false, mczKickSup 0 3 3 [])]
          ++ [(true, [0,1,3])].reverse)) := rfl

theorem mcz_supports_evidence_degenerate :
    opSupports [] [] 0 [] []
        (elabAt groverGenv [] (8 + 9) [] (Circ.call "mcz" [GExpr.lit 4, GExpr.lit 0] MapExpr.idM))
      = some ([(true, [0,1,0]), (true, [2,0,1])] ++ ([(false, mczKickSup 0 4 0 [])]
          ++ [(true, [0,1,0]), (true, [2,0,1])].reverse)) := rfl

theorem mcz_supports_evidence_2 :
    opSupports [] [] 0 [] []
        (elabAt groverGenv [] (8 + 9) [] (Circ.call "mcz" [GExpr.lit 2, GExpr.lit 2] MapExpr.idM))
        = some [(false, (0 + 1) :: 0 :: [])]
      ∧ opSupports [] [] 100 [] [88]
        (elabAt groverGenv [] (8 + 9) [] (Circ.call "mcz" [GExpr.lit 2, GExpr.lit 2] MapExpr.idM))
        = some [(false, (100 + 1) :: 100 :: [88])] := ⟨rfl, rfl⟩

/-! ## §22. The Clifford bands, the oracle and the diffusion.  (bands lane) -/

def CliffOnly (L : List (Bool × List Nat)) : Prop := ∀ op ∈ L, op.1 = false

theorem CliffOnly_nil : CliffOnly [] := by
  intro op hop; exact absurd hop (by simp)

theorem CliffOnly_cons {s : List Nat} {t : List (Bool × List Nat)} (ht : CliffOnly t) :
    CliffOnly ((false, s) :: t) := by
  intro op hop
  rcases List.mem_cons.mp hop with rfl | h
  · rfl
  · exact ht op h

theorem CliffOnly_singleton (s : List Nat) : CliffOnly [(false, s)] :=
  CliffOnly_cons CliffOnly_nil

theorem CliffOnly_append {x y : List (Bool × List Nat)} (hx : CliffOnly x) (hy : CliffOnly y) :
    CliffOnly (x ++ y) := by
  intro op hop
  rcases List.mem_append.mp hop with h | h
  · exact hx op h
  · exact hy op h

theorem CliffOnly_foldl_range (L : Nat → List (Bool × List Nat)) :
    ∀ (m : Nat), (∀ k, k < m → CliffOnly (L k)) →
      ∀ acc, CliffOnly acc → CliffOnly ((List.range m).foldl (fun a k => a ++ L k) acc) := by
  intro m
  induction m with
  | zero => intro _ acc hacc; exact hacc
  | succ j ih =>
      intro hall acc hacc
      have hrange : (List.range (j + 1)).foldl (fun a k => a ++ L k) acc
          = ((List.range j).foldl (fun a k => a ++ L k) acc) ++ L j := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hrange]
      exact CliffOnly_append (ih (fun k hk => hall k (Nat.lt_succ_of_lt hk)) acc hacc)
        (hall j (Nat.lt_succ_self j))

theorem cliffBlock_ripple (bound : Nat) (S : List (Bool × List Nat)) (p : Option (List Nat))
    (h : CliffOnly S) : Ripple bound p S ∧ lastTagged p S = p :=
  ⟨Ripple_of_all_cliff bound S h p, lastTagged_of_all_cliff S h p⟩

theorem Ripple_cliff_wrap (bound : Nat) (A M B : List (Bool × List Nat)) (p : Option (List Nat))
    (hA : CliffOnly A) (hB : CliffOnly B) :
    Ripple bound p (A ++ (M ++ B)) ↔ Ripple bound p M := by
  rw [Ripple_append bound A (M ++ B) p, Ripple_append bound M B (lastTagged p A),
    lastTagged_of_all_cliff A hA p]
  constructor
  · intro h; exact h.2.1
  · intro h
    exact ⟨Ripple_of_all_cliff bound A hA p, h,
      Ripple_of_all_cliff bound B hB (lastTagged p M)⟩

theorem lastTagged_cliff_wrap (A M B : List (Bool × List Nat)) (p : Option (List Nat))
    (hA : CliffOnly A) (hB : CliffOnly B) :
    lastTagged p (A ++ (M ++ B)) = lastTagged p M := by
  rw [lastTagged_append, lastTagged_append, lastTagged_of_all_cliff A hA p,
    lastTagged_of_all_cliff B hB (lastTagged p M)]

theorem cliffBand_supports (env : VarEnv) (aenv : ArrEnv) (off : Nat) (ctrls deps : List Nat)
    (g : Nat → Circ) (m : Nat)
    (h : ∀ k, k < m → ∃ Lk, opSupports env aenv off ctrls deps (g k) = some Lk ∧ CliffOnly Lk) :
    ∃ S, opSupports env aenv off ctrls deps (FormalRV.QParam.unrollAsc g m) = some S
      ∧ CliffOnly S := by
  refine ⟨(List.range m).foldl
      (fun a k => a ++ (opSupports env aenv off ctrls deps (g k)).getD []) [], ?_, ?_⟩
  · refine opSupports_unrollAsc env aenv off ctrls deps g
      (fun k => (opSupports env aenv off ctrls deps (g k)).getD []) m (fun k hk => ?_)
    obtain ⟨Lk, h1, _⟩ := h k hk
    show opSupports env aenv off ctrls deps (g k)
      = some ((opSupports env aenv off ctrls deps (g k)).getD [])
    rw [h1]; rfl
  · refine CliffOnly_foldl_range _ m (fun k hk => ?_) [] CliffOnly_nil
    obtain ⟨Lk, h1, h2⟩ := h k hk
    show CliffOnly ((opSupports env aenv off ctrls deps (g k)).getD [])
    rw [h1]; exact h2

theorem hBand_supports (aenv : ArrEnv) (env : VarEnv) (f off : Nat) (deps : List Nat)
    (nE : GExpr) :
    ∃ S, opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 2) env
          (Circ.forRange "i" (.lit 0) nE (Circ.H (.var "i")))) = some S ∧ CliffOnly S := by
  rw [FormalRV.QParam.elab_forRange]
  refine cliffBand_supports env aenv off [] deps _ _ (fun k _ => ?_)
  refine ⟨[(false, (off + ((GExpr.lit 0).eval env aenv + k)) :: deps)], ?_,
    CliffOnly_singleton _⟩
  rw [FormalRV.QParam.elab_H]; rfl

theorem xBand_supports (aenv : ArrEnv) (env : VarEnv) (f off : Nat) (deps : List Nat)
    (nE : GExpr) :
    ∃ S, opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 2) env
          (Circ.forRange "i" (.lit 0) nE (Circ.X (.var "i")))) = some S ∧ CliffOnly S := by
  rw [FormalRV.QParam.elab_forRange]
  refine cliffBand_supports env aenv off [] deps _ _ (fun k _ => ?_)
  refine ⟨[(false, (off + ((GExpr.lit 0).eval env aenv + k)) :: deps)], ?_,
    CliffOnly_singleton _⟩
  rw [FormalRV.QParam.elab_X]; rfl

theorem xMask_supports (aenv : ArrEnv) (env : VarEnv) (f off : Nat) (deps : List Nat)
    (nE : GExpr) (sv : Nat) :
    ∃ S, opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 3) env
          (Circ.forRange "i" (.lit 0) nE
            (Circ.ite (GPred.testBit (.lit sv) (.var "i")) Circ.skip (Circ.X (.var "i")))))
      = some S ∧ CliffOnly S := by
  rw [FormalRV.QParam.elab_forRange]
  refine cliffBand_supports env aenv off [] deps _ _ (fun k _ => ?_)
  rw [FormalRV.QParam.elab_ite]
  by_cases hk : sv.testBit k = true
  · rw [if_pos (show (GPred.testBit (GExpr.lit sv) (GExpr.var "i")).eval
        (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv = true from by
        simpa [GPred.eval, nexpr_eval] using hk)]
    exact ⟨[], rfl, CliffOnly_nil⟩
  · rw [if_neg (show ¬ (GPred.testBit (GExpr.lit sv) (GExpr.var "i")).eval
        (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv = true from by
        simpa [GPred.eval, nexpr_eval] using hk)]
    exact ⟨[(false, (off + ((GExpr.lit 0).eval env aenv + k)) :: deps)], rfl,
      CliffOnly_singleton _⟩

/-- **THE CELL IS `Circ.mzInto`, NOT `Circ.mzRecord`, AND IT IS TWO OPS, NOT THREE.**

    `mzRecord q r` = `measure q q ⨾ cif q (CX q r ⨾ X q)` walked as THREE support entries — the
    self-measurement `[q, q]`, the copy `[q, r, q]` (the extra `q` is the `cif` guard, which
    `opSupports` pushes onto `deps`), and the reset `[q, q]`.

    `mzInto q r` = `measure q r ⨾ cif r (X q)` walks as TWO, both `[q, r] ++ deps`: the measurement
    writes the record slot directly (`GateLangLower.lean`'s `.measure` arm honours the record
    index) so the `CX` copy is gone.  One fewer Clifford per released qubit; the ENTRY SHAPE is
    otherwise unchanged, both entries are still `false`-tagged, and the `Circ.wires` set of the
    cell is the same `{q, r}` — which is why nothing downstream of `CliffOnly` moves. -/
theorem mzInto_cell_supports (aenv : ArrEnv) (env : VarEnv) (f off : Nat) (deps : List Nat)
    (qE rE : GExpr) :
    ∃ S, opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 4) env (Circ.mzInto qE rE)) = some S ∧ CliffOnly S := by
  refine ⟨[(false, (off + qE.eval env aenv) :: (off + rE.eval env aenv) :: deps),
           (false, (off + qE.eval env aenv) :: (off + rE.eval env aenv) :: deps)], rfl, ?_⟩
  exact CliffOnly_cons (CliffOnly_singleton _)

theorem recordBand_supports (aenv : ArrEnv) (env : VarEnv) (f off : Nat) (deps : List Nat)
    (nE recE : GExpr) :
    ∃ S, opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 5) env
          (Circ.forRange "i" (.lit 0) nE (Circ.mzInto (.var "i") (recE.add (.var "i")))))
      = some S ∧ CliffOnly S := by
  rw [FormalRV.QParam.elab_forRange]
  refine cliffBand_supports env aenv off [] deps _ _ (fun k _ => ?_)
  exact mzInto_cell_supports aenv (("i", (GExpr.lit 0).eval env aenv + k) :: env) f off deps
    (.var "i") (recE.add (.var "i"))

theorem groverOracle_supports (aenv : ArrEnv) (env : VarEnv) (f off : Nat) (deps : List Nat)
    (nE sE ancE : GExpr) (M : List (Bool × List Nat))
    (hM : opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 9) env
          (Circ.call "mcz" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM))
      = some M) :
    ∃ A B, opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 12) env
          (Circ.call "groverOracle" [nE, sE, ancE] MapExpr.idM)) = some (A ++ (M ++ B))
      ∧ CliffOnly A ∧ CliffOnly B := by
  obtain ⟨d, hfind, hparams, hbody⟩ := groverOracle_defines
  show ∃ A B, opSupports env aenv off [] deps
      (elabAt groverGenv aenv (f + 11 + 1) env
        (Circ.call "groverOracle" [nE, sE, ancE] MapExpr.idM)) = some (A ++ (M ++ B))
    ∧ CliffOnly A ∧ CliffOnly B
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (f + 11) env hfind [nE, sE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show ∃ A B, opSupports env aenv off [] deps
      (elabAt groverGenv aenv (f + 10 + 1) env
        (Circ.forRange "i" (.lit 0) (.lit (nE.eval env aenv))
            (Circ.ite (GPred.testBit (.lit (sE.eval env aenv)) (.var "i")) Circ.skip
              (Circ.X (.var "i")))
          ⨾ Circ.call "mcz" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM
          ⨾ Circ.forRange "i" (.lit 0) (.lit (nE.eval env aenv))
              (Circ.ite (GPred.testBit (.lit (sE.eval env aenv)) (.var "i")) Circ.skip
                (Circ.X (.var "i"))))) = some (A ++ (M ++ B))
    ∧ CliffOnly A ∧ CliffOnly B
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
  obtain ⟨A, hA, hAc⟩ := xMask_supports aenv env (f + 7) off deps
    (.lit (nE.eval env aenv)) (sE.eval env aenv)
  obtain ⟨B, hB, hBc⟩ := xMask_supports aenv env (f + 6) off deps
    (.lit (nE.eval env aenv)) (sE.eval env aenv)
  exact ⟨A, B, opSupports_seq_eq env aenv off [] deps _ _ A (M ++ B) hA
    (opSupports_seq_eq env aenv off [] deps _ _ M B hM hB), hAc, hBc⟩

theorem groverDiffusion_supports (aenv : ArrEnv) (env : VarEnv) (f off : Nat) (deps : List Nat)
    (M : List (Bool × List Nat))
    (hM : opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 9) env
          (Circ.call "mcz" [.var "n", .var "anc"] MapExpr.idM)) = some M) :
    ∃ A B, opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 12) env FormalRV.QParamSpec.Programs.groverDiffusion)
      = some (A ++ (M ++ B)) ∧ CliffOnly A ∧ CliffOnly B := by
  show ∃ A B, opSupports env aenv off [] deps
      (elabAt groverGenv aenv (f + 11 + 1) env
        (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
          ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.var "i"))
          ⨾ Circ.call "mcz" [.var "n", .var "anc"] MapExpr.idM
          ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.var "i"))
          ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i")))) = some (A ++ (M ++ B))
    ∧ CliffOnly A ∧ CliffOnly B
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_seq]
  obtain ⟨H1, hH1, hH1c⟩ := hBand_supports aenv env (f + 9) off deps (.var "n")
  obtain ⟨X1, hX1, hX1c⟩ := xBand_supports aenv env (f + 8) off deps (.var "n")
  obtain ⟨X2, hX2, hX2c⟩ := xBand_supports aenv env (f + 6) off deps (.var "n")
  obtain ⟨H2, hH2, hH2c⟩ := hBand_supports aenv env (f + 6) off deps (.var "n")
  have hstep := opSupports_seq_eq env aenv off [] deps _ _ H1 (X1 ++ (M ++ (X2 ++ H2))) hH1
    (opSupports_seq_eq env aenv off [] deps _ _ X1 (M ++ (X2 ++ H2)) hX1
      (opSupports_seq_eq env aenv off [] deps _ _ M (X2 ++ H2) hM
        (opSupports_seq_eq env aenv off [] deps _ _ X2 H2 hX2 hH2)))
  refine ⟨H1 ++ X1, X2 ++ H2, ?_, CliffOnly_append hH1c hX1c, CliffOnly_append hX2c hH2c⟩
  rw [List.append_assoc H1 X1 (M ++ (X2 ++ H2))]
  exact hstep

theorem groverOracle_ripple (bound : Nat) (aenv : ArrEnv) (env : VarEnv) (f off : Nat)
    (deps : List Nat) (nE sE ancE : GExpr) (M : List (Bool × List Nat)) (p : Option (List Nat))
    (hM : opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 9) env
          (Circ.call "mcz" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM))
      = some M)
    (hrip : Ripple bound p M) :
    ∃ S, opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 12) env
          (Circ.call "groverOracle" [nE, sE, ancE] MapExpr.idM)) = some S
      ∧ Ripple bound p S ∧ lastTagged p S = lastTagged p M := by
  obtain ⟨A, B, hS, hAc, hBc⟩ := groverOracle_supports aenv env f off deps nE sE ancE M hM
  exact ⟨A ++ (M ++ B), hS, (Ripple_cliff_wrap bound A M B p hAc hBc).mpr hrip,
    lastTagged_cliff_wrap A M B p hAc hBc⟩

theorem groverDiffusion_ripple (bound : Nat) (aenv : ArrEnv) (env : VarEnv) (f off : Nat)
    (deps : List Nat) (M : List (Bool × List Nat)) (p : Option (List Nat))
    (hM : opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 9) env
          (Circ.call "mcz" [.var "n", .var "anc"] MapExpr.idM)) = some M)
    (hrip : Ripple bound p M) :
    ∃ S, opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 12) env FormalRV.QParamSpec.Programs.groverDiffusion) = some S
      ∧ Ripple bound p S ∧ lastTagged p S = lastTagged p M := by
  obtain ⟨A, B, hS, hAc, hBc⟩ := groverDiffusion_supports aenv env f off deps M hM
  exact ⟨A ++ (M ++ B), hS, (Ripple_cliff_wrap bound A M B p hAc hBc).mpr hrip,
    lastTagged_cliff_wrap A M B p hAc hBc⟩

/-- **A controlled `H` is one untagged block.**

    `Circ.toBaseCom` emits a controlled `H` as one `controlled_R` block,
    `{ cliff := 2, rot := 4 }`, so the layering walk emits one untagged (non-Toffoli) operation for
    it.  This is an attributable negative control: the control does not add a Toffoli layer (the
    block is tagged `false`), but it does add the control wire to the support, so the `H`
    serialises against anything touching wire `q`. -/
theorem band_ctrls_H_is_one_untagged_block (env : VarEnv) (aenv : ArrEnv) (off q : Nat)
    (deps : List Nat) :
    opSupports env aenv off [q] deps (Circ.H (.lit 0))
      = some [(false, (off + 0) :: ([q] ++ deps))] := rfl

/-! ## §21.1. The `k`-loop rung.  (kloop lane) -/

def groverIterBody : Circ :=
  Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
    ⨾ FormalRV.QParamSpec.Programs.groverDiffusion

theorem groverIterBody_eq :
    groverIterBody
      = (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
          ⨾ FormalRV.QParamSpec.Programs.groverDiffusion) := rfl

/-- **THE RECORD SLOT IS `(rec + n) + i`, NOT `rec + i`** (the classical register is
    PRIVATE and 0-BASED at the surface, and `FormalRV/QParamSpec/Parser.lean` resolves a PROGRAM's `c[k]` to
    the physical wire `<program qubits> + k`; Grover's program width is `rec + n`, so the record
    band sits immediately above the data band).  This `rfl` is the drift detector against the
    shipped `FormalRV.QParamSpec.Programs.grover`: if the parse of `GroverLegacy.prog` ever stops having this
    shape, THIS line fails, not something downstream. -/
theorem groverProg_kLoop_eq :
    groverProg = (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
      ⨾ Circ.forRange "t" (.lit 0) (.var "k") groverIterBody
      ⨾ Circ.forRange "i" (.lit 0) (.var "n")
          (Circ.mzInto (.var "i") (((GExpr.var "rec").add (.var "n")).add (.var "i")))) := rfl

theorem kLoop_ripple (bound : Nat) (aenv : ArrEnv) (env : VarEnv) (f off : Nat)
    (ctrls deps : List Nat) (B : List (Bool × List Nat))
    (hcell : ∀ j, j < (GExpr.var "k").eval env aenv →
      opSupports env aenv off ctrls deps
        (elabAt groverGenv aenv (f + 14) (("t", j) :: env) groverIterBody) = some B)
    (hrip : Ripple bound none B)
    (hseam : ∀ e, lastTagged none B = some e → ∀ fr, firstTagged B = some fr →
      ∃ w, w ∈ e ∧ w ∈ fr ∧ w < bound) :
    opSupports env aenv off ctrls deps
        (elabAt groverGenv aenv (f + 15) env
          (Circ.forRange "t" (.lit 0) (.var "k") groverIterBody))
        = some ((List.range ((GExpr.var "k").eval env aenv)).foldl (fun a _ => a ++ B) [])
      ∧ Ripple bound none
          ((List.range ((GExpr.var "k").eval env aenv)).foldl (fun a _ => a ++ B) [])
      ∧ lastTagged none
          ((List.range ((GExpr.var "k").eval env aenv)).foldl (fun a _ => a ++ B) [])
        = (if (GExpr.var "k").eval env aenv = 0 then none else lastTagged none B) := by
  have h0 : (GExpr.lit 0).eval env aenv = 0 := rfl
  show opSupports env aenv off ctrls deps
      (elabAt groverGenv aenv (f + 14 + 1) env
        (Circ.forRange "t" (.lit 0) (.var "k") groverIterBody)) = _ ∧ _ ∧ _
  rw [FormalRV.QParam.elab_forRange, h0, Nat.sub_zero]
  have hfun : (fun j => elabAt groverGenv aenv (f + 14) (("t", 0 + j) :: env) groverIterBody)
      = (fun j => elabAt groverGenv aenv (f + 14) (("t", j) :: env) groverIterBody) := by
    funext j; rw [Nat.zero_add]
  rw [hfun]
  exact Ripple_unrollAsc_repeat bound env aenv off ctrls deps _ B _ hcell hrip hseam

theorem kLoop_supports_at_k_zero (aenv : ArrEnv) (env : VarEnv) (f off : Nat)
    (ctrls deps : List Nat) (b : Circ) (hk : (GExpr.var "k").eval env aenv = 0) :
    opSupports env aenv off ctrls deps
      (elabAt groverGenv aenv (f + 1) env (Circ.forRange "t" (.lit 0) (.var "k") b)) = some [] := by
  rw [FormalRV.QParam.elab_forRange, hk]
  rfl

theorem grover_ripple_at_k_zero (n s anc rec : Nat) (hn : 2 ≤ n) :
    Ripple (Circ.wireBound (groverEnv n 0 s anc rec) [] (groverElab n 0 s anc rec) + 1) none
      (supportsOf (groverEnv n 0 s anc rec) [] (groverElab n 0 s anc rec)) := by
  refine Ripple_of_countP_zero _ _ ?_ none
  rw [grover_supports_toffCount n 0 s anc rec hn]
  simp

theorem grover_ripple_at_n_two (k s anc rec : Nat) :
    Ripple (Circ.wireBound (groverEnv 2 k s anc rec) [] (groverElab 2 k s anc rec) + 1) none
      (supportsOf (groverEnv 2 k s anc rec) [] (groverElab 2 k s anc rec)) := by
  refine Ripple_of_countP_zero _ _ ?_ none
  rw [grover_supports_toffCount 2 k s anc rec (Nat.le_refl 2)]
  simp

end FormalRV.Examples.Grover.Spec
