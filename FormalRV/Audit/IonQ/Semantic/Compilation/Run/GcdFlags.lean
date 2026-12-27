import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdLeaves

/-!
# The flags of the recorded GCD, on words

Three steps of the binary GCD leave six flag wires.  `iqCompress6` maps them reversibly so that
the patterns the steps can leave have a clear sixth wire, and `iqGcdStore` moves the five others
into the top wires of the two GCD registers; `iqGcdFetch` and `iqDecompress6` bring them back.
None of the four measures: they only change the word.

* `bits6`, `c6bits`, `d6bits`: six bits by index, and the maps of the two gadgets on them;
  `d6_c6`: the second undoes the first.
* `compress6_run`, `decompress6_run`: the two gadgets on the six wires from `b`.
* `pairS`, `pairLoop_run`: a loop of `CX` pairs between two families of wires: wire `Q k` takes
  the XOR of the two, wire `P k` takes what `Q k` held.
* `flagWire`, `gcdStore_run`, `gcdFetch_run`: the two gadgets, the loop with the flag wires
  first and with the register wires first.
* `c6W`, `d6W`, `storeW`, `fetchW`: the four gadgets as changes of the word, each a change off
  the records (`c6W_offRec`, …) when its wires are.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Framework FormalRV.Shor.Program.GateLang
open FormalRV.Descent.Passes.GroundExec
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets)
open FormalRV.Audit.Shared.MeasAdder

variable (ae : ArrEnv) (dim : Nat) (tape : Nat → Bool)

/-! ## Six bits -/

/-- Six bits as a function of the wire's index. -/
def bits6 (x0 x1 x2 x3 x4 x5 : Bool) : Nat → Bool
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | 4 => x4
  | _ => x5

/-- A write on one wire of a segment. -/
theorem seg_update_at {b n k : Nat} (hk : k < n) (a : Nat → Bool) (v : Bool) (g : Word) :
    update (seg b n a g) (b + k) v = seg b n (fun i ↦ if i = k then v else a i) g := by
  funext u
  by_cases hu : u = b + k
  · subst hu
    rw [update_eq, seg_at hk, ite_eq_left rfl]
  · rw [update_neq _ _ _ _ hu]
    by_cases hin : b ≤ u ∧ u < b + n
    · rw [seg_in hin.1 hin.2, seg_in hin.1 hin.2, ite_eq_right (by omega)]
    · rw [seg_out (by omega), seg_out (by omega)]

section Six

variable {b : Nat} {x0 x1 x2 x3 x4 x5 : Bool} {g : Word}

theorem b6r0 : seg b 6 (bits6 x0 x1 x2 x3 x4 x5) g b = x0 := by
  rw [seg_in (Nat.le_refl b) (by omega), Nat.sub_self]
  rfl

theorem b6r1 : seg b 6 (bits6 x0 x1 x2 x3 x4 x5) g (b + 1) = x1 := by
  rw [seg_at (by omega)]
  rfl

theorem b6r2 : seg b 6 (bits6 x0 x1 x2 x3 x4 x5) g (b + 2) = x2 := by
  rw [seg_at (by omega)]
  rfl

theorem b6r3 : seg b 6 (bits6 x0 x1 x2 x3 x4 x5) g (b + 3) = x3 := by
  rw [seg_at (by omega)]
  rfl

theorem b6r4 : seg b 6 (bits6 x0 x1 x2 x3 x4 x5) g (b + 4) = x4 := by
  rw [seg_at (by omega)]
  rfl

theorem b6r5 : seg b 6 (bits6 x0 x1 x2 x3 x4 x5) g (b + 5) = x5 := by
  rw [seg_at (by omega)]
  rfl

theorem b6w0 (v : Bool) :
    update (seg b 6 (bits6 x0 x1 x2 x3 x4 x5) g) b v = seg b 6 (bits6 v x1 x2 x3 x4 x5) g := by
  have h := seg_update_at (b := b) (k := 0) (by omega : 0 < 6) (bits6 x0 x1 x2 x3 x4 x5) v g
  rw [show b + 0 = b from rfl] at h
  rw [h]
  exact seg_congr fun i hi ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem b6w1 (v : Bool) :
    update (seg b 6 (bits6 x0 x1 x2 x3 x4 x5) g) (b + 1) v = seg b 6 (bits6 x0 v x2 x3 x4 x5) g := by
  have h := seg_update_at (b := b) (k := 1) (by omega : 1 < 6) (bits6 x0 x1 x2 x3 x4 x5) v g
  rw [show b + 1 = b + 1 from rfl] at h
  rw [h]
  exact seg_congr fun i hi ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem b6w2 (v : Bool) :
    update (seg b 6 (bits6 x0 x1 x2 x3 x4 x5) g) (b + 2) v = seg b 6 (bits6 x0 x1 v x3 x4 x5) g := by
  have h := seg_update_at (b := b) (k := 2) (by omega : 2 < 6) (bits6 x0 x1 x2 x3 x4 x5) v g
  rw [show b + 2 = b + 2 from rfl] at h
  rw [h]
  exact seg_congr fun i hi ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem b6w3 (v : Bool) :
    update (seg b 6 (bits6 x0 x1 x2 x3 x4 x5) g) (b + 3) v = seg b 6 (bits6 x0 x1 x2 v x4 x5) g := by
  have h := seg_update_at (b := b) (k := 3) (by omega : 3 < 6) (bits6 x0 x1 x2 x3 x4 x5) v g
  rw [show b + 3 = b + 3 from rfl] at h
  rw [h]
  exact seg_congr fun i hi ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem b6w4 (v : Bool) :
    update (seg b 6 (bits6 x0 x1 x2 x3 x4 x5) g) (b + 4) v = seg b 6 (bits6 x0 x1 x2 x3 v x5) g := by
  have h := seg_update_at (b := b) (k := 4) (by omega : 4 < 6) (bits6 x0 x1 x2 x3 x4 x5) v g
  rw [show b + 4 = b + 4 from rfl] at h
  rw [h]
  exact seg_congr fun i hi ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem b6w5 (v : Bool) :
    update (seg b 6 (bits6 x0 x1 x2 x3 x4 x5) g) (b + 5) v = seg b 6 (bits6 x0 x1 x2 x3 x4 v) g := by
  have h := seg_update_at (b := b) (k := 5) (by omega : 5 < 6) (bits6 x0 x1 x2 x3 x4 x5) v g
  rw [show b + 5 = b + 5 from rfl] at h
  rw [h]
  exact seg_congr fun i hi ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Six

/-- A word is its six wires from `b` over itself. -/
theorem seg6_self (b : Nat) (g : Word) :
    g = seg b 6 (bits6 (g b) (g (b + 1)) (g (b + 2)) (g (b + 3)) (g (b + 4)) (g (b + 5))) g :=
  (seg_self fun i hi ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> rfl).symm

/-- **The six flags after `iqCompress6`.** -/
def c6bits (x0 x1 x2 x3 x4 x5 : Bool) : Nat → Bool :=
  let x0 := xor x0 x1
  let x2 := xor x2 x3
  let x4 := xor x4 x5
  let x2 := xor x2 x0
  let x3 := xor x3 x5
  let x4 := !x4
  let x5 := xor x5 (x1 && x3)
  let x4 := xor x4 x1
  let x2 := !x2
  let x5 := xor x5 (x3 && x4)
  let x1 := xor x1 (x4 && x5)
  let x0 := xor x0 (x2 && x5)
  let x5 := xor x5 (x0 && x1)
  bits6 x0 x1 x2 x3 x4 x5

/-- **The six flags after `iqDecompress6`.** -/
def d6bits (x0 x1 x2 x3 x4 x5 : Bool) : Nat → Bool :=
  let x5 := xor x5 (x0 && x1)
  let x0 := xor x0 (x2 && x5)
  let x1 := xor x1 (x4 && x5)
  let x5 := xor x5 (x3 && x4)
  let x2 := !x2
  let x4 := xor x4 x1
  let x5 := xor x5 (x1 && x3)
  let x4 := !x4
  let x3 := xor x3 x5
  let x2 := xor x2 x0
  let x4 := xor x4 x5
  let x2 := xor x2 x3
  let x0 := xor x0 x1
  bits6 x0 x1 x2 x3 x4 x5

/-- **`iqDecompress6` undoes `iqCompress6`.** -/
theorem d6_c6 (x0 x1 x2 x3 x4 x5 : Bool) :
    d6bits (c6bits x0 x1 x2 x3 x4 x5 0) (c6bits x0 x1 x2 x3 x4 x5 1) (c6bits x0 x1 x2 x3 x4 x5 2)
        (c6bits x0 x1 x2 x3 x4 x5 3) (c6bits x0 x1 x2 x3 x4 x5 4) (c6bits x0 x1 x2 x3 x4 x5 5) =
      bits6 x0 x1 x2 x3 x4 x5 := by
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> rfl

/-- **`iqCompress6` undoes `iqDecompress6`.** -/
theorem c6_d6 (x0 x1 x2 x3 x4 x5 : Bool) :
    c6bits (d6bits x0 x1 x2 x3 x4 x5 0) (d6bits x0 x1 x2 x3 x4 x5 1) (d6bits x0 x1 x2 x3 x4 x5 2)
        (d6bits x0 x1 x2 x3 x4 x5 3) (d6bits x0 x1 x2 x3 x4 x5 4) (d6bits x0 x1 x2 x3 x4 x5 5) =
      bits6 x0 x1 x2 x3 x4 x5 := by
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> rfl

/-! ## The two gadgets on six wires -/

set_option maxHeartbeats 4000000 in
/-- **`iqCompress6(b)` on words**, called on the caller's wires: the six wires from `b` take
`c6bits` of what they held. -/
theorem compress6_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (b : Nat) (hargs : args.map (fun e ↦ e.eval env ae) = [b])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hb : b + 6 ≤ dim) (s : WState)
    (hs : s.pend = none) :
    exec iqGadgets ae dim true tape (d + 2) (.call "iqCompress6" args (.gen x)) env W s =
      .st (s.setWord (seg b 6 (c6bits (s.word b) (s.word (b + 1)) (s.word (b + 2))
        (s.word (b + 3)) (s.word (b + 4)) (s.word (b + 5))) s.word)) := by
  obtain ⟨g0, hg0⟩ : ∃ g0, GadgetEnv.find iqGadgets "iqCompress6" = some g0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 1) env W s hg0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hg0
  simp at hg0
  subst hg0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  show _ = WRun.st ⟨c, seg b 6 (c6bits (g b) (g (b + 1)) (g (b + 2)) (g (b + 3)) (g (b + 4))
    (g (b + 5))) g, none, pos⟩
  conv_lhs => rw [seg6_self b g]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c, seg b 6 (bits6 (xor (g b) (g (b + 1))) (g
    (b + 1)) (g (b + 2)) (g (b + 3)) (g (b + 4)) (g (b + 5))) g, none, pos⟩) ((cx_run ae dim tape
    d _ (fun u ↦ u) _ _ (b + 1) b ?_ ?_ (by omega) (by omega) (by omega) _ rfl).trans ?_)).trans
    ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · dsimp only [WState.setWord]
    rw [b6r0, b6r1, b6w0]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c, seg b 6 (bits6 (xor (g b) (g (b + 1))) (g
    (b + 1)) (xor (g (b + 2)) (g (b + 3))) (g (b + 3)) (g (b + 4)) (g (b + 5))) g, none, pos⟩)
    ((cx_run ae dim tape d _ (fun u ↦ u) _ _ (b + 3) (b + 2) ?_ ?_ (by omega) (by omega) (by
    omega) _ rfl).trans ?_)).trans ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · dsimp only [WState.setWord]
    rw [b6r2, b6r3, b6w2]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c, seg b 6 (bits6 (xor (g b) (g (b + 1))) (g
    (b + 1)) (xor (g (b + 2)) (g (b + 3))) (g (b + 3)) (xor (g (b + 4)) (g (b + 5))) (g (b + 5)))
    g, none, pos⟩) ((cx_run ae dim tape d _ (fun u ↦ u) _ _ (b + 5) (b + 4) ?_ ?_ (by omega) (by
    omega) (by omega) _ rfl).trans ?_)).trans ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · dsimp only [WState.setWord]
    rw [b6r4, b6r5, b6w4]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c, seg b 6 (bits6 (xor (g b) (g (b + 1))) (g
    (b + 1)) (xor (xor (g (b + 2)) (g (b + 3))) (xor (g b) (g (b + 1)))) (g (b + 3)) (xor (g (b +
    4)) (g (b + 5))) (g (b + 5))) g, none, pos⟩) ((cx_run ae dim tape d _ (fun u ↦ u) _ _ b (b +
    2) ?_ ?_ (by omega) (by omega) (by omega) _ rfl).trans ?_)).trans ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · dsimp only [WState.setWord]
    rw [b6r2, b6r0, b6w2]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c, seg b 6 (bits6 (xor (g b) (g (b + 1))) (g
    (b + 1)) (xor (xor (g (b + 2)) (g (b + 3))) (xor (g b) (g (b + 1)))) (xor (g (b + 3)) (g (b +
    5))) (xor (g (b + 4)) (g (b + 5))) (g (b + 5))) g, none, pos⟩) ((cx_run ae dim tape d _ (fun u
    ↦ u) _ _ (b + 5) (b + 3) ?_ ?_ (by omega) (by omega) (by omega) _ rfl).trans ?_)).trans ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · dsimp only [WState.setWord]
    rw [b6r3, b6r5, b6w3]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c, seg b 6 (bits6 (xor (g b) (g (b + 1))) (g
    (b + 1)) (xor (xor (g (b + 2)) (g (b + 3))) (xor (g b) (g (b + 1)))) (xor (g (b + 3)) (g (b +
    5))) (!(xor (g (b + 4)) (g (b + 5)))) (g (b + 5))) g, none, pos⟩) ((x_run ae dim tape d _ (fun
    u ↦ u) _ (b + 4) ?_ (by omega) _ rfl).trans ?_)).trans ?_
  · simp [nexpr_eval]
  · dsimp only [WState.setWord]
    rw [b6r4, b6w4]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c, seg b 6 (bits6 (xor (g b) (g (b + 1))) (g
    (b + 1)) (xor (xor (g (b + 2)) (g (b + 3))) (xor (g b) (g (b + 1)))) (xor (g (b + 3)) (g (b +
    5))) (!(xor (g (b + 4)) (g (b + 5)))) (xor (g (b + 5)) ((g (b + 1)) && (xor (g (b + 3)) (g (b
    + 5)))))) g, none, pos⟩) ((ccx_run ae dim tape d _ (fun u ↦ u) _ _ _ (b + 1) (b + 3) (b + 5)
    ?_ ?_ ?_ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ rfl).trans
    ?_)).trans ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · dsimp only [WState.setWord]
    rw [b6r5, b6r1, b6r3, b6w5]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c, seg b 6 (bits6 (xor (g b) (g (b + 1))) (g
    (b + 1)) (xor (xor (g (b + 2)) (g (b + 3))) (xor (g b) (g (b + 1)))) (xor (g (b + 3)) (g (b +
    5))) (xor (!(xor (g (b + 4)) (g (b + 5)))) (g (b + 1))) (xor (g (b + 5)) ((g (b + 1)) && (xor
    (g (b + 3)) (g (b + 5)))))) g, none, pos⟩) ((cx_run ae dim tape d _ (fun u ↦ u) _ _ (b + 1) (b
    + 4) ?_ ?_ (by omega) (by omega) (by omega) _ rfl).trans ?_)).trans ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · dsimp only [WState.setWord]
    rw [b6r4, b6r1, b6w4]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c, seg b 6 (bits6 (xor (g b) (g (b + 1))) (g
    (b + 1)) (!(xor (xor (g (b + 2)) (g (b + 3))) (xor (g b) (g (b + 1))))) (xor (g (b + 3)) (g (b
    + 5))) (xor (!(xor (g (b + 4)) (g (b + 5)))) (g (b + 1))) (xor (g (b + 5)) ((g (b + 1)) &&
    (xor (g (b + 3)) (g (b + 5)))))) g, none, pos⟩) ((x_run ae dim tape d _ (fun u ↦ u) _ (b + 2)
    ?_ (by omega) _ rfl).trans ?_)).trans ?_
  · simp [nexpr_eval]
  · dsimp only [WState.setWord]
    rw [b6r2, b6w2]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c, seg b 6 (bits6 (xor (g b) (g (b + 1))) (g
    (b + 1)) (!(xor (xor (g (b + 2)) (g (b + 3))) (xor (g b) (g (b + 1))))) (xor (g (b + 3)) (g (b
    + 5))) (xor (!(xor (g (b + 4)) (g (b + 5)))) (g (b + 1))) (xor (xor (g (b + 5)) ((g (b + 1))
    && (xor (g (b + 3)) (g (b + 5))))) ((xor (g (b + 3)) (g (b + 5))) && (xor (!(xor (g (b + 4))
    (g (b + 5)))) (g (b + 1)))))) g, none, pos⟩) ((ccx_run ae dim tape d _ (fun u ↦ u) _ _ _ (b +
    3) (b + 4) (b + 5) ?_ ?_ ?_ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    _ rfl).trans ?_)).trans ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · dsimp only [WState.setWord]
    rw [b6r5, b6r3, b6r4, b6w5]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c, seg b 6 (bits6 (xor (g b) (g (b + 1)))
    (xor (g (b + 1)) ((xor (!(xor (g (b + 4)) (g (b + 5)))) (g (b + 1))) && (xor (xor (g (b + 5))
    ((g (b + 1)) && (xor (g (b + 3)) (g (b + 5))))) ((xor (g (b + 3)) (g (b + 5))) && (xor (!(xor
    (g (b + 4)) (g (b + 5)))) (g (b + 1))))))) (!(xor (xor (g (b + 2)) (g (b + 3))) (xor (g b) (g
    (b + 1))))) (xor (g (b + 3)) (g (b + 5))) (xor (!(xor (g (b + 4)) (g (b + 5)))) (g (b + 1)))
    (xor (xor (g (b + 5)) ((g (b + 1)) && (xor (g (b + 3)) (g (b + 5))))) ((xor (g (b + 3)) (g (b
    + 5))) && (xor (!(xor (g (b + 4)) (g (b + 5)))) (g (b + 1)))))) g, none, pos⟩) ((ccx_run ae
    dim tape d _ (fun u ↦ u) _ _ _ (b + 4) (b + 5) (b + 1) ?_ ?_ ?_ (by omega) (by omega) (by
    omega) (by omega) (by omega) (by omega) _ rfl).trans ?_)).trans ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · dsimp only [WState.setWord]
    rw [b6r1, b6r4, b6r5, b6w1]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c, seg b 6 (bits6 (xor (xor (g b) (g (b +
    1))) ((!(xor (xor (g (b + 2)) (g (b + 3))) (xor (g b) (g (b + 1))))) && (xor (xor (g (b + 5))
    ((g (b + 1)) && (xor (g (b + 3)) (g (b + 5))))) ((xor (g (b + 3)) (g (b + 5))) && (xor (!(xor
    (g (b + 4)) (g (b + 5)))) (g (b + 1))))))) (xor (g (b + 1)) ((xor (!(xor (g (b + 4)) (g (b +
    5)))) (g (b + 1))) && (xor (xor (g (b + 5)) ((g (b + 1)) && (xor (g (b + 3)) (g (b + 5)))))
    ((xor (g (b + 3)) (g (b + 5))) && (xor (!(xor (g (b + 4)) (g (b + 5)))) (g (b + 1)))))))
    (!(xor (xor (g (b + 2)) (g (b + 3))) (xor (g b) (g (b + 1))))) (xor (g (b + 3)) (g (b + 5)))
    (xor (!(xor (g (b + 4)) (g (b + 5)))) (g (b + 1))) (xor (xor (g (b + 5)) ((g (b + 1)) && (xor
    (g (b + 3)) (g (b + 5))))) ((xor (g (b + 3)) (g (b + 5))) && (xor (!(xor (g (b + 4)) (g (b +
    5)))) (g (b + 1)))))) g, none, pos⟩) ((ccx_run ae dim tape d _ (fun u ↦ u) _ _ _ (b + 2) (b +
    5) b ?_ ?_ ?_ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ rfl).trans
    ?_)).trans ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · dsimp only [WState.setWord]
    rw [b6r0, b6r2, b6r5, b6w0]
  refine (ccx_run ae dim tape d _ (fun u ↦ u) _ _ _ b (b + 1) (b + 5) ?_ ?_ ?_ (by omega) (by
    omega) (by omega) (by omega) (by omega) (by omega) _ rfl).trans ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  dsimp only [WState.setWord]
  rw [b6r5, b6r0, b6r1, b6w5]
  rfl

set_option maxHeartbeats 4000000 in
/-- **`iqDecompress6(b)` on words**, called on the caller's wires: the six wires from `b` take
`d6bits` of what they held. -/
theorem decompress6_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr)
    (x : GExpr) (b : Nat) (hargs : args.map (fun e ↦ e.eval env ae) = [b])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hb : b + 6 ≤ dim) (s : WState)
    (hs : s.pend = none) :
    exec iqGadgets ae dim true tape (d + 2) (.call "iqDecompress6" args (.gen x)) env W s =
      .st (s.setWord (seg b 6 (d6bits (s.word b) (s.word (b + 1)) (s.word (b + 2))
        (s.word (b + 3)) (s.word (b + 4)) (s.word (b + 5))) s.word)) := by
  obtain ⟨g0, hg0⟩ : ∃ g0, GadgetEnv.find iqGadgets "iqDecompress6" = some g0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 1) env W s hg0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hg0
  simp at hg0
  subst hg0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  show _ = WRun.st ⟨c, seg b 6 (d6bits (g b) (g (b + 1)) (g (b + 2)) (g (b + 3)) (g (b + 4))
    (g (b + 5))) g, none, pos⟩
  conv_lhs => rw [seg6_self b g]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c, seg b 6 (bits6 (g b) (g (b + 1)) (g (b +
    2)) (g (b + 3)) (g (b + 4)) (xor (g (b + 5)) ((g b) && (g (b + 1))))) g, none, pos⟩) ((ccx_run
    ae dim tape d _ (fun u ↦ u) _ _ _ b (b + 1) (b + 5) ?_ ?_ ?_ (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) _ rfl).trans ?_)).trans ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · dsimp only [WState.setWord]
    rw [b6r5, b6r0, b6r1, b6w5]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c, seg b 6 (bits6 (xor (g b) ((g (b + 2)) &&
    (xor (g (b + 5)) ((g b) && (g (b + 1)))))) (g (b + 1)) (g (b + 2)) (g (b + 3)) (g (b + 4))
    (xor (g (b + 5)) ((g b) && (g (b + 1))))) g, none, pos⟩) ((ccx_run ae dim tape d _ (fun u ↦ u)
    _ _ _ (b + 2) (b + 5) b ?_ ?_ ?_ (by omega) (by omega) (by omega) (by omega) (by omega) (by
    omega) _ rfl).trans ?_)).trans ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · dsimp only [WState.setWord]
    rw [b6r0, b6r2, b6r5, b6w0]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c, seg b 6 (bits6 (xor (g b) ((g (b + 2)) &&
    (xor (g (b + 5)) ((g b) && (g (b + 1)))))) (xor (g (b + 1)) ((g (b + 4)) && (xor (g (b + 5))
    ((g b) && (g (b + 1)))))) (g (b + 2)) (g (b + 3)) (g (b + 4)) (xor (g (b + 5)) ((g b) && (g (b
    + 1))))) g, none, pos⟩) ((ccx_run ae dim tape d _ (fun u ↦ u) _ _ _ (b + 4) (b + 5) (b + 1) ?_
    ?_ ?_ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ rfl).trans
    ?_)).trans ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · dsimp only [WState.setWord]
    rw [b6r1, b6r4, b6r5, b6w1]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c, seg b 6 (bits6 (xor (g b) ((g (b + 2)) &&
    (xor (g (b + 5)) ((g b) && (g (b + 1)))))) (xor (g (b + 1)) ((g (b + 4)) && (xor (g (b + 5))
    ((g b) && (g (b + 1)))))) (g (b + 2)) (g (b + 3)) (g (b + 4)) (xor (xor (g (b + 5)) ((g b) &&
    (g (b + 1)))) ((g (b + 3)) && (g (b + 4))))) g, none, pos⟩) ((ccx_run ae dim tape d _ (fun u ↦
    u) _ _ _ (b + 3) (b + 4) (b + 5) ?_ ?_ ?_ (by omega) (by omega) (by omega) (by omega) (by
    omega) (by omega) _ rfl).trans ?_)).trans ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · dsimp only [WState.setWord]
    rw [b6r5, b6r3, b6r4, b6w5]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c, seg b 6 (bits6 (xor (g b) ((g (b + 2)) &&
    (xor (g (b + 5)) ((g b) && (g (b + 1)))))) (xor (g (b + 1)) ((g (b + 4)) && (xor (g (b + 5))
    ((g b) && (g (b + 1)))))) (!(g (b + 2))) (g (b + 3)) (g (b + 4)) (xor (xor (g (b + 5)) ((g b)
    && (g (b + 1)))) ((g (b + 3)) && (g (b + 4))))) g, none, pos⟩) ((x_run ae dim tape d _ (fun u
    ↦ u) _ (b + 2) ?_ (by omega) _ rfl).trans ?_)).trans ?_
  · simp [nexpr_eval]
  · dsimp only [WState.setWord]
    rw [b6r2, b6w2]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c, seg b 6 (bits6 (xor (g b) ((g (b + 2)) &&
    (xor (g (b + 5)) ((g b) && (g (b + 1)))))) (xor (g (b + 1)) ((g (b + 4)) && (xor (g (b + 5))
    ((g b) && (g (b + 1)))))) (!(g (b + 2))) (g (b + 3)) (xor (g (b + 4)) (xor (g (b + 1)) ((g (b
    + 4)) && (xor (g (b + 5)) ((g b) && (g (b + 1))))))) (xor (xor (g (b + 5)) ((g b) && (g (b +
    1)))) ((g (b + 3)) && (g (b + 4))))) g, none, pos⟩) ((cx_run ae dim tape d _ (fun u ↦ u) _ _
    (b + 1) (b + 4) ?_ ?_ (by omega) (by omega) (by omega) _ rfl).trans ?_)).trans ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · dsimp only [WState.setWord]
    rw [b6r4, b6r1, b6w4]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c, seg b 6 (bits6 (xor (g b) ((g (b + 2)) &&
    (xor (g (b + 5)) ((g b) && (g (b + 1)))))) (xor (g (b + 1)) ((g (b + 4)) && (xor (g (b + 5))
    ((g b) && (g (b + 1)))))) (!(g (b + 2))) (g (b + 3)) (xor (g (b + 4)) (xor (g (b + 1)) ((g (b
    + 4)) && (xor (g (b + 5)) ((g b) && (g (b + 1))))))) (xor (xor (xor (g (b + 5)) ((g b) && (g
    (b + 1)))) ((g (b + 3)) && (g (b + 4)))) ((xor (g (b + 1)) ((g (b + 4)) && (xor (g (b + 5))
    ((g b) && (g (b + 1)))))) && (g (b + 3))))) g, none, pos⟩) ((ccx_run ae dim tape d _ (fun u ↦
    u) _ _ _ (b + 1) (b + 3) (b + 5) ?_ ?_ ?_ (by omega) (by omega) (by omega) (by omega) (by
    omega) (by omega) _ rfl).trans ?_)).trans ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · dsimp only [WState.setWord]
    rw [b6r5, b6r1, b6r3, b6w5]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c, seg b 6 (bits6 (xor (g b) ((g (b + 2)) &&
    (xor (g (b + 5)) ((g b) && (g (b + 1)))))) (xor (g (b + 1)) ((g (b + 4)) && (xor (g (b + 5))
    ((g b) && (g (b + 1)))))) (!(g (b + 2))) (g (b + 3)) (!(xor (g (b + 4)) (xor (g (b + 1)) ((g
    (b + 4)) && (xor (g (b + 5)) ((g b) && (g (b + 1)))))))) (xor (xor (xor (g (b + 5)) ((g b) &&
    (g (b + 1)))) ((g (b + 3)) && (g (b + 4)))) ((xor (g (b + 1)) ((g (b + 4)) && (xor (g (b + 5))
    ((g b) && (g (b + 1)))))) && (g (b + 3))))) g, none, pos⟩) ((x_run ae dim tape d _ (fun u ↦ u)
    _ (b + 4) ?_ (by omega) _ rfl).trans ?_)).trans ?_
  · simp [nexpr_eval]
  · dsimp only [WState.setWord]
    rw [b6r4, b6w4]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c, seg b 6 (bits6 (xor (g b) ((g (b + 2)) &&
    (xor (g (b + 5)) ((g b) && (g (b + 1)))))) (xor (g (b + 1)) ((g (b + 4)) && (xor (g (b + 5))
    ((g b) && (g (b + 1)))))) (!(g (b + 2))) (xor (g (b + 3)) (xor (xor (xor (g (b + 5)) ((g b) &&
    (g (b + 1)))) ((g (b + 3)) && (g (b + 4)))) ((xor (g (b + 1)) ((g (b + 4)) && (xor (g (b + 5))
    ((g b) && (g (b + 1)))))) && (g (b + 3))))) (!(xor (g (b + 4)) (xor (g (b + 1)) ((g (b + 4))
    && (xor (g (b + 5)) ((g b) && (g (b + 1)))))))) (xor (xor (xor (g (b + 5)) ((g b) && (g (b +
    1)))) ((g (b + 3)) && (g (b + 4)))) ((xor (g (b + 1)) ((g (b + 4)) && (xor (g (b + 5)) ((g b)
    && (g (b + 1)))))) && (g (b + 3))))) g, none, pos⟩) ((cx_run ae dim tape d _ (fun u ↦ u) _ _
    (b + 5) (b + 3) ?_ ?_ (by omega) (by omega) (by omega) _ rfl).trans ?_)).trans ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · dsimp only [WState.setWord]
    rw [b6r3, b6r5, b6w3]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c, seg b 6 (bits6 (xor (g b) ((g (b + 2)) &&
    (xor (g (b + 5)) ((g b) && (g (b + 1)))))) (xor (g (b + 1)) ((g (b + 4)) && (xor (g (b + 5))
    ((g b) && (g (b + 1)))))) (xor (!(g (b + 2))) (xor (g b) ((g (b + 2)) && (xor (g (b + 5)) ((g
    b) && (g (b + 1))))))) (xor (g (b + 3)) (xor (xor (xor (g (b + 5)) ((g b) && (g (b + 1)))) ((g
    (b + 3)) && (g (b + 4)))) ((xor (g (b + 1)) ((g (b + 4)) && (xor (g (b + 5)) ((g b) && (g (b +
    1)))))) && (g (b + 3))))) (!(xor (g (b + 4)) (xor (g (b + 1)) ((g (b + 4)) && (xor (g (b + 5))
    ((g b) && (g (b + 1)))))))) (xor (xor (xor (g (b + 5)) ((g b) && (g (b + 1)))) ((g (b + 3)) &&
    (g (b + 4)))) ((xor (g (b + 1)) ((g (b + 4)) && (xor (g (b + 5)) ((g b) && (g (b + 1)))))) &&
    (g (b + 3))))) g, none, pos⟩) ((cx_run ae dim tape d _ (fun u ↦ u) _ _ b (b + 2) ?_ ?_ (by
    omega) (by omega) (by omega) _ rfl).trans ?_)).trans ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · dsimp only [WState.setWord]
    rw [b6r2, b6r0, b6w2]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c, seg b 6 (bits6 (xor (g b) ((g (b + 2)) &&
    (xor (g (b + 5)) ((g b) && (g (b + 1)))))) (xor (g (b + 1)) ((g (b + 4)) && (xor (g (b + 5))
    ((g b) && (g (b + 1)))))) (xor (!(g (b + 2))) (xor (g b) ((g (b + 2)) && (xor (g (b + 5)) ((g
    b) && (g (b + 1))))))) (xor (g (b + 3)) (xor (xor (xor (g (b + 5)) ((g b) && (g (b + 1)))) ((g
    (b + 3)) && (g (b + 4)))) ((xor (g (b + 1)) ((g (b + 4)) && (xor (g (b + 5)) ((g b) && (g (b +
    1)))))) && (g (b + 3))))) (xor (!(xor (g (b + 4)) (xor (g (b + 1)) ((g (b + 4)) && (xor (g (b
    + 5)) ((g b) && (g (b + 1)))))))) (xor (xor (xor (g (b + 5)) ((g b) && (g (b + 1)))) ((g (b +
    3)) && (g (b + 4)))) ((xor (g (b + 1)) ((g (b + 4)) && (xor (g (b + 5)) ((g b) && (g (b +
    1)))))) && (g (b + 3))))) (xor (xor (xor (g (b + 5)) ((g b) && (g (b + 1)))) ((g (b + 3)) &&
    (g (b + 4)))) ((xor (g (b + 1)) ((g (b + 4)) && (xor (g (b + 5)) ((g b) && (g (b + 1)))))) &&
    (g (b + 3))))) g, none, pos⟩) ((cx_run ae dim tape d _ (fun u ↦ u) _ _ (b + 5) (b + 4) ?_ ?_
    (by omega) (by omega) (by omega) _ rfl).trans ?_)).trans ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · dsimp only [WState.setWord]
    rw [b6r4, b6r5, b6w4]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c, seg b 6 (bits6 (xor (g b) ((g (b + 2)) &&
    (xor (g (b + 5)) ((g b) && (g (b + 1)))))) (xor (g (b + 1)) ((g (b + 4)) && (xor (g (b + 5))
    ((g b) && (g (b + 1)))))) (xor (xor (!(g (b + 2))) (xor (g b) ((g (b + 2)) && (xor (g (b + 5))
    ((g b) && (g (b + 1))))))) (xor (g (b + 3)) (xor (xor (xor (g (b + 5)) ((g b) && (g (b + 1))))
    ((g (b + 3)) && (g (b + 4)))) ((xor (g (b + 1)) ((g (b + 4)) && (xor (g (b + 5)) ((g b) && (g
    (b + 1)))))) && (g (b + 3)))))) (xor (g (b + 3)) (xor (xor (xor (g (b + 5)) ((g b) && (g (b +
    1)))) ((g (b + 3)) && (g (b + 4)))) ((xor (g (b + 1)) ((g (b + 4)) && (xor (g (b + 5)) ((g b)
    && (g (b + 1)))))) && (g (b + 3))))) (xor (!(xor (g (b + 4)) (xor (g (b + 1)) ((g (b + 4)) &&
    (xor (g (b + 5)) ((g b) && (g (b + 1)))))))) (xor (xor (xor (g (b + 5)) ((g b) && (g (b +
    1)))) ((g (b + 3)) && (g (b + 4)))) ((xor (g (b + 1)) ((g (b + 4)) && (xor (g (b + 5)) ((g b)
    && (g (b + 1)))))) && (g (b + 3))))) (xor (xor (xor (g (b + 5)) ((g b) && (g (b + 1)))) ((g (b
    + 3)) && (g (b + 4)))) ((xor (g (b + 1)) ((g (b + 4)) && (xor (g (b + 5)) ((g b) && (g (b +
    1)))))) && (g (b + 3))))) g, none, pos⟩) ((cx_run ae dim tape d _ (fun u ↦ u) _ _ (b + 3) (b +
    2) ?_ ?_ (by omega) (by omega) (by omega) _ rfl).trans ?_)).trans ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · dsimp only [WState.setWord]
    rw [b6r2, b6r3, b6w2]
  refine (cx_run ae dim tape d _ (fun u ↦ u) _ _ (b + 1) b ?_ ?_ (by omega) (by omega) (by
    omega) _ rfl).trans ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  dsimp only [WState.setWord]
  rw [b6r0, b6r1, b6w0]
  rfl

/-! ## The flags moved into the registers -/

/-- The word after `k` pairs `CX (P i) (Q i)`, `CX (Q i) (P i)`: wire `Q i` holds the XOR of
the two, wire `P i` what `Q i` held. -/
def pairS (P Q : Nat → Nat) (g : Word) : Nat → Word
  | 0 => g
  | k + 1 => update (update (pairS P Q g k) (Q k) (xor (g (Q k)) (g (P k)))) (P k) (g (Q k))

theorem pairS_off (P Q : Nat → Nat) (g : Word) :
    ∀ (k : Nat) {u : Nat}, (∀ i < k, u ≠ P i ∧ u ≠ Q i) → pairS P Q g k u = g u
  | 0, _, _ => rfl
  | k + 1, u, h => by
      rw [pairS, update_neq _ _ _ _ (h k (Nat.lt_succ_self k)).1,
        update_neq _ _ _ _ (h k (Nat.lt_succ_self k)).2]
      exact pairS_off P Q g k (fun i hi ↦ h i (by omega))

/-- The loop reads the word on its own wires only. -/
theorem pairS_agree (P Q : Nat → Nat) {g g' : Word} :
    ∀ (k : Nat) {u : Nat}, (∀ i < k, g (P i) = g' (P i) ∧ g (Q i) = g' (Q i)) → g u = g' u →
      pairS P Q g k u = pairS P Q g' k u
  | 0, _, _, h => h
  | k + 1, u, hk, h => by
      rw [pairS, pairS, (hk k (Nat.lt_succ_self k)).1, (hk k (Nat.lt_succ_self k)).2]
      unfold update
      split_ifs
      · rfl
      · rfl
      · exact pairS_agree P Q k (fun i hi ↦ hk i (by omega)) h

/-- **The loop is a change off the records** when its wires are. -/
theorem pairS_offRec {P Q : Nat → Nat} {k cb tot : Nat}
    (hP : ∀ i < k, P i < cb ∨ cb + tot ≤ P i) (hQ : ∀ i < k, Q i < cb ∨ cb + tot ≤ Q i) :
    OffRec cb tot (fun g ↦ pairS P Q g k) :=
  ⟨fun R u h1 h2 ↦ pairS_off P Q R k (fun i hi ↦
      ⟨by have := hP i hi; omega, by have := hQ i hi; omega⟩),
    fun R R' h u hu ↦ pairS_agree P Q k (fun i hi ↦ ⟨h _ (hP i hi), h _ (hQ i hi)⟩) (h u hu)⟩

set_option maxHeartbeats 2000000 in
/-- **A loop of `CX` pairs between two families of wires**: for `k < m`, `CX (P k) (Q k)` then
`CX (Q k) (P k)`. -/
theorem pairLoop_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (v : String)
    (top a1 t1 a2 t2 : GExpr) (m : Nat) (P Q : Nat → Nat) (htop : top.eval env ae = m)
    (ha1 : ∀ k < m, W (a1.eval ((v, 0 + k) :: env) ae) = P k)
    (ht1 : ∀ k < m, W (t1.eval ((v, 0 + k) :: env) ae) = Q k)
    (ha2 : ∀ k < m, W (a2.eval ((v, 0 + k) :: env) ae) = Q k)
    (ht2 : ∀ k < m, W (t2.eval ((v, 0 + k) :: env) ae) = P k) (hP : ∀ k < m, P k < dim)
    (hQ : ∀ k < m, Q k < dim) (hPQ : ∀ i < m, ∀ j < m, P i ≠ Q j)
    (hPi : ∀ i < m, ∀ j < m, P i = P j → i = j) (hQi : ∀ i < m, ∀ j < m, Q i = Q j → i = j)
    (s : WState) (hs : s.pend = none) :
    exec iqGadgets ae dim true tape (d + 1)
        (.forRange v (.lit 0) top (.seq (.CX a1 t1) (.CX a2 t2))) env W s =
      .st (s.setWord (pairS P Q s.word m)) := by
  obtain ⟨cf, g, p, pos⟩ := s
  cases hs
  refine forRange_word iqGadgets ae dim true tape d env W ⟨cf, g, none, pos⟩ v (.lit 0) top _ m 0
    rfl (by rw [htop, Nat.zero_add]) (fun k ↦ pairS P Q g k) (fun k hk s' hs' hw' ↦ ?_) rfl rfl
  obtain ⟨c', f', p', pos'⟩ := s'
  cases hs'
  simp only at hw'
  subst hw'
  have rP : pairS P Q g k (P k) = g (P k) :=
    pairS_off P Q g k (fun i hi ↦ ⟨fun e ↦ by
      have h1 := hPi k hk i (by omega) e
      omega, hPQ k hk i (by omega)⟩)
  have rQ : pairS P Q g k (Q k) = g (Q k) :=
    pairS_off P Q g k (fun i hi ↦ ⟨fun e ↦ hPQ i (by omega) k hk e.symm, fun e ↦ by
      have h1 := hQi k hk i (by omega) e
      omega⟩)
  obtain ⟨W1, hW1⟩ : ∃ W1 : Word,
      W1 = update (pairS P Q g k) (Q k) (xor (g (Q k)) (g (P k))) := ⟨_, rfl⟩
  have r1q : W1 (Q k) = xor (g (Q k)) (g (P k)) := by rw [hW1, update_eq]
  have r1p : W1 (P k) = g (P k) := by rw [hW1, update_neq _ _ _ _ (hPQ k hk k hk), rP]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c', W1, none, pos'⟩) ((cx_run ae dim tape d _
    W a1 t1 (P k) (Q k) (ha1 k hk) (ht1 k hk) (hP k hk) (hQ k hk) (hPQ k hk k hk) _ rfl).trans
    ?_)).trans ?_
  · show WRun.st ⟨c', update (pairS P Q g k) (Q k)
      (xor (pairS P Q g k (Q k)) (pairS P Q g k (P k))), none, pos'⟩ = _
    rw [rP, rQ, hW1]
  refine (cx_run ae dim tape d _ W a2 t2 (Q k) (P k) (ha2 k hk) (ht2 k hk) (hQ k hk) (hP k hk)
    (fun e ↦ hPQ k hk k hk e.symm) _ rfl).trans ?_
  show WRun.st ⟨c', update W1 (P k) (xor (W1 (P k)) (W1 (Q k))), none, pos'⟩ = _
  rw [r1q, r1p, hW1,
    show xor (g (P k)) (xor (g (Q k)) (g (P k))) = g (Q k) by
      cases g (P k) <;> cases g (Q k) <;> rfl]
  all_goals rfl

/-- The register wire that keeps flag `i` of group `j`: the top wires of `w` and of `u` in
turn, going down. -/
def flagWire (M j uB wB i : Nat) : Nat :=
  if (5 * j + i) % 2 = 0 then wB + M - 1 - (5 * j + i) / 2 else uB + M - 1 - (5 * j + i) / 2

theorem flagWire_eval (M j uB wB i : Nat) :
    (1 - (5 * j + i) % 2) * (wB + M - 1 - (5 * j + i) / 2) +
      (5 * j + i) % 2 * (uB + M - 1 - (5 * j + i) / 2) = flagWire M j uB wB i := by
  unfold flagWire
  rcases Nat.mod_two_eq_zero_or_one (5 * j + i) with h | h <;> simp [h]

/-- A flag's register wire is one of the top wires of `w` or of `u`. -/
theorem flagWire_mem {M j uB wB i : Nat} (h : (5 * j + i) / 2 < M) :
    (wB ≤ flagWire M j uB wB i ∧ flagWire M j uB wB i < wB + M) ∨
      (uB ≤ flagWire M j uB wB i ∧ flagWire M j uB wB i < uB + M) := by
  unfold flagWire
  split_ifs <;> omega

/-- Two flags of a group have two register wires. -/
theorem flagWire_inj {M j uB wB i k : Nat} (hd : uB + M ≤ wB ∨ wB + M ≤ uB)
    (hi : (5 * j + i) / 2 < M) (hk : (5 * j + k) / 2 < M)
    (h : flagWire M j uB wB i = flagWire M j uB wB k) : i = k := by
  unfold flagWire at h
  split_ifs at h <;> omega

/-- **`iqGcdStore(M, j, uB, wB, zB)` on words**, called on the caller's wires: each of the five
flag wires from `zB` is exchanged with its register wire, which takes the XOR of the two. -/
theorem gcdStore_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (M j uB wB zB : Nat) (hargs : args.map (fun e ↦ e.eval env ae) = [M, j, uB, wB, zB])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hz : zB + 5 ≤ dim)
    (hF : ∀ k < 5, flagWire M j uB wB k < dim)
    (hFz : ∀ i < 5, ∀ k < 5, zB + i ≠ flagWire M j uB wB k)
    (hFi : ∀ i < 5, ∀ k < 5, flagWire M j uB wB i = flagWire M j uB wB k → i = k)
    (s : WState) (hs : s.pend = none) :
    exec iqGadgets ae dim true tape (d + 2) (.call "iqGcdStore" args (.gen x)) env W s =
      .st (s.setWord (pairS (fun k ↦ zB + k) (flagWire M j uB wB) s.word 5)) := by
  obtain ⟨g0, hg0⟩ : ∃ g0, GadgetEnv.find iqGadgets "iqGcdStore" = some g0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 1) env W s hg0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hg0
  simp at hg0
  subst hg0
  simp only [hargs]
  refine pairLoop_run ae dim tape d _ (fun u ↦ u) _ _ _ _ _ _ 5 (fun k ↦ zB + k)
    (flagWire M j uB wB) rfl (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    (fun k hk ↦ by show zB + k < dim; omega) hF hFz
    (fun i _ k _ e ↦ Nat.add_left_cancel e) hFi s hs
  · simp [nexpr_eval]
  · simp [nexpr_eval]
    exact flagWire_eval M j uB wB k
  · simp [nexpr_eval]
    exact flagWire_eval M j uB wB k
  · simp [nexpr_eval]

/-- **`iqGcdFetch(M, j, uB, wB, zB)` on words**, called on the caller's wires: the inverse
exchange, the flag wire taking the XOR of the two. -/
theorem gcdFetch_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (M j uB wB zB : Nat) (hargs : args.map (fun e ↦ e.eval env ae) = [M, j, uB, wB, zB])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hz : zB + 5 ≤ dim)
    (hF : ∀ k < 5, flagWire M j uB wB k < dim)
    (hFz : ∀ i < 5, ∀ k < 5, zB + i ≠ flagWire M j uB wB k)
    (hFi : ∀ i < 5, ∀ k < 5, flagWire M j uB wB i = flagWire M j uB wB k → i = k)
    (s : WState) (hs : s.pend = none) :
    exec iqGadgets ae dim true tape (d + 2) (.call "iqGcdFetch" args (.gen x)) env W s =
      .st (s.setWord (pairS (flagWire M j uB wB) (fun k ↦ zB + k) s.word 5)) := by
  obtain ⟨g0, hg0⟩ : ∃ g0, GadgetEnv.find iqGadgets "iqGcdFetch" = some g0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 1) env W s hg0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hg0
  simp at hg0
  subst hg0
  simp only [hargs]
  refine pairLoop_run ae dim tape d _ (fun u ↦ u) _ _ _ _ _ _ 5 (flagWire M j uB wB)
    (fun k ↦ zB + k) rfl (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_) hF
    (fun k hk ↦ by show zB + k < dim; omega) (fun i hi k hk e ↦ hFz k hk i hi e.symm) hFi
    (fun i _ k _ e ↦ Nat.add_left_cancel e) s hs
  · simp [nexpr_eval]
    exact flagWire_eval M j uB wB k
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · simp [nexpr_eval]
    exact flagWire_eval M j uB wB k

/-! ## The four gadgets as changes of the word -/

/-- The word after `iqCompress6(b)`. -/
def c6W (b : Nat) (g : Word) : Word :=
  seg b 6 (c6bits (g b) (g (b + 1)) (g (b + 2)) (g (b + 3)) (g (b + 4)) (g (b + 5))) g

/-- The word after `iqDecompress6(b)`. -/
def d6W (b : Nat) (g : Word) : Word :=
  seg b 6 (d6bits (g b) (g (b + 1)) (g (b + 2)) (g (b + 3)) (g (b + 4)) (g (b + 5))) g

/-- The word after `iqGcdStore(M, j, uB, wB, zB)`. -/
def storeW (M j uB wB zB : Nat) (g : Word) : Word :=
  pairS (fun k ↦ zB + k) (flagWire M j uB wB) g 5

/-- The word after `iqGcdFetch(M, j, uB, wB, zB)`. -/
def fetchW (M j uB wB zB : Nat) (g : Word) : Word :=
  pairS (flagWire M j uB wB) (fun k ↦ zB + k) g 5

theorem c6W_offRec {b cb tot : Nat} (h : b + 6 ≤ cb ∨ cb + tot ≤ b) : OffRec cb tot (c6W b) := by
  refine ⟨fun R u h1 h2 ↦ seg_out (by omega), fun R R' hR u hu ↦ ?_⟩
  unfold c6W
  rw [hR b (by omega), hR (b + 1) (by omega), hR (b + 2) (by omega), hR (b + 3) (by omega),
    hR (b + 4) (by omega), hR (b + 5) (by omega)]
  unfold seg
  split_ifs
  · rfl
  · exact hR u hu

theorem d6W_offRec {b cb tot : Nat} (h : b + 6 ≤ cb ∨ cb + tot ≤ b) : OffRec cb tot (d6W b) := by
  refine ⟨fun R u h1 h2 ↦ seg_out (by omega), fun R R' hR u hu ↦ ?_⟩
  unfold d6W
  rw [hR b (by omega), hR (b + 1) (by omega), hR (b + 2) (by omega), hR (b + 3) (by omega),
    hR (b + 4) (by omega), hR (b + 5) (by omega)]
  unfold seg
  split_ifs
  · rfl
  · exact hR u hu

/-- The flags' register wires are off the records when the two registers are. -/
theorem flagWire_offRec {M j uB wB cb tot : Nat} (hjM : (5 * j + 4) / 2 < M)
    (hu : uB + M ≤ cb ∨ cb + tot ≤ uB) (hw : wB + M ≤ cb ∨ cb + tot ≤ wB) {i : Nat}
    (hi : i < 5) : flagWire M j uB wB i < cb ∨ cb + tot ≤ flagWire M j uB wB i := by
  have h := flagWire_mem (M := M) (j := j) (uB := uB) (wB := wB) (i := i) (by omega)
  omega

theorem storeW_offRec {M j uB wB zB cb tot : Nat} (hjM : (5 * j + 4) / 2 < M)
    (hu : uB + M ≤ cb ∨ cb + tot ≤ uB) (hw : wB + M ≤ cb ∨ cb + tot ≤ wB)
    (hz : zB + 6 ≤ cb ∨ cb + tot ≤ zB) : OffRec cb tot (storeW M j uB wB zB) :=
  pairS_offRec (fun i hi ↦ by show zB + i < cb ∨ cb + tot ≤ zB + i; omega)
    (fun _ hi ↦ flagWire_offRec hjM hu hw hi)

theorem fetchW_offRec {M j uB wB zB cb tot : Nat} (hjM : (5 * j + 4) / 2 < M)
    (hu : uB + M ≤ cb ∨ cb + tot ≤ uB) (hw : wB + M ≤ cb ∨ cb + tot ≤ wB)
    (hz : zB + 6 ≤ cb ∨ cb + tot ≤ zB) : OffRec cb tot (fetchW M j uB wB zB) :=
  pairS_offRec (fun _ hi ↦ flagWire_offRec hjM hu hw hi)
    (fun i hi ↦ by show zB + i < cb ∨ cb + tot ≤ zB + i; omega)

#verify_clean compress6_run
#verify_clean decompress6_run
#verify_clean pairLoop_run
#verify_clean gcdStore_run
#verify_clean gcdFetch_run

end FormalRV.Audit.IonQ.Compilation.Run
