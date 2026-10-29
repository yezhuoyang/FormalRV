import FormalRV.Audit.Textbook.Semantic.Composition.ChainCondAdd

/-!
# Textbook Shor: the `cAddModN` row from its four callee rows

This module proves the `cAddModN` row for the circuit
`cmCondAdd ⨾ cmCompare ⨾ cmCondAdd(2^bits−N) ⨾ cmCtrlCompare ⨾ CX`, `cAddModN_from_chain`, from the callee
rows `condAdd_from_chain`, `compareConst_correct`, `condSub_from_chain` (the `condSub` row, one call to
`condAdd(bits, base, 2^bits−N, flag)`, proved here as a one-link chain) and `ctrlCompare_correct`, through
the cell-level call rule with a window (`CellStep.ofCallCells`), and closes the `condSub` and `cAddModN`
rows on the corpus's own lowering (`*_meets_its_spec`, `*_row_is_satisfiable`). The only facts cited
about the callee circuits are their locality (`*_within`) and well-typedness (`*_wellTyped`); the
mod-`N` arithmetic that makes the five stages compose (`(u + d·C) mod N`, flag back to 0) is
`cAddModN_arith`, a lemma about numbers. Changing any `ensures` text in `condAdd`, `compareConst`,
`condSub`, `ctrlCompare` or anything beneath them breaks this module. `ChainModMulConst` consumes the
`cAddModN` row.

## The shape

The caller's window is `cnCells B bits FL CT odd even fl ct`: the `condAdd` window plus the `ctrl` wire.
Each callee sees a sub-window (`caWin B bits X`: the adder block plus one flag wire `X`) and the rest rides
as frame:

- `condAdd(bits,base,cst,ctrl)`: `X = ctrl`; `flag` rides;
- `compareConst(bits,base,N,flag)`: `X = flag`; `ctrl` rides;
- `condSub(bits,base,N,flag)`: `X = flag`; `ctrl` rides;
- `ctrlCompare(bits,base,cst,ctrl,flag)`: the full window;
- `CX(ctrl, flag)`: two wires; the block rides.

The links are `condAdd_link`, `compareConst_link`, `condSub_link`, `ctrlCompare_link` and `cx_cellStep`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.CorpusShor

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Arithmetic

/-! ## §1  windows and locality -/

/-- the window of a `condAdd`-shaped callee: the adder block `[B, B+2·bits]` plus one flag wire. -/
def caWin (B bits X : Nat) (q : Nat) : Prop := (B ≤ q ∧ q < B + 2*bits + 1) ∨ q = X

/-- the `cAddModN` window: the adder block plus `ctrl` and `flag`. -/
def cnWin (B bits CT FL : Nat) (q : Nat) : Prop :=
  (B ≤ q ∧ q < B + 2*bits + 1) ∨ q = CT ∨ q = FL

theorem caWin_sub_cnWin (B bits CT FL : Nat) : ∀ q, caWin B bits FL q → cnWin B bits CT FL q := by
  intro q hq
  rcases hq with hq | hq
  · exact Or.inl hq
  · exact Or.inr (Or.inr hq)

theorem caCells_in_win (B bits X odd even : Nat) (x : Bool) :
    ∀ p ∈ caCells B bits X odd even x, caWin B bits X p.1 := by
  rintro ⟨w, b⟩ hp
  simp only [mem_caCells, Prod.mk.injEq] at hp
  show (B ≤ w ∧ w < B + 2*bits + 1) ∨ w = X
  rcases hp with ⟨h1, _⟩ | ⟨i, hi, h1, _⟩ | ⟨i, hi, h1, _⟩ | ⟨h1, _⟩
  · left; omega
  · left; omega
  · left; omega
  · right; exact h1

/-- locality of the masked-prepare fold: its window is the flag and the even band. -/
theorem pmF_local (B C X bits : Nat) (hoff : ∀ i, i < bits → X ≠ B + 2*i + 2) :
    WindowLocal (fun q => q = X ∨ ∃ i, i < bits ∧ q = B + 2*i + 2) (pmF B C X bits) := by
  refine ⟨fun f f' hff q hq => ?_, fun f q hq => ?_⟩
  · rcases hq with hq | ⟨i, hi, hq⟩
    · rw [hq, pmF_off B C X bits f X hoff, pmF_off B C X bits f' X hoff]
      exact hff X (Or.inl rfl)
    · rw [hq, pmF_at B C X bits f i hi hoff, pmF_at B C X bits f' i hi hoff,
          hff (B + 2*i + 2) (Or.inr ⟨i, hi, rfl⟩), hff X (Or.inl rfl)]
  · exact pmF_off B C X bits f q (fun i hi h => hq (Or.inr ⟨i, hi, h⟩))

theorem pmF_local_ca (B C X bits : Nat) (hXout : X < B ∨ B + 2*bits + 1 ≤ X) :
    WindowLocal (caWin B bits X) (pmF B C X bits) := by
  refine (pmF_local B C X bits (fun i hi => by omega)).mono ?_
  intro q hq
  show (B ≤ q ∧ q < B + 2*bits + 1) ∨ q = X
  rcases hq with hq | ⟨i, hi, hq⟩
  · exact Or.inr hq
  · exact Or.inl ⟨by omega, by omega⟩

theorem gate_local_ca (B bits X : Nat) (g : Gate) (h : gWithin B (B + 2*bits + 1) g) :
    WindowLocal (caWin B bits X) (Gate.applyNat g) :=
  (WindowLocal.applyNat B (B + 2*bits + 1) g h).mono (fun _ hq => Or.inl hq)

/-- the carry-to-flag CX of `compareConst`/`ctrlCompare`. -/
theorem ccAct_local_ca (B bits X : Nat) : WindowLocal (caWin B bits X) (ccAct B bits X) := by
  refine (WindowLocal.cnot (B + 2*bits) X).mono ?_
  intro q hq
  show (B ≤ q ∧ q < B + 2*bits + 1) ∨ q = X
  rcases hq with hq | hq
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr hq

/-! ### the callee circuits as basis actions, with their pair-channel and locality facts -/

/-- `condAdd`'s circuit on labels: mask, add, unmask. -/
def caAct (B C X bits : Nat) (f : BasisFn) : BasisFn :=
  pmF B C X bits (Gate.applyNat (cuccaro_n_bit_adder_full bits B) (pmF B C X bits f))

theorem cmCondAdd_pair (dim bits B C X : Nat) (hxd : X < dim) (hdim : B + 2*bits + 1 ≤ dim)
    (hXout : X < B ∨ B + 2*bits + 1 ≤ X) :
    IsPairChannel dim (cmCondAdd dim bits B C X) (caAct B C X bits) := by
  have h := IsPairChannel.useq (caPM_pair dim B C X bits hxd hdim (fun i hi => by omega))
    (IsPairChannel.useq
      (IsPairChannel.gateCom dim _ (cuccaro_n_bit_adder_full_wellTyped bits B dim hdim))
      (caPM_pair dim B C X bits hxd hdim (fun i hi => by omega)))
  exact h

theorem caAct_local (B C X bits : Nat) (hXout : X < B ∨ B + 2*bits + 1 ≤ X) :
    WindowLocal (caWin B bits X) (caAct B C X bits) :=
  (pmF_local_ca B C X bits hXout).comp
    ((gate_local_ca B bits X _ (cuccaro_adder_within bits B B (B + 2*bits + 1) le_rfl le_rfl)).comp
      (pmF_local_ca B C X bits hXout))

/-- `compareConst`'s circuit on labels: prepare `2^bits−N`, MAJ chain, carry→flag, unMAJ, unprepare. -/
def cmpAct (B N X bits : Nat) (f : BasisFn) : BasisFn :=
  Gate.applyNat (ccPrep bits B N)
    (Gate.applyNat (cuccaro_maj_chain_inv bits B)
      (ccAct B bits X
        (Gate.applyNat (cuccaro_maj_chain bits B)
          (Gate.applyNat (ccPrep bits B N) f))))

theorem cmCompare_pair (dim bits B N X : Nat) (hxd : X < dim) (hdim : B + 2*bits + 1 ≤ dim)
    (hXout : X < B ∨ B + 2*bits + 1 ≤ X) :
    IsPairChannel dim (cmCompare dim bits B N X) (cmpAct B N X bits) := by
  have h := IsPairChannel.useq
    (IsPairChannel.gateCom dim _ (cuccaro_prepareConstRead_wellTyped bits B (2^bits - N) dim hdim))
    (IsPairChannel.useq
      (IsPairChannel.gateCom dim _ (cuccaro_maj_chain_wellTyped bits B dim hdim))
      (IsPairChannel.useq
        (IsPairChannel.cnot dim (B + 2*bits) X (by omega) hxd (by omega))
        (IsPairChannel.useq
          (IsPairChannel.gateCom dim _ (cuccaro_maj_chain_inv_wellTyped bits B dim hdim))
          (IsPairChannel.gateCom dim _
            (cuccaro_prepareConstRead_wellTyped bits B (2^bits - N) dim hdim)))))
  exact h

theorem cmpAct_local (B N X bits : Nat) :
    WindowLocal (caWin B bits X) (cmpAct B N X bits) :=
  (gate_local_ca B bits X _
      (prepareConstRead_within B (B + 2*bits + 1) B (2^bits - N) bits le_rfl le_rfl)).comp
    ((gate_local_ca B bits X _
        (cuccaro_maj_chain_within bits B B (B + 2*bits + 1) le_rfl le_rfl)).comp
      ((ccAct_local_ca B bits X).comp
        ((gate_local_ca B bits X _
            (cuccaro_maj_chain_inv_within bits B B (B + 2*bits + 1) le_rfl le_rfl)).comp
          (gate_local_ca B bits X _
            (prepareConstRead_within B (B + 2*bits + 1) B (2^bits - N) bits le_rfl le_rfl)))))

/-- `ctrlCompare`'s circuit on labels: masked prepare, MAJ chain, carry→flag, unMAJ, masked unprepare. -/
def tcAct (B C CT FL bits : Nat) (f : BasisFn) : BasisFn :=
  pmF B (2^bits - C) CT bits
    (Gate.applyNat (cuccaro_maj_chain_inv bits B)
      (ccAct B bits FL
        (Gate.applyNat (cuccaro_maj_chain bits B)
          (pmF B (2^bits - C) CT bits f))))

theorem cmCtrlCompare_pair (dim bits B C CT FL : Nat) (hctd : CT < dim) (hfd : FL < dim)
    (hdim : B + 2*bits + 1 ≤ dim)
    (hCTout : CT < B ∨ B + 2*bits + 1 ≤ CT) (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL) :
    IsPairChannel dim (cmCtrlCompare dim bits B C CT FL) (tcAct B C CT FL bits) := by
  have h := IsPairChannel.useq (caPM_pair dim B (2^bits - C) CT bits hctd hdim (fun i hi => by omega))
    (IsPairChannel.useq
      (IsPairChannel.gateCom dim _ (cuccaro_maj_chain_wellTyped bits B dim hdim))
      (IsPairChannel.useq
        (IsPairChannel.cnot dim (B + 2*bits) FL (by omega) hfd (by omega))
        (IsPairChannel.useq
          (IsPairChannel.gateCom dim _ (cuccaro_maj_chain_inv_wellTyped bits B dim hdim))
          (caPM_pair dim B (2^bits - C) CT bits hctd hdim (fun i hi => by omega)))))
  exact h

theorem pmF_local_cn (B C CT FL bits : Nat) (hCTout : CT < B ∨ B + 2*bits + 1 ≤ CT) :
    WindowLocal (cnWin B bits CT FL) (pmF B C CT bits) := by
  refine (pmF_local B C CT bits (fun i hi => by omega)).mono ?_
  intro q hq
  show (B ≤ q ∧ q < B + 2*bits + 1) ∨ q = CT ∨ q = FL
  rcases hq with hq | ⟨i, hi, hq⟩
  · exact Or.inr (Or.inl hq)
  · exact Or.inl ⟨by omega, by omega⟩

theorem tcAct_local (B C CT FL bits : Nat) (hCTout : CT < B ∨ B + 2*bits + 1 ≤ CT) :
    WindowLocal (cnWin B bits CT FL) (tcAct B C CT FL bits) :=
  (pmF_local_cn B (2^bits - C) CT FL bits hCTout).comp
    (((gate_local_ca B bits FL _
        (cuccaro_maj_chain_within bits B B (B + 2*bits + 1) le_rfl le_rfl)).mono
          (caWin_sub_cnWin B bits CT FL)).comp
      (((ccAct_local_ca B bits FL).mono (caWin_sub_cnWin B bits CT FL)).comp
        (((gate_local_ca B bits FL _
            (cuccaro_maj_chain_inv_within bits B B (B + 2*bits + 1) le_rfl le_rfl)).mono
              (caWin_sub_cnWin B bits CT FL)).comp
          (pmF_local_cn B (2^bits - C) CT FL bits hCTout))))

/-! ## §2  the caller's cells: `cnCells` -/

/-- the `cAddModN` window as a cell list: the `condAdd` window plus `(CT, ct)`. -/
def cnCells (B bits FL CT odd even : Nat) (fl ct : Bool) : List (Nat × Bool) :=
  caCells B bits FL odd even fl ++ [(CT, ct)]

theorem mem_cnCells (B bits FL CT odd even : Nat) (fl ct : Bool) (p : Nat × Bool) :
    p ∈ cnCells B bits FL CT odd even fl ct ↔
      p = (B, false)
      ∨ (∃ i, i < bits ∧ (B + 1 + 2*i, Nat.testBit odd i) = p)
      ∨ (∃ i, i < bits ∧ (B + 2 + 2*i, Nat.testBit even i) = p)
      ∨ p = (FL, fl)
      ∨ p = (CT, ct) := by
  simp only [cnCells, List.mem_append, mem_caCells, List.mem_singleton, or_assoc]

theorem cnCells_dim (B bits FL CT odd even : Nat) (fl ct : Bool) (dim : Nat)
    (hdim : B + 2*bits + 1 ≤ dim) (hfd : FL < dim) (hctd : CT < dim) :
    ∀ p ∈ cnCells B bits FL CT odd even fl ct, p.1 < dim := by
  rintro ⟨w, b⟩ hp
  simp only [mem_cnCells, Prod.mk.injEq] at hp
  change w < dim
  rcases hp with ⟨h1, _⟩ | ⟨i, hi, h1, _⟩ | ⟨i, hi, h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

theorem cnCells_consistent (B bits FL CT odd even : Nat) (fl ct : Bool)
    (hFL : FL < B ∨ B + 2*bits + 1 ≤ FL) (hCT : CT < B ∨ B + 2*bits + 1 ≤ CT) (hne : CT ≠ FL) :
    Consistent (cnCells B bits FL CT odd even fl ct) := by
  rintro ⟨w, b⟩ hp ⟨w', b'⟩ hq hpq
  simp only [mem_cnCells, Prod.mk.injEq] at hp hq
  change w = w' at hpq
  change b = b'
  rcases hp with ⟨h1, h2⟩ | ⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases hq with ⟨g1, g2⟩ | ⟨j, hj, g1, g2⟩ | ⟨j, hj, g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ <;>
  subst h2 <;> subst g2 <;>
  first | rfl | (exfalso; omega) | (rw [show i = j by omega])

theorem cnCells_in_win (B bits FL CT odd even : Nat) (fl ct : Bool) :
    ∀ p ∈ cnCells B bits FL CT odd even fl ct, cnWin B bits CT FL p.1 := by
  rintro ⟨w, b⟩ hp
  simp only [mem_cnCells, Prod.mk.injEq] at hp
  show (B ≤ w ∧ w < B + 2*bits + 1) ∨ w = CT ∨ w = FL
  rcases hp with ⟨h1, _⟩ | ⟨i, hi, h1, _⟩ | ⟨i, hi, h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · left; omega
  · left; omega
  · left; omega
  · right; right; exact h1
  · right; left; exact h1

/-- every wire of the adder block carries a cell of a `caCells` list (even band = 0). -/
theorem block_wire_cell (B bits X v : Nat) (x : Bool) (q : Nat)
    (h1 : B ≤ q) (h2 : q < B + 2*bits + 1) :
    ∃ p ∈ caCells B bits X v 0 x, p.1 = q := by
  obtain ⟨d, rfl⟩ : ∃ d, q = B + d := ⟨q - B, by omega⟩
  obtain ⟨m, hmd | hmd⟩ := Nat.even_or_odd' d
  · subst hmd
    cases m with
    | zero =>
      exact ⟨(B, false), (mem_caCells B bits X v 0 x _).2 (Or.inl rfl), by show B = B + 2*0; omega⟩
    | succ k =>
      exact ⟨(B + 2 + 2*k, Nat.testBit 0 k),
        (mem_caCells B bits X v 0 x _).2 (Or.inr (Or.inr (Or.inl ⟨k, by omega, rfl⟩))),
        by show B + 2 + 2*k = B + 2*(k+1); omega⟩
  · subst hmd
    exact ⟨(B + 1 + 2*m, Nat.testBit v m),
      (mem_caCells B bits X v 0 x _).2 (Or.inr (Or.inl ⟨m, by omega, rfl⟩)),
      by show B + 1 + 2*m = B + (2*m + 1); omega⟩

/-- the caller's state, seen through a callee window at the CONTROL wire
    (`condAdd(bits, base, cst, ctrl)`): `flag` rides outside. -/
theorem cn_window_CT (B bits FL CT v v' : Nat) (fl ct ct' : Bool)
    (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL) (hne : CT ≠ FL) :
    (∀ p ∈ caCells B bits CT v 0 ct, p ∈ cnCells B bits FL CT v 0 fl ct) ∧
    (∀ p ∈ cnCells B bits FL CT v' 0 fl ct', caWin B bits CT p.1 → p ∈ caCells B bits CT v' 0 ct') ∧
    (∀ p ∈ cnCells B bits FL CT v' 0 fl ct', ¬ caWin B bits CT p.1 →
      p ∈ cnCells B bits FL CT v 0 fl ct) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [mem_caCells] at hp
    rw [mem_cnCells]
    rcases hp with hp | ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩ | hp
    · exact Or.inl hp
    · exact Or.inr (Or.inl ⟨i, hi, hp⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, hp⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hp)))
  · intro p hp hw
    rw [mem_cnCells] at hp
    rw [mem_caCells]
    rcases hp with hp | ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩ | hp | hp
    · exact Or.inl hp
    · exact Or.inr (Or.inl ⟨i, hi, hp⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, hp⟩))
    · exfalso; subst hp
      have hw' : (B ≤ FL ∧ FL < B + 2*bits + 1) ∨ FL = CT := hw
      rcases hw' with h | h <;> omega
    · exact Or.inr (Or.inr (Or.inr hp))
  · intro p hp hnw
    rw [mem_cnCells] at hp ⊢
    rcases hp with hp | ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩ | hp | hp
    · exfalso; subst hp; apply hnw
      show (B ≤ B ∧ B < B + 2*bits + 1) ∨ B = CT
      left; omega
    · exfalso; subst hp; apply hnw
      show (B ≤ B + 1 + 2*i ∧ B + 1 + 2*i < B + 2*bits + 1) ∨ B + 1 + 2*i = CT
      left; omega
    · exfalso; subst hp; apply hnw
      show (B ≤ B + 2 + 2*i ∧ B + 2 + 2*i < B + 2*bits + 1) ∨ B + 2 + 2*i = CT
      left; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
    · exfalso; subst hp; apply hnw
      show (B ≤ CT ∧ CT < B + 2*bits + 1) ∨ CT = CT
      right; rfl

/-- the caller's state, seen through a callee window at the FLAG wire
    (`compareConst`/`condSub(bits, base, N, flag)`): `ctrl` rides outside. -/
theorem cn_window_FL (B bits FL CT v v' : Nat) (fl fl' ct : Bool)
    (hCTout : CT < B ∨ B + 2*bits + 1 ≤ CT) (hne : CT ≠ FL) :
    (∀ p ∈ caCells B bits FL v 0 fl, p ∈ cnCells B bits FL CT v 0 fl ct) ∧
    (∀ p ∈ cnCells B bits FL CT v' 0 fl' ct, caWin B bits FL p.1 → p ∈ caCells B bits FL v' 0 fl') ∧
    (∀ p ∈ cnCells B bits FL CT v' 0 fl' ct, ¬ caWin B bits FL p.1 →
      p ∈ cnCells B bits FL CT v 0 fl ct) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [mem_caCells] at hp
    rw [mem_cnCells]
    rcases hp with hp | ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩ | hp
    · exact Or.inl hp
    · exact Or.inr (Or.inl ⟨i, hi, hp⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, hp⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
  · intro p hp hw
    rw [mem_cnCells] at hp
    rw [mem_caCells]
    rcases hp with hp | ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩ | hp | hp
    · exact Or.inl hp
    · exact Or.inr (Or.inl ⟨i, hi, hp⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, hp⟩))
    · exact Or.inr (Or.inr (Or.inr hp))
    · exfalso; subst hp
      have hw' : (B ≤ CT ∧ CT < B + 2*bits + 1) ∨ CT = FL := hw
      rcases hw' with h | h <;> omega
  · intro p hp hnw
    rw [mem_cnCells] at hp ⊢
    rcases hp with hp | ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩ | hp | hp
    · exfalso; subst hp; apply hnw
      show (B ≤ B ∧ B < B + 2*bits + 1) ∨ B = FL
      left; omega
    · exfalso; subst hp; apply hnw
      show (B ≤ B + 1 + 2*i ∧ B + 1 + 2*i < B + 2*bits + 1) ∨ B + 1 + 2*i = FL
      left; omega
    · exfalso; subst hp; apply hnw
      show (B ≤ B + 2 + 2*i ∧ B + 2 + 2*i < B + 2*bits + 1) ∨ B + 2 + 2*i = FL
      left; omega
    · exfalso; subst hp; apply hnw
      show (B ≤ FL ∧ FL < B + 2*bits + 1) ∨ FL = FL
      right; rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr hp)))

/-! ## §3  decoders — the parsed `assumes`/`ensures` texts as cell lists -/

/-- `caEnsuresWG Ce` with an ARBITRARY constant expression `Ce` evaluating to `Cv`. -/
theorem caG_ensures_cells (Fc : Nat) (cc : Ctx) (B bits X Cv ju jf : Nat) (Ce : SExpr)
    (hCe : SExpr.evalF shDefs Fc cc Ce = (Cv : ℂ))
    (hbc : cc.lookupVar "base" = (B : ℂ)) (hnc : cc.lookupVar "bits" = (bits : ℂ))
    (hxc : cc.lookupVar "flag" = (X : ℂ))
    (huc : cc.lookupVar "u" = ((ju : Nat) : ℂ)) (hfvc : cc.lookupVar "f" = ((jf : Nat) : ℂ)) :
    writerCells shDefs Fc cc (caEnsuresWG Ce)
      = caCells B bits X ((ju + jf*Cv) % 2^bits) 0 (Nat.testBit jf 0) := by
  have hb := valN_var shDefs Fc cc "base" B hbc
  have hn := valN_var shDefs Fc cc "bits" bits hnc
  have hbo : Band.wires shDefs Fc cc caOdd = strideWires (B+1) 2 bits :=
    wires_ca_odd shDefs Fc cc B bits hb hn
  have hbe : Band.wires shDefs Fc cc caEven = strideWires (B+2) 2 bits :=
    wires_pc shDefs Fc cc B bits hb hn
  have hV : toN (SExpr.evalF shDefs Fc cc
      (SExpr.mod (SExpr.add (.var "u") (SExpr.mul (.var "f") Ce))
        (SExpr.pow (.lit 2) (.var "bits")))) = (ju + jf*Cv) % 2^bits :=
    valN_toN (valN_mod _ _ _ _ _ (ju + jf*Cv) (2^bits)
      (evalF_add_nat _ _ _ _ _ ju (jf*Cv) (valN_var _ _ _ _ _ huc)
        (evalF_mul_nat _ _ _ _ _ jf Cv (valN_var _ _ _ _ _ hfvc) hCe))
      (valN_pow _ _ _ _ _ 2 bits (evalF_lit_any _ _ _ _) hn) (Nat.two_pow_pos bits))
  rw [caEnsuresWG]
  simp only [writerCells_tensor]
  rw [cellsEq_ketConst_one shDefs Fc cc false _ B (wires_carry shDefs Fc cc B hb),
      cellsEq_ketE_stride shDefs Fc cc _ _ (B+1) 2 bits _ hbo hV,
      cellsEq_ketConst_stride shDefs Fc cc false _ (B+2) 2 bits hbe,
      cellsEq_ketE_one shDefs Fc cc _ _ X jf
        (wires_one_q shDefs Fc cc _ X (valN_var shDefs Fc cc "flag" X hxc))
        (valN_toN (valN_var shDefs Fc cc "f" jf hfvc))]
  simp only [caCells, Nat.zero_testBit]

theorem testBit_xor_cmpGEN (jf ju N : Nat) :
    Nat.testBit (Nat.xor jf (cmpGEN ju N)) 0 = xor (Nat.testBit jf 0) (decide (N ≤ ju)) := by
  show Nat.testBit (jf ^^^ cmpGEN ju N) 0 = _
  rw [Nat.testBit_xor, testBit_cmpGEN]

theorem testBit_mul_cmpGEN (jd x C : Nat) (hjd : jd < 2) :
    Nat.testBit (jd * cmpGEN x C) 0 = (Nat.testBit jd 0 && decide (C ≤ x)) := by
  interval_cases jd
  · rw [Nat.zero_mul, show Nat.testBit 0 0 = false from rfl, Bool.false_and]
  · rw [Nat.one_mul, testBit_cmpGEN, show Nat.testBit 1 0 = true from rfl, Bool.true_and]

theorem testBit_xor_ctrl (jf jd ju C : Nat) (hjd : jd < 2) :
    Nat.testBit (Nat.xor jf (jd * cmpGEN ju C)) 0
      = xor (Nat.testBit jf 0) (Nat.testBit jd 0 && decide (C ≤ ju)) := by
  show Nat.testBit (jf ^^^ (jd * cmpGEN ju C)) 0 = _
  rw [Nat.testBit_xor, testBit_mul_cmpGEN jd ju C hjd]

/-- `compareConst`'s `ensures` (at fuel `F+1`, where `cmpGE` unfolds). -/
theorem cc_ensures_cells (F : Nat) (cc : Ctx) (B bits X N ju jf : Nat)
    (hbc : cc.lookupVar "base" = (B : ℂ)) (hnc : cc.lookupVar "bits" = (bits : ℂ))
    (hNc : cc.lookupVar "N" = (N : ℂ)) (hxc : cc.lookupVar "flag" = (X : ℂ))
    (huc : cc.lookupVar "u" = ((ju : Nat) : ℂ)) (hfvc : cc.lookupVar "f" = ((jf : Nat) : ℂ)) :
    writerCells shDefs (F+1) cc ccEnsuresW
      = caCells B bits X ju 0 (xor (Nat.testBit jf 0) (decide (N ≤ ju))) := by
  have hb := valN_var shDefs (F+1) cc "base" B hbc
  have hn := valN_var shDefs (F+1) cc "bits" bits hnc
  have hbo : Band.wires shDefs (F+1) cc caOdd = strideWires (B+1) 2 bits :=
    wires_ca_odd shDefs (F+1) cc B bits hb hn
  have hbe : Band.wires shDefs (F+1) cc caEven = strideWires (B+2) 2 bits :=
    wires_pc shDefs (F+1) cc B bits hb hn
  have hV : SExpr.evalF shDefs (F+1) cc
      (SExpr.xor (.var "f") (SExpr.app "cmpGE" [.var "u", .var "N"]))
      = ((Nat.xor jf (cmpGEN ju N) : Nat) : ℂ) :=
    valN_xor _ _ _ _ _ jf (cmpGEN ju N) (valN_var _ _ _ _ _ hfvc)
      (sh_cmpGE_value F cc _ _ ju N (valN_var _ _ _ _ _ huc) (valN_var _ _ _ _ _ hNc))
  rw [ccEnsuresW]
  simp only [writerCells_tensor]
  rw [cellsEq_ketConst_one shDefs (F+1) cc false _ B (wires_carry shDefs (F+1) cc B hb),
      cellsEq_ketE_stride shDefs (F+1) cc _ _ (B+1) 2 bits ju hbo
        (valN_toN (valN_var shDefs (F+1) cc "u" ju huc)),
      cellsEq_ketConst_stride shDefs (F+1) cc false _ (B+2) 2 bits hbe,
      cellsEq_ketE_one shDefs (F+1) cc _ _ X _
        (wires_one_q shDefs (F+1) cc _ X (valN_var shDefs (F+1) cc "flag" X hxc))
        (valN_toN hV)]
  simp only [caCells, Nat.zero_testBit, testBit_xor_cmpGEN]

/-- `ctrlCompare`'s `assumes`: the `condAdd` window plus `|d⟩` on `ctrl`. -/
theorem tc_assumes_cells (Fc : Nat) (cc : Ctx) (B bits FL CT ju jf jd : Nat)
    (hbc : cc.lookupVar "base" = (B : ℂ)) (hnc : cc.lookupVar "bits" = (bits : ℂ))
    (hfc : cc.lookupVar "flag" = (FL : ℂ)) (hctc : cc.lookupVar "ctrl" = (CT : ℂ))
    (huc : cc.lookupVar "u" = ((ju : Nat) : ℂ)) (hfvc : cc.lookupVar "f" = ((jf : Nat) : ℂ))
    (hdc : cc.lookupVar "d" = ((jd : Nat) : ℂ)) :
    writerCells shDefs Fc cc tcAssumesW
      = cnCells B bits FL CT ju 0 (Nat.testBit jf 0) (Nat.testBit jd 0) := by
  rw [tcAssumesW, tcCtrl, writerCells_tensor,
      ca_assumes_cells Fc cc B bits FL ju jf hbc hnc hfc huc hfvc,
      cellsEq_ketE_one shDefs Fc cc _ _ CT jd
        (wires_one_q shDefs Fc cc _ CT (valN_var shDefs Fc cc "ctrl" CT hctc))
        (valN_toN (valN_var shDefs Fc cc "d" jd hdc))]
  rfl

/-- `ctrlCompare`'s `ensures` (at fuel `F+1`). -/
theorem tc_ensures_cells (F : Nat) (cc : Ctx) (B bits FL CT C ju jf jd : Nat)
    (hbc : cc.lookupVar "base" = (B : ℂ)) (hnc : cc.lookupVar "bits" = (bits : ℂ))
    (hCc : cc.lookupVar "cst" = (C : ℂ))
    (hfc : cc.lookupVar "flag" = (FL : ℂ)) (hctc : cc.lookupVar "ctrl" = (CT : ℂ))
    (huc : cc.lookupVar "u" = ((ju : Nat) : ℂ)) (hfvc : cc.lookupVar "f" = ((jf : Nat) : ℂ))
    (hdc : cc.lookupVar "d" = ((jd : Nat) : ℂ)) :
    writerCells shDefs (F+1) cc tcEnsuresW
      = cnCells B bits FL CT ju 0 (Nat.testBit (Nat.xor jf (jd * cmpGEN ju C)) 0)
          (Nat.testBit jd 0) := by
  have hb := valN_var shDefs (F+1) cc "base" B hbc
  have hn := valN_var shDefs (F+1) cc "bits" bits hnc
  have hbo : Band.wires shDefs (F+1) cc caOdd = strideWires (B+1) 2 bits :=
    wires_ca_odd shDefs (F+1) cc B bits hb hn
  have hbe : Band.wires shDefs (F+1) cc caEven = strideWires (B+2) 2 bits :=
    wires_pc shDefs (F+1) cc B bits hb hn
  have hV : SExpr.evalF shDefs (F+1) cc
      (SExpr.xor (.var "f") (SExpr.mul (.var "d") (SExpr.app "cmpGE" [.var "u", .var "cst"])))
      = ((Nat.xor jf (jd * cmpGEN ju C) : Nat) : ℂ) :=
    valN_xor _ _ _ _ _ jf (jd * cmpGEN ju C) (valN_var _ _ _ _ _ hfvc)
      (evalF_mul_nat _ _ _ _ _ jd (cmpGEN ju C) (valN_var _ _ _ _ _ hdc)
        (sh_cmpGE_value F cc _ _ ju C (valN_var _ _ _ _ _ huc) (valN_var _ _ _ _ _ hCc)))
  rw [tcEnsuresW, tcCtrl]
  simp only [writerCells_tensor]
  rw [cellsEq_ketConst_one shDefs (F+1) cc false _ B (wires_carry shDefs (F+1) cc B hb),
      cellsEq_ketE_stride shDefs (F+1) cc _ _ (B+1) 2 bits ju hbo
        (valN_toN (valN_var shDefs (F+1) cc "u" ju huc)),
      cellsEq_ketConst_stride shDefs (F+1) cc false _ (B+2) 2 bits hbe,
      cellsEq_ketE_one shDefs (F+1) cc _ _ FL _
        (wires_one_q shDefs (F+1) cc _ FL (valN_var shDefs (F+1) cc "flag" FL hfc))
        (valN_toN hV),
      cellsEq_ketE_one shDefs (F+1) cc _ _ CT jd
        (wires_one_q shDefs (F+1) cc _ CT (valN_var shDefs (F+1) cc "ctrl" CT hctc))
        (valN_toN (valN_var shDefs (F+1) cc "d" jd hdc))]
  simp only [cnCells, caCells, Nat.zero_testBit]

/-- `cAddModN`'s own `assumes`/`ensures` shape `cnW val`: flag pinned to `0`, `|d⟩` on `ctrl`. -/
theorem cn_cells (Fc : Nat) (cc : Ctx) (B bits FL CT jd w : Nat) (val : SExpr)
    (hval : toN (SExpr.evalF shDefs Fc cc val) = w)
    (hbc : cc.lookupVar "base" = (B : ℂ)) (hnc : cc.lookupVar "bits" = (bits : ℂ))
    (hfc : cc.lookupVar "flag" = (FL : ℂ)) (hctc : cc.lookupVar "ctrl" = (CT : ℂ))
    (hdc : cc.lookupVar "d" = ((jd : Nat) : ℂ)) :
    writerCells shDefs Fc cc (cnW val) = cnCells B bits FL CT w 0 false (Nat.testBit jd 0) := by
  have hb := valN_var shDefs Fc cc "base" B hbc
  have hn := valN_var shDefs Fc cc "bits" bits hnc
  have hbo : Band.wires shDefs Fc cc caOdd = strideWires (B+1) 2 bits :=
    wires_ca_odd shDefs Fc cc B bits hb hn
  have hbe : Band.wires shDefs Fc cc caEven = strideWires (B+2) 2 bits :=
    wires_pc shDefs Fc cc B bits hb hn
  rw [cnW]
  simp only [writerCells_tensor]
  rw [cellsEq_ketConst_one shDefs Fc cc false _ B (wires_carry shDefs Fc cc B hb),
      cellsEq_ketE_stride shDefs Fc cc _ _ (B+1) 2 bits w hbo hval,
      cellsEq_ketConst_stride shDefs Fc cc false _ (B+2) 2 bits hbe,
      cellsEq_ketConst_one shDefs Fc cc false _ FL
        (wires_one_q shDefs Fc cc _ FL (valN_var shDefs Fc cc "flag" FL hfc)),
      cellsEq_ketE_one shDefs Fc cc _ _ CT jd
        (wires_one_q shDefs Fc cc _ CT (valN_var shDefs Fc cc "ctrl" CT hctc))
        (valN_toN (valN_var shDefs Fc cc "d" jd hdc))]
  simp only [cnCells, caCells, Nat.zero_testBit]

/-! ## §4  generic steps through a window -/

/-- a `condAdd`-shaped callee, read on the caller's cells through the window `caWin B bits X`. -/
theorem step_caWin (dim : Nat) (C : BaseCom dim) (π : BasisFn → BasisFn)
    (hpair : IsPairChannel dim C π) (B bits X v v' : Nat) (x x' : Bool)
    (L M : List (Nat × Bool)) (hloc : WindowLocal (caWin B bits X) π)
    (hLdim : ∀ p ∈ L, p.1 < dim) (hMdim : ∀ p ∈ M, p.1 < dim)
    (hpre : ∀ p ∈ caCells B bits X v 0 x, p ∈ L)
    (hM : ∀ p ∈ M, caWin B bits X p.1 → p ∈ caCells B bits X v' 0 x')
    (hpostF : ∀ p ∈ M, ¬ caWin B bits X p.1 → p ∈ L)
    (g0 : BasisFn) (hg0 : ∀ p ∈ caCells B bits X v 0 x, g0 p.1 = p.2)
    (hMc : ∀ p ∈ caCells B bits X v' 0 x', π g0 p.1 = p.2) :
    CellStep dim C L M := by
  refine CellStep.ofCallCells C π hpair (caWin B bits X) hloc L M
    (caCells B bits X v 0 x) (caCells B bits X v' 0 x') g0 hLdim hMdim ?_ hpre hg0 hMc hM hpostF
  intro q hq
  rcases hq with ⟨h1, h2⟩ | hq
  · exact block_wire_cell B bits X v x q h1 h2
  · exact ⟨(X, x), (mem_caCells B bits X v 0 x _).2 (Or.inr (Or.inr (Or.inr rfl))), hq.symm⟩

/-- a callee on the FULL `cAddModN` window (`ctrlCompare`): no frame at all. -/
theorem step_cnWin (dim : Nat) (C : BaseCom dim) (π : BasisFn → BasisFn)
    (hpair : IsPairChannel dim C π) (B bits FL CT v v' : Nat) (fl fl' ct ct' : Bool)
    (hloc : WindowLocal (cnWin B bits CT FL) π)
    (hdim : B + 2*bits + 1 ≤ dim) (hfd : FL < dim) (hctd : CT < dim)
    (g0 : BasisFn) (hg0 : ∀ p ∈ cnCells B bits FL CT v 0 fl ct, g0 p.1 = p.2)
    (hMc : ∀ p ∈ cnCells B bits FL CT v' 0 fl' ct', π g0 p.1 = p.2) :
    CellStep dim C (cnCells B bits FL CT v 0 fl ct) (cnCells B bits FL CT v' 0 fl' ct') := by
  refine CellStep.ofCallCells C π hpair (cnWin B bits CT FL) hloc _ _
    (cnCells B bits FL CT v 0 fl ct) (cnCells B bits FL CT v' 0 fl' ct') g0
    (cnCells_dim B bits FL CT v 0 fl ct dim hdim hfd hctd)
    (cnCells_dim B bits FL CT v' 0 fl' ct' dim hdim hfd hctd)
    ?_ (fun p hp => hp) hg0 hMc (fun p hp _ => hp)
    (fun p hp hnw => absurd (cnCells_in_win B bits FL CT v' 0 fl' ct' p hp) hnw)
  intro q hq
  rcases hq with ⟨h1, h2⟩ | hq | hq
  · obtain ⟨p, hp, hpq⟩ := block_wire_cell B bits FL v fl q h1 h2
    exact ⟨p, List.mem_append.2 (Or.inl hp), hpq⟩
  · exact ⟨(CT, ct), (mem_cnCells B bits FL CT v 0 fl ct _).2
      (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), hq.symm⟩
  · exact ⟨(FL, fl), (mem_cnCells B bits FL CT v 0 fl ct _).2
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hq.symm⟩

/-- the two-wire label for the final `CX(ctrl, flag)`. -/
def cxG0 (CT : Nat) (ct fl : Bool) : BasisFn := fun q => if q = CT then ct else fl

theorem cxG0_CT (CT : Nat) (ct fl : Bool) : cxG0 CT ct fl CT = ct := by
  simp [cxG0]

theorem cxG0_FL (CT FL : Nat) (ct fl : Bool) (h : FL ≠ CT) : cxG0 CT ct fl FL = fl := by
  simp [cxG0, h]

/-- the last statement of `cAddModN`: `CX(ctrl, flag)` flips the flag by the control. -/
theorem cx_cellStep (dim B bits FL CT v : Nat) (fl ct : Bool)
    (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL) (hCTout : CT < B ∨ B + 2*bits + 1 ≤ CT)
    (hne : CT ≠ FL) (hdim : B + 2*bits + 1 ≤ dim) (hfd : FL < dim) (hctd : CT < dim) :
    CellStep dim (Com.embedU (BaseUCom.CNOT CT FL))
      (cnCells B bits FL CT v 0 fl ct) (cnCells B bits FL CT v 0 (xor fl ct) ct) := by
  have hFC : FL ≠ CT := fun h => hne h.symm
  refine CellStep.ofCallCells (Com.embedU (BaseUCom.CNOT CT FL))
    (fun f => update f FL (xor (f FL) (f CT)))
    (IsPairChannel.cnot dim CT FL hctd hfd hne)
    (fun q => q = CT ∨ q = FL) (WindowLocal.cnot CT FL) _ _
    [(CT, ct), (FL, fl)] [(CT, ct), (FL, xor fl ct)] (cxG0 CT ct fl)
    (cnCells_dim B bits FL CT v 0 fl ct dim hdim hfd hctd)
    (cnCells_dim B bits FL CT v 0 (xor fl ct) ct dim hdim hfd hctd)
    ?hW ?hpre ?hg0 ?hMc ?hM ?hpostF
  case hW =>
    intro q hq
    rcases hq with hq | hq
    · exact ⟨(CT, ct), List.mem_cons.2 (Or.inl rfl), hq.symm⟩
    · exact ⟨(FL, fl), List.mem_cons.2 (Or.inr (List.mem_singleton.2 rfl)), hq.symm⟩
  case hpre =>
    intro p hp
    rcases List.mem_cons.1 hp with hp | hp
    · rw [hp, mem_cnCells]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rw [List.mem_singleton.1 hp, mem_cnCells]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  case hg0 =>
    intro p hp
    rcases List.mem_cons.1 hp with hp | hp
    · rw [hp]; exact cxG0_CT CT ct fl
    · rw [List.mem_singleton.1 hp]; exact cxG0_FL CT FL ct fl hFC
  case hMc =>
    intro p hp
    rcases List.mem_cons.1 hp with hp | hp
    · rw [hp]
      show update (cxG0 CT ct fl) FL _ CT = ct
      rw [update_neq _ _ _ _ hne, cxG0_CT]
    · rw [List.mem_singleton.1 hp]
      show update (cxG0 CT ct fl) FL (xor (cxG0 CT ct fl FL) (cxG0 CT ct fl CT)) FL = xor fl ct
      rw [update_eq, cxG0_CT, cxG0_FL CT FL ct fl hFC]
  case hM =>
    intro p hp hw
    rw [mem_cnCells] at hp
    rcases hp with hp | ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩ | hp | hp
    · exfalso; subst hp
      have hw' : B = CT ∨ B = FL := hw
      rcases hw' with h | h <;> omega
    · exfalso; subst hp
      have hw' : B + 1 + 2*i = CT ∨ B + 1 + 2*i = FL := hw
      rcases hw' with h | h <;> omega
    · exfalso; subst hp
      have hw' : B + 2 + 2*i = CT ∨ B + 2 + 2*i = FL := hw
      rcases hw' with h | h <;> omega
    · rw [hp]; exact List.mem_cons.2 (Or.inr (List.mem_singleton.2 rfl))
    · rw [hp]; exact List.mem_cons.2 (Or.inl rfl)
  case hpostF =>
    intro p hp hnw
    rw [mem_cnCells] at hp ⊢
    rcases hp with hp | ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩ | hp | hp
    · exact Or.inl hp
    · exact Or.inr (Or.inl ⟨i, hi, hp⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, hp⟩))
    · exfalso; subst hp; exact hnw (Or.inr rfl)
    · exfalso; subst hp; exact hnw (Or.inl rfl)

/-! ## §5  the links — one per callee row -/

/-- THE GENERIC `condAdd`-SHAPED LINK.  Any block with `condAdd`'s binders, `caAssumesW`
    as `assumes`, and `caEnsuresWG Ce` as `ensures` (for ANY constant expression `Ce` that reads
    as `Cv`), proved for a circuit `C` that is a pair channel local to `caWin B bits X`, yields a
    cell step on the caller's cells through that window.  `condAdd` and `condSub` are both
    instances. -/
theorem caShape_link (Bk : SpecBlock) (Ce : SExpr) (F : Nat) (cc : Ctx) (dim bits B X Cv : Nat)
    (C : BaseCom dim) (π : BasisFn → BasisFn) (hpair : IsPairChannel dim C π)
    (hloc : WindowLocal (caWin B bits X) π)
    (hbind : Bk.binders = [("u", some (SExpr.pow (.lit 2) (.var "bits"))), ("f", some (SExpr.lit 2))])
    (hA : Bk.assumes = some { ket := Ket.w caAssumesW })
    (hE : Bk.ensures = some { ket := Ket.w (caEnsuresWG Ce) })
    (hrow : specTriple Bk shDefs F cc dim C)
    (hCe : ∀ u f : Nat, SExpr.evalF shDefs F
      ((cc.withVar "u" ((u : Nat) : ℂ)).withVar "f" ((f : Nat) : ℂ)) Ce = (Cv : ℂ))
    (hnc : cc.lookupVar "bits" = (bits : ℂ)) (hbc : cc.lookupVar "base" = (B : ℂ))
    (hxc : cc.lookupVar "flag" = (X : ℂ))
    (hXout : X < B ∨ B + 2*bits + 1 ≤ X) (hdim : B + 2*bits + 1 ≤ dim) (hxd : X < dim)
    (u jf : Nat) (hu : u < 2^bits) (hjf2 : jf < 2)
    (L M : List (Nat × Bool)) (hLdim : ∀ p ∈ L, p.1 < dim) (hMdim : ∀ p ∈ M, p.1 < dim)
    (hpre : ∀ p ∈ caCells B bits X u 0 (Nat.testBit jf 0), p ∈ L)
    (hM : ∀ p ∈ M, caWin B bits X p.1 → p ∈ caCells B bits X ((u + jf*Cv) % 2^bits) 0 (Nat.testBit jf 0))
    (hpostF : ∀ p ∈ M, ¬ caWin B bits X p.1 → p ∈ L) :
    CellStep dim C L M := by
  have hm := specTriple_meets (wpre := caAssumesW) (wpost := caEnsuresWG Ce)
    hA rfl rfl hE rfl rfl hpair hrow
  rw [hbind] at hm
  have hu' : u < toN (SExpr.evalF shDefs F cc (SExpr.pow (.lit 2) (.var "bits"))) := by
    rw [valN_toN (valN_pow shDefs F cc _ _ 2 bits (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hnc))]
    exact hu
  have hjf' : jf < toN (SExpr.evalF shDefs F (cc.withVar "u" ((u : Nat) : ℂ)) (SExpr.lit 2)) := by
    rw [valN_toN (evalF_lit_any shDefs F (cc.withVar "u" ((u : Nat) : ℂ)) 2)]
    exact hjf2
  set cc1 := (cc.withVar "u" ((u : Nat) : ℂ)).withVar "f" ((jf : Nat) : ℂ) with hcc1
  have hbc1 : cc1.lookupVar "base" = (B : ℂ) := by
    rw [hcc1]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc
  have hnc1 : cc1.lookupVar "bits" = (bits : ℂ) := by
    rw [hcc1]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc
  have hxc1 : cc1.lookupVar "flag" = (X : ℂ) := by
    rw [hcc1]; simpa [Ctx.withVar, Ctx.lookupVar] using hxc
  have huc1 : cc1.lookupVar "u" = ((u : Nat) : ℂ) := by
    rw [hcc1]; simp [Ctx.withVar, Ctx.lookupVar]
  have hfvc1 : cc1.lookupVar "f" = ((jf : Nat) : ℂ) := by rw [hcc1]; rfl
  have hm' : (∀ p ∈ writerCells shDefs F cc1 (caEnsuresWG Ce), p.1 < dim) →
      ∀ p ∈ writerCells shDefs F cc1 (caEnsuresWG Ce),
        π (basisOf shDefs F cc1 caAssumesW (fun _ => false)) p.1 = p.2 :=
    hm u hu' jf hjf'
  have hAc := ca_assumes_cells F cc1 B bits X u jf hbc1 hnc1 hxc1 huc1 hfvc1
  have hEc := caG_ensures_cells F cc1 B bits X Cv u jf Ce (hCe u jf) hbc1 hnc1 hxc1 huc1 hfvc1
  rw [hEc] at hm'
  have hm'' := hm' (caCells_dim B bits X _ 0 _ dim hdim hxd)
  refine step_caWin dim C π hpair B bits X u _ _ _ L M hloc hLdim hMdim hpre hM hpostF
    (basisOf shDefs F cc1 caAssumesW (fun _ => false)) ?_ hm''
  rw [← hAc]
  exact basisOf_meets shDefs F cc1 caAssumesW rfl
    (by rw [hAc]; exact caCells_consistent B bits X u 0 _ hXout) (fun _ => false)

/-- the `condAdd` row as a link (through `condAdd_from_chain`, i.e. `prepMasked`/`adder`). -/
theorem condAdd_link (F : Nat) (cc : Ctx) (dim bits B C X : Nat) (u jf : Nat)
    (L M : List (Nat × Bool))
    (hnc : cc.lookupVar "bits" = (bits : ℂ)) (hbc : cc.lookupVar "base" = (B : ℂ))
    (hcc : cc.lookupVar "cst" = (C : ℂ)) (hxc : cc.lookupVar "flag" = (X : ℂ))
    (hCb : C < 2^bits) (hXout : X < B ∨ B + 2*bits + 1 ≤ X)
    (hdim : B + 2*bits + 1 ≤ dim) (hxd : X < dim)
    (hu : u < 2^bits) (hjf2 : jf < 2)
    (hLdim : ∀ p ∈ L, p.1 < dim) (hMdim : ∀ p ∈ M, p.1 < dim)
    (hpre : ∀ p ∈ caCells B bits X u 0 (Nat.testBit jf 0), p ∈ L)
    (hM : ∀ p ∈ M, caWin B bits X p.1 → p ∈ caCells B bits X ((u + jf*C) % 2^bits) 0 (Nat.testBit jf 0))
    (hpostF : ∀ p ∈ M, ¬ caWin B bits X p.1 → p ∈ L) :
    CellStep dim (cmCondAdd dim bits B C X) L M :=
  caShape_link shCondAddReq (.var "cst") F cc dim bits B X C _ _
    (cmCondAdd_pair dim bits B C X hxd hdim hXout) (caAct_local B C X bits hXout)
    condAdd_binders condAdd_assumes condAdd_ensures
    (condAdd_from_chain F cc dim bits B C X hnc hbc hcc hxc hCb hXout hdim hxd)
    (fun u f => valN_var shDefs F _ "cst" C (by simpa [Ctx.withVar, Ctx.lookupVar] using hcc))
    hnc hbc hxc hXout hdim hxd u jf hu hjf2 L M hLdim hMdim hpre hM hpostF

/-- the `compareConst` row as a link (its row is at fuel `F+1`: `cmpGE` must unfold). -/
theorem compareConst_link (F : Nat) (cc : Ctx) (dim bits B N X : Nat) (u jf : Nat)
    (L M : List (Nat × Bool))
    (hnc : cc.lookupVar "bits" = (bits : ℂ)) (hbc : cc.lookupVar "base" = (B : ℂ))
    (hNc : cc.lookupVar "N" = (N : ℂ)) (hxc : cc.lookupVar "flag" = (X : ℂ))
    (hN0 : 0 < N) (hNb : N ≤ 2^bits) (hXout : X < B ∨ B + 2*bits + 1 ≤ X)
    (hdim : B + 2*bits + 1 ≤ dim) (hxd : X < dim)
    (hu : u < 2^bits) (hjf2 : jf < 2)
    (hLdim : ∀ p ∈ L, p.1 < dim) (hMdim : ∀ p ∈ M, p.1 < dim)
    (hpre : ∀ p ∈ caCells B bits X u 0 (Nat.testBit jf 0), p ∈ L)
    (hM : ∀ p ∈ M, caWin B bits X p.1 →
      p ∈ caCells B bits X u 0 (xor (Nat.testBit jf 0) (decide (N ≤ u))))
    (hpostF : ∀ p ∈ M, ¬ caWin B bits X p.1 → p ∈ L) :
    CellStep dim (cmCompare dim bits B N X) L M := by
  have hpair := cmCompare_pair dim bits B N X hxd hdim hXout
  have hm := specTriple_meets (wpre := caAssumesW) (wpost := ccEnsuresW)
    compareConst_assumes rfl rfl compareConst_ensures rfl rfl hpair
    (compareConst_correct F cc dim bits B N X hnc hbc hNc hxc hN0 hNb hXout hdim hxd)
  rw [compareConst_binders] at hm
  have hu' : u < toN (SExpr.evalF shDefs (F+1) cc (SExpr.pow (.lit 2) (.var "bits"))) := by
    rw [valN_toN (valN_pow shDefs (F+1) cc _ _ 2 bits (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hnc))]
    exact hu
  have hjf' : jf < toN (SExpr.evalF shDefs (F+1) (cc.withVar "u" ((u : Nat) : ℂ)) (SExpr.lit 2)) := by
    rw [valN_toN (evalF_lit_any shDefs (F+1) (cc.withVar "u" ((u : Nat) : ℂ)) 2)]
    exact hjf2
  set cc1 := (cc.withVar "u" ((u : Nat) : ℂ)).withVar "f" ((jf : Nat) : ℂ) with hcc1
  have hbc1 : cc1.lookupVar "base" = (B : ℂ) := by
    rw [hcc1]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc
  have hnc1 : cc1.lookupVar "bits" = (bits : ℂ) := by
    rw [hcc1]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc
  have hNc1 : cc1.lookupVar "N" = (N : ℂ) := by
    rw [hcc1]; simpa [Ctx.withVar, Ctx.lookupVar] using hNc
  have hxc1 : cc1.lookupVar "flag" = (X : ℂ) := by
    rw [hcc1]; simpa [Ctx.withVar, Ctx.lookupVar] using hxc
  have huc1 : cc1.lookupVar "u" = ((u : Nat) : ℂ) := by
    rw [hcc1]; simp [Ctx.withVar, Ctx.lookupVar]
  have hfvc1 : cc1.lookupVar "f" = ((jf : Nat) : ℂ) := by rw [hcc1]; rfl
  have hm' : (∀ p ∈ writerCells shDefs (F+1) cc1 ccEnsuresW, p.1 < dim) →
      ∀ p ∈ writerCells shDefs (F+1) cc1 ccEnsuresW,
        cmpAct B N X bits (basisOf shDefs (F+1) cc1 caAssumesW (fun _ => false)) p.1 = p.2 :=
    hm u hu' jf hjf'
  have hAc := ca_assumes_cells (F+1) cc1 B bits X u jf hbc1 hnc1 hxc1 huc1 hfvc1
  have hEc := cc_ensures_cells F cc1 B bits X N u jf hbc1 hnc1 hNc1 hxc1 huc1 hfvc1
  rw [hEc] at hm'
  have hm'' := hm' (caCells_dim B bits X u 0 _ dim hdim hxd)
  refine step_caWin dim _ _ hpair B bits X u u _ _ L M (cmpAct_local B N X bits)
    hLdim hMdim hpre hM hpostF (basisOf shDefs (F+1) cc1 caAssumesW (fun _ => false)) ?_ hm''
  rw [← hAc]
  exact basisOf_meets shDefs (F+1) cc1 caAssumesW rfl
    (by rw [hAc]; exact caCells_consistent B bits X u 0 _ hXout) (fun _ => false)

/-- **`condSub` FROM ITS ONE CALL.**  The `condSub` block is `condAdd(bits, base, 2^bits−N, flag)`
    and nothing else; its row follows from `condAdd`'s row (hence from `prepMasked`/`adder`). -/
theorem condSub_from_chain (F : Nat) (c : Ctx) (dim bits B N FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hNc : c.lookupVar "N" = (N : ℂ)) (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hN0 : 0 < N) (hNb : N ≤ 2^bits) (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hfd : FL < dim) :
    specTriple shCondSubReq shDefs F c dim (cmCondAdd dim bits B (2^bits - N) FL) := by
  refine specTriple_of_cellStep (wpre := caAssumesW) (wpost := caEnsuresWG csCst)
    condSub_assumes rfl rfl condSub_ensures rfl rfl ?_
  rw [condSub_binders]
  intro ju hju jf hjf
  set cc := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "f" ((jf : Nat) : ℂ) with hccx
  have hbc' : cc.lookupVar "base" = (B : ℂ) := by
    rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc
  have hnc' : cc.lookupVar "bits" = (bits : ℂ) := by
    rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc
  have hNc' : cc.lookupVar "N" = (N : ℂ) := by
    rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hNc
  have hfc' : cc.lookupVar "flag" = (FL : ℂ) := by
    rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hfc
  have huc' : cc.lookupVar "u" = ((ju : Nat) : ℂ) := by
    rw [hccx]; simp [Ctx.withVar, Ctx.lookupVar]
  have hfvc' : cc.lookupVar "f" = ((jf : Nat) : ℂ) := by rw [hccx]; rfl
  have hjuN : ju < 2^bits := by
    rw [valN_toN (valN_pow shDefs F c _ _ 2 bits (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ hnc))] at hju
    exact hju
  have hjf2 : jf < 2 := by
    simpa [valN_toN (evalF_lit_any shDefs F (c.withVar "u" ((ju : Nat) : ℂ)) 2)] using hjf
  have hKb : 2^bits - N < 2^bits := by
    have := Nat.two_pow_pos bits
    omega
  show (∀ p ∈ writerCells shDefs F cc caAssumesW, p.1 < dim)
    ∧ Consistent (writerCells shDefs F cc caAssumesW)
    ∧ CellStep dim _ (writerCells shDefs F cc caAssumesW)
        (writerCells shDefs F cc (caEnsuresWG csCst))
  rw [ca_assumes_cells F cc B bits FL ju jf hbc' hnc' hfc' huc' hfvc',
      caG_ensures_cells F cc B bits FL (2^bits - N) ju jf csCst
        (valN_sub _ _ _ _ _ (2^bits) N
          (valN_pow _ _ _ _ _ 2 bits (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hnc'))
          (valN_var _ _ _ _ _ hNc') hNb)
        hbc' hnc' hfc' huc' hfvc']
  refine ⟨caCells_dim B bits FL ju 0 _ dim hdim hfd, caCells_consistent B bits FL ju 0 _ hFLout, ?_⟩
  -- the ONE statement: `condAdd(bits, base, 2^(bits)-N, flag)` — the callee's `cst` is our `2^bits−N`
  have hnc2 : (cc.withVar "cst" ((2^bits - N : Nat) : ℂ)).lookupVar "bits" = (bits : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hnc'
  have hbc2 : (cc.withVar "cst" ((2^bits - N : Nat) : ℂ)).lookupVar "base" = (B : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hbc'
  have hfc2 : (cc.withVar "cst" ((2^bits - N : Nat) : ℂ)).lookupVar "flag" = (FL : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hfc'
  have hcc2 : (cc.withVar "cst" ((2^bits - N : Nat) : ℂ)).lookupVar "cst"
      = ((2^bits - N : Nat) : ℂ) := by
    simp [Ctx.withVar, Ctx.lookupVar]
  exact condAdd_link F (cc.withVar "cst" ((2^bits - N : Nat) : ℂ)) dim bits B (2^bits - N) FL ju jf
    _ _ hnc2 hbc2 hcc2 hfc2 hKb hFLout hdim hfd hjuN hjf2
    (caCells_dim B bits FL ju 0 _ dim hdim hfd) (caCells_dim B bits FL _ 0 _ dim hdim hfd)
    (fun p hp => hp) (fun p hp _ => hp)
    (fun p hp hnw => absurd (caCells_in_win B bits FL _ 0 _ p hp) hnw)

/-- the `condSub` row as a link. -/
theorem condSub_link (F : Nat) (cc : Ctx) (dim bits B N X : Nat) (u jf : Nat)
    (L M : List (Nat × Bool))
    (hnc : cc.lookupVar "bits" = (bits : ℂ)) (hbc : cc.lookupVar "base" = (B : ℂ))
    (hNc : cc.lookupVar "N" = (N : ℂ)) (hxc : cc.lookupVar "flag" = (X : ℂ))
    (hN0 : 0 < N) (hNb : N ≤ 2^bits) (hXout : X < B ∨ B + 2*bits + 1 ≤ X)
    (hdim : B + 2*bits + 1 ≤ dim) (hxd : X < dim)
    (hu : u < 2^bits) (hjf2 : jf < 2)
    (hLdim : ∀ p ∈ L, p.1 < dim) (hMdim : ∀ p ∈ M, p.1 < dim)
    (hpre : ∀ p ∈ caCells B bits X u 0 (Nat.testBit jf 0), p ∈ L)
    (hM : ∀ p ∈ M, caWin B bits X p.1 →
      p ∈ caCells B bits X ((u + jf*(2^bits - N)) % 2^bits) 0 (Nat.testBit jf 0))
    (hpostF : ∀ p ∈ M, ¬ caWin B bits X p.1 → p ∈ L) :
    CellStep dim (cmCondAdd dim bits B (2^bits - N) X) L M :=
  caShape_link shCondSubReq csCst F cc dim bits B X (2^bits - N) _ _
    (cmCondAdd_pair dim bits B (2^bits - N) X hxd hdim hXout)
    (caAct_local B (2^bits - N) X bits hXout)
    condSub_binders condSub_assumes condSub_ensures
    (condSub_from_chain F cc dim bits B N X hnc hbc hNc hxc hN0 hNb hXout hdim hxd)
    (fun u f => valN_sub shDefs F _ _ _ (2^bits) N
      (valN_pow _ _ _ _ _ 2 bits (evalF_lit_any _ _ _ _)
        (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hnc)))
      (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hNc)) hNb)
    hnc hbc hxc hXout hdim hxd u jf hu hjf2 L M hLdim hMdim hpre hM hpostF

/-- the `ctrlCompare` row as a link on the full window (row at fuel `F+1`). -/
theorem ctrlCompare_link (F : Nat) (cc : Ctx) (dim bits B C CT FL : Nat) (u jf jd : Nat)
    (hnc : cc.lookupVar "bits" = (bits : ℂ)) (hbc : cc.lookupVar "base" = (B : ℂ))
    (hCc : cc.lookupVar "cst" = (C : ℂ)) (hctc : cc.lookupVar "ctrl" = (CT : ℂ))
    (hfc : cc.lookupVar "flag" = (FL : ℂ))
    (hC0 : 0 < C) (hCb : C ≤ 2^bits)
    (hCTout : CT < B ∨ B + 2*bits + 1 ≤ CT) (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hne : CT ≠ FL) (hdim : B + 2*bits + 1 ≤ dim) (hctd : CT < dim) (hfd : FL < dim)
    (hu : u < 2^bits) (hjf2 : jf < 2) (hjd2 : jd < 2) :
    CellStep dim (cmCtrlCompare dim bits B C CT FL)
      (cnCells B bits FL CT u 0 (Nat.testBit jf 0) (Nat.testBit jd 0))
      (cnCells B bits FL CT u 0 (Nat.testBit (Nat.xor jf (jd * cmpGEN u C)) 0)
        (Nat.testBit jd 0)) := by
  have hpair := cmCtrlCompare_pair dim bits B C CT FL hctd hfd hdim hCTout hFLout
  have hm := specTriple_meets (wpre := tcAssumesW) (wpost := tcEnsuresW)
    ctrlCompare_assumes rfl rfl ctrlCompare_ensures rfl rfl hpair
    (ctrlCompare_correct F cc dim bits B C CT FL hnc hbc hCc hctc hfc hC0 hCb hCTout hFLout hne
      hdim hctd hfd)
  rw [ctrlCompare_binders] at hm
  have hu' : u < toN (SExpr.evalF shDefs (F+1) cc (SExpr.pow (.lit 2) (.var "bits"))) := by
    rw [valN_toN (valN_pow shDefs (F+1) cc _ _ 2 bits (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hnc))]
    exact hu
  have hjf' : jf < toN (SExpr.evalF shDefs (F+1) (cc.withVar "u" ((u : Nat) : ℂ)) (SExpr.lit 2)) := by
    rw [valN_toN (evalF_lit_any shDefs (F+1) (cc.withVar "u" ((u : Nat) : ℂ)) 2)]
    exact hjf2
  have hjd' : jd < toN (SExpr.evalF shDefs (F+1)
      ((cc.withVar "u" ((u : Nat) : ℂ)).withVar "f" ((jf : Nat) : ℂ)) (SExpr.lit 2)) := by
    rw [valN_toN (evalF_lit_any shDefs (F+1) _ 2)]
    exact hjd2
  set cc3 := ((cc.withVar "u" ((u : Nat) : ℂ)).withVar "f" ((jf : Nat) : ℂ)).withVar "d"
    ((jd : Nat) : ℂ) with hcc3
  have hbc3 : cc3.lookupVar "base" = (B : ℂ) := by
    rw [hcc3]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc
  have hnc3 : cc3.lookupVar "bits" = (bits : ℂ) := by
    rw [hcc3]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc
  have hCc3 : cc3.lookupVar "cst" = (C : ℂ) := by
    rw [hcc3]; simpa [Ctx.withVar, Ctx.lookupVar] using hCc
  have hctc3 : cc3.lookupVar "ctrl" = (CT : ℂ) := by
    rw [hcc3]; simpa [Ctx.withVar, Ctx.lookupVar] using hctc
  have hfc3 : cc3.lookupVar "flag" = (FL : ℂ) := by
    rw [hcc3]; simpa [Ctx.withVar, Ctx.lookupVar] using hfc
  have huc3 : cc3.lookupVar "u" = ((u : Nat) : ℂ) := by
    rw [hcc3]; simp [Ctx.withVar, Ctx.lookupVar]
  have hfvc3 : cc3.lookupVar "f" = ((jf : Nat) : ℂ) := by
    rw [hcc3]; simp [Ctx.withVar, Ctx.lookupVar]
  have hdc3 : cc3.lookupVar "d" = ((jd : Nat) : ℂ) := by rw [hcc3]; rfl
  have hm' : (∀ p ∈ writerCells shDefs (F+1) cc3 tcEnsuresW, p.1 < dim) →
      ∀ p ∈ writerCells shDefs (F+1) cc3 tcEnsuresW,
        tcAct B C CT FL bits (basisOf shDefs (F+1) cc3 tcAssumesW (fun _ => false)) p.1 = p.2 :=
    hm u hu' jf hjf' jd hjd'
  have hAc := tc_assumes_cells (F+1) cc3 B bits FL CT u jf jd hbc3 hnc3 hfc3 hctc3 huc3 hfvc3 hdc3
  have hEc := tc_ensures_cells F cc3 B bits FL CT C u jf jd hbc3 hnc3 hCc3 hfc3 hctc3 huc3 hfvc3 hdc3
  rw [hEc] at hm'
  have hm'' := hm' (cnCells_dim B bits FL CT u 0 _ _ dim hdim hfd hctd)
  refine step_cnWin dim _ _ hpair B bits FL CT u u _ _ _ _ (tcAct_local B C CT FL bits hCTout)
    hdim hfd hctd (basisOf shDefs (F+1) cc3 tcAssumesW (fun _ => false)) ?_ hm''
  rw [← hAc]
  exact basisOf_meets shDefs (F+1) cc3 tcAssumesW rfl
    (by rw [hAc]; exact cnCells_consistent B bits FL CT u 0 _ _ hFLout hCTout hne) (fun _ => false)

/-! ## §6  The row — `cAddModN` from its four callees -/

theorem cmpGEN_eq_ite (x N : Nat) : cmpGEN x N = if decide (N ≤ x) then 1 else 0 := by
  unfold cmpGEN
  by_cases h : N ≤ x <;> simp [h]

theorem cmpGEN_lt_two (x N : Nat) : cmpGEN x N < 2 := by
  unfold cmpGEN
  split <;> omega

/-- **`cAddModN` FROM THE CHAIN.**  The `cAddModN` block holds for its five lowered statements; the
    proof cites `condAdd_from_chain` (twice — once through `condSub_from_chain`),
    `compareConst_correct`, `ctrlCompare_correct`, the number lemma `cAddModN_arith`, and NOTHING
    about the stages' circuits beyond their locality and well-typedness. -/
theorem cAddModN_from_chain (F : Nat) (c : Ctx) (dim bits B N C CT FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hNc : c.lookupVar "N" = (N : ℂ)) (hCc : c.lookupVar "cst" = (C : ℂ))
    (hctc : c.lookupVar "ctrl" = (CT : ℂ)) (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits) (hC0 : 0 < C) (hCN : C < N)
    (hCTout : CT < B ∨ B + 2*bits + 1 ≤ CT) (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hne : CT ≠ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hctd : CT < dim) (hfd : FL < dim) :
    specTriple shCAddModNReq shDefs F c dim
      (Com.useq (cmCondAdd dim bits B C CT)
        (Com.useq (cmCompare dim bits B N FL)
          (Com.useq (cmCondAdd dim bits B (2^bits - N) FL)
            (Com.useq (cmCtrlCompare dim bits B C CT FL)
              (Com.embedU (BaseUCom.CNOT CT FL)))))) := by
  refine specTriple_of_cellStep (wpre := cnW (.var "u"))
    (wpost := cnW (SExpr.mod (SExpr.add (.var "u") (SExpr.mul (.var "d") (.var "cst"))) (.var "N")))
    cAddModN_assumes rfl rfl cAddModN_ensures rfl rfl ?_
  rw [cAddModN_binders]
  intro ju hju jd hjd
  set cc := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "d" ((jd : Nat) : ℂ) with hccx
  have hbc' : cc.lookupVar "base" = (B : ℂ) := by
    rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc
  have hnc' : cc.lookupVar "bits" = (bits : ℂ) := by
    rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc
  have hNc' : cc.lookupVar "N" = (N : ℂ) := by
    rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hNc
  have hCc' : cc.lookupVar "cst" = (C : ℂ) := by
    rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hCc
  have hctc' : cc.lookupVar "ctrl" = (CT : ℂ) := by
    rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hctc
  have hfc' : cc.lookupVar "flag" = (FL : ℂ) := by
    rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hfc
  have huc' : cc.lookupVar "u" = ((ju : Nat) : ℂ) := by
    rw [hccx]; simp [Ctx.withVar, Ctx.lookupVar]
  have hdc' : cc.lookupVar "d" = ((jd : Nat) : ℂ) := by rw [hccx]; rfl
  have hjuN : ju < N := by
    rw [valN_toN (valN_var shDefs F c "N" N hNc)] at hju
    exact hju
  have hjd2 : jd < 2 := by
    simpa [valN_toN (evalF_lit_any shDefs F (c.withVar "u" ((ju : Nat) : ℂ)) 2)] using hjd
  have hCb : C < 2^bits := by omega
  have hNb : N ≤ 2^bits := by omega
  have hjub : ju < 2^bits := by omega
  show (∀ p ∈ writerCells shDefs F cc (cnW (.var "u")), p.1 < dim)
    ∧ Consistent (writerCells shDefs F cc (cnW (.var "u")))
    ∧ CellStep dim _ (writerCells shDefs F cc (cnW (.var "u")))
        (writerCells shDefs F cc
          (cnW (SExpr.mod (SExpr.add (.var "u") (SExpr.mul (.var "d") (.var "cst"))) (.var "N"))))
  rw [cn_cells F cc B bits FL CT jd ju (.var "u") (valN_toN (valN_var shDefs F cc "u" ju huc'))
        hbc' hnc' hfc' hctc' hdc',
      cn_cells F cc B bits FL CT jd ((ju + jd*C) % N) _
        (valN_toN (valN_mod _ _ _ _ _ (ju + jd*C) N
          (evalF_add_nat _ _ _ _ _ ju (jd*C) (valN_var _ _ _ _ _ huc')
            (evalF_mul_nat _ _ _ _ _ jd C (valN_var _ _ _ _ _ hdc') (valN_var _ _ _ _ _ hCc')))
          (valN_var _ _ _ _ _ hNc') hN0))
        hbc' hnc' hfc' hctc' hdc']
  refine ⟨cnCells_dim B bits FL CT ju 0 false _ dim hdim hfd hctd,
    cnCells_consistent B bits FL CT ju 0 false _ hFLout hCTout hne, ?_⟩
  -- ── STEP 1: `condAdd(bits, base, cst, ctrl)` — window at `ctrl`; `flag` rides ──
  have hnc1 : (cc.withVar "flag" ((CT : Nat) : ℂ)).lookupVar "bits" = (bits : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hnc'
  have hbc1 : (cc.withVar "flag" ((CT : Nat) : ℂ)).lookupVar "base" = (B : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hbc'
  have hCc1 : (cc.withVar "flag" ((CT : Nat) : ℂ)).lookupVar "cst" = (C : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hCc'
  have hfc1 : (cc.withVar "flag" ((CT : Nat) : ℂ)).lookupVar "flag" = ((CT : Nat) : ℂ) := by
    simp [Ctx.withVar, Ctx.lookupVar]
  obtain ⟨w1a, w1b, w1c⟩ := cn_window_CT B bits FL CT ju ((ju + jd*C) % 2^bits) false
    (Nat.testBit jd 0) (Nat.testBit jd 0) hFLout hne
  have h1 : CellStep dim (cmCondAdd dim bits B C CT)
      (cnCells B bits FL CT ju 0 false (Nat.testBit jd 0))
      (cnCells B bits FL CT ((ju + jd*C) % 2^bits) 0 false (Nat.testBit jd 0)) :=
    condAdd_link F (cc.withVar "flag" ((CT : Nat) : ℂ)) dim bits B C CT ju jd _ _
      hnc1 hbc1 hCc1 hfc1 hCb hCTout hdim hctd hjub hjd2
      (cnCells_dim B bits FL CT ju 0 false _ dim hdim hfd hctd)
      (cnCells_dim B bits FL CT _ 0 false _ dim hdim hfd hctd) w1a w1b w1c
  obtain ⟨v1, hv1⟩ : ∃ v1, v1 = (ju + jd*C) % 2^bits := ⟨_, rfl⟩
  rw [← hv1] at h1
  have hv1b : v1 < 2^bits := by rw [hv1]; exact Nat.mod_lt _ (Nat.two_pow_pos bits)
  -- ── STEP 2: `compareConst(bits, base, N, flag)` — window at `flag`; `ctrl` rides ──
  obtain ⟨w2a, w2b, w2c⟩ := cn_window_FL B bits FL CT v1 v1 (Nat.testBit 0 0)
    (xor (Nat.testBit 0 0) (decide (N ≤ v1))) (Nat.testBit jd 0) hCTout hne
  have h2 := compareConst_link F cc dim bits B N FL v1 0 _ _ hnc' hbc' hNc' hfc' hN0 hNb hFLout
    hdim hfd hv1b (by omega)
    (cnCells_dim B bits FL CT v1 0 _ _ dim hdim hfd hctd)
    (cnCells_dim B bits FL CT v1 0 _ _ dim hdim hfd hctd) w2a w2b w2c
  have hb1 : xor (Nat.testBit 0 0) (decide (N ≤ v1)) = Nat.testBit (cmpGEN v1 N) 0 := by
    rw [testBit_cmpGEN, Nat.zero_testBit, Bool.false_xor]
  rw [hb1, Nat.zero_testBit] at h2
  -- ── STEP 3: `condSub(bits, base, N, flag)` — window at `flag`; `ctrl` rides ──
  have hcm2 : cmpGEN v1 N < 2 := cmpGEN_lt_two v1 N
  obtain ⟨w3a, w3b, w3c⟩ := cn_window_FL B bits FL CT v1
    ((v1 + cmpGEN v1 N * (2^bits - N)) % 2^bits)
    (Nat.testBit (cmpGEN v1 N) 0) (Nat.testBit (cmpGEN v1 N) 0) (Nat.testBit jd 0) hCTout hne
  have h3 := condSub_link F cc dim bits B N FL v1 (cmpGEN v1 N) _ _ hnc' hbc' hNc' hfc' hN0 hNb
    hFLout hdim hfd hv1b hcm2
    (cnCells_dim B bits FL CT v1 0 _ _ dim hdim hfd hctd)
    (cnCells_dim B bits FL CT _ 0 _ _ dim hdim hfd hctd) w3a w3b w3c
  obtain ⟨v2, hv2⟩ : ∃ v2, v2 = (v1 + cmpGEN v1 N * (2^bits - N)) % 2^bits := ⟨_, rfl⟩
  rw [← hv2] at h3
  have hv2b : v2 < 2^bits := by rw [hv2]; exact Nat.mod_lt _ (Nat.two_pow_pos bits)
  -- ── STEP 4: `ctrlCompare(bits, base, cst, ctrl, flag)` — the full window ──
  have h4 := ctrlCompare_link F cc dim bits B C CT FL v2 (cmpGEN v1 N) jd hnc' hbc' hCc' hctc' hfc'
    hC0 (by omega) hCTout hFLout hne hdim hctd hfd hv2b hcm2 hjd2
  -- ── STEP 5: `CX(ctrl, flag)` ──
  have h5 := cx_cellStep dim B bits FL CT v2 (Nat.testBit (Nat.xor (cmpGEN v1 N) (jd * cmpGEN v2 C)) 0)
    (Nat.testBit jd 0) hFLout hCTout hne hdim hfd hctd
  have hchain := CellStep.seq h1 (CellStep.seq h2 (CellStep.seq h3 (CellStep.seq h4 h5)))
  -- ── the NUMBERS: `v2 = (u + d·C) mod N` and the flag returns to `0` (`cAddModN_arith`) ──
  have hdN : jd = if Nat.testBit jd 0 then 1 else 0 := by
    interval_cases jd <;> rfl
  obtain ⟨hval, hflag⟩ := cAddModN_arith bits N C ju (Nat.testBit jd 0) hN0 h2N hC0 hCN hjuN
  rw [← hdN, ← hv1, ← cmpGEN_eq_ite v1 N, ← hv2] at hval hflag
  have hf4 : Nat.testBit (Nat.xor (cmpGEN v1 N) (jd * cmpGEN v2 C)) 0
      = xor (decide (N ≤ v1)) (Nat.testBit jd 0 && decide (C ≤ v2)) := by
    rw [testBit_xor_ctrl (cmpGEN v1 N) jd v2 C hjd2, testBit_cmpGEN]
  rw [hf4, hflag, hval] at hchain
  exact hchain

/-! ## §6a  The rows on the corpus's own lowering -/

/-- **THE TWO HALVES MEET** for `condSub`: the row holds for the command the corpus lowers
    `condSub` to. -/
theorem condSub_meets_its_spec (F : Nat) (c : Ctx) (dim bits B N FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hNc : c.lookupVar "N" = (N : ℂ)) (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hN0 : 0 < N) (hNb : N ≤ 2^bits)
    (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hfd : FL < dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] (G+12) env
            (Circ.call "condSub"
              [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit FL]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm) :
    specTriple shCondSubReq shDefs F c dim Cm := by
  rw [condSub_lower_G] at hC2
  cases hC2
  exact condSub_from_chain F c dim bits B N FL hnc hbc hNc hfc hN0 hNb hFLout hdim hfd

/-- ANTI-VACUITY for `condSub` at `bits = 2`, `N = 3`, `flag = 5`, with `hC` from the corpus's
    own lowering. -/
theorem condSub_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "bits" = ((2 : Nat) : ℂ)) (hbc : c.lookupVar "base" = ((0 : Nat) : ℂ))
    (hNc : c.lookupVar "N" = ((3 : Nat) : ℂ)) (hfc : c.lookupVar "flag" = ((5 : Nat) : ℂ)) :
    specTriple shCondSubReq shDefs F c 6
      (Com.useq (caPM 6 0 (2^2 - 3) 5 2)
        (Com.useq (gateCom 6 (cuccaro_n_bit_adder_full 2 0)) (caPM 6 0 (2^2 - 3) 5 2))) :=
  condSub_meets_its_spec F c 6 2 0 3 5 hnc hbc hNc hfc (by omega) (by norm_num)
    (Or.inr (by omega)) (by omega) (by omega) 0 [] [] _ (condSub_lower_G 6 2 0 3 5 0 [] [])

/-- **THE TWO HALVES MEET** for `cAddModN`.
    The `if cst = 0` guard never fires under the block's own `requires` (`0 < cst`), so the
    lowering's branch is discharged by `if_neg`. -/
theorem cAddModN_meets_its_spec (F : Nat) (c : Ctx) (dim bits B N C CT FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hNc : c.lookupVar "N" = (N : ℂ)) (hCc : c.lookupVar "cst" = (C : ℂ))
    (hctc : c.lookupVar "ctrl" = (CT : ℂ)) (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits) (hC0 : 0 < C) (hCN : C < N)
    (hCTout : CT < B ∨ B + 2*bits + 1 ≤ CT) (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hne : CT ≠ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hctd : CT < dim) (hfd : FL < dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] (G+19) env
            (Circ.call "cAddModN"
              [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit C,
               GExpr.lit CT, GExpr.lit FL] MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm) :
    specTriple shCAddModNReq shDefs F c dim Cm := by
  rw [cAddModN_lower_G, if_neg (show ¬ (C = 0) by omega)] at hC2
  cases hC2
  exact cAddModN_from_chain F c dim bits B N C CT FL hnc hbc hNc hCc hctc hfc
    hN0 h2N hC0 hCN hCTout hFLout hne hdim hctd hfd

/-- ANTI-VACUITY at a real setting, `hC` from the corpus's own lowering.  `bits=3, N=4` makes
    `2*N ≤ 2^bits` TIGHT (8 ≤ 8), and `ctrl`/`flag` sit ABOVE the block `[0,7)`. -/
theorem cAddModN_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "bits" = ((3 : Nat) : ℂ)) (hbc : c.lookupVar "base" = ((0 : Nat) : ℂ))
    (hNc : c.lookupVar "N" = ((4 : Nat) : ℂ)) (hCc : c.lookupVar "cst" = ((1 : Nat) : ℂ))
    (hctc : c.lookupVar "ctrl" = ((8 : Nat) : ℂ))
    (hfc : c.lookupVar "flag" = ((7 : Nat) : ℂ)) :
    specTriple shCAddModNReq shDefs F c 9
      (Com.useq (cmCondAdd 9 3 0 1 8)
        (Com.useq (cmCompare 9 3 0 4 7)
          (Com.useq (cmCondAdd 9 3 0 (2^3 - 4) 7)
            (Com.useq (cmCtrlCompare 9 3 0 1 8 7)
              (Com.embedU (BaseUCom.CNOT 8 7)))))) :=
  cAddModN_meets_its_spec F c 9 3 0 4 1 8 7 hnc hbc hNc hCc hctc hfc
    (by omega) (by norm_num) (by omega) (by omega)
    (Or.inr (by omega)) (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
    0 [] [] _ (cAddModN_lower_G 9 3 0 4 1 8 7 0 [] [])

/-! ## §7  gates -/

#verify_clean FormalRV.QParamSpec.CorpusShor.caWin_sub_cnWin
#verify_clean FormalRV.QParamSpec.CorpusShor.caCells_in_win
#verify_clean FormalRV.QParamSpec.CorpusShor.pmF_local
#verify_clean FormalRV.QParamSpec.CorpusShor.pmF_local_ca
#verify_clean FormalRV.QParamSpec.CorpusShor.gate_local_ca
#verify_clean FormalRV.QParamSpec.CorpusShor.ccAct_local_ca
#verify_clean FormalRV.QParamSpec.CorpusShor.cmCondAdd_pair
#verify_clean FormalRV.QParamSpec.CorpusShor.caAct_local
#verify_clean FormalRV.QParamSpec.CorpusShor.cmCompare_pair
#verify_clean FormalRV.QParamSpec.CorpusShor.cmpAct_local
#verify_clean FormalRV.QParamSpec.CorpusShor.cmCtrlCompare_pair
#verify_clean FormalRV.QParamSpec.CorpusShor.pmF_local_cn
#verify_clean FormalRV.QParamSpec.CorpusShor.tcAct_local
#verify_clean FormalRV.QParamSpec.CorpusShor.mem_cnCells
#verify_clean FormalRV.QParamSpec.CorpusShor.cnCells_dim
#verify_clean FormalRV.QParamSpec.CorpusShor.cnCells_consistent
#verify_clean FormalRV.QParamSpec.CorpusShor.cnCells_in_win
#verify_clean FormalRV.QParamSpec.CorpusShor.block_wire_cell
#verify_clean FormalRV.QParamSpec.CorpusShor.cn_window_CT
#verify_clean FormalRV.QParamSpec.CorpusShor.cn_window_FL
#verify_clean FormalRV.QParamSpec.CorpusShor.caG_ensures_cells
#verify_clean FormalRV.QParamSpec.CorpusShor.testBit_xor_cmpGEN
#verify_clean FormalRV.QParamSpec.CorpusShor.testBit_mul_cmpGEN
#verify_clean FormalRV.QParamSpec.CorpusShor.testBit_xor_ctrl
#verify_clean FormalRV.QParamSpec.CorpusShor.cc_ensures_cells
#verify_clean FormalRV.QParamSpec.CorpusShor.tc_assumes_cells
#verify_clean FormalRV.QParamSpec.CorpusShor.tc_ensures_cells
#verify_clean FormalRV.QParamSpec.CorpusShor.cn_cells
#verify_clean FormalRV.QParamSpec.CorpusShor.step_caWin
#verify_clean FormalRV.QParamSpec.CorpusShor.step_cnWin
#verify_clean FormalRV.QParamSpec.CorpusShor.cxG0_CT
#verify_clean FormalRV.QParamSpec.CorpusShor.cxG0_FL
#verify_clean FormalRV.QParamSpec.CorpusShor.cx_cellStep
#verify_clean FormalRV.QParamSpec.CorpusShor.caShape_link
#verify_clean FormalRV.QParamSpec.CorpusShor.condAdd_link
#verify_clean FormalRV.QParamSpec.CorpusShor.compareConst_link
#verify_clean FormalRV.QParamSpec.CorpusShor.condSub_from_chain
#verify_clean FormalRV.QParamSpec.CorpusShor.condSub_link
#verify_clean FormalRV.QParamSpec.CorpusShor.ctrlCompare_link
#verify_clean FormalRV.QParamSpec.CorpusShor.cmpGEN_eq_ite
#verify_clean FormalRV.QParamSpec.CorpusShor.cmpGEN_lt_two
#verify_clean FormalRV.QParamSpec.CorpusShor.cAddModN_from_chain
#verify_clean FormalRV.QParamSpec.CorpusShor.condSub_meets_its_spec
#verify_clean FormalRV.QParamSpec.CorpusShor.condSub_row_is_satisfiable
#verify_clean FormalRV.QParamSpec.CorpusShor.cAddModN_meets_its_spec
#verify_clean FormalRV.QParamSpec.CorpusShor.cAddModN_row_is_satisfiable

end FormalRV.QParamSpec.CorpusShor
