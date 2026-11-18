import FormalRV.Audit.IonQ.Semantic.Compilation.Run.Frame
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdLeaves
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdCompare

/-!
# A step of the binary GCD, on words

`iqGcdStep(D, tr, uB, wB, zA, zM, cB, cb)` is one step of the recorded binary GCD on the
registers `u` and `w` of `D` wires.  The flag `zA` takes the XOR of the two registers' bits 1;
`w` becomes `w + u` or, between two complements under that flag, `w − u`; a chain of `CX` pairs
shifts it down by one; the flag `zM` takes, under `zA`, a comparison of the top `tr` bits of the
two registers; and the registers are swapped under `zM`.

* `triAdd_run`: the measured adder placed on three registers.
* `bit2`: two flags as a number; `xorAll`: a register complemented under a flag; `shrVal`: a
  register after the chain of `CX` pairs (`shrW_val`).
* `gcdV`: the comparison's placement in a step, three rails and the two flag wires.
* `GLay`: the five registers of a step.  `gsA`, `gsW`, `gsM`: the flags and the register `w` a
  step leaves.  `gcdStep_run`: the step, a run of `D − 1 + tr` releases with no sign.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Framework FormalRV.Shor.Program.GateLang
open FormalRV.Descent.Passes.GroundExec
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets)
open FormalRV.Audit.Shared.MeasAdder
open FormalRV.QParamSpec.BasisCarryTree (carryAtB)

variable (ae : ArrEnv) (dim : Nat) (tape : Nat → Bool)

/-! ## The adder on three registers -/

/-- **`gidneyAddNoCarry(n, cb)` placed by `tri` on the caller's wires**: the register on
`[aB, aB + n)` is added into the one on `[bB, bB + n)`; `n − 1` releases. -/
theorem triAdd_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n aB bB cB cb : Nat) (hargs : args.map (fun e ↦ e.eval env ae) = [n, cb])
    (hx : ∀ z, W (x.eval ((idxVar, z) :: env) ae) = tri aB bB cB z) (hn : 2 ≤ n)
    (hA : aB + n ≤ dim) (hB : bB + n ≤ dim) (hC : cB + (n - 1) ≤ dim)
    (hR : cb + (n - 1) ≤ dim) (dAB : Disj aB n bB n) (dAC : Disj aB n cB (n - 1))
    (dBC : Disj bB n cB (n - 1)) (dAR : Disj aB n cb (n - 1)) (dBR : Disj bB n cb (n - 1))
    (dCR : Disj cB (n - 1) cb (n - 1)) (X Y : Nat) (s : WState) (hs : s.pend = none)
    (hX : ∀ i < n, s.word (aB + i) = X.testBit i) (hY : ∀ i < n, s.word (bB + i) = Y.testBit i)
    (hCc : ∀ j < n - 1, s.word (cB + j) = false) (hRc : ∀ k < n - 1, s.word (cb + k) = false) :
    Rel tape (exec iqGadgets ae dim true tape (d + 4) (.call "gidneyAddNoCarry" args (.gen x))
        env W s) s (n - 1)
      (seg bB n (X + Y).testBit (seg cb (n - 1) (relOut tape s.pos) s.word)) := by
  have hr : Rails (tri aB bB cB) n (n - 1) dim := rails_tri dim hA hB hC dAB dAC dBC
  have hrc : RecsOff (tri aB bB cB) n (n - 1) cb (n - 1) dim :=
    recsOff_tri dim hR (by omega) (by omega) (by omega)
  have hw : s.word = lab3 (wA (tri aB bB cB)) (wB (tri aB bB cB)) (wC (tri aB bB cB)) n (n - 1)
      s.word X.testBit Y.testBit (fun _ ↦ false) :=
    lab3_of_reads (fun i hi ↦ by rw [wA_tri]; exact hX i hi)
      (fun i hi ↦ by rw [wB_tri]; exact hY i hi) (fun j hj ↦ by rw [wC_tri]; exact hCc j hj)
  refine (addNoCarry_run ae dim tape hr hn cb hrc X Y s.word d env W args x hargs
    (funext hx).symm s hs hw (fun k hk ↦ hRc k hk)).congr Iff.rfl (fun _ ↦ rfl) (fun _ ↦ ?_) rfl
  rw [lab3_seg (fun i _ ↦ wA_tri aB bB cB i) (fun i _ ↦ wB_tri aB bB cB i)
    (fun j _ ↦ wC_tri aB bB cB j), wr_seg]
  have h1 : seg aB n X.testBit (seg cb (n - 1) (fun k ↦ tape (s.pos + 2 * k)) s.word) =
      seg cb (n - 1) (fun k ↦ tape (s.pos + 2 * k)) s.word :=
    seg_self fun i hi ↦ by
      rw [seg_out (by omega)]
      exact hX i hi
  rw [h1]
  exact seg_self fun j hj ↦ by
    rw [seg_out (by omega), seg_out (by omega)]
    exact hCc j hj

/-! ## Flags and values -/

/-- Two flags as a number. -/
def bit2 (a m : Bool) : Nat := a.toNat + 2 * m.toNat

theorem bit2_0 (a m : Bool) : (bit2 a m).testBit 0 = a := by cases a <;> cases m <;> rfl

theorem bit2_1 (a m : Bool) : (bit2 a m).testBit 1 = m := by cases a <;> cases m <;> rfl

/-- A register complemented when the flag is set. -/
def xorAll (c : Bool) (D V : Nat) : Nat := if c = true then cmplN D V else V

theorem testBit_xorAll (c : Bool) {D V i : Nat} (hi : i < D) :
    (xorAll c D V).testBit i = xor (V.testBit i) c := by
  unfold xorAll
  cases c
  · rw [if_neg Bool.false_ne_true, Bool.xor_false]
  · rw [if_pos rfl, testBit_cmplN hi, Bool.xor_true]

/-- **A register of `D` bits after the ascending chain of `CX` pairs**: shifted down by one,
and complemented when its bottom bit was set. -/
def shrVal (D V : Nat) : Nat :=
  if V.testBit 0 = true then cmplN D ((V % 2 ^ D) >>> 1) else (V % 2 ^ D) >>> 1

theorem testBit_shrVal {D V i : Nat} (hi : i < D) :
    (shrVal D V).testBit i =
      if i + 1 < D then xor (V.testBit 0) (V.testBit (i + 1)) else V.testBit 0 := by
  unfold shrVal
  by_cases hz : V.testBit 0 = true
  · rw [if_pos hz, testBit_cmplN hi, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, hz]
    by_cases h1 : i + 1 < D
    · rw [if_pos h1]
      simp [h1, Nat.add_comm 1 i]
    · rw [if_neg h1]
      simp [h1, Nat.add_comm 1 i]
  · have hz' : V.testBit 0 = false := by simpa using hz
    rw [if_neg hz, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, hz']
    by_cases h1 : i + 1 < D
    · rw [if_pos h1]
      simp [h1, Nat.add_comm 1 i]
    · rw [if_neg h1]
      simp [h1, Nat.add_comm 1 i]

/-- The chain's word, when the register holds a number. -/
theorem shrW_val {b m : Nat} (g : Word) (V : Nat) (hV : ∀ i < m + 1, g (b + i) = V.testBit i) :
    shrW b m g = seg b (m + 1) (shrVal (m + 1) V).testBit g := by
  unfold shrW
  refine seg_congr fun i hi ↦ ?_
  have h0 : g b = V.testBit 0 := hV 0 (by omega)
  rw [testBit_shrVal hi, h0]
  by_cases him : i < m
  · rw [if_pos him, if_pos (by omega), show b + i + 1 = b + (i + 1) by omega,
      hV (i + 1) (by omega)]
  · rw [if_neg him, if_neg (by omega)]

/-! ## The comparison's placement -/

/-- The placement of the comparison in a step: three rails of `tr` wires, then the two flag
wires. -/
def gcdV (tr aB bB cB zA : Nat) (z : Nat) : Nat :=
  if z < 3 * tr then tri aB bB cB z else zA + (z - 3 * tr)

section GcdV

variable {tr aB bB cB zA : Nat}

theorem gcdV_a {i : Nat} (hi : i < tr) : wA (gcdV tr aB bB cB zA) i = aB + i := by
  show gcdV tr aB bB cB zA (3 * i) = _
  unfold gcdV
  rw [if_pos (by omega), tri_a]

theorem gcdV_b {i : Nat} (hi : i < tr) : wB (gcdV tr aB bB cB zA) i = bB + i := by
  show gcdV tr aB bB cB zA (3 * i + 1) = _
  unfold gcdV
  rw [if_pos (by omega), tri_b]

theorem gcdV_c {i : Nat} (hi : i < tr) : wC (gcdV tr aB bB cB zA) i = cB + i := by
  show gcdV tr aB bB cB zA (3 * i + 2) = _
  unfold gcdV
  rw [if_pos (by omega), tri_c]

theorem gcdV_z : gcdV tr aB bB cB zA (3 * tr) = zA := by
  unfold gcdV
  rw [if_neg (by omega), Nat.sub_self, Nat.add_zero]

theorem gcdV_m : gcdV tr aB bB cB zA (3 * tr + 1) = zA + 1 := by
  unfold gcdV
  rw [if_neg (by omega), Nat.add_sub_cancel_left]

end GcdV

/-- A write of the first flag, the second clear: the two flags as a segment. -/
theorem flag1_seg {zA : Nat} (g : Word) (a : Bool) (h1 : g (zA + 1) = false) :
    update g zA a = seg zA 2 (bit2 a false).testBit g := by
  funext u
  by_cases h0 : u = zA
  · subst h0
    rw [update_eq, seg_in (Nat.le_refl _) (by omega), Nat.sub_self, bit2_0]
  · rw [update_neq _ _ _ _ h0]
    by_cases hm : u = zA + 1
    · subst hm
      rw [seg_at (by omega : 1 < 2), bit2_1, h1]
    · rw [seg_out (by omega)]

/-- A write of the second flag under a segment off the flags: the two flags as a segment. -/
theorem flag2_seg {zA b k : Nat} {o : Nat → Bool} (g : Word) (a m : Bool) (hz : g zA = a)
    (hd : zA + 2 ≤ b ∨ b + k ≤ zA) :
    seg b k o (update g (zA + 1) m) = seg zA 2 (bit2 a m).testBit (seg b k o g) := by
  funext u
  by_cases hm : u = zA + 1
  · subst hm
    rw [seg_out (by omega), update_eq, seg_at (by omega : 1 < 2), bit2_1]
  · by_cases h0 : u = zA
    · subst h0
      rw [seg_out (by omega), update_neq _ _ _ _ hm, hz, seg_in (Nat.le_refl _) (by omega),
        Nat.sub_self, bit2_0]
    · rw [seg_out (b := zA) (by omega)]
      by_cases hin : b ≤ u ∧ u < b + k
      · rw [seg_in hin.1 hin.2, seg_in hin.1 hin.2]
      · rw [seg_out (by omega), seg_out (by omega), update_neq _ _ _ _ hm]

/-! ## The step -/

/-- **The five registers of a step**: `u` and `w` on `D` wires, the two flag wires from `zA`,
`cw` carries and `rw` records, on the device and pairwise apart. -/
structure GLay (D cw rw uB wB zA cB cb dim : Nat) : Prop where
  uLt : uB + D ≤ dim
  wLt : wB + D ≤ dim
  zLt : zA + 2 ≤ dim
  cLt : cB + cw ≤ dim
  rLt : cb + rw ≤ dim
  uW : Disj uB D wB D
  uZ : Disj uB D zA 2
  uC : Disj uB D cB cw
  uR : Disj uB D cb rw
  wZ : Disj wB D zA 2
  wC : Disj wB D cB cw
  wR : Disj wB D cb rw
  zC : Disj zA 2 cB cw
  zR : Disj zA 2 cb rw
  cR : Disj cB cw cb rw

/-- The first flag of a step: the XOR of the two registers' bits 1. -/
def gsA (U Wv : Nat) : Bool := xor (Wv.testBit 1) (U.testBit 1)

/-- The register `w` after a step's arithmetic: `w + u`, or `w − u` between two complements,
then the chain of `CX` pairs. -/
def gsW (D U Wv : Nat) : Nat :=
  shrVal D (xorAll (gsA U Wv) D (U + xorAll (gsA U Wv) D Wv))

/-- The second flag of a step: under the first, the comparison of the registers' top `tr`
bits. -/
def gsM (D tr U Wv : Nat) : Bool :=
  gsA U Wv && carryAtB (U >>> (D - tr)) (cmplN tr (gsW D U Wv >>> (D - tr))) tr

set_option maxHeartbeats 8000000 in
/-- **`iqGcdStep(D, tr, uB, wB, zA, zM, cB, cb)` on words**, called on the caller's wires,
`zM = zA + 1`.  From the registers `U` and `Wv`, the two flags, the carries and the step's
`D − 1 + tr` records clear, the flags become `gsA` and `gsM`, the registers `U` and `gsW`,
swapped when `gsM` is set, and the records hold the outcomes.  A run of `D − 1 + tr` releases
with no sign. -/
theorem gcdStep_run (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (D tr uB wB zA zM cB cb cw rw cb0 : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [D, tr, uB, wB, zA, zM, cB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hzM : zM = zA + 1) (hD : 2 ≤ D)
    (htr : 2 ≤ tr) (htD : tr ≤ D) (hcw1 : D - 1 ≤ cw) (hcw2 : tr ≤ cw)
    (L : GLay D cw rw uB wB zA cB cb0 dim) (hcb1 : cb0 ≤ cb)
    (hcb2 : cb + (D - 1 + tr) ≤ cb0 + rw) (U Wv : Nat) (s : WState) (hs : s.pend = none)
    (hU : ∀ i < D, s.word (uB + i) = U.testBit i)
    (hWv : ∀ i < D, s.word (wB + i) = Wv.testBit i) (hZ : ∀ j < 2, s.word (zA + j) = false)
    (hC : ∀ j < cw, s.word (cB + j) = false) (hR : ∀ k < D - 1 + tr, s.word (cb + k) = false) :
    Rel tape (exec iqGadgets ae dim true tape (dp + 6) (.call "iqGcdStep" args (.gen x)) env W s)
      s (D - 1 + tr)
      (seg zA 2 (bit2 (gsA U Wv) (gsM D tr U Wv)).testBit
        (seg wB D (if gsM D tr U Wv = true then U else gsW D U Wv).testBit
          (seg uB D (if gsM D tr U Wv = true then gsW D U Wv else U).testBit
            (seg cb (D - 1 + tr) (relOut tape s.pos) s.word)))) := by
  subst hzM
  obtain ⟨g0, hg0⟩ : ∃ g0, GadgetEnv.find iqGadgets "iqGcdStep" = some g0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (dp + 5) env W s hg0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hg0
  simp at hg0
  subst hg0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hU hWv hZ hC hR
  have uLt := L.uLt
  have wLt := L.wLt
  have zLt := L.zLt
  have L3 : Lay3 zA 2 wB D uB D cb (D - 1 + tr) :=
    { aT := by have := L.wZ; omega
      aV := by have := L.uZ; omega
      aR := by have := L.zR; omega
      tV := by have := L.uW; omega
      tR := by have := L.wR; omega
      vR := by have := L.uR; omega }
  -- the values
  obtain ⟨a, ha⟩ : ∃ a : Bool, a = gsA U Wv := ⟨_, rfl⟩
  obtain ⟨W1, hW1⟩ : ∃ W1 : Nat, W1 = xorAll a D Wv := ⟨_, rfl⟩
  obtain ⟨W2, hW2⟩ : ∃ W2 : Nat, W2 = U + W1 := ⟨_, rfl⟩
  obtain ⟨W3, hW3⟩ : ∃ W3 : Nat, W3 = xorAll a D W2 := ⟨_, rfl⟩
  obtain ⟨W4, hW4⟩ : ∃ W4 : Nat, W4 = shrVal D W3 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : Bool,
      m = (a && carryAtB (U >>> (D - tr)) (cmplN tr (W4 >>> (D - tr))) tr) := ⟨_, rfl⟩
  have hW4' : gsW D U Wv = W4 := by
    rw [hW4, hW3, hW2, hW1, ha]
    rfl
  have hm' : gsM D tr U Wv = m := by
    rw [hm, ha, ← hW4']
    rfl
  rw [hm', hW4', ← ha]
  -- the carries, which no part writes
  have hoffC : ∀ (sb : Nat) (w : Word) (A' T' V' : Nat) (Fc : Word → Word),
      Inv3 zA 2 wB D uB D cb (D - 1 + tr) sb g w A' T' V' Fc → ∀ j < cw, w (cB + j) = false := by
    intro sb w A' T' V' Fc inv j hj
    rw [inv.off _ (by have := L.zC; omega) (by have := L.wC; omega) (by have := L.uC; omega)
      (by have := L.cR; omega)]
    exact hC j hj
  -- the words between the parts
  have hZ0 : ∀ i < 2, g (zA + i) = (bit2 false false).testBit i := fun i hi ↦ by
    rw [hZ i hi]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
  have inv0 : Inv3 zA 2 wB D uB D cb (D - 1 + tr) cb g g (bit2 false false) Wv U (fun R ↦ R) :=
    Inv3.init hZ0 hWv hU hR
  obtain ⟨g1, hg1⟩ : ∃ g1 : Word, g1 = seg zA 2 (bit2 a false).testBit g := ⟨_, rfl⟩
  have inv1 : Inv3 zA 2 wB D uB D cb (D - 1 + tr) cb g g1 (bit2 a false) Wv U (fun R ↦ R) := by
    rw [hg1]
    exact inv0.wrA L3 (RecT.id cb 0) (by omega) (bit2 a false)
  have rz1 : g1 zA = a := (inv1.a 0 (by omega)).trans (bit2_0 a false)
  obtain ⟨g2, hg2⟩ : ∃ g2 : Word, g2 = seg wB D W1.testBit g1 := ⟨_, rfl⟩
  have inv2 : Inv3 zA 2 wB D uB D cb (D - 1 + tr) cb g g2 (bit2 a false) W1 U (fun R ↦ R) := by
    rw [hg2]
    exact inv1.wrT L3 (RecT.id cb 0) (by omega) W1
  obtain ⟨g3, hg3⟩ : ∃ g3 : Word,
      g3 = seg wB D W2.testBit (seg cb (D - 1) (relOut tape pos) g2) := ⟨_, rfl⟩
  have inv3 : Inv3 zA 2 wB D uB D cb (D - 1 + tr) (cb + (D - 1)) g g3 (bit2 a false) W2 U
      (fun R ↦ seg cb (D - 1) (relOut tape pos) R) := by
    rw [hg3]
    exact inv2.wrT L3 (RecT.ofSeg (relOut tape pos) (Nat.le_refl _) (Nat.le_refl _)) (by omega)
      W2
  have rz3 : g3 zA = a := (inv3.a 0 (by omega)).trans (bit2_0 a false)
  obtain ⟨g4, hg4⟩ : ∃ g4 : Word, g4 = seg wB D W3.testBit g3 := ⟨_, rfl⟩
  have inv4 : Inv3 zA 2 wB D uB D cb (D - 1 + tr) (cb + (D - 1)) g g4 (bit2 a false) W3 U
      (fun R ↦ seg cb (D - 1) (relOut tape pos) R) := by
    rw [hg4]
    exact inv3.wrT L3 (RecT.id _ 0) (by omega) W3
  obtain ⟨g5, hg5⟩ : ∃ g5 : Word, g5 = seg wB D W4.testBit g4 := ⟨_, rfl⟩
  have inv5 : Inv3 zA 2 wB D uB D cb (D - 1 + tr) (cb + (D - 1)) g g5 (bit2 a false) W4 U
      (fun R ↦ seg cb (D - 1) (relOut tape pos) R) := by
    rw [hg5]
    exact inv4.wrT L3 (RecT.id _ 0) (by omega) W4
  have rz5 : g5 zA = a := (inv5.a 0 (by omega)).trans (bit2_0 a false)
  have rm5 : g5 (zA + 1) = false := (inv5.a 1 (by omega)).trans (bit2_1 a false)
  obtain ⟨g6, hg6⟩ : ∃ g6 : Word, g6 = seg zA 2 (bit2 a m).testBit
      (seg (cb + (D - 1)) tr (relOut tape (pos + 2 * (D - 1))) g5) := ⟨_, rfl⟩
  have inv6 : Inv3 zA 2 wB D uB D cb (D - 1 + tr) (cb + (D - 1) + tr) g g6 (bit2 a m) W4 U
      (fun R ↦ seg (cb + (D - 1)) tr (relOut tape (pos + 2 * (D - 1)))
        (seg cb (D - 1) (relOut tape pos) R)) := by
    rw [hg6]
    exact inv5.wrA L3 (RecT.ofSeg (relOut tape (pos + 2 * (D - 1))) (Nat.le_refl _)
      (Nat.le_refl _)) (by omega) (bit2 a m)
  have rm6 : g6 (zA + 1) = m := (inv6.a 1 (by omega)).trans (bit2_1 a m)
  have inv7 := (inv6.wrV L3 (RecT.id _ 0) (by omega) (if m = true then W4 else U)).wrT L3
    (RecT.id _ 0) (by omega) (if m = true then U else W4)
  have hfin := inv7.normal
  -- the conversions of the parts' words
  have conv_a : update (update g zA (xor (g zA) (g (wB + 1)))) zA
      (xor (update g zA (xor (g zA) (g (wB + 1))) zA)
        (update g zA (xor (g zA) (g (wB + 1))) (uB + 1))) = g1 := by
    have huz : uB + 1 ≠ zA := by have := L.uZ; omega
    rw [update_eq, update_neq _ _ _ _ huz, update_idem, show g zA = false from hZ 0 (by omega),
      hWv 1 (by omega), hU 1 (by omega), Bool.false_xor, hg1, ha]
    exact flag1_seg g _ (hZ 1 (by omega))
  have conv_b : wr (fun k ↦ wB + k) (fun k ↦ xor (g1 (wB + k)) (g1 zA)) D g1 = g2 := by
    rw [wr_seg, hg2]
    exact seg_congr fun k hk ↦ by rw [inv1.t k hk, rz1, hW1, testBit_xorAll a hk]
  have conv_d : wr (fun k ↦ wB + k) (fun k ↦ xor (g3 (wB + k)) (g3 zA)) D g3 = g4 := by
    rw [wr_seg, hg4]
    exact seg_congr fun k hk ↦ by rw [inv3.t k hk, rz3, hW3, testBit_xorAll a hk]
  have conv_e : shrW wB (D - 1) g4 = g5 := by
    rw [shrW_val g4 W3 (fun i hi ↦ inv4.t i (by omega)), Nat.sub_add_cancel (by omega), hg5,
      hW4]
  -- the comparison's placement
  obtain ⟨V, hVd⟩ : ∃ V : Nat → Nat, V = gcdV tr (uB + D - tr) (wB + D - tr) cB zA :=
    ⟨_, rfl⟩
  have va : ∀ i < tr, wA V i = uB + D - tr + i := fun i hi ↦ by rw [hVd, gcdV_a hi]
  have vb : ∀ i < tr, Run.wB V i = wB + D - tr + i := fun i hi ↦ by rw [hVd, gcdV_b hi]
  have vc : ∀ i < tr, wC V i = cB + i := fun i hi ↦ by rw [hVd, gcdV_c hi]
  have vz : V (3 * tr) = zA := by rw [hVd, gcdV_z]
  have vm : V (3 * tr + 1) = zA + 1 := by rw [hVd, gcdV_m]
  have hrV : Rails V tr tr dim :=
    { sep :=
        { injA := fun i j hi hj e ↦ by rw [va i hi, va j hj] at e; omega
          injB := fun i j hi hj e ↦ by rw [vb i hi, vb j hj] at e; omega
          injC := fun i j hi hj e ↦ by rw [vc i hi, vc j hj] at e; omega
          ab := fun i j hi hj ↦ by have := L.uW; rw [va i hi, vb j hj]; omega
          ac := fun i j hi hj ↦ by have := L.uC; rw [va i hi, vc j hj]; omega
          bc := fun i j hi hj ↦ by have := L.wC; rw [vb i hi, vc j hj]; omega }
      aLt := fun i hi ↦ by rw [va i hi]; omega
      bLt := fun i hi ↦ by rw [vb i hi]; omega
      cLt := fun j hj ↦ by have := L.cLt; rw [vc j hj]; omega }
  have hrcV : RecsOff V tr tr (cb + (D - 1)) tr dim :=
    { lt := by have := L.rLt; omega
      a := fun j hj k hk ↦ by have := L.uR; rw [va j hj]; omega
      b := fun j hj k hk ↦ by have := L.wR; rw [vb j hj]; omega
      c := fun j hj k hk ↦ by have := L.cR; rw [vc j hj]; omega }
  have hw5 : g5 = lab3 (wA V) (Run.wB V) (wC V) tr tr g5 (U >>> (D - tr)).testBit
      (W4 >>> (D - tr)).testBit (fun _ ↦ false) :=
    lab3_of_reads
      (fun i hi ↦ by
        rw [va i hi, Nat.testBit_shiftRight, show uB + D - tr + i = uB + (D - tr + i) by omega]
        exact inv5.v _ (by omega))
      (fun i hi ↦ by
        rw [vb i hi, Nat.testBit_shiftRight, show wB + D - tr + i = wB + (D - tr + i) by omega]
        exact inv5.t _ (by omega))
      (fun j hj ↦ by
        rw [vc j hj]
        exact hoffC _ _ _ _ _ _ inv5 j (by omega))
  have conv_f : lab3 (wA V) (Run.wB V) (wC V) tr tr
      (wr (fun k ↦ cb + (D - 1) + k) (relOut tape (pos + 2 * (D - 1))) tr
        (update g5 (V (3 * tr + 1))
          (xor (g5 (V (3 * tr + 1)))
            (g5 (V (3 * tr)) && carryAtB (U >>> (D - tr)) (cmplN tr (W4 >>> (D - tr))) tr))))
      (U >>> (D - tr)).testBit (W4 >>> (D - tr)).testBit (fun _ ↦ false) = g6 := by
    have hG : seg (cb + (D - 1)) tr (relOut tape (pos + 2 * (D - 1))) (update g5 (zA + 1) m) =
        g6 := by
      rw [hg6]
      exact flag2_seg g5 a m rz5 (by have := L.zR; omega)
    rw [vm, vz, rz5, rm5, Bool.false_xor, ← hm, wr_seg, hG]
    exact (lab3_of_reads
      (fun i hi ↦ by
        rw [va i hi, Nat.testBit_shiftRight, show uB + D - tr + i = uB + (D - tr + i) by omega]
        exact inv6.v _ (by omega))
      (fun i hi ↦ by
        rw [vb i hi, Nat.testBit_shiftRight, show wB + D - tr + i = wB + (D - tr + i) by omega]
        exact inv6.t _ (by omega))
      (fun j hj ↦ by
        rw [vc j hj]
        exact hoffC _ _ _ _ _ _ inv6 j (by omega))).symm
  have conv_g : cswapW (g6 (zA + 1)) uB wB D g6 =
      seg zA 2 (bit2 a m).testBit
        (seg wB D (if m = true then U else W4).testBit
          (seg uB D (if m = true then W4 else U).testBit
            (seg cb (D - 1 + tr) (relOut tape pos) g))) := by
    rw [rm6, cswapW_val m g6 U W4 inv6.v inv6.t, hfin, seg_relOut_append]
  -- the run
  rw [exec_seq]
  refine Rel.after_word tape (cx_run ae dim tape (dp + 4) _ (fun u ↦ u) _ _ (wB + 1) zA ?_ ?_
    (by omega) (by omega) (by have := L.wZ; omega) ⟨c, g, none, pos⟩ rfl) ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  rw [exec_seq]
  refine Rel.after_word tape ((cx_run ae dim tape (dp + 4) _ (fun u ↦ u) _ _ (uB + 1) zA ?_ ?_
    (by omega) (by omega) (by have := L.uZ; omega) _ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord (WState.setWord ⟨c, g, none, pos⟩
      (update g zA (xor (g zA) (g (wB + 1))))) G)) conv_a)) ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  rw [exec_seq]
  refine Rel.after_word tape ((cxLoop_run ae dim tape (dp + 4) _ (fun u ↦ u) _ _ _ _ D ?_ zA ?_
    (fun k ↦ wB + k) ?_ (fun i j _ _ e ↦ Nat.add_left_cancel e)
    (fun k hk ↦ by show wB + k < dim; omega) (by omega)
    (fun k hk ↦ by have := L.wZ; show wB + k ≠ zA; omega) ⟨c, g1, none, pos⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨c, g1, none, pos⟩ G)) conv_b)) ?_
  · simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  rw [exec_seq]
  refine Rel.bind tape (Rel.word tape (triAdd_run ae dim tape (dp + 1) _ (fun u ↦ u) _ _ D uB wB
    cB cb ?_ ?_ hD uLt wLt (by have := L.cLt; omega) (by have := L.rLt; omega) L.uW
    (by have := L.uC; omega) (by have := L.wC; omega) (by have := L.uR; omega)
    (by have := L.wR; omega) (by have := L.cR; omega) U W1 ⟨c, g2, none, pos⟩ rfl inv2.v inv2.t
    (fun j hj ↦ hoffC _ _ _ _ _ _ inv2 j (by omega))
    (fun k hk ↦ inv2.clr _ (Nat.le_add_right _ _) (by omega))) (hW2 ▸ hg3.symm)) ?_
  · simp [nexpr_eval]
  · intro z
    simp [nexpr_eval, tri, idxVar]
  rw [exec_seq]
  refine Rel.after_word tape ((cxLoop_run ae dim tape (dp + 4) _ (fun u ↦ u) _ _ _ _ D ?_ zA ?_
    (fun k ↦ wB + k) ?_ (fun i j _ _ e ↦ Nat.add_left_cancel e)
    (fun k hk ↦ by show wB + k < dim; omega) (by omega)
    (fun k hk ↦ by have := L.wZ; show wB + k ≠ zA; omega) ⟨_, g3, none, _⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨_, g3, none, _⟩ G)) conv_d)) ?_
  · simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  rw [exec_seq]
  refine Rel.after_word tape ((shrLoop_run ae dim tape (dp + 4) _ (fun u ↦ u) _ _ _ _ _ _ wB
    (D - 1) ?_ ?_ ?_ ?_ ?_ (by omega) ⟨_, g4, none, _⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨_, g4, none, _⟩ G)) conv_e)) ?_
  · simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  rw [exec_seq]
  refine Rel.then_word tape (Rel.word tape (cmpAnd_run ae dim tape hrV htr (cb + (D - 1)) hrcV
    (U >>> (D - tr)) (W4 >>> (D - tr)) (cmplN tr (W4 >>> (D - tr)))
    (fun i hi ↦ testBit_cmplN hi) g5 dp _ (fun u ↦ u) _ _ ?_ ?_ (by rw [vz]; omega)
    (by rw [vm]; omega) (by rw [vz, vm]; omega)
    (fun i hi ↦ by have := L.uZ; rw [vz, va i hi]; omega)
    (fun i hi ↦ by have := L.wZ; rw [vz, vb i hi]; omega)
    (fun j hj ↦ by have := L.zC; rw [vz, vc j hj]; omega)
    (fun i hi ↦ by have := L.uZ; rw [vm, va i hi]; omega)
    (fun i hi ↦ by have := L.wZ; rw [vm, vb i hi]; omega)
    (fun j hj ↦ by have := L.zC; rw [vm, vc j hj]; omega)
    (fun k hk ↦ by have := L.zR; rw [vm]; omega) ⟨_, g5, none, _⟩ rfl hw5
    (fun k hk ↦ inv5.clr _ (Nat.le_add_right _ _) (by omega))) conv_f)
    ((cswap_run ae dim tape (dp + 3) _ (fun u ↦ u) _ _ D (zA + 1) uB wB ?_ ?_ uLt wLt (by omega)
      L.uW (by have := L.uZ; omega) (by have := L.wZ; omega) ⟨_, g6, none, _⟩ rfl).trans
      (congrArg (fun G ↦ WRun.st (WState.setWord ⟨_, g6, none, _⟩ G)) conv_g))
  · simp [nexpr_eval]
    omega
  · rw [hVd]
    funext z
    simp [nexpr_eval, gcdV, tri, idxVar]
  · simp [nexpr_eval]
  · exact fun u ↦ idxVar_eval ae u _

#verify_clean triAdd_run
#verify_clean gcdStep_run

end FormalRV.Audit.IonQ.Compilation.Run
