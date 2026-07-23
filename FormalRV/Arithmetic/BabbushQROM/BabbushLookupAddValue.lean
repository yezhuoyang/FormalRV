/-
  FormalRV.Arithmetic.BabbushQROM.BabbushLookupAddValue
  ─────────────────────────────────────────────────────
  G2.1 — the REVERSIBLE Babbush lookup-add gate's GUARDED VALUE ROUND-TRIP.

  This is the per-window value fact needed to weld the paper's Babbush QROM
  (`2^w`-Toffoli/window) into the GE2021 correctness oracle, replacing the
  costly non-Babbush unary lookup (`4w·2^w`/window).  The oracle's FOLD is
  already lookup-agnostic (`WindowedCircuitCorrect.stepInv_stepT`); only the
  per-window step's value round-trip must be re-established for the Babbush
  gate — that is THIS file's deliverable.

  ## The gate

  `babbushLookupAdd nAddr nWord addr word anc root T addWidth q_start`
      = read T[addr] into `word`     (`babbushQROMRead`, CX word-copies + CCX tree)
      ; cuccaro `addWidth`-bit add    (`word` is the addend, augend at `q_start+2i+1`)
      ; REVERSE the read              (`Gate.reverse`, cleans `word` AND the tree anc)

  Placing the word register AT the cuccaro addend (`word j = q_start + 2j + 2`)
  makes the read·add·unread compose exactly as `lookupAddAtOf` does — this is
  the Babbush realization of the SAME `read; A.circuit; unread` skeleton the EH
  window step (`expWindowStepOfAtMul`) consumes through `A.sumCorrect` /
  `A.addendRestored`.

  Contrast with `Shor/MeasUncomputeValue.lean` (the MEASURED `EGate` variant):
  there the output word is HARD-CODED at stride-1 `outBase + j`, forcing `W = 1`
  (a stride-1/stride-2 mismatch with the adder).  Here `word` is a free position
  MAP, so we place it directly at the stride-2 addend — no `W = 1` restriction.
  Also: the measured read is self-inverse (2nd read clears the addend by
  `xor_self`), whereas the reversible read leaves the tree ancillas SET on the
  selected path, so the uncompute genuinely needs `Gate.reverse`.

  ## Deliverables
    * `babbushLookupAdd_value_roundtrip` — the guarded crux: acc gains T[addr]
      (mod 2^addWidth), `word` restored to 0, tree ancillas restored to 0.
    * `WindowLookupAddSpec` + `babbushWindowLookupAddSpec` — the reusable
      interface instance (value_step + clean + Toffoli count) so downstream
      oracle proofs can be parametric in the lookup gadget.

  Kernel-clean: no `sorry`/`admit`/`native_decide`/new axiom.
-/
import FormalRV.Arithmetic.BabbushQROM.BabbushQROMLookupAdd
import FormalRV.Arithmetic.BabbushQROM.BabbushQROMCorrect
import FormalRV.Arithmetic.Cuccaro.CuccaroAdderCorrectness
import FormalRV.Arithmetic.Adder.Cuccaro
import FormalRV.Shor.CFS.CoherentControl
import FormalRV.Verifier.ProofGate

namespace FormalRV.BQAlgo.BabbushQROM

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.Shor.WindowedCircuit (toffoliCount)
open FormalRV.Shor.GidneyInPlace.GateReversible (Gate.reverse applyNat_reverse_cancel)
open FormalRV.CFS (Avoids applyNat_avoids applyNat_update_avoids wellTyped_avoids)

/-! ## §0. `decodeReg` helpers (self-contained; mirror
`WindowedCircuitCorrect.decodeReg_eq_mod_of_testBit`/`_eq_zero`, re-proved here
to keep the import surface light). -/

/-- **Register decode of a bit-pattern.**  A register at `idx` holding the
binary digits of `M` decodes to `M % 2^n`. -/
theorem decodeReg_eq_mod_of_testBit (idx : Nat → Nat) (n M : Nat) (f : Nat → Bool)
    (h : ∀ i, i < n → f (idx i) = M.testBit i) :
    decodeReg idx n f = M % 2 ^ n := by
  induction n with
  | zero => simp [decodeReg, Nat.mod_one]
  | succ k ih =>
    have hk := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    unfold decodeReg at hk ⊢
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [hk, h k (Nat.lt_succ_self k)]
    have hsplit : M % 2 ^ (k + 1) = M % 2 ^ k + 2 ^ k * (M / 2 ^ k % 2) := by
      rw [pow_succ, Nat.mod_mul]
    have hbit : M.testBit k = decide (M / 2 ^ k % 2 = 1) :=
      Nat.testBit_eq_decide_div_mod_eq
    have hr : M / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases hb : M.testBit k
    · rw [if_pos hb]; rw [hb] at hbit
      have h1 : M / 2 ^ k % 2 = 1 := of_decide_eq_true hbit.symm
      rw [h1, Nat.mul_one] at hsplit; omega
    · rw [if_neg hb]
      have hbf : M.testBit k = false := by
        cases hM : M.testBit k
        · rfl
        · exact absurd hM hb
      rw [hbf] at hbit
      have h1 : ¬ (M / 2 ^ k % 2 = 1) := of_decide_eq_false hbit.symm
      have h0 : M / 2 ^ k % 2 = 0 := by omega
      rw [h0, Nat.mul_zero, Nat.add_zero] at hsplit; omega

/-- A register reading all-`false` decodes to `0`. -/
theorem decodeReg_eq_zero (idx : Nat → Nat) (n : Nat) (f : Nat → Bool)
    (h : ∀ i, i < n → f (idx i) = false) :
    decodeReg idx n f = 0 := by
  rw [decodeReg_eq_mod_of_testBit idx n 0 f
        (fun i hi => by rw [h i hi, Nat.zero_testBit]), Nat.zero_mod]

/-- `decodeReg` peels its top bit. -/
theorem decodeReg_succ_eq (idx : Nat → Nat) (n : Nat) (f : Nat → Bool) :
    decodeReg idx (n + 1) f
      = decodeReg idx n f + (if f (idx n) then 2 ^ n else 0) := by
  unfold decodeReg
  rw [List.range_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]

/-- `decodeReg idx n f < 2^n`. -/
theorem decodeReg_lt_two_pow (idx : Nat → Nat) (n : Nat) (f : Nat → Bool) :
    decodeReg idx n f < 2 ^ n := by
  induction n with
  | zero => simp [decodeReg]
  | succ k ih =>
    rw [decodeReg_succ_eq, pow_succ]
    cases hb : f (idx k) <;> simp only [Bool.false_eq_true, if_true, if_false] <;> omega

/-- **Decode determines the bits** (converse of `decodeReg_eq_mod_of_testBit`):
bit `i` of `decodeReg idx n f` is the state bit at `idx i`. -/
theorem decodeReg_testBit (idx : Nat → Nat) (n : Nat) (f : Nat → Bool)
    (i : Nat) (hi : i < n) :
    (decodeReg idx n f).testBit i = f (idx i) := by
  induction n with
  | zero => omega
  | succ k ih =>
    have hlt : decodeReg idx k f < 2 ^ k := decodeReg_lt_two_pow idx k f
    rw [decodeReg_succ_eq]
    by_cases hik : i = k
    · subst hik
      by_cases hb : f (idx i)
      · rw [if_pos hb, Nat.add_comm, Nat.testBit_two_pow_add_eq,
            Nat.testBit_lt_two_pow hlt, hb]; rfl
      · rw [if_neg hb, Nat.add_zero, Nat.testBit_lt_two_pow hlt]
        cases hh : f (idx i)
        · rfl
        · exact absurd hh hb
    · have hik' : i < k := by omega
      by_cases hb : f (idx k)
      · rw [if_pos hb, Nat.add_comm, Nat.testBit_two_pow_add_gt hik', ih hik']
      · rw [if_neg hb, Nat.add_zero, ih hik']

/-! ## §1. The clean-input guard.

The reversible read·add·unread realises `acc += T[addr]` only on a clean-ancilla
domain.  The guard mirrors `WindowedCircuitCorrect.StepInv`'s (D)/(C) conjuncts
plus the value-side no-overflow condition `MeasUncomputeValue` needs (the RHS
`acc + T[addr]` has no `% 2^bits`), specialized to the reversible Babbush gate
with the word register AT the cuccaro addend (`word j = q_start + 2j + 2`). -/

/-- **The clean-input family** for the reversible Babbush lookup-add with the
word register laid out at the cuccaro addend `q_start + 2j + 2`:

* the tree select ancillas are clean (`anc s = 0`);
* the word / addend register is clean (`word j = 0`);
* the cuccaro carry-in is clean (`q_start = 0`);
* the root control is held `true`;
* the address value `decodeReg addr nAddr` is in range (`< 2^nAddr`) and its
  looked-up word `T[addr]` fits the accumulator width (`< 2^bits`);
* the mod-free sum does not overflow the accumulator. -/
def CleanBabbushLookupInput (nAddr nWord : Nat) (addr word anc : Nat → Nat)
    (root : Nat) (T : Nat → Nat) (bits q_start : Nat) (decAddr : (Nat → Bool) → Nat)
    (f : Nat → Bool) : Prop :=
  (∀ s, s < ancCount nAddr → f (anc s) = false)
  ∧ (∀ j, j < nWord → f (word j) = false)
  ∧ f q_start = false
  ∧ f root = true
  ∧ decAddr f < 2 ^ nAddr
  ∧ T (decAddr f) < 2 ^ bits
  ∧ decodeReg (fun i => q_start + 2 * i + 1) bits f + T (decAddr f) < 2 ^ bits

/-- **Non-vacuity of the guard** (WITH a nonzero looked-up value): a concrete
layout — address register `addr i := 10 + i`, ancillas `anc s := 100 + s`, word
at `q_start + 2j + 2`, carry at `0`, root at `200`, all clean but root set,
table `T := fun _ => 1` — satisfies `CleanBabbushLookupInput` for `nAddr = 1`,
`bits = 1`.  So `value_step` is NOT vacuous and its `+ T[addr]` increment is
genuinely nonzero (`T[addr] = 1`). -/
example :
    CleanBabbushLookupInput 1 1 (fun i => 10 + i) (fun j => 0 + 2 * j + 2) (fun s => 100 + s)
      200 (fun _ => 1) 1 0 (decodeReg (fun i => 10 + i) 1) (fun p => decide (p = 200)) := by
  have haddr0 : decodeReg (fun i => 10 + i) 1 (fun p => decide (p = 200)) = 0 :=
    decodeReg_eq_zero (fun i => 10 + i) 1 _ (fun i hi => by
      obtain rfl : i = 0 := by omega
      decide)
  have haug0 : decodeReg (fun i => 0 + 2 * i + 1) 1 (fun p => decide (p = 200)) = 0 :=
    decodeReg_eq_zero (fun i => 0 + 2 * i + 1) 1 _ (fun i hi => by
      obtain rfl : i = 0 := by omega
      decide)
  refine ⟨fun s hs => by
    have hs2 : s < 2 := by simpa [ancCount] using hs
    have : (100 + s = 200) = False := by simp; omega
    simp [this], fun j hj => by
    obtain rfl : j = 0 := by omega
    decide, by decide, by decide, ?_, ?_, ?_⟩
  · rw [haddr0]; norm_num
  · norm_num
  · rw [haug0]; norm_num

/-! ## §2. The read deposits `T[addr]` into the (cuccaro-addend) word register.

Lift the per-wire `babbushQROMRead_word_action` (which XORs `(T a).testBit J`
into `word J`) to the full-register decode `T[addr]`, when the word register is
clean and laid out at the cuccaro addend positions `q_start + 2j + 2`. -/

/-- **Read → addend decode.**  On a clean word register, `babbushQROMRead`
leaves the word register decoding to exactly `T[addr]` (`< 2^bits`), when the
`word` map is the cuccaro addend `fun j => q_start + 2j + 2`. -/
theorem babbushQROMRead_addend_decode (nAddr bits : Nat) (addr anc : Nat → Nat)
    (root : Nat) (T : Nat → Nat) (a q_start : Nat) (hn : 0 < nAddr) (ha : a < 2 ^ nAddr)
    (hTlt : T a < 2 ^ bits)
    (f : Nat → Bool)
    (hword_clean : ∀ j, j < bits → f (q_start + 2 * j + 2) = false)
    (haddr : ∀ t, t < nAddr → f (addr t) = a.testBit t)
    (hclean : ∀ s, s < ancCount nAddr → f (anc s) = false)
    (hroot_true : f root = true)
    (hancword : ∀ s j, s < ancCount nAddr → j < bits → anc s ≠ q_start + 2 * j + 2)
    (haddrword : ∀ t j, t < nAddr → j < bits → addr t ≠ q_start + 2 * j + 2)
    (hrootword : ∀ j, j < bits → root ≠ q_start + 2 * j + 2)
    (hrootanc : ∀ s, s < ancCount nAddr → root ≠ anc s)
    (hrootaddr : ∀ t, t < nAddr → root ≠ addr t)
    (haddranc : ∀ t s, t < nAddr → s < ancCount nAddr → addr t ≠ anc s)
    (hancinj : ∀ s s', s < ancCount nAddr → s' < ancCount nAddr → anc s = anc s' → s = s') :
    decodeReg (fun i => q_start + 2 * i + 2) bits
        (Gate.applyNat (babbushQROMRead nAddr bits addr (fun j => q_start + 2 * j + 2) anc root T) f)
      = T a := by
  set word : Nat → Nat := fun j => q_start + 2 * j + 2 with hwdef
  have winj : ∀ x y, x < bits → y < bits → word x = word y → x = y := by
    intro x y _ _ h; simp only [hwdef] at h; omega
  rw [decodeReg_eq_mod_of_testBit (fun i => q_start + 2 * i + 2) bits (T a) _ ?_,
      Nat.mod_eq_of_lt hTlt]
  intro J hJ
  have hact := babbushQROMRead_word_action nAddr bits addr word anc root T a hn ha winj f
    haddr hclean hroot_true
    (fun j hj => (hrootword j hj))
    (fun s j hs hj => hancword s j hs hj)
    (fun t j ht hj => haddrword t j ht hj)
    hrootanc hrootaddr haddranc hancinj J hJ
  simp only [hwdef] at hact ⊢
  rw [hact, hword_clean J hJ, Bool.false_xor]

/-! ## §3. `Avoids` for the read tree.

A wire `q` disjoint from every word wire and every ancilla wire in a subtree's
block is not touched by that subtree — the `Avoids` (rather than per-input frame)
form, so the reverse-read's action on `q` composes with the intervening cuccaro
via `applyNat_update_avoids`.  (Address/root/select wires are only CONTROLS, so a
`q` off word ∪ anc is avoided even though it may equal a control — `Avoids`
demands `q ≠` every touched index INCLUDING controls, so we require `q` to also
differ from the address wires and `sel`.) -/

/-- `leafCopyFrom` (a chain of `CX sel (word j)`) avoids `q` when `q ≠ sel` and
`q` is not a targeted word wire. -/
theorem leafCopyFrom_avoids (sel : Nat) (word : Nat → Nat) (w q : Nat)
    (hsel : q ≠ sel) : ∀ (k : Nat), (∀ j, j < k → q ≠ word j) → Avoids q (leafCopyFrom sel word w k)
  | 0, _ => trivial
  | k + 1, hq => by
    show Avoids q (if w.testBit k then
              seq (leafCopyFrom sel word w k) (Gate.CX sel (word k))
            else leafCopyFrom sel word w k)
    by_cases hb : w.testBit k
    · rw [if_pos hb]
      exact ⟨leafCopyFrom_avoids sel word w q hsel k (fun j hj => hq j (Nat.lt_succ_of_lt hj)),
             hsel, hq k (Nat.lt_succ_self k)⟩
    · rw [if_neg hb]
      exact leafCopyFrom_avoids sel word w q hsel k (fun j hj => hq j (Nat.lt_succ_of_lt hj))

/-- **`qromTree` avoids `q`** (bounded ranges).  A wire `q` off every word wire,
off the subtree's ancilla block `[base, base + ancCount d)`, off the select wire
`sel`, and off the address wires `addr t` for `t ≤ i` (the only bits examined),
is untouched by the subtree. -/
theorem qromTree_avoids (addr word anc : Nat → Nat) (nWord : Nat) (T : Nat → Nat) (q : Nat)
    (hword : ∀ j, j < nWord → q ≠ word j) :
    ∀ (d i base sel v : Nat), q ≠ sel →
      (∀ s, base ≤ s → s < base + ancCount d → q ≠ anc s) →
      (∀ t, t ≤ i → q ≠ addr t) →
      Avoids q (qromTree addr word anc nWord T d i base sel v) := by
  intro d
  induction d with
  | zero =>
    intro i base sel v hsel _ _
    exact leafCopyFrom_avoids sel word (T v) q hsel nWord (fun j hj => hword j hj)
  | succ e ih =>
    intro i base sel v hsel hself haddr
    have hsz : ancCount (e + 1) = 2 + 2 * ancCount e := rfl
    have hc1 : q ≠ anc base := hself base (le_refl _) (by rw [hsz]; omega)
    have hc0 : q ≠ anc (base + 1) := hself (base + 1) (by omega) (by rw [hsz]; omega)
    refine ⟨⟨hsel, ?_, hc1⟩, ⟨hsel, hc0⟩, ⟨hc1, hc0⟩, ?_, ?_⟩
    · exact haddr i (le_refl _)
    · exact ih (i - 1) (base + 2) (anc base) (v + 2 ^ i) hc1
        (fun s hs1 hs2 => hself s (by omega) (by rw [hsz]; omega))
        (fun t ht => haddr t (by omega))
    · exact ih (i - 1) (base + 2 + ancCount e) (anc (base + 1)) v hc0
        (fun s hs1 hs2 => hself s (by omega) (by rw [hsz]; omega))
        (fun t ht => haddr t (by omega))

/-- **`babbushQROMRead` avoids `q`.**  A wire `q` off every word wire, off every
tree ancilla `anc s` (`s < ancCount nAddr`), off the root, and off every address
wire `addr t` (`t < nAddr`) is untouched by the read. -/
theorem babbushQROMRead_avoids (nAddr nWord : Nat) (addr word anc : Nat → Nat)
    (root : Nat) (T : Nat → Nat) (q : Nat) (hn : 0 < nAddr)
    (hword : ∀ j, j < nWord → q ≠ word j)
    (hanc : ∀ s, s < ancCount nAddr → q ≠ anc s)
    (haddr : ∀ t, t < nAddr → q ≠ addr t) (hroot : q ≠ root) :
    Avoids q (babbushQROMRead nAddr nWord addr word anc root T) :=
  qromTree_avoids addr word anc nWord T q hword nAddr (nAddr - 1) 0 root 0 hroot
    (fun s _ hs2 => hanc s (by simpa using hs2))
    (fun t ht => haddr t (by omega))

/-! ## §4. The "agree off a set ⇒ output agrees off the set" bridge.

The reverse-read is applied to `cuccaro(rd f)`, which differs from `rd f` ONLY
on the augend wires.  Since the reverse-read AVOIDS every augend wire, its action
on the word / ancilla wires is unaffected by that difference.  We formalise this
with `overwriteOn`: `f₂` obtained from `f₁` by overwriting a set `S` of wires,
then push `G` (which avoids `S`) past the overwrite via `applyNat_update_avoids`,
using that `overwriteOn` is transparent at wires off `S`. -/

/-- Overwrite the values of `f₁` at every wire satisfying `S` with `f₂`'s values. -/
def overwriteOn (S : Nat → Prop) [DecidablePred S] (f₂ f₁ : Nat → Bool) : Nat → Bool :=
  fun q => if S q then f₂ q else f₁ q

/-- **Push a gate past an `overwriteOn`, when the gate avoids every overwritten
wire.**  Evaluated at a wire `p` off `S`, the overwrite is transparent, so
`applyNat G (overwriteOn S f₂ f₁) p = applyNat G f₁ p`.  Proven by structural
induction on `G` using `applyNat_update_avoids` at each generator. -/
theorem applyNat_avoids_overwriteOn (S : Nat → Prop) [DecidablePred S] :
    ∀ (G : Gate) (f₂ f₁ : Nat → Bool), (∀ q, S q → Avoids q G) →
      ∀ p, ¬ S p → Gate.applyNat G (overwriteOn S f₂ f₁) p = Gate.applyNat G f₁ p := by
  intro G
  induction G with
  | I => intro f₂ f₁ _ p hp; simp only [Gate.applyNat_I, overwriteOn, if_neg hp]
  | X t =>
    intro f₂ f₁ hav p hp
    simp only [Gate.applyNat_X, update_apply, overwriteOn]
    by_cases hpt : p = t
    · rw [if_pos hpt, if_pos hpt, if_neg (show ¬ S t from hpt ▸ hp)]
    · rw [if_neg hpt, if_neg hpt, if_neg hp]
  | CX c t =>
    intro f₂ f₁ hav p hp
    simp only [Gate.applyNat_CX, update_apply, overwriteOn]
    have hSc : ¬ S c := fun hSc => (hav c hSc).1 rfl
    by_cases hpt : p = t
    · rw [if_pos hpt, if_pos hpt, if_neg (show ¬ S t from hpt ▸ hp), if_neg hSc]
    · rw [if_neg hpt, if_neg hpt, if_neg hp]
  | CCX a b t =>
    intro f₂ f₁ hav p hp
    simp only [Gate.applyNat_CCX, update_apply, overwriteOn]
    have hSa : ¬ S a := fun hSa => (hav a hSa).1 rfl
    have hSb : ¬ S b := fun hSb => (hav b hSb).2.1 rfl
    by_cases hpt : p = t
    · rw [if_pos hpt, if_pos hpt, if_neg (show ¬ S t from hpt ▸ hp), if_neg hSa, if_neg hSb]
    · rw [if_neg hpt, if_neg hpt, if_neg hp]
  | seq g₁ g₂ ih₁ ih₂ =>
    intro f₂ f₁ hav p hp
    simp only [Gate.applyNat_seq]
    have hg₁ : ∀ q, S q → Avoids q g₁ := fun q hq => (hav q hq).1
    have hg₂ : ∀ q, S q → Avoids q g₂ := fun q hq => (hav q hq).2
    -- `X := applyNat g₁ (overwriteOn S f₂ f₁)` equals `applyNat g₁ f₁` off S (by ih₁), so it is
    -- itself an `overwriteOn S X (applyNat g₁ f₁)`; then ih₂ collapses the outer g₂.
    set f₁' := Gate.applyNat g₁ f₁ with hf₁'
    set X := Gate.applyNat g₁ (overwriteOn S f₂ f₁) with hXdef
    have hXeq : X = overwriteOn S X f₁' := by
      funext q; by_cases hq : S q
      · simp only [overwriteOn, if_pos hq]
      · simp only [overwriteOn, if_neg hq]
        rw [hXdef, hf₁']; exact ih₁ f₂ f₁ hg₁ q hq
    calc Gate.applyNat g₂ X p
        = Gate.applyNat g₂ (overwriteOn S X f₁') p := by rw [← hXeq]
      _ = Gate.applyNat g₂ f₁' p := ih₂ X f₁' hg₂ p hp

/-! ## §5. The guarded value round-trip (the crux).

`babbushLookupAdd nAddr bits addr word anc root T bits q_start` with the word
register at the cuccaro addend `word j = q_start + 2j + 2`:

  * (value) the accumulator (augend, `q_start + 2i + 1`) gains `T[addr] mod 2^bits`;
  * (word)  the word / addend register is restored to |0⟩;
  * (anc)   the tree select ancillas are restored to |0⟩.

The disjointness/layout hypotheses are threaded explicitly (all consequences of
the well-typedness `Layout` plus a clean initial ancilla region); the cuccaro
addend / augend / carry all live in the block `[q_start, q_start + 2·bits]`, and
the address / ancilla / root wires live outside it (`hblk_*`). -/

/-- The augend-wire predicate `q = q_start + 2i + 1` for some `i < bits`. -/
private def AugendSet (q_start bits : Nat) : Nat → Prop :=
  fun q => ∃ i, i < bits ∧ q = q_start + 2 * i + 1

private instance (q_start bits : Nat) : DecidablePred (AugendSet q_start bits) := by
  intro q; unfold AugendSet; infer_instance

/-- `Gate.reverse` preserves `Avoids` (it keeps every generator, only reorders
`seq`).  Re-proved locally to avoid a heavy Audit import. -/
theorem reverse_avoids (q : Nat) : ∀ (g : Gate), Avoids q g → Avoids q (Gate.reverse g)
  | Gate.I, h => h
  | Gate.X _, h => h
  | Gate.CX _ _, h => h
  | Gate.CCX _ _ _, h => h
  | Gate.seq g₁ g₂, h => ⟨reverse_avoids q g₂ h.2, reverse_avoids q g₁ h.1⟩

/-- `Gate.reverse` preserves well-typedness (keeps every generator, reorders
`seq`).  Re-proved locally to avoid a heavy Gidney import. -/
theorem reverse_wellTyped : ∀ (g : Gate) (d : Nat), Gate.WellTyped d g →
    Gate.WellTyped d (Gate.reverse g)
  | Gate.I, _, h => h
  | Gate.X _, _, h => h
  | Gate.CX _ _, _, h => h
  | Gate.CCX _ _ _, _, h => h
  | Gate.seq g₁ g₂, d, h => ⟨reverse_wellTyped g₂ d h.2, reverse_wellTyped g₁ d h.1⟩

/-- **★ G2.1 — the reversible Babbush lookup-add guarded VALUE ROUND-TRIP.**

Let `word j := q_start + 2j + 2` (the cuccaro addend register).  On a clean input
(`hg` = `CleanBabbushLookupInput` with `decAddr f := decodeReg addr nAddr`), the
gate `babbushLookupAdd nAddr bits addr word anc root T bits q_start`:
1. leaves the accumulator (`decodeReg (fun i => q_start+2i+1) bits`) at
   `acc + T[addr]` (no `% 2^bits`, guarded no-overflow);
2. restores the word register to |0⟩;
3. restores the tree select ancillas to |0⟩. -/
theorem babbushLookupAdd_value_roundtrip
    (nAddr bits dim : Nat) (addr anc : Nat → Nat) (root : Nat) (T : Nat → Nat)
    (q_start : Nat) (f : Nat → Bool) (hn : 0 < nAddr)
    -- the read's wire-layout validity (bounds + all pairwise disjointness):
    (L : Layout nAddr bits dim addr (fun j => q_start + 2 * j + 2) anc root)
    -- layout: address/ancilla/root all OUTSIDE the cuccaro block [q_start, q_start+2·bits]
    (hblk_addr : ∀ t, t < nAddr → ¬ (q_start ≤ addr t ∧ addr t ≤ q_start + 2 * bits))
    (hblk_anc  : ∀ s, s < ancCount nAddr → ¬ (q_start ≤ anc s ∧ anc s ≤ q_start + 2 * bits))
    (hblk_root : ¬ (q_start ≤ root ∧ root ≤ q_start + 2 * bits))
    -- and pairwise-distinct among themselves (needed by the read word-action)
    (haddranc : ∀ t s, t < nAddr → s < ancCount nAddr → addr t ≠ anc s)
    (hrootanc : ∀ s, s < ancCount nAddr → root ≠ anc s)
    (hrootaddr : ∀ t, t < nAddr → root ≠ addr t)
    (hancinj : ∀ s s', s < ancCount nAddr → s' < ancCount nAddr → anc s = anc s' → s = s')
    (hg : CleanBabbushLookupInput nAddr bits addr (fun j => q_start + 2 * j + 2) anc root T
            bits q_start (decodeReg (fun i => addr i) nAddr) f) :
    -- (1) accumulator gains T[addr] (guarded no-overflow ⇒ no mod):
    decodeReg (fun i => q_start + 2 * i + 1) bits
        (Gate.applyNat (babbushLookupAdd nAddr bits addr (fun j => q_start + 2 * j + 2) anc root T
          bits q_start) f)
      = decodeReg (fun i => q_start + 2 * i + 1) bits f
          + T (decodeReg (fun i => addr i) nAddr f)
    -- (2) the word / addend register is restored to |0⟩:
    ∧ (∀ j, j < bits →
        Gate.applyNat (babbushLookupAdd nAddr bits addr (fun j => q_start + 2 * j + 2) anc root T
          bits q_start) f (q_start + 2 * j + 2) = false)
    -- (3) the tree select ancillas are restored to |0⟩:
    ∧ (∀ s, s < ancCount nAddr →
        Gate.applyNat (babbushLookupAdd nAddr bits addr (fun j => q_start + 2 * j + 2) anc root T
          bits q_start) f (anc s) = false) := by
  classical
  obtain ⟨hanc, hword, hcarry, hroot, haddr_lt, hTlt, hover⟩ := hg
  set word : Nat → Nat := fun j => q_start + 2 * j + 2 with hwdef
  set a := decodeReg (fun i => addr i) nAddr f with hadef
  set rd := babbushQROMRead nAddr bits addr word anc root T with hrddef
  set cc := cuccaro_n_bit_adder_full bits q_start with hccdef
  -- The address register faithfully holds its own decode `a` (converse decode).
  have haddr : ∀ t, t < nAddr → f (addr t) = a.testBit t := by
    intro t ht; rw [hadef, decodeReg_testBit (fun i => addr i) nAddr f t ht]
  -- ── Wire-position facts (word/addend/augend/carry are inside the block) ──────
  have hword_pos : ∀ j, j < bits → q_start ≤ word j ∧ word j ≤ q_start + 2 * bits := by
    intro j hj; simp only [hwdef]; omega
  -- address/anc/root distinct from word (they're outside the block; word inside)
  have haddr_word : ∀ t j, t < nAddr → j < bits → addr t ≠ word j := by
    intro t j ht hj; simp only [hwdef]; have := hblk_addr t ht; omega
  have hanc_word : ∀ s j, s < ancCount nAddr → j < bits → anc s ≠ word j := by
    intro s j hs hj; simp only [hwdef]; have := hblk_anc s hs; omega
  have hroot_word : ∀ j, j < bits → root ≠ word j := by
    intro j hj; simp only [hwdef]; have := hblk_root; omega
  -- ha : a < 2^nAddr
  have ha : a < 2 ^ nAddr := haddr_lt
  -- ─────────────────────────────────────────────────────────────────────────
  -- g1 := rd f, g2 := cc g1, output := reverse(rd) g2.
  set g1 := Gate.applyNat rd f with hg1def
  set g2 := Gate.applyNat cc g1 with hg2def
  have hsplit : Gate.applyNat (babbushLookupAdd nAddr bits addr word anc root T bits q_start) f
      = Gate.applyNat (Gate.reverse rd) g2 := by
    show Gate.applyNat (Gate.seq rd (Gate.seq cc (Gate.reverse rd))) f = _
    simp only [Gate.applyNat_seq]; rfl
  -- ── g1 facts: read writes T[a] into addend; preserves carry & augend ──────
  have hg1_addend : decodeReg word bits g1 = T a := by
    rw [hg1def, hrddef]
    exact babbushQROMRead_addend_decode nAddr bits addr anc root T a q_start hn ha hTlt f
      (fun j hj => by simpa [hwdef] using hword j hj) haddr hanc hroot
      (fun s j hs hj => by have := hanc_word s j hs hj; simpa [hwdef] using this)
      (fun t j ht hj => by have := haddr_word t j ht hj; simpa [hwdef] using this)
      (fun j hj => by have := hroot_word j hj; simpa [hwdef] using this)
      hrootanc hrootaddr haddranc hancinj
  -- `rd` avoids the carry-in `q_start` (outside word ∪ anc, ≠ addr/root)
  have hrd_avoids_carry : Avoids q_start rd := by
    rw [hrddef]
    exact babbushQROMRead_avoids nAddr bits addr word anc root T q_start hn
      (fun j hj => by simp only [hwdef]; omega)
      (fun s hs => by have := hblk_anc s hs; omega)
      (fun t ht => by have := hblk_addr t ht; omega)
      (by have := hblk_root; omega)
  -- `rd` avoids each augend wire `q_start + 2i + 1`
  have hrd_avoids_aug : ∀ i, i < bits → Avoids (q_start + 2 * i + 1) rd := by
    intro i hi
    rw [hrddef]
    exact babbushQROMRead_avoids nAddr bits addr word anc root T (q_start + 2 * i + 1) hn
      (fun j hj => by simp only [hwdef]; omega)
      (fun s hs => by have := hblk_anc s hs; omega)
      (fun t ht => by have := hblk_addr t ht; omega)
      (by have := hblk_root; omega)
  -- read preserves the carry-in
  have hg1_carry : g1 q_start = false := by
    rw [hg1def, applyNat_avoids q_start rd f hrd_avoids_carry]; exact hcarry
  -- read preserves each augend bit
  have hg1_aug : ∀ i, i < bits → g1 (q_start + 2 * i + 1) = f (q_start + 2 * i + 1) := by
    intro i hi
    rw [hg1def]; exact applyNat_avoids (q_start + 2 * i + 1) rd f (hrd_avoids_aug i hi)
  have hg1_aug_dec : decodeReg (fun i => q_start + 2 * i + 1) bits g1
      = decodeReg (fun i => q_start + 2 * i + 1) bits f :=
    decodeReg_ext _ bits g1 f (fun i hi => hg1_aug i hi)
  -- ── g2 facts: cuccaro sums addend into augend (carry-in clean = hg1_carry) ──
  -- cuccaroAdder.sumCorrect gives augend ← (augend + addend) % 2^bits
  have hg2_dec : decodeReg (fun i => q_start + 2 * i + 1) bits g2
      = (decodeReg (fun i => q_start + 2 * i + 1) bits f + T a) % 2 ^ bits := by
    have hsc := cuccaroAdder.sumCorrect bits q_start g1 (by
      show g1 q_start = false; exact hg1_carry)
    -- cuccaroAdder augendIdx q i = q+2i+1, addendIdx q i = q+2i+2 = word i
    simp only [cuccaroAdder] at hsc
    rw [hg2def, hccdef]
    rw [hsc]
    -- addend decode over word = T a; augend decode over g1 = over f
    have hword_eq : decodeReg (fun i => q_start + 2 * i + 2) bits g1 = T a := by
      simpa [hwdef] using hg1_addend
    rw [hg1_aug_dec, hword_eq]
  -- ── g2 agrees with g1 OFF the augend register ────────────────────────────
  -- cuccaro frames off the block, restores the addend register and the carry-in;
  -- only the augend bits change.  So off `AugendSet`, g2 = g1.
  have hg2_off_aug : ∀ p, ¬ AugendSet q_start bits p → g2 p = g1 p := by
    intro p hp
    rw [hg2def, hccdef]
    by_cases hlo : p < q_start
    · exact cuccaro_n_bit_adder_full_frame_below bits q_start g1 p hlo
    by_cases hhi : q_start + 2 * bits + 1 ≤ p
    · exact cuccaro_n_bit_adder_full_frame_above bits q_start g1 p hhi
    -- p is inside [q_start, q_start + 2·bits]; it is carry (q_start), an addend
    -- (q_start+2i+2), or an augend (q_start+2i+1); the last is excluded by hp.
    by_cases hp0 : p = q_start
    · rw [hp0]; exact (cuccaro_n_bit_adder_full_correct bits q_start g1).1
    by_cases hodd : (p - q_start) % 2 = 1
    · -- augend bit → contradicts hp
      exfalso; apply hp
      exact ⟨(p - q_start) / 2, by omega, by omega⟩
    · -- addend bit q_start + 2i + 2 → restored
      obtain ⟨i, hi, rfl⟩ : ∃ i, i < bits ∧ p = q_start + 2 * i + 2 :=
        ⟨(p - q_start - 2) / 2, by omega, by omega⟩
      exact (cuccaro_n_bit_adder_full_correct bits q_start g1).2.2 i hi
  -- Express g2 as g1 overwritten on the augend set (agrees off it).
  have hg2_ov : g2 = overwriteOn (AugendSet q_start bits) g2 g1 := by
    funext q; by_cases hq : AugendSet q_start bits q
    · simp only [overwriteOn, if_pos hq]
    · simp only [overwriteOn, if_neg hq]; exact hg2_off_aug q hq
  -- reverse(rd) avoids every augend wire.
  have hrrd_avoids_aug : ∀ q, AugendSet q_start bits q → Avoids q (Gate.reverse rd) := by
    intro q hq; obtain ⟨i, hi, rfl⟩ := hq
    exact reverse_avoids _ rd (hrd_avoids_aug i hi)
  -- reverse-cancel restores the read's input `f` at word/anc wires; g2 → g1 by hg2_ov.
  have hrd_wt : Gate.WellTyped dim rd := by
    rw [hrddef]; exact babbushQROMRead_wellTyped nAddr bits dim addr _ anc root T hn L
  -- output at a wire p OFF the augend equals reverse(rd) (g1) p.
  have houtput_off_aug : ∀ p, ¬ AugendSet q_start bits p →
      Gate.applyNat (Gate.reverse rd) g2 p = Gate.applyNat (Gate.reverse rd) g1 p := by
    intro p hp
    conv_lhs => rw [hg2_ov]
    exact applyNat_avoids_overwriteOn (AugendSet q_start bits) (Gate.reverse rd) g2 g1
      hrrd_avoids_aug p hp
  -- reverse(rd) (g1) = reverse(rd) (rd f) = f, by reverse-cancel.
  have hrevcancel : Gate.applyNat (Gate.reverse rd) g1 = f := by
    rw [hg1def]; exact applyNat_reverse_cancel rd dim hrd_wt f
  -- output at an augend wire equals g2 there (reverse avoids augend wires).
  have houtput_at_aug : ∀ i, i < bits →
      Gate.applyNat (Gate.reverse rd) g2 (q_start + 2 * i + 1) = g2 (q_start + 2 * i + 1) :=
    fun i hi => applyNat_avoids _ (Gate.reverse rd) g2 (hrrd_avoids_aug _ ⟨i, hi, rfl⟩)
  -- ── Assemble the three conjuncts ─────────────────────────────────────────
  refine ⟨?_, ?_, ?_⟩
  · -- (1) accumulator gains T[addr] (drop the mod via no-overflow).
    rw [hsplit]
    have haugdec : decodeReg (fun i => q_start + 2 * i + 1) bits
        (Gate.applyNat (Gate.reverse rd) g2)
        = decodeReg (fun i => q_start + 2 * i + 1) bits g2 :=
      decodeReg_ext _ bits _ g2 (fun i hi => houtput_at_aug i hi)
    rw [haugdec, hg2_dec, Nat.mod_eq_of_lt hover, hadef]
  · -- (2) the word / addend register is restored to |0⟩.
    intro j hj
    rw [hsplit]
    have hword_not_aug : ¬ AugendSet q_start bits (q_start + 2 * j + 2) := by
      rintro ⟨i, hi, heq⟩; omega
    rw [houtput_off_aug _ hword_not_aug, hrevcancel]
    exact hword j hj
  · -- (3) the tree select ancillas are restored to |0⟩.
    intro s hs
    rw [hsplit]
    have hanc_not_aug : ¬ AugendSet q_start bits (anc s) := by
      rintro ⟨i, hi, heq⟩; have := hblk_anc s hs; omega
    rw [houtput_off_aug _ hanc_not_aug, hrevcancel]
    exact hanc s hs

/-! ## §6. DELIVERABLE 2 — the reusable window-lookup-add INTERFACE.

A lightweight structure bundling exactly what the oracle's window step needs from
a lookup-add gadget: the value round-trip (`value_step`), the register/ancilla
clean-restore (`clean_word` / `clean_anc`), and the Toffoli count
(`toffoli_count`).  Kept MINIMAL and general so BOTH the reversible Babbush gate
(here) and the existing `lookupAddAtOf` can instantiate it in later rounds:

* `decAcc`/`decAddr` are the accumulator / address decoders;
* `guard f` is the clean-input predicate;
* `value_step` is the exact shape the EH window step consumes through
  `A.sumCorrect` (accumulator gains `T[addr]`, no `% 2^bits` under the guarded
  no-overflow — matching `MeasUncomputeValue.BabbushLookupAddValueSpecOn`);
* `clean_word`/`clean_anc` = the Bennett-clean uncompute (the fold reuses these to
  re-establish `StepInv`'s (D)/(C) conjuncts);
* `toffoli_count` bridges to the shared `toffoliCount` API. -/
structure WindowLookupAddSpec
    (decAcc decAddr : (Nat → Bool) → Nat) (T : Nat → Nat)
    (guard : (Nat → Bool) → Prop) (wordIdx ancIdx : Nat → Nat) (nWord nAnc : Nat) where
  /-- The lookup-add circuit. -/
  gate : Gate
  /-- **Value round-trip**: the accumulator gains `T[addr]`. -/
  value_step : ∀ f, guard f → decAcc (Gate.applyNat gate f) = decAcc f + T (decAddr f)
  /-- **Word/addend register restored** to |0⟩. -/
  clean_word : ∀ f, guard f → ∀ j, j < nWord → Gate.applyNat gate f (wordIdx j) = false
  /-- **Select ancillas restored** to |0⟩. -/
  clean_anc : ∀ f, guard f → ∀ s, s < nAnc → Gate.applyNat gate f (ancIdx s) = false
  /-- The gadget's Toffoli count. -/
  toffoli : Nat
  /-- Bridge to the shared `toffoliCount` API. -/
  toffoli_count : toffoliCount gate = toffoli

/-- **★ The Babbush INSTANCE of `WindowLookupAddSpec`.**  The reversible Babbush
lookup-add gadget with the word register at the cuccaro addend `q_start + 2j + 2`,
address decoder `decodeReg addr nAddr`, accumulator decoder
`decodeReg (fun i => q_start+2i+1) bits`, and guard = `CleanBabbushLookupInput`
plus the layout side-conditions.  `value_step` / `clean_word` / `clean_anc` are
the three conjuncts of `babbushLookupAdd_value_roundtrip`; `toffoli_count` is the
already-proven `babbushLookupAdd_toffoliCount` (`= 2·(2^nAddr − 1) + 2·bits`). -/
def babbushWindowLookupAddSpec
    (nAddr bits dim : Nat) (addr anc : Nat → Nat) (root : Nat) (T : Nat → Nat)
    (q_start : Nat) (hn : 0 < nAddr)
    (L : Layout nAddr bits dim addr (fun j => q_start + 2 * j + 2) anc root)
    (hblk_addr : ∀ t, t < nAddr → ¬ (q_start ≤ addr t ∧ addr t ≤ q_start + 2 * bits))
    (hblk_anc  : ∀ s, s < ancCount nAddr → ¬ (q_start ≤ anc s ∧ anc s ≤ q_start + 2 * bits))
    (hblk_root : ¬ (q_start ≤ root ∧ root ≤ q_start + 2 * bits))
    (haddranc : ∀ t s, t < nAddr → s < ancCount nAddr → addr t ≠ anc s)
    (hrootanc : ∀ s, s < ancCount nAddr → root ≠ anc s)
    (hrootaddr : ∀ t, t < nAddr → root ≠ addr t)
    (hancinj : ∀ s s', s < ancCount nAddr → s' < ancCount nAddr → anc s = anc s' → s = s') :
    WindowLookupAddSpec
      (decodeReg (fun i => q_start + 2 * i + 1) bits)
      (decodeReg (fun i => addr i) nAddr)
      T
      (CleanBabbushLookupInput nAddr bits addr (fun j => q_start + 2 * j + 2) anc root T
        bits q_start (decodeReg (fun i => addr i) nAddr))
      (fun j => q_start + 2 * j + 2)
      anc bits (ancCount nAddr) where
  gate := babbushLookupAdd nAddr bits addr (fun j => q_start + 2 * j + 2) anc root T bits q_start
  value_step := fun f hg =>
    (babbushLookupAdd_value_roundtrip nAddr bits dim addr anc root T q_start f hn L
      hblk_addr hblk_anc hblk_root haddranc hrootanc hrootaddr hancinj hg).1
  clean_word := fun f hg =>
    (babbushLookupAdd_value_roundtrip nAddr bits dim addr anc root T q_start f hn L
      hblk_addr hblk_anc hblk_root haddranc hrootanc hrootaddr hancinj hg).2.1
  clean_anc := fun f hg =>
    (babbushLookupAdd_value_roundtrip nAddr bits dim addr anc root T q_start f hn L
      hblk_addr hblk_anc hblk_root haddranc hrootanc hrootaddr hancinj hg).2.2
  toffoli := 2 * (2 ^ nAddr - 1) + 2 * bits
  toffoli_count :=
    babbushLookupAdd_toffoliCount nAddr bits addr (fun j => q_start + 2 * j + 2) anc root T bits q_start

/-! ## §7. Kernel-cleanliness certificates. -/

#verify_clean FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_mod_of_testBit
#verify_clean FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_zero
#verify_clean FormalRV.BQAlgo.BabbushQROM.decodeReg_lt_two_pow
#verify_clean FormalRV.BQAlgo.BabbushQROM.decodeReg_succ_eq
#verify_clean FormalRV.BQAlgo.BabbushQROM.decodeReg_testBit
#verify_clean FormalRV.BQAlgo.BabbushQROM.babbushQROMRead_addend_decode
#verify_clean FormalRV.BQAlgo.BabbushQROM.leafCopyFrom_avoids
#verify_clean FormalRV.BQAlgo.BabbushQROM.qromTree_avoids
#verify_clean FormalRV.BQAlgo.BabbushQROM.babbushQROMRead_avoids
#verify_clean FormalRV.BQAlgo.BabbushQROM.applyNat_avoids_overwriteOn
#verify_clean FormalRV.BQAlgo.BabbushQROM.reverse_avoids
#verify_clean FormalRV.BQAlgo.BabbushQROM.reverse_wellTyped
#verify_clean FormalRV.BQAlgo.BabbushQROM.babbushLookupAdd_value_roundtrip
#verify_clean FormalRV.BQAlgo.BabbushQROM.babbushWindowLookupAddSpec

end FormalRV.BQAlgo.BabbushQROM
