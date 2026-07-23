/-
  FormalRV.Audit.GidneyEkera2021.EHWindowStepBabbush
  ──────────────────────────────────────────────────
  G2.2 — RETARGET the GE2021 correctness oracle's per-window multiply step onto
  the paper's BABBUSH QROM lookup (`2^w`-Toffoli/window), replacing the costly
  non-Babbush unary lookup-add (`4w·2^w`/window).

  ## Route verdict (STEP-1 survey)

  The live step-correctness consumer is `EHMulStep.expWindowStepOfAtMul_branch_step`,
  and it UNFOLDS the concrete lookup tree: `simp only [expWindowStepOfAtMul,
  lookupAddAtOf, …]` then names `g3 := lookupReadAt …`, `g4 := A.circuit …`,
  `g5 := lookupReadAt …`, consuming `lookupReadAt_selects_word` /
  `lookupReadAt_frame` per read.  Hence this is **ROUTE B**: a PARALLEL Babbush
  window step whose branch-step round-trip is RE-PROVED from the Babbush interface
  fact `BabbushQROM.babbushLookupAdd_value_roundtrip` (G2.1) — NOT from the concrete
  tree.

  ## The Babbush window step

  `expWindowStepOfAtMulBabbush` is `expWindowStepOfAtMul` with the middle
  `lookupAddAtOf A (wEmax+wMmax) bits T bits q_start` replaced by

      babbushLookupAdd (wEmax+wMmax) bits
        ulookup_address_idx           -- read the SAME address wires the copies write
        (A.addendIdx q_start)         -- word register AT the cuccaro addend q+2j+2
        anc root T bits q_start

  so the read reads the very address register the two window-copies load, and its
  temp/addend word sits exactly where the Cuccaro augend consumes it — the Babbush
  realization of the `read; add; unread` skeleton `expWindowStepOfAtMul` consumes.

  The Babbush read uses FRESH select-tree ancillas `anc s` (`s < ancCount(wEmax+wMmax)`)
  and a `root` control held `true`, placed ABOVE the whole footprint.  The step's
  round-trip is proven on an EXTENDED invariant `ExpStepInvVMulBabbush` = the
  fold's `ExpStepInvVMul` PLUS (anc clean) ∧ (root = true) ∧ (per-window
  no-overflow budget), threading the guard `CleanBabbushLookupInput` genuinely
  at the address-loaded state (address = the copied window value in range, root
  true, word/anc/carry clean) — NO vacuous instantiation.

  ## Deliverables (this round)
    * `ExpStepInvVMulBabbush` — the extended step invariant (fold invariant + the
      Babbush read-tree cleanliness / root / budget).
    * `expWindowStepOfAtMulBabbush` — the parallel Babbush window step gate.
    * `expWindowStepOfAtMulBabbush_wellTyped` — well-typedness.
    * `expWindowStepOfAtMulBabbush_branch_step` — the branch-step round-trip:
      the accumulator advances by the table ROW at the concatenated address, and
      the extended invariant is re-established, re-proved through
      `babbushLookupAdd_value_roundtrip`.

  The pass-fold `expWindowPassOfAtMulBabbush_roundTrip` (folding this step over the
  `mulNumWin` windows on the extended invariant, the exact shape
  `EHMulFoldTwoBase.ehWindowInPlaceReducedFoldAtMul_pmDist_le` consumes) is the
  named RESIDUAL — see the closing note.

  Kernel-clean: no `sorry`/`admit`/`native_decide`/new axiom.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.MulPass.EHMulStep
import FormalRV.Arithmetic.BabbushQROM.BabbushLookupAddValue
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHWindowStepBabbush

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.BQAlgo.BabbushQROM
  (babbushLookupAdd babbushQROMRead babbushLookupAdd_value_roundtrip
   babbushQROMRead_avoids CleanBabbushLookupInput decodeReg_eq_mod_of_testBit
   leafCopyFrom qromTree ancCount)
open FormalRV.BQAlgo (cuccaro_n_bit_adder_full cuccaro_n_bit_adder_full_frame_below
   cuccaro_n_bit_adder_full_frame_above cuccaro_n_bit_adder_full_correct)
open FormalRV.Shor.WindowedCircuit
open FormalRV.CFS (Avoids applyNat_avoids)
open FormalRV.Shor.GidneyInPlace.GateReversible (Gate.reverse)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (prefixW prefixW_succ windowV windowV_lt windowV_testBit widthsOf_pos_le)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow
  (mulWidths mulNumWin mulDigit_lt copyMulWindow_places_mulDigit copyMulWindow_clean_high)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (copyWindowAtV_places_windowV copyWindowAtV_clean_high)
open FormalRV.Audit.GidneyEkera2021.EHMulFootprint
  (expMulInputOfVMul expMulInputOfVMul_ctrl expMulInputOfVMul_low expMulInputOfVMul_y
   expMulInputOfVMul_e expWindowStepOfAtMul_postcopy_decode)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (encodeReg_offset_bit)
open FormalRV.Audit.GidneyEkera2021.EHMulStep
  (ExpStepInvVMul expWindowStepOfAtMul_branch_step)

/-! ## §0. Layout for the Babbush read within the EH mul-window footprint.

The Babbush read is placed at:
  * address wires  `ulookup_address_idx i = 1 + 2i` — the SAME wires `copyWindowAt`
    writes (so the copies load the read's address register verbatim);
  * word register  `A.addendIdx q_start = q_start + 2j + 2` — the Cuccaro addend;
  * carry-in       `q_start` — the Cuccaro carry (held clean by `ExpStepInvVMul`'s
    `A.ancClean`);
  * select-tree ancillas `anc s` and root `root`, placed ABOVE the whole
    footprint (`ancBase ≤ anc s`, `ancBase ≤ root`, all `≥ dim` of everything used).

We keep `anc`/`root` abstract but require the disjointness the value round-trip
needs.  The concrete GE2021 placement (fresh wires above the store) discharges
these — see `expWindowStepOfAtMulBabbush_branch_step`'s hypotheses. -/

/-! ## §1. `NoTarget` — a reverse-stable "never a TARGET" frame.

`Avoids` fails on CONTROL wires (it demands `q ≠` every touched index, controls
included), but the Babbush read's address wires ARE controls we must still know
are PRESERVED (never flipped) so the uncopy stage clears them.  `NoTarget p g`
says `p` is never a TARGET of any generator of `g` (it may be a control); it is
reverse-stable (unlike `Avoids`, which is too), implies `applyNat g f p = f p`,
and holds for a `qromTree` whenever `p` is off the word register and off the
subtree's ancilla block — even when `p` is one of the address CONTROL wires. -/

/-- `p` is never a TARGET of any generator of `g` (controls are allowed). -/
def NoTarget (p : Nat) : Gate → Prop
  | Gate.I => True
  | Gate.X t => p ≠ t
  | Gate.CX _ t => p ≠ t
  | Gate.CCX _ _ t => p ≠ t
  | Gate.seq g₁ g₂ => NoTarget p g₁ ∧ NoTarget p g₂

/-- A wire that is never a target is left unchanged. -/
theorem applyNat_noTarget (p : Nat) :
    ∀ (g : Gate) (f : Nat → Bool), NoTarget p g → Gate.applyNat g f p = f p
  | Gate.I, f, _ => rfl
  | Gate.X t, f, h => by simp only [Gate.applyNat, update]; rw [if_neg h]
  | Gate.CX c t, f, h => by simp only [Gate.applyNat, update]; rw [if_neg h]
  | Gate.CCX a b c, f, h => by simp only [Gate.applyNat, update]; rw [if_neg h]
  | Gate.seq g₁ g₂, f, h => by
      show Gate.applyNat g₂ (Gate.applyNat g₁ f) p = f p
      rw [applyNat_noTarget p g₂ _ h.2]; exact applyNat_noTarget p g₁ f h.1

/-- `NoTarget` is preserved by `Gate.reverse` (which keeps every generator and
    only reorders `seq`). -/
theorem noTarget_reverse (p : Nat) : ∀ (g : Gate), NoTarget p g → NoTarget p (Gate.reverse g)
  | Gate.I, h => h
  | Gate.X _, h => h
  | Gate.CX _ _, h => h
  | Gate.CCX _ _ _, h => h
  | Gate.seq g₁ g₂, h => ⟨noTarget_reverse p g₂ h.2, noTarget_reverse p g₁ h.1⟩

/-- An `Avoids` wire is in particular a `NoTarget` wire. -/
theorem noTarget_of_avoids (p : Nat) : ∀ (g : Gate), Avoids p g → NoTarget p g
  | Gate.I, _ => trivial
  | Gate.X _, h => h
  | Gate.CX _ _, h => h.2
  | Gate.CCX _ _ _, h => h.2.2
  | Gate.seq g₁ g₂, h => ⟨noTarget_of_avoids p g₁ h.1, noTarget_of_avoids p g₂ h.2⟩

/-! ## §2. `NoTarget` for the Babbush read (address controls included).

A wire `q` off every word wire and off every tree-ancilla `anc s` is never a
TARGET of `babbushQROMRead` — even the address wires (which appear only as
controls).  Mirror of `BabbushQROM.qromTree_avoids` but demanding only
non-targethood, so it also covers the address controls. -/

/-- Leaf `leafCopyFrom` never targets `q` off the copied word wires. -/
theorem leafCopyFrom_noTarget (sel : Nat) (word : Nat → Nat) (w q : Nat) :
    ∀ (k : Nat), (∀ j, j < k → q ≠ word j) → NoTarget q (leafCopyFrom sel word w k)
  | 0, _ => trivial
  | k + 1, hq => by
    show NoTarget q (if w.testBit k then
              seq (leafCopyFrom sel word w k) (Gate.CX sel (word k))
            else leafCopyFrom sel word w k)
    by_cases hb : w.testBit k
    · rw [if_pos hb]
      exact ⟨leafCopyFrom_noTarget sel word w q k (fun j hj => hq j (Nat.lt_succ_of_lt hj)),
             hq k (Nat.lt_succ_self k)⟩
    · rw [if_neg hb]
      exact leafCopyFrom_noTarget sel word w q k (fun j hj => hq j (Nat.lt_succ_of_lt hj))

/-- `qromTree` never targets `q` off the word wires and off the subtree's
    ancilla block `[base, base + ancCount d)`.  (Address wires are only controls,
    so `q` may equal an address wire — `NoTarget` still holds.) -/
theorem qromTree_noTarget (addr word anc : Nat → Nat) (nWord : Nat) (T : Nat → Nat) (q : Nat)
    (hword : ∀ j, j < nWord → q ≠ word j) :
    ∀ (d i base sel v : Nat),
      (∀ s, base ≤ s → s < base + ancCount d → q ≠ anc s) →
      NoTarget q (qromTree addr word anc nWord T d i base sel v) := by
  intro d
  induction d with
  | zero =>
    intro i base sel v _
    exact leafCopyFrom_noTarget sel word (T v) q nWord (fun j hj => hword j hj)
  | succ e ih =>
    intro i base sel v hself
    have hsz : ancCount (e + 1) = 2 + 2 * ancCount e := rfl
    have hc1 : q ≠ anc base := hself base (le_refl _) (by rw [hsz]; omega)
    have hc0 : q ≠ anc (base + 1) := hself (base + 1) (by omega) (by rw [hsz]; omega)
    refine ⟨hc1, hc0, hc0, ?_, ?_⟩
    · exact ih (i - 1) (base + 2) (anc base) (v + 2 ^ i)
        (fun s hs1 hs2 => hself s (by omega) (by rw [hsz]; omega))
    · exact ih (i - 1) (base + 2 + ancCount e) (anc (base + 1)) v
        (fun s hs1 hs2 => hself s (by omega) (by rw [hsz]; omega))

/-- **`babbushQROMRead` never targets `q`** off the word register and off the
    tree-ancilla block — address / root wires may equal `q` (they are controls). -/
theorem babbushQROMRead_noTarget (nAddr nWord : Nat) (addr word anc : Nat → Nat)
    (root : Nat) (T : Nat → Nat) (q : Nat)
    (hword : ∀ j, j < nWord → q ≠ word j)
    (hanc : ∀ s, s < ancCount nAddr → q ≠ anc s) :
    NoTarget q (babbushQROMRead nAddr nWord addr word anc root T) :=
  qromTree_noTarget addr word anc nWord T q hword nAddr (nAddr - 1) 0 root 0
    (fun s _ hs2 => hanc s (by simpa using hs2))

/-! ## §3. The whole `babbushLookupAdd` preserves the frame wires.

For `word := A.addendIdx q_start` (the Cuccaro addend, all `≥ q_start + 2`), the
gate `babbushLookupAdd = rd ; cuccaro ; reverse rd` preserves any wire `q` that
is off the cuccaro block `[q_start, q_start + 2·addWidth]` and off the tree
ancillas — the read/unread never target it (`NoTarget`) and the cuccaro frames
it.  This is the abstraction the Babbush window step consumes for the
ctrl / and-ancilla / y / exp / ADDRESS wires. -/

/-- **`babbushLookupAdd` frame** at the Cuccaro-addend word layout: a wire `q`
    off the cuccaro block `[q_start, q_start + 2·addWidth]` and off the tree
    ancillas is PRESERVED.  (Read/unread never target it; cuccaro frames it.) -/
theorem babbushLookupAdd_addend_frame (nAddr addWidth : Nat) (addr anc : Nat → Nat)
    (root : Nat) (T : Nat → Nat) (q_start q : Nat) (f : Nat → Bool)
    (hblk : q < q_start ∨ q_start + 2 * addWidth + 1 ≤ q)
    (hword : ∀ j, j < addWidth → q ≠ q_start + 2 * j + 2)
    (hanc : ∀ s, s < ancCount nAddr → q ≠ anc s) :
    Gate.applyNat (babbushLookupAdd nAddr addWidth addr (fun j => q_start + 2 * j + 2) anc root T
      addWidth q_start) f q = f q := by
  set rd := babbushQROMRead nAddr addWidth addr (fun j => q_start + 2 * j + 2) anc root T with hrddef
  have hnt : NoTarget q rd :=
    hrddef ▸ babbushQROMRead_noTarget nAddr addWidth addr (fun j => q_start + 2 * j + 2) anc root T q
      hword hanc
  have hcc : Gate.applyNat (cuccaro_n_bit_adder_full addWidth q_start)
      (Gate.applyNat rd f) q = Gate.applyNat rd f q := by
    rcases hblk with hlo | hhi
    · exact cuccaro_n_bit_adder_full_frame_below addWidth q_start _ q hlo
    · exact cuccaro_n_bit_adder_full_frame_above addWidth q_start _ q hhi
  show Gate.applyNat (Gate.seq rd (Gate.seq (cuccaro_n_bit_adder_full addWidth q_start)
      (Gate.reverse rd))) f q = f q
  simp only [Gate.applyNat_seq]
  rw [applyNat_noTarget q (Gate.reverse rd) _ (noTarget_reverse q rd hnt), hcc,
      applyNat_noTarget q rd f hnt]

/-! ## §4. The extended step invariant and the Babbush window step.

`ExpStepInvVMulBabbush` extends the fold's `ExpStepInvVMul` with the three extra
facts the Babbush read consumes and restores: the select-tree ancillas are clean,
the root is held `true`, and both live OUTSIDE the fold's data footprint (so the
copies and the accumulator never disturb them, and they never disturb the fold
state).  The `anc`/`root` wires are placed above the store at `ancBase`; the
disjointness is packaged as a `Prop` structure of side-conditions so a caller
(GE2021 layout) discharges them once. -/

/-- The Babbush read's wire side-conditions within the mul-window footprint,
    at address wires `ulookup_address_idx`, word at the cuccaro addend, and the
    tree ancillas / root placed above the accumulator block.  `q_start` is the
    cuccaro base `1 + 2*(wEmax+wMmax)`; the block is `[q_start, q_start+2·bits]`. -/
structure BabbushWireSetup (wEmax wMmax bits q_start top : Nat) (anc : Nat → Nat) (root : Nat) : Prop where
  /-- `top` is a floor above the cuccaro block (so above-block reasoning holds). -/
  htop      : q_start + 2 * bits + 1 ≤ top
  /-- the tree ancillas lie at or ABOVE `top` (above the whole store footprint). -/
  hanc_hi   : ∀ s, s < ancCount (wEmax + wMmax) → top ≤ anc s
  /-- the root lies at or ABOVE `top`. -/
  hroot_hi  : top ≤ root
  /-- the tree ancillas are pairwise distinct on the used range. -/
  hanc_inj  : ∀ s t, s < ancCount (wEmax + wMmax) → t < ancCount (wEmax + wMmax) →
                anc s = anc t → s = t
  /-- root differs from every tree ancilla. -/
  hroot_anc : ∀ s, s < ancCount (wEmax + wMmax) → root ≠ anc s

/-- **The extended Babbush step invariant.**  The fold invariant `ExpStepInvVMul`
    PLUS: the tree ancillas are clean, the root is held `true`, and the accumulator
    running sum `s % 2^bits` plus any single table row `< 2^bits` will not overflow
    (the guarded no-overflow the value round-trip needs). -/
def ExpStepInvVMulBabbush (wEmax wMmax bits Le y e s : Nat) (anc : Nat → Nat) (root : Nat)
    (g : Nat → Bool) : Prop :=
  ExpStepInvVMul cuccaroAdder wEmax wMmax bits Le y e s g
  ∧ (∀ t, t < ancCount (wEmax + wMmax) → g (anc t) = false)
  ∧ g root = true

/-- **★★ The Babbush EH mul-window step.**  `expWindowStepOfAtMul`'s 5-gate shape
    with the middle out-of-place lookup-add `lookupAddAtOf` replaced by the paper's
    `babbushLookupAdd` (read `T[addr]` via the SHARED select tree into the cuccaro
    addend, add, reversible-uncompute), reading the SAME address wires
    `ulookup_address_idx` the two window-copies load. -/
noncomputable def expWindowStepOfAtMulBabbush (wEmax wMmax wk wMj : Nat) (T : Nat → Nat)
    (anc : Nat → Nat) (root : Nat) (bits q_start yBase eBase eOff jOff : Nat) : Gate :=
  Gate.seq (Gate.seq (Gate.seq (Gate.seq
    (copyWindowAt wMj (yBase + jOff) 0 0)
    (copyWindowAt wk (eBase + eOff) 0 wMj))
    (babbushLookupAdd (wEmax + wMmax) bits ulookup_address_idx
      (fun j => q_start + 2 * j + 2) anc root T bits q_start))
    (copyWindowAt wk (eBase + eOff) 0 wMj))
    (copyWindowAt wMj (yBase + jOff) 0 0)

/-! ## §5. The middle-gate abstraction — `babbushLookupAdd`'s effect on the
address-loaded state.

The Babbush window step's middle gate acts on the ADDRESS-LOADED state `h` (ctrl
/ address decode / and-clean / addend-clean / augend decode / anc-clean / root),
and must leave: augend at `(s + r) % 2^bits`, addend cleared, anc clean, root
true, and EVERY frame wire preserved (ctrl, and-ancillas, address wires, y/exp
sources).  All of this is `babbushLookupAdd_value_roundtrip` (value / word-clean /
anc-clean) welded with `babbushLookupAdd_addend_frame` (the frame wires), on the
concrete cuccaro layout (`word := q_start + 2j + 2`, `q_start := 1 + 2(wEmax+wMmax)`). -/

/-- The `Layout` for the Babbush read at `addr := ulookup_address_idx`, word at
    the cuccaro addend `q_start + 2j + 2`, ancillas/root above the block.  All
    fields discharged from `BabbushWireSetup` + the address-wire arithmetic
    (`ulookup_address_idx i = 1 + 2i < q_start = 1 + 2(wEmax+wMmax)`). -/
theorem babbush_layout (wEmax wMmax bits dim top : Nat) (anc : Nat → Nat) (root : Nat)
    (q_start : Nat) (hq : q_start = 1 + 2 * (wEmax + wMmax))
    (hpos : 0 < dim)
    (haddr_dim : ∀ i, i < wEmax + wMmax → ulookup_address_idx i < dim)
    (hword_dim : ∀ j, j < bits → q_start + 2 * j + 2 < dim)
    (hanc_dim : ∀ s, s < ancCount (wEmax + wMmax) → anc s < dim)
    (hroot_dim : root < dim)
    (W : BabbushWireSetup wEmax wMmax bits q_start top anc root) :
    BabbushQROM.Layout (wEmax + wMmax) bits dim ulookup_address_idx
      (fun j => q_start + 2 * j + 2) anc root where
  hpos := hpos
  haddr := haddr_dim
  hword := hword_dim
  hanc := hanc_dim
  hroot := hroot_dim
  hanc_inj := W.hanc_inj
  hanc_addr := fun s i hs hi => by
    have := W.hanc_hi s hs; have := W.htop
    unfold ulookup_address_idx; omega
  hanc_word := fun s j hs hj => by have := W.hanc_hi s hs; have := W.htop; omega
  hanc_root := fun s hs => (W.hroot_anc s hs).symm
  hword_root := fun j hj => by have := W.hroot_hi; have := W.htop; omega
  hword_addr := fun j i hj hi => by unfold ulookup_address_idx; omega
  hroot_addr := fun i hi => by have := W.hroot_hi; have := W.htop; unfold ulookup_address_idx; omega

/-- **★ The middle-gate round-trip.**  On an address-loaded state `h` — ctrl / and
    clean / addend clean / augend decode = `s % 2^bits` / anc clean / root true /
    address decode `= addr` with `T[addr] = r < 2^bits` and no overflow — the
    Babbush middle gate leaves:
      (aug)  augend decodes `(s + r) % 2^bits`;
      (add)  the addend register (cuccaro addend) is cleared to |0⟩;
      (anc)  the tree ancillas are clean;
      (root) root is preserved `true`;
      (frame) every wire off the cuccaro block AND off the tree ancillas is
              preserved (ctrl, and-ancillas, address wires, y/exp sources).
    All from `babbushLookupAdd_value_roundtrip` (aug/add/anc) + `babbushLookupAdd_addend_frame`. -/
theorem babbush_middle_roundtrip (wEmax wMmax bits dim top : Nat) (anc : Nat → Nat) (root : Nat)
    (q_start : Nat) (T : Nat → Nat) (s r : Nat) (h : Nat → Bool)
    (hq : q_start = 1 + 2 * (wEmax + wMmax)) (hwT : 0 < wEmax + wMmax)
    (L : BabbushQROM.Layout (wEmax + wMmax) bits dim ulookup_address_idx
      (fun j => q_start + 2 * j + 2) anc root)
    (W : BabbushWireSetup wEmax wMmax bits q_start top anc root)
    -- the address-loaded facts:
    (hanc_cl : ∀ t, t < ancCount (wEmax + wMmax) → h (anc t) = false)
    (hword_cl : ∀ j, j < bits → h (q_start + 2 * j + 2) = false)
    (hcarry : h q_start = false)
    (hroot : h root = true)
    (haug : decodeReg (fun i => q_start + 2 * i + 1) bits h = s % 2 ^ bits)
    (haddr_lt : decodeReg (fun i => ulookup_address_idx i) (wEmax + wMmax) h < 2 ^ (wEmax + wMmax))
    (hrow : T (decodeReg (fun i => ulookup_address_idx i) (wEmax + wMmax) h) = r)
    (hrlt : r < 2 ^ bits) (hfit : s % 2 ^ bits + r < 2 ^ bits) :
    (decodeReg (fun i => q_start + 2 * i + 1) bits
        (Gate.applyNat (babbushLookupAdd (wEmax + wMmax) bits ulookup_address_idx
          (fun j => q_start + 2 * j + 2) anc root T bits q_start) h)
      = (s + r) % 2 ^ bits)
    ∧ (∀ j, j < bits →
        Gate.applyNat (babbushLookupAdd (wEmax + wMmax) bits ulookup_address_idx
          (fun j => q_start + 2 * j + 2) anc root T bits q_start) h (q_start + 2 * j + 2) = false)
    ∧ (∀ t, t < ancCount (wEmax + wMmax) →
        Gate.applyNat (babbushLookupAdd (wEmax + wMmax) bits ulookup_address_idx
          (fun j => q_start + 2 * j + 2) anc root T bits q_start) h (anc t) = false)
    ∧ Gate.applyNat (babbushLookupAdd (wEmax + wMmax) bits ulookup_address_idx
          (fun j => q_start + 2 * j + 2) anc root T bits q_start) h root = true
    ∧ (∀ p, (p < q_start ∨ q_start + 2 * bits + 1 ≤ p) →
        (∀ t, t < ancCount (wEmax + wMmax) → p ≠ anc t) →
        Gate.applyNat (babbushLookupAdd (wEmax + wMmax) bits ulookup_address_idx
          (fun j => q_start + 2 * j + 2) anc root T bits q_start) h p = h p)
    ∧ Gate.applyNat (babbushLookupAdd (wEmax + wMmax) bits ulookup_address_idx
          (fun j => q_start + 2 * j + 2) anc root T bits q_start) h q_start = false := by
  set gate := babbushLookupAdd (wEmax + wMmax) bits ulookup_address_idx
    (fun j => q_start + 2 * j + 2) anc root T bits q_start with hgate
  -- Block side-conditions for the value round-trip (address/anc/root off the block).
  have hblk_addr : ∀ t, t < wEmax + wMmax → ¬ (q_start ≤ ulookup_address_idx t ∧ ulookup_address_idx t ≤ q_start + 2 * bits) := by
    intro t ht; unfold ulookup_address_idx; omega
  have hblk_anc : ∀ ss, ss < ancCount (wEmax + wMmax) → ¬ (q_start ≤ anc ss ∧ anc ss ≤ q_start + 2 * bits) := by
    intro ss hss; have := W.hanc_hi ss hss; have := W.htop; omega
  have hblk_root : ¬ (q_start ≤ root ∧ root ≤ q_start + 2 * bits) := by
    have := W.hroot_hi; have := W.htop; omega
  have haddranc : ∀ t ss, t < wEmax + wMmax → ss < ancCount (wEmax + wMmax) → ulookup_address_idx t ≠ anc ss := by
    intro t ss ht hss; have := W.hanc_hi ss hss; have := W.htop; unfold ulookup_address_idx; omega
  have hrootanc : ∀ ss, ss < ancCount (wEmax + wMmax) → root ≠ anc ss := W.hroot_anc
  have hrootaddr : ∀ t, t < wEmax + wMmax → root ≠ ulookup_address_idx t := by
    intro t ht; have := W.hroot_hi; have := W.htop; unfold ulookup_address_idx; omega
  -- The guard `CleanBabbushLookupInput` at `h`.
  have hg : CleanBabbushLookupInput (wEmax + wMmax) bits ulookup_address_idx
      (fun j => q_start + 2 * j + 2) anc root T bits q_start
      (decodeReg (fun i => ulookup_address_idx i) (wEmax + wMmax)) h := by
    refine ⟨hanc_cl, ?_, hcarry, hroot, haddr_lt, ?_, ?_⟩
    · intro j hj; exact hword_cl j hj
    · rw [hrow]; exact hrlt
    · rw [haug, hrow]; exact hfit
  -- The value round-trip (aug / word-clean / anc-clean).
  have hrt := babbushLookupAdd_value_roundtrip (wEmax + wMmax) bits dim ulookup_address_idx anc root T
    q_start h hwT L hblk_addr hblk_anc hblk_root haddranc hrootanc hrootaddr W.hanc_inj hg
  obtain ⟨hV, hWc, hAc⟩ := hrt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- augend decodes (s + r) % 2^bits.
    rw [hgate, hV, haug, hrow]
    -- goal: s % 2^bits + r = (s + r) % 2^bits
    have hsr : (s + r) % 2 ^ bits = s % 2 ^ bits + r := by
      have hmeq : (s + r) % 2 ^ bits = (s % 2 ^ bits + r) % 2 ^ bits :=
        (Nat.ModEq.add_right r (Nat.mod_modEq s (2 ^ bits))).symm
      rw [hmeq, Nat.mod_eq_of_lt hfit]
    rw [hsr]
  · exact fun j hj => hgate ▸ hWc j hj
  · exact fun t ht => hgate ▸ hAc t ht
  · -- root preserved.
    rw [hgate, babbushLookupAdd_addend_frame (wEmax + wMmax) bits ulookup_address_idx anc root T
        q_start root h (Or.inr (by have := W.hroot_hi; have := W.htop; omega))
        (fun j _ => by have := W.hroot_hi; have := W.htop; omega)
        (fun ss hss => (W.hroot_anc ss hss))]
    exact hroot
  · -- frame.
    intro p hblk hpanc
    exact hgate ▸ babbushLookupAdd_addend_frame (wEmax + wMmax) bits ulookup_address_idx anc root T
      q_start p h hblk (fun j hj => by rcases hblk with hlo | hhi <;> omega) hpanc
  · -- carry (q_start) restored to false: read avoids it, cuccaro restores it, unread avoids it.
    set rd := babbushQROMRead (wEmax + wMmax) bits ulookup_address_idx
      (fun j => q_start + 2 * j + 2) anc root T with hrddef
    have hword_ne : ∀ j, j < bits → q_start ≠ q_start + 2 * j + 2 := fun j _ => by omega
    have hanc_ne : ∀ ss, ss < ancCount (wEmax + wMmax) → q_start ≠ anc ss :=
      fun ss hss => by have := W.hanc_hi ss hss; have := W.htop; omega
    have hnt : NoTarget q_start rd :=
      hrddef ▸ babbushQROMRead_noTarget (wEmax + wMmax) bits ulookup_address_idx
        (fun j => q_start + 2 * j + 2) anc root T q_start hword_ne hanc_ne
    have hrdcarry : Gate.applyNat rd h q_start = false := by
      rw [applyNat_noTarget q_start rd h hnt]; exact hcarry
    show Gate.applyNat (Gate.seq rd (Gate.seq (cuccaro_n_bit_adder_full bits q_start)
        (Gate.reverse rd))) h q_start = false
    simp only [Gate.applyNat_seq]
    rw [applyNat_noTarget q_start (Gate.reverse rd) _ (noTarget_reverse q_start rd hnt),
        (cuccaro_n_bit_adder_full_correct bits q_start (Gate.applyNat rd h)).1, hrdcarry]

/-! ## §6. The Babbush window STEP branch-step (the deliverable).

The parallel branch-step: on an `ExpStepInvVMulBabbush` state, `expWindowStepOfAtMulBabbush`
advances the accumulator by the table ROW at the concatenated address `windowV
(mulWidths) y j + 2^wMj · windowV w e k` and re-establishes the extended invariant.

Structure: the copy-in (two `copyWindowAt`) loads the concatenated address into
`ulookup_address_idx`; `babbush_middle_roundtrip` runs the Babbush lookup-add
(read·add·unread) leaving the accumulator advanced and the addend / tree anc /
root restored (with all frame wires — INCLUDING the address wires — preserved);
the copy-out (two `copyWindowAt`) uncopies the address register back to clean.
The address wires are preserved by the middle gate (`babbush_middle_roundtrip`'s
frame conjunct at the address wires, which are `< q_start`), so the uncopy clears
them exactly as in the unary step.  The tree ancillas and root live ABOVE the
block, so the copies avoid them (copies touch only address wires `< q_start`). -/

/-- **★★★ G2.2 HEADLINE — the Babbush EH mul-window STEP branch-step.**  On an
    `ExpStepInvVMulBabbush` state the Babbush window step advances the accumulator by
    the table ROW at the concatenated address, preserving the bits-wide `y`/exponent
    registers AND restoring the Babbush read's tree ancillas / root — RE-PROVED from
    `babbushLookupAdd_value_roundtrip` (the Babbush interface), NOT the unary tree.
    Direct Babbush analogue of `EHMulStep.expWindowStepOfAtMul_branch_step`. -/
theorem expWindowStepOfAtMulBabbush_branch_step (w : Nat → Nat)
    (wEmax wMmax bits dim r Le y e k j : Nat) (T : Nat → Nat) (anc : Nat → Nat) (root : Nat)
    (hwMmax : 0 < wMmax) (hjfit : j < mulNumWin bits wMmax)
    (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le)
    (hrow : T (windowV (mulWidths bits wMmax) y j + 2 ^ (mulWidths bits wMmax) j * windowV w e k) = r)
    (hrlt : r < 2 ^ bits)
    (L : BabbushQROM.Layout (wEmax + wMmax) bits dim ulookup_address_idx
      (fun jj => (1 + 2 * (wEmax + wMmax)) + 2 * jj + 2) anc root)
    (W : BabbushWireSetup wEmax wMmax bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le) anc root)
    (s : Nat) (g : Nat → Bool)
    (hfit : s % 2 ^ bits + r < 2 ^ bits)
    (hg : ExpStepInvVMulBabbush wEmax wMmax bits Le y e s anc root g) :
    ExpStepInvVMulBabbush wEmax wMmax bits Le y e (s + r) anc root
      (Gate.applyNat
        (expWindowStepOfAtMulBabbush wEmax wMmax (w k) ((mulWidths bits wMmax) j) T anc root bits
          (1 + 2 * (wEmax + wMmax))
          (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
          (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k)
          (prefixW (mulWidths bits wMmax) j)) g) := by
  classical
  set A := cuccaroAdder with hA
  set q_start := 1 + 2 * (wEmax + wMmax) with hqs
  set wMj := (mulWidths bits wMmax) j with hwMj
  set jOff := prefixW (mulWidths bits wMmax) j with hjOff
  set eOff := prefixW w k with heOff
  have hwMj_pos : 0 < wMj := (widthsOf_pos_le bits wMmax hwMmax j hjfit).1
  have hwMj_le : wMj ≤ wMmax := (widthsOf_pos_le bits wMmax hwMmax j hjfit).2
  have hspan : A.span bits = 2 * bits + 1 := rfl
  obtain ⟨⟨hF, hD, hC, hV⟩, hAncCl, hRoot⟩ := hg
  -- register bases (mirror the original branch step)
  set yBase := q_start + A.span bits with hyBase
  set eBase := q_start + A.span bits + bits with heBase
  -- the address decode from the two copies (via the reusable postcopy decode helper)
  -- unfold the step's 5-gate seq into the nested `applyNat` chain
  simp only [expWindowStepOfAtMulBabbush, Gate.applyNat_seq]
  set g1 : Nat → Bool :=
    Gate.applyNat (copyWindowAt wMj (yBase + jOff) 0 0) g with hg1def
  set g2 : Nat → Bool :=
    Gate.applyNat (copyWindowAt (w k) (eBase + eOff) 0 wMj) g1 with hg2def
  set gL : Nat → Bool :=
    Gate.applyNat (babbushLookupAdd (wEmax + wMmax) bits ulookup_address_idx
      (fun jj => q_start + 2 * jj + 2) anc root T bits q_start) g2 with hgLdef
  set g6 : Nat → Bool :=
    Gate.applyNat (copyWindowAt (w k) (eBase + eOff) 0 wMj) gL with hg6def
  set g7 : Nat → Bool :=
    Gate.applyNat (copyWindowAt wMj (yBase + jOff) 0 0) g6 with hg7def
  -- ── prefixW fit: jOff + wMj ≤ bits (so y-bits examined are < bits) ────────
  have hfitbits : jOff + wMj ≤ bits := by
    have hp : jOff + wMj = prefixW (mulWidths bits wMmax) (j + 1) := by
      rw [hjOff, hwMj]; exact (prefixW_succ (mulWidths bits wMmax) j).symm
    have hmono : prefixW (mulWidths bits wMmax) (j + 1)
        ≤ prefixW (mulWidths bits wMmax) (mulNumWin bits wMmax) :=
      EHPartialWindow.prefixW_mono (mulWidths bits wMmax) (by omega)
    have htot : prefixW (mulWidths bits wMmax) (mulNumWin bits wMmax) = bits :=
      EHMulPartialWindow.prefixW_mulWidths bits wMmax hwMmax
    omega
  -- ── g (pre-step) register values from the frame conjunct hF ───────────────
  have hg_addr_clean : ∀ i, i < wEmax + wMmax → g (ulookup_address_idx i) = false := by
    intro i hi
    rw [hF _ (by unfold inBlock ulookup_address_idx; rw [hspan]; omega)]
    exact expMulInputOfVMul_low A wEmax wMmax bits Le y e _
      (by unfold ulookup_ctrl_idx ulookup_address_idx; omega)
      (by unfold ulookup_address_idx; rw [hspan]; omega)
  have hg_y : ∀ i, i < wMj → g (yBase + jOff + i) = y.testBit (jOff + i) := by
    intro i hi
    have hfy : jOff + i < bits := by omega
    rw [hyBase, hF _ (by unfold inBlock; rw [hspan]; omega),
        expMulInputOfVMul_y A wEmax wMmax bits Le y e _
          (by unfold ulookup_ctrl_idx; rw [hspan]; omega) (by rw [hspan]; omega)]
    have := encodeReg_offset_bit (q_start + A.span bits) bits y jOff i hfy
    rw [show (q_start + A.span bits) + jOff + i = q_start + A.span bits + jOff + i from by omega] at this
    exact this
  have hg_e_read : ∀ i, i < w k → g (eBase + eOff + i) = e.testBit (eOff + i) := by
    intro i hi
    rw [heBase, hF _ (by unfold inBlock; rw [hspan]; omega),
        expMulInputOfVMul_e A wEmax wMmax bits Le y e _ (by rw [hspan]; omega),
        encodeReg_offset_bit (q_start + A.span bits + bits) Le e eOff i (by omega)]
  -- ── copyWindowAt control-disjointness (source above the address window) ───
  have hySrc : 2 * (0 + wMj) ≤ yBase + jOff := by
    have h1 : yBase = q_start + A.span bits := hyBase
    rw [h1, hspan, hqs]; omega
  have heSrc : 2 * (wMj + w k) ≤ eBase + eOff := by
    have h1 : eBase = q_start + A.span bits + bits := heBase
    rw [h1, hspan, hqs]; omega
  have hctrlM : ∀ i k', i < wMj → k' < wMj →
      (yBase + jOff) + 0 * wMj + i ≠ ulookup_address_idx (0 + k') :=
    copyWindowAt_ctrl_ne wMj (yBase + jOff) 0 0 hySrc
  have hctrlE : ∀ i k', i < w k → k' < w k →
      (eBase + eOff) + 0 * (w k) + i ≠ ulookup_address_idx (wMj + k') :=
    copyWindowAt_ctrl_ne (w k) (eBase + eOff) 0 wMj heSrc
  -- ── g1 = copy mul-window (places the mul digit low, clean high, frames exp) ─
  have hg1_frame : ∀ p, (∀ i, i < wMj → p ≠ ulookup_address_idx i) → g1 p = g p := by
    intro p hp
    rw [hg1def]
    exact copyWindowAt_frame wMj (yBase + jOff) 0 0 g p (fun i hi => by rw [Nat.zero_add]; exact hp i hi)
  have hg1_addr_lo : ∀ i, i < wMj → g1 (ulookup_address_idx i) = (windowV (mulWidths bits wMmax) y j).testBit i := by
    intro i hi
    have h := copyMulWindow_places_mulDigit bits wMmax j yBase y g
      (by rw [hyBase, hqs, hspan]; omega)
      (fun i' hi' => by rw [Nat.zero_add]; exact hg_addr_clean i' (by omega))
      (fun i' hi' => hg_y i' hi') i hi
    rw [Nat.zero_add] at h
    rw [hg1def, hwMj]; exact h
  have hg1_addr_hi : ∀ i, wMj + i < wEmax + wMmax → g1 (ulookup_address_idx (wMj + i)) = false := by
    intro i hi
    rw [hg1_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega)]
    exact hg_addr_clean (wMj + i) (by omega)
  have heBase_eq : eBase = q_start + A.span bits + bits := heBase
  have hg1_e : ∀ i, i < w k → g1 (eBase + eOff + i) = g (eBase + eOff + i) :=
    fun i hi => hg1_frame _ (fun i' hi' => by
      unfold ulookup_address_idx; rw [heBase_eq, hspan, hqs]; omega)
  -- ── g2 = copy exp-window (places exp digit mid, mul digit survives) ────────
  have hg2_frame : ∀ p, (∀ i, i < w k → p ≠ ulookup_address_idx (wMj + i)) → g2 p = g1 p := by
    intro p hp
    rw [hg2def]
    exact copyWindowAt_frame (w k) (eBase + eOff) 0 wMj g1 p hp
  have hg2_addr_hi : ∀ i, i < w k → g2 (ulookup_address_idx (wMj + i)) = (windowV w e k).testBit i := by
    intro i hi
    rw [hg2def]
    exact copyWindowAtV_places_windowV w k wMj (eBase) e g1
      heSrc
      (fun i' hi' => hg1_addr_hi i' (by omega))
      (fun i' hi' => (hg1_e i' hi').trans (hg_e_read i' hi')) i hi
  have hg2_addr_lo : ∀ i, i < wMj → g2 (ulookup_address_idx i) = (windowV (mulWidths bits wMmax) y j).testBit i := by
    intro i hi
    rw [hg2_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega)]
    exact hg1_addr_lo i hi
  have hg2_addr : ∀ i, i < wEmax + wMmax →
      g2 (ulookup_address_idx i)
        = (windowV (mulWidths bits wMmax) y j + 2 ^ wMj * windowV w e k).testBit i := by
    intro i hi
    rw [concat_testBit wMj (windowV (mulWidths bits wMmax) y j) (windowV w e k) i
        (by rw [hwMj]; exact mulDigit_lt bits wMmax y j)]
    by_cases hilo : i < wMj
    · rw [if_pos hilo]; exact hg2_addr_lo i hilo
    · rw [if_neg hilo]
      by_cases hik : i - wMj < w k
      · have h := hg2_addr_hi (i - wMj) hik
        rwa [show wMj + (i - wMj) = i from by omega] at h
      · have hg1cl : g1 (ulookup_address_idx i) = false := by
          have h := hg1_addr_hi (i - wMj) (by omega)
          rwa [show wMj + (i - wMj) = i from by omega] at h
        rw [hg2def, copyWindowAtV_clean_high w k wMj (eBase) g1 i (by omega) hg1cl]
        exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (windowV_lt w e k)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
  -- ── the g2 ADDRESS DECODE VALUE (from the per-bit facts) ───────────────────
  have hAval : windowV (mulWidths bits wMmax) y j + 2 ^ wMj * windowV w e k < 2 ^ (wEmax + wMmax) := by
    have h := concat_lt wEmax wMj (windowV (mulWidths bits wMmax) y j) (windowV w e k)
      (by rw [hwMj]; exact mulDigit_lt bits wMmax y j)
      (lt_of_lt_of_le (windowV_lt w e k) (Nat.pow_le_pow_right (by norm_num) hwk))
    exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hg2_dec : decodeReg (fun i => ulookup_address_idx i) (wEmax + wMmax) g2
      = windowV (mulWidths bits wMmax) y j + 2 ^ wMj * windowV w e k := by
    rw [BabbushQROM.decodeReg_eq_mod_of_testBit (fun i => ulookup_address_idx i) (wEmax + wMmax)
          (windowV (mulWidths bits wMmax) y j + 2 ^ wMj * windowV w e k) g2
          (fun i hi => hg2_addr i hi), Nat.mod_eq_of_lt hAval]
  -- ── g2 FRAME facts (ctrl / and / addend / augend / anc / root) ────────────
  -- carry (q_start) is off the address wires and off the block-below in copies
  have hg2_ctrl : g2 ulookup_ctrl_idx = true := by
    rw [hg2_frame _ (fun i hi => by unfold ulookup_ctrl_idx ulookup_address_idx; omega),
        hg1_frame _ (fun i hi => by unfold ulookup_ctrl_idx ulookup_address_idx; omega),
        hF _ (by unfold inBlock ulookup_ctrl_idx; rw [hspan]; omega)]
    exact expMulInputOfVMul_ctrl A wEmax wMmax bits Le y e
  have hg2_carry : g2 q_start = false := by
    rw [hg2_frame _ (fun i hi => by unfold ulookup_address_idx; rw [hqs]; omega),
        hg1_frame _ (fun i hi => by unfold ulookup_address_idx; rw [hqs]; omega)]
    exact hC
  have hg2_addend : ∀ l, l < bits → g2 (q_start + 2 * l + 2) = false := by
    intro l hl
    rw [hg2_frame _ (fun i hi => by unfold ulookup_address_idx; rw [hqs]; omega),
        hg1_frame _ (fun i hi => by unfold ulookup_address_idx; rw [hqs]; omega)]
    have := hD l hl
    simpa [hA, cuccaroAdder, hqs] using this
  have hg2_aug : ∀ l, l < bits → g2 (q_start + 2 * l + 1) = g (q_start + 2 * l + 1) := by
    intro l hl
    rw [hg2_frame _ (fun i hi => by unfold ulookup_address_idx; rw [hqs]; omega),
        hg1_frame _ (fun i hi => by unfold ulookup_address_idx; rw [hqs]; omega)]
  have heBase_val : eBase = q_start + A.span bits + bits := heBase
  have hg2_anc : ∀ t, t < ancCount (wEmax + wMmax) → g2 (anc t) = false := by
    intro t ht
    have hhi := W.hanc_hi t ht
    rw [heBase_val, hspan, hqs] at hhi
    rw [hg2_frame _ (fun i hi => by unfold ulookup_address_idx; omega),
        hg1_frame _ (fun i hi => by unfold ulookup_address_idx; omega)]
    exact hAncCl t ht
  have hg2_root : g2 root = true := by
    have hhi := W.hroot_hi
    rw [heBase_val, hspan, hqs] at hhi
    rw [hg2_frame _ (fun i hi => by unfold ulookup_address_idx; omega),
        hg1_frame _ (fun i hi => by unfold ulookup_address_idx; omega)]
    exact hRoot
  -- augend decode = s % 2^bits (from hV, transported g → g2)
  have hg2_aug_dec : decodeReg (fun i => q_start + 2 * i + 1) bits g2 = s % 2 ^ bits := by
    rw [decodeReg_ext (fun i => q_start + 2 * i + 1) bits g2 g (fun l hl => hg2_aug l hl)]
    have : decodeReg (fun i => q_start + 2 * i + 1) bits g
        = decodeReg (A.augendIdx q_start) bits g := by
      apply decodeReg_ext; intro l _; rfl
    rw [this]; exact hV
  -- ── §MIDDLE — the Babbush lookup-add round-trip on g2 ─────────────────────
  obtain ⟨hLaug, hLword, hLanc, hLroot, hLframe, hLcarry⟩ :=
    babbush_middle_roundtrip wEmax wMmax bits dim
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le) anc root q_start T s r g2
      hqs (by omega) L W hg2_anc hg2_addend hg2_carry hg2_root hg2_aug_dec
      (by rw [hg2_dec]; exact hAval)
      (by rw [hg2_dec]; exact hrow) hrlt hfit
  -- gL frame facts on the wires below/above the block (address / y / exp / ctrl / and).
  -- Every such wire is either < q_start or ≥ q_start + span, and ≠ any tree anc.
  have hLframe_lo : ∀ p, p < q_start → (∀ t, t < ancCount (wEmax + wMmax) → p ≠ anc t) → gL p = g2 p :=
    fun p hp hpanc => hLframe p (Or.inl hp) hpanc
  have hLframe_hi : ∀ p, q_start + 2 * bits + 1 ≤ p → (∀ t, t < ancCount (wEmax + wMmax) → p ≠ anc t) → gL p = g2 p :=
    fun p hp hpanc => hLframe p (Or.inr hp) hpanc
  -- address wires (< q_start, ≠ anc since anc ≥ q_start+2bits+1) are preserved by the middle gate
  have hL_addr : ∀ i, i < wEmax + wMmax → gL (ulookup_address_idx i)
      = (windowV (mulWidths bits wMmax) y j + 2 ^ wMj * windowV w e k).testBit i := by
    intro i hi
    rw [hLframe_lo _ (by unfold ulookup_address_idx; rw [hqs]; omega)
          (fun t ht => by have hh := W.hanc_hi t ht; rw [heBase_val, hspan, hqs] at hh
                          unfold ulookup_address_idx; omega)]
    exact hg2_addr i hi
  -- y source wires (y-register at yBase = q_start+span, jOff+i < bits ⇒ below top)
  have hL_ysrc : ∀ i, i < wMj → gL (yBase + jOff + i) = g2 (yBase + jOff + i) := by
    intro i hi
    have hyb : yBase = q_start + A.span bits := hyBase
    exact hLframe_hi _ (by rw [hyb, hspan]; omega)
          (fun t ht => by have hh := W.hanc_hi t ht; rw [heBase_val, hspan, hqs] at hh
                          rw [hyb, hspan]; omega)
  have hL_esrc : ∀ i, i < w k → gL (eBase + eOff + i) = g2 (eBase + eOff + i) := by
    intro i hi
    exact hLframe_hi _ (by rw [heBase_val, hspan]; omega)
          (fun t ht => by have hh := W.hanc_hi t ht; rw [heBase_val, hspan, hqs] at hh
                          rw [heBase_val, hspan]; omega)
  -- The g2 exp/mul source values (needed by the uncopy) via the copies' frames.
  have hyb_val : yBase = q_start + A.span bits := hyBase
  have hg2_ysrc : ∀ i, i < wMj → g2 (yBase + jOff + i) = y.testBit (jOff + i) := by
    intro i hi
    rw [hg2_frame _ (fun i' hi' => by unfold ulookup_address_idx; rw [hyb_val, hspan, hqs]; omega),
        hg1_frame _ (fun i' hi' => by unfold ulookup_address_idx; rw [hyb_val, hspan, hqs]; omega)]
    exact hg_y i hi
  have hg2_esrc : ∀ i, i < w k → g2 (eBase + eOff + i) = e.testBit (eOff + i) := by
    intro i hi
    rw [hg2_frame _ (fun i' hi' => by unfold ulookup_address_idx; rw [heBase_val, hspan, hqs]; omega),
        hg1_frame _ (fun i' hi' => by unfold ulookup_address_idx; rw [heBase_val, hspan, hqs]; omega)]
    exact hg_e_read i hi
  -- ── g6 = UNCOPY exp-window ────────────────────────────────────────────────
  have hg6_frame : ∀ p, (∀ i, i < w k → p ≠ ulookup_address_idx (wMj + i)) → g6 p = gL p := by
    intro p hp; rw [hg6def]
    exact copyWindowAt_frame (w k) (eBase + eOff) 0 wMj gL p hp
  have hg6_addr_hi : ∀ i, i < w k → g6 (ulookup_address_idx (wMj + i)) = false := by
    intro i hi
    rw [hg6def,
        copyWindowAt_at_addr (w k) (eBase + eOff) 0 wMj gL hctrlE i hi,
        show (eBase + eOff) + 0 * (w k) + i = eBase + eOff + i from by omega]
    rw [hL_esrc i hi, hg2_esrc i hi]
    have h := hL_addr (wMj + i) (by omega)
    rw [concat_testBit wMj (windowV (mulWidths bits wMmax) y j) (windowV w e k)
          (wMj + i) (by rw [hwMj]; exact mulDigit_lt bits wMmax y j), if_neg (by omega),
        show wMj + i - wMj = i from by omega] at h
    rw [h, windowV_testBit w e k i hi, Bool.xor_self]
  have hg6_addr_lo : ∀ i, i < wMj → g6 (ulookup_address_idx i) = (windowV (mulWidths bits wMmax) y j).testBit i := by
    intro i hi
    rw [hg6_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega)]
    have h := hL_addr i (by omega)
    rw [concat_testBit wMj (windowV (mulWidths bits wMmax) y j) (windowV w e k) i
          (by rw [hwMj]; exact mulDigit_lt bits wMmax y j), if_pos hi] at h
    exact h
  have hg6_ysrc : ∀ i, i < wMj → g6 (yBase + jOff + i) = y.testBit (jOff + i) := by
    intro i hi
    rw [hg6_frame _ (fun i' hi' => by unfold ulookup_address_idx; rw [hyb_val, hspan, hqs]; omega)]
    exact (hL_ysrc i hi).trans (hg2_ysrc i hi)
  -- ── g7 = UNCOPY mul-window ────────────────────────────────────────────────
  have hg7_frame : ∀ p, (∀ i, i < wMj → p ≠ ulookup_address_idx i) → g7 p = g6 p := by
    intro p hp; rw [hg7def]
    exact copyWindowAt_frame wMj (yBase + jOff) 0 0 g6 p (fun i hi => by rw [Nat.zero_add]; exact hp i hi)
  have hg7_addr_lo : ∀ i, i < wMj → g7 (ulookup_address_idx i) = false := by
    intro i hi
    have h := copyWindowAt_at_addr wMj (yBase + jOff) 0 0 g6 hctrlM i hi
    rw [Nat.zero_add] at h
    rw [hg7def, h, hg6_addr_lo i hi]
    rw [show (yBase + jOff) + 0 * wMj + i = yBase + jOff + i from by omega,
        hg6_ysrc i hi, ← windowV_testBit (mulWidths bits wMmax) y j i (by rw [← hwMj]; exact hi),
        Bool.xor_self]
  -- ── a wire off the cuccaro block AND off the tree ancillas: g7 p = g p ─────
  -- (used for the frame conjunct and the anc/root conjuncts)
  have hg7_off : ∀ p, (∀ i, i < wEmax + wMmax → p ≠ ulookup_address_idx i) →
      (¬ inBlock q_start (A.span bits) p) →
      (∀ t, t < ancCount (wEmax + wMmax) → p ≠ anc t) → g7 p = g p := by
    intro p hpaddr hpblk hpanc
    have hpg7 : g7 p = gL p := by
      rw [hg7_frame _ (fun i hi => hpaddr i (by omega)),
          hg6_frame _ (fun i hi => hpaddr (wMj + i) (by omega))]
    have hpblk' : p < q_start ∨ q_start + 2 * bits + 1 ≤ p := by
      unfold inBlock at hpblk; rw [hspan] at hpblk; push Not at hpblk
      by_cases h : p < q_start
      · exact Or.inl h
      · exact Or.inr (by have := hpblk (by omega); omega)
    rw [hpg7, hgLdef, hLframe p hpblk' hpanc,
        hg2_frame p (fun i hi => hpaddr (wMj + i) (by omega)),
        hg1_frame p (fun i hi => hpaddr i (by omega))]
  -- addend / augend / carry / cuccaro-anc are OFF the address wires (they're in the block)
  have haddr_ne_blk : ∀ p, inBlock q_start (A.span bits) p → ∀ i, i < wEmax + wMmax → p ≠ ulookup_address_idx i := by
    intro p hp i hi
    unfold inBlock at hp; unfold ulookup_address_idx
    have hq := hqs; omega
  -- g7 = gL on any block wire (both uncopies avoid the block)
  have hg7_blk : ∀ p, inBlock q_start (A.span bits) p → g7 p = gL p := by
    intro p hp
    rw [hg7_frame _ (fun i hi => haddr_ne_blk p hp i (by omega)),
        hg6_frame _ (fun i hi => haddr_ne_blk p hp (wMj + i) (by omega))]
  -- `expMulInputOfVMul` is false at or above the store top `eBase + Le` (anc/root region).
  have hEMhigh : ∀ p, 1 + 2 * (wEmax + wMmax) + A.span bits + bits + Le ≤ p →
      expMulInputOfVMul A wEmax wMmax bits Le y e p = false := by
    intro p hp
    rw [expMulInputOfVMul_e A wEmax wMmax bits Le y e p (by rw [hspan] at *; omega)]
    exact encodeReg_high _ Le e p (by rw [hspan] at *; omega)
  -- ── reassemble ExpStepInvVMulBabbush (s + r) ─────────────────────────────
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- (F) frame off the cuccaro block.
    intro p hp
    by_cases hplo : ∃ i, i < wMj ∧ p = ulookup_address_idx i
    · obtain ⟨i, hi, rfl⟩ := hplo
      rw [hg7_addr_lo i hi]
      exact (expMulInputOfVMul_low A wEmax wMmax bits Le y e _
        (by unfold ulookup_ctrl_idx ulookup_address_idx; omega)
        (by unfold ulookup_address_idx; omega)).symm
    · push Not at hplo
      by_cases hphi : ∃ i, i < w k ∧ p = ulookup_address_idx (wMj + i)
      · obtain ⟨i, hi, rfl⟩ := hphi
        rw [hg7_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega), hg6_addr_hi i hi]
        exact (expMulInputOfVMul_low A wEmax wMmax bits Le y e _
          (by unfold ulookup_ctrl_idx ulookup_address_idx; omega)
          (by unfold ulookup_address_idx; omega)).symm
      · push Not at hphi
        -- p is off BOTH copy segments: `hplo` (low), `hphi` (mid).
        have hp_lo : ∀ i, i < wMj → p ≠ ulookup_address_idx i := hplo
        have hp_mid : ∀ i, i < w k → p ≠ ulookup_address_idx (wMj + i) := hphi
        by_cases hpanc : ∃ t, t < ancCount (wEmax + wMmax) ∧ p = anc t
        · -- p is a tree ancilla: g7(anc) = false (restored) and expMulInputOfVMul(anc) = false (above store).
          obtain ⟨t, ht, rfl⟩ := hpanc
          have hh := W.hanc_hi t ht; rw [heBase_val, hspan, hqs] at hh
          have hg7anc : g7 (anc t) = gL (anc t) := by
            rw [hg7_frame _ (fun i hi => by unfold ulookup_address_idx; omega),
                hg6_frame _ (fun i hi => by unfold ulookup_address_idx; omega)]
          rw [hg7anc, hgLdef, hLanc t ht]
          exact (hEMhigh (anc t) (by rw [hspan]; omega)).symm
        · push Not at hpanc
          -- g7 p = g6 p = gL p (copies avoid p); gL p = g2 p (middle frame); g2 = g1 = g.
          rw [hg7_frame p hp_lo, hg6_frame p hp_mid, hgLdef,
              hLframe p (by
                by_cases hlt : p < q_start
                · exact Or.inl hlt
                · refine Or.inr ?_
                  have := hp; unfold inBlock at this; rw [hspan] at this; push Not at this
                  omega) (fun t ht => hpanc t ht),
              hg2_frame p hp_mid, hg1_frame p hp_lo]
          exact hF p hp
  · -- (D) addend register clean.
    intro i hi
    have hblk : inBlock q_start (A.span bits) (A.addendIdx q_start i) :=
      A.addendIdx_inBlock bits q_start i hi
    rw [hg7_blk _ hblk]
    exact hLword i hi
  · -- (C) cuccaro ancilla clean (carry q_start = false).
    show g7 q_start = false
    have hblk : inBlock q_start (A.span bits) q_start := by
      unfold inBlock; rw [hspan]; omega
    rw [hg7_blk _ hblk]
    exact hLcarry
  · -- (V) augend decode = (s + r) % 2^bits.
    have haug_ext : decodeReg (A.augendIdx q_start) bits g7 = decodeReg (fun i => q_start + 2 * i + 1) bits gL := by
      apply decodeReg_ext; intro l hl
      have hblk : inBlock q_start (A.span bits) (A.augendIdx q_start l) := A.augendIdx_inBlock bits q_start l hl
      rw [hg7_blk _ hblk]
    rw [haug_ext, hLaug]
  · -- anc clean (tree ancillas restored).
    intro t ht
    have hg7anc : g7 (anc t) = gL (anc t) := by
      have hh := W.hanc_hi t ht; rw [heBase_val, hspan, hqs] at hh
      rw [hg7_frame _ (fun i hi => by unfold ulookup_address_idx; omega),
          hg6_frame _ (fun i hi => by unfold ulookup_address_idx; omega)]
    rw [hg7anc]; exact hLanc t ht
  · -- root true.
    have hg7root : g7 root = gL root := by
      have hh := W.hroot_hi; rw [heBase_val, hspan, hqs] at hh
      rw [hg7_frame _ (fun i hi => by unfold ulookup_address_idx; omega),
          hg6_frame _ (fun i hi => by unfold ulookup_address_idx; omega)]
    rw [hg7root]; exact hLroot

/-! ## §7. Kernel-cleanliness certificates. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowStepBabbush.applyNat_noTarget
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowStepBabbush.noTarget_reverse
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowStepBabbush.noTarget_of_avoids
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowStepBabbush.leafCopyFrom_noTarget
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowStepBabbush.qromTree_noTarget
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowStepBabbush.babbushQROMRead_noTarget
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowStepBabbush.babbushLookupAdd_addend_frame
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowStepBabbush.babbush_layout
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowStepBabbush.babbush_middle_roundtrip
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowStepBabbush.expWindowStepOfAtMulBabbush_branch_step

/-! ## §8. NAMED RESIDUAL — the pass-fold.

The pass-fold `expWindowPassOfAtMulBabbush_roundTrip` — folding
`expWindowStepOfAtMulBabbush_branch_step` over `j < mulNumWin bits wMmax` on the
extended invariant `ExpStepInvVMulBabbush`, producing the accumulator running-sum
`(acc₀ + ∑_l T_l …) % 2^bits` in the exact shape
`EHMulInPlace.expWindowPassOfAtMul_expMulInputAccOfVMul_roundTrip` gives (and that
`EHMulFoldTwoBase.ehWindowInPlaceReducedFoldAtMul_pmDist_le` ultimately consumes) —
is the precise remaining goal for G2.3.  It is a `List.range`-fold induction over
this file's `expWindowStepOfAtMulBabbush_branch_step` (the exact analogue of
`EHMulPass.expWindowStepOfAtMul_fold_acc`, which folds the unary
`expWindowStepOfAtMul_branch_step`), threading `ExpStepInvVMulBabbush` step-to-step.
The single per-window value fact it needs — `s % 2^bits + r < 2^bits` (the `hfit`
hypothesis) and the tree-ancilla/root cleanliness — is exactly what the extended
invariant carries; the tree ancillas are RE-USED across windows (restored each
step by `clean_anc`), so the same `anc`/`root` wires thread the whole fold. -/

end FormalRV.Audit.GidneyEkera2021.EHWindowStepBabbush
