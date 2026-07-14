/-
  FormalRV.Shor.CFS.EHEmbeddedIdealPlus — the CONCRETE embedded ideal state `φ` on the REAL welded Hilbert
  space `Fin(2^selectModexpDim)`, discharging the `hIdealEq` event-equality hypothesis of the hdeg-free
  common-Hilbert additive reduction (`EHCommonHilbertBridge`).

  The reviewer's residual (see `EHCommonHilbertBridge`): the ONLY undischarged hypotheses of
  `ehWeldedDirectPlusSemanticSuccess_additive_of_embedding[_normalized]` are the embedded ideal state `φ`,
  its normalization `hφnorm : ∑‖φ‖² ≤ 1`, the ℓ² distance `hdist`, and the ideal event-equality
    `hIdealEq : eventProb (ehWeldedGoodPairEvent …) φ = ehGroupPlusGoodPairProbBornAll ℓ m d g h N bits`.

  This file constructs `φ` (the "embedded ideal" state) and PROVES `hIdealEq` by a genuine reindex over the
  concrete injective packing `embed`, plus the decoder read-backs `ehOverwriteTwo_x_value/_y_value`.  It does
  NOT construct the coherent modexp-uncomputation isometry that would make `hdist` small — that (the
  `2√η` slack source) is a genuinely separate geometric obligation and is NOT attempted here.

  PACKING (grounded in EHTwoRegBornMarginal `ehOverwriteTwo` + the `ehSelectModexpDim_grouped` dim identity):
    * `nx := ℓ + m`, `ny := ℓ`, `gid := gidney25Dim …`, `sel := selectModexpDim … (nx+ny) = gid + 2(nx+ny)`.
    * The x-window `[gid, gid+nx)` and y-window `[gid+nx, gid+nx+ny)` = `[gid, gid+2(nx+ny))` \ nothing spare
      of the (nx+ny)+(nx+ny) tail hold the Fourier outcomes `(j,k)` (that is what the ACTUAL circuit measures).
    * The DISJOINT z-slot is placed in the SECOND half of the tail, at bits `[gid+(nx+ny), gid+(nx+ny)+bits)`,
      which is inside `[gid+nx+ny, sel)` (the y-window ends at `gid+nx+ny = gid+(ℓ+m)+ℓ`, and the z-slot
      starts at `gid+(nx+ny) = gid+(ℓ+m)+ℓ`) — so z NEVER collides with the (j,k) windows, unconditionally.
      (No `bits ≤ 2ℓ+m` hypothesis is even needed for the disjointness: the z-slot's LOW end is exactly the
      first bit past the y-window; we only need `gid+(nx+ny)+bits ≤ sel`, i.e. `bits ≤ nx+ny = 2ℓ+m`, for the
      z-window to FIT inside the circuit dimension.  That IS the carry hypothesis `hbitsfit : bits ≤ 2ℓ+m`.)

  No `sorry`/`admit`/`native_decide`/new axioms.
-/
import FormalRV.Shor.CFS.EHCommonHilbertBridge
import FormalRV.Shor.CFS.EHDirectPlusNoWrapReindex
import FormalRV.Shor.CFS.EHGroupFibreTotal
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS

open scoped BigOperators Classical
open FormalRV.Framework
open FormalRV.Framework (funbool_to_nat funbool_to_nat_lt funbool_to_nat_congr nat_to_funbool
  funbool_to_nat_nat_to_funbool basis_vector kron_vec_combine)
open FormalRV.QFT.TwoRegisterQFT (fiberCtrl)
open FormalRV.Audit.Gidney2025.EkeraHastadCircuit (ehInput)
open FormalRV.CFS.EHCfsTarget (ehCfsTarget)
open FormalRV.CFS.EHDirectPlusNoWrapReindex (groupFibreSumPlus ehGroupPlusGoodPairProbBornAll)

/-! ## §0. Abbreviations for the packing coordinates. -/

/-- The welded circuit dimension `sel = gidney25Dim + 2·(nx+ny)`, with `nx = ℓ+m`, `ny = ℓ`. -/
abbrev ehSel (accBits w bits numWin numP ℓ m : ℕ) : ℕ :=
  selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ)

/-- The gid front-offset of the two exponent windows. -/
abbrev ehGid (accBits w bits numWin numP : ℕ) : ℕ :=
  gidney25Dim accBits w bits numWin numP

/-! ## §1. The z-base funbool: write `z` into the disjoint slot, then overwrite `(j,k)`. -/

/-- `zBase gid nx ny z` : the funbool that is `false` everywhere except the disjoint z-slot
    `[gid+(nx+ny), gid+(nx+ny)+bits)` where it holds the MSB-first encoding of `z` (`bits` implicit in the
    read-back window width).  The z-slot LOW end `gid+(nx+ny)` is exactly the first bit past the y-window
    (which ends at `gid+nx+ny`), so overwriting the (j,k) windows via `ehOverwriteTwo` leaves it untouched. -/
def zBase (gid nx ny bits z : ℕ) : ℕ → Bool :=
  fun p => if (gid + (nx + ny)) ≤ p ∧ p < (gid + (nx + ny)) + bits then
             nat_to_funbool bits z (p - (gid + (nx + ny)))
           else false

/-- The concrete packing.  Places the Fourier pair `(j,k)` into the x/y exponent windows via
    `ehOverwriteTwo` on top of `zBase z` (which carries `z` in the disjoint high slot), then converts to a
    single basis index `< 2^sel`. -/
def embed (accBits w bits numWin numP ℓ m : ℕ) (j k z : ℕ) : ℕ :=
  funbool_to_nat (ehSel accBits w bits numWin numP ℓ m)
    (ehOverwriteTwo (ehGid accBits w bits numWin numP) (ℓ + m) ℓ
      (zBase (ehGid accBits w bits numWin numP) (ℓ + m) ℓ bits z) j k)

/-- `embed … j k z < 2^sel` (it is a `funbool_to_nat` at width `sel`). -/
theorem embed_lt (accBits w bits numWin numP ℓ m j k z : ℕ) :
    embed accBits w bits numWin numP ℓ m j k z < 2 ^ (ehSel accBits w bits numWin numP ℓ m) := by
  unfold embed; exact funbool_to_nat_lt _ _

/-! ## §2. Decoder read-backs: x-window ↦ j, y-window ↦ k, z-slot ↦ z. -/

/-- Window-fit for the x-window `[gid, gid+nx)`. -/
private theorem hsel_x (accBits w bits numWin numP ℓ m : ℕ) :
    ∀ i, i < ℓ + m → ehGid accBits w bits numWin numP + i < ehSel accBits w bits numWin numP ℓ m := by
  intro i hi; simp only [ehGid, ehSel, selectModexpDim]; omega

/-- Window-fit for the y-window `[gid+nx, gid+nx+ny)`. -/
private theorem hsel_y (accBits w bits numWin numP ℓ m : ℕ) :
    ∀ i, i < ℓ → (ehGid accBits w bits numWin numP + (ℓ + m)) + i
      < ehSel accBits w bits numWin numP ℓ m := by
  intro i hi; simp only [ehGid, ehSel, selectModexpDim]; omega

/-- The x-window of `embed … j k z` reads back `j` (for `j < 2^(ℓ+m)`). -/
theorem embed_decode_x (accBits w bits numWin numP ℓ m j k z : ℕ) (hj : j < 2 ^ (ℓ + m)) :
    rawExpVal (ehSel accBits w bits numWin numP ℓ m) (ehGid accBits w bits numWin numP) (ℓ + m)
        (embed accBits w bits numWin numP ℓ m j k z) = j := by
  unfold embed
  exact ehOverwriteTwo_x_value (ehGid accBits w bits numWin numP) (ℓ + m) ℓ
    (ehSel accBits w bits numWin numP ℓ m) _ j k hj (hsel_x accBits w bits numWin numP ℓ m)

/-- The y-window of `embed … j k z` reads back `k` (for `k < 2^ℓ`). -/
theorem embed_decode_y (accBits w bits numWin numP ℓ m j k z : ℕ) (hk : k < 2 ^ ℓ) :
    rawExpVal (ehSel accBits w bits numWin numP ℓ m)
        (ehGid accBits w bits numWin numP + (ℓ + m)) ℓ
        (embed accBits w bits numWin numP ℓ m j k z) = k := by
  unfold embed
  exact ehOverwriteTwo_y_value (ehGid accBits w bits numWin numP) (ℓ + m) ℓ
    (ehSel accBits w bits numWin numP ℓ m) _ j k hk (hsel_y accBits w bits numWin numP ℓ m)

/-- **★ Joint decoder read-back.**  `ehRawPairVal … (embed … j k z) = j + 2^(ℓ+m)·k`. -/
theorem embed_decode_pair (accBits w bits numWin numP ℓ m j k z : ℕ)
    (hj : j < 2 ^ (ℓ + m)) (hk : k < 2 ^ ℓ) :
    ehRawPairVal (ehSel accBits w bits numWin numP ℓ m) (ehGid accBits w bits numWin numP) (ℓ + m) ℓ
        (embed accBits w bits numWin numP ℓ m j k z) = j + 2 ^ (ℓ + m) * k := by
  unfold ehRawPairVal
  rw [embed_decode_x accBits w bits numWin numP ℓ m j k z hj,
      embed_decode_y accBits w bits numWin numP ℓ m j k z hk]

/-- The z-slot `[gid+(nx+ny), gid+(nx+ny)+bits)` of `embed … j k z` reads back `z`
    (for `z < 2^bits`, under the fit `bits ≤ 2ℓ+m`).  Requires that overwriting the (j,k) windows leaves the
    z-slot untouched — which holds because the z-slot low end `gid+(nx+ny)` is `≥ gid+nx+ny` (the end of the
    two windows). -/
theorem embed_decode_z (accBits w bits numWin numP ℓ m j k z : ℕ) (hz : z < 2 ^ bits)
    (hbitsfit : bits ≤ (ℓ + m) + ℓ) :
    rawExpVal (ehSel accBits w bits numWin numP ℓ m)
        (ehGid accBits w bits numWin numP + ((ℓ + m) + ℓ)) bits
        (embed accBits w bits numWin numP ℓ m j k z) = z := by
  unfold embed
  -- z-slot fits inside sel
  have hzfit : ∀ q, q < bits →
      (ehGid accBits w bits numWin numP + ((ℓ + m) + ℓ)) + q
        < ehSel accBits w bits numWin numP ℓ m := by
    intro q hq; simp only [ehGid, ehSel, selectModexpDim]; omega
  rw [rawExpVal_funbool (ehSel accBits w bits numWin numP ℓ m)
        (ehGid accBits w bits numWin numP + ((ℓ + m) + ℓ)) _ bits hzfit]
  -- on the z-slot the (j,k)-overwrite is transparent and equals nat_to_funbool bits z
  rw [funbool_to_nat_congr bits
        (fun q => ehOverwriteTwo (ehGid accBits w bits numWin numP) (ℓ + m) ℓ
          (zBase (ehGid accBits w bits numWin numP) (ℓ + m) ℓ bits z) j k
          ((ehGid accBits w bits numWin numP + ((ℓ + m) + ℓ)) + q))
        (nat_to_funbool bits z)
        (fun q hq => ?_),
      funbool_to_nat_nat_to_funbool bits z hz]
  -- ehOverwriteTwo passes through (past the two windows) to zBase, which returns nat_to_funbool bits z q
  simp only [ehOverwriteTwo, zBase]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by constructor <;> omega)]
  congr 1; omega

/-! ## §3. Injectivity of `embed` (in `(j,k,z)` under the window/slot bounds). -/

/-- **★ `embed` is injective** on the packing domain `j < 2^(ℓ+m)`, `k < 2^ℓ`, `z < 2^bits` (under
    `bits ≤ 2ℓ+m`): the two exponent windows recover `(j,k)`, and the disjoint z-slot recovers `z`. -/
theorem embed_injective (accBits w bits numWin numP ℓ m : ℕ) (hbitsfit : bits ≤ (ℓ + m) + ℓ)
    (j₁ k₁ z₁ j₂ k₂ z₂ : ℕ) (hj₁ : j₁ < 2 ^ (ℓ + m)) (hk₁ : k₁ < 2 ^ ℓ) (hz₁ : z₁ < 2 ^ bits)
    (hj₂ : j₂ < 2 ^ (ℓ + m)) (hk₂ : k₂ < 2 ^ ℓ) (hz₂ : z₂ < 2 ^ bits)
    (heq : embed accBits w bits numWin numP ℓ m j₁ k₁ z₁
        = embed accBits w bits numWin numP ℓ m j₂ k₂ z₂) :
    j₁ = j₂ ∧ k₁ = k₂ ∧ z₁ = z₂ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← embed_decode_x accBits w bits numWin numP ℓ m j₁ k₁ z₁ hj₁,
        ← embed_decode_x accBits w bits numWin numP ℓ m j₂ k₂ z₂ hj₂, heq]
  · rw [← embed_decode_y accBits w bits numWin numP ℓ m j₁ k₁ z₁ hk₁,
        ← embed_decode_y accBits w bits numWin numP ℓ m j₂ k₂ z₂ hk₂, heq]
  · rw [← embed_decode_z accBits w bits numWin numP ℓ m j₁ k₁ z₁ hz₁ hbitsfit,
        ← embed_decode_z accBits w bits numWin numP ℓ m j₂ k₂ z₂ hz₂ hbitsfit, heq]

/-! ## §4. The ideal amplitude and the embedded ideal state. -/

/-- The ideal amplitude `A(j,k,z) = fiberCtrl … z (kron_vec_combine ⟨j⟩ ⟨k⟩) 0` — the target-fibre-`z`
    control amplitude of the two-register QFT on the ACTUAL group oracle `ehCfsTarget g h N`.  `z` plays the
    role of the target-register index `i : Fin(2^bits)`.  Packaged with the required in-range proofs. -/
noncomputable def ehIdealAmp (ℓ m g h N bits : ℕ) (j k z : ℕ) (hj : j < 2 ^ (ℓ + m)) (hk : k < 2 ^ ℓ)
    (hz : z < 2 ^ bits) : ℂ :=
  fiberCtrl (ℓ + m) ℓ bits (ehInput ℓ m) (ehCfsTarget g h N) (⟨z, hz⟩ : Fin (2 ^ bits))
    (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ (ℓ + m))) (⟨k, hk⟩ : Fin (2 ^ ℓ))) 0

/-- The triple index set for the ideal superposition: `(j,k,z)` with `j < 2^(ℓ+m)`, `k < 2^ℓ`, `z < 2^bits`. -/
abbrev EHTriple (ℓ m bits : ℕ) : Type :=
  Fin (2 ^ (ℓ + m)) × Fin (2 ^ ℓ) × Fin (2 ^ bits)

/-- **The `hIdealEq`-only embedded ideal event witness `φ`** on the REAL welded Hilbert space
    `Fin(2^selectModexpDim)`.  It is the coherent basis superposition `∑_{(j,k,z)} A(j,k,z) • |embed j k z⟩`,
    written as a plain function `Fin(2^sel) → ℂ`.  By injectivity of `embed`, `φ (embed j k z) = A(j,k,z)` and
    `φ i = 0` off the image.

    ⚠ **NOT the physical ideal state.**  `embed` writes the ideal group index `z` into the DISJOINT scratch/guard
    slot `[gid+(2ℓ+m), gid+(2ℓ+m)+bits)` of the exponent tail, and leaves the Gidney data prefix `[0, gid)`
    ZERO.  The actual welded state `ehWeldedActualState` instead carries the masked/truncated readout in the
    Gidney DATA PREFIX and leaves the guard scratch clean.  So this `φ` is SUPPORT-MISMATCHED with the physical
    state: it is a valid witness for `hIdealEq`/`hφnorm` (the event only reads `(j,k)`), but it is NOT a
    legitimate target for `hdist` — a direct coordinate distance `‖ehWeldedActualState − φ‖` would be large.
    Discharging `hdist` requires a PHYSICALLY-ALIGNED ideal state (Route A) or an event-preserving isometry
    onto this footprint (Route B); do NOT prove `hdist` against this witness directly. -/
noncomputable def ehEmbeddedIdealPlusState (accBits w bits numWin numP ℓ m g h N : ℕ) :
    Fin (2 ^ (ehSel accBits w bits numWin numP ℓ m)) → ℂ :=
  fun i =>
    ∑ p : EHTriple ℓ m bits,
      (if embed accBits w bits numWin numP ℓ m p.1.val p.2.1.val p.2.2.val = i.val then
        ehIdealAmp ℓ m g h N bits p.1.val p.2.1.val p.2.2.val p.1.isLt p.2.1.isLt p.2.2.isLt
      else 0)

/-! ## §5. Per-index collapse: `φ i` is a SINGLE amplitude (injectivity ⇒ ≤ 1 hit). -/

/-- At index `i = embed j k z`, exactly the triple `(j,k,z)` matches (injectivity), so `φ i = A(j,k,z)`. -/
theorem ehEmbeddedIdealPlusState_at_embed (accBits w bits numWin numP ℓ m g h N : ℕ)
    (hbitsfit : bits ≤ (ℓ + m) + ℓ) (j k z : ℕ) (hj : j < 2 ^ (ℓ + m)) (hk : k < 2 ^ ℓ)
    (hz : z < 2 ^ bits) :
    ehEmbeddedIdealPlusState accBits w bits numWin numP ℓ m g h N
        ⟨embed accBits w bits numWin numP ℓ m j k z, embed_lt accBits w bits numWin numP ℓ m j k z⟩
      = ehIdealAmp ℓ m g h N bits j k z hj hk hz := by
  unfold ehEmbeddedIdealPlusState
  rw [Finset.sum_eq_single (⟨⟨j, hj⟩, ⟨k, hk⟩, ⟨z, hz⟩⟩ : EHTriple ℓ m bits)]
  · rw [if_pos rfl]
  · rintro ⟨⟨j', hj'⟩, ⟨k', hk'⟩, ⟨z', hz'⟩⟩ _ hne
    rw [if_neg]
    intro hcol
    -- embed j' k' z' = embed j k z  ⟹  (j',k',z') = (j,k,z), contradicting hne
    obtain ⟨hjj, hkk, hzz⟩ :=
      embed_injective accBits w bits numWin numP ℓ m hbitsfit j' k' z' j k z hj' hk' hz' hj hk hz hcol
    exact hne (by subst hjj; subst hkk; subst hzz; rfl)
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-! ## §6. THE MAIN REINDEX — `hIdealEq`. -/

/-- The good-pair event membership of `embed j k z` is exactly `EHGoodPairPlus ℓ m d j k`.  The event set
    `ehWeldedGoodPairEvent` filters by `ehRawPairVal … ∈ ehWeldedPairImage ℓ m d`; the joint decoder reads
    `embed j k z` as `j + 2^(ℓ+m)·k`, which is in the image iff the pair is good. -/
theorem embed_mem_event_iff (accBits w bits numWin numP ℓ m d : ℕ)
    (j k z : ℕ) (hj : j < 2 ^ (ℓ + m)) (hk : k < 2 ^ ℓ) :
    (⟨embed accBits w bits numWin numP ℓ m j k z, embed_lt accBits w bits numWin numP ℓ m j k z⟩
        : Fin (2 ^ ehSel accBits w bits numWin numP ℓ m))
      ∈ ehWeldedGoodPairEvent numP w bits numWin accBits ℓ m d
      ↔ EHGoodPairPlus ℓ m d j k := by
  unfold ehWeldedGoodPairEvent
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  rw [show ehRawPairVal (selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))
          (gidney25Dim accBits w bits numWin numP) (ℓ + m) ℓ
          (embed accBits w bits numWin numP ℓ m j k z)
        = j + 2 ^ (ℓ + m) * k from
      embed_decode_pair accBits w bits numWin numP ℓ m j k z hj hk]
  -- j + 2^(ℓ+m)·k ∈ ehWeldedPairImage ℓ m d ↔ good pair
  constructor
  · intro hmem
    unfold ehWeldedPairImage at hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨⟨⟨j', hj'⟩, ⟨k', hk'⟩⟩, hp, heq⟩ := hmem
    rw [Finset.mem_filter] at hp
    -- (j',k') ↦ j'+2^(ℓ+m)·k' = j+2^(ℓ+m)·k ⟹ j'=j, k'=k
    have hpair := ehWeldedPairMap_injective ℓ m
      (a₁ := (⟨j', hj'⟩, ⟨k', hk'⟩)) (a₂ := (⟨j, hj⟩, ⟨k, hk⟩)) (by simpa using heq)
    obtain ⟨hjj, hkk⟩ := Prod.mk.injEq .. ▸ hpair
    have : j' = j ∧ k' = k := ⟨congrArg Fin.val hjj, congrArg Fin.val hkk⟩
    rw [← this.1, ← this.2]; exact hp.2
  · intro hgood
    unfold ehWeldedPairImage
    rw [Finset.mem_image]
    exact ⟨(⟨j, hj⟩, ⟨k, hk⟩), by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hgood⟩, rfl⟩

/-- **Full-universe injectivity of `embed`** (over ALL triples, not just good ones): distinct triples map to
    distinct basis indices under the fit `bits ≤ 2ℓ+m`.  Needed so that `φ i` is a SINGLE amplitude. -/
theorem embed_injective_univ (accBits w bits numWin numP ℓ m : ℕ) (hbitsfit : bits ≤ (ℓ + m) + ℓ)
    (p q : EHTriple ℓ m bits)
    (hpq : embed accBits w bits numWin numP ℓ m p.1.val p.2.1.val p.2.2.val
        = embed accBits w bits numWin numP ℓ m q.1.val q.2.1.val q.2.2.val) : p = q := by
  obtain ⟨hj, hk, hz⟩ := embed_injective accBits w bits numWin numP ℓ m hbitsfit
    p.1.val p.2.1.val p.2.2.val q.1.val q.2.1.val q.2.2.val
    p.1.isLt p.2.1.isLt p.2.2.isLt q.1.isLt q.2.1.isLt q.2.2.isLt hpq
  exact Prod.ext (Fin.ext hj) (Prod.ext (Fin.ext hk) (Fin.ext hz))

/-- **Per-index single-amplitude collapse.**  `‖φ i‖² = ∑_p [embed p = i] ‖A p‖²` — at most one triple hits
    `i` (full-universe injectivity), so the coherent fibre sum has ≤ 1 term. -/
theorem ehEmbeddedIdealPlusState_normSq (accBits w bits numWin numP ℓ m g h N : ℕ)
    (hbitsfit : bits ≤ (ℓ + m) + ℓ) (i : Fin (2 ^ ehSel accBits w bits numWin numP ℓ m)) :
    Complex.normSq (ehEmbeddedIdealPlusState accBits w bits numWin numP ℓ m g h N i)
      = ∑ p : EHTriple ℓ m bits,
          if embed accBits w bits numWin numP ℓ m p.1.val p.2.1.val p.2.2.val = i.val then
            Complex.normSq (ehIdealAmp ℓ m g h N bits p.1.val p.2.1.val p.2.2.val
              p.1.isLt p.2.1.isLt p.2.2.isLt)
          else 0 := by
  unfold ehEmbeddedIdealPlusState
  by_cases hex : ∃ p : EHTriple ℓ m bits,
      embed accBits w bits numWin numP ℓ m p.1.val p.2.1.val p.2.2.val = i.val
  · obtain ⟨p0, hp0⟩ := hex
    -- both sides collapse to the single term p0
    rw [Finset.sum_eq_single p0 (fun b _ hb => if_neg (fun hcol => hb
          (embed_injective_univ accBits w bits numWin numP ℓ m hbitsfit b p0 (hcol.trans hp0.symm))))
        (fun hmem => absurd (Finset.mem_univ _) hmem),
        if_pos hp0,
        Finset.sum_eq_single p0 (fun b _ hb => if_neg (fun hcol => hb
          (embed_injective_univ accBits w bits numWin numP ℓ m hbitsfit b p0 (hcol.trans hp0.symm))))
        (fun hmem => absurd (Finset.mem_univ _) hmem),
        if_pos hp0]
  · simp only [not_exists] at hex
    rw [Finset.sum_eq_zero (fun p _ => if_neg (hex p)), map_zero]
    exact (Finset.sum_eq_zero (fun p _ => if_neg (hex p))).symm

/-- **★★★ THE MAIN `hIdealEq` REINDEX.**  The `eventProb` of the welded good-pair event on the embedded ideal
    state equals the group-target Born good-pair mass `ehGroupPlusGoodPairProbBornAll`.  This is a GENUINE
    reindex over `embed` (NOT by definition): `∑_{i∈E} ‖φ i‖²` collapses (injective packing) to
    `∑_{p: embed p ∈ E} ‖A p‖²`, then the event membership iff (`embed p ∈ E ↔ good`) and the triple
    factorization give `∑_{(j,k): good} ∑_z ‖A(j,k,z)‖²` = `∑_{j,k}[good] groupFibreSumPlus`. -/
theorem ehEmbeddedIdealPlus_hIdealEq (accBits w bits numWin numP ℓ m d g h N : ℕ)
    (hbitsfit : bits ≤ (ℓ + m) + ℓ) :
    EventStability.eventProb (ehWeldedGoodPairEvent numP w bits numWin accBits ℓ m d)
        (ehEmbeddedIdealPlusState accBits w bits numWin numP ℓ m g h N)
      = ehGroupPlusGoodPairProbBornAll ℓ m d g h N bits := by
  -- RHS as a triple sum of normSq of A (rfl-level unfold: groupFibreSumPlus = ∑_z normSq fiberCtrl).
  have hRHS : ehGroupPlusGoodPairProbBornAll ℓ m d g h N bits
      = ∑ p : EHTriple ℓ m bits,
          if EHGoodPairPlus ℓ m d p.1.val p.2.1.val then
            Complex.normSq (ehIdealAmp ℓ m g h N bits p.1.val p.2.1.val p.2.2.val
              p.1.isLt p.2.1.isLt p.2.2.isLt)
          else 0 := by
    unfold ehGroupPlusGoodPairProbBornAll groupFibreSumPlus ehIdealAmp EHTriple
    -- flatten the RHS ∑_p into ∑_j ∑_{(k,z)} then ∑_j ∑_k ∑_z
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Fintype.sum_prod_type]
    -- now: (if good then ∑_z normSq) = ∑_k [good] normSq (per fixed j); match on k
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hg : EHGoodPairPlus ℓ m d j.val k.val
    · rw [if_pos hg]; exact Finset.sum_congr rfl (fun z _ => (if_pos hg).symm)
    · rw [if_neg hg]
      symm
      refine (Finset.sum_congr rfl (fun z _ => if_neg hg)).trans Finset.sum_const_zero
  rw [hRHS]
  -- LHS: expand eventProb, push the per-index normSq collapse, swap sums.
  unfold EventStability.eventProb
  rw [Finset.sum_congr rfl (fun i _ =>
        ehEmbeddedIdealPlusState_normSq accBits w bits numWin numP ℓ m g h N hbitsfit i)]
  -- ∑_{i∈E} ∑_p [embed p = i] ‖A p‖²  =  ∑_p [embed p ∈ E] ‖A p‖²
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  -- inner: ∑_{i∈E} [embed p = i.val] ‖A p‖² = [embed p ∈ E] ‖A p‖²
  set ei : Fin (2 ^ ehSel accBits w bits numWin numP ℓ m) :=
    ⟨embed accBits w bits numWin numP ℓ m p.1.val p.2.1.val p.2.2.val,
      embed_lt accBits w bits numWin numP ℓ m p.1.val p.2.1.val p.2.2.val⟩ with hei
  set A : ℝ := Complex.normSq (ehIdealAmp ℓ m g h N bits p.1.val p.2.1.val p.2.2.val
    p.1.isLt p.2.1.isLt p.2.2.isLt) with hA
  have hpin := embed_mem_event_iff accBits w bits numWin numP ℓ m d
    p.1.val p.2.1.val p.2.2.val p.1.isLt p.2.1.isLt
  -- the single-term collapse of the fibre sum over E at the index ei
  by_cases hg : EHGoodPairPlus ℓ m d p.1.val p.2.1.val
  · rw [if_pos hg,
        Finset.sum_eq_single ei
          (fun b _ hb => if_neg (fun hcol => hb (Fin.ext hcol.symm)))
          (fun hmem => absurd (hpin.mpr hg) hmem),
        if_pos (rfl : embed accBits w bits numWin numP ℓ m p.1.val p.2.1.val p.2.2.val = ei.val)]
  · rw [if_neg hg]
    refine Finset.sum_eq_zero (fun i hi => if_neg (fun hcol => ?_))
    have hei_i : ei = i := Fin.ext hcol
    have hei_mem : ei ∈ ehWeldedGoodPairEvent numP w bits numWin accBits ℓ m d := by
      rw [hei_i]; exact hi
    exact hg (hpin.mp hei_mem)

/-! ## §7. Total-norm reindex and `hφnorm`. -/

/-- **★ Total-norm reindex (unconditional part of `hφnorm`).**  The embedded ideal state's total squared norm
    equals the group Born TOTAL marginal `∑_{j,k} groupFibreSumPlus j k`.  Same injective-packing collapse as
    the main reindex, but over ALL indices (no event filter).  This is CLOSED here; the residual is only the
    scalar bound `∑_{j,k} groupFibreSumPlus ≤ 1`. -/
theorem ehEmbeddedIdealPlus_totalNorm (accBits w bits numWin numP ℓ m g h N : ℕ)
    (hbitsfit : bits ≤ (ℓ + m) + ℓ) :
    ∑ i, Complex.normSq (ehEmbeddedIdealPlusState accBits w bits numWin numP ℓ m g h N i)
      = ∑ j : Fin (2 ^ (ℓ + m)), ∑ k : Fin (2 ^ ℓ),
          groupFibreSumPlus ℓ m g h N bits j.val k.val j.isLt k.isLt := by
  -- RHS as a flat triple sum of normSq of A (groupFibreSumPlus = ∑_z normSq fiberCtrl = ∑_z normSq A).
  have hRHS : (∑ j : Fin (2 ^ (ℓ + m)), ∑ k : Fin (2 ^ ℓ),
        groupFibreSumPlus ℓ m g h N bits j.val k.val j.isLt k.isLt)
      = ∑ p : EHTriple ℓ m bits,
          Complex.normSq (ehIdealAmp ℓ m g h N bits p.1.val p.2.1.val p.2.2.val
            p.1.isLt p.2.1.isLt p.2.2.isLt) := by
    unfold groupFibreSumPlus ehIdealAmp EHTriple
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Fintype.sum_prod_type]
  rw [hRHS]
  -- LHS: per-index single-amplitude collapse, then sum_comm and single-term selection over univ.
  rw [Finset.sum_congr rfl (fun i _ =>
        ehEmbeddedIdealPlusState_normSq accBits w bits numWin numP ℓ m g h N hbitsfit i)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  set ei : Fin (2 ^ ehSel accBits w bits numWin numP ℓ m) :=
    ⟨embed accBits w bits numWin numP ℓ m p.1.val p.2.1.val p.2.2.val,
      embed_lt accBits w bits numWin numP ℓ m p.1.val p.2.1.val p.2.2.val⟩ with hei
  rw [Finset.sum_eq_single ei
        (fun b _ hb => if_neg (fun hcol => hb (Fin.ext hcol.symm)))
        (fun hmem => absurd (Finset.mem_univ _) hmem),
      if_pos (rfl : embed accBits w bits numWin numP ℓ m p.1.val p.2.1.val p.2.2.val = ei.val)]

/-- **`hφnorm`.**  The embedded ideal state is sub-normalized: `∑_i ‖φ i‖² ≤ 1`, GIVEN the group Born total
    marginal bound `hgroupTotal : ∑_{j,k} groupFibreSumPlus ≤ 1`.  The reindex (`ehEmbeddedIdealPlus_totalNorm`)
    is CLOSED; the scalar bound is the residual sub-lemma (see the honest-risk note). -/
theorem ehEmbeddedIdealPlus_hφnorm (accBits w bits numWin numP ℓ m g h N : ℕ)
    (hbitsfit : bits ≤ (ℓ + m) + ℓ)
    (hgroupTotal : ∑ j : Fin (2 ^ (ℓ + m)), ∑ k : Fin (2 ^ ℓ),
        groupFibreSumPlus ℓ m g h N bits j.val k.val j.isLt k.isLt ≤ 1) :
    ∑ i, Complex.normSq (ehEmbeddedIdealPlusState accBits w bits numWin numP ℓ m g h N i) ≤ 1 := by
  rw [ehEmbeddedIdealPlus_totalNorm accBits w bits numWin numP ℓ m g h N hbitsfit]
  exact hgroupTotal

/-! ## §8. The instantiated additive capstone: concrete `φ`, `hIdealEq` + `hφnorm` discharged. -/

/-- **Named width contract.**  `bits` (the group-target register width, `N ≤ 2^bits`) fits inside the
    exponent-register tail width `nx+ny = 2ℓ+m`.  This is the condition for the ideal group index
    `z : Fin(2^bits)` to be embeddable in the exponent tail's scratch half.  For Ekerå–Håstad RSA widths
    (`ℓ+m ≈ n/2 + ⌈n/(2s)⌉`, `bits ≈ ⌈log₂ N⌉ ≈ n`) it holds (`n ≤ 2ℓ+m`).  Introduced as a NAMED contract
    because the repo has no canonical width axiom relating `bits` to `ℓ,m` (it is a genuine parameter
    relation, threaded explicitly rather than left anonymous). -/
def EHGroupWidthFitsExponentTail (ℓ m bits : ℕ) : Prop := bits ≤ (ℓ + m) + ℓ

/-- **★★★ INSTANTIATED ADDITIVE CAPSTONE with the CONCRETE embedded ideal witness.**  Plugs the concrete
    `ehEmbeddedIdealPlusState` into `ehWeldedDirectPlusSemanticSuccess_additive_of_embedding_normalized`, with
    `hIdealEq` DISCHARGED (`ehEmbeddedIdealPlus_hIdealEq`, a genuine reindex) and `hφnorm` DISCHARGED
    (`ehEmbeddedIdealPlus_hφnorm`, modulo the scalar group-total bound).  Concludes `1/8 − 2√η ≤
    ehWeldedGoodPairProbPlus` with NO free `φ`, NO free event equalities, NO `EHDegradationA2.transfer`.

    ⚠ **`hdist` here is NOT dischargeable against this `φ`.**  `ehEmbeddedIdealPlusState` is an `hIdealEq`-only
    event witness (ideal `z` in the scratch tail, Gidney data prefix zero — see its docstring), SUPPORT-MISMATCHED
    with the physical `ehWeldedActualState`.  So `hdist` as stated (a direct coordinate `ℓ²` distance) is
    LARGE for this witness and must NOT be assumed as small.  This capstone is the honest ASSEMBLY showing what
    the concrete-`φ` route needs; the genuine semantic closure requires either a physically-aligned ideal state
    (Route A) or an event-preserving isometry (Route B) before `hdist` can be legitimately discharged from Leg A.
    `hφnorm` is now DISCHARGED internally (`groupFibreSumPlus_total_le_one`, proved), so the ONLY residuals are
    `hdist` (footprint) and `hbitsfit` (`bits ≤ 2ℓ+m`, a numeric width side condition). -/
theorem ehWeldedDirectPlusSemanticSuccess_additive_eventWitnessOnly
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g h N ℓ m d M accBits t : ℕ) (W r : ℕ)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hW : 0 < W) (hWfit : W ≤ 2 ^ (accBits + 1))
    (hwidth : EHGroupWidthFitsExponentTail ℓ m bits)
    (η : ℝ) (hη : 0 ≤ η)
    (hdist : ∑ i, Complex.normSq
      (ehWeldedActualState P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W i 0
        - ehEmbeddedIdealPlusState accBits w bits numWin numP ℓ m g h N i) ≤ η)
    (h_pow : h ≡ g ^ d [MOD N]) (h_period : g ^ r ≡ 1 [MOD N]) (hr : 0 < r)
    (h_min : ∀ s, 0 < s → s < r → ¬ (g ^ s ≡ 1 [MOD N])) (hN : 0 < N) (hbitsN : N ≤ 2 ^ bits)
    (hnwR : 2 ^ (ℓ + m) + 2 ^ ℓ * d ≤ r) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hd0 : 0 < d) (hdlt : d < 2 ^ m) :
    (1 / 8 : ℝ) - 2 * Real.sqrt η
      ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W :=
  ehWeldedDirectPlusSemanticSuccess_additive_of_embedding_normalized P ainvssOf numP w bits numWin g h N
    ℓ m d M accBits t W r hnumP hw hbits haccBits h2t hW hWfit
    (ehEmbeddedIdealPlusState accBits w bits numWin numP ℓ m g h N) η hη
    (ehEmbeddedIdealPlus_hφnorm accBits w bits numWin numP ℓ m g h N hwidth
      (groupFibreSumPlus_total_le_one ℓ m g h N bits (by omega) (by omega) hN hbitsN))
    hdist
    (ehEmbeddedIdealPlus_hIdealEq accBits w bits numWin numP ℓ m d g h N hwidth)
    h_pow h_period hr h_min hN hbitsN hnwR hℓ hm hd0 hdlt

#verify_clean embed_lt
#verify_clean embed_decode_x
#verify_clean embed_decode_y
#verify_clean embed_decode_pair
#verify_clean embed_decode_z
#verify_clean embed_injective
#verify_clean embed_injective_univ
#verify_clean ehEmbeddedIdealPlusState_at_embed
#verify_clean ehEmbeddedIdealPlusState_normSq
#verify_clean embed_mem_event_iff
#verify_clean ehEmbeddedIdealPlus_hIdealEq
#verify_clean ehEmbeddedIdealPlus_totalNorm
#verify_clean ehEmbeddedIdealPlus_hφnorm
#verify_clean ehWeldedDirectPlusSemanticSuccess_additive_eventWitnessOnly

end FormalRV.CFS
