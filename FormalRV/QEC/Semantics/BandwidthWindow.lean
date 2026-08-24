/-
  FormalRV.QEC.Semantics.BandwidthWindow
  ──────────────────────────────────────
  **★★★ A FINITE SYNDROME LINK, IN BITS PER SECOND, GATING THE COMPILED PROGRAM.**

  ## ⚠ THE TWO DEFECTS THIS CLOSES

  1. **THE PEAK CHECK CANNOT SEE A COMPILED PROGRAM.**
     `System/Invariants/ScheduleInvariantsExplicit.lean` has a genuine sliding-window peak-bandwidth
     test (`syndrome_bits_in_window` / `syndrome_bandwidth_ok`), and `HardwareCatalog` proves it
     discriminates on cadence.  But **nothing under `QEC/` may import `FormalRV.System`**, so no
     column of a compiled `QECProg` can ever be handed to it.  It gates hand-written `SysCall` lists.

  2. **ITS CAP IS SIZED TO ITS OWN LOAD.**  `ge2021_logical`'s `max_bits` is
     `1000 · patches · syndromeBitsPerPatchRound` — exactly what its own board emits — so it cannot
     refuse the machine it specifies.  A capacity derived from the demand is not a constraint.

  Additionally, every theorem on that rail is proved by `native_decide`, so none is kernel-checked.
  Everything here is `#verify_clean`-gated with the ordinary axioms.

  ## THE MODEL

  Two hardware facts this layer cannot derive, and says so: a **link** (bits per second, bits per
  check) and a **clock** (nanoseconds per syndrome round).  The obligation is stated by
  cross-multiplication, so it is exact integer arithmetic with no division:

      checksPerRound · bitsPerCheck · 1e9  ≤  bitsPerSecond · nsPerRound

  §3 then separates PEAK from AVERAGE.  While a seam is open the routing corridor is live code too,
  so the instantaneous check rate is `data + bank + corridor`, strictly above the steady figure the
  rate conjunct charges.  A link sized for the average is refused at the peak — which is the whole
  point of a peak test, and is proved rather than asserted.

  ⚠ `corridorBlocks` is a LABELLED INPUT, like `Bank.blocksEach`: `Layout.corridor` returns a region
  whose unit convention this layer does not fix.  Everything downstream of it is derived.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Semantics.DecoderService
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.BW

open FormalRV.QEC
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Resource
open FormalRV.QEC.Semantics.CA (checksOf lp15_checks)
open FormalRV.QEC.Semantics.BA (Bank)
open FormalRV.QEC.Semantics.DS2 (arrivalsPerRound)
open FormalRV.QEC.Codes.LP.Basis (lp15)

/-! ## §1. ★★ THE LINK AND THE CLOCK. -/

/-- **THE SYNDROME LINK.**  A hardware fact: how fast syndrome can leave the board. -/
structure SyndromeLink where
  name : String
  /-- Bits the link carries per second. -/
  bitsPerSecond : Nat
  /-- Bits one stabilizer check contributes. -/
  bitsPerCheck : Nat

/-- **THE CLOCK.**  Nanoseconds one syndrome round takes.  Cain–Xu's is `1_000_000` (1 ms). -/
structure Clock where
  name : String
  nsPerRound : Nat

/-- Anti-degeneracy: a link carrying nothing per check, or a clock with no duration, would make
every obligation below vacuous. -/
structure LinkOK (L : SyndromeLink) (C : Clock) : Prop where
  bits_pos : 0 < L.bitsPerCheck
  rate_pos : 0 < L.bitsPerSecond
  clock_pos : 0 < C.nsPerRound

/-- **★★ THE BANDWIDTH OBLIGATION**, cross-multiplied so no division is needed: the bits produced in
one round must not exceed the bits the link carries in that round's duration. -/
def fitsLink (L : SyndromeLink) (C : Clock) (checksPerRound : Nat) : Bool :=
  decide (checksPerRound * L.bitsPerCheck * 1000000000 ≤ L.bitsPerSecond * C.nsPerRound)

/-! ## §2. ★★★ THE INSTANTANEOUS RATE — PEAK, NOT AVERAGE.

While a seam is open the routing corridor is live code: it runs syndrome extraction and reports.
So the instantaneous rate exceeds the steady-state figure the rate conjunct charges. -/

/-- **★★ THE PEAK CHECK RATE**: data blocks, factory bank, and the corridor that is live during a
merge.  The first two are derived; `corridorBlocks` is a labelled input. -/
def peakChecksPerRound (blk : CSSCode) (B : Bank) (corridorBlocks : Nat) (env : String → Nat)
    (p : QECProg) : Nat :=
  arrivalsPerRound blk B env p + corridorBlocks * checksOf blk

/-- **★★★ THE PEAK STRICTLY EXCEEDS THE STEADY RATE** whenever a corridor is open on a code with
checks.  So a test that charges only the steady figure under-reports the instant that matters. -/
theorem peak_exceeds_steady (blk : CSSCode) (B : Bank) (cb : Nat) (env : String → Nat) (p : QECProg)
    (hcb : 0 < cb) (hc : 0 < checksOf blk) :
    arrivalsPerRound blk B env p < peakChecksPerRound blk B cb env p := by
  show _ < arrivalsPerRound blk B env p + cb * checksOf blk
  have : 0 < cb * checksOf blk := Nat.mul_pos hcb hc
  omega

/-- **★★★ ADMISSION WITH THE LINK CHARGED AT THE PEAK.** -/
def admitLinked (M : Device) (P : DS2.DecoderPool) (L : SyndromeLink) (C : Clock)
    (blk : CSSCode) (B : Bank) (corridorBlocks : Nat) (S : SyscallSpec) (env : String → Nat)
    (mf dl : Nat) (p : QECProg) : Bool :=
  DS2.admitDecoded M P blk B S env mf dl p
    && fitsLink L C (peakChecksPerRound blk B corridorBlocks env p)

theorem admitLinked_decoded (M : Device) (P : DS2.DecoderPool) (L : SyndromeLink) (C : Clock)
    (blk : CSSCode) (B : Bank) (cb : Nat) (S : SyscallSpec) (env : String → Nat) (mf dl : Nat)
    (p : QECProg) (h : admitLinked M P L C blk B cb S env mf dl p = true) :
    DS2.admitDecoded M P blk B S env mf dl p = true :=
  ((Bool.and_eq_true _ _).mp h).1

/-- **★★★ THE LINK OBLIGATION, ∀ DEVICE, ∀ LINK, ∀ CLOCK, ∀ PROGRAM.** -/
theorem admitted_implies_link (M : Device) (P : DS2.DecoderPool) (L : SyndromeLink) (C : Clock)
    (blk : CSSCode) (B : Bank) (cb : Nat) (S : SyscallSpec) (env : String → Nat) (mf dl : Nat)
    (p : QECProg) (h : admitLinked M P L C blk B cb S env mf dl p = true) :
    peakChecksPerRound blk B cb env p * L.bitsPerCheck * 1000000000
      ≤ L.bitsPerSecond * C.nsPerRound :=
  of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2

/-! ## §3. ★★★ A LINK SIZED FOR THE AVERAGE IS REFUSED AT THE PEAK.

The attributable control the `System` rail's cap cannot give, because that cap is computed from the
load it is meant to bound. -/

/-- **★★★ SIZING THE LINK TO THE STEADY RATE IS NOT ENOUGH.**  A link that exactly carries the
steady figure fails at the peak, ∀ program with an open corridor.  Stated as an implication over
the link's own capacity so it is not an artefact of one number. -/
theorem average_sized_link_fails_at_peak (L : SyndromeLink) (C : Clock) (blk : CSSCode) (B : Bank)
    (cb : Nat) (env : String → Nat) (p : QECProg)
    (hOK : LinkOK L C) (hcb : 0 < cb) (hc : 0 < checksOf blk)
    (hsized : L.bitsPerSecond * C.nsPerRound
      = arrivalsPerRound blk B env p * L.bitsPerCheck * 1000000000) :
    fitsLink L C (peakChecksPerRound blk B cb env p) = false := by
  unfold fitsLink
  have hlt := peak_exceeds_steady blk B cb env p hcb hc
  have h1 : arrivalsPerRound blk B env p * L.bitsPerCheck
      < peakChecksPerRound blk B cb env p * L.bitsPerCheck :=
    Nat.mul_lt_mul_of_lt_of_le hlt (Nat.le_refl _) hOK.bits_pos
  have h2 : arrivalsPerRound blk B env p * L.bitsPerCheck * 1000000000
      < peakChecksPerRound blk B cb env p * L.bitsPerCheck * 1000000000 :=
    Nat.mul_lt_mul_of_lt_of_le h1 (Nat.le_refl _) (by omega)
  rw [hsized]
  exact decide_eq_false (by omega)

/-- **★★ AND A LINK SIZED FOR THE PEAK PASSES** — so the refusal above is attributable to the
corridor, not to the shape of the test. -/
theorem peak_sized_link_passes (L : SyndromeLink) (C : Clock) (blk : CSSCode) (B : Bank)
    (cb : Nat) (env : String → Nat) (p : QECProg)
    (hsized : peakChecksPerRound blk B cb env p * L.bitsPerCheck * 1000000000
      ≤ L.bitsPerSecond * C.nsPerRound) :
    fitsLink L C (peakChecksPerRound blk B cb env p) = true :=
  decide_eq_true hsized

/-- **★★ A SLOWER ROUND IS EASIER** — doubling the round duration doubles the bits the link may
carry, so the obligation is monotone in the clock. ∀ link, ∀ clock, ∀ rate. -/
theorem slower_clock_is_easier (L : SyndromeLink) (nm : String) (ns n : Nat)
    (h : fitsLink L ⟨nm, ns⟩ n = true) :
    fitsLink L ⟨nm, 2 * ns⟩ n = true := by
  unfold fitsLink at h ⊢
  have hle : n * L.bitsPerCheck * 1000000000 ≤ L.bitsPerSecond * ns := of_decide_eq_true h
  refine decide_eq_true ?_
  show n * L.bitsPerCheck * 1000000000 ≤ L.bitsPerSecond * (2 * ns)
  have h2 : L.bitsPerSecond * ns ≤ L.bitsPerSecond * (2 * ns) :=
    Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_trans hle h2

/-- **★★★ AND A FASTER CLOCK REFUSES WHAT A SLOWER ONE ADMITS.**  Same link, same program: the
`1 ms` round passes and the `1 µs` round does not.  This is the physical fact a per-round rate test
with no clock cannot express at all — the rate is unchanged, only the time in which it must be
carried. -/
theorem faster_clock_refuses_what_slower_admits :
    fitsLink ⟨"link", 100632000, 1⟩ ⟨"1ms", 1000000⟩ 100632 = true
    ∧ fitsLink ⟨"link", 100632000, 1⟩ ⟨"1us", 1000⟩ 100632 = false := by
  refine ⟨by decide, by decide⟩

/-! ## §4. ★★ THE RSA-2048 INSTANCE.

⚠ **LABELLED INPUTS.**  Cain–Xu's cycle is 1 ms (`nsPerRound = 1_000_000`).  One check reports one
bit.  The corridor is taken as one block. -/

def cxClock : Clock := { name := "Cain–Xu 1 ms", nsPerRound := 1000000 }

/-- The peak rate at RSA-2048: `100,620` steady plus one corridor block's `12`. -/
theorem rsa_peak_rate (env : String → Nat) (p : QECProg)
    (hp : Residency.progBoardPatches env p = 8195) :
    peakChecksPerRound lp15 BA.rsaBank 1 env p = 100632 := by
  show arrivalsPerRound lp15 BA.rsaBank env p + 1 * checksOf lp15 = 100632
  rw [DS2.rsa_arrivals_agree env p hp, lp15_checks]

/-- **★★★ THE LINK RSA-2048 DEMANDS: 100.632 Gbit/s.**  At one bit per check and a 1 ms round,
`100,632` checks per round is `100,632,000` bits per second — and the obligation is exact integer
arithmetic, not a rounded rate. -/
theorem rsa_link_requirement (L : SyndromeLink) (hbit : L.bitsPerCheck = 1)
    (h : fitsLink L cxClock 100632 = true) :
    100632000 ≤ L.bitsPerSecond := by
  unfold fitsLink at h
  have hle := of_decide_eq_true h
  have hc : cxClock.nsPerRound = 1000000 := rfl
  rw [hbit, hc] at hle
  omega

/-- **★★ AND A LINK ONE BIT PER SECOND SHORT IS REFUSED** — the axis binds at the boundary. -/
theorem rsa_link_binds :
    fitsLink ⟨"exact", 100632000, 1⟩ cxClock 100632 = true
    ∧ fitsLink ⟨"short", 100631999, 1⟩ cxClock 100632 = false := by
  refine ⟨by decide, by decide⟩

/-! ## §5. THE GATE. -/

#verify_clean peak_exceeds_steady
#verify_clean admitLinked_decoded
#verify_clean admitted_implies_link
#verify_clean average_sized_link_fails_at_peak
#verify_clean peak_sized_link_passes
#verify_clean slower_clock_is_easier
#verify_clean faster_clock_refuses_what_slower_admits
#verify_clean rsa_peak_rate
#verify_clean rsa_link_requirement
#verify_clean rsa_link_binds

end FormalRV.QEC.Semantics.BW
