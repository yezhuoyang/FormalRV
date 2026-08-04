/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.ForallCertificates
  ────────────────────────────────────────────────────────────
  ★★★★★ THE TRANSPORT — carrying `Forall.lean`'s ∀-width keystone weld through `Keystone.lean`'s
  generic transports, to a PROGRAM-LEVEL certificate that holds at EVERY width.

  `Instances.lean` does this at ONE width (`bits = 3, p = 5`), because its weld is a `decide`.
  `Forall.lean` §15 replaced that weld with a ∀-width one.  This module is the composition.

  ## Why the program family here uses LITERALS, and what that costs

  `Weld env aenv Pre prog egate := ∀ c, Pre c → eflat (toEGate env aenv (prog c)) = eflat (egate c)`
  fixes ONE `env` for all configurations.  `Forall.lean` §15 states its weld at
  `[("bits", bits), ("p", p), ("cb", 0)]` — an environment that VARIES with the width — so it
  cannot be used at `Weld` directly.  The repair is to push the width into the syntax: `kProgX`
  builds the keystone with `GExpr.lit` in place of `GExpr.var`, so the environment is `[]` for
  every configuration.

  ⚠ THE PRICE, stated because it is the reason this module stops where it does.  With `.lit bits`
  the program term contains a Nat VARIABLE, so `DecidableEq Circ` — which `mzPeep?` invokes to
  recognise `b = Circ.cif c (Circ.X q)` — is STUCK.  `Circ.mz` therefore lowers by
  `CircEGateBridge.toEGate_mz` rather than by `rfl` (that part is handled below), but
  `mzFragment (kProgX bits p) = true` is NOT provable by `decide`/`rfl` at ∀ width, whereas
  `Instances.prog35_fragment` gets it free by substituting numerals first.

  Consequently this module delivers the ONE certificate that needs no fragment hypothesis — the
  T-count — unconditionally at every width.  `Keystone.tcount_of_weld` is precisely the transport
  that takes the weld and nothing else; the other four (`functionalCorrect_of_weld`,
  `returnsZero_of_weld`, `resetSafe_of_weld`, `restoresBorrowed_of_weld`) each additionally need
  `hfrag`, and they are waiting on a compositional `mzOnly` proof — see the closing note.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Forall
import FormalRV.Shor.ProgramAdapters.Gidney2025.Instances

namespace FormalRV.Shor.ProgramAdapters.Gidney2025Keystone

open FormalRV.Contract
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircEGateBridge (toEGate toEGate_mz)
open FormalRV.Shor.ProgramAdapters.EGateFlatten (eflat)
open FormalRV.Shor.ProgramAdapters.Gidney2025Forall
open FormalRV.Arithmetic.ModAddReg
open FormalRV.Arithmetic.ModAddReg.Gidney

set_option autoImplicit false

/-! ## §1. The keystone as a closed program, one per width -/

/-- The keystone mirror with the width and modulus pushed into the SYNTAX, so that a single
environment (`[]`) serves every configuration — which is what `Weld` requires. -/
def kProgX (bits p : Nat) : Circ := kBodyX (.lit bits) (.lit p)

theorem kProgX_noCall (bits p : Nat) : (kProgX bits p).hasCall = false := rfl

/-- **THE ∀-WIDTH WELD, in `Weld`-ready form.**  Same content as `Forall.eflat_kBodyX_object`; the
only difference is that the width now lives in the term rather than in the environment.

⚠ The one proof step that changes: with `.lit bits` the trailing `Circ.mz`'s `GExpr` contains a Nat
variable, so the `mzPeep?` recogniser no longer reduces and the lowering must go through
`toEGate_mz`.  In `Forall` §15 the same `rfl` sufficed because the environment carried the width
and the `GExpr`s were closed. -/
theorem eflat_kProgX (bits p : Nat) (hb : 1 ≤ bits) (aenv : ArrEnv) :
    eflat (toEGate [] aenv (kProgX bits p))
      = eflat (FormalRV.Arithmetic.ModularAdder.GidneyModAddReg.gidneyModAddRegMeasured bits p) := by
  show eflat (toEGate [] aenv (admBodyX _))
      ++ (eflat (toEGate [] aenv (mzBodyAt _ _ _))
        ++ (eflat (toEGate [] aenv (Circ.CX _ _))
          ++ (eflat (toEGate [] aenv (cAddPBodyX _ _ _))
            ++ eflat (toEGate [] aenv (Circ.mz _))))) = _
  rw [eflat_admBodyX_object _ aenv (.add (.lit bits) (.lit 1)) (bits + 1)
        (by omega) rfl (fun _ => rfl),
      eflat_mzBodyAt _ aenv (.add (.lit bits) (.lit 1)) (.lit 0) (.lit 3) (bits + 1) 0 3
        rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
      mzCells_eq_mzList,
      eflat_cAddPBodyX_object _ aenv (.add (.lit bits) (.lit 1)) (.lit p)
        (.add (.mul (.lit 3) (.add (.lit bits) (.lit 1))) (.lit 2))
        (bits + 1) p (3 * (bits + 1) + 2)
        (by omega) rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
      toEGate_mz]
  show _ = eflat (EGate.seq (EGate.seq (EGate.seq _ _) _) (EGate.seq _ _))
  simp only [eflat, List.append_assoc]
  rfl

/-! ## §2. The weld at the `Contract` layer -/

/-- The program family, indexed by a `Config`. -/
def progF (c : Config) : Circ := kProgX c.spec.bits c.spec.modulus

/-- **THE ∀-WIDTH WELD.**  No concrete width anywhere — contrast `Instances.weld35`, which is
`weld_3_5` and holds at exactly one setting. -/
theorem weldF : Weld [] arrsW Config.Pre progF gidneyImpl.gate := by
  intro c hpre
  show eflat (toEGate [] arrsW (kProgX c.spec.bits c.spec.modulus))
      = eflat (FormalRV.Arithmetic.ModularAdder.GidneyModAddReg.gidneyModAddRegMeasured
          c.spec.bits c.spec.modulus)
  exact eflat_kProgX c.spec.bits c.spec.modulus (Gidney.Pre.bits hpre) arrsW

/-! ## §3. ★★★ THE PROGRAM-LEVEL CERTIFICATE, AT EVERY WIDTH

`tcount_of_weld` is the transport that needs the weld and NOTHING else — no fragment condition, no
interpretation, no state precondition.  Resource is a property of the emitted term, not of its
action, and that is exactly why this one generalises for free. -/

/-- **★★★★★ THE PROGRAM'S T-COUNT AT EVERY WIDTH** — `14·(bits + 1)`.

Compare `Instances.prog_tcount`, which says `= 56` and holds only at `bits = 3`.  Both the weld
(`weldF`) and the cost (`Gidney.gidney_tcount`) are ∀-width, and the transport is generic, so
nothing here is proved twice. -/
theorem prog_tcount_forall (c : Config) (h : Config.Pre c) :
    EGate.tcount (toEGate [] arrsW (progF c)) = 14 * (c.spec.bits + 1) := by
  rw [tcount_of_weld weldF c h]
  obtain ⟨n, hn⟩ : ∃ n, c.spec.bits = n + 1 :=
    ⟨c.spec.bits - 1, by have := Gidney.Pre.bits h; omega⟩
  show EGate.tcount (FormalRV.Arithmetic.ModularAdder.GidneyModAddReg.gidneyModAddRegMeasured
    c.spec.bits c.spec.modulus) = _
  rw [hn]
  exact Gidney.gidney_tcount n c.spec.modulus

/-- ★ Sanity: at the width `Instances.lean` pins, the ∀-width count agrees with its `decide`d one
(`14 · 4 = 56`).  A guard against an off-by-one in the `bits + 1`. -/
theorem prog_tcount_forall_agrees (c : Config) (h : Config.Pre c) (hb : c.spec.bits = 3) :
    EGate.tcount (toEGate [] arrsW (progF c)) = 56 := by
  rw [prog_tcount_forall c h, hb]

/-! ## §4. What is left, and precisely why

The other four transports (`functionalCorrect_of_weld`, `returnsZero_of_weld`, `resetSafe_of_weld`,
`restoresBorrowed_of_weld`) each need `hfrag : ∀ c, Pre c → mzFragment (prog c) = true`.

`mzFragment = basisDefined && mzOnly && ctrlFree`.  Two of the three are structural recursions that
never inspect a `GExpr`, so they reduce at ∀ width.  `mzOnly` is the obstruction: its `seq` arm
consults `mzPeep?`, which decides `b = Circ.cif c (Circ.X q)` using `DecidableEq Circ` — and with
`.lit bits` for a VARIABLE `bits` that decision is stuck.

★ This is NOT a dead end, and the ingredient already exists: `CircEGateBridge.mzOnly_mzPeepOf`
proves `mzOnly (mzPeepOf q c) = true` without deciding anything, and `mz_eq_mzPeepOf` says
`Circ.mz q` IS that peephole.  Every OTHER `seq` in `kProgX` has a `forRange`/`CX` on the left, so
`mzPeep?` returns `none` by constructor mismatch with no equality test at all.  A compositional
`mzOnly (kProgX bits p) = true` is therefore a structural induction over the five blocks, using the
lemma at each `Circ.mz` and reduction everywhere else — the same shape as the peephole analysis in
`Forall` §7.  It is the single remaining step before all five certificates are ∀-width.
-/

end FormalRV.Shor.ProgramAdapters.Gidney2025Keystone

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.kProgX_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.eflat_kProgX
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.weldF
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.prog_tcount_forall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.prog_tcount_forall_agrees
