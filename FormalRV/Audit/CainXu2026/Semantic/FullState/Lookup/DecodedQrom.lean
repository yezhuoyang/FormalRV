import FormalRV.Audit.CainXu2026.Semantic.FullState.Lookup.Unlookup
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.Positions

/-!
# Decoded lookup: `decodedQROMSegCoh`'s parsed row and its action

This module states the parsed row of `decodedQROMSegCoh`, Cain–Xu's decoded lookup. It defines the
row's input and output words (`dqPreN`, `dqQN`), the geometry `DQGeom` read from the parsed
`requires` (one field per conjunct, in source order), the row's expressions and their values
(`dqBandE_value`, `dqTopE_value`, `dqPreE_value`, `dqQE_value`), and proves the `requires` in both
directions (`dq_geom`, `dq_req`) and the row's marginal action read from the row alone
(`dqx_rowAction`): on words with the flag and copy band and the records clear, the entry is XORed
into the positions.
-/

set_option autoImplicit false

/-! ## `decodedQROMSegCoh`: the parsed row and its action

The decoded lookup XORs the table entry of the address into the position wires, under the
control, like GE2021's unary lookup; what differs is its work band. The unary lookup borrows `d`
ancilla wires; the decoded one needs the `2^(d+1) - 1` flag and copy wires at `fBase` clear and
leaves them clear, and its `requires` keep the address, the control and the positions off that
band.

This module reads the parsed row: the `requires` decoded and encoded (`dq_geom`, `dq_req`), the
words of the `assumes` and the `ensures` (`dqPreN`, `dqQN`), and the row's marginal action
(`dqx_rowAction`). The row itself is proved in `DecodedQromRow.lean` (`dq_parsedCall`); the
lookup-add step `cxLaRunwayAt` reads it through `dqx_rowAction` in `LookupAdd.lean`. -/

namespace FormalRV.Audit.CainXu2026.CxDQ

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.DefCongr
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open FormalRV.Audit.GidneyEkera2021.FullState (newDefs posWire_valueN posXor_value new_setReg_lookup
  new_getReg_lookup new_bit_lookup)
open FormalRV.Audit.SharedGadgets.FullState (uqHI uqPosW)
open FormalRV.Audit.CainXu2026.CxFixup (pfDefs pf_agree pf_closed)
open FormalRV.QParamSpec.GenvCongr (block_defEnv_congr)
open Matrix

qparmspec_def sDQx from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "decodedQROMSegCoh"

/-! ### The words and the geometry -/

/-- the lookup's input: the flag and copy band and the records clear -/
def dqPreN (fB cb d z : Nat) : Nat :=
  setRegN (setRegN z fB (2 ^ (d + 1) - 1) 0) cb (2 ^ d - 1) 0

/-- the lookup's output, records aside: the entry XORed into the position wires under control,
the flag and copy band clear -/
def dqQN (W pb ps sl ss ab fB ctl base tOff d : Nat) (T : Nat → Nat) (z : Nat) : Nat :=
  posXorN pb ps sl ss (setRegN z fB (2 ^ (d + 1) - 1) 0)
    (bitN z ctl * T (tOff + base + getRegN z ab d)) W

/-- the parsed `requires`, as numbers: one field per conjunct, in source order -/
structure DQGeom (dim W pb ps sl ss d ab fB ctl cb : Nat) : Prop where
  hW : 0 < W
  hsl : 0 < sl
  hps : 0 < ps
  haf : ab + d ≤ fB ∨ fB + 2 ^ (d + 1) - 1 ≤ ab
  hcf : ctl < fB ∨ fB + 2 ^ (d + 1) - 1 ≤ ctl
  hca : ctl < ab ∨ ab + d ≤ ctl
  hac : ab + d ≤ cb
  hfc : fB + 2 ^ (d + 1) - 1 ≤ cb
  hcc : ctl < cb
  hinj : PosInj pb ps sl ss W
  hadr : ∀ m, m < W → ∀ j, j < d → posWireN pb ps sl ss m ≠ ab + j
  hfl : ∀ m, m < W → ∀ j, j < 2 ^ (d + 1) - 1 → posWireN pb ps sl ss m ≠ fB + j
  hctl : ∀ m, m < W → posWireN pb ps sl ss m ≠ ctl
  hcb : ∀ m, m < W → posWireN pb ps sl ss m < cb
  hcbd : cb + 2 ^ d - 1 ≤ dim

/-! ### The parsed row -/

/-- `2^(d+1) - 1`, the width of the flag and copy band -/
def dqBandE : SExpr := ((SExpr.lit 2).pow ((SExpr.var "d").add (.lit 1))).sub (.lit 1)

/-- `fBase + 2^(d+1) - 1`, the end of that band -/
def dqTopE : SExpr :=
  ((SExpr.var "fBase").add ((SExpr.lit 2).pow ((SExpr.var "d").add (.lit 1)))).sub (.lit 1)

def dqPreE : SExpr :=
  .app "setReg" [.app "setReg" [.var "z", .var "fBase", dqBandE, .lit 0], .var "cb",
    ((SExpr.lit 2).pow (.var "d")).sub (.lit 1), .lit 0]

def dqQE : SExpr :=
  .app "posXor" [.var "W", .app "setReg" [.var "z", .var "fBase", dqBandE, .lit 0],
    .var "posBase", .var "posStride", .var "segLen", .var "segStride",
    (SExpr.app "bit" [.var "z", .var "ctrlIdx"]).mul (.idx "T" (((SExpr.var "tOff").add
      (.var "base")).add (.app "getReg" [.var "z", .var "addrBase", .var "d"])))]

def dqReqE : SProp' :=
  (SProp'.cmp .lt (.lit 0) (.var "W")).and ((SProp'.cmp .lt (.lit 0) (.var "segLen")).and
  ((SProp'.cmp .lt (.lit 0) (.var "posStride")).and
  (((SProp'.cmp .le ((SExpr.var "addrBase").add (.var "d")) (.var "fBase")).or
    (SProp'.cmp .le dqTopE (.var "addrBase"))).and
  (((SProp'.cmp .lt (.var "ctrlIdx") (.var "fBase")).or
    (SProp'.cmp .le dqTopE (.var "ctrlIdx"))).and
  (((SProp'.cmp .lt (.var "ctrlIdx") (.var "addrBase")).or
    (SProp'.cmp .le ((SExpr.var "addrBase").add (.var "d")) (.var "ctrlIdx"))).and
  ((SProp'.cmp .le ((SExpr.var "addrBase").add (.var "d")) (.var "cb")).and
  ((SProp'.cmp .le dqTopE (.var "cb")).and
  ((SProp'.cmp .lt (.var "ctrlIdx") (.var "cb")).and
  ((SProp'.allLt "m" (.var "W") (SProp'.allLt "n" (.var "W")
    ((SProp'.cmp .ne (.var "m") (.var "n")).imp (SProp'.cmp .ne (uqPosW "m") (uqPosW "n"))))).and
  ((SProp'.allLt "m" (.var "W") (SProp'.allLt "j" (.var "d")
    (SProp'.cmp .ne (uqPosW "m") ((SExpr.var "addrBase").add (.var "j"))))).and
  ((SProp'.allLt "m" (.var "W") (SProp'.allLt "j" dqBandE
    (SProp'.cmp .ne (uqPosW "m") ((SExpr.var "fBase").add (.var "j"))))).and
  ((SProp'.allLt "m" (.var "W") (SProp'.cmp .ne (uqPosW "m") (.var "ctrlIdx"))).and
  ((SProp'.allLt "m" (.var "W") (SProp'.cmp .lt (uqPosW "m") (.var "cb"))).and
  (SProp'.cmp .le uqHI (.var "dim")))))))))))))))

theorem dq_binders : sDQx.binders = [("α", none)] := rfl
theorem dq_assumes : sDQx.assumes = some { ket := fullKet dqPreE } := rfl
theorem dq_ensures : sDQx.ensures = some { ket := gapKet (.var "cb") uqHI dqQE } := rfl
theorem dq_requires : sDQx.requires = dqReqE := rfl

abbrev dqBinds (dim d W ab fB pb ps sl ss ctl base tOff cb : Nat) : List (String × Nat) :=
  [("dim", dim), ("d", d), ("W", W), ("addrBase", ab), ("fBase", fB), ("posBase", pb),
    ("posStride", ps), ("segLen", sl), ("segStride", ss), ("ctrlIdx", ctl), ("base", base),
    ("tOff", tOff), ("cb", cb)]

/-! ### The values of the row's words -/

section Values

variable {dim d W ab fB pb ps sl ss ctl base tOff cb : Nat}

theorem dqBandE_value (fu : Nat) (cc : Ctx)
    (h : Binds cc (dqBinds dim d W ab fB pb ps sl ss ctl base tOff cb)) :
    SExpr.evalF newDefs fu cc dqBandE = ((2 ^ (d + 1) - 1 : Nat) : ℂ) :=
  valN_sub _ _ _ _ _ (2 ^ (d + 1)) 1 (valN_pow _ _ _ _ _ 2 (d + 1) (evalF_lit_any _ _ _ _)
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (h.get "d" d)) (evalF_lit_any _ _ _ _)))
    (evalF_lit_any _ _ _ _) Nat.one_le_two_pow

theorem dqTopE_value (fu : Nat) (cc : Ctx)
    (h : Binds cc (dqBinds dim d W ab fB pb ps sl ss ctl base tOff cb)) :
    SExpr.evalF newDefs fu cc dqTopE = ((fB + 2 ^ (d + 1) - 1 : Nat) : ℂ) :=
  valN_sub _ _ _ _ _ (fB + 2 ^ (d + 1)) 1 (evalF_add_nat _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ (h.get "fBase" fB)) (valN_pow _ _ _ _ _ 2 (d + 1) (evalF_lit_any _ _ _ _)
        (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (h.get "d" d)) (evalF_lit_any _ _ _ _))))
    (evalF_lit_any _ _ _ _) (by have := Nat.one_le_two_pow (n := d + 1); omega)

theorem dqHI_value (fu : Nat) (cc : Ctx)
    (h : Binds cc (dqBinds dim d W ab fB pb ps sl ss ctl base tOff cb)) :
    SExpr.evalF newDefs fu cc uqHI = ((cb + 2 ^ d - 1 : Nat) : ℂ) :=
  valN_sub _ _ _ _ _ (cb + 2 ^ d) 1 (evalF_add_nat _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ (h.get "cb" cb)) (valN_pow _ _ _ _ _ 2 d (evalF_lit_any _ _ _ _)
        (valN_var _ _ _ _ _ (h.get "d" d))))
    (evalF_lit_any _ _ _ _) (by have := Nat.one_le_two_pow (n := d); omega)

theorem dqPreE_value (F : Nat) (cc : Ctx) {z : Nat}
    (h : Binds cc (dqBinds dim d W ab fB pb ps sl ss ctl base tOff cb))
    (hz : cc.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 2) cc dqPreE = (dqPreN fB cb d z : ℂ) := by
  have v := fun (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu cc s x hs
  exact setReg_value newDefs new_setReg_lookup (F + 1) cc _ _ _ _ _ cb (2 ^ d - 1) 0
    (setReg_value newDefs new_setReg_lookup F cc _ _ _ _ z fB (2 ^ (d + 1) - 1) 0 (v _ _ hz _)
      (v _ _ (h.get "fBase" fB) _) (dqBandE_value _ cc h) (evalF_lit_any _ _ _ _))
    (v _ _ (h.get "cb" cb) _)
    (valN_sub _ _ _ _ _ (2 ^ d) 1 (valN_pow _ _ _ _ _ 2 d (evalF_lit_any _ _ _ _)
      (v _ _ (h.get "d" d) _)) (evalF_lit_any _ _ _ _) Nat.one_le_two_pow)
    (evalF_lit_any _ _ _ _)

theorem dqQE_value (F : Nat) (cc : Ctx) {z : Nat} {T : Nat → Nat}
    (h : Binds cc (dqBinds dim d W ab fB pb ps sl ss ctl base tOff cb))
    (harrT : ∀ j, cc.lookupArr "T" j = ((T j : Nat) : ℂ))
    (hz : cc.lookupVar "z" = (z : ℂ)) (hsl : 0 < sl) :
    SExpr.evalF newDefs (F + 2 * W + 2) cc dqQE =
      (dqQN W pb ps sl ss ab fB ctl base tOff d T z : ℂ) := by
  have v := fun (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu cc s x hs
  have hT : SExpr.evalF newDefs (F + 2 * W + 1) cc (.idx "T" (((SExpr.var "tOff").add
      (.var "base")).add (.app "getReg" [.var "z", .var "addrBase", .var "d"]))) =
      ((T (tOff + base + getRegN z ab d) : Nat) : ℂ) := by
    rw [evalF_idx_any, valN_toN (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (v _ _ (h.get "tOff" tOff) _) (v _ _ (h.get "base" base) _))
      (getReg_value newDefs new_getReg_lookup (F + 2 * W) cc _ _ _ z ab d (v _ _ hz _)
        (v _ _ (h.get "addrBase" ab) _) (v _ _ (h.get "d" d) _)))]
    exact harrT _
  exact posXor_value pb ps sl ss _ _ hsl W F cc _ _ _ _ _ _ _ (v _ _ (h.get "W" W) _)
    (setReg_value newDefs new_setReg_lookup (F + 2 * W) cc _ _ _ _ z fB (2 ^ (d + 1) - 1) 0
      (v _ _ hz _) (v _ _ (h.get "fBase" fB) _) (dqBandE_value _ cc h) (evalF_lit_any _ _ _ _))
    (v _ _ (h.get "posBase" pb) _) (v _ _ (h.get "posStride" ps) _)
    (v _ _ (h.get "segLen" sl) _) (v _ _ (h.get "segStride" ss) _)
    (evalF_mul_nat _ _ _ _ _ _ _ (bit_value_gen newDefs new_bit_lookup (F + 2 * W) cc _ _ z ctl
      (v _ _ hz _) (v _ _ (h.get "ctrlIdx" ctl) _)) hT)

/-- a position wire's value, at any context binding the row's parameters -/
theorem dq_pos (F : Nat) (c' : Ctx) (m : String) (i : Nat) (hsl : 0 < sl)
    (hc' : Binds c' (dqBinds dim d W ab fB pb ps sl ss ctl base tOff cb))
    (hm : c'.lookupVar m = (i : ℂ)) :
    SExpr.evalF newDefs (F + 1) c' (uqPosW m) = (posWireN pb ps sl ss i : ℂ) :=
  posWire_valueN F c' _ _ _ _ _ pb ps sl ss i hsl
    (valN_var _ _ _ _ _ (hc'.get "posBase" pb)) (valN_var _ _ _ _ _ (hc'.get "posStride" ps))
    (valN_var _ _ _ _ _ (hc'.get "segLen" sl)) (valN_var _ _ _ _ _ (hc'.get "segStride" ss))
    (valN_var _ _ _ _ _ hm)

/-- the quantifiers' binders are none of the row's parameters -/
theorem dq_bind (c' : Ctx) (s : String)
    (hc' : Binds c' (dqBinds dim d W ab fB pb ps sl ss ctl base tOff cb))
    (hs : s ∈ ["m", "n", "j"]) (x : ℂ) :
    Binds (c'.withVar s x) (dqBinds dim d W ab fB pb ps sl ss ctl base tOff cb) := by
  refine hc'.bind s (fun p hp he ↦ ?_) x
  simp only [dqBinds, List.mem_cons, List.not_mem_nil, or_false] at hp hs
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hs with rfl | rfl | rfl <;> simp_all

/-! ### The requires, both ways -/

theorem dq_geom (F : Nat) (c : Ctx)
    (hc : Binds c (dqBinds dim d W ab fB pb ps sl ss ctl base tOff cb))
    (hr : SProp'.holds newDefs (F + 1) c dqReqE) :
    DQGeom dim W pb ps sl ss d ab fB ctl cb := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hr
  have v := fun (c' : Ctx) (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c' s x hs
  have hsl := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "segLen" sl) _) h2
  have hW : toN (SExpr.evalF newDefs (F + 1) c (.var "W")) = W :=
    valN_toN (v _ _ _ (hc.get "W" W) _)
  have vad := evalF_add_nat newDefs (F + 1) c _ _ _ _ (v _ _ _ (hc.get "addrBase" ab) _)
    (v _ _ _ (hc.get "d" d) _)
  refine ⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "W" W) _) h1, hsl,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "posStride" ps) _) h3,
    h4.imp (le_of_holds _ _ _ _ _ _ _ vad (v _ _ _ (hc.get "fBase" fB) _))
      (le_of_holds _ _ _ _ _ _ _ (dqTopE_value _ c hc) (v _ _ _ (hc.get "addrBase" ab) _)),
    h5.imp (lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrlIdx" ctl) _)
        (v _ _ _ (hc.get "fBase" fB) _))
      (le_of_holds _ _ _ _ _ _ _ (dqTopE_value _ c hc) (v _ _ _ (hc.get "ctrlIdx" ctl) _)),
    h6.imp (lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrlIdx" ctl) _)
        (v _ _ _ (hc.get "addrBase" ab) _))
      (le_of_holds _ _ _ _ _ _ _ vad (v _ _ _ (hc.get "ctrlIdx" ctl) _)),
    le_of_holds _ _ _ _ _ _ _ vad (v _ _ _ (hc.get "cb" cb) _) h7,
    le_of_holds _ _ _ _ _ _ _ (dqTopE_value _ c hc) (v _ _ _ (hc.get "cb" cb) _) h8,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrlIdx" ctl) _) (v _ _ _ (hc.get "cb" cb) _) h9,
    ?_, ?_, ?_, ?_, ?_,
    le_of_holds _ _ _ _ _ _ _ (dqHI_value _ c hc) (v _ _ _ (hc.get "dim" dim) _) h15⟩
  · intro i j hi hj hij
    have hcm := dq_bind _ "m" hc (by simp) (i : ℂ)
    have hcn := dq_bind _ "n" hcm (by simp) (j : ℂ)
    have hm : ((c.withVar "m" (i : ℂ)).withVar "n" (j : ℂ)).lookupVar "m" = (i : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    have hn : ((c.withVar "m" (i : ℂ)).withVar "n" (j : ℂ)).lookupVar "n" = (j : ℂ) :=
      lookupVar_withVar_shadows _ _ _
    have h := h10 i (by rw [hW]; exact hi) j
      (by rw [valN_toN (v _ _ _ (hcm.get "W" W) _)]; exact hj)
      (holds_ne _ _ _ _ _ _ _ (v _ _ _ hm _) (v _ _ _ hn _) hij)
    exact ne_of_holds _ _ _ _ _ _ _ (dq_pos F _ "m" i hsl hcn hm) (dq_pos F _ "n" j hsl hcn hn) h
  · intro m hm j hj
    have hcm := dq_bind _ "m" hc (by simp) (m : ℂ)
    have hcj := dq_bind _ "j" hcm (by simp) (j : ℂ)
    have hmv : ((c.withVar "m" (m : ℂ)).withVar "j" (j : ℂ)).lookupVar "m" = (m : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    have h := h11 m (by rw [hW]; exact hm) j
      (by rw [valN_toN (v _ _ _ (hcm.get "d" d) _)]; exact hj)
    exact ne_of_holds _ _ _ _ _ _ _ (dq_pos F _ "m" m hsl hcj hmv)
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hcj.get "addrBase" ab) _)
      (v _ _ _ (lookupVar_withVar_shadows _ _ _) _)) h
  · intro m hm j hj
    have hcm := dq_bind _ "m" hc (by simp) (m : ℂ)
    have hcj := dq_bind _ "j" hcm (by simp) (j : ℂ)
    have hmv : ((c.withVar "m" (m : ℂ)).withVar "j" (j : ℂ)).lookupVar "m" = (m : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    have h := h12 m (by rw [hW]; exact hm) j
      (by rw [valN_toN (dqBandE_value _ _ hcm)]; exact hj)
    exact ne_of_holds _ _ _ _ _ _ _ (dq_pos F _ "m" m hsl hcj hmv)
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hcj.get "fBase" fB) _)
      (v _ _ _ (lookupVar_withVar_shadows _ _ _) _)) h
  · intro m hm
    have hcm := dq_bind _ "m" hc (by simp) (m : ℂ)
    exact ne_of_holds _ _ _ _ _ _ _ (dq_pos F _ "m" m hsl hcm (lookupVar_withVar_shadows _ _ _))
      (v _ _ _ (hcm.get "ctrlIdx" ctl) _) (h13 m (by rw [hW]; exact hm))
  · intro m hm
    have hcm := dq_bind _ "m" hc (by simp) (m : ℂ)
    exact lt_of_holds _ _ _ _ _ _ _ (dq_pos F _ "m" m hsl hcm (lookupVar_withVar_shadows _ _ _))
      (v _ _ _ (hcm.get "cb" cb) _) (h14 m (by rw [hW]; exact hm))

theorem dq_req (F : Nat) (c : Ctx)
    (hc : Binds c (dqBinds dim d W ab fB pb ps sl ss ctl base tOff cb))
    (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) :
    SProp'.holds newDefs (F + 1) c dqReqE := by
  have v := fun (c' : Ctx) (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c' s x hs
  have hW : toN (SExpr.evalF newDefs (F + 1) c (.var "W")) = W :=
    valN_toN (v _ _ _ (hc.get "W" W) _)
  have vad := evalF_add_nat newDefs (F + 1) c _ _ _ _ (v _ _ _ (hc.get "addrBase" ab) _)
    (v _ _ _ (hc.get "d" d) _)
  refine ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "W" W) _) G.hW,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "segLen" sl) _) G.hsl,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "posStride" ps) _) G.hps,
    G.haf.imp (holds_le _ _ _ _ _ _ _ vad (v _ _ _ (hc.get "fBase" fB) _))
      (holds_le _ _ _ _ _ _ _ (dqTopE_value _ c hc) (v _ _ _ (hc.get "addrBase" ab) _)),
    G.hcf.imp (holds_lt _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrlIdx" ctl) _)
        (v _ _ _ (hc.get "fBase" fB) _))
      (holds_le _ _ _ _ _ _ _ (dqTopE_value _ c hc) (v _ _ _ (hc.get "ctrlIdx" ctl) _)),
    G.hca.imp (holds_lt _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrlIdx" ctl) _)
        (v _ _ _ (hc.get "addrBase" ab) _))
      (holds_le _ _ _ _ _ _ _ vad (v _ _ _ (hc.get "ctrlIdx" ctl) _)),
    holds_le _ _ _ _ _ _ _ vad (v _ _ _ (hc.get "cb" cb) _) G.hac,
    holds_le _ _ _ _ _ _ _ (dqTopE_value _ c hc) (v _ _ _ (hc.get "cb" cb) _) G.hfc,
    holds_lt _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrlIdx" ctl) _) (v _ _ _ (hc.get "cb" cb) _) G.hcc,
    ?_, ?_, ?_, ?_, ?_,
    holds_le _ _ _ _ _ _ _ (dqHI_value _ c hc) (v _ _ _ (hc.get "dim" dim) _) G.hcbd⟩
  · intro i hi j hj hij
    rw [hW] at hi
    have hcm := dq_bind _ "m" hc (by simp) (i : ℂ)
    rw [valN_toN (v _ _ _ (hcm.get "W" W) _)] at hj
    have hcn := dq_bind _ "n" hcm (by simp) (j : ℂ)
    have hm : ((c.withVar "m" (i : ℂ)).withVar "n" (j : ℂ)).lookupVar "m" = (i : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    have hn : ((c.withVar "m" (i : ℂ)).withVar "n" (j : ℂ)).lookupVar "n" = (j : ℂ) :=
      lookupVar_withVar_shadows _ _ _
    exact holds_ne _ _ _ _ _ _ _ (dq_pos F _ "m" i G.hsl hcn hm) (dq_pos F _ "n" j G.hsl hcn hn)
      (G.hinj i j hi hj (ne_of_holds _ _ _ _ _ _ _ (v _ _ _ hm _) (v _ _ _ hn _) hij))
  · intro m hm j hj
    rw [hW] at hm
    have hcm := dq_bind _ "m" hc (by simp) (m : ℂ)
    rw [valN_toN (v _ _ _ (hcm.get "d" d) _)] at hj
    have hcj := dq_bind _ "j" hcm (by simp) (j : ℂ)
    have hmv : ((c.withVar "m" (m : ℂ)).withVar "j" (j : ℂ)).lookupVar "m" = (m : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    exact holds_ne _ _ _ _ _ _ _ (dq_pos F _ "m" m G.hsl hcj hmv)
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hcj.get "addrBase" ab) _)
      (v _ _ _ (lookupVar_withVar_shadows _ _ _) _)) (G.hadr m hm j hj)
  · intro m hm j hj
    rw [hW] at hm
    have hcm := dq_bind _ "m" hc (by simp) (m : ℂ)
    rw [valN_toN (dqBandE_value _ _ hcm)] at hj
    have hcj := dq_bind _ "j" hcm (by simp) (j : ℂ)
    have hmv : ((c.withVar "m" (m : ℂ)).withVar "j" (j : ℂ)).lookupVar "m" = (m : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    exact holds_ne _ _ _ _ _ _ _ (dq_pos F _ "m" m G.hsl hcj hmv)
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hcj.get "fBase" fB) _)
      (v _ _ _ (lookupVar_withVar_shadows _ _ _) _)) (G.hfl m hm j hj)
  · intro m hm
    rw [hW] at hm
    have hcm := dq_bind _ "m" hc (by simp) (m : ℂ)
    exact holds_ne _ _ _ _ _ _ _ (dq_pos F _ "m" m G.hsl hcm (lookupVar_withVar_shadows _ _ _))
      (v _ _ _ (hcm.get "ctrlIdx" ctl) _) (G.hctl m hm)
  · intro m hm
    rw [hW] at hm
    have hcm := dq_bind _ "m" hc (by simp) (m : ℂ)
    exact holds_lt _ _ _ _ _ _ _ (dq_pos F _ "m" m G.hsl hcm (lookupVar_withVar_shadows _ _ _))
      (v _ _ _ (hcm.get "cb" cb) _) (G.hcb m hm)

end Values

/-! ### The row's action -/

/-- the row's marginal action, read from the row alone: on words with the flag and copy band
and the records clear, the entry is XORed into the positions and the records are forgotten -/
theorem dqx_rowAction (F dim d W ab fB pb ps sl ss ctl base tOff cb : Nat) (T : Nat → Nat)
    (c : Ctx) (hc : Binds c (dqBinds dim d W ab fB pb ps sl ss ctl base tOff cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (G : DQGeom dim W pb ps sl ss d ab fB ctl cb)
    (C : BaseCom dim) (hrow : Block sDQx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs
    (F + 2 * W + 2) c dim C) :
    MargAction C (dqPreN fB cb d) (restWires dim (gapWires dim cb (cb + 2 ^ d - 1)))
      (fun z ↦ setRegN (dqQN W pb ps sl ss ab fB ctl base tOff d T z) cb
        (cb + 2 ^ d - 1 - cb) 0) := by
  have hx := fun g z ↦ hc.word (by simp) g z
  exact margAction_of_gapBlock sDQx newDefs (F + 2 * W + 2) dim c C dqPreE (.var "cb") uqHI
    dqQE (dqPreN fB cb d) (dqQN W pb ps sl ss ab fB ctl base tOff d T) cb
    (cb + 2 ^ d - 1) dq_binders dq_assumes dq_ensures (hc.get "dim" dim)
    (by have := Nat.one_le_two_pow (n := d); omega) G.hcbd
    (fun g _ z ↦ dqPreE_value (F + 2 * W) _ (hx g z) (wordVar c g z))
    (fun g _ z ↦ dqQE_value F _ (hx g z) harrT (wordVar c g z) G.hsl)
    (fun g _ z ↦ valN_var _ _ _ _ _ ((hx g z).get "cb" cb))
    (fun g _ z ↦ dqHI_value _ _ (hx g z))
    (fun g ↦ dq_requires ▸ dq_req (F + 2 * W + 1) _ (hc.amp g) G)
    ((block_defEnv_congr GidneyEkera2021.FullState.newDefs
      FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs
      pfDefs pf_agree pf_closed (F + 2 * W + 2) sDQx
      (by delta sDQx; simp [SpecBlock.appsOf, bindersAppsOf, Assertion.appsOf, Ket.appsOf,
        Writer.appsOf, Band.appsOf, SExpr.appsOf, pfDefs])
      (by delta sDQx; simp [SProp'.appsOf, SExpr.appsOf, pfDefs]) dim C c).mpr hrow)

#verify_clean dq_geom
#verify_clean dq_req
#verify_clean dqPreE_value
#verify_clean dqQE_value
#verify_clean dqx_rowAction

end FormalRV.Audit.CainXu2026.CxDQ
