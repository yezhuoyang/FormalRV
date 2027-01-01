import FormalRV.Compile.Passes.Desugar

/-!
# L4 — instruction selection, QPPM core → VQEC, as inference rules

Design: `docs/design/QPPM_TO_QEC_PASSES.md` §2.1, §3.2.  OCaml twin:
`compiler/lib/qppm_to_qec/lowering/lower_ir.ml` (VQEC) and
`compiler/lib/qppm_to_qec/lowering/lower_select.ml`
(single-code files; the multi-code layout path is not covered here).

VQEC keeps the control skeleton and turns every leaf into a protocol request whose data
operands are already `family[block][logical]`.  An `embed` disappears: its offset is folded
into the data base `δ`, a symbolic expression over the reserved formal `rv_database`, which a
call passes to its callee.  So selection has exactly two pieces of semantic content:

* **the operand map** — data wire `δ+e` becomes block `(δ+e)/k`, logical `(δ+e) mod k`, and
  `((δ+e)/k)·k + (δ+e) mod k = δ+e` for every `k`;
* **the placement invariant** — the source's partial placement map is the shift by `⟦δ⟧`.

`sound` proves that the VQEC semantics of the selected program equals the source semantics
(`Instrument.eval` with the canonical density algebra), at every call budget.  The source is
assumed free of the reserved name (`reservedFree`, which admission enforces for every `rv_`
name).  The loop rules carry the premise that the binder does not occur in `δ`.  This is the
capture hazard of a symbolic data base: R1 relies on hygiene renaming for it, and the rulebook
states it.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Select

open FormalRV.QParam.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument
open FormalRV.QParamQEC.Syntax (LFactor)
open FormalRV.PPM.Prog (PKind)
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.QEC.Semantics.CanonicalSurgery (sourceBranch)

/-- The data base formal a call passes to its callee (`Qec_shift.data_base_formal`). -/
def rvDatabase : String := "rv_database"

/-! ## §1. VQEC -/

inductive Operand where
  | data (f : LFactor)
  | port (slot : GExpr) (kind : PKind)
  deriving DecidableEq, Repr

/-- The gate a fused pattern implements (docs §8.11). -/
inductive FusedGate where
  | cx
  | cz
  deriving DecidableEq, Repr

/-- The optional fusion passes (docs §8.11): `fuse-cx`, `fuse-cz`, `fuse-hcxh`, `fuse-h`,
`fuse-cx-pair`. -/
inductive FuseKind where
  | cx
  | cz
  | hcxh
  | h
  | pair
  | ccz
  | toffoli
  deriving DecidableEq, Repr

/-- The pass that makes a fused gate of this kind from ppmc's seventeen-leaf pattern. -/
def FusedGate.kind : FusedGate → FuseKind
  | .cx => .cx
  | .cz => .cz

/-- The ports and records of three `|Y+⟩` quarter rotations: ports `a₀ a₁ a₂`, the
`i`-th rotation writing `r₂ᵢ r₂ᵢ₊₁`. -/
structure Trio where
  a₀ : GExpr
  a₁ : GExpr
  a₂ : GExpr
  r₀ : CSite
  r₁ : CSite
  r₂ : CSite
  r₃ : CSite
  r₄ : CSite
  r₅ : CSite
  deriving DecidableEq, Repr

def Trio.ports (h : Trio) : List GExpr := [h.a₀, h.a₁, h.a₂]

def Trio.records (h : Trio) : List CSite := [h.r₀, h.r₁, h.r₂, h.r₃, h.r₄, h.r₅]

/-- One `|T⟩` injection of ppmc's `CCZ` pattern (`fuse-ccz`, docs §8.12): the `T` port `a` with
the records `r₀` (`M(P Z_a)`) and `r₁` (`M(X_a)`), and the quarter `r₀` guards, on the port `q`
with the records `q₀ q₁`. -/
structure TUnit where
  a : GExpr
  r₀ : CSite
  r₁ : CSite
  q : GExpr
  q₀ : CSite
  q₁ : CSite
  deriving DecidableEq, Repr

def TUnit.ports (u : TUnit) : List GExpr := [u.a, u.q]

def TUnit.records (u : TUnit) : List CSite := [u.r₀, u.r₁, u.q₀, u.q₁]

/-- A negative injection's trailing quarter: its port and records. -/
structure Quart where
  a : GExpr
  r₀ : CSite
  r₁ : CSite
  deriving DecidableEq, Repr

def Quart.ports (n : Quart) : List GExpr := [n.a]

def Quart.records (n : Quart) : List CSite := [n.r₀, n.r₁]

inductive VLeaf where
  | measure (ops : List Operand) (dst : CSite)
  | prepare (species : MagicSpecies) (slot : GExpr)
  | rotate (neg : Bool) (axis : List Operand) (exp magic ancLo ancHi cLo cHi : GExpr)
  | frame (ops : List Operand)
  | condFrame (site : CSite) (ops : List Operand)
  /-- A measurement of one port factor `kind[slot]` whose block is read out destructively
  (`dead-port-read`, docs §8.10).  Its source meaning is `measure [port slot kind] dst`; only
  its layout differs.  Selection never makes one: the optional pass `readoutPass` does. -/
  | readout (slot : GExpr) (kind : PKind) (dst : CSite)
  /-- ppmc's seventeen-leaf pattern of a `CX` (or a `CZ`) on the data factors `c t`, fused
  (`fuse-cx`, `fuse-cz`, docs §8.11): three `|Y+⟩` quarter rotations on the ports `a₀ a₁ a₂`,
  writing the records `r₀ … r₅`.  Its source meaning is the seventeen leaves' (`fusedLeaves`);
  only its layout differs, the lattice-surgery gate.  Selection never makes one: the optional
  pass does. -/
  | fused (gate : FusedGate) (c t : LFactor) (a₀ a₁ a₂ : GExpr) (r₀ r₁ r₂ r₃ r₄ r₅ : CSite)
  /-- ppmc's `H_t CX(c, t) H_t`, fused (`fuse-hcxh`, docs §8.11): the forty-seven leaves of an
  `H` on the target, the `CX` pattern, and an `H` again, `t` the target's `Z` factor; `h₁ p h₂`
  are their ports and records.  Its source meaning is the leaves' (`fusedHLeaves`); its layout
  is the lattice-surgery `CZ` on `c t`. -/
  | fusedH (c t : LFactor) (h₁ p h₂ : Trio)
  /-- ppmc's `H` on the qubit of the `Z` factor `q`, fused (`fuse-h`, docs §8.11): three
  same-sign quarters on `Z_q X_q Z_q`, or on `X_q Z_q X_q` when `xFirst`, on the ports and
  records of `h`.  Its source meaning is the fifteen leaves' (`hadLeaves`); its layout is the
  `H` gadget through one logical-ancilla block. -/
  | hadamard (q : LFactor) (xFirst : Bool) (h : Trio)
  /-- ppmc's `CX(c,t) CX(c,u)` with its two `Z_c` quarters merged into one `Z_c` frame, fused
  (`fuse-cx-pair`, docs §8.11): the quarters on `Z_c X_t`, `X_t`, `Z_c X_u`, `X_u` on the ports
  and records of `p` and `a₃ r₆ r₇`.  Its source meaning is the twenty-three leaves'
  (`pairLeaves`); its layout is the lattice-surgery CNOT onto `X_t X_u`. -/
  | fusedPair (c t u : LFactor) (p : Trio) (a₃ : GExpr) (r₆ r₇ : CSite)
  /-- ppmc's `CCZ(a,b,c)`, fused (`fuse-ccz`, docs §8.12): seven `|T⟩` injections on `Z_a`,
  `Z_b`, `Z_c`, `Z_a Z_b`, `Z_a Z_c`, `Z_b Z_c` (negative) and `Z_a Z_b Z_c` (`us`), each with
  the quarter its first outcome guards, the negative ones followed by the quarters `ns`.  Its
  source meaning is the pattern's, guards included (`cczGItems`); its layout is the
  teleportation of one `|CCZ⟩`. -/
  | ccz (a b c : LFactor) (us : List TUnit) (ns : List Quart)
  /-- ppmc's `CCX(a, b, t)`, fused (`fuse-toffoli`, docs §8.12): `[Q(Z_t)] Q(X_t)`, the frame
  `Z_t`, ppmc's `CCZ(a, b, t)` on the units `us` and trailing quarters `ns`, `Q(X_t) [Q(Z_t)]`,
  the quarters on the ports and records of `pre x₁ x₂ post`, `t` the target's `Z` factor; a
  bracketed quarter is absent when a neighbouring gate absorbed it.  Its source meaning is the
  pattern's (`toffGItems`); its layout is `toffV`'s: the teleported `CCZ` with the factor `X_t`,
  and a negative quarter on `Z_t` for each absent bracket. -/
  | toffoli (a b t : LFactor) (pre : Option Quart) (x₁ : Quart) (us : List TUnit)
      (ns : List Quart) (x₂ : Quart) (post : Option Quart)
  deriving DecidableEq, Repr

/-- An item of a fused pattern: a leaf, or leaves under a guard on a record. -/
inductive GItem where
  | leaf (l : VLeaf)
  | guard (site : CSite) (ls : List VLeaf)

/-- One `|Y+⟩` injection on the axis `ops`, as ppmc writes it: prepare the port `a`, measure
`ops ⊗ Z_a` into `ra` and `X_a` into `rb`, apply the axis once per outcome, and once more when
`u`. -/
def injectLeaves (ops : List Operand) (a : GExpr) (ra rb : CSite) (u : Bool) : List VLeaf :=
  [.prepare .yState a, .measure (ops ++ [.port a .z]) ra, .measure [.port a .x] rb,
    .condFrame ra ops, .condFrame rb ops] ++ (if u then [.frame ops] else [])

/-- The leaves a fused gate stands for: the `CX` pattern injects on `Z_c X_t`, `Z_c`, `X_t`;
the `CZ` pattern on `Z_c`, `Z_t`, `Z_c Z_t`. -/
def fusedLeaves (gate : FusedGate) (c t : LFactor) (a₀ a₁ a₂ : GExpr)
    (r₀ r₁ r₂ r₃ r₄ r₅ : CSite) : List VLeaf :=
  match gate with
  | .cx => injectLeaves [.data c, .data t] a₀ r₀ r₁ false ++
      (injectLeaves [.data c] a₁ r₂ r₃ true ++ injectLeaves [.data t] a₂ r₄ r₅ true)
  | .cz => injectLeaves [.data c] a₀ r₀ r₁ true ++
      (injectLeaves [.data t] a₁ r₂ r₃ true ++ injectLeaves [.data c, .data t] a₂ r₄ r₅ false)

/-- The factor `f` read in the `X` basis. -/
def _root_.FormalRV.QParamQEC.Syntax.LFactor.asX (f : LFactor) : LFactor := { f with lkind := .x }

/-- ppmc's `H` on the qubit of the `Z` factor `t`: three same-sign quarters on `Z_t`, `X_t`,
`Z_t`. -/
def hLeaves (t : LFactor) (h : Trio) : List VLeaf :=
  injectLeaves [.data t] h.a₀ h.r₀ h.r₁ false ++
    (injectLeaves [.data t.asX] h.a₁ h.r₂ h.r₃ false ++ injectLeaves [.data t] h.a₂ h.r₄ h.r₅ false)

/-- Three same-sign quarters on the axes `p₁`, `p₂`, `p₁`. -/
def hLeavesOn (p₁ p₂ : LFactor) (h : Trio) : List VLeaf :=
  injectLeaves [.data p₁] h.a₀ h.r₀ h.r₁ false ++
    (injectLeaves [.data p₂] h.a₁ h.r₂ h.r₃ false ++ injectLeaves [.data p₁] h.a₂ h.r₄ h.r₅ false)

theorem hLeaves_eq (t : LFactor) (h : Trio) : hLeaves t h = hLeavesOn t t.asX h := rfl

/-- The leaves `hadamard q xFirst h` stands for. -/
def hadLeaves (q : LFactor) (xFirst : Bool) (h : Trio) : List VLeaf :=
  if xFirst then hLeavesOn q.asX q h else hLeavesOn q q.asX h

/-- The leaves `fusedPair c t u p a₃ r₆ r₇` stands for: `R(Z_c X_t)`, the frame `Z_c`,
`R(X_t)` and `X_t`, `R(Z_c X_u)`, `R(X_u)` and `X_u`. -/
def pairLeaves (c t u : LFactor) (p : Trio) (a₃ : GExpr) (r₆ r₇ : CSite) : List VLeaf :=
  injectLeaves [.data c, .data t] p.a₀ p.r₀ p.r₁ false ++ ([.frame [.data c]] ++
    (injectLeaves [.data t] p.a₁ p.r₂ p.r₃ true ++
      (injectLeaves [.data c, .data u] p.a₂ p.r₄ p.r₅ false ++
        (injectLeaves [.data u] a₃ r₆ r₇ true ++ []))))

/-- One `|T⟩` injection on the axis `ops`: prepare `|T⟩` on the port, measure `ops ⊗ Z` and
`X`, the frame on the second outcome, and the quarter the first outcome guards; a negative one
also has a trailing quarter and its frame. -/
def tItems (ops : List Operand) (u : TUnit) (n : Option Quart) : List GItem :=
  [.leaf (.prepare .tState u.a), .leaf (.measure (ops ++ [.port u.a .z]) u.r₀),
    .leaf (.measure [.port u.a .x] u.r₁), .leaf (.condFrame u.r₁ ops),
    .guard u.r₀ (injectLeaves ops u.q u.q₀ u.q₁ false)] ++
  (match n with
   | some q => (injectLeaves ops q.a q.r₀ q.r₁ true).map .leaf
   | none => [])

/-- The axes of ppmc's seven injections for `CCZ(a,b,c)`. -/
def cczAxes (a b c : LFactor) : List (List Operand) :=
  [[.data a], [.data b], [.data c], [.data a, .data b], [.data a, .data c], [.data b, .data c],
    [.data a, .data b, .data c]]

/-- The trailing quarters: the fourth, fifth and sixth injections are negative. -/
def cczNegs (ns : List Quart) : List (Option Quart) :=
  [none, none, none, ns[0]?, ns[1]?, ns[2]?, none]

/-- The items `ccz a b c us ns` stands for. -/
def cczGItems (a b c : LFactor) (us : List TUnit) (ns : List Quart) : List GItem :=
  ((cczAxes a b c).zip (us.zip (cczNegs ns))).flatMap fun p ↦ tItems p.1 p.2.1 p.2.2

def cczPorts (us : List TUnit) (ns : List Quart) : List GExpr :=
  us.flatMap TUnit.ports ++ ns.flatMap Quart.ports

def cczRecords (us : List TUnit) (ns : List Quart) : List CSite :=
  us.flatMap TUnit.records ++ ns.flatMap Quart.records

/-- A quarter that may be absent: its leaves. -/
def optLeaves (ops : List Operand) (u : Bool) : Option Quart → List VLeaf
  | some q => injectLeaves ops q.a q.r₀ q.r₁ u
  | none => []

def optPorts : Option Quart → List GExpr
  | some q => q.ports
  | none => []

def optRecords : Option Quart → List CSite
  | some q => q.records
  | none => []

/-- The items `toffoli a b t pre x₁ us ns x₂ post` stands for: `[Q(Z_t)] Q(X_t)`, the frame
`Z_t`, ppmc's `CCZ(a, b, t)`, `Q(X_t) [Q(Z_t)]`. -/
def toffGItems (a b t : LFactor) (pre : Option Quart) (x₁ : Quart) (us : List TUnit)
    (ns : List Quart) (x₂ : Quart) (post : Option Quart) : List GItem :=
  (optLeaves [.data t] false pre ++ injectLeaves [.data t.asX] x₁.a x₁.r₀ x₁.r₁ false ++
    [VLeaf.frame [.data t]]).map .leaf ++ cczGItems a b t us ns ++
  (injectLeaves [.data t.asX] x₂.a x₂.r₀ x₂.r₁ false ++ optLeaves [.data t] false post).map .leaf

def toffPorts (pre : Option Quart) (x₁ : Quart) (us : List TUnit) (ns : List Quart) (x₂ : Quart)
    (post : Option Quart) : List GExpr :=
  optPorts pre ++ x₁.ports ++ cczPorts us ns ++ x₂.ports ++ optPorts post

def toffRecords (pre : Option Quart) (x₁ : Quart) (us : List TUnit) (ns : List Quart)
    (x₂ : Quart) (post : Option Quart) : List CSite :=
  optRecords pre ++ x₁.records ++ cczRecords us ns ++ x₂.records ++ optRecords post

/-- R1's `negative_quarter`: the negative quarter on `Z_t` an absent bracket leaves, on the
consumed `Q(X_t)`'s port and records. -/
def negLeaves (t : LFactor) (x : Quart) : Option Quart → List VLeaf
  | some _ => []
  | none => injectLeaves [.data t] x.a x.r₀ x.r₁ true

/-- The leaves `fuse-toffoli` lays out for the pattern: in time order
`Q(X_t) Z_t CCZ(a, b, t) Q(X_t) = Q(Z_t)⁻¹ CCX(a, b, t) Q(Z_t)⁻¹`, so a present bracket cancels
and an absent one leaves a negative quarter; `CCX` is the teleported `CCZ` with the factor
`X_t`. -/
def toffVLeaves (a b t : LFactor) (pre : Option Quart) (x₁ : Quart) (us : List TUnit)
    (ns : List Quart) (x₂ : Quart) (post : Option Quart) : List VLeaf :=
  negLeaves t x₁ pre ++ [.ccz a b t.asX us ns] ++ negLeaves t x₂ post

/-- The leaves `fusedH c t h₁ p h₂` stands for: `H_t`, the `CX` pattern on `(c, X_t)`, `H_t`. -/
def fusedHLeaves (c t : LFactor) (h₁ p h₂ : Trio) : List VLeaf :=
  hLeaves t h₁ ++ (fusedLeaves .cx c t.asX p.a₀ p.a₁ p.a₂ p.r₀ p.r₁ p.r₂ p.r₃ p.r₄ p.r₅ ++
    hLeaves t h₂)

inductive VProg where
  | skip
  | leaf (l : VLeaf)
  | seq (a b : VProg)
  | forRange (v : String) (lo hi : GExpr) (body : VProg)
  | forDown (v : String) (hi : GExpr) (body : VProg)
  | ite (p : GPred) (a b : VProg)
  | guard (site : CSite) (body : VProg)
  | call (name : String) (args : List GExpr) (base : GExpr)
  deriving DecidableEq, Repr

/-- Leaves in sequence. -/
def leavesV : List VLeaf → VProg
  | [] => .skip
  | l :: ls => .seq (.leaf l) (leavesV ls)

/-- The program `fuse-toffoli` lays out for the pattern (`toffVLeaves`). -/
def toffV (a b t : LFactor) (pre : Option Quart) (x₁ : Quart) (us : List TUnit)
    (ns : List Quart) (x₂ : Quart) (post : Option Quart) : VProg :=
  leavesV (toffVLeaves a b t pre x₁ us ns x₂ post)

structure VGadget where
  name : String
  params : List String
  body : VProg

/-! ## §2. The rules and the function -/

/-- The operand map `⟦·⟧_Σ`: a data factor at base `δ` in a family of `k` logical qubits per
block, or a source ancilla slot kept by name. -/
def operand (fam : String) (k : Nat) (δ : GExpr) (f : PFactorS) : Operand :=
  match f.reg with
  | .q => .data ⟨fam, .div (.add δ f.qubit) (.lit k), .mod (.add δ f.qubit) (.lit k), f.kind, 0⟩
  | .anc => .port f.qubit f.kind

/-- **The rules of L4.**  One rule per core constructor; `meas`, `forRangeH`, a non-identity
call placement, `gate`, `rot` and `frameC` have none — the fragment boundary is the absence of
a derivation. -/
inductive Selects (fam : String) (k : Nat) : GExpr → QParamPPMAST → VProg → Prop where
  | nop {δ : GExpr} : Selects fam k δ .nop .skip
  | app {δ : GExpr} {a b : QParamPPMAST} {a' b' : VProg} :
      Selects fam k δ a a' → Selects fam k δ b b' → Selects fam k δ (.app a b) (.seq a' b')
  /-- S-For: the binder must not capture the data base. -/
  | forRange {δ : GExpr} {v : String} {lo hi : GExpr} {b : QParamPPMAST} {b' : VProg} :
      v ∉ δ.freeVars [] → Selects fam k δ b b' →
      Selects fam k δ (.forRange v lo hi b) (.forRange v lo hi b')
  | forRangeDown {δ : GExpr} {v : String} {hi : GExpr} {b : QParamPPMAST} {b' : VProg} :
      v ∉ δ.freeVars [] → Selects fam k δ b b' →
      Selects fam k δ (.forRangeDown v hi b) (.forDown v hi b')
  | ite {δ : GExpr} {p : GPred} {a b : QParamPPMAST} {a' b' : VProg} :
      Selects fam k δ a a' → Selects fam k δ b b' → Selects fam k δ (.ite p a b) (.ite p a' b')
  /-- S-CondFrame: a guarded frame is one conditional-frame request. -/
  | condFrame {δ : GExpr} {s : CSite} {ps : List PFactorS} :
      Selects fam k δ (.cond s (.frameP ps)) (.leaf (.condFrame s (ps.map (operand fam k δ))))
  | cond {δ : GExpr} {s : CSite} {b : QParamPPMAST} {b' : VProg} :
      (∀ ps, b ≠ .frameP ps) → Selects fam k δ b b' → Selects fam k δ (.cond s b) (.guard s b')
  /-- S-Embed: the offset folds into the data base. -/
  | embed {δ e : GExpr} {b : QParamPPMAST} {b' : VProg} :
      Selects fam k (.add δ e) b b' → Selects fam k δ (.embed e b) b'
  /-- S-Call: the caller's data base becomes the callee's `rv_database`. -/
  | call {δ : GExpr} {g : String} {args : List GExpr} :
      Selects fam k δ (.call g args MapExpr.idM) (.call g args δ)
  | measP {δ : GExpr} {ps : List PFactorS} {d : CSite} :
      Selects fam k δ (.measP ps d) (.leaf (.measure (ps.map (operand fam k δ)) d))
  | frameP {δ : GExpr} {ps : List PFactorS} :
      Selects fam k δ (.frameP ps) (.leaf (.frame (ps.map (operand fam k δ))))
  | prepMagic {δ : GExpr} {sp : MagicSpecies} {d : GExpr} :
      Selects fam k δ (.prepMagic sp d) (.leaf (.prepare sp d))
  | ppmRot {δ : GExpr} {ng : Bool} {ps : List PFactorS} {exp magic al ah cl ch : GExpr} :
      Selects fam k δ (.ppmRot ng ps exp magic al ah cl ch)
        (.leaf (.rotate ng (ps.map (operand fam k δ)) exp magic al ah cl ch))

/-- L4 as it runs. -/
def select (fam : String) (k : Nat) : GExpr → QParamPPMAST → Option VProg
  | _, .nop => some .skip
  | δ, .app a b => do return .seq (← select fam k δ a) (← select fam k δ b)
  | δ, .forRange v lo hi b =>
      if (δ.freeVars []).contains v then none else (select fam k δ b).map (.forRange v lo hi)
  | δ, .forRangeDown v hi b =>
      if (δ.freeVars []).contains v then none else (select fam k δ b).map (.forDown v hi)
  | δ, .ite p a b => do return .ite p (← select fam k δ a) (← select fam k δ b)
  | δ, .cond s b =>
      match b with
      | .frameP ps => some (.leaf (.condFrame s (ps.map (operand fam k δ))))
      | _ => (select fam k δ b).map (.guard s)
  | δ, .embed e b => select fam k (.add δ e) b
  | δ, .call g args m => if m = MapExpr.idM then some (.call g args δ) else none
  | δ, .measP ps d => some (.leaf (.measure (ps.map (operand fam k δ)) d))
  | δ, .frameP ps => some (.leaf (.frame (ps.map (operand fam k δ))))
  | _, .prepMagic sp d => some (.leaf (.prepare sp d))
  | δ, .ppmRot ng ps exp magic al ah cl ch =>
      some (.leaf (.rotate ng (ps.map (operand fam k δ)) exp magic al ah cl ch))
  | _, _ => none

theorem select_sound_rules {fam : String} {k : Nat} :
    ∀ (δ : GExpr) (p : QParamPPMAST) (v : VProg), select fam k δ p = some v → Selects fam k δ p v
  | _, .nop, v, h => by cases h; exact .nop
  | δ, .app a b, v, h => by
      simp only [select, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨a', ha, b', hb, rfl⟩ := h
      exact .app (select_sound_rules δ a a' ha) (select_sound_rules δ b b' hb)
  | δ, .forRange w lo hi b, v, h => by
      simp only [select] at h
      split at h
      · cases h
      · rename_i hv
        obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .forRange (by simpa using hv) (select_sound_rules δ b b' hb)
  | δ, .forRangeDown w hi b, v, h => by
      simp only [select] at h
      split at h
      · cases h
      · rename_i hv
        obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .forRangeDown (by simpa using hv) (select_sound_rules δ b b' hb)
  | δ, .ite p a b, v, h => by
      simp only [select, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨a', ha, b', hb, rfl⟩ := h
      exact .ite (select_sound_rules δ a a' ha) (select_sound_rules δ b b' hb)
  | δ, .cond s b, v, h => by
      cases b with
      | frameP ps => simp only [select, Option.some.injEq] at h; subst h; exact .condFrame
      | _ =>
          simp only [select] at h
          obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
          exact .cond (by intro ps hps; cases hps) (select_sound_rules δ _ b' hb)
  | δ, .embed e b, v, h => .embed (select_sound_rules (.add δ e) b v h)
  | δ, .call g args m, v, h => by
      simp only [select] at h
      split at h
      · rename_i hm; subst hm; cases h; exact .call
      · cases h
  | δ, .measP ps d, v, h => by cases h; exact .measP
  | δ, .frameP ps, v, h => by cases h; exact .frameP
  | δ, .prepMagic sp d, v, h => by cases h; exact .prepMagic
  | δ, .ppmRot ng ps exp magic al ah cl ch, v, h => by cases h; exact .ppmRot
  | _, .meas _ _, _, h => by cases h
  | _, .forRangeH _ _ _ _, _, h => by cases h
  | _, .gate _, _, h => by cases h
  | _, .rot _, _, h => by cases h
  | _, .frameC _, _, h => by cases h
  | _, .parityC _ _ _ _ _, _, h => by cases h
  -- refused by `select`'s wildcard: VQEC has no `|AutoCCZ>` request and no negated guard yet
  | _, .prepAutoCcz _, _, h => by cases h
  | _, .condNot _ _, _, h => by cases h

theorem rules_select {fam : String} {k : Nat} {δ : GExpr} {p : QParamPPMAST} {v : VProg}
    (h : Selects fam k δ p v) : select fam k δ p = some v := by
  induction h with
  | nop => rfl
  | app _ _ iha ihb => simp [select, iha, ihb]
  | forRange hv _ ih => simp [select, hv, ih]
  | forRangeDown hv _ ih => simp [select, hv, ih]
  | ite _ _ iha ihb => simp [select, iha, ihb]
  | condFrame => rfl
  | @cond δ s b b' hnf _ ih =>
      have hc : select fam k δ (.cond s b) = (select fam k δ b).map (.guard s) := by
        cases b with
        | frameP ps => exact absurd rfl (hnf ps)
        | _ => rfl
      rw [hc, ih]; rfl
  | embed _ ih => simpa [select] using ih
  | call => simp [select]
  | measP => rfl
  | frameP => rfl
  | prepMagic => rfl
  | ppmRot => rfl

/-- **The rules are exactly the function's graph.** -/
theorem select_iff {fam : String} {k : Nat} {δ : GExpr} {p : QParamPPMAST} {v : VProg} :
    select fam k δ p = some v ↔ Selects fam k δ p v :=
  ⟨select_sound_rules δ p v, rules_select⟩

end FormalRV.Compile.Passes.Select
