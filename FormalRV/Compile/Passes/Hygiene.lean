import FormalRV.QParamPPM.Instrument
import FormalRV.Compile.Preparation.CanonicalPreparation

/-!
# L2: binder hygiene

R1 renames source names before it lowers anything (`Qppm_hygiene.normalize`):

* a gadget formal that shadows an ambient name, which some call binds to a different value,
  becomes `qecParam⟨k⟩`;
* a loop binder that is already in scope becomes `qecLoop⟨k⟩`.

The `.qec` output is laid out from the renamed program, and its semantics scopes calls
statically.  The source semantics (`Instrument.eval`) scopes them dynamically: a callee sees its
caller's bindings under its own formals.  Renaming is invisible to it only when no gadget reads a
renamed name as a global.

This module splits the pass the way translation validation does:

* `normalize` is R1's algorithm, ported to compute the same names (unverified);
* `alphaB` checks that one program is an α-variant of another under a renaming, with every loop
  binder either kept or renamed to a name nothing else reads, and no renamed name read as a
  global (`G`);
* `eval_alpha` proves that a checked α-variant has the same runs as the original, for every leaf
  algebra that reads its context only through expression values (`RespectsRen`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Hygiene

open FormalRV.QParamPPM
open FormalRV.QParam.GateLang (GExpr GPred MapExpr VarEnv ArrEnv idxVar)
open FormalRV.Core.Symbolic (NExpr ScalarEnv)

/-! ## §1. Renaming -/

/-- A renaming: the first entry for a name wins. -/
abbrev Ren := List (String × String)

def rn (σ : Ren) (x : String) : String := (σ.lookup x).getD x

def renE (σ : Ren) : NExpr → NExpr
  | .var x => .var (rn σ x)
  | .lit n => .lit n
  | .add a b => .add (renE σ a) (renE σ b)
  | .sub a b => .sub (renE σ a) (renE σ b)
  | .mul a b => .mul (renE σ a) (renE σ b)
  | .div a b => .div (renE σ a) (renE σ b)
  | .pow a b => .pow (renE σ a) (renE σ b)
  | .mod a b => .mod (renE σ a) (renE σ b)
  | .idx n i => .idx n (renE σ i)
  | .ifLt a b c d => .ifLt (renE σ a) (renE σ b) (renE σ c) (renE σ d)
  | .tableMax n b => .tableMax n (renE σ b)
  | .recBand a b c => .recBand (renE σ a) (renE σ b) (renE σ c)

def renP (σ : Ren) : GPred → GPred
  | .testBit c n => .testBit (renE σ c) (renE σ n)
  | .isZero e => .isZero (renE σ e)
  | .nonzero e => .nonzero (renE σ e)

def renF (σ : Ren) (f : PFactorS) : PFactorS := { f with qubit := renE σ f.qubit }

def renS (σ : Ren) (s : CSite) : CSite := { s with idx := renE σ s.idx }

def renM (σ : Ren) : MapExpr → MapExpr
  | .gen e => .gen (renE σ e)
  | .table es => .table (es.map (renE σ))

def renR (σ : Ren) (r : RotSym) : RotSym := ⟨r.neg, renE σ r.exp, r.axis.map (renF σ)⟩

/-- A leaf with its expressions renamed; structural nodes are left alone. -/
def renLeaf (σ : Ren) : QParamPPMAST → QParamPPMAST
  | .gate g => .gate (match g with
      | .I => .I
      | .X q => .X (renE σ q)
      | .CX a b => .CX (renE σ a) (renE σ b)
      | .CCX a b c => .CCX (renE σ a) (renE σ b) (renE σ c))
  | .rot r => .rot (renR σ r)
  | .meas q c => .meas (renE σ q) (renE σ c)
  | .measP fs s => .measP (fs.map (renF σ)) (renS σ s)
  | .frameP fs => .frameP (fs.map (renF σ))
  | .frameC r => .frameC (renR σ r)
  | .prepMagic sp e => .prepMagic sp (renE σ e)
  | .ppmRot ng ax e m al ah cl ch =>
      .ppmRot ng (ax.map (renF σ)) (renE σ e) (renE σ m) (renE σ al) (renE σ ah) (renE σ cl)
        (renE σ ch)
  | .parityC v n s q d =>
      .parityC v (renE σ n) (renS ((v, v) :: σ.filter (·.1 != v)) s)
        (renP ((v, v) :: σ.filter (·.1 != v)) q) (renS σ d)
  | .prepAutoCcz e => .prepAutoCcz (renE σ e)
  | p => p

/-! ## §2. R1's scope functions (`Qppm_scope`, `Qppm_hygiene`) -/

/-- Every name an index expression mentions, tables included (`expr_names`). -/
def exprNames : NExpr → List String
  | .var v => [v]
  | .lit _ => []
  | .add a b | .sub a b | .mul a b | .div a b | .pow a b | .mod a b => exprNames a ++ exprNames b
  | .idx n i => n :: exprNames i
  | .ifLt a b c d => exprNames a ++ exprNames b ++ exprNames c ++ exprNames d
  | .tableMax n b => n :: exprNames b
  | .recBand a b c => exprNames a ++ exprNames b ++ exprNames c

def predExprs : GPred → List NExpr
  | .testBit c n => [c, n]
  | .isZero e | .nonzero e => [e]

def mapExprs : MapExpr → List NExpr
  | .gen e => [e]
  | .table es => es

def gateExprs (g : FormalRV.Descent.GateS) : List NExpr :=
  match g with
  | .I => []
  | .X q => [q]
  | .CX a b => [a, b]
  | .CCX a b c => [a, b, c]

/-- The index expressions a node reads itself (`Qppm_scope.expressions`). -/
def expressions : QParamPPMAST → List NExpr
  | .ite p _ _ => predExprs p
  | .cond s _ => [s.idx]
  | .embed e _ => [e]
  | .call _ args m => args ++ mapExprs m
  | .measP fs s => s.idx :: fs.map (·.qubit)
  | .meas q c => [q, c]
  | .prepMagic _ e => [e]
  | .ppmRot _ ax e m al ah cl ch => [e, m, al, ah, cl, ch] ++ ax.map (·.qubit)
  | .frameP fs => fs.map (·.qubit)
  | .frameC r | .rot r => r.exp :: r.axis.map (·.qubit)
  | .gate g => gateExprs g
  | .parityC _ n _ _ d => [n, d.idx]
  | .prepAutoCcz e => [e]
  | .condNot s _ => [s.idx]
  | _ => []

/-- The free names of a call placement: a generated map binds the placement variable. -/
def mapFree (bound : List String) : MapExpr → List String
  | .gen e => e.freeVars (idxVar :: bound)
  | .table es => es.flatMap (·.freeVars bound)

/-- Free scalar names, loop binders bound (`Qppm_scope.free`).  The call placement's own index
variable is not a name. -/
def free (bound : List String) : QParamPPMAST → List String
  | .app a b => free bound a ++ free bound b
  | .ite p a b => (predExprs p).flatMap (·.freeVars bound) ++ free bound a ++ free bound b
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      lo.freeVars bound ++ hi.freeVars bound ++ free (v :: bound) b
  | .forRangeDown v hi b => hi.freeVars bound ++ free (v :: bound) b
  | .cond s b => s.idx.freeVars bound ++ free bound b
  | .condNot s b => s.idx.freeVars bound ++ free bound b
  | .embed e b => e.freeVars bound ++ free bound b
  | .call _ args m => args.flatMap (·.freeVars bound) ++ mapFree bound m
  | .parityC v n s q d =>
      [n, d.idx].flatMap (·.freeVars bound) ++ s.idx.freeVars (v :: bound) ++
        (predExprs q).flatMap (·.freeVars (v :: bound))
  | p => (expressions p).flatMap (·.freeVars bound)

/-- Every name a program mentions (`Qppm_hygiene.names`). -/
def names : QParamPPMAST → List String
  | .app a b => names a ++ names b
  | .ite p a b => (predExprs p).flatMap exprNames ++ names a ++ names b
  | .forRange v lo hi b | .forRangeH v lo hi b => v :: (exprNames lo ++ exprNames hi ++ names b)
  | .forRangeDown v hi b => v :: (exprNames hi ++ names b)
  | .cond s b => exprNames s.idx ++ names b
  | .condNot s b => exprNames s.idx ++ names b
  | .embed e b => exprNames e ++ names b
  | .call n args m => (args ++ mapExprs m).flatMap exprNames ++ [n]
  | p => (expressions p).flatMap exprNames

/-- The first loop binder already in scope (`Qppm_scope.body`). -/
def scopeBody (scope : List String) : QParamPPMAST → Option String
  | .forRange v _ _ b | .forRangeH v _ _ b | .forRangeDown v _ b =>
      if scope.contains v then some v else scopeBody (v :: scope) b
  | .app a b | .ite _ a b => (scopeBody scope a).orElse fun _ ↦ scopeBody scope b
  | .cond _ b | .condNot _ b | .embed _ b => scopeBody scope b
  | .parityC v _ _ _ _ => if scope.contains v then some v else none
  | _ => none

/-- Formals bound to a value other than their own name, and loop binders (`changed`). -/
def changed (gs : PPMGadgetEnv) : QParamPPMAST → List String
  | .call name args _ =>
      match gs.find? (·.name == name) with
      | some g =>
          if g.params.length == args.length then
            (g.params.zip args).filterMap fun p ↦ if p.2 == .var p.1 then none else some p.1
          else []
      | none => []
  | .app a b | .ite _ a b => changed gs a ++ changed gs b
  | .forRange v _ _ b | .forRangeH v _ _ b | .forRangeDown v _ b => v :: changed gs b
  | .cond _ b | .condNot _ b | .embed _ b => changed gs b
  | _ => []

/-! ## §3. R1's renaming (`Qppm_hygiene.normalize`), unverified -/

/-- The fresh-name supply: R1's cursor and the names in use. -/
structure Supply where
  cursor : Nat
  used : List String

def Supply.freshAux (stem : String) : Nat → Supply → String × Supply
  | 0, s => (stem ++ toString s.cursor, s)
  | fuel + 1, s =>
      let name := stem ++ toString s.cursor
      let s' := { s with cursor := s.cursor + 1 }
      if s.used.contains name then Supply.freshAux stem fuel s'
      else (name, { s' with used := name :: s'.used })

def Supply.fresh (stem : String) (s : Supply) : String × Supply :=
  Supply.freshAux stem (s.used.length + 1) s

/-- R1's `walk`: rename by `σ`, and rename a loop binder already in scope.  OCaml evaluates a
constructor's arguments right to left, so the second child of a sequence or branch draws its
fresh names first. -/
def walk : List String → Ren → QParamPPMAST → Supply → QParamPPMAST × Supply
  | scope, σ, .app a b, s =>
      let (b', s) := walk scope σ b s
      let (a', s) := walk scope σ a s
      (.app a' b', s)
  | scope, σ, .ite p a b, s =>
      let (b', s) := walk scope σ b s
      let (a', s) := walk scope σ a s
      (.ite (renP σ p) a' b', s)
  | scope, σ, .cond c b, s =>
      let (b', s) := walk scope σ b s
      (.cond (renS σ c) b', s)
  | scope, σ, .condNot c b, s =>
      let (b', s) := walk scope σ b s
      (.condNot (renS σ c) b', s)
  | scope, σ, .embed o b, s =>
      let (b', s) := walk scope σ b s
      (.embed (renE σ o) b', s)
  | scope, σ, .forRange v lo hi b, s =>
      let (v', s) := if scope.contains v then Supply.fresh "qecLoop" s else (v, s)
      let (b', s) := walk (v' :: scope) ((v, v') :: σ.filter (·.1 != v)) b s
      (.forRange v' (renE σ lo) (renE σ hi) b', s)
  | scope, σ, .forRangeH v lo hi b, s =>
      let (v', s) := if scope.contains v then Supply.fresh "qecLoop" s else (v, s)
      let (b', s) := walk (v' :: scope) ((v, v') :: σ.filter (·.1 != v)) b s
      (.forRangeH v' (renE σ lo) (renE σ hi) b', s)
  | scope, σ, .forRangeDown v hi b, s =>
      let (v', s) := if scope.contains v then Supply.fresh "qecLoop" s else (v, s)
      let (b', s) := walk (v' :: scope) ((v, v') :: σ.filter (·.1 != v)) b s
      (.forRangeDown v' (renE σ hi) b', s)
  | _, σ, .call n args m, s => (.call n (args.map (renE σ)) (renM σ m), s)
  | scope, σ, .parityC v n src q d, s =>
      let (v', s) := if scope.contains v then Supply.fresh "qecLoop" s else (v, s)
      let σ' := (v, v') :: σ.filter (·.1 != v)
      (.parityC v' (renE σ n) (renS σ' src) (renP σ' q) (renS σ d), s)
  | _, σ, p, s => (renLeaf σ p, s)

/-- What the renaming needs from a source file besides its gadgets and body. -/
structure Header where
  params : List String
  qubits : Option GExpr
  bits : Option GExpr
  witness : List String
  deriving DecidableEq

/-- **R1's hygiene pass**: the renamed gadgets and body.  The body draws its fresh names before
the gadgets (OCaml's right-to-left record fields); the gadgets, in order. -/
def normalize (h : Header) (gs : PPMGadgetEnv) (body : Option QParamPPMAST) :
    PPMGadgetEnv × Option QParamPPMAST :=
  let sizes := h.qubits.toList ++ h.bits.toList
  let ambient := (h.params ++ sizes.flatMap (·.freeVars []) ++
    gs.flatMap (fun g ↦ free g.params g.body) ++ (body.map (free [])).getD []).eraseDups
  let changes := gs.flatMap (fun g ↦ changed gs g.body) ++ (body.map (changed gs)).getD []
  let conflicts := ambient.filter changes.contains
  let shadowed := gs.any fun g ↦ g.params.any conflicts.contains
  let scopeAmbient := h.params ++ sizes.flatMap (·.freeVars [])
  let unitCheck (ps : List String) (p : QParamPPMAST) := scopeBody (ps ++ free [] p) p
  let clean := (gs.findSome? fun g ↦ unitCheck (g.params ++ scopeAmbient) g.body).isNone &&
    ((body.bind (unitCheck scopeAmbient)).isNone)
  if !shadowed && clean then (gs, body) else
  let used := h.params ++ sizes.flatMap exprNames ++
    gs.flatMap (fun g ↦ g.name :: g.params ++ names g.body) ++ (body.map names).getD [] ++
    h.witness
  let s : Supply := ⟨0, used⟩
  let (body', s) := match body with
    | some p =>
        let (p', s) := walk (ambient ++ free [] p) [] p s
        (some p', s)
    | none => (none, s)
  let (gs', _) := gs.foldl (fun (acc : PPMGadgetEnv × Supply) g ↦
      let (done, s) := acc
      let (σ, s) := g.params.foldl (fun (acc : Ren × Supply) x ↦
          let (σ, s) := acc
          let (x', s) := if conflicts.contains x then Supply.fresh "qecParam" s else (x, s)
          (σ ++ [(x, x')], s)) ([], s)
      let params := σ.map (·.2)
      let (b', s) := walk (params ++ ambient ++ free g.params g.body) σ g.body s
      (done ++ [⟨g.name, params, b'⟩], s)) ([], s)
  (gs', body')

/-! ## §4. The α-variant check -/

/-- The program calls a gadget. -/
def hasCalls : QParamPPMAST → Bool
  | .call _ _ _ => true
  | .app a b | .ite _ a b => hasCalls a || hasCalls b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b | .cond _ b | .condNot _ b
  | .embed _ b =>
      hasCalls b
  | _ => false

/-- The gadgets a program calls. -/
def callNames : QParamPPMAST → List String
  | .call n _ _ => [n]
  | .app a b | .ite _ a b => callNames a ++ callNames b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b | .cond _ b | .condNot _ b
  | .embed _ b =>
      callNames b
  | _ => []

/-- The names a program's calls read, by a read map `R` (each gadget ↦ the names its cone reads
free).  A callee sees the caller's bindings, so these are the names a renaming must keep. -/
def below (R : String → List String) (p : QParamPPMAST) : List String := (callNames p).flatMap R

theorem below_mono {R : String → List String} {p q : QParamPPMAST}
    (h : ∀ n ∈ callNames p, n ∈ callNames q) : ∀ y ∈ below R p, y ∈ below R q := by
  intro y hy
  simp only [below, List.mem_flatMap] at hy ⊢
  obtain ⟨n, hn, hy⟩ := hy
  exact ⟨n, h n hn, hy⟩

/-- A read map as a list. -/
abbrev SReads := List (String × List String)

def SReads.get (m : SReads) (g : String) : List String :=
  ((m.find? (·.1 == g)).map (·.2)).getD []

/-- The read map of a gadget table (unverified; `readsClosedB` checks it): each gadget's free
names, then what its callees read, iterated once per gadget. -/
def readsIter (own : List (String × List String × List String)) : Nat → SReads → SReads
  | 0, m => m
  | n + 1, m =>
      let m' := own.map fun e ↦ (e.1, (e.2.1 ++ e.2.2.flatMap m.get).eraseDups)
      if m' == m then m else readsIter own n m'

def readsOf (gs : PPMGadgetEnv) : SReads :=
  let own := gs.map fun g ↦ (g.name, (free g.params g.body).eraseDups, (callNames g.body).eraseDups)
  readsIter own (gs.length + 1) (own.map fun e ↦ (e.1, e.2.1))

/-- The read map covers every gadget: its free names and what its calls read. -/
def readsClosedB (R : String → List String) (gs : PPMGadgetEnv) : Bool :=
  gs.all fun g ↦ (free g.params g.body).all (R g.name).contains &&
    (below R g.body).all (R g.name).contains

/-- A binder `v` renamed to `v'` in body `b` under `σ`: kept, or renamed between names the
body's calls do not read (a callee sees the caller's bindings); and no other free name of `b`
is renamed onto `v'`. -/
def binderOK (R : String → List String) (σ : Ren) (v v' : String) (b : QParamPPMAST) : Bool :=
  (v' == v || (!(below R b).contains v && !(below R b).contains v')) && v != idxVar &&
    v' != idxVar && (free [] b).all fun x ↦ x == v || rn σ x != v'

/-- The executable leaves (`Instrument.IsLeaf`), decided.  A negated guard `condNot` is control
flow, not a leaf; the α-variant check still refuses it (see `alphaB`) because its renaming law is
not proved yet (`CCZ_SELECTION_PASS.md` §8.6). -/
def isLeafB : QParamPPMAST → Bool
  | .gate _ | .rot _ | .meas _ _ | .measP _ _ | .frameP _ | .frameC _ | .prepMagic _ _ |
      .ppmRot _ _ _ _ _ _ _ _ | .parityC _ _ _ _ _ | .prepAutoCcz _ => true
  | _ => false

/-- **`p'` is an α-variant of `p` under `σ`.** -/
def alphaB (R : String → List String) : Ren → QParamPPMAST → QParamPPMAST → Bool
  | σ, .app a b, .app a' b' => alphaB R σ a a' && alphaB R σ b b'
  | σ, .ite p a b, .ite p' a' b' => p' == renP σ p && alphaB R σ a a' && alphaB R σ b b'
  | σ, .cond c b, .cond c' b' => c' == renS σ c && alphaB R σ b b'
  | σ, .embed o b, .embed o' b' => o' == renE σ o && alphaB R σ b b'
  | σ, .forRange v lo hi b, .forRange v' lo' hi' b' =>
      lo' == renE σ lo && hi' == renE σ hi && binderOK R σ v v' b &&
        alphaB R ((v, v') :: σ) b b'
  | σ, .forRangeH v lo hi b, .forRangeH v' lo' hi' b' =>
      lo' == renE σ lo && hi' == renE σ hi && binderOK R σ v v' b &&
        alphaB R ((v, v') :: σ) b b'
  | σ, .forRangeDown v hi b, .forRangeDown v' hi' b' =>
      hi' == renE σ hi && binderOK R σ v v' b && alphaB R ((v, v') :: σ) b b'
  | σ, .call n args m, .call n' args' m' => n' == n && args' == args.map (renE σ) && m' == renM σ m
  -- Refusal: a negated guard's body would need renaming, and that law is not proved yet
  | _, .condNot _ _, _ => false
  | _, .nop, .nop => true
  | σ, p, p' => isLeafB p && p' == renLeaf σ p

/-- A gadget and its renamed twin: same name, formals renamed injectively (under the same
condition as a binder), no free name of the body captured by a renamed formal, and the bodies
α-variants under the formal renaming. -/
def gadgetOK (R : String → List String) (g g' : PPMGadget) : Bool :=
  let σ := g.params.zip g'.params
  g'.name == g.name && g'.params.length == g.params.length &&
    σ.all (fun p ↦ p.1 != idxVar && p.2 != idxVar &&
      (p.2 == p.1 || (!(below R g.body).contains p.1 && !(below R g.body).contains p.2))) &&
    σ.all (fun p ↦ σ.all fun q ↦ (p.2 == q.2) == (p.1 == q.1)) &&
    (free g.params g.body).all (fun y ↦ !g'.params.contains y) &&
    alphaB R σ g.body g'.body

/-- The globals gadget bodies read: their free names other than their formals. -/
def globals (gs : PPMGadgetEnv) : List String := gs.flatMap fun g ↦ free g.params g.body

/-- **The renamed program is an α-variant of the original**, gadget by gadget and body, under
the gadgets' read map. -/
def hygieneOK (gs gs' : PPMGadgetEnv) (p p' : QParamPPMAST) : Bool :=
  let R := (readsOf gs).get
  gs'.length == gs.length && readsClosedB R gs && (gs.zip gs').all (fun q ↦ gadgetOK R q.1 q.2) &&
    alphaB R [] p p'

/-! ## §5. Soundness: a checked α-variant runs the same -/

section sound

open FormalRV.QParamPPM.Instrument

theorem get_cons (env : VarEnv) (v x : String) (n : Nat) :
    ScalarEnv.get ((v, n) :: env) x = if x = v then n else ScalarEnv.get env x := by
  simp only [ScalarEnv.get_varEnv, List.find?_cons]
  by_cases h : x = v
  · subst h; simp
  · have hb : (v == x) = false := by simpa [beq_iff_eq] using fun e ↦ h e.symm
    simp [hb, h]

theorem get_append_of_not_mem : ∀ (l env : VarEnv) (x : String), x ∉ l.map Prod.fst →
    ScalarEnv.get (l ++ env) x = ScalarEnv.get env x
  | [], _, _, _ => rfl
  | (v, n) :: l, env, x, h => by
      simp only [List.map_cons, List.mem_cons, not_or] at h
      rw [List.cons_append, get_cons, ite_eq_right h.1]
      exact get_append_of_not_mem l env x h.2

theorem rn_cons (v v' x : String) (σ : Ren) :
    rn ((v, v') :: σ) x = if x = v then v' else rn σ x := by
  simp only [rn, List.lookup]
  by_cases h : x = v
  · subst h; simp
  · have hb : (x == v) = false := by simpa [beq_iff_eq] using h
    simp [hb, h]

theorem rn_fixed : ∀ (σ : Ren) (y : String), (∀ q ∈ σ, q.1 = y → q.2 = y) → rn σ y = y
  | [], _, _ => rfl
  | (v, v') :: σ, y, h => by
      rw [rn_cons]
      split_ifs with hy
      · exact h (v, v') (List.mem_cons_self ..) hy.symm
      · exact rn_fixed σ y fun q hq ↦ h q (List.mem_cons_of_mem _ hq)

theorem rn_not_key : ∀ (σ : Ren) (x : String), x ∉ σ.map Prod.fst → rn σ x = x
  | [], _, _ => rfl
  | (v, v') :: σ, x, h => by
      simp only [List.map_cons, List.mem_cons, not_or] at h
      rw [rn_cons, ite_eq_right h.1]
      exact rn_not_key σ x h.2

/-- No renaming touches the placement variable. -/
def keysOK (σ : Ren) : Bool := σ.all fun q ↦ q.1 != idxVar && q.2 != idxVar

theorem rn_idxVar {σ : Ren} (h : keysOK σ = true) : rn σ idxVar = idxVar := by
  apply rn_fixed
  intro q hq heq
  have := List.all_eq_true.mp h q hq
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
  exact absurd heq this.1

theorem rn_ne_idxVar {σ : Ren} (h : keysOK σ = true) : ∀ {x : String}, x ≠ idxVar →
    rn σ x ≠ idxVar := by
  induction σ with
  | nil => intro x hx; exact hx
  | cons q σ ih =>
      intro x hx
      obtain ⟨v, v'⟩ := q
      simp only [keysOK, List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rw [rn_cons]
      split_ifs
      · exact h.1.2
      · exact ih h.2 hx

theorem eval_renE (σ : Ren) (env env' : VarEnv) (aenv : ArrEnv) :
    ∀ e : NExpr, (∀ x ∈ e.freeVars [], ScalarEnv.get env' (rn σ x) = ScalarEnv.get env x) →
      (renE σ e).eval env' aenv = e.eval env aenv
  | .var x, h => by
      simp only [renE, NExpr.eval]
      exact h x (by simp [NExpr.freeVars])
  | .lit _, _ => rfl
  | .add a b, h | .sub a b, h | .mul a b, h | .div a b, h | .pow a b, h | .mod a b, h => by
      simp only [NExpr.freeVars, List.mem_append] at h
      simp only [renE, NExpr.eval, eval_renE σ env env' aenv a (fun x hx ↦ h x (.inl hx)),
        eval_renE σ env env' aenv b (fun x hx ↦ h x (.inr hx))]
  | .idx n i, h => by
      simp only [NExpr.freeVars] at h
      simp only [renE]
      rw [NExpr.eval_idx, NExpr.eval_idx, eval_renE σ env env' aenv i h]
  | .ifLt a b c d, h => by
      simp only [NExpr.freeVars, List.mem_append] at h
      simp only [renE, NExpr.eval,
        eval_renE σ env env' aenv a (fun x hx ↦ h x (.inl (.inl (.inl hx)))),
        eval_renE σ env env' aenv b (fun x hx ↦ h x (.inl (.inl (.inr hx)))),
        eval_renE σ env env' aenv c (fun x hx ↦ h x (.inl (.inr hx))),
        eval_renE σ env env' aenv d (fun x hx ↦ h x (.inr hx))]
  | .tableMax n b, h => by
      simp only [NExpr.freeVars] at h
      simp only [renE, NExpr.eval, eval_renE σ env env' aenv b h]
  | .recBand a b c, h => by
      simp only [NExpr.freeVars, List.mem_append] at h
      simp only [renE, NExpr.eval,
        eval_renE σ env env' aenv a (fun x hx ↦ h x (.inl (.inl hx))),
        eval_renE σ env env' aenv b (fun x hx ↦ h x (.inl (.inr hx))),
        eval_renE σ env env' aenv c (fun x hx ↦ h x (.inr hx))]

theorem mem_freeVars : ∀ (e : NExpr) (bound : List String) (x : String),
    x ∈ e.freeVars bound ↔ x ∈ e.freeVars [] ∧ x ∉ bound
  | .var y, bound, x => by
      simp only [NExpr.freeVars]
      by_cases h : bound.contains y
      · simp only [h, ite_true, List.not_mem_nil, false_iff, List.contains_nil, Bool.false_eq_true,
          ite_false, List.mem_singleton, not_and]
        intro hx; subst hx; simpa using h
      · simp only [h, Bool.false_eq_true, ite_false, List.contains_nil, List.mem_singleton]
        constructor
        · rintro rfl; exact ⟨rfl, by simpa using h⟩
        · exact fun hx ↦ hx.1
  | .lit _, _, _ => by simp [NExpr.freeVars]
  | .add a b, bound, x | .sub a b, bound, x | .mul a b, bound, x | .div a b, bound, x
  | .pow a b, bound, x | .mod a b, bound, x => by
      simp only [NExpr.freeVars, List.mem_append, mem_freeVars a bound x, mem_freeVars b bound x]
      tauto
  | .idx _ i, bound, x | .tableMax _ i, bound, x => by
      simp only [NExpr.freeVars]; exact mem_freeVars i bound x
  | .ifLt a b c d, bound, x => by
      simp only [NExpr.freeVars, List.mem_append, mem_freeVars a bound x, mem_freeVars b bound x,
        mem_freeVars c bound x, mem_freeVars d bound x]
      tauto
  | .recBand a b c, bound, x => by
      simp only [NExpr.freeVars, List.mem_append, mem_freeVars a bound x, mem_freeVars b bound x,
        mem_freeVars c bound x]
      tauto

theorem mem_flatMap_freeVars (es : List NExpr) (bound : List String) (x : String) :
    x ∈ es.flatMap (·.freeVars bound) ↔ x ∈ es.flatMap (·.freeVars []) ∧ x ∉ bound := by
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨e, he, hx⟩
    rw [mem_freeVars] at hx
    exact ⟨⟨e, he, hx.1⟩, hx.2⟩
  · rintro ⟨⟨e, he, hx⟩, hb⟩
    exact ⟨e, he, (mem_freeVars e bound x).mpr ⟨hx, hb⟩⟩

theorem mem_mapFree (m : MapExpr) (bound : List String) (x : String) :
    x ∈ mapFree bound m ↔ x ∈ mapFree [] m ∧ x ∉ bound := by
  cases m with
  | gen e =>
      simp only [mapFree, mem_freeVars e (idxVar :: bound) x, mem_freeVars e [idxVar] x,
        List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true]
      tauto
  | table es => exact mem_flatMap_freeVars es bound x

theorem mem_free : ∀ (p : QParamPPMAST) (bound : List String) (x : String),
    x ∈ free bound p ↔ x ∈ free [] p ∧ x ∉ bound
  | .app a b, bound, x => by
      simp only [free, List.mem_append, mem_free a bound x, mem_free b bound x]; tauto
  | .ite q a b, bound, x => by
      simp only [free, List.mem_append, mem_flatMap_freeVars _ bound x, mem_free a bound x,
        mem_free b bound x]
      tauto
  | .forRange v lo hi b, bound, x | .forRangeH v lo hi b, bound, x => by
      simp only [free, List.mem_append, mem_freeVars lo bound x, mem_freeVars hi bound x,
        mem_free b (v :: bound) x, mem_free b [v] x, List.mem_cons, not_or, List.not_mem_nil,
        not_false_eq_true, and_true]
      tauto
  | .forRangeDown v hi b, bound, x => by
      simp only [free, List.mem_append, mem_freeVars hi bound x, mem_free b (v :: bound) x,
        mem_free b [v] x, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true]
      tauto
  | .cond s b, bound, x => by
      simp only [free, List.mem_append, mem_freeVars s.idx bound x, mem_free b bound x]; tauto
  | .embed e b, bound, x => by
      simp only [free, List.mem_append, mem_freeVars e bound x, mem_free b bound x]; tauto
  | .call _ args m, bound, x => by
      simp only [free, List.mem_append, mem_flatMap_freeVars args bound x, mem_mapFree m bound x]
      tauto
  | .gate _, bound, x | .rot _, bound, x | .meas _ _, bound, x | .measP _ _, bound, x
  | .frameP _, bound, x | .frameC _, bound, x | .prepMagic _ _, bound, x
  | .ppmRot _ _ _ _ _ _ _ _, bound, x | .nop, bound, x | .prepAutoCcz _, bound, x => by
      simp only [free]; exact mem_flatMap_freeVars _ bound x
  | .condNot s b, bound, x => by
      simp only [free, List.mem_append, mem_freeVars s.idx bound x, mem_free b bound x]; tauto
  | .parityC v n s q d, bound, x => by
      simp only [free, List.mem_append, mem_flatMap_freeVars _ bound x,
        mem_freeVars s.idx (v :: bound) x, mem_freeVars s.idx [v] x,
        mem_flatMap_freeVars (predExprs q) (v :: bound) x,
        mem_flatMap_freeVars (predExprs q) [v] x, List.mem_cons, not_or, List.not_mem_nil,
        not_false_eq_true, and_true]
      tauto

/-- Two contexts that agree, under the renaming `σ`, on the names `D`. -/
structure Rel (σ : Ren) (D : List String) (c c' : Context) : Prop where
  aenv : c'.aenv = c.aenv
  place : c'.place = c.place
  vars : ∀ x ∈ D, ScalarEnv.get c'.env (rn σ x) = ScalarEnv.get c.env x

theorem Rel.mono {σ : Ren} {D D' : List String} {c c' : Context} (h : Rel σ D c c')
    (hsub : ∀ x ∈ D', x ∈ D) : Rel σ D' c c' :=
  ⟨h.aenv, h.place, fun x hx ↦ h.vars x (hsub x hx)⟩

theorem Rel.index {σ : Ren} {D : List String} {c c' : Context} (h : Rel σ D c c') (e : NExpr)
    (he : ∀ x ∈ e.freeVars [], x ∈ D) : c'.index (renE σ e) = c.index e := by
  simp only [Context.index]
  rw [h.aenv]
  exact eval_renE σ _ _ _ e fun x hx ↦ h.vars x (he x hx)

theorem Rel.site {σ : Ren} {D : List String} {c c' : Context} (h : Rel σ D c c') (reg : PReg)
    (e : NExpr) (he : ∀ x ∈ e.freeVars [], x ∈ D) : c'.site reg (renE σ e) = c.site reg e := by
  unfold Context.site
  rw [h.index e he, h.place]

theorem Rel.pred {σ : Ren} {D : List String} {c c' : Context} (h : Rel σ D c c') (q : GPred)
    (hq : ∀ x ∈ (predExprs q).flatMap (·.freeVars []), x ∈ D) :
    (renP σ q).eval c'.env c'.aenv = q.eval c.env c.aenv := by
  have hi : ∀ e ∈ predExprs q, c'.index (renE σ e) = c.index e := fun e he ↦
    h.index e fun x hx ↦ hq x (List.mem_flatMap.mpr ⟨e, he, hx⟩)
  cases q with
  | testBit a b =>
      have ha := hi a (by simp [predExprs])
      have hb := hi b (by simp [predExprs])
      simp only [Context.index] at ha hb
      simp only [renP, GPred.eval, ha, hb]
  | isZero e =>
      have he := hi e (by simp [predExprs])
      simp only [Context.index] at he
      simp only [renP, GPred.eval, he]
  | nonzero e =>
      have he := hi e (by simp [predExprs])
      simp only [Context.index] at he
      simp only [renP, GPred.eval, he]

theorem Rel.mapAt {σ : Ren} {D : List String} {c c' : Context} (h : Rel σ D c c')
    (hk : keysOK σ = true) (m : MapExpr) (hm : ∀ x ∈ mapFree [] m, x ∈ D) (i : Nat) :
    Instrument.mapAt c' (renM σ m) i = Instrument.mapAt c m i := by
  cases m with
  | gen e =>
      simp only [renM, Instrument.mapAt, Option.some.injEq]
      rw [h.aenv]
      apply eval_renE
      intro x hx
      by_cases hxi : x = idxVar
      · subst hxi
        rw [rn_idxVar hk, get_cons, get_cons, ite_eq_left rfl, ite_eq_left rfl]
      · rw [get_cons, get_cons, ite_eq_right (rn_ne_idxVar hk hxi), ite_eq_right hxi]
        exact h.vars x (hm x ((mem_freeVars e [idxVar] x).mpr ⟨hx, by simpa using hxi⟩))
  | table es =>
      simp only [renM, Instrument.mapAt]
      rw [List.getElem?_map]
      cases hes : es[i]? with
      | none => rfl
      | some e =>
          simp only [Option.map_some]
          congr 1
          exact h.index e fun x hx ↦
            hm x (List.mem_flatMap.mpr ⟨e, List.mem_of_getElem? hes, hx⟩)

end sound



section sound2

open FormalRV.QParamPPM.Instrument

/-- A leaf algebra that reads its context only through the values of the leaf's expressions. -/
def RespectsRen {α : Type*} (leaf : LeafAlgebra α) : Prop :=
  ∀ (σ : Ren) (c c' : Context) (p : QParamPPMAST), isLeafB p = true → Rel σ (free [] p) c c' →
    leaf c' (renLeaf σ p) = leaf c p

/-- The renaming leaves every name of `K` alone. -/
def Good (K : List String) (σ : Ren) : Prop := ∀ y ∈ K, rn σ y = y

theorem Good.mono {K K' : List String} {σ : Ren} (h : Good K σ) (hsub : ∀ y ∈ K', y ∈ K) :
    Good K' σ :=
  fun y hy ↦ h y (hsub y hy)

/-- The names a run of `p` may read: its free names, and what its calls read (a callee sees the
caller's bindings). -/
def dom (R : String → List String) (p : QParamPPMAST) : List String :=
  free [] p ++ below R p

theorem dom_sub {R : String → List String} {p q : QParamPPMAST}
    (hf : ∀ x ∈ free [] p, x ∈ free [] q) (hc : ∀ n ∈ callNames p, n ∈ callNames q) :
    ∀ x ∈ dom R p, x ∈ dom R q := by
  intro x hx
  simp only [dom, List.mem_append] at hx ⊢
  rcases hx with hx | hx
  · exact .inl (hf x hx)
  · exact .inr (below_mono hc x hx)

theorem evalBody_leaf {α : Type*} (leaf : LeafAlgebra α) (call : CallAlgebra α) (ctx : Context)
    (p : QParamPPMAST) (hp : isLeafB p = true) : evalBody leaf call ctx p = leaf ctx p := by
  funext s
  cases p <;> first | rfl | simp [isLeafB] at hp

theorem isLeafB_renLeaf (σ : Ren) (p : QParamPPMAST) : isLeafB (renLeaf σ p) = isLeafB p := by
  cases p <;> rfl

theorem alphaB_leaf {R : String → List String} {σ : Ren} {p p' : QParamPPMAST}
    (hp : isLeafB p = true) (h : alphaB R σ p p' = true) : p' = renLeaf σ p := by
  cases p <;> simp only [isLeafB, Bool.false_eq_true] at hp <;>
    (cases p' <;> simp only [alphaB, isLeafB, Bool.true_and, beq_iff_eq] at h <;> exact h)

theorem free_loop {v : String} {lo hi : NExpr} {b : QParamPPMAST} {x : String}
    (hx : x ∈ free [] b) (hv : x ≠ v) : x ∈ free [] (.forRange v lo hi b) := by
  simp only [free, List.mem_append]
  exact .inr ((mem_free b [v] x).mpr ⟨hx, by simpa using hv⟩)

theorem binderOK_spec {R : String → List String} {σ : Ren} {v v' : String} {b : QParamPPMAST}
    (hok : binderOK R σ v v' b = true) :
    (v' = v ∨ (v ∉ below R b ∧ v' ∉ below R b)) ∧ v ≠ idxVar ∧ v' ≠ idxVar ∧
      ∀ x ∈ free [] b, x = v ∨ rn σ x ≠ v' := by
  simpa [binderOK, and_assoc, or_assoc] using hok

/-- The body of a loop over `v` renamed to `v'`: its context relation. -/
theorem rel_binder {R : String → List String} {σ : Ren} {v v' : String} {b : QParamPPMAST}
    {D : List String} {c c' : Context} (hr : Rel σ D c c') (hok : binderOK R σ v v' b = true)
    (hg : Good (below R b) σ) (hD : ∀ x ∈ dom R b, x ≠ v → x ∈ D) (n : Nat) :
    Rel ((v, v') :: σ) (dom R b) { c with env := (v, n) :: c.env }
      { c' with env := (v', n) :: c'.env } := by
  obtain ⟨hkeep, _, _, hcap⟩ := binderOK_spec hok
  refine ⟨hr.aenv, hr.place, fun x hx ↦ ?_⟩
  show ScalarEnv.get ((v', n) :: c'.env) (rn ((v, v') :: σ) x) =
    ScalarEnv.get ((v, n) :: c.env) x
  rw [rn_cons]
  by_cases hxv : x = v
  · subst hxv; rw [ite_eq_left rfl, get_cons, get_cons, ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right hxv, get_cons, get_cons, ite_eq_right hxv]
    have hne : rn σ x ≠ v' := by
      simp only [dom, List.mem_append] at hx
      rcases hx with hx | hx
      · rcases hcap x hx with h | h
        · exact absurd h hxv
        · exact h
      · rw [hg x hx]
        rcases hkeep with h | ⟨_, h⟩
        · rw [h]; exact hxv
        · exact fun e ↦ h (e ▸ hx)
    rw [ite_eq_right hne]
    exact hr.vars x (hD x hx hxv)

theorem good_binder {R : String → List String} {σ : Ren} {v v' : String} {b : QParamPPMAST}
    (hok : binderOK R σ v v' b = true) (hg : Good (below R b) σ) :
    Good (below R b) ((v, v') :: σ) := by
  obtain ⟨hkeep, _, _, _⟩ := binderOK_spec hok
  intro y hy
  rw [rn_cons]
  split_ifs with hyv
  · subst hyv
    rcases hkeep with h | ⟨h, _⟩
    · exact h
    · exact absurd hy h
  · exact hg y hy

theorem binderOK_keys {R : String → List String} {σ : Ren} {v v' : String} {b : QParamPPMAST}
    (hok : binderOK R σ v v' b = true) (hk : keysOK σ = true) : keysOK ((v, v') :: σ) = true := by
  obtain ⟨_, h1, h2, _⟩ := binderOK_spec hok
  simp only [keysOK, List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at hk ⊢
  exact ⟨⟨h1, h2⟩, hk⟩

/-- The loop body's names, from the loop's. -/
theorem dom_loop {R : String → List String} {v : String} {b : QParamPPMAST}
    {mk : QParamPPMAST} (hfree : ∀ x ∈ free [] b, x ≠ v → x ∈ free [] mk)
    (hcalls : ∀ n ∈ callNames b, n ∈ callNames mk) :
    ∀ x ∈ dom R b, x ≠ v → x ∈ dom R mk := by
  intro x hx hxv
  simp only [dom, List.mem_append] at hx ⊢
  rcases hx with hx | hx
  · exact .inl (hfree x hx hxv)
  · exact .inr (below_mono hcalls x hx)

/-- **Structural runs of α-variants agree**, given agreeing call algebras. -/
theorem evalBody_alpha {α : Type*} (leaf : LeafAlgebra α) (hleaf : RespectsRen leaf)
    (R : String → List String) (call call' : CallAlgebra α)
    (hcall : ∀ (σ : Ren) (c c' : Context) (name : String) (args : List NExpr) (m : MapExpr),
      Good (below R (.call name args m)) σ → keysOK σ = true →
        Rel σ (dom R (.call name args m)) c c' →
        call' c' name (args.map (renE σ)) (renM σ m) = call c name args m) :
    ∀ (p p' : QParamPPMAST) (σ : Ren) (c c' : Context), alphaB R σ p p' = true →
      keysOK σ = true → Good (below R p) σ → Rel σ (dom R p) c c' →
        evalBody leaf call' c' p' = evalBody leaf call c p := by
  intro p
  induction p with
  | nop =>
      intro p' σ c c' h _ _ _
      cases p' <;> simp only [alphaB, isLeafB, Bool.false_and, Bool.false_eq_true] at h
      rfl
  | app a b iha ihb =>
      intro p' σ c c' h hk hg hr
      cases p' <;> simp only [alphaB, isLeafB, Bool.false_and, Bool.false_eq_true,
        Bool.and_eq_true] at h
      rename_i a' b'
      funext s
      simp only [evalBody]
      rw [iha a' σ c c' h.1 hk (hg.mono (below_mono fun n hn ↦ by simp [callNames, hn]))
          (hr.mono (dom_sub (fun x hx ↦ by simp [free, hx]) fun n hn ↦ by simp [callNames, hn])),
        ihb b' σ c c' h.2 hk (hg.mono (below_mono fun n hn ↦ by simp [callNames, hn]))
          (hr.mono (dom_sub (fun x hx ↦ by simp [free, hx]) fun n hn ↦ by simp [callNames, hn]))]
  | cond dst b ih =>
      intro p' σ c c' h hk hg hr
      cases p' <;> simp only [alphaB, isLeafB, Bool.false_and, Bool.false_eq_true,
        Bool.and_eq_true, beq_iff_eq] at h
      rename_i dst' b'
      obtain ⟨rfl, hb⟩ := h
      funext s
      have hidx := hr.index dst.idx fun x hx ↦ by simp [dom, free, hx]
      simp only [evalBody, renS, hidx]
      rw [ih b' σ c c' hb hk (hg.mono (below_mono fun n hn ↦ by simp [callNames, hn]))
          (hr.mono (dom_sub (fun x hx ↦ by simp [free, hx]) fun n hn ↦ by simp [callNames, hn]))]
  | embed o b ih =>
      intro p' σ c c' h hk hg hr
      cases p' <;> simp only [alphaB, isLeafB, Bool.false_and, Bool.false_eq_true,
        Bool.and_eq_true, beq_iff_eq] at h
      rename_i o' b'
      obtain ⟨rfl, hb⟩ := h
      funext s
      simp only [evalBody]
      have hidx := hr.index o fun x hx ↦ by simp [dom, free, hx]
      have hrel : Rel σ (dom R b) (c.embedded o) (c'.embedded (renE σ o)) := by
        refine ⟨hr.aenv, ?_, fun x hx ↦ hr.vars x (dom_sub (fun y hy ↦ by simp [free, hy])
          (fun n hn ↦ by simp [callNames, hn]) x hx)⟩
        simp only [Context.embedded, hidx, hr.place]
      rw [ih b' σ _ _ hb hk (hg.mono (below_mono fun n hn ↦ by simp [callNames, hn])) hrel]
  | ite q a b iha ihb =>
      intro p' σ c c' h hk hg hr
      cases p' <;> simp only [alphaB, isLeafB, Bool.false_and, Bool.false_eq_true,
        Bool.and_eq_true, beq_iff_eq] at h
      rename_i q' a' b'
      obtain ⟨⟨rfl, ha⟩, hb⟩ := h
      funext s
      have hq := hr.pred q fun x hx ↦ by simp only [dom, free, List.mem_append]; exact .inl (.inl (.inl hx))
      simp only [evalBody, hq]
      rw [iha a' σ c c' ha hk (hg.mono (below_mono fun n hn ↦ by simp [callNames, hn]))
          (hr.mono (dom_sub (fun x hx ↦ by simp [free, hx]) fun n hn ↦ by simp [callNames, hn])),
        ihb b' σ c c' hb hk (hg.mono (below_mono fun n hn ↦ by simp [callNames, hn]))
          (hr.mono (dom_sub (fun x hx ↦ by simp [free, hx]) fun n hn ↦ by simp [callNames, hn]))]
  | forRange v lo hi b ih =>
      intro p' σ c c' h hk hg hr
      cases p' <;> simp only [alphaB, isLeafB, Bool.false_and, Bool.false_eq_true,
        Bool.and_eq_true, beq_iff_eq] at h
      rename_i v' lo' hi' b'
      obtain ⟨⟨⟨rfl, rfl⟩, hok⟩, hb⟩ := h
      funext s
      have hlo := hr.index lo fun x hx ↦ by simp [dom, free, hx]
      have hhi := hr.index hi fun x hx ↦ by simp [dom, free, hx]
      simp only [evalBody, hlo, hhi]
      apply congrFun
      apply runIndices_congr
      intro i
      exact ih b' ((v, v') :: σ) _ _ hb (binderOK_keys hok hk) (good_binder hok hg)
        (rel_binder hr hok hg (dom_loop (fun x hx hxv ↦ free_loop hx hxv)
          (fun n hn ↦ by simp [callNames, hn])) _)
  | forRangeH v lo hi b ih =>
      intro p' σ c c' h hk hg hr
      cases p' <;> simp only [alphaB, isLeafB, Bool.false_and, Bool.false_eq_true,
        Bool.and_eq_true, beq_iff_eq] at h
      rename_i v' lo' hi' b'
      obtain ⟨⟨⟨rfl, rfl⟩, hok⟩, hb⟩ := h
      funext s
      have hlo := hr.index lo fun x hx ↦ by simp [dom, free, hx]
      have hhi := hr.index hi fun x hx ↦ by simp [dom, free, hx]
      simp only [evalBody, hlo, hhi]
      apply congrFun
      apply runIndices_congr
      intro i
      exact ih b' ((v, v') :: σ) _ _ hb (binderOK_keys hok hk) (good_binder hok hg)
        (rel_binder hr hok hg (dom_loop (fun x hx hxv ↦ by
            simp only [free, List.mem_append]
            exact .inr ((mem_free b [v] x).mpr ⟨hx, by simpa using! hxv⟩))
          (fun n hn ↦ by simp [callNames, hn])) _)
  | forRangeDown v hi b ih =>
      intro p' σ c c' h hk hg hr
      cases p' <;> simp only [alphaB, isLeafB, Bool.false_and, Bool.false_eq_true,
        Bool.and_eq_true, beq_iff_eq] at h
      rename_i v' hi' b'
      obtain ⟨⟨rfl, hok⟩, hb⟩ := h
      funext s
      have hhi := hr.index hi fun x hx ↦ by simp [dom, free, hx]
      simp only [evalBody, hhi]
      apply congrFun
      apply runIndices_congr
      intro i
      exact ih b' ((v, v') :: σ) _ _ hb (binderOK_keys hok hk) (good_binder hok hg)
        (rel_binder hr hok hg (dom_loop (fun x hx hxv ↦ by
            simp only [free, List.mem_append]
            exact .inr ((mem_free b [v] x).mpr ⟨hx, by simpa using! hxv⟩))
          (fun n hn ↦ by simp [callNames, hn])) _)
  | call name args m =>
      intro p' σ c c' h hk hg hr
      cases p' <;> simp only [alphaB, isLeafB, Bool.false_and, Bool.false_eq_true,
        Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      rw [h1, h2, h3]
      funext s
      simp only [evalBody]
      rw [hcall σ c c' name args m hg hk hr]
  | gate g =>
      intro p' σ c c' h hk hg hr
      rw [alphaB_leaf rfl h, evalBody_leaf _ _ _ _ (by rfl), evalBody_leaf _ _ _ _ rfl]
      exact hleaf σ c c' _ rfl (hr.mono fun x hx ↦ by simp [dom, hx])
  | rot r =>
      intro p' σ c c' h hk hg hr
      rw [alphaB_leaf rfl h, evalBody_leaf _ _ _ _ (by rfl), evalBody_leaf _ _ _ _ rfl]
      exact hleaf σ c c' _ rfl (hr.mono fun x hx ↦ by simp [dom, hx])
  | meas q d =>
      intro p' σ c c' h hk hg hr
      rw [alphaB_leaf rfl h, evalBody_leaf _ _ _ _ (by rfl), evalBody_leaf _ _ _ _ rfl]
      exact hleaf σ c c' _ rfl (hr.mono fun x hx ↦ by simp [dom, hx])
  | measP fs d =>
      intro p' σ c c' h hk hg hr
      rw [alphaB_leaf rfl h, evalBody_leaf _ _ _ _ (by rfl), evalBody_leaf _ _ _ _ rfl]
      exact hleaf σ c c' _ rfl (hr.mono fun x hx ↦ by simp [dom, hx])
  | frameP fs =>
      intro p' σ c c' h hk hg hr
      rw [alphaB_leaf rfl h, evalBody_leaf _ _ _ _ (by rfl), evalBody_leaf _ _ _ _ rfl]
      exact hleaf σ c c' _ rfl (hr.mono fun x hx ↦ by simp [dom, hx])
  | frameC r =>
      intro p' σ c c' h hk hg hr
      rw [alphaB_leaf rfl h, evalBody_leaf _ _ _ _ (by rfl), evalBody_leaf _ _ _ _ rfl]
      exact hleaf σ c c' _ rfl (hr.mono fun x hx ↦ by simp [dom, hx])
  | prepMagic sp d =>
      intro p' σ c c' h hk hg hr
      rw [alphaB_leaf rfl h, evalBody_leaf _ _ _ _ (by rfl), evalBody_leaf _ _ _ _ rfl]
      exact hleaf σ c c' _ rfl (hr.mono fun x hx ↦ by simp [dom, hx])
  | prepAutoCcz d =>
      intro p' σ c c' h hk hg hr
      rw [alphaB_leaf rfl h, evalBody_leaf _ _ _ _ (by rfl), evalBody_leaf _ _ _ _ rfl]
      exact hleaf σ c c' _ rfl (hr.mono fun x hx ↦ by simp [dom, hx])
  | condNot dst b _ =>
      intro p' σ c c' h _ _ _
      cases p' <;> simp only [alphaB, Bool.false_eq_true] at h
  | ppmRot ng ax e mg al ah cl ch =>
      intro p' σ c c' h hk hg hr
      rw [alphaB_leaf rfl h, evalBody_leaf _ _ _ _ (by rfl), evalBody_leaf _ _ _ _ rfl]
      exact hleaf σ c c' _ rfl (hr.mono fun x hx ↦ by simp [dom, hx])
  | parityC v n s q d =>
      intro p' σ c c' h hk hg hr
      rw [alphaB_leaf rfl h, evalBody_leaf _ _ _ _ (by rfl), evalBody_leaf _ _ _ _ rfl]
      exact hleaf σ c c' _ rfl (hr.mono fun x hx ↦ by simp [dom, hx])

end sound2






section sound3

open FormalRV.QParamPPM.Instrument

theorem keys_zip {β : Type} : ∀ (ps : List String) (vs : List β), vs.length = ps.length →
    (ps.zip vs).map Prod.fst = ps
  | [], _, _ => rfl
  | p :: ps, v :: vs, h => by
      simp only [List.zip_cons_cons, List.map_cons, List.length_cons, Nat.add_right_cancel_iff] at h ⊢
      rw [keys_zip ps vs h]
  | _ :: _, [], h => by simp at h

theorem rn_zip_mem : ∀ (ps ps' : List String) (a : String), ps'.length = ps.length → a ∈ ps →
    (a, rn (ps.zip ps') a) ∈ ps.zip ps'
  | [], _, _, _, h => by cases h
  | p :: ps, p' :: ps', a, hl, ha => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.zip_cons_cons, List.mem_cons]
      rw [rn_cons]
      by_cases hap : a = p
      · subst hap; simp
      · rw [ite_eq_right hap]
        exact .inr (rn_zip_mem ps ps' a hl (by simpa [hap] using ha))
  | _ :: _, [], _, hl, _ => by simp at hl

/-- Formals renamed injectively carry the same actual values. -/
theorem get_zip_ren : ∀ (ps ps' : List String) (vs : List Nat) (E E' : VarEnv) (a : String),
    ps'.length = ps.length → vs.length = ps.length →
    (∀ q ∈ ps.zip ps', ∀ r ∈ ps.zip ps', (q.2 = r.2 ↔ q.1 = r.1)) → a ∈ ps →
    ScalarEnv.get (ps'.zip vs ++ E') (rn (ps.zip ps') a) = ScalarEnv.get (ps.zip vs ++ E) a
  | [], _, _, _, _, _, _, _, _, h => by cases h
  | p :: ps, p' :: ps', v :: vs, E, E', a, hl, hv, hinj, ha => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl hv
      simp only [List.zip_cons_cons, List.cons_append]
      rw [rn_cons, get_cons, get_cons]
      by_cases hap : a = p
      · subst hap; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right hap, ite_eq_right hap]
        have ha' : a ∈ ps := by simpa [hap] using ha
        have hmem := rn_zip_mem ps ps' a hl ha'
        have hne : rn (ps.zip ps') a ≠ p' := fun e ↦ hap ((hinj (a, rn (ps.zip ps') a)
          (by simp [List.zip_cons_cons, hmem]) (p, p') (by simp [List.zip_cons_cons])).mp e)
        rw [ite_eq_right hne]
        exact get_zip_ren ps ps' vs E E' a hl hv
          (fun q hq r hr ↦ hinj q (by simp [List.zip_cons_cons, hq]) r
            (by simp [List.zip_cons_cons, hr])) ha'
  | _ :: _, [], _, _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, _ :: _, [], _, _, _, _, hv, _, _ => by simp at hv

theorem find_twin_none : ∀ (gs gs' : PPMGadgetEnv) (name : String), gs'.length = gs.length →
    (∀ q ∈ gs.zip gs', q.2.name = q.1.name) → gs.find? (·.name == name) = none →
    gs'.find? (·.name == name) = none
  | [], [], _, _, _, _ => rfl
  | g :: gs, g' :: gs', name, hl, hn, hf => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have hgg : g'.name = g.name := hn (g, g') (by simp [List.zip_cons_cons])
      simp only [List.find?_cons] at hf ⊢
      rw [hgg]
      split at hf
      · cases hf
      · exact find_twin_none gs gs' name hl
          (fun q hq ↦ hn q (by simp [List.zip_cons_cons, hq])) hf
  | [], _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _ => by simp at hl

theorem find_twin_some : ∀ (gs gs' : PPMGadgetEnv) (name : String) (g : PPMGadget),
    gs'.length = gs.length → (∀ q ∈ gs.zip gs', q.2.name = q.1.name) →
    gs.find? (·.name == name) = some g →
    ∃ g', gs'.find? (·.name == name) = some g' ∧ (g, g') ∈ gs.zip gs'
  | [], _, _, _, _, _, hf => by cases hf
  | h :: gs, h' :: gs', name, g, hl, hn, hf => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have hgg : h'.name = h.name := hn (h, h') (by simp [List.zip_cons_cons])
      simp only [List.find?_cons] at hf ⊢
      rw [hgg]
      split at hf
      · simp only [Option.some.injEq] at hf
        subst hf
        exact ⟨h', rfl, by simp [List.zip_cons_cons]⟩
      · obtain ⟨g', hf', hmem⟩ := find_twin_some gs gs' name g hl
          (fun q hq ↦ hn q (by simp [List.zip_cons_cons, hq])) hf
        exact ⟨g', hf', by simp [List.zip_cons_cons, hmem]⟩
  | _ :: _, [], _, _, hl, _, _ => by simp at hl

theorem gadgetOK_spec {R : String → List String} {g g' : PPMGadget} (h : gadgetOK R g g' = true) :
    g'.name = g.name ∧ g'.params.length = g.params.length ∧
    (∀ q ∈ g.params.zip g'.params, q.1 ≠ idxVar ∧ q.2 ≠ idxVar ∧
      (q.2 = q.1 ∨ (q.1 ∉ below R g.body ∧ q.2 ∉ below R g.body))) ∧
    (∀ q ∈ g.params.zip g'.params, ∀ r ∈ g.params.zip g'.params, (q.2 = r.2 ↔ q.1 = r.1)) ∧
    (∀ y ∈ free g.params g.body, y ∉ g'.params) ∧
    alphaB R (g.params.zip g'.params) g.body g'.body = true := by
  simp only [gadgetOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hn, hl⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
  refine ⟨hn, hl, fun q hq ↦ ?_, fun q hq r hr ↦ ?_, fun y hy ↦ ?_, h4⟩
  · simpa [or_assoc, and_assoc] using h1 q hq
  · simpa using h2 q hq r hr
  · simpa using h3 y hy

theorem readsClosed_spec {R : String → List String} {gs : PPMGadgetEnv}
    (h : readsClosedB R gs = true) :
    ∀ g ∈ gs, (∀ y ∈ free g.params g.body, y ∈ R g.name) ∧ ∀ y ∈ below R g.body, y ∈ R g.name := by
  intro g hg
  have := List.all_eq_true.mp h g hg
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at this
  exact this

/-- **α-variant programs run alike** at every call budget. -/
theorem eval_alpha {α : Type*} (leaf : LeafAlgebra α) (hleaf : RespectsRen leaf)
    (R : String → List String) (gs gs' : PPMGadgetEnv) (hlen : gs'.length = gs.length)
    (hclosed : readsClosedB R gs = true)
    (hok : ∀ q ∈ gs.zip gs', gadgetOK R q.1 q.2 = true) :
    ∀ (fuel : Nat) (p p' : QParamPPMAST) (σ : Ren) (c c' : Context),
      alphaB R σ p p' = true → keysOK σ = true →
      Good (below R p) σ → Rel σ (dom R p) c c' →
        eval leaf gs' fuel c' p' = eval leaf gs fuel c p := by
  have hnames : ∀ q ∈ gs.zip gs', q.2.name = q.1.name := fun q hq ↦ (gadgetOK_spec (hok q hq)).1
  intro fuel
  induction fuel with
  | zero =>
      intro p p' σ c c' h hk hg hr
      simp only [eval]
      exact evalBody_alpha leaf hleaf R _ _ (fun _ _ _ _ _ _ _ _ _ ↦ rfl) p p' σ c c' h hk hg hr
  | succ fuel ih =>
      intro p p' σ c c' h hk hg hr
      simp only [eval]
      refine evalBody_alpha leaf hleaf R _ _ ?_ p p' σ c c' h hk hg hr
      intro σ c c' name args m hgood hk hr
      funext s
      cases hf : gs.find? (fun g ↦ g.name == name) with
      | none => simp only [find_twin_none gs gs' name hlen hnames hf]
      | some g =>
          obtain ⟨g', hf', hmem⟩ := find_twin_some gs gs' name g hlen hnames hf
          simp only [hf']
          obtain ⟨_, hl, hkeep, hinj, hcap, halpha⟩ := gadgetOK_spec (hok _ hmem)
          dsimp only at hl hkeep hinj hcap halpha
          have hg : g ∈ gs := (List.of_mem_zip hmem).1
          have hgn : g.name = name := by simpa using List.find?_some hf
          obtain ⟨hcf, hcb⟩ := readsClosed_spec hclosed g hg
          -- what the callee reads is what the call reads
          have hcallR : ∀ y ∈ R g.name, y ∈ below R (.call name args m) := fun y hy ↦ by
            simp only [below, callNames, List.flatMap_cons, List.flatMap_nil, List.append_nil]
            rw [← hgn]; exact hy
          rw [hl, List.length_map]
          split_ifs with harity
          · have hvals : (args.map (renE σ)).map c'.index = args.map c.index := by
              rw [List.map_map]
              apply List.map_congr_left
              intro e he
              exact hr.index e fun x hx ↦ by
                simp only [dom, free, List.mem_append, List.mem_flatMap]
                exact .inl (.inl ⟨e, he, (mem_freeVars e [] x).mpr ⟨hx, by simp⟩⟩)
            refine congrFun (ih g.body g'.body (g.params.zip g'.params) _ _ halpha ?_ ?_ ?_) s
            · simp only [keysOK, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq]
              exact fun q hq ↦ ⟨(hkeep q hq).1, (hkeep q hq).2.1⟩
            · intro y hy
              apply rn_fixed
              intro q hq hqy
              rcases (hkeep q hq).2.2 with e | ⟨e, _⟩
              · rw [e, hqy]
              · exact absurd (hqy ▸ hy) e
            · refine ⟨hr.aenv, ?_, fun x hx ↦ ?_⟩
              · funext i
                show (mapAt c' (renM σ m) i).bind c'.place = (mapAt c m i).bind c.place
                rw [hr.mapAt hk m (fun x hx ↦ by simp [dom, free, hx]) i, hr.place]
              · show ScalarEnv.get (g'.params.zip ((args.map (renE σ)).map c'.index) ++ c'.env)
                    (rn (g.params.zip g'.params) x) =
                  ScalarEnv.get (g.params.zip (args.map c.index) ++ c.env) x
                rw [hvals]
                by_cases hxp : x ∈ g.params
                · exact get_zip_ren _ _ _ _ _ x hl (by rw [List.length_map]; exact harity.symm)
                    hinj hxp
                · have hkey : rn (g.params.zip g'.params) x = x := rn_not_key _ x (by
                    rw [keys_zip g.params g'.params hl]; exact hxp)
                  rw [hkey]
                  have hxR : x ∈ R g.name := by
                    simp only [dom, List.mem_append] at hx
                    rcases hx with hx | hx
                    · exact hcf x ((mem_free g.body g.params x).mpr ⟨hx, hxp⟩)
                    · exact hcb x hx
                  have hxp' : x ∉ g'.params := by
                    simp only [dom, List.mem_append] at hx
                    rcases hx with hx | hx
                    · exact hcap x ((mem_free g.body g.params x).mpr ⟨hx, hxp⟩)
                    · intro hx'
                      obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hx'
                      have hq : (g.params[i]'(by omega), g'.params[i]) ∈ g.params.zip g'.params :=
                        List.mem_iff_getElem.mpr ⟨i, by simp [hl]; omega, by simp⟩
                      rcases (hkeep _ hq).2.2 with e | ⟨_, e⟩
                      · have e' : g'.params[i] = g.params[i] := e
                        exact hxp (by rw [← hix, e']; exact List.getElem_mem _)
                      · exact e (hix ▸ hx)
                  rw [get_append_of_not_mem _ _ x (by
                        rw [keys_zip g'.params _ (by rw [List.length_map]; omega)]; exact hxp'),
                    get_append_of_not_mem _ _ x (by
                        rw [keys_zip g.params _ (by rw [List.length_map]; exact harity.symm)]
                        exact hxp)]
                  have := hr.vars x (by simp only [dom, List.mem_append]; exact .inr (hcallR x hxR))
                  rwa [hgood x (hcallR x hxR)] at this
          · rfl

/-- **Hygiene is invisible to the source semantics**: a checked renaming runs exactly as the
original, at every call budget and from every context. -/
theorem eval_hygiene {α : Type*} (leaf : LeafAlgebra α) (hleaf : RespectsRen leaf)
    {gs gs' : PPMGadgetEnv} {p p' : QParamPPMAST} (h : hygieneOK gs gs' p p' = true)
    (fuel : Nat) (ctx : Context) : eval leaf gs' fuel ctx p' = eval leaf gs fuel ctx p := by
  simp only [hygieneOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hl, hcl⟩, hok⟩, hp⟩ := h
  exact eval_alpha leaf hleaf _ gs gs' hl hcl hok fuel p p' [] ctx ctx hp rfl (fun _ _ ↦ rfl)
    ⟨rfl, rfl, fun _ _ ↦ rfl⟩

end sound3


section leaf

open FormalRV.QParamPPM.Instrument

theorem sourceWord_ren (dc lw : Nat) {σ : Ren} {D : List String} {c c' : Context}
    (hr : Rel σ D c c') (f : PFactorS) (hf : ∀ x ∈ f.qubit.freeVars [], x ∈ D) :
    CanonicalSourceExecution.sourceWord dc lw c' (renF σ f) =
      CanonicalSourceExecution.sourceWord dc lw c f := by
  simp only [CanonicalSourceExecution.sourceWord, renF, hr.site f.reg f.qubit hf]
  rfl

theorem sourceWords_ren (dc lw : Nat) {σ : Ren} {D : List String} {c c' : Context}
    (hr : Rel σ D c c') : ∀ fs : List PFactorS, (∀ f ∈ fs, ∀ x ∈ f.qubit.freeVars [], x ∈ D) →
      CanonicalSourceExecution.sourceWords dc lw c' (fs.map (renF σ)) =
        CanonicalSourceExecution.sourceWords dc lw c fs
  | [], _ => rfl
  | f :: fs, h => by
      have ih := sourceWords_ren dc lw hr fs fun g hg ↦ h g (List.mem_cons_of_mem _ hg)
      simp only [CanonicalSourceExecution.sourceWords, List.map_cons, List.mapM_cons] at ih ⊢
      rw [sourceWord_ren dc lw hr f (h f (List.mem_cons_self ..)), ih]

/-- **The canonical source leaf respects renaming.** -/
theorem sourceLeaf_respects (dc lw : Nat) :
    RespectsRen (CanonicalPreparation.sourceLeaf dc lw) := by
  intro σ c c' p hp hr
  funext s
  have hin : ∀ e ∈ expressions p, ∀ x ∈ e.freeVars [], x ∈ free [] p := by
    intro e he x hx
    cases p <;> simp only [isLeafB, Bool.false_eq_true] at hp <;>
      simp only [free] <;> first
        | exact List.mem_flatMap.mpr ⟨e, he, hx⟩
        | exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, he, hx⟩))
  have hfs : ∀ fs : List PFactorS, (∀ f ∈ fs, f.qubit ∈ expressions p) →
      ∀ f ∈ fs, ∀ x ∈ f.qubit.freeVars [], x ∈ free [] p :=
    fun fs hsub f hf x hx ↦ hin _ (hsub f hf) x hx
  cases p with
  | prepMagic sp d =>
      have hd := hr.index d (hin d (by simp [expressions]))
      simp only [renLeaf, CanonicalPreparation.sourceLeaf, hd]
  | meas q d =>
      have hq : ∀ f ∈ ExecutionMatch.ordinaryFactors q, ∀ x ∈ f.qubit.freeVars [],
        x ∈ free [] (.meas q d) :=
        hfs _ fun f hf ↦ by simp [ExecutionMatch.ordinaryFactors] at hf; simp [hf, expressions]
      have hw := sourceWords_ren dc lw hr _ hq
      have hd := hr.index d (hin d (by simp [expressions]))
      simp only [ExecutionMatch.ordinaryFactors, List.map_cons, List.map_nil, renF] at hw
      simp only [renLeaf, CanonicalPreparation.sourceLeaf, CanonicalSourceExecution.sourceLeaf,
        ExecutionMatch.ordinaryFactors, hw, hd]
  | measP fs d =>
      have hw := sourceWords_ren dc lw hr fs (hfs fs fun f hf ↦ by
        simp [expressions, List.mem_map]; exact .inr ⟨f, hf, rfl⟩)
      have hd := hr.index d.idx (hin d.idx (by simp [expressions]))
      simp only [renLeaf, CanonicalPreparation.sourceLeaf, CanonicalSourceExecution.sourceLeaf,
        renS, hw, hd]
  | frameP fs =>
      have hw := sourceWords_ren dc lw hr fs (hfs fs fun f hf ↦ by
        simp [expressions, List.mem_map]; exact ⟨f, hf, rfl⟩)
      simp only [renLeaf, CanonicalPreparation.sourceLeaf, CanonicalSourceExecution.sourceLeaf, hw]
  | ppmRot ng ax e mg al ah cl ch =>
      have hw := sourceWords_ren dc lw hr ax (hfs ax fun f hf ↦ by
        simp only [expressions, List.mem_append]
        exact .inr (List.mem_map.mpr ⟨f, hf, rfl⟩))
      have he := hr.index e (hin e (by simp [expressions]))
      simp only [renLeaf, CanonicalPreparation.sourceLeaf, CanonicalSourceExecution.sourceLeaf,
        hw, he]
  | gate g => rfl
  | rot r => rfl
  | frameC r => rfl
  | parityC v n s q d => rfl
  -- the canonical source leaf has no `|AutoCCZ>` carrier yet: both sides are its error
  | prepAutoCcz d => rfl
  | _ => simp [isLeafB] at hp

end leaf

end FormalRV.Compile.Passes.Hygiene
