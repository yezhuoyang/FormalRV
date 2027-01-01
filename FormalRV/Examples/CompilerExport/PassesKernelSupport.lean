import FormalRV.Examples.CompilerExport.PassesCallValidation
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Compile.Code.CodeInterpretation
import FormalRV.Compile.Passes.Validate.ValidateRenamed
import FormalRV.QParamSpec.Core.ProgramSource

/-!
# Kernel checks of large artifacts: support

The large programs (`DJ`, `Grover`, `Lookup`, `MeasAdder`, `Shor`, the gadget libraries) are too
big for the reflection commands of the small examples: those compile each artifact's text and
tree to bytecode, which takes far longer than the kernel check itself.  Here:

- the texts are kernel-only definitions (`artifact_proof_text_def`);
- the syntax trees are parsed from the files by the compiled readers while elaborating, and added
  as kernel-only definitions (`qec_tree_def`, `source_tree_def`, `header_tree_def`).  These
  commands prove nothing;
- each example proves in the kernel that the readers map the texts to those trees, and that the
  printed program validates against its source (`validateHygienicFile`).
-/

namespace FormalRV.CompilerArtifactTests.PassesKernelSupport

open Lean Elab Command Term Meta
open FormalRV.Compile FormalRV.Compile.Passes FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.Select (VGadget vbinders vbelow rvDatabase)
open FormalRV.QParamPPM (QParamPPMAST PPMGadgetEnv)
open FormalRV.CompilerArtifactTests.PassesCallValidation (sourceProgram)

deriving instance Lean.ToExpr for Hygiene.Header

/-- A source file's hygiene header: its parameters, register sizes and witness names. -/
def sourceHeader (text : String) : Option Hygiene.Header :=
  (ArtifactRead.source text).map fun f ↦
    ⟨f.params, f.progQubits, f.progBits, (f.witnessDecl.getD []).map (·.1)⟩

/-- R1's merged type names: `merged` and the arity, renamed when it collides with the code. -/
def mergedName (code : FormalRV.QParamQEC.Syntax.CodeBlock) (n : Nat) : String :=
  let c := "merged" ++ toString n
  if c.toLower = code.name.toLower then c ++ "_surgery" else c

/-- Validate a printed program against its source, through hygiene: one declared code, `d`
rounds per surgery, the registers the printed file keeps, data family `LogicData`. -/
def validateHygienicFile (h : Hygiene.Header) (s : PPMGadgetEnv × QParamPPMAST)
    (t : FormalRV.QParamQEC.Syntax.File) : Bool :=
  match t.codes with
  | [code] =>
      validateHygienic "LogicData" ⟨code.d, mergedName code, keptRegs t.gadgets t.body,
        fun _ ↦ none, fun _ ↦ false, true⟩ code.stabs.length code.k h s.1 s.2 t.gadgets t.body
  | _ => false

/-! ### The check in parts

The kernel keeps every intermediate term of one declaration's check until the declaration is
done.  For the larger programs the whole validation exceeds the memory bound of a Lean process
(`-M 8000`), while every gadget alone fits.  So the examples check the parts below, each in its
own declaration, and `validateHygienicFile_of_parts` assembles them: a proof that evaluates
nothing. -/

/-- The one declared code of a printed file, and R1's protocol for it. -/
def fileSetup (t : FormalRV.QParamQEC.Syntax.File) :
    Option (FormalRV.QParamQEC.Syntax.CodeBlock × Protocol) :=
  match t.codes with
  | [code] => some (code, ⟨code.d, mergedName code, keptRegs t.gadgets t.body, fun _ ↦ none,
    fun _ ↦ false, true⟩)
  | _ => none

/-- The certificate of the gadgets `G` (a renamed source's). -/
def certOf (G : PPMGadgetEnv) (t : FormalRV.QParamQEC.Syntax.File) : Option Certificate :=
  (fileSetup t).bind fun cp ↦ certify "LogicData" cp.2 cp.1.stabs.length cp.1.k G

/-- A program's gadgets as R1 renames them. -/
def renamed (h : Hygiene.Header) (s : PPMGadgetEnv × QParamPPMAST) : PPMGadgetEnv :=
  (hygienic h s.1 s.2).1

/-- The renaming is invisible to the source semantics. -/
def partHyg (h : Hygiene.Header) (s : PPMGadgetEnv × QParamPPMAST) : Bool :=
  Hygiene.hygieneOK s.1 (hygienic h s.1 s.2).1 s.2 (hygienic h s.1 s.2).2

/-- The certificate summarises `n` gadgets. -/
def partCount (G : PPMGadgetEnv)
    (t : FormalRV.QParamQEC.Syntax.File) (n : Nat) : Bool :=
  match fileSetup t, certOf G t with
  | some _, some c => c.entries.length == n
  | _, _ => false

/-- The `j`-th summarised gadget checks against its printed body. -/
def partGadget (G : PPMGadgetEnv)
    (t : FormalRV.QParamQEC.Syntax.File) (j : Nat) : Bool :=
  match fileSetup t, certOf G t with
  | some (code, π), some c =>
      match c.entries[j]? with
      | some e => checkGadget "LogicData" π code.stabs.length (sumsOf c.entries) c.reads.get c.vgs
          t.gadgets e.1 e.2
      | none => true
  | _, _ => false

/-- Everything else: the certificate's closure and globals, the binders, the program body. -/
def partRest (h : Hygiene.Header) (s : PPMGadgetEnv × QParamPPMAST)
    (t : FormalRV.QParamQEC.Syntax.File) : Bool :=
  match fileSetup t, certOf (renamed h s) t with
  | some (code, π), some c =>
      vclosedB c.reads c.vgs && readsB c.reads &&
        bindersB "LogicData" code.k π.eligible c.reads.get (hygienic h s.1 s.2).2 &&
        validateBody "LogicData" π code.stabs.length code.k (sumsOf c.entries)
          (programCeiling "LogicData" code.k π.eligible c.entries (hygienic h s.1 s.2).2)
          (hygienic h s.1 s.2).2 t.body
  | _, _ => false

/-- **The parts make the whole.** -/
theorem validateHygienicFile_of_parts {h : Hygiene.Header} {s : PPMGadgetEnv × QParamPPMAST}
    {t : FormalRV.QParamQEC.Syntax.File} (n : Nat) (hh : partHyg h s = true)
    (hn : partCount (renamed h s) t n = true)
    (hg : ∀ j < n, partGadget (renamed h s) t j = true)
    (hr : partRest h s t = true) : validateHygienicFile h s t = true := by
  rcases hs : fileSetup t with _ | ⟨code, π⟩
  · simp [partCount, hs] at hn
  rcases hc : certOf (renamed h s) t with _ | c
  · simp [partCount, hs, hc] at hn
  have hcodes : t.codes = [code] ∧
      π = ⟨code.d, mergedName code, keptRegs t.gadgets t.body, fun _ ↦ none, fun _ ↦ false,
      true⟩ := by
    unfold fileSetup at hs
    split at hs
    · rename_i code' hcode
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨hcode, rfl⟩
    · cases hs
  obtain ⟨hcodes, rfl⟩ := hcodes
  have hcert : certify "LogicData"
      ⟨code.d, mergedName code, keptRegs t.gadgets t.body, fun _ ↦ none, fun _ ↦ false, true⟩
      code.stabs.length code.k (hygienic h s.1 s.2).1 = some c := by
    simpa [certOf, renamed, hs] using hc
  simp only [partCount, hs, hc, beq_iff_eq] at hn
  simp only [partRest, hs, hc, Bool.and_eq_true] at hr
  obtain ⟨⟨⟨hcl, hrd⟩, hbd⟩, hbody⟩ := hr
  unfold validateHygienicFile
  rw [hcodes]
  simp only [validateHygienic, Bool.and_eq_true]
  refine ⟨hh, ?_⟩
  unfold validateProgram
  rw [hcert]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, hcl⟩, hrd⟩, hbd⟩, hbody⟩
  unfold checkGadgets
  rw [List.all_eq_true]
  intro e he
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem he
  have hpart := hg j (hn ▸ hj)
  simp only [partGadget, hs, hc, List.getElem?_eq_getElem hj, hje] at hpart
  exact hpart

/-! ### Libraries -/

/-- Validate a printed library against its source gadgets, through hygiene. -/
def validateLibraryFile (h : Hygiene.Header) (gs : PPMGadgetEnv)
    (t : FormalRV.QParamQEC.Syntax.File) : Bool :=
  match fileSetup t with
  | some (code, π) =>
      validateLibraryHygienic "LogicData" π code.stabs.length code.k h gs t.gadgets
  | none => false

/-- A library's gadgets as R1 renames them. -/
def libRenamed (h : Hygiene.Header) (gs : PPMGadgetEnv) : PPMGadgetEnv :=
  (Hygiene.normalize h gs none).1

/-- The library's renaming is invisible to the source semantics. -/
def partLibHyg (h : Hygiene.Header) (gs : PPMGadgetEnv) : Bool :=
  gadgetsHygienic gs (libRenamed h gs)

/-- Everything else: every gadget summarised, the certificate's closure and globals. -/
def partLibRest (G : PPMGadgetEnv) (t : FormalRV.QParamQEC.Syntax.File) : Bool :=
  match fileSetup t, certOf G t with
  | some _, some c =>
      c.vgs.all (fun vg ↦ c.entries.any (·.1 == vg.name)) && vclosedB c.reads c.vgs &&
        readsB c.reads
  | _, _ => false

/-- **The parts make the whole library.** -/
theorem validateLibraryFile_of_parts {h : Hygiene.Header} {gs : PPMGadgetEnv}
    {t : FormalRV.QParamQEC.Syntax.File} (n : Nat) (hh : partLibHyg h gs = true)
    (hn : partCount (libRenamed h gs) t n = true)
    (hg : ∀ j < n, partGadget (libRenamed h gs) t j = true)
    (hr : partLibRest (libRenamed h gs) t = true) : validateLibraryFile h gs t = true := by
  rcases hs : fileSetup t with _ | ⟨code, π⟩
  · simp [partCount, hs] at hn
  rcases hc : certOf (libRenamed h gs) t with _ | c
  · simp [partCount, hs, hc] at hn
  have hcert : certify "LogicData" π code.stabs.length code.k (libRenamed h gs) = some c := by
    simpa [certOf, hs] using hc
  simp only [partCount, hs, hc, beq_iff_eq] at hn
  simp only [partLibRest, hs, hc, Bool.and_eq_true] at hr
  obtain ⟨⟨hall, hcl⟩, hrd⟩ := hr
  simp only [validateLibraryFile, hs, validateLibraryHygienic, Bool.and_eq_true]
  refine ⟨hh, ?_⟩
  unfold validateLibrary
  rw [show (Hygiene.normalize h gs none).1 = libRenamed h gs from rfl, hcert]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨hall, ?_⟩, hcl⟩, hrd⟩
  unfold checkGadgets
  rw [List.all_eq_true]
  intro e he
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem he
  have hpart := hg j (hn ▸ hj)
  simp only [partGadget, hs, hc, List.getElem?_eq_getElem hj, hje] at hpart
  exact hpart

/-! ### One gadget in parts

The conversion check of a large gadget normalises every index expression of its laid-out body;
at a few hundred statements that alone exceeds the memory bound.  So a gadget is checked as
`checkGadgetCore` (everything but the conversion), and the conversion as the equality of its
normalised items, chunk by chunk. -/

/-- `checkGadget`, without the conversion of the laid-out body to the printed one. -/
def checkGadgetCore (fam : String) (π : Protocol) (nchecks : Nat) (sums : String → Option GSum)
    (R : String → List String) (vgs : List VGadget) (qgs : List FormalRV.QParamQEC.Syntax.Gadget)
    (g : String) (sg : GSum) : Bool :=
  match vgs.find? (fun h ↦ h.name == g), qgs.find? (fun h ↦ h.gname == g) with
  | some vg, some qg =>
      decide (vg.params = sg.params) && goodFormalsB qg.gformals sg.params &&
      (match derive fam π nchecks sums sg.ceiling [] ⟨zeroCursors, [], [], 0, sg.finish.mirror⟩ 0
          vg.body with
       | some (_, Γf, _) => KEq.lstate Γf sg.finish
       | none => false) &&
      sg.params.all (fun x ↦ !baseNames.contains x && !(R g).contains x) &&
      (vbinders vg.body).all (fun x ↦ !(vbelow R vg.body).contains x) &&
      sg.params.all (fun x ↦ !(vbelow R vg.body).contains x) &&
      sg.finish.freeVars.all (fun x ↦
        sg.params.contains x || x == rvDatabase || (R g).contains x) &&
      (sg.depth.freeVars []).all (fun x ↦ sg.params.contains x || x == rvDatabase ||
        (R g).contains x) &&
      (match sg.recur with
       | none => true
       | some ri => recOK sg ri (selfSites g vg.body) &&
           ri.solved.freeVars.all (scopedB sg (R g)) && pbarOK ri.pbar sg.finish.ports)
  | _, _ => false

/-- A gadget's laid-out body and its printed body. -/
def gadgetBodies (fam : String) (π : Protocol) (nchecks : Nat) (sums : String → Option GSum)
    (vgs : List VGadget) (qgs : List FormalRV.QParamQEC.Syntax.Gadget) (g : String) (sg : GSum) :
    Option (FormalRV.QParamQEC.Syntax.Prog × FormalRV.QParamQEC.Syntax.Prog) :=
  match vgs.find? (fun h ↦ h.name == g), qgs.find? (fun h ↦ h.gname == g) with
  | some vg, some qg =>
      (derive fam π nchecks sums sg.ceiling [] ⟨zeroCursors, [], [], 0, sg.finish.mirror⟩ 0
        vg.body).map fun r ↦ (r.1, qg.gbody)
  | _, _ => none

theorem checkGadget_of_core {fam : String} {π : Protocol} {nchecks : Nat}
    {sums : String → Option GSum} {R : String → List String} {vgs : List VGadget}
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget} {g : String} {sg : GSum}
    (hc : checkGadgetCore fam π nchecks sums R vgs qgs g sg = true)
    (hb : ∀ q q', gadgetBodies fam π nchecks sums vgs qgs g sg = some (q, q') →
      Conv.conv q q' = true) :
    checkGadget fam π nchecks sums R vgs qgs g sg = true := by
  unfold checkGadgetCore at hc
  unfold gadgetBodies at hb
  unfold checkGadget
  split at hc
  · rename_i vg qg hvg hqg
    rw [hvg, hqg]
    simp only [hvg, hqg] at hb
    simp only [Bool.and_eq_true] at hc ⊢
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hc
    refine ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, ?_⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    split at h3
    · rename_i q Γf k hd
      rw [hd]
      simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      simp only [Bool.and_eq_true]
      exact ⟨h3, hb q qg.gbody ⟨rfl, rfl⟩⟩
    · cases h3
  · cases hc

/-- One node of a program with its children left out. -/
inductive Node where
  | skip
  | stmt (s : FormalRV.QParamQEC.Syntax.Stmt)
  | seq
  | forRange (v : String) (lo hi : FormalRV.QEC.Parametric.IdxExpr)
  | call (name : String) (args : List FormalRV.QEC.Parametric.IdxExpr)
  | guard (sels : List FormalRV.QParamQEC.Syntax.CSel)
  deriving DecidableEq

/-- `Node` equality constructor by constructor (`KEq`). -/
def Node.beqK : Node → Node → Bool
  | .skip, .skip => true
  | .stmt s, .stmt s' => KEq.stmt s s'
  | .seq, .seq => true
  | .forRange v lo hi, .forRange v' lo' hi' =>
      decide (v = v') && KEq.nexpr lo lo' && KEq.nexpr hi hi'
  | .call n as, .call n' as' => decide (n = n') && KEq.listB KEq.nexpr as as'
  | .guard s, .guard s' => KEq.csels s s'
  | _, _ => false

theorem Node.beqK_iff (a b : Node) : Node.beqK a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [Node.beqK, KEq.listB_iff KEq.nexpr_iff, and_assoc]

/-- A program's nodes in pre-order. -/
def lin : FormalRV.QParamQEC.Syntax.Prog → List Node
  | .skip => [.skip]
  | .stmt s => [.stmt s]
  | .seq a b => .seq :: (lin a ++ lin b)
  | .forRange v lo hi b => .forRange v lo hi :: lin b
  | .call n args => [.call n args]
  | .guard sels b => .guard sels :: lin b

theorem lin_append_inj : ∀ (p p' : FormalRV.QParamQEC.Syntax.Prog) (r r' : List Node),
    lin p ++ r = lin p' ++ r' → p = p' ∧ r = r'
  | .skip, .skip, _, _, h => ⟨rfl, by simpa [lin] using h⟩
  | .stmt s, .stmt s', _, _, h => by
      simp only [lin, List.singleton_append, List.cons.injEq, Node.stmt.injEq] at h
      exact ⟨by rw [h.1], h.2⟩
  | .seq a b, .seq a' b', r, r', h => by
      simp only [lin, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      obtain ⟨rfl, h2⟩ := lin_append_inj a a' _ _ h
      obtain ⟨rfl, rfl⟩ := lin_append_inj b b' _ _ h2
      exact ⟨rfl, rfl⟩
  | .forRange v lo hi b, .forRange v' lo' hi' b', r, r', h => by
      simp only [lin, List.cons_append, List.cons.injEq, Node.forRange.injEq] at h
      obtain ⟨⟨rfl, rfl, rfl⟩, h2⟩ := h
      obtain ⟨rfl, rfl⟩ := lin_append_inj b b' _ _ h2
      exact ⟨rfl, rfl⟩
  | .call n args, .call n' args', _, _, h => by
      simp only [lin, List.singleton_append, List.cons.injEq, Node.call.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, h2⟩ := h
      exact ⟨rfl, h2⟩
  | .guard sels b, .guard sels' b', r, r', h => by
      simp only [lin, List.cons_append, List.cons.injEq, Node.guard.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      obtain ⟨rfl, rfl⟩ := lin_append_inj b b' _ _ h2
      exact ⟨rfl, rfl⟩
  | .skip, .stmt _, _, _, h | .skip, .seq _ _, _, _, h | .skip, .forRange _ _ _ _, _, _, h
  | .skip, .call _ _, _, _, h | .skip, .guard _ _, _, _, h
  | .stmt _, .skip, _, _, h | .stmt _, .seq _ _, _, _, h | .stmt _, .forRange _ _ _ _, _, _, h
  | .stmt _, .call _ _, _, _, h | .stmt _, .guard _ _, _, _, h
  | .seq _ _, .skip, _, _, h | .seq _ _, .stmt _, _, _, h | .seq _ _, .forRange _ _ _ _, _, _, h
  | .seq _ _, .call _ _, _, _, h | .seq _ _, .guard _ _, _, _, h
  | .forRange _ _ _ _, .skip, _, _, h | .forRange _ _ _ _, .stmt _, _, _, h
  | .forRange _ _ _ _, .seq _ _, _, _, h | .forRange _ _ _ _, .call _ _, _, _, h
  | .forRange _ _ _ _, .guard _ _, _, _, h
  | .call _ _, .skip, _, _, h | .call _ _, .stmt _, _, _, h | .call _ _, .seq _ _, _, _, h
  | .call _ _, .forRange _ _ _ _, _, _, h | .call _ _, .guard _ _, _, _, h
  | .guard _ _, .skip, _, _, h | .guard _ _, .stmt _, _, _, h | .guard _ _, .seq _ _, _, _, h
  | .guard _ _, .forRange _ _ _ _, _, _, h | .guard _ _, .call _ _, _, _, h => by
      simp [lin] at h

theorem lin_inj {p p' : FormalRV.QParamQEC.Syntax.Prog} (h : lin p = lin p') : p = p' :=
  (lin_append_inj p p' [] [] (by simpa using h)).1

/-- The nodes the conversion compares. -/
def linN (q : FormalRV.QParamQEC.Syntax.Prog) : List Node := lin (Conv.normal q)

/-- A node canonicalised as `Conv.cProg` canonicalises the program it belongs to. -/
def Node.c : Node → Node
  | .skip => .skip
  | .stmt s => .stmt (Conv.cStmt s)
  | .seq => .seq
  | .forRange v lo hi => .forRange v (Conv.ce lo) (Conv.ce hi)
  | .call n args => .call n (args.map Conv.ce)
  | .guard sels => .guard (sels.map Conv.cSel)

theorem ofItems_map_cProg : ∀ xs : List FormalRV.QParamQEC.Syntax.Prog,
    Conv.ofItems (xs.map Conv.cProg) = Conv.cProg (Conv.ofItems xs)
  | [] => rfl
  | [_] => rfl
  | _ :: y :: ys => by
      simp only [List.map_cons, Conv.ofItems, Conv.cProg]
      rw [← ofItems_map_cProg (y :: ys), List.map_cons]

theorem items_cProg : ∀ q : FormalRV.QParamQEC.Syntax.Prog,
    Conv.items (Conv.cProg q) = (Conv.items q).map Conv.cProg
  | .skip => rfl
  | .stmt _ => rfl
  | .seq a b => by simp only [Conv.cProg, Conv.items, items_cProg a, items_cProg b, List.map_append]
  | .forRange v lo hi b => by
      simp only [Conv.cProg, Conv.items, items_cProg b, ofItems_map_cProg, List.map_cons,
        List.map_nil]
  | .call _ _ => rfl
  | .guard sels b => by
      simp only [Conv.cProg, Conv.items, items_cProg b, ofItems_map_cProg, List.map_cons,
        List.map_nil]

theorem lin_cProg : ∀ p : FormalRV.QParamQEC.Syntax.Prog, lin (Conv.cProg p) = (lin p).map Node.c
  | .skip => rfl
  | .stmt _ => rfl
  | .seq a b => by simp only [Conv.cProg, lin, lin_cProg a, lin_cProg b, List.map_cons,
      List.map_append, Node.c]
  | .forRange v lo hi b => by simp only [Conv.cProg, lin, lin_cProg b, List.map_cons, Node.c]
  | .call _ _ => rfl
  | .guard sels b => by simp only [Conv.cProg, lin, lin_cProg b, List.map_cons, Node.c]

/-- A program's nodes flattened as `Conv.normal` flattens them, before canonicalisation. -/
def linR (q : FormalRV.QParamQEC.Syntax.Prog) : List Node := lin (Conv.ofItems (Conv.items q))

/-- The normal form's nodes are the flattened nodes, each canonicalised. -/
theorem linN_eq (q : FormalRV.QParamQEC.Syntax.Prog) : linN q = (linR q).map Node.c := by
  simp only [linN, Conv.normal, linR, items_cProg, ofItems_map_cProg, lin_cProg]

/-- Two nodes agree as they stand, or after canonicalisation. The structural test comes first, so
equal nodes are never normalised. -/
def nodeAgree (a b : Node) : Bool := Node.beqK a b || Node.beqK a.c b.c

theorem listB_agree_map : ∀ {l l' : List Node}, KEq.listB nodeAgree l l' = true →
    l.map Node.c = l'.map Node.c
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [KEq.listB] at h
  | _ :: _, [], h => by simp [KEq.listB] at h
  | a :: as, b :: bs, h => by
      simp only [KEq.listB, Bool.and_eq_true] at h
      simp only [List.map_cons, listB_agree_map h.2, List.cons.injEq, and_true]
      have e := h.1
      simp only [nodeAgree, Bool.or_eq_true, Node.beqK_iff] at e
      rcases e with e | e
      · rw [e]
      · exact e

/-- Nodes `[lo, lo + len)` agree, after canonicalisation where they differ as they stand. -/
def convChunk (q q' : FormalRV.QParamQEC.Syntax.Prog) (lo len : Nat) : Bool :=
  KEq.listB nodeAgree (((linR q).drop lo).take len) (((linR q').drop lo).take len)

/-- Equal numbers of nodes, at most `n`. -/
def convLen (q q' : FormalRV.QParamQEC.Syntax.Prog) (n : Nat) : Bool :=
  (linN q).length == (linN q').length && decide ((linN q').length ≤ n)

/-- The chunks `(start, length)`, consecutive from `lo`, reach `n`. -/
def coversB : Nat → List (Nat × Nat) → Nat → Bool
  | lo, [], n => decide (n ≤ lo)
  | lo, c :: cs, n => c.1 == lo && coversB (lo + c.2) cs n

theorem covers_of_coversB : ∀ (lo : Nat) (cuts : List (Nat × Nat)) (n : Nat),
    coversB lo cuts n = true → ∀ m, lo ≤ m → m < n → ∃ c ∈ cuts, c.1 ≤ m ∧ m < c.1 + c.2
  | lo, [], n, h, m, hlo, hn => by
      simp only [coversB, decide_eq_true_eq] at h; omega
  | lo, c :: cs, n, h, m, hlo, hn => by
      simp only [coversB, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hc, hcs⟩ := h
      by_cases hm : m < lo + c.2
      · exact ⟨c, List.mem_cons_self .., by omega, by omega⟩
      · obtain ⟨c', hc', h'⟩ := covers_of_coversB (lo + c.2) cs n hcs m (by omega) hn
        exact ⟨c', List.mem_cons_of_mem _ hc', h'⟩

theorem conv_of_chunks {q q' : FormalRV.QParamQEC.Syntax.Prog} (cuts : List (Nat × Nat))
    {n : Nat} (hcov : coversB 0 cuts n = true) (hl : convLen q q' n = true)
    (hc : ∀ i (hi : i < cuts.length), convChunk q q' cuts[i].1 cuts[i].2 = true) :
    Conv.conv q q' = true := by
  simp only [convLen, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
  obtain ⟨hlen, hn⟩ := hl
  have heq : linN q = linN q' := by
    apply List.ext_getElem hlen
    intro m hm hm'
    obtain ⟨c, hcm, hlo, hhi⟩ := covers_of_coversB 0 cuts n hcov m (Nat.zero_le _) (by omega)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcm
    have h := listB_agree_map (hc i hi)
    simp only [List.map_take, List.map_drop, ← linN_eq] at h
    have e3 := congrArg (fun l ↦ l[m - cuts[i].1]?) h
    have hr : m - cuts[i].1 < cuts[i].2 := by omega
    have hidx : cuts[i].1 + (m - cuts[i].1) = m := by omega
    simp only [List.getElem?_take, hr, ite_true, List.getElem?_drop, hidx] at e3
    rw [List.getElem?_eq_getElem hm, List.getElem?_eq_getElem hm'] at e3
    exact Option.some.inj e3
  simp only [Conv.conv, KEq.prog_iff]
  exact lin_inj heq

/-- The laid-out and printed bodies of the `j`-th summarised gadget. -/
def partBodies (G : PPMGadgetEnv)
    (t : FormalRV.QParamQEC.Syntax.File) (j : Nat) :
    Option (FormalRV.QParamQEC.Syntax.Prog × FormalRV.QParamQEC.Syntax.Prog) :=
  match fileSetup t, certOf G t with
  | some (code, π), some c =>
      match c.entries[j]? with
      | some e => gadgetBodies "LogicData" π code.stabs.length (sumsOf c.entries) c.vgs t.gadgets
          e.1 e.2
      | none => none
  | _, _ => none

/-- The `j`-th summarised gadget, all but its conversion. -/
def partGadgetCore (G : PPMGadgetEnv)
    (t : FormalRV.QParamQEC.Syntax.File) (j : Nat) : Bool :=
  match fileSetup t, certOf G t with
  | some (code, π), some c =>
      match c.entries[j]? with
      | some e => checkGadgetCore "LogicData" π code.stabs.length (sumsOf c.entries) c.reads.get
          c.vgs t.gadgets e.1 e.2
      | none => true
  | _, _ => false

/-- The `j`-th gadget's bodies have equally many nodes, at most `n`. -/
def partConvLen (G : PPMGadgetEnv)
    (t : FormalRV.QParamQEC.Syntax.File) (j n : Nat) : Bool :=
  match partBodies G t j with
  | some (q, q') => convLen q q' n
  | none => true

/-- The `j`-th gadget's bodies agree on nodes `[lo, lo + len)`. -/
def partConvChunk (G : PPMGadgetEnv)
    (t : FormalRV.QParamQEC.Syntax.File) (j lo len : Nat) : Bool :=
  match partBodies G t j with
  | some (q, q') => convChunk q q' lo len
  | none => true

theorem partGadget_of_parts {G : PPMGadgetEnv}
    {t : FormalRV.QParamQEC.Syntax.File} {j : Nat} (cuts : List (Nat × Nat)) (n : Nat)
    (hcov : coversB 0 cuts n = true)
    (hc : partGadgetCore G t j = true) (hl : partConvLen G t j n = true)
    (hk : ∀ i (hi : i < cuts.length), partConvChunk G t j cuts[i].1 cuts[i].2 = true) :
    partGadget G t j = true := by
  unfold partGadgetCore at hc
  unfold partGadget
  unfold partConvLen partConvChunk partBodies at *
  split at hc
  · rename_i code π c hs hc'
    simp only [hs, hc'] at hl hk ⊢
    split at hc
    · rename_i e he
      simp only [he] at hl hk ⊢
      refine checkGadget_of_core hc fun q q' hb ↦ ?_
      simp only [hb] at hl hk
      exact conv_of_chunks cuts hcov hl hk
    · rfl
  · cases hc

/-! ### Summaries given as data

`certify` lays out every gadget to find the summaries, and each part above recomputes it: for
the larger programs that alone exceeds the kernel's memory bound.  The parts below read the
summaries from a literal `E` instead (`cert_tree_def`, computed by the compiled evaluator while
elaborating).  The literal is not trusted: `validateHygienicFileWith` checks every summary as
`validateHygienicFile` does, and `compile_sound_hygienicWith` concludes from it what
`compile_sound_hygienic` concludes.

These parts also take the optional passes the printed file was compiled with (`FileOpts`): the
readout width of `dead-port-read` and the fusions, as the evaluation harnesses set them. -/

/-- R1's readout width (`Measurement_lowering.dead_port_readout`): one logical qubit, and the
logical-0 representative of the kind uniform and positive; the width is its support. -/
def readoutOf (code : FormalRV.QParamQEC.Syntax.CodeBlock) (kind : FormalRV.PPM.Prog.PKind) :
    Option Nat :=
  if code.k != 1 then none else
  let pk : Option FormalRV.PPM.PauliSem.Pauli := match kind with
    | .x => some .X | .z => some .Z | .y => none
  match pk, CodeInterpretation.selectedLogical code kind 0 with
  | some q, some p =>
      if p.phase == .plus && p.ops.all (fun o ↦ o == .I || o == q) then
        some (p.ops.filter (· != .I)).length
      else none
  | _, _ => none

/-- The optional passes a printed file was compiled with: the destructive readout's width
(`readout`), whether the readout pass ran (`deadRead`: `dead-port-read`) and the fusions. -/
structure FileOpts where
  readout : Bool := false
  deadRead : Bool := true
  fuse : List Select.FuseKind := []

/-- R1's protocol for a printed file's code under the options `o`. -/
def protocolOf (o : FileOpts) (code : FormalRV.QParamQEC.Syntax.CodeBlock)
    (t : FormalRV.QParamQEC.Syntax.File) : Protocol :=
  ⟨code.d, mergedName code, keptRegs t.gadgets t.body,
    if o.readout then readoutOf code else fun _ ↦ none, fun k ↦ o.fuse.contains k, o.deadRead⟩

/-- The one declared code of a printed file, and R1's protocol for it under the options `o`. -/
def fileSetupW (o : FileOpts) (t : FormalRV.QParamQEC.Syntax.File) :
    Option (FormalRV.QParamQEC.Syntax.CodeBlock × Protocol) :=
  match t.codes with
  | [code] => some (code, protocolOf o code t)
  | _ => none

/-- The certificate with the summaries `E`, for the gadgets `G`. -/
def certOfW (o : FileOpts) (G : PPMGadgetEnv) (t : FormalRV.QParamQEC.Syntax.File)
    (E : List (String × GSum)) : Option Certificate :=
  (fileSetupW o t).bind fun cp ↦ certWith "LogicData" cp.2 cp.1.k G E

/-- `validateHygienicFile` under the options `o`, against the summaries `E`. -/
def validateHygienicFileWith (o : FileOpts) (h : Hygiene.Header)
    (s : PPMGadgetEnv × QParamPPMAST) (t : FormalRV.QParamQEC.Syntax.File)
    (E : List (String × GSum)) : Bool :=
  match t.codes with
  | [code] =>
      validateHygienicWith "LogicData" (protocolOf o code t) code.stabs.length code.k h s.1 s.2 E
        t.gadgets t.body
  | _ => false

/-- The `j`-th summary checks against its printed gadget. -/
def partGadgetW (o : FileOpts) (G : PPMGadgetEnv) (t : FormalRV.QParamQEC.Syntax.File)
    (E : List (String × GSum)) (j : Nat) : Bool :=
  match fileSetupW o t, certOfW o G t E with
  | some (code, π), some c =>
      match c.entries[j]? with
      | some e => checkGadget "LogicData" π code.stabs.length (sumsOf c.entries) c.reads.get c.vgs
          t.gadgets e.1 e.2
      | none => true
  | _, _ => false

/-- Everything else: the certificate's closure and globals, the binders, the program body. -/
def partRestW (o : FileOpts) (h : Hygiene.Header) (s : PPMGadgetEnv × QParamPPMAST)
    (t : FormalRV.QParamQEC.Syntax.File) (E : List (String × GSum)) : Bool :=
  match fileSetupW o t, certOfW o (renamed h s) t E with
  | some (code, π), some c =>
      vclosedB c.reads c.vgs && readsB c.reads &&
        bindersB "LogicData" code.k π.eligible c.reads.get (hygienic h s.1 s.2).2 &&
        validateBody "LogicData" π code.stabs.length code.k (sumsOf c.entries)
          (programCeiling "LogicData" code.k π.eligible c.entries (hygienic h s.1 s.2).2)
          (hygienic h s.1 s.2).2 t.body
  | _, _ => false

theorem fileSetupW_some {o : FileOpts} {t : FormalRV.QParamQEC.Syntax.File}
    {code : FormalRV.QParamQEC.Syntax.CodeBlock} {π : Protocol}
    (hs : fileSetupW o t = some (code, π)) : t.codes = [code] ∧ π = protocolOf o code t := by
  unfold fileSetupW at hs
  split at hs
  · rename_i code' hcode
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨hcode, rfl⟩
  · cases hs

/-- **The parts make the whole**, against given summaries. -/
theorem validateHygienicFileWith_of_parts {o : FileOpts} {h : Hygiene.Header}
    {s : PPMGadgetEnv × QParamPPMAST} {t : FormalRV.QParamQEC.Syntax.File}
    {E : List (String × GSum)} (n : Nat)
    (hh : partHyg h s = true) (hn : E.length = n)
    (hg : ∀ j < n, partGadgetW o (renamed h s) t E j = true)
    (hr : partRestW o h s t E = true) : validateHygienicFileWith o h s t E = true := by
  rcases hs : fileSetupW o t with _ | ⟨code, π⟩
  · simp [partRestW, hs] at hr
  rcases hc : certOfW o (renamed h s) t E with _ | c
  · simp [partRestW, hs, hc] at hr
  obtain ⟨hcodes, rfl⟩ := fileSetupW_some hs
  have hcert : certWith "LogicData" (protocolOf o code t) code.k (hygienic h s.1 s.2).1 E =
      some c := by
    simpa [certOfW, renamed, hs] using hc
  have hE : c.entries = E := by
    simp only [certWith, Option.map_eq_some_iff] at hcert
    obtain ⟨_, _, rfl⟩ := hcert
    rfl
  simp only [partRestW, hs, hc, Bool.and_eq_true] at hr
  obtain ⟨⟨⟨hcl, hrd⟩, hbd⟩, hbody⟩ := hr
  unfold validateHygienicFileWith
  rw [hcodes]
  simp only [validateHygienicWith, Bool.and_eq_true]
  refine ⟨hh, ?_⟩
  unfold validateProgramWith
  rw [hcert]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, hcl⟩, hrd⟩, hbd⟩, hbody⟩
  unfold checkGadgets
  rw [List.all_eq_true]
  intro e he
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem he
  have hpart := hg j (hn ▸ hE ▸ hj)
  simp only [partGadgetW, hs, hc, List.getElem?_eq_getElem hj, hje] at hpart
  exact hpart

/-- `validateLibraryFile` under the options `o`, against the summaries `E`. -/
def validateLibraryFileWith (o : FileOpts) (h : Hygiene.Header) (gs : PPMGadgetEnv)
    (t : FormalRV.QParamQEC.Syntax.File) (E : List (String × GSum)) : Bool :=
  match fileSetupW o t with
  | some (code, π) =>
      validateLibraryHygienicWith "LogicData" π code.stabs.length code.k h gs E t.gadgets
  | none => false

/-- Everything else of a library: every gadget summarised, the certificate's closure and
globals. -/
def partLibRestW (o : FileOpts) (G : PPMGadgetEnv) (t : FormalRV.QParamQEC.Syntax.File)
    (E : List (String × GSum)) : Bool :=
  match fileSetupW o t, certOfW o G t E with
  | some _, some c =>
      c.vgs.all (fun vg ↦ c.entries.any (·.1 == vg.name)) && vclosedB c.reads c.vgs &&
        readsB c.reads
  | _, _ => false

/-- **The parts make the whole library**, against given summaries. -/
theorem validateLibraryFileWith_of_parts {o : FileOpts} {h : Hygiene.Header} {gs : PPMGadgetEnv}
    {t : FormalRV.QParamQEC.Syntax.File} {E : List (String × GSum)} (n : Nat)
    (hh : partLibHyg h gs = true) (hn : E.length = n)
    (hg : ∀ j < n, partGadgetW o (libRenamed h gs) t E j = true)
    (hr : partLibRestW o (libRenamed h gs) t E = true) :
    validateLibraryFileWith o h gs t E = true := by
  rcases hs : fileSetupW o t with _ | ⟨code, π⟩
  · simp [partLibRestW, hs] at hr
  rcases hc : certOfW o (libRenamed h gs) t E with _ | c
  · simp [partLibRestW, hs, hc] at hr
  have hcert : certWith "LogicData" π code.k (libRenamed h gs) E = some c := by
    simpa [certOfW, hs] using hc
  have hE : c.entries = E := by
    simp only [certWith, Option.map_eq_some_iff] at hcert
    obtain ⟨_, _, rfl⟩ := hcert
    rfl
  simp only [partLibRestW, hs, hc, Bool.and_eq_true] at hr
  obtain ⟨⟨hall, hcl⟩, hrd⟩ := hr
  simp only [validateLibraryFileWith, hs, validateLibraryHygienicWith, Bool.and_eq_true]
  refine ⟨hh, ?_⟩
  unfold validateLibraryWith
  rw [show (Hygiene.normalize h gs none).1 = libRenamed h gs from rfl, hcert]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨hall, ?_⟩, hcl⟩, hrd⟩
  unfold checkGadgets
  rw [List.all_eq_true]
  intro e he
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem he
  have hpart := hg j (hn ▸ hE ▸ hj)
  simp only [partGadgetW, hs, hc, List.getElem?_eq_getElem hj, hje] at hpart
  exact hpart

/-- The laid-out and printed bodies of the `j`-th summarised gadget, against given summaries. -/
def partBodiesW (o : FileOpts) (G : PPMGadgetEnv) (t : FormalRV.QParamQEC.Syntax.File)
    (E : List (String × GSum)) (j : Nat) :
    Option (FormalRV.QParamQEC.Syntax.Prog × FormalRV.QParamQEC.Syntax.Prog) :=
  match fileSetupW o t, certOfW o G t E with
  | some (code, π), some c =>
      match c.entries[j]? with
      | some e => gadgetBodies "LogicData" π code.stabs.length (sumsOf c.entries) c.vgs t.gadgets
          e.1 e.2
      | none => none
  | _, _ => none

/-- The `j`-th summarised gadget, all but its conversion, against given summaries. -/
def partGadgetCoreW (o : FileOpts) (G : PPMGadgetEnv) (t : FormalRV.QParamQEC.Syntax.File)
    (E : List (String × GSum)) (j : Nat) : Bool :=
  match fileSetupW o t, certOfW o G t E with
  | some (code, π), some c =>
      match c.entries[j]? with
      | some e => checkGadgetCore "LogicData" π code.stabs.length (sumsOf c.entries) c.reads.get
          c.vgs t.gadgets e.1 e.2
      | none => true
  | _, _ => false

def partConvLenW (o : FileOpts) (G : PPMGadgetEnv) (t : FormalRV.QParamQEC.Syntax.File)
    (E : List (String × GSum)) (j n : Nat) : Bool :=
  match partBodiesW o G t E j with
  | some (q, q') => convLen q q' n
  | none => true

def partConvChunkW (o : FileOpts) (G : PPMGadgetEnv) (t : FormalRV.QParamQEC.Syntax.File)
    (E : List (String × GSum)) (j lo len : Nat) : Bool :=
  match partBodiesW o G t E j with
  | some (q, q') => convChunk q q' lo len
  | none => true

theorem partGadgetW_of_parts {o : FileOpts} {G : PPMGadgetEnv}
    {t : FormalRV.QParamQEC.Syntax.File} {E : List (String × GSum)} {j : Nat}
    (cuts : List (Nat × Nat)) (n : Nat) (hcov : coversB 0 cuts n = true)
    (hc : partGadgetCoreW o G t E j = true) (hl : partConvLenW o G t E j n = true)
    (hk : ∀ i (hi : i < cuts.length), partConvChunkW o G t E j cuts[i].1 cuts[i].2 = true) :
    partGadgetW o G t E j = true := by
  unfold partGadgetCoreW at hc
  unfold partGadgetW
  unfold partConvLenW partConvChunkW partBodiesW at *
  split at hc
  · rename_i code π c hs hc'
    simp only [hs, hc'] at hl hk ⊢
    split at hc
    · rename_i e he
      simp only [he] at hl hk ⊢
      refine checkGadget_of_core hc fun q q' hb ↦ ?_
      simp only [hb] at hl hk
      exact conv_of_chunks cuts hcov hl hk
    · rfl
  · cases hc

/-! ### The renaming given as data

For the largest sources, renaming them in the kernel (`Hygiene.normalize`) and checking the
renaming in one declaration exceeds the memory bound as well.  The parts below read the renamed
program `ren` and the read map `rd` from literals (`renamed_tree_def`, `reads_tree_def`, computed
by the compiled evaluator while elaborating, and untrusted), check the renaming gadget by gadget,
and validate the renamed program against the summaries (`validateRenamedWith`, whose
`compile_sound_renamedWith` concludes what `compile_sound_hygienic` concludes). -/

/-- The renamed gadgets are as many as the source's, and the read map is closed over the source
gadgets. -/
def partHygLen (Rd : Hygiene.SReads) (gs gs' : PPMGadgetEnv) : Bool :=
  gs'.length == gs.length && Hygiene.readsClosedB Rd.get gs

/-- The `j`-th renamed gadget is an α-variant of the `j`-th source gadget. -/
def partHygGadget (Rd : Hygiene.SReads) (gs gs' : PPMGadgetEnv) (j : Nat) : Bool :=
  match gs[j]?, gs'[j]? with
  | some g, some g' => Hygiene.gadgetOK Rd.get g g'
  | _, _ => true

/-- The renamed body is an α-variant of the source body. -/
def partHygBody (Rd : Hygiene.SReads) (p p' : QParamPPMAST) : Bool :=
  Hygiene.alphaB Rd.get [] p p'

theorem gadgetsHygienicWith_of_parts {Rd : Hygiene.SReads} {gs gs' : PPMGadgetEnv} (n : Nat)
    (hn : gs.length = n) (hl : partHygLen Rd gs gs' = true)
    (hg : ∀ j < n, partHygGadget Rd gs gs' j = true) : gadgetsHygienicWith Rd gs gs' = true := by
  simp only [partHygLen, Bool.and_eq_true] at hl
  simp only [gadgetsHygienicWith, Bool.and_eq_true, List.all_eq_true]
  refine ⟨hl, fun q hq ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
  have hj1 : j < gs.length := by simp only [List.length_zip] at hj; omega
  have hj2 : j < gs'.length := by simp only [List.length_zip] at hj; omega
  have h := hg j (hn ▸ hj1)
  simp only [partHygGadget, List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at h
  simpa only [List.getElem_zip] using h

theorem hygieneOKWith_of_parts {Rd : Hygiene.SReads} {gs gs' : PPMGadgetEnv}
    {p p' : QParamPPMAST} (n : Nat) (hn : gs.length = n) (hl : partHygLen Rd gs gs' = true)
    (hg : ∀ j < n, partHygGadget Rd gs gs' j = true) (hb : partHygBody Rd p p' = true) :
    hygieneOKWith Rd gs gs' p p' = true := by
  have h := gadgetsHygienicWith_of_parts n hn hl hg
  simp only [gadgetsHygienicWith, Bool.and_eq_true] at h
  simp only [hygieneOKWith, Bool.and_eq_true]
  exact ⟨h, hb⟩

/-- `validateHygienicFileWith` through the renamed program `ren` and the read map `Rd`. -/
def validateRenamedFileWith (o : FileOpts) (Rd : Hygiene.SReads)
    (s ren : PPMGadgetEnv × QParamPPMAST)
    (t : FormalRV.QParamQEC.Syntax.File) (E : List (String × GSum)) : Bool :=
  match t.codes with
  | [code] =>
      validateRenamedWith "LogicData" (protocolOf o code t) code.stabs.length code.k Rd s.1 s.2
        ren.1 ren.2 E t.gadgets t.body
  | _ => false

/-- Everything else, for the renamed program `ren`: the certificate's closure and globals, the
binders, the program body. -/
def partRestR (o : FileOpts) (ren : PPMGadgetEnv × QParamPPMAST)
    (t : FormalRV.QParamQEC.Syntax.File) (E : List (String × GSum)) : Bool :=
  match fileSetupW o t, certOfW o ren.1 t E with
  | some (code, π), some c =>
      vclosedB c.reads c.vgs && readsB c.reads &&
        bindersB "LogicData" code.k π.eligible c.reads.get ren.2 &&
        validateBody "LogicData" π code.stabs.length code.k (sumsOf c.entries)
          (programCeiling "LogicData" code.k π.eligible c.entries ren.2) ren.2 t.body
  | _, _ => false

/-- The rest, without the conversion of the program body. -/
def partRestCoreR (o : FileOpts) (ren : PPMGadgetEnv × QParamPPMAST)
    (t : FormalRV.QParamQEC.Syntax.File) (E : List (String × GSum)) : Bool :=
  match fileSetupW o t, certOfW o ren.1 t E with
  | some (code, π), some c =>
      vclosedB c.reads c.vgs && readsB c.reads &&
        bindersB "LogicData" code.k π.eligible c.reads.get ren.2 &&
        validateBodyCore "LogicData" π code.stabs.length code.k (sumsOf c.entries)
          (programCeiling "LogicData" code.k π.eligible c.entries ren.2) ren.2
  | _, _ => false

/-- The laid-out program body and the printed one. -/
def restBodies (o : FileOpts) (ren : PPMGadgetEnv × QParamPPMAST)
    (t : FormalRV.QParamQEC.Syntax.File) (E : List (String × GSum)) :
    Option (FormalRV.QParamQEC.Syntax.Prog × FormalRV.QParamQEC.Syntax.Prog) :=
  match fileSetupW o t, certOfW o ren.1 t E with
  | some (code, π), some c =>
      (bodyLaid "LogicData" π code.stabs.length code.k (sumsOf c.entries)
        (programCeiling "LogicData" code.k π.eligible c.entries ren.2) ren.2).map (·, t.body)
  | _, _ => none

def partRestConvLen (o : FileOpts) (ren : PPMGadgetEnv × QParamPPMAST)
    (t : FormalRV.QParamQEC.Syntax.File) (E : List (String × GSum)) (n : Nat) : Bool :=
  match restBodies o ren t E with
  | some (q, q') => convLen q q' n
  | none => true

def partRestConvChunk (o : FileOpts) (ren : PPMGadgetEnv × QParamPPMAST)
    (t : FormalRV.QParamQEC.Syntax.File) (E : List (String × GSum)) (lo len : Nat) : Bool :=
  match restBodies o ren t E with
  | some (q, q') => convChunk q q' lo len
  | none => true

/-- The rest from its core and the body's conversion chunk by chunk. -/
theorem partRestR_of_parts {o : FileOpts} {ren : PPMGadgetEnv × QParamPPMAST}
    {t : FormalRV.QParamQEC.Syntax.File} {E : List (String × GSum)}
    (cuts : List (Nat × Nat)) (n : Nat) (hcov : coversB 0 cuts n = true)
    (hc : partRestCoreR o ren t E = true) (hl : partRestConvLen o ren t E n = true)
    (hk : ∀ i (hi : i < cuts.length), partRestConvChunk o ren t E cuts[i].1 cuts[i].2 = true) :
    partRestR o ren t E = true := by
  unfold partRestCoreR at hc
  unfold partRestR
  unfold partRestConvLen partRestConvChunk restBodies at *
  split at hc
  · rename_i code π c hs hc'
    simp only [hs, hc'] at hl hk ⊢
    simp only [Bool.and_eq_true] at hc ⊢
    refine ⟨hc.1, validateBody_of_core hc.2 fun q hq ↦ ?_⟩
    simp only [hq, Option.map_some] at hl hk
    exact conv_of_chunks cuts hcov hl hk
  · cases hc

/-! ### One large call node, argument by argument

A call node of a large body can carry several cursor arguments of 150,000 characters or more;
checking all of them in one declaration exceeds the memory bound.  The node's chunk then follows
from a check of its callee and arity and one check per argument. -/

/-- The `i`-th nodes of the laid-out and printed bodies are calls of the same gadget, with `m`
arguments each. -/
def partRestCallHead (o : FileOpts) (ren : PPMGadgetEnv × QParamPPMAST)
    (t : FormalRV.QParamQEC.Syntax.File) (E : List (String × GSum)) (i m : Nat) : Bool :=
  match restBodies o ren t E with
  | some (q, q') =>
      match (linR q)[i]?, (linR q')[i]? with
      | some (.call n as), some (.call n' as') =>
          decide (n = n') && as.length == m && as'.length == m
      | _, _ => false
  | none => true

/-- The `k`-th arguments of those calls agree, as they stand or canonicalised. -/
def partRestCallArg (o : FileOpts) (ren : PPMGadgetEnv × QParamPPMAST)
    (t : FormalRV.QParamQEC.Syntax.File) (E : List (String × GSum)) (i k : Nat) : Bool :=
  match restBodies o ren t E with
  | some (q, q') =>
      match (linR q)[i]?, (linR q')[i]? with
      | some (.call _ as), some (.call _ as') =>
          match as[k]?, as'[k]? with
          | some a, some a' => KEq.nexpr a a' || KEq.nexpr (Conv.ce a) (Conv.ce a')
          | _, _ => true
      | _, _ => true
  | none => true

theorem map_ce_of_args {as as' : List FormalRV.QEC.Parametric.IdxExpr} {m : Nat}
    (hl : as.length = m) (hl' : as'.length = m)
    (h : ∀ k < m, ∀ a a', as[k]? = some a → as'[k]? = some a' → Conv.ce a = Conv.ce a') :
    as.map Conv.ce = as'.map Conv.ce := by
  apply List.ext_getElem (by simp [hl, hl'])
  intro k hk hk'
  simp only [List.getElem_map]
  have hk1 : k < as.length := by simpa using hk
  have hk2 : k < as'.length := by simpa using hk'
  exact h k (by omega) _ _ (List.getElem?_eq_getElem hk1) (List.getElem?_eq_getElem hk2)

/-- A call node's chunk from its callee and arity and each of its arguments. -/
theorem partRestConvChunk_of_args {o : FileOpts} {ren : PPMGadgetEnv × QParamPPMAST}
    {t : FormalRV.QParamQEC.Syntax.File} {E : List (String × GSum)} {i : Nat} (m : Nat)
    (hh : partRestCallHead o ren t E i m = true)
    (ha : ∀ k < m, partRestCallArg o ren t E i k = true) :
    partRestConvChunk o ren t E i 1 = true := by
  unfold partRestCallHead at hh
  unfold partRestCallArg at ha
  rcases hb : restBodies o ren t E with _ | ⟨q, q'⟩
  · simp [partRestConvChunk, hb]
  simp only [hb] at hh ha
  simp only [partRestConvChunk, hb]
  rcases hx : (linR q)[i]? with _ | x
  · simp [hx] at hh
  rcases hy : (linR q')[i]? with _ | y
  · simp [hx, hy] at hh
  cases x <;> cases y <;> simp [hx, hy] at hh
  rename_i n as n' as'
  simp only [hx, hy] at ha
  obtain ⟨⟨rfl, hl⟩, hl'⟩ := hh
  have hmap : as.map Conv.ce = as'.map Conv.ce := by
    refine map_ce_of_args hl hl' fun k hk a a' ha1 ha2 ↦ ?_
    have h := ha k hk
    simp only [ha1, ha2, Bool.or_eq_true, KEq.nexpr_iff] at h
    rcases h with h | h
    · rw [h]
    · exact h
  have hi : i < (linR q).length := by
    rcases Nat.lt_or_ge i (linR q).length with h | h
    · exact h
    · simp [List.getElem?_eq_none h] at hx
  have hi' : i < (linR q').length := by
    rcases Nat.lt_or_ge i (linR q').length with h | h
    · exact h
    · simp [List.getElem?_eq_none h] at hy
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hx
  rw [List.getElem?_eq_getElem hi', Option.some.injEq] at hy
  have e1 : ((linR q).drop i).take 1 = [.call n as] := by
    rw [List.take_one_drop_eq_of_lt_length hi, List.get_eq_getElem, hx]
  have e2 : ((linR q').drop i).take 1 = [.call n as'] := by
    rw [List.take_one_drop_eq_of_lt_length hi', List.get_eq_getElem, hy]
  unfold convChunk
  rw [e1, e2]
  simp [KEq.listB, nodeAgree, Node.c, Node.beqK, hmap, KEq.listB_iff KEq.nexpr_iff]

/-- **The parts make the whole**, through a given renaming. -/
theorem validateRenamedFileWith_of_parts {o : FileOpts} {Rd : Hygiene.SReads}
    {s ren : PPMGadgetEnv × QParamPPMAST} {t : FormalRV.QParamQEC.Syntax.File}
    {E : List (String × GSum)} (n : Nat) (hh : hygieneOKWith Rd s.1 ren.1 s.2 ren.2 = true)
    (hn : E.length = n) (hg : ∀ j < n, partGadgetW o ren.1 t E j = true)
    (hr : partRestR o ren t E = true) : validateRenamedFileWith o Rd s ren t E = true := by
  rcases hs : fileSetupW o t with _ | ⟨code, π⟩
  · simp [partRestR, hs] at hr
  rcases hc : certOfW o ren.1 t E with _ | c
  · simp [partRestR, hs, hc] at hr
  obtain ⟨hcodes, rfl⟩ := fileSetupW_some hs
  have hcert : certWith "LogicData" (protocolOf o code t) code.k ren.1 E = some c := by
    simpa [certOfW, hs] using hc
  have hE : c.entries = E := by
    simp only [certWith, Option.map_eq_some_iff] at hcert
    obtain ⟨_, _, rfl⟩ := hcert
    rfl
  simp only [partRestR, hs, hc, Bool.and_eq_true] at hr
  obtain ⟨⟨⟨hcl, hrd⟩, hbd⟩, hbody⟩ := hr
  unfold validateRenamedFileWith
  rw [hcodes]
  simp only [validateRenamedWith, Bool.and_eq_true]
  refine ⟨hh, ?_⟩
  unfold validateProgramWith
  rw [hcert]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, hcl⟩, hrd⟩, hbd⟩, hbody⟩
  unfold checkGadgets
  rw [List.all_eq_true]
  intro e he
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem he
  have hpart := hg j (hn ▸ hE ▸ hj)
  simp only [partGadgetW, hs, hc, List.getElem?_eq_getElem hj, hje] at hpart
  exact hpart

/-- `validateLibraryFileWith` through the renamed gadgets `gs'` and the read map `Rd`. -/
def validateLibraryRenamedFileWith (o : FileOpts) (Rd : Hygiene.SReads) (gs gs' : PPMGadgetEnv)
    (t : FormalRV.QParamQEC.Syntax.File) (E : List (String × GSum)) : Bool :=
  match fileSetupW o t with
  | some (code, π) =>
      validateLibraryRenamedWith "LogicData" π code.stabs.length code.k Rd gs gs' E t.gadgets
  | none => false

/-- **The parts make the whole library**, through a given renaming. -/
theorem validateLibraryRenamedFileWith_of_parts {o : FileOpts} {Rd : Hygiene.SReads}
    {gs gs' : PPMGadgetEnv} {t : FormalRV.QParamQEC.Syntax.File} {E : List (String × GSum)}
    (n : Nat) (hh : gadgetsHygienicWith Rd gs gs' = true) (hn : E.length = n)
    (hg : ∀ j < n, partGadgetW o gs' t E j = true) (hr : partLibRestW o gs' t E = true) :
    validateLibraryRenamedFileWith o Rd gs gs' t E = true := by
  rcases hs : fileSetupW o t with _ | ⟨code, π⟩
  · simp [partLibRestW, hs] at hr
  rcases hc : certOfW o gs' t E with _ | c
  · simp [partLibRestW, hs, hc] at hr
  have hcert : certWith "LogicData" π code.k gs' E = some c := by
    simpa [certOfW, hs] using hc
  have hE : c.entries = E := by
    simp only [certWith, Option.map_eq_some_iff] at hcert
    obtain ⟨_, _, rfl⟩ := hcert
    rfl
  simp only [partLibRestW, hs, hc, Bool.and_eq_true] at hr
  obtain ⟨⟨hall, hcl⟩, hrd⟩ := hr
  simp only [validateLibraryRenamedFileWith, hs, validateLibraryRenamedWith, Bool.and_eq_true]
  refine ⟨hh, ?_⟩
  unfold validateLibraryWith
  rw [hcert]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨hall, ?_⟩, hcl⟩, hrd⟩
  unfold checkGadgets
  rw [List.all_eq_true]
  intro e he
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem he
  have hpart := hg j (hn ▸ hE ▸ hj)
  simp only [partGadgetW, hs, hc, List.getElem?_eq_getElem hj, hje] at hpart
  exact hpart

/-- **What a kernel-checked chain's `valid` gives**: the printed file declares one code, and the
renamed program validates against the summaries under R1's protocol for it, the hypothesis of
`compile_sound_renamedWith`. -/
theorem validateRenamedFileWith_spec {o : FileOpts} {Rd : Hygiene.SReads}
    {s ren : PPMGadgetEnv × QParamPPMAST} {t : FormalRV.QParamQEC.Syntax.File}
    {E : List (String × GSum)} (h : validateRenamedFileWith o Rd s ren t E = true) :
    ∃ code, t.codes = [code] ∧
      validateRenamedWith "LogicData" (protocolOf o code t) code.stabs.length code.k Rd s.1 s.2
        ren.1 ren.2 E t.gadgets t.body = true := by
  unfold validateRenamedFileWith at h
  split at h
  · rename_i code hc
    exact ⟨code, hc, h⟩
  · cases h

/-- **What a kernel-checked library chain's `valid` gives**: the hypothesis of
`compile_sound_library_renamedWith`, under R1's protocol for the file's one code. -/
theorem validateLibraryRenamedFileWith_spec {o : FileOpts} {Rd : Hygiene.SReads}
    {gs gs' : PPMGadgetEnv} {t : FormalRV.QParamQEC.Syntax.File} {E : List (String × GSum)}
    (h : validateLibraryRenamedFileWith o Rd gs gs' t E = true) :
    ∃ code, t.codes = [code] ∧
      validateLibraryRenamedWith "LogicData" (protocolOf o code t) code.stabs.length code.k Rd gs
        gs' E t.gadgets = true := by
  unfold validateLibraryRenamedFileWith at h
  rcases hs : fileSetupW o t with _ | ⟨code, π⟩
  · simp [hs] at h
  obtain ⟨hc, rfl⟩ := fileSetupW_some hs
  simp only [hs] at h
  exact ⟨code, hc, h⟩

/-! The readers split the text with `ArtifactSurface.splitLines`, a `List.rec` over every
character, so that the kernel can reduce it; interpreted while elaborating a large file, that
recursion overflows the default stack.  The commands below split the lines natively, trim them as
`significantChars` does, and hand them to the readers' own line parsers. -/

/-- `ArtifactSurface.significantChars`, splitting the lines natively. -/
def significantCharsNative (text : String) : List (List Char) :=
  (text.splitOn "\n").filterMap fun line ↦
    let content := ((line.toList.takeWhile (· != '#')).reverse.dropWhile
      ArtifactSurface.whitespace).reverse
    if content.all ArtifactSurface.whitespace then none else some content

/-- `ArtifactRead.lines`, splitting the lines natively. -/
def linesNative (text : String) : ArtifactRead.Lines :=
  (significantCharsNative text).map fun cs ↦
    let n := (cs.takeWhile (· == ' ')).length
    (n, cs.drop n)

/-- `ArtifactRead.target` on natively split lines. -/
def targetNative (text : String) : Option FormalRV.QParamQEC.Syntax.File :=
  let ls := linesNative text
  ArtifactRead.readTargetHeaders (ls.length + 1)
    ⟨[], [], [], [], [], [], none, none, none, .skip, ⟨.lit 0, .lit 0, .lit 0⟩⟩ ls

/-- `ArtifactRead.source` on natively split lines. -/
def sourceFileNative (text : String) : Option FormalRV.QParamQEC.Syntax.SourceFile :=
  let ls := ArtifactRead.executableLines false (linesNative text)
  ArtifactRead.readSourceHeaders (ls.length + 1) ⟨[], [], none, none, none, none, none, [], none⟩ ls

private def addTree (name : Name) (type value : Expr) : CoreM Unit :=
  Lean.addDecl (.defnDecl {
    name, levelParams := [], type, value, hints := .regular 0, safety := .safe })

/-- A printed file's syntax tree, parsed by the compiled reader: a kernel-only definition. -/
syntax "qec_tree_def " ident " from " str : command
elab_rules : command
  | `(qec_tree_def $name:ident from $path:str) => do
    let text ← FormalRV.ProgramSource.readText path.getString
    let some value := targetNative text
      | throwError "qec_tree_def: the reader refuses {path.getString}"
    liftTermElabM <| addTree ((← getCurrNamespace) ++ name.getId)
      (toTypeExpr FormalRV.QParamQEC.Syntax.File) (toExpr value)

/-- A source file's gadgets and body, parsed by the compiled reader: a kernel-only definition. -/
syntax "source_tree_def " ident " from " str : command
elab_rules : command
  | `(source_tree_def $name:ident from $path:str) => do
    let text ← FormalRV.ProgramSource.readText path.getString
    let some value := (sourceFileNative text).bind fun f ↦ f.progBody.map ((f.gadgets, ·))
      | throwError "source_tree_def: the reader refuses {path.getString}"
    liftTermElabM <| addTree ((← getCurrNamespace) ++ name.getId)
      (toTypeExpr (PPMGadgetEnv × QParamPPMAST)) (toExpr value)

/-- A library's gadgets, parsed by the compiled reader: a kernel-only definition. -/
syntax "gadgets_tree_def " ident " from " str : command
elab_rules : command
  | `(gadgets_tree_def $name:ident from $path:str) => do
    let text ← FormalRV.ProgramSource.readText path.getString
    let some value := (sourceFileNative text).map (·.gadgets)
      | throwError "gadgets_tree_def: the reader refuses {path.getString}"
    liftTermElabM <| addTree ((← getCurrNamespace) ++ name.getId)
      (toTypeExpr PPMGadgetEnv) (toExpr value)

/-- A source file's hygiene header, parsed by the compiled reader: a kernel-only definition. -/
syntax "header_tree_def " ident " from " str : command
elab_rules : command
  | `(header_tree_def $name:ident from $path:str) => do
    let text ← FormalRV.ProgramSource.readText path.getString
    let some value := (sourceFileNative text).map fun f ↦
        (⟨f.params, f.progQubits, f.progBits, (f.witnessDecl.getD []).map (·.1)⟩ : Hygiene.Header)
      | throwError "header_tree_def: the reader refuses {path.getString}"
    liftTermElabM <| addTree ((← getCurrNamespace) ++ name.getId)
      (toTypeExpr Hygiene.Header) (toExpr value)

deriving instance Lean.ToExpr for Layout.Cursors
deriving instance Lean.ToExpr for Layout.Entry
deriving instance Lean.ToExpr for Layout.PEntry
deriving instance Lean.ToExpr for Layout.LState
deriving instance Lean.ToExpr for Layout.RecInfo
deriving instance Lean.ToExpr for Layout.GSum

/-- The options named in a `cert_tree_def` options string: words `library`, `readout`,
`nodead` and `fuse:K` for a fusion kind `K`. -/
def parseCertOpts (s : String) : Except String (Bool × FileOpts) :=
  (s.splitOn " ").filter (· ≠ "") |>.foldlM (init := (false, ({} : FileOpts))) fun (lib, o) w ↦
    match w with
    | "library" => pure (true, o)
    | "readout" => pure (lib, { o with readout := true })
    | "nodead" => pure (lib, { o with deadRead := false })
    | "fuse:cx" => pure (lib, { o with fuse := o.fuse ++ [.cx] })
    | "fuse:cz" => pure (lib, { o with fuse := o.fuse ++ [.cz] })
    | "fuse:hcxh" => pure (lib, { o with fuse := o.fuse ++ [.hcxh] })
    | "fuse:h" => pure (lib, { o with fuse := o.fuse ++ [.h] })
    | "fuse:pair" => pure (lib, { o with fuse := o.fuse ++ [.pair] })
    | "fuse:ccz" => pure (lib, { o with fuse := o.fuse ++ [.ccz] })
    | "fuse:toffoli" => pure (lib, { o with fuse := o.fuse ++ [.toffoli] })
    | _ => throw s!"unknown option {w}"

/-- The summaries `certify` finds for a printed file and its source, both parsed by the compiled
readers and the certificate computed by the compiled evaluator: a kernel-only definition that
the `W` parts read.  `cert_tree_def E from "X.qec" "X.qppm" "OPTS"` summarises the renamed
program, or with `library` in `OPTS` the renamed library, under the options `OPTS` names (which
must be those of the parts' `FileOpts`, or the summaries fail their checks). -/
syntax "cert_tree_def " ident " from " str str (str)? : command
elab_rules : command
  | `(cert_tree_def $name:ident from $qec:str $qppm:str $[$opts:str]?) => do
    let (lib, o) ← match parseCertOpts ((opts.map (·.getString)).getD "") with
      | .ok r => pure r
      | .error e => throwError "cert_tree_def: {e}"
    let t ← FormalRV.ProgramSource.readText qec.getString
    let s ← FormalRV.ProgramSource.readText qppm.getString
    let some target := targetNative t
      | throwError "cert_tree_def: the reader refuses {qec.getString}"
    let some f := sourceFileNative s
      | throwError "cert_tree_def: the reader refuses {qppm.getString}"
    let header : Hygiene.Header :=
      ⟨f.params, f.progQubits, f.progBits, (f.witnessDecl.getD []).map (·.1)⟩
    let G ← match lib, f.progBody with
      | true, _ => pure (libRenamed header f.gadgets)
      | false, some p => pure (renamed header (f.gadgets, p))
      | false, none => throwError "cert_tree_def: {qppm.getString} has no program body"
    let some cp := fileSetupW o target
      | throwError "cert_tree_def: {qec.getString} declares no single code"
    let some c := certify "LogicData" cp.2 cp.1.stabs.length cp.1.k G
      | throwError "cert_tree_def: no certificate for {qppm.getString}"
    liftTermElabM <| addTree ((← getCurrNamespace) ++ name.getId)
      (toTypeExpr (List (String × GSum))) (toExpr c.entries)

/-- A source's renaming as R1 renames it (`hygienic`; with `"library"`, `Hygiene.normalize` of
the gadgets), parsed by the compiled reader and computed by the compiled evaluator: a
kernel-only definition that the renamed parts read, untrusted (they check it). -/
syntax "renamed_tree_def " ident " from " str (str)? : command
elab_rules : command
  | `(renamed_tree_def $name:ident from $qppm:str $[$opts:str]?) => do
    let lib := (((opts.map (·.getString)).getD "").splitOn " ").contains "library"
    let s ← FormalRV.ProgramSource.readText qppm.getString
    let some f := sourceFileNative s
      | throwError "renamed_tree_def: the reader refuses {qppm.getString}"
    let header : Hygiene.Header :=
      ⟨f.params, f.progQubits, f.progBits, (f.witnessDecl.getD []).map (·.1)⟩
    if lib then
      liftTermElabM <| addTree ((← getCurrNamespace) ++ name.getId)
        (toTypeExpr PPMGadgetEnv) (toExpr (libRenamed header f.gadgets))
    else
      let some p := f.progBody
        | throwError "renamed_tree_def: {qppm.getString} has no program body"
      liftTermElabM <| addTree ((← getCurrNamespace) ++ name.getId)
        (toTypeExpr (PPMGadgetEnv × QParamPPMAST)) (toExpr (hygienic header f.gadgets p))

/-- A source's read map (`Hygiene.readsOf` of its gadgets), computed by the compiled evaluator:
a kernel-only definition, untrusted (`partHygLen` checks it is closed). -/
syntax "reads_tree_def " ident " from " str : command
elab_rules : command
  | `(reads_tree_def $name:ident from $qppm:str) => do
    let s ← FormalRV.ProgramSource.readText qppm.getString
    let some f := sourceFileNative s
      | throwError "reads_tree_def: the reader refuses {qppm.getString}"
    liftTermElabM <| addTree ((← getCurrNamespace) ++ name.getId)
      (toTypeExpr Hygiene.SReads) (toExpr (Hygiene.readsOf f.gadgets))

end FormalRV.CompilerArtifactTests.PassesKernelSupport
