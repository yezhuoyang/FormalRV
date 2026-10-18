import FormalRV.Compile.Passes.LayoutRules

/-!
# Structural Boolean equality, for checks the kernel evaluates

A derived `DecidableEq` answers `a = b` on a constructor application by transporting the
answer for the remaining fields along the proof for the first (`h ▸ …`).  When the kernel
evaluates such a `decide` on terms that are still computations (a derivation's output against a
printed program), reducing that transport makes it compare the unevaluated field terms by
definitional unfolding instead of by their values; on large programs this exhausts kernel
memory.  The comparisons here walk both values constructor by constructor and combine the
answers with `&&`, so the kernel only ever evaluates.  Leaves (names, numbers, enumerations)
are still compared by `decide`.

Each comparison `f` comes with `f a b = true ↔ a = b` (`@[simp]`), so a check stated with it
yields the same equation as one stated with `decide`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.KEq

open FormalRV.Symbolic (NExpr)
open FormalRV.QParamQEC.Syntax
open FormalRV.Compile.Passes.Layout (Entry PEntry Cursors LState)

/-! ## Containers -/

def listB {α : Type} (f : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && listB f as bs
  | _, _ => false

theorem listB_iff {α : Type} {f : α → α → Bool} (hf : ∀ a b, f a b = true ↔ a = b) :
    ∀ l l' : List α, listB f l l' = true ↔ l = l'
  | [], [] => by simp [listB]
  | [], _ :: _ => by simp [listB]
  | _ :: _, [] => by simp [listB]
  | a :: as, b :: bs => by simp [listB, hf, listB_iff hf as bs]

def optB {α : Type} (f : α → α → Bool) : Option α → Option α → Bool
  | none, none => true
  | some a, some b => f a b
  | _, _ => false

theorem optB_iff {α : Type} {f : α → α → Bool} (hf : ∀ a b, f a b = true ↔ a = b) :
    ∀ o o' : Option α, optB f o o' = true ↔ o = o'
  | none, none => by simp [optB]
  | none, some _ => by simp [optB]
  | some _, none => by simp [optB]
  | some a, some b => by simp [optB, hf]

def pairB {α β : Type} (f : α → α → Bool) (g : β → β → Bool) (p q : α × β) : Bool :=
  f p.1 q.1 && g p.2 q.2

theorem pairB_iff {α β : Type} {f : α → α → Bool} {g : β → β → Bool}
    (hf : ∀ a b, f a b = true ↔ a = b) (hg : ∀ a b, g a b = true ↔ a = b) (p q : α × β) :
    pairB f g p q = true ↔ p = q := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q; simp [pairB, hf, hg]

/-! ## Expressions -/

def nexpr : NExpr → NExpr → Bool
  | .var s, .var t => decide (s = t)
  | .lit m, .lit n => decide (m = n)
  | .add a b, .add c d => nexpr a c && nexpr b d
  | .sub a b, .sub c d => nexpr a c && nexpr b d
  | .mul a b, .mul c d => nexpr a c && nexpr b d
  | .div a b, .div c d => nexpr a c && nexpr b d
  | .pow a b, .pow c d => nexpr a c && nexpr b d
  | .mod a b, .mod c d => nexpr a c && nexpr b d
  | .idx s i, .idx t j => decide (s = t) && nexpr i j
  | .ifLt x y a b, .ifLt x' y' a' b' => nexpr x x' && nexpr y y' && nexpr a a' && nexpr b b'
  | .tableMax s e, .tableMax t f => decide (s = t) && nexpr e f
  | .recBand l h s, .recBand l' h' s' => nexpr l l' && nexpr h h' && nexpr s s'
  | _, _ => false

@[simp] theorem nexpr_iff : ∀ a b : NExpr, nexpr a b = true ↔ a = b := by
  intro a
  induction a with
  | var s => intro b; cases b <;> simp [nexpr]
  | lit m => intro b; cases b <;> simp [nexpr]
  | add a₁ a₂ ih₁ ih₂ => intro b; cases b <;> simp [nexpr, ih₁, ih₂]
  | sub a₁ a₂ ih₁ ih₂ => intro b; cases b <;> simp [nexpr, ih₁, ih₂]
  | mul a₁ a₂ ih₁ ih₂ => intro b; cases b <;> simp [nexpr, ih₁, ih₂]
  | div a₁ a₂ ih₁ ih₂ => intro b; cases b <;> simp [nexpr, ih₁, ih₂]
  | pow a₁ a₂ ih₁ ih₂ => intro b; cases b <;> simp [nexpr, ih₁, ih₂]
  | mod a₁ a₂ ih₁ ih₂ => intro b; cases b <;> simp [nexpr, ih₁, ih₂]
  | idx s i ih => intro b; cases b <;> simp [nexpr, ih]
  | ifLt x y a₁ a₂ ih₁ ih₂ ih₃ ih₄ => intro b; cases b <;> simp [nexpr, ih₁, ih₂, ih₃, ih₄, and_assoc]
  | tableMax s e ih => intro b; cases b <;> simp [nexpr, ih]
  | recBand l h s ih₁ ih₂ ih₃ => intro b; cases b <;> simp [nexpr, ih₁, ih₂, ih₃, and_assoc]

/-! ## The `.qec` syntax -/

def band (a b : Band) : Bool := nexpr a.lo b.lo && nexpr a.hi b.hi

@[simp] theorem band_iff (a b : Band) : band a b = true ↔ a = b := by
  obtain ⟨_, _⟩ := a; obtain ⟨_, _⟩ := b; simp [band]

def lfactor (a b : LFactor) : Bool :=
  decide (a.lfam = b.lfam) && nexpr a.patch b.patch && nexpr a.logical b.logical &&
    decide (a.lkind = b.lkind) && decide (a.boundDepth = b.boundDepth)

@[simp] theorem lfactor_iff (a b : LFactor) : lfactor a b = true ↔ a = b := by
  obtain ⟨_, _, _, _, _⟩ := a; obtain ⟨_, _, _, _, _⟩ := b; simp [lfactor, and_assoc]

def ltarget : LTarget → LTarget → Bool := listB lfactor

@[simp] theorem ltarget_iff (a b : LTarget) : ltarget a b = true ↔ a = b :=
  listB_iff lfactor_iff a b

def csel : CSel → CSel → Bool
  | .bits r b d, .bits r' b' d' => decide (r = r') && band b b' && decide (d = d')
  | .seam, .seam => true
  | .src r i, .src r' i' => decide (r = r') && nexpr i i'
  | .not s, .not s' => csel s s'
  | _, _ => false

@[simp] theorem csel_iff (a b : CSel) : csel a b = true ↔ a = b := by
  induction a generalizing b <;> cases b <;> simp_all [csel, and_assoc]

def csels : List CSel → List CSel → Bool := listB csel

@[simp] theorem csels_iff (a b : List CSel) : csels a b = true ↔ a = b := listB_iff csel_iff a b

def saddr (a b : SAddr) : Bool :=
  decide (a.fam = b.fam) && nexpr a.blk b.blk && nexpr a.log b.log

@[simp] theorem saddr_iff (a b : SAddr) : saddr a b = true ↔ a = b := by
  obtain ⟨_, _, _⟩ := a; obtain ⟨_, _, _⟩ := b; simp [saddr, and_assoc]

def fan (a b : Fan) : Bool :=
  decide (a.binder = b.binder) && nexpr a.lo b.lo && nexpr a.hi b.hi && nexpr a.mask b.mask &&
    lfactor a.factor b.factor

@[simp] theorem fan_iff (a b : Fan) : fan a b = true ↔ a = b := by
  obtain ⟨_, _, _, _, _⟩ := a; obtain ⟨_, _, _, _, _⟩ := b; simp [fan, and_assoc]

def merged (a b : MergedBlock) : Bool :=
  decide (a.mty = b.mty) && decide (a.mname = b.mname) && band a.manc b.manc &&
    band a.mcheckAnc b.mcheckAnc && band a.mout b.mout && decide (a.mcommuting = b.mcommuting) &&
    optB fan a.fan b.fan

@[simp] theorem merged_iff (a b : MergedBlock) : merged a b = true ↔ a = b := by
  obtain ⟨_, _, _, _, _, _, _⟩ := a; obtain ⟨_, _, _, _, _, _, _⟩ := b
  simp [merged, and_assoc, optB_iff fan_iff]

def splitSite (a b : SplitSite) : Bool := decide (a.sblk = b.sblk) && ltarget a.yields b.yields

@[simp] theorem splitSite_iff (a b : SplitSite) : splitSite a b = true ↔ a = b := by
  obtain ⟨_, _⟩ := a; obtain ⟨_, _⟩ := b; simp [splitSite]

def extractSite (a b : ExtractSite) : Bool :=
  saddr a.eblk b.eblk && band a.edst b.edst && decide (a.eblocks = b.eblocks) &&
    optB band a.eanc b.eanc && optB ltarget a.eparents b.eparents && optB fan a.efan b.efan

@[simp] theorem extractSite_iff (a b : ExtractSite) : extractSite a b = true ↔ a = b := by
  obtain ⟨_, _, _, _, _, _⟩ := a; obtain ⟨_, _, _, _, _, _⟩ := b
  simp [extractSite, optB_iff band_iff, optB_iff ltarget_iff, optB_iff fan_iff, and_assoc]

def region : Region → Region → Bool
  | .cells s, .cells s' => listB (pairB nexpr nexpr) s s'
  | .rect r c w, .rect r' c' w' => nexpr r r' && nexpr c c' && nexpr w w'
  | _, _ => false

@[simp] theorem region_iff (a b : Region) : region a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [region, listB_iff (pairB_iff nexpr_iff nexpr_iff), and_assoc]

def rotSpec (a b : PpmRotSpec) : Bool :=
  decide (a.rneg = b.rneg) && decide (a.rcommuting = b.rcommuting) && ltarget a.raxis b.raxis &&
    nexpr a.rexp b.rexp && nexpr a.rmagic b.rmagic && band a.ranc b.ranc &&
    band a.rbits b.rbits && nexpr a.rrounds b.rrounds

@[simp] theorem rotSpec_iff (a b : PpmRotSpec) : rotSpec a b = true ↔ a = b := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := a; obtain ⟨_, _, _, _, _, _, _, _⟩ := b
  simp [rotSpec, and_assoc]

def stmt : Stmt → Stmt → Bool
  | .alloc r b, .alloc r' b' => decide (r = r') && band b b'
  | .prepPlus b, .prepPlus b' => band b b'
  | .request g, .request g' => region g g'
  | .mergeOp t m, .mergeOp t' m' => ltarget t t' && optB merged m m'
  | .condMerge s l r, .condMerge s' l' r' => csels s s' && ltarget l l' && ltarget r r'
  | .mergeBatch ts, .mergeBatch ts' => listB ltarget ts ts'
  | .extract n e, .extract n' e' => nexpr n n' && optB extractSite e e'
  | .split s, .split s' => optB splitSite s s'
  | .release, .release => true
  | .decode n r, .decode n' r' => nexpr n n' && optB (pairB (fun x y ↦ decide (x = y)) band) r r'
  | .magic k n d, .magic k' n' d' => decide (k = k') && nexpr n n' && optB band d d'
  | .prepState s d, .prepState s' d' => decide (s = s') && band d d'
  | .frame t, .frame t' => ltarget t t'
  | .condFrame s t, .condFrame s' t' => csels s s' && ltarget t t'
  | .measLogical t d, .measLogical t' d' => lfactor t t' && band d d'
  | .ppmRot s, .ppmRot s' => rotSpec s s'
  | .storeSrc r i s, .storeSrc r' i' s' => decide (r = r') && nexpr i i' && csel s s'
  | .transversal g bs, .transversal g' bs' =>
      decide (g = g') && listB (pairB (fun x y ↦ decide (x = y)) nexpr) bs bs'
  | _, _ => false

@[simp] theorem stmt_iff (a b : Stmt) : stmt a b = true ↔ a = b := by
  cases a <;> cases b <;>
    simp [stmt, optB_iff merged_iff, optB_iff extractSite_iff, optB_iff splitSite_iff,
      optB_iff band_iff, listB_iff ltarget_iff,
      optB_iff (pairB_iff (fun x y ↦ decide_eq_true_iff (p := x = y)) band_iff),
      listB_iff (pairB_iff (fun x y ↦ decide_eq_true_iff (p := x = y)) nexpr_iff), and_assoc]

def prog : Prog → Prog → Bool
  | .skip, .skip => true
  | .stmt s, .stmt s' => stmt s s'
  | .seq a b, .seq a' b' => prog a a' && prog b b'
  | .forRange v lo hi b, .forRange v' lo' hi' b' =>
      decide (v = v') && nexpr lo lo' && nexpr hi hi' && prog b b'
  | .call n as, .call n' as' => decide (n = n') && listB nexpr as as'
  | .guard s b, .guard s' b' => csels s s' && prog b b'
  | _, _ => false

@[simp] theorem prog_iff : ∀ a b : Prog, prog a b = true ↔ a = b := by
  intro a
  induction a with
  | skip => intro b; cases b <;> simp [prog]
  | stmt s => intro b; cases b <;> simp [prog]
  | seq a₁ a₂ ih₁ ih₂ => intro b; cases b <;> simp [prog, ih₁, ih₂]
  | forRange v lo hi b ih => intro b'; cases b' <;> simp [prog, ih, and_assoc]
  | call n as => intro b; cases b <;> simp [prog, listB_iff nexpr_iff]
  | guard s b ih => intro b'; cases b' <;> simp [prog, ih]

/-! ## Layout states -/

def csite (a b : FormalRV.QParamPPM.CSite) : Bool := nexpr a.idx b.idx && decide (a.reg = b.reg)

@[simp] theorem csite_iff (a b : FormalRV.QParamPPM.CSite) : csite a b = true ↔ a = b := by
  obtain ⟨_, _⟩ := a; obtain ⟨_, _⟩ := b; simp [csite]

def entry : Entry → Entry → Bool
  | .bound s b, .bound s' b' => csite s s' && band b b'
  | .barrier s, .barrier s' => csite s s'
  | .family s x lo hi b, .family s' x' lo' hi' b' =>
      csite s s' && decide (x = x') && nexpr lo lo' && nexpr hi hi' && band b b'
  | .frozen r c, .frozen r' c' => decide (r = r') && decide (c = c')
  | _, _ => false

@[simp] theorem entry_iff (a b : Entry) : entry a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [entry, and_assoc]

def pentry : PEntry → PEntry → Bool
  | .bound s p, .bound s' p' => nexpr s s' && nexpr p p'
  | .barrier s, .barrier s' => nexpr s s'
  | .frozen s b, .frozen s' b' => decide (s = s') && decide (b = b')
  | .mask s, .mask s' => nexpr s s'
  | _, _ => false

@[simp] theorem pentry_iff (a b : PEntry) : pentry a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [pentry]

def cursors (a b : Cursors) : Bool :=
  nexpr a.syn b.syn && nexpr a.phys b.phys && nexpr a.logical b.logical &&
    nexpr a.records b.records

@[simp] theorem cursors_iff (a b : Cursors) : cursors a b = true ↔ a = b := by
  obtain ⟨_, _, _, _⟩ := a; obtain ⟨_, _, _, _⟩ := b; simp [cursors, and_assoc]

def lstate (a b : LState) : Bool :=
  cursors a.cur b.cur && listB entry a.recs b.recs && listB pentry a.ports b.ports &&
    decide (a.blk = b.blk) && decide (a.mirror = b.mirror)

@[simp] theorem lstate_iff (a b : LState) : lstate a b = true ↔ a = b := by
  obtain ⟨_, _, _, _, _⟩ := a; obtain ⟨_, _, _, _, _⟩ := b
  simp [lstate, listB_iff entry_iff, listB_iff pentry_iff, and_assoc]

end FormalRV.Compile.Passes.KEq
