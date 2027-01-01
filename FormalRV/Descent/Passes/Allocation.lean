import FormalRV.Descent.Passes.Rules

/-!
# P6 — resource allocation, and the allocation theorem

Design: `docs/design/PROG_TO_QPPM_PASSES.md` §3.6.  OCaml twin:
`compiler/lib/prog_to_qppm/pass_alloc.ml`.

P6 is the register allocator of the `.prog` → `.qppm` compiler.  It is the only pass that creates
a resource index: every template instance receives its ancilla sites `anc[…]` and its outcome
records `m[…]` as symbolic expressions, from a cursor `σ = ⟨a, m⟩`.

This module gives

* `Tmpl.inst` — the template texts at a site, exactly as the OCaml compiler prints them (records
  threaded from a base, not literal);
* `claims` — the ground resource semantics of a compiled body: the ancilla sites it prepares, or
  the outcome records it writes, in execution order at one parameter point;
* `Alloc` — the rules of P6;
* **`Alloc.fits`** — the allocation theorem: in every execution, the claimed sites are pairwise
  distinct and lie in `[⟦σ⟧, ⟦σ'⟧)`.

The theorem is what lets per-template capsules compose: the sequence rule of `LowersUpToJunk`
needs each capsule's junk on sites no later instance touches, and this supplies it from syntax.
The only non-syntactic premise of any rule is the loop's pitch bound (`fit`), which states the
body's own exit — not how a compiler found the pitch — so a validator can accept whatever pitch
an artifact uses.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.QParam.GateLang
open FormalRV.QParamPPM

/-! ## §1. Templates at sites -/

/-- Outcome record `m[mb + k]`. -/
def mAt (mb : GExpr) (k : Nat) : CSite := ⟨.add mb (.lit k), .m⟩

/-- The π/4 template at ancilla site `a` and record base `mb` (`Ppmc.quarter_rot`). -/
def quarterAt (a mb : GExpr) (r : RotSym) : QParamPPMAST :=
  QParamPPMAST.seqAll <|
    [ .prepMagic .yState a
    , .measP (r.axis ++ [⟨a, .z, .anc⟩]) (mAt mb 0)
    , .measP [⟨a, .x, .anc⟩] (mAt mb 1)
    , .cond (mAt mb 0) (.frameP r.axis)
    , .cond (mAt mb 1) (.frameP r.axis) ] ++ (if r.neg then [.frameP r.axis] else [])

/-- The π/4 template with the `|Y+⟩` ancilla coupled in `X` and read in `Z`
(`Ppmc.quarter_rot_x`, rule `S-HX`): the measurements of `quarterAt` on `H|Y+⟩`, which is `|Y−⟩` up
to a phase, so the unconditional frame is on the positive rotation. -/
def quarterXAt (a mb : GExpr) (r : RotSym) : QParamPPMAST :=
  QParamPPMAST.seqAll <|
    [ .prepMagic .yState a
    , .measP (r.axis ++ [⟨a, .x, .anc⟩]) (mAt mb 0)
    , .measP [⟨a, .z, .anc⟩] (mAt mb 1)
    , .cond (mAt mb 0) (.frameP r.axis)
    , .cond (mAt mb 1) (.frameP r.axis) ] ++ (if r.neg then [] else [.frameP r.axis])

/-- The π/8 template (`Ppmc.inject_t_rot`): a `|T⟩` at `a`, S repairs at `a+1` and `a+2`. -/
def injectAt (a mb : GExpr) (r : RotSym) : QParamPPMAST :=
  QParamPPMAST.seqAll <|
    [ .prepMagic .tState a
    , .measP (r.axis ++ [⟨a, .z, .anc⟩]) (mAt mb 0)
    , .measP [⟨a, .x, .anc⟩] (mAt mb 1)
    , .cond (mAt mb 1) (.frameP r.axis)
    , .cond (mAt mb 0) (quarterAt (.add a (.lit 1)) (.add mb (.lit 2)) ⟨false, .lit 2, r.axis⟩) ]
    ++ (if r.neg then [quarterAt (.add a (.lit 2)) (.add mb (.lit 4)) ⟨true, .lit 2, r.axis⟩]
        else [])

/-- `CZ(u, v)` as three π/4 gadgets (`Ppmc.cz_quarters`): `(−, Zu)`, `(−, Zv)`, `(+, Zu·Zv)` on
sites `s, s+1, s+2` and record bands `k, k+2, k+4`. -/
def czQuartersAt (s k u v : GExpr) : QParamPPMAST :=
  QParamPPMAST.seqAll
    [ quarterAt (.add s (.lit 0)) (.add k (.lit 0)) ⟨true, .lit 2, [⟨u, .z, .q⟩]⟩
    , quarterAt (.add s (.lit 1)) (.add k (.lit 2)) ⟨true, .lit 2, [⟨v, .z, .q⟩]⟩
    , quarterAt (.add s (.lit 2)) (.add k (.lit 4)) ⟨false, .lit 2, [⟨u, .z, .q⟩, ⟨v, .z, .q⟩]⟩ ]

/-- The `|CCZ⟩` template (`Ppmc.ccz_tel`) at site `s` and record base `mb`. -/
def cczTelAt (s mb a b c : GExpr) : QParamPPMAST :=
  let site := fun i : Nat => GExpr.add s (.lit i)
  QParamPPMAST.seqAll
    [ .prepMagic .cczState s
    , .measP [⟨a, .z, .q⟩, ⟨site 0, .z, .anc⟩] (mAt mb 0)
    , .measP [⟨b, .z, .q⟩, ⟨site 1, .z, .anc⟩] (mAt mb 1)
    , .measP [⟨c, .z, .q⟩, ⟨site 2, .z, .anc⟩] (mAt mb 2)
    , .measP [⟨site 0, .x, .anc⟩] (mAt mb 3)
    , .measP [⟨site 1, .x, .anc⟩] (mAt mb 4)
    , .measP [⟨site 2, .x, .anc⟩] (mAt mb 5)
    , .cond (mAt mb 3) (.frameP [⟨a, .z, .q⟩])
    , .cond (mAt mb 4) (.frameP [⟨b, .z, .q⟩])
    , .cond (mAt mb 5) (.frameP [⟨c, .z, .q⟩])
    , .cond (mAt mb 0) (czQuartersAt (site 3) (.add mb (.lit 6)) b c)
    , .cond (mAt mb 1) (czQuartersAt (site 6) (.add mb (.lit 12)) a c)
    , .cond (mAt mb 2) (czQuartersAt (site 9) (.add mb (.lit 18)) a b)
    , .cond (mAt mb 0) (.cond (mAt mb 1) (.frameP [⟨c, .z, .q⟩]))
    , .cond (mAt mb 0) (.cond (mAt mb 2) (.frameP [⟨b, .z, .q⟩]))
    , .cond (mAt mb 1) (.cond (mAt mb 2) (.frameP [⟨a, .z, .q⟩])) ]

/-- `CNOT(u, t)` as three pi/4 gadgets, joint quarter first: `(+, Z_u X_t)`, `(-, Z_u)`,
`(-, X_t)` on sites `s, s+1, s+2` and record bands `k, k+2, k+4` (OCaml `Ppmc.fix_quarters`). -/
def cnotQuartersAt (s k u t : GExpr) : QParamPPMAST :=
  QParamPPMAST.seqAll
    [ quarterAt (.add s (.lit 0)) (.add k (.lit 0)) ⟨false, .lit 2, [⟨u, .z, .q⟩, ⟨t, .x, .q⟩]⟩
    , quarterAt (.add s (.lit 1)) (.add k (.lit 2)) ⟨true, .lit 2, [⟨u, .z, .q⟩]⟩
    , quarterAt (.add s (.lit 2)) (.add k (.lit 4)) ⟨true, .lit 2, [⟨t, .x, .q⟩]⟩ ]

/-- The S-CCX template (`Ppmc.ccx_tel`) at site `s` and record base `mb`. -/
def ccxTelAt (s mb a b t : GExpr) : QParamPPMAST :=
  let site := fun i : Nat => GExpr.add s (.lit i)
  QParamPPMAST.seqAll
    [ .prepMagic .cczState s
    , .measP [⟨a, .z, .q⟩, ⟨site 0, .z, .anc⟩] (mAt mb 0)
    , .measP [⟨b, .z, .q⟩, ⟨site 1, .z, .anc⟩] (mAt mb 1)
    , .measP [⟨t, .x, .q⟩, ⟨site 2, .z, .anc⟩] (mAt mb 2)
    , .measP [⟨site 0, .x, .anc⟩] (mAt mb 3)
    , .measP [⟨site 1, .x, .anc⟩] (mAt mb 4)
    , .measP [⟨site 2, .x, .anc⟩] (mAt mb 5)
    , .cond (mAt mb 3) (.frameP [⟨a, .z, .q⟩])
    , .cond (mAt mb 4) (.frameP [⟨b, .z, .q⟩])
    , .cond (mAt mb 5) (.frameP [⟨t, .x, .q⟩])
    , .cond (mAt mb 0) (cnotQuartersAt (site 3) (.add mb (.lit 6)) b t)
    , .cond (mAt mb 1) (cnotQuartersAt (site 6) (.add mb (.lit 12)) a t)
    , .cond (mAt mb 2) (czQuartersAt (site 9) (.add mb (.lit 18)) a b)
    , .cond (mAt mb 0) (.cond (mAt mb 1) (.frameP [⟨t, .x, .q⟩]))
    , .cond (mAt mb 0) (.cond (mAt mb 2) (.frameP [⟨b, .z, .q⟩]))
    , .cond (mAt mb 1) (.cond (mAt mb 2) (.frameP [⟨a, .z, .q⟩])) ]

/-- One `|AutoCCZ>` routing pair (`Ppmc.auto_ccx`, `pair`): with choice record `c`, read the sites
`k1 k2` in `Z` (records `r`, `r+2`) with frames `u^(z2 + pv)`, `v^(z1 + pu)` when `c`, and in `X`
(records `r+1`, `r+3`) with frames `u^x1`, `v^x2` when not. -/
def accxPairAt (c : CSite) (u : PFactorS) (pu : CSite) (v : PFactorS) (pv : CSite)
    (k1 k2 mb : GExpr) (r : Nat) : List QParamPPMAST :=
  let z1 := mAt mb r
  let x1 := mAt mb (r + 1)
  let z2 := mAt mb (r + 2)
  let x2 := mAt mb (r + 3)
  [ .cond c (QParamPPMAST.seqAll
      [ .measP [⟨k1, .z, .anc⟩] z1, .measP [⟨k2, .z, .anc⟩] z2
      , .cond z2 (.frameP [u]), .cond pv (.frameP [u])
      , .cond z1 (.frameP [v]), .cond pu (.frameP [v]) ])
  , .condNot c (QParamPPMAST.seqAll
      [ .measP [⟨k1, .x, .anc⟩] x1, .measP [⟨k2, .x, .anc⟩] x2
      , .cond x1 (.frameP [u]), .cond x2 (.frameP [v]) ]) ]

/-- The S-ACCX template (`Ppmc.auto_ccx`) at site `s` and record base `mb`: one `|AutoCCZ>` on
nine sites, eighteen records.  The readout frames of `m3 m4 m5` come last: the scoper keeps the
site bindings only through guards that read an ancilla, and the pairs read their sites after the
surgeries. -/
def accxTelAt (s mb a b t : GExpr) : QParamPPMAST :=
  let site := fun i : Nat => GExpr.add s (.lit i)
  let fa : PFactorS := ⟨a, .z, .q⟩
  let fb : PFactorS := ⟨b, .z, .q⟩
  let ft : PFactorS := ⟨t, .x, .q⟩
  QParamPPMAST.seqAll
    ([ .prepAutoCcz s
     , .measP [fa, ⟨site 0, .z, .anc⟩] (mAt mb 0)
     , .measP [fb, ⟨site 1, .z, .anc⟩] (mAt mb 1)
     , .measP [ft, ⟨site 2, .z, .anc⟩] (mAt mb 2)
     , .measP [⟨site 0, .x, .anc⟩] (mAt mb 3)
     , .measP [⟨site 1, .x, .anc⟩] (mAt mb 4)
     , .measP [⟨site 2, .x, .anc⟩] (mAt mb 5)
     ] ++
     accxPairAt (mAt mb 0) fb (mAt mb 1) ft (mAt mb 2) (site 3) (site 4) mb 6 ++
     accxPairAt (mAt mb 1) fa (mAt mb 0) ft (mAt mb 2) (site 5) (site 6) mb 10 ++
     accxPairAt (mAt mb 2) fa (mAt mb 0) fb (mAt mb 1) (site 7) (site 8) mb 14 ++
     [ .cond (mAt mb 0) (.cond (mAt mb 1) (.frameP [ft]))
     , .cond (mAt mb 0) (.cond (mAt mb 2) (.frameP [fb]))
     , .cond (mAt mb 1) (.cond (mAt mb 2) (.frameP [fa]))
     , .cond (mAt mb 3) (.frameP [fa])
     , .cond (mAt mb 4) (.frameP [fb])
     , .cond (mAt mb 5) (.frameP [ft]) ])

/-- The S-AND template (`Ppmc.and_tel`, docs/design/CCZ_SELECTION_PASS.md §8.17) at site `s` and
record base `mb`: controls `a`, `b`, target `t`.  Twelve sites (the `|CCZ>` state `s, s+1, s+2`,
three `|Y+>` at `s+3, s+4, s+5`, three per `CNOT` fix-up) and twenty-four records. -/
def andTelAt (s mb a b t : GExpr) : QParamPPMAST :=
  let site := fun i : Nat => GExpr.add s (.lit i)
  let on := fun (i : Nat) (body : QParamPPMAST) => QParamPPMAST.cond (mAt mb i) body
  let fa : PFactorS := ⟨a, .z, .q⟩
  let fb : PFactorS := ⟨b, .z, .q⟩
  let ft : PFactorS := ⟨t, .z, .q⟩
  let xt : PFactorS := ⟨t, .x, .q⟩
  let kFrames := fun (under : List Nat) (f : PFactorS) =>
    under.foldr on (.frameP [f]) ::
      [0, 1, 2, 9, 11].map (fun i => under.foldr on (on i (.frameP [f])))
  QParamPPMAST.seqAll
    ([ .prepMagic .cczState s
     , .prepMagic .yState (site 3), .prepMagic .yState (site 4), .prepMagic .yState (site 5)
     , .measP [⟨site 3, .z, .anc⟩, ⟨site 4, .z, .anc⟩, ⟨site 5, .z, .anc⟩] (mAt mb 0)
     , .measP [⟨site 5, .x, .anc⟩] (mAt mb 1)
     , .measP [⟨site 2, .z, .anc⟩, ⟨site 3, .z, .anc⟩] (mAt mb 2)
     , .measP [⟨site 2, .x, .anc⟩] (mAt mb 3)
     , .measP [⟨site 3, .x, .anc⟩] (mAt mb 4)
     , .measP [fa, ⟨site 0, .z, .anc⟩] (mAt mb 5)
     , .measP [fb, ⟨site 1, .z, .anc⟩] (mAt mb 6)
     , .measP [⟨site 0, .x, .anc⟩] (mAt mb 7)
     , .measP [⟨site 1, .x, .anc⟩] (mAt mb 8)
     , .measP [xt] (mAt mb 9)
     , .measP [ft, ⟨site 4, .z, .anc⟩] (mAt mb 10)
     , .measP [⟨site 4, .x, .anc⟩] (mAt mb 11)
     , on 5 (cnotQuartersAt (site 6) (.add mb (.lit 12)) b t)
     , on 6 (cnotQuartersAt (site 9) (.add mb (.lit 18)) a t)
     , .frameP [xt] ] ++
     [0, 1, 3, 4, 10].map (fun i => on i (.frameP [xt])) ++ [on 5 (on 6 (.frameP [xt]))] ++
     kFrames [] ft ++ [on 7 (.frameP [fa])] ++ kFrames [6] fa ++
     [on 8 (.frameP [fb])] ++ kFrames [5] fb)

/-- A template's text at ancilla site `a` and record base `mb`. -/
def Tmpl.inst (a mb : GExpr) : Tmpl → QParamPPMAST
  | .phase => .nop
  | .frame P => .frameP P
  | .quarter r => quarterAt a mb r
  | .inject r => injectAt a mb r
  | .synth r => ppmRotSynth r
  | .cczTel x y z => cczTelAt a mb x y z
  | .ccxTel x y z => ccxTelAt a mb x y z
  | .accxTel x y z => accxTelAt a mb x y z
  | .andTel x y z => andTelAt a mb x y z
  | .quarterX r => quarterXAt a mb r

/-! ## §2. The ground resource semantics -/

/-- The two resources P6 allocates. -/
inductive Res where
  | anc   -- ancilla sites, claimed by `prepare`
  | recd  -- outcome records, claimed by a write `-> m[…]`
  deriving DecidableEq, Repr

/-- **What one execution claims**: the ancilla sites prepared, or the `m` records written, in
execution order.  A guarded body is walked as if it fires (the claim is about static instances);
a parameter branch is resolved; a loop is unfolded; a call claims nothing here (its callee owns its
own namespace); a synthesis request's band is local to its service invocation. -/
def claims (ρ : Res) (aenv : ArrEnv) : QParamPPMAST → VarEnv → List Nat
  -- a `|CCZ⟩` claims its three sites
  | .prepMagic sp d, env =>
      if ρ = .anc then
        (if sp = .cczState then [d.eval env aenv, d.eval env aenv + 1, d.eval env aenv + 2]
         else [d.eval env aenv])
      else []
  -- an `|AutoCCZ⟩` claims its nine sites `d, …, d+8` (a `|CCZ⟩` claims three)
  | .prepAutoCcz d, env =>
      if ρ = .anc then
        [d.eval env aenv, d.eval env aenv + 1, d.eval env aenv + 2, d.eval env aenv + 3,
         d.eval env aenv + 4, d.eval env aenv + 5, d.eval env aenv + 6, d.eval env aenv + 7,
         d.eval env aenv + 8]
      else []
  | .measP _ dst, env => if ρ = .recd ∧ dst.reg = .m then [dst.idx.eval env aenv] else []
  -- a record parity writes its destination record, exactly as a measurement writes one
  | .parityC _ _ _ _ dst, env => if ρ = .recd ∧ dst.reg = .m then [dst.idx.eval env aenv] else []
  | .app a b, env => claims ρ aenv a env ++ claims ρ aenv b env
  | .cond _ b, env => claims ρ aenv b env
  | .condNot _ b, env => claims ρ aenv b env
  | .embed _ b, env => claims ρ aenv b env
  | .ite p x y, env => if p.eval env aenv then claims ρ aenv x env else claims ρ aenv y env
  | .forRange v lo hi b, env =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).flatMap fun k =>
        claims ρ aenv b ((v, lo.eval env aenv + k) :: env)
  | .forRangeH v lo hi b, env =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).flatMap fun k =>
        claims ρ aenv b ((v, lo.eval env aenv + k) :: env)
  | .forRangeDown v hi b, env =>
      (List.range (hi.eval env aenv)).reverse.flatMap fun k =>
        claims ρ aenv b ((v, k) :: env)
  | _, _ => []

theorem claims_seqAll (ρ : Res) (aenv : ArrEnv) (env : VarEnv) :
    ∀ xs : List QParamPPMAST,
      claims ρ aenv (QParamPPMAST.seqAll xs) env = xs.flatMap fun x => claims ρ aenv x env
  | [] => by simp [QParamPPMAST.seqAll, claims]
  | [x] => by simp [QParamPPMAST.seqAll]
  | x :: y :: ys => by
      show claims ρ aenv (.app x (QParamPPMAST.seqAll (y :: ys))) env = _
      simp only [claims, claims_seqAll ρ aenv env (y :: ys), List.flatMap_cons]

/-! ## §3. Intervals -/

/-- `L` is duplicate-free and lies in `[lo, hi)`. -/
def Fits (L : List Nat) (lo hi : Nat) : Prop :=
  L.Nodup ∧ ∀ x ∈ L, lo ≤ x ∧ x < hi

theorem Fits.nil (lo hi : Nat) : Fits [] lo hi := ⟨List.nodup_nil, by simp⟩

theorem Fits.mono {L : List Nat} {lo hi lo' hi' : Nat} (h : Fits L lo hi)
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') : Fits L lo' hi' :=
  ⟨h.1, fun x hx => ⟨le_trans hlo (h.2 x hx).1, lt_of_lt_of_le (h.2 x hx).2 hhi⟩⟩

/-- Two lists on adjacent intervals. -/
theorem Fits.append {L₁ L₂ : List Nat} {a b c : Nat} (h₁ : Fits L₁ a b) (h₂ : Fits L₂ b c)
    (hab : a ≤ b) (hbc : b ≤ c) : Fits (L₁ ++ L₂) a c := by
  refine ⟨List.nodup_append.2 ⟨h₁.1, h₂.1, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    have h1 := (h₁.2 x hx).2
    have h2 := (h₂.2 y hy).1
    omega
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ⟨(h₁.2 x hx).1, by have := (h₁.2 x hx).2; omega⟩
    · exact ⟨by have := (h₂.2 x hx).1; omega, (h₂.2 x hx).2⟩

/-- `n` trips laid at pitch `W` from `base`: each trip in its own slot ⇒ the whole loop fits. -/
theorem Fits.flatMap_range {f : Nat → List Nat} {base W : Nat} :
    ∀ n : Nat, (∀ k < n, Fits (f k) (base + k * W) (base + (k + 1) * W)) →
      Fits ((List.range n).flatMap f) base (base + n * W)
  | 0, _ => by simpa using Fits.nil base base
  | n + 1, h => by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have ih := Fits.flatMap_range n (fun k hk => h k (by omega))
      have hn := h n (by omega)
      refine Fits.append ih hn ?_ ?_
      · exact Nat.le_add_right _ _
      · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ n)) _

/-- The same loop walked backwards: the claim is a permutation of the forward one. -/
theorem Fits.flatMap_range_reverse {f : Nat → List Nat} {base W n : Nat}
    (h : ∀ k < n, Fits (f k) (base + k * W) (base + (k + 1) * W)) :
    Fits ((List.range n).reverse.flatMap f) base (base + n * W) := by
  have hp : ((List.range n).reverse.flatMap f).Perm ((List.range n).flatMap f) :=
    (List.reverse_perm _).flatMap_right f
  have hf := Fits.flatMap_range n h
  exact ⟨hp.nodup_iff.2 hf.1, fun x hx => hf.2 x (hp.mem_iff.1 hx)⟩

/-! ## §4. Templates claim their demand -/

/-- Ancilla sites one instance consumes, or records it writes. -/
def Tmpl.demand (t : Tmpl) : Res → Nat
  | .anc => t.anc
  | .recd => t.recs

/-- The base a template's claims are measured from. -/
def base (ρ : Res) (a mb : GExpr) : GExpr :=
  match ρ with
  | .anc => a
  | .recd => mb

theorem quarterAt_claims (ρ : Res) (aenv : ArrEnv) (env : VarEnv) (a mb : GExpr) (r : RotSym) :
    claims ρ aenv (quarterAt a mb r) env =
      match ρ with
      | .anc => [a.eval env aenv]
      | .recd => [mb.eval env aenv + 0, mb.eval env aenv + 1] := by
  cases ρ <;> cases hn : r.neg <;>
    simp [quarterAt, hn, claims_seqAll, claims, mAt, FormalRV.Core.Symbolic.NExpr.eval]

theorem injectAt_claims (ρ : Res) (aenv : ArrEnv) (env : VarEnv) (a mb : GExpr) (r : RotSym) :
    claims ρ aenv (injectAt a mb r) env =
      match ρ with
      | .anc => [a.eval env aenv, a.eval env aenv + 1] ++
          (if r.neg then [a.eval env aenv + 2] else [])
      | .recd => [mb.eval env aenv + 0, mb.eval env aenv + 1,
                  mb.eval env aenv + 2 + 0, mb.eval env aenv + 2 + 1] ++
          (if r.neg then [mb.eval env aenv + 4 + 0, mb.eval env aenv + 4 + 1] else []) := by
  cases ρ <;> cases hn : r.neg <;>
    simp [injectAt, hn, claims_seqAll, claims, mAt, quarterAt_claims,
      FormalRV.Core.Symbolic.NExpr.eval]

/-- **Each template claims exactly inside its demand**, without repetition. -/
theorem inst_fits (ρ : Res) (aenv : ArrEnv) (env : VarEnv) (a mb : GExpr) (t : Tmpl) :
    Fits (claims ρ aenv (t.inst a mb) env) ((base ρ a mb).eval env aenv)
      ((base ρ a mb).eval env aenv + t.demand ρ) := by
  cases t with
  | phase => exact Fits.nil _ _
  | frame P => exact Fits.nil _ _
  | synth r => exact Fits.nil _ _
  | quarter r =>
      rw [Tmpl.inst, quarterAt_claims]
      cases ρ <;> refine ⟨by simp, ?_⟩ <;> intro x hx <;>
        simp [Tmpl.demand, Tmpl.anc, Tmpl.recs, base] at hx ⊢ <;> omega
  | inject r =>
      rw [Tmpl.inst, injectAt_claims]
      cases ρ <;> cases hn : r.neg <;> refine ⟨by simp [Nat.add_assoc], ?_⟩ <;> intro x hx <;>
        simp [Tmpl.demand, Tmpl.anc, Tmpl.recs, base, hn] at hx ⊢ <;> omega
  | cczTel x y z =>
      rw [Tmpl.inst]
      cases ρ <;> refine ⟨?_, ?_⟩ <;>
        simp [cczTelAt, czQuartersAt, claims_seqAll, claims, mAt, quarterAt_claims, Tmpl.demand,
          Tmpl.anc, Tmpl.recs, base, FormalRV.Core.Symbolic.NExpr.eval] <;> omega
  | ccxTel x y z =>
      rw [Tmpl.inst]
      cases ρ <;> refine ⟨?_, ?_⟩ <;>
        simp [ccxTelAt, cnotQuartersAt, czQuartersAt, claims_seqAll, claims, mAt,
          quarterAt_claims, Tmpl.demand, Tmpl.anc, Tmpl.recs, base,
          FormalRV.Core.Symbolic.NExpr.eval] <;> omega
  | accxTel x y z =>
      rw [Tmpl.inst]
      cases ρ <;> refine ⟨?_, ?_⟩ <;>
        simp [accxTelAt, accxPairAt, claims_seqAll, claims, mAt, Tmpl.demand, Tmpl.anc,
          Tmpl.recs, base, FormalRV.Core.Symbolic.NExpr.eval]
  | quarterX r =>
      rw [Tmpl.inst]
      cases ρ <;> cases hn : r.neg <;> refine ⟨?_, ?_⟩ <;>
        simp [quarterXAt, hn, claims_seqAll, claims, mAt, Tmpl.demand, Tmpl.anc, Tmpl.recs, base,
          FormalRV.Core.Symbolic.NExpr.eval]
  | andTel x y z =>
      rw [Tmpl.inst]
      cases ρ <;> refine ⟨?_, ?_⟩ <;>
        simp [andTelAt, cnotQuartersAt, claims_seqAll, claims, mAt, quarterAt_claims,
          Tmpl.demand, Tmpl.anc, Tmpl.recs, base, FormalRV.Core.Symbolic.NExpr.eval] <;> omega

/-! ## §5. Cursors and blocks -/

/-- The allocator's state: the next free ancilla site and the next free outcome record. -/
structure Cursor where
  anc : GExpr
  recd : GExpr

def Cursor.get (σ : Cursor) : Res → GExpr
  | .anc => σ.anc
  | .recd => σ.recd

/-- The offset already consumed inside a block, for resource `ρ`. -/
def off : Res → Nat → Nat → Nat
  | .anc, n, _ => n
  | .recd, _, mn => mn

/-- The instances of a block: the `j`-th at `σ + (Σ_{i<j} demand)`. -/
def blockList (σ : Cursor) : Nat → Nat → Block → List QParamPPMAST
  | _, _, [] => []
  | n, mn, t :: ts =>
      t.inst (.add σ.anc (.lit n)) (.add σ.recd (.lit mn)) :: blockList σ (n + t.anc)
        (mn + t.recs) ts

/-- Total demand of a block. -/
def Block.demand (ts : Block) (ρ : Res) : Nat := (ts.map (·.demand ρ)).sum

/-- **[A-Block].**  Lay a block at the cursor; the exit is the cursor plus its demand. -/
def blockAt (σ : Cursor) (ts : Block) : QParamPPMAST × Cursor :=
  (QParamPPMAST.seqAll (blockList σ 0 0 ts),
   ⟨.add σ.anc (.lit (Block.demand ts .anc)), .add σ.recd (.lit (Block.demand ts .recd))⟩)

theorem blockList_fits (ρ : Res) (aenv : ArrEnv) (env : VarEnv) (σ : Cursor) :
    ∀ (ts : Block) (n mn : Nat),
      Fits ((blockList σ n mn ts).flatMap fun x => claims ρ aenv x env)
        ((σ.get ρ).eval env aenv + off ρ n mn)
        ((σ.get ρ).eval env aenv + off ρ n mn + Block.demand ts ρ)
  | [], n, mn => by simpa [blockList, Block.demand] using Fits.nil _ _
  | t :: ts, n, mn => by
      simp only [blockList, List.flatMap_cons]
      have h₁ := inst_fits ρ aenv env (.add σ.anc (.lit n)) (.add σ.recd (.lit mn)) t
      have h₂ := blockList_fits ρ aenv env σ ts (n + t.anc) (mn + t.recs)
      have hb : (base ρ (.add σ.anc (.lit n)) (.add σ.recd (.lit mn))).eval env aenv =
          (σ.get ρ).eval env aenv + off ρ n mn := by
        cases ρ <;> simp [base, Cursor.get, off, FormalRV.Core.Symbolic.NExpr.eval]
      have ho : off ρ (n + t.anc) (mn + t.recs) = off ρ n mn + t.demand ρ := by
        cases ρ <;> simp [off, Tmpl.demand]
      have hd : Block.demand (t :: ts) ρ = t.demand ρ + Block.demand ts ρ := by
        simp [Block.demand]
      rw [hb] at h₁
      rw [ho, ← Nat.add_assoc] at h₂
      rw [hd, ← Nat.add_assoc]
      exact Fits.append h₁ h₂ (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem blockAt_fits (ρ : Res) (aenv : ArrEnv) (env : VarEnv) (σ : Cursor) (ts : Block) :
    Fits (claims ρ aenv (blockAt σ ts).1 env) ((σ.get ρ).eval env aenv)
      (((blockAt σ ts).2.get ρ).eval env aenv) ∧
    (σ.get ρ).eval env aenv ≤ ((blockAt σ ts).2.get ρ).eval env aenv := by
  have h := blockList_fits ρ aenv env σ ts 0 0
  have h0 : off ρ 0 0 = 0 := by cases ρ <;> rfl
  have hexit : ((blockAt σ ts).2.get ρ).eval env aenv =
      (σ.get ρ).eval env aenv + Block.demand ts ρ := by
    cases ρ <;> simp [blockAt, Cursor.get, FormalRV.Core.Symbolic.NExpr.eval]
  have hclaims : claims ρ aenv (blockAt σ ts).1 env =
      (blockList σ 0 0 ts).flatMap (fun x => claims ρ aenv x env) :=
    claims_seqAll ρ aenv env _
  rw [hexit, hclaims]
  rw [h0, Nat.add_zero] at h
  exact ⟨h, Nat.le_add_right _ _⟩

/-- `blockAt_fits`, keyed on the block equation a rule carries. -/
theorem blockAt_fits' {ρ : Res} {aenv : ArrEnv} {env : VarEnv} {σ σ₁ : Cursor} {ts : Block}
    {blk : QParamPPMAST} (hb : blockAt σ ts = (blk, σ₁)) :
    Fits (claims ρ aenv blk env) ((σ.get ρ).eval env aenv) ((σ₁.get ρ).eval env aenv) ∧
    (σ.get ρ).eval env aenv ≤ (σ₁.get ρ).eval env aenv := by
  have := blockAt_fits ρ aenv env σ ts
  rw [hb] at this
  exact this

/-! ## §6. The rules of P6 -/

/-- The loop node P6 emits for each loop kind. -/
def loopNode : LoopKind → String → GExpr → GExpr → QParamPPMAST → QParamPPMAST
  | .asc, v, lo, hi, b => .forRange v lo hi b
  | .head, v, lo, hi, b => .forRangeH v lo hi b
  | .desc, v, _, hi, b => .forRangeDown v hi b

/-- Trip `v`'s cursor inside a loop laid at pitch `(Wa, Wm)` from `σ`: `σ + (v − lo)·W`. -/
def Cursor.trip (σ : Cursor) (v : String) (lo Wa Wm : GExpr) : Cursor :=
  ⟨.add σ.anc (.mul (.sub (.var v) lo) Wa), .add σ.recd (.mul (.sub (.var v) lo) Wm)⟩

/-- The cursor after the loop: `σ + (hi − lo)·W`. -/
def Cursor.after (σ : Cursor) (lo hi Wa Wm : GExpr) : Cursor :=
  ⟨.add σ.anc (.mul (.sub hi lo) Wa), .add σ.recd (.mul (.sub hi lo) Wm)⟩

/-- Both arms of a branch start at `σ`; the continuation starts past both: `σx + (σy − σ)`.  After
an empty arm it starts where the other one ends.  The value is the same (`Cursor.join_eval`), and the
bound of it over a loop is smaller: `c − c` is bounded by the range of `c`, not by 0. -/
def Cursor.join (σ : Cursor) (x y : TmplIR) (σx σy : Cursor) : Cursor :=
  if x.isEmpty then σy
  else if y.isEmpty then σx
  else ⟨.add σx.anc (.sub σy.anc σ.anc), .add σx.recd (.sub σy.recd σ.recd)⟩

/-- A loop's pitch for resource `ρ`. -/
def pitch (ρ : Res) (Wa Wm : GExpr) : GExpr :=
  match ρ with
  | .anc => Wa
  | .recd => Wm

/-- **The rules of P6.**  `Alloc σ pend V T σ'`: from cursor `σ`, with the templates `pend` of an
open run still to be laid, the template program `V` is allocated as the PPM program `T`, leaving
cursor `σ'`.  A block is laid before every barrier and at the end of every body, which is exactly
where the production compiler flushes. -/
inductive Alloc : Cursor → Block → TmplIR → QParamPPMAST → Cursor → Prop where
  /-- End of a body: lay the open run. -/
  | done {σ σ' : Cursor} {pend : Block} {blk : QParamPPMAST}
      (hb : blockAt σ pend = (blk, σ')) : Alloc σ pend [] blk σ'
  /-- A leaf extends the open run. -/
  | leaf {σ σ' : Cursor} {pend ts : Block} {rest : TmplIR} {T : QParamPPMAST}
      (h : Alloc σ (pend ++ ts) rest T σ') : Alloc σ pend (.leaf ts :: rest) T σ'
  | meas {σ σ₁ σ' : Cursor} {pend : Block} {blk T : QParamPPMAST} {q k : GExpr} {rest : TmplIR}
      (hb : blockAt σ pend = (blk, σ₁)) (h : Alloc σ₁ [] rest T σ') :
      Alloc σ pend (.meas q k :: rest) (.app blk (.app (.meas q k) T)) σ'
  /-- A call claims nothing in the caller: the callee owns its own resource namespace. -/
  | call {σ σ₁ σ' : Cursor} {pend : Block} {blk T : QParamPPMAST} {g : String}
      {as : List GExpr} {m : MapExpr} {rest : TmplIR}
      (hb : blockAt σ pend = (blk, σ₁)) (h : Alloc σ₁ [] rest T σ') :
      Alloc σ pend (.call g as m :: rest) (.app blk (.app (.call g as m) T)) σ'
  | cond {σ σ₁ σb σ' : Cursor} {pend : Block} {blk Tb T : QParamPPMAST} {s : CSite}
      {b rest : TmplIR}
      (hb : blockAt σ pend = (blk, σ₁)) (hbody : Alloc σ₁ [] b Tb σb) (h : Alloc σb [] rest T σ') :
      Alloc σ pend (.cond s b :: rest) (.app blk (.app (.cond s Tb) T)) σ'
  /-- **[A-Par]**: the parity writes the record at the cursor, and its guarded body is laid past it
  — `parity m[r] <- …; when m[r]: T` with `r` the cursor's record (the OCaml allocator's arm). -/
  | condPar {σ σ₁ σb σ' : Cursor} {pend : Block} {blk Tb T : QParamPPMAST} {v : String}
      {n : GExpr} {s : CSite} {p : GPred} {b rest : TmplIR}
      (hb : blockAt σ pend = (blk, σ₁))
      (hbody : Alloc ⟨σ₁.anc, .add σ₁.recd (.lit 1)⟩ [] b Tb σb) (h : Alloc σb [] rest T σ') :
      Alloc σ pend (.condPar v n s p b :: rest)
        (.app blk (.app (.app (.parityC v n s p (mAt σ₁.recd 0)) (.cond (mAt σ₁.recd 0) Tb)) T)) σ'
  | embed {σ σ₁ σb σ' : Cursor} {pend : Block} {blk Tb T : QParamPPMAST} {o : GExpr}
      {b rest : TmplIR}
      (hb : blockAt σ pend = (blk, σ₁)) (hbody : Alloc σ₁ [] b Tb σb) (h : Alloc σb [] rest T σ') :
      Alloc σ pend (.embed o b :: rest) (.app blk (.app (.embed o Tb) T)) σ'
  /-- A parameter branch: both arms start at the same cursor (only one runs). -/
  | ite {σ σ₁ σx σy σ' : Cursor} {pend : Block} {blk Tx Ty T : QParamPPMAST} {p : GPred}
      {x y rest : TmplIR}
      (hb : blockAt σ pend = (blk, σ₁)) (hx : Alloc σ₁ [] x Tx σx) (hy : Alloc σ₁ [] y Ty σy)
      (h : Alloc (σ₁.join x y σx σy) [] rest T σ') :
      Alloc σ pend (.ite p x y :: rest) (.app blk (.app (.ite p Tx Ty) T)) σ'
  /-- A loop: trip `v` at `σ₁ + (v − lo)·W`.  The one semantic premise, `fit`, says each trip's
  own exit stays inside its slot of width `W`; binder hygiene makes the slots well defined. -/
  | loop {σ σ₁ σb σ' : Cursor} {pend : Block} {blk Tb T : QParamPPMAST} {κ : LoopKind}
      {v : String} {lo hi Wa Wm : GExpr} {b rest : TmplIR}
      (hb : blockAt σ pend = (blk, σ₁))
      (hdesc : κ = .desc → lo = .lit 0)
      (hlo : v ∉ lo.freeVars []) (hσa : v ∉ σ₁.anc.freeVars []) (hσm : v ∉ σ₁.recd.freeVars [])
      (hWa : v ∉ Wa.freeVars []) (hWm : v ∉ Wm.freeVars [])
      (hbody : Alloc (σ₁.trip v lo Wa Wm) [] b Tb σb)
      (fit : ∀ (ρ : Res) (aenv : ArrEnv) (env : VarEnv) (k : Nat),
          k < hi.eval env aenv - lo.eval env aenv →
          (σb.get ρ).eval ((v, lo.eval env aenv + k) :: env) aenv ≤
            (σ₁.get ρ).eval env aenv + (k + 1) * (pitch ρ Wa Wm).eval env aenv)
      (h : Alloc (σ₁.after lo hi Wa Wm) [] rest T σ') :
      Alloc σ pend (.loop κ v lo hi b :: rest) (.app blk (.app (loopNode κ v lo hi Tb) T)) σ'

/-! ## §7. The allocation theorem -/


/-- Three adjacent intervals. -/
theorem Fits.append₃ {L₁ L₂ L₃ : List Nat} {a b c d : Nat} (h₁ : Fits L₁ a b) (h₂ : Fits L₂ b c)
    (h₃ : Fits L₃ c d) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    Fits (L₁ ++ (L₂ ++ L₃)) a d :=
  Fits.append h₁ (Fits.append h₂ h₃ hbc hcd) hab (le_trans hbc hcd)

/-- An empty body ends where it starts. -/
theorem Alloc.nil_eval {σ σ' : Cursor} {T : QParamPPMAST} (h : Alloc σ [] [] T σ') (ρ : Res)
    (aenv : ArrEnv) (env : VarEnv) : (σ'.get ρ).eval env aenv = (σ.get ρ).eval env aenv := by
  cases h with
  | done hb =>
      obtain rfl := congrArg Prod.snd hb
      cases ρ <;>
        simp [blockAt, Cursor.get, Block.demand, FormalRV.Core.Symbolic.NExpr.eval]

/-- The continuation of a branch starts at `σx + (σy − σ)`. -/
theorem Cursor.join_eval {σ σx σy : Cursor} {x y : TmplIR} {Tx Ty : QParamPPMAST}
    (hx : Alloc σ [] x Tx σx) (hy : Alloc σ [] y Ty σy) (ρ : Res) (aenv : ArrEnv) (env : VarEnv)
    (hle : (σ.get ρ).eval env aenv ≤ (σy.get ρ).eval env aenv) :
    ((σ.join x y σx σy).get ρ).eval env aenv =
      (σx.get ρ).eval env aenv + ((σy.get ρ).eval env aenv - (σ.get ρ).eval env aenv) := by
  unfold Cursor.join
  split
  · rename_i h
    obtain rfl := List.isEmpty_iff.1 h
    have := hx.nil_eval ρ aenv env
    omega
  · split
    · rename_i h
      obtain rfl := List.isEmpty_iff.1 h
      have := hy.nil_eval ρ aenv env
      omega
    · cases ρ <;> simp [Cursor.get, FormalRV.Core.Symbolic.NExpr.eval]

/-- **The allocation theorem.**  In every execution, the ancilla sites a P6-allocated program
prepares — and the outcome records it writes — are pairwise distinct and lie in `[⟦σ⟧, ⟦σ'⟧)`;
and the cursor only moves forward. -/
theorem Alloc.fits {σ : Cursor} {pend : Block} {V : TmplIR} {T : QParamPPMAST} {σ' : Cursor}
    (h : Alloc σ pend V T σ') (ρ : Res) (aenv : ArrEnv) :
    ∀ env : VarEnv,
      Fits (claims ρ aenv T env) ((σ.get ρ).eval env aenv) ((σ'.get ρ).eval env aenv) ∧
      (σ.get ρ).eval env aenv ≤ (σ'.get ρ).eval env aenv := by
  induction h with
  | done hb => intro env; exact blockAt_fits' hb
  | leaf _ ih => exact ih
  | meas hb _ ih =>
      intro env
      have hB := blockAt_fits' (ρ := ρ) (aenv := aenv) (env := env) hb
      obtain ⟨hT, hT'⟩ := ih env
      refine ⟨?_, le_trans hB.2 hT'⟩
      simpa [claims] using Fits.append hB.1 hT hB.2 hT'
  | call hb _ ih =>
      intro env
      have hB := blockAt_fits' (ρ := ρ) (aenv := aenv) (env := env) hb
      obtain ⟨hT, hT'⟩ := ih env
      refine ⟨?_, le_trans hB.2 hT'⟩
      simpa [claims] using Fits.append hB.1 hT hB.2 hT'
  | cond hb _ _ ihb ih =>
      intro env
      have hB := blockAt_fits' (ρ := ρ) (aenv := aenv) (env := env) hb
      obtain ⟨hTb, hTb'⟩ := ihb env
      obtain ⟨hT, hT'⟩ := ih env
      refine ⟨?_, le_trans hB.2 (le_trans hTb' hT')⟩
      simpa [claims] using Fits.append₃ hB.1 hTb hT hB.2 hTb' hT'
  | embed hb _ _ ihb ih =>
      intro env
      have hB := blockAt_fits' (ρ := ρ) (aenv := aenv) (env := env) hb
      obtain ⟨hTb, hTb'⟩ := ihb env
      obtain ⟨hT, hT'⟩ := ih env
      refine ⟨?_, le_trans hB.2 (le_trans hTb' hT')⟩
      simpa [claims] using Fits.append₃ hB.1 hTb hT hB.2 hTb' hT'
  | @condPar σ σ₁ σb σ' pend blk Tb T v n s p b rest hb _ _ ihb ih =>
      intro env
      have hB := blockAt_fits' (ρ := ρ) (aenv := aenv) (env := env) hb
      obtain ⟨hTb, hTb'⟩ := ihb env
      obtain ⟨hT, hT'⟩ := ih env
      -- the parity's own claim: the one record at the cursor (nothing for ancillas)
      have hP : Fits (claims ρ aenv (.parityC v n s p (mAt σ₁.recd 0)) env)
          ((σ₁.get ρ).eval env aenv)
          (((⟨σ₁.anc, .add σ₁.recd (.lit 1)⟩ : Cursor).get ρ).eval env aenv) ∧
          (σ₁.get ρ).eval env aenv
            ≤ (((⟨σ₁.anc, .add σ₁.recd (.lit 1)⟩ : Cursor).get ρ).eval env aenv) := by
        cases ρ with
        | anc =>
            refine ⟨?_, le_rfl⟩
            simpa [claims, Cursor.get] using Fits.nil ((σ₁.anc).eval env aenv)
              ((σ₁.anc).eval env aenv)
        | recd =>
            refine ⟨⟨List.nodup_singleton _, ?_⟩, ?_⟩
            · intro x hx
              simp [claims, mAt, Cursor.get, FormalRV.Core.Symbolic.NExpr.eval] at hx ⊢
              omega
            · simp [Cursor.get, FormalRV.Core.Symbolic.NExpr.eval]
      have hPB := Fits.append hP.1 hTb hP.2 hTb'
      refine ⟨?_, le_trans hB.2 (le_trans hP.2 (le_trans hTb' hT'))⟩
      simpa [claims, List.append_assoc] using
        Fits.append₃ hB.1 hPB hT hB.2 (le_trans hP.2 hTb') hT'
  | @ite σ σ₁ σx σy σ' pend blk Tx Ty T p x y rest hb hx hy _ ihx ihy ih =>
      intro env
      have hB := blockAt_fits' (ρ := ρ) (aenv := aenv) (env := env) hb
      obtain ⟨hX, hX'⟩ := ihx env
      obtain ⟨hY, hY'⟩ := ihy env
      obtain ⟨hT, hT'⟩ := ih env
      rw [Cursor.join_eval hx hy ρ aenv env hY'] at hT hT'
      have hbr : Fits (if p.eval env aenv then claims ρ aenv Tx env else claims ρ aenv Ty env)
          ((σ₁.get ρ).eval env aenv)
          ((σx.get ρ).eval env aenv + ((σy.get ρ).eval env aenv - (σ₁.get ρ).eval env aenv)) := by
        split
        · exact hX.mono le_rfl (Nat.le_add_right _ _)
        · exact hY.mono le_rfl (by omega)
      refine ⟨?_, by omega⟩
      simpa [claims] using Fits.append₃ hB.1 hbr hT hB.2 (by omega) hT'
  | @loop σ σ₁ σb σ' pend blk Tb T κ v lo hi Wa Wm b rest hb hdesc hlo hσa hσm hWa hWm _ fit _
      ihb ih =>
      intro env
      have hB := blockAt_fits' (ρ := ρ) (aenv := aenv) (env := env) hb
      obtain ⟨hT, hT'⟩ := ih env
      have hσfree : v ∉ (σ₁.get ρ).freeVars [] := by cases ρ <;> assumption
      have hWfree : v ∉ (pitch ρ Wa Wm).freeVars [] := by cases ρ <;> assumption
      have trip : ∀ k < hi.eval env aenv - lo.eval env aenv,
          Fits (claims ρ aenv Tb ((v, lo.eval env aenv + k) :: env))
            ((σ₁.get ρ).eval env aenv + k * (pitch ρ Wa Wm).eval env aenv)
            ((σ₁.get ρ).eval env aenv + (k + 1) * (pitch ρ Wa Wm).eval env aenv) := by
        intro k hk
        have hIH := (ihb ((v, lo.eval env aenv + k) :: env)).1
        have e1 := FormalRV.QParam.EmbedMap.eval_cons_notFree _ v (lo.eval env aenv + k) env
          aenv hσfree
        have e2 := FormalRV.QParam.EmbedMap.eval_cons_notFree _ v (lo.eval env aenv + k) env
          aenv hWfree
        have e3 := FormalRV.QParam.EmbedMap.eval_cons_notFree _ v (lo.eval env aenv + k) env
          aenv hlo
        have hentry : ((σ₁.trip v lo Wa Wm).get ρ).eval ((v, lo.eval env aenv + k) :: env) aenv =
            (σ₁.get ρ).eval env aenv + k * (pitch ρ Wa Wm).eval env aenv := by
          have hg : (σ₁.trip v lo Wa Wm).get ρ =
              .add (σ₁.get ρ) (.mul (.sub (.var v) lo) (pitch ρ Wa Wm)) := by
            cases ρ <;> rfl
          rw [hg]
          simp only [FormalRV.Core.Symbolic.NExpr.eval] at e1 e2 e3 ⊢
          rw [e1, e2, e3]
          simp
        rw [hentry] at hIH
        exact hIH.mono le_rfl (fit ρ aenv env k hk)
      have hafter : ((σ₁.after lo hi Wa Wm).get ρ).eval env aenv =
          (σ₁.get ρ).eval env aenv +
            (hi.eval env aenv - lo.eval env aenv) * (pitch ρ Wa Wm).eval env aenv := by
        cases ρ <;> simp [Cursor.after, Cursor.get, pitch, FormalRV.Core.Symbolic.NExpr.eval]
      rw [hafter] at hT hT'
      have hL : Fits (claims ρ aenv (loopNode κ v lo hi Tb) env) ((σ₁.get ρ).eval env aenv)
          ((σ₁.get ρ).eval env aenv +
            (hi.eval env aenv - lo.eval env aenv) * (pitch ρ Wa Wm).eval env aenv) := by
        cases κ with
        | asc => exact Fits.flatMap_range _ trip
        | head => exact Fits.flatMap_range _ trip
        | desc =>
            have hl := hdesc rfl
            subst hl
            have trip' : ∀ k < hi.eval env aenv,
                Fits (claims ρ aenv Tb ((v, k) :: env))
                  ((σ₁.get ρ).eval env aenv + k * (pitch ρ Wa Wm).eval env aenv)
                  ((σ₁.get ρ).eval env aenv + (k + 1) * (pitch ρ Wa Wm).eval env aenv) := by
              intro k hk
              have := trip k (by simpa [FormalRV.Core.Symbolic.NExpr.eval] using hk)
              simpa [FormalRV.Core.Symbolic.NExpr.eval] using this
            simpa [loopNode, claims, FormalRV.Core.Symbolic.NExpr.eval] using
              Fits.flatMap_range_reverse trip'
      refine ⟨?_, le_trans hB.2 (le_trans (Nat.le_add_right _ _) hT')⟩
      simpa [claims] using Fits.append₃ hB.1 hL hT hB.2 (Nat.le_add_right _ _) hT'

end FormalRV.Descent.Passes
