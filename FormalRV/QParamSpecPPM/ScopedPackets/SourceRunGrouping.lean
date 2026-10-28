import FormalRV.QParamSpecPPM.ScopedPackets.SourceSequenceAssociation

/-!
# Proof-producing grouping of coherent source runs

This module is a proof-producing sequence normalizer. `normalize` (through `join`, `right`, `prepend` and
`group`) preserves the ordered source operations and all non-sequence nodes (`preserves_structure`).
Maximal `coherent` segments become single children of the structural producer, so pending compiler runs
are not closed at an arbitrary source parenthesis.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.SourceRunGrouping

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.SourceSequenceAssociation

def coherent : Circ → Bool
  | .seq a b => coherent a && coherent b
  | c => (Circ.runRots c).isSome

structure Result (src : Circ) where
  out : Circ
  shape : Shape out src

def join (a b : Circ) : Result (.seq a b) :=
  match a with
  | .seq x y =>
      let tail := join y b
      ⟨.seq x tail.out, .trans (.seq (.refl x) tail.shape) (.unassoc x y b)⟩
  | a => ⟨.seq a b, .refl _⟩

def right : (src : Circ) → Result src
  | .seq a b =>
      let x := right a
      let y := right b
      let z := join x.out y.out
      ⟨z.out, .trans z.shape (.seq x.shape y.shape)⟩
  | a => ⟨a, .refl a⟩

def prepend (a b : Circ) : Result (.seq a b) :=
  match b with
  | .seq h t =>
      if coherent a && coherent h then
        ⟨.seq (.seq a h) t, .assoc a h t⟩
      else ⟨.seq a (.seq h t), .refl _⟩
  | b => ⟨.seq a b, .refl _⟩

def group : (src : Circ) → Result src
  | .seq a b =>
      let tail := group b
      let joined := prepend a tail.out
      ⟨joined.out, .trans joined.shape (.seq (.refl a) tail.shape)⟩
  | a => ⟨a, .refl a⟩

def normalize (src : Circ) : Result src :=
  let r := right src
  let g := group r.out
  ⟨g.out, .trans g.shape r.shape⟩

theorem preserves_structure (src : Circ) : atoms (normalize src).out = atoms src :=
  (normalize src).shape.atoms_eq

#verify_clean join
#verify_clean right
#verify_clean prepend
#verify_clean group
#verify_clean normalize
#verify_clean preserves_structure

end FormalRV.QParamSpecPPM.SourceRunGrouping
