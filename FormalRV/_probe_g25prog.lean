import FormalRV.Audit.Gidney2025.Resource.Program

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace G25Probe

open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025.ResourceProof (gProgC)

def tailAt : Nat → Circ → Circ
  | 0,     c            => c
  | n + 1, Circ.seq _ b => tailAt n b
  | _ + 1, c            => c

def stmtAt (k : Nat) (c : Circ) : Circ :=
  match tailAt k c with
  | Circ.seq a _ => a
  | d            => d

def gS (k : Nat) : Circ := stmtAt k gProgC

def calleeName : Circ → String
  | Circ.call n _ _ => n
  | _               => ""

def headTag : Circ → String
  | Circ.call n _ _ => "call " ++ n
  | Circ.seq _ _    => "seq"
  | Circ.forRange v _ _ _ => "forRange " ++ v
  | Circ.H _        => "H"
  | Circ.X _        => "X"
  | _               => "other"

#eval (List.range 8).map (fun k => headTag (gS k))
#eval headTag gProgC

example : gProgC = (gS 0 ⨾ (gS 1 ⨾ (gS 2 ⨾ (gS 3 ⨾ (gS 4 ⨾ gS 5))))) := rfl

end G25Probe
