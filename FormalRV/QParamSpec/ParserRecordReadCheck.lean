import FormalRV.QParamSpec.Parser

/-!
# Checks for record-read coverage in the program parser

This module runs `#eval` checks of the parser's record-coverage analysis. It checks that `coverOf`
keeps a consumer endpoint built with natural subtraction as an obligation, refuses closed endpoints
below or past the written band and accepts one inside it, and that `uncoveredReads` keeps both
relative consumer endpoints as obligations while refusing a consumer with no producer or with a
later producer.
-/

open FormalRV.QParam.GateLang FormalRV.QParamSpec.ProgParser

/-! A consumer's last-slot expression adds its width after the supplied base.
For a base containing natural subtraction, the checker must retain an obligation;
it must neither assert coverage nor reject merely because the `+` spine ends early. -/
#eval show IO Unit from do
  let band : RecBand := ⟨.var "cb", .lit 4, "writer"⟩
  let endpoint := GExpr.sub
    (.add (.sub (.var "cb") (.var "back")) (.lit 2)) (.lit 1)
  unless coverOf [] band endpoint == .unknown do
    throw <| IO.userError "relative consumer endpoint must remain an obligation"
  let below := GExpr.sub (.add (.sub (.lit 10) (.lit 5)) (.lit 2)) (.lit 1)
  unless coverOf [] ⟨.lit 10, .lit 4, "writer"⟩ below == .no do
    throw <| IO.userError "closed relative endpoint below the written band must be refused"
  let above := GExpr.sub (.add (.sub (.lit 10) (.lit 1)) (.lit 8)) (.lit 1)
  unless coverOf [] ⟨.lit 10, .lit 4, "writer"⟩ above == .no do
    throw <| IO.userError "closed relative endpoint past the written band must be refused"
  unless coverOf [] ⟨.lit 10, .lit 4, "writer"⟩
      (.add (.sub (.lit 10) (.lit 1)) (.lit 2)) == .yes do
    throw <| IO.userError "closed relative endpoint inside the written band must be accepted"
  IO.println "═══ relative consumer endpoint: obligation + 2 refusals + acceptance ═══"

#eval show IO Unit from do
  let bands : BandTbl :=
    [("writer", 0, ["cb"], .lit 4), ("consumer", 0, ["mb", "width"], .var "width")]
  let write := Circ.call "writer" [.var "cb"] .idM
  let read := Circ.call "consumer" [.sub (.var "cb") (.var "back"), .lit 2] .idM
  let deferred := uncoveredReads bands ["consumer"] (.seq write read)
  unless deferred.length == 2 && deferred.all (·.2) do
    throw <| IO.userError "both relative consumer endpoints must remain obligations"
  let missing := uncoveredReads bands ["consumer"] read
  unless missing.length == 2 && missing.all (fun r ↦ !r.2) do
    throw <| IO.userError "a consumer with no producer must still be refused"
  let early := uncoveredReads bands ["consumer"] (.seq read write)
  unless early == missing do
    throw <| IO.userError "a later producer must not cover an earlier consumer"
  IO.println "═══ consumer calls: both obligations retained; missing/late producer refused ═══"

