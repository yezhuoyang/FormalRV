import FormalRV.QParamQEC.Syntax

namespace FormalRV.Examples.AutomaticRenaming
def originalSource : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["i"], gadgets := [{ name := "probe", params := ["offset"], body := (.forRange "i" (.var "i") (.add (.var "i") (.lit 2)) (.measP [{ qubit := (.add (.var "offset") (.var "i")), kind := .z, reg := .q }] { idx := (.var "i"), reg := .c })) }], progQubits := (some (.lit 4)), progBits := (some (.lit 4)), progBody := (some (.call "probe" [(.lit 0)] (.gen (.var "#i")))), codeDecl := (some ("surface", 1)), witnessDecl := (some [("i", 0)]), codes := [] }

def renamedSource : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["i"], gadgets := [{ name := "probe", params := ["offset"], body := (.forRange "qecLoop0" (.var "i") (.add (.var "i") (.lit 2)) (.measP [{ qubit := (.add (.var "offset") (.var "qecLoop0")), kind := .z, reg := .q }] { idx := (.var "qecLoop0"), reg := .c })) }], progQubits := (some (.lit 4)), progBits := (some (.lit 4)), progBody := (some (.call "probe" [(.lit 0)] (.gen (.var "#i")))), codeDecl := (some ("surface", 1)), witnessDecl := (some [("i", 0)]), codes := [] }
end FormalRV.Examples.AutomaticRenaming
