#!/usr/bin/env python3
"""
validate_gadgets_reversible.py -- TASK B: NUMERICAL CONFIDENCE for the ELEVEN reversible
(X / CX / CCX only) GE2021 gadgets.

  cuccaroMAJ  cuccaroUMA  cuccaroMajChain  cuccaroUmaChainRev  cuccaroAdder
  relocMajChain  relocUmaChainRev  relocAdder  cxCascade  cPrepConst  cPrepMasked

WHAT IS UNDER TEST
------------------
NOT a transcription.  Every instruction list below was EXPORTED out of Lean from the SHIPPED,
INSTANTIATED gadget with the parent-verified harness (`mcp__lean-lsp__lean_run_code`, never
`lake build`):

    private def emitG (env : VarEnv) (fuel : Nat) (c : Circ) : String :=
      let l := GidneyWeld.flatC GidneyPrograms.arrs env
                 (Circ.instantiate GE2021IdealQFT.idealEnv GidneyPrograms.arrs fuel env c)
      String.intercalate ";" (l.map ...)
    #eval emitG [] 30 (Circ.call "cuccaroAdder" [.lit 4, .lit 0])

so what is simulated here is `Circ.instantiate GE2021IdealQFT.idealEnv ... (Circ.call name args)`
flattened by `GidneyWeld.flatC` -- the same object the welds and resource guards see.

⚠ `idealEnv` was checked to hold EXACTLY ONE entry named `cuccaroMAJ` / `relocAdder` /
`cPrepMasked` (129 gadgets, `gidneyGadgets` has 104), so no shadowing entry is being tested
instead of the shipped one.

TRANSCRIPTION IS MACHINE-VERIFIED.  All 102 instruction lists in `EXPORT` below were diffed,
key by key, against a fresh `IO.FS.writeFile` re-export from Lean: 102/102 identical, 0 missing,
0 extra, 0 mismatched.  Nothing here was typed by hand from a screen.

SPECS CHECKED AGAINST (all quoted, none invented here)
-----------------------------------------------------
  * `MajRel` / `UmaRel` / `CuccaroDistinct`                 GadgetSpecs.lean:148,155,163
  * `CxCascadeRel` / `CxCascadeDisjoint`                    GadgetSpecs.lean:117,127
  * `PrepConstRel`                                          GadgetSpecs.lean:181
  * `PrepMaskedRel` / `PrepMaskedDisjoint`
    / `PrepMaskedRulesOutUncontrolled`                       GadgetSpecs.lean:220,227,234
  * `cuccaroTriple` / `CuccaroTriplesOverlap`               GadgetSpecs.lean:249,257
  * the RIPPLE-CARRY ARITHMETIC and the WIRE ROLES:         CuccaroAdderDef.lean:9-13
        q_start + 0      : carry-in
        q_start + 2i + 1 : bit i of b  (TARGET; becomes (a+b+c_in) mod 2^n)
        q_start + 2i + 2 : bit i of a  (READ; preserved)
  * the RELOCATED roles, via the repo's own permutation `relocate accBase addBase n`
                                                            RelocatedTransport.lean:38-45
        carry-in accBase          -> addBase + n
        augend bit i accBase+2i+1 -> accBase + i
        addend bit i accBase+2i+2 -> addBase + i

DISCIPLINE.  Every claim carries an ATTRIBUTABLE NEGATIVE CONTROL, and each control is NAMED BY
WHAT ITS FIRING MEANS.  A run in which nothing fires is not evidence.
"""

from itertools import product

PASS, FIRED, NOTES = [], [], []


def check(name, cond):
    assert cond, "CHECK FAILED: " + name
    PASS.append(name)


def control(name, broke):
    """`broke` must be True: the perturbation BROKE the property, i.e. the check has teeth."""
    assert broke, "NEGATIVE CONTROL DID NOT FIRE: " + name
    FIRED.append(name)


def note(s):
    NOTES.append(s)


# ============================================================================================
# 0.  THE EXPORTED CIRCUITS.  Verbatim `#eval emitG [] 30 (Circ.call NAME ARGS)` output.
#     Key = "NAME(arg,arg,...)" with the arguments in the gadget's OWN parameter order:
#       cuccaroMAJ/UMA      (a,b,c)
#       cuccaro*Chain*/Adder(n,q)
#       reloc*              (n,accBase,addBase)
#       cxCascade           (n,cStride,cBase,tStride,tBase)     <-- note the order
#       cPrepConst          (addBase,c,n)
#       cPrepMasked         (ctrlIdx,addBase,c,n)
# ============================================================================================

EXPORT = {
"cuccaroMAJ(0,1,2)": "CX 2 1;CX 2 0;CCX 0 1 2",
"cuccaroMAJ(5,3,9)": "CX 9 3;CX 9 5;CCX 5 3 9",
"cuccaroMAJ(2,0,1)": "CX 1 0;CX 1 2;CCX 2 0 1",
"cuccaroUMA(0,1,2)": "CCX 0 1 2;CX 2 0;CX 0 1",
"cuccaroUMA(5,3,9)": "CCX 5 3 9;CX 9 5;CX 5 3",
"cuccaroUMA(2,0,1)": "CCX 2 0 1;CX 1 2;CX 2 0",

"cuccaroMajChain(0,0)": "",
"cuccaroMajChain(0,3)": "",
"cuccaroMajChain(1,0)": "CX 2 1;CX 2 0;CCX 0 1 2",
"cuccaroMajChain(1,3)": "CX 5 4;CX 5 3;CCX 3 4 5",
"cuccaroMajChain(2,0)": "CX 2 1;CX 2 0;CCX 0 1 2;CX 4 3;CX 4 2;CCX 2 3 4",
"cuccaroMajChain(2,3)": "CX 5 4;CX 5 3;CCX 3 4 5;CX 7 6;CX 7 5;CCX 5 6 7",
"cuccaroMajChain(3,0)": "CX 2 1;CX 2 0;CCX 0 1 2;CX 4 3;CX 4 2;CCX 2 3 4;CX 6 5;CX 6 4;CCX 4 5 6",
"cuccaroMajChain(3,3)": "CX 5 4;CX 5 3;CCX 3 4 5;CX 7 6;CX 7 5;CCX 5 6 7;CX 9 8;CX 9 7;CCX 7 8 9",
"cuccaroMajChain(4,0)": "CX 2 1;CX 2 0;CCX 0 1 2;CX 4 3;CX 4 2;CCX 2 3 4;CX 6 5;CX 6 4;CCX 4 5 6;"
                        "CX 8 7;CX 8 6;CCX 6 7 8",
"cuccaroMajChain(4,3)": "CX 5 4;CX 5 3;CCX 3 4 5;CX 7 6;CX 7 5;CCX 5 6 7;CX 9 8;CX 9 7;CCX 7 8 9;"
                        "CX 11 10;CX 11 9;CCX 9 10 11",

"cuccaroUmaChainRev(0,0)": "",
"cuccaroUmaChainRev(0,3)": "",
"cuccaroUmaChainRev(1,0)": "CCX 0 1 2;CX 2 0;CX 0 1",
"cuccaroUmaChainRev(1,3)": "CCX 3 4 5;CX 5 3;CX 3 4",
"cuccaroUmaChainRev(2,0)": "CCX 2 3 4;CX 4 2;CX 2 3;CCX 0 1 2;CX 2 0;CX 0 1",
"cuccaroUmaChainRev(2,3)": "CCX 5 6 7;CX 7 5;CX 5 6;CCX 3 4 5;CX 5 3;CX 3 4",
"cuccaroUmaChainRev(3,0)": "CCX 4 5 6;CX 6 4;CX 4 5;CCX 2 3 4;CX 4 2;CX 2 3;CCX 0 1 2;CX 2 0;CX 0 1",
"cuccaroUmaChainRev(3,3)": "CCX 7 8 9;CX 9 7;CX 7 8;CCX 5 6 7;CX 7 5;CX 5 6;CCX 3 4 5;CX 5 3;CX 3 4",
"cuccaroUmaChainRev(4,0)": "CCX 6 7 8;CX 8 6;CX 6 7;CCX 4 5 6;CX 6 4;CX 4 5;CCX 2 3 4;CX 4 2;CX 2 3;"
                           "CCX 0 1 2;CX 2 0;CX 0 1",
"cuccaroUmaChainRev(4,3)": "CCX 9 10 11;CX 11 9;CX 9 10;CCX 7 8 9;CX 9 7;CX 7 8;CCX 5 6 7;CX 7 5;"
                           "CX 5 6;CCX 3 4 5;CX 5 3;CX 3 4",

"cuccaroAdder(0,0)": "",
"cuccaroAdder(0,3)": "",
"cuccaroAdder(1,0)": "CX 2 1;CX 2 0;CCX 0 1 2;CCX 0 1 2;CX 2 0;CX 0 1",
"cuccaroAdder(1,3)": "CX 5 4;CX 5 3;CCX 3 4 5;CCX 3 4 5;CX 5 3;CX 3 4",
"cuccaroAdder(2,0)": "CX 2 1;CX 2 0;CCX 0 1 2;CX 4 3;CX 4 2;CCX 2 3 4;CCX 2 3 4;CX 4 2;CX 2 3;"
                     "CCX 0 1 2;CX 2 0;CX 0 1",
"cuccaroAdder(2,3)": "CX 5 4;CX 5 3;CCX 3 4 5;CX 7 6;CX 7 5;CCX 5 6 7;CCX 5 6 7;CX 7 5;CX 5 6;"
                     "CCX 3 4 5;CX 5 3;CX 3 4",
"cuccaroAdder(3,0)": "CX 2 1;CX 2 0;CCX 0 1 2;CX 4 3;CX 4 2;CCX 2 3 4;CX 6 5;CX 6 4;CCX 4 5 6;"
                     "CCX 4 5 6;CX 6 4;CX 4 5;CCX 2 3 4;CX 4 2;CX 2 3;CCX 0 1 2;CX 2 0;CX 0 1",
"cuccaroAdder(3,3)": "CX 5 4;CX 5 3;CCX 3 4 5;CX 7 6;CX 7 5;CCX 5 6 7;CX 9 8;CX 9 7;CCX 7 8 9;"
                     "CCX 7 8 9;CX 9 7;CX 7 8;CCX 5 6 7;CX 7 5;CX 5 6;CCX 3 4 5;CX 5 3;CX 3 4",
"cuccaroAdder(4,0)": "CX 2 1;CX 2 0;CCX 0 1 2;CX 4 3;CX 4 2;CCX 2 3 4;CX 6 5;CX 6 4;CCX 4 5 6;"
                     "CX 8 7;CX 8 6;CCX 6 7 8;CCX 6 7 8;CX 8 6;CX 6 7;CCX 4 5 6;CX 6 4;CX 4 5;"
                     "CCX 2 3 4;CX 4 2;CX 2 3;CCX 0 1 2;CX 2 0;CX 0 1",
"cuccaroAdder(4,3)": "CX 5 4;CX 5 3;CCX 3 4 5;CX 7 6;CX 7 5;CCX 5 6 7;CX 9 8;CX 9 7;CCX 7 8 9;"
                     "CX 11 10;CX 11 9;CCX 9 10 11;CCX 9 10 11;CX 11 9;CX 9 10;CCX 7 8 9;CX 9 7;"
                     "CX 7 8;CCX 5 6 7;CX 7 5;CX 5 6;CCX 3 4 5;CX 5 3;CX 3 4",
"cuccaroAdder(2,2)": "CX 4 3;CX 4 2;CCX 2 3 4;CX 6 5;CX 6 4;CCX 4 5 6;CCX 4 5 6;CX 6 4;CX 4 5;"
                     "CCX 2 3 4;CX 4 2;CX 2 3",
"cuccaroAdder(4,2)": "CX 4 3;CX 4 2;CCX 2 3 4;CX 6 5;CX 6 4;CCX 4 5 6;CX 8 7;CX 8 6;CCX 6 7 8;"
                     "CX 10 9;CX 10 8;CCX 8 9 10;CCX 8 9 10;CX 10 8;CX 8 9;CCX 6 7 8;CX 8 6;"
                     "CX 6 7;CCX 4 5 6;CX 6 4;CX 4 5;CCX 2 3 4;CX 4 2;CX 2 3",
"cuccaroAdder(5,0)": "CX 2 1;CX 2 0;CCX 0 1 2;CX 4 3;CX 4 2;CCX 2 3 4;CX 6 5;CX 6 4;CCX 4 5 6;"
                     "CX 8 7;CX 8 6;CCX 6 7 8;CX 10 9;CX 10 8;CCX 8 9 10;CCX 8 9 10;CX 10 8;"
                     "CX 8 9;CCX 6 7 8;CX 8 6;CX 6 7;CCX 4 5 6;CX 6 4;CX 4 5;CCX 2 3 4;CX 4 2;"
                     "CX 2 3;CCX 0 1 2;CX 2 0;CX 0 1",

"relocMajChain(0,0,5)": "",
"relocMajChain(0,2,9)": "",
"relocMajChain(1,0,5)": "CX 5 0;CX 5 6;CCX 6 0 5",
"relocMajChain(1,2,9)": "CX 9 2;CX 9 10;CCX 10 2 9",
"relocMajChain(2,0,5)": "CX 5 0;CX 5 7;CCX 7 0 5;CX 6 1;CX 6 5;CCX 5 1 6",
"relocMajChain(2,2,9)": "CX 9 2;CX 9 11;CCX 11 2 9;CX 10 3;CX 10 9;CCX 9 3 10",
"relocMajChain(3,0,5)": "CX 5 0;CX 5 8;CCX 8 0 5;CX 6 1;CX 6 5;CCX 5 1 6;CX 7 2;CX 7 6;CCX 6 2 7",
"relocMajChain(3,2,9)": "CX 9 2;CX 9 12;CCX 12 2 9;CX 10 3;CX 10 9;CCX 9 3 10;CX 11 4;CX 11 10;"
                        "CCX 10 4 11",
"relocMajChain(4,0,5)": "CX 5 0;CX 5 9;CCX 9 0 5;CX 6 1;CX 6 5;CCX 5 1 6;CX 7 2;CX 7 6;CCX 6 2 7;"
                        "CX 8 3;CX 8 7;CCX 7 3 8",
"relocMajChain(4,2,9)": "CX 9 2;CX 9 13;CCX 13 2 9;CX 10 3;CX 10 9;CCX 9 3 10;CX 11 4;CX 11 10;"
                        "CCX 10 4 11;CX 12 5;CX 12 11;CCX 11 5 12",

"relocUmaChainRev(0,0,5)": "",
"relocUmaChainRev(0,2,9)": "",
"relocUmaChainRev(1,0,5)": "CCX 6 0 5;CX 5 6;CX 6 0",
"relocUmaChainRev(1,2,9)": "CCX 10 2 9;CX 9 10;CX 10 2",
"relocUmaChainRev(2,0,5)": "CCX 5 1 6;CX 6 5;CX 5 1;CCX 7 0 5;CX 5 7;CX 7 0",
"relocUmaChainRev(2,2,9)": "CCX 9 3 10;CX 10 9;CX 9 3;CCX 11 2 9;CX 9 11;CX 11 2",
"relocUmaChainRev(3,0,5)": "CCX 6 2 7;CX 7 6;CX 6 2;CCX 5 1 6;CX 6 5;CX 5 1;CCX 8 0 5;CX 5 8;CX 8 0",
"relocUmaChainRev(3,2,9)": "CCX 10 4 11;CX 11 10;CX 10 4;CCX 9 3 10;CX 10 9;CX 9 3;CCX 12 2 9;"
                           "CX 9 12;CX 12 2",
"relocUmaChainRev(4,0,5)": "CCX 7 3 8;CX 8 7;CX 7 3;CCX 6 2 7;CX 7 6;CX 6 2;CCX 5 1 6;CX 6 5;CX 5 1;"
                           "CCX 9 0 5;CX 5 9;CX 9 0",
"relocUmaChainRev(4,2,9)": "CCX 11 5 12;CX 12 11;CX 11 5;CCX 10 4 11;CX 11 10;CX 10 4;CCX 9 3 10;"
                           "CX 10 9;CX 9 3;CCX 13 2 9;CX 9 13;CX 13 2",

"relocAdder(0,0,5)": "",
"relocAdder(0,2,9)": "",
"relocAdder(1,0,5)": "CX 5 0;CX 5 6;CCX 6 0 5;CCX 6 0 5;CX 5 6;CX 6 0",
"relocAdder(1,2,9)": "CX 9 2;CX 9 10;CCX 10 2 9;CCX 10 2 9;CX 9 10;CX 10 2",
"relocAdder(2,0,5)": "CX 5 0;CX 5 7;CCX 7 0 5;CX 6 1;CX 6 5;CCX 5 1 6;CCX 5 1 6;CX 6 5;CX 5 1;"
                     "CCX 7 0 5;CX 5 7;CX 7 0",
"relocAdder(2,2,9)": "CX 9 2;CX 9 11;CCX 11 2 9;CX 10 3;CX 10 9;CCX 9 3 10;CCX 9 3 10;CX 10 9;"
                     "CX 9 3;CCX 11 2 9;CX 9 11;CX 11 2",
"relocAdder(3,0,5)": "CX 5 0;CX 5 8;CCX 8 0 5;CX 6 1;CX 6 5;CCX 5 1 6;CX 7 2;CX 7 6;CCX 6 2 7;"
                     "CCX 6 2 7;CX 7 6;CX 6 2;CCX 5 1 6;CX 6 5;CX 5 1;CCX 8 0 5;CX 5 8;CX 8 0",
"relocAdder(3,2,9)": "CX 9 2;CX 9 12;CCX 12 2 9;CX 10 3;CX 10 9;CCX 9 3 10;CX 11 4;CX 11 10;"
                     "CCX 10 4 11;CCX 10 4 11;CX 11 10;CX 10 4;CCX 9 3 10;CX 10 9;CX 9 3;"
                     "CCX 12 2 9;CX 9 12;CX 12 2",
"relocAdder(4,0,5)": "CX 5 0;CX 5 9;CCX 9 0 5;CX 6 1;CX 6 5;CCX 5 1 6;CX 7 2;CX 7 6;CCX 6 2 7;"
                     "CX 8 3;CX 8 7;CCX 7 3 8;CCX 7 3 8;CX 8 7;CX 7 3;CCX 6 2 7;CX 7 6;CX 6 2;"
                     "CCX 5 1 6;CX 6 5;CX 5 1;CCX 9 0 5;CX 5 9;CX 9 0",
"relocAdder(4,2,9)": "CX 9 2;CX 9 13;CCX 13 2 9;CX 10 3;CX 10 9;CCX 9 3 10;CX 11 4;CX 11 10;"
                     "CCX 10 4 11;CX 12 5;CX 12 11;CCX 11 5 12;CCX 11 5 12;CX 12 11;CX 11 5;"
                     "CCX 10 4 11;CX 11 10;CX 10 4;CCX 9 3 10;CX 10 9;CX 9 3;CCX 13 2 9;CX 9 13;"
                     "CX 13 2",
# tight-but-legal packing accBase + n == addBase
"relocAdder(3,0,3)": "CX 3 0;CX 3 6;CCX 6 0 3;CX 4 1;CX 4 3;CCX 3 1 4;CX 5 2;CX 5 4;CCX 4 2 5;"
                     "CCX 4 2 5;CX 5 4;CX 4 2;CCX 3 1 4;CX 4 3;CX 3 1;CCX 6 0 3;CX 3 6;CX 6 0",
"relocAdder(2,0,2)": "CX 2 0;CX 2 4;CCX 4 0 2;CX 3 1;CX 3 2;CCX 2 1 3;CCX 2 1 3;CX 3 2;CX 2 1;"
                     "CCX 4 0 2;CX 2 4;CX 4 0",
"relocAdder(5,0,6)": "CX 6 0;CX 6 11;CCX 11 0 6;CX 7 1;CX 7 6;CCX 6 1 7;CX 8 2;CX 8 7;CCX 7 2 8;"
                     "CX 9 3;CX 9 8;CCX 8 3 9;CX 10 4;CX 10 9;CCX 9 4 10;CCX 9 4 10;CX 10 9;"
                     "CX 9 4;CCX 8 3 9;CX 9 8;CX 8 3;CCX 7 2 8;CX 8 7;CX 7 2;CCX 6 1 7;CX 7 6;"
                     "CX 6 1;CCX 11 0 6;CX 6 11;CX 11 0",
# ILLEGAL packing: accBase + n > addBase, so acc [0..3] and addend [3..6] SHARE wire 3.
"relocAdder(4,0,3)": "CX 3 0;CX 3 7;CCX 7 0 3;CX 4 1;CX 4 3;CCX 3 1 4;CX 5 2;CX 5 4;CCX 4 2 5;"
                     "CX 6 3;CX 6 5;CCX 5 3 6;CCX 5 3 6;CX 6 5;CX 5 3;CCX 4 2 5;CX 5 4;CX 4 2;"
                     "CCX 3 1 4;CX 4 3;CX 3 1;CCX 7 0 3;CX 3 7;CX 7 0",

# WIDER widths (n = 6, 8) -- the loop bodies, not just the small cases
"cuccaroAdder(6,0)": "CX 2 1;CX 2 0;CCX 0 1 2;CX 4 3;CX 4 2;CCX 2 3 4;CX 6 5;CX 6 4;CCX 4 5 6;"
                     "CX 8 7;CX 8 6;CCX 6 7 8;CX 10 9;CX 10 8;CCX 8 9 10;CX 12 11;CX 12 10;"
                     "CCX 10 11 12;CCX 10 11 12;CX 12 10;CX 10 11;CCX 8 9 10;CX 10 8;CX 8 9;"
                     "CCX 6 7 8;CX 8 6;CX 6 7;CCX 4 5 6;CX 6 4;CX 4 5;CCX 2 3 4;CX 4 2;CX 2 3;"
                     "CCX 0 1 2;CX 2 0;CX 0 1",
"cuccaroAdder(8,0)": "CX 2 1;CX 2 0;CCX 0 1 2;CX 4 3;CX 4 2;CCX 2 3 4;CX 6 5;CX 6 4;CCX 4 5 6;"
                     "CX 8 7;CX 8 6;CCX 6 7 8;CX 10 9;CX 10 8;CCX 8 9 10;CX 12 11;CX 12 10;"
                     "CCX 10 11 12;CX 14 13;CX 14 12;CCX 12 13 14;CX 16 15;CX 16 14;CCX 14 15 16;"
                     "CCX 14 15 16;CX 16 14;CX 14 15;CCX 12 13 14;CX 14 12;CX 12 13;CCX 10 11 12;"
                     "CX 12 10;CX 10 11;CCX 8 9 10;CX 10 8;CX 8 9;CCX 6 7 8;CX 8 6;CX 6 7;"
                     "CCX 4 5 6;CX 6 4;CX 4 5;CCX 2 3 4;CX 4 2;CX 2 3;CCX 0 1 2;CX 2 0;CX 0 1",
"relocAdder(6,0,7)": "CX 7 0;CX 7 13;CCX 13 0 7;CX 8 1;CX 8 7;CCX 7 1 8;CX 9 2;CX 9 8;CCX 8 2 9;"
                     "CX 10 3;CX 10 9;CCX 9 3 10;CX 11 4;CX 11 10;CCX 10 4 11;CX 12 5;CX 12 11;"
                     "CCX 11 5 12;CCX 11 5 12;CX 12 11;CX 11 5;CCX 10 4 11;CX 11 10;CX 10 4;"
                     "CCX 9 3 10;CX 10 9;CX 9 3;CCX 8 2 9;CX 9 8;CX 8 2;CCX 7 1 8;CX 8 7;CX 7 1;"
                     "CCX 13 0 7;CX 7 13;CX 13 0",
"relocAdder(8,0,9)": "CX 9 0;CX 9 17;CCX 17 0 9;CX 10 1;CX 10 9;CCX 9 1 10;CX 11 2;CX 11 10;"
                     "CCX 10 2 11;CX 12 3;CX 12 11;CCX 11 3 12;CX 13 4;CX 13 12;CCX 12 4 13;"
                     "CX 14 5;CX 14 13;CCX 13 5 14;CX 15 6;CX 15 14;CCX 14 6 15;CX 16 7;"
                     "CX 16 15;CCX 15 7 16;CCX 15 7 16;CX 16 15;CX 15 7;CCX 14 6 15;CX 15 14;"
                     "CX 14 6;CCX 13 5 14;CX 14 13;CX 13 5;CCX 12 4 13;CX 13 12;CX 12 4;"
                     "CCX 11 3 12;CX 12 11;CX 11 3;CCX 10 2 11;CX 11 10;CX 10 2;CCX 9 1 10;"
                     "CX 10 9;CX 9 1;CCX 17 0 9;CX 9 17;CX 17 0",
# addBase BELOW accBase: `relocate`'s permutation precondition accBase+n <= addBase is FALSE,
# yet all wires stay pairwise distinct.
"relocAdder(3,5,0)": "CX 0 5;CX 0 3;CCX 3 5 0;CX 1 6;CX 1 0;CCX 0 6 1;CX 2 7;CX 2 1;CCX 1 7 2;"
                     "CCX 1 7 2;CX 2 1;CX 1 7;CCX 0 6 1;CX 1 0;CX 0 6;CCX 3 5 0;CX 0 3;CX 3 5",

"cxCascade(3,1,0,1,10)": "CX 0 10;CX 1 11;CX 2 12",
"cxCascade(3,0,0,1,10)": "CX 0 10;CX 0 11;CX 0 12",
"cxCascade(4,1,0,1,3)":  "CX 0 3;CX 1 4;CX 2 5;CX 3 6",
"cxCascade(4,2,0,1,20)": "CX 0 20;CX 2 21;CX 4 22;CX 6 23",
"cxCascade(0,1,0,1,10)": "",
"cxCascade(1,1,0,1,5)":  "CX 0 5",
"cxCascade(4,1,0,3,10)": "CX 0 10;CX 1 13;CX 2 16;CX 3 19",
# precondition violations (CxCascadeDisjoint FALSE)
"cxCascade(3,1,0,0,10)": "CX 0 10;CX 1 10;CX 2 10",
"cxCascade(3,1,0,1,1)":  "CX 0 1;CX 1 2;CX 2 3",

"cPrepConst(0,13,4)":  "X 0;X 2;X 3",
"cPrepConst(0,0,4)":   "",
"cPrepConst(3,5,3)":   "X 3;X 5",
"cPrepConst(0,13,0)":  "",
"cPrepConst(0,255,4)": "X 0;X 1;X 2;X 3",
"cPrepConst(0,8,4)":   "X 3",

"cPrepMasked(9,0,13,4)":  "CX 9 0;CX 9 2;CX 9 3",
"cPrepMasked(9,0,0,4)":   "",
"cPrepMasked(9,0,13,0)":  "",
"cPrepMasked(20,3,5,3)":  "CX 20 3;CX 20 5",
"cPrepMasked(9,0,255,4)": "CX 9 0;CX 9 1;CX 9 2;CX 9 3",
# precondition violation (PrepMaskedDisjoint FALSE): ctrlIdx = 2 lies INSIDE [addBase, addBase+n)
"cPrepMasked(2,0,13,4)":  "CX 2 0;CX 2 2;CX 2 3",
# PrepMaskedDisjoint FALSE (ctrl inside the block) but at a CLEAR bit of c: no gate targets it
"cPrepMasked(1,0,13,4)":  "CX 1 0;CX 1 2;CX 1 3",
# PrepMaskedDisjoint FALSE at a SET bit of c: aliases
"cPrepMasked(0,0,13,4)":  "CX 0 0;CX 0 2;CX 0 3",
# CuccaroDistinct FALSE
"cuccaroMAJ(0,1,1)": "CX 1 1;CX 1 0;CCX 0 1 1",
}

# `#eval emitG [] FUEL (Circ.call "cuccaroAdder" [3,0])`, FUEL = 0..5.
FUEL_SWEEP = {0: "", 1: "", 2: "", 3: "", 4: "",
              5: "CX 2 1;CX 2 0;CCX 0 1 2;CX 4 3;CX 4 2;CCX 2 3 4;CX 6 5;CX 6 4;CCX 4 5 6;"
                 "CCX 4 5 6;CX 6 4;CX 4 5;CCX 2 3 4;CX 4 2;CX 2 3;CCX 0 1 2;CX 2 0;CX 0 1"}


# ============================================================================================
# 1.  Parser + exact bit-vector simulator.
#     Semantics per GidneyWeld.lean:59-84.  These eleven gadgets are X/CX/CCX ONLY, which is
#     itself asserted below -- if any H/RZ/MEAS/MZ/CIF/CTRL ever appears the simulator refuses.
# ============================================================================================

def parse(s):
    if not s:
        return []
    out = []
    for tok in s.split(";"):
        p = tok.split()
        out.append((p[0], tuple(int(x) for x in p[1:])))
    return out


REVERSIBLE_OPS = {"X", "CX", "CCX"}


def alias_free(instr):
    op, a = instr
    if op == "CX":
        return a[0] != a[1]
    if op == "CCX":
        return a[0] != a[1] and a[0] != a[2] and a[1] != a[2]
    return True


def wires_of(prog):
    w = set()
    for _, a in prog:
        w |= set(a)
    return w


def run(prog, state):
    """state is an int bitmask; wire w is bit w."""
    for op, a in prog:
        if op == "X":
            state ^= 1 << a[0]
        elif op == "CX":
            if (state >> a[0]) & 1:
                state ^= 1 << a[1]
        elif op == "CCX":
            if ((state >> a[0]) & 1) and ((state >> a[1]) & 1):
                state ^= 1 << a[2]
        else:
            raise AssertionError("non-reversible instruction reached the bit simulator: " + op)
    return state


def bit(s, w):
    return (s >> w) & 1


def states_over(universe):
    """All 2^|universe| assignments, as int bitmasks."""
    u = sorted(universe)
    for combo in product((0, 1), repeat=len(u)):
        s = 0
        for w, b in zip(u, combo):
            if b:
                s |= 1 << w
        yield s


def P(key):
    prog = parse(EXPORT[key])
    for i in prog:
        assert i[0] in REVERSIBLE_OPS, key + " emitted a non-reversible instruction " + i[0]
    return prog


def universe_for(prog, sentinels):
    return wires_of(prog) | set(sentinels)


# ============================================================================================
# 2.  SANITY: the export is real (non-empty where the loop is non-empty), reversible-only,
#     and alias-free at every LEGAL parameter point.
# ============================================================================================

OUT_OF_SPEC = ("cxCascade(3,1,0,0,10)", "cxCascade(3,1,0,1,1)", "cxCascade(4,1,0,1,3)",
               "cPrepMasked(2,0,13,4)", "cPrepMasked(0,0,13,4)", "cPrepMasked(1,0,13,4)",
               "cuccaroMAJ(0,1,1)", "relocAdder(4,0,3)", "relocAdder(3,5,0)")
LEGAL_KEYS = [k for k in EXPORT if k not in OUT_OF_SPEC]

check("every LEGAL export parses to X/CX/CCX only (no H/RZ/MEAS/MZ/CIF/CTRL anywhere)",
      all(all(i[0] in REVERSIBLE_OPS for i in parse(EXPORT[k])) for k in LEGAL_KEYS))
check("every LEGAL export is alias-free (no gate names a wire twice)",
      all(all(alias_free(i) for i in parse(EXPORT[k])) for k in LEGAL_KEYS))

EMPTY_EXPECTED = {"cuccaroMajChain(0,0)", "cuccaroMajChain(0,3)", "cuccaroUmaChainRev(0,0)",
                  "cuccaroUmaChainRev(0,3)", "cuccaroAdder(0,0)", "cuccaroAdder(0,3)",
                  "relocMajChain(0,0,5)", "relocMajChain(0,2,9)", "relocUmaChainRev(0,0,5)",
                  "relocUmaChainRev(0,2,9)", "relocAdder(0,0,5)", "relocAdder(0,2,9)",
                  "cxCascade(0,1,0,1,10)", "cPrepConst(0,0,4)", "cPrepConst(0,13,0)",
                  "cPrepMasked(9,0,0,4)", "cPrepMasked(9,0,13,0)"}
check("no LEGAL export is unexpectedly empty (flatC did NOT drop an un-inlined .call)",
      all(len(parse(EXPORT[k])) > 0 for k in LEGAL_KEYS if k not in EMPTY_EXPECTED))

# ---- CONTROL: the under-fuelling trap.  `instantiate ... 0 ... c = c`, and the whole
#      cuccaroAdder -> chain -> MAJ call tree needs fuel >= 5.  At fuel 0..4 flatC sees only
#      un-inlined `.call`s and emits [], i.e. THE IDENTITY, silently.
control("CTRL-FUEL: an under-fuelled instantiate exports cuccaroAdder as the EMPTY circuit, so "
        "any property checked at fuel<=4 would have been checked on the IDENTITY",
        all(FUEL_SWEEP[f] == "" for f in range(0, 5)) and FUEL_SWEEP[5] != "")
note("cuccaroAdder(3,0) needs fuel >= 5 to inline (adder -> majChain/umaChainRev -> MAJ/UMA). "
     "fuel 0,1,2,3,4 all export the EMPTY list.")


# ============================================================================================
# 3.  LEAVES: cuccaroMAJ / cuccaroUMA against `MajRel` / `UmaRel` (GadgetSpecs.lean:148,155).
#     EXHAUSTIVE over all assignments of every mentioned wire plus two sentinels.
# ============================================================================================

def maj_rel(a, b, c, f, g, universe):
    fa, fb, fc = bit(f, a), bit(f, b), bit(f, c)
    if bit(g, b) != (fb ^ fc):
        return False
    if bit(g, a) != (fa ^ fc):
        return False
    if bit(g, c) != (fc ^ ((fa ^ fc) & (fb ^ fc))):
        return False
    return all(bit(g, q) == bit(f, q) for q in universe if q not in (a, b, c))


def uma_rel(a, b, c, f, g, universe):
    fa, fb, fc = bit(f, a), bit(f, b), bit(f, c)
    gc_ = fc ^ (fa & fb)
    ga_ = fa ^ gc_
    gb_ = fb ^ ga_
    if bit(g, c) != gc_ or bit(g, a) != ga_ or bit(g, b) != gb_:
        return False
    return all(bit(g, q) == bit(f, q) for q in universe if q not in (a, b, c))


MAJ_PTS = [(0, 1, 2), (5, 3, 9), (2, 0, 1)]
for (a, b, c) in MAJ_PTS:
    prog = P("cuccaroMAJ(%d,%d,%d)" % (a, b, c))
    U = universe_for(prog, [max(wires_of(prog)) + 1, max(wires_of(prog)) + 2])
    check("cuccaroMAJ(%d,%d,%d) satisfies MajRel on ALL %d states of its wire universe"
          % (a, b, c, 2 ** len(U)),
          all(maj_rel(a, b, c, s, run(prog, s), U) for s in states_over(U)))

for (a, b, c) in MAJ_PTS:
    prog = P("cuccaroUMA(%d,%d,%d)" % (a, b, c))
    U = universe_for(prog, [max(wires_of(prog)) + 1, max(wires_of(prog)) + 2])
    check("cuccaroUMA(%d,%d,%d) satisfies UmaRel on ALL %d states of its wire universe"
          % (a, b, c, 2 ** len(U)),
          all(uma_rel(a, b, c, s, run(prog, s), U) for s in states_over(U)))

# ---- CONTROL: MajRel's `c` clause is written on the ALREADY-UPDATED a,b (GadgetSpecs.lean:147).
#      The PRE-update variant `g c = f c XOR (f a AND f b)` must FAIL at the shipped gadget.
def maj_rel_preupdate(a, b, c, f, g):
    fa, fb, fc = bit(f, a), bit(f, b), bit(f, c)
    return bit(g, c) == (fc ^ (fa & fb))

prog = P("cuccaroMAJ(0,1,2)")
control("CTRL-MAJ-ORDER: the pre-update reading of MajRel's `c` clause is REFUTED by the shipped "
        "cuccaroMAJ, so GadgetSpecs.lean:147 'the CCX runs last' is load-bearing, not decoration",
        not all(maj_rel_preupdate(0, 1, 2, s, run(prog, s)) for s in states_over({0, 1, 2})))

# ---- CONTROL: MAJ and UMA are DIFFERENT circuits (a spec satisfied by both would be worthless).
control("CTRL-MAJ-NE-UMA: cuccaroUMA(0,1,2) does NOT satisfy MajRel, so MajRel separates the two "
        "Cuccaro leaves",
        not all(maj_rel(0, 1, 2, s, run(P("cuccaroUMA(0,1,2)"), s), {0, 1, 2})
                for s in states_over({0, 1, 2})))

# ---- CONTROL: `MajRulesOutIdentity` / `UmaRulesOutIdentity` (GadgetSpecs.lean:166,170) --
#      the identity FAILS both relations, so neither spec is met by `skip`.
control("CTRL-MAJ-NOT-ID: the identity circuit fails MajRel, so cuccaroMAJ's spec rules out skip",
        not all(maj_rel(0, 1, 2, s, s, {0, 1, 2}) for s in states_over({0, 1, 2})))
control("CTRL-UMA-NOT-ID: the identity circuit fails UmaRel, so cuccaroUMA's spec rules out skip",
        not all(uma_rel(0, 1, 2, s, s, {0, 1, 2}) for s in states_over({0, 1, 2})))

# ---- CONTROL: CuccaroDistinct (GadgetSpecs.lean:163) is a REAL side condition.  At b = c the
#      export contains `CX 1 1` and `CCX 0 1 1`, which are not gates at all.
control("CTRL-MAJ-DISTINCT: cuccaroMAJ(0,1,1) exports ALIASING instructions, so CuccaroDistinct "
        "is a genuine precondition and not implied by the body",
        not all(alias_free(i) for i in parse(EXPORT["cuccaroMAJ(0,1,1)"])))


# ============================================================================================
# 4.  THE INTERLEAVED CHAINS.
#     (a) STRUCTURE -- the emitted chain equals the FOLD of the leaf relation over the
#         triple schedule `cuccaroTriple q k = (q+2k, q+2k+1, q+2k+2)` (GadgetSpecs.lean:249),
#         ASCENDING for MAJ, DESCENDING for UMA.
#     (b) ARITHMETIC -- the MAJ chain's carry semantics, stated independently.
# ============================================================================================

def cuccaro_triple(q, k):
    return (q + 2 * k, q + 2 * k + 1, q + 2 * k + 2)


def apply_maj_rel(t, st):
    a, b, c = t
    fa, fb, fc = bit(st, a), bit(st, b), bit(st, c)
    ga, gb = fa ^ fc, fb ^ fc
    gc_ = fc ^ (ga & gb)
    for w, v in ((a, ga), (b, gb), (c, gc_)):
        st = (st & ~(1 << w)) | (v << w)
    return st


def apply_uma_rel(t, st):
    a, b, c = t
    fa, fb, fc = bit(st, a), bit(st, b), bit(st, c)
    gc_ = fc ^ (fa & fb)
    ga = fa ^ gc_
    gb = fb ^ ga
    for w, v in ((a, ga), (b, gb), (c, gc_)):
        st = (st & ~(1 << w)) | (v << w)
    return st


def maj_chain_spec(n, q, st):
    for k in range(n):
        st = apply_maj_rel(cuccaro_triple(q, k), st)
    return st


def uma_chain_rev_spec(n, q, st):
    for k in range(n - 1, -1, -1):
        st = apply_uma_rel(cuccaro_triple(q, k), st)
    return st


def maj_chain_carry_spec(n, q, f):
    """INDEPENDENT arithmetic reading of the MAJ chain (CuccaroAdderDef.lean:9-13).
    After the chain:  wire q     = c_in XOR a_0
                      wire q+2k  = carry_k XOR a_k   (1 <= k <= n-1)
                      wire q+2n  = carry_n
                      wire q+2k+1= b_k XOR a_k
    with carry_0 = c_in and carry_{k+1} = maj(a_k, b_k, carry_k)."""
    g = f
    carry = bit(f, q)
    for k in range(n):
        x, y, z = cuccaro_triple(q, k)
        a, b = bit(f, z), bit(f, y)
        for w, v in ((y, b ^ a), (x, carry ^ a)):
            g = (g & ~(1 << w)) | (v << w)
        carry = (a & b) | (a & carry) | (b & carry)
        g = (g & ~(1 << z)) | (carry << z)
    return g


CHAIN_PTS = [(n, q) for n in (1, 2, 3, 4) for q in (0, 3)]

for (n, q) in CHAIN_PTS:
    prog = P("cuccaroMajChain(%d,%d)" % (n, q))
    U = universe_for(prog, [max(wires_of(prog)) + 1, max(wires_of(prog)) + 2])
    check("cuccaroMajChain(n=%d,q=%d) = fold of MajRel over cuccaroTriple k=0..n-1 ASCENDING, "
          "on ALL %d states" % (n, q, 2 ** len(U)),
          all(run(prog, s) == maj_chain_spec(n, q, s) for s in states_over(U)))
    check("cuccaroMajChain(n=%d,q=%d) matches the INDEPENDENT ripple-carry reading "
          "(wire q+2n = carry_n), on ALL %d states" % (n, q, 2 ** len(U)),
          all(run(prog, s) == maj_chain_carry_spec(n, q, s) for s in states_over(U)))

for (n, q) in CHAIN_PTS:
    prog = P("cuccaroUmaChainRev(%d,%d)" % (n, q))
    U = universe_for(prog, [max(wires_of(prog)) + 1, max(wires_of(prog)) + 2])
    check("cuccaroUmaChainRev(n=%d,q=%d) = fold of UmaRel over cuccaroTriple k=n-1..0 DESCENDING, "
          "on ALL %d states" % (n, q, 2 ** len(U)),
          all(run(prog, s) == uma_chain_rev_spec(n, q, s) for s in states_over(U)))

# CuccaroTriplesOverlap (GadgetSpecs.lean:257) -- the ripple is real, checked ON THE EXPORT:
# the CCX target of MAJ step k is the CX control of MAJ step k+1.
for (n, q) in [(4, 0), (4, 3)]:
    prog = P("cuccaroMajChain(%d,%d)" % (n, q))
    ccx_targets = [i[1][2] for i in prog if i[0] == "CCX"]
    firsts = [i[1][0] for i in prog if i[0] == "CCX"]
    check("cuccaroMajChain(n=%d,q=%d): triple k's carry wire IS triple k+1's carry-in "
          "(CuccaroTriplesOverlap, read off the EXPORT)" % (n, q),
          all(ccx_targets[k] == firsts[k + 1] for k in range(n - 1))
          and all(cuccaro_triple(q, k)[2] == cuccaro_triple(q, k + 1)[0] for k in range(n)))

# ---- CONTROL: the descending order of the UMA chain is load-bearing.
def uma_chain_ASCENDING(n, q, st):
    for k in range(n):
        st = apply_uma_rel(cuccaro_triple(q, k), st)
    return st

control("CTRL-UMA-ORDER: replacing the DESCENDING UMA schedule with the ASCENDING one gives a "
        "DIFFERENT map, so cuccaroUmaChainRev's `forRangeDown` is not interchangeable with "
        "`forRange` -- the schedule direction is under test, not assumed",
        any(run(P("cuccaroUmaChainRev(4,0)"), s) != uma_chain_ASCENDING(4, 0, s)
            for s in states_over(set(range(9)))))

# ---- CONTROL: the MAJ chain's ascending order is likewise load-bearing.
def maj_chain_DESCENDING(n, q, st):
    for k in range(n - 1, -1, -1):
        st = apply_maj_rel(cuccaro_triple(q, k), st)
    return st

control("CTRL-MAJ-ORDER-DIR: reversing the MAJ chain to DESCENDING gives a different map, so "
        "cuccaroMajChain's ascending `forRangeH` order is pinned by the numerics",
        any(run(P("cuccaroMajChain(4,0)"), s) != maj_chain_DESCENDING(4, 0, s)
            for s in states_over(set(range(9)))))


# ============================================================================================
# 5.  THE ADDER -- the real correctness test.  EXHAUSTIVE over ALL inputs at n <= 5.
#     Roles (CuccaroAdderDef.lean:9-13):  cin = q, b_i (TARGET) = q+2i+1, a_i (READ) = q+2i+2.
#     Property:  b <- (a + b + cin) mod 2^n ; a preserved ; cin preserved ; nothing else moves.
# ============================================================================================

def rd(st, wires):
    return sum(bit(st, w) << i for i, w in enumerate(wires))


def cuccaro_roles(n, q):
    cin = q
    bw = [q + 2 * i + 1 for i in range(n)]
    aw = [q + 2 * i + 2 for i in range(n)]
    return cin, bw, aw


def adder_ok(prog, n, cin, bw, aw, U, report=False):
    bad = []
    for s in states_over(U):
        g = run(prog, s)
        a, b, c = rd(s, aw), rd(s, bw), bit(s, cin)
        if rd(g, bw) != (a + b + c) % (2 ** n):
            bad.append((s, "sum"))
        elif rd(g, aw) != a:
            bad.append((s, "read register not preserved"))
        elif bit(g, cin) != c:
            bad.append((s, "carry-in wire not restored"))
        elif any(bit(g, w) != bit(s, w) for w in U if w not in set(bw) | set(aw) | {cin}):
            bad.append((s, "wire outside the band moved"))
        if bad and not report:
            return False, bad
    return (len(bad) == 0), bad


for (n, q) in [(1, 0), (1, 3), (2, 0), (2, 3), (2, 2), (3, 0), (3, 3),
               (4, 0), (4, 3), (4, 2), (5, 0)]:
    prog = P("cuccaroAdder(%d,%d)" % (n, q))
    cin, bw, aw = cuccaro_roles(n, q)
    U = universe_for(prog, [max(wires_of(prog)) + 1, max(wires_of(prog)) + 2])
    ok, bad = adder_ok(prog, n, cin, bw, aw, U)
    check("cuccaroAdder(n=%d,q=%d): b <- (a+b+cin) mod 2^%d, a preserved, cin restored -- "
          "EXHAUSTIVE over all %d states%s" % (n, q, n, 2 ** len(U),
                                               "" if ok else (" FAILS at " + repr(bad[:3]))),
          ok)

# WIDE widths -- the loop body is exercised well past the small cases.  Exhaustive over the
# full 2n+1-wire band (2^17 = 131072 inputs at n = 8).
for (n, q) in [(6, 0), (8, 0)]:
    prog = P("cuccaroAdder(%d,%d)" % (n, q))
    cin, bw, aw = cuccaro_roles(n, q)
    U = set(range(q, q + 2 * n + 1))
    ok, bad = adder_ok(prog, n, cin, bw, aw, U)
    check("cuccaroAdder(n=%d,q=%d): b <- (a+b+cin) mod 2^%d, EXHAUSTIVE over all %d band states%s"
          % (n, q, n, 2 ** len(U), "" if ok else (" FAILS at " + repr(bad[:3]))), ok)

# The composite IS the concatenation of its two chains, at the EXPORT level.
for (n, q) in [(1, 0), (2, 0), (3, 3), (4, 0), (4, 3)]:
    check("cuccaroAdder(n=%d,q=%d) export == cuccaroMajChain ++ cuccaroUmaChainRev export"
          % (n, q),
          P("cuccaroAdder(%d,%d)" % (n, q))
          == P("cuccaroMajChain(%d,%d)" % (n, q)) + P("cuccaroUmaChainRev(%d,%d)" % (n, q)))
for (n, ab, db) in [(1, 0, 5), (2, 0, 5), (3, 0, 5), (4, 0, 5), (4, 2, 9)]:
    check("relocAdder(n=%d,acc=%d,add=%d) export == relocMajChain ++ relocUmaChainRev export"
          % (n, ab, db),
          P("relocAdder(%d,%d,%d)" % (n, ab, db))
          == P("relocMajChain(%d,%d,%d)" % (n, ab, db))
          + P("relocUmaChainRev(%d,%d,%d)" % (n, ab, db)))

# The full-adder identity: the chain is genuinely rippling, i.e. cin=1 is READ.
prog = P("cuccaroAdder(4,0)")
cin, bw, aw = cuccaro_roles(4, 0)
control("CTRL-CIN-READ: flipping the carry-in wire changes the sum for at least one input, so the "
        "carry-in at wire q is genuinely read (the gadget is a FULL adder, not a half adder)",
        any(run(prog, s) != run(prog, s ^ (1 << cin)) ^ 0 and
            rd(run(prog, s | (1 << cin)), bw) != rd(run(prog, s & ~(1 << cin)), bw)
            for s in states_over(set(range(9)))))

# ---- CONTROL: SINGLE-GATE PERTURBATION.  Bump the last operand of gate #j by 1 (mod band) and
#      require the adder property to break.  Report the position of any perturbation NOT caught.
def perturb(prog, j, band_hi):
    op, a = prog[j]
    a = list(a)
    a[-1] = (a[-1] + 1) % band_hi
    if not alias_free((op, tuple(a))):
        return None
    return prog[:j] + [(op, tuple(a))] + prog[j + 1:]


prog = P("cuccaroAdder(3,0)")
cin, bw, aw = cuccaro_roles(3, 0)
U = set(range(7))
undetected, tried = [], 0
for j in range(len(prog)):
    q2 = perturb(prog, j, 7)
    if q2 is None:
        continue
    tried += 1
    ok, _ = adder_ok(q2, 3, cin, bw, aw, U)
    if ok:
        undetected.append(j)
control("CTRL-GATE-PERTURB: perturbing the target index of ANY single gate of cuccaroAdder(3,0) "
        "breaks the addition -- the adder test is sensitive to every one of its %d gates" % tried,
        tried >= 15 and len(undetected) == 0)
note("cuccaroAdder(3,0): %d/%d single-gate index perturbations tried (the rest would alias); "
     "%d went undetected." % (tried, len(prog), len(undetected)))

# ---- CONTROL: DROP THE UMA CHAIN.  majChain alone must FAIL, and specifically must leave the
#      READ register / carry-in DIRTY -- the ancilla-restoration clause has teeth.
prog_maj = P("cuccaroMajChain(3,0)")
ok_maj, bad_maj = adder_ok(prog_maj, 3, cin, bw, aw, U)
dirty = any(rd(run(prog_maj, s), aw) != rd(s, aw) or bit(run(prog_maj, s), cin) != bit(s, cin)
            for s in states_over(U))
control("CTRL-UMA-DROPPED: with the UMA chain removed the READ register / carry-in are NOT "
        "restored, so the ancilla-clean clause of the adder test is not free",
        (not ok_maj) and dirty)

# ---- CONTROL: the adder is NOT symmetric in its two registers.  Reading `a` as the target and
#      `b` as the read register must FAIL, so the test pins WHICH register is overwritten.
prog = P("cuccaroAdder(3,0)")
ok_swapped, _ = adder_ok(prog, 3, cin, aw, bw, U)   # roles of bw/aw swapped
control("CTRL-ROLE-SWAP: swapping the TARGET and READ registers refutes the adder property, so "
        "the check pins q+2i+1 as the target and q+2i+2 as the preserved read register",
        not ok_swapped)

# ---- CONTROL: n = 0 is the V2 DEGENERACY.  Every looped gadget exports the EMPTY list, so any
#      "acts correctly on its band" claim holds VACUOUSLY there.
zero_keys = ["cuccaroMajChain(0,0)", "cuccaroUmaChainRev(0,0)", "cuccaroAdder(0,0)",
             "relocMajChain(0,0,5)", "relocUmaChainRev(0,0,5)", "relocAdder(0,0,5)",
             "cxCascade(0,1,0,1,10)", "cPrepConst(0,13,0)", "cPrepMasked(9,0,13,0)"]
control("CTRL-EMPTY-LOOP: at n = 0 all nine looped gadgets export the EMPTY circuit and act as the "
        "IDENTITY, so every anti-vacuity obligation must exclude n = 0 explicitly",
        all(EXPORT[k] == "" for k in zero_keys)
        and all(run(P(k), s) == s for k in zero_keys for s in states_over({0, 1, 2})))


# ============================================================================================
# 6.  THE RELOCATED CHAINS + relocAdder.
#     Roles via the repo's own permutation `relocate` (RelocatedTransport.lean:38-45):
#        acc (TARGET) at accBase+i, addend (READ) at addBase+i, carry-in at addBase+n.
# ============================================================================================

def relocate(accBase, addBase, n, p):
    if p < accBase:
        return p
    if p == accBase:
        return addBase + n
    if p < accBase + 2 * n + 1:
        d = p - accBase
        return accBase + d // 2 if d % 2 == 1 else addBase + (d // 2 - 1)
    if p <= addBase + n:
        return p - n - 1
    return p


def reloc_maj_triples(n, accBase, addBase):
    return [((addBase + k - 1, accBase + k, addBase + k) if k != 0
             else (addBase + n, accBase, addBase)) for k in range(n)]


RELOC_PTS = [(n, ab, db) for n in (1, 2, 3, 4) for (ab, db) in ((0, 5), (2, 9))]

# (a) the relocated MAJ chain IS the interleaved MAJ chain RELABELLED by `relocate`.
for (n, ab, db) in RELOC_PTS:
    rel = P("relocMajChain(%d,%d,%d)" % (n, ab, db))
    inter = P("cuccaroMajChain(%d,%d)" % (n, ab)) if ("cuccaroMajChain(%d,%d)" % (n, ab)) in EXPORT \
        else None
    triples = reloc_maj_triples(n, ab, db)
    expect = []
    for (a, b, c) in triples:
        expect += [("CX", (c, b)), ("CX", (c, a)), ("CCX", (a, b, c))]
    check("relocMajChain(n=%d,acc=%d,add=%d) emits exactly MAJ over the RELOCATED schedule "
          "(k=0 wraps to the high scratch addBase+n = %d)" % (n, ab, db, db + n),
          rel == expect)
    check("relocMajChain(n=%d,acc=%d,add=%d) schedule = `relocate` applied to cuccaroTriple"
          % (n, ab, db),
          all(tuple(relocate(ab, db, n, w) for w in cuccaro_triple(ab, k)) == triples[k]
              for k in range(n)))

for (n, ab, db) in RELOC_PTS:
    rel = P("relocUmaChainRev(%d,%d,%d)" % (n, ab, db))
    triples = reloc_maj_triples(n, ab, db)
    expect = []
    for (a, b, c) in reversed(triples):
        expect += [("CCX", (a, b, c)), ("CX", (c, a)), ("CX", (a, b))]
    check("relocUmaChainRev(n=%d,acc=%d,add=%d) emits exactly UMA over the relocated schedule, "
          "DESCENDING" % (n, ab, db),
          rel == expect)

# (b) the relocated chains satisfy the folded leaf relations.
for (n, ab, db) in RELOC_PTS:
    triples = reloc_maj_triples(n, ab, db)
    prog = P("relocMajChain(%d,%d,%d)" % (n, ab, db))
    U = universe_for(prog, [max(wires_of(prog)) + 1])
    def spec_m(s, triples=triples):
        for t in triples:
            s = apply_maj_rel(t, s)
        return s
    check("relocMajChain(n=%d,acc=%d,add=%d) = fold of MajRel over its schedule, ALL %d states"
          % (n, ab, db, 2 ** len(U)),
          all(run(prog, s) == spec_m(s) for s in states_over(U)))

    prog = P("relocUmaChainRev(%d,%d,%d)" % (n, ab, db))
    U = universe_for(prog, [max(wires_of(prog)) + 1])
    def spec_u(s, triples=triples):
        for t in reversed(triples):
            s = apply_uma_rel(t, s)
        return s
    check("relocUmaChainRev(n=%d,acc=%d,add=%d) = fold of UmaRel over its schedule, ALL %d states"
          % (n, ab, db, 2 ** len(U)),
          all(run(prog, s) == spec_u(s) for s in states_over(U)))

# (c) relocAdder ARITHMETIC -- exhaustive.
def reloc_roles(n, accBase, addBase):
    return addBase + n, [accBase + i for i in range(n)], [addBase + i for i in range(n)]


RELOC_ADD_PTS = RELOC_PTS + [(3, 0, 3), (2, 0, 2), (5, 0, 6)]
for (n, ab, db) in RELOC_ADD_PTS:
    prog = P("relocAdder(%d,%d,%d)" % (n, ab, db))
    cin, bw, aw = reloc_roles(n, ab, db)
    U = universe_for(prog, [max(wires_of(prog)) + 1])
    ok, bad = adder_ok(prog, n, cin, bw, aw, U)
    check("relocAdder(n=%d,acc=%d,add=%d): acc <- (acc+add+cin) mod 2^%d, addend preserved, "
          "carry-in at %d restored -- EXHAUSTIVE over all %d states%s"
          % (n, ab, db, n, cin, 2 ** len(U), "" if ok else (" FAILS at " + repr(bad[:3]))),
          ok)

# WIDE widths, exhaustive over the full 2n+1-wire band.
for (n, ab, db) in [(6, 0, 7), (8, 0, 9)]:
    prog = P("relocAdder(%d,%d,%d)" % (n, ab, db))
    cin, bw, aw = reloc_roles(n, ab, db)
    U = set(bw) | set(aw) | {cin}
    ok, bad = adder_ok(prog, n, cin, bw, aw, U)
    check("relocAdder(n=%d,acc=%d,add=%d): acc <- (acc+add+cin) mod 2^%d, EXHAUSTIVE over all %d "
          "band states%s" % (n, ab, db, n, 2 ** len(U), "" if ok else (" FAILS " + repr(bad[:3]))),
          ok)

# relocAdder and cuccaroAdder are the SAME map, transported by `relocate`.
for (n, ab, db) in [(3, 0, 5), (4, 0, 5), (2, 2, 9)]:
    pr = P("relocAdder(%d,%d,%d)" % (n, ab, db))
    pi = P("cuccaroAdder(%d,%d)" % (n, ab))
    hi = max(max(wires_of(pr)), max(wires_of(pi))) + 1
    def push(s, ab=ab, db=db, n=n, hi=hi):
        t = 0
        for w in range(hi):
            if bit(s, w):
                t |= 1 << relocate(ab, db, n, w)
        return t
    Ui = set(range(2 * n + 1 + ab))
    check("relocAdder(n=%d,acc=%d,add=%d) = cuccaroAdder(n=%d,q=%d) conjugated by `relocate` "
          "(RelocatedTransport.lean:38), on all %d interleaved states"
          % (n, ab, db, n, ab, 2 ** len(Ui)),
          all(push(run(pi, s)) == run(pr, push(s)) for s in states_over(Ui)))

# ---- CONTROL: RelocUsesHighScratch (GadgetSpecs.lean:280) -- the carry-in really is at
#      addBase+n and NOT inside the accumulator block.
prog = P("relocAdder(4,0,5)")
cin, bw, aw = reloc_roles(4, 0, 5)
ok_wrongcin, _ = adder_ok(prog, 4, 4, bw, aw, universe_for(prog, []))   # pretend cin is wire 4
control("CTRL-RELOC-CARRY: reading the carry-in at accBase+n instead of addBase+n refutes the "
        "relocAdder property, so the wrap-around to the HIGH scratch wire addBase+n is real",
        not ok_wrongcin)

# ---- CONTROL: the layout side condition accBase + n <= addBase is load-bearing.
prog = P("relocAdder(4,0,3)")           # acc 0..3, addend 3..6  -> wire 3 shared
cin, bw, aw = reloc_roles(4, 0, 3)
ok_overlap, bad_overlap = adder_ok(prog, 4, cin, bw, aw, universe_for(prog, []))
control("CTRL-RELOC-OVERLAP: at accBase+n > addBase (acc [0..3] and addend [3..6] share wire 3) "
        "relocAdder is NOT an adder, so `accBase + n <= addBase` is a genuine precondition",
        not ok_overlap)
note("relocAdder(4,0,3) first failing input: %r (this parameter point is OUT OF SPEC, not a defect)"
     % (bad_overlap[0],))

# ---- ⚠ SPEC PRECISION, NOT A DEFECT: `accBase + n <= addBase` is `relocate`'s PERMUTATION
#      precondition (RelocatedTransport.lean:38).  The GADGET needs strictly less: only that the
#      2n+1 named wires are pairwise distinct.  At addBase BELOW accBase the permutation
#      precondition is FALSE and relocAdder still adds exactly.
prog = P("relocAdder(3,5,0)")
cin, bw, aw = reloc_roles(3, 5, 0)          # acc 5..7, addend 0..2, carry-in 3
U = universe_for(prog, [])
ok_below, _ = adder_ok(prog, 3, cin, bw, aw, U)
check("relocAdder(3,accBase=5,addBase=0) STILL adds exactly (acc 5..7 <- acc+add+cin mod 8) even "
      "though `relocate`'s accBase+n <= addBase is FALSE -- the gadget's real side condition is "
      "pairwise wire distinctness, which is WEAKER than the transport lemma's",
      ok_below)
note("SPEC PRECISION: `accBase + n <= addBase` is required for `relocate` to be a permutation, "
     "NOT for relocAdder to add.  relocAdder(3,5,0) adds correctly on all 256 band states.  The "
     "real precondition is: {accBase+i}, {addBase+i}, {addBase+n} pairwise distinct.")

# ---- CONTROL: the tight packing accBase + n == addBase is still LEGAL and still adds.
prog = P("relocAdder(3,0,3)")
cin, bw, aw = reloc_roles(3, 0, 3)
ok_tight, _ = adder_ok(prog, 3, cin, bw, aw, universe_for(prog, []))
check("relocAdder(3,0,3): the TIGHT legal packing accBase+n == addBase still adds exactly",
      ok_tight)


# ============================================================================================
# 7.  cxCascade against `CxCascadeRel` (GadgetSpecs.lean:117) + `CxCascadeDisjoint` (:127).
#     Parameter ORDER is (n, cStride, cBase, tStride, tBase) -- the def's own `params` list.
# ============================================================================================

def cx_src(cBase, cStride, i):
    return cBase + cStride * i


def cx_tgt(tBase, tStride, i):
    return tBase + tStride * i


def cx_cascade_rel(n, cBase, cStride, tBase, tStride, f, g, U):
    for i in range(n):
        t = cx_tgt(tBase, tStride, i)
        if bit(g, t) != (bit(f, t) ^ bit(f, cx_src(cBase, cStride, i))):
            return False
    tg = {cx_tgt(tBase, tStride, i) for i in range(n)}
    return all(bit(g, q) == bit(f, q) for q in U if q not in tg)


def cx_disjoint(n, cBase, cStride, tBase, tStride):
    tg = [cx_tgt(tBase, tStride, i) for i in range(n)]
    if len(set(tg)) != len(tg):
        return False
    src = [cx_src(cBase, cStride, i) for i in range(n)]
    return all(s not in tg for s in src)


CX_PTS = [(3, 1, 0, 1, 10), (4, 2, 0, 1, 20), (0, 1, 0, 1, 10), (1, 1, 0, 1, 5), (4, 1, 0, 3, 10),
          (3, 0, 0, 1, 10)]   # cStride = 0: ONE source fanned out to three targets -- LEGAL
for (n, cS, cB, tS, tB) in CX_PTS:
    key = "cxCascade(%d,%d,%d,%d,%d)" % (n, cS, cB, tS, tB)
    prog = P(key)
    U = universe_for(prog, [(max(wires_of(prog)) + 1) if prog else 0,
                            (max(wires_of(prog)) + 2) if prog else 1])
    check("%s satisfies CxCascadeRel (and CxCascadeDisjoint holds) on ALL %d states"
          % (key, 2 ** len(U)),
          cx_disjoint(n, cB, cS, tB, tS)
          and all(cx_cascade_rel(n, cB, cS, tB, tS, s, run(prog, s), U) for s in states_over(U)))

# ---- CONTROL: tStride = 0 collapses every target -- CxCascadeDisjoint's first clause has teeth.
prog = P("cxCascade(3,1,0,0,10)")
U = universe_for(prog, [])
control("CTRL-CX-TSTRIDE0: at tStride = 0 the three CNOTs share one target, CxCascadeDisjoint is "
        "FALSE, and CxCascadeRel is refuted -- the side condition is not decoration",
        (not cx_disjoint(3, 0, 1, 10, 0))
        and not all(cx_cascade_rel(3, 0, 1, 10, 0, s, run(prog, s), U) for s in states_over(U)))

# ---- CONTROL: a source inside the target block -- second clause of CxCascadeDisjoint.
prog = P("cxCascade(3,1,0,1,1)")
U = universe_for(prog, [])
control("CTRL-CX-SRC-IS-TGT: with cBase=0,tBase=1 wire 1 is both a source and a target, "
        "CxCascadeDisjoint is FALSE, and the cascade no longer computes the parallel XOR",
        (not cx_disjoint(3, 0, 1, 1, 1))
        and not all(cx_cascade_rel(3, 0, 1, 1, 1, s, run(prog, s), U) for s in states_over(U)))

# ---- CONTROL: a source that is a LATER target -- the alias is invisible to `aliasFree` because
#      no single gate repeats a wire; only the RELATIONAL spec catches it.
prog = P("cxCascade(4,1,0,1,3)")             # sources 0..3, targets 3..6 : wire 3 is both
U = universe_for(prog, [])
control("CTRL-CX-CROSS-STEP-ALIAS: with sources 0..3 and targets 3..6, wire 3 is flipped by step 0 "
        "and READ by step 3, so CxCascadeRel is refuted -- and every gate is individually "
        "alias-free, so only the relational spec (not a per-gate guard) can see this",
        all(alias_free(i) for i in prog)
        and not all(cx_cascade_rel(4, 0, 1, 3, 1, s, run(prog, s), U) for s in states_over(U)))

# ---- CONTROL: the argument ORDER (n, cStride, cBase, tStride, tBase) is load-bearing.
prog = P("cxCascade(4,2,0,1,20)")
U = universe_for(prog, [])
control("CTRL-CX-ARGORDER: reading the export with cStride and tStride SWAPPED refutes "
        "CxCascadeRel, so the (n,cStride,cBase,tStride,tBase) order is pinned by the numerics",
        not all(cx_cascade_rel(4, 0, 1, 20, 2, s, run(prog, s), U) for s in states_over(U)))

# ---- CONTROL: `CxCascadeRulesOutIdentity` (GadgetSpecs.lean:132) -- skip fails the spec whenever
#      a source bit is set.
control("CTRL-CX-NOT-ID: the identity fails CxCascadeRel on any state with a source bit set, so "
        "cxCascade's spec rules out skip at n >= 1",
        not all(cx_cascade_rel(3, 0, 1, 10, 1, s, s, set(range(13)))
                for s in states_over({0, 1, 2, 10, 11, 12})))


# ============================================================================================
# 8.  cPrepConst / cPrepMasked -- `PrepConstRel` (:181), `PrepMaskedRel` (:220),
#     `PrepMaskedDisjoint` (:227), `PrepMaskedRulesOutUncontrolled` (:234).
# ============================================================================================

def prep_const_rel(addBase, c, n, f, g, U):
    for i in range(n):
        w = addBase + i
        if bit(g, w) != (bit(f, w) ^ ((c >> i) & 1)):
            return False
    blk = {addBase + i for i in range(n)}
    return all(bit(g, q) == bit(f, q) for q in U if q not in blk)


def prep_masked_rel(ctrlIdx, addBase, c, n, f, g, U):
    ctl = bit(f, ctrlIdx)
    for i in range(n):
        w = addBase + i
        if bit(g, w) != (bit(f, w) ^ (((c >> i) & 1) & ctl)):
            return False
    if bit(g, ctrlIdx) != ctl:
        return False
    blk = {addBase + i for i in range(n)} | {ctrlIdx}
    return all(bit(g, q) == bit(f, q) for q in U if q not in blk)


PC_PTS = [(0, 13, 4), (0, 0, 4), (3, 5, 3), (0, 13, 0), (0, 255, 4), (0, 8, 4)]
for (ab, c, n) in PC_PTS:
    key = "cPrepConst(%d,%d,%d)" % (ab, c, n)
    prog = P(key)
    U = {ab + i for i in range(n)} | {ab + n, ab + n + 1} | wires_of(prog)
    check("%s satisfies PrepConstRel on ALL %d states (constant load, no control)"
          % (key, 2 ** len(U)),
          all(prep_const_rel(ab, c, n, s, run(prog, s), U) for s in states_over(U)))

PM_PTS = [(9, 0, 13, 4), (9, 0, 0, 4), (9, 0, 13, 0), (20, 3, 5, 3), (9, 0, 255, 4)]
for (ci, ab, c, n) in PM_PTS:
    key = "cPrepMasked(%d,%d,%d,%d)" % (ci, ab, c, n)
    prog = P(key)
    U = {ab + i for i in range(n)} | {ci, ab + n} | wires_of(prog)
    check("%s satisfies PrepMaskedRel on ALL %d states (and PrepMaskedDisjoint holds)"
          % (key, 2 ** len(U)),
          all(ci != ab + i for i in range(n))
          and all(prep_masked_rel(ci, ab, c, n, s, run(prog, s), U) for s in states_over(U)))

# ---- CONTROL: control = 0 loads NOTHING while cPrepConst does load  (this IS
#      `PrepMaskedRulesOutUncontrolled`, GadgetSpecs.lean:234).
pm = P("cPrepMasked(9,0,13,4)")
pc = P("cPrepConst(0,13,4)")
U = {0, 1, 2, 3, 9}
ctrl0 = [s for s in states_over(U) if not bit(s, 9)]
control("CTRL-MASK-CTRL0: with the control CLEAR cPrepMasked is the IDENTITY while cPrepConst is "
        "NOT, so the control is load-bearing and the masked loader is not the uncontrolled one",
        all(run(pm, s) == s for s in ctrl0)
        and any(run(pc, s) != s for s in ctrl0))
check("cPrepMasked(9,0,13,4) with the control SET equals cPrepConst(0,13,4) exactly",
      all(run(pm, s) == run(pc, s) for s in states_over(U) if bit(s, 9)))

# ---- CONTROL: PrepMaskedDisjoint is a real side condition -- ctrlIdx inside the block aliases.
control("CTRL-MASK-CTRL-IN-BLOCK: cPrepMasked(2,0,13,4) exports the ALIASING gate `CX 2 2`, so "
        "PrepMaskedDisjoint (ctrl outside [addBase,addBase+n)) is a genuine precondition",
        not all(alias_free(i) for i in parse(EXPORT["cPrepMasked(2,0,13,4)"])))

# ---- ⚠ SPEC PRECISION, NOT A DEFECT: `PrepMaskedDisjoint` (:227) is SUFFICIENT but NOT
#      NECESSARY.  It forbids ctrlIdx anywhere in [addBase, addBase+n).  The gadget only emits a
#      gate at addBase+i when `testBit c i`, so the real condition is
#          forall i < n, testBit c i -> ctrlIdx != addBase + i.
prog = P("cPrepMasked(1,0,13,4)")            # ctrl = 1 is INSIDE the block; bit 1 of 13 is CLEAR
U = {0, 1, 2, 3}
check("cPrepMasked(1,0,13,4) STILL satisfies PrepMaskedRel although PrepMaskedDisjoint is FALSE "
      "(ctrl=1 is inside [0,4) but bit 1 of 13 is clear, so nothing targets wire 1)",
      (not all(1 != 0 + i for i in range(4)))
      and all(prep_masked_rel(1, 0, 13, 4, s, run(prog, s), U) for s in states_over(U)))
note("SPEC PRECISION: PrepMaskedDisjoint (:227) is SUFFICIENT, not necessary.  The tight condition "
     "is `forall i<n, testBit c i -> ctrlIdx != addBase+i`; cPrepMasked(1,0,13,4) violates the "
     "shipped one and still meets PrepMaskedRel on all 16 states.  cPrepMasked(0,0,13,4) -- ctrl "
     "at a SET bit -- does alias (`CX 0 0`), which is where the real boundary lies.")
control("CTRL-MASK-CTRL-AT-SET-BIT: ctrlIdx at a SET bit of c (cPrepMasked(0,0,13,4)) emits the "
        "aliasing gate `CX 0 0`, while ctrlIdx at a CLEAR bit (cPrepMasked(1,0,13,4)) does not -- "
        "the boundary is the SET bits of c, not the whole block",
        (not all(alias_free(i) for i in parse(EXPORT["cPrepMasked(0,0,13,4)"])))
        and all(alias_free(i) for i in parse(EXPORT["cPrepMasked(1,0,13,4)"])))

# ---- CONTROL: bits of `c` at or above n are IGNORED (the loop bound, not the constant, decides).
control("CTRL-PREP-BITBOUND: cPrepConst(0,255,4) and cPrepConst(0,15,4) emit the SAME circuit, so "
        "constant bits >= n are dropped by the loop bound -- a spec quantifying over all bits of c "
        "would be FALSE",
        EXPORT["cPrepConst(0,255,4)"] == "X 0;X 1;X 2;X 3"
        and all(prep_const_rel(0, 15, 4, s, run(P("cPrepConst(0,255,4)"), s), {0, 1, 2, 3})
                for s in states_over({0, 1, 2, 3}))
        and not all(prep_const_rel(0, 255, 8, s, run(P("cPrepConst(0,255,4)"), s),
                                   set(range(8))) for s in states_over(set(range(8)))))

# ---- CONTROL: cPrepConst is an INVOLUTION (why the §10 conjugation restores the scratch).
control("CTRL-PREP-INVOLUTION: cPrepConst is its own inverse yet is NOT the identity, which is "
        "exactly what makes addConstInto's load/unload conjugation ancilla-clean",
        all(run(pc, run(pc, s)) == s for s in states_over({0, 1, 2, 3}))
        and any(run(pc, s) != s for s in states_over({0, 1, 2, 3})))


# ============================================================================================
# 9.  THE SPEC SIDE.  Which TIER-0 obligations does the shipped object actually meet, and
#     which of them have TEETH?  (`If a gadget disagrees with its spec, check the SPEC.`)
#       §7  CuccaroChainConfined :252   CuccaroTriplesOverlap :257  CuccaroChainRulesOutIdentity :261
#       §8  RelocChainConfined   :275   RelocUsesHighScratch  :280  RelocChainRulesOutIdentity  :283
#       §13 AdderAddendRestored  :413   AdderAncillaClean     :420  AdderFramesOutside          :424
#       §15 RelocHighScratchIsOutsideTheAddend :476
# ============================================================================================

def touched(prog):
    """Wires whose value the circuit can CHANGE (targets only)."""
    t = set()
    for op, a in prog:
        t.add(a[-1])
    return t


# --- §7 CuccaroChainConfined: free region is [q, q+2n+2]; the chain only touches [q, q+2n].
for (n, q) in [(3, 0), (4, 3)]:
    prog = P("cuccaroMajChain(%d,%d)" % (n, q))
    U = universe_for(prog, [max(wires_of(prog)) + 1, max(wires_of(prog)) + 2])
    check("cuccaroMajChain(n=%d,q=%d) satisfies CuccaroChainConfined on ALL %d states"
          % (n, q, 2 ** len(U)),
          all(all(bit(run(prog, s), w) == bit(s, w)
                  for w in U if w < q or q + 2 * n + 2 < w) for s in states_over(U)))
    slack = sorted(set(range(q, q + 2 * n + 3)) - touched(prog))
    note("SPEC SLACK: CuccaroChainConfined(n=%d,q=%d) frees [%d,%d]; the export never writes "
         "%r -- the band named is %d wires wider than the band touched."
         % (n, q, q, q + 2 * n + 2, slack, len(slack)))

# --- §8 RelocChainConfined + the gap wires the spec does NOT free but the object preserves.
for (n, ab, db) in [(3, 0, 5), (4, 2, 9)]:
    prog = P("relocAdder(%d,%d,%d)" % (n, ab, db))
    U = universe_for(prog, [max(wires_of(prog)) + 1])
    def free(w, n=n, ab=ab, db=db):
        return not ((w < ab or ab + n < w) and (w < db or db + n < w))
    check("relocAdder(n=%d,acc=%d,add=%d) satisfies RelocChainConfined on ALL %d states"
          % (n, ab, db, 2 ** len(U)),
          all(all(bit(run(prog, s), w) == bit(s, w) for w in U if not free(w))
              for s in states_over(U)))
    slack = sorted(w for w in range(0, db + n + 1) if free(w) and w not in touched(prog))
    note("SPEC SLACK: RelocChainConfined(n=%d,acc=%d,add=%d) frees %r which the export never "
         "writes." % (n, ab, db, slack))

# --- §13 the three-clause workspace contract, on the shipped relocAdder, exhaustively.
for (n, ab, db) in [(2, 0, 5), (3, 0, 5), (4, 0, 5), (3, 0, 3), (4, 2, 9)]:
    prog = P("relocAdder(%d,%d,%d)" % (n, ab, db))
    U = universe_for(prog, [max(wires_of(prog)) + 1])
    ok = True
    for s in states_over(U):
        g = run(prog, s)
        if any(bit(g, db + i) != bit(s, db + i) for i in range(n)):          # (1)
            ok = False
            break
        if bit(s, db + n) == 0 and bit(g, db + n) != 0:                      # (2)
            ok = False
            break
        if any(bit(g, p) != bit(s, p) for p in U if p < ab or db + n < p):   # (3)
            ok = False
            break
    check("relocAdder(n=%d,acc=%d,add=%d) meets AdderWorkspaceContract -- addend restored, carry "
          "ancilla clean, frames outside -- on ALL %d states" % (n, ab, db, 2 ** len(U)), ok)

# The object is STRICTLY STRONGER than AdderAncillaClean: the carry wire is restored for BOTH
# starting values, so the spec's `hclean` hypothesis is not needed by relocAdder.
prog = P("relocAdder(4,0,5)")
U = universe_for(prog, [])
check("relocAdder(4,0,5) RESTORES the carry wire addBase+n for BOTH starting values, which is "
      "strictly stronger than AdderAncillaClean's `f(addBase+n)=false -> g(...)=false`",
      all(bit(run(prog, s), 9) == bit(s, 9) for s in states_over(U)))

# --- §7/§8 NON-VACUITY obligations do not mention the chain.
#     `CuccaroChainRulesOutIdentity n q := 0 < n -> exists f, NOT MajRel (q) (q+1) (q+2) f f`
#     -- the circuit is never named, so the obligation is true of ANY gadget with that name.
def chain_rules_out_identity(n, q):
    """The obligation EXACTLY as stated: a fact about MajRel, not about the chain."""
    if n == 0:
        return True
    return any(not maj_rel(q, q + 1, q + 2, s, s, {q, q + 1, q + 2})
               for s in states_over({q, q + 1, q + 2}))


control("CTRL-CHAIN-ANTIVACUITY-BLIND: CuccaroChainRulesOutIdentity(n,q) and "
        "RelocChainRulesOutIdentity(n,acc,add) are TRUE while the chain is REPLACED BY THE EMPTY "
        "CIRCUIT -- they never mention the circuit, so they do NOT rule out the chain being skip",
        chain_rules_out_identity(4, 0)
        and all(run([], s) == s for s in states_over({0, 1, 2}))
        and chain_rules_out_identity(4, 2))
note("SPEC FINDING: the chain-level anti-vacuity obligations (:261, :283) quantify only over "
     "MajRel at ONE triple; they hold verbatim of a `skip` chain.  The property with teeth -- "
     "'the exported chain differs from the identity at n>=1' -- is checked directly below.")

for (n, q) in [(1, 0), (2, 0), (3, 0), (4, 0), (4, 3)]:
    prog = P("cuccaroMajChain(%d,%d)" % (n, q))
    check("cuccaroMajChain(n=%d,q=%d) is NOT the identity map (the anti-vacuity claim with teeth)"
          % (n, q),
          any(run(prog, s) != s for s in states_over(universe_for(prog, []))))
for (n, ab, db) in [(1, 0, 5), (2, 0, 5), (3, 0, 5), (4, 2, 9)]:
    prog = P("relocAdder(%d,%d,%d)" % (n, ab, db))
    check("relocAdder(n=%d,acc=%d,add=%d) is NOT the identity map" % (n, ab, db),
          any(run(prog, s) != s for s in states_over(universe_for(prog, []))))

# --- §15 the REPAIRED high-scratch obligation has teeth where the original does not.
control("CTRL-HIGHSCRATCH-REPAIR: `RelocUsesHighScratch n addBase := addBase+n >= addBase+n` is "
        "`x >= x` and holds for EVERY n and addBase including n=0, while the repaired "
        "`RelocHighScratchIsOutsideTheAddend` is refuted the moment the carry-in is taken at "
        "addBase+0 -- only the repaired form separates a correct layout from a broken one",
        all((db + n) >= (db + n) for n in range(0, 6) for db in range(0, 6))
        and not all(db + 0 != db + i for i in range(4)))

# The shipped relocMajChain really does reach addBase+n, ON THE EXPORT.
for (n, ab, db) in RELOC_PTS:
    prog = P("relocMajChain(%d,%d,%d)" % (n, ab, db))
    check("relocMajChain(n=%d,acc=%d,add=%d) really touches the high scratch wire %d (outside the "
          "addend's own n wires)" % (n, ab, db, db + n),
          (db + n) in wires_of(prog) and all(db + n != db + i for i in range(n)))


# ============================================================================================
print("\n" + "=" * 92)
print("CHECKS PASSED           : %d" % len(PASS))
for c in PASS:
    print("   ok   :", c)
print("-" * 92)
print("NEGATIVE CONTROLS FIRED : %d" % len(FIRED))
for c in FIRED:
    print("   FIRED:", c)
print("-" * 92)
for s in NOTES:
    print("   note :", s)
assert len(FIRED) >= 15, "too few controls fired -- this run would not be evidence"
print("=" * 92)

FINDINGS = r"""
================================================================================================
FINDINGS -- TASK B, the 11 reversible gadgets.  (Run 2026-08-04.)
================================================================================================

VERDICT PER GADGET.  All eleven are CORRECT against the property named; NO DEFECT was found in
any gadget.  Everything below was run on the EXPORTED, INSTANTIATED object, never a transcription.

  cuccaroMAJ          CORRECT.  `MajRel` (GadgetSpecs:148), all four clauses, EXHAUSTIVE over
                      every state of its wire universe at (a,b,c) = (0,1,2), (5,3,9), (2,0,1)
                      -- 4096 states at the widest point.
  cuccaroUMA          CORRECT.  `UmaRel` (:155), same three parameter points, exhaustive.
  cuccaroMajChain     CORRECT.  Two independent properties, exhaustive over the whole band at
                      n = 1..4, q = 0,3:  (i) the chain is the FOLD of `MajRel` over
                      `cuccaroTriple q k` ASCENDING; (ii) the ripple-carry reading -- wire q+2n
                      carries carry_n, wire q+2k+1 = b_k XOR a_k, wire q+2k = carry_k XOR a_k.
  cuccaroUmaChainRev  CORRECT.  Fold of `UmaRel` over `cuccaroTriple q k` DESCENDING, exhaustive
                      at n = 1..4, q = 0,3.
  cuccaroAdder        CORRECT.  b <- (a+b+cin) mod 2^n with the READ register preserved and the
                      carry-in wire RESTORED, EXHAUSTIVE over EVERY input of the 2n+1-wire band
                      at n = 1,2,3,4,5,6,8 and q = 0,2,3  (131072 inputs at n = 8).
  relocMajChain       CORRECT.  Emits exactly MAJ over the relocated schedule (k=0 wrapping to
                      addBase+n), and that schedule IS `relocate` applied to `cuccaroTriple`.
  relocUmaChainRev    CORRECT.  Mirror, descending; fold of `UmaRel`, exhaustive.
  relocAdder          CORRECT.  acc <- (acc+add+cin) mod 2^n, addend preserved, carry-in at
                      addBase+n restored, EXHAUSTIVE at n = 1..6 and 8 over 5 layouts; and equal
                      to `cuccaroAdder` conjugated by `relocate` (RelocatedTransport:38).
                      Also meets the §13 `AdderWorkspaceContract` (all three clauses).
  cxCascade           CORRECT.  `CxCascadeRel` (:117) exhaustive at (n,cStride,cBase,tStride,
                      tBase) = (3,1,0,1,10), (4,2,0,1,20), (1,1,0,1,5), (4,1,0,3,10), (3,0,0,1,10)
                      and the empty (0,...).
  cPrepConst          CORRECT.  `PrepConstRel` (:181) exhaustive at 6 points; also an INVOLUTION.
  cPrepMasked         CORRECT.  `PrepMaskedRel` (:220) exhaustive at 5 points; identity when the
                      control is clear, exactly `cPrepConst` when it is set.

DEFECTS FOUND IN THE GADGETS: NONE.

FOUR THINGS THAT ARE NOT GADGET DEFECTS BUT MATTER FOR ANY PROOF WRITTEN ON TOP
-------------------------------------------------------------------------------
F1. FUEL.  `cuccaroAdder` is a depth-3 call tree (adder -> chain -> MAJ/UMA).  At fuel 0,1,2,3,4
    `Circ.instantiate` leaves `.call`s un-inlined and `flatC` emits [] -- THE EMPTY CIRCUIT.  Any
    numeric or weld evidence taken at fuel <= 4 is evidence about the IDENTITY.  Everything here
    was exported at fuel 30 and the non-emptiness asserted before use.

F2. THE CHAIN ANTI-VACUITY OBLIGATIONS DO NOT MENTION THE CHAIN.
      CuccaroChainRulesOutIdentity n q  :=  0 < n -> exists f, NOT MajRel (q) (q+1) (q+2) f f
      RelocChainRulesOutIdentity  ...   :=  0 < n -> exists f, NOT MajRel (addBase+n) accBase addBase f f
    Both are facts about `MajRel` at ONE triple.  They hold verbatim if `cuccaroMajChain` were
    `skip`.  Discharged at CertInstances:1184 / :1199.  The claim with teeth -- "the exported
    chain is not the identity map" -- is checked here directly at n = 1..4.

F3. TWO SIDE CONDITIONS ARE SUFFICIENT BUT NOT NECESSARY, so a proof that assumes them is sound
    but narrower than the object:
      * `accBase + n <= addBase` is what `relocate` needs to be a PERMUTATION.  relocAdder itself
        only needs the 2n+1 named wires pairwise distinct: relocAdder(3, accBase=5, addBase=0)
        adds correctly on all 256 band states with the permutation condition FALSE.
      * `PrepMaskedDisjoint ctrlIdx addBase n := forall i<n, ctrlIdx != addBase+i` is stronger
        than needed.  cPrepMasked only emits a gate at addBase+i when `testBit c i`, so the tight
        condition is `forall i<n, testBit c i -> ctrlIdx != addBase+i`.  cPrepMasked(1,0,13,4)
        violates the shipped condition and still satisfies `PrepMaskedRel` on all 16 states;
        cPrepMasked(0,0,13,4) -- control at a SET bit -- is where it really breaks (`CX 0 0`).

F4. THE CONFINEMENT SPECS HAVE SLACK.  `CuccaroChainConfined n q` frees [q, q+2n+2]; the export
    writes only [q, q+2n] -- two wires of slack, at every n tested.  `RelocChainConfined` frees
    accBase+n, which the export never writes.  Both specs are TRUE of the shipped object; they
    are simply not tight, so neither pins the footprint a resource/aliasing argument would want.

WHAT `GadgetSpecs.lean` DOES NOT CONTAIN (for the consolidation)
---------------------------------------------------------------
There is NO arithmetic/value clause anywhere in `GadgetSpecs.lean` for `cuccaroAdder`,
`relocAdder`, `cuccaroMajChain`, `cuccaroUmaChainRev`, `relocMajChain` or `relocUmaChainRev`.
§7/§8 give only confinement + triple-overlap + the (blind) anti-vacuity of F2; §13 gives the
WORKSPACE contract (addend restored / ancilla clean / frames outside) but never the sum.  The
sum "(acc, add) |-> (acc + add + cin mod 2^n, add)" is supplied HERE, numerically and
exhaustively, and is the clause a consolidated spec should carry.

NOT TESTED
----------
  * Phase.  These eleven gadgets emit no `H`/`Rz`, which is asserted, so a bit-vector simulator
    is exact for them -- but that also means nothing here says anything about global phase or
    about behaviour on superpositions beyond linearity of a permutation.
  * The `Circ`-level to repo-`Gate`-level weld (`GidneyWeld`).  This file tests the flattened
    instruction list; whether the repo's `cuccaro_n_bit_adder_full` flattens to the same list is
    a separate (existing) weld.
  * Symbolic/parametric n.  Every point here is a CONCRETE n.  n up to 8 exhaustively for the
    adders, up to 4 for the chains; no claim is made for symbolic width.
================================================================================================
"""
print(FINDINGS)
