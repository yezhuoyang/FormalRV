import FormalRV.QParamQEC.Syntax

/-!
# Typed QEC input of the extraction-target example

This module holds, as data, the exact OCaml input AST of the extraction-target example as a
`FormalRV.QParamQEC.Syntax.File` value `source`, exported by `compiler/test/export/extraction_targets.ml`.
-/

namespace FormalRV.Examples.ExtractionTargets
-- Exact compiler input data, including extraction metadata absent from surface syntax.
def source : FormalRV.QParamQEC.Syntax.File :=
  {
       params := [
        
      ],
       witness := [
        
      ],
       codes := [
        {
           name := "YY",
           n := 2,
           k := 1,
           d := 1,
           stabs := [
            (
              .uniform .y [
                0,
                 1
              ]
            )
          ],
           logX := [
            (
              .uniform .x [
                0,
                 1
              ]
            )
          ],
           logZ := [
            {
               negative := false,
               sites := [
                (
                  0,
                   .x
                ),
                 (
                  1,
                   .z
                )
              ] 
            }
          ] 
        }
      ],
       mergedDecls := [
        
      ],
       gadgets := [
        
      ],
       progFormals := [
        (
          .fam "YY" (
            .lit 0
          ) "LogicData"
        ),
         (
          .fam "YY" (
            .lit 1
          ) "LogicalAncilla"
        )
      ],
       progQ := (
        some (
          .lit 0
        )
      ),
       progC := (
        some (
          .lit 1
        )
      ),
       progAnc := (
        some (
          .lit 1
        )
      ),
       body := (
        .seq (
          .seq (
            .stmt (
              .alloc .logical {
                 lo := (
                  .lit 0
                ),
                 hi := (
                  .lit 1
                ) 
              }
            )
          ) (
            .stmt (
              .extract (
                .lit 1
              ) (
                some {
                   eblk := {
                     fam := "LogicalAncilla",
                     blk := (
                      .lit 0
                    ),
                     log := (
                      .lit 0
                    ) 
                  },
                   edst := {
                     lo := (
                      .lit 0
                    ),
                     hi := (
                      .lit 1
                    ) 
                  },
                   eblocks := 1,
                   eanc := (
                    some {
                       lo := (
                        .lit 0
                      ),
                       hi := (
                        .lit 1
                      ) 
                    }
                  ),
                   eparents := none 
                }
              )
            )
          )
        ) (
          .stmt (
            .decode (
              .lit 1
            ) (
              some (
                .cSyn,
                 {
                   lo := (
                    .lit 0
                  ),
                   hi := (
                    .lit 1
                  ) 
                }
              )
            )
          )
        )
      ),
       ftotals := {
         tBits := (
          .lit 1
        ),
         tAnc := (
          .lit 1
        ),
         tQubits := (
          .lit 0
        ) 
      } 
    }
end FormalRV.Examples.ExtractionTargets
