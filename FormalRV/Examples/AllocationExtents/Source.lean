import FormalRV.QParamQEC.Syntax

/-!
# Typed QEC inputs of the allocation-extent example

This module holds the exact typed QEC inputs exported by the compiler regression
`compiler/test/allocation_extents.ml`, as data: `source` and `oversizedSource` are
`FormalRV.QParamQEC.Syntax.File` values for the bounded source allocation capabilities described in this
folder's README.
-/

namespace FormalRV.Examples.AllocationExtents
-- Exact typed QEC inputs exported by the compiler regression.
def source : FormalRV.QParamQEC.Syntax.File :=
  {
       params := [
        
      ],
       witness := [
        
      ],
       codes := [
        {
           name := "Surface",
           n := 1,
           k := 1,
           d := 1,
           stabs := [
            
          ],
           logX := [
            (
              .uniform .x [
                0
              ]
            )
          ],
           logZ := [
            (
              .uniform .z [
                0
              ]
            )
          ] 
        }
      ],
       mergedDecls := [
        
      ],
       gadgets := [
        
      ],
       progFormals := [
        (
          .fam "Surface" (
            .lit 0
          ) "LogicData"
        ),
         (
          .fam "Surface" (
            .lit 0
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
          .lit 0
        )
      ),
       progAnc := (
        some (
          .lit 11
        )
      ),
       body := (
        .seq (
          .seq (
            .stmt (
              .alloc .phys {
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
              .alloc .phys {
                 lo := (
                  .lit 10
                ),
                 hi := (
                  .lit 11
                ) 
              }
            )
          )
        ) (
          .stmt (
            .prepPlus {
               lo := (
                .lit 0
              ),
               hi := (
                .lit 1
              ) 
            }
          )
        )
      ),
       ftotals := {
         tBits := (
          .lit 0
        ),
         tAnc := (
          .lit 11
        ),
         tQubits := (
          .lit 0
        ) 
      } 
    }
def oversizedSource : FormalRV.QParamQEC.Syntax.File :=
  {
       params := [
        
      ],
       witness := [
        
      ],
       codes := [
        {
           name := "Surface",
           n := 1,
           k := 1,
           d := 1,
           stabs := [
            
          ],
           logX := [
            (
              .uniform .x [
                0
              ]
            )
          ],
           logZ := [
            (
              .uniform .z [
                0
              ]
            )
          ] 
        }
      ],
       mergedDecls := [
        
      ],
       gadgets := [
        
      ],
       progFormals := [
        (
          .fam "Surface" (
            .lit 0
          ) "LogicData"
        ),
         (
          .fam "Surface" (
            .lit 0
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
          .lit 0
        )
      ),
       progAnc := (
        some (
          .lit 11
        )
      ),
       body := (
        .seq (
          .seq (
            .stmt (
              .alloc .phys {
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
              .alloc .phys {
                 lo := (
                  .lit 10
                ),
                 hi := (
                  .lit 11
                ) 
              }
            )
          )
        ) (
          .stmt (
            .prepPlus {
               lo := (
                .lit 0
              ),
               hi := (
                .lit 2
              ) 
            }
          )
        )
      ),
       ftotals := {
         tBits := (
          .lit 0
        ),
         tAnc := (
          .lit 11
        ),
         tQubits := (
          .lit 0
        ) 
      } 
    }
end FormalRV.Examples.AllocationExtents
