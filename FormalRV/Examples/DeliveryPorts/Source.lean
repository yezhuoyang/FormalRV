import FormalRV.QParamQEC.Syntax

/-!
# Typed QEC inputs of the delivery-port examples

This module holds, as data, the exact typed QEC inputs of the delivery-port examples exported by
`compiler/test/logical_delivery_extents.ml`: `tSource` for a T delivery and `cczSource` for a CCZ
delivery, as `FormalRV.QParamQEC.Syntax.File` values.
-/

namespace FormalRV.Examples.DeliveryPorts
def tSource : FormalRV.QParamQEC.Syntax.File :=
  {
       params := [
        
      ],
       witness := [
        
      ],
       codes := [
        {
           name := "Steane",
           n := 7,
           k := 1,
           d := 3,
           stabs := [
            (
              .uniform .x [
                3,
                 4,
                 5,
                 6
              ]
            ),
             (
              .uniform .x [
                1,
                 2,
                 5,
                 6
              ]
            ),
             (
              .uniform .x [
                0,
                 2,
                 4,
                 6
              ]
            ),
             (
              .uniform .z [
                3,
                 4,
                 5,
                 6
              ]
            ),
             (
              .uniform .z [
                1,
                 2,
                 5,
                 6
              ]
            ),
             (
              .uniform .z [
                0,
                 2,
                 4,
                 6
              ]
            )
          ],
           logX := [
            (
              .uniform .x [
                0,
                 1,
                 2
              ]
            )
          ],
           logZ := [
            (
              .uniform .z [
                0,
                 1,
                 2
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
          .fam "Steane" (
            .lit 0
          ) "LogicData"
        ),
         (
          .fam "Steane" (
            .lit 2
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
          .lit 0
        )
      ),
       body := (
        .seq (
          .stmt (
            .alloc .logical {
               lo := (
                .lit 0
              ),
               hi := (
                .lit 2
              ) 
            }
          )
        ) (
          .stmt (
            .magic .tState (
              .lit 2
            ) (
              some {
                 lo := (
                  .lit 0
                ),
                 hi := (
                  .lit 2
                ) 
              }
            )
          )
        )
      ),
       ftotals := {
         tBits := (
          .lit 0
        ),
         tAnc := (
          .lit 0
        ),
         tQubits := (
          .lit 2
        ) 
      } 
    }
def cczSource : FormalRV.QParamQEC.Syntax.File :=
  {
       params := [
        
      ],
       witness := [
        
      ],
       codes := [
        {
           name := "Steane",
           n := 7,
           k := 1,
           d := 3,
           stabs := [
            (
              .uniform .x [
                3,
                 4,
                 5,
                 6
              ]
            ),
             (
              .uniform .x [
                1,
                 2,
                 5,
                 6
              ]
            ),
             (
              .uniform .x [
                0,
                 2,
                 4,
                 6
              ]
            ),
             (
              .uniform .z [
                3,
                 4,
                 5,
                 6
              ]
            ),
             (
              .uniform .z [
                1,
                 2,
                 5,
                 6
              ]
            ),
             (
              .uniform .z [
                0,
                 2,
                 4,
                 6
              ]
            )
          ],
           logX := [
            (
              .uniform .x [
                0,
                 1,
                 2
              ]
            )
          ],
           logZ := [
            (
              .uniform .z [
                0,
                 1,
                 2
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
          .fam "Steane" (
            .lit 0
          ) "LogicData"
        ),
         (
          .fam "Steane" (
            .lit 6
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
          .lit 0
        )
      ),
       body := (
        .seq (
          .stmt (
            .alloc .logical {
               lo := (
                .lit 0
              ),
               hi := (
                .lit 6
              ) 
            }
          )
        ) (
          .stmt (
            .magic .cczState (
              .lit 2
            ) (
              some {
                 lo := (
                  .lit 0
                ),
                 hi := (
                  .lit 6
                ) 
              }
            )
          )
        )
      ),
       ftotals := {
         tBits := (
          .lit 0
        ),
         tAnc := (
          .lit 0
        ),
         tQubits := (
          .lit 6
        ) 
      } 
    }
end FormalRV.Examples.DeliveryPorts
