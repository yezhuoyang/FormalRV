(* The loops and groups of the window pass, on statements written here: the levels of a loop written out
   (`unroll-levels`), the groups of a trip that commute with those of the others (`commuting-groups`, `source-stores`), the
   blocks of a trip moved into a tail (`port-lanes`), and the order of a trip's groups (`data-first`). *)

open Formalrv_compile
open Gexpr
open Qec_ast
open Lp_window_stages

let factor lkind patch = { lfam = "LogicData"; patch; logical = Lit 0; lkind; bound_depth = 0; lsel = None }

(* the levels of a copy tree, for k < 2: for i < 2^k: a frame on wire 2^(k + 1) - 1 + i.  Written out, level 0 is one
   statement on wire 1 and level 1 a loop over i on wires 3 + i *)
let unroll_levels () =
  let level =
    ForRange
      ( "i",
        Lit 0,
        Pow (Lit 2, Var "k"),
        Stmt (Frame [ factor Qppm_ast.Z (Add (Sub (Pow (Lit 2, Add (Var "k", Lit 1)), Lit 1), Var "i")) ]) )
  in
  let rec loops = function
    | ForRange (v, _, _, b) -> v :: loops b
    | Seq (a, b) -> loops a @ loops b
    | _ -> []
  in
  let rec wires = function
    | Stmt (Frame [ f ]) -> [ Gexpr.pp f.patch ]
    | ForRange (_, _, _, b) -> wires b
    | Seq (a, b) -> wires a @ wires b
    | _ -> []
  in
  let out = Window_loops.unroll_levels (ForRange ("k", Lit 0, Lit 2, level)) in
  check "unroll-levels: a level loop indexed in an exponent is written out, its inner loops kept"
    (loops out = [ "i" ] && wires out = [ "1"; "3 + i" ]);
  let plain = ForRange ("k", Lit 0, Lit 2, Stmt (Frame [ factor Qppm_ast.Z (Add (Var "k", Lit 3)) ])) in
  check "unroll-levels: a loop whose index is in no exponent stays" (Window_loops.unroll_levels plain = plain);
  let long = ForRange ("k", Lit 0, Lit 65, level) in
  check "unroll-levels: a loop of more than 64 trips stays"
    (loops (Window_loops.unroll_levels long) = [ "k"; "i" ]);
  let symbolic = ForRange ("k", Lit 0, Var "d", level) in
  check "unroll-levels: a loop of a symbolic count stays" (Window_loops.unroll_levels symbolic = symbolic);
  (* the rows of a grid layer: a body taken on rows 0 and 1, another on rows 2 and 3 *)
  let low = Sub (Lit 1, Sub (Var "r", Lit 1)) and high = Sub (Lit 1, Sub (Lit 1, Sub (Var "r", Lit 1))) in
  let taken bound wire =
    ForRange ("g", Lit 0, bound, Stmt (Frame [ factor Qppm_ast.Z (Add (Var "r", Lit wire)) ]))
  in
  let ranges p =
    let rec go = function
      | ForRange (v, lo, hi, _) -> [ Printf.sprintf "%s in [%s, %s)" v (Gexpr.pp lo) (Gexpr.pp hi) ]
      | Seq (a, b) -> go a @ go b
      | _ -> []
    in
    go p
  in
  let rows = Window_loops.unroll_levels (ForRange ("r", Lit 0, Lit 4, Seq (taken low 10, taken high 20))) in
  check
    "unroll-levels: bodies taken on one interval of the trips after another are the loops over those \
     intervals"
    (ranges rows = [ "r in [0, 2)"; "r in [2, 4)" ] && wires rows = [ "r + 10"; "r + 20" ]);
  let swapped = ForRange ("r", Lit 0, Lit 4, Seq (taken high 20, taken low 10)) in
  check
    "unroll-levels: intervals in the other order would reorder the trips: written out trip by trip instead"
    (ranges (Window_loops.unroll_levels swapped) = []
    && wires (Window_loops.unroll_levels swapped) = [ "10"; "11"; "22"; "23" ])

(* the cuts of a loop over v: a frame on the trip's wire, a product and frames on wires 10 .. 15 *)
let wire (f : lfactor) = Some f.patch
let own letter = Stmt (Frame [ factor letter (Var "v") ])
let word letter = ForRange ("j", Lit 0, Lit 6, Stmt (Frame [ factor letter (Add (Var "j", Lit 10)) ]))

let segments ?(hi = 8) body =
  match Window_groups.commuting_segments ~wire "v" 0 hi (Window_groups.groups body) with
  | Ok l -> List.map (fun (g : Window_groups.group) -> List.length g.Window_groups.items) l
  | Error _ -> []

let store = Stmt (StoreSrc (Qppm_ast.C, Var "v", SelSrc (Qppm_ast.C, Var "v")))

let commuting_groups () =
  check
    "commuting-groups: a frame on the trip's own wire and X frames on a word of other wires are two loops, \
     and so are two X frames on the word"
    (segments [ own Qppm_ast.Z; word Qppm_ast.X; word Qppm_ast.X ] = [ 1; 1; 1 ]);
  check "commuting-groups: an X frame and a Z frame on the word stay in one loop"
    (segments [ own Qppm_ast.Z; word Qppm_ast.X; word Qppm_ast.Z ] = [ 1; 2 ]);
  check "commuting-groups: a loop of 12 trips reaches the word's wires with another letter: no cut"
    (segments ~hi:12 [ own Qppm_ast.Z; word Qppm_ast.X ] = []);
  check "commuting-groups: with the word's letter on the trip's wire the cut is made, whatever the wires"
    (segments ~hi:12 [ own Qppm_ast.X; word Qppm_ast.X ] = [ 1; 1 ]);
  let prepare = Stmt (PrepState (PSZero, PLogical (factor Qppm_ast.X (Add (Var "j", Lit 10))))) in
  check "commuting-groups: a preparation is no Pauli letter: it stays with the frames of its wires"
    (segments [ own Qppm_ast.Z; word Qppm_ast.X; ForRange ("j", Lit 0, Lit 6, prepare) ] = [ 1; 2 ]);
  check "commuting-groups: a loop that stores into a source register is not cut"
    (segments [ own Qppm_ast.Z; word Qppm_ast.X; store ] = [])

(* the store of a trip's own cell *)
let source_stores () =
  let with_stores f =
    Optional_passes.source_stores.Optional_passes.cell := true;
    Fun.protect ~finally:(fun () -> Optional_passes.source_stores.Optional_passes.cell := false) f
  in
  let under cell p = Guard ([ SelSrc (Qppm_ast.C, cell) ], p) in
  let store_at cell =
    Stmt
      (StoreSrc
         ( Qppm_ast.C,
           cell,
           SelBits (CRec, { lo = Mul (Lit 4, Var "v"); hi = Add (Mul (Lit 4, Var "v"), Lit 1) }, 0) ))
  in
  check "source-stores: a store of the trip's cell and a frame under that cell are cut from the other groups"
    (with_stores (fun () ->
         segments [ own Qppm_ast.Z; word Qppm_ast.X; store_at (Var "v"); under (Var "v") (word Qppm_ast.X) ]
         = [ 1; 1; 1; 1 ]));
  check "source-stores: a frame under the cell the next trip stores: no cut"
    (with_stores (fun () ->
         segments [ own Qppm_ast.Z; store_at (Var "v"); under (Add (Var "v", Lit 1)) (word Qppm_ast.X) ] = []));
  check "source-stores: a cell that does not move with the trip, and two cells a trip: no cut"
    (with_stores (fun () ->
         segments [ own Qppm_ast.Z; word Qppm_ast.X; store_at (Lit 3) ] = []
         && segments [ own Qppm_ast.Z; word Qppm_ast.X; store_at (Var "v"); store_at (Add (Var "v", Lit 8)) ]
            = []));
  check "source-stores: a frame under a cell of another register is no read of the stored one"
    (with_stores (fun () ->
         segments
           [ own Qppm_ast.Z; store_at (Var "v"); Guard ([ SelSrc (Qppm_ast.M, Lit 0) ], word Qppm_ast.X) ]
         = [ 1; 1; 1 ]))

(* `port-lanes`: blocks 10 and 11 of each of 8 trips, `2 v + [10, 12)`, into a tail from block 100 *)
let port_lanes () =
  let at f e = Option.map Gexpr.pp (f "v" ~pitch:2 ~l:10 ~h:12 ~lo:0 ~hi:8 ~t0:100 e) in
  let blk j = Add (Mul (Lit 2, Var "v"), Lit j) in
  check
    "port-lanes: side by side a trip's two blocks are neighbours; in lanes the first blocks of all trips \
     come before the second"
    (at Window_ports.relocate (blk 10) = Some "2*v + 100"
    && at Window_ports.relocate (blk 11) = Some "2*v + 101"
    && at Window_ports.relocate_lanes (blk 10) = Some "v + 100"
    && at Window_ports.relocate_lanes (blk 11) = Some "v + 108"
    && at Window_ports.relocate_lanes (blk 12) = None);
  let band j w = { lo = blk j; hi = blk (j + w) } in
  let named p = Window_ports.blockwise "v" 0 8 ~pitch:2 ~l:10 ~h:12 p in
  check
    "port-lanes: blocks prepared one at a time may go in lanes; a magic state on both, or a band the trip \
     does not index, may not"
    (named
       (Seq (Stmt (PrepState (PSPlus, PFresh (band 10 1))), Stmt (PrepState (PSZero, PFresh (band 11 1)))))
    && (not (named (Stmt (Magic (MCczState, Lit 1, Some (band 10 2))))))
    && named
         (Stmt
            (PrepState
               ( PSPlus,
                 PFresh { lo = Add (Mul (Lit 3, Var "v"), Lit 50); hi = Add (Mul (Lit 3, Var "v"), Lit 53) }
               )))
    && not (named (Stmt (PrepState (PSPlus, PFresh { lo = Var "w"; hi = Add (Var "w", Lit 1) })))))

let off_data () =
  let port letter = { (factor letter (Var "v")) with lfam = "LogicalAncilla" } in
  check
    "trip-bodies: a frame on a port block names no data wire; a frame on a data wire does, also under a guard"
    (Window_groups.off_data (Stmt (Frame [ port Qppm_ast.X ]))
    && (not (Window_groups.off_data (own Qppm_ast.Z)))
    && not
         (Window_groups.off_data
            (Guard ([ SelSrc (Qppm_ast.C, Var "v") ], Seq (Stmt (Frame [ port Qppm_ast.X ]), own Qppm_ast.Z))))
    )

(* `data-first` on statements written here.  A trip v: a fresh block A = 2 v + 10 and a product of the wire v
   with it, A read out and a frame update of the wire on that outcome; then the same with B = 2 v + 11. *)
let blk j = Add (Mul (Lit 2, Var "v"), Lit j)
let cell p o w = { lo = Add (Mul (Lit p, Var "v"), Lit o); hi = Add (Mul (Lit p, Var "v"), Lit (o + w)) }
let anc letter j = { (factor letter (blk j)) with lfam = "LogicalAncilla" }
let prep j = Stmt (PrepState (PSPlus, PFresh { lo = blk j; hi = blk (j + 1) }))

let product ?(w = Var "v") letter j o =
  Stmt
    (MergeOp
       ( [ factor letter w; anc Qppm_ast.Z j ],
         Some
           {
             mty = "merged2";
             mname = Printf.sprintf "M%d" o;
             manc = cell 100 o 1;
             mcheck_anc = cell 100 (o + 1) 4;
             mout = cell 20 o 2;
             mcommuting = true;
             mfan = None;
           } ))

let readout j o = Stmt (MeasLogical (anc Qppm_ast.X j, cell 20 o 1))
let update letter o = Stmt (CondFrame ([ SelBits (CRec, cell 20 o 1, 0) ], [ factor letter (Var "v") ]))

let order body =
  let gs = Window_groups.groups body in
  let at (g : Window_groups.group) =
    let rec go i = function [] -> -1 | x :: rest -> if x == g then i else go (i + 1) rest in
    go 0 gs
  in
  List.map at (Window_groups.data_first ~wire "v" 0 8 gs)

let data_first () =
  let first = [ prep 10; product Qppm_ast.Z 10 0; readout 10 4; update Qppm_ast.Z 4 ] in
  check
    "data-first: each block prepared before its product, the two products, the two readouts, the two frame \
     updates"
    (order (first @ [ prep 11; product Qppm_ast.Z 11 10; readout 11 14; update Qppm_ast.Z 14 ])
    = [ 0; 1; 4; 5; 2; 6; 3; 7 ]);
  check
    "data-first: a product with another letter on the wire stays after the frame update, and the readout the \
     update reads before it"
    (order (first @ [ prep 11; product Qppm_ast.X 11 10; readout 11 14; update Qppm_ast.Z 14 ])
    = [ 0; 1; 2; 3; 4; 5; 6; 7 ]);
  check "data-first: a product on another wire passes the frame update whatever its letter"
    (order
       (first
       @ [ prep 11; product ~w:(Add (Var "v", Lit 20)) Qppm_ast.X 11 10; readout 11 14; update Qppm_ast.Z 14 ]
       )
    = [ 0; 1; 4; 5; 2; 6; 3; 7 ]);
  check "data-first: a product guarded by the first readout's outcome keeps that readout before it"
    (order
       (first
       @ [
           prep 11;
           Guard ([ SelBits (CRec, cell 20 4 1, 0) ], product Qppm_ast.Z 11 10);
           readout 11 14;
           update Qppm_ast.Z 14;
         ])
    = [ 0; 1; 2; 4; 5; 6; 3; 7 ]);
  check
    "data-first: a product that writes a band the first readout writes and its frame update reads stays \
     after both"
    (order (first @ [ prep 11; product Qppm_ast.Z 11 3; readout 11 14; update Qppm_ast.Z 14 ])
    = [ 0; 1; 2; 3; 4; 5; 6; 7 ]);
  check "data-first: a statement the pass does not read keeps every group on its side of it"
    (order (first @ [ store; prep 11; product Qppm_ast.Z 11 10; readout 11 14; update Qppm_ast.Z 14 ])
    = [ 0; 1; 2; 3; 4; 5; 6; 7; 8 ])

let group_classes () =
  check
    "data-first: a frame update on the fresh block is no group on the data, and one on the wire under a \
     guard is a frame update"
    (Window_groups.group_class { Window_groups.items = [ Stmt (Frame [ anc Qppm_ast.X 10 ]) ]; merge = None }
     = 3
    && Window_groups.group_class
         {
           Window_groups.items = [ Guard ([ SelSrc (Qppm_ast.C, Var "v") ], update Qppm_ast.Z 4) ];
           merge = None;
         }
       = 3
    && Window_groups.group_class { Window_groups.items = [ readout 10 4 ]; merge = None } = 2
    && Window_groups.group_class { Window_groups.items = [ product Qppm_ast.Z 10 0 ]; merge = None } = 1)

let () =
  unroll_levels ();
  commuting_groups ();
  source_stores ();
  port_lanes ();
  off_data ();
  data_first ();
  group_classes ();
  finish "window_group_cases"
