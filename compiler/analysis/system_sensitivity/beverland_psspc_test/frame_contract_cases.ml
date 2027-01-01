(* `frame-contracts` and `frame-entries`: the frame a gadget leaves goes to its caller, and an incoming frame into a copy. *)

open Formalrv_compile
open Gexpr
open Qppm_ast
open Psspc_checks

let () =
  (* frame-contracts (C-frame): a callee exports the frame it leaves; a caller that absorbs it reads as the
     program with the callee written out *)
  let exported = ref [] in
  let callee, _ = Pbc_frame.apply_generated ~export:exported (hq (Lit 0)) in
  check "frame-contracts: a callee's trailing H quarters are exported, not materialized"
    (Passes.flat callee = Nop && List.length !exported = 3);
  let marked =
    List.map
      (fun (q : Frame_quarters.quarter) -> Frame_quarters.{ q with original = import_marker "hCell" })
      !exported
  in
  let import = function Call ("hCell", [], MapId) -> Some marked | _ -> None in
  let caller = seq_all [ Call ("hCell", [], MapId); Meas (Lit 0, Lit 0) ] in
  let out, _ = Pbc_frame.apply_generated ~discard_final_quantum:true ~import caller in
  let inlined, _ =
    Pbc_frame.apply_generated ~discard_final_quantum:true (seq_all [ hq (Lit 0); Meas (Lit 0, Lit 0) ])
  in
  check "frame-contracts: the caller reads X through the imported frame, as with the callee written out"
    (Passes.flat out
     = Passes.flat (seq_all [ Call ("hCell", [], MapId); MeasP ([ factor X 0 ], { creg = C; cidx = Lit 0 }) ])
    && Passes.flat inlined = MeasP ([ factor X 0 ], { creg = C; cidx = Lit 0 }));
  check "frame-contracts: a caller that would materialize an imported quarter refuses with the callee"
    (match Pbc_frame.apply_generated ~import (Call ("hCell", [], MapId)) with
    | exception Frame_quarters.Import_failed "hCell" -> true
    | _ -> false);
  (* a recursion that leaves its quarters after its own call widens its exported frame on every pass: no
     fixed point, which the generator caps *)
  let rec_body = seq_all [ Call ("recCell", [], MapId); sq (Lit 0) ] in
  let widths = ref [] and frame = ref [] in
  for _ = 1 to 3 do
    let import = function
      | Call ("recCell", [], MapId) ->
          Some
            (List.map
               (fun (q : Frame_quarters.quarter) ->
                 Frame_quarters.{ q with original = import_marker "recCell" })
               !frame)
      | _ -> None
    in
    let next = ref [] in
    ignore (Pbc_frame.apply_generated ~import ~export:next rec_body);
    frame := !next;
    widths := List.length !next :: !widths
  done;
  check "frame-contracts: a self-call followed by an S has no fixed point" (List.rev !widths = [ 1; 2; 3 ])

let () =
  (* frame-entries: two cells.  cellA(x) leaves H on q[x]; cellB(y) reads X on q[y].  The caller's frame after cellA
     enters cellB through a copy conjugated by it, and the caller reads its own Z read through the copy's exit frame *)
  let cellB y = MeasP ([ { kind = X; qubit = y; reg = Q; sel = None } ], { creg = C; cidx = Lit 1 }) in
  let exportA = ref [] in
  ignore (Pbc_frame.apply_generated ~export:exportA (hq (Var "x")));
  let at v a e = Grid_layers.subst v a e in
  let mark name (qs : Frame_quarters.quarter list) subst =
    List.map
      (fun (q : Frame_quarters.quarter) ->
        Frame_quarters.
          {
            rotation =
              {
                q.rotation with
                raxis = List.map (fun (f : pfactor) -> { f with qubit = subst f.qubit }) q.rotation.raxis;
              };
            original = import_marker name;
            ctx = q.ctx;
          })
      qs
  in
  let import = function
    | Call ("cellA", [ a ], MapId) -> Some (mark "cellA" !exportA (at "x" a))
    | _ -> None
  in
  let copy = ref None in
  let entry a (frame : Frame_quarters.quarter list) =
    match a with
    | Call ("cellB", [ arg ], MapId) ->
        let pulled = mark "entry:cellB" frame (fun e -> if fold (Sub (e, arg)) = Lit 0 then Var "y" else e) in
        let exit = ref [] in
        let body, _ = Pbc_frame.apply_generated ~initial:pulled ~export:exit (cellB (Var "y")) in
        copy := Some body;
        Some (Call ("cellB__frame1", [ arg ], MapId), mark "cellB__frame1" !exit (at "y" arg))
    | _ -> None
  in
  let two =
    seq_all [ Call ("cellA", [ Lit 0 ], MapId); Call ("cellB", [ Lit 0 ], MapId); Meas (Lit 0, Lit 0) ]
  in
  let out, _ = Pbc_frame.apply_generated ~discard_final_quantum:true ~import ~entry two in
  let written, _ =
    Pbc_frame.apply_generated ~discard_final_quantum:true
      (seq_all [ hq (Lit 0); cellB (Lit 0); Meas (Lit 0, Lit 0) ])
  in
  check "frame-entries: the second cell is the copy, and the caller reads X"
    (Passes.flat out
    = Passes.flat
        (seq_all
           [
             Call ("cellA", [ Lit 0 ], MapId);
             Call ("cellB__frame1", [ Lit 0 ], MapId);
             MeasP ([ factor X 0 ], { creg = C; cidx = Lit 0 });
           ]));
  check "frame-entries: the copy reads Z through the entry frame"
    (match !copy with
    | Some b ->
        Passes.flat b
        = MeasP ([ { kind = Z; qubit = Var "y"; reg = Q; sel = None } ], { creg = C; cidx = Lit 1 })
    | None -> false);
  check "frame-entries: with the copy's body written in, the program is the written-out one"
    (Passes.flat written
    = Passes.flat
        (seq_all
           [
             MeasP ([ factor Z 0 ], { creg = C; cidx = Lit 1 });
             MeasP ([ factor X 0 ], { creg = C; cidx = Lit 0 });
           ]));
  check "frame-entries off: the imported frame would be materialized before the second cell, and refuses"
    (match Pbc_frame.apply_generated ~discard_final_quantum:true ~import two with
    | exception Frame_quarters.Import_failed "cellA" -> true
    | _ -> false)
