(* A-S6: the frame rows `by R z` of a part. *)

open Qec_ast
open Surgery_algebra
open Surgery_refusal
open Part_rows
open Part_products

type frame = { ops : (Qppm_ast.pkind * int) list; operator : ps; flipped : Bytes.t (* new checks *) }

(* The readouts of a row give the sign of its operator at every new check. *)
let frame (rows : t) : part_row -> frame option = function
  | PrBy (ops, readouts) ->
      let a = rows.part.pancilla in
      let operator = product_of_rows rows.width rows.code ops in
      let flipped = flips rows operator in
      let read = bits_of a (List.filter (fun k -> k < a) readouts) in
      Array.iteri
        (fun i ancilla ->
          if dot ancilla read = 1 <> get flipped i then
            refuse_part rows.part "frame row `by` %s is wrong at new check %d" (Declared_rows.names ops) i)
        rows.incidence;
      Some { ops; operator; flipped }
  | _ -> None

(* The frame rows, each right and each commuting with every product. *)
let frames (rows : t) (gives : given list) : frame list =
  let frames = List.filter_map (frame rows) rows.part.prows in
  List.iter
    (fun f ->
      List.iter
        (fun g ->
          if not (commute f.operator g.string) then
            refuse_part rows.part "frame row `by` %s anticommutes with gives[%d]" (Declared_rows.names f.ops)
              g.index)
        gives)
    frames;
  frames

(* Completeness on labels (revision 3, 2.4 item 3): C is the set of label vectors over the 2k declared rows (X
   rows then Z rows) whose operator commutes with every product; f is linear on labels; every f(v), v in C, must
   lie in the span of the f of the `by` operators. Products of rows count, not single rows only. *)
let check_complete (rows : t) (gives : given list) (declared_flips : Bytes.t array) (frames : frame list) =
  let covered = echelon () in
  List.iter (fun f -> ignore (covered.add f.flipped)) frames;
  let labels = Array.length declared_flips in
  List.iter
    (fun v ->
      let flipped = bv (Array.length rows.news) in
      List.iter (fun j -> xor_into flipped declared_flips.(j)) (ones labels v);
      if first_one (covered.reduce flipped) <> None then
        refuse_part rows.part
          "frame rows incomplete: the preserved operator %s is flipped by the window and no `by` row covers \
           it"
          (Declared_rows.names (List.map (Declared_rows.label rows.code.k) (ones labels v))))
    (null_space labels (List.map (fun g -> g.labels) gives))
