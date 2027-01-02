(* A-S2: the checks of a merged part commute. *)

open Qec_ast
open Surgery_algebra
open Surgery_refusal
open Part_rows

(* With a declared symmetry (O6, step 3) the merged rows are first checked to be invariant, positionally: the new
   check at the shifted index is the image of the new check, and every deformed check maps to a deformed check.
   The symmetry is a code automorphism (A-Y1), so it then maps merged rows to merged rows and keeps commutation,
   and one new check per orbit is checked against all rows. Gives those; None without a symmetry. *)
let representatives (syms : code_symmetry list) (rows : t) : int list option =
  let part = rows.part in
  let of_symmetry (name, cyclic, _) =
    let y =
      match List.find_opt (fun y -> y.yname = name) syms with
      | Some y -> y
      | None -> refuse_part part "undeclared symmetry `%s`" name
    in
    if y.ycode <> part.pcode then
      refuse_part part "symmetry `%s` is of code `%s`, not `%s`" name y.ycode part.pcode;
    let m = y.yorder and count = Array.length rows.news in
    if cyclic > part.pancilla || cyclic mod m <> 0 then
      refuse_part part "cyclic=%d is not whole blocks inside the ancilla" cyclic;
    if count mod m <> 0 then refuse_part part "%d new checks are not whole blocks of %d" count m;
    let row { negative; site; anc } = PrNew (negative, site, List.sort compare anc) in
    let image r = expand_part_row ~m ~c:y.ystride ~a_cyc:cyclic ~g_cyc:0 r 1 in
    Array.iteri
      (fun i check ->
        let i' = sym_cyc m i 1 in
        if image (row check) <> row rows.news.(i') then
          refuse_part part "not invariant under `%s`: new check %d does not map to new check %d" name i i')
      rows.news;
    List.iter
      (fun (i, k) ->
        if not (List.mem (sym_cyc m i 1, sym_below cyclic m k 1) rows.deforms) then
          refuse_part part "not invariant under `%s`: deformed check %d has no image" name i)
      rows.deforms;
    List.filter (fun i -> i mod m = 0) (List.init count Fun.id)
  in
  Option.map of_symmetry part.pfamily

type row = Kept of int | Deformed of int | New of int

(* A new check against the other rows. Rows with disjoint supports commute, so it is compared only with the rows
   that touch one of its qubits (its data site and its ancilla): an index from each qubit to the rows on it. *)
let check_news (rows : t) (representatives : int list option) =
  let n = rows.code.n in
  let base = List.init (Array.length rows.base) Fun.id in
  let kept, deformed = List.partition (kept rows) base in
  let kept = Array.of_list kept and deformed = Array.of_list deformed in
  let deformed_strings = Array.map (deformed_string rows) deformed in
  let on = Array.make rows.width [] in
  let note row q = on.(q) <- row :: on.(q) in
  let stabs = Array.of_list rows.code.stabs in
  let data_sites i = List.map fst stabs.(i).sites in
  let qubits { site; anc; _ } =
    let on_ancilla = List.map (( + ) n) anc in
    match site with Some (_, q) -> q :: on_ancilla | None -> on_ancilla
  in
  Array.iteri (fun j i -> List.iter (note (Kept j)) (data_sites i)) kept;
  Array.iteri
    (fun j i -> List.iter (note (Deformed j)) (data_sites i @ List.map (( + ) n) rows.gained.(i)))
    deformed;
  Array.iteri (fun j check -> List.iter (note (New j)) (qubits check)) rows.news;
  let check ~against i =
    let string = rows.new_strings.(i) in
    let seen = Hashtbl.create 16 in
    let compare_with = function
      | Kept j ->
          if not (commute string rows.base.(kept.(j))) then
            refuse_part rows.part "new check %d anticommutes with kept check %d" i j
      | Deformed j ->
          if not (commute string deformed_strings.(j)) then
            refuse_part rows.part "new check %d anticommutes with deformed check %d" i j
      | New j ->
          if against i j && not (commute string rows.new_strings.(j)) then
            refuse_part rows.part "new checks %d and %d anticommute" i j
    in
    List.iter
      (fun q ->
        List.iter
          (fun row ->
            if not (Hashtbl.mem seen row) then begin
              Hashtbl.replace seen row ();
              compare_with row
            end)
          on.(q))
      (qubits rows.news.(i))
  in
  match representatives with
  | None -> Array.iteri (fun i _ -> check ~against:( < ) i) rows.news
  | Some orbits -> List.iter (check ~against:( <> )) orbits

(* Flux rows (ancilla-only Z checks): well formed (A-S1), and each meets the ancilla of every new check evenly.
   They commute with the kept and deformed checks, whose ancilla letters are Z too. Being Z on qubits prepared in
   |0> and commuting with every other row, they add nothing to what the window measures (A-S4). *)
let check_fluxes (rows : t) =
  let part = rows.part in
  let fluxes = List.filter_map (function PrFlux ks -> Some ks | _ -> None) part.prows in
  if fluxes <> [] && part.pfamily <> None then
    refuse_part part "flux rows in a part declared with a symmetry are not supported";
  let news_on = news_on rows in
  let check number ancilla =
    if ancilla = [] then refuse_part part "flux row %d is empty" number;
    if List.length (List.sort_uniq compare ancilla) <> List.length ancilla then
      refuse_part part "flux row %d repeats an ancilla" number;
    List.iter
      (fun k ->
        if k < 0 || k >= part.pancilla then
          refuse_part part "flux row %d names Z[a.%d] outside the ancilla" number k)
      ancilla;
    let odd = Hashtbl.create 16 in
    let toggle i = if Hashtbl.mem odd i then Hashtbl.remove odd i else Hashtbl.replace odd i () in
    List.iter (fun k -> List.iter toggle news_on.(k)) ancilla;
    Hashtbl.iter (fun i () -> refuse_part part "flux row %d anticommutes with new check %d" number i) odd
  in
  List.iteri check fluxes
