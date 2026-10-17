(* The exact GB stabilizers of arXiv:2602.11457v2, Eqs. (gb-sx, gb-sz)
   and Table I. Basis selection is an untrusted producer: Code.check_wf
   independently validates the resulting complete finite declaration.
   The distance is stated by the paper, not proved here. This arbitrary
   logical basis does not certify the paper's sparse gadgets or bridges. *)
open Formalrv_compile
module A = Surgery_algebra

let support_rows (c : Pinnacle.code) =
  let shift j e = (j + e) mod c.lift in
  let inverse j e = (j + c.lift - e) mod c.lift in
  let sorted = List.sort_uniq compare in
  let hx = List.init c.lift (fun j -> sorted
    (List.map (shift j) c.a @ List.map (fun e -> c.lift + shift j e) c.b)) in
  let hz = List.init c.lift (fun j -> sorted
    (List.map (inverse j) c.b @ List.map (fun e -> c.lift + inverse j e) c.a)) in
  hx, hz

let make (c : Pinnacle.code) : Code.block =
  let hx, hz = support_rows c in
  let xrows = List.map (A.bits_of c.n) hx and zrows = List.map (A.bits_of c.n) hz in
  let pivots, _ = A.rref c.n xrows in
  let span = ref (List.map (fun (row, _, _) -> row) pivots) in
  let dimension = ref (List.length pivots) and chosen = ref [] in
  List.iter (fun row ->
    if List.length !chosen < c.k then begin
      let extended = row :: !span in
      let rank = A.rank extended c.n in
      if rank > !dimension then begin
        span := extended; dimension := rank; chosen := row :: !chosen
      end
    end) (A.null_space c.n zrows);
  let xs = List.rev !chosen in
  if List.length xs <> c.k then failwith "Pinnacle code: quotient basis has wrong dimension";
  let dual = A.solver c.n (xrows @ xs) in
  let zs = List.init c.k (fun i ->
    match dual.solve [List.length xrows + i] with
    | Some row -> row
    | None -> failwith "Pinnacle code: logical pairing system is inconsistent") in
  let block : Code.block = {
    name = Printf.sprintf "PinnacleGB%d" c.n; n=c.n; k=c.k; d=c.distance;
    stabs = List.map (Code.uniform Code.PX) hx @ List.map (Code.uniform Code.PZ) hz;
    log_x = List.map (fun row -> Code.uniform Code.PX (A.ones c.n row)) xs;
    log_z = List.map (fun row -> Code.uniform Code.PZ (A.ones c.n row)) zs;
    phases=[] } in
  let report = Code.check_wf block in
  if not report.wf_ok then failwith (String.concat "; " report.wf_notes);
  block

let all () = List.map make Pinnacle.codes

let render blocks =
  String.concat "\n" ("codes:" :: List.concat_map Qec_print.code_lines blocks) ^ "\n"

(* QEC and QPPM share Qppm_parse.parse_codes_block. The full QEC program
   reader rightly requires a program; this declarations-only catalog uses
   the existing file reader that permits declarations without a workload. *)
let parse text = (Qppm_parse.parse_file text).Qppm_ast.codes_decl

let checked_catalog blocks =
  let text = render blocks in
  let reread = parse text in
  if reread <> blocks then failwith "Pinnacle code catalog changed in parser roundtrip";
  List.iter (fun block ->
    let report = Code.check_wf block in
    if not report.wf_ok then failwith (String.concat "; " report.wf_notes)) reread;
  text
