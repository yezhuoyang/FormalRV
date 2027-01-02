(* P2 expand, the decode of a syndrome or outcome band: one job, a job a block, or with `cell-decode` a job a cell. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_checks

(* `cell-decode`: the jobs of the band's extraction, slot by slot and cell by cell. *)
let by_cells (e : env) (rounds : idx) (b : Qec_ast.band) : prog option =
  match (Hashtbl.find_opt decode_plans (e.unit_name, pp (fold b.Qec_ast.lo)), fold rounds) with
  | Some (required, slots), Lit r
    when r >= 1 && r <= 256
         && lit_eq (width_of b) required
         && List.for_all (fun s -> fold s.ds_first = Lit 1) slots
         && List.exists (fun s -> match s.ds_cell with Some c -> c < s.ds_per | None -> false) slots ->
      let jobs s =
        let base = fold (Add (b.Qec_ast.lo, s.ds_slice)) in
        match s.ds_cell with
        | _ when s.ds_per = 0 -> None
        | Some c when c < s.ds_per ->
            let v = fresh e "rv_cell" in
            let of_round rr =
              BQ (Syn, fold (Add (Add (base, Lit (rr * s.ds_per)), Mul (Var v, Lit c))), Lit c)
            in
            Some
              (For (v, Lit 0, Lit (s.ds_per / c), Op (Decode (rounds, List.init r of_round, Some s.ds_round))))
        | _ -> Some (Op (Decode (rounds, [ BQ (Syn, base, Lit (r * s.ds_per)) ], Some s.ds_round)))
      in
      Some (seq_all (List.filter_map jobs slots))
  | _ -> None

(* [width] / [slot], when every coefficient of the width's linear form is a multiple of the slot. *)
let whole_slots (slot : int) (width : idx) : idx option =
  let rec lin = function
    | Lit n -> if n mod slot = 0 then Some (Lit (n / slot)) else None
    | Add (a, b) -> ( match (lin a, lin b) with Some x, Some y -> Some (fold (Add (x, y))) | _ -> None)
    | (Mul (Lit c, x) | Mul (x, Lit c)) when c mod slot = 0 -> Some (fold (Mul (Lit (c / slot), x)))
    | Mul (Lit c, x) | Mul (x, Lit c) -> (
        match lin x with Some y when c > 0 -> Some (fold (Mul (Lit c, y))) | _ -> None)
    | _ -> None
  in
  lin (fold width)

(* The band's blocks, a job each where `parallel-decode` allows it, and else the whole band in one job. *)
let by_blocks (e : env) (rounds : idx) (k : ckind) (b : Qec_ast.band) : prog =
  match fold (width_of b) with
  | Lit 0 -> Skip
  | w -> (
      (* a block's checks per round: the file's code, or in a multi-family file the common count of the band's
         extraction (none: the band is not cut) *)
      let per =
        match e.families with
        | None -> Some (per_round e)
        | Some _ -> Hashtbl.find_opt uniform_syndrome (e.unit_name, pp (fold b.Qec_ast.lo))
      in
      let slot = match per with Some p -> fold (Mul (rounds, Lit p)) | None -> Lit 0 in
      let blocks = match slot with Lit s when s > 0 -> whole_slots s w | _ -> None in
      match blocks with
      | Some blocks when !parallel_decode && k = Syn && blocks <> Lit 1 ->
          let v = fresh e "rv_dec" in
          if !independent_decodes then (
            Hashtbl.replace independent_binders v ();
            Hashtbl.replace decode_binders v ());
          let of_block = BQ (k, fold (Add (b.Qec_ast.lo, Mul (Var v, slot))), slot) in
          For (v, Lit 0, blocks, Op (Decode (rounds, [ of_block ], None)))
      | _ -> Op (Decode (rounds, [ BQ (k, b.Qec_ast.lo, w) ], None)))

let expand (e : env) (rounds : idx) (reg : Qec_ast.creg) (b : Qec_ast.band) : prog =
  let k = match reg with Qec_ast.CSyn -> Syn | Qec_ast.CRec -> Rec in
  let cells = if !cell_decode && !parallel_decode && k = Syn then by_cells e rounds b else None in
  let jobs = match cells with Some jobs -> jobs | None -> by_blocks e rounds k b in
  match e.seam with
  | Some { lattice = Some l; _ } when l.syndrome <> None ->
      (* an open lattice merge's: held for its split *)
      l.decodes <- l.decodes @ [ jobs ];
      Skip
  | _ -> jobs
