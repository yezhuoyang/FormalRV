(* The cells that an operation of a listing reads and writes. A cell is a qubit (space `data` or `ancilla`) or an
   outcome (space `syndrome`, `c` or a stored family), at an exact linear form: terms and a literal. *)

open Gexpr
module S = Sys_ast

(* The cells [first, past) at one sum of terms. *)
type t = { name : string;  (** the space and the terms *) first : int; past : int; written : bool }

let space_of_site (s : S.site) : string = match s.S.sreg with S.RData -> "data" | _ -> "ancilla"
let space_of_records (b : S.rec_band) : string = S.creg_pretty b.S.rreg

(* The qubits of an operand, None when their number is not a literal. *)
let site_length (s : S.site) : int option =
  match s.S.shi with Some h -> Option.map succ (Exact_forms.lit_diff h s.S.sidx) | None -> Some 1

let name (space : string) (terms : (string * int) list) : string =
  space ^ ":" ^ String.concat "+" (List.map (fun (x, k) -> string_of_int k ^ "*" ^ x) terms)

(* A decode is compared as a writer of what it reads. *)
let writes_its_reads (o : S.op) : bool =
  match o.S.kind with
  | S.DecodeSyndrome _ | S.DecodeSyndromeInput _ | S.DecodeSyndromeStreamed _ -> true
  | _ -> false

(* The form that `exact_of` gives; a formal, or a formal plus a literal, is read as written. *)
let form = function
  | Var x -> ([ (x, 1) ], 0)
  | Add (Var x, Lit c) | Add (Lit c, Var x) -> ([ (x, 1) ], c)
  | e -> Canonical_keys.exact_of e

let of_site (s : S.site) : t =
  let terms, first = form s.S.sidx in
  let length = Option.value ~default:1 (site_length s) in
  { name = name (space_of_site s) terms; first; past = first + length; written = true }

(* None for a band whose length is not a literal. *)
let of_records ~(written : bool) (b : S.rec_band) : t option =
  let terms, first = form b.S.rbase in
  match fold b.S.rlen with
  | Lit n -> Some { name = name (space_of_records b) terms; first; past = first + n; written }
  | _ -> None

(* The bands an operation reads. A record parity reads its family's bands, member by member (its `reads` is a
   hull, kept for bounds only); a family of more than 64 members is passed to [skip]. *)
let read_bands ~(skip : unit -> unit) (o : S.op) : S.rec_band list =
  match o.S.kind with
  | S.ParityRecord (v, n, _, bands, _) -> (
      match fold n with
      | Lit members when members <= 64 ->
          let member i (b : S.rec_band) =
            let at e = fold (subst_idx [ (v, Lit i) ] e) in
            { b with S.rbase = at b.S.rbase; rlen = at b.S.rlen }
          in
          List.concat_map (fun i -> List.map (member i) bands) (List.init members Fun.id)
      | _ ->
          skip ();
          [])
  | _ -> o.S.reads

let of_operation ~(skip : unit -> unit) (o : S.op) : t list =
  let reads = read_bands ~skip o in
  List.map of_site (S.held_sites o @ o.S.work)
  @ List.filter_map (of_records ~written:true) o.S.writes
  @ List.filter_map (of_records ~written:(writes_its_reads o)) reads
