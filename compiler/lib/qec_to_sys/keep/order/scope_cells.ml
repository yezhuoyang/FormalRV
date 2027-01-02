(* The order check of one scope: every cell with the latest ends of the operations before that read or wrote
   it, and whether the next operation on it starts after them. *)

open Gexpr

(* The ends that no other end provably follows. *)
type ends = { of_writes : idx list; of_reads : idx list }
type table = (string * int, ends) Hashtbl.t

(* Two starts and ends of the same two sums of terms, and the least difference of their literals at which the
   start was proved no earlier than the end. *)
type proved = ((string * int) list * (string * int) list, int) Hashtbl.t

type t = {
  unit_name : string;
  proved : proved;  (** of the whole unit: the facts a form is read under are the unit's *)
  exact : table;
  approximate : table;
      (** ends of calls: the callee may be done with a cell earlier, so a failed comparison against one is not
          a violation *)
}

let create (unit_name : string) (proved : proved) : t =
  { unit_name; proved; exact = Hashtbl.create 256; approximate = Hashtbl.create 64 }

(* A cell range longer than this is not compared. *)
let longest_range = 65536

(* Literal times (every time of a helper's arm) are compared as numbers: a helper has millions of operations,
   and a linear form per comparison would be most of the check's time there. *)
let difference (x : idx) (y : idx) : int option =
  match (x, y) with Lit a, Lit b -> Some (a - b) | _ -> Exact_forms.lit_diff x y

(* A start proved no earlier than an end proves it for every pair of the same two forms (`exact_of`: the same
   terms) whose literals lie at least as far apart: start - end is the forms' difference plus the literals', at
   every valuation. [prove] is asked only below the least difference proved so far. A pair that is not proved is
   not kept: a smaller difference says nothing of a larger one's proof. (GidneyEkera2021's unary lookup: 2,102
   comparisons by the prover, 10 ms each, between a handful of clocks at many offsets; 44 with this.) *)
let after_by_forms (proved : proved) (prove : idx -> idx -> bool) (start : idx) (e : idx) : bool =
  let start_terms, start_literal = Canonical_keys.exact_of start
  and end_terms, end_literal = Canonical_keys.exact_of e in
  let pair = (List.sort compare start_terms, List.sort compare end_terms)
  and apart = start_literal - end_literal in
  match Hashtbl.find_opt proved pair with
  | Some least when apart >= least -> true
  | _ ->
      let holds = prove start e in
      if holds then Hashtbl.replace proved pair apart;
      holds

(* Whether a start is no earlier than an end, None when it is not known: by their literal difference, else by
   the prover. *)
let no_earlier (cells : t) (start : idx) (e : idx) : bool option =
  match difference start e with
  | Some d -> Some (d >= 0)
  | None -> if after_by_forms cells.proved (fun a b -> Sysc_prove.geq a b) start e then Some true else None

let ends_at (table : table) (name : string) (cell : int) : ends =
  Option.value ~default:{ of_writes = []; of_reads = [] } (Hashtbl.find_opt table (name, cell))

(* [what], an operation at each of [starts] on [range], against the operations before it. An [approximate] range
   (a call's) gives no violation. *)
let check (cells : t) ~(approximate : bool) (what : string) (starts : idx list) (range : Accessed_cells.t) :
    unit =
  let { Accessed_cells.name; first; past; written } = range in
  if past - first > longest_range then Order_report.not_compared ()
  else
    (* the cells of a range mostly hold the same ends: one comparison per start and end *)
    let compared : (idx * idx * bool option) list ref = ref [] in
    let no_earlier start e =
      match List.find_opt (fun (start', e', _) -> start' == start && e' == e) !compared with
      | Some (_, _, known) -> known
      | None ->
          let known = no_earlier cells start e in
          compared := (start, e, known) :: !compared;
          known
    in
    let against ~exact cell e start =
      match no_earlier start e with
      | Some true -> Order_report.in_order ()
      | Some false when exact && not approximate ->
          Order_report.violation
            (Printf.sprintf "%s: `%s` starts before an earlier operation on %s[%d] ends (at %s, end %s)"
               cells.unit_name what name cell
               (pp (fold start))
               (pp (fold e)))
      | Some false | None -> Order_report.not_compared ()
    in
    let against_table ~exact table cell =
      let ends = ends_at table name cell in
      List.iter
        (fun e -> List.iter (against ~exact cell e) starts)
        (if written then ends.of_writes @ ends.of_reads else ends.of_writes)
    in
    for cell = first to past - 1 do
      against_table ~exact:true cells.exact cell;
      against_table ~exact:false cells.approximate cell
    done

(* [e] among the latest ends. *)
let add_end (ends : idx list) (e : idx) : idx list =
  let no_earlier x y = match difference x y with Some d -> d >= 0 | None -> false in
  if List.exists (fun x -> no_earlier x e) ends then ends
  else e :: List.filter (fun x -> not (no_earlier e x)) ends

(* An operation on [range] ends at [e]. *)
let record (cells : t) ~(approximate : bool) (e : idx) (range : Accessed_cells.t) : unit =
  let { Accessed_cells.name; first; past; written } = range in
  let table = if approximate then cells.approximate else cells.exact in
  if past - first <= longest_range then
    for cell = first to past - 1 do
      let ends = ends_at table name cell in
      Hashtbl.replace table (name, cell)
        (if written then { ends with of_writes = add_end ends.of_writes e }
         else { ends with of_reads = add_end ends.of_reads e })
    done
