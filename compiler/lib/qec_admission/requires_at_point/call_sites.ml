(* The call sites of the gadgets of a file, and the values that some formals of a gadget take over them.

   For a gadget whose calls cannot all be enumerated.  A clause reads a few formals.  Their values at a call are decided
   by the call site's arguments for them, which read some formals of the calling unit and some indices of the loops
   around the site; and so on up to the program, where only inputs are left.  So the set of their value tuples is
   computed from the callers' sets, and only the loops whose index an argument (or a needed loop's bound) reads are
   enumerated: a gadget called a billion times with its record and ancilla bases different every time still has few
   values of `(n, rv_database)`.

   The set is of the sites in the text, reached at the inputs or not, so it contains the values at the calls made: a
   clause true on the whole set holds at every call; one false somewhere in it is not thereby false at a call. *)

open Gexpr
open Qec_ast
open Point_values

type loop = { var : string; lo : idx; hi : idx }

type site = {
  caller : string;
  args : (string * idx) list; (* the callee's scalar formals *)
  loops : loop list; (* around the call, innermost first *)
}

type t = {
  point : Point_values.t;
  file : qec_file;
  sites : (string, site list) Hashtbl.t;
  memo : (string * string list, locals list option) Hashtbl.t; (* of [values] *)
}

let of_gadget (t : t) (gadget : string) : site list =
  Option.value ~default:[] (Hashtbl.find_opt t.sites gadget)

let of_file (point : Point_values.t) (file : qec_file) : t =
  let t = { point; file; sites = Hashtbl.create 64; memo = Hashtbl.create 64 } in
  let rec collect caller loops = function
    | Skip | Stmt _ -> ()
    | Seq (a, b) ->
        collect caller loops a;
        collect caller loops b
    | ForRange (var, lo, hi, b) -> collect caller ({ var; lo; hi } :: loops) b
    | Guard (_, b) -> collect caller loops b
    | Call (n, args) ->
        Option.iter
          (fun g ->
            let args = scalar_arguments g.gformals args in
            Hashtbl.replace t.sites n ({ caller; args; loops } :: of_gadget t n))
          (find_gadget file n)
  in
  List.iter (fun g -> collect g.gname [] g.gbody) file.gadgets;
  collect "program" [] file.body;
  t

(* The names that the arguments [read] and the bounds of the loops around them read, and the loops, outermost first,
   each with whether it has to be enumerated.  Every loop around the site has to run a trip for the call to be made, so
   the bounds of every loop are read; a loop whose index is read, by an argument or by the bounds of a loop inside it,
   is enumerated, the others are only tested for a trip. *)
let needed_loops (loops : loop list) (read : string list) : string list * (loop * bool) list =
  List.fold_left
    (fun (needed, outer) l ->
      (Sysc_ir.expr_vars l.lo @ Sysc_ir.expr_vars l.hi @ needed, (l, List.mem l.var needed) :: outer))
    (read, []) loops

exception Not_decided

let rec each_trip_around point loops locals (f : locals -> unit) : unit =
  match loops with
  | [] -> f locals
  | ({ var; lo; hi }, enumerate) :: inner ->
      let lo = eval point locals lo and hi = eval point locals hi in
      if enumerate then begin
        if each_trip point ~lo ~hi (fun i -> each_trip_around point inner ((var, i) :: locals) f) = None then
          raise Not_decided
      end
      else if Z.gt hi lo then each_trip_around point inner locals f

(* The value tuples of the formals [names] of [gadget] over its call sites; no tuple when it has none.  None: not
   decided (an argument that does not evaluate, a recursion, more tuples than the limit). *)
let rec values (t : t) (gadget : string) (names : string list) : locals list option =
  let names = List.sort_uniq compare names in
  if names = [] || find_gadget t.file gadget = None then Some [ [] ]
  else
    match Hashtbl.find_opt t.memo (gadget, names) with
    | Some known -> known
    | None ->
        Hashtbl.replace t.memo (gadget, names) None;
        (* a recursion is not decided *)
        let tuples : (locals, unit) Hashtbl.t = Hashtbl.create 64 in
        let found =
          try
            List.iter (values_at_site t tuples names) (of_gadget t gadget);
            Some (Hashtbl.fold (fun tuple () acc -> tuple :: acc) tuples [])
          with Not_decided | Undecidable _ -> None
        in
        Hashtbl.replace t.memo (gadget, names) found;
        found

and values_at_site t tuples names (site : site) : unit =
  let argument f = match List.assoc_opt f site.args with Some a -> (f, a) | None -> raise Not_decided in
  let arguments = List.map argument names in
  let needed, loops =
    needed_loops site.loops (List.concat_map (fun (_, a) -> Sysc_ir.expr_vars a) arguments)
  in
  let of_caller =
    match find_gadget t.file site.caller with
    | None -> []
    | Some g ->
        let formals = Qec_call_arguments.scalar_names g.gformals in
        List.filter
          (fun v -> List.mem v formals && not (List.exists (fun l -> l.var = v) site.loops))
          (List.sort_uniq compare needed)
  in
  let add locals =
    let tuple = List.map (fun (f, a) -> (f, eval t.point locals a)) arguments in
    if not (Hashtbl.mem tuples tuple) then begin
      if Hashtbl.length tuples >= t.point.limit then raise Not_decided;
      Hashtbl.replace tuples tuple ()
    end
  in
  match values t site.caller of_caller with
  | None -> raise Not_decided
  | Some callers -> List.iter (fun locals -> each_trip_around t.point loops locals add) callers
