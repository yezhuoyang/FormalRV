(* The `requires` of every unit of a `.qec`, decided at one concrete point.

   Each conjunct is decided by the first of these ways that decides it:

   - a conjunct over the program's parameters and tables is evaluated once ([Clause_at_point]);
   - one that mentions the gadget's formals is evaluated at every call of the gadget that the program makes at the
     point ([Calls_at_point]); with no call it holds vacuously, and the note says so;
   - when not every call could be enumerated, it is evaluated on the values that its formals take over the call sites
     in the text ([Call_sites]): true on all of them, it holds;
   - what is still open is proved at every call site, from the calling units' preconditions ([Call_site_proofs]).  Such
     a proof counts only when those preconditions are established ([established]). *)

open Clause_at_point

type conjunct = {
  text : string;
  verdict : verdict;
  rests_on : string list; (* the calling units on whose preconditions a proof at call sites rests *)
}

(* [stated]: the conjuncts as written, none for a unit without a `requires`; one of them may be several clauses *)
type unit_report = { name : string; stated : int; conjuncts : conjunct list }
type t = { point : Point_values.t; file : Qec_ast.qec_file; calls : Calls_at_point.t; sites : Call_sites.t }

let start (point : Point_values.t) (file : Qec_ast.qec_file) : t =
  let calls = Calls_at_point.of_program point file in
  { point; file; calls; sites = Call_sites.of_file point file }

let count n what = Printf.sprintf "%d %s%s" n what (if n = 1 then "" else "s")
let note_of = function Holds m | Fails m | Unknown m -> m

(* the scalar formals of the unit that a clause mentions *)
let formals_read (formals : string list) (c : Requires.clause) : string list =
  let read =
    List.concat_map atom_vars (c.premise @ c.disj)
    @ List.concat_map (fun (_, bound) -> Sysc_ir.expr_vars bound) c.qvars
  in
  List.filter (fun v -> List.mem v formals && not (List.mem_assoc v c.qvars)) (List.sort_uniq compare read)

(* ---- One clause, by each way.  [Unknown] leaves it to the next. *)

let verdicts (t : t) (c : Requires.clause) (at : Point_values.locals list) :
    (Point_values.locals * verdict) list =
  let points = ref 0 in
  List.map (fun locals -> (locals, verdict t.point ~points locals c)) at

(* over the call sites, where [why] not every call was enumerated *)
let over_sites (t : t) (gadget : string) (names : string list) (c : Requires.clause) (why : string) : verdict
    =
  match Call_sites.values t.sites gadget names with
  | None -> Unknown why
  | Some tuples -> (
      let values = Point_values.show in
      match
        List.find_opt (fun (_, v) -> match v with Holds _ -> false | _ -> true) (verdicts t c tuples)
      with
      | None ->
          Holds
            (Printf.sprintf "at the %s of (%s) over the call sites of `%s` (%s)"
               (count (List.length tuples) "value")
               (String.concat ", " names) gadget why)
      | Some (tuple, Fails m) ->
          Unknown
            (Printf.sprintf "false at %s, values of a call site: %s; that site may not be reached (%s)"
               (values (List.rev tuple))
               m why)
      | Some (tuple, v) ->
          Unknown
            (Printf.sprintf "at %s, values of a call site: %s (%s)" (values (List.rev tuple)) (note_of v) why)
      )

(* at every call that the program makes *)
let at_calls (t : t) (gadget : string) (names : string list) (c : Requires.clause) : verdict =
  let calls = List.map List.rev (Calls_at_point.calls t.calls gadget) in
  let verdicts = verdicts t c calls in
  let at locals m = Printf.sprintf "at the call %s(%s): %s" gadget (Point_values.show locals) m in
  let first p = List.find_opt (fun (_, v) -> p v) verdicts in
  match first (function Fails _ -> true | _ -> false) with
  | Some (locals, v) -> Fails (at locals (note_of v))
  | None -> (
      match Hashtbl.find_opt t.calls.unreached gadget with
      | Some why ->
          over_sites t gadget names c (Printf.sprintf "not every call of `%s` was enumerated: %s" gadget why)
      | None -> (
          match first (function Unknown _ -> true | _ -> false) with
          | Some (locals, v) -> Unknown (at locals (note_of v))
          | None when calls = [] ->
              Holds (Printf.sprintf "vacuous: `%s` is not called from the program at these inputs" gadget)
          | None ->
              Holds
                (Printf.sprintf "at the %s of `%s` from the program"
                   (count (List.length calls) "distinct call")
                   gadget)))

let decide (t : t) (unit_name : string) (formals : string list) (c : Requires.clause) : conjunct =
  let text = Requires.clause_text c in
  let evaluated =
    match formals_read formals c with
    | [] -> verdict t.point ~points:(ref 0) [] c
    | names -> at_calls t unit_name names c
  in
  match evaluated with
  | Holds _ | Fails _ -> { text; verdict = evaluated; rests_on = [] }
  | Unknown why -> (
      match Call_site_proofs.callers t.sites unit_name c with
      | None -> { text; verdict = evaluated; rests_on = [] }
      | Some callers ->
          let note =
            Printf.sprintf
              "proved at every call site of `%s` (%d) from the calling unit's own preconditions and the \
               ranges of the loops around the call; callers: %s (by evaluation: %s)"
              unit_name
              (List.length (Call_sites.of_gadget t.sites unit_name))
              (String.concat ", " callers) why
          in
          { text; verdict = Holds note; rests_on = callers })

(* ---- The units *)

let conjuncts (t : t) (unit_name : string) (formals : string list) (stated : string) : conjunct list =
  match Requires.parse_clause [] stated with
  | Some clauses -> List.map (decide t unit_name formals) clauses
  | None ->
      let why = "outside the clause language of Requires; the .qec reader drops this conjunct" in
      [ { text = stated; verdict = Unknown why; rests_on = [] } ]

(* Every gadget in the order of the file, then the program.  [text]: the file as written. *)
let units (point : Point_values.t) ~(text : string) (file : Qec_ast.qec_file) : unit_report list =
  let t = start point file in
  let lines = Requires_lines.read text in
  let unit_report name formals =
    let mine = List.filter_map (fun (n, requires) -> if n = name then Some requires else None) lines in
    let stated = List.map String.trim (List.concat_map (Requires.split_top Requires.conj) mine) in
    { name; stated = List.length stated; conjuncts = List.concat_map (conjuncts t name formals) stated }
  in
  let gadget (g : Qec_ast.gadget) = unit_report g.gname (Qec_call_arguments.scalar_names g.gformals) in
  let gadgets = List.map gadget file.gadgets in
  gadgets @ [ unit_report "program" [] ]

(* The units whose preconditions hold.

   A proof at call sites used the calling unit's preconditions.  It stands when every conjunct of every such caller
   holds, by evaluation or by a proof that stands in turn: the least set of units closed under that rule, starting from
   the units with no conjunct or with every conjunct evaluated true.  A proof that rests on a caller outside the set is
   not counted. *)
let established (units : unit_report list) : string list =
  let rec close known =
    let holds u (c : conjunct) =
      match c.verdict with
      | Holds _ -> List.for_all (fun caller -> caller = u.name || List.mem caller known) c.rests_on
      | Fails _ | Unknown _ -> false
    in
    let more =
      List.filter (fun u -> (not (List.mem u.name known)) && List.for_all (holds u) u.conjuncts) units
    in
    if more = [] then known else close (List.map (fun u -> u.name) more @ known)
  in
  close []
