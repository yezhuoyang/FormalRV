(* The timed events of one .prog unit. *)

open Formalrv_compile
open Gexpr
open Event_index

type event = { gate : string; quantum : int array; reads : int array; writes : int array; service : int }

type options = {
  unknown_tables : string list;
  (* Only exact X/H/CX/CCX bodies with decided predicates. *)
  unitary_only : bool;
  event_limit : int;
  (* Service index of a gate within the active gadget stack; 0 is ideal. *)
  classify : stack:string list -> string -> int;
}

let unitary_options =
  { unknown_tables = []; unitary_only = true; event_limit = 2_000_000; classify = (fun ~stack:_ _ -> 0) }

type extraction = {
  events : event array;
  calls : int;
  invocations : (string * int) list;
  envelopes : int;
  guarded_events : int;
  relative_records : bool;
}

(* [globals]: the program's declared parameters at the input, visible in every
   frame below its formals (a gadget may read `params` it does not take). *)
(* [cells]: the table of the unit's moved source cells. [probe]: a guard with
   an empty body is one zero-time event on no wire that reads the guard's
   records (the records a unit cut out from under that guard waits for). *)
(* [wide_parity]: a parity guard over more than this many records reads
   prog_all_records instead of each, under the rule of ppm_extract: a record
   written before it in the unit is read by it as well, and a record written
   after it in the unit is refused. *)
let extract ?(globals = []) ?cells ?(probe = false) ?(wide_parity = max_int) options ~arrays
    (file : Prog.prog_file) ~gadget ~arguments =
  let declarations = Hashtbl.create 64 in
  List.iter
    (fun (g : Prog.gadget_decl) ->
      if Hashtbl.mem declarations g.dname then refuse "duplicate source gadget: %s" g.dname;
      Hashtbl.add declarations g.dname g)
    file.fgadgets;
  let unknown = options.unknown_tables in
  (* Only an undecided predicate may consume an unavailable value. *)
  let value env e =
    try symbolic ~arrays ~unknown env e
    with Withheld x -> refuse "unavailable input %s determines a source operand, bound or record" x
  in
  let plain env what e = natural what (value env e) in
  let events = ref []
  and count = ref 0
  and calls = ref 0
  and envelopes = ref 0
  and guarded = ref 0
  and records = ref None in
  let invocations = Hashtbl.create 16 in
  let wide_read = ref false and written = Hashtbl.create 64 and written_list = ref [] in
  let wide_cache = ref ([||], -1, [||]) in
  (* A record index beyond the machine integers only names a record: every such
     record is merged into one, which adds dependencies and removes none. *)
  let record env e =
    match value env e with
    | exception Gexpr.Refused m when beyond_machine m -> merged_record
    | v -> (
        (match !records with
        | None -> records := Some v.origin
        | Some origin when origin <> v.origin -> refuse "macro mixes origin-relative and absolute records"
        | Some _ -> ());
        match moved_cell cells (fun () -> Printf.sprintf "a record index (%s)" (Gexpr.pp e)) v with
        | Some k -> prog_moved_base + k
        | None ->
            (* under `walk wide-parities` the sentinel's index names no record of the program *)
            if wide_parity < max_int && v.base = prog_all_records then
              refuse "a record index is the wide-parity sentinel's (%d)" prog_all_records;
            v.base)
  in
  let nonunitary what =
    if options.unitary_only then refuse "unitary X/H/CX/CCX source required; found %s" what
  in
  let emit stack gate quantum reads writes =
    incr count;
    if !count > options.event_limit then refuse "event limit exceeded";
    if List.exists (fun q -> q < 0) quantum then refuse "negative operand";
    if List.length (List.sort_uniq compare quantum) <> List.length quantum then
      refuse "gate aliases its operands";
    if Array.length reads > 0 then incr guarded;
    if !wide_read && Array.length writes > 0 then
      refuse "a program record written after a wide parity in one unit";
    (* the events of one guard body share their reads array, and so its extension *)
    let reads =
      if wide_parity = max_int then reads
      else begin
        let last, count, extended = !wide_cache in
        if last == reads && count = Hashtbl.length written then (
          wide_read := true;
          extended)
        else if Array.mem prog_all_records reads then begin
          let extended = Array.append reads (Array.of_list (List.rev !written_list)) in
          wide_cache := (reads, Hashtbl.length written, extended);
          wide_read := true;
          extended
        end
        else reads
      end
    in
    if wide_parity < max_int then
      Array.iter
        (fun r ->
          if not (Hashtbl.mem written r) then begin
            Hashtbl.add written r ();
            written_list := r :: !written_list
          end)
        writes;
    events :=
      { gate; quantum = Array.of_list quantum; reads; writes; service = options.classify ~stack gate }
      :: !events
  in
  let rec run fuel env mapping controls reads stack p =
    let wire e = mapping (plain env "quantum operand" e) in
    let emit gate quantum writes = emit stack gate quantum reads writes in
    match p with
    | Prog.CSkip -> if probe && Array.length reads > 0 then emit "guard" [] [||]
    | CX_ q -> (
        match controls with
        | [] -> emit "X" [ wire q ] [||]
        | [ c ] -> emit "CX" [ c; wire q ] [||]
        | [ c; d ] -> emit "CCX" [ c; d; wire q ] [||]
        | _ -> refuse "multiply controlled X has no service contract")
    | CH q ->
        if controls <> [] then refuse "controlled H has no service contract";
        emit "H" [ wire q ] [||]
    | CCXg (a, b) -> (
        match controls with
        | [] -> emit "CX" [ wire a; wire b ] [||]
        | [ c ] -> emit "CCX" [ c; wire a; wire b ] [||]
        | _ -> refuse "multiply controlled CX has no service contract")
    | CCCX (a, b, c) ->
        if controls <> [] then refuse "controlled Toffoli has no service contract";
        emit "CCX" [ wire a; wire b; wire c ] [||]
    | CRz (q, k) -> (
        nonunitary "a rotation";
        let pauli = plain env "rotation exponent" k = 0 in
        match controls with
        | [] -> emit "Rz" [ wire q ] [||]
        | [ c ] -> emit (if pauli then "CZ" else "CRz") [ c; wire q ] [||]
        | _ -> refuse "multiply controlled rotation has no service contract")
    | CCtrl (c, b) ->
        nonunitary "a quantum control";
        run fuel env mapping (controls @ [ wire c ]) reads stack b
    | CSeq (a, b) ->
        run fuel env mapping controls reads stack a;
        run fuel env mapping controls reads stack b
    | CForRange (v, lo, hi, b) | CForRangeH (v, lo, hi, b) ->
        let lo = plain env "loop bound" lo and hi = plain env "loop bound" hi in
        for i = lo to hi - 1 do
          run fuel ((v, Known (const i)) :: List.remove_assoc v env) mapping controls reads stack b
        done
    | CForRangeDown (v, hi, b) ->
        for i = plain env "loop bound" hi - 1 downto 0 do
          run fuel ((v, Known (const i)) :: List.remove_assoc v env) mapping controls reads stack b
        done
    | CIte (c, a, b) -> (
        match decide ~arrays ~unknown env c with
        | true -> run fuel env mapping controls reads stack a
        | false -> run fuel env mapping controls reads stack b
        | exception Withheld name ->
            if options.unitary_only then refuse "undecided source predicate on %s" name;
            incr envelopes;
            run fuel env mapping controls reads stack a;
            run fuel env mapping controls reads stack b)
    | CEmbed (offset, b) ->
        let offset = plain env "embedding offset" offset in
        run fuel env (fun q -> mapping (checked_add q offset)) controls reads stack b
    | CMeasure (q, destination) ->
        nonunitary "a measurement";
        if controls <> [] then refuse "quantum-controlled measurement has no service contract";
        emit "M" [ wire q ] [| record env destination |]
    | CCif (site, b) ->
        nonunitary "a record guard";
        run fuel env mapping controls (Array.append reads [| record env site |]) stack b
    | CCifPar (binder, n, site, _, b) ->
        nonunitary "a parity guard";
        (* Every addressed record is read, whatever the classical mask selects. *)
        let n = plain env "parity count" n in
        let sites =
          if n > wide_parity then [| prog_all_records |]
          else Array.init n (fun i -> record ((binder, Known (const i)) :: env) site)
        in
        run fuel env mapping controls (Array.append reads sites) stack b
    | CCall (raw, args, placement) ->
        if controls <> [] then refuse "quantum-controlled call has no service contract";
        let values = List.map (fun a -> known_or_hidden ~arrays ~unknown env a) args in
        let placed =
          match placement with
          | Prog.MGen expression ->
              fun q -> plain ((Prog.idx_var, Known (const q)) :: env) "placement" expression
          | MTable entries ->
              let entries = Array.of_list (List.map (plain env "placement") entries) in
              fun q -> if q < 0 || q >= Array.length entries then refuse "placement index" else entries.(q)
        in
        invoke (fuel - 1) (fun q -> mapping (placed q)) reads stack raw values
  and invoke fuel mapping reads stack raw values =
    if fuel <= 0 then refuse "recursive source macro or excessive call depth";
    incr calls;
    let name = Prog.callee_of raw in
    Hashtbl.replace invocations name (1 + Option.value ~default:0 (Hashtbl.find_opt invocations name));
    let declaration =
      match Hashtbl.find_opt declarations name with
      | Some g -> g
      | None -> refuse "unknown source gadget: %s" name
    in
    if List.length values <> List.length declaration.dparams then refuse "call arity: %s" name;
    let body =
      if Prog.is_reversed raw then begin
        if Reversal.measures declaration.dbody then refuse "unsupported reversed source: %s" name;
        Reversal.reverse_circ declaration.dbody
      end
      else declaration.dbody
    in
    (* A gadget's `c[k]` parses as `#recBase + k`; production elaboration drops
       that base inside gadgets (Progc.drop_rec_base), so it is zero here. *)
    run fuel
      (((Prog.rec_base_var, Known (const 0)) :: List.combine declaration.dparams values) @ globals)
      mapping [] reads (name :: stack) body
  in
  let origins = List.length (List.filter (( = ) Record_origin) arguments) in
  if origins > 1 then refuse "more than one record origin";
  invoke 128 (fun q -> q) [||] [] gadget (List.map argument_slot arguments);
  {
    events = Array.of_list (List.rev !events);
    calls = !calls;
    invocations = Hashtbl.fold (fun k v acc -> (k, v) :: acc) invocations [] |> List.sort compare;
    envelopes = !envelopes;
    guarded_events = !guarded;
    relative_records = !records = Some true;
  }
