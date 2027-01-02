(* `--spans`: faults for the span check (C6, `Declared_spans.c6_spans`): an operation or a call delayed by its unit's
   declared span, and a call of a self-recursive unit that passes its span plus one.  Each is refused. *)

open Formalrv_compile
open Gexpr
open Mutant_faults
open Mutant_session
module S = Sys_ast

let gadget session name = List.find_opt (fun (g : S.gadget) -> g.S.gname = name) session.file.S.gadgets

(* does the unit take its span as its last argument? *)
let takes_span session name =
  match gadget session name with
  | Some { S.gformals = _ :: _ as formals; _ } ->
      List.nth formals (List.length formals - 1) = Declared_spans.span_formal
  | _ -> false

let faults session (g : S.gadget) =
  List.concat
    (List.mapi
       (fun k node ->
         match node with
         | S.Op o ->
             [ ("operation delayed by the span", (k, S.Op { o with S.at = fold (Add (o.S.at, g.S.gspan)) })) ]
         | S.Call (n, args, at) ->
             let last = List.length args - 1 in
             ("call delayed by the span", (k, S.Call (n, args, fold (Add (at, g.S.gspan)))))
             ::
             (if takes_span session n then
                [
                  ( "recursive call passes its span + 1",
                    ( k,
                      S.Call (n, List.mapi (fun i a -> if i = last then fold (Add (a, Lit 1)) else a) args, at)
                    ) );
                ]
              else [])
         | _ -> [])
       (nodes_of g.S.gbody))

let run session =
  let gadgets = session.file.S.gadgets in
  let check gs names =
    let r = { Presence_bounds.span_proved = 0; span_not_compared = 0; span_open = [] } in
    Declared_spans.c6_spans
      ~dur:(Operation_durations.on_machine session.checked.Listing_report.lmachine)
      ~only:names ~program:session.file.S.body r gs;
    r
  in
  (* the scopes the clean listing leaves uncompared: a fault in one more of them escapes the check *)
  let uncompared = Hashtbl.create 16 in
  let clean names =
    match Hashtbl.find_opt uncompared names with
    | Some n -> n
    | None ->
        let n = (check gadgets names).Presence_bounds.span_not_compared in
        Hashtbl.replace uncompared names n;
        n
  in
  let open_spans gs names =
    let r = check gs names in
    if r.Presence_bounds.span_not_compared > clean names then
      "a scope not compared" :: r.Presence_bounds.span_open
    else r.Presence_bounds.span_open
  in
  let asked = List.filter (fun (g : S.gadget) -> wanted session g.S.gname) gadgets in
  match open_spans gadgets (List.map (fun (g : S.gadget) -> g.S.gname) asked) with
  | m :: _ ->
      Printf.printf "the clean listing has open spans (%s); controls skipped\n" m;
      false
  | [] ->
      Printf.printf "clean listing: every span proved\n";
      let tally = tally () in
      List.iter
        (fun (g : S.gadget) ->
          let faults = faults session g in
          List.iter
            (fun kind ->
              let here = List.filter_map (fun (what, at) -> if what = kind then Some at else None) faults in
              List.iter
                (fun (k, repl) ->
                  let mutant = with_body session g.S.gname (at_node k repl g.S.gbody) in
                  let verdict =
                    match open_spans mutant.S.gadgets [ g.S.gname ] with [] -> None | m :: _ -> Some m
                  in
                  count tally ~what:(Printf.sprintf "%s, node %d" g.S.gname k) ~kind verdict)
                (sample session.limit here))
            (List.sort_uniq compare (List.map fst faults)))
        asked;
      print_summary "span" tally;
      tally.accepted = 0
