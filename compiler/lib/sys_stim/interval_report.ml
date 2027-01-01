(* `sys_stim census LISTING.sysprog`: for each round gadget, the intervals at which the listing calls it again on the
   same block, as JSON ([Context_census]). *)

let options = [ "--units" ]
let quoted = Json_text.quoted

let row (c : Context_census.context) =
  let interval, idle =
    match (c.interval, c.span_ns) with
    | Every n, Some span -> (string_of_int n, string_of_int (n - span))
    | Every n, None -> (string_of_int n, "null")
    | Symbolic e, _ -> (quoted e, "null")
    | Single, _ -> ("null", "null")
  in
  Json_text.Spaced.record
    [
      ("gadget", quoted c.gadget);
      ("span_ns", Json_text.option string_of_int c.span_ns);
      ("interval_ns", interval);
      ("idle_ns", idle);
      ("caller", quoted c.caller);
      ("sites", string_of_int c.sites);
    ]

let run (given : Command_line.t) =
  let listing = Command_line.source given ~suffix:".sysprog" in
  let raw = Artifact_io.read_file listing in
  let file = (Sys_text_input.parse raw).file in
  let units =
    match Command_line.value given "--units" with
    | Some names -> fun name -> List.mem name (String.split_on_char ',' names)
    | None -> Expand_env.is_round_helper
  in
  let contexts = Context_census.census ~env:file.witness file ~raw ~units in
  let lines items = String.concat ",\n" (List.map (( ^ ) "    ") items) in
  let worst = List.map (fun (g, n) -> Printf.sprintf "%s: %d" (quoted g) n) (Context_census.worst contexts) in
  Printf.printf
    "{\n\
    \  \"listing\": %s,\n\
    \  \"listing_md5\": %s,\n\
    \  \"contexts\": [\n\
     %s\n\
    \  ],\n\
    \  \"worst_interval_ns\": {\n\
     %s\n\
    \  }\n\
     }\n"
    (quoted listing)
    (quoted (Digest.to_hex (Digest.string raw)))
    (lines (List.map row contexts))
    (lines worst)
