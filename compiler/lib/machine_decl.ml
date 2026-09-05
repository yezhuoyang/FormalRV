(* ────────────────────────────────────────────────────────────────────────────
   machine_decl — THE AUTHORED MACHINE, READ AND NEVER INVENTED.

   ★★★ THE OWNER'S RULE: "You fill in the Machine And spec!  Compiler doesn't
     know."  Every latency in a `.sysprog` header used to be a LITERAL in
     `rules2.ml` — `"# cycle = 1000 ns"` and `factories=1` were typed into the
     emitter, so a reviewer reading a listing was reading the compiler's opinion
     of a machine, not the paper's.  This module reads a machine the SOURCE
     declares:

       machine cycle=1000 react=10000 factories=28 gate1q=25 gate2q=50 \
               measure=550 transit=1000 request_ancilla=250 \
               request_magic=135000 decode_syndrome=10000 pauli_frame_update=25

   ONE LINE, `key=value`, ALL VALUES IN NANOSECONDS except `factories`, which is
   a COUNT.  Exactly the shape `code ` and `witness ` already have, and exactly
   the field names `FormalRV/QParamSys/Parser.lean:520` (`SysHeader`) already
   parses off the three `#` lines.  Nothing here invents a name: the key set IS
   the header's key set.

   [!] EVERY FIELD IS OPTIONAL AND AN OMITTED FIELD IS NOT ZERO — it falls back
     to `Rules2.default_machine`, which is what keeps a `.prog` with no `machine`
     line byte-identical to what it compiles to today.  A field is either
     AUTHORED or DEFAULTED; it is never guessed from another field.

   [!!] AN UNKNOWN KEY IS A REFUSAL, NOT A SKIP.  `mesure=550` silently ignored
     would ship a listing at the default 550 while its source says something
     else, and the source is the thing a reviewer reads.  Same reasoning as the
     `.qppm` reader's strict top-level arm (`qppm_parse.ml:696`): a declaration
     that is dropped in silence is worse than one that is refused.
   ──────────────────────────────────────────────────────────────────────────── *)

exception Bad of string

let bad fmt = Printf.ksprintf (fun s -> raise (Bad s)) fmt

let trim = String.trim

let starts_with p s =
  String.length s >= String.length p && String.sub s 0 (String.length p) = p

(** THE KEY SET IS THE `.sysprog` HEADER'S KEY SET, and that is not a
    coincidence: `cycle`/`react`/`factories` are the two `# cycle` / `# schedule`
    lines, the remaining eight are the `# holds` line, in its own order.
    `d` IS DELIBERATELY ABSENT — it comes from the `code` line and already does
    (`rules2.ml` reads `code.Code.d`); declaring it twice is the drift
    `FormalRV/System/Machine.lean:403` (`ge2021_distance_matches_code`) exists to
    forbid. *)
(** THE SUPPLY HALF of the machine -- what the hardware HAS, as opposed to how long
    its operations take.  These reach the `machine { … }` block and nothing else: the R2
    clock never reads them, so they are carried verbatim and not folded into [machine]. *)
let supply_keys : string list =
  [ "qubits"; "decoders"; "bandwidth"; "routes"; "max_parallel_gates" ]

let keys : string list =
  [ "cycle"; "react"; "factories"
  ; "gate1q"; "gate2q"; "measure"; "transit"
  ; "request_ancilla"; "request_magic"; "decode_syndrome"; "pauli_frame_update" ]

(** Parse ONE `machine …` line into its `key=value` pairs.  Raises [Bad] on an
    unknown key, a missing `=`, a non-integer value or a repeated key. *)
let parse_line (line : string) : (string * int) list =
  let t = trim line in
  if not (starts_with "machine " t) then bad "not a `machine` line: `%s`" t;
  let body = String.sub t 8 (String.length t - 8) in
  let toks =
    String.split_on_char ',' body
    |> List.concat_map (String.split_on_char ' ')
    |> List.concat_map (String.split_on_char '\t')
    |> List.map trim
    |> List.filter (fun s -> s <> "")
  in
  if toks = [] then bad "`machine` declares nothing";
  let out =
    List.map
      (fun kv ->
        match String.index_opt kv '=' with
        | None -> bad "`machine`: expected `key=value`, got `%s`" kv
        | Some i ->
            let k = trim (String.sub kv 0 i)
            and v = trim (String.sub kv (i + 1) (String.length kv - i - 1)) in
            if not (List.mem k keys || List.mem k supply_keys) then
              bad "`machine`: unknown field `%s`.  The fields are: %s" k
                (String.concat " " keys);
            let n =
              match int_of_string_opt v with
              | Some n -> n
              | None -> bad "`machine`: `%s` is not an integer (field `%s`)" v k
            in
            if n < 0 then bad "`machine`: `%s` is negative (field `%s`)" v k;
            (k, n))
      toks
  in
  List.iter
    (fun (k, _) ->
      if List.length (List.filter (fun (k', _) -> k' = k) out) > 1 then
        bad "`machine`: field `%s` declared twice" k)
    out;
  out

(** THE DECLARATION AS IT SITS IN A FILE — the root `.prog`'s preamble carries it
    into the `.qppm`, and this reads it back out of the `.qppm` text.

    ⚠ TOP-LEVEL ONLY (column 0), because an indented `machine` inside a block is
      not a header line.  ⚠ AT MOST ONE: two would mean two answers to "what
      machine is this listing scheduled on", and picking either is inventing. *)
let of_lines (lines : string list) : (string * int) list option =
  let hits =
    List.filter
      (fun l ->
        let l = if l <> "" && l.[String.length l - 1] = '\r'
                then String.sub l 0 (String.length l - 1) else l in
        starts_with "machine " l)
      lines
  in
  match hits with
  | [] -> None
  | [ l ] -> Some (parse_line l)
  | _ -> bad "%d `machine` declarations; a listing is scheduled on ONE machine"
           (List.length hits)

let of_text (txt : string) : (string * int) list option =
  of_lines (String.split_on_char '\n' txt)

(** Pretty, for a driver that wants to SAY which machine it compiled against —
    a number nobody printed is a number nobody checked. *)
let pretty (kvs : (string * int) list) : string =
  String.concat " " (List.map (fun (k, v) -> Printf.sprintf "%s=%d" k v) kvs)
