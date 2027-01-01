(* `sys_stim fit STATS.csv`: rates and bounds from the samples that sinter collected, as JSON ([Ler_fit];
   docs/design/STIM_LER_EXPORT.md, section 7). *)

open Ler_fit

let options = [ "--confidence"; "--target-distance"; "--circuit-distance"; "--volume"; "--term"; "--premise" ]
let quoted = Json_text.quoted
let record = Json_text.Spaced.record
let number x = if Float.is_nan x then "null" else Printf.sprintf "%.6g" x
let context_text context = String.concat "," (List.map (fun (k, v) -> k ^ "=" ^ v) context)

(* NAME:VOLUME:KEY=VALUE,... *)
let term (text : string) : term =
  let refuse () = failwith (Printf.sprintf "`--term` takes NAME:VOLUME:KEY=VALUE,..., not `%s`" text) in
  let selector pair =
    match String.index_opt pair '=' with
    | Some i -> (String.sub pair 0 i, String.sub pair (i + 1) (String.length pair - i - 1))
    | None -> refuse ()
  in
  match String.split_on_char ':' text with
  | [ tname; volume; selectors ] -> (
      let selectors = List.filter (( <> ) "") (String.split_on_char ',' selectors) in
      match float_of_string_opt volume with
      | Some volume -> { tname; volume; select = List.map selector selectors }
      | None -> refuse ())
  | _ -> refuse ()

(* The law A / LAMBDA^((d+1)/2) of a paper, from `A,LAMBDA`. *)
let law (text : string) : int -> float =
  match List.map float_of_string_opt (String.split_on_char ',' text) with
  | [ Some a; Some lambda ] -> fun d -> a *. (lambda ** -.(float (d + 1) /. 2.))
  | _ -> failwith (Printf.sprintf "`--premise` takes A,LAMBDA, not `%s`" text)

let point (r : rated) =
  record
    [
      ("d", string_of_int r.pt.d);
      ("rounds", string_of_int r.pt.rounds);
      ("lam", number r.pt.lam);
      ("context", quoted (context_text (context r.pt)));
      ("shots", string_of_int r.pt.shots);
      ("errors", string_of_int r.pt.errors);
      ("eps", number r.eps);
      ("eps_upper", number r.eps_upper);
    ]

(* A fit, and what it says at the distance [target]. *)
let fit ~(target : int option) ~(law : (int -> float) option) (x : fitted) =
  let at_target d =
    let eps = x.fit.predict d in
    let premise p = [ ("premise_target", number p); ("eps_target_over_premise", number (eps /. p)) ] in
    [
      ("target", string_of_int d);
      ("eps_target", number eps);
      ("eps_target_upper_fit", number (x.fit_upper.predict d));
    ]
    @ Option.fold ~none:[] ~some:(fun law -> premise (law d)) law
  in
  record
    ([
       ("context", quoted (context_text x.ctx));
       ("lam", number x.at_lam);
       ("points", string_of_int x.fit.used);
       ("Lambda", number x.fit.lambda);
       ("A", number x.fit.prefactor);
       ("Lambda_upper_fit", number x.fit_upper.lambda);
     ]
    @ Option.fold ~none:[] ~some:at_target target)

(* For each context, the bound at the distance [d] with the exponent pinned to the circuit distance. *)
let pinned_bounds ~(circuit_distance : int) (d : int) (points : rated list) =
  let context_of r = context_text (context r.pt) in
  let bound name =
    let mine = List.filter (fun r -> context_of r = name && r.pt.d = d) points in
    match pinned_bound ~circuit_distance (List.map (fun r -> (r.pt.lam, r.eps, r.eps_upper)) mine) with
    | bound -> Some (name, bound)
    | exception Fit_error _ -> None
  in
  List.filter_map bound (List.sort_uniq compare (List.map context_of points))

let pinned d (name, (b : pinned)) =
  record
    [
      ("context", quoted name);
      ("distance", string_of_int d);
      ("t", string_of_int b.t);
      ("eps_bound", number b.bound);
      ("from_lam", number b.from_lambda);
      ("premise_holds_on_samples", string_of_bool b.monotone);
    ]

(* The location bound's term for one rate: VOLUME * eps. *)
let location_term volume (from, eps) =
  record [ ("from", quoted from); ("eps", number eps); ("L", number (volume *. eps)) ]

(* The location bound by context: one line for each `--term`, and their sum. *)
let context_terms (charged : charged list) =
  let line (c : charged) =
    record
      [
        ("term", quoted c.term.tname);
        ("volume", number c.term.volume);
        ("select", quoted (context_text c.term.select));
        ("from", quoted (context_text c.from));
        ("eps", number c.rate);
        ("eps_estimate", number c.rate_estimate);
        ("L", number c.l);
      ]
  in
  let total = List.fold_left (fun sum (c : charged) -> sum +. c.l) 0. charged in
  List.map line charged
  @ [ record [ ("term", quoted "total"); ("L", number total); ("exp_minus_L", number (exp (-.total))) ] ]

let run (given : Command_line.t) =
  let stats = Command_line.source given ~suffix:".csv" in
  let confidence = Option.value ~default:0.999 (Command_line.decimal given "--confidence") in
  let target = Command_line.number given "--target-distance" in
  let volume = Command_line.decimal given "--volume" in
  let terms = List.map term (Command_line.values given "--term") in
  let law = Option.map law (Command_line.value given "--premise") in
  let points = List.map (rate ~conf:confidence) (read_sinter_csv (Artifact_io.read_file stats)) in
  let fitted = fits points in
  let bounds =
    match (Command_line.number given "--circuit-distance", target) with
    | Some circuit_distance, Some d -> List.map (fun b -> (d, b)) (pinned_bounds ~circuit_distance d points)
    | _ -> []
  in
  let rates =
    List.concat_map
      (fun (x : fitted) ->
        let from = Printf.sprintf "distance fit, %s, lam %s" (context_text x.ctx) (number x.at_lam) in
        Option.to_list (Option.map (fun d -> (from, x.fit_upper.predict d)) target))
      fitted
    @ List.map (fun (_, (name, (b : pinned))) -> ("pinned bound, " ^ name, b.bound)) bounds
  in
  let charged =
    match (terms, target) with
    | [], _ -> []
    | _, None -> failwith "`--term` needs `--target-distance`"
    | _, Some target -> context_terms (List.map (charge ~target fitted) terms)
  in
  let block name rows =
    Printf.sprintf "  %s: [\n%s\n  ]" (quoted name) (String.concat ",\n" (List.map (( ^ ) "    ") rows))
  in
  Printf.printf "{\n  \"stats\": %s,\n  \"confidence\": %s,\n%s\n}\n" (quoted stats) (number confidence)
    (String.concat ",\n"
       [
         block "points" (List.map point points);
         block "distance_fits" (List.map (fit ~target ~law) fitted);
         block "pinned_bounds" (List.map (fun (d, b) -> pinned d b) bounds);
         block "location_terms"
           (Option.fold ~none:[] ~some:(fun v -> List.map (location_term v) rates) volume);
         block "context_terms" charged;
       ])
