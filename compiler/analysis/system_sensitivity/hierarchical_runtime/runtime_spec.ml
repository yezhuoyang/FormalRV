(* Written runtime specifications and the service durations they rest on.

   A `.runtime` file is the written runtime specification of one program stage:

     runtime <label>
     layer prog | qppm | qec
     program <stage path>
     inputs <inputs path>
     services <services path, relative to this file>
     bound <exact ns> ns

   and how the stage is planned, which is the paper's and never in the tool:

     paper <id>                    the paper's name in reports (default: its Audit folder)
     source <source .prog path>    the source program whose Toffolis every layer must cover
                                   (required for prog and qec stages)
     timed <macro> [<service>]     a source macro run as one unit at every layer; at the prog
                                   layer its Toffolis take <service> (required there)
     reserve <table>               an input table whose every entry is reserved both ways
     specialize <file>             `--specialize name=value` options that fix inputs

   Its meaning (Lean: FormalRV.Resource.Runtime.longestPath) is that the
   longest path of the stage's dependency graph at the inputs, every primitive
   priced by the services, times the tick, is at most the bound. The planning
   lines change how the stage is cut into units, never its graph (a unit may
   be any part of the program; Lean: depsOK_append_frontier).

   A `.services` file states the layer's assumptions, never computed from the
   bound: the running time of each primitive.

     services <label>
     tick <exact ns> ns
     service <name> <exact ns> ns
     assumption <name> source <citation> text <the rest of the line>

   Finite limits (concurrency caps, factories, batches) are System
   assumptions and are not part of this grammar. Every quantity is an exact
   rational in nanoseconds; a negative or missing value, another unit, a
   duplicate name or a duration that is not a whole number of ticks is refused. *)

let fail fmt = Printf.ksprintf (fun s -> invalid_arg ("runtime spec: " ^ s)) fmt

type service = { sname : string; duration_ns : Q.t }
type assumption = { aname : string; source : string; text : string }
type services = { label : string; tick_ns : Q.t; services : service list; assumptions : assumption list }
type layer = Prog | Qppm | Qec
type spec = {
  rlabel : string; layer : layer; program : string; inputs : string;
  services_path : string; bound_ns : Q.t;
  paper : string option; source : string option;
  timed : (string * string option) list;  (* macro, the prog layer's service *)
  reserve : string list; specialize : string list;
}

let lines text =
  String.split_on_char '\n' (String.concat "" (String.split_on_char '\r' text))
  |> List.map String.trim |> List.filter (( <> ) "")

let words s = List.filter (( <> ) "") (String.split_on_char ' ' s)

let exact_ns what = function
  | [ v; "ns" ] ->
      let q = try Q.of_string v with _ -> fail "%s: not an exact number: %s" what v in
      if not (Q.is_real q) || Q.sign q < 0 then fail "%s: negative or undefined: %s" what v;
      q
  | [ _; u ] -> fail "%s: unit %s is not ns" what u
  | _ -> fail "%s: expected `<value> ns`" what

let parse_services text =
  let label = ref None and tick = ref None and services = ref [] and assumptions = ref [] in
  List.iter (fun line ->
    match words line with
    | [ "services"; l ] -> if !label <> None then fail "duplicate services header"; label := Some l
    | "tick" :: rest ->
        if !tick <> None then fail "duplicate tick";
        let t = exact_ns "tick" rest in
        if Q.sign t <= 0 then fail "tick must be positive";
        tick := Some t
    | [ "service"; name; v; "ns" ] ->
        if List.exists (fun s -> s.sname = name) !services then fail "duplicate service %s" name;
        services := !services @ [ { sname = name; duration_ns = exact_ns ("service " ^ name) [ v; "ns" ] } ]
    | "service" :: name :: _ -> fail "service %s: expected `service <name> <value> ns`" name
    | "assumption" :: name :: "source" :: src :: "text" :: _ ->
        let i = (try Str.search_forward (Str.regexp_string " text ") line 0 with Not_found -> fail "assumption %s" name) in
        if List.exists (fun a -> a.aname = name) !assumptions then fail "duplicate assumption %s" name;
        assumptions := !assumptions @ [ { aname = name; source = src; text = String.sub line (i + 6) (String.length line - i - 6) } ]
    | w :: _ -> fail "unknown services line: %s" w
    | [] -> ()) (lines text);
  let label = match !label with Some l -> l | None -> fail "missing services header" in
  let tick_ns = match !tick with Some t -> t | None -> fail "missing tick" in
  if !services = [] then fail "no services";
  List.iter (fun s ->
    let t = Q.div s.duration_ns tick_ns in
    if not (Z.equal (Q.den t) Z.one) then fail "service %s: %s ns is not a whole number of %s-ns ticks"
      s.sname (Q.to_string s.duration_ns) (Q.to_string tick_ns)) !services;
  { label; tick_ns; services = !services; assumptions = !assumptions }

let parse_spec text =
  let get key = List.filter_map (fun l -> match words l with k :: rest when k = key -> Some rest | _ -> None) (lines text) in
  let one key = match get key with
    | [ [ v ] ] -> v
    | [] -> fail "missing %s" key
    | [ _ ] -> fail "%s takes one value" key
    | _ -> fail "duplicate %s" key in
  List.iter (fun l -> match words l with
    | k :: _ when List.mem k [ "runtime"; "layer"; "program"; "inputs"; "services"; "bound";
        "paper"; "source"; "timed"; "reserve"; "specialize" ] -> ()
    | k :: _ -> fail "unknown runtime-spec line: %s" k
    | [] -> ()) (lines text);
  let optional key = match get key with
    | [] -> None | [ [ v ] ] -> Some v | [ _ ] -> fail "%s takes one value" key | _ -> fail "duplicate %s" key in
  let each key = List.map (function [ v ] -> v | _ -> fail "%s takes one value" key) (get key) in
  let timed = List.map (function
    | [ m ] -> m, None
    | [ m; service ] -> m, Some service
    | _ -> fail "timed takes a macro and an optional service") (get "timed") in
  let rec duplicate = function a :: rest -> List.mem a rest || duplicate rest | [] -> false in
  if duplicate (List.map fst timed) then fail "a macro is timed twice";
  let reserve = each "reserve" in
  if duplicate reserve then fail "a table is reserved twice";
  let layer = match one "layer" with
    | "prog" -> Prog | "qppm" -> Qppm | "qec" -> Qec
    | l -> fail "unknown layer %s" l in
  let bound_ns = match get "bound" with
    | [ v ] -> exact_ns "bound" v
    | [] -> fail "missing bound" | _ -> fail "duplicate bound" in
  { rlabel = one "runtime"; layer; program = one "program"; inputs = one "inputs";
    services_path = one "services"; bound_ns;
    paper = optional "paper"; source = optional "source"; timed; reserve; specialize = each "specialize" }

let ticks (s : services) what ns =
  let t = Q.div ns s.tick_ns in
  if not (Z.equal (Q.den t) Z.one) then fail "%s is not a whole number of ticks" what;
  Z.to_int (Q.num t)

let find (s : services) name =
  match List.find_opt (fun x -> x.sname = name) s.services with
  | Some x -> x | None -> fail "services %s declare no %s" s.label name

(* The Source_events service for a declared one: a duration, nothing else. *)
let event_service (s : services) name : Source_events.service =
  let x = find s name in
  { name; ticks = ticks s name x.duration_ns; capacity = None; ccz = false }
