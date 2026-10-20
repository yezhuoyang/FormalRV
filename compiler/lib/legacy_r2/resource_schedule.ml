(* Untrusted scheduling search. The emitted text still needs the independent VM and Lean
   certificate. This pass preserves named streams and retains whole-call exclusion.
   Unsupported symbolic/control regions are kept intact, never specialized to a witness. *)
open Gexpr
open Sys_ast

exception Unsupported of string
let refuse message = raise (Unsupported message)
(* An explicit materialization safety bound, independent of source tree depth.
   Local helpers are summarized once; their callers retain opaque call nodes. *)
let limit = 200000
let bound = max_int / 1000000
let checked n = if n < 0 || n > bound then refuse "arithmetic bound" else n
let add a b = checked (a + b)
let mul a b = if b <> 0 && a > bound / b then refuse "arithmetic bound" else a * b
let rec value env = function
  | Lit n -> checked n
  | Var v -> (match List.assoc_opt v env with Some n -> n | None -> refuse "symbolic extent")
  | Add (a,b) -> add (value env a) (value env b)
  | Sub (a,b) -> max 0 (value env a - value env b)
  | Mul (a,b) -> mul (value env a) (value env b)
  | Div (a,b) -> let b = value env b in if b = 0 then 0 else value env a / b
  | Mod (a,b) -> let a = value env a and b = value env b in if b = 0 then a else a mod b
  | Pow (a,b) ->
      let a = value env a and b = value env b in
      if b > 32 then refuse "power expansion";
      let rec go n x = if n = 0 then x else go (n-1) (mul x a) in go b 1
  | Arr _ | TableMax _ -> refuse "array expression"
  | Sum _ | IfLt _ | RecBand _ -> refuse "symbolic sum"
let unique xs = List.sort_uniq compare xs
let range lo hi =
  if hi < lo || hi - lo > limit then refuse "range expansion";
  List.init (hi-lo) (fun i -> lo+i)
let site_keys env fallback s =
  let lo = value env s.sidx in
  let hi = match s.shi with None -> add lo fallback | Some hi -> add (value env hi) 1 in
  List.map (fun i -> reg_pretty s.sreg ^ ":" ^ string_of_int i) (range lo hi)
let keys env fallback sites = List.concat_map (site_keys env fallback) sites
let records env bands = List.concat_map (fun b ->
  let lo = value env b.rbase in
  List.map (fun i -> creg_pretty b.rreg ^ ":" ^ string_of_int i)
    (range lo (add lo (value env b.rlen)))) bands
let substitute env o =
  let e x = Lit (value env x) in
  let s s = {s with sidx=e s.sidx; shi=Option.map e s.shi} in
  let b b = {b with rbase=e b.rbase; rlen=e b.rlen} in
  let kind = match o.kind with
    | RequestAncilla n -> RequestAncilla (e n)
    | ReleaseAncilla n -> ReleaseAncilla (e n)
    | DecodeSyndrome n -> DecodeSyndrome (e n)
    | DecodeSyndromeInput (n, input) -> DecodeSyndromeInput (e n, e input)
    | IdleExtract _ | PpmRotate _ -> refuse "opaque implementation"
    | k -> k in
  {kind; at=e o.at; sites=List.map s o.sites; work=List.map s o.work;
    consumes=List.map s o.consumes; reads=List.map b o.reads; writes=List.map b o.writes;
    stream=Option.map (map_stream e) o.stream}

(* gates, factories, decoders, classical bits/us, routing qubits/us, preparation qubits/us *)
type node = { body : prog; duration : int; streams : string list; quantum : string list;
  opens : string list; closes : string list; returns : string list; demand : int array;
  private_slots : int option; windows : (int * int * int array) list option;
  output_ports : (string * int) list option }
(* Only compiler-owned guarded regions expose relative service phases. Primitive
   operations and opaque gadget contracts reserve their full duration. Identity
   exclusion and private storage remain whole-region reservations in both cases. *)
let service_windows n = match n.windows with
  | Some windows -> windows
  | None -> if n.duration=0 then [] else [0,n.duration,n.demand]
let shift_windows start windows =
  List.map (fun (lo,hi,demand) -> add start lo,add start hi,demand) windows
(* Identity exclusion covers every private name, but capacity holds only the recursively
   summarized peak. Borrowed names already belong to the surrounding live allocation. *)
let memory_usage_count live_count active =
  let names,slots = List.fold_left (fun (names,slots) n -> match n.private_slots with
    | None -> names,slots
    | Some count -> add names (List.length n.opens), add slots count) (0,0) active in
  if names > live_count then refuse "private frame accounting";
  add (live_count - names) slots
let memory_usage live active = memory_usage_count (List.length live) active

let service_fields = ["gates"; "factories"; "decoders"; "classical_data_bandwidth";
  "qubit_routing_bandwidth"; "ancilla_bandwidth"]

(* Read authored reservations independently of implementation-derived peaks. Every explicit
   profile contains all six quantities with units; a called gadget must have a profile. *)
let read_profiles ?(return_counts=ref []) file =
  let names = ref [] in
  let lines = String.split_on_char '\n' (String.concat "\n" file.sblock)
    |> List.map (fun line -> String.trim (List.hd (String.split_on_char '#' line))) in
  let rec scan scope fields result = function
    | [] ->
        (match scope with None -> result
         | Some name -> Machine_decl.bad "gadget %s: unclosed resource contract" name)
    | line :: rest when String.starts_with ~prefix:"spec " line ->
        if scope <> None then Machine_decl.bad "resource contract missing before %s" line;
        if String.length line < 7 || not (String.ends_with ~suffix:":" line) then
          Machine_decl.bad "expected spec name: in %s" line;
        let name = String.sub line 5 (String.length line - 6) |> String.trim in
        if name = "" || String.exists (fun c -> List.mem c [' ';'\t';':';'{';'}']) name then
          Machine_decl.bad "invalid resource contract name in %s" line;
        if List.mem name !names then Machine_decl.bad "duplicate resource contract %s" name;
        names := name :: !names;
        scan (Some name) "" result rest
    | line :: rest -> (match scope with
      | None -> scan None "" result rest
      | Some name ->
          let fields = fields ^ " " ^ line in
          if not (String.contains line '}') then scan scope fields result rest else
          let result = if name = "factory" || name = "factory_ccz" || name = "factory_autoccz" || name = "maintenance" || name = "program" then result else
            let body = match String.index_opt fields '{', String.index_opt fields '}' with
              | Some first, Some last -> String.sub fields (first+1) (last-first-1)
              | _ -> Machine_decl.bad "gadget %s: malformed resource contract" name in
            let values = String.split_on_char ',' body |> List.filter_map (fun entry ->
              match String.split_on_char ':' entry with
              | [key; value] when List.mem (String.trim key) ("returned_ancilla_qubits" :: service_fields) ->
                  let key = String.trim key in
                  let dimension = if List.mem key ["gates";"factories";"decoders";"returned_ancilla_qubits"]
                    then "qubits" else key in
                  Some (key, System_contracts.resource_quantity dimension value)
              | _ -> None) |> Machine_decl.unique in
            if List.exists (fun (_, value) -> System_contracts.variables value <> []) values then result else
            let values = List.map (fun (key, expression) ->
              key, Resource_expr.eval (fun _ -> assert false) expression) values in
            let returned = Option.value ~default:0 (List.assoc_opt "returned_ancilla_qubits" values) in
            return_counts := (name,returned) :: !return_counts;
            let values = List.filter (fun (key,_) -> List.mem key service_fields) values in
            if values = [] then result else
              let profile = Array.of_list (List.map (fun key ->
                match List.assoc_opt key values with Some n -> n
                | None -> Machine_decl.bad "gadget %s: missing service reservation %s" name key)
                service_fields) in
              (name,profile)::result in
          scan None "" result rest) in
  scan None "" [] lines
let primitive hold factory o =
  let duration = checked (hold o.kind) in
  let fallback = match o.kind with
    | RequestAncilla n | ReleaseAncilla n -> value [] n | _ -> 1 in
  let quantum = keys [] fallback o.sites in
  let work = keys [] 1 o.work in
  let traffic = List.length (records [] (o.reads @ o.writes)) in
  let rate n = if n = 0 then 0 else if duration = 0 then refuse "zero service duration"
    else (add (mul n 1000) (duration-1)) / duration in
  let opens, closes = match o.kind with
    | RequestAncilla _ -> quantum @ work, []
    | ReleaseAncilla _ -> work, quantum
    | _ -> work, [] in
  let d = Array.make 6 0 in
  d.(3) <- (match o.kind with
    | DecodeSyndromeInput (_, input) ->
        let input = value [] input in
        if input = 0 then refuse "decoder input transfer must take positive time";
        (add (mul traffic 1000) (input-1)) / input
    (* Streamed only with a derived input; a decode printed non-streamed is charged its transfer. *)
    | DecodeSyndrome _ when Sys_ast.streamed_op o -> 0
    | _ -> rate traffic);
  d.(5) <- rate (List.length opens);
  (match o.kind with
   | Gate1q _ | Gate2q _ -> d.(0) <- 1
   | DecodeSyndrome _ | DecodeSyndromeInput _ -> d.(2) <- 1
   | Route -> d.(4) <- rate (List.length quantum)
   | RequestMagic _ ->
       let f = match factory with Some f -> f | None -> refuse "factory contract missing" in
       let field k = match List.assoc_opt k (Factory_decl.fields f) with
         | Some n -> n | None -> refuse "factory contract incomplete" in
       d.(1) <- 1; d.(0) <- field "gates"; d.(2) <- field "decoders";
       d.(3) <- add d.(3) (field "classical_data_bandwidth");
       d.(4) <- field "qubit_routing_bandwidth"
   | _ -> ());
  {body=Op o; duration; quantum=unique (quantum @ work);
   streams=unique (quantum @ work @ keys [] 1 o.consumes @ records [] (o.reads @ o.writes));
   opens; closes; returns=[]; demand=d; private_slots=None; windows=None; output_ports=None}

(* Flatten only sequence structure, using a work stack instead of recursive append.
   Loops and calls stay intact and retain their own scope/expansion checks. *)
let sequence_leaves p =
  let rec go pending acc = match pending with
    | [] -> List.rev acc
    | Seq(a,b)::tail -> go (a::b::tail) acc
    | p::tail -> go tail (p::acc) in
  go [p] []

(* A guarded scheduling node includes its mandatory selector transfers. Its
   internal relative times and single decision point move together. *)
let time body =
  let rec scan result = function
    | [] -> result
    | Op o::rest -> scan (min result (value [] o.at)) rest
    | Call(_,_,t)::rest -> scan (min result (value [] t)) rest
    | Seq(a,b)::rest -> scan result (a::b::rest)
    | (Guard(_,body) | GuardNot(_,body))::rest -> scan result (body::rest)
    | Skip::rest -> scan result rest
    | (ForRange _ | Case _)::_ -> refuse "unmaterialized scheduling node" in
  scan max_int [body]

type rebase_frame = Visit of prog | JoinSequence | JoinGuard of rec_band list | JoinGuardNot of rec_band list

let at target body =
  let origin=time body in
  if origin=max_int then refuse "untimed scheduling node";
  let stamp original =
    let original=value [] original in
    if original < origin then refuse "negative guarded relative time";
    Lit(add target (original-origin)) in
  let rec move pending built = match pending,built with
    | [],[result] -> result
    | Visit(Op o)::rest,_ -> move rest (Op {o with at=stamp o.at}::built)
    | Visit(Call(name,args,t))::rest,_ -> move rest (Call(name,args,stamp t)::built)
    | Visit(Seq(a,b))::rest,_ -> move (Visit a::Visit b::JoinSequence::rest) built
    | Visit(Guard(bands,body))::rest,_ -> move (Visit body::JoinGuard bands::rest) built
    | Visit(GuardNot(bands,body))::rest,_ -> move (Visit body::JoinGuardNot bands::rest) built
    | Visit Skip::rest,_ -> move rest (Skip::built)
    | Visit(ForRange _)::_,_ -> refuse "unmaterialized scheduling node"
    | JoinSequence::rest,right::left::built -> move rest (Seq(left,right)::built)
    | JoinGuard bands::rest,body::built -> move rest (Guard(bands,body)::built)
    | JoinGuardNot bands::rest,body::built -> move rest (GuardNot(bands,body)::built)
    | _ -> assert false in
  move [Visit body] []

(* Half-open service windows: aggregate all deltas at a time before sampling.
   Coalesce equal adjacent phases, so 100,000 consecutive identical instructions
   produce one phase instead of a 100,000-entry caller-side service calendar. *)
let combine_windows windows =
  let events = List.concat_map (fun (lo,hi,demand) ->
    if lo=hi || Array.for_all ((=) 0) demand then [] else
    [lo,1,demand;hi,-1,demand]) windows
    |> List.stable_sort (fun (a,_,_) (b,_,_) -> compare a b) in
  let current=Array.make 6 0 in
  let rec go result = function
    | [] -> List.rev result
    | (time,_,_)::_ as events ->
      let rec at_time = function
        | (t,sign,demand)::tail when t=time ->
          Array.iteri (fun i amount -> current.(i) <- current.(i) + sign*amount) demand;
          at_time tail
        | rest -> rest in
      let rest=at_time events in
      Array.iter (fun amount -> ignore(checked amount)) current;
      let result=match rest with
        | (finish,_,_)::_ when Array.exists ((<>) 0) current ->
          (match result with
           | (lo,hi,demand)::tail when hi=time && demand=current ->
             (lo,finish,demand)::tail
           | _ -> (time,finish,Array.copy current)::result)
        | _ -> result in
      go result rest in
  go [] events

let window_peaks windows =
  let peak=Array.make 6 0 in
  List.iter (fun (_,_,demand) ->
    Array.iteri (fun i amount -> peak.(i) <- max peak.(i) amount) demand) windows;
  peak
let node_windows nodes = List.concat_map (fun n ->
  shift_windows (time n.body) (service_windows n)) nodes
let service_peaks nodes = window_peaks (combine_windows (node_windows nodes))

let selector_node n = match n.body with
  | Op {kind=PauliFrameUpdate;sites=[];work=[];consumes=[];writes=[];_} -> true
  | _ -> false

(* Selector occurrences are traffic, not a set. In particular [a,b] and [b]
   require two transfers of b, even though dependency tracking deduplicates keys. *)
let take_selectors expected previous =
  let expected=List.sort compare expected in
  let rec included actual expected = match actual,expected with
    | [],_ -> true | _,[] -> false
    | a::aa,b::bb -> if a=b then included aa bb
      else if a>b then included actual bb else false in
  let rec take actual selected = function
    | n::rest when selector_node n ->
      let reads=match n.body with Op o -> records [] o.reads | _ -> assert false in
      let actual=List.sort compare (reads @ actual) in
      if actual=expected then n::selected,rest
      else if included actual expected then take actual (n::selected) rest
      else refuse "guard selector transfers do not match multiplicities"
    | _ -> refuse "guard needs adjacent explicit selector transfers" in
  take [] [] previous

(* A conditional scope may borrow its caller's qubits and use closed private
   storage. It cannot export a conditional allocation or release a borrowed port.
   Its worst-case local peak and service profile cover every syntactic branch. *)
let guarded_node bands selectors children =
  let control_end=List.fold_left (fun t n -> max t (add (time n.body) n.duration)) 0 selectors in
  if List.exists (fun n -> time n.body < control_end) children then
    refuse "guarded body starts before selector completion";
  let nodes=selectors @ children in
  let start=List.fold_left (fun t n -> min t (time n.body)) max_int nodes in
  let finish=List.fold_left (fun t n -> max t (add (time n.body) n.duration)) start nodes in
  let opens=unique (List.concat_map (fun n -> n.opens) nodes) in
  let live=ref [] and pending=ref [] and peak=ref 0 in
  let retire time =
    let completed,active=List.partition (fun (finish,_) -> finish <= time) !pending in
    List.iter (fun (_,n) -> live:=List.filter (fun key -> not(List.mem key n.returns)) !live)
      completed;
    pending:=active in
  if opens=[] then begin
    if List.exists (fun n -> n.closes <> []) nodes then
      refuse "guard cannot release a borrowed or absent qubit"
  end else List.iter (fun n ->
    retire (time n.body);
    if List.exists (fun key -> not(List.mem key !live)) n.closes then
      refuse "guard cannot release a borrowed or absent qubit";
    if List.exists (fun key -> List.mem key !live) n.opens then
      refuse "guard allocates an already live private qubit";
    live:=List.filter (fun key -> not(List.mem key n.closes)) !live @ n.opens;
    pending:=(add (time n.body) n.duration,n)::!pending;
    peak:=max !peak (memory_usage !live (List.map snd !pending)))
    (List.stable_sort (fun a b -> compare (time a.body) (time b.body)) nodes);
  retire finish;
  if !live <> [] then refuse "guard cannot export conditional private qubits";
  let windows=combine_windows(node_windows nodes) in
  let demand=window_peaks windows in
  let windows=List.map (fun (lo,hi,demand) -> lo-start,hi-start,demand) windows in
  {body=seq_all (List.map (fun n -> n.body) selectors @
      [Guard(bands,seq_all(List.map (fun n -> n.body) children))]);
   duration=finish-start;
   streams=unique(List.concat_map (fun n -> n.streams) nodes);
   quantum=unique(List.concat_map (fun n -> n.quantum) nodes);
   opens;closes=[];returns=opens;demand;private_slots=Some !peak;windows=Some windows;
   output_ports=None}

(* A local output contract carries measurement completion offsets in ns, relative
   to the gadget entry. A parent consumes child contracts, never child bodies.
   Imported syndrome inputs and conditional outputs need a richer interface and
   remain unsupported. The emitted body and independent proof must justify this
   inferred contract; scheduler metadata is not a trusted resource certificate. *)
let infer_output_ports hold nodes =
  try
    let produced=Hashtbl.create 16 in
    let write key ready =
      if Hashtbl.mem produced key then refuse "duplicate local syndrome output";
      Hashtbl.add produced key ready in
    let syndrome bands=records [] (List.filter
      (fun b -> creg_pretty b.rreg="syndrome") bands) in
    List.iter (fun n -> match n.body with
      | Op op ->
        (match op.kind with
         | Measure _ ->
             let ready=add (time n.body) (checked(hold op.kind)) in
             List.iter (fun key -> write key ready) (syndrome op.writes)
         | DecodeSyndrome _ | DecodeSyndromeInput _ -> List.iter (fun key ->
             match Hashtbl.find_opt produced key with
             | Some ready when ready <= time n.body -> ()
             | _ -> refuse "local decoder needs a ready syndrome input contract") (syndrome op.reads)
         | _ -> if syndrome op.writes<>[] then refuse "unsupported syndrome output producer")
      | Call _ ->
        (match n.output_ports with
         | Some ports -> List.iter (fun (key,ready) ->
             if ready < 0 || ready > n.duration then
               refuse "child syndrome output exceeds its call window";
             write key (add (time n.body) ready)) ports
         | None -> if List.exists (String.starts_with ~prefix:"syndrome:") n.streams then
             refuse "child needs a syndrome output contract")
      | _ -> if List.exists (String.starts_with ~prefix:"syndrome:") n.streams then
          refuse "conditional or repeated syndrome outputs need a local contract") nodes;
    Some(Hashtbl.fold (fun key ready result -> (key,ready)::result) produced []
      |> List.sort compare)
  with Unsupported _ -> None

let collect ?(profiles=[]) ?(transfers=[]) ?(envelopes=[]) ?(contracts=[])
    ?(budget=ref limit) hold factory gadgets stack env shift p =
  let contract name local = match List.find_opt
      (fun d -> d.System_contracts.name = name) contracts with
    | None -> None
    | Some declaration ->
        if List.exists (fun (_, expression) -> List.exists
          (fun name -> not (List.mem_assoc name local)) (System_contracts.variables expression))
          declaration.System_contracts.expressions then refuse "unbound resource parameter";
        Some (System_contracts.evaluate local declaration) in
  (* Cache only within this analysis: machine timing, factory contracts, gadget definitions,
     profiles and transfer declarations are fixed here. Actual scalar arguments (including
     physical register bases) are part of the key. A call's start time is not: the cached
     summary is relative to zero and reserves its entire declared window at every use. *)
  let summaries = Hashtbl.create (List.length gadgets) in
  let exported_bodies = Hashtbl.create (List.length gadgets) in
  let exported_body g = match Hashtbl.find_opt exported_bodies g.gname with
    | Some body -> body
    | None ->
        let body=Sys_ast.gadget_body_for_export ~gadgets g in
        Hashtbl.add exported_bodies g.gname body;
        body in
  let remaining_summaries = ref limit in
  let rec collect budget dependencies stack env shift p =
  (* Bound traversal before materializing nested loops, including empty loop bodies. A limit
     checked only after concatenation permits exponential allocation before it can refuse. *)
  if !budget <= 0 then refuse "node expansion";
  decr budget;
  let go = collect budget dependencies stack env shift in
  match p with
  | Skip -> []
  | Case _ -> refuse "case dispatch"
  | Op o ->
      let o = substitute env o in
      [primitive hold factory {o with at=Lit (add shift (value [] o.at))}]
  | Seq _ ->
      let rec sequence previous = function
        | [] -> List.rev previous
        | Guard(bands,body)::rest ->
          let bands=List.map (fun b -> {b with rbase=Lit(value env b.rbase);
            rlen=Lit(value env b.rlen)}) bands in
          if bands=[] then refuse "empty guard selector";
          let selectors,previous=take_selectors (records [] bands) previous in
          let children=go body in
          sequence (guarded_node bands selectors children :: previous) rest
        | next::rest -> sequence (List.rev_append (go next) previous) rest in
      sequence [] (sequence_leaves p)
  | Guard _ | GuardNot _ -> refuse "runtime guard"
  | ForRange (v,lo,hi,period,b) ->
      let lo = value env lo and hi = value env hi in
      if hi <= lo then [] else
      List.concat_map (fun i -> collect budget dependencies stack ((v,i)::env)
        (add shift (mul (i-lo) (value env period))) b) (range lo hi)
  | Call (name,args,at) ->
      if List.mem name stack then refuse "recursive call";
      let g = match List.find_opt (fun g -> g.gname = name) gadgets with
        | Some g -> g | None -> refuse "unresolved call" in
      let actuals = List.map (value env) args in
      if List.length actuals <> List.length g.gformals then refuse "call arity";
      let key = name, actuals in
      let summary, callees = match Hashtbl.find_opt summaries key with
      | Some cached -> cached
      | None ->
      if !remaining_summaries <= 0 then refuse "distinct gadget instance expansion";
      decr remaining_summaries;
      let local = List.combine g.gformals actuals in
      let authored = contract name local in
      let span = value local g.gspan in
      (* The entire optional scheduling attempt shares one materialization budget.
         A fresh budget per concrete callee permits limit-squared work when only
         frame bases differ. Cached summaries still cost only a call-site visit. *)
      let child_dependencies = ref [] in
      (* Summarize the same explicit frame addresses that the executable text contains.
         Raw R2 bodies use local-zero ancilla/record slots; ignoring the export rebasing
         aliases disjoint calls and can charge the wrong footprint at their consumers. *)
      let children = collect budget child_dependencies (name::stack) local 0
        (exported_body g) in
      let start n = time n.body in
      if List.exists (fun n -> add (start n) n.duration > span) children then
        refuse "callee exceeds declared span";
      let quantum = unique (List.concat_map (fun n -> n.quantum) children) in
      let opens = unique (List.concat_map (fun n -> n.opens) children) in
      (* Replay local allocation boundaries, including reallocation after release. Returned
         allocations remain live in the caller; only closed private identities are reclaimed. *)
      let private_live = Hashtbl.create 64 and private_count = ref 0 in
      let pending = ref [] and private_peak = ref 0 in
      (* Preserve the former list's multiplicities and remove-all behavior while
         making membership/removal independent of the live allocation width. *)
      let remove_private key = match Hashtbl.find_opt private_live key with
        | None -> ()
        | Some count -> private_count := !private_count-count; Hashtbl.remove private_live key in
      let retire time =
        let completed,active = List.partition (fun (finish,_) -> finish <= time) !pending in
        List.iter (fun (_,n) -> List.iter remove_private n.returns) completed;
        pending := active in
      List.iter (fun n ->
        retire (start n);
        if List.exists (fun key -> not (Hashtbl.mem private_live key)) n.closes then
          Machine_decl.bad "gadget %s: releases a borrowed or absent qubit" name;
        if List.exists (Hashtbl.mem private_live) n.opens then
          Machine_decl.bad "gadget %s: allocates an already live qubit" name;
        List.iter remove_private n.closes;
        List.iter (fun key ->
          Hashtbl.replace private_live key
            (1 + Option.value ~default:0 (Hashtbl.find_opt private_live key));
          incr private_count) n.opens;
        pending := (add (start n) n.duration,n) :: !pending;
        private_peak := max !private_peak (memory_usage_count !private_count (List.map snd !pending)))
        (List.stable_sort (fun a b -> compare (start a) (start b)) children);
      retire span;
      (match (match authored with
        | Some fields -> Some (List.assoc "qubits" fields, List.assoc "runtime" fields)
        | None -> List.assoc_opt name envelopes) with
       | None -> ()
       | Some (qubits, runtime) ->
           let finish = List.fold_left (fun t n -> max t (add (start n) n.duration)) 0 children in
           let opened = Hashtbl.create (List.length opens) in
           List.iter (fun key -> Hashtbl.replace opened key ()) opens;
           let borrowed = List.filter (fun key -> not (Hashtbl.mem opened key)) quantum in
           let peak = add (List.length borrowed) !private_peak in
           if finish > runtime then Machine_decl.bad
             "gadget %s: runtime contract %d ns is below implementation completion %d ns"
             name runtime finish;
           if peak > qubits then Machine_decl.bad
             "gadget %s: qubit contract %d is below implementation reservation %d"
             name qubits peak);
      let returned = unique (Hashtbl.fold (fun key _ keys -> key::keys) private_live []) in
      let declared = Option.value ~default:0 (match authored with
        | Some fields -> List.assoc_opt "returned_ancilla_qubits" fields
        | None -> List.assoc_opt name transfers) in
      if List.length returned <> declared then
        Machine_decl.bad "gadget %s: returns %d private qubits but declares %d"
          name (List.length returned) declared;
      let reclaimed = List.filter (fun key -> not (Hashtbl.mem private_live key)) opens in
      (* Conservative whole-window reservation; no caller peeks into a callee's idle gaps. *)
      let demand = service_peaks children in
      let demand = match (match authored with
        | Some fields -> Some (Array.of_list (List.map (fun key -> List.assoc key fields) service_fields))
        | None -> List.assoc_opt name profiles) with
        | None -> Machine_decl.bad "gadget %s: missing complete service reservation profile" name
        | Some declared ->
            Array.iteri (fun axis actual -> if actual > declared.(axis) then
              Machine_decl.bad "gadget %s: %s reservation %d is below implementation demand %d"
                name (List.nth service_fields axis) declared.(axis) actual) demand;
            declared in
      let summary = {body=Call(name,List.map (fun n -> Lit n) actuals, Lit 0);
        duration=span; quantum;
        streams=unique (List.concat_map (fun n -> n.streams) children);
        opens; closes=[]; returns=reclaimed; demand; private_slots=Some !private_peak;
        windows=None;output_ports=infer_output_ports hold children} in
      let cached = summary, unique (name :: !child_dependencies) in
      Hashtbl.add summaries key cached;
      cached in
      (* A summary established outside an ancestor must not hide recursion when reused under
         that ancestor, even if the nested invocation has different scalar arguments. *)
      if List.exists (fun callee -> List.mem callee stack) callees then refuse "recursive call";
      dependencies := unique (callees @ !dependencies);
      [{summary with body=Call(name,List.map (fun n -> Lit n) actuals,
         Lit (add shift (value env at)))}]
  in collect budget (ref []) stack env shift p

(* Derive every directly visible syndrome producer/decoder deadline. Opaque calls
   retain their internal timing. Returned syndrome summaries justify crossing a
   call boundary; unsupported imported or conditional outputs retain the source schedule. *)
let response_edges hold nodes =
  let rec opaque = function
    | Call _ -> true
    | Seq(a,b) -> opaque a || opaque b
    | Guard(_,body) | GuardNot(_,body) | ForRange(_,_,_,_,body) -> opaque body
    | Case(_,arms) -> List.exists (fun (_,b) -> opaque b) arms
    | Skip | Op _ -> false in
  let owners=Hashtbl.create (List.length nodes) in
  List.iteri (fun owner n -> List.iter (fun key ->
    if String.starts_with ~prefix:"syndrome:" key then
      Hashtbl.replace owners key (owner :: Option.value ~default:[]
        (Hashtbl.find_opt owners key))) (unique n.streams)) nodes;
  List.iteri (fun owner n -> if opaque n.body then List.iter (fun key ->
    if String.starts_with ~prefix:"syndrome:" key &&
        List.exists ((<>) owner) (Hashtbl.find owners key) &&
        not(match n.output_ports with
          | Some ports -> List.mem_assoc key ports | _ -> false) then
      refuse "syndrome response crossing an opaque call needs a port contract") n.streams) nodes;
  let syndrome bands = records [] (List.filter
    (fun b -> creg_pretty b.rreg = "syndrome") bands) in
  let events = List.mapi (fun owner n ->
    let origin = time n.body in
    let outputs = match n.output_ports with
      | Some ports when opaque n.body -> List.map (fun (key,ready) ->
          if ready > n.duration then refuse "syndrome output exceeds its call window";
          ({Decode_response.owner;relative_finish=ready;original_finish=add origin ready;
            writes=[key];reads=[]} : Decode_response.event)) ports
      | _ -> [] in
    let rec walk pending result = match pending with
      | [] -> List.rev result
      | Seq(a,b)::rest -> walk (a::b::rest) result
      | (Guard(_,body) | GuardNot(_,body))::rest -> walk (body::rest) result
      | Op o::rest ->
        let writes,reads = match o.kind with
          | Measure _ -> syndrome o.writes,[]
          | DecodeSyndrome _ | DecodeSyndromeInput _ -> [],syndrome o.reads
          | _ -> [],[] in
        if writes=[] && reads=[] then walk rest result else
        let original_finish=add (value [] o.at) (checked (hold o.kind)) in
        if original_finish < origin then refuse "negative response event offset";
        let event : Decode_response.event = {owner; original_finish;
          relative_finish=original_finish-origin;writes;reads} in
        walk rest (event::result)
      | (Skip | Call _)::rest -> walk rest result
      | (ForRange _ | Case _)::_ -> refuse "unmaterialized syndrome response region" in
    outputs @ walk [n.body] []) nodes |> List.concat in
  try Decode_response.infer events with Decode_response.Invalid message -> refuse message

let search ?(require_routes=false) ?response_hold supply data nodes mode =
  let a = Array.of_list nodes in
  let count = Array.length a in
  if count > limit then refuse "node expansion";
  let responses = Option.map (fun hold -> response_edges hold nodes) response_hold in
  (* Internal route capabilities are not exported by an opaque resource contract.
     A call conservatively retires every caller bundle meeting its full footprint.
     Disjoint bundles survive; a later caller gate needs a fresh caller-owned route
     whenever its previous bundle was retired. *)
  let opaque_boundaries =
    Array.exists (fun n -> match n.body with Op _ -> false | _ -> true) a in
  let last = Hashtbl.create count in
  let pred = Array.mapi (fun i n ->
    let deps = List.filter_map (Hashtbl.find_opt last) n.streams |> unique in
    List.iter (fun key -> Hashtbl.replace last key i) n.streams; deps) a in
  (* Routing authorizes a whole bundle. Moving even one member invalidates that
     entire bundle, including gates on its other members. Per-qubit order alone
     therefore does not preserve the protocol. Keep every user before the next
     invalidation; disjoint bundles and independent gates may still overlap. *)
  let route_for = Hashtbl.create count in
  let route_keys = Hashtbl.create count and route_users = Hashtbl.create count in
  let retired_users = Hashtbl.create count in
  Array.iteri (fun i n ->
    let invalid = match n.body with
      | Op {kind=Route; _} | Op {kind=ReleaseAncilla _; _} -> n.opens @ n.quantum
      | Op _ -> n.opens
      | _ -> n.quantum in
    let invalidated = List.filter_map (Hashtbl.find_opt route_for) invalid |> unique in
    pred.(i) <- unique (List.concat_map (fun key ->
      Option.value ~default:[] (Hashtbl.find_opt retired_users key)) invalid @ pred.(i));
    List.iter (fun route ->
      pred.(i) <- unique (Hashtbl.find route_users route @ pred.(i));
      List.iter (fun key ->
        (* A source release may already have retired this bundle before the next
           route is encountered. Its other members still need the user fence. *)
        Hashtbl.replace retired_users key (Hashtbl.find route_users route);
        Hashtbl.remove route_for key) (Hashtbl.find route_keys route);
      Hashtbl.remove route_keys route; Hashtbl.remove route_users route) invalidated;
    match n.body with
    | Op {kind=Route; _} ->
        Hashtbl.add route_keys i n.quantum; Hashtbl.add route_users i [];
        List.iter (fun key -> Hashtbl.replace route_for key i) n.quantum
    | Op {kind=Gate2q _; _} ->
        (match List.map (Hashtbl.find_opt route_for) n.quantum |> unique with
         | [Some route] -> Hashtbl.replace route_users route
             (i :: Hashtbl.find route_users route)
         | _ -> if opaque_boundaries || require_routes then
             refuse "two-qubit gate needs a caller-owned route across opaque boundaries")
    | _ -> ()) a;
  let priority = Array.map (fun n -> n.duration) a in
  for i = count-1 downto 0 do
    List.iter (fun p -> priority.(p) <- max priority.(p)
      (add a.(p).duration priority.(i))) pred.(i)
  done;
  let successors=Array.make count [] and dependencies=Array.map List.length pred in
  Array.iteri (fun i parents -> List.iter (fun p -> successors.(p) <- i::successors.(p)) parents) pred;
  let rank i = if a.(i).closes <> [] then max_int else
    if mode=0 then priority.(i) else if mode=1 then -i else a.(i).duration in
  let compare_rank i j = let order=compare (rank j) (rank i) in
    if order=0 then compare i j else order in
  let module Ready = Set.Make(struct type t=int let compare=compare_rank end) in
  let memory_shape = Array.map (fun n ->
    List.length n.opens,List.length n.closes,n.private_slots) a in
  (* Equal primitive reservation shapes have equal capacity feasibility. Keep their
     ready queues separate so a blocked class is skipped once, not once per job.
     Phased regions remain distinct; named ownership is always checked per node. *)
  let class_ids=Hashtbl.create 32 and classes=ref 0 in
  let class_of=Array.mapi (fun i n ->
    let key=if n.windows=None then `Plain(n.duration,n.demand,memory_shape.(i))
      else `Phased i in
    match Hashtbl.find_opt class_ids key with
    | Some id -> id
    | None -> let id= !classes in incr classes; Hashtbl.add class_ids key id; id) a in
  let queues=Array.make !classes Ready.empty and active_classes=Hashtbl.create !classes in
  let add_ready i =
    let id=class_of.(i) in
    queues.(id)<-Ready.add i queues.(id); Hashtbl.replace active_classes id () in
  let remove_ready i =
    let id=class_of.(i) in
    queues.(id)<-Ready.remove i queues.(id);
    if Ready.is_empty queues.(id) then Hashtbl.remove active_classes id in
  Array.iteri (fun i degree -> if degree=0 then add_ready i) dependencies;
  let unblock i = List.iter (fun next ->
    dependencies.(next) <- dependencies.(next)-1;
    if dependencies.(next)=0 then add_ready next) successors.(i) in
  let all_open = Hashtbl.create count in
  List.iter (fun n -> List.iter (fun key -> Hashtbl.replace all_open key ()) n.opens) nodes;
  let borrowed = unique (List.concat_map (fun n -> n.quantum) nodes)
    |> List.filter (fun k -> not (Hashtbl.mem all_open k)) in
  let initial = unique (List.init data (fun i -> "data:" ^ string_of_int i) @ borrowed) in
  if List.length initial > supply.(6) then refuse "initial qubits exceed machine";
  let live = Hashtbl.create (List.length initial) and peak = ref (List.length initial) in
  List.iter (fun key -> Hashtbl.add live key ()) initial;
  let done_at = Array.make count None and running = ref [] and result = ref [] in
  let now = ref 0 and remaining = ref count in
  let windows=Array.map service_windows a in
  let boundaries=Array.map (fun windows -> unique
    (List.concat_map (fun (lo,hi,_) -> [lo;hi]) windows)) windows in
  let phased_running () = List.exists (fun (_,i) -> a.(i).windows<>None) !running in
  (* Between two changes to [running], primitive service feasibility depends only
     on the demand vector. Thousands of ready preparations share that vector. *)
  let primitive_fits = Hashtbl.create 16 and running_phases = ref false in
  let memory_fits = Hashtbl.create 16 in
  let services_fit i =
    let n=a.(i) in
    if n.windows=None && not !running_phases then
      (match Hashtbl.find_opt primitive_fits n.demand with
       | Some fits -> fits
       | None ->
           let fits = Array.for_all Fun.id (Array.mapi (fun axis demand -> demand +
             List.fold_left (fun sum (_,j) -> add sum a.(j).demand.(axis)) 0 !running
               <= supply.(axis)) n.demand) in
           Hashtbl.add primitive_fits n.demand fits;
           fits)
    else
      (* A phase that is free now can conflict later. Check the entire proposed
         reservation against every already admitted running region. *)
      let booked=List.concat_map (fun (finish,j) ->
        shift_windows (finish-a.(j).duration) windows.(j)) !running in
      let peaks=window_peaks(combine_windows
        (List.rev_append (shift_windows !now windows.(i)) booked)) in
      Array.for_all Fun.id (Array.mapi (fun axis peak -> peak <= supply.(axis)) peaks) in
  let resources_fit i =
    let n=a.(i) in
    services_fit i &&
    (match Hashtbl.find_opt memory_fits memory_shape.(i) with
     | Some fits -> fits
     | None ->
         let opens,closes,_=memory_shape.(i) in
         let fits=closes <= Hashtbl.length live &&
           memory_usage_count (Hashtbl.length live-closes+opens)
           (n :: List.map (fun (_,i) -> a.(i)) !running) <= supply.(6) in
         Hashtbl.add memory_fits memory_shape.(i) fits;
         fits) in
  let names_fit i = not (List.exists (Hashtbl.mem live) a.(i).opens) &&
    List.for_all (Hashtbl.mem live) a.(i).closes in
  let next_time () =
    let next=ref(List.fold_left (fun t (finish,_) -> min t finish) max_int !running) in
    let running_phases=phased_running() in
    (* Feasibility can change before a whole region finishes: for example a new
       selector can overlap an old H provided its future H starts after the old
       H ends. Check boundary alignments, including offsets of future phases. *)
    Hashtbl.iter (fun id () ->
      let i=Ready.min_elt queues.(id) in
      if running_phases || a.(i).windows<>None then
      List.iter (fun (finish,j) ->
        let start=finish-a.(j).duration in
        List.iter (fun old -> List.iter (fun relative ->
          let candidate=add start old-relative in
          if candidate > !now && candidate < !next then next:=candidate) boundaries.(i))
          boundaries.(j)) !running) active_classes;
    !next in
  while !remaining > 0 do
    let finished, active = List.partition (fun (finish,_) -> finish <= !now) !running in
    List.iter (fun (_,i) -> List.iter (Hashtbl.remove live) a.(i).returns; unblock i) finished;
    running := active;
    Hashtbl.clear primitive_fits;
    Hashtbl.clear memory_fits;
    running_phases := phased_running();
    let rec choose sequence = match sequence () with
      | Seq.Nil -> None
      | Seq.Cons(i,rest) -> if names_fit i then Some i else choose rest in
    let selected=ref None in
    Hashtbl.iter (fun id () ->
      let queue=queues.(id) in
      if resources_fit (Ready.min_elt queue) then
        match choose (Ready.to_seq queue) with
        | None -> ()
        | Some i -> (match !selected with
            | None -> selected:=Some i
            | Some j when compare_rank i j < 0 -> selected:=Some i
            | Some _ -> ())) active_classes;
    match !selected with
    | Some i ->
        let n = a.(i) in
        remove_ready i;
        let finish = add !now n.duration in
        List.iter (Hashtbl.remove live) n.closes;
        List.iter (fun key -> Hashtbl.add live key ()) n.opens;
        done_at.(i) <- Some finish;
        if n.duration > 0 then running := (finish,i) :: !running else begin
          List.iter (Hashtbl.remove live) n.returns;
          unblock i
        end;
        peak := max !peak (memory_usage_count (Hashtbl.length live)
          (List.map (fun (_,i) -> a.(i)) !running));
        result := at !now n.body :: !result;
        decr remaining
    | None ->
        match !running with
        | [] -> refuse "no admitted schedule under machine capacity"
        | _ -> now := next_time()
  done;
  (match responses with
   | None -> ()
   | Some edges ->
       let completed (event : Decode_response.event) =
         match done_at.(event.owner) with
         | Some finish -> add (finish-a.(event.owner).duration) event.relative_finish
         | None -> refuse "missing scheduled response occurrence" in
       if not (Decode_response.preserved completed edges) then
         refuse "candidate increases a source syndrome decoding response bound");
  let finish = Array.fold_left (fun t -> function None -> t | Some f -> max t f) 0 done_at in
  finish, !peak, seq_all (List.rev !result)

(* For adjacent closed measurement/decoder protocols, schedule their actual
   service phases together. This can postpone a measurement until its decoder
   is available, instead of creating an avoidable syndrome queue. Qubit
   exclusion covers the whole protocol; no internal data-use hole is exposed.
   A sealed call can be the producer only when it has no private allocation or
   return transfer. Its full authored reservation stays intact inside the pair. *)
let response_pairs nodes =
  let outputs n = match n.body with
    | Op measured when (match measured.kind with Measure _ -> true | _ -> false)
        && measured.reads=[] && measured.work=[] && measured.consumes=[]
        && List.for_all (fun b -> creg_pretty b.rreg="syndrome") measured.writes ->
        Some(unique(records [] measured.writes))
    | Call _ when n.opens=[] && n.closes=[] && n.returns=[] && n.private_slots=Some 0 ->
        Option.map (fun ports -> unique(List.map fst ports)) n.output_ports
    | _ -> None in
  let rec group result = function
    | [] -> Some(List.rev result)
    | first::second::rest -> (match outputs first,second.body with
      | Some produced,Op decoded when
          (match decoded.kind with DecodeSyndrome _ | DecodeSyndromeInput _ -> true | _ -> false)
          && decoded.sites=[] && decoded.work=[] && decoded.consumes=[] && decoded.writes=[]
          && produced<>[] && produced=unique(records [] decoded.reads) ->
          let origin=time first.body and later=time second.body in
          if later < add origin first.duration then None else
          let delta=later-origin in
          let windows=combine_windows (service_windows first @
            shift_windows delta (service_windows second)) in
          let paired={first with body=Seq(first.body,second.body);
            duration=add delta second.duration;
            streams=unique(first.streams @ second.streams);
            quantum=unique(first.quantum @ second.quantum);
            demand=window_peaks windows;windows=Some windows} in
          group (paired::result) rest
      | _ -> None)
    | _ -> None in
  group [] nodes

let paired_response_candidates ~hold supply data nodes = match response_pairs nodes with
  | None -> []
  | Some paired -> List.filter_map (fun mode -> try
      let finish,peak,body=search ~response_hold:hold supply data paired mode in
      let leaves=sequence_leaves body |> List.filter ((<>) Skip)
        |> List.stable_sort (fun a b -> compare (time a) (time b)) in
      Some(finish,peak,seq_all leaves)
    with Unsupported _ -> None) [0;1;2]

(* Optimize a closed generated extraction template once, then restore its symbolic
   register bases. Only this fixed three-base ABI is supported: work/time parameters
   cannot be specialized to arbitrary values by this path. *)
module ExtractionOps = Hashtbl.Make(struct
  type t = op
  let equal = (=)
  (* The default ten-node hash stops inside the shared operand record prefix.
     Thousands of distinct gates then occupy the same bucket. Inspect enough
     of a grounded extraction operation to include its physical site indices;
     equality still compares every field, so collisions cannot change output. *)
  let hash = Hashtbl.hash_param 128 512
end)

let optimize_extraction ~hold ~mkvs ~envelopes ~profiles ~data_width ~ancilla_data g =
  if g.gformals <> ["dbase";"abase";"cbase"] then g else
  try
    let qubits,runtime = match List.assoc_opt g.gname envelopes with
      | Some pair -> pair | None -> refuse "missing extraction envelope" in
    let reserved = match List.assoc_opt g.gname profiles with
      | Some fields -> fields | None -> refuse "missing extraction service profile" in
    let supply=Array.of_list (List.mapi (fun i key ->
      let capacity=match List.assoc_opt key mkvs with Some n -> checked n
        | None -> refuse "machine supply missing" in
      min capacity (if i=6 then qubits else reserved.(i)))
      ["max_parallel_gates";"factories";"decoders";"classical_data_bandwidth";
       "qubit_routing_bandwidth";"ancilla_bandwidth";"qubits"]) in
    let bindings=["dbase",0;"abase",(if ancilla_data then data_width else 0);"cbase",0] in
    let originals=sequence_leaves g.gbody in
    let exported=Compile_profile.stage ("extraction export " ^ g.gname) (fun () ->
      sequence_leaves (gadget_body_for_export ~gadgets:[] g)) in
    let restoration=ExtractionOps.create (List.length originals) in
    let key o={o with at=Lit 0} in
    Compile_profile.stage ("extraction restore index " ^ g.gname) (fun () ->
    List.iter2 (fun original exported -> match original,exported with
      | Op before,Op after ->
        let grounded=substitute bindings after in
        let queue=match ExtractionOps.find_opt restoration (key grounded) with
          | Some queue -> queue | None -> let queue=Queue.create() in
            ExtractionOps.add restoration (key grounded) queue;queue in
        Queue.add before queue
      | _ -> refuse "non-primitive extraction template") originals exported);
    let nodes=Compile_profile.stage ("extraction collect " ^ g.gname) (fun () ->
      collect hold None [] [] bindings 0 (gadget_body_for_export ~gadgets:[] g)) in
    let candidates=List.filter_map (fun mode -> try
      Some(Compile_profile.stage (Printf.sprintf "extraction schedule %s priority %d" g.gname mode)
        (fun () -> search ~response_hold:hold supply (if ancilla_data then 0 else data_width) nodes mode))
      with Unsupported _ -> None) [0;1;2]
      |> List.sort(fun(t,q,_) (u,r,_) -> compare(t,q)(u,r)) in
    match candidates with
    | (finish,_,body)::_ when finish <= runtime && finish < value [] g.gspan ->
      let restored=List.map (function
        | Op op -> let original=Queue.take(ExtractionOps.find restoration (key op)) in
          Op {original with at=op.at}
        | _ -> assert false) (sequence_leaves body) in
      {g with gbody=seq_all restored;gspan=Lit finish}
    | _ -> g
  with Unsupported _ -> g

(* A sufficient symbolic inequality over nonnegative expressions. Products may be
   reassociated/reordered, but factors must match with their multiplicities. An
   added nonnegative term can make the upper bound larger. No witness is used. *)
let product_covers needed allowance =
  let rec factors coefficient terms = function
    | Mul(a,b) -> let coefficient,terms=factors coefficient terms a in
                 factors coefficient terms b
    | Lit n -> mul coefficient (checked n),terms
    | term -> coefficient,term::terms in
  let coefficient,terms=factors 1 [] (Gexpr.fold needed) in
  let rec remove term = function
    | [] -> None
    | next::rest when Gexpr.equal_shared term next -> Some rest
    | next::rest -> Option.map (fun rest -> next::rest) (remove term rest) in
  let rec same left right = match left with
    | [] -> right=[]
    | term::rest -> (match remove term right with None -> false | Some right -> same rest right) in
  let rec covers allowance =
    if coefficient=0 then true else
    let allowance=Gexpr.fold allowance in
    let upper,factors=factors 1 [] allowance in
    if upper >= coefficient && same terms factors then true else
    match allowance with Add(a,b) -> covers a || covers b | _ -> false in
  covers allowance

(* Rectangular loop spines retain every binder and bound. Inner bounds and periods
   must be independent of enclosing counters: a triangular iteration space cannot
   be replaced by a product. Scalar globals may remain symbolic at every level.
   Literal bounds use the same path: knowing a count must not trigger unrolling. *)
let compact_spine body =
  let rec go depth ancestors layers dependent = function
    | ForRange(binder,lo,hi,period,body) ->
      if depth >= limit then refuse "loop nesting depth";
      let rec free = function
        | Var name -> [name] | Lit _ -> []
        | Add (a,b) | Sub (a,b) | Mul (a,b) | Pow (a,b) | Div (a,b) | Mod (a,b) -> free a @ free b
        | Arr (_,a) | TableMax (_,a) -> free a
        | Sum (w,n,b) -> free n @ List.filter (fun x -> x <> w) (free b)
        | IfLt _ | RecBand _ -> refuse "no index image" in
      (* A declared step may read tables or sum; without declared steps the header check is as before. *)
      let variables e = if Sys_ast.declared_steps () then free e else System_contracts.variables e in
      let depends = List.exists (fun name -> List.mem name ancestors)
          (variables lo @ variables hi @ variables period) in
      go (depth+1) (binder::ancestors) ((binder,lo,hi,period)::layers)
        (dependent || depends) body
    | leaf -> if layers=[] then None else
        if dependent then refuse "nested compact loop depends on an enclosing counter"
        else Some(layers,leaf) in
  go 0 [] [] false body

(* The loop counter may change addresses, but cannot change instruction work,
   durations, predicate widths, or any opaque service contract. *)
let rec affine binder = function
  | Lit n -> 0,checked n
  | Var name when name=binder -> 1,0
  | Add(a,b) -> let x,u=affine binder a and y,v=affine binder b in add x y,add u v
  | Mul(a,b) ->
      let x,u=affine binder a and y,v=affine binder b in
      if x<>0 && y<>0 then refuse "non-affine frame address";
      add (mul x v) (mul y u),mul u v
  | Sub(a,b) ->
      let x,u=affine binder a and y,v=affine binder b in
      if y<>0 || u<v then refuse "frame subtraction changes identity shape";
      x,u-v
  | e -> 0,value [] e

let check_affine_frames ~contracts file binder hi body =
  let data=value [] file.ftotals.t_data in
  let pitches=Hashtbl.create 3 and writes=Hashtbl.create 16 in
  let visited=Hashtbl.create 16 and budget=ref limit in
  let address space expression count write =
    if count<>0 then begin
      let pitch,base=affine binder expression in
      let finish=add base count in
      if space="data" then begin
        if pitch<>0 || finish>data then refuse "compact data footprint changes with iteration"
      end else begin
        if pitch=0 || finish>pitch then refuse "private identity does not fit a fresh iteration frame";
        (match Hashtbl.find_opt pitches space with
         | Some previous when previous<>pitch -> refuse "inconsistent per-register frame pitch"
         | _ -> Hashtbl.replace pitches space pitch)
      end;
      if write then List.iter (fun slot ->
        let key=space,slot in
        if Hashtbl.mem writes key then refuse "duplicate local SSA identity";
        Hashtbl.add writes key ()) (range base finish)
    end in
  let rec inspect bindings stack p =
    if !budget=0 then refuse "frame analysis expansion";
    decr budget;
    let expression e=Gexpr.fold (Gexpr.subst_idx bindings e) in
    let scalar e=value [] (expression e) in
    let band write b = address (creg_pretty b.rreg) (expression b.rbase) (scalar b.rlen) write in
    let site fallback write s =
      let space=match s.sreg with
        | RData -> "data" | RAnc -> "ancilla"
        | _ -> refuse "compact frame needs physical data/ancilla registers" in
      let base=expression s.sidx in
      let pitch,start=affine binder base in
      let count=match s.shi with None -> fallback | Some high ->
        let other,finish=affine binder (expression high) in
        if other<>pitch then refuse "iteration changes operand width";
        if finish<start then 0 else add (finish-start) 1 in
      address space base count write in
    match p with
    | Skip -> ()
    | Seq _ -> List.iter (inspect bindings stack) (sequence_leaves p)
    | Guard(bands,child) | GuardNot(bands,child) -> List.iter (band false) bands;inspect bindings stack child
    | Case _ -> refuse "case dispatch"
    | Op o ->
      ignore(scalar o.at);
      let count,allocates=match o.kind with
        | RequestAncilla n -> scalar n,true
        | ReleaseAncilla n -> scalar n,false
        | DecodeSyndrome n -> ignore(scalar n);1,false
        | DecodeSyndromeInput (n, input) -> ignore(scalar n);ignore(scalar input);1,false
        | IdleExtract _ | PpmRotate _ -> refuse "opaque implementation"
        | _ -> 1,false in
      List.iter (site count allocates) o.sites;
      List.iter (site 1 true) o.work;
      List.iter (site 1 false) o.consumes;
      List.iter (band false) o.reads;List.iter (band true) o.writes
    | ForRange(name,lo,upper,period,child) ->
      let lower=scalar lo and upper=scalar upper in ignore(scalar period);
      List.iter (fun i -> inspect ((name,Lit i)::bindings) stack child) (range lower upper)
    | Call(name,args,start) ->
      ignore(scalar start);
      let actual=List.map expression args in
      if List.mem name stack then refuse "recursive call";
      let g=match List.find_opt (fun g -> g.gname=name) file.gadgets with
        | Some g when List.length g.gformals=List.length args -> g
        | _ -> refuse "unresolved compact call" in
      let local=List.combine g.gformals actual in
      ignore(value [] (Gexpr.fold (Gexpr.subst_idx local g.gspan)));
      let declaration=match List.find_opt (fun d -> d.System_contracts.name=name) contracts with
        | Some d -> d | None -> refuse "compact call needs a complete resource contract" in
      List.iter (fun (_,e) -> ignore(value [] (Gexpr.fold (Gexpr.subst_idx local e))))
        declaration.expressions;
      (* A repeated call still contributes historical writes. Only an identical
         read-only body may reuse this structural analysis. *)
      let key=name,actual in
      if not(Hashtbl.mem visited key) then begin
        let before=Hashtbl.length writes in
        inspect local (name::stack) (gadget_body_for_export ~gadgets:file.gadgets g);
        if Hashtbl.length writes=before then Hashtbl.add visited key ()
      end in
  inspect [] [] body;
  Hashtbl.iter (fun space pitch ->
    let declared=match space with
      | "ancilla" -> file.ftotals.t_anc | "c" -> file.ftotals.t_c
      | "syndrome" -> file.ftotals.t_syn | _ -> assert false in
    if not(product_covers (Gexpr.fold(Mul(Lit pitch,hi))) declared) then
      refuse "program declaration does not cover every iteration identity frame") pitches

(* Match ground scheduling regions to exact symbolic source fragments. Only
   timestamps change; original call arguments and selector groups are retained. *)
let frame_restoration original nodes =
  let pending=ref(List.filter ((<>) Skip) (sequence_leaves original)) in
  let saved=Hashtbl.create(List.length nodes) in
  List.iter (fun n ->
    let count=List.length(sequence_leaves n.body) in
    let rec take count result = if count=0 then List.rev result else
      match !pending with
      | [] -> refuse "compact source region mismatch"
      | ForRange _::_ -> refuse "nested local frame loop needs its own summary"
      | next::rest -> pending:=rest;take (count-1) (next::result) in
    let source=seq_all(take count []) in
    let key=at 0 n.body in
    let queue=match Hashtbl.find_opt saved key with Some queue -> queue
      | None -> let queue=Queue.create() in Hashtbl.add saved key queue;queue in
    Queue.add source queue) nodes;
  if !pending<>[] then refuse "compact source regions do not cover the body";
  fun n ->
    let queue=match Hashtbl.find_opt saved (at 0 n.body) with
      | Some queue when not(Queue.is_empty queue) -> queue
      | _ -> refuse "scheduled compact occurrence is missing" in
    at (time n.body) (Queue.take queue)

(* Schedule a closed leaf once and compose enclosing periods from exact trip counts.
   Reusing allocated data is permitted, but writing fixed SSA records or reallocating
   fixed private identities on every trip is not. Uniform positive-pitch frames
   are checked separately, then restored after scheduling one representative body.
   The witness never participates in this search. *)
let compact_loop ~supply ~hold ~factory ~profiles ~transfers ~envelopes ~contracts
    (file : sys_file) =
  match compact_spine file.body with
  | Some (layers,body) ->
      let data = value [] file.ftotals.t_data in
      if data > limit then refuse "data extent";
      let data_only=List.for_all (fun e -> Gexpr.fold e=Lit 0)
        [file.ftotals.t_anc;file.ftotals.t_c;file.ftotals.t_syn] in
      let bindings=if data_only then [] else match layers with
        | [binder,_,hi,_] ->
          check_affine_frames ~contracts file binder hi body;[binder,0]
        | _ -> refuse "nested changing frames need a rectangular identity proof" in
      let nodes = collect ~profiles ~transfers ~envelopes ~contracts
        hold factory file.gadgets [] bindings 0 body in
      if data_only then List.iter (fun n ->
        if n.opens <> [] || n.closes <> [] || n.returns <> [] ||
           List.exists (fun key -> not (String.starts_with ~prefix:"data:" key)) n.quantum ||
           List.exists (fun key -> not (List.mem key n.quantum)) n.streams then
          refuse "compact loop cannot repeat private identities or classical records") nodes
      else begin
        let opened=List.concat_map (fun n -> n.opens) nodes in
        let closed=List.concat_map (fun n -> n.closes @ n.returns) nodes in
        if List.sort compare opened <> List.sort compare closed then
          refuse "compact iteration must release all private storage";
        if List.exists (fun n -> List.exists (fun key ->
            not(String.starts_with ~prefix:"data:" key) && not(List.mem key opened)) n.quantum) nodes then
          refuse "compact iteration cannot borrow private storage from another iteration"
      end;
      let candidates = List.filter_map (fun mode -> try
        Some (search ~require_routes:true ~response_hold:hold supply data nodes mode)
        with Unsupported _ -> None)
          [0;1;2] |> List.sort (fun (t,q,_) (u,r,_) -> compare (t,q) (u,r)) in
      (match candidates with
       | [] -> refuse "no admitted compact iteration schedule found"
       | (finish,peak,scheduled)::_ ->
          let scheduled=if data_only then scheduled else
            let restore=frame_restoration body nodes in
            let selected=collect ~profiles ~transfers ~envelopes ~contracts
              hold factory file.gadgets [] [] 0 scheduled in
            seq_all(List.map restore selected) in
          let scheduled,total = List.fold_left (fun (body,duration) (binder,lo,hi,period) ->
            if not (product_covers duration period) then
              refuse "compact iteration exceeds original period";
            ForRange(binder,lo,hi,duration,body),Gexpr.fold (Mul(Sub(hi,lo),duration)))
            (scheduled,Lit finish) layers in
          let declaration = match List.find_opt
              (fun d -> d.System_contracts.name = "program") contracts with
            | Some d -> d | None -> refuse "compact loop needs a program resource contract" in
          let qubits = value [] (List.assoc "qubits" declaration.expressions) in
          if peak > qubits then Machine_decl.bad
            "program: compact iteration reservation %d exceeds qubit contract %d" peak qubits;
          if not (product_covers total (List.assoc "runtime" declaration.expressions)) then
            refuse "compact loop runtime bound needs a sufficient per-trip coefficient";
          let note = match layers with
            | [(_,_,_,period)] -> Printf.sprintf
              "# resource scheduler: 3 list priorities; compact loop; period %d -> %d ns; reserved peak %d qubits; symbolic trip count retained"
              (value [] period) finish peak
            | _ -> Printf.sprintf
              "# resource scheduler: 3 list priorities; %d nested compact loops; leaf period %d ns; reserved peak %d qubits; all symbolic trip counts retained"
              (List.length layers) finish peak in
          Some {file with body=scheduled;mhdr=file.mhdr @ [note]})
  | None -> None

(* Mixed callers need a loop summary before global list scheduling. Expanding
   literal call loops here defeats the same abstraction used for symbolic
   loops. Their callees have already been scheduled separately; retain this
   caller's declared loop schedule until a mixed-region summary is available. *)
let rec loop_has_call inside = function
  | Call _ -> inside
  | Seq(a,b) -> loop_has_call inside a || loop_has_call inside b
  | ForRange(_,_,_,_,body) -> loop_has_call true body
  | Guard(_,body) | GuardNot(_,body) -> loop_has_call inside body
  | Case(_,arms) -> List.exists (fun (_,b) -> loop_has_call inside b) arms
  | Skip | Op _ -> false

let optimize ?(envelopes=[]) ~hold ~mkvs ~factory file =
  let contracts = file.sblock |> List.filter (fun text ->
    String.starts_with ~prefix:"spec " (String.trim text) &&
    not (String.starts_with ~prefix:"spec factory:" (String.trim text)) &&
    not (String.starts_with ~prefix:"spec factory_ccz:" (String.trim text)) &&
    not (String.starts_with ~prefix:"spec factory_autoccz:" (String.trim text)) &&
    not (String.starts_with ~prefix:"spec maintenance:" (String.trim text)))
    |> List.concat_map System_contracts.parse in
  let return_counts = ref [] in
  let profiles = read_profiles ~return_counts file in
  let capacity k = match List.assoc_opt k mkvs with
    | Some n -> checked n | None -> refuse "machine supply missing" in
  try
    let supply = Array.of_list (List.map capacity ["max_parallel_gates";"factories";
      "decoders";"classical_data_bandwidth";"qubit_routing_bandwidth";"ancilla_bandwidth";
      "qubits"]) in
    (* A concrete authored storage budget also constrains the search. Applying it
       only after selecting the fastest candidate can reject a feasible program:
       eager preparation fills otherwise unused machine memory with future ancillas.
       This is a local search limit; the declared machine is unchanged. *)
    (match List.find_opt (fun d -> d.System_contracts.name="program") contracts with
     | Some declaration ->
         (match List.assoc_opt "qubits" declaration.System_contracts.expressions with
          | Some qubits when System_contracts.variables qubits=[] ->
              supply.(6) <- min supply.(6) (value [] qubits)
          | _ -> ())
     | None ->
         (match List.assoc_opt "program" envelopes with
          | Some (qubits,_) -> supply.(6) <- min supply.(6) (checked qubits)
          | None -> ()));
    match compact_loop ~supply ~hold ~factory ~profiles ~transfers:!return_counts
        ~envelopes ~contracts file with
    | Some output -> output
    | None ->
    if loop_has_call false file.body then
      refuse "mixed call loops require a region summary; preserving loop boundaries";
    let nodes = Compile_profile.stage "scheduler collect" (fun () ->
      collect ~profiles ~transfers:!return_counts ~envelopes ~contracts
        hold factory file.gadgets [] [] 0 file.body) in
    let data = value [] file.ftotals.t_data in
    if data > limit then refuse "data extent";
    let candidates = List.filter_map (fun mode ->
      try Some (Compile_profile.stage (Printf.sprintf "scheduler priority %d" mode)
        (fun () -> search ~response_hold:hold supply data nodes mode))
      with Unsupported _ -> None) [0;1;2] in
    let candidates = candidates @ paired_response_candidates ~hold supply data nodes in
    let candidates = List.sort (fun (t,q,_) (u,r,_) -> compare (t,q) (u,r)) candidates in
    match candidates with
    | [] -> refuse "no admitted schedule found"
    | (finish,peak,body)::_ ->
        (match (match List.find_opt (fun d -> d.System_contracts.name = "program") contracts with
          | Some declaration ->
              if List.exists (fun (_, e) -> System_contracts.variables e <> [])
                declaration.expressions then refuse "symbolic program resource contract";
              let fields = System_contracts.evaluate [] declaration in
              Some (List.assoc "qubits" fields, List.assoc "runtime" fields)
          | None -> List.assoc_opt "program" envelopes) with
         | None -> ()
         | Some (qubits, runtime) ->
             if finish > runtime then Machine_decl.bad
               "program: selected schedule %d ns exceeds runtime contract %d ns" finish runtime;
             if peak > qubits then Machine_decl.bad
               "program: selected reservation %d qubits exceeds qubit contract %d" peak qubits);
        let old = List.fold_left (fun t n -> max t (add (time n.body) n.duration)) 0 nodes in
        {file with body; mhdr=file.mhdr @ [Printf.sprintf
          "# resource scheduler: 3 list priorities; %d -> %d ns; reserved peak %d qubits"
          old finish peak]}
  with Unsupported reason ->
    {file with mhdr=file.mhdr @ ["# resource scheduler: retained input schedule (" ^ reason ^ ")"]}
