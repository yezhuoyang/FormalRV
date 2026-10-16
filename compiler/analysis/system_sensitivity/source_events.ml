(* Timed source-event schedules for one selected source macro specialization.

   Extraction expands the parsed .prog body into its events in source order:
   quantum operands, record reads of every enclosing runtime guard, and record
   writes of measurements. A predicate that reads an unavailable table or a
   withheld argument takes both alternatives in sequence, and runtime guards
   are all-taken. A schedule of this envelope program stays valid with the same
   start times for every table value and outcome: dropping events removes only
   dependencies, service occupancy and factory demand.

   Record indices may depend on one record-origin argument with coefficient
   one. They are then macro-local: barrier composition completes earlier work
   before a macro starts, so any read of an earlier record is already
   satisfied. Wires, loop bounds and decided predicates may not depend on the
   origin or on a withheld argument; mixing origin-relative and absolute
   records in one macro is refused because they could alias.

   Generation and checking are separate. The generator is a time-ordered list
   scheduler. The checker accepts any start-time vector that satisfies the
   per-wire and record hazards, each service's concurrency cap and the
   single-slot factory supply, independently of how it was produced. *)
open Formalrv_compile
open Gexpr

let refuse fmt = Printf.ksprintf (fun s -> invalid_arg ("source events: " ^ s)) fmt

exception Withheld of string

(* origin * O + base, for the single macro-local record origin O. *)
type value = { origin : bool; base : int }
let const n = { origin=false; base=n }
type slot = Known of value | Hidden
type argument = Value of int | Withheld_argument | Record_origin

let natural what v = if v.origin then refuse "%s depends on the record origin" what else v.base

let rec symbolic ~arrays ~unknown env e =
  let v = symbolic ~arrays ~unknown env in
  let plain e = natural "arithmetic operand" (v e) in
  match e with
  | Lit n -> if n < 0 then refuse "negative literal" else const n
  | Var x -> (match List.assoc_opt x env with
      | Some (Known v) -> v
      | Some Hidden -> raise (Withheld x)
      | None -> refuse "unbound source input: %s" x)
  | Add (a,b) ->
      let a=v a and b=v b in
      if a.origin && b.origin then refuse "doubled record origin";
      { origin=a.origin || b.origin; base=checked_add a.base b.base }
  | Sub (a,b) ->
      let a=v a and b=v b in
      (match a.origin,b.origin with
      | true,true | false,false -> const (max 0 (a.base-b.base))
      | false,true -> refuse "subtraction of the record origin"
      | true,false ->
          if a.base < b.base then refuse "record-origin subtraction may truncate";
          { origin=true; base=a.base-b.base })
  | Mul (a,b) ->
      (match v a,v b with
      | { origin=false; base=0 },_ | _,{ origin=false; base=0 } -> const 0
      | { origin=false; base=1 },x | x,{ origin=false; base=1 } -> x
      | { origin=false; base=x },{ origin=false; base=y } -> const (checked_mul x y)
      | _ -> refuse "scaled record origin")
  | Pow (a,b) -> const (checked_pow (plain a) (plain b))
  | Div (a,b) ->
      let x=plain a and y=plain b in
      if y=0 then refuse "division by zero" else const (x/y)
  | Mod (a,b) ->
      let x=plain a and y=plain b in
      if y=0 then refuse "remainder by zero" else const (x mod y)
  | Arr (name,i) ->
      let i=plain i in
      if List.mem name unknown then raise (Withheld name);
      (match arrays name i with
      | Some n when n >= 0 -> const n
      | _ -> refuse "unavailable table cell %s[%d]" name i)
  | TableMax (name,bound) ->
      if List.mem name unknown then raise (Withheld name);
      let upper=plain bound in
      let rec go i acc = if i >= upper then acc else
        match arrays name i with
        | Some n when n >= 0 -> go (i+1) (max acc n)
        | _ -> refuse "unavailable table cell %s[%d]" name i in
      const (go 0 0)
  | IfLt (x,y,a,b) -> if plain x < plain y then v a else v b
  | Sum (binder,bound,body) ->
      let upper=plain bound in
      let rec go i acc = if i >= upper then acc else
        go (i+1) (checked_add acc (natural "bounded sum"
          (symbolic ~arrays ~unknown ((binder,Known (const i))::env) body))) in
      const (go 0 0)
  | RecBand _ -> refuse "record band used as a source operand"

let decide ~arrays ~unknown env p =
  let n e = natural "predicate" (symbolic ~arrays ~unknown env e) in
  match p with
  | PIsZero e -> n e = 0
  | PNonzero e -> n e <> 0
  | PTestBit (e,k) ->
      let x=n e and bit=n k in
      bit < Sys.int_size-1 && (x lsr bit) land 1 = 1

type event = {
  gate : string;
  quantum : int array;
  reads : int array;
  writes : int array;
  service : int;
}

type options = {
  unknown_tables : string list;
  (* Only exact X/H/CX/CCX bodies with decided predicates. *)
  unitary_only : bool;
  event_limit : int;
  (* Service index of a gate within the active gadget stack; 0 is ideal. *)
  classify : stack:string list -> string -> int;
}

let unitary_options = { unknown_tables=[]; unitary_only=true; event_limit=2_000_000;
  classify=(fun ~stack:_ _ -> 0) }

type extraction = {
  events : event array;
  calls : int;
  invocations : (string * int) list;
  envelopes : int;
  guarded_events : int;
  relative_records : bool;
}

let extract options ~arrays (file : Prog.prog_file) ~gadget ~arguments =
  let declarations=Hashtbl.create 64 in
  List.iter (fun (g : Prog.gadget_decl) ->
    if Hashtbl.mem declarations g.dname then refuse "duplicate source gadget: %s" g.dname;
    Hashtbl.add declarations g.dname g) file.fgadgets;
  let unknown=options.unknown_tables in
  (* Only an undecided predicate may consume an unavailable value. *)
  let value env e = try symbolic ~arrays ~unknown env e with Withheld x ->
    refuse "unavailable input %s determines a source operand, bound or record" x in
  let plain env what e = natural what (value env e) in
  let events=ref [] and count=ref 0 and calls=ref 0 and envelopes=ref 0
  and guarded=ref 0 and records=ref None in
  let invocations=Hashtbl.create 16 in
  let record env e =
    let v=value env e in
    (match !records with
    | None -> records:=Some v.origin
    | Some origin when origin <> v.origin ->
        refuse "macro mixes origin-relative and absolute records"
    | Some _ -> ());
    v.base in
  let nonunitary what = if options.unitary_only then
    refuse "unitary X/H/CX/CCX source required; found %s" what in
  let emit stack gate quantum reads writes =
    incr count;
    if !count > options.event_limit then refuse "event limit exceeded";
    if List.exists (fun q -> q < 0) quantum then refuse "negative operand";
    if List.length (List.sort_uniq compare quantum) <> List.length quantum then
      refuse "gate aliases its operands";
    if Array.length reads > 0 then incr guarded;
    events:={ gate; quantum=Array.of_list quantum; reads; writes;
      service=options.classify ~stack gate } :: !events in
  let rec run fuel env mapping controls reads stack p =
    let wire e = mapping (plain env "quantum operand" e) in
    let emit gate quantum writes = emit stack gate quantum reads writes in
    match p with
    | Prog.CSkip -> ()
    | CX_ q ->
        (match controls with
        | [] -> emit "X" [wire q] [||]
        | [c] -> emit "CX" [c;wire q] [||]
        | [c;d] -> emit "CCX" [c;d;wire q] [||]
        | _ -> refuse "multiply controlled X has no service contract")
    | CH q ->
        if controls <> [] then refuse "controlled H has no service contract";
        emit "H" [wire q] [||]
    | CCXg (a,b) ->
        (match controls with
        | [] -> emit "CX" [wire a;wire b] [||]
        | [c] -> emit "CCX" [c;wire a;wire b] [||]
        | _ -> refuse "multiply controlled CX has no service contract")
    | CCCX (a,b,c) ->
        if controls <> [] then refuse "controlled Toffoli has no service contract";
        emit "CCX" [wire a;wire b;wire c] [||]
    | CRz (q,k) ->
        nonunitary "a rotation";
        let pauli=plain env "rotation exponent" k = 0 in
        (match controls with
        | [] -> emit "Rz" [wire q] [||]
        | [c] -> emit (if pauli then "CZ" else "CRz") [c;wire q] [||]
        | _ -> refuse "multiply controlled rotation has no service contract")
    | CCtrl (c,b) ->
        nonunitary "a quantum control";
        run fuel env mapping (controls @ [wire c]) reads stack b
    | CSeq (a,b) ->
        run fuel env mapping controls reads stack a;
        run fuel env mapping controls reads stack b
    | CForRange (v,lo,hi,b) | CForRangeH (v,lo,hi,b) ->
        let lo=plain env "loop bound" lo and hi=plain env "loop bound" hi in
        for i=lo to hi-1 do
          run fuel ((v,Known (const i))::List.remove_assoc v env) mapping controls reads stack b
        done
    | CForRangeDown (v,hi,b) ->
        for i=plain env "loop bound" hi-1 downto 0 do
          run fuel ((v,Known (const i))::List.remove_assoc v env) mapping controls reads stack b
        done
    | CIte (c,a,b) ->
        (match decide ~arrays ~unknown env c with
        | true -> run fuel env mapping controls reads stack a
        | false -> run fuel env mapping controls reads stack b
        | exception Withheld name ->
            if options.unitary_only then refuse "undecided source predicate on %s" name;
            incr envelopes;
            run fuel env mapping controls reads stack a;
            run fuel env mapping controls reads stack b)
    | CEmbed (offset,b) ->
        let offset=plain env "embedding offset" offset in
        run fuel env (fun q -> mapping (checked_add q offset)) controls reads stack b
    | CMeasure (q,destination) ->
        nonunitary "a measurement";
        if controls <> [] then refuse "quantum-controlled measurement has no service contract";
        emit "M" [wire q] [|record env destination|]
    | CCif (site,b) ->
        nonunitary "a record guard";
        run fuel env mapping controls (Array.append reads [|record env site|]) stack b
    | CCifPar (binder,n,site,_,b) ->
        nonunitary "a parity guard";
        (* Every addressed record is read, whatever the classical mask selects. *)
        let sites=Array.init (plain env "parity count" n) (fun i ->
          record ((binder,Known (const i))::env) site) in
        run fuel env mapping controls (Array.append reads sites) stack b
    | CCall (raw,args,placement) ->
        if controls <> [] then refuse "quantum-controlled call has no service contract";
        let values=List.map (fun a ->
          try Known (symbolic ~arrays ~unknown env a) with Withheld _ -> Hidden) args in
        let placed=match placement with
          | Prog.MGen expression ->
              (fun q -> plain ((Prog.idx_var,Known (const q))::env) "placement" expression)
          | MTable entries ->
              let entries=Array.of_list (List.map (plain env "placement") entries) in
              (fun q -> if q < 0 || q >= Array.length entries then refuse "placement index"
                else entries.(q)) in
        invoke (fuel-1) (fun q -> mapping (placed q)) reads stack raw values
  and invoke fuel mapping reads stack raw values =
    if fuel <= 0 then refuse "recursive source macro or excessive call depth";
    incr calls;
    let name=Prog.callee_of raw in
    Hashtbl.replace invocations name (1+Option.value ~default:0 (Hashtbl.find_opt invocations name));
    let declaration=match Hashtbl.find_opt declarations name with
      | Some g -> g | None -> refuse "unknown source gadget: %s" name in
    if List.length values <> List.length declaration.dparams then refuse "call arity: %s" name;
    let body=if Prog.is_reversed raw then begin
      if not (Progc.reverse_body_ok declaration.dbody) then refuse "unsupported reversed source: %s" name;
      Progc.reverse_circ declaration.dbody
    end else declaration.dbody in
    (* A gadget's `c[k]` parses as `#recBase + k`; production elaboration drops
       that base inside gadgets (Progc.drop_rec_base), so it is zero here. *)
    run fuel ((Prog.rec_base_var,Known (const 0))::List.combine declaration.dparams values)
      mapping [] reads (name::stack) body in
  let origins=List.length (List.filter ((=) Record_origin) arguments) in
  if origins > 1 then refuse "more than one record origin";
  invoke 128 (fun q -> q) [||] [] gadget (List.map (function
    | Value n -> if n < 0 then refuse "negative argument" else Known (const n)
    | Withheld_argument -> Hidden
    | Record_origin -> Known { origin=true; base=0 }) arguments);
  { events=Array.of_list (List.rev !events); calls= !calls;
    invocations=Hashtbl.fold (fun k v acc -> (k,v)::acc) invocations [] |> List.sort compare;
    envelopes= !envelopes; guarded_events= !guarded;
    relative_records=(!records=Some true) }

(* ------------------------------------------------------------------------ *)
(* Services, factory supply and schedules (integer ticks of tick_ns). *)

type service = { name : string; ticks : int; capacity : int option; ccz : bool }
type factory = { factories : int; period : int }
type contract = { tick_ns : Q.t; services : service array; factory : factory option }

let ideal = { name="ideal"; ticks=0; capacity=None; ccz=false }

let validate contract =
  if Q.sign contract.tick_ns <= 0 then refuse "nonpositive tick";
  if Array.length contract.services = 0 || contract.services.(0) <> ideal then
    refuse "service 0 must be the ideal zero-duration service";
  Array.iter (fun s ->
    if s.ticks < 0 then refuse "negative service duration: %s" s.name;
    (match s.capacity with
    | Some c when c <= 0 || s.ticks = 0 -> refuse "capacity needs positive duration and width: %s" s.name
    | _ -> ());
    if s.ccz && contract.factory=None then refuse "CCZ service without a factory: %s" s.name)
    contract.services;
  match contract.factory with
  | Some f when f.factories <= 0 || f.period <= 0 -> refuse "invalid factory supply"
  | _ -> ()

(* A sorted vector of factory ready offsets from the macro boundary, each in
   [0,period]. A factory holds at most one finished state and restarts when
   that state is consumed. *)
type state = int array
let initial_state contract = match contract.factory with
  | None -> [||]
  | Some f -> Array.make f.factories f.period

module Heap = struct
  type t = { mutable data : int array; mutable size : int }
  let create () = { data=Array.make 64 0; size=0 }
  let push h x =
    if h.size = Array.length h.data then begin
      let d=Array.make (2*h.size) 0 in Array.blit h.data 0 d 0 h.size; h.data<-d end;
    let i=ref h.size in
    h.data.(!i)<-x; h.size<-h.size+1;
    while !i > 0 && h.data.((!i-1)/2) > h.data.(!i) do
      let p=(!i-1)/2 in let t=h.data.(p) in
      h.data.(p)<-h.data.(!i); h.data.(!i)<-t; i:=p
    done
  let top h = if h.size=0 then None else Some h.data.(0)
  let pop h =
    if h.size=0 then invalid_arg "empty heap";
    let x=h.data.(0) in
    h.size<-h.size-1; h.data.(0)<-h.data.(h.size);
    let i=ref 0 and continue=ref true in
    while !continue do
      let l=2* !i+1 and r=2* !i+2 in
      let m=ref !i in
      if l < h.size && h.data.(l) < h.data.(!m) then m:=l;
      if r < h.size && h.data.(r) < h.data.(!m) then m:=r;
      if !m = !i then continue:=false else begin
        let t=h.data.(!m) in h.data.(!m)<-h.data.(!i); h.data.(!i)<-t; i:= !m end
    done; x
  let of_array a = let h=create () in Array.iter (push h) a; h
end

let service contract e =
  if e.service < 0 || e.service >= Array.length contract.services then
    refuse "event service %d is undeclared" e.service;
  contract.services.(e.service)

(* Immediate predecessors in source order: last event on each wire, last
   writer of each read record, and for a write also the readers since then. *)
let predecessors events =
  let n=Array.length events in
  let wire=Hashtbl.create 4096 and writer=Hashtbl.create 1024 and readers=Hashtbl.create 1024 in
  Array.init n (fun i ->
    let e=events.(i) in
    let preds=ref [] in
    let add = function Some j -> preds:=j:: !preds | None -> () in
    Array.iter (fun q -> add (Hashtbl.find_opt wire q); Hashtbl.replace wire q i) e.quantum;
    Array.iter (fun r -> add (Hashtbl.find_opt writer r)) e.reads;
    Array.iter (fun r ->
      add (Hashtbl.find_opt writer r);
      List.iter (fun j -> preds:=j:: !preds) (Option.value ~default:[] (Hashtbl.find_opt readers r)))
      e.writes;
    Array.iter (fun r ->
      Hashtbl.replace readers r (i::Option.value ~default:[] (Hashtbl.find_opt readers r))) e.reads;
    Array.iter (fun r -> Hashtbl.replace writer r i; Hashtbl.remove readers r) e.writes;
    Array.of_list (List.sort_uniq compare !preds))

(* Time-ordered list scheduling with source-order priority. *)
let propose contract ~state events =
  validate contract;
  let n=Array.length events in
  let preds=predecessors events in
  let degree=Array.map Array.length preds in
  let succ_count=Array.make n 0 in
  Array.iter (Array.iter (fun j -> succ_count.(j)<-succ_count.(j)+1)) preds;
  let succs=Array.map (fun c -> Array.make c 0) succ_count in
  let fill=Array.make n 0 in
  Array.iteri (fun i ps -> Array.iter (fun j ->
    succs.(j).(fill.(j))<-i; fill.(j)<-fill.(j)+1) ps) preds;
  let ready=Array.make n 0 and start=Array.make n (-1) in
  let key t i = t*(n+1)+i in
  if n > 0 && 1_000_000_000_000 > max_int/(n+1) then refuse "schedule key overflow";
  let queue=Heap.create () in
  Array.iteri (fun i d -> if d=0 then Heap.push queue (key 0 i)) degree;
  let active=Array.map (fun _ -> Heap.create ()) contract.services in
  let factories=Heap.of_array state in
  let period=match contract.factory with Some f -> f.period | None -> 0 in
  let placed=ref 0 in
  while queue.size > 0 do
    let k=Heap.pop queue in
    let t=k/(n+1) and i=k mod (n+1) in
    if t > 1_000_000_000_000 then refuse "schedule horizon exceeded";
    let s=service contract events.(i) in
    let slots=active.(events.(i).service) in
    while (match Heap.top slots with Some f -> f <= t | None -> false) do ignore (Heap.pop slots) done;
    let blocked_capacity=match s.capacity with
      | Some c when slots.size >= c -> Heap.top slots
      | _ -> None in
    let blocked_factory=if s.ccz then (match Heap.top factories with
      | Some r when r > t -> Some r | _ -> None) else None in
    match blocked_capacity,blocked_factory with
    | Some a,Some b -> Heap.push queue (key (max a b) i)
    | Some a,None | None,Some a -> Heap.push queue (key a i)
    | None,None ->
        start.(i)<-t; incr placed;
        let finish=t+s.ticks in
        if s.capacity<>None then Heap.push slots finish;
        if s.ccz then (ignore (Heap.pop factories); Heap.push factories (t+period));
        Array.iter (fun j ->
          ready.(j)<-max ready.(j) finish;
          degree.(j)<-degree.(j)-1;
          if degree.(j)=0 then Heap.push queue (key ready.(j) j)) succs.(i)
  done;
  if !placed <> n then refuse "dependency cycle in source events";
  start

type receipt = {
  makespan : int;
  exit_state : state;
  service_events : int array;
  service_busy : int array;
  peak : int array;
  ccz_requests : int;
  dependency_makespan : int;
}

(* Independent validation of an arbitrary start-time certificate. *)
let check contract ~state events start =
  validate contract;
  let n=Array.length events in
  if Array.length start <> n then refuse "event and start coverage differs";
  let wire=Hashtbl.create 4096 and written=Hashtbl.create 1024 and read=Hashtbl.create 1024 in
  let clock tbl k = Option.value ~default:0 (Hashtbl.find_opt tbl k) in
  let finish=Array.make n 0 in
  let services=Array.length contract.services in
  let counts=Array.make services 0 and busy=Array.make services 0 in
  let asap=Hashtbl.create 4096 and asap_written=Hashtbl.create 1024 and asap_read=Hashtbl.create 1024 in
  let dependency_makespan=ref 0 in
  Array.iteri (fun i e ->
    let s=service contract e in
    let t=start.(i) in
    let bad what = refuse "event %d (%s): %s" i e.gate what in
    if t < 0 then bad "negative start";
    Array.iter (fun q -> if q < 0 then bad "negative operand") e.quantum;
    if Array.length (Array.of_list (List.sort_uniq compare (Array.to_list e.quantum)))
       <> Array.length e.quantum then bad "aliased operands";
    let ready=ref 0 and asap_ready=ref 0 in
    Array.iter (fun q -> ready:=max !ready (clock wire q); asap_ready:=max !asap_ready (clock asap q)) e.quantum;
    Array.iter (fun r -> ready:=max !ready (clock written r);
      asap_ready:=max !asap_ready (clock asap_written r)) e.reads;
    Array.iter (fun r -> ready:=max !ready (max (clock written r) (clock read r));
      asap_ready:=max !asap_ready (max (clock asap_written r) (clock asap_read r))) e.writes;
    if t < !ready then bad "starts before a source predecessor finishes";
    let f=t+s.ticks and af= !asap_ready+s.ticks in
    finish.(i)<-f;
    dependency_makespan:=max !dependency_makespan af;
    Array.iter (fun q -> Hashtbl.replace wire q f; Hashtbl.replace asap q af) e.quantum;
    Array.iter (fun r -> Hashtbl.replace read r (max f (clock read r));
      Hashtbl.replace asap_read r (max af (clock asap_read r))) e.reads;
    Array.iter (fun r -> Hashtbl.replace written r f; Hashtbl.remove read r;
      Hashtbl.replace asap_written r af; Hashtbl.remove asap_read r) e.writes;
    counts.(e.service)<-counts.(e.service)+1;
    busy.(e.service)<-busy.(e.service)+s.ticks) events;
  (* Per-service concurrency: a finish at t frees its slot for a start at t. *)
  let peak=Array.make services 0 in
  Array.iteri (fun k s -> if s.ticks > 0 then begin
        let marks=ref [] in
        Array.iteri (fun i e -> if e.service=k then
          marks:=(start.(i),1)::(finish.(i),-1):: !marks) events;
        let sorted=List.sort compare !marks in
        let level=ref 0 in
        List.iter (fun (_,d) -> level:= !level+d;
          (match s.capacity with
          | Some cap when !level > cap -> refuse "service %s exceeds its capacity %d" s.name cap
          | _ -> ());
          peak.(k)<-max peak.(k) !level) sorted end) contract.services;
  let makespan=Array.fold_left max 0 finish in
  (* Factory supply: requests in time order take the earliest ready factory. *)
  let requests=ref [] in
  Array.iteri (fun i e -> if (service contract e).ccz then requests:=start.(i):: !requests) events;
  let requests=List.sort compare !requests in
  let exit_state=match contract.factory with
    | None -> if requests <> [] then refuse "CCZ requests without factory supply"; [||]
    | Some f ->
        if Array.length state <> f.factories then refuse "factory state width";
        Array.iter (fun r -> if r < 0 || r > f.period then refuse "factory state outside [0,period]") state;
        let heap=Heap.of_array state in
        List.iter (fun t ->
          let r=Heap.pop heap in
          if r > t then refuse "CCZ consumed at %d before any factory is ready (%d)" t r;
          Heap.push heap (t+f.period)) requests;
        let out=Array.init f.factories (fun _ -> max 0 (Heap.pop heap - makespan)) in
        Array.sort compare out; out in
  { makespan; exit_state; service_events=counts; service_busy=busy; peak;
    ccz_requests=List.length requests; dependency_makespan= !dependency_makespan }

let normalize_state state = let s=Array.copy state in Array.sort compare s; s

(* ------------------------------------------------------------------------ *)
(* Installed PPM bodies. A measurement writes a raw outcome; its usable value
   is settled by a zero-duration classical event that also reads the Pauli
   frame of every measured qubit. Pauli frame updates are classical: they
   write a per-qubit frame record and never delay quantum work. Every prepare
   starts a fresh ancilla instance (SSA), and each call has its own `m`
   register, so reusing an index creates no false dependency. Guards are
   all-taken and undecided predicates take both alternatives. *)

let ppm_extract ?(event_limit=8_000_000) ?(skip_guarded=false) ~unknown_tables ~arrays ~classify
    (file : Qppm_ast.qppm_file) ~gadget ~arguments =
  let open Qppm_ast in
  let declarations=Hashtbl.create 64 in
  List.iter (fun (g : gadget) ->
    if Hashtbl.mem declarations g.gname then refuse "duplicate PPM gadget: %s" g.gname;
    Hashtbl.add declarations g.gname g) file.gadgets;
  let unknown=unknown_tables in
  let value env e = try symbolic ~arrays ~unknown env e with Withheld x ->
    refuse "unavailable input %s determines a PPM operand, bound or record" x in
  let plain env what e = natural what (value env e) in
  let ids=Hashtbl.create 4096 in
  let intern key = match Hashtbl.find_opt ids key with
    | Some i -> i | None -> let i=Hashtbl.length ids in Hashtbl.add ids key i; i in
  let frames=ref 0 and instances=ref 0 and records=ref None in
  let events=ref [] and count=ref 0 and calls=ref 0 and envelopes=ref 0 and guarded=ref 0 in
  let invocations=Hashtbl.create 16 in
  let emit gate quantum reads writes =
    incr count;
    if !count > event_limit then refuse "PPM event limit exceeded";
    if List.length (List.sort_uniq compare quantum) <> List.length quantum then
      refuse "PPM %s aliases its operands" gate;
    if reads <> [] then incr guarded;
    events:={gate;quantum=Array.of_list quantum;reads=Array.of_list reads;
      writes=Array.of_list writes;service=classify gate} :: !events in
  let rec run fuel env frame mapping ancillas reads p =
    let wire (f : pfactor) = match f.reg with
      | Q -> intern ("q",0,mapping (plain env "data operand" f.qubit))
      | Anc ->
          let k=plain env "ancilla operand" f.qubit in
          (match Hashtbl.find_opt ancillas k with
          | Some i -> intern ("anc",i,0)
          | None -> refuse "ancilla %d used before it is prepared" k) in
    let site (s : csite) settled =
      let v=value env s.cidx in
      let key=match s.creg with
        | C ->
            (match !records with
            | None -> records:=Some v.origin
            | Some o when o<>v.origin -> refuse "PPM macro mixes origin-relative and absolute records"
            | Some _ -> ());
            (if settled then "c" else "c-raw"),(if v.origin then 1 else 0),v.base
        | M -> (if settled then "m" else "m-raw"),frame,natural "outcome register" v in
      intern key in
    let selectors fs = List.filter_map (fun (f : pfactor) ->
      Option.map (fun s -> site s true) f.sel) fs in
    let run' = run fuel env frame mapping ancillas in
    match p with
    | Nop -> ()
    | App (a,b) -> run' reads a; run' reads b
    | ForRange (v,lo,hi,b) | ForRangeH (v,lo,hi,b) ->
        let lo=plain env "loop bound" lo and hi=plain env "loop bound" hi in
        for i=lo to hi-1 do
          run fuel ((v,Known (const i))::List.remove_assoc v env) frame mapping ancillas reads b
        done
    | ForRangeDown (v,hi,b) ->
        for i=plain env "loop bound" hi-1 downto 0 do
          run fuel ((v,Known (const i))::List.remove_assoc v env) frame mapping ancillas reads b
        done
    | Ite (c,a,b) ->
        (match decide ~arrays ~unknown env c with
        | true -> run' reads a
        | false -> run' reads b
        | exception Withheld _ -> incr envelopes; run' reads a; run' reads b)
    | Cond (s,b) | CondNot (s,b) -> if not skip_guarded then run' (site s true::reads) b
    | Embed (offset,b) ->
        let offset=plain env "embedding offset" offset in
        run fuel env frame (fun q -> mapping (checked_add q offset)) ancillas reads b
    | MeasP ([],_) -> ()
    | MeasP (fs,s) ->
        let wires=List.map wire fs in
        let raw=site s false in
        (* "M" is a joint Pauli-product measurement, "M1" a single-qubit one. *)
        emit (if List.length wires>1 then "M" else "M1") wires (selectors fs @ reads) [raw];
        emit "settle" [] (raw::List.map (fun w -> intern ("frame",w,0)) wires) [site s true]
    | Meas (q,dst) ->
        let w=intern ("q",0,mapping (plain env "data operand" q)) in
        let raw=site {cidx=dst;creg=C} false in
        emit "M1" [w] reads [raw];
        emit "settle" [] [raw;intern ("frame",w,0)] [site {cidx=dst;creg=C} true]
    | PrepMagic (species,start) ->
        let width,name=match species with
          | CczState -> 3,"prep:CCZ" | TState -> 1,"prep:T" | YPlus -> 1,"prep:Y"
          | AutoCczState -> refuse "AutoCCZ preparation has no service contract here" in
        let first=plain env "ancilla operand" start in
        let wires=List.init width (fun i ->
          incr instances; Hashtbl.replace ancillas (first+i) !instances;
          intern ("anc",!instances,0)) in
        emit name wires reads []
    | FrameP fs ->
        let wires=List.map wire fs in
        emit "frame" [] (selectors fs @ reads) (List.map (fun w -> intern ("frame",w,0)) wires)
    | ParityC (binder,n,src,_,dst) ->
        let sources=List.init (plain env "parity count" n) (fun i ->
          let env=(binder,Known (const i))::env in
          let v=value env src.cidx in
          intern ((match src.creg with C -> "c" | M -> "m"),
            (match src.creg with C -> (if v.origin then 1 else 0) | M -> frame),v.base)) in
        emit "parity" [] (sources @ reads) [site dst true]
    | Call (raw,args,placement) ->
        let values=List.map (fun a ->
          try Known (symbolic ~arrays ~unknown env a) with Withheld _ -> Hidden) args in
        let shift=match placement with
          | MapId -> 0 | MapShift e -> plain env "call shift" e in
        invoke (fuel-1) (fun q -> mapping (checked_add q shift)) reads raw values
    | FrameC _ -> refuse "Clifford frames have no PPM service contract"
    | PpmRot _ -> refuse "opaque rotation inside a timed PPM macro"
    | Gate _ | Rot _ -> refuse "unlowered circuit primitive in a PPM body"
  and invoke fuel mapping reads raw values =
    if fuel <= 0 then refuse "recursive PPM macro or excessive call depth";
    incr calls; incr frames;
    let name=Prog.callee_of raw in
    Hashtbl.replace invocations name (1+Option.value ~default:0 (Hashtbl.find_opt invocations name));
    let g=match Hashtbl.find_opt declarations name with
      | Some g -> g | None -> refuse "unknown PPM gadget: %s" name in
    if Prog.is_reversed raw then refuse "reversed PPM call: %s" name;
    if List.length values <> List.length g.gparams then refuse "PPM call arity: %s" name;
    run fuel (List.combine g.gparams values) !frames mapping (Hashtbl.create 16) reads g.gbody in
  if List.length (List.filter ((=) Record_origin) arguments) > 1 then refuse "more than one record origin";
  invoke 128 (fun q -> q) [] gadget (List.map (function
    | Value n -> if n < 0 then refuse "negative argument" else Known (const n)
    | Withheld_argument -> Hidden
    | Record_origin -> Known { origin=true; base=0 }) arguments);
  { events=Array.of_list (List.rev !events); calls= !calls;
    invocations=Hashtbl.fold (fun k v acc -> (k,v)::acc) invocations [] |> List.sort compare;
    envelopes= !envelopes; guarded_events= !guarded;
    relative_records=(!records=Some true) }

(* A structural signature of an event block: gate names and operand patterns
   up to a consistent renaming of wires and records in first-occurrence order.
   Two blocks with equal signatures have identical dependency structure. *)
let signature (events : event array) lo hi =
  let wires=Hashtbl.create 64 and records=Hashtbl.create 64 in
  let name tbl k = match Hashtbl.find_opt tbl k with
    | Some i -> i | None -> let i=Hashtbl.length tbl in Hashtbl.add tbl k i; i in
  List.init (hi-lo) (fun i ->
    let e=events.(lo+i) in
    e.gate,e.service,Array.map (name wires) e.quantum,
    Array.map (name records) e.reads,Array.map (name records) e.writes)
