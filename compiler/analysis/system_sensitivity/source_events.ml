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

(* origin * O + base, for the single macro-local record origin O.

   [rel] says how the value follows the placement of the unit's source cells. A
   unit is extracted once, with each variable that only places records at one
   base; a source cell must still be the program's cell wherever the unit is
   called. [Moved (cs, z, needs)]: the value is z + sum of c * (placement j)
   over the (j, c) of [cs], exactly, at every natural placement where each
   form (cs', z') of [needs] is not negative (a truncated subtraction inside
   did not truncate; the caller checks them at each placement); [base] is its
   value at the bases the unit was extracted at. [Fixed]: no placement enters it.
   [Unmovable]: a placement, or a base that is no cell placement, enters it in
   a way that is not such a sum. Only source-cell indices read [rel]; wires,
   bounds, bands and ancillas read [base], as before. *)
type form = (int * int) list * int
type rel = Fixed | Moved of (int * int) list * int * form list | Unmovable
type value = { origin : bool; base : int; rel : rel }
let const n = { origin=false; base=n; rel=Fixed }
(* Placement [j] of the unit's source cells, at the base [b]. *)
let placed j b = { origin=false; base=b; rel=Moved ([j,1],0,[]) }
(* A base that places bands and ancillas only: no source cell may read it. *)
let rebased b = { origin=false; base=b; rel=Unmovable }
type slot = Known of value | Hidden
type argument = Value of int | Withheld_argument | Record_origin
  | Placed of int * int   (* [placed j b] *)
  | Rebased of int        (* [rebased b] *)
let argument_slot = function
  | Value n -> if n < 0 then invalid_arg "source events: negative argument" else Known (const n)
  | Withheld_argument -> Hidden
  | Record_origin -> Known { origin=true; base=0; rel=Fixed }
  | Placed (j,b) -> Known (placed j b)
  | Rebased b -> Known (rebased b)

let rel_parts v = match v.rel with Fixed -> Some ([],v.base,[]) | Moved (c,z,n) -> Some (c,z,n) | Unmovable -> None
(* c * a + d * b over the placements, coefficients that cancel dropped *)
let rel_mix c a d b =
  let rec merge x y = match x,y with
    | [],l -> List.map (fun (j,k) -> j,d*k) l
    | l,[] -> List.map (fun (i,k) -> i,c*k) l
    | (i,k)::xs,(j,l)::ys ->
        if i < j then (i,c*k)::merge xs y else if j < i then (j,d*l)::merge x ys else (i,c*k+d*l)::merge xs ys in
  List.filter (fun (_,k) -> k<>0) (merge a b)
let rel_made c z needs = if c=[] && needs=[] then Fixed else Moved (c,z,needs)
let rel_sum a b = match rel_parts a,rel_parts b with
  | Some (ca,za,na),Some (cb,zb,nb) -> rel_made (rel_mix 1 ca 1 cb) (za+zb) (na @ nb)
  | _ -> Unmovable
(* Truncated subtraction: the plain difference wherever it is not negative.
   That holds at every placement when the subtrahend is fixed, at most the
   minuend's fixed part, and the minuend's coefficients are naturals;
   otherwise it becomes a need of the value. *)
let rel_diff a b = match rel_parts a,rel_parts b with
  | Some (ca,za,na),Some (cb,zb,nb) ->
      let c=rel_mix 1 ca (-1) cb and z=za-zb in
      let sure=cb=[] && z >= 0 && List.for_all (fun (_,k) -> k >= 0) ca in
      rel_made c (if c=[] then max 0 z else z) ((if sure || c=[] then [] else [c,z]) @ na @ nb)
  | _ -> Unmovable

let natural what v = if v.origin then refuse "%s depends on the record origin" what else v.base

let beyond_machine m =
  let k="overflow" in
  let rec has i = i+String.length k<=String.length m && (String.sub m i (String.length k)=k || has (i+1)) in
  has 0

(* The one record standing for every record index beyond the machine integers. *)
let merged_record = max_int - 3

let rec symbolic ~arrays ~unknown env e =
  let v = symbolic ~arrays ~unknown env in
  (* an operand's natural value, and whether no placement enters it *)
  let operand e = let x=v e in natural "arithmetic operand" x,x.rel=Fixed in
  let made ok n = if ok then const n else { (const n) with rel=Unmovable } in
  match e with
  | Lit n -> if n < 0 then refuse "negative literal" else const n
  | Var x -> (match List.assoc_opt x env with
      | Some (Known v) -> v
      | Some Hidden -> raise (Withheld x)
      | None -> refuse "unbound source input: %s" x)
  | Add (a,b) ->
      let a=v a and b=v b in
      if a.origin && b.origin then refuse "doubled record origin";
      { origin=a.origin || b.origin; base=checked_add a.base b.base; rel=rel_sum a b }
  | Sub (a,b) ->
      let a=v a and b=v b in
      (match a.origin,b.origin with
      | true,true | false,false -> { (const (max 0 (a.base-b.base))) with rel=rel_diff a b }
      | false,true -> refuse "subtraction of the record origin"
      | true,false ->
          if a.base < b.base then refuse "record-origin subtraction may truncate";
          { origin=true; base=a.base-b.base; rel=rel_diff a b })
  | Mul (a,b) ->
      (match v a,v b with
      | { origin=false; base=0; rel=Fixed },_ | _,{ origin=false; base=0; rel=Fixed } -> const 0
      | { origin=false; base=1; rel=Fixed },x | x,{ origin=false; base=1; rel=Fixed } -> x
      | { origin=false; base=x; rel=rx },{ origin=false; base=y; rel=ry } ->
          let scaled k c z needs = Moved (List.map (fun (i,n) -> i,n*k) c,z*k,needs) in
          { (const (checked_mul x y)) with rel=(match rx,ry with
            | Fixed,Fixed -> Fixed
            | Fixed,Moved (c,z,n) -> scaled x c z n
            | Moved (c,z,n),Fixed -> scaled y c z n
            | _ -> Unmovable) }
      | _ -> refuse "scaled record origin")
  | Pow (a,b) -> let x,fx=operand a in let y,fy=operand b in made (fx && fy) (checked_pow x y)
  (* A divisor beyond the machine integers exceeds every natural here: the
     quotient is 0 and the remainder the dividend (a bit far above a constant). *)
  | Div (a,b) ->
      let x,fx=operand a in
      (match operand b with
      | y,fy -> if y=0 then refuse "division by zero" else made (fx && fy) (x/y)
      | exception Gexpr.Refused m when beyond_machine m -> made fx 0)
  | Mod (a,b) ->
      let x,fx=operand a in
      (match operand b with
      | y,fy -> if y=0 then refuse "remainder by zero" else made (fx && fy) (x mod y)
      | exception Gexpr.Refused m when beyond_machine m -> made fx x)
  | Arr (name,i) ->
      let i,fi=operand i in
      if List.mem name unknown then raise (Withheld name);
      (match arrays name i with
      | Some n when n >= 0 -> made fi n
      | _ -> refuse "unavailable table cell %s[%d]" name i)
  | TableMax (name,bound) ->
      if List.mem name unknown then raise (Withheld name);
      let upper,fu=operand bound in
      let rec go i acc = if i >= upper then acc else
        match arrays name i with
        | Some n when n >= 0 -> go (i+1) (max acc n)
        | _ -> refuse "unavailable table cell %s[%d]" name i in
      made fu (go 0 0)
  | IfLt (x,y,a,b) ->
      let x,fx=operand x in let y,fy=operand y in
      let r=if x < y then v a else v b in
      if fx && fy then r else { r with rel=Unmovable }
  | Sum (binder,bound,body) ->
      let upper,fu=operand bound in
      let fixed=ref fu in
      let rec go i acc = if i >= upper then acc else
        let x=symbolic ~arrays ~unknown ((binder,Known (const i))::env) body in
        if x.rel<>Fixed then fixed:=false;
        go (i+1) (checked_add acc (natural "bounded sum" x)) in
      let total=go 0 0 in
      made !fixed total
  | RecBand _ -> refuse "record band used as a source operand"

(* A call's argument: its value, or withheld when a table hides it or it lies
   beyond the machine integers (textbook Shor's constants a^(2^j) mod N at a
   2,048-bit N); a withheld argument is taken both ways where it decides. *)
let known_or_hidden ~arrays ~unknown env a =
  try Known (symbolic ~arrays ~unknown env a) with
  | Withheld _ -> Hidden
  | Gexpr.Refused m when beyond_machine m -> Hidden

(* Natural-number bounds of an expression whose unavailable table cells may
   be any natural: (lower, Some upper) or (lower, None) when unbounded.
   Subtraction truncates at zero, as in the source language. *)
let rec interval ~arrays ~unknown env e =
  let iv = interval ~arrays ~unknown env in
  (* An unavailable input is some natural number. *)
  let exact () = match symbolic ~arrays ~unknown env e with
    | v -> if v.origin then refuse "record origin in a bounded expression"; v.base,Some v.base
    | exception Withheld _ -> 0,None in
  let up f a b = match a,b with Some a,Some b -> Some (f a b) | _ -> None in
  match e with
  | Lit _ | Var _ -> exact ()
  | Arr (name,_) | TableMax (name,_) when List.mem name unknown -> 0,None
  | Arr _ | TableMax _ -> exact ()
  | Add (a,b) -> let (la,ua)=iv a and (lb,ub)=iv b in checked_add la lb,up checked_add ua ub
  | Sub (a,b) -> let (la,ua)=iv a and (lb,ub)=iv b in
      (match ub with Some ub -> max 0 (la-ub) | None -> 0),Option.map (fun ua -> max 0 (ua-lb)) ua
  | Mul (a,b) -> let (la,ua)=iv a and (lb,ub)=iv b in
      checked_mul la lb,(match ua,ub with
        | Some 0,_ | _,Some 0 -> Some 0 | _ -> up checked_mul ua ub)
  | Mod (a,m) -> let (_,ua)=iv a and (lm,um)=iv m in
      if lm=0 then refuse "remainder by a possibly zero modulus";
      0,(match ua,um with
        | Some ua,Some um -> Some (min ua (um-1)) | Some ua,None -> Some ua
        | None,Some um -> Some (um-1) | None,None -> None)
  | Div (a,b) ->
      (* An unbounded natural divided by anything nonzero stays in [0,inf). *)
      (match iv a with
      | 0,None -> 0,None
      | la,ua -> let (lb,ub)=iv b in
          if lb=0 then refuse "division by a possibly zero divisor";
          (match ub with Some ub -> la/ub | None -> 0),Option.map (fun ua -> ua/lb) ua)
  | IfLt (_,_,a,b) -> let (la,ua)=iv a and (lb,ub)=iv b in min la lb,up max ua ub
  (* A power beyond the machine integers is at least max_int. *)
  | Pow _ -> (try exact () with Gexpr.Refused _ -> max_int,None)
  | Sum _ | RecBand _ -> exact ()

let decide ~arrays ~unknown env p =
  let n e = natural "predicate" (symbolic ~arrays ~unknown env e) in
  match p with
  | PIsZero e -> n e = 0
  | PNonzero e -> n e <> 0
  | PTestBit (e,k) ->
      let x=n e and bit=n k in
      bit < Sys.int_size-1 && (x lsr bit) land 1 = 1

(* The source cells of a unit that move with its placement, for the extractors
   whose record identifiers are integers: cell k of the table has the index
   z + sum of c * (placement j) ([Moved]); an event names it by an identifier
   from [moved_base] on. *)
(* A set of needs: [cell_needs] lists each need once, newest first, and a
   membership test on that list made a unit with many moved cells quadratic
   (Pinnacle's program row: 13 hours in [List.mem] against 4 minutes). *)
module Form_set = Hashtbl.Make (struct
  type t = form
  let equal = ( = )
  let hash f = Hashtbl.hash_param 256 1024 f
end)
let add_needs seen (needs : form list ref) added =
  List.iter (fun n -> if not (Form_set.mem seen n) then (Form_set.add seen n (); needs:=n :: !needs)) added
type cell_table = { cell_index : (form, int) Hashtbl.t; cell_forms : (int, form) Hashtbl.t;
  mutable cell_needs : form list; cell_seen : unit Form_set.t }
let cell_table () = { cell_index=Hashtbl.create 16; cell_forms=Hashtbl.create 16; cell_needs=[];
  cell_seen=Form_set.create 16 }
let moved_cell (t : cell_table option) what (v : value) = match v.rel,t with
  | Fixed,_ -> None
  | Moved (c,z,needs),Some t ->
      let r=ref t.cell_needs in add_needs t.cell_seen r needs; t.cell_needs<- !r;
      Some (match Hashtbl.find_opt t.cell_index (c,z) with
        | Some k -> k
        | None -> let k=Hashtbl.length t.cell_index in
            Hashtbl.add t.cell_index (c,z) k; Hashtbl.add t.cell_forms k (c,z); k)
  | Moved _,None -> refuse "%s moves with a record placement, and this extraction places none" (what ())
  | Unmovable,_ -> refuse "%s does not move with its record placement" (what ())
(* Program records: a moved cell is [prog_moved_base + k]. *)
let prog_moved_base = 1 lsl 60
(* The record a wide parity reads (`walk wide-parities`): every program record.
   Only an extraction with [wide_parity] emits it, and there a program record of
   that index is refused. *)
let prog_all_records = max_int - 4
(* PPM records: a moved cell has the base [ppm_moved_base + k] in its identifier. *)
let ppm_moved_base = 1 lsl 54
(* `walk one-record <root>`: the one record that stands for every source cell
   named inside the root's call subtree (Qppm_plan.one_record_gadgets). The
   planner refuses a program whose cells reach this index elsewhere. *)
let ppm_one_record = 1 lsl 53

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

(* [globals]: the program's declared parameters at the input, visible in every
   frame below its formals (a gadget may read `params` it does not take). *)
(* [cells]: the table of the unit's moved source cells. [probe]: a guard with
   an empty body is one zero-time event on no wire that reads the guard's
   records (the records a unit cut out from under that guard waits for). *)
(* [wide_parity]: a parity guard over more than this many records reads
   prog_all_records instead of each, under the rule of ppm_extract: a record
   written before it in the unit is read by it as well, and a record written
   after it in the unit is refused. *)
let extract ?(globals=[]) ?cells ?(probe=false) ?(wide_parity=max_int) options ~arrays (file : Prog.prog_file) ~gadget ~arguments =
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
  let wide_read=ref false and written=Hashtbl.create 64 and written_list=ref [] in
  let wide_cache=ref ([||],-1,[||]) in
  (* A record index beyond the machine integers only names a record: every such
     record is merged into one, which adds dependencies and removes none. *)
  let record env e =
    match value env e with
    | exception Gexpr.Refused m when beyond_machine m -> merged_record
    | v ->
    (match !records with
    | None -> records:=Some v.origin
    | Some origin when origin <> v.origin ->
        refuse "macro mixes origin-relative and absolute records"
    | Some _ -> ());
    match moved_cell cells (fun () -> Printf.sprintf "a record index (%s)" (Gexpr.pp e)) v with
    | Some k -> prog_moved_base+k
    | None ->
        (* under `walk wide-parities` the sentinel's index names no record of the program *)
        if wide_parity < max_int && v.base = prog_all_records then
          refuse "a record index is the wide-parity sentinel's (%d)" prog_all_records;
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
    if !wide_read && Array.length writes > 0 then
      refuse "a program record written after a wide parity in one unit";
    (* the events of one guard body share their reads array, and so its extension *)
    let reads=if wide_parity = max_int then reads else begin
      let last,count,extended= !wide_cache in
      if last == reads && count = Hashtbl.length written then (wide_read:=true; extended)
      else if Array.mem prog_all_records reads then begin
        let extended=Array.append reads (Array.of_list (List.rev !written_list)) in
        wide_cache:=(reads,Hashtbl.length written,extended); wide_read:=true; extended
      end else reads end in
    if wide_parity < max_int then Array.iter (fun r -> if not (Hashtbl.mem written r) then begin
      Hashtbl.add written r (); written_list:=r :: !written_list end) writes;
    events:={ gate; quantum=Array.of_list quantum; reads; writes;
      service=options.classify ~stack gate } :: !events in
  let rec run fuel env mapping controls reads stack p =
    let wire e = mapping (plain env "quantum operand" e) in
    let emit gate quantum writes = emit stack gate quantum reads writes in
    match p with
    | Prog.CSkip -> if probe && Array.length reads > 0 then emit "guard" [] [||]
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
        let n=plain env "parity count" n in
        let sites=if n > wide_parity then [|prog_all_records|] else Array.init n (fun i ->
          record ((binder,Known (const i))::env) site) in
        run fuel env mapping controls (Array.append reads sites) stack b
    | CCall (raw,args,placement) ->
        if controls <> [] then refuse "quantum-controlled call has no service contract";
        let values=List.map (fun a ->
          known_or_hidden ~arrays ~unknown env a) args in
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
    run fuel ((Prog.rec_base_var,Known (const 0))::List.combine declaration.dparams values @ globals)
      mapping [] reads (name::stack) body in
  let origins=List.length (List.filter ((=) Record_origin) arguments) in
  if origins > 1 then refuse "more than one record origin";
  invoke 128 (fun q -> q) [||] [] gadget (List.map argument_slot arguments);
  { events=Array.of_list (List.rev !events); calls= !calls;
    invocations=Hashtbl.fold (fun k v acc -> (k,v)::acc) invocations [] |> List.sort compare;
    envelopes= !envelopes; guarded_events= !guarded;
    relative_records=(!records=Some true) }

(* ------------------------------------------------------------------------ *)
(* Services: the duration of each class of event, in integer ticks of tick_ns.
   Service 0 is the ideal zero-duration service. *)

type service = { name : string; ticks : int }
type contract = { tick_ns : Q.t; services : service array }

let ideal = { name="ideal"; ticks=0 }

let validate contract =
  if Q.sign contract.tick_ns <= 0 then refuse "nonpositive tick";
  if Array.length contract.services = 0 || contract.services.(0) <> ideal then
    refuse "service 0 must be the ideal zero-duration service";
  Array.iter (fun s -> if s.ticks < 0 then refuse "negative service duration: %s" s.name) contract.services

(* ------------------------------------------------------------------------ *)
(* Installed PPM bodies. A measurement writes a raw outcome; its usable value
   is settled by a zero-duration classical event that also reads the Pauli
   frame of every measured qubit. Pauli frame updates are classical: they
   write a per-qubit frame record and never delay quantum work. Every prepare
   starts a fresh ancilla instance (SSA), and each call has its own `m`
   register, so reusing an index creates no false dependency. Guards are
   all-taken and undecided predicates take both alternatives. *)

(* Identifiers are arithmetic, so no table grows with the number of events.
   Wires: data qubit q is 2q; ancilla instance i of call frame f is
   2((f lsl 24) lor i)+1. Records: (payload lsl 3) lor tag, with tags
   0/1 raw/settled source record (payload base*2+origin), 2/3 raw/settled
   outcome record (payload (f lsl 33) lor k; an index k beyond 33 bits names
   one merged outcome of its frame, which adds dependencies only) and 4 the
   Pauli frame of a wire
   (payload the wire). Ancillas and outcome records are local to their frame. *)
let anc_wire frame i =
  if frame >= 1 lsl 34 || i >= 1 lsl 24 then refuse "ancilla identifier overflow";
  2*((frame lsl 24) lor i)+1
let source_record ~settled origin base =
  if base >= 1 lsl 55 then refuse "record identifier overflow";
  (((base lsl 1) lor (if origin then 1 else 0)) lsl 3) lor (if settled then 1 else 0)
let outcome_record ~settled frame k =
  if frame >= 1 lsl 26 || k < 0 then refuse "outcome identifier overflow";
  let k=if k >= 1 lsl 33 then (1 lsl 33)-1 else k in
  (((frame lsl 33) lor k) lsl 3) lor (if settled then 3 else 2)
let frame_record wire = (wire lsl 3) lor 4
(* Tag 5: every program record at once, the record a wide parity reads under
   `walk wide-parities` (Longest_path.Program_all). *)
let all_program_records = 5
(* The call frame owning a frame-local identifier, if any. *)
let wire_frame w = if w land 1=1 then Some ((w lsr 1) lsr 24) else None
let ppm_ancilla w = w land 1=1
let record_frame r = match r land 7 with
  | 2 | 3 -> Some ((r lsr 3) lsr 33)
  | 4 -> wire_frame (r lsr 3)
  | _ -> None

(* With [rotations], a synthesized rotation `ppmrot(θ) P with k magic states`
   becomes k sequential "rot:T" events on its axis wires, one T-teleport step
   each; otherwise it is refused as opaque. *)
(* [wide_parity]: a parity over more than this many program records reads
   every program record at once (all_program_records) instead of each; a
   program record written after it in the same unit is refused, since nothing
   in the unit would order the two. One written before it in the unit is read
   by it as well: across units all_program_records stands for every program
   record, but inside a unit only the records an event names order it. *)
(* [one_record] (`walk one-record`): a gadget name (a run's "owner#k" as given)
   whose source records, raw and settled, are one record each
   ([ppm_one_record]); a parity over them reads that one record. *)
let ppm_extract ?(globals=[]) ?(event_limit=8_000_000) ?(skip_guarded=false) ?(rotations=false) ?sink ?(on_exit=fun _ -> ())
    ?(wide_parity=max_int) ?cells ?one_record
    ~unknown_tables ~arrays ~classify (file : Qppm_ast.qppm_file) ~gadget ~arguments =
  let open Qppm_ast in
  let declarations=Hashtbl.create 64 in
  List.iter (fun (g : gadget) ->
    if Hashtbl.mem declarations g.gname then refuse "duplicate PPM gadget: %s" g.gname;
    Hashtbl.add declarations g.gname g) file.gadgets;
  let unknown=unknown_tables in
  let value env e = try symbolic ~arrays ~unknown env e with Withheld x ->
    refuse "unavailable input %s determines a PPM operand, bound or record" x in
  let plain env what e = natural what (value env e) in
  let outcome_index env e =
    try plain env "outcome register" e with Gexpr.Refused m when beyond_machine m -> max_int in
  let frames=ref 0 and records=ref None in
  let events=ref [] and count=ref 0 and calls=ref 0 and envelopes=ref 0 and guarded=ref 0 in
  let wide_read=ref false in
  (* the program records written so far in the unit, for a wide parity after them *)
  let written=Hashtbl.create 64 and written_list=ref [] in
  let invocations=Hashtbl.create 16 in
  let emit active stack gate quantum reads writes =
    incr count;
    if sink=None && !count > event_limit then refuse "PPM event limit exceeded";
    if List.length (List.sort_uniq compare quantum) <> List.length quantum then
      refuse "PPM %s aliases its operands" gate;
    if reads <> [] then incr guarded;
    if !wide_read && List.exists (fun r -> r land 7=0 || r land 7=1) writes then
      refuse "a program record written after a wide parity in one unit";
    let reads=if List.mem all_program_records reads then begin
        wide_read:=true; reads @ List.rev !written_list
      end else reads in
    List.iter (fun r -> if (r land 7=0 || r land 7=1) && not (Hashtbl.mem written r) then begin
      Hashtbl.add written r (); written_list:=r :: !written_list end) writes;
    let e={gate;quantum=Array.of_list quantum;reads=Array.of_list reads;
      writes=Array.of_list writes;service=classify gate} in
    match sink with
    | Some f -> f ~frames:active ~stack e
    | None -> events:=e :: !events in
  let merged stack = match one_record,stack with Some f,g::_ -> f g | _ -> false in
  let rec run fuel env frame active stack mapping ancillas reads p =
    let emit = emit active stack in
    let wire (f : pfactor) = match f.reg with
      | Q -> 2*mapping (plain env "data operand" f.qubit)
      | Anc ->
          let k=plain env "ancilla operand" f.qubit in
          (match Hashtbl.find_opt ancillas k with
          | Some i -> anc_wire frame i
          | None -> refuse "ancilla %d used before it is prepared" k) in
    (* Record and outcome indices beyond the machine integers name one merged
       record (outcome) each: merging adds dependencies only. *)
    let site (s : csite) settled = match s.creg with
      | C when merged stack -> source_record ~settled false ppm_one_record
      | C ->
          (match value env s.cidx with
          | exception Gexpr.Refused m when beyond_machine m -> source_record ~settled false ((1 lsl 55)-1)
          | v ->
          (match !records with
          | None -> records:=Some v.origin
          | Some o when o<>v.origin -> refuse "PPM macro mixes origin-relative and absolute records"
          | Some _ -> ());
          (match moved_cell cells (fun () -> Printf.sprintf "a source record's index (%s)" (Gexpr.pp s.cidx)) v with
           | Some k -> source_record ~settled false (ppm_moved_base+k)
           | None -> source_record ~settled v.origin (min v.base ((1 lsl 55)-1))))
      | M -> outcome_record ~settled frame (outcome_index env s.cidx) in
    let selectors fs = List.filter_map (fun (f : pfactor) ->
      Option.map (fun s -> site s true) f.sel) fs in
    let continue_with = run fuel env frame active stack mapping ancillas in
    let bind v i = run fuel ((v,Known (const i))::List.remove_assoc v env) frame active stack mapping ancillas in
    match p with
    | Nop -> ()
    | App (a,b) -> continue_with reads a; continue_with reads b
    | ForRange (v,lo,hi,b) | ForRangeH (v,lo,hi,b) ->
        let lo=plain env "loop bound" lo and hi=plain env "loop bound" hi in
        for i=lo to hi-1 do bind v i reads b done
    | ForRangeDown (v,hi,b) ->
        for i=plain env "loop bound" hi-1 downto 0 do bind v i reads b done
    | Ite (c,a,b) ->
        (match decide ~arrays ~unknown env c with
        | true -> continue_with reads a
        | false -> continue_with reads b
        | exception Withheld _ -> incr envelopes; continue_with reads a; continue_with reads b)
    | Cond (s,b) | CondNot (s,b) -> if not skip_guarded then continue_with (site s true::reads) b
    | Embed (offset,b) ->
        let offset=plain env "embedding offset" offset in
        run fuel env frame active stack (fun q -> mapping (checked_add q offset)) ancillas reads b
    | MeasP ([],_) -> ()
    | MeasP (fs,s) ->
        let wires=List.map wire fs in
        let raw=site s false in
        (* "M" is a joint Pauli-product measurement, "M1" a single-qubit one. *)
        emit (if List.length wires>1 then "M" else "M1") wires (selectors fs @ reads) [raw];
        emit "settle" [] (raw::List.map frame_record wires) [site s true]
    | Meas (q,dst) ->
        let w=2*mapping (plain env "data operand" q) in
        let raw=site {cidx=dst;creg=C} false in
        emit "M1" [w] reads [raw];
        emit "settle" [] [raw;frame_record w] [site {cidx=dst;creg=C} true]
    | PrepMagic (species,start) ->
        let width,name=match species with
          | CczState -> 3,"prep:CCZ" | TState -> 1,"prep:T" | YPlus -> 1,"prep:Y"
          | AutoCczState -> 9,"prep:AutoCCZ" in
        let first=plain env "ancilla operand" start in
        (* Key -1 holds the frame's instance counter; ancilla indices are naturals. *)
        let wires=List.init width (fun i ->
          let instance=1+Option.value ~default:0 (Hashtbl.find_opt ancillas (-1)) in
          Hashtbl.replace ancillas (-1) instance;
          Hashtbl.replace ancillas (first+i) instance;
          anc_wire frame instance) in
        emit name wires reads []
    | FrameP fs ->
        let wires=List.map wire fs in
        emit "frame" [] (selectors fs @ reads) (List.map frame_record wires)
    | ParityC (_,n,{creg=C;_},_,dst) when merged stack ->
        let sources=if plain env "parity count" n > 0 then [source_record ~settled:true false ppm_one_record] else [] in
        emit "parity" [] (sources @ reads) [site dst true]
    | ParityC (_,n,{creg=C;_},_,dst) when plain env "parity count" n > wide_parity ->
        emit "parity" [] (all_program_records :: reads) [site dst true]
    | ParityC (binder,n,src,_,dst) ->
        let sources=List.init (plain env "parity count" n) (fun i ->
          let env=(binder,Known (const i))::env in
          match src.creg with
          | C -> let v=value env src.cidx in
              (match moved_cell cells (fun () -> Printf.sprintf "a source record's index (%s)" (Gexpr.pp src.cidx)) v with
               | Some k -> source_record ~settled:true false (ppm_moved_base+k)
               | None -> source_record ~settled:true v.origin v.base)
          | M -> outcome_record ~settled:true frame (outcome_index env src.cidx)) in
        emit "parity" [] (sources @ reads) [site dst true]
    | Call (raw,args,placement) ->
        let values=List.map (fun a ->
          known_or_hidden ~arrays ~unknown env a) args in
        let shift=match placement with
          | MapId -> 0 | MapShift e -> plain env "call shift" e in
        invoke (fuel-1) active stack (fun q -> mapping (checked_add q shift)) reads raw values
    | FrameC _ -> refuse "Clifford frames have no PPM service contract"
    | PpmRot r when rotations ->
        let wires=List.map wire r.paxis in
        for _=1 to plain env "rotation T count" r.pmagic do emit "rot:T" wires reads [] done
    | PpmRot _ -> refuse "opaque rotation inside a timed PPM macro"
    | Gate _ | Rot _ -> refuse "unlowered circuit primitive in a PPM body"
  and invoke fuel active stack mapping reads raw values =
    if fuel <= 0 then refuse "recursive PPM macro or excessive call depth";
    incr calls; incr frames;
    let frame= !frames in
    let name=Prog.callee_of raw in
    Hashtbl.replace invocations name (1+Option.value ~default:0 (Hashtbl.find_opt invocations name));
    let g=match Hashtbl.find_opt declarations name with
      | Some g -> g | None -> refuse "unknown PPM gadget: %s" name in
    if Prog.is_reversed raw then refuse "reversed PPM call: %s" name;
    if List.length values <> List.length g.gparams then refuse "PPM call arity: %s" name;
    run fuel (List.combine g.gparams values @ globals) frame (frame::active) (name::stack) mapping
      (Hashtbl.create 16) reads g.gbody;
    on_exit frame in
  if List.length (List.filter ((=) Record_origin) arguments) > 1 then refuse "more than one record origin";
  invoke 128 [] [] (fun q -> q) [] gadget (List.map argument_slot arguments);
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

(* ------------------------------------------------------------------------ *)
(* Streaming classification of an installed PPM body into Toffoli templates
   and zero-duration runs. A fixed-length block opens at every [block_start]
   event and must equal the canonical template signature; every call of a
   [call_gadgets] entry is one template with its own canonical signature.
   Template events receive [timed] services, and the event that draws the
   factory unit is joined to the template's data wires, so it starts when
   the Toffoli can start. Every other event is zero-duration; a maximal run
   of them becomes one event with the union of its operands, which is a
   valid way to schedule the run (all at one instant). A frame-local
   ancilla or record is dropped from a merged run only when its whole call
   frame lived inside the run, never appeared in a template, and has
   returned: no later event can name it. *)

type template_rule = {
  block_start : string;
  block_length : int;
  block_signature : (string * int * int array * int array * int array) list;
  call_gadgets : (string * (string * int * int array * int array * int array) list) list;
  timed : string -> int;
  consumer : int;
  (* Some service: each call template is checked, then replaced by one event
     of that service on its data wires (a Toffoli kept at its logical service). *)
  collapse_calls : int option;
}

type template_stream = {
  stream_events : event array;
  block_templates : int;
  call_templates : int;
  merged_runs : int;
  streamed : int;
}

let template_stream ?(merge_threshold=4096) rule ~extract =
  let out=ref [] and blocks=ref 0 and call_blocks=ref 0 and runs=ref 0 and streamed=ref 0 in
  let run_id=ref 0 in
  (* Per frame: the free run in which it was first seen (-1 if first seen in
     a template), whether it ever appeared in a template, and whether it has
     returned. *)
  let first_run=Hashtbl.create 64 and templated=Hashtbl.create 64 and exited=Hashtbl.create 64 in
  let see_frames frames in_template =
    List.iter (fun f ->
      if not (Hashtbl.mem first_run f) then Hashtbl.add first_run f (if in_template then -1 else !run_id);
      if in_template then Hashtbl.replace templated f ()) frames in
  let droppable frame = match frame with
    | None -> false
    | Some f -> Hashtbl.mem exited f && not (Hashtbl.mem templated f)
        && Hashtbl.find_opt first_run f = Some !run_id in
  (* A run is kept event by event unless it exceeds [merge_threshold]; it is
     then merged into two zero-duration events: unguarded quantum operations
     first, then classical and guarded work. An unguarded quantum event that
     shares a wire or record with earlier second-group work joins the second
     group, so the first group never depends on the second. *)
  let group () = Hashtbl.create 1024,Hashtbl.create 1024,Hashtbl.create 1024,Hashtbl.create 1024 in
  let first=group () and second=group () in
  let second_wires=Hashtbl.create 1024 and second_records=Hashtbl.create 1024 in
  let buffer=ref [] and pending=ref 0 and merging=ref false in
  let add_to (q,r,w,written) (e:event) =
    Array.iter (fun x -> Hashtbl.replace q x ()) e.quantum;
    Array.iter (fun x -> if not (Hashtbl.mem written x) then Hashtbl.replace r x ()) e.reads;
    Array.iter (fun x -> Hashtbl.replace w x (); Hashtbl.replace written x ()) e.writes in
  let merge (e:event) =
    if Array.length e.quantum > 0 && Array.length e.reads = 0
       && not (Array.exists (Hashtbl.mem second_wires) e.quantum)
       && not (Array.exists (Hashtbl.mem second_records) e.writes) then add_to first e
    else begin
      add_to second e;
      Array.iter (fun w -> Hashtbl.replace second_wires w ()) e.quantum;
      Array.iter (fun r -> Hashtbl.replace second_records r ()) (Array.append e.reads e.writes)
    end in
  let emit_group (q,r,w,written) =
    let keys tbl keep = Hashtbl.fold (fun k () acc -> if keep k then k::acc else acc) tbl []
      |> List.sort compare |> Array.of_list in
    let quantum=keys q (fun w -> not (droppable (wire_frame w))) in
    let reads=keys r (fun _ -> true) in
    let writes=keys w (fun r -> not (droppable (record_frame r))) in
    if Array.length quantum+Array.length reads+Array.length writes > 0 then begin
      out:={gate="free";quantum;reads;writes;service=0} :: !out; incr runs end;
    List.iter Hashtbl.reset [q;w] ; Hashtbl.reset r; Hashtbl.reset written in
  let flush () =
    if !merging then begin
      emit_group first; emit_group second;
      Hashtbl.reset second_wires; Hashtbl.reset second_records; merging:=false
    end else List.iter (fun e -> out:={e with service=0} :: !out) (List.rev !buffer);
    buffer:=[]; pending:=0; incr run_id in
  let add_free (e:event) =
    incr pending;
    if !merging then merge e
    else begin
      buffer:=e :: !buffer;
      if !pending > merge_threshold then begin
        merging:=true; List.iter merge (List.rev !buffer); buffer:=[] end
    end in
  (* Emit a checked template: services from the rule, consumer joined to data. *)
  let emit_template ?collapse (buffer:event list) canonical consumer_gate =
    let events=Array.of_list (List.rev buffer) in
    if signature events 0 (Array.length events) <> canonical then
      refuse "installed Toffoli template instance differs from its canonical template";
    let prepared=Hashtbl.create 16 in
    Array.iter (fun (e:event) -> if String.length e.gate > 5 && String.sub e.gate 0 5="prep:" then
      Array.iter (fun w -> Hashtbl.replace prepared w ()) e.quantum) events;
    let data=Hashtbl.create 16 in
    Array.iter (fun (e:event) -> Array.iter (fun w ->
      if not (Hashtbl.mem prepared w) then Hashtbl.replace data w ()) e.quantum) events;
    match collapse with
    | Some service ->
        let quantum=Hashtbl.fold (fun w () acc -> w::acc) data [] |> List.sort compare |> Array.of_list in
        out:={gate="toffoli";quantum;reads=[||];writes=[||];service} :: !out
    | None ->
    let consumer_index=ref (-1) in
    Array.iteri (fun i (e:event) -> if !consumer_index<0 && e.gate=consumer_gate then consumer_index:=i) events;
    if !consumer_index<0 then refuse "template has no factory-drawing event";
    Array.iteri (fun i (e:event) ->
      let e=if i= !consumer_index then
        let extra=Hashtbl.fold (fun w () acc -> if Array.mem w e.quantum then acc else w::acc) data [] in
        {e with quantum=Array.append e.quantum (Array.of_list (List.sort compare extra));service=rule.consumer}
      else {e with service=rule.timed e.gate} in
      out:=e :: !out) events in
  let block=ref None and call=ref None in
  let finish_call () = match !call with
    | None -> ()
    | Some (name,_,buffer) ->
        call:=None; incr call_blocks;
        emit_template ?collapse:rule.collapse_calls buffer (List.assoc name rule.call_gadgets) "prep:T" in
  let sink ~frames ~stack (e:event) =
    incr streamed;
    let innermost=match frames with f::_ -> f | [] -> -1 in
    let call_name=match stack with g::_ when List.mem_assoc g rule.call_gadgets -> Some g | _ -> None in
    (match !call with
    | Some (_,f,_) when f<>innermost -> finish_call ()
    | _ -> ());
    match !block,!call,call_name with
    | Some (f,remaining,buffer),_,_ ->
        if f<>innermost then refuse "Toffoli template block interrupted by another call frame";
        see_frames frames true;
        let buffer=e::buffer in
        if remaining=1 then begin
          block:=None; incr blocks;
          emit_template buffer rule.block_signature rule.block_start
        end else block:=Some (f,remaining-1,buffer)
    | None,Some (name,f,buffer),_ ->
        see_frames frames true; call:=Some (name,f,e::buffer)
    | None,None,Some name ->
        flush (); see_frames frames true; call:=Some (name,innermost,[e])
    | None,None,None when e.gate=rule.block_start ->
        flush (); see_frames frames true;
        if rule.block_length=1 then begin incr blocks; emit_template [e] rule.block_signature rule.block_start end
        else block:=Some (innermost,rule.block_length-1,[e])
    | None,None,None -> see_frames frames false; add_free e in
  let on_exit f =
    (match !call with Some (_,g,_) when g=f -> finish_call () | _ -> ());
    Hashtbl.replace exited f () in
  extract ~sink ~on_exit;
  if !block<>None then refuse "Toffoli template block truncated at the end of the macro";
  finish_call ();
  flush ();
  { stream_events=Array.of_list (List.rev !out); block_templates= !blocks;
    call_templates= !call_blocks; merged_runs= !runs; streamed= !streamed }

(* ------------------------------------------------------------------------ *)
(* Installed QEC bodies. A merge and its extraction form one joint event on the
   merged blocks, lasting its rounds; a logical measurement is one readout; a
   decode settles each band it names after reading the Pauli frames of the
   blocks that wrote it. A magic request fills freshly allocated
   logical-ancilla blocks. Data block q is wire 2q; logical-ancilla blocks are
   local to their call frame and fresh at each allocation (odd wires, as in
   ppm_extract). Records are bands local to their frame, plus absolute source
   cells. Guards are all-taken and undecided fan-out masks select every
   member. An event belongs to a Toffoli request when it touches the blocks a
   CCZ or AutoCCZ request filled, or reads an outcome such an event wrote;
   [classify] receives that flag. Gate names carry the rounds they take.
   Each magic request is a zero-time "request" event on the data blocks its
   Toffoli touches, followed by the production of the state on its own
   blocks: a state is asked for when its data are free, never ahead.
   The blocks of a request are those of the events on its state's blocks (the
   state never leaves its unit, so these are the same in every cut of a
   stage) and, beyond them, those of every event of the unit that reads,
   through any chain of records, what such an event wrote: an
   over-approximation, which only adds dependencies and whose reach ends with
   the unit, so a coarser cut of a stage can give a longer path than a finer one.
   Program qubits are the blocks of LogicData, from the macro's placement 0.
   With [intern_data], every block of a
   family other than the fresh-block families is its own wire, a block holding
   several logical qubits included (operations on one block never overlap), and
   a logical-ancilla block allocated outside this unit is fresh on first use.
   The fresh-block families are `LogicalAncilla` and `LogicalAncilla@CODE`
   (blocks of a declared code); their blocks are numbered in one frame, so an
   index names one block whatever its code.
   A transversal statement is one zero-time event on its blocks; a covering
   statement (a block laid over logical rows of a block of another code, rows
   listed or a family a parameter expression selects) is that event on the
   cover and on the covered block: the cover holds the whole block, as every
   operation on some logical qubits of a block does. The rounds after it are
   the stage's own extractions.
   [segment] runs a list of statements with explicit bindings instead of a
   gadget. Merges, extractions and readouts are named
   `kind:CODE[/PHASE]:ROUNDS` after the code of their blocks. *)

let qec_family_codes (file : Qec_ast.qec_file) =
  let codes=Hashtbl.create 8 in
  let add = List.iter (function
    | Qec_ast.FFam (code,_,name) -> Hashtbl.replace codes name code
    | FIdx _ -> ()) in
  add file.prog_formals; List.iter (fun (g : Qec_ast.gadget) -> add g.gformals) file.gadgets;
  codes

let qec_gate kind code phase rounds =
  Printf.sprintf "%s:%s%s:%d" kind code (match phase with Some p -> "/"^p | None -> "") rounds

type qec_band = { band_hi : int; raw : int; mutable settled : int option; band_wires : int list }
type qec_merge = { merge_name : string; merge_wires : int list; merge_reads : int list;
  outcome : int * int; merge_code : string }

let qec_logical_ancilla k = {Qec_ast.lfam="LogicalAncilla";patch=Gexpr.Lit k;logical=Gexpr.Lit 0;
  lkind=Qppm_ast.Z;bound_depth=0;lsel=None}

(* What a record stands for, for a caller composing units ([record_names]):
   the Pauli frame of a wire of this extraction, a source cell (register c,
   origin-relative, index), or, in a run of statements ([segment]), bits
   [lo, hi) of a band of the run's call frame that the run reads before it
   writes them, or that one of its events writes. Records not named live
   inside the unit. *)
type qec_record_name =
  | Qec_frame of int
  | Qec_source of bool * bool * int
  (* a source cell that moves with the unit's placement: register c, the
     coefficient of each placement, the index at placements 0 ([Moved]) *)
  | Qec_cell of bool * (int * int) list * int
  | Qec_band_read of Qec_ast.creg * int * int
  | Qec_band_write of Qec_ast.creg * int * int
  | Qec_all_sources   (* every source cell at once: a wide parity's read (`walk wide-parities`) *)

(* [cell_needs] receives the needs of the unit's moved source cells ([Moved]). *)
(* [data_names] receives each interned data wire's (family, block); [outside]
   receives each logical-ancilla wire first used here but allocated elsewhere;
   [record_names] the names of records other units may access. With
   [record_names], a run of statements refuses a decode of bits it did not
   write: which blocks wrote them is not known here. *)
(* [globals] as for [extract]: a QEC gadget may read `params` it does not take
   (an entry contract's declared sizes do). *)
(* [wide_parity]: a parity over more than this many source cells reads every
   source cell at once (Qec_all_sources); a source cell written after it in the
   same unit is refused, since nothing in the unit would order the two. One
   written before it in the unit is read by it as well: across units
   Qec_all_sources stands for every source cell, but inside a unit only the
   records an event names order it.
   [wide_inputs] (`walk wide-inputs`): a merge whose family selects its members
   by host-input source cells (`mask=input`) reads every source cell at once
   (Qec_all_sources) instead of the cells, which only adds dependencies. A
   source cell written after such a merge, or after a wide parity, in the same
   unit is then not refused: it reads a record the latest wide event wrote, and
   each wide event reads the one before it, so the write follows every wide
   event of the unit. *)
let qec_extract ?(wide_parity=max_int) ?(wide_inputs=false) ?(globals=[]) ?(event_limit=8_000_000) ?(intern_data=false) ?data_names ?outside ?record_names ?cell_needs ?segment ?call_values
    ~unknown_tables ~arrays ~(classify:template:bool -> string -> int) (file : Qec_ast.qec_file) ~gadget ~arguments =
  let open Qec_ast in
  let data_families=["LogicData",0] and data_base=0 in
  let module IM=Map.Make(Int) in
  let declarations=Hashtbl.create 64 in
  List.iter (fun (g : gadget) ->
    if Hashtbl.mem declarations g.gname then refuse "duplicate QEC gadget: %s" g.gname;
    Hashtbl.add declarations g.gname g) file.gadgets;
  let unknown=unknown_tables in
  let value env e = try symbolic ~arrays ~unknown env e with Withheld x ->
    refuse "unavailable input %s determines a QEC operand, bound or record" x in
  let plain env what e = natural what (value env e) in
  let next_id=ref 0 in
  let fresh () = incr next_id; !next_id in
  let interned=Hashtbl.create 1024 in
  let name i n = match record_names with Some t -> Hashtbl.replace t i n | None -> () in
  let intern key = match Hashtbl.find_opt interned key with
    | Some i -> i
    | None ->
        let i=fresh () in
        Hashtbl.add interned key i;
        (match key with
         | `Frame w -> name i (Qec_frame w)
         | `Source (c,o,b) -> name i (Qec_source (c,o,b))
         | `Cell (c,cs,z) -> name i (Qec_cell (c,cs,z))
         | `All_sources -> name i Qec_all_sources);
        i in
  let source_ids=Hashtbl.create 64 and wide_read=ref false in
  (* under [wide_inputs]: a record the latest wide event of the unit wrote *)
  let wide_marker=ref None in
  (* the source cells written so far in the unit, for a wide parity after them *)
  let sources_written=Hashtbl.create 64 and sources_written_list=ref [] in
  (* A run of statements composed with other units names its bands. *)
  let crossing=record_names<>None && segment<>None in
  let band_name reg lo hi read =
    if not crossing then [] else begin
      let i=fresh () in
      name i (if read then Qec_band_read (reg,lo,hi) else Qec_band_write (reg,lo,hi)); [i]
    end in
  let frame_record wire = intern (`Frame wire) in
  let codes=qec_family_codes file in
  (* A family of fresh blocks of a declared code names its code; no formal declares it. *)
  let code_of fam = match lanc_code fam with
    | Some code -> code
    | None -> Option.value ~default:"Surface" (Hashtbl.find_opt codes fam) in
  let data_wires=Hashtbl.create 1024 in
  let data_wire fam block = match Hashtbl.find_opt data_wires (fam,block) with
    | Some w -> w | None -> let w=2*(Hashtbl.length data_wires) in Hashtbl.add data_wires (fam,block) w;
        (match data_names with Some t -> Hashtbl.replace t w (fam,block) | None -> ()); w in
  let records=ref None in
  (* The needs already in [cell_needs] (earlier extractions of the unit), as a set. *)
  let needs_seen=lazy (let s=Form_set.create 16 in
    Option.iter (fun t -> List.iter (fun n -> Form_set.replace s n ()) !t) cell_needs; s) in
  let source_cell ?(index=Gexpr.Lit 0) reg (v:value) =
    (match !records with
    | None -> records:=Some v.origin
    | Some o when o<>v.origin -> refuse "QEC macro mixes origin-relative and absolute records"
    | Some _ -> ());
    let i=intern (match v.rel with
      | Fixed -> `Source (reg=Qppm_ast.C,v.origin,v.base)
      | Moved (cs,z,needs) ->
          (match cell_needs with
           | Some t -> add_needs (Lazy.force needs_seen) t needs
           | None -> if needs<>[] then refuse "a source cell's index may truncate at another record placement");
          `Cell (reg=Qppm_ast.C,cs,z)
      | Unmovable -> refuse "a source cell's index (%s) does not move with its record placement" (Gexpr.pp index)) in
    Hashtbl.replace source_ids i (); i in
  (* Bands of one frame and register, keyed by their lower end. *)
  let bands=Hashtbl.create 1024 in
  let band_map frame reg = Option.value ~default:IM.empty (Hashtbl.find_opt bands (frame,reg)) in
  let covering_entries frame reg lo hi =
    let m=band_map frame reg in
    let first=match IM.find_last_opt (fun k -> k <= lo) m with Some (k,_) -> k | None -> lo in
    Seq.fold_left (fun acc (k,b) -> if b.band_hi > lo then (k,b)::acc else acc) []
      (Seq.take_while (fun (k,_) -> k < hi) (IM.to_seq_from first m)) |> List.rev in
  let covering frame reg lo hi = List.map snd (covering_entries frame reg lo hi) in
  (* The parts of [lo, hi) no band of this unit covers. *)
  let gaps frame reg lo hi =
    let cursor,acc=List.fold_left (fun (cursor,acc) (k,b) ->
      let acc=if k > cursor then (cursor,min k hi)::acc else acc in
      max cursor b.band_hi,acc) (lo,[]) (covering_entries frame reg lo hi) in
    List.rev (if cursor < hi then (cursor,hi)::acc else acc) in
  (* A later write to an overlapping band replaces the earlier writer. *)
  let write_band frame reg lo hi wires =
    if hi <= lo then refuse "empty record band";
    let m=band_map frame reg in
    let first=match IM.find_last_opt (fun k -> k <= lo) m with Some (k,_) -> k | None -> lo in
    let stale=Seq.fold_left (fun acc (k,b) -> if b.band_hi > lo then k::acc else acc) []
      (Seq.take_while (fun (k,_) -> k < hi) (IM.to_seq_from first m)) in
    let m=List.fold_left (fun m k -> IM.remove k m) m stale in
    let b={band_hi=hi;raw=fresh ();settled=None;band_wires=wires} in
    Hashtbl.replace bands (frame,reg) (IM.add lo b m); b.raw in
  let current b = Option.value ~default:b.raw b.settled in
  let frames=ref 0 in
  let events=ref [] and count=ref 0 and calls=ref 0 and envelopes=ref 0 and guarded=ref 0 in
  let invocations=Hashtbl.create 16 in
  (* Request: the index of its zero-time event and the data blocks of its
     Toffoli, keyed by the request's identifier. *)
  let template_wires=Hashtbl.create 1024 and template_records=Hashtbl.create 1024 in
  let requests=Hashtbl.create 1024 in
  (* Frame writes order classical updates but never mark a later event as
     part of a Toffoli request. *)
  let emit ?starts ?(frame_writes=[]) gate quantum reads writes =
    incr count;
    if !count > event_limit then refuse "QEC event limit exceeded";
    (* Interned data wires are whole blocks: logicals of one multi-logical block
       (LP24) are one operand, so a block takes part in one operation at a time. *)
    let quantum=if intern_data then List.sort_uniq compare quantum else quantum in
    if List.length (List.sort_uniq compare quantum) <> List.length quantum then
      refuse "QEC %s aliases its operands" gate;
    if reads <> [] then incr guarded;
    let reads=
      if !wide_read && List.exists (Hashtbl.mem source_ids) writes then
        match !wide_marker with
        | Some m when wide_inputs -> m :: reads
        | _ -> refuse "a source cell written after a wide parity in one unit"
      else reads in
    let wide=match Hashtbl.find_opt interned `All_sources with
      | Some a -> List.mem a reads | None -> false in
    let reads=if wide then reads @ List.rev !sources_written_list else reads in
    let reads=match !wide_marker with Some m when wide && wide_inputs -> m :: reads | _ -> reads in
    if wide && wide_inputs then begin
      wide_read:=true;
      match writes with w::_ -> wide_marker:=Some w | [] -> wide_marker:=None
    end;
    List.iter (fun w -> if Hashtbl.mem source_ids w && not (Hashtbl.mem sources_written w) then begin
      Hashtbl.add sources_written w (); sources_written_list:=w :: !sources_written_list end) writes;
    let owners=List.sort_uniq compare (Option.to_list starts
      @ List.filter_map (Hashtbl.find_opt template_wires) quantum
      @ List.filter_map (Hashtbl.find_opt template_records) reads) in
    (match starts with
    | Some t -> List.iter (fun w -> Hashtbl.replace template_wires w t) quantum
    | None -> ());
    List.iter (fun t ->
      List.iter (fun r -> Hashtbl.replace template_records r t) writes;
      let index,data=Hashtbl.find requests t in
      Hashtbl.replace requests t (index,List.filter (fun w -> w land 1=0) quantum @ data)) owners;
    events:={gate;quantum=Array.of_list quantum;reads=Array.of_list reads;
      writes=Array.of_list (writes @ frame_writes);service=classify ~template:(owners<>[]) gate} :: !events in
  let rec run fuel env frame stack ancillas merges reads p =
    let continue_with = run fuel env frame stack ancillas merges in
    (* A fresh block (`LogicalAncilla`, or `LogicalAncilla@CODE` of a declared code) is the
       ancilla wire its `alloc` made: the two forms share one numbering, so the index alone
       names the block. Every other family's block is a program wire. *)
    let wire env (f : lfactor) =
      if not (is_lanc f.lfam) && intern_data then
        data_wire f.lfam (plain env "data block" f.patch)
      else begin
      if plain env "logical index" f.logical<>0 then
        refuse "logical index in %s: multi-logical blocks are unsupported" f.lfam;
      match List.assoc_opt f.lfam data_families with
      | Some first ->
          let q=checked_add first (plain env "data block" f.patch) in
          if q < data_base then refuse "data block %s below the macro's placement" f.lfam;
          2*(q-data_base)
      | None ->
      if is_lanc f.lfam then begin
          let k=plain env "logical-ancilla block" f.patch in
          (match Hashtbl.find_opt ancillas k with
          | Some i -> anc_wire frame i
          | None when intern_data ->
              let instance=1+Option.value ~default:0 (Hashtbl.find_opt ancillas (-1)) in
              Hashtbl.replace ancillas (-1) instance; Hashtbl.replace ancillas k instance;
              (match outside with Some t -> Hashtbl.replace t (anc_wire frame instance) () | None -> ());
              anc_wire frame instance
          | None -> refuse "logical ancilla %d used before it is allocated" k)
      end else refuse "unsupported QEC family %s" f.lfam
      end in
    (* The code of a merge: a non-surface family's when one takes part. *)
    let merge_code (t : ltarget) =
      List.fold_left (fun acc (f : lfactor) ->
        let c=code_of f.lfam in if c<>"Surface" then c else acc) "Surface" t in
    let rec selector env = function
      | SelBits (reg,b,_) ->
          let lo=plain env "record band" b.lo and hi=plain env "record band" b.hi in
          List.map current (covering frame reg lo hi)
          @ (if crossing then List.concat_map (fun (a,b) -> band_name reg a b true) (gaps frame reg lo hi) else [])
      | SelSeam -> (match !merges with
          | m::_ -> List.map current (covering frame CRec (fst m.outcome) (snd m.outcome))
          | [] -> refuse "seam selector outside a merge")
      | SelSrc (reg,i) -> [source_cell ~index:i reg (value env i)]
      | SelNot s -> selector env s in
    let selectors env sels = List.concat_map (selector env) sels in
    let factor_reads env (fs : ltarget) = List.concat_map (fun (f : lfactor) ->
      match f.lsel with Some s -> selector env s | None -> []) fs in
    let band env (b : band) = plain env "band" b.lo,plain env "band" b.hi in
    let fan_members env = function
      | None -> [],[]
      | Some (f : fan) ->
          let lo=plain env "fan bound" f.flo and hi=plain env "fan bound" f.fhi in
          let picked=ref [] and inputs=ref [] in
          for v=lo to hi-1 do
            let env=(f.fbinder,Known (const v))::env in
            let selected=try natural "fan mask" (symbolic ~arrays ~unknown env f.fmask) <> 0
              with Withheld _ -> incr envelopes; true in
            if selected then begin
              picked:=wire env f.ffactor :: !picked;
              (* Selection bits are host-input cells, which no event writes;
                 one at an unavailable address orders nothing. *)
              match f.fsrc with
              | Some _ when f.finput && wide_inputs ->
                  if !inputs=[] then inputs:=[intern `All_sources]
              | Some s when f.finput ->
                  (match symbolic ~arrays ~unknown env (Gexpr.Add (s,Gexpr.Lit (v-lo))) with
                  | cell -> inputs:=source_cell Qppm_ast.C cell :: !inputs
                  | exception Withheld _ -> ())
              | _ -> ()
            end
          done;
          List.rev !picked,List.rev !inputs in
    match p with
    | Skip -> ()
    | Seq (a,b) -> continue_with reads a; continue_with reads b
    | ForRange (v,lo,hi,b) ->
        (* A trip count read from an unavailable table is reserved at its
           largest value, as a guard is reserved as taken. *)
        let hi=match symbolic ~arrays ~unknown env hi with
          | n -> natural "loop bound" n
          | exception Withheld x ->
              (match (try Some (interval ~arrays ~unknown env hi) with Withheld _ -> None) with
              | Some (_,Some upper) -> incr envelopes; upper
              | _ -> refuse "unavailable input %s gives a QEC loop no finite bound" x) in
        let lo=plain env "loop bound" lo in
        for i=lo to hi-1 do
          run fuel ((v,Known (const i))::List.remove_assoc v env) frame stack ancillas merges reads b
        done
    | Guard (sels,b) -> continue_with (selectors env sels @ reads) b
    | Call (name,args) ->
        let g=match Hashtbl.find_opt declarations name with
          | Some g -> g | None -> refuse "unknown QEC gadget: %s" name in
        if List.length args <> List.length g.gformals then refuse "QEC call arity: %s" name;
        (* A family formal receives a family name, not a number. *)
        invoke (fuel-1) stack reads name (List.map2 (fun f a -> match f with
          | FFam _ -> Hidden
          | FIdx _ -> known_or_hidden ~arrays ~unknown env a) g.gformals args)
    | Stmt s ->
    match s with
    | Alloc ((ALogical | ALogicalOf _),b) ->
        let lo,hi=band env b in
        for k=lo to hi-1 do
          let instance=1+Option.value ~default:0 (Hashtbl.find_opt ancillas (-1)) in
          Hashtbl.replace ancillas (-1) instance; Hashtbl.replace ancillas k instance
        done
    | Alloc (APhys,_) | PrepPlus _ | Request _ | Release -> ()
    | Magic (kind,_,Some b) ->
        let lo,hi=band env b in
        let wires=List.init (hi-lo) (fun i -> wire env (qec_logical_ancilla (lo+i))) in
        (match kind with
        | MTState -> emit "magic:T" wires reads []
        | MAutoCczState | MCczState ->
            let asked=fresh () in
            Hashtbl.replace requests asked (!count,[]);
            emit "request" [] reads [asked];
            emit ~starts:asked (if kind=MCczState then "magic:CCZ" else "magic:AutoCCZ")
              wires (asked::reads) [])
    | PrepState (_,(PFresh b | PFreshOf (_,b))) ->
        let lo,hi=band env b in
        emit "prep" (List.init (hi-lo) (fun i -> wire env (qec_logical_ancilla (lo+i)))) reads []
    | PrepState (_,PLogical f) -> emit "prep" [wire env f] (factor_reads env [f] @ reads) []
    | MergeOp (t,Some m) ->
        let members,inputs=fan_members env m.mfan in
        merges:={merge_name=m.mname;merge_wires=List.map (wire env) t @ members;
          merge_reads=factor_reads env t @ inputs;outcome=band env m.mout;
          merge_code=merge_code (t @ (match m.mfan with Some f -> [f.ffactor] | None -> []))} :: !merges
    | Extract (rounds,Some site) ->
        let rounds=plain env "rounds" rounds and lo,hi=band env site.edst in
        (match List.find_opt (fun m -> m.merge_name=site.eblk.fam) !merges with
        | Some m ->
            let olo,ohi=m.outcome in
            let out=write_band frame CRec olo ohi m.merge_wires
            and syn=write_band frame CSyn lo hi m.merge_wires in
            emit (qec_gate "merge" m.merge_code site.ephase rounds) m.merge_wires (m.merge_reads @ reads)
              ([out;syn] @ band_name CRec olo ohi false @ band_name CSyn lo hi false)
        | None ->
            let w=wire env {lfam=site.eblk.fam;patch=site.eblk.blk;logical=site.eblk.log;
              lkind=Qppm_ast.Z;bound_depth=0;lsel=None} in
            emit (qec_gate "extract" (code_of site.eblk.fam) site.ephase rounds) [w] reads
              (write_band frame CSyn lo hi [w] :: band_name CSyn lo hi false))
    | Split (Some sp) ->
        if not (List.exists (fun m -> m.merge_name=sp.sblk) !merges) then
          refuse "split of %s, which is not open" sp.sblk;
        merges:=List.filter (fun m -> m.merge_name<>sp.sblk) !merges
    | MeasLogical (f,b) ->
        let w=wire env f and lo,hi=band env b in
        emit (qec_gate "readout" (code_of f.lfam) None 1) [w] (factor_reads env [f] @ reads)
          (write_band frame CRec lo hi [w] :: band_name CRec lo hi false)
    | Decode (rounds,Some (reg,b)) ->
        let rounds=plain env "rounds" rounds and lo,hi=band env b in
        if crossing && gaps frame reg lo hi<>[] then
          refuse "a decode in %s of bits [%d,%d) an earlier unit wrote" (List.hd stack) lo hi;
        (match covering_entries frame reg lo hi with
        | [] -> ()
        | entries ->
            let frames_read=List.sort_uniq compare
              (List.concat_map (fun (_,e) -> List.map frame_record e.band_wires) entries) in
            let raw=List.map (fun (_,e) -> e.raw) entries in
            let settled=List.map (fun (_,e) -> let s=fresh () in e.settled<-Some s; s) entries in
            (* Later units read the settled bits. *)
            let named=List.concat_map (fun (k,e) -> band_name reg k e.band_hi false) entries in
            emit (Printf.sprintf "decode:%d" rounds) [] (raw @ frames_read @ reads) (settled @ named))
    | Frame t ->
        emit "frame" [] (factor_reads env t @ reads) []
          ~frame_writes:(List.map (fun f -> frame_record (wire env f)) t)
    (* a run-time Clifford frame (`frame clifford`): a classical update of its block's frame, as a frame *)
    | CliffordFrame { cfaxis = t; _ } ->
        emit "frame" [] (factor_reads env t @ reads) []
          ~frame_writes:(List.map (fun f -> frame_record (wire env f)) t)
    | CondFrame (sels,t) ->
        emit "frame" [] (selectors env sels @ factor_reads env t @ reads) []
          ~frame_writes:(List.map (fun f -> frame_record (wire env f)) t)
    | ParityRec (_,n,_,sels,b) when plain env "parity count" n > wide_parity
        && List.for_all (function SelSrc _ | SelNot (SelSrc _) -> true | _ -> false) sels ->
        let lo,hi=band env b in
        wide_read:=true;
        emit "parity" [] (intern `All_sources :: reads) (write_band frame CRec lo hi [] :: band_name CRec lo hi false)
    | ParityRec (v,n,_,sels,b) ->
        let sources=List.concat (List.init (plain env "parity count" n) (fun i ->
          selectors ((v,Known (const i))::env) sels)) in
        let lo,hi=band env b in
        emit "parity" [] (sources @ reads) (write_band frame CRec lo hi [] :: band_name CRec lo hi false)
    | StoreSrc (reg,i,sel) ->
        emit "store" [] (selector env sel @ reads) [source_cell ~index:i reg (value env i)]
    | Magic (_,_,None) | MergeOp (_,None) | Extract (_,None) | Split None | Decode (_,None) ->
        refuse "QEC statement without its bands in %s" (List.hd stack)
    | PpmRot r ->
        (* A parametric rotation consumes its declared T states one at a
           time: each is injected by a merge of its rounds with the axis
           blocks and decoded before the next, as synthesis is adaptive. *)
        let axis=List.map (wire env) r.raxis and base_reads=factor_reads env r.raxis @ reads in
        let rounds=plain env "rounds" r.rrounds and code=merge_code r.raxis in
        let previous=ref [] in
        for _=1 to plain env "rotation T count" r.rmagic do
          let instance=1+Option.value ~default:0 (Hashtbl.find_opt ancillas (-1)) in
          Hashtbl.replace ancillas (-1) instance;
          let t=anc_wire frame instance in
          emit "magic:T" [t] base_reads [];
          let outcome=fresh () and settled=fresh () in
          emit (qec_gate "merge" code None rounds) (axis @ [t]) (!previous @ base_reads) [outcome];
          emit (Printf.sprintf "decode:%d" rounds) [] [outcome] [settled];
          previous:=[settled]
        done
    (* Native surgery of a multi-logical code: `surgery` opens it on its
       products' blocks and the blocks it names (whole blocks), `extract surgery`
       is its rounds, timed as a merge's extract, and `split` closes it: its
       readout writes the split's band and takes no time at this layer, as a
       merge's split does. *)
    | Surgery s ->
        let products=Qec_ast.surgery_products ~products:s.products ~pfam:s.pfam in
        let blocks=Qec_ast.surgery_blocks ~blocks:s.blocks ~bfam:s.bfam in
        let factors=List.concat products in
        let block (fam,patch) = {Qec_ast.lfam=fam;patch;logical=Gexpr.Lit 0;lkind=Qppm_ast.Z;bound_depth=0;lsel=None} in
        merges:={merge_name=s.wname;
          merge_wires=List.sort_uniq compare (List.map (wire env) factors @ List.map (fun b -> wire env (block b)) blocks);
          merge_reads=List.concat_map (factor_reads env) products;outcome=band env s.sout;
          merge_code=merge_code factors} :: !merges
    | ExtractSurgery (name,rounds,_,syn) ->
        let rounds=plain env "rounds" rounds and lo,hi=band env syn in
        (match List.find_opt (fun m -> m.merge_name=name) !merges with
        | Some m ->
            let olo,ohi=m.outcome in
            let out=write_band frame CRec olo ohi m.merge_wires
            and syn=write_band frame CSyn lo hi m.merge_wires in
            emit (qec_gate "merge" m.merge_code None rounds) m.merge_wires (m.merge_reads @ reads)
              ([out;syn] @ band_name CRec olo ohi false @ band_name CSyn lo hi false)
        | None -> refuse "extract surgery of %s, which is not open" name)
    | SplitSurgery (_,_,name,b) ->
        (match List.find_opt (fun m -> m.merge_name=name) !merges with
        | Some m ->
            let lo,hi=band env b in
            emit "split" m.merge_wires reads (write_band frame CRec lo hi m.merge_wires :: band_name CRec lo hi false);
            merges:=List.filter (fun x -> x.merge_name<>name) !merges
        | None -> refuse "split of %s, which is not open" name)
    | CatMeasure c ->
        (* A cat-state measurement holds its block for its cycles, one syndrome round of the block
           each, and writes its outcome bits: timed as a merge's extraction of that many rounds. *)
        let factors=List.concat c.cmproducts in
        let block (fam,patch)={Qec_ast.lfam=fam;patch;logical=Gexpr.Lit 0;lkind=Qppm_ast.Z;bound_depth=0;lsel=None} in
        let wires=List.sort_uniq compare (List.map (wire env) (factors @ List.map block c.cmblocks)) in
        let rounds=plain env "rounds" c.cmrounds and lo,hi=band env c.cmout in
        emit (qec_gate "merge" (merge_code factors) None rounds) wires
          (List.concat_map (factor_reads env) c.cmproducts @ reads)
          (write_band frame CRec lo hi wires :: band_name CRec lo hi false)
    | Transversal x ->
        (* A transversal gate is one layer of physical gates between syndrome rounds: it orders
           the blocks it acts on, and its time is in the extraction rounds the stage writes after
           it (`extract ... rounds=1`, docs/design/TRANSVERSAL_GATES.md).
           A covering statement (`transversal CX F[e] X[G[b][j]] ..`, a block laid over listed
           rows of a block of another code, docs/design/COVER_ACCESS_PROPOSAL.md, A) is the same
           event: its operands are the cover and the rows, and a row's wire is its block's, so
           the event is on the cover and on the covered block. The rounds of the block and of
           the cover are the extractions the stage writes after it. The bound stays an upper
           bound: the layer has no duration of its own at this layer, and holding the whole
           block for a cover over some of its rows only adds dependencies. *)
        emit (qec_gate "transversal" (merge_code x.tblocks) None 0)
          (List.map (wire env) x.tblocks) (factor_reads env x.tblocks @ reads) []
    | TransversalFan x ->
        (* The family form of a covering statement (COVER_ACCESS_PROPOSAL.md, D): the cover is
           laid over the union of the family's rows whatever the masks, so the event is that of
           a covering [Transversal] on the cover and on the block of every member, selected or
           not, with no duration: its time is in the extraction rounds the stage writes after
           it. It reads the guards around it and the selectors of its factors. Its mask is a
           parameter expression (a table word): a host input no event writes, which orders
           nothing, so it is not evaluated. The bound stays an upper bound: a member the word
           does not select adds its block to the event, which only adds dependencies. A family
           with an input or record mask is not this statement and is refused: the cells and
           records it would read are not known here. *)
        let f=x.ufan in
        if f.finput || f.fsrc<>None || f.frec<>None then
          refuse "a covering family with an input or record mask in %s" (List.hd stack);
        let lo=plain env "fan bound" f.flo and hi=plain env "fan bound" f.fhi in
        let members=List.init (max 0 (hi-lo)) (fun i -> (f.fbinder,Known (const (lo+i)))::env) in
        emit (qec_gate "transversal" (merge_code [x.ucover;f.ffactor]) None 0)
          (wire env x.ucover :: List.map (fun env -> wire env f.ffactor) members)
          (factor_reads env [x.ucover] @ List.concat_map (fun env -> factor_reads env [f.ffactor]) members @ reads) []
    | CondMerge _ | MergeBatch _ ->
        refuse "unsupported QEC construct in timed macro %s" (List.hd stack)
  and invoke fuel stack reads name values =
    if fuel <= 0 then refuse "recursive QEC macro or excessive call depth";
    incr calls; incr frames;
    let frame= !frames in
    Hashtbl.replace invocations name (1+Option.value ~default:0 (Hashtbl.find_opt invocations name));
    let g=match Hashtbl.find_opt declarations name with
      | Some g -> g | None -> refuse "unknown QEC gadget: %s" name in
    if g.gmagic_in<>[] then refuse "QEC gadget %s expects a prefetched magic state" name;
    if List.length values <> List.length g.gformals then refuse "QEC call arity: %s" name;
    (* A gadget body may name a program parameter; [globals] are their values,
       after the formals, which shadow them. *)
    let env=List.concat (List.map2 (fun f v -> match f with
      | FIdx x -> [x,v] | FFam _ -> []) g.gformals values) @ globals in
    run fuel env frame (name::stack) (Hashtbl.create 16) (ref []) reads g.gbody in
  (match segment with
  | Some (name,bindings,body) ->
      incr frames;
      run 128 (bindings @ globals) !frames [name] (Hashtbl.create 16) (ref []) [] body
  | None when call_values<>None -> invoke 128 [] [] gadget (Option.get call_values)
  | None ->
  (* The macro's own formals: its source parameters, then the five relocation
     bases, which are zero in the macro's frame; family formals are names. *)
  let g=match Hashtbl.find_opt declarations gadget with
    | Some g -> g | None -> refuse "unknown QEC gadget: %s" gadget in
  let indices=List.filter_map (function FIdx x -> Some x | FFam _ -> None) g.gformals in
  let bases,params=List.partition (fun x -> String.starts_with ~prefix:"rv_" x) indices in
  if List.length bases<>5 || List.length params<>List.length arguments then
    refuse "QEC macro %s: %d parameters and %d relocation bases for %d source arguments"
      gadget (List.length params) (List.length bases) (List.length arguments);
  if List.length (List.filter ((=) Record_origin) arguments) > 1 then refuse "more than one record origin";
  let source=List.combine params (List.map argument_slot arguments) in
  let values=List.map (function
    | FIdx x when List.mem_assoc x source -> List.assoc x source
    | FIdx "rv_database" -> Known (const data_base)
    | FIdx _ -> Known (const 0)
    | FFam _ -> Hidden) g.gformals in
  invoke 128 [] [] gadget values);
  let events=Array.of_list (List.rev !events) in
  Hashtbl.iter (fun _ (index,data) ->
    events.(index)<-{events.(index) with quantum=Array.of_list (List.sort_uniq compare data)}) requests;
  { events; calls= !calls;
    invocations=Hashtbl.fold (fun k v acc -> (k,v)::acc) invocations [] |> List.sort compare;
    envelopes= !envelopes; guarded_events= !guarded;
    relative_records=(!records=Some true) }
