(* Compile-time Clifford frames over the existing QPPM syntax. The input is
   produced by P6: the outcome records inside an emitted quarter gadget are
   private allocation records, not observable source outputs. This pass is not
   an admission procedure for arbitrary hand-authored quarter-like text.

   Invariant: original prefix = frame after emitted prefix, modulo the private
   quarter outcomes and global phase. Frames are materialized at an unresolved
   alias, call or structured boundary; they are never silently dropped. The
   signed Pauli arithmetic is the shared Surgery_algebra implementation.
   FrameConjugation.lean proves the matrix identities, not this traversal. *)
open Gexpr
open Qppm_ast

exception Refused of string
let refuse message = raise (Refused message)

(* `frame-contracts` (C-frame, 2 November 2026): a quarter a callee exports and a caller imports has no capsule in
   the caller's scope; its [original] is this marker, and materializing it raises [Import_failed] with the callee,
   which then keeps its own exit flush. *)
exception Import_failed of string
let import_prefix = "frame-import:"
let import_marker callee = Call (import_prefix ^ callee, [], MapId)
let imported_from = function
  | Call (n, [], MapId) when String.length n > String.length import_prefix
      && String.sub n 0 (String.length import_prefix) = import_prefix ->
      Some (String.sub n (String.length import_prefix) (String.length n - String.length import_prefix))
  | _ -> None

(* `frame-families` (C-frame, round 6, 2 November 2026).  A frame element is a quarter alone ([Plain]), one quarter of
   a family over a loop index ([Fam]: the product over [fv] in [[flo, fhi)) of the family's quarters at [fv], whose
   trips commute: their wires are disjoint, or every axis is Z), or one quarter of an arm of a classically selected
   frame ([Sel]: the quarters of arm [true] apply when the selector holds, those of arm [false] when it does not).
   The quarters of one family, or of one selection, are adjacent in a frame and share its [fid] or [sid]. *)
type selector = Index of gpred | Record of csite
type ctx =
  | Plain
  | Fam of { fv : string; flo : gexpr; fhi : gexpr; fid : int }
  | Sel of { sel : selector; arm : bool; sid : int }
type quarter = { rotation : rot_sym; original : ast; ctx : ctx }
let plain q = q.ctx = Plain
type report = {
  absorbed : int;
  materialized : int;
  cancelled : int;
  conjugated_measurements : int;
  signed_measurements : int;
  boundaries : (string * int) list;
  families : int;    (* `frame-families`: loops whose frame was carried as a family *)
  selections : int;  (* joins whose arms' frames were carried as a selected frame *)
  splits : int;      (* operations read as a classical choice the frame could not decide *)
}

let empty_report = {absorbed=0;materialized=0;cancelled=0;
  conjugated_measurements=0;signed_measurements=0;boundaries=[];families=0;selections=0;splits=0}

let combine a b = {
  absorbed=a.absorbed+b.absorbed;materialized=a.materialized+b.materialized;
  cancelled=a.cancelled+b.cancelled;
  conjugated_measurements=a.conjugated_measurements+b.conjugated_measurements;
  signed_measurements=a.signed_measurements+b.signed_measurements;
  families=a.families+b.families;selections=a.selections+b.selections;splits=a.splits+b.splits;
  boundaries=List.fold_left (fun out (name,n) ->
    (name,n+Option.value ~default:0 (List.assoc_opt name out))::List.remove_assoc name out)
    a.boundaries b.boundaries}

let canonical e = Prog.fold_e e
let site f = f.reg,canonical f.qubit
let unselected fs = List.for_all (fun f -> f.sel=None) fs

(* Only unconditional singleton clauses justify separation. Do not discard a
   quantifier, implication premise, or alternative of a disjunction. *)
let distinct_from_requires (clauses : Requires.t) =
  List.filter_map (fun clause -> match clause.Requires.qvars,clause.premise,clause.disj with
    | [],[],[{Requires.rel=(Requires.Ne|Requires.Lt);lhs;rhs}] ->
        Some(canonical lhs,canonical rhs)
    | _ -> None) clauses

(* Only justified equality/separation may identify symbolic wires. Distinctness
   comes from the original P3 run's gate preconditions, not differing names. *)
let sites ?(distinct=[]) ?(bounds=[]) axes =
  let all=List.sort_uniq compare (List.concat_map (List.map site) axes) in
  let rec check = function
    | [] -> ()
    | (reg,a)::rest ->
        List.iter (fun (reg',b) -> if reg=reg' then
          let closed e = Prog.closed_e e in
          if closed a && closed b then
            (if Prog.eval0 a=Prog.eval0 b then
               refuse "different expressions name the same closed wire")
          else if not (Ppmc.known_distinct distinct a b ||
            (try Nat_inequality.le ~hyps:bounds ~monus:true (Add(a,Lit 1)) b ||
              Nat_inequality.le ~hyps:bounds ~monus:true (Add(b,Lit 1)) a
             with Gexpr.Refused _ | Match_failure _ -> false)) then
            refuse "symbolic wire separation is unresolved") rest;
        check rest in
  check all;all

let pauli keys fs =
  if not (unselected fs) then refuse "record-selected Pauli factors need a runtime frame";
  let p=Surgery_algebra.mk (List.length keys) in
  List.iter (fun f ->
    let rec index i = function
      | [] -> refuse "Pauli support is absent from the frame basis"
      | x::xs -> if x=site f then i else index (i+1) xs in
    Surgery_algebra.add_letter p (index 0 keys) (Surgery_algebra.code_pauli f.kind)) fs;
  p

let factors keys p =
  let y=ref 0 in
  let fs=List.filter_map (fun (i,(reg,qubit)) ->
    let x=Surgery_algebra.get p.Surgery_algebra.x i
    and z=Surgery_algebra.get p.Surgery_algebra.z i in
    if x && z then incr y;
    if x || z then Some {reg;qubit;sel=None;kind=(if x && z then Y else if x then X else Z)}
    else None) (List.mapi (fun i k -> i,k) keys) in
  match (p.Surgery_algebra.e - !y) land 3 with
  | 0 -> false,fs | 2 -> true,fs
  | _ -> refuse "conjugation produced a non-Hermitian Pauli"

(* A guarded body, dropped when it is empty (the reader refuses an empty `when`). *)
let cond c b=if Passes.flat b=Nop then Nop else Cond (c,b)
let cond_not c b=if Passes.flat b=Nop then Nop else CondNot (c,b)

(* A leaf the frame does not decide is read as a classical choice ([split_leaf] in [fixed]): [Choose] on a selected
   frame's selector, each arm read under that arm's quarters; [Range (g, b, lo, hi)] on whether wire [g] is one of a
   family's wires b + fv, fv in [lo, hi), each arm read with that fact. *)
type split = Choose of selector * int | Range of gexpr * gexpr * gexpr * gexpr
exception Split of split

(* The quarters of [frame] (newest first) that share its head's family or selection, and the rest. *)
let take_group frame =
  let same a b = match a.ctx,b.ctx with
    | Fam x,Fam y -> x.fid=y.fid | Sel x,Sel y -> x.sid=y.sid | _ -> false in
  match frame with
  | [] -> [],[]
  | q::_ -> let rec go acc = function
      | x::rest when same q x -> go (x::acc) rest
      | rest -> List.rev acc,rest in go [] frame

(* A family's wires are b + fv on the data register; its bases b. *)
let family_bases fv (group : quarter list) =
  List.sort_uniq compare (List.concat_map (fun q -> List.filter_map (fun (f : pfactor) ->
    if f.reg=Q && Prog.mentions_e fv f.qubit then Some (canonical (Grid_layers.subst fv (Lit 0) f.qubit)) else None)
    q.rotation.raxis) group)

(* Whether wire [g] is b + fv for some fv in [lo, hi), decided under [bounds]; [In] gives that fv as g - b. *)
type member = In of gexpr | Out | Unknown
let member ~bounds b lo hi g =
  let le a c = try Nat_inequality.le ~hyps:bounds ~monus:true a c with Gexpr.Refused _ | Match_failure _ -> false in
  let low=Add (b,lo) and high=Add (b,hi) in
  if le low g && le (Add (g,Lit 1)) high then In (canonical (Sub (g,b)))
  else if le (Add (g,Lit 1)) low || le high g then Out
  else Unknown

(* The rotation IR uses U=exp(-/+ i pi A/4) for rneg=false/true
   (PauliRotation.Correctness.SingleQubitRows). U^dag P U=P when commuting
   and +/- i A P otherwise. Newest frame rotation is conjugated first. *)
let conjugate_one ~distinct ~bounds q (negative,fs) =
    if Ppmc.commutes_d distinct q.rotation.raxis fs=Some true then negative,fs
    else begin
      let keys=sites ~distinct ~bounds [fs;q.rotation.raxis] in
      let p=pauli keys fs and a=pauli keys q.rotation.raxis in
      if Surgery_algebra.commute a p then negative,fs else begin
        Surgery_algebra.mul_into a p;
        a.e <- (a.e + (if q.rotation.rneg then 3 else 1)) land 3;
        let sign,fs=factors keys a in negative<>sign,fs
      end
    end

(* A family's trips commute, so a product is read through the trips whose wires it touches, each trip its quarters
   at fv = g - b, the wire b + fv written as g itself.  A product with a wire the family may or may not hold raises
   [Split (Range ...)]; two trips not proved equal or apart are refused. *)
let conjugate_family ~distinct ~bounds fv flo fhi group (negative,fs) =
  let bases=family_bases fv group in
  let trips=ref [] in
  List.iter (fun (x : pfactor) -> if x.reg=Q then List.iter (fun b ->
      match member ~bounds b flo fhi x.qubit with
      | In t -> if not (List.exists (fun (t',_,_) -> t'=t) !trips) then trips:=(t,b,x.qubit)::!trips
      | Out -> ()
      | Unknown -> raise (Split (Range (x.qubit,b,flo,fhi)))) bases) fs;
  let le a c = try Nat_inequality.le ~hyps:bounds ~monus:true a c with Gexpr.Refused _ | Match_failure _ -> false in
  List.iteri (fun i (t,_,_) -> List.iteri (fun j (t',_,_) ->
      if i<j && not (le (Add (t,Lit 1)) t' || le (Add (t',Lit 1)) t) then
        refuse "two trips of a family are not proved apart") !trips) !trips;
  List.fold_left (fun acc (t,b,g) ->
    let facts=(Add (b,flo),g)::(Add (g,Lit 1),Add (b,fhi))::bounds in
    let at (f : pfactor)=
      if f.reg<>Q || not (Prog.mentions_e fv f.qubit) then f
      else let b'=canonical (Grid_layers.subst fv (Lit 0) f.qubit) in
        {f with qubit=(if b'=b then g else canonical (Add (b',t)))} in
    let instance=List.map (fun q -> {q with rotation={q.rotation with raxis=List.map at q.rotation.raxis};ctx=Plain})
      group in
    List.fold_left (fun acc q -> conjugate_one ~distinct ~bounds:facts q acc) acc instance) (negative,fs) !trips

let conjugate ?(distinct=[]) ?(bounds=[]) (frame : quarter list) fs =
  if not (unselected fs) then refuse "record-selected Pauli factors need a runtime frame";
  let rec go acc = function
    | [] -> acc
    | q::rest when plain q -> go (conjugate_one ~distinct ~bounds q acc) rest
    | q::_ as frame ->
        let group,rest=take_group frame in
        (match q.ctx with
         | Sel {sel;sid;_} -> raise (Split (Choose (sel,sid)))
         | Fam {fv;flo;fhi;_} -> go (conjugate_family ~distinct ~bounds fv flo fhi group acc) rest
         | Plain -> assert false) in
  go (false,fs) frame

(* A Clifford whose symplectic action fixes every X/Z generator is a Pauli,
   up to global phase. Its signs give the Pauli's Z/X components respectively.
   Reuse the same exact signed conjugation as identity recognition; unresolved
   aliases or a genuinely non-Pauli Clifford remain materialized capsules. *)
let pauli_frame ?(distinct=[]) ?(bounds=[]) frame =
  if not (List.for_all plain frame) then None else
  try
    let keys=sites ~distinct ~bounds (List.map (fun q -> q.rotation.raxis) frame) in
    let factors=List.filter_map (fun (reg,qubit) ->
      let sign kind =
        let f={reg;qubit;kind;sel=None} in
        let negative,axis=conjugate ~distinct ~bounds frame [f] in
        if axis<>[f] then refuse "Clifford frame is not a Pauli";
        negative in
      let z=sign X and x=sign Z in
      if not x && not z then None else
        Some {reg;qubit;sel=None;kind=(if x && z then Y else if x then X else Z)}) keys in
    Some factors
  with Refused _ -> None

let identity ?(distinct=[]) ?(bounds=[]) frame =
  pauli_frame ~distinct ~bounds frame=Some []

(* Reuse R1's existing quarter recognizer. Require the generated private M
   records and unselected data axes; no ancilla frame may cross preparation.
   The inventory may opt into ancilla axes; transformation callers never do. *)
let take_quarter ?(data_only=true) p =
  match Rules1.spine_take 5 p with
  | Some ((PrepMagic(YPlus,_)::MeasP(fs,r0)::MeasP(_,r1)::_ as five),rest)
      when List.length fs>=2 && r0.creg=M && r1.creg=M ->
      let axis=List.filteri (fun i _ -> i<List.length fs-1) fs in
      if not (List.for_all (fun f -> (not data_only || f.reg=Q) && f.sel=None) axis)
         || not (Rules1.quarter_items axis false five) then None
      else begin
        match Rules1.spine_take 1 rest with
        | Some ([FrameP fs'],tail) when fs'=axis ->
            Some ({rotation={rneg=true;rexp=Lit 2;raxis=axis};
                   original=seq_all (five@[FrameP fs']);ctx=Plain},tail)
        | _ -> Some ({rotation={rneg=false;rexp=Lit 2;raxis=axis};
                      original=seq_all five;ctx=Plain},rest)
      end
  | _ -> None

let signed_measure negative fs dst =
  if not negative then MeasP(fs,dst) else
  match fs with
  | [] -> refuse "negative identity measurement needs an explicit constant record"
  | f::_ ->
      (* Q anticommutes with P, so Q (I +/- P) Q = I -/+ P. This preserves
         the recorded bit and post-measurement state without a record rewrite. *)
      let anti={f with kind=(match f.kind with X -> Z | Y | Z -> X)} in
      seq_all [FrameP [anti];MeasP(fs,dst);FrameP [anti]]

(* Fixed conjugation preserves an incoming frame through a branch. Quarters in
   a record-conditioned body remain executed, hence no runtime Clifford frame
   is invented. Calls without a known semantic interface remain boundaries. *)
type rotation_calls = {
  describe : ast -> rot_sym option;
  emit : rot_sym -> ast;
}

let unshadowed distinct variable =
  List.filter (fun (a,b) ->
    try not (Prog.mentions_e variable a || Prog.mentions_e variable b)
    with Match_failure _ -> false) distinct

(* Bounds are facts about the active source branch, not sampled values. A
   shadowing loop removes every outer fact that mentions its binder; if a loop
   header itself mentions that name, its old and new values cannot be identified. *)
let loop_bounds bounds variable lo hi =
  let outer=unshadowed bounds variable in
  if (try Prog.mentions_e variable lo || Prog.mentions_e variable hi
      with Match_failure _ -> true) then outer else
    (lo,Var variable)::(Add(Var variable,Lit 1),hi)::outer

let branch_bounds bounds predicate positive = match predicate,positive with
  | PIsZero e,true | PNonzero e,false -> (e,Lit 0)::bounds
  | PIsZero e,false | PNonzero e,true -> (Lit 1,e)::bounds
  | PTestBit _,_ -> bounds

(* `frame-families`: a join one of whose arms contradicts the facts (a piece of a split loop, a selection read where
   its selector is decided) keeps only the other arm.  Read in a dead arm, a frame could pair wires its contradictory
   facts call apart, which the lowering, rightly, refuses as an alias. *)
let prune_dead=ref false
let decided bounds predicate =
  let le a c=try Nat_inequality.le ~hyps:bounds ~monus:true a c with Gexpr.Refused _ | Match_failure _ -> false in
  if not !prune_dead then None else match predicate with
  | PIsZero e -> if le (Lit 1) e then Some false else if le e (Lit 0) then Some true else None
  | PNonzero e -> if le e (Lit 0) then Some false else if le (Lit 1) e then Some true else None
  | PTestBit _ -> None

(* A caller may describe another known operation by transporting its Pauli
   operands. The callback receives the current branch/loop facts, never facts
   captured outside a shadowing binder. Unknown calls must return None. *)
type call_transport =
  distinct:Ppmc.dwires -> bounds:(gexpr * gexpr) list ->
  conjugate:(pfactor list -> bool * pfactor list) -> ast -> ast option

(* Whether a frame element's selector or family range reads [variable]. *)
let ctx_mentions variable q =
  let m=Prog.mentions_e variable in
  match q.ctx with
  | Plain -> false
  | Fam {flo;fhi;_} -> m flo || m fhi
  | Sel {sel=Record c;_} -> m c.cidx
  | Sel {sel=Index (PIsZero e|PNonzero e);_} -> m e
  | Sel {sel=Index (PTestBit (a,b));_} -> m a || m b

(* PBC_FAMILY_TRACE=1: why a family, a flush or an export was given up, on stderr *)
let note=if Sys.getenv_opt "PBC_FAMILY_TRACE"<>None then (fun s -> prerr_endline ("pbc " ^ s)) else ignore

(* `frame-families`: the leaves read as a classical choice, at most [split_limit] in one pass. *)
let split_count=ref 0
let split_limit=4096
(* fresh family binders and group ids, unique in the process, since a family can be exported to another body *)
let fresh_group=ref 0
let next_group ()=incr fresh_group; !fresh_group

(* The quarters of [frame] with selection [sid] resolved to [arm]. *)
let resolve_selection sid arm frame =
  List.filter_map (fun q -> match q.ctx with
    | Sel s when s.sid=sid -> if s.arm=arm then Some {q with ctx=Plain} else None
    | _ -> Some q) frame

(* A leaf as the classical choice [s] asks for; [translate frame bounds] reads it under one arm. *)
let split_leaf ~bounds frame translate s =
  incr split_count;
  if !split_count>split_limit then refuse "too many operations read as a classical choice";
  match s with
  | Choose (Index g,sid) when decided bounds g<>None ->
      let arm=decided bounds g=Some true in
      translate (resolve_selection sid arm frame) (branch_bounds bounds g arm)
  | Choose (Index g,sid) ->
      Ite (g,translate (resolve_selection sid true frame) (branch_bounds bounds g true),
        translate (resolve_selection sid false frame) (branch_bounds bounds g false))
  | Choose (Record c,sid) ->
      seq_all [cond c (translate (resolve_selection sid true frame) bounds);
               cond_not c (translate (resolve_selection sid false frame) bounds)]
  | Range (g,b,lo,hi) ->
      (* g < b + lo, then g < b + hi, else beyond: each a monus that is nonzero exactly when it holds *)
      let low=Add (b,lo) and high=Add (b,hi) in
      Ite (PNonzero (Sub (low,g)),translate frame ((Add (g,Lit 1),low)::bounds),
        Ite (PNonzero (Sub (high,g)),translate frame ((low,g)::(Add (g,Lit 1),high)::bounds),
          translate frame ((low,g)::(high,g)::bounds)))

let rec fixed ?rotation_calls ?call_transport ~distinct ?(bounds=[]) frame p =
  let axis fs=conjugate ~distinct ~bounds frame fs in
  let go=fixed ?rotation_calls ?call_transport ~distinct ~bounds frame in
  let leaf f=try f () with Split s ->
    split_leaf ~bounds frame (fun frame bounds -> fixed ?rotation_calls ?call_transport ~distinct ~bounds frame p) s in
  let loop variable lo hi body =
    if List.exists (fun q -> List.exists (fun f -> Prog.mentions_e variable f.qubit)
      q.rotation.raxis || ctx_mentions variable q) frame then refuse "loop binder shadows incoming frame support";
    fixed ?rotation_calls ?call_transport ~distinct:(unshadowed distinct variable)
      ~bounds:(loop_bounds bounds variable lo hi) frame body in
  match p with
  | Nop | ParityC _ -> p
  | App(a,b) -> App(go a,go b)
  | MeasP(fs,dst) -> leaf (fun () -> let n,fs=axis fs in signed_measure n fs dst)
  | Meas(q,c) -> leaf (fun () -> let n,fs=axis [Ppmc.zq q] in signed_measure n fs {creg=C;cidx=c})
  | FrameP fs -> leaf (fun () -> let _,fs=axis fs in if fs=[] then Nop else FrameP fs)
  | PpmRot r -> leaf (fun () -> let n,fs=axis r.paxis in PpmRot {r with pneg=r.pneg<>n;paxis=fs})
  | Rot r -> leaf (fun () -> let n,fs=axis r.raxis in Rot {r with rneg=r.rneg<>n;raxis=fs})
  | PrepMagic _ -> p
  | Cond(s,b) -> Cond(s,go b)
  | CondNot(s,b) -> CondNot(s,go b)
  | Ite(g,a,b) when decided bounds g<>None ->
      let arm=decided bounds g=Some true in
      fixed ?rotation_calls ?call_transport ~distinct ~bounds:(branch_bounds bounds g arm) frame (if arm then a else b)
  | Ite(g,a,b) -> Ite(g,
      fixed ?rotation_calls ?call_transport ~distinct ~bounds:(branch_bounds bounds g true) frame a,
      fixed ?rotation_calls ?call_transport ~distinct ~bounds:(branch_bounds bounds g false) frame b)
  | ForRange(v,l,h,b) -> ForRange(v,l,h,loop v l h b)
  | ForRangeH(v,l,h,b) -> ForRangeH(v,l,h,loop v l h b)
  | ForRangeDown(v,h,b) -> ForRangeDown(v,h,loop v (Lit 0) h b)
  | Embed _ -> refuse "placement boundary"
  | Call _ -> leaf (fun () ->
      let transported = match rotation_calls with
        | Some calls -> (match calls.describe p with
            | Some r -> let sign,raxis=axis r.raxis in
                Some(calls.emit {r with raxis;rneg=r.rneg<>sign})
            | None -> None)
        | None -> None in
      (match transported with Some p -> p | None ->
        match Option.bind call_transport (fun transport ->
          transport ~distinct ~bounds ~conjugate:axis p) with
        | Some p -> p | None -> refuse "call boundary"))
  | FrameC _ -> refuse "unsigned FrameC has no executable rotation angle"
  | Gate _ -> refuse "gate leaf requires the existing P3-P6 lowering"

(* A corrected X read leaves its target in |+>, including with coherent
   spectators. A following CX into that target is therefore the identity.
   Preserve the read and all correction effects, and remove the generated CX
   capsules. Their literal M records must have no other observer or writer
   in this region or an enclosing continuation. Calls have fresh private M
   namespaces; unsupported local record effects conservatively keep the CX. *)
let corrected_x_cx ~distinct ~bounds ~outside p =
  let same_record a b = a.creg=b.creg && canonical a.cidx=canonical b.cidx in
  let separated bounds a b =
    a.creg<>b.creg ||
    Nat_inequality.le ~hyps:bounds ~monus:true (Add(a.cidx,Lit 1)) b.cidx ||
    Nat_inequality.le ~hyps:bounds ~monus:true (Add(b.cidx,Lit 1)) a.cidx in
  try match Rules1.spine_take 2 p with
  | Some ([MeasP([target],outcome) as measured; Cond(guard,correction) as corrected],tail)
      when target.reg=Q && target.kind=X && target.sel=None && same_record outcome guard ->
      (match Rules1.spine_take 17 tail with
       | Some (items,rest) -> (match Rules1.match_fused items with
         | Some(Rules1.FusedCX,control,cx_target)
             when site target=site cx_target && site target<>site control ->
             let records=List.filter_map(function MeasP(_,dst)->Some dst | _->None) items in
             if List.length records<>6 || not(List.for_all(fun r->
               r.creg=M && match canonical r.cidx with Lit n->n>=0 | _->false) records)
             then None else
             let plain=List.for_all(function
               | MeasP(fs,_) | FrameP fs -> unselected fs
               | Cond(_,FrameP fs) -> unselected fs
               | PrepMagic _ -> true | _ -> false) items in
             if not plain then None else
             let rec untouched bounds = function
               | Nop | PrepMagic _ | Call _ -> true
               | App(a,b) | Ite(_,a,b) -> untouched bounds a && untouched bounds b
               | Cond(s,b) | CondNot(s,b) -> safe bounds s && untouched bounds b
               | ForRange(v,l,h,b) | ForRangeH(v,l,h,b) ->
                   untouched (loop_bounds bounds v l h) b
               | ForRangeDown(v,h,b) -> untouched (loop_bounds bounds v (Lit 0) h) b
               | Embed(_,b) -> untouched bounds b
               | MeasP(fs,s) -> safe bounds s && factors bounds fs
               | Meas(_,r) -> safe bounds {creg=C;cidx=r}
               | FrameP fs | FrameC fs -> factors bounds fs
               | Rot r -> factors bounds r.raxis
               | Gate _ -> true
               | ParityC(_,_,src,_,dst) -> src.creg<>M && safe bounds dst
               | PpmRot _ -> false
             and safe bounds s = List.for_all(separated bounds s) records
             and factors bounds fs = List.for_all(fun f->
               Option.fold ~none:true ~some:(safe bounds) f.sel) fs in
             if not(List.for_all(untouched bounds) [measured;corrected;rest]) ||
                not(List.for_all(untouched []) outside) then None else
             (match List.rev(Rules1.flatten_items correction) with
              | FrameP fs::prefix ->
                  let on_target,others=List.partition(fun f->site f=site target) fs in
                  if on_target<>[{target with kind=Z}] || not(unselected fs) then None else
                  let other_body=seq_all(List.rev prefix @ [FrameP others]) in
                  (match Rules1.q_keys other_body with
                   | Some keys when not(List.exists(fun q->canonical q=canonical target.qubit) keys) ->
                       ignore(sites ~distinct ~bounds
                         [[target;control];List.map(fun qubit->{target with qubit}) keys]);
                       Some(seq_all[measured;corrected],rest)
                   | _ -> None)
              | _ -> None)
         | _ -> None)
       | _ -> None)
  | _ -> None
  with Refused _ | Gexpr.Refused _ | Match_failure _ -> None

(* A body that holds a quarter gadget, the shape [take_quarter] reads. *)
let rec holds_quarter = function
  | PrepMagic(YPlus,_) -> true
  | App(a,b) -> holds_quarter a || holds_quarter b
  | ForRange(_,_,_,b) | ForRangeH(_,_,_,b) | ForRangeDown(_,_,b) | Cond(_,b) | CondNot(_,b) | Embed(_,b) -> holds_quarter b
  | Ite(_,a,b) -> holds_quarter a || holds_quarter b
  | _ -> false

(* [unroll] > 0 (frame-unroll, C-frame of the feature closure, 2 November 2026): a loop of literal bounds
   whose trip count is at most [unroll] and whose body holds a quarter is written out trip by trip, each
   trip its body with the index a number (Grid_layers.subst_ast), so the frame crosses the trips: each
   trip's quarters join the frame, and every later trip's measurements are read through the quarters
   of the trips before it. Writing a loop out is exact; the transport is the one below. A body that
   substitution cannot write out (a circuit leaf) keeps the loop. *)
let unroll_loop unroll p =
  if unroll<=0 then None else
  let trips v lo hi b =
    match canonical lo,canonical hi with
    | Lit a,Lit z when z-a>0 && z-a<=unroll && holds_quarter b ->
        (try Some (List.init (z-a) (fun k -> Grid_layers.subst_ast v (Lit (a+k)) b))
         with Grid_layers.Unsupported _ -> None)
    | _ -> None in
  match p with
  | ForRange(v,lo,hi,b) -> trips v lo hi b
  | ForRangeDown(v,hi,b) -> Option.map List.rev (trips v (Lit 0) hi b)
  | _ -> None

(* `frame-families`, piecewise wires: a loop over a literal range whose data wires are not b + v as written but take,
   trip by trip, values that are affine in v on consecutive pieces (an inlined `mapLocal` index built from divisions)
   is written as one loop per piece, each wire there as its affine form w(lo) + c (v - lo) (or minus), checked equal to
   the wire at every trip of the piece; at most [piece_cap] pieces.  The pieces can then form families. *)
let piece_cap=16
let piecewise head =
  match head with
  | ForRange (v,lo,hi,body) ->
      (match canonical lo,canonical hi with
       | Lit a,Lit z when z-a>1 && z-a<=4096 ->
           let key e=try Some (Gexpr.norm (Gexpr.fold (Gexpr.of_gexpr e))) with Gexpr.Refused _ -> None in
           let affine w=let base=canonical (Grid_layers.subst v (Lit 0) w) in
             match key (Add (base,Var v)),key w with Some x,Some y -> x=y | _ -> false in
           let rec wires = function
             | App (x,y) | Ite (_,x,y) -> wires x @ wires y
             | Cond (_,x) | CondNot (_,x) | Embed (_,x) -> wires x
             | ForRange (w,_,_,x) | ForRangeH (w,_,_,x) | ForRangeDown (w,_,x) -> if w=v then [] else wires x
             | MeasP (fs,_) | FrameP fs | FrameC fs -> List.map (fun (f : pfactor) -> f) fs
             | PpmRot r -> r.paxis
             | Rot r -> r.raxis
             | _ -> [] in
           let odd=List.sort_uniq compare (List.filter_map (fun (f : pfactor) ->
               if f.reg=Q && Prog.mentions_e v f.qubit && not (affine f.qubit) then Some f.qubit else None) (wires body)) in
           if odd=[] then None else
           (match List.map (fun w -> Array.init (z-a) (fun k ->
                 let e=Grid_layers.subst v (Lit (a+k)) w in
                 if Prog.closed_e e then Prog.eval0 e else raise Exit)) odd with
            | exception (Exit | Failure _ | Division_by_zero | Gexpr.Refused _ | Match_failure _) -> None
            | values ->
                (* a piece ends where some wire's step changes *)
                let breaks=List.sort_uniq compare (a::z::List.concat_map (fun vals ->
                    List.filter_map (fun k -> if k>=2 && vals.(k)-vals.(k-1)<>vals.(k-1)-vals.(k-2) then Some (a+k-1) else None)
                      (List.init (z-a) Fun.id)) values) in
                let pieces=List.filter (fun (l,h) -> l<h) (List.map2 (fun l h -> l,h)
                    (List.filteri (fun i _ -> i<List.length breaks-1) breaks) (List.tl breaks)) in
                (* one piece over the whole range is no split *)
                if List.length pieces>piece_cap || pieces=[ (a,z) ] then None else
                let piece (l,h)=
                  let form w vals=
                    let w0=vals.(l-a) in
                    let c=if h-l>1 then vals.(l-a+1)-w0 else 0 in
                    (* (w0 - c l) + c v where that is a natural number, so a slope-one piece reads as b + v *)
                    let e=if c>=0 && w0>=c*l then (if c=1 then Add (Lit (w0-l),Var v) else Add (Lit (w0-c*l),Mul (Lit c,Var v)))
                      else if c>=0 then Add (Lit w0,Mul (Lit c,Sub (Var v,Lit l)))
                      else Sub (Lit w0,Mul (Lit (-c),Sub (Var v,Lit l))) in
                    for k=l to h-1 do
                      if Prog.eval0 (Grid_layers.subst v (Lit k) e)<>vals.(k-a) then raise Exit
                    done;
                    w,canonical e in
                  let table=List.map2 form odd values in
                  let fix (f : pfactor)=if f.reg=Q then match List.assoc_opt f.qubit table with
                      | Some e -> {f with qubit=e} | None -> f else f in
                  let rec go = function
                    | App (x,y) -> App (go x,go y)
                    | Ite (g,x,y) -> Ite (g,go x,go y)
                    | Cond (c,x) -> Cond (c,go x) | CondNot (c,x) -> CondNot (c,go x) | Embed (e,x) -> Embed (e,go x)
                    | ForRange (w,l',h',x) when w<>v -> ForRange (w,l',h',go x)
                    | ForRangeH (w,l',h',x) when w<>v -> ForRangeH (w,l',h',go x)
                    | ForRangeDown (w,h',x) when w<>v -> ForRangeDown (w,h',go x)
                    | MeasP (fs,d) -> MeasP (List.map fix fs,d)
                    | FrameP fs -> FrameP (List.map fix fs)
                    | FrameC fs -> FrameC (List.map fix fs)
                    | PpmRot r -> PpmRot {r with paxis=List.map fix r.paxis}
                    | Rot r -> Rot {r with raxis=List.map fix r.raxis}
                    | p -> p in
                  ForRange (v,Lit l,Lit h,go body) in
                (try Some (List.map piece pieces) with Exit | Failure _ | Division_by_zero -> None))
       | _ -> None)
  | _ -> None

(* [q] with its wires read through [wire] (data) and [index] (ancilla, record, family range, selector), as a
   caller reads a callee's exported frame. *)
let map_quarter ~wire ~index q =
  let factor (f : pfactor)={f with qubit=(if f.reg=Q then wire f.qubit else index f.qubit);
    sel=Option.map (fun (c : csite) -> {c with cidx=index c.cidx}) f.sel} in
  let pred=function
    | PIsZero e -> PIsZero (index e) | PNonzero e -> PNonzero (index e) | PTestBit (a,b) -> PTestBit (index a,index b) in
  {q with rotation={q.rotation with raxis=List.map factor q.rotation.raxis};
   ctx=(match q.ctx with
     | Plain -> Plain
     | Fam f -> Fam {f with flo=index f.flo;fhi=index f.fhi}
     | Sel ({sel=Index g;_} as x) -> Sel {x with sel=Index (pred g)}
     | Sel ({sel=Record c;_} as x) -> Sel {x with sel=Record {c with cidx=index c.cidx}})}

(* A call's records are private to it, so a frame selected on a record does not leave the body. *)
let record_selected frame=List.exists (fun q -> match q.ctx with Sel {sel=Record _;_} -> true | _ -> false) frame

(* Whether [p] may write a record that a selected frame in [frame] reads as its selector. *)
let rewrites_selector bounds frame p =
  let selectors=List.filter_map (fun q -> match q.ctx with Sel {sel=Record c;_} -> Some c | _ -> None) frame in
  if selectors=[] then false else
  let apart (a : csite) (b : csite)=a.creg<>b.creg ||
    (try Nat_inequality.le ~hyps:bounds ~monus:true (Add (a.cidx,Lit 1)) b.cidx ||
         Nat_inequality.le ~hyps:bounds ~monus:true (Add (b.cidx,Lit 1)) a.cidx
     with Gexpr.Refused _ | Match_failure _ -> false) in
  let rec writes = function
    | Nop | PrepMagic _ | FrameP _ | FrameC _ | Rot _ | Gate _ -> []
    | App (a,b) | Ite (_,a,b) -> writes a @ writes b
    | Cond (_,a) | CondNot (_,a) | ForRange (_,_,_,a) | ForRangeH (_,_,_,a) | ForRangeDown (_,_,a) | Embed (_,a) -> writes a
    | MeasP (_,d) | ParityC (_,_,_,_,d) -> [Some d]
    | Meas (_,c) -> [Some {creg=C;cidx=c}]
    | PpmRot _ | Call _ -> [None] in
  List.exists (function None -> true | Some d -> List.exists (fun c -> not (apart c d)) selectors) (writes p)

(* [import]: the frame a call leaves, newest first, in the caller's terms, for a callee that exports one
   (`frame-contracts`); [export]: receives the body's final frame instead of materializing it. Moving a callee's
   trailing quarters to just after each of its calls is the same program; the quarters are then carried by the
   caller, absorbed into its later measurements or cancelled, and a caller that would materialize one raises
   [Import_failed]. *)
(* [entry] (`frame-entries`): at a call that an incoming frame would otherwise be materialized before, a copy of the
   callee conjugated by that frame, and the frame the call then leaves (the copy's exit frame), or None; [initial]:
   the frame the body starts with (a copy's entry frame, its quarters marked as imported). *)
let apply_generated ?(distinct=[]) ?(bounds=[]) ?rotation_calls ?call_transport ?(discard_final_quantum=false) ?(unroll=0)
    ?(import=fun (_ : ast) -> (None : quarter list option)) ?export
    ?(entry=fun (_ : ast) (_ : quarter list) -> (None : (ast * quarter list) option)) ?(initial=[])
    ?(frame_loops=false) ?(families=false) body =
  let report=ref empty_report in
  (* a copy's pass runs inside its caller's (`frame-entries`): the caller's count resumes after it *)
  let outer_splits= !split_count in
  split_count:=0;
  let boundary name=report:={!report with boundaries=
    (name,1+Option.value ~default:0 (List.assoc_opt name !report.boundaries))::
      List.remove_assoc name !report.boundaries} in
  (* A frame of plain quarters as the fewest quarters and Pauli frames (P3's merger); a family as a loop of its
     quarters over its index, a selection as its arms under the selector, each at its own place in time. *)
  let rec flush distinct bounds why frame =
    if frame=[] then Nop
    else if List.for_all plain frame then flush_plain distinct bounds why frame
    else begin
      boundary why;
      let rec segments acc = function
        | [] -> acc
        | q::_ as frame when plain q ->
            let run,rest=let rec go r = function x::xs when plain x -> go (x::r) xs | xs -> List.rev r,xs in go [] frame in
            segments (`Plain run::acc) rest
        | frame -> let group,rest=take_group frame in segments (`Group group::acc) rest in
      let originals group=seq_all (List.rev_map (fun q ->
        (match imported_from q.original with Some callee -> raise (Import_failed callee) | None -> ()); q.original) group) in
      let emitted=List.map (function
        | `Plain run -> flush_plain distinct bounds why run
        | `Group (q::_ as group) ->
            report:={!report with materialized= !report.materialized+List.length group};
            (match q.ctx with
             | Fam {fv;flo;fhi;_} -> ForRange (fv,flo,fhi,originals group)
             | Sel {sel;sid;_} ->
                 let arm a=List.filter (fun x -> match x.ctx with Sel s -> s.sid=sid && s.arm=a | _ -> false) group in
                 let side a=let quarters=arm a in report:={!report with materialized= !report.materialized-List.length quarters};
                   flush_plain distinct bounds why (List.map (fun x -> {x with ctx=Plain}) quarters) in
                 (match sel with
                  | Index g -> Ite (g,side true,side false)
                  | Record c -> seq_all [cond c (side true);cond_not c (side false)])
             | Plain -> assert false)
        | `Group [] -> Nop) (segments [] frame) in
      seq_all emitted
    end
  and flush_plain distinct bounds why frame =
    if frame=[] then Nop else begin
      (* Transport can make previously separated quarter rotations adjacent.
         Reuse P3's exact Clifford merger before emitting the boundary: depth
         one is an ordinary Pauli frame and depth zero is only global phase.
         Unmerged quarters keep their original private ancilla/record slots. *)
      let merged=match pauli_frame ~distinct ~bounds frame with
        | Some [] -> []
        | Some raxis -> [{rneg=false;rexp=Lit 1;raxis}]
        | None -> Ppmc.merge_cliffords distinct (List.rev_map (fun q -> q.rotation) frame) in
      let quarters=ref 0 and unused=ref (List.rev frame) in
      let rec consume r = function
        | [] -> refuse "Clifford merger introduced an unknown quarter"
        | q::rest when q.rotation=r ->
            (match imported_from q.original with
             | Some callee -> note ("flush: " ^ callee ^ " at " ^ why); raise (Import_failed callee)
             | None -> ());
            q.original,rest
        | q::rest -> let original,rest=consume r rest in original,q::rest in
      let emitted=List.map (fun r -> match r.rexp with
        | Lit 0 -> Nop
        | Lit 1 -> FrameP r.raxis
        | Lit 2 ->
            incr quarters;
            let original,rest=consume r !unused in unused:=rest;original
        | _ -> refuse "Clifford merger left the quarter/Pauli domain") merged in
      boundary why;
      report:={!report with materialized= !report.materialized+ !quarters;
        cancelled= !report.cancelled+List.length frame- !quarters};
      seq_all emitted
    end in
  let rec nested distinct bounds outside in_loop = function
    | Cond(s,b) -> Cond(s,region distinct bounds outside in_loop false b)
    | CondNot(s,b) -> CondNot(s,region distinct bounds outside in_loop false b)
    | Ite(g,a,b) when decided bounds g<>None ->
        region distinct bounds outside in_loop false (if decided bounds g=Some true then a else b)
    | Ite(g,a,b) -> Ite(g,region distinct (branch_bounds bounds g true) outside in_loop false a,
        region distinct (branch_bounds bounds g false) outside in_loop false b)
    | ForRange(v,l,h,b) -> ForRange(v,l,h,region (unshadowed distinct v)
        (loop_bounds bounds v l h) outside true false b)
    | ForRangeH(v,l,h,b) -> ForRangeH(v,l,h,region (unshadowed distinct v)
        (loop_bounds bounds v l h) outside true false b)
    | ForRangeDown(v,h,b) -> ForRangeDown(v,h,region (unshadowed distinct v)
        (loop_bounds bounds v (Lit 0) h) outside true false b)
    | Embed(e,b) -> Embed(e,region distinct bounds outside in_loop false b)
    | p -> p
  and region ?(top=false) ?(init=[]) ?exit distinct bounds outside in_loop discard p =
    (* Normalize at the actual scope boundary. Recognizers return suffixes of
       this right-associated spine; rebuilding every suffix retains quadratic
       copies when nested regions keep their surrounding liveness context. *)
    let rec run frame acc p =
      (* Literal private records can be observed by a different branch on a
         later loop trip. This narrow rewrite does not establish loop liveness. *)
      match (if frame=[] && not in_loop then
        corrected_x_cx ~distinct ~bounds ~outside:(acc@outside) p else None) with
      | Some(prefix,rest) ->
          report:={!report with absorbed= !report.absorbed+3;cancelled= !report.cancelled+3};
          run [] (nested distinct bounds (rest::acc@outside) in_loop prefix::acc) rest
      | None ->
      let head,rest=match p with App(a,rest) -> a,rest | a -> a,Nop in
      match (match head with Ite (g,a,b) -> Option.map (fun arm -> if arm then a else b) (decided bounds g) | _ -> None) with
      | Some live -> run frame acc (Passes.flat (seq_all [live;rest]))
      | None ->
      match (if families then piecewise head else None) with
      | Some pieces ->
          report:={!report with boundaries=("loop split by piece",1+Option.value ~default:0
            (List.assoc_opt "loop split by piece" !report.boundaries))::List.remove_assoc "loop split by piece" !report.boundaries};
          run frame acc (Passes.flat (seq_all (pieces@[rest])))
      | None ->
      match (if families then family_or_select distinct bounds outside frame head else None) with
      | Some (emitted,after) -> run after (emitted::acc) rest
      | None ->
      match (if frame_loops then loop_or_join distinct bounds outside frame head else None) with
      | Some (emitted,after) -> run after (emitted::acc) rest
      | None ->
      match unroll_loop unroll head with
      | Some trips ->
          report:={!report with boundaries=("loop written out",1+Option.value ~default:0
            (List.assoc_opt "loop written out" !report.boundaries))::List.remove_assoc "loop written out" !report.boundaries};
          run frame acc (Passes.flat (seq_all (trips@[rest])))
      | None -> match take_quarter p with
      | Some(q,rest) ->
          report:={!report with absorbed= !report.absorbed+1};
          let frame=q::frame in
          if identity ~distinct ~bounds frame then begin
            report:={!report with cancelled= !report.cancelled+List.length frame};
            run [] acc rest
          end else run frame acc rest
      | None -> match p with
        | Nop ->
            let tail=match exit with Some r -> r:=frame; Nop | None ->
              if discard then Nop else match export with
              | Some r when top && not (record_selected frame) -> r:=frame; Nop
              | Some r when top ->
                  (match export_split distinct bounds frame with
                   | Some (emitted,exported) -> r:=exported; emitted
                   | None -> flush distinct bounds "region exit" frame)
              | _ -> flush distinct bounds "region exit" frame in
            seq_all (List.rev (tail::acc))
        | App(a,rest) -> step frame acc a rest
        | a -> step frame acc a Nop
    and step frame acc a rest =
      match (match a with Call _ -> import a | _ -> None) with
      | Some imported ->
          (* the incoming frame is materialized before the call, as at any call boundary, unless the call
             transports it; the callee's exported frame is newer than it *)
          (try
             if frame=[] then raise (Refused "nothing to transport");
             let translated=fixed ?rotation_calls ?call_transport ~distinct ~bounds frame a in
             run (imported@frame) (translated::acc) rest
           with Refused why ->
             match (if frame=[] then None else entry a frame) with
             | Some (copy,after) -> run after (copy::acc) rest
             | None ->
             let materialized=flush distinct bounds why frame in
             run imported (a::materialized::acc) rest)
      | None ->
      if frame=[] then run [] (nested distinct bounds (rest::acc@outside) in_loop a::acc) rest
      else
        try
          if rewrites_selector bounds frame a then refuse "a selected frame's record is written again";
          let translated=fixed ?rotation_calls ?call_transport ~distinct ~bounds frame a in
          (match a with Meas _ | MeasP _ ->
            report:={!report with conjugated_measurements= !report.conjugated_measurements+1};
            (match translated with App _ ->
              report:={!report with signed_measurements= !report.signed_measurements+1} | _ -> ())
           | _ -> ());
          run frame (translated::acc) rest
        with Refused why ->
          match (match a with Call _ -> entry a frame | _ -> None) with
          | Some (copy,after) -> run after (copy::acc) rest
          | None ->
          let materialized=flush distinct bounds why frame in
          run [] (nested distinct bounds (rest::acc@outside) in_loop a::materialized::acc) rest
    in run (if top then initial else init) [] (Passes.flat p)
  (* `frame-families` (C-frame, round 6).  A loop whose trip leaves a Clifford C(v) on wires b + v of the data register
     (affine in the index, coefficient one), whose trips commute (their wires are disjoint, or every axis is Z) and
     whose other operations commute with the trips before them, carries the product of its trips as one family; the
     loop keeps its other operations.  A join whose arms leave different frames carries them as a selected frame on
     its classical selector (an index predicate, or the record of a `when`).  The incoming frame is first read
     through the head; any refusal leaves the head as without the option. *)
  (* An export whose frame holds record-selected quarters (a call's records are private): those are materialized at
     the exit, each moved before the older quarters that are exported, so conjugated forward through them (O S O^dag,
     read as the frame O^dag); the rest is exported.  None when a conjugation is refused. *)
  and export_split distinct bounds frame =
    let invert l=List.rev_map (fun q -> {q with rotation={q.rotation with rneg=not q.rotation.rneg}}) l in
    let record_sel q=match q.ctx with Sel {sel=Record _;_} -> true | _ -> false in
    try
      let rec go older emitted = function
        | [] -> Some (seq_all (List.rev emitted),older)
        | q::_ as l when record_sel q ->
            let sid=match q.ctx with Sel x -> x.sid | _ -> -1 in
            let group,rest=let rec take acc = function
                | x::xs when (match x.ctx with Sel y -> y.sid=sid | _ -> false) -> take (x::acc) xs
                | xs -> List.rev acc,xs in take [] l in
            let through=invert older in
            let moved=List.map (fun x ->
                let negative,raxis=conjugate ~distinct ~bounds through x.rotation.raxis in
                {x with rotation={x.rotation with raxis;rneg=x.rotation.rneg<>negative};
                        original=fixed ~distinct ~bounds through x.original}) group in
            (* [group] is oldest first; [flush] reads newest first *)
            go older (flush distinct bounds "record selection at an export" (List.rev moved)::emitted) rest
        | q::rest -> go (q::older) emitted rest in
      go [] [] (List.rev frame)
    with Refused _ | Split _ -> None
  and family_or_select distinct bounds outside frame head =
    let saved= !report in
    let refuse_family why=note ("family: " ^ why); raise Exit in
    let sub d b body=
      let r=ref [] in
      let out=region ~exit:r d b outside true false body in
      out,!r in
    try
      let head=if frame=[] then head
        else fixed ?rotation_calls ?call_transport ~distinct ~bounds frame head in
      let family v lo hi body rebuild=
        let d=unshadowed distinct v and b=loop_bounds bounds v lo hi in
        let body',c=sub d b body in
        if c=[] then refuse_family "the trip leaves no frame";
        if not (List.for_all plain c) then refuse_family "the trip leaves a family or a selection";
        let key e=try Some (Gexpr.norm (Gexpr.fold (Gexpr.of_gexpr e))) with Gexpr.Refused _ -> None in
        let affine (f : pfactor)=f.reg=Q && f.sel=None && Prog.mentions_e v f.qubit &&
          (let base=canonical (Grid_layers.subst v (Lit 0) f.qubit) in
           match key (Add (base,Var v)),key f.qubit with Some x,Some y -> x=y | _ -> false) in
        if not (List.for_all (fun q -> List.for_all affine q.rotation.raxis) c) then refuse_family "a wire is not b + v";
        let bases=family_bases v c in
        let diagonal=List.for_all (fun q -> List.for_all (fun (f : pfactor) -> f.kind=Z) q.rotation.raxis) c in
        let le a c'=try Nat_inequality.le ~hyps:b ~monus:true a c' with Gexpr.Refused _ | Match_failure _ -> false in
        let span=Sub (hi,lo) in
        let disjoint=List.for_all (fun b1 -> List.for_all (fun b2 ->
            b1=b2 || le (Add (b1,span)) b2 || le (Add (b2,span)) b1) bases) bases in
        if not (diagonal || disjoint) then refuse_family "trips neither disjoint nor diagonal";
        (* the trip's other operations, at their facts, commute with every earlier trip *)
        let rec ops bnds = function
          | Nop | ParityC _ | PrepMagic _ -> []
          | App (x,y) -> ops bnds x @ ops bnds y
          | Cond (_,x) | CondNot (_,x) -> ops bnds x
          | Ite (g,x,y) -> ops (branch_bounds bnds g true) x @ ops (branch_bounds bnds g false) y
          | ForRange (w,l,h,x) | ForRangeH (w,l,h,x) ->
              if w=v then raise Exit else ops (loop_bounds bnds w l h) x
          | ForRangeDown (w,h,x) -> if w=v then raise Exit else ops (loop_bounds bnds w (Lit 0) h) x
          | MeasP (fs,_) | FrameP fs | FrameC fs -> List.map (fun f -> f,bnds) fs
          | Meas (x,_) -> [Ppmc.zq x,bnds]
          | PpmRot r -> List.map (fun f -> f,bnds) r.paxis
          | Rot r -> List.map (fun f -> f,bnds) r.raxis
          | Call _ | Embed _ | Gate _ -> raise Exit in
        List.iter (fun ((f : pfactor),bnds) -> if f.reg=Q then List.iter (fun base ->
            match member ~bounds:bnds base lo (Var v) f.qubit with
            | Out -> ()
            | _ when diagonal && f.kind=Z -> ()
            | _ -> refuse_family "an operation of a trip may not commute with the trips before it") bases) (ops b body');
        let fid=next_group () in
        let fv=Printf.sprintf "pbcFam%d" fid in
        let renamed q={rotation={q.rotation with raxis=List.map (Grid_layers.subst_factor v (Var fv)) q.rotation.raxis};
                       original=Grid_layers.subst_ast v (Var fv) q.original;ctx=Fam {fv;flo=lo;fhi=hi;fid}} in
        report:={!report with families= !report.families+1};
        (* a loop whose every operation joined the family is gone *)
        Some ((if Passes.flat body'=Nop then Nop else rebuild body'),List.map renamed c@frame) in
      let selection sel arm_a arm_b rebuild=
        if arm_a=[] && arm_b=[] then raise Exit;
        if not (List.for_all plain arm_a && List.for_all plain arm_b) then raise Exit;
        let sid=next_group () in
        let tag arm l=List.map (fun q -> {q with ctx=Sel {sel;arm;sid}}) l in
        report:={!report with selections= !report.selections+1};
        Some (rebuild,tag true arm_a@tag false arm_b@frame) in
      match head with
      | ForRange (v,lo,hi,body) -> family v lo hi body (fun b -> ForRange (v,lo,hi,b))
      | ForRangeDown (v,hi,body) -> family v (Lit 0) hi body (fun b -> ForRangeDown (v,hi,b))
      | Ite (g,a,b) ->
          let a',ca=sub distinct (branch_bounds bounds g true) a
          and b',cb=sub distinct (branch_bounds bounds g false) b in
          selection (Index g) ca cb (Ite (g,a',b'))
      | Cond (c,b) -> let b',cb=sub distinct bounds b in selection (Record c) cb [] (cond c b')
      | CondNot (c,b) -> let b',cb=sub distinct bounds b in selection (Record c) [] cb (cond_not c b')
      | _ -> None
    with
    | Exit -> report:=saved; None
    | (Refused _ | Import_failed _ | Grid_layers.Unsupported _) as e ->
        note ("family: " ^ Printexc.to_string e); report:=saved; None
  (* `frame-loops` (C-frame, 2 November 2026).  A loop whose body leaves the frame C (its trailing quarters, which do
     not read the index) of order m modulo nothing (C^m the identity, signed; m <= 8, found by composing) carries the
     frame C^k.F into trip k: the body becomes a choice on (v - lo) mod m, arm r the body conjugated by C^r.F, each
     arm checked to leave C^(r+1).F.  The frame after the loop is C^(n mod m).F when the trip count n is a number,
     its quarters' capsules taken at the first trip's private slots (free once the loop is over); otherwise it is
     materialized by a choice on n mod m.  A join whose arms leave the same frame carries it past the join; arms
     that differ each materialize their own.  Any refusal leaves the loop or the join as without the option. *)
  and loop_or_join distinct bounds outside frame head =
    let saved= !report in
    let inverse l=List.rev_map (fun q -> {q with rotation={q.rotation with rneg=not q.rotation.rneg}}) l in
    let same a b=identity ~distinct ~bounds (inverse b@a) in
    let power c k=List.concat (List.init k (fun _ -> c)) in
    let chain sel arms=
      let rec go r = function
        | [] -> Nop
        | [a] -> a
        | a::more -> Ite (PIsZero (if r=0 then sel else Sub (sel,Lit r)),a,go (r+1) more) in
      go 0 arms in
    let marked l=List.map (fun q -> {q with original=import_marker "frame-loop"}) l in
    let sub ?(init=[]) d b body=
      let r=ref [] in
      let out=region ~init ~exit:r d b outside true false body in
      out,!r in
    try
      match head with
      | ForRange(v,lo,hi,body) ->
          if List.exists (fun q -> List.exists (fun f -> Prog.mentions_e v f.qubit) q.rotation.raxis) frame then raise Exit;
          let d=unshadowed distinct v and b=loop_bounds bounds v lo hi in
          let _,c=sub d b body in
          if c=[] || List.exists (fun q -> List.exists (fun f -> Prog.mentions_e v f.qubit) q.rotation.raxis) c then raise Exit;
          let rec order k=if k>8 then raise Exit else if identity ~distinct ~bounds (power c k) then k else order (k+1) in
          let m=order 1 in
          if m=1 then raise Exit;
          (* the pass that found C counted nothing that stays *)
          report:=saved;
          let arms=List.init m (fun r ->
            let out,leaves=sub ~init:(marked (power c r@frame)) d b body in
            if not (same leaves (power c (r+1)@frame)) then raise Exit;
            out) in
          let loop=ForRange(v,lo,hi,chain (Mod (Sub (Var v,lo),Lit m)) arms) in
          let first=List.map (fun q -> {q with original=Grid_layers.subst_ast v lo q.original}) c in
          report:={!report with boundaries=("loop frame carried",1+Option.value ~default:0
            (List.assoc_opt "loop frame carried" !report.boundaries))::List.remove_assoc "loop frame carried" !report.boundaries};
          (match canonical (Sub (hi,lo)) with
           | Lit n -> Some (loop,power first (n mod m)@frame)
           | n ->
               let exits=List.init m (fun r -> flush distinct bounds "loop exit" (power first r@frame)) in
               Some (seq_all [loop;chain (Mod (n,Lit m)) exits],[]))
      | Ite(g,a,b) ->
          let a',ea=sub ~init:frame distinct (branch_bounds bounds g true) a
          and b',eb=sub ~init:frame distinct (branch_bounds bounds g false) b in
          if ea=[] && eb=[] && frame=[] then (report:=saved; raise Exit);
          if same ea eb then Some (Ite(g,a',b'),ea)
          else (report:=saved;
                let a'=region ~init:frame distinct (branch_bounds bounds g true) outside false false a
                and b'=region ~init:frame distinct (branch_bounds bounds g false) outside false false b in
                Some (Ite(g,a',b'),[]))
      | Cond(sc,b) | CondNot(sc,b) ->
          let b',eb=sub ~init:frame distinct bounds b in
          let rebuild x=match head with Cond _ -> Cond(sc,x) | _ -> CondNot(sc,x) in
          if eb=[] && frame=[] then (report:=saved; raise Exit);
          if same eb frame then Some (rebuild b',frame)
          else (report:=saved; raise Exit)
      | _ -> None
    with Exit | Refused _ | Import_failed _ | Grid_layers.Unsupported _ -> report:=saved; None
  in
  let outer_prune= !prune_dead in
  prune_dead:=families;
  let result=Fun.protect ~finally:(fun () -> split_count:=outer_splits+ !split_count; prune_dead:=outer_prune) (fun () ->
    let result=region ~top:true distinct bounds [] false discard_final_quantum body in
    result,{!report with splits= !split_count}) in
  result

(* This is a syntactic remainder inventory, not a gate-count estimate. A strict
   PSSPC consumer must refuse any data quarter that remains, including adaptive
   corrections. The default retains the existing all-Q scope; include_mixed
   also counts Q/Anc axes touching data, never pure ancilla synthesis. *)
let data_quarters ?(include_mixed=false) body =
  let rec count body = spine (Passes.flat body)
  and spine body =
    match take_quarter ~data_only:(not include_mixed) body with
    | Some(q,rest) -> (if List.exists(fun f->f.reg=Q)q.rotation.raxis then 1 else 0)+spine rest
    | None -> match body with
      | App(a,b) -> count a+spine b
      | Ite(_,a,b) -> count a+count b
      | Cond(_,b) | CondNot(_,b) | ForRange(_,_,_,b) | ForRangeH(_,_,_,b)
      | ForRangeDown(_,_,b) | Embed(_,b) -> count b
      | _ -> 0
  in count body

(* ── Frames across gadgets (`frame-contracts`, `frame-entries`), one implementation for every user of this pass ──

   [frame-contracts]: every gadget tries to export the frame it leaves; a caller reads it after the call, through the
   call's arguments, instead of the gadget materializing it at its exit.  A callee whose frame a caller would have to
   materialize stops exporting ([Import_failed]), and so does one whose exported frame has no fixed point within
   eight passes (a recursion that keeps widening it).  The pass kept is one whose imports are exactly the frames its
   exporters leave.  [frame-entries]: a gadget called under an incoming frame F gets a copy conjugated by F, keyed by
   F pulled back to its formals (a wire that is exactly one argument as the call maps it; a family's base and range
   likewise), at most [entry_cap] copies a gadget; the copy starts with F, marked as imported, and exports its exit
   frame, which the call then leaves.  A copy that would materialize F, a frame that does not pull back, a callee
   past its cap, or a copy already being built (a recursion) is refused: F is materialized before the call. *)

(* What one body's pass reads to carry frames across its calls. *)
type crossing = {
  import : ast -> quarter list option;
  entry : ast -> quarter list -> (ast * quarter list) option;
}

type across_result = {
  bodies : ast list;                  (* the bodies given, in order *)
  copies : gadget list;               (* `frame-entries` copies, in the order made *)
  exports : (string * int) list;      (* gadgets exporting their exit frame, its quarters *)
  copy_of : (string * string) list;   (* each copy and the gadget it conjugates *)
}

(* A frame's key for the copy table: its rotations and contexts with family binders and group ids numbered in order *)
let frame_key (frame : quarter list) =
  let ids=Hashtbl.create 4 in
  let id k=match Hashtbl.find_opt ids k with Some n -> n | None -> let n=Hashtbl.length ids in Hashtbl.add ids k n; n in
  Marshal.to_string (List.map (fun q -> match q.ctx with
    | Plain -> q.rotation,`Plain
    | Fam f -> let n=id (`F f.fid) in
        {q.rotation with raxis=List.map (Grid_layers.subst_factor f.fv (Var ("f"^string_of_int n))) q.rotation.raxis},
        `Fam (n,f.flo,f.fhi)
    | Sel s -> q.rotation,`Sel (id (`S s.sid),s.arm,s.sel)) frame) []

let across ~contracts ~entries ?(entry_cap=4) ~(gadgets : gadget list)
    ~(pass : name:string -> copy:bool -> crossing:crossing option -> export:quarter list ref option ->
             initial:quarter list -> ast -> ast)
    (bodies : (string * ast) list) : across_result =
  let entries=ref entries in
  let formals=List.map (fun g -> g.gname,g.gparams) gadgets in
  let body_of n=List.find_opt (fun g -> g.gname=n) gadgets in
  let exports : (string, quarter list) Hashtbl.t=Hashtbl.create 8
  and exporting : (string, unit) Hashtbl.t=Hashtbl.create 8
  and produced : (string, quarter list) Hashtbl.t=Hashtbl.create 8
  and copies : (string * string, string * quarter list) Hashtbl.t=Hashtbl.create 8
  and copy_count : (string, int) Hashtbl.t=Hashtbl.create 8
  and building : (string * string, unit) Hashtbl.t=Hashtbl.create 8
  and copy_gadgets=ref [] in
  (* copies whose exit frame a caller had to materialize: not made again *)
  let refused : (string * string, unit) Hashtbl.t=Hashtbl.create 8 in
  let shift m e=match m with MapId -> e | MapShift d -> Add (e,d) in
  let import=function
    | Call (n,args,m) when Hashtbl.mem exports n ->
        let ps=List.assoc n formals in
        if List.length ps<>List.length args then None else
        let at e=List.fold_left2 (fun e p a -> Grid_layers.subst p a e) e ps args in
        Some (List.map (fun q -> {(map_quarter ~wire:(fun e -> shift m (at e)) ~index:at q) with original=import_marker n})
          (Hashtbl.find exports n))
    | _ -> None in
  let rec entry a (frame : quarter list)=
    if not (contracts && !entries) || record_selected frame then None else
    match a with
    | Call (n,args,m) ->
        (match body_of n with
         | None -> None
         | Some g when List.length g.gparams<>List.length args -> None
         | Some g ->
           let pairs=List.combine g.gparams args in
           let same a b=try Gexpr.(fold (Sub (a,b))=Lit 0 && fold (Sub (b,a))=Lit 0) with Gexpr.Refused _ -> false in
           (* an expression of the caller as one of the callee's formals, or a number *)
           let index e=if Prog.closed_e e then Some e
             else match List.filter (fun (_,a) -> same e a) pairs with (p,_)::_ -> Some (Var p) | [] -> None in
           (* a data wire as the callee names it: one of its arguments, or under the identity map a number, which
              names the same qubit in the callee *)
           let literal e=m=MapId && Prog.closed_e e in
           let wire fv e=match List.filter (fun (_,a) -> same e (shift m a)) pairs with
             | (p,_)::_ -> Some (Var p)
             | [] when literal e -> Some e
             | [] -> (match fv with
                 | Some v when Prog.mentions_e v e ->
                     let base=canonical (Grid_layers.subst v (Lit 0) e) in
                     if not (same e (Add (base,Var v))) then None
                     else if literal base then Some e
                     else (match List.filter (fun (_,a) -> same base (shift m a)) pairs with
                      | (p,_)::_ -> Some (Add (Var p,Var v))
                      | _ -> None)
                 | _ -> None) in
           let pull q=
             let fv=match q.ctx with Fam f -> Some f.fv | _ -> None in
             let axis=List.map (fun (f : pfactor) ->
                 if f.reg<>Q || f.sel<>None then None else Option.map (fun qubit -> {f with qubit}) (wire fv f.qubit))
                 q.rotation.raxis in
             if List.mem None axis then None else
             let ctx=match q.ctx with
               | Plain -> Some Plain
               | Fam f -> (match index f.flo,index f.fhi with
                   | Some flo,Some fhi -> Some (Fam {f with flo;fhi}) | _ -> None)
               | Sel ({sel=Index g;_} as x) ->
                   let p=match g with
                     | PIsZero e -> Option.map (fun e -> PIsZero e) (index e)
                     | PNonzero e -> Option.map (fun e -> PNonzero e) (index e)
                     | PTestBit (a,b) -> (match index a,index b with Some a,Some b -> Some (PTestBit (a,b)) | _ -> None) in
                   Option.map (fun g -> Sel {x with sel=Index g}) p
               | Sel _ -> None in
             Option.map (fun ctx -> {rotation={q.rotation with raxis=List.map Option.get axis};
                                     original=import_marker ("entry:"^n);ctx}) ctx in
           let pulled=List.map pull frame in
           if List.mem None pulled then None else
           let pulled=List.map Option.get pulled in
           let key=frame_key pulled in
           let at e=List.fold_left2 (fun e p a -> Grid_layers.subst p a e) e g.gparams args in
           let back copy exit=List.map (fun q ->
               {(map_quarter ~wire:(fun e -> shift m (at e)) ~index:at q) with original=import_marker copy}) exit in
           if Hashtbl.mem refused (n,key) then None else
           match Hashtbl.find_opt copies (n,key) with
           | Some (copy,exit) -> Some (Call (copy,args,m),back copy exit)
           | None ->
             let made=Option.value ~default:0 (Hashtbl.find_opt copy_count n) in
             if made>=entry_cap || Hashtbl.mem building (n,key) then None else begin
               Hashtbl.replace building (n,key) ();
               let exit=ref [] in
               let result=try Some (pass ~name:n ~copy:true ~crossing:(Some {import;entry}) ~export:(Some exit)
                                      ~initial:pulled g.gbody)
                 with Import_failed _ | Refused _ -> None in
               Hashtbl.remove building (n,key);
               match result with
               | None -> None
               | Some out ->
                 let copy=Printf.sprintf "%s__frame%d" n (made+1) in
                 Hashtbl.replace copy_count n (made+1);
                 Hashtbl.replace copies (n,key) (copy,!exit);
                 copy_gadgets:={gname=copy;gparams=g.gparams;gbody=out}:: !copy_gadgets;
                 Some (Call (copy,args,m),back copy !exit)
             end)
    | _ -> None in
  let crossing=if contracts then Some {import;entry} else None in
  let run ()=
    Hashtbl.reset produced; Hashtbl.reset copies; Hashtbl.reset copy_count; copy_gadgets:=[];
    let out=List.map (fun (name,body) ->
        let export=if contracts && Hashtbl.mem exporting name then Some (ref []) else None in
        let b=pass ~name ~copy:false ~crossing ~export ~initial:[] body in
        (match export with Some r -> Hashtbl.replace produced name !r | None -> ());
        b) bodies in
    out,List.rev !copy_gadgets in
  let bodies,copy_list=if not contracts then run () else begin
    List.iter (fun (n,_) -> Hashtbl.replace exporting n ()) formals;
    let rounds=ref 0 in
    let rec settle tries=
      incr rounds;
      (* a bound on the rounds, past which no copy is made and no gadget exports *)
      if !rounds>64 then (entries:=false; Hashtbl.reset exporting; Hashtbl.reset exports);
      match run () with
      | exception Import_failed callee when Hashtbl.mem exporting callee ->
          note ("across: a caller materializes " ^ callee);
          Hashtbl.remove exporting callee; Hashtbl.remove exports callee; settle tries
      | exception Import_failed callee ->
          note ("across: a caller materializes " ^ callee);
          (* a copy's exit frame: that copy is not made again *)
          (match Hashtbl.fold (fun k (c,_) acc -> if "entry:"^c=callee || c=callee then Some k else acc) copies None with
           | Some k -> Hashtbl.replace refused k ()
           | None -> entries:=false);
          settle tries
      | result ->
          let changed=Hashtbl.fold (fun n () acc ->
              let now=Option.value ~default:[] (Hashtbl.find_opt produced n) in
              let before=Option.value ~default:[] (Hashtbl.find_opt exports n) in
              if List.map (fun q -> q.rotation,q.ctx) now=List.map (fun q -> q.rotation,q.ctx) before then acc
              else n::acc) exporting [] in
          if changed=[] then result
          else if tries>=8 then (
            List.iter (fun n -> Hashtbl.remove exporting n; Hashtbl.remove exports n) changed; settle 0)
          else (
            List.iter (fun n -> match Hashtbl.find_opt produced n with
              | Some (_::_ as f) -> Hashtbl.replace exports n f
              | _ -> Hashtbl.remove exports n) changed;
            settle (tries+1)) in
    settle 0 end in
  {bodies;copies=copy_list;
   exports=Hashtbl.fold (fun n f acc -> if f=[] then acc else (n,List.length f)::acc) exports [];
   copy_of=Hashtbl.fold (fun (n,_) (copy,_) acc -> (copy,n)::acc) copies []}
