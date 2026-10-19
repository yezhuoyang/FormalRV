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

type quarter = { rotation : rot_sym; original : ast }
type report = {
  absorbed : int;
  materialized : int;
  cancelled : int;
  conjugated_measurements : int;
  signed_measurements : int;
  boundaries : (string * int) list;
}

let empty_report = {absorbed=0;materialized=0;cancelled=0;
  conjugated_measurements=0;signed_measurements=0;boundaries=[]}

let combine a b = {
  absorbed=a.absorbed+b.absorbed;materialized=a.materialized+b.materialized;
  cancelled=a.cancelled+b.cancelled;
  conjugated_measurements=a.conjugated_measurements+b.conjugated_measurements;
  signed_measurements=a.signed_measurements+b.signed_measurements;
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

(* The rotation IR uses U=exp(-/+ i pi A/4) for rneg=false/true
   (PauliRotation.Correctness.SingleQubitRows). U^dag P U=P when commuting
   and +/- i A P otherwise. Newest frame rotation is conjugated first. *)
let conjugate ?(distinct=[]) ?(bounds=[]) (frame : quarter list) fs =
  if not (unselected fs) then refuse "record-selected Pauli factors need a runtime frame";
  List.fold_left (fun (negative,fs) q ->
    if Ppmc.commutes_d distinct q.rotation.raxis fs=Some true then negative,fs
    else begin
      let keys=sites ~distinct ~bounds [fs;q.rotation.raxis] in
      let p=pauli keys fs and a=pauli keys q.rotation.raxis in
      if Surgery_algebra.commute a p then negative,fs else begin
        Surgery_algebra.mul_into a p;
        a.e <- (a.e + (if q.rotation.rneg then 3 else 1)) land 3;
        let sign,fs=factors keys a in negative<>sign,fs
      end
    end) (false,fs) frame

(* A Clifford whose symplectic action fixes every X/Z generator is a Pauli,
   up to global phase. Its signs give the Pauli's Z/X components respectively.
   Reuse the same exact signed conjugation as identity recognition; unresolved
   aliases or a genuinely non-Pauli Clifford remain materialized capsules. *)
let pauli_frame ?(distinct=[]) ?(bounds=[]) frame =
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
                   original=seq_all (five@[FrameP fs'])},tail)
        | _ -> Some ({rotation={rneg=false;rexp=Lit 2;raxis=axis};
                      original=seq_all five},rest)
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

(* A caller may describe another known operation by transporting its Pauli
   operands. The callback receives the current branch/loop facts, never facts
   captured outside a shadowing binder. Unknown calls must return None. *)
type call_transport =
  distinct:Ppmc.dwires -> bounds:(gexpr * gexpr) list ->
  conjugate:(pfactor list -> bool * pfactor list) -> ast -> ast option

let rec fixed ?rotation_calls ?call_transport ~distinct ?(bounds=[]) frame p =
  let axis fs=conjugate ~distinct ~bounds frame fs in
  let go=fixed ?rotation_calls ?call_transport ~distinct ~bounds frame in
  let loop variable lo hi body =
    if List.exists (fun q -> List.exists (fun f -> Prog.mentions_e variable f.qubit)
      q.rotation.raxis) frame then refuse "loop binder shadows incoming frame support";
    fixed ?rotation_calls ?call_transport ~distinct:(unshadowed distinct variable)
      ~bounds:(loop_bounds bounds variable lo hi) frame body in
  match p with
  | Nop | ParityC _ -> p
  | App(a,b) -> App(go a,go b)
  | MeasP(fs,dst) -> let n,fs=axis fs in signed_measure n fs dst
  | Meas(q,c) -> let n,fs=axis [Ppmc.zq q] in signed_measure n fs {creg=C;cidx=c}
  | FrameP fs -> let _,fs=axis fs in if fs=[] then Nop else FrameP fs
  | PpmRot r -> let n,fs=axis r.paxis in PpmRot {r with pneg=r.pneg<>n;paxis=fs}
  | Rot r -> let n,fs=axis r.raxis in Rot {r with rneg=r.rneg<>n;raxis=fs}
  | PrepMagic _ -> p
  | Cond(s,b) -> Cond(s,go b)
  | CondNot(s,b) -> CondNot(s,go b)
  | Ite(g,a,b) -> Ite(g,
      fixed ?rotation_calls ?call_transport ~distinct ~bounds:(branch_bounds bounds g true) frame a,
      fixed ?rotation_calls ?call_transport ~distinct ~bounds:(branch_bounds bounds g false) frame b)
  | ForRange(v,l,h,b) -> ForRange(v,l,h,loop v l h b)
  | ForRangeH(v,l,h,b) -> ForRangeH(v,l,h,loop v l h b)
  | ForRangeDown(v,h,b) -> ForRangeDown(v,h,loop v (Lit 0) h b)
  | Embed _ -> refuse "placement boundary"
  | Call _ ->
      let transported = match rotation_calls with
        | Some calls -> (match calls.describe p with
            | Some r -> let sign,raxis=axis r.raxis in
                Some(calls.emit {r with raxis;rneg=r.rneg<>sign})
            | None -> None)
        | None -> None in
      (match transported with Some p -> p | None ->
        match Option.bind call_transport (fun transport ->
          transport ~distinct ~bounds ~conjugate:axis p) with
        | Some p -> p | None -> refuse "call boundary")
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

let apply_generated ?(distinct=[]) ?(bounds=[]) ?rotation_calls ?call_transport ?(discard_final_quantum=false) body =
  let report=ref empty_report in
  let boundary name=report:={!report with boundaries=
    (name,1+Option.value ~default:0 (List.assoc_opt name !report.boundaries))::
      List.remove_assoc name !report.boundaries} in
  let flush distinct bounds why frame =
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
        | q::rest when q.rotation=r -> q.original,rest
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
  and region distinct bounds outside in_loop discard p =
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
            let tail=if discard then Nop else flush distinct bounds "region exit" frame in
            seq_all (List.rev (tail::acc))
        | App(a,rest) -> step frame acc a rest
        | a -> step frame acc a Nop
    and step frame acc a rest =
      if frame=[] then run [] (nested distinct bounds (rest::acc@outside) in_loop a::acc) rest
      else
        try
          let translated=fixed ?rotation_calls ?call_transport ~distinct ~bounds frame a in
          (match a with Meas _ | MeasP _ ->
            report:={!report with conjugated_measurements= !report.conjugated_measurements+1};
            (match translated with App _ ->
              report:={!report with signed_measurements= !report.signed_measurements+1} | _ -> ())
           | _ -> ());
          run frame (translated::acc) rest
        with Refused why ->
          let materialized=flush distinct bounds why frame in
          run [] (nested distinct bounds (rest::acc@outside) in_loop a::materialized::acc) rest
    in run [] [] (Passes.flat p)
  in
  let result=region distinct bounds [] false discard_final_quantum body in
  result,!report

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
