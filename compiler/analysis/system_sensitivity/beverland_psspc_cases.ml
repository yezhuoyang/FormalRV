open Formalrv_compile
open Gexpr
open Qppm_ast

let count=ref 0
let check label condition = incr count;if not condition then failwith label
let factor kind q={kind;qubit=Lit q;reg=Q;sel=None}
let quarter ?(negative=false) axis =
  let rotation={rneg=negative;rexp=Lit 2;raxis=axis} in
  Frame_quarters.{rotation;original=Ppmc.quarter_rot (Lit 0) (Lit 0) rotation;ctx=Plain}
let axis n word = List.filter_map (fun q -> match (word lsr (2*q)) land 3 with
  | 0 -> None | 1 -> Some (factor X q) | 2 -> Some (factor Y q) | _ -> Some (factor Z q))
  (List.init n Fun.id)

(* Independent Clifford conjugation through the existing stabilizer simulator:
   map the generator to Z with H/S and CNOT, apply S or Sdag, then undo the map.
   This uses tableau gate rules rather than Surgery_algebra's Pauli product. *)
let reference n (q : Frame_quarters.quarter) fs =
  let row=Sysc_stab.pauli_row n (List.map (fun f ->
    Prog.eval0 f.qubit,Surgery_algebra.code_pauli f.kind) fs) in
  let operations=List.concat_map (fun f -> let i=Prog.eval0 f.qubit in
    match f.kind with X -> ["H",i,None] | Y -> ["Sdg",i,None;"H",i,None] | Z -> []) q.rotation.raxis in
  let pivot=Prog.eval0 (List.hd q.rotation.raxis).qubit in
  let operations=operations @ List.filter_map (fun f -> let i=Prog.eval0 f.qubit in
    if i=pivot then None else Some("CNOT",i,Some pivot)) q.rotation.raxis in
  let apply (name,a,b) = List.iter (fun g -> Sysc_stab.apply_row g row)
    (match b with None -> Sysc_stab.rgates1 name a | Some b -> Sysc_stab.rgates2 name a b) in
  List.iter apply operations;
  (* Positive IR quarter is S (exp(-i*pi*Z/4)), so U^dag P U uses Sdag. *)
  apply ((if q.rotation.rneg then "S" else "Sdg"),pivot,None);
  List.iter (fun (name,a,b) -> apply ((if name="Sdg" then "S" else name),a,b))
    (List.rev operations);
  row.s.c,List.map (fun (i,p) -> factor (match p with Code.PX -> X | Code.PY -> Y | Code.PZ -> Z) i)
    (Sysc_stab.row_sites row n)

let () =
  for n=1 to 3 do
    let words=1 lsl (2*n) in
    for a=1 to words-1 do for p=0 to words-1 do
      List.iter (fun negative ->
        let q=quarter ~negative (axis n a) and fs=axis n p in
        check "signed conjugation agrees with independent Clifford tableau"
          (Frame_quarters.conjugate [q] fs=reference n q fs)) [false;true]
    done done
  done;
  let h=Ppmc.rots_to_ppm_from (Lit 0) (Lit 0) (Ppmc.h_rots_sym (Lit 0)) |> fun (p,_,_) -> p in
  let program=seq_all [h;Meas(Lit 0,Lit 0)] in
  let transformed,r=Pbc_frame.apply_generated ~discard_final_quantum:true program in
  check "classical-output H measurement becomes X" (Passes.flat transformed=MeasP([factor X 0],{creg=C;cidx=Lit 0}));
  check "three Hadamard quarters absorbed" (r.absorbed=3 && r.materialized=0);
  let retained,r=Pbc_frame.apply_generated program in
  check "quantum output defaults to retaining its frame" (r.materialized=3 && Pbc_frame.data_quarters retained=3);
  let retained,_=Pbc_frame.apply_generated h in
  check "noncommuting equal quarters retain distinct original private capsules"
    (Passes.flat retained=Passes.flat h);
  let boundary_program=seq_all[h;Call("opaqueFrameBoundary",[],MapId)] in
  let left=List.fold_left(fun a b->App(a,b)) Nop (Measurement_lowering.flatten_items boundary_program) in
  let control={creg=C;cidx=Lit 9} in
  List.iter(fun wrap->
    let a,ra=Pbc_frame.apply_generated(wrap boundary_program)
    and b,rb=Pbc_frame.apply_generated(wrap left) in
    check "frame scope normalization preserves left-associated capsules"
      (Passes.flat a=Passes.flat b && ra=rb && ra.absorbed=3 && ra.materialized=3);
    check "quarter inventory normalizes each nested scope"
      (Pbc_frame.data_quarters(wrap boundary_program)=3 && Pbc_frame.data_quarters(wrap left)=3)
  ) [(fun p->p);(fun p->Cond(control,p));(fun p->CondNot(control,p));
     (fun p->Ite(PNonzero(Var "frameGuard"),p,Nop));
     (fun p->ForRange("frameI",Lit 0,Var "frameN",p));
     (fun p->ForRangeH("frameI",Lit 0,Var "frameN",p));
     (fun p->ForRangeDown("frameI",Var "frameN",p));
     (fun p->Embed(Var "frameOffset",p))];
  let repeated=seq_all(List.init 128(fun _->boundary_program)) in
  let retained,report=Pbc_frame.apply_generated repeated in
  check "long normalized spine retains every opaque boundary and private capsule"
    (Passes.flat retained=Passes.flat repeated && report.absorbed=384 && report.materialized=384 &&
     Pbc_frame.data_quarters retained=384);
  for n=1 to 3 do
    for a=1 to (1 lsl (2*n))-1 do
      List.iter (fun negative ->
        let r={rneg=negative;rexp=Lit 2;raxis=axis n a} in
        let emit rs=let p,_,_=Ppmc.rots_to_ppm_from (Lit 0) (Lit 0) rs in p in
        let paired,report=Pbc_frame.apply_generated (emit [r;r]) in
        check "two same-sign quarters become the exact Pauli frame"
          (Passes.flat paired=FrameP r.raxis && report.materialized=0 && report.cancelled=2);
        let opposite,report=Pbc_frame.apply_generated (emit [r;{r with rneg=not negative}]) in
        check "opposite-sign quarters cancel without a quantum-output discard"
          (Passes.flat opposite=Nop && report.cancelled=2);
        let tripled,report=Pbc_frame.apply_generated (emit [r;r;r]) in
        check "three signed quarters retain one original capsule after the Pauli"
          (Passes.flat tripled=Passes.flat(seq_all[FrameP r.raxis;emit [r]])
           && report.materialized=1 && report.cancelled=2)
      ) [false;true]
    done
  done;
  List.iter (fun negative ->
    let z={rneg=negative;rexp=Lit 2;raxis=[factor Z 0]}
    and x={rneg=not negative;rexp=Lit 2;raxis=[factor X 1]} in
    let body,_,_=Ppmc.rots_to_ppm_from (Lit 0) (Lit 0) [z;x;z] in
    let expected=seq_all[FrameP z.raxis;Ppmc.quarter_rot (Add(Lit 0,Lit 1)) (Lit 2) x] in
    let merged,report=Pbc_frame.apply_generated body in
    check "commuting separation permits merging while retaining the middle capsule"
      (Passes.flat merged=Passes.flat expected && report.materialized=1)
  ) [false;true];
  let opposite=quarter [factor Z 0] in
  let signed,_=Pbc_frame.apply_generated ~discard_final_quantum:true
    (seq_all [opposite.original;MeasP([factor X 0],{creg=C;cidx=Lit 4})]) in
  check "negative measured axis preserves the output record" (Passes.flat signed=
    seq_all [FrameP [factor X 0];MeasP([factor Y 0],{creg=C;cidx=Lit 4});FrameP [factor X 0]]);
  let twice,r=Pbc_frame.apply_generated (seq_all [h;h]) in
  check "Clifford identity is cancelled without discarding quantum state"
    (Passes.flat twice=Nop && r.cancelled=6 && r.materialized=0);
  let source p={empty_file with prog_qubits=Some(Lit 1);prog_bits=Some(Lit 0);
    prog_body=Some p} in
  let z=quarter [factor Z 0] and x=quarter [factor X 0] in
  let exposed,_,_=Ppmc.rots_to_ppm_from (Lit 0) (Lit 0)
    [z.rotation;x.rotation;x.rotation;z.rotation] in
  let first,_=Pbc_frame.apply_generated exposed in
  let repeated=Beverland_psspc.transform (source exposed) in
  check "a nonadjacent Pauli frame is recognized directly at its boundary"
    (Passes.flat first=FrameP[factor X 0] && Beverland_psspc.remaining_quarters repeated=0 &&
     List.assoc "program" repeated.frame_passes=1 &&
     Passes.flat(Option.get repeated.transformed.prog_body)=FrameP[factor X 0]);
  check "single-pass Pauli recovery counts eliminated capsules without revisiting them"
    (repeated.frame_report.absorbed=4 && repeated.cumulative_frame_report.absorbed=4 &&
     repeated.frame_report.materialized=0 && repeated.cumulative_frame_report.materialized=0);
  List.iter (fun axis ->
    let q=quarter axis in
    let rotations=[z.rotation;q.rotation;q.rotation;z.rotation] in
    let body,_,_=Ppmc.rots_to_ppm_from (Lit 0) (Lit 0) rotations in
    let pending=List.rev_map (fun rotation -> Frame_quarters.{rotation;original=Nop;ctx=Plain}) rotations in
    check "signed generator images recover the full one- or two-wire Pauli"
      (Frame_quarters.pauli_frame pending=Some axis);
    let output,report=Pbc_frame.apply_generated(seq_all[body;Call("opaque",[],MapId)]) in
    check "Pauli recovery retains an unknown call after the exact correction"
      (Passes.flat output=seq_all[FrameP axis;Call("opaque",[],MapId)] &&
       report.materialized=0 && report.cancelled=4)
  ) [[factor Y 0];[factor X 0;factor X 1]];
  let unknown_a={(factor Z 0) with qubit=Var "unknown_a"}
  and unknown_b={(factor X 0) with qubit=Var "unknown_b"} in
  check "Pauli recovery refuses an unresolved alias instead of identifying names"
    (Frame_quarters.pauli_frame [quarter [unknown_a];quarter [unknown_b];
       quarter [unknown_b];quarter [unknown_a]]=None);
  check "a genuine Hadamard frame is not mistaken for a Pauli"
    (Frame_quarters.pauli_frame(List.rev_map(fun rotation->Frame_quarters.{rotation;original=Nop;ctx=Plain})
      (Ppmc.h_rots_sym(Lit 0)))=None);
  let retained=Beverland_psspc.transform(source h) in
  check "no-progress repetition retains the quantum-output frame and terminates"
    (List.assoc "program" retained.frame_passes=1 &&
     Passes.flat(Option.get retained.transformed.prog_body)=Passes.flat h);
  let opaque=Beverland_psspc.transform(source(seq_all[z.original;Call("opaque",[],MapId)])) in
  check "repetition preserves an unresolved call boundary"
    (List.assoc "program" opaque.frame_passes=1 &&
     Beverland_psspc.remaining_quarters opaque=1 &&
     List.mem_assoc "call boundary" opaque.frame_report.boundaries);
  let f={(factor X 0) with qubit=Var "a"} and g={(factor Z 0) with qubit=Var "b"} in
  let q=quarter [f] in
  let untouched,r=Pbc_frame.apply_generated (seq_all [q.original;FrameP [g]]) in
  check "unknown symbolic alias materializes" (r.materialized=1 && Pbc_frame.data_quarters untouched=1);
  let _,r=Pbc_frame.apply_generated ~distinct:[Var "a",Var "b"]
    ~discard_final_quantum:true (seq_all [q.original;FrameP [g]]) in
  check "explicit distinctness permits conjugation" (r.materialized=0);
  let a={(factor X 0) with qubit=Var "a"}
  and ai={(factor Z 0) with qubit=Add(Var "a",Var "i")} in
  let q=quarter [a] in
  let positive=Ite(PNonzero(Var "i"),FrameP [ai],Nop) in
  let _,r=Pbc_frame.apply_generated ~discard_final_quantum:true
    (seq_all[q.original;positive]) in
  check ("active nonzero branch bounds prove natural wire separation: " ^
    String.concat "," (List.map fst r.boundaries)) (r.materialized=0);
  let _,r=Pbc_frame.apply_generated ~discard_final_quantum:true
    (seq_all[q.original;Ite(PNonzero(Var "i"),FrameP [ai],FrameP [ai])]) in
  check "a branch bound never leaks into its zero sibling"
    (r.materialized=1 && List.mem_assoc "symbolic wire separation is unresolved" r.boundaries);
  List.iter (fun loop ->
    let _,r=Pbc_frame.apply_generated ~bounds:[Lit 1,Var "i"]
      ~discard_final_quantum:true (seq_all[q.original;loop(FrameP [ai])]) in
    check "outer natural bounds cannot prove separation after loop-binder shadowing"
      (r.materialized=1 && List.mem_assoc "symbolic wire separation is unresolved" r.boundaries);
    let _,r=Pbc_frame.apply_generated ~bounds:[Lit 1,Var "i"]
      ~discard_final_quantum:true (loop(seq_all[q.original;FrameP [ai]])) in
    check "nested frames cannot inherit an outer bound on the loop binder"
      (r.materialized=1 && List.mem_assoc "symbolic wire separation is unresolved" r.boundaries)
  ) [(fun b->ForRange("i",Lit 0,Lit 2,b));
     (fun b->ForRangeH("i",Lit 0,Lit 2,b));
     (fun b->ForRangeDown("i",Lit 2,b))];
  List.iter (fun loop ->
    let _,r=Pbc_frame.apply_generated ~discard_final_quantum:true
      (seq_all[q.original;loop(FrameP [ai])]) in
    check "active loop lower bound proves separation without sampling its index"
      (r.materialized=0)
  ) [(fun b->ForRange("i",Lit 1,Lit 3,b));
     (fun b->ForRangeH("i",Lit 1,Lit 3,b))];
  let _,r=Pbc_frame.apply_generated ~bounds:[Lit 1,Var "i"]
    ~discard_final_quantum:true
    (seq_all[q.original;ForRange("i",Var "i",Add(Var "i",Lit 1),FrameP [ai])]) in
  check "self-referential loop headers do not identify old and bound variables"
    (r.materialized=1 && List.mem_assoc "symbolic wire separation is unresolved" r.boundaries);
  check "a fact that names the binder inside a table maximum is removed at the loop"
    (Frame_choices.unshadowed [TableMax("T",Var "i"),Lit 0] "i"=[]);
  check "a loop header with a table maximum gives the two facts of its binder"
    (Frame_choices.loop_bounds [] "i" (TableMax("T",Var "n")) (Lit 4)
     =[TableMax("T",Var "n"),Var "i";Add(Var "i",Lit 1),Lit 4]);
  let _,r=Pbc_frame.apply_generated ~bounds:[Lit 1,TableMax("T",Var "i")]
    ~discard_final_quantum:true (seq_all[q.original;FrameP [ai]]) in
  check "unsupported inequality syntax retains the unresolved-alias boundary"
    (r.materialized=1 && List.mem_assoc "symbolic wire separation is unresolved" r.boundaries);
  List.iter (fun loop ->
    let i={(factor Z 0) with qubit=Var "i"} in
    let q=quarter [i] in
    let body=MeasP([{i with kind=X}],{creg=C;cidx=Lit 0}) in
    let _,r=Pbc_frame.apply_generated (seq_all [q.original;loop body]) in
    check "shadowing loop does not capture an outer frame index"
      (List.mem_assoc "loop binder shadows incoming frame support" r.boundaries && r.materialized=1);
    let x={(factor Z 0) with qubit=Var "x"} in
    let q=quarter [x] in
    let _,r=Pbc_frame.apply_generated ~distinct:[Var "x",Var "i"]
      (seq_all [q.original;loop body]) in
    check "outer inequality is not reused for a shadowing loop index"
      (List.mem_assoc "symbolic wire separation is unresolved" r.boundaries);
    let _,r=Pbc_frame.apply_generated ~distinct:[Var "x",Var "i"]
      (loop(seq_all[q.original;body])) in
    check "a nested frame does not inherit a shadowed outer inequality"
      (List.mem_assoc "symbolic wire separation is unresolved" r.boundaries))
    [(fun b->ForRange("i",Lit 1,Lit 2,b));
     (fun b->ForRangeH("i",Lit 1,Lit 2,b));
     (fun b->ForRangeDown("i",Lit 2,b))];
  check "declared unconditional inequality supplies separation"
    (Frame_quarters.distinct_from_requires (Requires.parse "a != b")=[Var "a",Var "b"]);
  check "a disjunct does not become an unconditional separation"
    (Frame_quarters.distinct_from_requires
      (Requires.parse ("a != b "^Requires.disj_s^" c != d"))=[]);
  check "disjunctive bounds are not silently assumed by frame transport"
    (Code_layout.facts_of_requires
      (Requires.parse ("1 <= i "^Requires.disj_s^" i = 0"))=[]);
  let guard=Cond({creg=C;cidx=Lit 0},opposite.original) in
  let transformed,_=Pbc_frame.apply_generated guard in
  check "adaptive Clifford is not silently eliminated" (Pbc_frame.data_quarters transformed=1);
  let cx,_,_=Ppmc.rots_to_ppm_from (Lit 10) (Lit 100)
    (Ppmc.cx_rots_sym (Lit 0) (Lit 1)) in
  let reset_h,_,_=Ppmc.rots_to_ppm_from (Lit 13) (Lit 106) (Ppmc.h_rots_sym(Lit 1)) in
  let outcome={creg=C;cidx=Lit 0} in
  let read=MeasP([factor X 1],outcome) in
  let correction=Cond(outcome,seq_all[FrameP[factor X 2];FrameP[factor Z 0;factor Z 1]]) in
  let corrected=seq_all[read;correction;cx;reset_h] in
  let dropped,_=Pbc_frame.apply_generated corrected in
  check "corrected X eigenstate removes only the following generated CX"
    (Pbc_frame.data_quarters dropped=3 &&
     Passes.flat dropped=Passes.flat(seq_all[read;correction;reset_h]));
  let keeps label body = check label
    (Frame_idioms.corrected_x_cx ~distinct:[] ~bounds:[] ~outside:[] body=None) in
  keeps "missing X-read correction retains the CX"
    (seq_all[read;Cond(outcome,FrameP[factor Z 0]);cx;reset_h]);
  keeps "an intervening target operation retains the CX"
    (seq_all[read;Cond(outcome,seq_all[FrameP[factor X 1];FrameP[factor Z 1]]);cx;reset_h]);
  keeps "selected target correction retains the CX"
    (seq_all[read;Cond(outcome,FrameP[{(factor Z 1) with sel=Some outcome}]);cx;reset_h]);
  keeps "selected factors in a CX capsule retain the CX"
    (seq_all[read;correction;Stream_windows.map_stmt(fun f->{f with sel=Some outcome}) Fun.id cx;reset_h]);
  keeps "aliased private CX outcomes retain the CX"
    (seq_all[read;correction;Qppm_ast.map_exprs(function Lit 101->Lit 100 | e->e) cx;reset_h]);
  let observer=Cond({creg=M;cidx=Lit 100},FrameP[factor Z 2]) in
  keeps "an observed private CX outcome retains its producer"
    (seq_all[read;correction;cx;observer;reset_h]);
  check "an enclosing continuation cannot observe an eliminated CX record"
    (Frame_idioms.corrected_x_cx ~distinct:[] ~bounds:[] ~outside:[observer] corrected=None);
  let nested=seq_all[Ite(PNonzero(Var "active"),corrected,Nop);observer] in
  let nested,_=Pbc_frame.apply_generated nested in
  check "outer continuations reach the actual nested-region privacy guard"
    (Pbc_frame.data_quarters nested=6);
  List.iter(fun loop ->
    let body=loop(Ite(PIsZero(Var "trip"),corrected,observer)) in
    let body,_=Pbc_frame.apply_generated body in
    check "a different loop trip may observe the private CX records"
      (Pbc_frame.data_quarters body=6))
    [(fun b->ForRange("trip",Lit 0,Lit 2,b));
     (fun b->ForRangeH("trip",Lit 0,Lit 2,b));
     (fun b->ForRangeDown("trip",Lit 2,b))];
  let symbolic=Qppm_ast.map_exprs(function Lit 0->Var "control" | Lit 1->Var "target" | e->e) corrected in
  keeps "unresolved corrected-X control/target alias retains the CX" symbolic;
  (* Compare complete coherent columns, including a spectator entangled with
     the measured qubit, through the existing source instrument engine. *)
  let source_reset keep_cx =
    let open Prog in
    Jones_toffoli.seq [CH(Lit 2);CCXg(Lit 2,Lit 1);CH(Lit 0);
      CH(Lit 1);CMeasure(Lit 1,Lit 0);CH(Lit 1);
      CCif(Lit 0,Jones_toffoli.seq[CX_(Lit 2);CRz(Lit 0,Lit 0);CRz(Lit 1,Lit 0)]);
      (if keep_cx then CCXg(Lit 0,Lit 1) else CSkip);CH(Lit 1)] in
  for input=0 to 7 do for outcome=0 to 1 do
    let before=Source_branch.branch ~qubits:3 ~input ~outcome (source_reset true)
    and after=Source_branch.branch ~qubits:3 ~input ~outcome (source_reset false) in
    check "corrected-X CX removal preserves each coherent branch and final reset"
      (Array.for_all Fun.id(Array.mapi(fun i amplitude ->
        Complex.norm(Complex.sub amplitude after.(i))<1e-10) before))
  done done;
  let call=Call("callee",[],MapId) in
  let _,r=Pbc_frame.apply_generated (seq_all [h;call]) in
  check "calls preserve and report the frame boundary" (List.mem_assoc "call boundary" r.boundaries && r.materialized=3);
  let selected={(factor X 0) with sel=Some {creg=C;cidx=Lit 0}} in
  let _,r=Pbc_frame.apply_generated (seq_all [h;FrameP [selected]]) in
  check "selected factors do not become an uncharged runtime frame" (r.materialized=3);
  let text="program[q: 1, c: 5]:\n"^String.concat "\n" (Ppmc.render_body 2 signed)^"\n" in
  check "transformed signs round-trip through existing parser"
    (Option.map Passes.flat (Qppm_parse.parse_file text).prog_body=Some(Passes.flat signed));
  let report=Beverland_psspc.transform {empty_file with prog_body=Some guard} in
  check "strict PSSPC gate refuses an adaptive remainder"
    (match Beverland_psspc.require_eliminated report with Error _ -> true | Ok () -> false);
  let ht=Ppmc.rots_to_ppm_from (Lit 0) (Lit 0)
    (Ppmc.h_rots_sym (Lit 0) @ [{rneg=false;rexp=Lit 3;raxis=[factor Z 0]}]
      @ Ppmc.h_rots_sym (Lit 0)) |> fun (p,_,_) -> p in
  let result=Beverland_psspc.transform {empty_file with prog_body=Some ht} in
  check "frame crosses delegated T and cancels on return"
    (result.delegated_sites=1 && result.frame_report.cancelled=6
     && Beverland_psspc.remaining_quarters result=0);
  let unresolved=Call("psspcExternalT0",[Lit 0],MapId) in
  let delegated=Beverland_psspc.delegate_t {empty_file with
    prog_body=Some(seq_all[ht;unresolved]);gadgets=[{gname="unrelated";gparams=[];
      gbody=Cond({creg=C;cidx=Lit 0},Call("psspcExternalT1",[Lit 0],MapId))}]} in
  check "T registry reserves unresolved program and nested gadget call targets"
    (delegated.calls.describe unresolved=None &&
     List.map(fun g->g.gname)(delegated.helpers())=["psspcExternalT2"]);
  List.iter (fun rneg ->
    let recipe=Beverland_psspc.external_t {rneg;rexp=Lit 3;raxis=[factor Z 0]} in
    let costs=Ppmc.fold_counts (Ppmc.counts_with [] recipe) in
    check "external synthesis consumes exactly one T state" (costs.magic_t=Lit 1);
    check "external synthesis executes no data quarter" (Pbc_frame.data_quarters recipe=0);
    let items=Measurement_lowering.flatten_items recipe in
    let take n xs=List.filteri (fun i _ -> i<n) xs in
    let drop n xs=List.filteri (fun i _ -> i>=n) xs in
    let synthesis={qubit=Lit 0;kind=Z;reg=Anc;sel=None} in
    check "Sdag prepares the synthesis plus state"
      (Fused_ccz.quarter_items [synthesis] true (take 6 (drop 1 items)));
    let injected=Fused_ccz.take_injection (seq_all (drop 8 items)) in
    let rest=match injected with
      | Some([f],false,rest) when f=synthesis -> Measurement_lowering.flatten_items rest
      | _ -> failwith "external T capsule is absent or has wrong sign" in
    let correction_when,has_final_pauli=match rest with
      | Cond(site,body)::MeasP([read],dst)::[Cond(site',FrameP [data])]
          when site=Ppmc.m_at (Lit 0) 2 && read.reg=Anc && read.kind=X
           && dst=site' && data=factor Z 0
           && Fused_ccz.quarter_items [synthesis] true (Measurement_lowering.flatten_items body) -> true,true
      | CondNot(site,body)::MeasP([read],dst)::[Cond(site',FrameP [data])]
          when site=Ppmc.m_at (Lit 0) 2 && read.reg=Anc && read.kind=X
           && dst=site' && data=factor Z 0
           && Fused_ccz.quarter_items [synthesis] true (Measurement_lowering.flatten_items body) -> false,true
      | _ -> failwith "external phase-kickback instrument is malformed" in
    let amplitude ~angle_choice ~final_pauli m0 m1 eigen =
      let bit=if eigen=1 then false else true in
      let anc_bit=bit<>m0 in
      let theta=Float.pi/.8. -.
        (if m0=angle_choice then Float.pi/.4. else 0.) in
      let anc_sign=if anc_bit then -1. else 1. in
      let sign=(if m1 && anc_bit then -1. else 1.) *.
        (if final_pauli && m1 && bit then -1. else 1.) in
      Complex.{re=0.5*.sign*.cos(-.theta*.anc_sign);
               im=0.5*.sign*.sin(-.theta*.anc_sign)} in
    let good=ref true and angle_mutant=ref false and pauli_mutant=ref false in
    List.iter (fun m0 -> List.iter (fun m1 -> List.iter (fun eigen ->
      let theta=(if rneg then -1. else 1.)*.Float.pi/.8. in
      let sign=if m0 && m1 then -1. else 1. in
      let expected=Complex.{re=0.5*.sign*.cos(-.theta*.float_of_int eigen);
        im=0.5*.sign*.sin(-.theta*.float_of_int eigen)} in
      let agrees z=Complex.norm(Complex.sub z expected)<1e-12 in
      good:= !good && agrees(amplitude ~angle_choice:correction_when ~final_pauli:has_final_pauli m0 m1 eigen);
      angle_mutant:= !angle_mutant || not(agrees(amplitude ~angle_choice:(not correction_when) ~final_pauli:true m0 m1 eigen));
      pauli_mutant:= !pauli_mutant || not(agrees(amplitude ~angle_choice:correction_when ~final_pauli:false m0 m1 eigen))
    ) [1;-1]) [false;true]) [false;true];
    check "external synthesis branch Kraus operators match rotation on both eigenspaces" !good;
    check "wrong synthesis sign choice is rejected" !angle_mutant;
    check "missing output Pauli correction is rejected" !pauli_mutant
  ) [false;true];
  List.iter(fun negative -> List.iter(fun exponent ->
    let request=PpmRot {pneg=negative;paxis=[factor Z 0];pexp=Lit exponent;
      pmagic=Lit 17;anc_lo=Lit 3;anc_hi=Lit 6;c_lo=Lit 4;c_hi=Lit 9} in
    let recipe=Beverland_psspc.external_synthesis request in
    let items=Measurement_lowering.flatten_items recipe in
    let synth={qubit=Lit 0;kind=Z;reg=Anc;sel=None} in
    let head=List.filteri(fun i _->i<8) items in
    check "symbolic helper prepares plus and measures the data parity"
      (List.hd head=PrepMagic(YPlus,Lit 0) &&
       Fused_ccz.quarter_items [synth] true (List.filteri(fun i _->i>0 && i<7) head) &&
       List.nth head 7=MeasP([factor Z 0;synth],Ppmc.m_at (Lit 0) 2));
    let sign0,sign1=match List.filteri(fun i _->i>=8) items with
      | [CondNot(z,PpmRot a);Cond(o,PpmRot b);MeasP([x],dst);Cond(last,FrameP [data])]
          when z=o && z=Ppmc.m_at (Lit 0) 2 && dst=last && dst=Ppmc.m_at (Lit 0) 3
           && x={synth with kind=X} && data=factor Z 0 ->
          let resources r=match r with PpmRot r ->
            r.pexp,r.pmagic,r.anc_lo,r.anc_hi,r.c_lo,r.c_hi | _->assert false in
          check "both outcome branches retain every declared synthesis resource field"
            (resources(PpmRot a)=resources request && resources(PpmRot b)=resources request
             && a.paxis=[synth] && b.paxis=[synth]);
          a.pneg,b.pneg
      | _ -> failwith "symbolic external synthesis lost its private records or branch correction" in
    check "opposite synthesis signs are tied to the parity outcome"
      (sign0=negative && sign1<>negative);
    let count_costs=Ppmc.fold_counts(Ppmc.counts_with [] recipe) in
    check "the existing counter conservatively adds exclusive service branches"
      (count_costs.magic_t=Lit 34);
    check "symbolic synthesis executes no data Clifford quarter"
      (Pbc_frame.data_quarters recipe=0);
    let theta=Float.pi /. (2. ** float exponent) in
    let amplitude ~flip_sign ~omit_pauli m0 m1 eig =
      let bit=eig= -1 in
      let anc_bit=bit<>m0 in
      let sign=if (if m0 then sign1 else sign0)<>flip_sign then -1. else 1. in
      let theta=theta*.sign in
      let z=if anc_bit then -1. else 1. in
      let read=if m1 && anc_bit then -1. else 1. in
      let correction=if m1 && bit && not omit_pauli then -1. else 1. in
      Complex.{re=0.5*.read*.correction*.cos(-.theta*.z);
               im=0.5*.read*.correction*.sin(-.theta*.z)} in
    let wrong_sign=ref false and missing_pauli=ref false in
    List.iter(fun m0->List.iter(fun m1->
      (* One data eigenspace bit and two coherent spectator bits; preserving
         the complex columns also preserves arbitrary entangled inputs. *)
      let incoming=Array.init 8(fun i->{Complex.re=float(i+1)/.20.;im=float(7-i)/.30.}) in
      Array.iteri(fun i input ->
        let eig=if i land 1=0 then 1 else -1 in
        let phi=theta*.(if negative then -1. else 1.)*.float eig in
        let branch_sign=if m0 && m1 then -1. else 1. in
        let expected=Complex.mul input
          Complex.{re=0.5*.branch_sign*.cos(-.phi);im=0.5*.branch_sign*.sin(-.phi)} in
        let agrees z=Complex.norm(Complex.sub (Complex.mul input z) expected)<1e-12 in
        check "symbolic phase kickback preserves coherent data/spectator amplitudes on every branch"
          (agrees(amplitude ~flip_sign:false ~omit_pauli:false m0 m1 eig));
        if not(agrees(amplitude ~flip_sign:true ~omit_pauli:false m0 m1 eig)) then wrong_sign:=true;
        if not(agrees(amplitude ~flip_sign:false ~omit_pauli:true m0 m1 eig)) then missing_pauli:=true
      ) incoming
    ) [false;true]) [false;true];
    check "symbolic helper rejects the reversed angle mutation" !wrong_sign;
    check "symbolic helper rejects the omitted data correction mutation" !missing_pauli;
    let source={empty_file with prog_qubits=Some(Lit 1);prog_bits=Some(Lit 0);
      prog_body=Some(seq_all[request;request])} in
    let transformed,n=Beverland_psspc.delegate_synthesis source in
    check "two symbolic sites share one scoped helper declaration" (n=2 && List.length transformed.gadgets=1);
    let r1=Rules1.compile (Code.of_name "surface" 3) transformed in
    let chain=Lower_passes.compile (Code.of_name "surface" 3) transformed in
    check "existing call allocator accepts repeated symbolic helpers" (r1.refusals=[] && chain.refusals=[]);
    check "helper lowering agrees between existing allocators"
      (Qec_print.render r1.file=Qec_print.render chain.file);
    let control={creg=C;cidx=Lit 0} in
    let source={source with prog_bits=Some(Lit 1);prog_body=Some(seq_all[
      MeasP([factor Z 0],control);Cond(control,request);CondNot(control,request)])} in
    let translated,_=Beverland_psspc.delegate_synthesis source in
    check "external source measurement guard retains its C record around private helpers"
      (match Option.map Measurement_lowering.flatten_items translated.prog_body with
       | Some [MeasP(_,dst);Cond(a,Call _);CondNot(b,Call _)] -> dst=control && a=control && b=control
       | _ -> false);
    let lowered=Qec_lowering.compile (Code.of_name "surface" 3) translated in
    check "guarded repeated helpers lower with private scratch records" (lowered.refusals=[])
  ) [2;3;4;9]) [false;true];
  (* `--data-axis-synthesis`: the request stays on its source data axis for the compiler's own
     word walk (`prepare_qec --opt synth-rotations`), with no private kickback helper *)
  let data_request=PpmRot {pneg=false;paxis=[factor Z 0];pexp=Lit 4;
    pmagic=Lit 17;anc_lo=Lit 0;anc_hi=Lit 2;c_lo=Lit 0;c_hi=Lit 4} in
  let data_source={empty_file with prog_qubits=Some(Lit 1);prog_bits=Some(Lit 0);
    prog_body=Some data_request} in
  let rec data_rot = function
    | PpmRot r -> r.paxis<>[] && List.for_all (fun f -> f.reg=Q) r.paxis
    | App(a,b) -> data_rot a || data_rot b
    | _ -> false in
  let kept=Beverland_psspc.transform ~data_axis_synthesis:true data_source in
  check "data-axis synthesis keeps the request on its data axis"
    (kept.Beverland_psspc.synthesis_sites=0 && kept.transformed.gadgets=[]
     && Option.fold ~none:false ~some:data_rot kept.transformed.prog_body);
  let delegated=Beverland_psspc.transform data_source in
  check "default synthesis still delegates the request to a kickback helper"
    (delegated.Beverland_psspc.synthesis_sites=1
     && not (Option.fold ~none:false ~some:data_rot delegated.transformed.prog_body));
  (* Actual P6 requests use zero-based service bands. These are service-local
     physical/record demands, not addresses in the helper's Anc/M namespace.
     Inspect emitted intervals, including the live parity record. *)
  let zero_request=PpmRot {pneg=false;paxis=[factor Z 0];pexp=Lit 4;
    pmagic=Lit 17;anc_lo=Lit 0;anc_hi=Lit 2;c_lo=Lit 0;c_hi=Lit 4} in
  let source={empty_file with prog_qubits=Some(Lit 1);prog_bits=Some(Lit 0);
    prog_body=Some(Beverland_psspc.external_synthesis zero_request)} in
  List.iter(fun compile ->
    let result=compile (Code.of_name "surface" 3) source in
    check "zero-based external synthesis lowers" (result.Rules1.refusals=[]);
    let physical=ref [] and records=ref [] and guards=ref [] and services=ref [] in
    let rec selectors = function
      | Qec_ast.SelBits(Qec_ast.CRec,b,_) -> guards:=b::!guards
      | Qec_ast.SelNot s -> selectors s | _ -> () in
    let rec inspect = function
      | Qec_ast.Seq(a,b) -> inspect a;inspect b
      | Qec_ast.Guard(ss,b) -> List.iter selectors ss;inspect b
      | Qec_ast.Stmt(Qec_ast.Alloc(Qec_ast.APhys,b)) -> physical:=b::!physical
      | Qec_ast.Stmt(Qec_ast.Extract(_,Some e)) -> Option.iter(fun b->physical:=b::!physical) e.eanc
      | Qec_ast.Stmt(Qec_ast.MergeOp(_,Some m)) -> records:=m.mout::!records
      | Qec_ast.Stmt(Qec_ast.CondFrame(ss,_)) -> List.iter selectors ss
      | Qec_ast.Stmt(Qec_ast.PpmRot r) ->
          check "rotation targets the prepared logical synthesis block"
            (List.for_all(fun f->f.Qec_ast.lfam="LogicalAncilla" && fold f.patch=Lit 0) r.raxis);
          services:=(r.ranc,r.rbits)::!services
      | _ -> () in
    inspect result.file.body;
    let value e=match fold e with Lit n->n | _->failwith "closed synthesis interval remained symbolic" in
    let disjoint (a:Qec_ast.band) (b:Qec_ast.band) =
      value a.hi<=value b.lo || value b.hi<=value a.lo in
    let safe (a,b)=List.for_all(disjoint a) !physical &&
      List.for_all(disjoint b) (!records @ !guards) in
    check "both zero-based requests receive actual private service intervals"
      (List.length !services=2 && List.for_all safe !services);
    List.iter(fun ((a:Qec_ast.band),(b:Qec_ast.band))->
      check "service rebasing preserves demanded widths"
        (value a.hi-value a.lo=2 && value b.hi-value b.lo=4 && value a.lo>0 && value b.lo>0)
    ) !services;
    (match !services with [a,b;c,d] ->
      check "exclusive branches still reserve separate synthesis scratch"
        (disjoint a c && disjoint b d);
      check "unrebased physical scratch is rejected by the interval control"
        (not(safe ({Qec_ast.lo=Lit 0;hi=Lit 2},b)));
      let first=min (value b.lo) (value d.lo) in
      let parity=List.find(fun (b:Qec_ast.band)->value b.hi=first) !guards in
      check "live parity-record overlap is rejected by the interval control"
        (not(safe (a,parity)))
     | _ -> failwith "symbolic helper lost a service branch")
  ) [(fun code source->Rules1.compile code source);
     (fun code source->Lower_passes.compile code source)];
  List.iter(fun negative ->
    let word=Beverland_psspc.scoped_word ~negative (Var "depth") in
    let binder,upper,arms=match word with
      | ForRange(v,Lit 0,upper,body)->v,upper,Measurement_lowering.flatten_items body
      | _ -> failwith "scoped synthesis must retain one ordered position loop" in
    let synth={qubit=Lit 0;kind=Z;reg=Anc;sel=None} in
    for depth=0 to Rotation_synthesis.max_depth+8 do
      let expected=Rotation_synthesis.word depth negative in
      check "scoped word length equals the existing certified/truncated policy"
        (Prog.eval_e ["depth",depth] upper=Array.length expected);
      Array.iteri(fun position code ->
        let env=["depth",depth;binder,position] in
        let selected=List.filter_map(function
          | Ite(PIsZero expression,body,Nop) ->
              if Prog.eval_e env expression=0 then Some body else None
          | _ -> failwith "scoped word contains a non-item dispatch") arms in
        let primitive,_,_=Ppmc.rots_to_ppm_from (Lit 2) (Lit 4)
          [Rotation_synthesis.item_rot synth [] code] in
        check "every selected item matches the certified word in exact order"
          (selected=[primitive]);
        if position+1<Array.length expected && expected.(position+1)<>code then
          let wrong,_,_=Ppmc.rots_to_ppm_from (Lit 2) (Lit 4)
            [Rotation_synthesis.item_rot synth [] expected.(position+1)] in
          check "reordered unequal word items fail exact primitive comparison"
            (selected<>[wrong])
      ) expected
    done;
    let request=PpmRot {pneg=negative;paxis=[factor Z 0];pexp=Var "depth";
      pmagic=Lit 17;anc_lo=Lit 0;anc_hi=Lit 2;c_lo=Lit 0;c_hi=Lit 4} in
    let recipe=Beverland_psspc.external_synthesis ~scoped_synthesis:true request in
    let text="params depth\nprogram[q: 1, c: 0]:\n"^
      String.concat "\n" (Ppmc.render_body 2 recipe)^"\n" in
    let parsed=Qppm_parse.parse_file text in
    check "scoped synthesis round-trips using only existing artifact syntax"
      (Option.map Passes.flat parsed.prog_body=Some(Passes.flat recipe));
    let _,report=Rotation_synthesis.apply parsed in
    check "scoped word leaves no opaque request for the data-only synthesis pass"
      (report.requests=0);
    check "scoped primitives introduce no data Clifford quarter"
      (Pbc_frame.data_quarters recipe=0);
    let chain=Lower_passes.compile (Code.of_name "surface" 3) parsed in
    let r1=Rules1.compile (Code.of_name "surface" 3) parsed in
    check "symbolic private word loop lowers without an unresolved port"
      (chain.refusals=[] && r1.refusals=[]);
    check "scoped word allocation matches between the existing lowering paths"
      (Qec_print.render chain.file=Qec_print.render r1.file)
  ) [false;true];
  (* Exact coherent columns use the existing shared source instrument engine
     and the actual Jones body, not another state-vector evaluator. The source
     parity probe spells out nondestructive ZZ; the emitted helper below is
     independently checked for its matching three parity/correction slots. *)
  let ccz_source ?(negative=0) ~copy_correction ~data_correction ~jones_correction () =
    let open Prog in
    let seq=Jones_toffoli.seq and q i=Lit i in
    let coupling i=seq[CCXg(q i,q 7);CCXg(q(3+i),q 7);
      CMeasure(q 7,q i);CCif(q i,CX_(q 7));
      (if copy_correction then CCif(q i,CX_(q(3+i))) else CSkip);
      (if negative land (1 lsl i)<>0 then CX_(q(3+i)) else CSkip)] in
    let jones=Jones_toffoli.body ~a:(q 3) ~b:(q 4) ~target:(q 5)
      ~scratch:(q 6) ~record:(q 3) in
    let rec mutate = function
      | CCif(_,CCtrl _) when not jones_correction -> CSkip
      | CSeq(a,b) -> CSeq(mutate a,mutate b)
      | c -> c in
    let release i=seq[CH(q(3+i));CMeasure(q(3+i),q(4+i));
      (if data_correction then CCif(q(4+i),CRz(q i,q 0)) else CSkip);
      CCif(q(4+i),CX_(q(3+i)))] in
    seq(List.init 3(fun i->CH(q(3+i))) @ List.init 3 coupling @
      [CH(q 5);mutate jones;CH(q 5)] @ List.init 3 release) in
  let exact=ccz_source ~copy_correction:true ~data_correction:true ~jones_correction:true () in
  let mutants=[ccz_source ~copy_correction:false ~data_correction:true ~jones_correction:true ();
    ccz_source ~copy_correction:true ~data_correction:false ~jones_correction:true ();
    ccz_source ~copy_correction:true ~data_correction:true ~jones_correction:false ()] in
  let detected=Array.make 3 false in
  for outcome=0 to 127 do for input=0 to 7 do
    let scale=Complex.{re=(if input=7 then -1. else 1.)/.Float.sqrt 128.;im=0.} in
    check "four-T external CCZ preserves every coherent column and resets all work rails"
      (Source_branch.agrees (Source_branch.branch ~qubits:8 ~input ~outcome exact) input scale);
    List.iteri(fun i mutant -> if not detected.(i) then
      detected.(i)<-not(Source_branch.agrees
        (Source_branch.branch ~qubits:8 ~input ~outcome mutant) input scale)) mutants
  done done;
  Array.iter(check "omitted copy, output or Jones correction changes a coherent branch") detected;
  (* Two negative eigenvalue bits, with H on one data wire, exercise a
     non-diagonal coherent channel using the same source/Jones instrument. *)
  let signed=Jones_toffoli.seq [Prog.CH(Lit 0);
    ccz_source ~negative:5 ~copy_correction:true ~data_correction:true ~jones_correction:true ();
    Prog.CH(Lit 0)] in
  List.iter(fun outcome -> for input=0 to 7 do
    let control=input land 2<>0 && input land 4=0 in
    let output=if control then input lxor 1 else input in
    let branch_negative=((outcome lsr 4) lxor (outcome lsr 6)) land 1<>0 in
    let scale=Complex.{re=(if control<>branch_negative then -1. else 1.)/.Float.sqrt 128.;im=0.} in
    check "signed CCZ copy bits preserve coherent H-basis branches"
      (Source_branch.agrees(Source_branch.branch ~qubits:8 ~input ~outcome signed)output scale)
  done) [0;1;18;127];
  let zaxes=List.init 3(fun i->[factor Z i]) in
  let recipe=Beverland_psspc.external_ccz zaxes in
  let counts=Ppmc.fold_counts(Ppmc.counts_with [] recipe) in
  check "external CCZ consumes exactly four T states" (counts.magic_t=Lit 4);
  check "external CCZ performs all non-Pauli synthesis off the data"
    (Pbc_frame.data_quarters recipe=0);
  let writes=Hashtbl.create 128 and prepared=Hashtbl.create 64 and couplings=ref [] in
  let address e=if not(Prog.closed_e e) then failwith "open external CCZ private address"
    else Prog.eval0 e in
  let record s=check "CCZ outcomes stay private M records" (s.creg=M);address s.cidx in
  let factors fs=List.iter(fun f->match f.reg with
    | Q -> check "CCZ data uses only the original three Z operands"
        (List.mem f (List.concat zaxes))
    | Anc -> check "CCZ synthesis rail was prepared before every use"
        (Hashtbl.mem prepared (address f.qubit))) fs in
  let rec inspect = function
    | App(a,b) -> inspect a;inspect b
    | Cond(s,b) -> check "CCZ guards use preceding private outcomes"
        (Hashtbl.mem writes (record s));inspect b
    | PrepMagic(_,a) -> let a=address a in
        check "CCZ and Jones private preparation slots never collide" (not(Hashtbl.mem prepared a));
        Hashtbl.add prepared a ()
    | MeasP(fs,s) -> factors fs;let r=record s in
        check "CCZ private records are each written once" (not(Hashtbl.mem writes r));
        Hashtbl.add writes r ();
        if List.exists(fun f->f.reg=Q)fs then couplings:=(fs,r)::!couplings
    | FrameP fs -> factors fs
    | Nop -> ()
    | _ -> failwith "unexpected external CCZ helper constructor" in
  inspect recipe;
  check "external CCZ uses exactly the three corrected data/synthesis couplings"
    (List.rev !couplings=List.init 3(fun i->
      [factor Z i;{qubit=Lit i;reg=Anc;kind=Z;sel=None}],6+i));
  let items=Measurement_lowering.flatten_items recipe in
  let take n xs=List.filteri(fun i _->i<n)xs and drop n xs=List.filteri(fun i _->i>=n)xs in
  List.iteri(fun i axis ->
    let synth={qubit=Lit i;reg=Anc;kind=Z;sel=None} in
    check "actual CCZ helper prepares each synthesis rail in plus"
      (List.nth items (7*i)=PrepMagic(YPlus,Lit i) &&
       Fused_ccz.quarter_items [synth] true (take 6(drop(7*i+1)items)));
    check "actual CCZ parity outcome corrects its own copied synthesis bit"
      (take 2(drop(21+2*i)items)=
       [MeasP(axis@[synth],Ppmc.m_at(Lit 0)(6+i));
        Cond(Ppmc.m_at(Lit 0)(6+i),FrameP[{synth with kind=X}])]);
    check "actual CCZ synthesis readout corrects the corresponding data bit"
      (take 2(drop(List.length items-6+2*i)items)=
       [MeasP([{synth with kind=X}],Ppmc.m_at(Lit 0)(9+i));
        Cond(Ppmc.m_at(Lit 0)(9+i),FrameP axis)])
  ) zaxes;
  let text="program[q: 3, c: 0]:\n"^String.concat "\n" (Ppmc.render_body 2 recipe)^"\n" in
  check "external CCZ uses existing syntax without losing its private scopes"
    (Option.map Passes.flat (Qppm_parse.parse_file text).prog_body=Some(Passes.flat recipe));
  List.iter(fun axes -> check "external CCZ rejects unsupported or aliased axes"
    (match Beverland_psspc.external_ccz axes with
     | exception Invalid_argument _ -> true | _ -> false))
    [[[];[factor Z 1];[factor Z 2]];[[factor X 0];[factor Z 1];[factor Z 2]];
     [[factor Z 0];[factor Z 0];[factor Z 2]]];
  let rotations=Ppmc.ccz_rots_sym (Lit 0) (Lit 1) (Lit 2) in
  let core rotations=let p,_,_=Ppmc.rots_to_ppm_from(Lit 0)(Lit 0)rotations in p in
  let source p={empty_file with prog_qubits=Some(Lit 3);prog_bits=Some(Lit 1);prog_body=Some p} in
  let translated,sites=Beverland_psspc.delegate_ccz (source(seq_all[core(rotations@rotations);
    MeasP([factor Z 0],{creg=C;cidx=Lit 0})])) in
  check "repeated seven-T cores share one external four-T helper" (sites=2 && List.length translated.gadgets=1);
  let helper=List.hd translated.gadgets in
  check "CCZ delegation preserves the original data record and repeated helper calls"
    (match Option.map Measurement_lowering.flatten_items translated.prog_body with
     | Some[Call(a,args,MapId);Call(b,args',MapId);MeasP(_,s)] ->
         a=helper.gname && b=a && args=[Lit 0;Lit 1;Lit 2] && args=args' && s.creg=C && s.cidx=Lit 0
     | _ -> false);
  let memo=Progc.build_memo(List.map(fun g->Progc.{qname=g.gname;qparams=g.gparams;qbody=g.gbody})translated.gadgets) in
  let costs=Ppmc.fold_counts(Ppmc.counts_with memo (Option.get translated.prog_body)) in
  check "two delegated CCZ calls charge eight T states" (costs.magic_t=Lit 8);
  List.iter(fun change ->
    let mutant=List.mapi(fun i r->if i=3 then {r with raxis=List.mapi(fun j f->if j=0 then change f else f)r.raxis} else r) rotations in
    let result,n=Beverland_psspc.delegate_ccz(source(core mutant)) in
    check "CCZ recognition refuses changed pair Pauli, register or selector"
      (n=0 && result.gadgets=[]))
    [(fun f->{f with kind=X});(fun f->{f with kind=Y});(fun f->{f with reg=Anc});
     (fun f->{f with sel=Some {creg=C;cidx=Lit 0}})];
  let rec selected_correction = function
    | App(a,b) -> App(selected_correction a,selected_correction b)
    | Cond(s,b) -> Cond(s,selected_correction b)
    | FrameP fs -> FrameP(List.map(fun f->{f with sel=Some {creg=C;cidx=Lit 0}})fs)
    | p -> p in
  let rec public_records = function
    | App(a,b) -> App(public_records a,public_records b)
    | Cond(s,b) -> Cond({s with creg=C},public_records b)
    | MeasP(fs,s) -> MeasP(fs,{s with creg=C})
    | p -> p in
  List.iter(fun mutant -> let _,n=Beverland_psspc.delegate_ccz(source mutant) in
    check "CCZ delegation refuses correction-only selectors and public outcome records" (n=0))
    [selected_correction(core rotations);public_records(core rotations)];
  let _,n=Beverland_psspc.delegate_ccz(source(core(Ppmc.ccz_rots_sym(Lit 0)(Lit 1)(Lit 1)))) in
  check "CCZ recognizer refuses aliased source operands" (n=0);
  check "external CCZ helper name collision is refused without replacing user code"
    (match Beverland_psspc.delegate_ccz translated with
     | exception Invalid_argument _ -> true | _ -> false);
  List.iter(fun source -> check "external CCZ cannot capture an unresolved source call"
    (match Beverland_psspc.delegate_ccz source with
     | exception Invalid_argument _ -> true | _ -> false))
    [source(seq_all[core rotations;Call("psspcExternalCCZ",[Lit 0;Lit 1;Lit 2],MapId)]);
     {(source(core rotations)) with gadgets=[{gname="unrelated";gparams=[];
       gbody=Call("psspcExternalCCZ",[Lit 0;Lit 1;Lit 2],MapId)}]}];
  let signed_axes=[true,[factor X 0];false,[factor Z 1];true,[factor Z 2]] in
  let signed_recipe=Beverland_psspc.external_ccz_axes ~distinct:[] ~bounds:[] signed_axes in
  let signed_items=Measurement_lowering.flatten_items signed_recipe in
  check "negative CCZ axes invert only their corresponding synthesis-copy conditions"
    (List.for_all(fun i->match List.nth signed_items(22+2*i)with
      | CondNot(s,FrameP[f]) -> i<>1 && s=Ppmc.m_at(Lit 0)(6+i) && f.reg=Anc && f.qubit=Lit i && f.kind=X
      | Cond(s,FrameP[f]) -> i=1 && s=Ppmc.m_at(Lit 0)(6+i) && f.reg=Anc && f.qubit=Lit i && f.kind=X
      | _ -> false)[0;1;2]);
  List.iter(fun axes -> check "CCZ transport refuses noncommutation, selectors and unresolved aliases"
    (match Beverland_psspc.external_ccz_axes ~distinct:[] ~bounds:[] axes with
     | exception Frame_quarters.Refused _ -> true | _ -> false))
    [[false,[factor X 0];false,[factor Z 0];false,[factor Z 2]];
     [false,[{(factor Z 0)with sel=Some{creg=C;cidx=Lit 0}}];false,[factor Z 1];false,[factor Z 2]];
     [false,[{(factor X 0)with qubit=Var "a"}];false,[{(factor Z 1)with qubit=Var "b"}];false,[factor Z 2]]];
  let framed_cases=[
    Ppmc.h_rots_sym(Lit 0),[false,[factor X 0];false,[factor Z 1];false,[factor Z 2]];
    (List.map(fun q->q.Frame_quarters.rotation)[quarter [factor X 0];quarter [factor X 0]]),
      [true,[factor Z 0];false,[factor Z 1];false,[factor Z 2]];
    Ppmc.cx_rots_sym(Lit 0)(Lit 1),
      [false,[factor Z 0];false,[factor Z 0;factor Z 1];false,[factor Z 2]]] in
  List.iteri(fun index (frame,axes)->
    let result=Beverland_psspc.transform ~ccz_synthesis:true
      (source(core(frame @ rotations @ frame))) in
    check (Printf.sprintf "known CCZ frame case %d: cores=%d quarters=%d boundaries=%s"
      index result.ccz_sites (Beverland_psspc.remaining_quarters result)
      (String.concat "," (List.map(fun (why,n)->why^":"^string_of_int n)result.frame_report.boundaries)))
      (result.ccz_sites=1 && Beverland_psspc.remaining_quarters result=0 &&
       not(List.mem_assoc "call boundary" result.frame_report.boundaries));
    let call=match Measurement_lowering.flatten_items(Option.get result.transformed.prog_body)with
      | [Call(name,args,MapId)] -> name,args
      | _ -> failwith "transported CCZ did not leave exactly one helper call" in
    let emitted=List.find(fun g->g.gname=fst call)result.transformed.gadgets in
    let actual=Qppm_ast.map_exprs (Prog.subst_e(List.combine emitted.gparams(snd call))) emitted.gbody in
    check "transported CCZ helper preserves each conjugated axis and private Jones body"
      (actual=Beverland_psspc.external_ccz_axes ~distinct:[] ~bounds:[] axes);
    let costs=Ppmc.fold_counts(Ppmc.counts_with [] actual) in
    check "transported CCZ retains four T states without data quarters"
      (costs.magic_t=Lit 4 && Pbc_frame.data_quarters actual=0);
    let r1=Rules1.compile(Code.of_name "surface" 3) result.transformed
    and chain=Lower_passes.compile(Code.of_name "surface" 3) result.transformed in
    check "conjugated CCZ axes lower identically through both scoped allocators"
      (r1.refusals=[] && chain.refusals=[] && Qec_print.render r1.file=Qec_print.render chain.file)
  )framed_cases;
  let with_collision=source(seq_all[core(Ppmc.h_rots_sym(Lit 0) @ rotations @ Ppmc.h_rots_sym(Lit 0));
    Call("psspcExternalCCZFrame0",[],MapId)]) in
  let collision=Beverland_psspc.transform ~ccz_synthesis:true with_collision in
  check "CCZ frame variants cannot capture a previously unresolved call"
    (List.exists(fun g->g.gname="psspcExternalCCZFrame1")collision.transformed.gadgets &&
     not(List.exists(fun g->g.gname="psspcExternalCCZFrame0")collision.transformed.gadgets));
  let malformed={translated with gadgets=List.map(fun g->{g with gbody=Nop})translated.gadgets} in
  let transport,_,_=Beverland_psspc.transport_ccz malformed in
  check "CCZ transport requires the exact generated helper body"
    (transport ~distinct:[] ~bounds:[] ~conjugate:(fun axis->false,axis)
      (Call("psspcExternalCCZ",[Lit 0;Lit 1;Lit 2],MapId))=None);
  let jones,_=Jones_toffoli.helper () in
  let anc={qubit=Lit 0;reg=Anc;kind=Z;sel=None} in
  let mixed=(quarter [factor X 0;anc]).original
  and private_only=(quarter [anc]).original in
  check "mixed-quarter inventory counts data-touching capsules without enabling transport"
    (Pbc_frame.data_quarters mixed=0 &&
     Pbc_frame.data_quarters ~include_mixed:true mixed=1 &&
     Frame_quarters.take_quarter mixed=None &&
     Pbc_frame.data_quarters ~include_mixed:true private_only=0 &&
     Pbc_frame.data_quarters ~include_mixed:true (quarter [factor Z 0]).original=1);
  let jcall args mapping=Call(jones.gname,args,mapping) in
  let jsource body={(source body) with gadgets=[jones]} in
  let js=[Lit 0;Lit 1;Lit 2] in
  let jt=Beverland_psspc.transform ~jones_synthesis:true (jsource(jcall js MapId)) in
  let name,args=match Option.map Measurement_lowering.flatten_items jt.transformed.prog_body with
    | Some[Call(name,args,MapId)] -> name,args
    | _ -> failwith(Printf.sprintf "identity Jones call did not externalize (%d sites)" jt.jones_sites) in
  let emitted=List.find(fun g->g.gname=name)jt.transformed.gadgets in
  let actual=Qppm_ast.map_exprs(Prog.subst_e(List.combine emitted.gparams args))emitted.gbody in
  let jaxes=[false,[factor Z 0];false,[factor Z 1];false,[factor X 2]] in
  check "exact Jones identity call externalizes as Z-control/Z-control/X-target"
    (jt.jones_sites=1 && name<>jones.gname &&
     actual=Beverland_psspc.external_ccz_axes ~distinct:[] ~bounds:[] jaxes &&
     (Ppmc.fold_counts(Ppmc.counts_with [] actual)).magic_t=Lit 4);
  check "Jones externalization is opt-in"
    (Option.map Passes.flat (Beverland_psspc.transform(jsource(jcall js MapId))).transformed.prog_body=
      Some(jcall js MapId));
  let jframed=Beverland_psspc.transform ~jones_synthesis:true
    (jsource(seq_all[core(Ppmc.h_rots_sym(Lit 0));jcall js MapId;core(Ppmc.h_rots_sym(Lit 0))])) in
  check "externalized Jones calls retain the existing signed frame transport"
    (jframed.jones_sites=1 && not(List.mem_assoc "call boundary" jframed.frame_report.boundaries));
  List.iter(fun input->
    let result=Beverland_psspc.transform ~jones_synthesis:true input in
    check "Jones normalization refuses changed helpers, aliases, unresolved wires and placement"
      (result.jones_sites=0 && Option.map Passes.flat result.transformed.prog_body=input.prog_body))
    [{(jsource(jcall js MapId)) with gadgets=[{jones with gbody=App(jones.gbody,FrameP[factor X 0])}]};
     {(jsource(jcall js MapId)) with gadgets=[jones;jones]};
     jsource(jcall[Lit 0;Lit 0;Lit 2]MapId);
     jsource(jcall[Lit 0;Lit 1;Lit 1]MapId);
     jsource(jcall[Var "a";Var "b";Var "t"]MapId);
     jsource(jcall[Lit 0;Lit 1]MapId);
     jsource(jcall js (MapShift(Lit 1)))];
  let _,_,normalize=Beverland_psspc.transport_ccz ~jones_synthesis:true (jsource Nop) in
  let shadow=ForRange("a",Lit 0,Lit 2,jcall[Var "a";Var "b";Lit 3]MapId) in
  let shadow',n=normalize ~distinct:[Var "a",Var "b";Var "a",Lit 3;Var "b",Lit 3]
    ~bounds:[] shadow in
  check "Jones normalization does not inherit separation for a shadowed loop binder"
    (n=0 && shadow'=shadow);
  let jexternal=Jones_toffoli.seq[Prog.CH(Lit 2);exact;Prog.CH(Lit 2)] in
  let joriginal=Jones_toffoli.body ~a:(Lit 0) ~b:(Lit 1) ~target:(Lit 2)
    ~scratch:(Lit 3) ~record:(Lit 0) in
  for input=0 to 7 do
    let output=if input land 3=3 then input lxor 4 else input in
    List.iter(fun outcome->check "actual Jones source has the external Z/Z/X coherent action"
      (Source_branch.agrees(Source_branch.branch ~qubits:4 ~input ~outcome joriginal)
        output Complex.{re=1./.Float.sqrt 2.;im=0.}))[0;1];
    List.iter(fun outcome->check "external Z/Z/X preserves each tested retained branch and clean work rails"
      (Source_branch.agrees(Source_branch.branch ~qubits:8 ~input ~outcome jexternal)
        output Complex.{re=1./.Float.sqrt 128.;im=0.}))[0;1;18;127]
  done;
  let r1=Rules1.compile(Code.of_name "surface" 3)translated
  and chain=Lower_passes.compile(Code.of_name "surface" 3)translated in
  check "repeated external CCZ helpers lower through both existing scoped allocators"
    (r1.refusals=[] && chain.refusals=[]);
  check "external CCZ private placements agree between both allocators"
    (Qec_print.render r1.file=Qec_print.render chain.file);
  (* the generic lowering of the authored source, the transform's input; the installed stage is
     the transform's output *)
  let rec authored_source directory =
    let path=Filename.concat directory "FormalRV/Audit/Beverland2022/Beverland2022.prog" in
    if Sys.file_exists path then path else
    let parent=Filename.dirname directory in
    if parent=directory then failwith "cannot locate the authored Beverland source"
    else authored_source parent in
  let authored=if Array.length Sys.argv=2 then Sys.argv.(1)
    else authored_source(Sys.getcwd()) in
  let actual_text=Progc.compile_unit authored in
  let actual=Beverland_psspc.transform ~preconditions:(Requires.of_qppm_text actual_text)
    (Qppm_parse.parse_file actual_text) in
  check "actual source contains the symbolic feedback rotation under test"
    (actual.synthesis_sites=1);
  check "actual source retains a strict frontier no larger than the prior 84-quarter result"
    (Beverland_psspc.remaining_quarters actual<=84 &&
     match Beverland_psspc.require_eliminated actual with Error _ -> true | Ok () -> false);
  check "actual-source private rotation retains the explicit synthesis refusal"
    (match Rotation_synthesis.apply actual.transformed with
     | exception Rotation_synthesis.Unsupported message ->
         message="a synthesized rotation about an ancilla factor has no private block"
     | _ -> false);
  let scoped=Beverland_psspc.transform ~preconditions:(Requires.of_qppm_text actual_text)
    ~scoped_synthesis:true (Qppm_parse.parse_file actual_text) in
  let _,report=Rotation_synthesis.apply scoped.transformed in
  check "actual-source scoped synthesis has no remaining opaque rotation"
    (scoped.synthesis_sites=1 && report.requests=0);
  check "scoped synthesis retains the actual data-quarter incompleteness"
    (Beverland_psspc.remaining_quarters scoped=Beverland_psspc.remaining_quarters actual
     && Beverland_psspc.remaining_quarters scoped>0);
  check "expanded primitives do not erase the original source error obligation"
    (match Beverland_psspc.report_json scoped with
     | `Assoc fields -> (match List.assoc "source_synthesis_error_expression" fields with
         | `String expression -> expression<>"0" | _ -> false)
     | _ -> false);
  let ccz=Beverland_psspc.transform ~preconditions:(Requires.of_qppm_text actual_text)
    ~scoped_synthesis:true ~ccz_synthesis:true (Qppm_parse.parse_file actual_text) in
  check "actual source contains recognized external CCZ cores"
    (ccz.ccz_sites>0 && ccz.ccz_synthesis && ccz.delegated_sites=actual.delegated_sites-7*ccz.ccz_sites);
  check "actual four-T CCZ route retains an explicit strict PSSPC boundary"
    (Beverland_psspc.remaining_quarters ccz>0 && Beverland_psspc.remaining_quarters ccz<84 &&
     match Beverland_psspc.require_eliminated ccz with Error _->true | Ok ()->false);
  check "actual QROM corrected-X reset removes its redundant CX"
    (List.assoc "unaryQROMSegCoh" ccz.remaining<=18 &&
     Beverland_psspc.remaining_quarters ccz<76);
  let _,report=Rotation_synthesis.apply ccz.transformed in
  check "actual CCZ and scoped synthesis leave no opaque rotation requests" (report.requests=0);
  Printf.printf "Actual external CCZ: %d cores, %d remaining T sites, %d data quarters.\n"
    ccz.ccz_sites ccz.delegated_sites (Beverland_psspc.remaining_quarters ccz);
  (* frame-unroll (C-frame): a loop of literal bounds whose body holds quarters is written out, so the
     frame crosses its trips. *)
  let hq q=let p,_,_=Ppmc.rots_to_ppm_from (Lit 0) (Lit 0) (Ppmc.h_rots_sym q) in p in
  let sq ?(negative=false) q=let p,_,_=Ppmc.rots_to_ppm_from (Lit 0) (Lit 0)
      [{rneg=negative;rexp=Lit 2;raxis=[{kind=Z;qubit=q;reg=Q;sel=None}]}] in p in
  let reads=seq_all (List.init 3 (fun k -> Meas(Lit k,Lit k))) in
  let loop=seq_all [ForRange("frameI",Lit 0,Lit 3,hq (Var "frameI"));reads] in
  let kept,report=Pbc_frame.apply_generated ~discard_final_quantum:true loop in
  check "without frame-unroll a loop's quarters stay inside it"
    (report.materialized=3 && List.assoc_opt "loop written out" report.boundaries=None
     && Passes.flat kept<>Passes.flat (seq_all (List.init 3 (fun k -> MeasP([factor X k],{creg=C;cidx=Lit k})))));
  let out,report=Pbc_frame.apply_generated ~discard_final_quantum:true ~unroll:3 loop in
  check "frame-unroll: three trips of H, then Z reads, are three X reads"
    (Passes.flat out=Passes.flat (seq_all (List.init 3 (fun k -> MeasP([factor X k],{creg=C;cidx=Lit k}))))
     && report.absorbed=9 && report.materialized=0 && List.assoc_opt "loop written out" report.boundaries=Some 1);
  let out,_=Pbc_frame.apply_generated ~discard_final_quantum:true ~unroll:2 loop in
  check "frame-unroll keeps a loop of more trips than its limit" (Passes.flat out=Passes.flat kept);
  let symbolic=seq_all [ForRange("frameI",Lit 0,Var "frameN",hq (Var "frameI"));reads] in
  let out,report=Pbc_frame.apply_generated ~discard_final_quantum:true ~unroll:8 symbolic in
  check "frame-unroll keeps a loop of symbolic bounds"
    (List.assoc_opt "loop written out" report.boundaries=None
     && Passes.flat out=Passes.flat (fst (Pbc_frame.apply_generated ~discard_final_quantum:true symbolic)));
  (* a Clifford of finite order on one qubit: two trips of S are Z, four are the identity *)
  let two,report=Pbc_frame.apply_generated ~unroll:4 (ForRange("frameI",Lit 0,Lit 2,sq (Lit 0))) in
  check "frame-unroll: S over two trips is the Pauli frame Z" (Passes.flat two=FrameP [factor Z 0] && report.cancelled=2);
  let four,report=Pbc_frame.apply_generated ~unroll:4 (ForRange("frameI",Lit 0,Lit 4,sq (Lit 0))) in
  check "frame-unroll: S over four trips is the identity" (Passes.flat four=Nop && report.cancelled=4);
  (* each trip's read goes through the quarters of the trips before it: S then an X read is a Y read *)
  let reads_through=ForRange("frameI",Lit 0,Lit 2,seq_all [sq (Lit 0);MeasP([factor X 0],{creg=C;cidx=Var "frameI"})]) in
  let out,_=Pbc_frame.apply_generated ~discard_final_quantum:true ~unroll:2 reads_through in
  let expected,_=Pbc_frame.apply_generated ~discard_final_quantum:true
      (seq_all [sq (Lit 0);MeasP([factor X 0],{creg=C;cidx=Lit 0});sq (Lit 0);MeasP([factor X 0],{creg=C;cidx=Lit 1})]) in
  check "frame-unroll reads each trip through the earlier trips' quarters, as the written-out program"
    (Passes.flat out=Passes.flat expected
     && (match Passes.flat out with App(MeasP([{kind=Y;_}],_),_) | App(App(_,MeasP([{kind=Y;_}],_)),_) -> true | p -> Measurement_lowering.flatten_items p |> List.exists (function MeasP([{kind=Y;_}],_) -> true | _ -> false)));
  (* frame-contracts (C-frame): a callee exports the frame it leaves; a caller that absorbs it reads as the
     program with the callee written out *)
  let exported=ref [] in
  let callee,_=Pbc_frame.apply_generated ~export:exported (hq (Lit 0)) in
  check "frame-contracts: a callee's trailing H quarters are exported, not materialized"
    (Passes.flat callee=Nop && List.length !exported=3);
  let marked=List.map (fun (q : Frame_quarters.quarter) -> Frame_quarters.{q with original=import_marker "hCell"}) !exported in
  let import=function Call ("hCell",[],MapId) -> Some marked | _ -> None in
  let caller=seq_all [Call ("hCell",[],MapId);Meas (Lit 0,Lit 0)] in
  let out,_=Pbc_frame.apply_generated ~discard_final_quantum:true ~import caller in
  let inlined,_=Pbc_frame.apply_generated ~discard_final_quantum:true (seq_all [hq (Lit 0);Meas (Lit 0,Lit 0)]) in
  check "frame-contracts: the caller reads X through the imported frame, as with the callee written out"
    (Passes.flat out=Passes.flat (seq_all [Call ("hCell",[],MapId);MeasP([factor X 0],{creg=C;cidx=Lit 0})])
     && Passes.flat inlined=MeasP([factor X 0],{creg=C;cidx=Lit 0}));
  check "frame-contracts: a caller that would materialize an imported quarter refuses with the callee"
    (match Pbc_frame.apply_generated ~import (Call ("hCell",[],MapId)) with
     | exception Frame_quarters.Import_failed "hCell" -> true | _ -> false);
  (* a recursion that leaves its quarters after its own call widens its exported frame on every pass: no
     fixed point, which the generator caps *)
  let rec_body=seq_all [Call ("recCell",[],MapId);sq (Lit 0)] in
  let widths=ref [] and frame=ref [] in
  for _=1 to 3 do
    let import=function Call ("recCell",[],MapId) ->
        Some (List.map (fun (q : Frame_quarters.quarter) -> Frame_quarters.{q with original=import_marker "recCell"}) !frame) | _ -> None in
    let next=ref [] in
    ignore (Pbc_frame.apply_generated ~import ~export:next rec_body);
    frame:= !next; widths:=List.length !next :: !widths
  done;
  check "frame-contracts: a self-call followed by an S has no fixed point" (List.rev !widths=[1;2;3]);
  (* frame-entries: two cells.  cellA(x) leaves H on q[x]; cellB(y) reads X on q[y].  The caller's frame after cellA
     enters cellB through a copy conjugated by it, and the caller reads its own Z read through the copy's exit frame *)
  let cellB y=MeasP([{kind=X;qubit=y;reg=Q;sel=None}],{creg=C;cidx=Lit 1}) in
  let exportA=ref [] in
  ignore (Pbc_frame.apply_generated ~export:exportA (hq (Var "x")));
  let at v a e=Grid_layers.subst v a e in
  let mark name (qs : Frame_quarters.quarter list) subst=List.map (fun (q : Frame_quarters.quarter) -> Frame_quarters.{
      rotation={q.rotation with raxis=List.map (fun (f : pfactor) -> {f with qubit=subst f.qubit}) q.rotation.raxis};
      original=import_marker name;ctx=q.ctx}) qs in
  let import=function Call ("cellA",[a],MapId) -> Some (mark "cellA" !exportA (at "x" a)) | _ -> None in
  let copy=ref None in
  let entry a (frame : Frame_quarters.quarter list)=match a with
    | Call ("cellB",[arg],MapId) ->
        let pulled=mark "entry:cellB" frame (fun e -> if fold (Sub (e,arg))=Lit 0 then Var "y" else e) in
        let exit=ref [] in
        let body,_=Pbc_frame.apply_generated ~initial:pulled ~export:exit (cellB (Var "y")) in
        copy:=Some body;
        Some (Call ("cellB__frame1",[arg],MapId),mark "cellB__frame1" !exit (at "y" arg))
    | _ -> None in
  let two=seq_all [Call ("cellA",[Lit 0],MapId);Call ("cellB",[Lit 0],MapId);Meas (Lit 0,Lit 0)] in
  let out,_=Pbc_frame.apply_generated ~discard_final_quantum:true ~import ~entry two in
  let written,_=Pbc_frame.apply_generated ~discard_final_quantum:true (seq_all [hq (Lit 0);cellB (Lit 0);Meas (Lit 0,Lit 0)]) in
  check "frame-entries: the second cell is the copy, and the caller reads X"
    (Passes.flat out=Passes.flat (seq_all [Call ("cellA",[Lit 0],MapId);Call ("cellB__frame1",[Lit 0],MapId);
                                            MeasP([factor X 0],{creg=C;cidx=Lit 0})]));
  check "frame-entries: the copy reads Z through the entry frame"
    (match !copy with Some b -> Passes.flat b=MeasP([{kind=Z;qubit=Var "y";reg=Q;sel=None}],{creg=C;cidx=Lit 1}) | None -> false);
  check "frame-entries: with the copy's body written in, the program is the written-out one"
    (Passes.flat written=Passes.flat (seq_all [MeasP([factor Z 0],{creg=C;cidx=Lit 1});MeasP([factor X 0],{creg=C;cidx=Lit 0})]));
  check "frame-entries off: the imported frame would be materialized before the second cell, and refuses"
    (match Pbc_frame.apply_generated ~discard_final_quantum:true ~import two with
     | exception Frame_quarters.Import_failed "cellA" -> true | _ -> false);
  (* frame-loops: a loop whose body leaves a Clifford C of order m carries C^k into trip k, as a choice on k mod m;
     each trip's read is the read of the written-out loop (frame-unroll, the exact reference) *)
  let reads p=List.filter_map (function MeasP(fs,c) -> Some (List.map (fun (f : pfactor) -> f.kind) fs,c) | _ -> None)
      (Measurement_lowering.flatten_items p) in
  let rec arms = function Ite (_,a,b) -> a :: arms b | a -> [a] in
  let loop_body extra=seq_all ([MeasP([factor X 0],{creg=C;cidx=Var "fi"})]@extra) in
  let check_loop name extra m=
    let body=loop_body extra in
    let concrete=seq_all [ForRange("fi",Lit 0,Lit 5,body);Meas (Lit 0,Lit 9)] in
    let out,report=Pbc_frame.apply_generated ~discard_final_quantum:true ~frame_loops:true concrete in
    let reference,_=Pbc_frame.apply_generated ~discard_final_quantum:true ~unroll:8 concrete in
    let expected=reads reference in
    (match Passes.flat out with
     | App (ForRange ("fi",_,_,choice),after) | App (App (ForRange ("fi",_,_,choice),after),Nop) ->
         let a=arms choice in
         check (name^": one arm per residue") (List.length a=m);
         let trips=List.init 5 (fun k -> Grid_layers.subst_ast "fi" (Lit k) (List.nth a (k mod m))) in
         check (name^": every trip reads what the written-out loop reads, kinds and records")
           (List.concat_map reads trips @ reads after=expected);
         check (name^": every trip is the written-out loop's trip, signs included")
           (Measurement_lowering.flatten_items (Passes.flat (seq_all (trips@[after])))=Measurement_lowering.flatten_items (Passes.flat reference));
         check (name^": the arms execute no quarter") (List.for_all (fun x -> Pbc_frame.data_quarters x=0) a);
         check (name^": reported") (List.assoc_opt "loop frame carried" report.boundaries=Some 1)
     | _ -> check (name^": the loop is a choice on its index") false);
    (* symbolic count: the exit frame is materialized by a choice on n mod m *)
    let symbolic=ForRange("fi",Lit 0,Var "fn",body) in
    let out,_=Pbc_frame.apply_generated ~frame_loops:true symbolic in
    (match Passes.flat out with
     | App (ForRange ("fi",_,_,choice),exits) ->
         check (name^", symbolic n: one arm per residue, and one exit per residue")
           (List.length (arms choice)=m && List.length (arms exits)=m
            && Pbc_frame.data_quarters (List.hd (arms exits))=0)
     | _ -> check (name^", symbolic n: a loop and its exit choice") false) in
  check_loop "frame-loops, H each trip (m = 2)" [hq (Lit 0)] 2;
  check_loop "frame-loops, H then S each trip (m = 3)" [hq (Lit 0);sq (Lit 0)] 3;
  let off,_=Pbc_frame.apply_generated ~discard_final_quantum:true (seq_all [ForRange("fi",Lit 0,Lit 5,loop_body [hq (Lit 0)]);Meas (Lit 0,Lit 9)]) in
  check "frame-loops off: the loop materializes its quarters every trip" (Pbc_frame.data_quarters off>0);
  (* branch joins *)
  let join=seq_all [Ite (PNonzero (Var "fg"),hq (Lit 0),seq_all [hq (Lit 0)]);Meas (Lit 0,Lit 0)] in
  let out,_=Pbc_frame.apply_generated ~discard_final_quantum:true ~frame_loops:true join in
  check "frame-loops: two arms that leave H carry it past the join, and the read is X"
    (Passes.flat out=Passes.flat (seq_all [Ite (PNonzero (Var "fg"),Nop,Nop);MeasP([factor X 0],{creg=C;cidx=Lit 0})]));
  let differ=seq_all [Ite (PNonzero (Var "fg"),hq (Lit 0),sq (Lit 0));Meas (Lit 0,Lit 0)] in
  let out,_=Pbc_frame.apply_generated ~discard_final_quantum:true ~frame_loops:true differ in
  let plain,_=Pbc_frame.apply_generated ~discard_final_quantum:true differ in
  check "frame-loops: arms that leave different frames each materialize their own"
    (Passes.flat out=Passes.flat plain);
  Printf.printf "PSSPC frame tests: %d checks passed (signed Paulis, coherent external synthesis, exact ordered words, scoped-loop admission, private allocation, actual-source opaque-request refusal, retained error obligations and negative controls).\n" !count
