open Formalrv_compile
open Gexpr
open Qppm_ast

let count=ref 0
let check label condition = incr count;if not condition then failwith label
let factor kind q={kind;qubit=Lit q;reg=Q;sel=None}
let quarter ?(negative=false) axis =
  let rotation={rneg=negative;rexp=Lit 2;raxis=axis} in
  Pbc_frame.{rotation;original=Ppmc.quarter_rot (Lit 0) (Lit 0) rotation}
let axis n word = List.filter_map (fun q -> match (word lsr (2*q)) land 3 with
  | 0 -> None | 1 -> Some (factor X q) | 2 -> Some (factor Y q) | _ -> Some (factor Z q))
  (List.init n Fun.id)

(* Independent Clifford conjugation through the existing stabilizer simulator:
   map the generator to Z with H/S and CNOT, apply S or Sdag, then undo the map.
   This uses tableau gate rules rather than Surgery_algebra's Pauli product. *)
let reference n (q : Pbc_frame.quarter) fs =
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
          (Pbc_frame.conjugate [q] fs=reference n q fs)) [false;true]
    done done
  done;
  let h=Ppmc.rots_to_ppm_from (Lit 0) (Lit 0) (Ppmc.h_rots_sym (Lit 0)) |> fun (p,_,_) -> p in
  let program=seq_all [h;Meas(Lit 0,Lit 0)] in
  let transformed,r=Pbc_frame.apply_generated ~discard_final_quantum:true program in
  check "classical-output H measurement becomes X" (Passes.flat transformed=MeasP([factor X 0],{creg=C;cidx=Lit 0}));
  check "three Hadamard quarters absorbed" (r.absorbed=3 && r.materialized=0);
  let retained,r=Pbc_frame.apply_generated program in
  check "quantum output defaults to retaining its frame" (r.materialized=3 && Pbc_frame.data_quarters retained=3);
  let opposite=quarter [factor Z 0] in
  let signed,_=Pbc_frame.apply_generated ~discard_final_quantum:true
    (seq_all [opposite.original;MeasP([factor X 0],{creg=C;cidx=Lit 4})]) in
  check "negative measured axis preserves the output record" (Passes.flat signed=
    seq_all [FrameP [factor X 0];MeasP([factor Y 0],{creg=C;cidx=Lit 4});FrameP [factor X 0]]);
  let twice,r=Pbc_frame.apply_generated (seq_all [h;h]) in
  check "Clifford identity is cancelled without discarding quantum state"
    (Passes.flat twice=Nop && r.cancelled=6 && r.materialized=0);
  let f={(factor X 0) with qubit=Var "a"} and g={(factor Z 0) with qubit=Var "b"} in
  let q=quarter [f] in
  let untouched,r=Pbc_frame.apply_generated (seq_all [q.original;FrameP [g]]) in
  check "unknown symbolic alias materializes" (r.materialized=1 && Pbc_frame.data_quarters untouched=1);
  let _,r=Pbc_frame.apply_generated ~distinct:[Var "a",Var "b"]
    ~discard_final_quantum:true (seq_all [q.original;FrameP [g]]) in
  check "explicit distinctness permits conjugation" (r.materialized=0);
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
    (Pbc_frame.distinct_from_requires (Requires.parse "a != b")=[Var "a",Var "b"]);
  check "a disjunct does not become an unconditional separation"
    (Pbc_frame.distinct_from_requires
      (Requires.parse ("a != b "^Requires.disj_s^" c != d"))=[]);
  let guard=Cond({creg=C;cidx=Lit 0},opposite.original) in
  let transformed,_=Pbc_frame.apply_generated guard in
  check "adaptive Clifford is not silently eliminated" (Pbc_frame.data_quarters transformed=1);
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
  List.iter (fun rneg ->
    let recipe=Beverland_psspc.external_t {rneg;rexp=Lit 3;raxis=[factor Z 0]} in
    let costs=Ppmc.fold_counts (Ppmc.counts_with [] recipe) in
    check "external synthesis consumes exactly one T state" (costs.magic_t=Lit 1);
    check "external synthesis executes no data quarter" (Pbc_frame.data_quarters recipe=0);
    let items=Rules1.flatten_items recipe in
    let take n xs=List.filteri (fun i _ -> i<n) xs in
    let drop n xs=List.filteri (fun i _ -> i>=n) xs in
    let synthesis={qubit=Lit 0;kind=Z;reg=Anc;sel=None} in
    check "Sdag prepares the synthesis plus state"
      (Rules1.quarter_items [synthesis] true (take 6 (drop 1 items)));
    let injected=Rules1.take_injection (seq_all (drop 8 items)) in
    let rest=match injected with
      | Some([f],false,rest) when f=synthesis -> Rules1.flatten_items rest
      | _ -> failwith "external T capsule is absent or has wrong sign" in
    let correction_when,has_final_pauli=match rest with
      | Cond(site,body)::MeasP([read],dst)::[Cond(site',FrameP [data])]
          when site=Ppmc.m_at (Lit 0) 2 && read.reg=Anc && read.kind=X
           && dst=site' && data=factor Z 0
           && Rules1.quarter_items [synthesis] true (Rules1.flatten_items body) -> true,true
      | CondNot(site,body)::MeasP([read],dst)::[Cond(site',FrameP [data])]
          when site=Ppmc.m_at (Lit 0) 2 && read.reg=Anc && read.kind=X
           && dst=site' && data=factor Z 0
           && Rules1.quarter_items [synthesis] true (Rules1.flatten_items body) -> false,true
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
  Printf.printf "PSSPC frame tests: %d checks passed (exhaustive signed Paulis through 3 qubits, external-T phase-kickback branches, and refusal/mutation tests).\n" !count
