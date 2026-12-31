(* The fused gates and the carried chains, executed.  A gate pattern of a `.qppm` body is lowered with a fusion rule
   on, compiled to its `.sysprog` listing and run from random product states: every run must end in the gate applied
   to its input, whatever its outcomes were. *)
open Formalrv_compile
open Gexpr
open Sys_statevector

let random = Random.State.make [| 2026 |]
let wire i = Printf.sprintf "data:%d" i

let with_rules rules f =
  List.iter (fun r -> r := true) rules;
  Fun.protect f ~finally:(fun () -> List.iter (fun r -> r := false) rules)

let count name expected actual =
  if expected <> actual then fail "%s: expected %d, found %d" name expected actual

let rec statements = function
  | Qec_ast.Skip | Qec_ast.Call _ -> []
  | Qec_ast.Stmt s -> [ s ]
  | Qec_ast.Seq (a, b) -> statements a @ statements b
  | Qec_ast.ForRange (_, _, _, p) | Qec_ast.Guard (_, p) -> statements p

let number f (qec : Qec_ast.qec_file) = List.length (List.filter f (statements qec.body))
let is_magic state = function Qec_ast.Magic (s, _, _) -> s = state | _ -> false

let trivial : Code.block =
  {
    name = "Trivial";
    n = 1;
    k = 1;
    d = 1;
    stabs = [];
    log_x = [ Code.oper_of_word "X" ];
    log_z = [ Code.oper_of_word "Z" ];
    phases = [];
    tgates = [];
  }

let repetition : Code.block =
  {
    trivial with
    name = "Repetition2";
    n = 2;
    stabs = [ Code.oper_of_word "ZZ" ];
    log_x = [ Code.oper_of_word "XX" ];
    log_z = [ Code.oper_of_word "ZI" ];
  }

let lower ?(code = trivial) ?(params = []) wires body : Qec_ast.qec_file =
  (Rules1.compile code
     {
       Qppm_ast.empty_file with
       params;
       prog_qubits = Some (Lit wires);
       prog_bits = Some (Lit 64);
       prog_body = Some body;
     })
    .file

(* --- running a program --- *)

let product wires =
  let one i =
    let theta = Random.State.float random Float.pi and phase = Random.State.float random (2. *. Float.pi) in
    let zero = re (cos (theta /. 2.)) and one = C.polar (sin (theta /. 2.)) phase in
    { qs = [ wire i ]; psi = V.init 2 (fun j -> if j = 0 then zero else one) }
  in
  { parts = List.init wires one; known = []; bits = [] }

(* Every run on [wires] wires, and [spare] more that start in |+>, must end in one of the states [ideals] make of the
   input, on the wires [outputs], the others traced out; every one of [ideals] must occur. *)
let check_runs ?(runs = 12) ?opts ?point ?(code = trivial) ?(spare = 0) ?outputs name qec wires ideals =
  let file = compile ?opts ?point qec in
  let encoded b = encode (List.init wires (fun _ -> code)) ~refs:0 (ordered (List.init wires wire) b) in
  let data k = List.init (k * code.Code.n) wire in
  let outputs = Option.value ~default:(data wires) outputs in
  let seen = Array.make (List.length ideals) false in
  for _ = 1 to runs do
    let logical = product wires in
    let input =
      {
        (if code.n = 1 then logical else single (data wires) (encoded logical)) with
        known = List.init spare (fun i -> (wire (wires + i), (Sys_ast.BX, false)));
      }
    in
    match run ~random ?env:point file input with
    | [ b ] ->
        let others = List.filter (fun q -> not (List.mem q outputs)) (data (wires + spare)) in
        List.iter
          (fun b ->
            let final = ordered outputs b in
            match List.find_index (fun ideal -> same final (encoded (ideal logical))) ideals with
            | Some i -> seen.(i) <- true
            | None -> fail "%s: a run does not end in the state its meaning gives" name)
          (List.fold_left (fun bs q -> List.concat_map (trace q) bs) [ b ] others)
    | _ -> fail "%s: a run has several histories" name
  done;
  if Array.exists not seen then fail "%s: an outcome never occurred" name;
  Printf.printf "%s: %d runs\n%!" name runs

(* A circuit of the source language, as a map on states. *)
let rec meaning (circuit : Prog.circ) b =
  match circuit with
  | CSkip -> b
  | CSeq (p, q) -> meaning q (meaning p b)
  | CH (Lit q) -> gate "H" (wire q) b
  | CX_ (Lit q) -> gate "X" (wire q) b
  | CCXg (Lit c, Lit t) -> controlled "CNOT" (wire c) (wire t) b
  | CCCX (Lit c, Lit d, Lit t) ->
      gate "H" (wire t) (phase_all [ wire c; wire d; wire t ] (gate "H" (wire t) b))
  | _ -> fail "a gate without a meaning here"

let cx c t = Prog.CCXg (Lit c, Lit t)
and ccx c d t = Prog.CCCX (Lit c, Lit d, Lit t)

let h q = Prog.CH (Lit q)
let circuit = function [] -> Prog.CSkip | g :: gates -> List.fold_left (fun p g -> Prog.CSeq (p, g)) g gates

(* --- one fused gate --- *)

let check_two_qubit_gates () =
  let check name rule counter rotations ideal =
    List.iter
      (fun (fused, code, label) ->
        counter := 0;
        let body, _, _ = Ppmc.rots_to_ppm_from (Lit 0) (Lit 0) rotations in
        let qec = with_rules (if fused then [ rule ] else []) (fun () -> lower ~code 2 body) in
        count (name ^ ": fused patterns") (Bool.to_int fused) !counter;
        check_runs ~code (Printf.sprintf "%s %s" label name) qec 2 [ ideal ])
      [ (false, trivial, "unfused"); (true, trivial, "fused"); (true, repetition, "fused, encoded") ]
  in
  check "CNOT" Fused_two_qubit.fuse_cx_enabled Fused_two_qubit.fused_cx_count
    (Ppmc.cx_rots_sym (Lit 0) (Lit 1))
    (controlled "CNOT" (wire 0) (wire 1));
  check "CZ" Fused_two_qubit.fuse_cz_enabled Fused_two_qubit.fused_cz_count
    (Ppmc.cp_rung_sym (Lit 0) (Lit 0) (Lit 1))
    (controlled "CZ" (wire 0) (wire 1))

(* a T injection whose port is read destructively *)
let check_t () =
  List.iter
    (fun negative ->
      let rotation : Qppm_ast.rot_sym =
        { rneg = negative; rexp = Lit 3; raxis = [ { qubit = Lit 0; kind = Z; reg = Q; sel = None } ] }
      in
      let qec =
        with_rules [ Measurement_lowering.dead_port_read ] (fun () ->
            lower 1 (Ppmc.inject_t_rot (Lit 0) (Lit 1) (Lit 2) (Lit 0) rotation))
      in
      if number (function Qec_ast.MeasLogical _ -> true | _ -> false) qec = 0 then fail "no port is read out";
      let name = if negative then "Tdg" else "T" in
      check_runs ~runs:40 (name ^ " with its port read out") qec 1 [ gate name (wire 0) ])
    [ false; true ]

let check_ccz () =
  List.iter
    (fun auto ->
      Fused_ccz.fused_ccz_count := 0;
      let body, _, _ = Ppmc.rots_to_ppm_from (Lit 0) (Lit 0) (Ppmc.ccz_rots_sym (Lit 0) (Lit 1) (Lit 2)) in
      let qec =
        with_rules
          (Fused_ccz.fuse_ccz_enabled :: (if auto then [ Ccz_lowering.autoccz_enabled ] else []))
          (fun () -> lower 3 body)
      in
      count "fused CCZ cores" 1 !Fused_ccz.fused_ccz_count;
      count "requested states" 1 (number (is_magic (if auto then MAutoCczState else MCczState)) qec);
      check_runs (if auto then "CCZ from |AutoCCZ>" else "CCZ") qec 3 [ phase_all [ wire 0; wire 1; wire 2 ] ];
      match check_runs "a CCZ taken for the identity" qec 3 [ Fun.id ] with
      | () -> fail "a wrong gate was accepted"
      | exception Failure _ -> ())
    [ false; true ]

(* A Toffoli among CNOTs that absorb its outer quarter turns: one CCZ state and no T state. *)
let check_toffoli () =
  let check ?(auto = false) ?(pairs = 0) ?(cxs = 0) ?opts name gates =
    Fused_toffoli.fused_toffoli_count := 0;
    Fused_two_qubit.fused_cx_pair_count := 0;
    Fused_two_qubit.fused_cx_count := 0;
    let rules =
      [ Fused_toffoli.fuse_toffoli_enabled; Measurement_lowering.dead_port_read ]
      @ (if auto then [ Ccz_lowering.autoccz_enabled ] else [])
      @ (if pairs + cxs > 0 then [ Fused_two_qubit.fuse_cx_pair_enabled ] else [])
      @ if cxs > 0 then [ Fused_two_qubit.fuse_cx_enabled ] else []
    in
    let qec = with_rules rules (fun () -> lower 3 (Passes.to_ppm (circuit gates))) in
    count (name ^ ": fused Toffolis") 1 !Fused_toffoli.fused_toffoli_count;
    count (name ^ ": fused CNOT pairs") pairs !Fused_two_qubit.fused_cx_pair_count;
    count (name ^ ": fused CNOTs") cxs !Fused_two_qubit.fused_cx_count;
    count (name ^ ": CCZ states") 1 (number (is_magic (if auto then MAutoCczState else MCczState)) qec);
    count (name ^ ": T states") 0 (number (is_magic MTState) qec);
    check_runs ?opts name qec 3 [ meaning (circuit gates) ]
  in
  let maj = [ cx 2 1; cx 2 0; ccx 0 1 2 ] and uma = [ ccx 0 1 2; cx 2 0; cx 0 1 ] in
  List.iter
    (fun auto ->
      let name s = if auto then s ^ " from |AutoCCZ>" else s in
      check ~auto (name "Toffoli") [ ccx 0 1 2 ];
      check ~auto (name "MAJ") maj;
      check ~auto (name "UMA") uma;
      check ~auto ~pairs:1 (name "MAJ with a CNOT pair") maj;
      check ~auto ~cxs:2 (name "UMA with fused CNOTs") uma)
    [ false; true ];
  check "CNOT, Toffoli" [ cx 2 0; ccx 0 1 2 ];
  check "CNOT, Toffoli, CNOT" [ cx 2 0; ccx 0 1 2; cx 2 0 ];
  List.iter
    (fun opts -> check ~auto:true ~pairs:1 ~opts ("MAJ under " ^ String.concat ", " opts) maj)
    [
      [ "merge-prep"; "cat-checks"; "seam-layer" ];
      [ "early-readouts" ];
      [ "frame-layers"; "software-frames" ];
    ]

(* H, a measurement and a flip back to |0> become an X read-out and a reset; the guarded body acts on outcome 1. *)
let check_reset_read () =
  let check ?(hcxh = false) name wires body =
    Measurement_lowering.reset_read_count := 0;
    Fused_two_qubit.fused_hcxh_count := 0;
    let source =
      circuit [ h 0; Prog.CMeasure (Lit 0, Lit 0); Prog.CCif (Lit 0, circuit [ body; Prog.CX_ (Lit 0) ]) ]
    in
    let qec =
      with_rules
        ([
           Measurement_lowering.reset_read_enabled;
           Fused_two_qubit.fuse_cx_enabled;
           Measurement_lowering.dead_port_read;
         ]
        @ if hcxh then [ Fused_two_qubit.fuse_hcxh_enabled ] else [])
        (fun () -> lower wires (Passes.to_ppm source))
    in
    count (name ^ ": reset reads") 1 !Measurement_lowering.reset_read_count;
    count (name ^ ": fused H CNOT H") (Bool.to_int hcxh) !Fused_two_qubit.fused_hcxh_count;
    count (name ^ ": resets") 1
      (number (function Qec_ast.PrepState (_, PLogical _) -> true | _ -> false) qec);
    let project one =
      on
        [ wire 0 ]
        (fun s ->
          let q = position (wire 0) s.qs in
          V.mapi (fun j a -> if (j lsr q) land 1 = 1 = one then a else C.zero) s.psi)
    in
    let zero b = project false (gate "H" (wire 0) b)
    and one b = meaning (circuit [ body; Prog.CX_ (Lit 0) ]) (project true (gate "H" (wire 0) b)) in
    (* without a body both outcomes leave the same state *)
    check_runs ~runs:40 name qec wires (if body = Prog.CSkip then [ zero ] else [ zero; one ])
  in
  let cz = circuit [ h 2; cx 1 2; h 2 ] in
  check "a measured qubit reset" 1 Prog.CSkip;
  check "a measured qubit reset, with a CZ" 3 cz;
  check ~hcxh:true "a measured qubit reset, with a fused CZ" 3 cz

(* CNOTs from one control to the targets a table selects, as one joint measurement *)
let check_fanout () =
  let rotations = Ppmc.cx_rots_sym (Lit 0) (Add (Lit 1, Var "j")) in
  let gate, _, _ = Ppmc.rots_to_ppm_from (Mul (Var "j", Lit 3)) (Mul (Var "j", Lit 6)) rotations in
  let body = Qppm_ast.ForRange ("j", Lit 0, Lit 3, Ite (PTestBit (Arr ("T", Var "j"), Lit 0), gate, Nop)) in
  Fused_fanout.fused_fanout_count := 0;
  let qec = with_rules [ Fused_fanout.fuse_fanout_enabled ] (fun () -> lower ~params:[ "T" ] 4 body) in
  count "fused fan-outs" 1 !Fused_fanout.fused_fanout_count;
  count "fan-out measurements" 1
    (number (function Qec_ast.MergeOp (_, Some { mfan = Some _; _ }) -> true | _ -> false) qec);
  for table = 0 to 7 do
    let selected = List.filter (fun j -> (table lsr j) land 1 = 1) [ 0; 1; 2 ] in
    let point = List.init 3 (fun j -> (Printf.sprintf "T[%d]" j, (table lsr j) land 1)) in
    check_runs ~point
      (Printf.sprintf "fan-out of table %d" table)
      qec 4
      [ meaning (circuit (List.map (fun j -> cx 0 (j + 1)) selected)) ]
  done

(* --- a carry handed on by teleportation (Spacelike, Spacelike_chain) --- *)

let maj c b a = [ cx a b; cx a c; ccx c b a ]

let box_rules =
  [
    Fused_toffoli.fuse_toffoli_enabled;
    Measurement_lowering.dead_port_read;
    Ccz_lowering.autoccz_enabled;
    Fused_two_qubit.fuse_cx_pair_enabled;
  ]

(* Source bodies lowered one after another in one context, and a program on [wires] wires with a given body. *)
let segments bodies =
  Fused_toffoli.fused_toffoli_count := 0;
  let context = Lowering_context.ctx_of_code trivial in
  with_rules box_rules (fun () ->
      List.map
        (fun body ->
          let qec, _, _ = Statement_lowering.lower_in context [] [] 0 body in
          Qec_totals.expand_negated_frames qec)
        bodies)

let program wires body = { (lower wires Qppm_ast.Nop) with body }
let factor kind i : Qppm_ast.pfactor = { qubit = Lit i; kind; reg = Q; sel = None }
let record i : Qppm_ast.csite = { cidx = Lit i; creg = C }
let measure factors i = Qppm_ast.MeasP (List.map (fun (k, q) -> factor k q) factors, record i)
let correct i kind q = Qppm_ast.Cond (record i, FrameP [ factor kind q ])

(* the state of [from] moved to [last] through the Bell pair of [middle] and [last]; records from [r] *)
let teleport ~from ~middle ~last r =
  Qppm_ast.seq_all
    [
      measure [ (Z, middle); (Z, last) ] r;
      correct r X last;
      measure [ (X, from); (X, middle) ] (r + 1);
      measure [ (Z, from) ] (r + 2);
      measure [ (Z, middle) ] (r + 3);
      correct (r + 2) X last;
      correct (r + 3) X last;
      correct (r + 1) Z last;
    ]

let fresh_record body =
  1
  + List.fold_left
      (fun last s ->
        let hi (b : Qec_ast.band) = match Gexpr.fold b.hi with Lit n -> n | _ -> 0 in
        match s with
        | Qec_ast.MergeOp (_, Some m) -> max last (hi m.mout)
        | Qec_ast.MeasLogical (_, b) | Qec_ast.ParityRec (_, _, _, _, b) -> max last (hi b)
        | _ -> last)
      0 (statements body)

(* One box after a teleport of its carry: MAJ of (0, 1, 2) with wire 0 moved to wire 4 first. *)
let check_box_ahead () =
  match
    segments [ teleport ~from:0 ~middle:3 ~last:4 100; Passes.to_ppm (circuit [ cx 2 1; cx 2 4; ccx 4 1 2 ]) ]
  with
  | [ carry; box ] ->
      count "fused Toffolis" 1 !Fused_toffoli.fused_toffoli_count;
      let whole = Qec_ast.Seq (carry, box) in
      let own = Spacelike.flatten box in
      let ahead =
        Spacelike.rewrite ~hoisted:(fun p -> List.memq p own) ~fresh_bits:(fresh_record whole) whole
      in
      let first name target =
        match
          List.find_index
            (function Qec_ast.MergeOp (t, _) -> List.exists target t | _ -> false)
            (statements ahead)
        with
        | Some i -> i
        | None -> fail "the rewritten trip has no %s" name
      in
      let on block (f : Qec_ast.lfactor) = f.lfam = "LogicData" && Gexpr.fold f.patch = Lit block in
      if first "Toffoli" (fun f -> on 2 f && f.lkind = X) > first "Bell measurement" (on 0) then
        fail "the box still follows the Bell measurement";
      let check name body =
        check_runs ~spare:2
          ~outputs:(List.map wire [ 4; 1; 2 ])
          name (program 5 body) 3
          [ meaning (circuit (maj 0 1 2)) ]
      in
      check "a teleported carry, then its box" whole;
      check "a box ahead of its carry" ahead
  | _ -> assert false

(* Two boxes, the carry teleported out to wire 6 and back to wire 2; the second box moved ahead of the Bell
   measurement, and then every frame moved behind the measurements. *)
let check_two_boxes () =
  let back =
    Qppm_ast.seq_all [ measure [ (X, 2) ] 104; correct 104 Z 2; teleport ~from:6 ~middle:7 ~last:2 105 ]
  in
  let box c b a = Passes.to_ppm (circuit (maj c b a)) in
  match segments [ box 0 1 2; teleport ~from:2 ~middle:5 ~last:6 100; box 6 3 4; back ] with
  | [ _; out; second; _ ] as parts ->
      count "fused Toffolis" 2 !Fused_toffoli.fused_toffoli_count;
      let whole = Spacelike.seq_of parts in
      let own = Spacelike.flatten second and bell = List.hd (Spacelike.flatten out) in
      let ahead defer_frames =
        Spacelike.rewrite
          ~hoisted:(fun p -> List.memq p own)
          ~barrier:(fun p -> p == bell)
          ~defer_frames ~fresh_bits:(fresh_record whole) whole
      in
      let deferred = ahead true in
      if
        not
          (List.exists
             (function Qec_ast.ParityRec (_, _, _, _ :: _ :: _, _) -> true | _ -> false)
             (statements deferred))
      then fail "the deferred frames use no product of records";
      let check name body =
        check_runs ~runs:3 ~spare:3 name (program 8 body) 5 [ meaning (circuit (maj 0 1 2 @ maj 2 3 4)) ]
      in
      check "two boxes in program order" whole;
      check "the second box ahead of its carry" (ahead false);
      check "the second box ahead, frames deferred" deferred
  | _ -> assert false

(* Three generated trips of a chain of boxes (Spacelike_chain.trip), laid out as in a loop: the first trip at its own
   records, each later one at the previous trip's, its own a [stride] further; the frames the last one exports close
   the chain. *)
let check_trips () =
  let map_factors f p =
    let rec go p =
      match p with
      | Qec_ast.Skip | Call _ -> p
      | Seq (a, b) -> Seq (go a, go b)
      | ForRange (v, lo, hi, p) -> ForRange (v, lo, hi, go p)
      | Guard (s, p) -> Guard (s, go p)
      | Stmt s ->
          let all = List.map f in
          Stmt
            (match s with
            | MergeOp (t, m) -> MergeOp (all t, m)
            | Extract (r, Some e) -> Extract (r, Some { e with eparents = Option.map all e.eparents })
            | Split (Some split) -> Split (Some { split with yields = all split.yields })
            | Frame t -> Frame (all t)
            | CondFrame (sels, t) -> CondFrame (sels, all t)
            | MeasLogical (x, b) -> MeasLogical (f x, b)
            | PrepState (state, PLogical x) -> PrepState (state, PLogical (f x))
            | s -> s)
    in
    go p
  in
  (* a box on formals 0, 1, 2 (c, b, a) takes the carry on one of 0, 2 and leaves it on the other *)
  let check ?(own_rules = []) name box ~upwards ~stride =
    let carry_in, carry_out = if upwards then (Lit 0, Lit 2) else (Lit 2, Lit 0) in
    let body =
      with_rules own_rules (fun () ->
          match segments [ Passes.to_ppm (circuit box) ] with [ body ] -> body | _ -> assert false)
    in
    let trip ?own_at ?import_at ?export_at imports =
      Spacelike_chain.trip ~box:body ~data_fam:"LogicData" ~a:carry_in ~cin:carry_out ~imports ?own_at
        ?import_at ?export_at ()
    in
    let first = trip [] in
    let exports_at = max first.width (trip ~own_at:stride first.exports).width in
    let first = trip ~export_at:exports_at [] in
    let later = trip ~own_at:stride ~import_at:exports_at ~export_at:(stride + exports_at) first.exports in
    if List.map fst later.exports <> List.map fst first.exports then
      fail "%s: the trips export differently" name;
    let wires =
      if upwards then [ (0, 1, 2); (2, 3, 4); (4, 5, 6) ] else [ (4, 5, 6); (2, 3, 4); (0, 1, 2) ]
    in
    let used = ref { Spacelike_chain.bits = 0; la = 0; anc = 0; syn = 0 } in
    let trips =
      List.mapi
        (fun k (c, b, a) ->
          let body = (if k = 0 then first else later).body in
          let place (f : Qec_ast.lfactor) =
            if f.lfam <> "LogicData" then f
            else { f with patch = Lit (List.nth [ c; b; a ] (idx_eval (fun _ -> 0) f.patch)) }
          in
          let extent = Spacelike_chain.extents body and at = !used in
          used := { at with la = at.la + extent.la; anc = at.anc + extent.anc; syn = at.syn + extent.syn };
          Spacelike_chain.shift_all
            ~bits:(max 0 (k - 1) * stride)
            ~la:at.la ~anc:at.anc ~syn:at.syn (map_factors place body))
        wires
    in
    let closing =
      List.map
        (fun (records, target) ->
          let target =
            List.map (fun (f : Qec_ast.lfactor) -> { f with patch = Lit (if upwards then 6 else 0) }) target
          in
          let sel r =
            let r = (2 * stride) + exports_at + r in
            Qec_ast.SelBits (CRec, { lo = Lit r; hi = Lit (r + 1) }, 0)
          in
          Qec_ast.Stmt (if records = [] then Frame target else CondFrame (List.map sel records, target)))
        later.exports
    in
    let on (c, b, a) =
      List.map
        (function
          | Prog.CCXg (Lit x, Lit y) ->
              let w = [| c; b; a |] in
              cx w.(x) w.(y)
          | CCCX (Lit x, Lit y, Lit z) ->
              let w = [| c; b; a |] in
              ccx w.(x) w.(y) w.(z)
          | _ -> assert false)
        box
    in
    check_runs ~runs:2 name
      (program 7 (Spacelike.seq_of (trips @ closing)))
      7
      [ meaning (circuit (List.concat_map on wires)) ]
  in
  check "a chain of MAJ trips" [ cx 2 1; cx 2 0; ccx 0 1 2 ] ~upwards:true ~stride:2000;
  check "a chain of UMA trips" [ ccx 0 1 2; cx 2 0; cx 0 1 ] ~upwards:false ~stride:4000;
  check "a chain of reversed MAJ trips" [ ccx 0 1 2; cx 2 0; cx 2 1 ] ~upwards:false ~stride:4000;
  check "a chain of reversed UMA trips" [ cx 0 1; cx 2 0; ccx 0 1 2 ] ~upwards:true ~stride:4000;
  check "a chain of MAJ trips, every gate fused"
    [ cx 2 1; cx 2 0; ccx 0 1 2 ]
    ~upwards:true ~stride:2000
    ~own_rules:
      [
        Fused_two_qubit.fuse_cx_enabled;
        Fused_two_qubit.fuse_cz_enabled;
        Fused_fanout.fuse_fanout_enabled;
        Fused_ccz.fuse_ccz_enabled;
        Fused_two_qubit.fuse_hcxh_enabled;
      ]

let () =
  check_two_qubit_gates ();
  check_t ();
  check_ccz ();
  check_toffoli ();
  check_reset_read ();
  check_fanout ();
  check_box_ahead ();
  check_two_boxes ();
  check_trips ();
  print_endline "fused gates and carried chains: PASS"
