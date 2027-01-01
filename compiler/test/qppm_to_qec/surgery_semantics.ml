(* The physical program of a logical one, executed.  Each source is compiled to its `.sysprog` listing and run on
   encoded blocks whose logical wires are entangled with references, so the test sees the whole channel, unwanted
   measurements of the data included.  The expected channel is written down from the source's meaning alone. *)
open Formalrv_compile
open Gexpr
open Sys_statevector

let eps = 1e-9

type source = {
  codes : Code.block list;  (** one per block, in the order of the data register *)
  qec : Qec_ast.qec_file;
}

let compile_text ?layout (codes : Code.block list) text =
  let ppm = Qppm_parse.parse_file text in
  let layout = Option.map (Code_layout.parse ~declared:ppm.codes_decl) layout in
  let lowered = Rules1.compile ?layout (List.hd (List.rev codes)) ppm in
  if lowered.refusals <> [] then fail "the program was refused";
  { codes; qec = Qec_text_input.parse (Qec_print.render lowered.file) }

let wires source = List.fold_left (fun k (c : Code.block) -> k + c.k) 0 source.codes
let named k name = List.init k (fun i -> Printf.sprintf "%s:%d" name i)
let logical_qubits source = named (wires source) "wire" @ named (wires source) "reference"
let logical_input source = single (logical_qubits source) (choi (wires source))

(* the physical state of a logical one *)
let physical source b = encode source.codes ~refs:(wires source) (ordered (logical_qubits source) b)

let final_states ?opts ?point ?(mutate = Fun.id) source =
  let n = List.fold_left (fun n (c : Code.block) -> n + c.n) 0 source.codes in
  let qs = named n "data" @ named (wires source) "reference" in
  let input = single qs (physical source (logical_input source)) in
  let file = mutate (compile ?opts ?point source.qec) in
  List.map (ordered qs) (run ?env:point file input)

(* The error against the channel with these operators on the logical wires. *)
let channel_error ?opts ?point ?mutate source operators =
  let expected = List.map (fun f -> physical source (f (logical_input source))) operators in
  density_error (final_states ?opts ?point ?mutate source) expected

let pauli factors b =
  List.fold_left (fun b (axis, wire) -> gate axis (Printf.sprintf "wire:%d" wire) b) b factors

(* The Lueders operator (1 +- P)/2 of a product of commuting Paulis. *)
let projector factors negative b =
  let s = join b.parts and p = join (pauli factors b).parts in
  single s.qs (V.map2 (fun x y -> scale 0.5 (if negative then C.sub x y else C.add x y)) s.psi p.psi)

let checked = ref 0

let expect name error =
  if error > eps then fail "%s differs from its meaning by %.6g" name error;
  incr checked

(* --- codes --- *)

let one_qubit : Code.block =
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
    one_qubit with
    name = "Repetition2";
    n = 2;
    stabs = [ Code.oper_of_word "ZZ" ];
    log_x = [ Code.oper_of_word "XX" ];
    log_z = [ Code.oper_of_word "ZI" ];
  }

let phase_repetition : Code.block =
  {
    one_qubit with
    name = "PhaseRepetition2";
    n = 2;
    stabs = [ Code.oper_of_word "XX" ];
    log_x = [ Code.oper_of_word "XI" ];
    log_z = [ Code.oper_of_word "ZZ" ];
  }

(* two logical qubits in one block *)
let packed : Code.block =
  {
    one_qubit with
    name = "Packed3";
    n = 3;
    k = 2;
    stabs = [ Code.oper_of_word "ZZI" ];
    log_x = List.map Code.oper_of_word [ "XXI"; "IIX" ];
    log_z = List.map Code.oper_of_word [ "ZII"; "IIZ" ];
  }

let signed (code : Code.block) =
  let flip = List.map (fun (r : Code.oper) -> { r with negative = true }) in
  {
    code with
    name = "Signed" ^ code.name;
    stabs = flip code.stabs;
    log_x = flip code.log_x;
    log_z = flip code.log_z;
  }

let header (codes : Code.block list) =
  Printf.sprintf "code %s d=%d\ncodes:\n%s\n" (List.hd (List.rev codes)).Code.name
    (List.hd (List.rev codes)).d
    (String.concat "\n" (List.concat_map Qec_print.code_lines (List.sort_uniq compare codes)))

let program ?(gadgets = "") ?(params = "") codes ~bits body =
  let k = List.fold_left (fun k (c : Code.block) -> k + c.k) 0 codes in
  Printf.sprintf "%s%s%sprogram[q: %d, c: %d]:\n%s\n" (header codes) params gadgets k bits
    (String.concat "\n" (List.map (( ^ ) "  ") body))

(* --- measurements --- *)

(* A measurement followed by the Pauli that turns its outcome 1 into 0: a wrong outcome gives another channel. *)
let correction = function
  | ("Z", wire) :: _ -> ("X", wire)
  | (_, wire) :: _ -> ("Z", wire)
  | [] -> fail "no operand"

let measurement ?layout codes factors =
  let operand (axis, wire) = Printf.sprintf "%s data[%d]" axis wire in
  compile_text ?layout codes
    (program codes ~bits:1
       [
         Printf.sprintf "measure %s -> c[0]" (String.concat " " (List.map operand factors));
         "when c[0]:";
         "  frame " ^ operand (correction factors);
       ])

let measurement_error ?opts ?layout ?mutate codes factors =
  channel_error ?opts ?mutate (measurement ?layout codes factors)
    [ projector factors false; (fun b -> pauli [ correction factors ] (projector factors true b)) ]

let two_codes = "Memory Repetition2 d=1 wires=[0,1)\nProcessor PhaseRepetition2 d=1 wires=[1,2)\n"
let axes = [ "X"; "Y"; "Z" ]

let check_measurements () =
  let check ?layout name codes factors =
    expect ("the measurement of " ^ name) (measurement_error ?layout codes factors)
  in
  List.iter
    (fun a ->
      check a [ one_qubit ] [ (a, 0) ];
      check (a ^ " on the second qubit of a block") [ Code.two_logical ] [ (a, 1) ];
      List.iter (fun b -> check (a ^ b) [ one_qubit; one_qubit ] [ (a, 0); (b, 1) ]) axes)
    axes;
  check "Y, whose representatives meet on three qubits" [ Code.steane ] [ ("Y", 0) ];
  check "XZ in one block" [ Code.two_logical ] [ ("X", 0); ("Z", 1) ];
  List.iter
    (fun a ->
      List.iter
        (fun b ->
          check ~layout:two_codes
            (a ^ b ^ " across two codes")
            [ repetition; phase_repetition ]
            [ (a, 0); (b, 1) ])
        axes)
    axes;
  let codes = [ Code.two_logical ] in
  let source =
    compile_text codes
      (program codes ~params:"params j\n" ~bits:1
         [ "measure X data[j] -> c[0]"; "when c[0]:"; "  frame Z data[j]" ])
  in
  List.iter
    (fun j ->
      expect "the measurement of X on the qubit a parameter names"
        (channel_error
           ~point:[ ("j", j) ]
           source
           [ projector [ ("X", j) ] false; (fun b -> pauli [ ("Z", j) ] (projector [ ("X", j) ] true b)) ]))
    [ 0; 1 ]

(* The options that rewrite the circuits of a measurement keep its channel. *)
let check_options () =
  List.iter
    (fun opts ->
      let check name ?layout codes factors =
        expect
          (Printf.sprintf "the measurement of %s under %s" name (String.concat ", " opts))
          (measurement_error ~opts ?layout codes factors)
      in
      check "Y" [ Code.steane ] [ ("Y", 0) ];
      check "YX" ~layout:two_codes [ repetition; phase_repetition ] [ ("Y", 0); ("X", 1) ])
    [
      [ "cat-checks" ];
      [ "seam-layer" ];
      [ "seam-rounds" ];
      [ "transversal-layers" ];
      [ "layered-rounds" ];
      [ "round-major" ];
      [ "colour-rounds" ];
      [ "route-rounds" ];
      [ "contact-rounds" ];
      [ "merge-prep" ];
      [ "reset-once" ];
      [ "early-readouts" ];
      [ "frame-layers" ];
      [ "defer-frames" ];
      [ "software-frames" ];
      [ "merge-prep"; "cat-checks"; "seam-layer" ];
    ]

let map_operations f (file : Sys_ast.sys_file) =
  let open Sys_ast in
  let rec go = function
    | Op o -> f o
    | Seq (a, b) -> Seq (go a, go b)
    | ForRange (v, l, h, t, p) -> ForRange (v, l, h, t, go p)
    | Guard (s, p) -> Guard (s, go p)
    | GuardNot (s, p) -> GuardNot (s, go p)
    | Case (s, arms) -> Case (s, List.map (fun (i, p) -> (i, go p)) arms)
    | (Skip | Call _) as p -> p
  in
  { file with body = go file.body; gadgets = List.map (fun g -> { g with gbody = go g.gbody }) file.gadgets }

let check_mutations () =
  let caught name mutate =
    match measurement_error ~mutate [ one_qubit; one_qubit ] [ ("Z", 0); ("Z", 1) ] with
    | error when error > eps -> ()
    | _ -> fail "%s was not noticed" name
    | exception Failure _ -> ()
  in
  caught "a missing Hadamard"
    (map_operations (fun o -> if o.kind = Sys_ast.Gate1q "H" then Sys_ast.Skip else Op o));
  let twisted = ref false in
  caught "a coupling along the wrong axis"
    (map_operations (fun o ->
         match o.kind with
         | Sys_ast.Gate2q gate ->
             twisted := true;
             Op { o with kind = Gate2q (if gate = "CZ" then "CNOT" else "CZ") }
         | _ -> Op o));
  if not !twisted then fail "the measurement has no two-qubit gate"

(* --- injections, calls and loops --- *)

let check_injection () =
  List.iter
    (fun negative ->
      let rotation : Qppm_ast.rot_sym =
        { rneg = negative; rexp = Lit 3; raxis = [ { qubit = Lit 0; kind = Z; reg = Q; sel = None } ] }
      in
      let body = Ppmc.inject_t_rot (Lit 0) (Lit 1) (Lit 2) (Lit 0) rotation in
      let source = compile_text [ one_qubit ] (program [ one_qubit ] ~bits:1 (Ppmc.render_body 0 body)) in
      expect
        (if negative then "the inverse T injection" else "the T injection")
        (channel_error source [ gate (if negative then "Tdg" else "T") "wire:0" ]))
    [ false; true ]

let reset wire outcome b =
  let project = projector [ ("Z", wire) ] outcome b in
  if outcome then pauli [ ("X", wire) ] project else project

let check_resets () =
  let one = [ one_qubit ] and two = [ one_qubit; one_qubit ] in
  let reset_both =
    List.concat_map (fun a -> List.map (fun b b' -> reset 1 b (reset 0 a b')) [ false; true ]) [ false; true ]
  in
  expect "a measurement and its correction"
    (channel_error
       (compile_text one
          (program one ~bits:8 [ "measure Z q[0] -> c[7]"; "when c[7]:"; "  frame X data[0]" ]))
       [ reset 0 false; reset 0 true ]);
  let check ?gadgets ?(params = "") name body =
    let source = compile_text two (program ?gadgets ~params two ~bits:2 body) in
    let point = if params = "" then [] else [ ("n", 2) ] in
    expect name (channel_error ~point source reset_both);
    source
  in
  let write_c = "gadget writeC():\n  measure Z q[0] -> c[0]\n" in
  let looped =
    check "a call in a loop" ~params:"params n\n"
      ~gadgets:
        "gadget resetWire(wire, record):\n\
        \  measure Z q[wire] -> c[record]\n\
        \  when c[record]:\n\
        \    frame X data[wire]\n"
      [ "for 0 <= i < n:"; "  resetWire(i, i) @ id()" ]
  in
  let rec keeps_loop = function
    | Qec_ast.ForRange (_, _, _, Qec_ast.Call _) -> true
    | Qec_ast.ForRange (_, _, _, p) | Qec_ast.Guard (_, p) -> keeps_loop p
    | Qec_ast.Seq (a, b) -> keeps_loop a || keeps_loop b
    | _ -> false
  in
  if not (keeps_loop looped.qec.body) then fail "the loop of calls was flattened";
  ignore
    (check "two record registers written by calls"
       ~gadgets:(write_c ^ "gadget writeM():\n  measure Z data[1] -> m[0]\n")
       [
         "writeC() @ id()";
         "writeM() @ id()";
         "when c[0]:";
         "  frame X data[0]";
         "when m[0]:";
         "  frame X data[1]";
       ]);
  ignore
    (check "a record rewritten by a call" ~gadgets:write_c
       [
         "measure Z q[1] -> c[0]";
         "writeC() @ id()";
         "when c[0]:";
         "  frame X data[0]";
         "measure Z q[1] -> c[1]";
         "when c[1]:";
         "  frame X data[1]";
       ]);
  ignore
    (check "records of one loop read by another" ~params:"params n\n"
       [
         "for 0 <= i < n:";
         "  measure Z q[i] -> c[i]";
         "for 0 <= j < n:";
         "  when c[j]:";
         "    frame X data[j]";
       ]);
  let last = [ "measure Z q[1] -> c[1]"; "when c[1]:"; "  frame X data[1]" ] in
  ignore
    (check "a branch on a parameter" ~params:"params n\n"
       ([
          "measure Z q[0] -> c[0]";
          "if n = 0:";
          "  measure Z q[1] -> c[0]";
          "else:";
          "  when c[0]:";
          "    frame X data[0]";
        ]
       @ last));
  let taken = [ "  measure Z q[0] -> c[0]"; "  when c[0]:"; "    frame X data[0]" ]
  and dead = [ "  when m[9]:"; "    frame X data[0]" ] in
  ignore (check "the first of two branches" ([ "if 0 = 0:" ] @ taken @ [ "else:" ] @ dead @ last));
  ignore (check "the second of two branches" ([ "if 1 = 0:" ] @ dead @ [ "else:" ] @ taken @ last))

(* A port prepared in the program is measured with the data, also when it is written twice or read in a loop; one
   prepared by a callee has no allocation in the caller, and the program is refused. *)
let check_ports () =
  let codes = [ one_qubit ] in
  let gadgets = "gadget preparePort(slot):\n  prepare |Y+> -> anc[slot]\n" in
  let source body = compile_text codes (program ~gadgets codes ~bits:2 body) in
  let joint = "measure Z data[0] Z anc[7] -> c[0]" and prepare = "prepare |Y+> -> anc[7]" in
  let dephased = [ projector [ ("Z", 0) ] false; projector [ ("Z", 0) ] true ] in
  expect "a measurement with a port" (channel_error (source [ prepare; joint ]) dephased);
  expect "a port prepared again" (channel_error (source [ "preparePort(7) @ id()"; prepare; joint ]) dephased);
  expect "a port read in a loop"
    (channel_error (source [ prepare; "for 0 <= i < 2:"; "  " ^ joint ]) dephased);
  List.iter
    (fun body ->
      match compile (source body).qec with
      | _ -> fail "a port of a callee was accepted"
      | exception Sysc_ir.Refused _ -> ())
    [ [ "preparePort(7) @ id()"; joint ]; [ "preparePort(7) @ id()"; "preparePort(7) @ id()"; joint ] ]

(* --- transfers between blocks --- *)

let wire_layout (codes : Code.block list) =
  match codes with
  | [ memory; processor ] ->
      Printf.sprintf "Memory %s d=1 wires=[0,2)\nProcessor %s d=1 wires=[2,3)\n" memory.name processor.name
  | _ -> fail "a transfer needs a memory and a processor"

let move ~source ~destination outcome b =
  (* the source's value on the destination, whose old value is lost, and the source reset *)
  let s = join b.parts in
  let bit j q = (j lsr q) land 1 in
  let psi = V.zero (V.length s.psi) in
  V.iteri
    (fun j a ->
      if bit j destination = outcome then
        V.set psi (j land lnot ((1 lsl source) lor (1 lsl destination)) lor (bit j source lsl destination)) a)
    s.psi;
  single s.qs psi

(* |b> of the source copied on the destination, whose old value is lost; [erase] undoes the copy and leaves the
   destination in |+>, after a phase [kick] on it. *)
let split ~source ~destination ~erase ~kick outcome b =
  let s = join b.parts in
  let bit j q = (j lsr q) land 1 in
  let psi = V.zero (V.length s.psi) in
  V.iteri
    (fun j a ->
      if bit j destination = outcome then begin
        let rest = j land lnot (1 lsl destination) and value = bit j source in
        let a = if kick && value = 1 then C.neg a else a in
        if erase then
          List.iter (fun d -> V.set psi (rest lor (d lsl destination)) (scale (sqrt 0.5) a)) [ 0; 1 ]
        else V.set psi (rest lor (value lsl destination)) a
      end)
    s.psi;
  single s.qs psi

let render body = Ppmc.render_body 0 body

let as_gadget name body =
  Printf.sprintf "gadget %s():\n%s\n" name (String.concat "\n" (Ppmc.render_body 2 body))

let frame axis wire = Printf.sprintf "frame %s data[%d]" axis wire

(* drop the correction of one wire by one record *)
let rec without (record, wire) = function
  | Qppm_ast.Cond (c, FrameP [ { qubit = Lit q; _ } ]) when c.cidx = Lit record && q = wire -> Qppm_ast.Nop
  | App (a, b) -> App (without (record, wire) a, without (record, wire) b)
  | p -> p

let check_transfers () =
  let codes = [ packed; phase_repetition ] in
  let text codes ?gadgets ~bits body =
    compile_text ~layout:(wire_layout codes) codes (program ?gadgets codes ~bits body)
  in
  let transfer ?(record_base = 0) source destination =
    Ppm_transfer.move_and_reset ~qubits:3 ~source ~destination ~record_base
  in
  let both f = [ f 0; f 1 ] in
  let check codes name (source, destination) =
    expect ("a transfer " ^ name)
      (channel_error
         (text codes ~bits:3 (render (transfer source destination)))
         (both (move ~source ~destination)))
  in
  check codes "to the other code" (0, 2);
  check codes "from the other code" (2, 0);
  check codes "inside a block" (0, 1);
  check codes "inside a block, reversed" (1, 0);
  let negative = [ signed packed; phase_repetition ] in
  check negative "from a code of signed checks" (0, 2);
  check negative "to a code of signed checks" (2, 0);
  expect "a transfer in a gadget"
    (channel_error
       (text codes ~gadgets:(as_gadget "transfer" (transfer 0 2)) ~bits:3 [ "transfer() @ id()" ])
       (both (move ~source:0 ~destination:2)));
  let round_trip =
    both (fun outcome b ->
        move ~source:2 ~destination:0 0 (pauli [ ("X", 2) ] (move ~source:0 ~destination:2 outcome b)))
  in
  expect "out, a flip and back"
    (channel_error
       (text codes ~bits:6 (render (transfer 0 2) @ [ frame "X" 2 ] @ render (transfer ~record_base:3 2 0)))
       round_trip);
  expect "out, a flip and back, in gadgets"
    (channel_error
       (text codes
          ~gadgets:(as_gadget "outgoing" (transfer 0 2) ^ as_gadget "returning" (transfer 2 0))
          ~bits:6
          [ "outgoing() @ id()"; frame "X" 2; "returning() @ id()" ])
       round_trip);
  List.iter
    (fun correction ->
      let source = text codes ~bits:3 (render (without correction (transfer 0 2))) in
      if channel_error source (both (move ~source:0 ~destination:2)) < eps then
        fail "a transfer without its correction of wire %d was accepted" (snd correction))
    [ (0, 2); (1, 2); (2, 2); (2, 0) ]

let check_streaming () =
  let codes = [ packed; phase_repetition ] in
  let error ?(change = Fun.id) ?(gadget = false) ?(erase = false) ?(kick = false) codes (source, destination)
      =
    let split_body = change (Ppm_transfer.split_z ~qubits:3 ~source ~destination ~record_base:0)
    and erase_body base =
      change (Ppm_transfer.erase_z_branch ~qubits:3 ~source ~destination ~record_base:base)
    in
    let gadgets, first, last =
      if gadget then
        ( (as_gadget "splitBranch" split_body ^ if erase then as_gadget "eraseBranch" (erase_body 0) else ""),
          [ "splitBranch() @ id()" ],
          [ "eraseBranch() @ id()" ] )
      else ("", render split_body, render (erase_body 2))
    in
    let body = first @ (if kick then [ frame "Z" destination ] else []) @ if erase then last else [] in
    channel_error
      (compile_text ~layout:(wire_layout codes) codes (program ~gadgets codes ~bits:3 body))
      (List.map (split ~source ~destination ~erase ~kick) [ 0; 1 ])
  in
  let check name codes wires = expect ("a split " ^ name) (error codes wires) in
  check "to the other code" codes (0, 2);
  check "from the other code" codes (2, 0);
  check "inside a block" codes (0, 1);
  check "inside a block, reversed" codes (1, 0);
  expect "a split in a gadget" (error ~gadget:true codes (0, 2));
  expect "a split and its erasure" (error ~erase:true codes (0, 2));
  List.iter
    (fun wires -> expect "a split, a phase and the erasure" (error ~erase:true ~kick:true codes wires))
    [ (0, 2); (2, 0); (0, 1) ];
  expect "a split, a phase and the erasure, in gadgets"
    (error ~gadget:true ~erase:true ~kick:true codes (0, 2));
  let negative = [ signed packed; phase_repetition ] in
  check "from a code of signed checks" negative (0, 2);
  expect "a split and its erasure from a code of signed checks"
    (error ~gadget:true ~erase:true ~kick:true negative (0, 2));
  List.iter
    (fun (record, wire, erase) ->
      if error ~change:(without (record, wire)) ~erase ~kick:erase codes (0, 2) < eps then
        fail "a split without its correction of wire %d was accepted" wire)
    [ (0, 2, false); (1, 2, false); (2, 0, true); (2, 2, true) ]

(* --- record parity --- *)

(* An X on the fourth wire under the parity of the records a table selects. *)
let check_parity () =
  let codes = List.init 4 (fun _ -> one_qubit) in
  let source =
    compile_text codes
      (program codes ~params:"arrays T\n" ~bits:3
         [
           "for 0 <= i < 3:";
           "  measure Z q[i] -> c[i]";
           "parity m[0] <- \xe2\x8a\x95 j < 3 . (c[j] \xe2\x88\xa7 (T[j] >> 0) % 2 = 1)";
           "when m[0]:";
           "  frame X data[3]";
         ])
  in
  let error ?mutate table =
    let point = List.init 3 (fun j -> (Printf.sprintf "T[%d]" j, (table lsr j) land 1)) in
    channel_error ~point ?mutate source
      (List.init 8 (fun outcome b ->
           let bit x j = (x lsr j) land 1 = 1 in
           let b = List.fold_left (fun b j -> projector [ ("Z", j) ] (bit outcome j) b) b [ 0; 1; 2 ] in
           let odd = List.fold_left (fun p j -> p <> (bit outcome j && bit table j)) false [ 0; 1; 2 ] in
           if odd then pauli [ ("X", 3) ] b else b))
  in
  for table = 0 to 7 do
    expect (Printf.sprintf "the record parity of table %d" table) (error table)
  done;
  let unmasked =
    map_operations (fun o ->
        match o.kind with
        | Sys_ast.ParityRecord (v, n, _, bands, bits) ->
            Op { o with kind = ParityRecord (v, n, Lit 1, bands, bits) }
        | _ -> Op o)
  in
  if error ~mutate:unmasked 5 < eps then fail "a record parity without its mask was accepted"

let () =
  check_measurements ();
  check_options ();
  check_mutations ();
  check_injection ();
  check_ports ();
  check_resets ();
  check_transfers ();
  check_streaming ();
  check_parity ();
  Printf.printf "surgery semantics: %d channels equal their meaning, 11 mutations noticed\n" !checked
