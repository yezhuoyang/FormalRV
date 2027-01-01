(* Checks the LDPC-cat codes of `alicebob_code.ml` against the parameters arXiv:2610.37839v1
   takes from Ruiz et al. (arXiv:2401.09541, Table II): two logical qubits per column, and the
   distances 12, 16 and 22 of the blocks of height 6, 7 and 8. The distance is the least weight
   of a codeword of finite support on the strip of unbounded width, which does not depend on the
   block's width. The block with open lateral boundary is checked against the paper's Table
   `tab:adder_ldpc_codes` (paddings and staircase qubits) and, at the headline's width, against
   [5045, 1434, 16]. *)

open Formalrv_compile
open Alicebob_code

let require name condition = if not condition then failwith name

let has text needle =
  let n = String.length needle in
  let rec go i = i + n <= String.length text && (String.sub text i n = needle || go (i + 1)) in
  go 0

let () =
  List.iter
    (fun f ->
      require "one weight-4 check shape per row but the two bottom ones"
        (List.length f.shapes = f.height - 2 && List.for_all (fun shape -> List.length shape = 3) f.shapes);
      (* [H L*, 2 L*, d] of Table II at the least width L*. *)
      require
        (Printf.sprintf "height %d: 2 L logical qubits at L = %d" f.height f.l_star)
        (dimension f f.l_star = 2 * f.l_star))
    [ h6; h7; h8 ];
  require "height 6 at width 13 is [78, 26]" (6 * 13 = 78 && dimension h6 13 = 26);
  require "height 7 at width 17 is [119, 34]" (7 * 17 = 119 && dimension h7 17 = 34);
  require "height 8 at width 17 is [136, 34]" (8 * 17 = 136 && dimension h8 17 = 34);
  (* The block of the headline, [5045, 1434, 16]: 2 * 717 logical qubits is 2 L by construction;
     its distance is that of the strip. *)
  require "height 7: distance 16 on the strip of unbounded width" (free_distance h7 = 16);
  require "height 6: distance 12" (free_distance h6 = 12);
  require "height 8: distance 22" (free_distance h8 = 22);
  (* The shortest path is cross-checked by enumeration: a window of eight columns of the two
     bottom rows already holds a codeword of weight 16 of the block of height 7, and none
     lighter. *)
  require "height 7: enumeration over a window of 8 columns agrees" (window_distance h7 8 = 16);
  require "height 6: enumeration over a window of 7 columns agrees" (window_distance h6 7 = 12);
  (* Reading the shapes top row first gives a code of distance 1, so the order is not free. *)
  require "the shapes are ordered bottom row first"
    (free_distance { h7 with shapes = List.rev h7.shapes } < 16);
  (* The blocks with open lateral boundary. The cells a tip's codeword reaches outside the strip
     are the staircases: their widths and their number are the paddings p_l, p_r and Delta_LDPC of
     Table `tab:adder_ldpc_codes` for all three heights. The two staircases do not hold the same
     number of cells, which the paper's qubit count assumes (Sec. `sec:ldpc-cat-layout`,
     "Delta_L = Delta_LDPC / 2"). *)
  List.iter
    (fun (f, p_l, p_r, delta, left, right) ->
      let s = staircases f in
      require
        (Printf.sprintf "height %d: paddings %d and %d, %d staircase cells" f.height p_l p_r delta)
        (s.left_width = p_l && s.right_width = p_r && s.left_cells + s.right_cells = delta);
      require
        (Printf.sprintf "height %d: %d cells on the left, %d on the right" f.height left right)
        (s.left_cells = left && s.right_cells = right))
    [ (h6, 3, 4, 17, 7, 10); (h7, 4, 5, 26, 11, 15); (h8, 5, 4, 29, 16, 13) ];
  let weights (rows : Code.oper list) = List.map (fun (o : Code.oper) -> List.length o.Code.sites) rows in
  let count v l = List.length (List.filter (( = ) v) l) in
  (* The paper's figure of the access to a logical Z draws the code of distance 16 at width 17. *)
  let small = open_block h7 17 in
  require "height 7 at width 17 is a well-formed [[145, 34]] block"
    ((Code.check_wf small).Code.wf_ok && Code.is_css small
    && small.Code.n = (7 * 17) + 26
    && small.Code.k = 34
    && List.length small.Code.stabs = small.Code.n - small.Code.k);
  let text = "codes:\n" ^ String.concat "\n" (Qec_print.code_lines small) ^ "\n" in
  require "its catalog entry reads back" (fst (Qec_text_input.parse_catalog text) = [ small ]);
  (* The block of the headline: 7 * 717 + 26 = 5045 qubits, 1434 logical qubits, one check per
     cell above the two bottom rows, of weight 4 but for the 21 cut at the ends; a logical Z of
     weight one and a logical X of weight 16 (tips of the second row) or 17 (of the first). *)
  let block = open_block h7 717 in
  require "the headline's block is [[5045, 1434]] with 3611 checks"
    (block.Code.n = 5045 && block.Code.k = 1434 && List.length block.Code.stabs = 3611);
  require "it is a well-formed code with one check type"
    ((Code.check_wf block).Code.wf_ok && Code.is_css block);
  require "3590 checks of weight 4, 8 of weight 3 and 13 of weight 2"
    (let w = weights block.Code.stabs in
     count 4 w = 3590 && count 3 w = 8 && count 2 w = 13);
  require "717 heavy logical rows of weight 16 and 717 of weight 17, each logical Z of weight one"
    (let w = weights block.Code.log_x in
     count 16 w = 717 && count 17 w = 717 && List.for_all (( = ) 1) (weights block.Code.log_z));
  (* A register an adder holds, one column in three in both tip rows, falls into six groups of
     pairwise disjoint heavy rows, and no fewer: six consecutive tips pairwise share a qubit.
     The paper's bound for the same register is 2 * ceil((2 H - 1) / 3) = 10 (Eq. `eq:TMZ`). *)
  require "a register on one column in three: six groups of disjoint rows, and no fewer"
    (row_groups h7 3 = (6, 6) && 2 * (((2 * h7.height) - 1 + 2) / 3) = 10);
  (* The repetition blocks of Table tab:rep_cat_recap in the conjugate frame: well-formed codes
     with one check type, a logical Z of weight one and a logical X of weight d, and a catalog
     that reads back. *)
  List.iter
    (fun d ->
      let b = repetition d in
      require
        (Printf.sprintf "RepCat%d is a well-formed [[%d,1]] code" d d)
        ((Code.check_wf b).Code.wf_ok && Code.is_css b && b.Code.n = d && b.Code.k = 1
        && List.length b.Code.stabs = d - 1);
      require "its logical Z has weight one and its logical X weight d"
        (List.map (fun (o : Code.oper) -> List.length o.Code.sites) (b.Code.log_z @ b.Code.log_x) = [ 1; d ]);
      let text = "codes:\n" ^ String.concat "\n" (Qec_print.code_lines b) ^ "\n" in
      require "its catalog entry reads back" (fst (Qec_text_input.parse_catalog text) = [ b ]);
      (* The paper's Clifford primitive, the transversal CNOT between two repetition codes, is
         certified on the block, and no transversal Hadamard is. The stabilizer certificate also
         admits a transversal CZ (odd d): its physical CZ is, in the paper's frame, the gate
         C_X X, which is not bias-preserving and which the architecture replaces by |i> states
         (Sec. `ssec:lookup_and_phaseup`), so a lowering for this machine must not select it. *)
      require "transversal CX is admitted between two blocks" (Sysc_transversal.admits b "CX" = Ok ());
      require "no transversal H" (Sysc_transversal.admits b "H" <> Ok ());
      require "a transversal CZ passes the stabilizer certificate" (Sysc_transversal.admits b "CZ" = Ok ()))
    [ 13; 15; 17 ];
  (* The frame's image of the paper's X-parity lattice surgery: a joint Z-parity measurement of two
     repetition blocks lowers to one canonical merge of d rounds, and the staged compiler lists
     it. The generic expansion prepares |+> by a Hadamard and couples the merge ancilla by CZ
     gates, outside the operations of a cat qubit (preparations of |0> and |+>, CNOT gates, X and
     Z measurements). *)
  let b = repetition 5 in
  let source =
    String.concat "\n"
      ([ "code RepCat5 d=5"; "codes:" ] @ Qec_print.code_lines b
      @ [ ""; "program[q: 2, c: 1]:"; "  measure Z data[0] Z data[1] -> c[0]"; "" ])
  in
  let qec = Qec_print.render (Rules1.compile b (Qppm_parse.parse_file source)).Rules1.file in
  require "a joint Z parity is one merge of two factors over d rounds"
    (has qec "merged2 " && has qec "Z[LogicData[0][0]] Z[LogicData[1][0]]" && has qec "rounds=5");
  let machine =
    Sysc_machine.of_text
      "machine { qubits: 1000 total, factories: 1 total, max_parallel_gates: 500 total, decoders: 16 total, \
       classical_data_bandwidth: 4096 bits/us, qubit_routing_bandwidth: 1024 qubits/us, ancilla_bandwidth: \
       1024 qubits/us, gate1q_ns: 25 ns, gate2q_ns: 100 ns, measure_ns: 550 ns, reset_ns: 250 ns, \
       route_latency_ns: 100 ns, decoder_latency_ns: 9450 ns, magic_state_latency_ns: 21000 ns, \
       pauli_frame_update_ns: 40 ns }\n"
  in
  let spec_text =
    "spec program:\n\
    \  resource { qubits_min: 1 total, qubits: 1000 total, runtime_min: 1 ns, runtime: 100000000 ns }\n"
  in
  let out =
    Sysc.compile ~maintain:false ~keep_ir:false ~opts:[] ~machine ~spec_text (Qec_text_input.parse qec)
  in
  let sys = Sys_render.render out.Compile_output.file in
  require "the listing extracts the blocks' Z checks with CNOT gates" (has sys "  CNOT  ");
  require "the generic expansion uses H and CZ, outside a cat qubit's operations"
    (has sys "  H  " && has sys "  CZ  ");
  (* With `cat-gates` the same merge is listed in a cat qubit's operations: its controls and its
     merge qubit in the conjugate basis, CNOT gates, Z readouts of the controls and an X readout
     of the merge qubit (`Sysc_cat_gates`; compiler/test/qec_to_sys/cat_gates.ml compares the two channels). *)
  let out =
    Sysc.compile ~maintain:false ~keep_ir:false ~opts:[ "cat-gates" ] ~machine ~spec_text
      (Qec_text_input.parse qec)
  in
  let sys = Sys_render.render out.Compile_output.file in
  require "with cat-gates the listing holds no Hadamard and no CZ"
    (has sys "  CNOT  " && (not (has sys "  H  ")) && not (has sys "  CZ  "));
  require "and reads its merge qubit in X" (has sys "measure  basis=X");
  print_endline "alicebob_code_cases: all checks pass"
