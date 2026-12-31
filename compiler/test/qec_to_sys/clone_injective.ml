(* A clone-by-value copy's family members told apart by its source's distinctness clause
   (`clone-requires`, Expand_checks.members_injective), and `independent-decodes`.

   Beverland2022's lookup leaf writes the word's set bits as one family merge over
   `outBase + (pieceLen + 1)*((W - 1 - q)/gSep) + (W - 1 - q)%gSep`.  Its source `unaryQROMSegCoh` carries
   `posWire` injective in its requires; the copy `unaryQROMSegCoh__..._posBase_e…_segLen_e…_segStride_e…`
   has those formals replaced by expressions its name records only as hashes.  Checked:
   - the expression formals are bound from the copy's own patch, the divisor `segLen` as well as the
     coefficient `segStride`, and only to an expression whose hash the name records (a wrong hash
     binds nothing);
   - the members are then distinct by the clause, though `posBase` stands alone and is never bound
     (only the summands that mention the member index are matched);
   - a wrong hash, a patch that is not the clause's (the coefficient 1 in place of pieceLen + 1),
     or the option off: not proved;
   - a copy of literal width (`W_v16`, members 15 - q): its clause ranges below the copy's 16, so the
     members are distinct; a name saying 8 over 16 members is not proved;
   - `independent-decodes`: with `parallel-decode` the per-block decode loop of a three-block merge
     is pipelined: its period is a few ns (the classical traffic bounds it), against the decoder
     latency without the option; without `parallel-decode` the option changes nothing. *)
open Formalrv_compile
open Gexpr

let fails = ref 0

let check what ok =
  if ok then Printf.printf "ok   %s\n" what
  else (
    incr fails;
    Printf.printf "FAIL %s\n" what)

let hash e = Printf.sprintf "%x" (Hashtbl.hash (pp e) land 0xffffff)
let seg_len = Var "gSep"
let seg_stride = Add (Var "pieceLen", Lit 1)
let pos_base = Var "outBase"

let copy ?(width = "") ?(len = hash seg_len) () =
  Printf.sprintf "leaf__%sposBase_e%s_posStride_v1_segLen_e%s_segStride_e%s" width (hash pos_base) len
    (hash seg_stride)

let index_of w = Sub (Sub (w, Lit 1), Var "q")
let index = index_of (Var "W")

let patch ?(stride = seg_stride) ?(index = index) () =
  fold
    (Add (Add (Var "rv_database", pos_base), Add (Mul (stride, Div (index, seg_len)), Mod (index, seg_len))))

let clause =
  "(\xe2\x88\x80 m < W . \xe2\x88\x80 n < W . m \xe2\x89\xa0 n \xe2\x86\x92 posBase + segStride*(m/segLen) + \
   posStride*(m%segLen) \xe2\x89\xa0 posBase + segStride*(n/segLen) + posStride*(n%segLen))"

let fan ?(hi = Var "W") p : Qec_ast.fan =
  {
    fbinder = "q";
    flo = Lit 0;
    fhi = hi;
    fmask = Lit 1;
    finput = false;
    fsrc = None;
    frec = None;
    ffactor =
      { lfam = "LogicData"; patch = p; logical = Lit 0; lkind = Qppm_ast.X; bound_depth = 0; lsel = None };
  }

let injective ?(requires = clause) ?hi name p =
  Hashtbl.reset Expand_env.unit_requires;
  Hashtbl.replace Expand_env.unit_requires name (Requires.parse requires);
  Expand_checks.members_injective ~unit_name:name (fan ?hi p)

let () =
  Expand_checks.clone_requires := true;
  let g =
    fold
      (subst_idx
         [ ("m", index); ("posStride", Lit 1) ]
         (Add
            ( Var "posBase",
              Add
                ( Mul (Var "segStride", Div (Var "m", Var "segLen")),
                  Mul (Var "posStride", Mod (Var "m", Var "segLen")) ) )))
  in
  let bound = Expand_checks.bind_expression_formals (copy ()) (patch ()) g in
  let vars = Sysc_ir.expr_vars bound in
  check "the divisor and the coefficient are bound from the copy's patch"
    ((not (List.mem "segLen" vars))
    && (not (List.mem "segStride" vars))
    && List.mem "gSep" vars && List.mem "pieceLen" vars);
  check "a formal standing alone is left as it is" (List.mem "posBase" vars);
  let wrong = Expand_checks.bind_expression_formals (copy ~len:"123456" ()) (patch ()) g in
  check "a wrong hash binds nothing it would expose"
    (List.mem "segLen" (Sysc_ir.expr_vars wrong) && List.mem "segStride" (Sysc_ir.expr_vars wrong));
  check "the members are distinct by the clause" (injective (copy ()) (patch ()));
  check "a wrong hash: not proved" (not (injective (copy ~len:"123456" ()) (patch ())));
  check "a patch that is not the clause's: not proved" (not (injective (copy ()) (patch ~stride:(Lit 1) ())));
  (* a copy of literal width: the clause's `∀ m < W` reads the copy's W *)
  let wide = patch ~index:(index_of (Lit 16)) () in
  check "a copy of width 16 over its 16 members: distinct"
    (injective ~hi:(Lit 16) (copy ~width:"W_v16_" ()) wide);
  check "a copy whose name says width 8, over 16 members: not proved"
    (not (injective ~hi:(Lit 16) (copy ~width:"W_v8_" ()) wide));
  Expand_checks.clone_requires := false;
  check "the option off: not proved" (not (injective (copy ()) (patch ())));
  Hashtbl.reset Expand_env.unit_requires

(* `independent-decodes` *)
let machine_text =
  String.concat ""
    [
      "machine { qubits: 1000000 total, factories: 1 total, max_parallel_gates: 100000 total, ";
      "decoders: 64 total, classical_data_bandwidth: 100000 bits/us, qubit_routing_bandwidth: 10000 \
       qubits/us, ";
      "ancilla_bandwidth: 10000 qubits/us, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: \
       250 ns, ";
      "route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, ";
      "pauli_frame_update_ns: 25 ns }\n";
    ]

let spec_text =
  "spec program:\n\
  \  resource { qubits_min: 1 total, qubits: 1000000 total, runtime_min: 1 ns, runtime: 100000000000000 ns }\n"

let listing opts =
  let src =
    Qppm_parse.parse_file
      "code surface d=3\nprogram[q: 4, c: 1]:\n  measure Z data[1] Z data[2] Z data[3] -> c[0]\n"
  in
  let r = Qec_lowering.compile_with Qec_lowering.Chain (Code.resolve ~declared:[] "surface" 3) src in
  let text =
    String.concat "\n"
      (List.filter
         (fun l -> not (String.starts_with ~prefix:"resource {" (String.trim l)))
         (String.split_on_char '\n' (Qec_print.render r.Rules1.file)))
  in
  (Sysc.compile ~maintain:false ~keep_ir:false ~opts ~machine:(Sysc_machine.of_text machine_text) ~spec_text
     (Qec_text_input.parse text))
    .Compile_output.file

(* the periods of the per-block decode loops (binder `rv_dec…`) *)
let decode_periods (f : Sys_ast.sys_file) : idx list =
  let rec go : Sys_ast.prog -> idx list = function
    | Sys_ast.Seq (a, b) -> go a @ go b
    | Sys_ast.ForRange (v, _, _, per, b) ->
        (if String.starts_with ~prefix:"rv_dec" v then [ fold per ] else []) @ go b
    | Sys_ast.Guard (_, b) | Sys_ast.GuardNot (_, b) -> go b
    | Sys_ast.Case (_, arms) -> List.concat_map (fun (_, b) -> go b) arms
    | _ -> []
  in
  go f.Sys_ast.body @ List.concat_map (fun (g : Sys_ast.gadget) -> go g.Sys_ast.gbody) f.Sys_ast.gadgets

let () =
  let base = [ "pack-calls"; "pack-loops"; "late-items"; "parallel-decode" ] in
  let off = listing base and on = listing ("independent-decodes" :: base) in
  let p_off = decode_periods off and p_on = decode_periods on in
  check "without the option the per-block decodes run one after another"
    (p_off <> [] && List.for_all (( <> ) (Lit 0)) p_off);
  if Array.length Sys.argv > 1 then List.iter (fun e -> print_endline ("period " ^ pp e)) (p_off @ p_on);
  check "with it they overlap: a period far below the decoder latency"
    (p_on <> [] && List.for_all (function Lit n -> n * 100 < 10000 | _ -> false) p_on);
  check "without parallel-decode the option changes nothing"
    (Sys_render.render (listing [ "pack-calls" ])
    = Sys_render.render (listing [ "pack-calls"; "independent-decodes" ]));
  if !fails > 0 then exit 1;
  print_endline "clone injective: copies' members told apart by the source's clause; independent decodes"
