(* Three scheduling rules read on small programs: `frame-layers`, `stream-records`, `div-blocks`.

   `frame-layers`: a word's Pauli frames, a loop of trips that only update frames, chosen per target
   (bit-test presences), overlap their trips: the word takes about one update, not one per target.
   The rule reads the footprint-free fact that frames commute; the VM reads every update.

   `stream-records`: the parity records of a merge's rounds are decoded streamed: without the option
   the record's decode runs after the window, with it the block's work ends sooner.

   `div-blocks`: the block argument (x / m) * n; checked as a function: inside its family when x < count * m,
   and off without the option. *)
open Formalrv_compile
open Gexpr

let test = "frame records"
let check label ok = if not ok then Pipeline_fixture.fail test label

let frames =
  String.concat "\n"
    [
      "code surface d=3";
      "gadget word(T, r):";
      "  measure Z q[r] -> m[0]";
      "  when m[0]:";
      "    for 0 <= j < 16:";
      "      if (T >> j) % 2 = 1:";
      "        frame X q[j]";
      "        frame Z q[j]";
      "";
      "program[q: 17, c: 2]:";
      "  word(13, 16) @ id()";
      "";
    ]

let merge =
  String.concat "\n"
    [
      "code surface d=3";
      "program[q: 3, c: 8]:";
      "  prepare |Y+> -> anc[0]";
      "  measure Z q[0] Z q[1] Z q[2] Z anc[0] -> c[0]";
      "  measure X anc[0] -> c[1]";
      "  when c[0]:";
      "    frame Z q[0]";
      "";
    ]

let () =
  Parameter_point.point := Some [];
  let base = [ "derive-contracts"; "actual-services"; "pack-calls"; "pack-loops"; "pipeline-loops" ] in
  let text wires src = Pipeline_fixture.qec ~test ~wires src in
  let f = text 17 frames in
  let plain = Pipeline_fixture.compile base f
  and word = Pipeline_fixture.compile (base @ [ "frame-layers" ]) f in
  Pipeline_fixture.dump "word frames" word;
  Pipeline_fixture.dump "word frames plain" plain;
  (* the period of the word's loop over j *)
  let period o =
    let text = Sys_render.render o.Compile_output.file in
    let re = Str.regexp "for 0 <= j < 16 every \\([0-9]+\\) ns" in
    ignore (Str.search_forward re text 0);
    int_of_string (Str.matched_group 1 text)
  in
  let p0 = period plain and p1 = period word in
  Printf.printf "a word of frames: one target per %d ns, with `frame-layers` per %d ns\n" p0 p1;
  check "the word's frames overlap" (p1 < p0);
  let m = Pipeline_fixture.fresh_zero ~test (text 3 merge) in
  let opts = base @ [ "cat-checks"; "parallel-decode"; "stream-decodes" ] in
  (* a decoder that takes its input at 1 bit/us: a batch decode waits for its whole input *)
  let slow =
    Str.global_replace
      (Str.regexp_string "decoder_latency_ns: 10000 ns,")
      "decoder_latency_ns: 10000 ns, decoder_bandwidth: 1 bits/us," Pipeline_fixture.machine_text
  in
  let on opts =
    Sysc.compile ~maintain:false ~keep_ir:false ~opts ~machine:(Sysc_machine.of_text slow)
      ~machine_inputs:(Machine_text.machine_inputs slow) ~spec_text:Pipeline_fixture.spec_text
      (Qec_text_input.parse m)
  in
  let batch = on opts and stream = on (opts @ [ "stream-records" ]) in
  Pipeline_fixture.dump "records batch" batch;
  Pipeline_fixture.dump "records streamed" stream;
  let t0 = Pipeline_fixture.runtime batch and t1 = Pipeline_fixture.runtime stream in
  Printf.printf "two merges with their cat records: %d ns, with `stream-records` %d ns\n" t0 t1;
  check "streamed records end no later" (t1 <= t0);
  let streamed o =
    let text = Sys_render.render o.Compile_output.file in
    List.exists
      (fun l ->
        String.length (String.trim l) > 0
        && (String.trim l).[0] = '@'
        &&
        try
          ignore (Str.search_forward (Str.regexp "  c\\[.*decode_syndrome.*streamed") l 0);
          true
        with Not_found -> false)
      (String.split_on_char '\n' text)
  in
  check "a record of several rounds is batch without the option" (not (streamed batch));
  check "and streamed with it" (streamed stream);
  let geq a b =
    idx_eval (function "x" -> 1279 | "y" -> 1358 | v -> failwith v) a
    >= idx_eval (function "x" -> 1279 | "y" -> 1358 | v -> failwith v) b
  in
  let b = Mul (Div (Var "x", Lit 194), Lit 34969) in
  Data_register.div_blocks := false;
  check "off without the option" (not (Data_register.divided_block ~geq ~n:34969 b (Lit 0) (Lit 7)));
  Data_register.div_blocks := true;
  check "x = 1279 is in the seven blocks of 194" (Data_register.divided_block ~geq ~n:34969 b (Lit 0) (Lit 7));
  check "not in six" (not (Data_register.divided_block ~geq ~n:34969 b (Lit 0) (Lit 6)));
  check "not at another block size" (not (Data_register.divided_block ~geq ~n:625 b (Lit 0) (Lit 7)));
  check "not in a family at another base"
    (not (Data_register.divided_block ~geq ~n:34969 b (Lit 625) (Lit 7)));
  Data_register.div_blocks := false;
  print_endline "frame records: word frames, streamed records and divided block arguments"
