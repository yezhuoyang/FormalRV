open Shot_count

let require label condition = if not condition then failwith ("shot count: " ^ label)
let rejects label f = match f () with
  | _ -> failwith ("shot count accepted: " ^ label)
  | exception Invalid_argument _ -> ()

let () =
  (* A schedule: 10 blocks for 1,000 ns at 100-ns rounds, 50 ns of ancilla. *)
  let e = of_schedule ge2021 ~register:["Surface",10] ~round:(fun _ -> Q.of_int 100)
      ~attempt_ns:(Q.of_int 1000) ~ancilla_ns:(Q.of_int 250) ~ancilla_code:"Surface"
      ~measurements:(Z.of_int 3) ~ccz:(Z.of_int 2) ~t:Z.zero in
  require "schedule block-rounds" (e.block_rounds = ["Surface",Z.of_int 103]);
  let exact = Q.add (Q.mul (Q.of_int 103) (Q.div (q "1/1000000000000000") (Q.sub Q.one (q "1/1000000000000000"))))
      (Q.add (Q.mul (Q.of_int 3) (Q.div ge2021.measurement (Q.sub Q.one ge2021.measurement)))
         (Q.mul (Q.of_int 2) (Q.div ge2021.ccz (Q.sub Q.one ge2021.ccz)))) in
  require "exact budget" (Q.equal (budget ge2021 e) exact);
  rejects "unrated code" (fun () -> budget ge2021 {e with block_rounds=["LP24",Z.one]});
  (* The attempts bound is the reciprocal of exp(-Λ)·b. *)
  (match json ge2021 e ~attempt_ns:(Q.of_int 1000) with
   | `Assoc xs ->
       let f k = match List.assoc k xs with `Float v -> v | _ -> nan in
       require "attempts" (abs_float (f "expected_attempts_upper_bound" *. f "success_lower_bound" -. 1.) < 1e-12);
       require "log10 attempts"
         (abs_float (10. ** f "log10_expected_attempts_upper_bound" /. f "expected_attempts_upper_bound" -. 1.) < 1e-9)
   | _ -> failwith "json");
  (* Past a float's range the bound is infinite and its log10 is not. *)
  let many_t = {block_rounds=["LP24",Z.zero];measurements=Z.zero;ccz_states=Z.zero;
                t_states=Z.of_string "10000000000"} in
  (match json cainxu many_t ~attempt_ns:(Q.of_int 1000) with
   | `Assoc xs ->
       let f k = match List.assoc k xs with `Float v -> v | _ -> nan in
       require "overflowing attempts" (f "expected_attempts_upper_bound" = infinity);
       let g = f "log10_expected_attempts_upper_bound" in
       require "their log10" (g > 8685. && g < 8687.)
   | _ -> failwith "json");
  (* The certified words: pi/8 items per depth, as the paper point's tSynth. *)
  let t_items=Formalrv_compile.Rotation_synthesis.t_items in
  require "word T items" (t_items 3 false=1 && t_items 4 false=92 && t_items 32 true=116
    && Array.length (Formalrv_compile.Rotation_synthesis.word 4 false)=326);
  let tsynth=[|0;0;0;1;92;94;94;92;94;96;96;96;94;90;94;92;94;92;92;92;92;90;98;100;94;102;106;106;110;114;110;116;116|] in
  let table t name i = if name="tSynth" && i < Array.length t then Some t.(i) else None in
  require "declared tSynth is the words'" (tsynth_is_words ~arrays:(table tsynth));
  require "a tSynth that is not the words'"
    (let wrong=Array.copy tsynth in wrong.(7) <- 93; not (tsynth_is_words ~arrays:(table wrong)));
  require "the compiler's check accepts the words"
    (Formalrv_compile.Rotation_synthesis.declared_t_mismatch (Array.append tsynth (Array.make 40 0))=None);
  require "the compiler's check names the first depth that differs"
    (Formalrv_compile.Rotation_synthesis.declared_t_mismatch [|0;0;0;1;94;94|]=Some (4,94,92));
  require "word arrays" (word_arrays (table [||]) "tSynth" 31=Some 116
    && word_arrays (table [||]) "tSynth" 40=Some 0 && word_arrays (table tsynth) "synthLen" 4=None);
  (* Where E is per request, it is filled at the point; a proved E is kept. *)
  let b = at_point beverland ~requests:(Z.of_int 1000) in
  require "per-request synthesis error" (Q.equal b.synthesis_error (q "2/1000000")
    && Q.equal b.bound (Q.sub Q.one (q "2/1000000")));
  require "a proved budget is kept" (at_point ge2021 ~requests:(Z.of_int 1000) == ge2021);
  rejects "a synthesis error that leaves no success"
    (fun () -> at_point pinnacle ~requests:(Z.of_int 500_000_000));
  require "unproved sources are named" (beverland.assumed_source <> None && pinnacle.assumed_source <> None
    && ge2021.assumed_source = None && (of_paper "pinnacle").paper = "pinnacle");
  print_endline "shot count: certified words, schedule exposure, attempts and per-request synthesis passed"
