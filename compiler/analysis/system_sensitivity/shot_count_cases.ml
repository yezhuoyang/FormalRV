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
  (* One CCZ-type state per source Toffoli: a seven-T body is refused. *)
  let states r ~ccz ~plain_t () =
    toffoli_states r ~census:(Z.of_int 5) ~ccz:(Z.of_int ccz) ~plain_t:(Z.of_int plain_t) in
  states ge2021 ~ccz:5 ~plain_t:3 ();
  rejects "a Toffoli without its CCZ-type state" (states ge2021 ~ccz:4 ~plain_t:7);
  rejects "more CCZ-type states than Toffolis" (states ge2021 ~ccz:6 ~plain_t:0);
  (* Jones' construction: four plain |T> states per Toffoli and no CCZ-type
     state; the source's own T gates come on top. *)
  let jones = {ge2021 with toffoli=Jones_four_t} in
  states jones ~ccz:0 ~plain_t:20 ();
  states jones ~ccz:0 ~plain_t:23 ();
  rejects "a Jones Toffoli short of its four |T> states" (states jones ~ccz:0 ~plain_t:19);
  rejects "a CCZ-type state in a Jones paper" (states jones ~ccz:5 ~plain_t:20);
  require "constructions named"
    (toffoli_construction ge2021 <> toffoli_construction jones);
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
  print_endline "shot count: certified words, schedule exposure and attempts passed"
