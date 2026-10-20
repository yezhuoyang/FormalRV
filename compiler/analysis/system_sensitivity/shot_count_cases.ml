open Shot_count

let require label condition = if not condition then failwith ("shot count: " ^ label)
let rejects label f = match f () with
  | _ -> failwith ("shot count accepted: " ^ label)
  | exception Invalid_argument _ -> ()

let lambda r e = Q.to_float (budget r e)

(* A fixture: the exposure of Cain-Xu's historical serial verdict (listing
   d6405bac, RESOURCE_VALIDATED on 2026-10-13; CainXu2026/Resource/System/README.md).
   Its VM report is not retained: these are its location counts as cx_budget
   states them (CainXu2026/Semantic/Compilation/StochasticSuccess.lean): LP24
   block-rounds, the other allocated qubit-time in chunks of one block-round,
   the |Y+> preparations (the VM's S count), CCZ-type states and the VM's
   |T> count. *)
let cainxu_recorded_system : exposure = {
  block_rounds=["LP24",Z.of_string "4302573548813681"];
  other_chunks=Z.of_string "12420872129873";
  measurements=Z.of_string "4897813081";
  ccz_states=Z.of_string "11078678128";
  t_states=Z.of_string "90785625"}

let () =
  (* GidneyEkera2021/Semantic/Compilation/StochasticSuccess.lean states these
     counters of the 14.23-day listing and bounds their budget by 11.567. *)
  let ge_location = Yojson.Safe.from_string {|{
    "block_ns": 11690120614751341452, "qubit_ns_all": 8944370151575180036182,
    "block_rounds": 10874530804419853, "round_ns": 1075, "data_blocks": 9493,
    "opcode_counts": {"magic |T>": 90785625, "magic |CCZ>": 0, "magic |AutoCCZ>": 2714641288,
                      "magic |Y+>": 3263976709}}|} in
  let e = of_location ge2021 ge_location in
  require "GE chunks of other qubit-time" (Z.equal e.other_chunks (Z.of_string "538835899347883"));
  require "GE states" (Z.equal e.ccz_states (Z.of_int 2714641288) && Z.equal e.t_states (Z.of_int 90785625));
  let l = lambda ge2021 e in
  require "GE budget is ge_budget's" (l > 11.566 && l <= 11.567);
  (* The 6.65-day Gidney 2025 listing: the manuscript's 0.5509. *)
  let g25_location = Yojson.Safe.from_string {|{
    "block_ns": 244564436408297722, "qubit_ns_all": 293389717927092081860,
    "block_rounds": 225418910046124,
    "block_ns@YokedSurface2D_d11_w16_ws": 4022101602691228,
    "block_rounds@YokedSurface2D_d11_w16_ws": 1658598599048,
    "round_ns@YokedSurface2D_d11_w16_ws": 2425,
    "block_rounds@YokedSurface2D_d11_w16_ws.outer": 373222007,
    "block_ns@Surface": 240542334805606494, "block_rounds@Surface": 223760311447076,
    "round_ns@Surface": 1075,
    "opcode_counts": {"magic |T>": 10101, "magic |CCZ>": 11999380, "magic |AutoCCZ>": 797082926,
                      "magic |Y+>": 776748187}}|} in
  let l = lambda gidney2025 (of_location gidney2025 g25_location) in
  require "G25 budget" (abs_float (l -. 0.5509) < 0.0005);
  (* Cain-Xu's verdict of record with the |T> states its listing walks:
     cx_budget's 43,204. *)
  let l = lambda cainxu {cainxu_recorded_system with t_states=Z.of_int 25606545} in
  require "CX budget is cx_budget's" (l > 43203. && l <= 43204.);
  (* A per-code listing must name every code; a single-code listing may not. *)
  rejects "missing code" (fun () -> of_location gidney2025 ge_location);
  (* A schedule: 10 blocks for 1,000 ns at 100-ns rounds, 50 ns of ancilla. *)
  let e = of_schedule ~register:["Surface",10] ~round:(fun _ -> Q.of_int 100)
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
  (match json cainxu cainxu_recorded_system ~attempt_ns:(Q.of_int 1000) with
   | `Assoc xs ->
       let f k = match List.assoc k xs with `Float v -> v | _ -> nan in
       require "overflowing attempts" (f "expected_attempts_upper_bound" = infinity);
       let g = f "log10_expected_attempts_upper_bound" in
       require "their log10" (g > 18819. && g < 18820.)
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
  print_endline "shot count: VM location budgets reproduce the Lean stated inputs; certified words, schedule exposure and attempts passed"
