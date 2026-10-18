(* Expected attempts at every layer of the hierarchy.

   Every paper program prints its shot obligation in the noise block of its
   .qppm (compiler/lib/prog_to_qppm/noise_count.ml, [fault_lines]):
       shots : E[N] <= 1 / (exp(-Λ) * b),   Λ >= Σ q/(1-q) over the run's locations,
   b the source event's bound less the synthesis budget. Lean proves the line
   for every realisation with location budget Λ
   (Semantic/Compilation/StochasticSuccess.lean, [expected_runs_printed]).
   A .qppm has no time: its idle count N_I is the volume V of a schedule. Each
   layer's schedule therefore gives its own Λ and its own expected attempts.

   Λ is evaluated at each paper's published rates, the stated inputs of its
   StochasticSuccess.lean, from:
   - a .qppm: its printed counts N_L and N_T at the point, by the leaf rule
     that prints them ([Noise_count.leaf]; a synthesis request charges
     synthBits[d] and tSynth[d]), the CCZ-type states apart from the |T>
     states because their rates differ;
   - a .qec: the states its statements request (each rotation its rmagic
     |T> states) and its |Y+> preparations;
   - a schedule: every block of the register for the attempt, at its code's
     round, and the time its logical ancillas live;
   - a System listing: its VM location block (block-rounds per code, the
     other allocated qubit-time in chunks of one block-round, and the states
     it requested).
   Physical surgery regions and factory workspace are charged only at the
   System layer, where the VM counts them; logical measurements are charged
   separately only at the PPM layer (N_L), as the .qppm prints them, and are
   inside the block-rounds elsewhere. Λ is exact; the success bound and the
   expected attempts are its exponential, in floating point. *)

open Formalrv_compile

let fail s = invalid_arg ("shot count: " ^ s)

type code_rate = { per_round : Q.t; block_qubits : int }

type rates = {
  paper : string;
  codes : (string * code_rate) list;
  chunk : string;          (* the code whose block-round is one chunk of other qubit-time *)
  measurement : Q.t;       (* one logical measurement or |Y+> preparation (pL) *)
  ccz : Q.t; t : Q.t;
  bound : Q.t;             (* b at the point *)
  event : string;
  source : string;
}

let q s = Q.of_string s

(* GidneyEkera2021/Semantic/Compilation/StochasticSuccess.lean, ge_budget and ge_value. *)
let ge2021 = {
  paper="ge2021";
  codes=["Surface",{per_round=q "1/1000000000000000";block_qubits=729}];
  chunk="Surface";
  measurement=q "27/1000000000000000";
  ccz=q "544/10000000000000"; t=q "544/10000000000000";
  bound=q "9897/10000";
  event="one recovery: ehRecoverable on the measured exponent registers";
  source="FormalRV/Audit/GidneyEkera2021/Semantic/Compilation/StochasticSuccess.lean (geRate*, ge_value)"}

(* Gidney2025/Semantic/Compilation/StochasticSuccess.lean, g25_budget and g25_value. *)
let gidney2025 = {
  paper="gidney2025";
  codes=["Surface",{per_round=q "1/1000000000000000";block_qubits=625};
         "YokedSurface2D_d11_w16_ws",{per_round=q "194/1000000000000000";block_qubits=34969}];
  chunk="Surface";
  measurement=q "25/1000000000000000";
  ccz=q "1/1000000000000"; t=q "1/10000000";
  bound=q "1249999/10000000";
  event="one useful pair: ehGoodPair with a nonzero exponent register (the paper recovers from nine)";
  source="FormalRV/Audit/Gidney2025/Semantic/Compilation/StochasticSuccess.lean (g25Rate*, g25_value)"}

(* CainXu2026/Semantic/Compilation/StochasticSuccess.lean, cx_budget. *)
let cainxu = {
  paper="cainxu";
  codes=["LP24",{per_round=q "1/100000000000";block_qubits=5278}];
  chunk="LP24";
  measurement=q "14/100000000000";
  ccz=q "112/1000000000000"; t=q "2/1000000";
  bound=q "9897/10000";
  event="one recovery: ehRecoverable on the measured exponent registers";
  source="FormalRV/Audit/CainXu2026/Semantic/Compilation/StochasticSuccess.lean (cxRate*, cx_budget)"}

let of_paper = function
  | "ge2021" -> ge2021 | "gidney2025" -> gidney2025 | "cainxu" -> cainxu
  | p -> fail ("no published rates for " ^ p)

let code_rate r code = match List.assoc_opt code r.codes with
  | Some c -> c | None -> fail (r.paper ^ ": no published rate for code " ^ code)

type exposure = {
  block_rounds : (string * Z.t) list;
  other_chunks : Z.t;
  measurements : Z.t;
  ccz_states : Z.t; t_states : Z.t;
}

(* (label, count, rate) for every kind of location. *)
let terms r e =
  List.map (fun (code,n) -> "block-rounds " ^ code,n,(code_rate r code).per_round) e.block_rounds
  @ ["other qubit-time",e.other_chunks,(code_rate r r.chunk).per_round;
     "logical measurements and |Y+>",e.measurements,r.measurement;
     "CCZ-type states",e.ccz_states,r.ccz;
     "|T> states",e.t_states,r.t]

(* Λ = Σ n·q/(1-q), exactly. *)
let budget r e =
  List.fold_left (fun acc (_,n,rate) ->
    Q.add acc (Q.mul (Q.of_bigint n) (Q.div rate (Q.sub Q.one rate)))) Q.zero (terms r e)

let quantity = Gap_attribution.quantity

let json r e ~attempt_ns =
  let lambda = budget r e in
  let success = exp (-. Q.to_float lambda) *. Q.to_float r.bound in
  let attempts = 1. /. success in
  (* (Λ - ln b)/ln 10, finite where the bound itself overflows a float. *)
  let log10_attempts = (Q.to_float lambda -. log (Q.to_float r.bound)) /. log 10. in
  let hours ns = Q.to_float ns /. 3.6e12 in
  `Assoc [
    "attempt",quantity attempt_ns;
    "event",`String r.event;
    "locations",`List (List.map (fun (label,n,rate) -> `Assoc [
      "kind",`String label;"count",`String (Z.to_string n);"rate",`String (Q.to_string rate);
      "budget",`Float (Q.to_float (Q.mul (Q.of_bigint n) (Q.div rate (Q.sub Q.one rate))))]) (terms r e));
    "lambda",`Assoc ["exact",`String (Q.to_string lambda);"value",`Float (Q.to_float lambda)];
    "noiseless_bound",`String (Q.to_string r.bound);
    "success_lower_bound",`Float success;
    "expected_attempts_upper_bound",`Float attempts;
    "log10_expected_attempts_upper_bound",`Float log10_attempts;
    "expected_time_upper_bound_hours",`Float (hours attempt_ns *. attempts);
    "log10_expected_time_upper_bound_hours",`Float (log10 (hours attempt_ns) +. log10_attempts);
    "rates",`String r.source]

(* ---- counts ------------------------------------------------------------- *)

let total work tag = Option.value ~default:Z.zero (List.assoc_opt tag work)
let counted tag count = {Layer_walk.tag;count}

(* The printed counts of a .qppm at the point: N_L and N_T by the leaf rule
   that prints them, and the CCZ-type part of N_T. *)
let printed_counts ~point ~arrays ~unknown_tables (file : Qppm_ast.qppm_file) =
  let leaf (p : Qppm_ast.ast) = match p with
    | Qppm_ast.PpmRot r -> [counted "N_L" (Gexpr.Arr ("synthBits",r.pexp));
                            counted "N_T" (Gexpr.Arr ("tSynth",r.pexp))]
    | Gate _ | Rot _ | FrameC _ -> fail "a circuit leaf has no printed count"
    | PrepMagic ((CczState | AutoCczState),_) ->
        [counted "N_L" (Gexpr.Lit 0);counted "N_T" (Gexpr.Lit 1);counted "CCZ" (Gexpr.Lit 1)]
    | p -> [counted "N_L" (Gexpr.Lit (Noise_count.leaf Noise_count.L p));
            counted "N_T" (Gexpr.Lit (Noise_count.leaf Noise_count.T p))] in
  let profile = {Layer_walk.name="printed noise counts";
    prices=["N_L",Q.zero;"N_T",Q.zero;"CCZ",Q.zero];
    ppm_leaf=leaf;qec_leaf=(fun _ _ _ -> fail "a .qppm has no QEC statement")} in
  let work=(Layer_walk.run_ppm ~trip_limit:200_000_000 ~unknown_tables ~point ~arrays ~profile file).totals.work in
  let n_l=total work "N_L" and n_t=total work "N_T" and ccz=total work "CCZ" in
  if Z.lt n_t ccz then fail "CCZ-type states exceed N_T";
  `Assoc ["N_L",`String (Z.to_string n_l);"N_T",`String (Z.to_string n_t);
          "CCZ_type",`String (Z.to_string ccz)],
  (n_l,ccz,Z.sub n_t ccz)

(* The states a .qec requests at the point: CCZ-type, |T> (each rotation its
   rmagic) and |Y+> preparations. *)
let qec_counts ~point ~arrays ~unknown_tables (file : Qec_ast.qec_file) =
  let leaf _codes _formals (s : Qec_ast.stmt) = match s with
    | Qec_ast.Magic ((MCczState | MAutoCczState),n,_) -> [counted "CCZ" n]
    | Magic (MTState,n,_) -> [counted "T" n]
    | PpmRot r -> [counted "T" r.rmagic]
    | PrepState (PSYPlus,_) -> [counted "Y" (Gexpr.Lit 1)]
    | _ -> [] in
  let profile = {Layer_walk.name="requested states";prices=["CCZ",Q.zero;"T",Q.zero;"Y",Q.zero];
    ppm_leaf=(fun _ -> fail "a .qec has no PPM leaf");qec_leaf=leaf} in
  let work=(Layer_walk.run_qec ~trip_limit:200_000_000 ~unknown_tables ~point ~arrays ~profile file).totals.work in
  let ccz=total work "CCZ" and t=total work "T" and y=total work "Y" in
  `Assoc ["CCZ_type",`String (Z.to_string ccz);"T",`String (Z.to_string t);"Y_plus",`String (Z.to_string y)],
  (y,ccz,t)

(* The register: every block of every family but LogicalAncilla, by code. *)
let register ~point (file : Qec_ast.qec_file) =
  let env=List.map (fun (k,v) -> k,Source_events.Known (Source_events.const v)) point in
  List.fold_left (fun acc (f : Qec_ast.formal) -> match f with
    | FFam (code,size,name) when name<>"LogicalAncilla" ->
        let n=(Source_events.symbolic ~arrays:(fun _ _ -> None) ~unknown:[] env size).base in
        let prev=Option.value ~default:0 (List.assoc_opt code acc) in
        (code,prev+n) :: List.remove_assoc code acc
    | _ -> acc) [] file.prog_formals |> List.rev

let ancilla_code (file : Qec_ast.qec_file) =
  match List.find_map (function Qec_ast.FFam (code,_,"LogicalAncilla") -> Some code | _ -> None)
    file.prog_formals with Some c -> c | None -> fail "no LogicalAncilla family"

(* The |T> items of the certified word a rotation request of depth e walks
   (Rotation_synthesis.word, the words the System compiler's tables hold):
   its pi/8 items, code mod 8 in {6,7}. *)
let word_t_items e neg =
  Array.fold_left (fun n c -> if (c mod 8)/2=3 then n+1 else n) 0 (Rotation_synthesis.word e neg)

(* The inputs with each tSynth[e] the |T> items of the certified word of
   depth e. A listing walks that word for a rotation of depth e whatever the
   inputs declare (Sysc_expand.walk_units registers the words' own tables);
   both signs hold the same items (checked), and a depth outside
   1..max_depth has the empty word. *)
let word_arrays arrays name e =
  if name<>"tSynth" then arrays name e else begin
    let n=word_t_items e false in
    if word_t_items e true<>n then
      fail (Printf.sprintf "the two words of depth %d hold different pi/8 items" e);
    Some n end

(* Whether every declared tSynth[e] is its word's count, so that a listing
   requests exactly the |T> states its .qec requests. *)
let tsynth_is_words ~arrays =
  List.for_all (fun e -> arrays "tSynth" e=word_arrays arrays "tSynth" e)
    (List.init Rotation_synthesis.max_depth (fun i -> i+1))

(* The |T> states a listing compiled from [file] walks. *)
let listing_t_states ~point ~arrays ~unknown_tables file =
  let _,(_,_,t)=qec_counts ~point ~arrays:(word_arrays arrays) ~unknown_tables file in t

(* ---- exposures ---------------------------------------------------------- *)

let ceil_q x = Z.cdiv (Q.num x) (Q.den x)

(* A schedule of one attempt: the register for the attempt at each code's
   round, the live logical ancillas on their code, and the states counted for
   the layer. *)
let of_schedule ~register ~round ~attempt_ns ~ancilla_ns ~ancilla_code ~measurements ~ccz ~t =
  let rounds code blocks extra =
    ceil_q (Q.div (Q.add (Q.mul (Q.of_int blocks) attempt_ns) extra) (round code)) in
  let codes=List.sort_uniq compare (ancilla_code :: List.map fst register) in
  {block_rounds=List.map (fun code ->
     let blocks=Option.value ~default:0 (List.assoc_opt code register) in
     code,rounds code blocks (if code=ancilla_code then ancilla_ns else Q.zero)) codes;
   other_chunks=Z.zero;measurements;ccz_states=ccz;t_states=t}

let big (j : Yojson.Safe.t) = match j with
  | `Int n -> Z.of_int n | `Intlit s -> Z.of_string s
  | `String s -> Z.of_string s
  | _ -> fail "location counter is not an integer"

(* A System listing's VM location block. A single-code listing reports its
   counters without the @CODE suffix; a yoked code's outer rounds are rounds
   of that code too. *)
let of_location r (loc : Yojson.Safe.t) =
  let field k = match Yojson.Safe.Util.member k loc with `Null -> None | v -> Some (big v) in
  let single=List.length r.codes=1 in
  let per name code = match field (name ^ "@" ^ code) with
    | Some v -> v
    | None when single -> (match field name with Some v -> v | None -> fail ("location has no " ^ name))
    | None -> fail ("location has no " ^ name ^ "@" ^ code) in
  let block_rounds=List.map (fun (code,_) ->
    let outer=Option.value ~default:Z.zero (field ("block_rounds@" ^ code ^ ".outer")) in
    code,Z.add (per "block_rounds" code) outer) r.codes in
  let block_qubit_ns=List.fold_left (fun acc (code,c) ->
    Z.add acc (Z.mul (Z.of_int c.block_qubits) (per "block_ns" code))) Z.zero r.codes in
  let all=match field "qubit_ns_all" with Some v -> v | None -> fail "location has no qubit_ns_all" in
  let other=Z.sub all block_qubit_ns in
  if Z.sign other < 0 then fail "blocks hold more qubit-time than the listing";
  let chunk=Z.mul (Z.of_int (code_rate r r.chunk).block_qubits) (per "round_ns" r.chunk) in
  let ops=Yojson.Safe.Util.member "opcode_counts" loc in
  let op k = match Yojson.Safe.Util.member k ops with `Null -> Z.zero | v -> big v in
  let y=if Z.sign (op "magic |Y+>") > 0 then op "magic |Y+>" else op "S" in
  {block_rounds;other_chunks=Z.cdiv other chunk;measurements=y;
   ccz_states=Z.add (op "magic |CCZ>") (op "magic |AutoCCZ>");t_states=op "magic |T>"}

(* The exposure of Cain-Xu's whole-program verdict of record (listing
   d6405bac, RESOURCE_VALIDATED on 2026-10-13; CainXu2026/Resource/System/README.md).
   Its VM report is not retained: these are its location counts as cx_budget
   states them (CainXu2026/Semantic/Compilation/StochasticSuccess.lean): LP24
   block-rounds, the other allocated qubit-time in chunks of one block-round,
   the |Y+> preparations (the VM's S count), CCZ-type states and the VM's
   |T> count. *)
let cainxu_recorded_system = {
  block_rounds=["LP24",Z.of_string "4302573548813681"];
  other_chunks=Z.of_string "12420872129873";
  measurements=Z.of_string "4897813081";
  ccz_states=Z.of_string "11078678128";
  t_states=Z.of_string "90785625"}

(* A VM-validated listing's exposure, with [t] its |T> states, those of the
   certified words it walks (listing_t_states); the VM's own count bounds each
   word by its length. *)
let executed_json r ~arrays ~t ~attempt_ns e =
  match json r ~attempt_ns {e with t_states=t} with
  | `Assoc xs -> `Assoc (xs @ ["vm_t_states_upper_bound",`String (Z.to_string e.t_states);
      "declared_tsynth_is_words",`Bool (tsynth_is_words ~arrays);
      "t_states_note",`String "the listing walks the certified word of each rotation's depth, so its |T> states are the words' pi/8 items (the .qec's requests when its declared tSynth is the words'); the VM's count bounds each word by its length"])
  | j -> j

(* A VM-validated listing: its location block. *)
let listing_json r ~arrays ~t ~attempt_ns loc = executed_json r ~arrays ~t ~attempt_ns (of_location r loc)
