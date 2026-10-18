(* Paper contracts for full-artifact abstraction peeling. The papers do not
   specify a price for every IR primitive. Those completions are explicit below;
   none is a new machine-admission rule. Factory demand is counted separately
   from dependency span, so a caller must not add it to an already pipelined
   operation price. *)
open Formalrv_compile
open Gexpr
open Layer_walk

type paper = GE2021 | Gidney2025
type completion = {
  readout_cycles : int;
  prepare_in_surgery_periods : int;
}
type contract = {
  id : string;
  profile : Layer_walk.profile;
  ccz_interval_ns : Q.t;
  notes : string list;
  source_refs : string list;
}

let one tag = {tag;count=Lit 1}
let count tag count = {tag;count}
let refusal s = raise (Layer_walk.Refused ("paper contract: " ^ s))
let distance = function GE2021 -> 27 | Gidney2025 -> 25
let paper_id = function GE2021 -> "ge2021" | Gidney2025 -> "gidney2025"

let prices paper completion =
  let surgery = 1000 * distance paper in
  ["joint_ppm", Q.of_int surgery;
   "logical_readout", Q.of_int (1000 * completion.readout_cycles);
   "feedback", Q.of_int 10000;
   "stabilizer_preparation", Q.of_int (surgery * completion.prepare_in_surgery_periods);
   "physical_preparation", Q.of_int (1000 * completion.prepare_in_surgery_periods);
   "physical_prepared_qubits", Q.zero;
   "qec_round", Q.of_int 1000;
   "qec_preparation_round", Q.of_int (1000 * completion.prepare_in_surgery_periods);
   "ccz", Q.zero; "autoccz", Q.zero; "t_state", Q.zero;
   "frame", Q.zero; "parity", Q.zero; "source_store", Q.zero; "guard_read", Q.zero;
   "syndrome_bits", Q.zero; "decoded_bits", Q.zero;
   "logical_requests", Q.zero; "extraction_events", Q.zero;
   "allocation", Q.zero; "merge_descriptor", Q.zero;
   "split_descriptor", Q.zero; "release", Q.zero;
   "program_addition", Q.of_int 2000000;
   "program_lookup", Q.of_int 2000000;
   "program_phaseup", Q.of_int 1000000;
   "program_carry_step", Q.of_int 10000;
   "program_lookup_step", Q.make (Z.of_int (1000 * distance paper)) (Z.of_int 2)]

let ppm_basic = function
  | Qppm_ast.MeasP ([], _) -> []
  | MeasP ([_], _) | Meas _ -> [one "logical_readout";one "feedback"]
  | MeasP _ -> [one "joint_ppm";one "feedback"]
  | PrepMagic (TState, _) -> [one "t_state"]
  | PrepMagic (CczState, _) -> [one "ccz"]
  | PrepMagic (AutoCczState, _) -> [one "autoccz"]
  | PrepMagic (YPlus, _) -> [one "stabilizer_preparation"]
  | Cond _ | CondNot _ -> [one "guard_read"]
  | FrameP _ | FrameC _ -> [one "frame"]
  | ParityC _ -> [one "parity"]
  | PpmRot _ -> refusal "nested opaque rotation in a certified synthesis word"
  | Gate _ | Rot _ -> refusal "unlowered circuit primitive at the PPM boundary"
  | Nop | App _ | ForRange _ | ForRangeH _ | ForRangeDown _ | Ite _
  | Embed _ | Call _ -> refusal "structural PPM node passed as a primitive"

(* Reuse both the certified synthesis data and the shared artifact walker.
   The fragment contains only depth-1/2/3 rotations; it cannot recurse into an
   opaque request. Addresses are irrelevant to these primitive prices. *)
let synthesis_cache = Hashtbl.create 16

let synthesis_features paper completion neg axis =
  let key=paper,completion,neg,List.map (fun (f:Qppm_ast.pfactor) -> f.kind) axis in
  match Hashtbl.find_opt synthesis_cache key with
  | Some values -> values
  | None ->
  let profile = {name="certified-word-feature-counts"; prices=prices paper completion;
    ppm_leaf=ppm_basic; qec_leaf=(fun _ _ _ -> refusal "QEC in PPM fragment")} in
  let values=Array.init 33 (fun depth ->
    let rots = Rotation_synthesis.block_rots depth neg axis in
    let body,_,_ = Ppmc.rots_to_ppm_from (Lit 0) (Lit 0) rots in
    let file = {Qppm_ast.empty_file with prog_body=Some body} in
    (Layer_walk.run_ppm ~point:[] ~arrays:(fun _ _ -> None) ~profile file).totals.work) in
  Hashtbl.add synthesis_cache key values; values

let feature_expression exponent values tag =
  let rec at d =
    if d=Array.length values then Lit 0 else
    let value = Option.value ~default:Z.zero (List.assoc_opt tag values.(d)) in
    IfLt (exponent, Lit (d+1), Lit (Z.to_int value), at (d+1)) in
  at 0

let synthesis_charges paper completion neg axis exponent =
  if axis=[] then [] else
  let values = synthesis_features paper completion neg axis in
  let tags = Array.to_list values |> List.concat_map (List.map fst)
    |> List.sort_uniq String.compare in
  List.map (fun tag -> count tag (feature_expression exponent values tag)) tags

let code_of_family _paper codes formals family =
  let name = List.find_map (function
    | Qec_ast.FFam (ty,_,f) when f=family -> Some ty | _ -> None) formals in
  match name with
  | Some name -> (match List.find_opt (fun (c:Code.block) -> c.name=name) codes with
      | Some c -> c | None -> refusal ("undeclared code " ^ name))
  | None -> refusal ("no declared code for family " ^ family)

let qec_leaf paper completion codes formals = function
  | Qec_ast.Extract (rounds, site) ->
      one "extraction_events" :: count "qec_round" rounds :: (match site with None -> [] | Some s ->
        [count "syndrome_bits" (Sub(s.edst.hi,s.edst.lo))])
  | ExtractSurgery (_,rounds,_,dst) ->
      [one "extraction_events";count "qec_round" rounds; count "syndrome_bits" (Sub(dst.hi,dst.lo))]
  | Decode (_, band) -> one "feedback" :: (match band with None -> [] | Some (_,b) ->
      [count "decoded_bits" (Sub(b.hi,b.lo))])
  | Magic (MTState,n,_) -> [count "t_state" n]
  | Magic (MCczState,n,_) -> [count "ccz" n]
  | Magic (MAutoCczState,n,_) -> [count "autoccz" n]
  | PrepState (_,dest) ->
      let family = match dest with PFresh _ -> "LogicalAncilla" | PLogical f -> f.lfam in
      let code=code_of_family paper codes formals family in
      [count "qec_preparation_round" (Lit (Code.rounds code))]
  | MeasLogical _ -> [one "logical_readout"]
  | PpmRot r ->
      let axis=List.map (fun (f:Qec_ast.lfactor) ->
        {Qppm_ast.qubit=f.patch; kind=f.lkind; reg=Qppm_ast.Q; sel=None}) r.raxis in
      synthesis_charges paper completion r.rneg axis r.rexp
      |> List.concat_map (fun c -> match c.tag with
          | "joint_ppm" -> [count "qec_round" (Mul(r.rrounds,c.count));
              count "logical_requests" c.count;count "extraction_events" c.count;
              (* PPM features have one logical-result readiness period. The
                 generated QEC item separately decodes syndrome and outcome,
                 and prepares the physical measurement helper once. *)
              count "feedback" c.count;count "physical_preparation" c.count]
          | "stabilizer_preparation" ->
              [count "qec_preparation_round" (Mul(r.rrounds,c.count))]
          | _ -> [c])
  | Alloc _ | Request _ -> [one "allocation"]
  | PrepPlus b -> [one "physical_preparation";
      count "physical_prepared_qubits" (Sub(b.hi,b.lo))]
  | MergeOp (_,Some _) | MergeBatch (_,Some _) | Surgery _ ->
      [one "merge_descriptor";one "logical_requests"]
  | MergeOp (_,None) | MergeBatch (_,None) | CondMerge _ ->
      refusal "legacy merge without an explicit resource descriptor"
  | Split _ | SplitSurgery _ -> [one "split_descriptor"]
  | Frame _ | CondFrame _ -> [one "frame"]
  | ParityRec _ -> [one "parity"]
  | StoreSrc _ -> [one "source_store"]
  | Release -> [one "release"]
  | Transversal _ -> [one "transversal_gate"]

let make ?(completion={readout_cycles=1;prepare_in_surgery_periods=0}) paper =
  if completion.readout_cycles<0 || completion.prepare_in_surgery_periods<0 then
    invalid_arg "nonnegative primitive-completion prices required";
  let ppm_leaf = function
    | Qppm_ast.PpmRot r ->
        synthesis_charges paper completion r.pneg r.paxis r.pexp
    | leaf -> ppm_basic leaf in
  let id=Printf.sprintf "%s-readout%d-prep%d" (paper_id paper)
    completion.readout_cycles completion.prepare_in_surgery_periods in
  {id; profile={name=id;prices=prices paper completion;ppm_leaf;
      qec_leaf=qec_leaf paper completion};
   ccz_interval_ns=(match paper with
      | GE2021 -> Q.make (Z.of_int 135000) (Z.of_int 28)
      | Gidney2025 -> Q.of_int 25000);
   notes=[
     "Generic primitive completion: a joint PPM takes d code cycles and a destructive read takes the declared readout_cycles. Each PPM measurement additionally waits one 10us result-readiness period, exactly once per outcome; later guards reading that result are free. This synchronous completion is not an inferred reaction critical path of the paper's pipelined circuit.";
     "Only declared parallel loops overlap. Serial primitive composition is not the authors' optimized adder/lookup pipeline.";
     "QEC extraction pays its printed rounds once. Merge/split descriptors are free because extraction supplies their duration; each explicit decode pays one reaction period, with no finite bandwidth or queue.";
     "Stabilizer preparations use the explicit prepare_in_surgery_periods completion at both cutoffs; default zero means ideal available stabilizer states, not a proved encoder schedule.";
     "A QEC PrepPlus is a physical ancilla-band preparation, priced at one parallel physical cycle only in the preparation sensitivity; it is not an encoded stabilizer-state preparation.";
     "CCZ and AutoCCZ demand are separate zero-span work tags. max(dependency span, aggregate factory demand) is an ideal-overlap demand bound, not an exact reservoir schedule or a resource-admission verdict.";
     "T-state demand is counted. The papers provide no standalone T-supply schedule for these synthesized words; ideal T supply is a stated completion.";
     "Rotation requests use the existing certified Clifford+T words and PPM templates. The existing synthesis policy truncates exponents outside 1..32.";
     "Synthesis work follows the actual certified word at each depth. VM location counters instead take opcode-wise maxima over unresolved case alternatives; their T-state upper counts need not equal these selected-word counts.";
     "Runtime guards are reserved as taken; unknown table-dependent alternatives use the shared walker's conservative envelope.";
     (match paper with
      | GE2021 -> "GE: d=27, 1us cycle, 10us reaction. Each factory has 135us cadence; 28 factories are the two-piece author layout. The 13.5us double-access lookup cadence is used only by Program lookup contracts, never indiscriminately for PPMs. The current source adder has 2n carry steps, versus the paper estimator's approximate 2n-1. Program unlookup uses 2^floor(w/2)+2^ceil(w/2) steps, the integer completion of its approximate 2sqrt(2^w) estimate."
      | Gidney2025 -> "G25: d=25, 1us cycle, 10us reaction; six factories each 150us per CCZ give 25us aggregate cadence. Program lookup pricing covers both lookupPP calls and the same prepared-product Tanf fanout grids written inline in gLoop1/gLoop3Step; the surrounding preparation/release primitives are free at this macro cutoff. Cold-code rounds are read from the selected QEC artifact rather than replaced with hot-code distance.")];
   source_refs=(match paper with
     | GE2021 -> ["Library/1905.09749/source/main.tex:74-78,799-820,869-875";
         "Library/1905.09749/source/anc/estimate_costs.py:197-242,291-310"]
     | Gidney2025 -> ["Library/2505.15917/source/main.tex:91,1185-1215"])}

let ge2021 = make GE2021
let gidney2025 = make Gidney2025

(* Controlled comparison on one already optimized artifact. This projects the
   QEC protocol to its logical request interface; it does not claim that the raw
   .qppm text independently contains the subsequent fusion/pipeline decisions.
   Every statement is still admitted by the base profile before its charges are
   transformed. Only the two duration-owning interfaces change: a merge becomes
   one d-cycle request, and its exposed extraction rounds become zero-span work.
   Explicit Decode owns readiness at both cuts, so no feedback is added here. *)
let logical_projection contract =
  let qec_leaf codes formals statement =
    let base=contract.profile.qec_leaf codes formals statement in
    match statement with
    | Qec_ast.MergeOp(_,Some _) | MergeBatch(_,Some _) | Surgery _ ->
        one "joint_ppm" :: base
    | Extract _ | ExtractSurgery _ ->
        List.map(fun c->if c.tag="qec_round" then
          {c with tag="projected_extraction_rounds"} else c)base
    | PpmRot r ->
        (* Opaque rotations use the base profile's exact certified-word features.
           Its QEC round charge is exactly rounds * logical measurement count. *)
        List.concat_map(fun c->if c.tag<>"qec_round" then [c] else
          match c.count with
          | Mul(rounds,n) when rounds=r.rrounds ->
              [count "joint_ppm" n;
               count "projected_extraction_rounds" c.count]
          | _ -> refusal "opaque rotation lacks factored logical-request count")base
    | Alloc _ | Request _ | PrepPlus _ | PrepState _ | MeasLogical _ | Magic _
    | Decode _ | Split _ | SplitSurgery _ | Frame _ | CondFrame _ | ParityRec _
    | StoreSrc _ | Release | Transversal _ -> base
    | MergeOp(_,None) | MergeBatch(_,None) | CondMerge _ ->
        refusal "legacy merge has no logical request projection" in
  let id=contract.id^"-logical-projection" in
  {contract with id;
    profile={contract.profile with name=id;qec_leaf;
      prices=("projected_extraction_rounds",Q.zero)::contract.profile.prices};
    notes=contract.notes @
      ["Controlled logical projection of the optimized QEC protocol: each explicit merge/batch/surgery request pays one generic d-cycle logical measurement; exposed extraction rounds retain work counts but have zero span. This is a projection of the optimized protocol, not independent blind evaluation of the raw PPM artifact.";
       "The logical projection and concrete QEC evaluation use the same artifact, branches, fusion, pipeline loops and explicit author parallel overrides. Decode, readout, preparation and magic-state charges are unchanged; no additional feedback is charged on a merge.";
       "A batch/surgery request is one simultaneous logical request regardless of its number of products; that grouping is inherited from the same optimized artifact. Request counts and extraction-event counts are recorded separately. No system clocks, bandwidth limits or resource queues enter either contract."]}

(* Re-evaluate the same parsed artifact after changing only named primitive
   prices. Counts, guard policy, and declared parallelism stay fixed. A parallel
   critical path may change, so totals must be recomputed by Layer_walk rather
   than obtained by multiplying a global count by a price difference. *)
let reprice ~id ~changes contract =
  List.iter (fun (tag,value) ->
    if not (List.mem_assoc tag contract.profile.prices) then
      invalid_arg ("unknown primitive price: " ^ tag);
    if Q.lt value Q.zero then invalid_arg ("negative primitive price: " ^ tag)) changes;
  let prices=List.map (fun (tag,value) -> tag,
    Option.value ~default:value (List.assoc_opt tag changes)) contract.profile.prices in
  let explanation="Named primitive-price substitution: " ^
    String.concat ", " (List.map (fun (tag,value) -> tag ^ "=" ^ Q.to_string value ^ "ns") changes) in
  {contract with id;profile={contract.profile with name=id;prices};
    notes=contract.notes@[explanation]}

let program_macro paper name args =
  let name=Prog.callee_of name in
  let arg n = try List.nth args n with Failure _ -> refusal ("macro arity: " ^ name) in
  match paper,name with
  | Gidney2025,"lookupPP" -> Some [one "program_lookup"]
  | Gidney2025,("gidneyAddNoCarry" | "gidneyAddMeasured" | "gidneyCompare") ->
      Some [one "program_addition"]
  | GE2021,"relocAdder" -> Some [count "program_carry_step" (Mul(Lit 2,arg 0))]
  | GE2021,"unaryQROMSegCoh" ->
      Some [count "program_lookup_step" (Sub(Pow(Lit 2,arg 0),Lit 1))]
  | GE2021,"ge2021Unlookup" ->
      let w=arg 5 in let lo=Div(w,Lit 2) in
      Some [count "program_lookup_step" (Add(Pow(Lit 2,lo),Pow(Lit 2,Sub(w,lo))))]
  | _ -> None

let program_node paper = function
  | Prog.CForRange ("S",Lit 0,_,Prog.CForRange ("jOut",Lit 0,_,
      Prog.CIte (predicate,Prog.CCXg _,Prog.CSkip)))
      when paper=Gidney2025 && Layer_walk.unknown_predicate ["Tanf"] predicate ->
      (* The authored gLoop1 and gLoop3Step inline lookupPP's prepared-product
         fanout grid. Its surrounding power-product/release work is otherwise
         free at this macro cutoff, exactly as for the named lookupPP contract.
         lookupPP itself is intercepted at the call, so it is not counted twice. *)
      Some [one "program_lookup"]
  | Prog.CForRange ("mL",Lit 0,_,Prog.CForRange ("mH",Lit 0,_,Prog.CCifPar _))
      when paper=Gidney2025 -> Some [one "program_phaseup"]
  | _ -> None

let macro_with_controls paper ~controls name args =
  match program_macro paper name args with
  | Some _ when controls<>0 ->
      refusal ("author macro has no additional quantum-control contract: " ^ name)
  | result -> result

let ge_macro = macro_with_controls GE2021
let g25_macro = macro_with_controls Gidney2025
let ge_node = program_node GE2021
let g25_node = program_node Gidney2025
