(* Pinnacle: a measurement and a Pauli frame placed on physical blocks. *)

open Formalrv_compile
module A = Surgery_algebra
module C = Pinnacle_code
open Pinnacle_pauli

let measurement ~name ~rounds t =
  check t;
  let unit_ = C.seed_measurement ~name ~rounds t.gadget in
  let checked_rows = C.check_seed_measurement ~rounds t.gadget unit_ in
  (unit_, checked_rows)

(* A supplied allocation binds distinct source-register cells to distinct
   logical labels of the packed GB blocks. This checks the allocation, not
   whether its codespace/state preparation is provided by the paper's engine. *)
type operand_placement = { register : Qppm_ast.preg; index : int; logical : int }

let literal_operand e =
  match Gexpr.fold (Gexpr.of_gexpr e) with
  | Gexpr.Lit n when n >= 0 -> n
  | _ -> invalid_arg "Pinnacle physical operation requires grounded natural operands"

let check_placement ~physical_base ~blocks ~placement family =
  if physical_base < 0 || blocks < 1 then invalid_arg "invalid Pinnacle physical allocation";
  let logical_width = Gexpr.checked_mul blocks family.Pinnacle.k in
  ignore (Gexpr.checked_add physical_base (Gexpr.checked_mul blocks family.n));
  let keys = List.map (fun p -> (p.register, p.index)) placement
  and labels = List.map (fun p -> p.logical) placement in
  if List.length keys <> List.length (List.sort_uniq compare keys) then
    invalid_arg "Pinnacle placement repeats a source register cell";
  if List.length labels <> List.length (List.sort_uniq compare labels) then
    invalid_arg "Pinnacle placement aliases distinct source register cells";
  if List.exists (fun p -> p.index < 0 || p.logical < 0 || p.logical >= logical_width) placement then
    invalid_arg "Pinnacle placement is outside its declared logical allocation"

let placed_logical placement (factor : Qppm_ast.pfactor) =
  if factor.sel <> None then invalid_arg "Pinnacle record-selected operand is not lowered";
  let index = literal_operand factor.qubit in
  match List.find_opt (fun p -> p.register = factor.reg && p.index = index) placement with
  | Some p -> p.logical
  | None -> invalid_arg "Pinnacle operand has no explicit placement"

(* Unused allocated blocks outside the measured interval are spectators.
   An inactive block strictly inside the interval is still refused by
   make_packed: cropping never invents a bridge across that gap. *)
let active_measurement ~physical_base family logical =
  let sites = List.map fst logical.Code.sites in
  if sites = [] then invalid_arg "Pinnacle identity measurement is not lowered";
  let first = List.fold_left min max_int sites / family.Pinnacle.k
  and last = List.fold_left max 0 sites / family.k in
  let local = { logical with sites = List.map (fun (q, p) -> (q - (first * family.k), p)) logical.sites } in
  (make_packed ~blocks:(last - first + 1) family local, physical_base + (first * family.n))

let relocate_measurement_idx ~physical_base ?destination unit_ =
  let open Sysc_ir in
  let q = function QD (Gexpr.Lit i) -> QD (Gexpr.fold (Gexpr.Add (physical_base, Gexpr.Lit i))) | x -> x in
  let rec relocate = function
    | Seq (a, b) -> Seq (relocate a, relocate b)
    | For (v, lo, hi, p) -> For (v, lo, hi, relocate p)
    | IDef ("pinnacle_result", _, _) when destination <> None -> Skip
    | Op (G1 (g, a)) -> Op (G1 (g, q a))
    | Op (G2 (g, a, b)) -> Op (G2 (g, q a, q b))
    | Op (Meas (b, a, d)) -> Op (Meas (b, q a, d))
    | Op (Frame (bs, sites)) -> Op (Frame (bs, List.map (fun (a, p) -> (q a, p)) sites))
    | Op (Parity (v, n, m, bs, (BI ("pinnacle_result", Gexpr.Lit 0, Gexpr.Lit 1) as d), bits)) ->
        Op (Parity (v, n, m, bs, Option.value ~default:d destination, bits))
    | (Skip | Def _ | IDef _ | Op (Decode _)) as p -> p
    | _ -> invalid_arg "unexpected operation in checked Pinnacle unit relocation"
  in
  { unit_ with ubody = relocate unit_.ubody }

let relocate_measurement ~physical_base ?destination unit_ =
  relocate_measurement_idx ~physical_base:(Gexpr.Lit physical_base) ?destination unit_

let measure_placed ~name ~rounds ~physical_base ~blocks ~placement ~destination family factors =
  check_placement ~physical_base ~blocks ~placement family;
  let logical =
    {
      Code.negative = false;
      sites =
        List.map
          (fun (factor : Qppm_ast.pfactor) -> (placed_logical placement factor, A.code_pauli factor.kind))
          factors;
    }
  in
  let t, physical_base = active_measurement ~physical_base family logical in
  let unit_, checked = measurement ~name ~rounds t in
  (t, relocate_measurement ~physical_base ~destination unit_, checked)

let lower_measp_placed ~name ~rounds ~physical_base ~blocks ~placement family ast =
  let factors, destination =
    match ast with
    | Qppm_ast.MeasP (factors, destination) -> (factors, destination)
    | _ -> invalid_arg "Pinnacle lower_measp requires an existing MeasP AST node"
  in
  let result_index = Gexpr.fold (Gexpr.of_gexpr destination.cidx) in
  (match result_index with
  | Gexpr.Lit n when n < 0 -> invalid_arg "negative Pinnacle source record index"
  | _ -> ());
  let t, unit_, checked =
    measure_placed ~name ~rounds ~physical_base ~blocks ~placement
      ~destination:(Sysc_ir.BS (destination.creg, result_index))
      family factors
  in
  (t, { unit_ with uformals = List.sort_uniq compare (Sysc_ir.expr_vars result_index) }, checked)

let physical_sites ~physical_base (op : Code.oper) =
  List.map (fun (q, p) -> (Sysc_ir.QD (Gexpr.Lit (physical_base + q)), Expand_operands.paxis_of p)) op.sites

(* Logical Pauli frames act on their declared normalizer representatives;
   distinct source register identities are resolved before physical expansion. *)
let lower_frame_placed ~physical_base ~blocks ~placement ~reads family factors =
  check_placement ~physical_base ~blocks ~placement family;
  let code = packed_code ~blocks family in
  let logical =
    {
      Code.negative = false;
      sites =
        List.map (fun (f : Qppm_ast.pfactor) -> (placed_logical placement f, A.code_pauli f.kind)) factors;
    }
  in
  let target = logical_target code logical in
  let op = oper_of_pauli code.n target in
  if not (List.for_all (Code.commutes op) code.stabs) then
    invalid_arg "Pinnacle physical frame leaves the parent codespace";
  Sysc_ir.Op (Sysc_ir.Frame (reads, physical_sites ~physical_base op))

(* A Y measurement followed by a conditional logical X resets only the
   selected encoded qubit. The complete logical centralizer check rules out
   changing any other encoded qubit; its prior state may be entangled. *)
let check_yplus_correction (code : Code.block) ~logical correction =
  if logical < 0 || logical >= code.k then invalid_arg "Pinnacle Y preparation logical index";
  let y = logical_target code (Code.uniform Code.PY [ logical ]) in
  let x = A.of_oper code.n correction in
  if A.commute x y then invalid_arg "Pinnacle Y preparation correction does not flip its outcome";
  if not (List.for_all (Code.commutes correction) code.stabs) then
    invalid_arg "Pinnacle Y preparation correction changes the codespace";
  List.iteri
    (fun j row ->
      if j <> logical && not (Code.commutes correction row) then
        invalid_arg "Pinnacle Y preparation correction changes a spectator")
    code.log_x;
  List.iteri
    (fun j row ->
      if j <> logical && not (Code.commutes correction row) then
        invalid_arg "Pinnacle Y preparation correction changes a spectator")
    code.log_z

let lower_yplus_placed ~name ~rounds ~physical_base ~blocks ~placement family ast =
  let index =
    match ast with
    | Qppm_ast.PrepMagic (Qppm_ast.YPlus, e) -> e
    | _ -> invalid_arg "Pinnacle Y preparation requires the existing PrepMagic(YPlus) node"
  in
  check_placement ~physical_base ~blocks ~placement family;
  let logical =
    placed_logical placement { Qppm_ast.qubit = index; kind = Qppm_ast.Y; reg = Qppm_ast.Anc; sel = None }
  in
  let t, physical_base = active_measurement ~physical_base family (Code.uniform Code.PY [ logical ]) in
  let local = logical mod family.Pinnacle.k in
  let correction = List.nth t.gadget.code.log_x local in
  check_yplus_correction t.gadget.code ~logical:local correction;
  let unit_, checked = measurement ~name ~rounds t in
  let unit_ = relocate_measurement ~physical_base unit_ in
  let open Sysc_ir in
  let frame =
    Op
      (Frame ([ BI ("pinnacle_result", Gexpr.Lit 0, Gexpr.Lit 1) ], physical_sites ~physical_base correction))
  in
  (t, { unit_ with ubody = seq unit_.ubody frame }, checked)
