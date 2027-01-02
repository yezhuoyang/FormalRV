(* R1, one statement of any kind: the rows of the rule table. *)

open Gexpr
open Qppm_ast
open Qec_ast
open Lowering_context
open Operand_lowering
open Measurement_lowering
open Gadget_table

(* A statement by its own row.  [lower] lowers the statements inside it.  With [fuse], a loop or a guard whose
   body matches a pattern lowers as one operation.  A loop also gives the resources of a trip. *)
let by_kind ~(lower : lower) ~(fuse : bool) (c : ctx) (declared : string list) (lg : lenv) (n : int) (p : ast)
    : (prog * Drops.t * int) * Recursive_contract.resources option =
  let loop (lowered, pitch) = (lowered, Some pitch) in
  let plain lowered = (lowered, None) in
  let leaf ?(drops = Drops.zero) program = plain (program, drops, n) in
  let measurement factors dst =
    let program, drops = lower_measp c factors dst in
    leaf ~drops program
  in
  match p with
  | Nop -> leaf Skip
  | App (a, b) ->
      let pa, da, n = lower c n a in
      let pb, db, n = lower c n b in
      plain (mk_seq pa pb, Drops.add da db, n)
  | ForRange (v, lo, hi, body) -> (
      match if fuse then Fanout_loops.lower ~lower c n v lo hi body else None with
      | Some fan -> plain fan
      | None -> loop (Loop_lowering.ascending ~lower c lg n v lo hi body))
  | ForRangeH (v, lo, hi, body) -> loop (Loop_lowering.ascending ~lower c lg n v lo hi body)
  | ForRangeDown (v, hi, body) -> loop (Loop_lowering.descending ~lower c lg n v hi body)
  | Ite (pred, x, y) -> plain (Conditional_lowering.on_parameter ~lower c n pred x y)
  | Cond (record, body) -> plain (Conditional_lowering.on_record ~lower ~fuse ~negated:false c n record body)
  | CondNot (record, body) ->
      plain (Conditional_lowering.on_record ~lower ~fuse ~negated:true c n record body)
  | Call (name, arguments, MapShift offset) ->
      plain (lower c n (Embed (offset, Call (name, arguments, MapId))))
  | Call (name, arguments, MapId) ->
      let call, drops = Call_lowering.lower c declared lg name arguments in
      plain (call, drops, n + 1)
  | Embed (offset, body) ->
      (* The offset is on the flat index of the source, which [of_factor] resolves into an address. *)
      let saved = c.wire_off in
      c.wire_off <- fold (Add (saved, of_gexpr offset));
      let lowered = lower c n body in
      c.wire_off <- saved;
      plain lowered
  | ParityC (v, count, source, mask, dst) ->
      let program, drops = Leaf_lowering.record_parity c v count source mask dst in
      leaf ~drops program
  | MeasP (factors, dst) -> (
      match if fuse then Transversal_rules.transversal_measurement c factors dst else None with
      | Some program -> leaf program
      | None -> measurement factors dst)
  | Meas (qubit, dst) -> measurement [ { reg = Q; kind = Z; qubit; sel = None } ] { creg = C; cidx = dst }
  | PrepMagic (species, dst) -> leaf (Leaf_lowering.magic_state c species dst)
  | PpmRot rotation -> leaf (Leaf_lowering.rotation c rotation)
  (* A frame costs no operation, and stays: it carries the sign of the later outcomes. *)
  | FrameP factors -> leaf (Stmt (Frame (List.map (of_factor c) factors)))
  | FrameC _ ->
      refuse
        "FrameC has no signed angle in the OCaml source representation; it cannot be compiled as a Pauli \
         frame"
  | Gate _ ->
      refuse
        "`gate` has no .qec image.  X/CX/CCX are CIRCUIT leaves that have not been compiled to Pauli-product \
         form; a CCX is not free — it costs magic — so lowering one to Skip would be a magic state nobody \
         paid for.  Compile it with gateToPPM at the leaf."
  | Rot _ ->
      refuse
        "`rot` has no .qec image: a rotation at symbolic depth pi/2^e has no fixed Clifford+T decomposition, \
         and depth <= 2 is Clifford while depth >= 3 is not — a distinction no symbolic exponent settles.  A \
         rotation whose angle really is a parameter is `ppmrot`, which R1.13 DOES lower."

(* Without [capture], a run of statements may lower as one operation.  With it, every statement is lowered by
   its own row, and [capture] receives the plan of the whole subtree once that has succeeded: a failed probe
   leaves no partial plan with the caller.  The body of a callee is not part of it. *)
let rec lower_in ?capture (c : ctx) (declared : string list) (lg : lenv) (n : int) (p : ast) :
    prog * Drops.t * int =
  match capture with
  | None -> lower_fused_in c declared lg n p
  | Some emit ->
      let before = plan_state c and children = ref [] in
      let keep child = children := child :: !children in
      let lower c n p = lower_in ~capture:keep c declared lg n p in
      let (target, losses, next), loop_pitch = by_kind ~lower ~fuse:false c declared lg n p in
      emit
        {
          source_node = p;
          target_node = target;
          before;
          after = plan_state c;
          serial_before = n;
          serial_after = next;
          losses;
          children = List.rev !children;
          loop_pitch;
          callee = (match p with Qppm_ast.Call (name, _, _) -> lenv_find lg name | _ -> None);
        };
      (target, losses, next)

and lower_fused_in (c : ctx) (declared : string list) (lg : lenv) (n : int) (p : ast) : prog * Drops.t * int =
  let lower c n p = lower_fused_in c declared lg n p in
  match Fused_runs.at_head c p with
  | None -> fst (by_kind ~lower ~fuse:true c declared lg n p)
  | Some run ->
      let before, drops_before, n =
        match run.before with Some p -> lower c n p | None -> (Skip, Drops.zero, n)
      in
      let operation = run.operation () in
      let rest, drops, n = lower c n run.rest in
      (mk_seq before (mk_seq operation rest), Drops.add drops_before drops, n)
