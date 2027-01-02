(* R1, the two conditionals: on a parameter, and on a record of the run. *)

open Gexpr
open Qppm_ast
open Qec_ast
open Lowering_context
open Record_exports
open Operand_lowering
open Measurement_lowering
open Fused_ccz

(* `if p then x else y`, both arms open: two loops of one trip or none, bounded by the value of `p`, which
   [of_gpred] keeps in {0, 1}.  Both arms read the bindings of the entry.  The cursors advance from arm to arm,
   so the bands that they reserve stay apart.  What an arm writes cannot be read after the conditional. *)
let both_arms ~(lower : lower) (c : ctx) (n : int) (condition : idx) x y : prog * Drops.t * int =
  let entry = { c with c_exports = c.c_exports } in
  let first = { entry with c_exports = entry.c_exports } in
  let px, dx, n1 = lower first (n + 1) x in
  let second =
    {
      entry with
      syn_next = first.syn_next;
      anc_next = first.anc_next;
      lanc_next = first.lanc_next;
      c_next = first.c_next;
      src_next = first.src_next;
      blk_next = first.blk_next;
    }
  in
  let py, dy, n2 = lower second n1 y in
  let unprepared arm = arm.anc_unprepared > entry.anc_unprepared in
  if dx.outcome_slot > 0 || dy.outcome_slot > 0 || unprepared first || unprepared second then
    refuse
      "parameter conditional branch reads an outcome or ancilla without an entry/body producer; bindings \
       from the other branch are unavailable";
  let exports arm =
    let count = List.length arm.c_exports - List.length entry.c_exports in
    let barrier = Some "parameter conditional output requires a phi" in
    List.filteri (fun i _ -> i < count) arm.c_exports
    |> List.map (fun e ->
           {
             e with
             eunsupported_escape = (if e.eunsupported_escape = None then barrier else e.eunsupported_escape);
           })
  in
  c.c_exports <- exports first @ exports second @ entry.c_exports;
  lift_loop_anc ~entry c first (Lit 0) (Lit 1);
  lift_loop_anc ~entry c second (Lit 0) (Lit 1);
  set_resource_cursors c (resource_cursors second);
  c.blk_next <- second.blk_next;
  let when_true = ForRange (Printf.sprintf "rv_g%d" n, Lit 0, condition, px)
  and when_false = ForRange (Printf.sprintf "rv_e%d" n, Lit 0, not_i condition, py) in
  (mk_seq when_true when_false, Drops.add dx dy, n2)

let on_parameter ~(lower : lower) (c : ctx) (n : int) pred x y : prog * Drops.t * int =
  match fold (of_gpred pred) with
  | Lit 0 -> lower c n y
  | Lit 1 -> lower c n x
  | condition -> both_arms ~lower c n condition x y

let with_guard (selector : csel) (run : unit -> 'a) : 'a =
  let saved = !guard_stack in
  guard_stack := selector :: saved;
  Fun.protect ~finally:(fun () -> guard_stack := saved) run

(* The guard holds over a whole measurement: preparation, extraction, decoding and split.  A guarded frame
   stays too: it costs no operation, but it carries the sign of every later outcome.

   With [fuse], `uniform-fixups` runs the data measurements of one fused CX or CZ on both outcomes, and only
   the frames after it under the guard. *)
let guarded ~(lower : lower) ~(fuse : bool) (c : ctx) (n : int) (selector : csel) body : prog * Drops.t * int
    =
  let frame pl = Stmt (CondFrame ([ selector ], List.map (of_factor c) pl)) in
  match body with
  | MeasP (pl, dst) ->
      let measurement, drops = lower_measp c pl dst in
      (Guard ([ selector ], measurement), drops, n)
  | FrameP pl -> (frame pl, Drops.zero, n)
  | FrameC _ ->
      refuse
        "FrameC has no signed angle in the OCaml source representation; it cannot be compiled as a Pauli \
         frame"
  | _ when !uniform_fixups && fuse && guard_fused_frames body <> None ->
      let control, target, frames = Option.get (guard_fused_frames ~count:true body) in
      (seq_all (uniform_fused c selector control target :: List.map frame frames), Drops.zero, n)
  | _ ->
      (* An empty guard stays as well: the body's resources are reserved on both outcomes. *)
      let body, drops, n = lower c n body in
      (Guard ([ selector ], body), drops, n)

(* The entries that a newest-first list has gained since it had [before] of them, changed. *)
let map_new ~(before : int) (change : 'a -> 'a) (entries : 'a list) : 'a list =
  let added = List.length entries - before in
  List.mapi (fun i entry -> if i < added then change entry else entry) entries

(* After the guard, a slot that it wrote has its new value on one outcome only. *)
let port_after_guard (selector : csel) (port : aexport) : aexport =
  match port with
  | PreparedPort (source, _, _) ->
      UncertainPort (Some source, "runtime-guarded preparation requires guarded lifetime/state selection")
  | UncertainPort (source, "consumed by a destructive readout") when markable selector ->
      let id = !next_mark in
      incr next_mark;
      Hashtbl.add guarded_marks id (!cur_frame, selector);
      UncertainPort (source, guarded_prefix ^ string_of_int id)
  | UncertainPort _ -> port

(* `when m: body`, and with [negated] `when !m: body`.  The record is resolved before the body is lowered,
   which may measure into the same slot. *)
let on_record ~(lower : lower) ~(fuse : bool) ~(negated : bool) (c : ctx) (n : int) (record : csite) body :
    prog * Drops.t * int =
  let selector, read_drops = read_record c record in
  let selector = if negated then negate selector else selector in
  let exports = List.length c.c_exports and ports = List.length c.anc_env in
  let program, drops, n = with_guard selector (fun () -> guarded ~lower ~fuse c n selector body) in
  c.c_exports <- map_new ~before:exports (fun e -> { e with emaybe_written = true }) c.c_exports;
  c.anc_env <- map_new ~before:ports (port_after_guard selector) c.anc_env;
  (program, Drops.add drops read_drops, n)
