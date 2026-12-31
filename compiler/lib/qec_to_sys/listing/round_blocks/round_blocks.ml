(* L2b: every call of a round helper names one block (`local-rounds`). *)

open Gexpr
open Listing_walk
open Round_helper_check
open Helper_check
module S = Sys_ast
module M = Sysc_machine

(* L2b: `local-rounds`: every call of a round helper that uses the exemption names one block

   With `local-rounds`, a round helper's gates on `dbase + i` (i < n) may go unrouted, which is
   sound only when the window [b, b + n) its call names, b the block argument and n the size
   of the helper's code (never a frame width), is exactly one block of that code.

   Which helpers.  A round helper whose every check is a face of one planar patch of its block
   (Expand_checks.local_round, read here from the declaration and the helper's phase) and whose listing body has a two-qubit gate that L1 passes
   by the exemption and not by a route (`walk_line`'s `on_exempt`: read from the listing).  A
   helper whose every gate has its route is not exempt, and its calls are not read here.

   What is proved, for every call of such a helper, under the facts of the loops and dispatch
   arms around it and the unit's carried `requires` (its unquantified comparisons; for a data
   call they do not prove, also its quantified conjuncts `∀ v < h . x REL y`, each at the binders
   of the loops around the call whose trips are proved below h, and then the cases of the
   truncated subtractions in those loops' bounds, a loop bound `min(K, E)` being printed so):
     - a data-register helper: for a data family F of the helper's code, base(F) its offset
       in the `.qec` program layout (the earlier families' counts times their codes' sizes,
       as `Qec_families.admit` lays them out) and count(F) its declared count,
         b - base(F) = n * P,   base(F) <= b,   b + n <= base(F) + n * count(F),
       that is b = base(F) + k * n with 0 <= k < count(F) ("inside the family's extent").
       In a layout whose data families all have the helper's code, when the last bound is not
       proved: a window proved to end past the register (b + n > n * the sum of the counts)
       is refused; otherwise the first two are still required and the call is counted apart
       ("aligned only": b = k * n at a block boundary of the single-code data register;
       that k is below the register's block count is not proved here).  For that verdict
       two more facts are required and proved: the listing's program header prints a data
       width equal to n * the sum of the counts, and the calling gadget's header prints a
       data frame not above it (the VM bounds data operands by those printed widths);
     - a logical-ancilla helper: the calling unit holds the window as one encoded block:
         (a) the helper's code is the file's code (the code of every logical-ancilla block,
             Expand_env.code_of_family), and a request the listing declares as a block
             (`request_ancilla ... patch`: one site carrying the patch tag, which P3 puts
             on a maintained logical-ancilla block and on nothing else), in a scope around
             the call, of a range [r, r + c)
             with c = n * Q, b - r = n * P, r <= b, b + n <= r + c, complete (its reset) by
             the call's start; or the batches of such a request, each tagged;
         (b) every operation that may give ancillas back is apart from the window in space,
             or starts after the call's last end, or ends before that request starts: every
             `release_ancilla` of the unit (whatever its site tag; one that prints no
             ancilla site may give back anything), every operation with a `consumes` list
             or a workspace (`with ...`: it is allocated over its range), and every call (the ranges its callee may release, read from
             the callee's body; a callee that is not summarized may release anything), in
             the call's own trip of the loops they share and in every earlier and later trip
             of each of them.  A release is one node of the listing: nothing is skipped by
             comparing operands.
   A unit that rebinds a name in scope (a loop binder that is a formal, a parameter or an
   enclosing binder) proves nothing: the facts are read by name.  Every name L2b makes itself
   (a renamed binder, a trip, a step) has the reserved form rv_l2b...; a unit in which any
   name has that form proves nothing either, so a made name cannot meet a name of the unit.  The same holds for the whole listing: L2b
   reads callees' headers and bodies, so a reserved name anywhere in the listing (any unit's
   header, binder or numeric field) makes every call unproved.
   Whatever is not proved is reported in `rb_unproved`, by helper; the caller refuses, or
   compiles that helper with its routes (Sysc.compile).  Nothing is listed and accepted.

   P, Q are integer polynomials over the listing's atoms: the normal form of a difference
   (`Sysc_prove.poly`, split on its undecided truncated subtractions by `Sysc_prove.prove`)
   has every coefficient divisible by n in every case; the bounds are `Sysc_prove.geq`.
   Times: an operation in trip v of a loop runs at its printed time plus the periods (or the
   declared steps) of the earlier trips; the loops two operations share have the same trip.
   Read from the listing and the `.qec`'s declarations alone (not from P2's block_base, nor
   from K6's comparison with the ASC). *)
type round_block_counts = {
  rb_data_extent : int; (* data calls inside a data family's extent: b = base + k*n, 0 <= k < count *)
  rb_data_aligned : int; (* data calls block-aligned only, in a data register of the helper's code alone *)
  rb_held : int; (* logical-ancilla calls on one encoded block the unit holds *)
  rb_routed : int; (* calls of planar round helpers that route every gate: not exempt, not read *)
  rb_unproved : (string * string) list (* (helper, the first call of it that is not proved) *);
  rb_partial : bool; (* only the named units were read (a tool): never an acceptance *)
}

(* Does round helper [g]'s listing body use the exemption?  L1's own walk of it with the
   exemption allowed: a gate it passes without a completed route.  A body the walk refuses
   counts as using it (L1 refuses it too).  A helper with a check that is not a face of one
   planar patch of its block never does. *)
let uses_exemption ~(machine : M.t) ~(code : Code.block) (f : S.sys_file) (g : S.gadget) : bool =
  Expand_env.is_round_helper g.S.gname
  && Expand_checks.local_round code g.S.gname
  &&
  let used = ref false in
  (try
     walk_line
       ~local:(round_local ~local_rounds:true code g.S.gname)
       ~on_exempt:(fun () -> used := true)
       machine g.S.gname
       (flatten g.S.gname (Sys_census.gadget_body_for_export ~gadgets:f.S.gadgets g))
       (fun _ -> ())
   with Refusal _ -> used := true);
  !used

let judge (env : Block_env.t) ~(data_frame : idx) (u : Call_scopes.t) (call : Call_scopes.call)
    ~(ancilla : bool) : Block_verdicts.t =
  let code = Expand_env.helper_code env.code call.callee in
  let b =
    match call.args with
    | b :: _ -> fold b
    | [] -> refusal "%s: a call of `%s` has no block argument" u.name call.callee
  in
  let text = Printf.sprintf "%s: `%s(%s, ...)`" u.name call.callee (pp b) in
  match u.rebound with
  | Some v ->
      Unproved
        (Printf.sprintf
           "%s: the name `%s` is rebound in scope or has L2b's reserved form (rv_l2b...) somewhere in the \
            listing, so no fact is read"
           text v)
  | None ->
      let facts = Call_scopes.facts_of call.cframes @ u.requires in
      let w : Held_apart.window =
        { u; call; n = code.Code.n; b; text; facts; ctx = Block_goals.context env.goals facts }
      in
      if ancilla then Block_verdicts.ancilla_call ~code:code.Code.name w
      else Block_verdicts.data_call ~code:code.Code.name ~data_frame w

let round_blocks ?(only : string list option) ~(machine : M.t) ~(code : Code.block) (q : Qec_ast.qec_file)
    (f : S.sys_file) : round_block_counts =
  let env = Block_env.create ~machine ~code q f in
  let data_extent = ref 0 and data_aligned = ref 0 and held = ref 0 and routed = ref 0 in
  let failed : (string * string) list ref = ref [] in
  (* SYSC_L2B_ALL=1 (diagnosis): every call that is not proved is printed, and the calls of a
     helper are read on after its first failure.  The verdict is the same: `rb_unproved` keeps the
     first failure of each helper.  The four counts are not those of a normal run after a failure
     (the later calls of that helper are read and counted); such a pass is never accepted. *)
  let diag_all = Sys.getenv_opt "SYSC_L2B_ALL" = Some "1" in
  let fail (helper : string) (m : string) =
    if diag_all then prerr_endline ("[l2b all] " ^ m);
    if not (List.mem_assoc helper !failed) then failed := (helper, m) :: !failed
  in
  (* the helpers whose listing body uses the exemption *)
  let exempt : (string, bool) Hashtbl.t = Hashtbl.create 8 in
  let exempt_helper (callee : string) : bool =
    match Hashtbl.find_opt exempt callee with
    | Some r -> r
    | None ->
        let r = uses_exemption ~machine ~code f (Block_env.gadget env callee) in
        Hashtbl.replace exempt callee r;
        r
  in
  let judge_call u ~data_frame (call : Call_scopes.call) =
    match Expand_env.round_helper_info call.callee with
    | Some k when Expand_checks.local_round code call.callee -> (
        if not (exempt_helper call.callee) then incr routed
        else if List.mem_assoc call.callee !failed && not diag_all then ()
        else
          match judge env ~data_frame u call ~ancilla:k.Expand_env.hport with
          | In_family -> incr data_extent
          | Aligned_only -> incr data_aligned
          | Held -> incr held
          | Unproved m -> fail call.callee m)
    | _ -> ()
  in
  let judge_unit name formals data_frame body =
    if match only with Some l -> List.mem name l | None -> true then
      prof "L2b" name (fun () ->
          let u = Call_scopes.read env name formals (body ()) in
          List.iter (judge_call u ~data_frame) u.calls)
  in
  List.iter
    (fun (g : S.gadget) ->
      judge_unit g.S.gname g.S.gformals g.S.gtotals.S.t_data (fun () -> Block_env.body_of env g))
    f.S.gadgets;
  judge_unit "program" [] f.S.ftotals.S.t_data (fun () -> f.S.body);
  if Sys.getenv_opt "SYSC_L2B_STATS" = Some "1" then begin
    Printf.eprintf "[l2b stats] names made for loops %d, not new where put %d\n%!" env.names_made
      !(env.names_taken);
    Block_goals.print_stats env.goals
  end;
  {
    rb_data_extent = !data_extent;
    rb_data_aligned = !data_aligned;
    rb_held = !held;
    rb_routed = !routed;
    rb_unproved = List.rev !failed;
    rb_partial = only <> None;
  }

(* What [round_blocks] reads, as a digest.  Of the listing: its parameters, gadgets, body and
   totals; not its header, its machine block or its contract block, nor its witness.  Of the .qec:
   its codes, its gadgets' names and requires and the program's formals.  The machine and the
   code.  And the state it reads outside its arguments: the file's codes (a round helper's name is
   read with them), `local-rounds`, explicit maintenance, the units' requires, the listing tables,
   the prover's three switches and the division switch its normal forms read
   (`Gexpr.tight_division`).  Two calls with equal digests read equal values, so their judgements
   are equal.  Marshal writes sharing, so two equal values that share differently have different
   digests: the comparison can only err towards judging again.  A value that cannot be marshalled
   has no digest. *)
let round_blocks_reads ~(machine : M.t) ~(code : Code.block) (q : Qec_ast.qec_file) (f : S.sys_file) :
    Digest.t option =
  let sorted tbl = List.sort compare (Hashtbl.fold (fun k v acc -> (k, v) :: acc) tbl []) in
  try
    Some
      (Digest.string
         (Marshal.to_string
            ( (f.S.params, f.S.gadgets, f.S.body, f.S.ftotals),
              ( q.Qec_ast.codes,
                List.map
                  (fun (g : Qec_ast.gadget) -> (g.Qec_ast.gname, g.Qec_ast.grequires))
                  q.Qec_ast.gadgets,
                q.Qec_ast.prog_formals ),
              (machine, code),
              ( !Expand_env.file_codes,
                !Expand_checks.local_rounds,
                !Expand_maintenance.explicit_maintenance,
                sorted Expand_env.unit_requires,
                sorted Sys_ast.listing_tables ),
              ( !Sysc_prove.strong,
                !Sysc_prove.pow_products,
                !Sysc_prove.use_monus_facts,
                !Gexpr.tight_division ) )
            []))
  with Invalid_argument _ | Failure _ -> None

(* L2b's judgement of [f].  [kept]: a judgement already made, with the digest of what it read.
   When [f] reads the same (equal digests) that judgement is returned and the check does not run
   again; else, and whenever a diagnosis switch of the check is set, the check runs.  A partial
   judgement (a tool's) is never kept. *)
let round_blocks_or_kept ?(kept : (Digest.t * round_block_counts) option) ~(machine : M.t)
    ~(code : Code.block) (q : Qec_ast.qec_file) (f : S.sys_file) : round_block_counts * [ `Kept | `Judged ] =
  let diagnosis =
    List.exists (fun v -> Sys.getenv_opt v = Some "1") [ "SYSC_L2B_ALL"; "SYSC_L2B_TRACE"; "SYSC_L2B_STATS" ]
  in
  match kept with
  | Some (d, b) when (not diagnosis) && (not b.rb_partial) && round_blocks_reads ~machine ~code q f = Some d
    ->
      (b, `Kept)
  | _ -> (round_blocks ~machine ~code q f, `Judged)

let reset () =
  Data_register.reset ();
  Unit_facts.reset ()
