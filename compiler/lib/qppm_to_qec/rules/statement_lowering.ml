(* R1, one statement of any kind: the rows of the rule table. *)

open Gexpr
open Qppm_ast
open Qec_ast
open Lowering_context
open Record_exports
open Operand_lowering
open Measurement_lowering
open Gadget_table
open Fused_two_qubit
open Fused_fanout
open Fused_ccz
open Transversal_rules
open Ccz_lowering
open Fused_toffoli

(* The layout-time half of a `.qec` rewrite whose loop trips need more records
   than the loop body writes (carry pipelining, FORMALRV_PIPELINE_CARRY): given a
   lowered loop and the gadgets lowered so far, the per-trip record stride it
   needs.  R1 lays the loop out with at least that stride.  Off by default. *)
let loop_record_need : (Qec_ast.prog -> Qec_ast.gadget list -> int option) ref = ref (fun _ _ -> None)

let qec_gadgets_so_far (c : ctx) (lg : lenv) : Qec_ast.gadget list =
  List.map
    (fun l ->
      {
        Qec_ast.gname = l.lname;
        gformals =
          Call_summary.declaration ~code:c.code.Code.name ~data_blocks:(Lit 1) ~logical_blocks:(Lit 1)
            l.lsummary;
        gbody = l.lbody;
        gtotals = { t_qubits = Lit 1; t_bits = Lit 0; t_anc = Lit 0 };
        grequires = [];
        gmagic_in = [];
      })
    lg

let rec lower_in ?capture (c : ctx) (declared : string list) (lg : lenv) (n : int) (p : ast) :
    prog * drops * int =
  match capture with
  | None -> lower_step c declared lg n p
  | Some emit ->
      let before = plan_state c in
      let children = ref [] and pitch = ref None in
      let target, losses, next =
        lower_step
          ~capture:(fun child -> children := child :: !children)
          ~frame:(fun widths -> pitch := Some widths)
          c declared lg n p
      in
      (* Publish only a complete successful subtree. A failed probe/branch cannot
         leave a partial plan in the caller's collection. Calls are never opened. *)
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
          loop_pitch = !pitch;
          callee = (match p with Qppm_ast.Call (name, _, _) -> lenv_find lg name | _ -> None);
        };
      (target, losses, next)

and lower_step ?capture ?frame (c : ctx) (declared : string list) (lg : lenv) (n : int) (p : ast) :
    prog * drops * int =
  match if capture = None && !fuse_toffoli_enabled then match_toffoli p else None with
  | Some (a, b, t, pre, post, rest) ->
      let key f = norm (fold (of_gexpr f.qubit)) in
      let positive = function Lit n -> n > 0 | _ -> false in
      let separated f g = positive (fold (Sub (key f, key g))) || positive (fold (Sub (key g, key f))) in
      if not (separated a b && separated a t && separated b t) then incr fused_cx_obligations;
      incr fused_toffoli_count;
      let pp, dp, n0 = lower_in c declared lg n (Option.value pre ~default:Nop) in
      let fused =
        match if !autoccz_enabled then lower_autoccz ~toffoli:true c a b t else None with
        | Some p -> p
        | None -> lower_ccz ~toffoli:true c a b t
      in
      let rest = match post with Some q -> App (q, rest) | None -> rest in
      let pr, dr, n1 = lower_in c declared lg n0 rest in
      (mk_seq pp (mk_seq fused pr), drops_add dp dr, n1)
  | None -> (
      match if capture = None && !fuse_ccz_enabled then match_ccz p else None with
      | Some (a, b, cc, rest) ->
          let key f = norm (fold (of_gexpr f.qubit)) in
          let positive = function Lit n -> n > 0 | _ -> false in
          let separated f g = positive (fold (Sub (key f, key g))) || positive (fold (Sub (key g, key f))) in
          if not (separated a b && separated a cc && separated b cc) then incr fused_cx_obligations;
          incr fused_ccz_count;
          let fused =
            match if !autoccz_enabled then lower_autoccz c a b cc else None with
            | Some p -> p
            | None -> lower_ccz c a b cc
          in
          let pr, dr, n1 = lower_in c declared lg n rest in
          (mk_seq fused pr, dr, n1)
      | None -> (
          match if capture = None && !fuse_hcxh_enabled then spine_take 47 p else None with
          | Some (items, rest) when match_hcxh items <> None ->
              let ctrl, targ = Option.get (match_hcxh items) in
              if not (check_pauli_factors "fused CZ" [ ctrl; targ ]) then incr fused_cx_obligations;
              incr fused_hcxh_count;
              let fused = lower_fused c ctrl targ in
              let pr, dr, n1 = lower_in c declared lg n rest in
              (mk_seq fused pr, dr, n1)
          | _ -> (
              match if capture = None && !reset_read_enabled then spine_take 17 p else None with
              | Some (items, rest)
                when match match_reset_read items with
                     | None -> false
                     | Some (q, _, _, _) -> (
                         match reset_read_code c (fun () -> (of_factor c q).lfam) with
                         | Some code -> Code.logical_row code Code.PX 0 <> None && code.Code.k = 1
                         | None -> false) ->
                  let q, rc, sc, body' = Option.get (match_reset_read items) in
                  let qcode = Option.get (reset_read_code c (fun () -> (of_factor c q).lfam)) in
                  (match Code.logical_row qcode Code.PX 0 with
                  | Some row when Code.uniform_kind row = Some Code.PX && not row.Code.negative -> ()
                  | _ -> refuse "reset read needs a positive uniform X logical row");
                  incr reset_read_count;
                  let zf = of_factor c q and xf = of_factor c { q with kind = X } in
                  let at = resource_cursors c in
                  let width = List.length (Code.support (Option.get (Code.logical_row qcode Code.PX 0))) in
                  let bits = { lo = at.records; hi = fold (Add (at.records, Lit width)) } in
                  set_resource_cursors c { at with records = bits.hi };
                  bind_slot c rc (SelBits (CRec, bits, c.depth));
                  let read =
                    seq_all
                      [
                        Stmt (MeasLogical (xf, bits));
                        Stmt (PrepState (PSZero, prep_factor PSZero zf));
                        Stmt (Decode (Lit 1, Some (CRec, bits)));
                      ]
                  in
                  let tail = if body' = Nop then rest else App (Cond (sc, body'), rest) in
                  let pr, dr, n1 = lower_in c declared lg n tail in
                  (* the outcome is stored in a retained source register, as every other measurement's is and
         as the chain's A-Readout does: the guard reads that cell, so without the store nothing
         orders it after the read *)
                  (mk_seq (store_after rc (SelBits (CRec, bits, c.depth)) read) pr, dr, n1)
              | _ -> (
                  match if capture = None && !fuse_cx_pair_enabled then spine_take 23 p else None with
                  | Some (items, rest) when match_fused_pair items <> None ->
                      let ctrl, t, u = Option.get (match_fused_pair items) in
                      if not (check_pauli_factors "fused CX pair" [ ctrl; t; u ]) then
                        incr fused_cx_obligations;
                      incr fused_cx_pair_count;
                      let fused = lower_fused ~more:[ u ] c ctrl t in
                      let pr, dr, n1 = lower_in c declared lg n rest in
                      (mk_seq fused pr, dr, n1)
                  | _ -> (
                      match if capture = None then fusable_cx p else None with
                      | Some (ctrl, targ, rest) ->
                          let fused = lower_fused c ctrl targ in
                          let pr, dr, n1 = lower_in c declared lg n rest in
                          (mk_seq fused pr, dr, n1)
                      | None -> (
                          match if capture = None then fusable_h p else None with
                          | Some (q, rest) ->
                              let fused = lower_h c q in
                              let pr, dr, n1 = lower_in c declared lg n rest in
                              (mk_seq fused pr, dr, n1)
                          | None -> (
                              match if capture = None then transversal_autoccz_window c p else None with
                              | Some (couplings, rest) ->
                                  let pr, dr, n1 = lower_in c declared lg n rest in
                                  (mk_seq couplings pr, dr, n1)
                              | None -> (
                                  match if capture = None then transversal_s_window c p else None with
                                  | Some (gate, rest) ->
                                      let pr, dr, n1 = lower_in c declared lg n rest in
                                      (mk_seq gate pr, dr, n1)
                                  | None -> (
                                      match if capture = None then transversal_port_window c p else None with
                                      | Some (coupling, rest) ->
                                          let pr, dr, n1 = lower_in c declared lg n rest in
                                          (mk_seq coupling pr, dr, n1)
                                      | None -> (
                                          match p with
                                          (* R1.1 *)
                                          | Nop -> (Skip, drops_zero, n)
                                          (* R1.2.  mk_seq absorbs Skip, and that is not cosmetic — see qec_ast. *)
                                          | App (a, b) ->
                                              let pa, da, n1 = lower_in ?capture c declared lg n a in
                                              let pb, db, n2 = lower_in ?capture c declared lg n1 b in
                                              (mk_seq pa pb, drops_add da db, n2)
                                          (* The slot width is the widest trip's, not this trip's.
     `Gexpr.bound_over` (§8b there) turns a per-trip width that mentions the
     binder into one binder-free bound that dominates every trip, so the layout
     `base + (v - lo)*B` stays disjoint and the advance `(hi - lo)*B` carries no
     binder into the caller's cursor.  With the per-trip width instead:
       80_CainXu  `for s < lg`, anc width `(n/2^s - 1)*5904` — trips overlap
                  (the width shrinks, trip s+1 starts before trip s ends);
       70_Gidney  `for i < k`,  anc width `378 + (2^i - 1)*2952` — trips are
                  disjoint but `i` escapes into every later header.
     A width with no known direction (a remainder, a table read of the binder)
       is refused by name — never laid out at a guessed pitch. *)
                                          (* R1.3 — same binder, same symbolic bounds, body lowered once.        [A3a]

     And each trip gets its own bands.                               [A8d]
     The body is lowered in a fresh sub-context starting at cursor zero, which
     yields its per-trip width W.  It is then shifted by `base + (v - lo)*W`, so
     trip `v` writes a band no other trip writes, and the caller's cursor
     advances by `(hi - lo)*W`.

     Without this every trip writes the same bits: MeasAdder's
       `gidneyInterior(i)` would decode `c[9912,9936)` on every trip of its loop. *)
                                          (* R1.4 has the same iteration order, so both ascending forms share one allocator. *)
                                          | ForRange (v, lo, hi, body)
                                            when capture = None && !record_fanout_enabled && c.code.Code.k = 1
                                                 && record_row v body <> None ->
                                              let parity, ctrl, targ = Option.get (record_row v body) in
                                              incr fused_cx_obligations;
                                              incr fused_fanout_count;
                                              let select = (resource_cursors c).records in
                                              let parities, dp, n1 =
                                                match parity with
                                                | Ite (p, Cond (s, _), _) ->
                                                    (* the copies: one-bit parities of the records read, trip by trip *)
                                                    let scoped =
                                                      {
                                                        c with
                                                        c_binders =
                                                          (v, of_gexpr lo, of_gexpr hi) :: c.c_binders;
                                                      }
                                                    in
                                                    let sel, ds = of_csite scoped s in
                                                    let bit = fold (Add (select, Sub (Var v, of_gexpr lo))) in
                                                    let at = resource_cursors c in
                                                    set_resource_cursors c
                                                      {
                                                        at with
                                                        records =
                                                          fold (Add (at.records, of_gexpr (Sub (hi, lo))));
                                                      };
                                                    ( ForRange
                                                        ( v,
                                                          of_gexpr lo,
                                                          of_gexpr hi,
                                                          Stmt
                                                            (ParityRec
                                                               ( "rv_rowbit",
                                                                 Lit 1,
                                                                 fold (of_gpred p),
                                                                 [ sel ],
                                                                 { lo = bit; hi = fold (Add (bit, Lit 1)) } ))
                                                        ),
                                                      ds,
                                                      n )
                                                | _ -> lower_in c declared lg n (ForRange (v, lo, hi, parity))
                                              in
                                              let width = fold (Sub ((resource_cursors c).records, select)) in
                                              if
                                                fold (Sub (width, of_gexpr (Sub (hi, lo)))) <> Lit 0
                                                || fold (Sub (of_gexpr (Sub (hi, lo)), width)) <> Lit 0
                                              then
                                                refuse
                                                  "record-fanout: the row's parities take %s records for %s \
                                                   trips"
                                                  (pp width)
                                                  (pp (fold (of_gexpr (Sub (hi, lo)))));
                                              let fan =
                                                lower_fanout ~select c v lo hi (PNonzero (Lit 1)) ctrl targ
                                              in
                                              (Seq (parities, fan), dp, n1)
                                          | ForRange (v, lo, hi, Ite (pred, body, Nop))
                                            when capture = None && !fuse_fanout_enabled
                                                 && fanout_target v body <> None ->
                                              let ctrl, targ = Option.get (fanout_target v body) in
                                              (* c <> t(v) and distinct targets are the source's requirements, kept as obligations. *)
                                              incr fused_cx_obligations;
                                              incr fused_fanout_count;
                                              ( (match lower_fanout_ghz c v lo hi pred ctrl targ with
                                                | Some ghz -> ghz
                                                | None -> lower_fanout c v lo hi pred ctrl targ),
                                                drops_zero,
                                                n )
                                          | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) ->
                                              let lo' = of_gexpr lo and hi' = of_gexpr hi in
                                              let entry = loop_entry c lg ~v lo' hi' b in
                                              let sub =
                                                {
                                                  entry with
                                                  syn_next = Lit 0;
                                                  anc_next = Lit 0;
                                                  lanc_next = Lit 0;
                                                  c_next = Lit 0;
                                                  src_next = Lit 0;
                                                  depth =
                                                    c.depth + 1
                                                    (* the binder is in scope for the body, and `idx_in_range` needs its range
           to discharge "the solved trip is inside the producer's loop" *);
                                                  c_binders = (v, lo', hi') :: c.c_binders;
                                                }
                                              in
                                              let pb, db, n1 = lower_in ?capture sub declared lg n b in
                                              let bound = slot_width ~v ~lo:lo' ~hi:hi' in
                                              let sw = bound "syndrome" sub.syn_next
                                              and aw = bound "physical-ancilla" sub.anc_next
                                              and lw = bound "logical-ancilla" sub.lanc_next in
                                              let off = Sub (Var v, lo') in
                                              let rw = bound "classical-bit" sub.c_next in
                                              let rw =
                                                match fold rw with
                                                | Lit w -> (
                                                    match
                                                      !loop_record_need
                                                        (ForRange (v, lo', hi', pb))
                                                        (qec_gadgets_so_far c lg)
                                                    with
                                                    | Some need when need > w -> Lit need
                                                    | _ -> rw)
                                                | _ -> rw
                                              in
                                              let sow = bound "source-cell" sub.src_next in
                                              let pitch =
                                                {
                                                  Recursive_contract.syndrome = sw;
                                                  physical = aw;
                                                  logical = lw;
                                                  records = rw;
                                                  source = sow;
                                                }
                                              in
                                              Option.iter (fun emit -> emit pitch) frame;
                                              let layout =
                                                Resource_frame.loop ~has_source:(has_source_in lg)
                                                  ~start:(resource_cursors c) ~pitch ~trip:off
                                                  ~trips:(Sub (hi', lo'))
                                                  ~depth:c.depth pb
                                              in
                                              (* And the exports move with the bands they name.  `shift_rec` rebases
         every band inside the program; an export is held beside it, in `ctx`, and
         would otherwise still point at the body's 0-based band.  The binder and
         its range come with it, so a later reader can solve for the trip. *)
                                              lift_exports c sub v lo' hi' layout.at.records;
                                              lift_loop_anc c sub lo' hi';
                                              set_resource_cursors c layout.finish;
                                              c.blk_next <- sub.blk_next;
                                              (ForRange (v, lo', hi', layout.body), db, n1)
                                          (* R1.5 — descending, re-encoded order-faithfully.                     [A3c]

     QECProg binds ascending only, so `for hi > v >= 0` becomes

         for #d<n> in 0 .. hi:
           for v in (hi-1-#d<n>) .. (hi-1-#d<n>)+1:     -- one trip, binding v
             B

     This preserves the order, not merely the trip set: as #d ascends
       0,1,...,hi-1 the bound `v` takes hi-1, hi-2, ..., 0, in that order.
     The encoding duplicates `hi` three times and IdxExpr has no `let`, so
       nested descending loops multiply.  The corpus has 9 sites, none nested. *)
                                          | ForRangeDown (v, hi, b) ->
                                              let hi' = of_gexpr hi in
                                              let entry = loop_entry c lg ~v (Lit 0) hi' b in
                                              let sub =
                                                {
                                                  entry with
                                                  syn_next = Lit 0;
                                                  anc_next = Lit 0;
                                                  lanc_next = Lit 0;
                                                  c_next = Lit 0;
                                                  src_next = Lit 0;
                                                  depth = c.depth + 1;
                                                  c_binders = (v, Lit 0, hi') :: c.c_binders;
                                                }
                                              in
                                              let pb, db, n1 = lower_in ?capture sub declared lg (n + 1) b in
                                              let k = Printf.sprintf "rv_d%d" n in
                                              (* `v` descends over [0, hi): the bound is taken over that range. *)
                                              let bound = slot_width ~v ~lo:(Lit 0) ~hi:hi' in
                                              let sw = bound "syndrome" sub.syn_next
                                              and aw = bound "physical-ancilla" sub.anc_next
                                              and lw = bound "logical-ancilla" sub.lanc_next in
                                              (* The bands ascend with `#d`, not with `v`.  `v` descends, so keying the
         band off it would run the syndrome record backwards while the program
         runs forwards.  `#d` is the trip counter and it is what SSA needs. *)
                                              let off = Var k in
                                              let rw = bound "classical-bit" sub.c_next in
                                              let sow = bound "source-cell" sub.src_next in
                                              let pitch =
                                                {
                                                  Recursive_contract.syndrome = sw;
                                                  physical = aw;
                                                  logical = lw;
                                                  records = rw;
                                                  source = sow;
                                                }
                                              in
                                              Option.iter (fun emit -> emit pitch) frame;
                                              let layout =
                                                Resource_frame.loop ~has_source:(has_source_in lg)
                                                  ~start:(resource_cursors c) ~pitch ~trip:off ~trips:hi'
                                                  ~depth:c.depth pb
                                              in
                                              (* A fixed unconditional footprint may use the final source index zero.
         Express its record offset in the source binder: hi-1-v is the ascending
         execution counter. Other descending writers retain an escape barrier. *)
                                              let reverse_slot = fold (Sub (Sub (hi', Lit 1), Var v)) in
                                              lift_exports ~unsupported:"descending-loop last-writer mapping"
                                                ~last_value:(Lit 0) c sub v (Lit 0) hi'
                                                (fold (Add (c.c_next, Mul (reverse_slot, rw))));
                                              lift_loop_anc c sub (Lit 0) hi';
                                              set_resource_cursors c layout.finish;
                                              c.blk_next <- sub.blk_next;
                                              let sx = Sub (Sub (hi', Lit 1), Var k) in
                                              ( ForRange
                                                  ( k,
                                                    Lit 0,
                                                    hi',
                                                    ForRange (v, sx, Add (sx, Lit 1), layout.body) ),
                                                db,
                                                n1 )
                                          (* R1.6 — `if p then x else y`, as two one-trip loops guarded by the Iverson
     bracket of `p`.  ofGPred lands in {0,1}, which is what this requires: the
     guard is used as a loop bound, so a guard that ever evaluated to 2 would
     run the body twice and charge twice, with no error anywhere. *)
                                          | Ite (pred, x, y) -> (
                                              let g = fold (of_gpred pred) in
                                              match g with
                                              | Lit 0 -> lower_in ?capture c declared lg n y
                                              | Lit 1 -> lower_in ?capture c declared lg n x
                                              | _ ->
                                                  (* Both arms read the entry bindings. Resource cursors advance
              between arms so their reserved physical bands remain distinct. *)
                                                  let entry = { c with c_exports = c.c_exports } in
                                                  let cx = { entry with c_exports = entry.c_exports } in
                                                  let px, dx, n1 =
                                                    lower_in ?capture cx declared lg (n + 1) x
                                                  in
                                                  let cy =
                                                    {
                                                      entry with
                                                      syn_next = cx.syn_next;
                                                      anc_next = cx.anc_next;
                                                      lanc_next = cx.lanc_next;
                                                      c_next = cx.c_next;
                                                      src_next = cx.src_next;
                                                      blk_next = cx.blk_next;
                                                    }
                                                  in
                                                  let py, dy, n2 = lower_in ?capture cy declared lg n1 y in
                                                  if
                                                    dx.outcome_slot > 0 || dy.outcome_slot > 0
                                                    || cx.anc_unprepared > entry.anc_unprepared
                                                    || cy.anc_unprepared > entry.anc_unprepared
                                                  then
                                                    refuse
                                                      "parameter conditional branch reads an outcome or \
                                                       ancilla without an entry/body producer; bindings from \
                                                       the other branch are unavailable";
                                                  let exports sub =
                                                    let count =
                                                      List.length sub.c_exports - List.length entry.c_exports
                                                    in
                                                    List.filteri (fun i _ -> i < count) sub.c_exports
                                                    |> List.map (fun e ->
                                                           {
                                                             e with
                                                             eunsupported_escape =
                                                               (match e.eunsupported_escape with
                                                               | Some _ as reason -> reason
                                                               | None ->
                                                                   Some
                                                                     "parameter conditional output requires \
                                                                      a phi");
                                                           })
                                                  in
                                                  c.c_exports <- exports cx @ exports cy @ entry.c_exports;
                                                  lift_loop_anc ~entry c cx (Lit 0) (Lit 1);
                                                  lift_loop_anc ~entry c cy (Lit 0) (Lit 1);
                                                  c.syn_next <- cy.syn_next;
                                                  c.anc_next <- cy.anc_next;
                                                  c.lanc_next <- cy.lanc_next;
                                                  c.c_next <- cy.c_next;
                                                  c.src_next <- cy.src_next;
                                                  c.blk_next <- cy.blk_next;
                                                  let gv = Printf.sprintf "rv_g%d" n in
                                                  let ev = Printf.sprintf "rv_e%d" n in
                                                  ( mk_seq
                                                      (ForRange (gv, Lit 0, g, px))
                                                      (ForRange (ev, Lit 0, not_i g, py)),
                                                    drops_add dx dy,
                                                    n2 ))
                                          (* R1.7 — the call survives the lowering.                         [A2a]
     The call is not inlined (the callee's body spliced under one-trip
     binders).  Inlining needs no fuel and costs exactly right — and it makes the
     lowered program's size depend on its parameters: modmult's 28 gadgets
     expand to a megabyte at one parameter point, and at a symbolic point they
     do not expand at all.  With a call node, `nodes (Call ...) = 1`. *)
                                          (* R1.7' — A placed call is the call under its placement.
     `g(args) @ shift(e)` is the only spelling of a placement (the language has no block
     form `@ shift(e):`): the offset composes into `wire_off` exactly as
     the `Embed` rule below composes it, so the placed call lowers as
     `Embed (e, g(args) @ id())` and needs nothing else.  (The shift is on the source's
     flat index, not on the target's addresses.) *)
                                          | Call (nm, args, MapShift off) ->
                                              lower_in ?capture c declared lg n
                                                (Embed (off, Call (nm, args, MapId)))
                                          | Call (nm, args, mp) -> (
                                              if c.layout <> None && fold c.wire_off <> Lit 0 then
                                                refuse
                                                  "mapped gadget calls require the fixed global wire layout; \
                                                   shifted calls need specialization";
                                              assert (map_is_id mp);
                                              let as_ = List.map of_gexpr args in
                                              (* The upstream circuit pass materializes an inverse as its own PPM gadget.
         Resolve the exact name, including !rev!, so its actual widths and output
         records are used. An absent inverse definition is an undeclared call. *)
                                              match lenv_find lg nm with
                                              | Some l ->
                                                  let invocation =
                                                    try
                                                      Call_summary.instantiate ~source_base:c.src_base
                                                        ~actuals:as_ ~data_base:c.wire_off
                                                        ~start:(resource_cursors c) ~data_family:c.q_band.fam
                                                        ~logical_family:c.lanc_band.fam
                                                        ~self_rank:l.lself_rank l.lsummary
                                                    with Call_summary.Refused why ->
                                                      refuse "call `%s`: %s" nm why
                                                  in
                                                  let lab = c.lanc_next and cr = c.c_next in
                                                  let cenv = Call_summary.bindings invocation in
                                                  let inst (w : idx) : idx = fold (subst_idx cenv w) in
                                                  (* **The callee's outcomes become the caller's, in the caller's
             names.**

             Without this nothing crosses the call boundary:
               `mxDescending` writes source `c[cb+k]` and lands it in a fresh
               three-bit transversal parity band, then `ventCorrectAt` reads the
               same source slot in the caller and finds nothing — because
               `c_slots` is per-gadget and the call passes no result map.  A
               one-bit selector at the raw index would then be rebased by the
               consumer's own output cursor, so the guard would read a bit no
               measurement writes.

             Instantiation is exactly the two substitutions already in hand:
               the source index takes `cenv` (the call's arguments for the
               callee's formals) and nothing else — it is already an expression
               in the caller's namespace once the formals are gone — while the
               band takes `cenv` and then the caller's own record base `cr`,
               because the callee's bands are lowered 0-based and `cr` is what
               the call passes as `rv_recbase`.
             The depth becomes this call's, not the callee's: the band is now
               absolute in the caller, so a loop enclosing this call must move
               it, and a loop inside the callee already did its own shifting. *)
                                                  let inst_band (b : band) : band =
                                                    {
                                                      lo = fold (Add (cr, inst b.lo));
                                                      hi = fold (Add (cr, inst b.hi));
                                                    }
                                                  in
                                                  c.c_exports <-
                                                    List.map
                                                      (fun (e : cexport) ->
                                                        let e = protect_export_binder cenv cr e in
                                                        {
                                                          esrc = inst e.esrc;
                                                          esrc_reg = e.esrc_reg;
                                                          emaybe_written = e.emaybe_written;
                                                          eopaque = e.eopaque;
                                                          eunsupported_escape = e.eunsupported_escape;
                                                          ebnd =
                                                            (match e.ebnd with
                                                            | Some (v, blo, bhi) ->
                                                                Some (v, inst blo, inst bhi)
                                                            | None -> None);
                                                          eband = inst_band e.eband;
                                                          edepth = c.depth;
                                                        })
                                                      l.lcmap
                                                    @ c.c_exports;
                                                  (* Callee preparations update the same source ancilla register as
               caller preparations. Rebase only the allocated logical port;
               source slot expressions receive ordinary actual substitution. *)
                                                  c.anc_env <-
                                                    List.map
                                                      (function
                                                        | PreparedPort (source, patch, _) ->
                                                            PreparedPort
                                                              ( inst source,
                                                                fold (Add (lab, inst patch)),
                                                                c.depth )
                                                        | UncertainPort (source, why) ->
                                                            UncertainPort (Option.map inst source, why))
                                                      l.lamap
                                                    @ c.anc_env;
                                                  set_resource_cursors c (Call_summary.finish invocation);
                                                  ( Call (nm, Call_summary.arguments invocation),
                                                    l.ldrops,
                                                    n + 1 )
                                              | None ->
                                                  if List.mem nm declared then
                                                    (* Report the callee's own reason, not a guess about the graph. *)
                                                    match failure_of nm with
                                                    | Some why -> refuse "%s" (refused_callee nm why)
                                                    | None -> refuse "%s" (cyclic_gadget nm)
                                                  else refuse "%s" (undeclared_gadget nm))
                                          (* R1.8 — the one runtime-adaptive primitive.                          [A9] *)
                                          | (Cond (cs, body) | CondNot (cs, body)) as guard_node ->
                                              (* Resolved before the body is lowered.  A guard names a slot an earlier measurement
         wrote; resolving after would let the body's own measurement rebind it. *)
                                              let sel, dsel = read_record c cs in
                                              (* `when !m`: the same guard on the negated selector *)
                                              let sel =
                                                match guard_node with CondNot _ -> negate sel | _ -> sel
                                              in
                                              let exports_before = List.length c.c_exports in
                                              let anc_before = List.length c.anc_env in
                                              let saved_guards = !guard_stack in
                                              guard_stack := sel :: saved_guards;
                                              let result =
                                                Fun.protect
                                                  ~finally:(fun () -> guard_stack := saved_guards)
                                                  (fun () ->
                                                    match body with
                                                    (* Guard the complete nondestructive measurement protocol, including
         preparation, extraction, decoding, and split, for every arity. *)
                                                    | MeasP (pl, dst) ->
                                                        let prog, dr = lower_measp c pl dst in
                                                        (Guard ([ sel ], prog), drops_add dr dsel, n)
                                                    (* A4's whole point at this rule: a guarded frame is not
         "zero physical operations, therefore nothing".  It carries the outcome
         sign of everything downstream (A4c).  803 of the corpus's 880 `when`
         bodies are frame-only, and erasing the frame would erase every one of them. *)
                                                    | FrameP pl ->
                                                        let tgt = List.map (of_factor c) pl in
                                                        (Stmt (CondFrame ([ sel ], tgt)), dsel, n)
                                                    | FrameC _ ->
                                                        refuse
                                                          "FrameC has no signed angle in the OCaml source \
                                                           representation; it cannot be compiled as a Pauli \
                                                           frame"
                                                    (* `--opt uniform-fixups`: a guard whose body is one fused CX or CZ (the source's CCZ fix-ups; with `fuse-hcxh`
         also H_t CX(c,t) H_t) followed only by Pauli frames (a measured uncompute's flip of its ancilla) runs its data
         measurements on both outcomes (`uniform_fused`), then the frames under the guard *)
                                                    | _
                                                      when !uniform_fixups && capture = None
                                                           && guard_fused_frames body <> None ->
                                                        let ctrl, targ, frames =
                                                          Option.get (guard_fused_frames ~count:true body)
                                                        in
                                                        ( seq_all
                                                            (uniform_fused c sel ctrl targ
                                                            :: List.map
                                                                 (fun pl ->
                                                                   Stmt
                                                                     (CondFrame
                                                                        ([ sel ], List.map (of_factor c) pl)))
                                                                 frames),
                                                          dsel,
                                                          n )
                                                    | _ ->
                                                        let pb, db, n1 =
                                                          lower_in ?capture c declared lg n body
                                                        in
                                                        (* Retain nested and empty guard nodes for source-aligned replay.
             Declarations reserve body resources on both outcomes; only the
             instructions and active bindings depend on the selector. *)
                                                        (Guard ([ sel ], pb), drops_add db dsel, n1))
                                              in
                                              (* New writes are valid inside the guard. Once it closes, reading such a
         slot would need a phi selecting the old value on the false branch. *)
                                              let new_exports = List.length c.c_exports - exports_before in
                                              c.c_exports <-
                                                List.mapi
                                                  (fun i e ->
                                                    if i >= new_exports then e
                                                    else { e with emaybe_written = true })
                                                  c.c_exports;
                                              let new_anc = List.length c.anc_env - anc_before in
                                              c.anc_env <-
                                                List.mapi
                                                  (fun i port ->
                                                    if i >= new_anc then port
                                                    else
                                                      match port with
                                                      | PreparedPort (source, _, _) ->
                                                          UncertainPort
                                                            ( Some source,
                                                              "runtime-guarded preparation requires guarded \
                                                               lifetime/state selection" )
                                                      | UncertainPort
                                                          (src, "consumed by a destructive readout")
                                                        when markable sel ->
                                                          let id = !next_mark in
                                                          incr next_mark;
                                                          Hashtbl.add guarded_marks id (!cur_frame, sel);
                                                          UncertainPort
                                                            (src, guarded_prefix ^ string_of_int id)
                                                      | UncertainPort _ -> port)
                                                  c.anc_env;
                                              result
                                          (* Record parity.  The family c[e(v)] resolves, for the binder v in
     [0, n), through the same loop exports a guard uses: the reader's binder is
     scoped so the export's affine inversion and range check apply.  A family whose
     slot does not name the binder is one record, read in every trip.  The result
     lands in one fresh record bit. *)
                                          | ParityC (v, cnt, src, mask, dst) ->
                                              let n' = of_gexpr cnt in
                                              if List.exists (fun (b, _, _) -> String.equal b v) c.c_binders
                                              then
                                                refuse
                                                  "record-parity binder `%s` shadows an enclosing loop binder"
                                                  v;
                                              let scoped =
                                                { c with c_binders = (v, Lit 0, n') :: c.c_binders }
                                              in
                                              let sel, dsel = of_csite scoped src in
                                              let fixed = not (mentions v (of_gexpr src.cidx)) in
                                              (match sel with
                                              | Qec_ast.SelBits (_, b, _) when fixed || mentions v b.lo -> ()
                                              (* A family no statement of this unit writes (the caller's records, e.g. the
          outcomes a gadget measures before calling its phase fixup) is read from the
          kept source record register, one cell per trip, like any other such read. *)
                                              | Qec_ast.SelSrc (_, i) when fixed || mentions v i -> ()
                                              | _ ->
                                                  refuse
                                                    "record-parity family %s[%s] does not resolve to a \
                                                     per-trip band"
                                                    (Qppm_ast.creg_pretty src.creg)
                                                    (pp (fold (of_gexpr src.cidx))));
                                              let bits =
                                                { lo = c.c_next; hi = fold (Add (c.c_next, Lit 1)) }
                                              in
                                              c.c_next <- bits.hi;
                                              bind_slot c dst (SelBits (CRec, bits, c.depth));
                                              ( store_after dst
                                                  (SelBits (CRec, bits, c.depth))
                                                  (Stmt
                                                     (ParityRec (v, n', fold (of_gpred mask), [ sel ], bits))),
                                                dsel,
                                                n )
                                          (* R1.9 *)
                                          | MeasP (pl, dst) -> (
                                              match
                                                if capture = None then transversal_measurement c pl dst
                                                else None
                                              with
                                              | Some prog -> (prog, drops_zero, n)
                                              | None ->
                                                  let prog, dr = lower_measp c pl dst in
                                                  (prog, dr, n))
                                          | Meas (q, dst) ->
                                              let prog, dr =
                                                lower_measp c
                                                  [
                                                    {
                                                      Qppm_ast.reg = Qppm_ast.Q;
                                                      kind = Qppm_ast.Z;
                                                      qubit = q;
                                                      sel = None;
                                                    };
                                                  ]
                                                  { Qppm_ast.creg = Qppm_ast.C; cidx = dst }
                                              in
                                              (prog, dr, n)
                                          (* R1.11 / R1.12 *)
                                          | PrepMagic (sp, dst) ->
                                              let plan =
                                                Local_plan.preparation ~start:(resource_cursors c)
                                                  ~source:(of_gexpr dst) sp
                                              in
                                              (* Prepend in preparation order: the last CCZ port is the newest binding,
         matching ordinary sequential preparations and last-writer lookup. *)
                                              List.iter
                                                (fun (source, patch) ->
                                                  c.anc_env <-
                                                    PreparedPort (source, patch, c.depth) :: c.anc_env)
                                                (Local_plan.preparation_bindings plan);
                                              set_resource_cursors c (Local_plan.preparation_finish plan);
                                              (Local_plan.preparation_body plan, drops_zero, n)
                                          (* R1.13 — the one node that already names ranges.  `ppmRot` declares its
     resource as `with <magic> magic states anc[lo,hi) c[lo,hi)`. *)
                                          (* R1.13 — the rotation survives as an instruction.

     It is not lowered to `alloc; magic; free`, which would throw away the angle, the
     axis and the synthesis band.  A rotation at symbolic depth
     pi/2^exp has no fixed Clifford+T sequence — that is the whole reason
     `ppmrot` exists at the PPM layer — so the exponent is the instruction, and
     decomposing it discards the only thing that says which rotation this is.

     What this layer adds is `rounds`, computed from the declared code.  The
       source names its magic count and its two bands; it cannot name the round
       count, because that is a property of the code the program will run on. *)
                                          | PpmRot r ->
                                              let commuting = check_pauli_factors "rotation" r.paxis in
                                              let axis = List.map (of_factor c) r.paxis in
                                              let mg = of_gexpr r.pmagic in
                                              let lo = of_gexpr r.anc_lo and hi = of_gexpr r.anc_hi in
                                              let cl = of_gexpr r.c_lo and ch = of_gexpr r.c_hi in
                                              (match
                                                 Qec_rotation_resources.bands { lo; hi } { lo = cl; hi = ch }
                                               with
                                              | Ok () -> ()
                                              | Error message -> refuse "%s" message);
                                              (* Source bands are local to each service invocation. Translate both endpoints
         together, and reserve the whole interval before subsequent operations. *)
                                              let lo = fold (Add (c.anc_next, lo))
                                              and hi = fold (Add (c.anc_next, hi)) in
                                              let cl = fold (Add (c.c_next, cl))
                                              and ch = fold (Add (c.c_next, ch)) in
                                              c.anc_next <- hi;
                                              c.c_next <- ch;
                                              ( Stmt
                                                  (PpmRot
                                                     {
                                                       rneg = r.pneg;
                                                       rcommuting = commuting;
                                                       raxis = axis;
                                                       rexp = of_gexpr r.pexp;
                                                       rmagic = mg;
                                                       ranc = { lo; hi };
                                                       rbits = { lo = cl; hi = ch };
                                                       rrounds = Lit (Code.rounds c.code);
                                                     }),
                                                drops_zero (* Nothing is dropped. *),
                                                n )
                                          (* R1.14 / R1.15 — the frame survives.                              [A4a]

     A frame is not lowered to `Skip`.  A Pauli-frame update is classical
     bookkeeping costing zero physical operations, but it carries information: with
     `Skip` the corpus would have 2978 frame statements at .qppm, 0 at .qec, and 2291
     at .sysprog — the bottom layer's frame lines would come from
     information its own source does not contain.

     A `Frame` node still costs zero in every resource column.  It carries the
     outcome sign (A4c), which nothing else does. *)
                                          | FrameP pl ->
                                              (Stmt (Frame (List.map (of_factor c) pl)), drops_zero, n)
                                          | FrameC _ ->
                                              refuse
                                                "FrameC has no signed angle in the OCaml source \
                                                 representation; it cannot be compiled as a Pauli frame"
                                          (* R1.16 — REFUSED, and refusal is the conservative answer. *)
                                          | Gate _ ->
                                              refuse
                                                "`gate` has no .qec image.  X/CX/CCX are CIRCUIT leaves that \
                                                 have not been compiled to Pauli-product form; a CCX is not \
                                                 free — it costs magic — so lowering one to Skip would be a \
                                                 magic state nobody paid for.  Compile it with gateToPPM at \
                                                 the leaf."
                                          | Rot _ ->
                                              refuse
                                                "`rot` has no .qec image: a rotation at symbolic depth \
                                                 pi/2^e has no fixed Clifford+T decomposition, and depth <= \
                                                 2 is Clifford while depth >= 3 is not — a distinction no \
                                                 symbolic exponent settles.  A rotation whose angle really \
                                                 is a parameter is `ppmrot`, which R1.13 DOES lower."
                                          (* R1.17 — the shift is applied, not refused.  The `.qppm` need not thread
     the offset as a formal: "a .qec address is family[block][logical], so there is no flat
     wire space to shift" is true of the target and irrelevant to the source.
     `@ shift(e)` shifts the source's flat index, and `of_factor` is what resolves a
     flat index into an address - so the offset composes there, before resolution,
     and the enclosed block needs no change at all.  Nested shifts add, which is what
     nesting means. *)
                                          | Embed (off, body) ->
                                              let e = of_gexpr off in
                                              let saved = c.wire_off in
                                              c.wire_off <- fold (Add (saved, e));
                                              let prog, dr, n' = lower_in ?capture c declared lg n body in
                                              c.wire_off <- saved;
                                              (prog, dr, n')))))))))))
