(* R1, a loop of guarded CNOTs with one control as one fan-out (`fuse-fanout`). *)

open Gexpr
open Qppm_ast
open Qec_ast
open Lowering_context
open Operand_lowering
open Measurement_lowering
open Fused_two_qubit

(* Opt-in fan-out fusion (FORMALRV_FUSE_FANOUT=1).  A loop
     for v in [lo, hi): if P(v): <ppmc's CX(c, t(v))>
   whose control does not mention v and whose target does is one CNOT from c to
   every selected t(v):
     |+>_x; M(Z_c Z_x) -> m1; M(X_x * PROD_{v, P(v)} X_t(v)) -> m2; M(Z_x) -> m3;
     frames Z_c^m2 and, for every selected v, X_t(v)^(m1 xor m3).
   The product is the symbolic-arity primitive (Qec_ast.fan).
   Distinct targets and c <> t(v) are the source's own requirements; they are
   counted as obligations, as for the single fused CX. *)
let fuse_fanout_enabled = Optional_passes.fuse_fanout.cell
let fused_fanout_count = ref 0

let fanout_target (v : string) (body : ast) : (pfactor * pfactor) option =
  match spine_take 17 body with
  | Some (items, Nop) -> (
      match match_fused items with
      | Some (FusedCX, ctrl, targ)
        when (not (mentions v (of_gexpr ctrl.qubit))) && mentions v (of_gexpr targ.qubit) ->
          Some (ctrl, targ)
      | _ -> None)
  | _ -> None

(* A sound natural-number interval [low, high] (both inclusive) of `e` over `v` in [lo, hi),
   hi > lo, with every other variable fixed.  `Sub` is monus (increasing in its first argument,
   decreasing in its second), `Div`/`Mod` by a divisor that does not mention `v`; anything else
   that mentions `v` (a table read, a power with `v` in it, a conditional) has no interval here:
   `None`, and the caller keeps the per-member form.  Used for `over FAM[PLO,PHI)`. *)
let rec fan_interval (v : string) (lo : idx) (hi : idx) (e : idx) : (idx * idx) option =
  let mentions_v x = mentions v x in
  if not (mentions_v e) then Some (e, e)
  else
    match e with
    | Var x when x = v -> Some (lo, fold (Sub (hi, Lit 1)))
    | Add (a, b) ->
        Option.bind (fan_interval v lo hi a) (fun (al, ah) ->
            Option.map (fun (bl, bh) -> (fold (Add (al, bl)), fold (Add (ah, bh)))) (fan_interval v lo hi b))
    | Sub (a, b) ->
        Option.bind (fan_interval v lo hi a) (fun (al, ah) ->
            Option.map (fun (bl, bh) -> (fold (Sub (al, bh)), fold (Sub (ah, bl)))) (fan_interval v lo hi b))
    | Mul (a, b) ->
        Option.bind (fan_interval v lo hi a) (fun (al, ah) ->
            Option.map (fun (bl, bh) -> (fold (Mul (al, bl)), fold (Mul (ah, bh)))) (fan_interval v lo hi b))
    | Div (a, d) when not (mentions_v d) ->
        Option.map (fun (al, ah) -> (fold (Div (al, d)), fold (Div (ah, d)))) (fan_interval v lo hi a)
    | Mod (a, m) when not (mentions_v m) ->
        (* a % m <= m - 1 when 0 < m, and a % 0 = a: the upper end is a bracket on 0 < m *)
        Option.map
          (fun (_, ah) ->
            let pos = Sub (Lit 1, Sub (Lit 1, m)) in
            (Lit 0, fold (Add (Mul (pos, Sub (m, Lit 1)), Mul (Sub (Lit 1, m), ah)))))
          (fan_interval v lo hi a)
    | _ -> None

let lower_fanout ?(select : idx option) (c : ctx) (v : string) (lo : gexpr) (hi : gexpr) (pred : gpred)
    (ctrl : pfactor) (targ : pfactor) : prog =
  let lo' = of_gexpr lo and hi' = of_gexpr hi in
  let cf = of_factor c ctrl in
  let tf = of_factor { c with c_binders = (v, lo', hi') :: c.c_binders } targ in
  let start = resource_cursors c in
  let block = { lo = start.logical; hi = fold (Add (start.logical, Lit 1)) } in
  set_resource_cursors c { start with logical = block.hi };
  let port kind =
    {
      lfam = c.lanc_band.fam;
      patch = block.lo;
      logical = Lit 0;
      lkind = kind;
      bound_depth = c.depth;
      lsel = None;
    }
  in
  let unbound = { Qppm_ast.cidx = Lit 0; creg = Qppm_ast.M } in
  let surgery tgt =
    let protocol =
      match c.layout with
      | None -> Local_plan.measurement_protocol ~code:c.code ~commuting:true tgt
      | Some fs ->
          Local_plan.measurement_protocol_for_families
            ~code_of:(Code_layout.code_for fs ~ancilla:c.code)
            ~commuting:true tgt
    in
    let plan =
      Local_plan.place_measurement ~start:(resource_cursors c)
        ~block_name:(Printf.sprintf "LogicDataMerged%d" c.blk_next)
        ~destination:unbound protocol
    in
    set_resource_cursors c (Local_plan.measurement_finish plan);
    c.blk_next <- c.blk_next + 1;
    let _, sel = Local_plan.measurement_binding ~depth:c.depth plan in
    (Local_plan.measurement_body plan, sel)
  in
  let zz, m1 = surgery [ cf; port Z ] in
  (* The fan-out product and its resources: one helper, 2*rounds checks and
     outcomes, and extraction for 1 + (hi - lo) parents. *)
  let rounds = Code.rounds c.code in
  let per_round = Code.check_count c.code in
  (* `over FAM[PLO,PHI)`: with k > 1 logical qubits per block the
     members are not distinct blocks, so the family is extracted per block of its members' block
     range instead of per member.  Only with one declared code (no layout), k > 1, a member family
     that is not the fixed parent's, and an interval for the member's block index. *)
  let fixed_family = c.lanc_band.fam in
  (* The member's block is `(N(v))/D`.  Split N into the addends that mention `v` and the rest
     (placement bases such as `rv_database` among them): the block index of member v lies in
     [L/D, (L + S)/D] with L = N at the low ends of the v-addends and S = the sum of their
     interval widths.  That range has at most S/D + 2 blocks whatever L is, so the band's width,
     (1 + S/D + 2) x rounds x checks, depends on no placement base (a call summary refuses one
     that does); only the printed range start does.  The +2 covers a range straddling two block
     boundaries; at an alignment where it does not, one block more is extracted (stated). *)
  let range_count =
    if c.layout <> None || c.code.Code.k <= 1 || tf.lfam = fixed_family then None
    else
      match tf.patch with
      | Div (num, d) when not (mentions v d) ->
          let rec addends = function Add (a, b) -> addends a @ addends b | e -> [ e ] in
          let parts = addends num in
          let vparts = List.filter (mentions v) parts in
          let ivs = List.map (fan_interval v lo' hi') vparts in
          if vparts = [] || List.mem None ivs then None
          else
            let ivs = List.map Option.get ivs in
            let width = fold (List.fold_left (fun a (l, h) -> Add (a, Sub (h, l))) (Lit 0) ivs) in
            let low =
              fold
                (List.fold_left
                   (fun a p ->
                     match List.assq_opt p (List.combine vparts ivs) with
                     | Some (l, _) -> Add (a, l)
                     | None -> Add (a, p))
                   (Lit 0) parts)
            in
            let count = fold (Add (Div (width, d), Lit 2)) in
            (* a placement base (`rv_...`) in the count, or a form not walked here, keeps the
               per-member band *)
            let rec hidden = function
              | Lit _ -> false
              | Var x -> String.length x >= 3 && String.sub x 0 3 = "rv_"
              | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
                  hidden a || hidden b
              | Arr (_, e) | TableMax (_, e) -> hidden e
              | _ -> true
            in
            let hidden = hidden count in
            if hidden then None
            else
              (* The printed shape is load-bearing: PLO = L/D and PHI = L/D + S/D + 2, the same
                 numerator L and divisor D.  The staged compiler's P2 proves coverage from it
                 (numerators under the common divisor); change it only together with P2. *)
              let start = fold (Div (low, d)) in
              Some ((tf.lfam, { lo = start; hi = fold (Add (start, count)) }), count)
      | _ -> None
  in
  let range = Option.map fst range_count in
  let parents =
    match range_count with
    | None -> fold (Add (Lit 1, Sub (hi', lo')))
    | Some (_, count) -> fold (Add (Lit 1, count))
  in
  let at = resource_cursors c in
  let helper = { lo = at.physical; hi = fold (Add (at.physical, Lit 1)) } in
  let checks = { lo = helper.hi; hi = fold (Add (helper.hi, Lit (2 * rounds))) } in
  let width = fold (Mul (parents, Lit (rounds * per_round))) in
  let workspace = { lo = checks.hi; hi = fold (Add (checks.hi, width)) } in
  let outcome = { lo = at.records; hi = fold (Add (at.records, Lit (2 * rounds))) } in
  let syndrome = { lo = at.syndrome; hi = fold (Add (at.syndrome, width)) } in
  set_resource_cursors c
    {
      syndrome = syndrome.hi;
      physical = workspace.hi;
      logical = at.logical;
      records = outcome.hi;
      source = at.source;
    };
  let fmask = fold (of_gpred pred) in
  (* `mask=input` is printed with the per-block form (`over`), the families whose product the
     staged compiler can take from host-input selection bits; elsewhere the text is unchanged. *)
  let finput = range <> None && reads_array fmask in
  (* With `mask=input`, each execution of this merge reads its own hi - lo source cells: the source
     cursor advances by the member count, and the cells are absolute (`rv_srcbase + cursor`). *)
  let fsrc =
    if not finput then None
    else begin
      let now = resource_cursors c in
      set_resource_cursors c { now with source = fold (Add (now.source, Sub (hi', lo'))) };
      Some (fold (Add (c.src_base, now.source)))
    end
  in
  let fam = { fbinder = v; flo = lo'; fhi = hi'; fmask; ffactor = tf; finput; fsrc; frec = select } in
  (* One canonical merge whose target is the fixed factor and the family; its
     extraction, decodes and split as for any merge. *)
  let fixed = [ port X ] in
  let merged =
    {
      mty =
        (match c.layout with None -> Code.merged_type_name c.code 1 | Some _ -> Qec_families.merged_name 1);
      mname = Printf.sprintf "LogicDataMerged%d" c.blk_next;
      manc = helper;
      mcheck_anc = checks;
      mout = outcome;
      mcommuting = true;
      mfan = Some fam;
    }
  in
  c.blk_next <- c.blk_next + 1;
  let extraction =
    {
      eblk = { fam = merged.mname; blk = Lit 0; log = Lit 0 };
      edst = syndrome;
      eblocks = List.length fixed;
      eanc = Some workspace;
      eparents = Some fixed;
      ephase = None;
      erange = range;
    }
  in
  let fanout =
    seq_all
      [
        Stmt (Alloc (APhys, helper));
        Stmt (PrepPlus helper);
        Stmt (Alloc (APhys, checks));
        Stmt (MergeOp (fixed, Some merged));
        Stmt (Extract (Lit rounds, Some extraction));
        Stmt (Decode (Lit rounds, Some (CSyn, syndrome)));
        Stmt (Decode (Lit rounds, Some (CRec, outcome)));
        Stmt (Split (Some { sblk = merged.mname; yields = fixed }));
      ]
  in
  let m2 = SelBits (CRec, { lo = fold (Sub (outcome.hi, Lit 2)); hi = outcome.hi }, c.depth) in
  let readout, m3 =
    match Code.logical_row c.code Code.PZ 0 with
    | Some row
      when own_block_read c
           && (c.code.Code.k = 1 || !(Optional_passes.port_read_any_k.cell))
           && Code.uniform_kind row = Some Code.PZ
           && not row.Code.negative ->
        let at = resource_cursors c in
        let width = List.length (Code.support row) in
        let bits = { lo = at.records; hi = fold (Add (at.records, Lit width)) } in
        set_resource_cursors c { at with records = bits.hi };
        ( seq_all [ Stmt (MeasLogical (port Z, bits)); Stmt (Decode (Lit 1, Some (CRec, bits))) ],
          SelBits (CRec, bits, c.depth) )
    | _ -> surgery [ port Z ]
  in
  let guard = Printf.sprintf "rv_fan_g%d" c.blk_next in
  seq_all
    [
      Stmt (Alloc (ALogical, block));
      Stmt (PrepState (PSPlus, PFresh block));
      zz;
      fanout;
      readout;
      Stmt (CondFrame ([ m2 ], [ cf ]));
      (let frames = seq_all [ Stmt (CondFrame ([ m1 ], [ tf ])); Stmt (CondFrame ([ m3 ], [ tf ])) ] in
       ForRange
         ( v,
           lo',
           hi',
           match select with
           | None -> ForRange (guard, Lit 0, fam.fmask, frames)
           | Some sel ->
               let bit = fold (Add (sel, Sub (Var v, lo'))) in
               Guard ([ SelBits (CRec, { lo = bit; hi = fold (Add (bit, Lit 1)) }, c.depth) ], frames) ));
    ]
