(* P2 expand, guards, and the resource states that the machine serves. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Expand_ladders
open Expand_checks
open Expand_maintenance
open Expand_extract

(* A runtime if/else (negated selectors, design 4.2)

   The listing's guards are conjunctions of positive parities, so a negated selector is lowered
   in two general forms:

   * Frames.  `when ... not m ...: frames` is the same frames without `not m`, then again under
     `m`: Pauli frame updates compose by XOR, so a frame applied twice is none, and the two
     together apply the frames exactly when `m` is 0.
   * A complementary readout pair.  `when s: measure P[k] -> a` next to `when not s:
     measure Q[k] -> b` (either order, each branch optionally decoding its own band), on one
     logical-ancilla block, P and Q in {X, Z}.  A readout consumes the block, and the VM
     refuses consuming qubits inside a guard, so the pair is one unconditional readout: an H on
     every qubit of either representative's support, guarded by s when P <> Q, then every one
     of them measured in Q's basis (H turns a Q-basis measurement into a P-basis one).  Band a
     gets the P support's outcomes and band b the Q support's; the band of the branch not taken
     holds outcomes whose readers are guarded out.  Both decodes run. *)
let readout_of (p : Qec_ast.prog) : (Qec_ast.lfactor * Qec_ast.band * bool) option =
  let rec flat = function Qec_ast.Seq (a, b) -> flat a @ flat b | Qec_ast.Skip -> [] | x -> [ x ] in
  match flat p with
  | [ Qec_ast.Stmt (Qec_ast.MeasLogical (f, b)) ] -> Some (f, b, false)
  | [ Qec_ast.Stmt (Qec_ast.MeasLogical (f, b)); Qec_ast.Stmt (Qec_ast.Decode (_, Some (Qec_ast.CRec, d))) ]
    when fold d.Qec_ast.lo = fold b.Qec_ast.lo && fold d.Qec_ast.hi = fold b.Qec_ast.hi ->
      Some (f, b, true)
  | _ -> None

let readout_pair (a : Qec_ast.prog) (b : Qec_ast.prog) =
  let pair s x y =
    match (readout_of x, readout_of y) with
    | Some ((f, _, _) as rx), Some ((g, _, _) as ry)
      when f.Qec_ast.lfam = g.Qec_ast.lfam && fold f.Qec_ast.patch = fold g.Qec_ast.patch ->
        Some (s, rx, ry)
    | _ -> None
  in
  match (a, b) with
  | Qec_ast.Guard ([ s ], x), Qec_ast.Guard ([ Qec_ast.SelNot s2 ], y)
  | Qec_ast.Guard ([ Qec_ast.SelNot s2 ], y), Qec_ast.Guard ([ s ], x)
    when s = s2 && match s with Qec_ast.SelNot _ -> false | _ -> true ->
      pair s x y
  | _ -> None

let complementary_readouts = ref 0

let expand_readout_pair (e : env) (s : Qec_ast.csel) ((fa, ba, da) : Qec_ast.lfactor * Qec_ast.band * bool)
    ((fb, bb, db) : Qec_ast.lfactor * Qec_ast.band * bool) : prog =
  if not (is_port fa) then refuse "a complementary readout pair is lowered for logical-ancilla blocks only";
  if e.code.Code.k <> 1 || fold fa.Qec_ast.logical <> Lit 0 || fold fb.Qec_ast.logical <> Lit 0 then
    refuse "a complementary readout pair reads logical 0 of a k=1 code";
  let support (f : Qec_ast.lfactor) (b : Qec_ast.band) =
    let row = factor_row e.code f.Qec_ast.lkind 0 in
    let basis =
      match (f.Qec_ast.lkind, Code.uniform_kind row, row.Code.negative) with
      | Qppm_ast.Z, Some Code.PZ, false -> Sys_ast.BZ
      | Qppm_ast.X, Some Code.PX, false -> Sys_ast.BX
      | _ ->
          refuse "a complementary readout needs positive uniform X or Z representatives (code `%s`)"
            e.code.Code.name
    in
    let supp = Code.support row in
    require_width "logical readout band" b (Lit (List.length supp));
    (supp, basis)
  in
  let sa, basis_a = support fa ba and sb, basis_b = support fb bb in
  incr complementary_readouts;
  let union = List.sort_uniq compare (sa @ sb) in
  (* every qubit of the block turns with the readout's basis, as every qubit is read *)
  let flip =
    if basis_a = basis_b then Skip
    else
      Guard ([ sel_band e s ], seq_all (List.init e.code.Code.n (fun q -> Op (G1 ("H", block_qubit e fa q)))))
  in
  let reads f supp (b : Qec_ast.band) =
    List.mapi
      (fun i q -> Op (Meas (basis_b, block_qubit e f q, BQ (Rec, fold (Add (b.lo, Lit i)), Lit 1))))
      supp
  in
  let decode (b : Qec_ast.band) = Op (Decode (Lit 1, [ BQ (Rec, b.lo, width_of b) ], None)) in
  seq_all
    ([ Op (Frame ([ sel_band e s ], [])); flip ]
    @ reads fa sa ba @ reads fb sb bb
    @ rest_of_block e fa e.code basis_b union
    @ if da || db then [ decode ba; decode bb ] else [])

(* A guard whose body is Pauli frames only. *)
let rec frames_only = function
  | Qec_ast.Seq (a, b) -> frames_only a && frames_only b
  | Qec_ast.Skip | Qec_ast.Stmt (Qec_ast.Frame _ | Qec_ast.CondFrame _) -> true
  | Qec_ast.Guard (_, b) -> frames_only b
  | _ -> false

(* `when sels: frames` with a negated selector in `sels`: the frames without it, then again
   under the positive selector. *)
let rec positive_frame_guards (sels : Qec_ast.csel list) (body : Qec_ast.prog) : Qec_ast.prog =
  match List.partition (function Qec_ast.SelNot _ -> true | _ -> false) sels with
  | [], _ -> Qec_ast.Guard (sels, body)
  | (Qec_ast.SelNot m as n) :: _, _ ->
      let rest = List.filter (fun x -> x != n) sels in
      let without = if rest = [] then body else positive_frame_guards rest body in
      Qec_ast.Seq (without, positive_frame_guards (m :: rest) body)
  | _ -> Qec_ast.Guard (sels, body)

(* A system request for one resource state (design rule: the machine serves resource states):
   kind 0 |T>, 1 |CCZ>, 2 |AutoCCZ>, 3 |Y+>, delivered encoded into the [out_q] qubits
   [site 0 ..] of group [g] by the kind's factory contract, which fixes its workspace, footprint
   and latency. *)
let request_state (e : env) (kind : int) ~(out_q : int) (g : string) (site : int -> idx) : prog =
  let factory = Sysc_machine.factory_for e.machine kind in
  let supply = Sysc_machine.slot_ns e.machine kind <> None in
  let hold_ns =
    if supply then Sysc_machine.factory_field factory "latency" else Sysc_machine.magic_hold e.machine kind
  in
  (match Factory_decl.check_request ~output_qubits:out_q ~hold_ns factory with
  | Ok () -> ()
  | Error m -> refuse "%s" m);
  let out = List.init out_q (fun i -> QG (g, site i)) in
  (* `factory-supply`: the factories' workspace is carried for the whole run, not by the request *)
  if supply then Op (Magic (kind, out, []))
  else
    let wq = Factory_decl.workspace_qubits factory in
    let w = fresh e "f" in
    seq (Def (w, Lit wq, GWork)) (Op (Magic (kind, out, List.init wq (fun i -> QG (w, Lit i)))))

(* `transversal G A B` (docs/design/TRANSVERSAL_GATES.md): the physical ops the certificate
   conjugated (`Sysc_transversal.two_block_ops`): for a direct gate qubit i of A with qubit i of B,
   one loop over the block; through H̄, its layer on one block, the CX pairs through the tracked
   layout, the inverse layer.  Admitted only when both blocks have one code whose transversal G is
   certified and are not one block; a block is a data block or a `LogicalAncilla` port, addressed
   as every factor is (`block_qubit_at`).  P4 puts a route before each of its two-qubit gates, as
   before every gate between patches: the route is where the blocks are brought together, on every
   architecture.  The syndrome rounds after the gate are the `.qec`'s own `extract` statements. *)
(* `coverLayer<K>__<Code>(sel, cw, dbase)`: alternative j lays the block at `cw` over row K[j] of
   the block at `dbase`: with q_0 < q_1 < .. the row's sites, one CNOT between covering qubit
   `cw + i` and `dbase + q_i`, the cover the control for K = X and the target for K = Z.  The
   formals follow the fan helper's: `cw` is the covering block's base, a band of
   `fan_widths` qubits (the heaviest row's) to the header and contract derivations. *)
let cover_name ?tag kind = cover_prefix ^ kind_name kind ^ tag_suffix tag

let cover_sites (code : Code.block) (kind : Qppm_ast.pkind) (j : int) : int list =
  List.sort compare (Code.support (factor_row code kind j))

let cover_helper (code : Code.block) (kind : Qppm_ast.pkind) : unit_ =
  {
    uname = cover_name ?tag:(code_tag code) kind;
    uformals = [ "sel"; "cw"; "dbase" ];
    ubody =
      Cases
        ( Var "sel",
          List.init code.Code.k (fun j ->
              ( j,
                seq_all
                  (List.mapi
                     (fun i q ->
                       let c = QP (fold (Add (Var "cw", Lit i))) and d = helper_block ~port:false q in
                       if kind = Qppm_ast.X then shared_g2 "CNOT" c d else shared_g2 "CNOT" d c)
                     (cover_sites code kind j)) )) );
    uprogram = false;
  }

(* the group of a covering block and its statement, for `cover-overlap` ([cover_groups]) *)
let note_cover (e : env) (cover : Qec_ast.lfactor) (s : Qec_ast.stmt) : unit =
  let group = if is_port cover then Some (fst (port_of e cover.Qec_ast.patch)) else None in
  cover_groups :=
    (e.unit_name, group, String.concat " " (Qec_print.stmt_lines e.data_family s)) :: !cover_groups

(* `transversal CX F[e] X[G[b][j]] ..` and `transversal CX Z[G[b][j]] .. F[e]`
   (docs/design/COVER_ACCESS_PROPOSAL.md): the certified pairs of `Sysc_transversal.realise_cover`,
   one CNOT a pair, the cover the control for X rows and the target for Z rows.  The pairs touch
   distinct qubits, so the layer is one moment; P4 puts its route before it.  One row whose index
   is not a number in this unit calls the row's alternative of `coverLayer<K>`, every alternative
   certified for the cover's code. *)
let expand_cover (e : env) (gate : string) (cover : Qec_ast.lfactor) (letter : Qppm_ast.pkind)
    (rows : Qec_ast.ltarget) : prog =
  if gate <> "CX" then refuse "a block and logical rows take `transversal CX`, not `transversal %s`" gate;
  let first = List.hd rows in
  if
    List.exists
      (fun (r : Qec_ast.lfactor) ->
        r.Qec_ast.lfam <> first.Qec_ast.lfam || not (lit_eq r.Qec_ast.patch first.Qec_ast.patch))
      rows
  then refuse "%s: the logical rows a block is laid over lie on one block" e.unit_name;
  if List.exists (fun (r : Qec_ast.lfactor) -> r.Qec_ast.lsel <> None) rows then
    refuse "%s: a block laid over record-selected rows is not lowered yet" e.unit_name;
  if cover.Qec_ast.lfam = first.Qec_ast.lfam && lit_eq cover.Qec_ast.patch first.Qec_ast.patch then
    refuse "%s: a block cannot be laid over its own rows" e.unit_name;
  let pauli = match letter with Qppm_ast.X -> Code.PX | _ -> Code.PZ in
  let ccode = factor_code e cover and dcode = factor_code e first in
  note_cover e cover
    (Qec_ast.Transversal { tgate = gate; tblocks = Qec_ast.cover_operands cover letter rows });
  match (rows, List.map (fun (r : Qec_ast.lfactor) -> fold r.Qec_ast.logical) rows) with
  | [ row ], [ label ] when match label with Lit _ -> false | _ -> true ->
      if is_port row then
        refuse "%s: a block laid over a row of an encoded ancilla block, the row %s not a number here"
          e.unit_name (pp label);
      (* every alternative is certified for this cover's code, and is the helper's arm *)
      for j = 0 to dcode.Code.k - 1 do
        match Sysc_transversal.realise_cover ccode dcode pauli [ j ] with
        | Error m -> refuse "%s: row %d: %s" e.unit_name j m
        | Ok pairs ->
            if pairs <> List.mapi (fun i q -> (i, q)) (cover_sites dcode letter j) then
              refuse "%s: row %d: the certified pairs are not the row's sites in order" e.unit_name j
      done;
      let name = cover_name ?tag:(code_tag dcode) letter in
      need_helper (lazy (cover_helper dcode letter)) name;
      let width = Option.value ~default:0 (Sysc_transversal.heaviest_row dcode pauli) in
      Hashtbl.replace fan_widths name width;
      Call (name, [ label; block_base e cover; block_base e row ])
  | _, labels -> (
      let labels =
        List.map
          (function
            | Lit l -> l
            | x ->
                refuse "%s: a block laid over several rows, the row %s not a number here, is not lowered"
                  e.unit_name (pp x))
          labels
      in
      match Sysc_transversal.realise_cover ccode dcode pauli labels with
      | Error m -> refuse "%s: %s" e.unit_name m
      | Ok pairs ->
          seq_all
            (List.map
               (fun (i, site) ->
                 let c = block_qubit e cover i and d = block_qubit e first site in
                 if letter = Qppm_ast.X then Op (G2 ("CNOT", c, d)) else Op (G2 ("CNOT", d, c)))
               pairs))

(* `transversal CX F[e] PROD v from lo to hi if mask . X[G[b][j]]` (COVER_ACCESS_PROPOSAL, D): the
   block F[e] laid over the union of the family's rows, the pairs those of
   `Sysc_transversal.realise_cover_union` (covering qubit i with the i-th qubit of the union, every
   row certified through its own pairs).  The CNOT of a pair runs when an odd number of the rows
   with mask 1 hold its data qubit: a `case` on the parity of those rows' masks, its one arm the
   gate.  The pairs touch distinct qubits; a `case` is a barrier of the scheduler unless
   `pack-loops` and `case-windows` place it as an item, and the layer is then one moment. *)
let expand_cover_fan (e : env) (gate : string) (cover : Qec_ast.lfactor) (fn : Qec_ast.fan) : prog =
  if gate <> "CX" then
    refuse "a block and a family of logical rows take `transversal CX`, not `transversal %s`" gate;
  let first, labels =
    match Qec_ast.fan_rows fn with
    | Some rows -> rows
    | None ->
        refuse
          "%s: a block is laid over a family of X rows of one block, its bounds, its block and every row \
           numbers here and no row twice, under a parameter mask"
          e.unit_name
  in
  if is_port first then
    refuse "%s: a block laid over a family of rows of an encoded ancilla block" e.unit_name;
  if cover.Qec_ast.lfam = first.Qec_ast.lfam && lit_eq cover.Qec_ast.patch first.Qec_ast.patch then
    refuse "%s: a block cannot be laid over its own rows" e.unit_name;
  let ccode = factor_code e cover and dcode = factor_code e first in
  note_cover e cover (Qec_ast.TransversalFan { ugate = gate; ucover = cover; ufan = fn });
  match Sysc_transversal.realise_cover_union ccode dcode Code.PX labels with
  | Error m ->
      refuse "%s: transversal CX between a block of `%s` and a family of logical X rows of `%s`: %s"
        e.unit_name ccode.Code.name dcode.Code.name m
  | Ok pairs ->
      let lo = match fold fn.Qec_ast.flo with Lit lo -> lo | _ -> 0 in
      (* the masks of the rows that hold each data qubit of the union *)
      let holders : (int, idx list) Hashtbl.t = Hashtbl.create 256 in
      List.iteri
        (fun k label ->
          let mask = fold (subst_idx [ (fn.Qec_ast.fbinder, Lit (lo + k)) ] fn.Qec_ast.fmask) in
          List.iter
            (fun q ->
              Hashtbl.replace holders q (mask :: Option.value ~default:[] (Hashtbl.find_opt holders q)))
            (cover_sites dcode Qppm_ast.X label))
        labels;
      seq_all
        (List.map
           (fun (i, q) ->
             let present =
               match List.rev (Option.value ~default:[] (Hashtbl.find_opt holders q)) with
               | [] -> Lit 0
               | [ m ] -> m
               | m :: ms -> Mod (List.fold_left (fun a b -> Add (a, b)) m ms, Lit 2)
             in
             let gate = Op (G2 ("CNOT", block_qubit e cover i, block_qubit e first q)) in
             match fold present with Lit 0 -> Skip | Lit 1 -> gate | p -> Cases (p, [ (1, gate) ]))
           pairs)

let expand_transversal (e : env) (gate : string) (blocks : Qec_ast.ltarget) : prog =
  match Qec_ast.transversal_form blocks with
  | Qec_ast.TCover { cover; letter; rows } -> expand_cover e gate cover letter rows
  | Qec_ast.TBlocks _ -> (
      match blocks with
      | [ fa; fb ] ->
          let ca = factor_code e fa and cb = factor_code e fb in
          if ca.Code.name <> cb.Code.name then
            refuse "transversal %s needs both blocks of one code, not `%s` and `%s`" gate ca.Code.name
              cb.Code.name;
          if fa.Qec_ast.lfam = fb.Qec_ast.lfam && lit_eq fa.Qec_ast.patch fb.Qec_ast.patch then
            refuse "transversal %s on one block twice" gate;
          let n = ca.Code.n in
          let ops =
            match Sysc_transversal.realise ca gate with
            | Error m -> refuse "%s" m
            | Ok r -> (
                match Sysc_transversal.two_block_ops n gate r with
                | Ok ops -> ops
                | Error m -> refuse "transversal %s: %s" gate m)
          in
          (* `transversal-layers`: one gate names two blocks (its own refusal above, and a qubit of a
         gate cannot be its own partner), so its ops are told apart whatever the blocks' addresses;
         a pairing a relabelling made non-affine then runs as one layer too.  This only tells the
         scheduler: the VM decides every overlap itself. *)
          if !transversal_layers && (not (is_port fa)) && not (is_port fb) then
            Address_separation.declare_apart (block_base e fa) (block_base e fb) n;
          (* The certified op list (`Sysc_transversal.two_block_ops`; qubit q < n of A, else q - n of B),
         emitted in order.  A run of one 1q gate over every qubit of one block (any order: the
         gates commute) and a run of one 2q gate pairing qubit i of A with qubit i of B are loops;
         anything else (the pairs a relabelling made non-affine) is written out op by op. *)
          let block k = if k = 0 then fa else fb in
          let qubit q = block_qubit_at e (block (q / n)) (Lit (q mod n)) in
          let rec take k l =
            if k = 0 then Some ([], l)
            else match l with [] -> None | x :: t -> Option.map (fun (a, b) -> (x :: a, b)) (take (k - 1) t)
          in
          let loop_of g run =
            let qs = List.map snd run in
            if List.exists (fun (g', _) -> g' <> g) run then None
            else if List.for_all (fun q -> List.length q = 1) qs then
              let sorted = List.sort compare (List.concat qs) in
              let k = List.hd sorted / n in
              if sorted <> List.init n (fun i -> (k * n) + i) then None
              else
                let v = fresh e "rv_tv" in
                Some (For (v, Lit 0, Lit n, Op (G1 (g, block_qubit_at e (block k) (Var v)))))
            else if qs = List.init n (fun i -> [ i; n + i ]) then (
              let v = fresh e "rv_tv" in
              if !transversal_layers then Hashtbl.replace independent_binders v ();
              Some
                (For (v, Lit 0, Lit n, Op (G2 (g, block_qubit_at e fa (Var v), block_qubit_at e fb (Var v))))))
            else None
          in
          let rec emit acc = function
            | [] -> seq_all (List.rev acc)
            | (g, qs) :: tl as l -> (
                match
                  Option.bind (take n l) (fun (run, rest) -> Option.map (fun p -> (p, rest)) (loop_of g run))
                with
                | Some (p, rest) -> emit (p :: acc) rest
                | None ->
                    let p =
                      match qs with
                      | [ q ] -> Op (G1 (g, qubit q))
                      | [ a; b ] -> Op (G2 (g, qubit a, qubit b))
                      | _ -> refuse "transversal %s: an op %s of arity %d" gate g (List.length qs)
                    in
                    emit (p :: acc) tl)
          in
          emit [] ops
      | [ f ]
        when match Sysc_transversal.realise (factor_code e f) gate with
             | Ok (Sysc_transversal.Declared { Code.trelabel = None; _ }) -> true
             | _ -> false -> (
          (* a declared gate with no move: its certified ops on the block, in order *)
          match Sysc_transversal.realise (factor_code e f) gate with
          | Ok (Sysc_transversal.Declared g) ->
              seq_all
                (List.map
                   (fun (o, qs) ->
                     match qs with
                     | [ q ] -> Op (G1 (o, block_qubit_at e f (Lit q)))
                     | [ a; b ] -> Op (G2 (o, block_qubit_at e f (Lit a), block_qubit_at e f (Lit b)))
                     | _ -> refuse "transversal %s: an op %s of arity %d" gate o (List.length qs))
                   g.Code.tops)
          | _ -> assert false)
      | f :: _ -> (
          match Sysc_transversal.admits (code_of_family e f.Qec_ast.lfam) gate with
          | Error m -> refuse "%s" m
          | Ok () ->
              refuse "transversal %s on one block is not expanded yet (it moves the block's layout)" gate)
      | [] -> refuse "transversal %s names no block" gate)

let expand_prepare (e : env) (st : Qec_ast.pstate) (dst : Qec_ast.pdest) : prog =
  (* a fresh block of the file's code, or of a declared one (`LogicalAncilla@CODE`) *)
  let typed =
    match dst with Qec_ast.PFreshOf (code, _) -> Some (code_of_family e (Qec_ast.lanc_of code)) | _ -> None
  in
  let code = Option.value typed ~default:e.code in
  let n = code.Code.n in
  match dst with
  | Qec_ast.PFresh b | Qec_ast.PFreshOf (_, b) -> (
      require_width "a preparation destination" b (Lit 1);
      let g, off = port_of e b.lo in
      let base = fold (Add (Var (base_var g), off)) in
      let layer =
        match st with
        | Qec_ast.PSZero ->
            let zrows = List.filter (fun h -> Code.uniform_kind h = Some Code.PZ) code.Code.stabs in
            if (not (Code.is_css code)) || List.exists (fun (h : Code.oper) -> h.negative) zrows then
              refuse "|0> on fresh qubits needs a CSS code with positive Z-type checks";
            (match code.Code.log_z with
            | op :: _ when Code.uniform_kind op = Some Code.PZ && not op.Code.negative -> ()
            | _ -> refuse "|0> on fresh qubits needs a positive Z-type logical Z representative");
            Skip
        | Qec_ast.PSPlus ->
            let xrows = List.filter (fun h -> Code.uniform_kind h = Some Code.PX) code.Code.stabs in
            if (not (Code.is_css code)) || List.exists (fun (h : Code.oper) -> h.negative) xrows then
              refuse "transversal |+> needs a CSS code with positive X-type checks";
            (match code.Code.log_x with
            | op :: _ when Code.uniform_kind op = Some Code.PX && not op.Code.negative -> ()
            | _ -> refuse "transversal |+> needs a positive X-type logical X representative");
            let v = fresh e "rv_h" in
            For (v, Lit 0, Lit n, Op (G1 ("H", QG (g, fold (Add (off, Var v))))))
        | Qec_ast.PSYPlus -> Skip
      in
      match st with
      (* |Y+> is a resource state: the machine's factory delivers it encoded, as it does |T> *)
      | Qec_ast.PSYPlus when typed <> None ->
          refuse "|Y+> is delivered on a block of the file's code, not of `LogicalAncilla@%s`" code.Code.name
      | Qec_ast.PSYPlus -> request_state e 3 ~out_q:n g (fun i -> fold (Add (off, Lit i)))
      | _ when !prep_before_merge -> layer
      | _ -> seq layer (reencode ?code:typed e ~port:true base))
  | Qec_ast.PLogical f ->
      let code = factor_code e f in
      let n = code.Code.n in
      if code.Code.k <> 1 || fold f.Qec_ast.logical <> Lit 0 then
        refuse "preparing an existing logical qubit is supported only at logical 0 of a k=1 code";
      if is_port f then refuse "preparing an existing block addresses a data block";
      if not (Code.is_css code) then refuse "preparing an existing logical qubit needs a CSS code";
      let basis, axis =
        match st with
        | Qec_ast.PSZero -> (Sys_ast.BZ, Sys_ast.PaX)
        | Qec_ast.PSPlus -> (Sys_ast.BX, Sys_ast.PaZ)
        | Qec_ast.PSYPlus -> refuse "|Y+> on an existing block has no single-basis physical preparation"
      in
      let bits = fresh e "o" and v = fresh e "rv_reset" in
      let site = QD (fold (Add (block_base e f, Var v))) in
      let bit = BI (bits, Var v, Lit 1) in
      seq_all
        [
          IDef (bits, Lit n, Rec);
          For (v, Lit 0, Lit n, seq (Op (Meas (basis, site, bit))) (Op (Frame ([ bit ], [ (site, axis) ]))));
          reencode ~code e ~port:false (block_base e f);
        ]

let expand_magic (e : env) (k : Qec_ast.magic_kind) (count : idx) (dst : Qec_ast.band option) : prog =
  let kind, per_state =
    match k with Qec_ast.MTState -> (0, 1) | Qec_ast.MCczState -> (1, 3) | Qec_ast.MAutoCczState -> (2, 9)
  in
  let b = match dst with Some b -> b | None -> refuse "a magic statement names no destination block" in
  require_width "magic destination" b (fold (Mul (count, Lit per_state)));
  let out_q = per_state * n_of e in
  let g, off = port_of ~last:(fold (Sub (b.hi, Lit 1))) e b.lo in
  let one (offset : idx) = request_state e kind ~out_q g (fun i -> fold (Add (off, Add (offset, Lit i)))) in
  match fold count with
  | Lit 0 -> Skip
  | Lit 1 -> one (Lit 0)
  | c ->
      let v = fresh e "rv_m" in
      For (v, Lit 0, c, one (fold (Mul (Var v, Lit out_q))))

let frame_ops (e : env) (reads : band list) (tgt : Qec_ast.ltarget) : prog =
  seq_all
    (List.map
       (fun f ->
         match fold f.Qec_ast.logical with
         | Lit j ->
             let sites = List.map (fun (q, p) -> (q, paxis_of p)) (factor_sites e f j) in
             Op (Frame (reads, sites))
         | l ->
             (* a symbolic index: the frame helper, with the reads passed as bands *)
             check_family e f;
             let port = is_port f in
             let width len =
               if !frame_widths then match fold len with Lit w -> Some w | _ -> None else None
             in
             let shape =
               List.map
                 (function
                   | BQ (Syn, _, len) -> ( match width len with Some w -> RSynW w | None -> RSyn)
                   | BQ (Rec, _, len) -> ( match width len with Some w -> RRecW w | None -> RRec)
                   | BS (r, _) -> RSrc r
                   | b ->
                       refuse "a frame with a symbolic logical index reads %s, which has no helper form"
                         (band_pretty b))
                 reads
             in
             let args =
               List.concat_map
                 (function
                   | BQ (k, lo, len) when width len <> None -> [ fold (Add (qframe e k, lo)) ]
                   | BQ (k, lo, len) -> [ fold (Add (qframe e k, lo)); len ]
                   | BS (_, i) -> [ i ]
                   | _ -> [])
                 reads
             in
             let code = factor_code e f in
             let name = frame_name ?tag:(code_tag code) f.Qec_ast.lkind ~port shape in
             need_helper (lazy (frame_helper code f.Qec_ast.lkind ~port shape)) name;
             Call (name, l :: block_base e f :: args))
       tgt)

let reset () = complementary_readouts := 0
