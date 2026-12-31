(* The `surgery-windows` pass (`--opt surgery-windows`, QEC -> QEC after R1; off by default): whole-orbit surgery
   windows, variant A: single products, and two-body products with a port block.

   A loop `for lo <= v < hi` (literal bounds) of R1's output whose body is a sequence of groups (a product group:
   the allocs, the merge, its extraction, decodes and split; or one other statement) is fissioned into one loop
   per group when its trips are provably independent:
   - every band of the body, written or read, is `P * v + [l, h)` with 0 <= l <= h <= P, one pitch P per
     register;
   - no two trips act on one operand: every data wire and every LogicalAncilla block the body names is affine in
     v with literal coefficients, and no two forms meet at different trips (a linear Diophantine condition,
     decided by the extended gcd, never by enumerating trips);
   - the body holds only statements whose operands and bands are known here (otherwise the loop is left as it is).
   Trips on disjoint operands and bands commute, so running the groups one after the other is the same program.

   A product group measuring Z or X (Surgery_windows.window_letters) on one data wire `c + a * v` (a dividing the
   code's free-orbit count), alone or with Z, X or Y on one port block `LogicalAncilla[p(v)][l]` (p affine and
   increasing, l literal: the adder's CCZ teleports), is cut, per data block, into the trips whose labels form
   complete whole orbits (Surgery_windows.windows ~complete:true, a contiguous trip range), each measured by one
   window in trip order; the trips before, between and after keep the serial loop. X products are windowed
   as Z products are (compiled as the paper assumes, with parallel ZX layers). A later group that reads
   the merge's outcome band (its last two record bits) is cut at the same points and
   reads the window's one-bit record instead; a merge whose record band is read in any other way stays serial.

   A window needs more classical records than the serial merges it replaces (each port part reads out its own
   ancilla), so its bands are not placed in the trips' space: they go in a tail of the gadget's frame that R1
   reserves (Gadget_lowering.tail_reserve). prepare_qec lowers once, asks [plan] for each gadget's tail, lowers again with
   the tails reserved, and calls [apply] with their starts; the program body has no caller, so its windows go
   after its own bands and its header grows.

   Before planning, one-trip loops are replaced by their body (R1 writes `for 0 <= g < 1 - (1 - (1 - (s - 1)))`
   around a level of the carry tree) and `rv_database` is read as 0 when every call passes it through from the
   program's 0; a unit gets these rewrites only when it gets a window. Each window shape is generated once
   (Surgery_generator: a part in symmetric mode from the code's declared `symmetry`, and for two-body products a
   star system of that part and one port part per product); its declarations are added to the file. The pass is
   not trusted: Qec_surgery_certificate checks every window it emits.

   Six further options, each off by default (docs/design/QPPM_TO_QEC_PASSES.md):
   - `commuting-groups`: a loop whose trips share an operand (a table write: every address's product is on the same
     word) is cut between two groups where every statement before the cut commutes with every statement after it
     at any other trip, and the groups whose own trips are independent are planned as above ([commuting_segments]);
   - `port-lanes`: fresh blocks a trip allocates together and names one at a time are laid out lane by lane
     ([relocate_lanes]);
   - `trip-bodies`: consecutive groups that are no window and name no data wire stay the body of one loop;
   - `data-first`: the groups of a trip are put in the order data, off the data, frame updates, each moving only
     past groups it commutes with in its trip ([data_first]);
   - `source-stores`: with `commuting-groups`, a loop that stores an outcome into a source cell of its trip is
     cut as well ([group_touches]);
   - `magic-chunks`: a loop whose trips request more magic states than the stated number of factories is cut into
     consecutive loops of at most that many requests ([magic_chunks]).
   `literal-base` ([literal_base], with or without windows): where the data base address is 0, every statement is
   written without it.

   `--opt merge-windows` (off by default; for a data code without a declared symmetry, where the orbit mode
   refuses): every product group at the top of a unit body is measured by one window of its own, with no orbit
   condition; see the merge-group section below. *)

open Gexpr
open Qec_ast
open Window_affine
open Window_operands
open Window_loops
open Window_shapes
open Window_rewrite
open Window_units
open Merge_group_windows

(* The pass over a file *)

(* every call passes rv_database through (the callee's own formal) or 0, and the program passes 0 *)
let db_zero (file : qec_file) : bool =
  let pos = Hashtbl.create 64 in
  List.iter
    (fun (g : gadget) ->
      let names = List.filter_map (function FIdx x -> Some x | _ -> None) g.gformals in
      let rec find i = function
        | [] -> None
        | x :: r -> if x = "rv_database" then Some i else find (i + 1) r
      in
      Option.iter (fun i -> Hashtbl.replace pos g.gname i) (find 0 names))
    file.gadgets;
  let ok = ref true in
  let rec walk inside (p : prog) =
    match p with
    | Call (n, args) -> (
        match Hashtbl.find_opt pos n with
        | Some i -> (
            match List.nth_opt args i with
            | Some (Lit 0) -> ()
            | Some (Var "rv_database") when inside -> ()
            | _ -> ok := false)
        | None -> ())
    | Seq (a, b) ->
        walk inside a;
        walk inside b
    | ForRange (_, _, _, b) | Guard (_, b) -> walk inside b
    | _ -> ()
  in
  walk false file.body;
  List.iter (fun (g : gadget) -> walk (Hashtbl.mem pos g.gname) g.gbody) file.gadgets;
  !ok

(* `literal-families`: where rv_database is 0 (`db_zero`), a family merge's members and its extraction's block range
   are written without it.  The windows of this pass already name their blocks that way; a family merge is not a
   window, and its members' blocks and labels are literals in a copy with literal formals only once the base is
   gone.  The fixed factors, the bands and every other statement are unchanged.  It does not need the windows:
   prepare_qec runs it on a lowering without them too, so a windowed stage and its serial stage name the same
   members. *)
let literal_families (file : qec_file) : qec_file * string list =
  if not (!(Optional_passes.literal_families.cell) && db_zero file) then (file, [])
  else
    let n = ref 0 in
    let z e = fold_ (subst_idx [ ("rv_database", Lit 0) ] e) in
    let stmt (s : stmt) : stmt =
      match s with
      | MergeOp (t, Some ({ mfan = Some fn; _ } as m)) ->
          incr n;
          MergeOp
            ( t,
              Some
                {
                  m with
                  mfan =
                    Some
                      {
                        fn with
                        ffactor =
                          { fn.ffactor with patch = z fn.ffactor.patch; logical = z fn.ffactor.logical };
                      };
                } )
      | Extract (r, Some ({ erange = Some (fam, b); _ } as e)) ->
          Extract (r, Some { e with erange = Some (fam, { lo = z b.lo; hi = z b.hi }) })
      | s -> s
    in
    let rec walk (p : prog) : prog =
      match p with
      | Stmt s -> Stmt (stmt s)
      | Seq (a, b) -> Seq (walk a, walk b)
      | ForRange (v, lo, hi, b) -> ForRange (v, lo, hi, walk b)
      | Guard (ss, b) -> Guard (ss, walk b)
      | p -> p
    in
    let file =
      {
        file with
        body = walk file.body;
        gadgets = List.map (fun (g : gadget) -> { g with gbody = walk g.gbody }) file.gadgets;
      }
    in
    ( file,
      if !n = 0 then []
      else [ Printf.sprintf "literal-families: %d family merges written without rv_database" !n ] )

(* `literal-base`: where rv_database is 0 (`db_zero`), every statement of a gadget is written without it, and every
   call passes 0.  A frame update on wire w of a gadget names `LogicData[(rv_database + w)/k][(rv_database + w)%k]`:
   with the base a formal the staged compiler cannot tell which blocks a gadget's frames touch, takes the whole
   register, and a call on other blocks waits for them; without it the block is a literal or a quotient of the
   loop index, which it bounds.  A statement the substitution does not know (a window's, a family merge, which
   `literal-families` writes) is left as it is.  Like `literal-families` it does not need the windows: prepare_qec
   runs it on a lowering without them too, so a windowed stage and its serial stage name the same wires. *)
let literal_base (file : qec_file) : qec_file * string list =
  if not (!(Optional_passes.literal_base.cell) && db_zero file) then (file, [])
  else
    let env = [ ("rv_database", Lit 0) ] in
    let n = ref 0 in
    let rec walk (p : prog) : prog =
      match p with
      | Stmt s -> ( try Stmt (sstmt env s) with Unsupported -> p)
      | Seq (a, b) -> Seq (walk a, walk b)
      | ForRange (v, lo, hi, b) -> ForRange (v, si env lo, si env hi, walk b)
      | Guard (ss, b) -> Guard (List.map (ssel env) ss, walk b)
      | Call (c, args) -> Call (c, List.map (si env) args)
      | p -> p
    in
    let gadgets =
      List.map
        (fun (g : gadget) ->
          if not (List.mem (FIdx "rv_database") g.gformals) then g
          else
            let b = walk g.gbody in
            if b <> g.gbody then incr n;
            { g with gbody = b })
        file.gadgets
    in
    ( { file with gadgets },
      if !n = 0 then [] else [ Printf.sprintf "literal-base: %d gadgets written without rv_database" !n ] )

let make_env (file : qec_file) : (env, string) result =
  let data_code =
    List.find_map
      (function FFam (c, _, name) when name <> "LogicalAncilla" -> Some (c, name) | _ -> None)
      file.prog_formals
  in
  let sym =
    Option.bind data_code (fun (c, _) ->
        List.find_map
          (function
            | SSym y when String.lowercase_ascii y.ycode = String.lowercase_ascii c -> Some y | _ -> None)
          file.fsurgery)
  in
  let find c =
    List.find_opt
      (fun (b : Code.block) -> String.lowercase_ascii b.name = String.lowercase_ascii c)
      file.codes
  in
  match (data_code, sym) with
  | Some (cname, data), Some y -> (
      match find cname with
      | None -> Error ("surgery-windows: no code " ^ cname)
      | Some code ->
          let k = code.k and m = y.yorder and stride = y.ystride in
          let shift =
            {
              Surgery_generator.perm = Array.init code.n (fun q -> sym_cyc m q 1);
              order = m;
              label =
                Array.init (2 * k) (fun j ->
                    if j < k then sym_label stride m j 1 else k + sym_label stride m (j - k) 1);
              sym_name = y.yname;
              stride;
            }
          in
          let port_code =
            Option.bind
              (List.find_map
                 (function FFam (c, _, "LogicalAncilla") -> Some c | _ -> None)
                 file.prog_formals)
              find
          in
          let wires = Lowering_context.data_per_block code in
          let idle =
            residual_idle file ~kc:(stride * m)
              ~families:
                (data
                :: (match port_code with Some pc when pc.name = code.name -> [ "LogicalAncilla" ] | _ -> []))
          in
          let providers = genv file in
          if
            has_authored_graph providers code.name
            || match port_code with Some c -> has_authored_graph providers c.name | None -> false
          then
            Error
              "surgery-windows: an authored graph provider requires exact merge-window selection; orbit \
               generation is disabled for its code"
          else if wires <> k && not !(Optional_passes.lp_windows.cell) then
            Error
              "surgery-windows: a layout of fewer wires a block than the code's labels (--wires-per-block) \
               needs lp-windows"
          else
            Ok
              {
                code;
                port_code;
                orbits = { Surgery_windows.k = wires; ell = m; nfree = stride };
                shift;
                data;
                wires;
                idle;
                db_zero = db_zero file;
                cap = cap ();
                order = [];
                used = [];
                count = 0;
                windows = 0;
                log = [];
                unit_name = "program";
              })
  | _ -> Error "surgery-windows: the data family's code declares no symmetry; nothing changed"

(* the tail widths a unit's windows take, in R1's coordinates *)
let widths (c : cursor) : Recursive_contract.resources =
  { syndrome = Lit c.syn; physical = Lit c.phys; logical = Lit c.logi; records = Lit c.recs; source = Lit 0 }

(* merge-group mode over a file: the tails ([gplan]) and the windows in them ([gapply]) *)
let gplan (file : qec_file) : (string * Recursive_contract.resources) list * string list =
  let env = genv file in
  let needs =
    List.filter_map
      (fun (g : gadget) ->
        env.gunit <- g.gname;
        match
          gunit_rewrite env
            (family_codes file (g.gformals @ file.prog_formals))
            { phys = 0; syn = 0; recs = 0; logi = 0 }
            g.gbody
        with
        | Some (_, used) -> Some (g.gname, widths used)
        | None -> None)
      file.gadgets
  in
  (needs, List.rev env.glog)

(** The frame tail each gadget's windows need (gadgets with no window are absent). The program body is not
    planned here: its windows are placed after its own bands by [apply]. Without a symmetry, `merge-windows`
    plans the merge-group mode. *)
let plan (file : qec_file) : (string * Recursive_contract.resources) list * string list =
  match make_env file with
  | Error m -> if !(Optional_passes.merge_windows.cell) then gplan file else ([], [ m ])
  | Ok env ->
      let needs =
        List.filter_map
          (fun (g : gadget) ->
            env.unit_name <- g.gname;
            match unit_rewrite env { phys = 0; syn = 0; recs = 0; logi = 0 } g.gbody with
            | Some (_, used) -> Some (g.gname, widths used)
            | None -> None)
          file.gadgets
      in
      (needs, List.rev env.log)

(* the end of every band a body names, per register: where a program body's windows may start *)
let band_ends (body : prog) : cursor option =
  let c = { phys = 0; syn = 0; recs = 0; logi = 0 } and ok = ref true in
  let note r (b : band) =
    match lit b.hi with
    | Some h -> (
        match r with
        | RAnc -> c.phys <- max c.phys h
        | RSyn -> c.syn <- max c.syn h
        | RC -> c.recs <- max c.recs h
        | RLanc -> c.logi <- max c.logi h)
    | None -> ok := false
  in
  let rec walk binders (p : prog) =
    match p with
    | Stmt s -> (
        match stmt_info ~wire:(fun _ -> Some (Lit 0)) s with
        | Some (bands, _) ->
            List.iter
              (fun (r, (b : band)) ->
                let ib = List.map (fun (u, l, h) -> (u, (l, h))) binders in
                match Code_layout.interval ib (fold_ (Sub (b.hi, Lit 1))) with
                | Some (_, y) -> note r { b with hi = Lit (y + 1) }
                | None -> ok := false)
              bands
        | None -> ok := false)
    | Seq (a, b) ->
        walk binders a;
        walk binders b
    | ForRange (u, l, h, b) -> walk ((u, l, h) :: binders) b
    | Guard (_, b) -> walk binders b
    | Call _ -> ok := false
    | Skip -> ()
  in
  walk [] body;
  if !ok then Some c else None

(** The pass over a file: windows in every gadget whose tail R1 reserved ([tails]: its start and the reserved
    widths, which must be exactly what [plan] asked for), and in the program body after its own bands. The
    code of the data family and its declared `symmetry` decide the orbits; without a symmetry nothing changes.
*)
let rec apply
    ?(tails : string -> (Recursive_contract.resources * Recursive_contract.resources) option = fun _ -> None)
    (file : qec_file) : qec_file * string list =
  match make_env file with
  | Error m -> if !(Optional_passes.merge_windows.cell) then gapply ~tails file else (file, [ m ])
  | Ok env ->
      let as_int e = match lit e with Some n -> n | None -> -1 in
      let gadgets =
        List.map
          (fun (g : gadget) ->
            match tails g.gname with
            | None -> g
            | Some (start, reserved) ->
                let cur =
                  {
                    phys = as_int start.physical;
                    syn = as_int start.syndrome;
                    recs = as_int start.records;
                    logi = as_int start.logical;
                  }
                in
                if cur.phys < 0 || cur.syn < 0 || cur.recs < 0 || cur.logi < 0 then begin
                  env.log <-
                    Printf.sprintf "gadget %s: its tail starts at a symbolic offset; no window" g.gname
                    :: env.log;
                  g
                end
                else (
                  env.unit_name <- g.gname;
                  match unit_rewrite env cur g.gbody with
                  | None -> g
                  | Some (b, used) ->
                      if widths used <> { reserved with source = Lit 0 } then
                        failwith
                          (Printf.sprintf "surgery-windows: gadget %s: its windows take %s, R1 reserved %s"
                             g.gname
                             (String.concat ", "
                                (List.map Gexpr.pp
                                   [
                                     (widths used).physical;
                                     (widths used).syndrome;
                                     (widths used).records;
                                     (widths used).logical;
                                   ]))
                             (String.concat ", "
                                (List.map Gexpr.pp
                                   [
                                     reserved.physical; reserved.syndrome; reserved.records; reserved.logical;
                                   ])));
                      { g with gbody = b }))
          file.gadgets
      in
      let file = { file with gadgets } in
      let file =
        match band_ends (unloop file.body) with
        | None -> file
        | Some ends -> (
            let cur = { phys = ends.phys; syn = ends.syn; recs = ends.recs; logi = ends.logi } in
            env.unit_name <- "program";
            match unit_rewrite env cur file.body with
            | None -> file
            | Some (b, _) ->
                let grow old n =
                  match old with
                  | Some e -> Some (fold_ (Qec_totals.max_idx e (Lit n)))
                  | None -> Some (Lit n)
                in
                let prog_formals =
                  List.map
                    (function
                      | FFam (c, n, "LogicalAncilla") ->
                          FFam (c, fold_ (Qec_totals.max_idx n (Lit cur.logi)), "LogicalAncilla")
                      | f -> f)
                    file.prog_formals
                in
                {
                  file with
                  body = b;
                  prog_formals;
                  prog_c = grow file.prog_c (max cur.syn cur.recs);
                  prog_anc = grow file.prog_anc cur.phys;
                })
      in
      let decls =
        List.concat_map
          (fun key ->
            let s = Hashtbl.find shape_cache key in
            if List.mem s.sys env.used then s.decls else [])
          env.order
      in
      ( { file with fsurgery = append_declarations file.fsurgery decls },
        List.rev env.log
        @ [
            Printf.sprintf "surgery-windows: %d windows of %d shapes%s" env.windows (List.length env.used)
              (if env.count = env.windows then "" else Printf.sprintf ", written as %d statements" env.count);
          ] )

(* merge-group mode: windows in every gadget whose tail R1 reserved, and in the program body after its own bands *)
and gapply ~tails (file : qec_file) : qec_file * string list =
  let env = genv file in
  let as_int e = match lit e with Some n -> n | None -> -1 in
  let gadgets =
    List.map
      (fun (g : gadget) ->
        env.gunit <- g.gname;
        match tails g.gname with
        | None -> g
        | Some (start, reserved) -> (
            let cur =
              {
                phys = as_int start.physical;
                syn = as_int start.syndrome;
                recs = as_int start.records;
                logi = as_int start.logical;
              }
            in
            if cur.phys < 0 || cur.syn < 0 || cur.recs < 0 || cur.logi < 0 then begin
              env.glog <-
                Printf.sprintf "gadget %s: its tail starts at a symbolic offset; no window" g.gname
                :: env.glog;
              g
            end
            else
              match gunit_rewrite env (family_codes file (g.gformals @ file.prog_formals)) cur g.gbody with
              | None -> g
              | Some (b, used) ->
                  if widths used <> { reserved with source = Lit 0 } then
                    failwith
                      (Printf.sprintf "merge-windows: gadget %s: its windows take %s, R1 reserved %s" g.gname
                         (String.concat ", "
                            (List.map Gexpr.pp
                               [
                                 (widths used).physical;
                                 (widths used).syndrome;
                                 (widths used).records;
                                 (widths used).logical;
                               ]))
                         (String.concat ", "
                            (List.map Gexpr.pp
                               [ reserved.physical; reserved.syndrome; reserved.records; reserved.logical ])));
                  { g with gbody = b }))
      file.gadgets
  in
  let file = { file with gadgets } in
  env.gunit <- "program";
  let file =
    match band_ends file.body with
    | None -> file
    | Some ends -> (
        let cur = { phys = ends.phys; syn = ends.syn; recs = ends.recs; logi = ends.logi } in
        match gunit_rewrite env (family_codes file file.prog_formals) cur file.body with
        | None -> file
        | Some (b, _) ->
            let grow old n =
              match old with Some e -> Some (fold_ (Qec_totals.max_idx e (Lit n))) | None -> Some (Lit n)
            in
            {
              file with
              body = b;
              prog_c = grow file.prog_c (max cur.syn cur.recs);
              prog_anc = grow file.prog_anc cur.phys;
            })
  in
  let decls =
    List.concat_map
      (fun key ->
        let s = Hashtbl.find shape_cache key in
        if List.mem s.sys env.gused then s.decls else [])
      env.gorder
  in
  ( { file with fsurgery = append_declarations file.fsurgery decls },
    List.rev env.glog
    @ [
        Printf.sprintf "merge-windows: %d windows of %d shapes" env.gcount (List.length env.gused);
        Printf.sprintf
          "merge-windows coverage: %d exact authored graph sites; %d serial merge sites remain (static \
           bodies, calls not expanded; nested/guarded or unsupported sites remain serial)"
          env.gauthored (Qec_print.count_file file).merges;
      ] )

(** The pass as prepare_qec runs it: [lower ~quiet] lowers the whole source, and [syms] carries additional
    authored surgery declarations (the original symmetry-only callers remain supported). The first lowering is
    planned; when a gadget's windows need a tail the source is lowered again with the tails reserved
    (Gadget_lowering.tail_reserve, emptied again afterwards) and the windows are placed there. A lowering that
    does not record tails gets no gadget window. *)
let lower_with_windows ~(lower : quiet:bool -> Rules1.result) ~(syms : surgery_decl list) :
    Rules1.result * string list =
  let with_syms (l : Rules1.result) =
    { l.Rules1.file with fsurgery = append_declarations l.Rules1.file.fsurgery syms }
  in
  Hashtbl.reset Gadget_lowering.tail_reserve;
  Hashtbl.reset Gadget_lowering.tail_start;
  let first = lower ~quiet:false in
  let needs, plan_log = plan (with_syms first) in
  List.iter (fun (g, r) -> Hashtbl.replace Gadget_lowering.tail_reserve g r) needs;
  let reserved =
    List.map
      (fun (g, (r : Recursive_contract.resources)) ->
        Printf.sprintf
          "surgery-windows: gadget %s reserves a tail of %s ancilla qubits, %s syndrome bits, %s record bits \
           and %s LogicalAncilla blocks"
          g (Gexpr.pp r.physical) (Gexpr.pp r.syndrome) (Gexpr.pp r.records) (Gexpr.pp r.logical))
      needs
  in
  let lowered = if needs = [] then first else lower ~quiet:true in
  let tails g =
    match
      (Hashtbl.find_opt Gadget_lowering.tail_reserve g, Hashtbl.find_opt Gadget_lowering.tail_start g)
    with
    | Some r, Some s -> Some (s, r)
    | _ -> None
  in
  let missing =
    List.filter_map
      (fun (g, _) ->
        if tails g = None then
          Some ("surgery-windows: gadget " ^ g ^ ": its lowering recorded no tail; no window")
        else None)
      needs
  in
  let file, log =
    Fun.protect
      ~finally:(fun () -> Hashtbl.reset Gadget_lowering.tail_reserve)
      (fun () -> apply ~tails (with_syms lowered))
  in
  let plan_notes =
    List.filter (fun l -> not (String.length l > 7 && String.sub l 0 7 = "window ")) plan_log
  in
  ( { lowered with Rules1.file },
    List.map (fun l -> "surgery-windows plan: " ^ l) plan_notes @ reserved @ missing @ log )

let lower_with_native_windows ~catalog ~lower ~syms =
  if not !(Optional_passes.merge_windows.cell) then lower_with_windows ~lower ~syms
  else
    let native = native_graph_lowerer ~catalog lower and notes = ref [] in
    let lower ~quiet =
      let result, log = native ~quiet in
      notes := log;
      result
    in
    let result, log = lower_with_windows ~lower ~syms in
    (result, !notes @ log)
