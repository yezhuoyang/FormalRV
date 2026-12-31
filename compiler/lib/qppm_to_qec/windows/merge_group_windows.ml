(* Surgery windows, a window for each product group of a unit (`merge-windows`). *)

open Gexpr
open Qec_ast
open Window_affine
open Window_operands
open Window_groups
open Window_shapes
open Window_rewrite

(* Merge-group mode (`merge-windows`) *)

(* With `merge-windows` (off by default) and a data code without a declared symmetry, a product group at the top of
   a unit body (no enclosing loop or guard) is measured by one surgery window when every factor is a literal X or Z
   logical of a block whose family's code is declared, and the merge has no fan. The serial group measures the
   product [rounds] times through a cat state and then extracts the merged block; the window runs [rounds] rounds
   of the merged code (kept, deformed and new checks, Surgery_generator) in place of both, and its one-bit record is
   the product. One slot per distinct (family, block) in the factors' order: one slot is a part
   (Surgery_generator.build), several a bridged or star system (Surgery_generator.generate_system). A read of the
   merge's outcome band (its last two record bits) anywhere in the unit reads the window's bit instead; a group
   whose other record bits are read, or whose records are not literal, stays serial. Bands come from the unit's
   tail as in the orbit mode. Not trusted: Qec_surgery_certificate checks every window. *)

type genv = {
  gproviders :
    (string
    * (Qppm_ast.pkind * int) list
    * Qec_surgery_certificate.graph_descriptor option Lazy.t
    * shape Lazy.t)
    list;
  ggraphs : (surgery_part * Qec_surgery_certificate.graph_descriptor option Lazy.t) list;
  mutable gorder : string list;
  mutable gused : string list;
  mutable gcount : int;
  mutable gauthored : int;
  mutable glog : string list;
  mutable gunit : string;
}

let genv_catalog codes declarations =
  let parts = List.filter_map (function SPart p -> Some p | _ -> None) declarations in
  let syms = List.filter_map (function SSym y -> Some y | _ -> None) declarations in
  let graphs = List.map (fun p -> (p, lazy (Qec_surgery_certificate.graph_of_part ~syms codes p))) parts in
  let providers =
    List.filter_map
      (function
        | SSystem s when s.smeasures = 1 && s.sbridges = 0 && s.sfamily = None -> (
            match
              ( List.filter_map (function SrSlot (a, b, p) -> Some (a, b, p) | _ -> None) s.srows,
                List.filter_map (function SrProduct (g, ps) -> Some (g, ps) | _ -> None) s.srows )
            with
            | [ (0, 1, pname) ], [ (0, [ (0, g) ]) ] ->
                Option.bind
                  (List.find_opt (fun p -> p.pname = pname) parts)
                  (fun p ->
                    match
                      List.filter_map
                        (function PrGives (j, false, ops, _, _) when j = g -> Some ops | _ -> None)
                        p.prows
                    with
                    | [ ops ] ->
                        Some
                          ( p.pcode,
                            List.sort compare ops,
                            List.assoc p graphs,
                            lazy
                              (match Lazy.force (List.assoc p graphs) with
                              | None ->
                                  raise
                                    (Surgery_generator.Refused
                                       ("authored provider " ^ s.sname ^ ": unsupported graph shape"))
                              | Some graph ->
                                  let rows =
                                    Array.length graph.gd_base + Array.length graph.gd_new
                                    + Array.length graph.gd_cycles
                                  in
                                  (match
                                     Qec_surgery_certificate.select_graph_protocol ~syms ~codes ~parts:[ p ]
                                       ~system:s ~check_rows:rows ()
                                   with
                                  | Some _ -> ()
                                  | None ->
                                      raise
                                        (Surgery_generator.Refused
                                           ("authored provider " ^ s.sname ^ ": unsupported graph system")));
                                  { decls = []; sys = s.sname; anc = p.pancilla; rows }) )
                    | _ -> None)
            | _ -> None)
        | _ -> None)
      declarations
  in
  {
    gproviders = providers;
    ggraphs = graphs;
    gorder = [];
    gused = [];
    gcount = 0;
    gauthored = 0;
    glog = [];
    gunit = "program";
  }

let genv (file : qec_file) = genv_catalog file.codes file.fsurgery

let has_authored_graph env code =
  List.exists
    (fun (p, graph) ->
      String.lowercase_ascii p.pcode = String.lowercase_ascii code && Lazy.force graph <> None)
    env.ggraphs

(* the code of each family a unit names, from its formals (a gadget's or the program's) *)
let family_codes (file : qec_file) (formals : formal list) : (string * Code.block) list =
  let find c =
    List.find_opt
      (fun (b : Code.block) -> String.lowercase_ascii b.name = String.lowercase_ascii c)
      file.codes
  in
  List.filter_map (function FFam (c, _, fam) -> Option.map (fun b -> (fam, b)) (find c) | _ -> None) formals

(* Prefer an exact authored cyclic graph. A catalog that supplies such a graph
   for a code must cover its requested product explicitly; generated fallback
   remains available only for codes without authored graph providers. *)
let gshape (env : genv) (slots : (Code.block * (Qppm_ast.pkind * int) list) list) : shape =
  let provider =
    match slots with
    | [ (code, ops) ] ->
        List.find_opt
          (fun (name, want, graph, _) ->
            String.lowercase_ascii name = String.lowercase_ascii code.Code.name
            && List.sort compare ops = want
            && Lazy.force graph <> None)
          env.gproviders
    | _ -> None
  in
  match provider with
  | Some (_, _, _, shape) -> Lazy.force shape
  | None -> (
      if List.exists (fun ((c : Code.block), _) -> has_authored_graph env c.name) slots then
        raise
          (Surgery_generator.Refused
             "authored graph catalog has no exact one-slot provider for this product; generic replacement \
              refused");
      let key =
        "M|"
        ^ String.concat ";"
            (List.map
               (fun ((c : Code.block), h) ->
                 c.name ^ ":"
                 ^ String.concat "," (List.map (fun (l, i) -> Qppm_ast.pkind_pretty l ^ string_of_int i) h))
               slots)
      in
      if not (List.mem key env.gorder) then env.gorder <- env.gorder @ [ key ];
      match Hashtbl.find_opt shape_cache key with
      | Some s -> s
      | None ->
          let name = Printf.sprintf "WM%d" (Hashtbl.length shape_cache) in
          let codes = List.map fst slots in
          let code_of n = List.find (fun (c : Code.block) -> c.name = n) codes in
          let s =
            match slots with
            | [ (c, h) ] ->
                let w = (Surgery_generator.build ~name c [ h ]).Surgery_generator.window in
                {
                  decls = [ SPart w.part; SSystem w.system ];
                  sys = w.system.sname;
                  anc = w.part.pancilla;
                  rows = rows_of code_of [ w.part ] [ w.part.pname ];
                }
            | _ ->
                let w =
                  Surgery_generator.generate_system ~name codes
                    [ List.concat (List.mapi (fun j (_, h) -> List.map (fun (l, i) -> (j, l, i)) h) slots) ]
                in
                let parts =
                  List.concat_map
                    (function SrSlot (lo, hi, p) -> List.init (hi - lo) (fun _ -> p) | _ -> [])
                    w.bsystem.srows
                in
                let anc =
                  w.bsystem.sbridges
                  + List.fold_left
                      (fun acc pn ->
                        acc + (List.find (fun (p : surgery_part) -> p.pname = pn) w.parts).pancilla)
                      0 parts
                in
                {
                  decls = List.map (fun p -> SPart p) w.parts @ [ SSystem w.bsystem ];
                  sys = w.bsystem.sname;
                  anc;
                  rows = rows_of code_of w.parts parts;
                }
          in
          Hashtbl.replace shape_cache key s;
          s)

(* the slots of a product: one per (family, block) in the factors' order, each with its halves; None when a factor
   is not a literal X or Z logical of a declared code *)
let gslots codes (t : ltarget) =
  let rec go acc = function
    | [] -> Some acc
    | (f : lfactor) :: rest -> (
        match (List.assoc_opt f.lfam codes, lit f.logical) with
        | Some code, Some l
          when f.lsel = None && List.mem f.lkind [ Qppm_ast.X; Qppm_ast.Z ] && l >= 0 && l < code.Code.k ->
            let rec add = function
              | [] -> [ ((f.lfam, f.patch), code, [ (f.lkind, l) ]) ]
              | ((fam, p), c, h) :: r when fam = f.lfam && same p f.patch ->
                  ((fam, p), c, h @ [ (f.lkind, l) ]) :: r
              | x :: r -> x :: add r
            in
            go (add acc) rest
        | _ -> None)
  in
  go [] t

(* Both tail placement and native reservation emit this same serialized protocol.
   In graph mode the adjacent decode/decode/split is one joint decoder bundle. *)
let gwindow_body ~shape ~wname ~target ~blocks ~rounds ~sanc ~chk ~syn ~sout ~rd =
  [
    Stmt (Alloc (APhys, sanc));
    Stmt
      (Surgery
         {
           sys = shape.sys;
           wname;
           products = [ target ];
           blocks;
           pfam = None;
           bfam = None;
           sanc;
           sout;
           scommuting = true;
           sdistinct = true;
         });
    Stmt (Alloc (APhys, chk));
    Stmt (ExtractSurgery (wname, rounds, chk, syn));
    Stmt (Decode (rounds, Some (CSyn, syn)));
    Stmt (Decode (rounds, Some (CRec, sout)));
    Stmt (SplitSurgery ([ target ], None, wname, rd));
  ]

(* one unit in merge-group mode: the windows of its top-level groups, every read of their outcome bands rewritten *)
let gunit_rewrite (env : genv) codes (cur : cursor) (body : prog) : (prog * cursor) option =
  let start = { phys = cur.phys; syn = cur.syn; recs = cur.recs; logi = cur.logi } in
  let reads = reads_in [] body in
  let read_range ((b : band), binders) =
    let ib = List.map (fun (u, l, h) -> (u, (l, h))) binders in
    match (Code_layout.interval ib b.lo, Code_layout.interval ib (fold_ (Sub (b.hi, Lit 1)))) with
    | Some (x, _), Some (_, y) -> Some (x, y)
    | _ -> None
  in
  let moved = ref [] in
  let serial_note why = env.glog <- Printf.sprintf "%s: a merge stays serial: %s" env.gunit why :: env.glog in
  let one (g : group) : prog list =
    match g.merge with
    | Some (t, m, rounds) when m.mfan = None && lit rounds <> None -> (
        match (lit m.mout.lo, lit m.mout.hi, gslots codes t) with
        | Some ml, Some mh, Some slots when mh - ml >= 2 -> (
            let out = { lo = Lit (mh - 2); hi = Lit mh } in
            let reads_ok =
              List.for_all
                (fun ((b, _) as r) ->
                  same_band b out
                  || match read_range r with Some (x, y) -> y < ml || x >= mh | None -> false)
                reads
            in
            if not reads_ok then (
              serial_note "its records are read outside its outcome band";
              g.items)
            else
              match
                try Ok (gshape env (List.map (fun (_, c, h) -> (c, h)) slots))
                with Surgery_generator.Refused why | Qec_surgery_certificate.Invalid why -> Error why
              with
              | Error why ->
                  serial_note why;
                  g.items
              | Ok sh ->
                  env.gcount <- env.gcount + 1;
                  if sh.decls = [] then env.gauthored <- env.gauthored + 1;
                  if not (List.mem sh.sys env.gused) then env.gused <- env.gused @ [ sh.sys ];
                  let wname = Printf.sprintf "%s_%d" sh.sys env.gcount in
                  let sanc = take cur `P sh.anc in
                  let chk = take cur `P sh.rows in
                  let syn = take cur `S (Option.get (lit rounds) * sh.rows) in
                  let sout = take cur `R 1 in
                  let rd = take cur `R sh.anc in
                  let target = List.map (fun (f : lfactor) -> { f with bound_depth = 0; lsel = None }) t in
                  moved := (out, sout) :: !moved;
                  env.glog <-
                    Printf.sprintf "window %s: %s, %d slot(s)%s" wname env.gunit (List.length slots)
                      (if sh.decls = [] then ", exact authored graph provider" else ", generated provider")
                    :: env.glog;
                  gwindow_body ~shape:sh ~wname ~target
                    ~blocks:(List.map (fun (b, _, _) -> b) slots)
                    ~rounds ~sanc ~chk ~syn ~sout ~rd)
        | _ ->
            serial_note "its record bands or logical operands are symbolic or unsupported";
            g.items)
    | _ -> g.items
  in
  let rewritten = seq (List.concat_map one (groups (flatten body))) in
  if !moved = [] then begin
    cur.phys <- start.phys;
    cur.syn <- start.syn;
    cur.recs <- start.recs;
    cur.logi <- start.logi;
    None
  end
  else
    let rewritten =
      List.fold_left (fun p (old, bit) -> rewrite_reads (same_band old) bit 0 p) rewritten !moved
    in
    Some
      ( rewritten,
        {
          phys = cur.phys - start.phys;
          syn = cur.syn - start.syn;
          recs = cur.recs - start.recs;
          logi = cur.logi - start.logi;
        } )

(* Checked native providers are selected before loop/call allocation. Their
   source-cell result is part of that same plan, so no private serial outcome
   must be found and rewritten afterwards. Public [apply] still never enlarges
   an arbitrary serialized QEC interval. *)
let native_graph_lowerer ~catalog:(codes, declarations) lower =
  let env = genv_catalog codes declarations in
  let alternatives = Hashtbl.create 8 in
  let shapes code kind =
    if code.Code.k > cap () then
      failwith "native graph readout: residue count exceeds the existing surgery-window cap";
    let key = (code.Code.name, kind) in
    match Hashtbl.find_opt alternatives key with
    | Some shapes -> shapes
    | None ->
        let shapes = List.init code.k (fun j -> gshape env [ (code, [ (kind, j) ]) ]) in
        Hashtbl.add alternatives key shapes;
        shapes
  in
  fun ~quiet ->
    let emitted = Hashtbl.create 16 and next = ref 0 in
    let provide (p : Local_plan.measurement_protocol) block_name (dst : Qppm_ast.csite) ~source_store =
      match p.target with
      | [ f ] when f.lsel = None && List.mem f.lkind [ Qppm_ast.X; Qppm_ast.Z ] -> (
          match List.assoc_opt f.lfam p.codes with
          | Some code when has_authored_graph env code.name ->
              let choices =
                match fold_ f.logical with
                | Lit j when f.lfam = "LogicalAncilla" && j >= 0 && j < code.Code.k ->
                    Some (false, [ (j, gshape env [ (code, [ (f.lkind, j) ]) ]) ])
                | Mod (_, Lit k) when f.lfam <> "LogicalAncilla" && source_store && k = code.Code.k && k > 1
                  ->
                    Some (true, List.mapi (fun j sh -> (j, sh)) (shapes code f.lkind))
                | _ -> None
              in
              Option.map
                (fun (dispatch, ss) ->
                  if p.phase <> None then
                    failwith "native graph readout: phased parent extraction is unsupported";
                  let declared = List.find_opt (fun (c : Code.block) -> c.name = code.name) codes in
                  if declared <> Some code then
                    failwith "native graph readout: native code differs from its provider catalog";
                  let rounds =
                    match lit p.rounds with
                    | Some n when n > 0 -> n
                    | _ -> failwith "native graph readout: rounds must be a positive literal"
                  in
                  let resources : Resource_frame.t =
                    {
                      syndrome = Lit (List.fold_left (fun n (_, s) -> max n (checked_mul rounds s.rows)) 0 ss);
                      physical = Lit (List.fold_left (fun n (_, s) -> max n (checked_add s.anc s.rows)) 0 ss);
                      records = Lit (List.fold_left (fun n (_, s) -> max n (checked_add 1 s.anc)) 0 ss);
                      logical = Lit 0;
                      source = Lit 0;
                    }
                  in
                  incr next;
                  let id = !next in
                  let name = block_name ^ "NativeGraph" ^ string_of_int id in
                  let output (start : Resource_frame.t) = Local_plan.band start.records (Lit 1) in
                  let binding ~(start : Resource_frame.t) ~depth =
                    if source_store then SelSrc (dst.creg, fold_ (of_gexpr dst.cidx))
                    else SelBits (CRec, output start, depth)
                  in
                  let body ~(start : Resource_frame.t) ~depth =
                    let branch (j, sh) =
                      let target = [ { f with logical = Lit j; lsel = None } ] in
                      let sanc = Local_plan.band start.physical (Lit sh.anc) in
                      let chk = Local_plan.band sanc.hi (Lit sh.rows) in
                      let syn = Local_plan.band start.syndrome (Lit (checked_mul rounds sh.rows)) in
                      let sout = output start in
                      let rd = Local_plan.band sout.hi (Lit sh.anc) in
                      let wname = name ^ "Arm" ^ string_of_int j in
                      Hashtbl.replace emitted wname (id, dispatch);
                      let store =
                        if source_store then
                          [
                            Stmt (StoreSrc (dst.creg, fold_ (of_gexpr dst.cidx), SelBits (CRec, sout, depth)));
                          ]
                        else []
                      in
                      let body =
                        seq
                          (gwindow_body ~shape:sh ~wname ~target
                             ~blocks:[ (f.lfam, f.patch) ]
                             ~rounds:p.rounds ~sanc ~chk ~syn ~sout ~rd
                          @ store)
                      in
                      if not dispatch then body
                      else
                        (* Source parsers reserve rv_: source names cannot capture
                        this unused arm binder. Private literal readouts need no arm. *)
                        ForRange
                          ( "rv_nativeGraphChoice" ^ string_of_int id ^ "_" ^ string_of_int j,
                            Lit 0,
                            fold_ (idx_equal f.logical (Lit j)),
                            body )
                    in
                    seq (List.map branch ss)
                  in
                  { Local_plan.resources; body; binding })
                choices
          | _ -> None)
      | _ -> None
    in
    let lowered = Local_plan.with_measurement_provider provide (fun () -> lower ~quiet) in
    (* Native lowering may retry as it discovers kept source registers. Count
       only the selected bodies that survive in the final emitted file. *)
    let sites = Hashtbl.create 16 and fixed = Hashtbl.create 16 and arms = ref 0 in
    let rec count = function
      | Stmt (Surgery s) -> (
          match Hashtbl.find_opt emitted s.wname with
          | Some (id, dispatch) ->
              Hashtbl.replace sites id ();
              if dispatch then incr arms else Hashtbl.replace fixed id ()
          | None -> ())
      | Seq (a, b) ->
          count a;
          count b
      | ForRange (_, _, _, b) | Guard (_, b) -> count b
      | _ -> ()
    in
    count lowered.Rules1.file.body;
    List.iter (fun (g : gadget) -> count g.gbody) lowered.file.gadgets;
    ( lowered,
      [
        Printf.sprintf
          "native graph readouts: %d source measurements, %d exact residue arms, %d fixed singleton sites; \
           native allocation, result bindings and source loops retained"
          (Hashtbl.length sites) !arms (Hashtbl.length fixed);
      ] )
