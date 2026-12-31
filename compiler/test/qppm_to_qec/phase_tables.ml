(* The phase-table passes on the paper's own gadgets (Gidney2025's `.qppm`), on a state vector, at small sizes:
   `merge-grids`, `pending-release` and `half-lookup`.  Each side runs with random outcomes; the state left on the
   data must agree, every helper wire must be back at |0>, and a mutated rewrite must be caught. *)
open Formalrv_compile
open Gexpr
open Qppm_ast
open Qppm_statevector

let checked = ref 0

let check name ok =
  if not ok then failwith ("phase tables: " ^ name);
  incr checked

let paper = lazy (Qppm_parse.parse_path (Test_support.repo "FormalRV/Audit/Gidney2025/Gidney2025.qppm"))

let table seed name i =
  let h = Hashtbl.hash (seed, name, i) in
  h land 0xffff

let gadget f n = Option.get (find_gadget f n)

(* The window of [g] from its first item satisfying [from] through [count] items. *)
let window items from n =
  let rec go = function
    | [] -> failwith "phase tables: no window"
    | x :: _ as here when from x -> List.filteri (fun i _ -> i < n) here
    | _ :: t -> go t
  in
  go items

let call_of name = function Call (n, _, _) -> String.equal n name | _ -> false

let run file ~seed ~tables ~values ~preset ~inputs body =
  let st = create seed in
  seed_inputs st inputs;
  List.iter (fun (r, v) -> Hashtbl.replace st.records (C, r) v) preset;
  run st file ~tables values body;
  st

(* ── merge-grids: the two grids that end gUnloop3Step. ───────────────────────────── *)

let merge_grids () =
  let f = Lazy.force paper in
  let items = Phase_grid.list_of (gadget f "gUnloop3Step").gbody in
  let body = window items (call_of "powerProduct") 6 in
  (* powerProduct, powerProduct, grid, grid, release, release *)
  check "the window holds two grids"
    (List.length (List.filter (fun x -> Phase_grid.of_ast x <> None) body) = 2);
  List.iter
    (fun w ->
      let host = { empty_file with gadgets = f.gadgets; prog_body = Some (seq_all body) } in
      let merged, n = Merge_grids.apply { host with gadgets = [] } in
      check "the pair merges" (n = 1);
      let m_body = Option.get merged.prog_body in
      check "one grid is left"
        (List.length (List.filter (fun x -> Phase_grid.of_ast x <> None) (Phase_grid.list_of m_body)) = 1);
      let k = 2 * w in
      let values =
        [ ("w3", w); ("addrBase", 0); ("ppBase", k); ("helpBase", 0); ("ell", 2); ("tOff", 0); ("cb", 0) ]
      in
      let inputs = List.init k (fun i -> (Q, i)) in
      for seed = 1 to 12 do
        let tables = table seed in
        let preset = List.init 400 (fun r -> (r, Hashtbl.hash (seed, r) land 1 = 1)) in
        let a = run f ~seed ~tables ~values ~preset ~inputs (seq_all body) in
        let b = run f ~seed:(seed + 100) ~tables ~values ~preset ~inputs m_body in
        check "merged grid keeps the state" (close (reduced a inputs) (reduced b inputs));
        (* the second table does matter: dropping it is caught, for some seed below *)
        ()
      done;
      let differs =
        List.exists
          (fun seed ->
            let tables = table seed in
            let preset = List.init 400 (fun r -> (r, Hashtbl.hash (seed, r) land 1 = 1)) in
            let without = List.filteri (fun i _ -> i <> 3) body in
            let a = run f ~seed ~tables ~values ~preset ~inputs (seq_all body) in
            let b = run f ~seed ~tables ~values ~preset ~inputs (seq_all without) in
            not (close (reduced a inputs) (reduced b inputs)))
          (List.init 12 (fun i -> i + 1))
      in
      check "the second table changes the state" differs)
    [ 1; 2 ]

(* ── pending-release: a tree released, then a phaseup on the same address. ───────── *)

let pending () =
  let f = Lazy.force paper in
  let tail = window (Phase_grid.list_of (gadget f "gUnloop3Step").gbody) (call_of "powerProduct") 6 in
  let grid_items = List.filteri (fun i _ -> i <> 3) tail in
  let released k =
    [
      Call ("powerProduct", [ k; Var "addrBase"; Var "ppBase" ], MapId);
      Call ("powerProductRelease", [ k; Var "addrBase"; Var "ppBase"; Var "treeCb" ], MapId);
    ]
  in
  let program between = seq_all (released (Mul (Lit 2, Var "w3")) @ between @ grid_items) in
  let host between = { f with prog_body = Some (program between); gadgets = f.gadgets } in
  (* with no later window the rewrite is off, and nothing else of the program moves *)
  let point w = [ ("w3", w); ("addrBase", 0); ("ppBase", 2 * w); ("helpBase", 0) ] in
  let spectator = 200 in
  let harmless = [ FrameP [ { qubit = Lit 0; kind = Z; reg = Q; sel = None } ] ] in
  let harmful = [ FrameP [ { qubit = Lit 0; kind = X; reg = Q; sel = None } ] ] in
  (* the rewrite reads the program body as a block only through a gadget: wrap it *)
  let wrapped between =
    {
      f with
      gadgets =
        f.gadgets
        @ [
            {
              gname = "pendingWindow";
              gparams = [ "w3"; "addrBase"; "ppBase"; "helpBase"; "ell"; "tOff"; "cb"; "treeCb" ];
              gbody = program between;
            };
          ];
    }
  in
  ignore host;
  ignore spectator;
  List.iter
    (fun w ->
      let k = 2 * w in
      let out, n = Pending_release.apply ~point:(point w) (wrapped harmless) in
      let _, base = Pending_release.apply ~point:(point w) f in
      check "the release defers" (n = base + 1);
      let _, m = Pending_release.apply ~point:(point w) (wrapped harmful) in
      check "an X factor on the address stops it" (m = base);
      let values =
        [
          ("w3", w);
          ("addrBase", 0);
          ("ppBase", k);
          ("helpBase", 0);
          ("ell", 2);
          ("tOff", 0);
          ("cb", 0);
          ("treeCb", 500);
        ]
      in
      let args = List.map (fun (_, v) -> Lit v) values in
      let inputs = List.init k (fun i -> (Q, i)) in
      for seed = 1 to 8 do
        let tables = table seed in
        let preset = List.init 400 (fun r -> (r, Hashtbl.hash (seed, r) land 1 = 1)) in
        let entry = Call ("pendingWindow", args, MapId) in
        let a = run (wrapped harmless) ~seed ~tables ~values ~preset ~inputs entry in
        let b = run out ~seed:(seed + 500) ~tables ~values ~preset ~inputs entry in
        check "the pending table keeps the state" (close (reduced a inputs) (reduced b inputs))
      done;
      (* mutation: the stripped release with no table in the grid is wrong for some outcome *)
      let stripped =
        {
          out with
          gadgets =
            List.map
              (fun (g : gadget) ->
                if String.equal g.gname "pendingWindow" then
                  {
                    g with
                    gbody =
                      seq_all
                        (List.map
                           (function
                             | x when Phase_grid.of_ast x <> None ->
                                 let grid = Option.get (Phase_grid.of_ast x) in
                                 Phase_grid.to_ast { grid with count = Lit 0 }
                             | x -> x)
                           (Phase_grid.list_of g.gbody));
                  }
                else g)
              out.gadgets;
        }
      in
      let differs =
        List.exists
          (fun seed ->
            let tables _ _ = 0 in
            let preset = [] in
            let entry = Call ("pendingWindow", args, MapId) in
            let a = run (wrapped harmless) ~seed ~tables ~values ~preset ~inputs entry in
            let b = run stripped ~seed:(seed + 500) ~tables ~values ~preset ~inputs entry in
            not (close (reduced a inputs) (reduced b inputs)))
          (List.init 16 (fun i -> i + 1))
      in
      if k >= 4 then check "without the table the corrections are lost" differs)
    [ 1; 2 ]

(* ── pending-release under a guard: a tree that runs only when a record holds (gLoop4Step's second lookup),
   alone and after an unguarded tree that defers to the same grid. ────────────────────────────────────── *)

let pending_guarded () =
  let f = Lazy.force paper in
  let tail = window (Phase_grid.list_of (gadget f "gUnloop3Step").gbody) (call_of "powerProduct") 6 in
  let grid_items = List.filteri (fun i _ -> i <> 3) tail in
  let tree cb =
    [
      Call ("powerProduct", [ Mul (Lit 2, Var "w3"); Var "addrBase"; Var "ppBase" ], MapId);
      Call ("powerProductRelease", [ Mul (Lit 2, Var "w3"); Var "addrBase"; Var "ppBase"; Var cb ], MapId);
    ]
  in
  let guard = { creg = C; cidx = Lit 600 } in
  let program first =
    seq_all ((if first then tree "treeCb" else []) @ [ Cond (guard, seq_all (tree "guardCb")) ] @ grid_items)
  in
  let params = [ "w3"; "addrBase"; "ppBase"; "helpBase"; "ell"; "tOff"; "cb"; "treeCb"; "guardCb" ] in
  let wrapped first =
    { f with gadgets = f.gadgets @ [ { gname = "guardWindow"; gparams = params; gbody = program first } ] }
  in
  let point w = [ ("w3", w); ("addrBase", 0); ("ppBase", 2 * w); ("helpBase", 0) ] in
  List.iter
    (fun (w, first) ->
      let k = 2 * w in
      let _, base = Pending_release.apply ~point:(point w) f in
      let out, n = Pending_release.apply ~point:(point w) (wrapped first) in
      check "the guarded release defers" (n = base + if first then 2 else 1);
      let values =
        [
          ("w3", w);
          ("addrBase", 0);
          ("ppBase", k);
          ("helpBase", 0);
          ("ell", 2);
          ("tOff", 0);
          ("cb", 0);
          ("treeCb", 500);
          ("guardCb", 700);
        ]
      in
      let entry = Call ("guardWindow", List.map (fun (_, v) -> Lit v) values, MapId) in
      let inputs = List.init k (fun i -> (Q, i)) in
      let preset seed taken =
        (600, taken) :: List.init 400 (fun r -> (r, Hashtbl.hash (seed, r) land 1 = 1))
      in
      for seed = 1 to 8 do
        List.iter
          (fun taken ->
            let tables = table seed in
            let a = run (wrapped first) ~seed ~tables ~values ~preset:(preset seed taken) ~inputs entry in
            let b = run out ~seed:(seed + 700) ~tables ~values ~preset:(preset seed taken) ~inputs entry in
            check "the guarded pending table keeps the state" (close (reduced a inputs) (reduced b inputs)))
          [ true; false ]
      done;
      (* mutation: the grid without the guarded family loses the guarded tree's corrections for some outcome *)
      let dropped =
        {
          out with
          gadgets =
            List.map
              (fun (g : gadget) ->
                if String.equal g.gname "guardWindow" then
                  {
                    g with
                    gbody =
                      seq_all
                        (List.map
                           (function
                             | x when Phase_grid.of_ast x <> None -> (
                                 let grid = Option.get (Phase_grid.of_ast x) in
                                 match grid.count with
                                 | Add (prev, _) -> Phase_grid.to_ast { grid with count = prev }
                                 | _ -> x)
                             | x -> x)
                           (Phase_grid.list_of g.gbody));
                  }
                else g)
              out.gadgets;
        }
      in
      let differs =
        List.exists
          (fun seed ->
            let tables _ _ = 0 in
            let a = run (wrapped first) ~seed ~tables ~values ~preset:[ (600, true) ] ~inputs entry in
            let b = run dropped ~seed:(seed + 700) ~tables ~values ~preset:[ (600, true) ] ~inputs entry in
            not (close (reduced a inputs) (reduced b inputs)))
          (List.init 16 (fun i -> i + 1))
      in
      if k >= 4 then check "without the guarded family the corrections are lost" differs)
    [ (1, false); (2, false); (2, true) ];
  (* a formal the lowering's hygiene renamed (`addrBase` -> `qecParamN`) reads its value through its caller, which
     passes the program parameter *)
  let renamed =
    List.map
      (fun p -> if List.mem p [ "w3"; "addrBase"; "ppBase"; "helpBase" ] then "qecP_" ^ p else p)
      params
  in
  let sub = List.map2 (fun p q -> (p, Var q)) params renamed in
  let window =
    {
      gname = "guardWindow";
      gparams = renamed;
      gbody = map_exprs (Stream_accesses.subst_g sub) (program false);
    }
  in
  let outer =
    {
      gname = "guardOuter";
      gparams = [];
      gbody = Call ("guardWindow", List.map (fun p -> Var p) params, MapId);
    }
  in
  let host = { f with gadgets = f.gadgets @ [ window; outer ] } in
  let _, base = Pending_release.apply ~point:(point 2) f in
  let _, n = Pending_release.apply ~point:(point 2) host in
  check "a renamed formal takes its caller's value" (n = base + 1)

(* ── half-lookup's release precondition (F10): the read wire t is neither half's wire, at every call. ── *)

let half_requires () =
  let f = Lazy.force paper in
  let out, n = Half_lookup.apply f in
  check "the paper's lookup is rewritten" (n = 1);
  let text = Half_lookup.spec_text out in
  check "the release carries its precondition"
    (List.mem_assoc Half_lookup.release_name (Requires.of_qppm_text text));
  check "the release's formals are declared"
    (List.assoc_opt Half_lookup.release_name (Qec_requires.source_formals text) = Some [ "x"; "y"; "t"; "cb" ]);
  check "no release, no text" (Half_lookup.spec_text f = "");
  let rec value env = function
    | Lit n -> n
    | Var v -> (
        match List.assoc_opt v env with
        | Some n -> n
        | None -> failwith "phase tables: an argument has no value")
    | Add (a, b) -> value env a + value env b
    | Sub (a, b) -> max 0 (value env a - value env b)
    | Mul (a, b) -> value env a * value env b
    | Div (a, b) ->
        let d = value env b in
        if d = 0 then 0 else value env a / d
    | Mod (a, b) ->
        let d = value env b in
        if d = 0 then value env a else value env a mod d
    | Pow (a, b) ->
        let rec pw x n = if n = 0 then 1 else x * pw x (n - 1) in
        pw (value env a) (value env b)
    | IfLt (a, b, c, d) -> value env (if value env a < value env b then c else d)
    | _ -> failwith "phase tables: an argument has no value"
  in
  let calls = ref 0 in
  let rec walk env = function
    | App (a, b) ->
        walk env a;
        walk env b
    | ForRange (v, lo, hi, b) ->
        for i = value env lo to value env hi - 1 do
          walk ((v, i) :: env) b
        done
    | Ite (PNonzero e, a, b) -> (
        match value env e with
        | v -> if v <> 0 then walk env a else walk env b
        | exception Failure _ ->
            walk env a;
            walk env b)
    | Ite (_, a, b) ->
        walk env a;
        walk env b
    | Cond (_, b) | CondNot (_, b) -> walk env b
    | Call (name, [ x; y; t; _ ], _) when String.equal name Half_lookup.release_name ->
        incr calls;
        let x = value env x and y = value env y and t = value env t in
        check "x < t and y < t at the call" (x + 1 <= t && y + 1 <= t)
    | _ -> ()
  in
  let g = gadget out "lookupPP" in
  List.iter
    (fun a ->
      let env = List.combine g.gparams [ a; 3; 0; a; a + (1 lsl a) + 1; 1; 0; 0 ] in
      let before = !calls in
      walk env g.gbody;
      check "every cell with two halves calls the release"
        (!calls - before = ((1 lsl (a / 2)) - 1) * ((1 lsl (a - (a / 2))) - 1)))
    [ 3; 4; 5; 6 ]

(* ── defer-fixups (F14): the adder's in-place fix-up, then a grid with a cell on its two wires. ──────────── *)

let fixups () =
  let f = Lazy.force paper in
  let grid =
    List.find
      (fun x -> Phase_grid.of_ast x <> None)
      (window (Phase_grid.list_of (gadget f "gUnloop3Step").gbody) (call_of "powerProduct") 6)
  in
  (* the fix-up of the adder's reverse cell i = 1: wires 3 and 4, its read wire 5 *)
  let rec from_read = function
    | (MeasP ([ { kind = Z; qubit; _ } ], _) as read) :: (Cond _ as cnd) :: _
      when Phase_grid.same_expr qubit (Add (Mul (Lit 3, Var "i"), Lit 2)) ->
        [ read; cnd ]
    | _ :: rest -> from_read rest
    | [] -> failwith "phase tables: no fix-up in the adder"
  in
  let fix =
    List.map
      (map_exprs (Stream_accesses.subst_g [ ("i", Lit 1); ("cb", Lit 600) ]))
      (from_read (Phase_grid.list_of (gadget f "gidneyMeasInteriorRev").gbody))
  in
  let params = (gadget f "gUnloop3Step").gparams in
  let host =
    {
      f with
      gadgets = f.gadgets @ [ { gname = "fixWindow"; gparams = params; gbody = seq_all (fix @ [ grid ]) } ];
    }
  in
  let point = [ ("w3", 2); ("ppBase", 0); ("ell", 2); ("tOff", 0); ("cb", 0) ] in
  let _, base = Defer_fixups.apply ~point f in
  let out, r = Defer_fixups.apply ~point host in
  check "the fix-up joins the grid" (r.Defer_fixups.deferred = base.Defer_fixups.deferred + 1);
  check "the adder's own fix-ups have no grid: kept"
    (base.Defer_fixups.deferred = 0 && base.Defer_fixups.kept <> []);
  let values = List.map (fun p -> (p, match List.assoc_opt p point with Some v -> v | None -> 0)) params in
  let entry = Call ("fixWindow", List.map (fun (_, v) -> Lit v) values, MapId) in
  let inputs = List.init 8 (fun i -> (Q, i)) in
  for seed = 1 to 12 do
    let tables = table seed in
    let preset = List.init 400 (fun r -> (r, Hashtbl.hash (seed, r) land 1 = 1)) in
    let a = run host ~seed ~tables ~values ~preset ~inputs entry in
    let b = run out ~seed ~tables ~values ~preset ~inputs entry in
    check "the deferred fix-up keeps the state" (close (reduced a inputs) (reduced b inputs))
  done;
  (* mutation: the grid without the fix-up's family loses the correction for some outcome *)
  let dropped =
    {
      out with
      gadgets =
        List.map
          (fun (g : gadget) ->
            if String.equal g.gname "fixWindow" then
              {
                g with
                gbody =
                  seq_all
                    (List.map
                       (function
                         | x when Phase_grid.of_ast x <> None -> (
                             let grid = Option.get (Phase_grid.of_ast x) in
                             match grid.count with
                             | Add (prev, _) -> Phase_grid.to_ast { grid with count = prev }
                             | _ -> x)
                         | x -> x)
                       (Phase_grid.list_of g.gbody));
              }
            else g)
          out.gadgets;
    }
  in
  let differs =
    List.exists
      (fun seed ->
        let tables = table seed in
        let preset = List.init 400 (fun r -> (r, Hashtbl.hash (seed, r) land 1 = 1)) in
        let a = run host ~seed ~tables ~values ~preset ~inputs entry in
        let b = run dropped ~seed ~tables ~values ~preset ~inputs entry in
        not (close (reduced a inputs) (reduced b inputs)))
      (List.init 16 (fun i -> i + 1))
  in
  check "without the fix-up's family the correction is lost" differs

(* ── half-lookup: lookupPP, on the words it writes. ──────────────────────────────── *)

let half () =
  let f = Lazy.force paper in
  let out, n = Half_lookup.apply f in
  check "the paper's lookup is rewritten" (n = 1);
  let words seed a w addr =
    let s = ref 0 in
    for x = 0 to (1 lsl a) - 1 do
      if x land addr = x then s := !s lxor (table seed "Tanf" x land ((1 lsl w) - 1))
    done;
    !s
  in
  List.iter
    (fun (a, full_too) ->
      let w = 3 in
      let pp = a in
      let posb = pp + (1 lsl a) + 1 in
      let values = [] in
      let entry = Call ("lookupPP", [ Lit a; Lit w; Lit 0; Lit pp; Lit posb; Lit 1; Lit 0; Lit 0 ], MapId) in
      let inputs = List.init a (fun i -> (Q, i)) in
      let data = inputs @ List.init w (fun j -> (Q, posb + j)) in
      for seed = 1 to if a >= 5 then 2 else 5 do
        let tables = table seed in
        let b = run out ~seed:(seed + 40) ~tables ~values ~preset:[] ~inputs entry in
        let got = reduced b data in
        (* the state: each address amplitude, carrying the word its table gives *)
        Array.iteri
          (fun v z ->
            let addr = v land ((1 lsl a) - 1) and word = v lsr a in
            if C.norm2 z > 1e-12 then check "the word is the table's" (word = words seed a w addr))
          got;
        if full_too then begin
          let c = run f ~seed ~tables ~values ~preset:[] ~inputs entry in
          check "half products keep the state" (close got (reduced c data))
        end
      done)
    [ (3, true); (4, true); (5, false); (6, false) ];
  (* the AND count stays the paper's: 57 at six address bits, and only 17 wires are ever set *)
  let st = create 3 in
  seed_inputs st (List.init 6 (fun i -> (Q, i)));
  let touched = Hashtbl.create 64 in
  Qppm_statevector.run st out ~tables:(table 3) []
    (Call ("lookupPP", [ Lit 6; Lit 3; Lit 0; Lit 6; Lit 71; Lit 1; Lit 0; Lit 0 ], MapId));
  Hashtbl.iter (fun (reg, q) _ -> if reg = Q && q >= 6 && q < 71 then Hashtbl.replace touched q ()) st.product;
  Hashtbl.iter (fun (reg, q) _ -> if reg = Q && q >= 6 && q < 71 then Hashtbl.replace touched q ()) st.pos;
  check "the AND count is unchanged" (st.autoccz = 57);
  check "seventeen wires, not sixty-four" (Hashtbl.length touched = 17)

(* ── half-lookup with pending-release: the whole release goes to the phaseup. ─────── *)

let half_pending () =
  let f = Lazy.force paper in
  let tail = window (Phase_grid.list_of (gadget f "gUnloop3Step").gbody) (call_of "powerProduct") 6 in
  let grid_items = List.filteri (fun i _ -> i <> 3) tail in
  List.iter
    (fun w ->
      let a = 2 * w in
      let help = a + (1 lsl a) + 2 in
      let body =
        Call
          ( "lookupPP",
            [
              Mul (Lit 2, Var "w3");
              Lit 3;
              Var "addrBase";
              Var "ppBase";
              Var "helpBase";
              Lit 1;
              Var "tOff";
              Var "treeCb";
            ],
            MapId )
        :: grid_items
      in
      let params = [ "w3"; "addrBase"; "ppBase"; "helpBase"; "ell"; "tOff"; "cb"; "treeCb" ] in
      let host =
        { f with gadgets = f.gadgets @ [ { gname = "halfWindow"; gparams = params; gbody = seq_all body } ] }
      in
      let point = [ ("w3", w); ("addrBase", 0); ("ppBase", a); ("helpBase", help) ] in
      let _, base = Half_lookup.apply_pending ~point f in
      let out, n = Half_lookup.apply_pending ~point host in
      check "the lookup and its release defer" (n = base + 1);
      let values =
        [
          ("w3", w);
          ("addrBase", 0);
          ("ppBase", a);
          ("helpBase", help);
          ("ell", 2);
          ("tOff", 0);
          ("cb", 0);
          ("treeCb", 500);
        ]
      in
      let entry = Call ("halfWindow", List.map (fun (_, v) -> Lit v) values, MapId) in
      let inputs = List.init a (fun i -> (Q, i)) in
      let data = inputs @ List.init 3 (fun j -> (Q, help + j)) in
      for seed = 1 to 6 do
        let tables = table seed in
        let preset = List.init 400 (fun r -> (r, Hashtbl.hash (seed, r) land 1 = 1)) in
        let x = run host ~seed ~tables ~values ~preset ~inputs entry in
        let y = run out ~seed:(seed + 300) ~tables ~values ~preset ~inputs entry in
        check "half products with a pending table keep the state" (close (reduced x data) (reduced y data))
      done)
    [ 2 ]

(* ── toggle-fold on Jacinto's lookup node: no undo CNOT, the same table (J26 F05). ──────── *)

let jacinto () =
  let f = Qppm_parse.parse_path (Test_support.repo "FormalRV/Audit/Jacinto2026/Jacinto2026.qppm") in
  let out, n = Toggle_fold.apply f in
  check "the node's undo CNOT is a window" (n >= 1);
  let rec reads = function
    | App (x, y) | Ite (_, x, y) -> reads x + reads y
    | ForRange (_, _, _, x) | Cond (_, x) | CondNot (_, x) -> reads x
    | MeasP _ -> 1
    | _ -> 0
  in
  check "the node drops the undo's six measurements"
    (reads (gadget out "jcQROM").gbody + 6 = reads (gadget f "jcQROM").gbody);
  (* jcQROM(d, W, eB, we, sB, ancB, tB, ctl, base, tOff, cb): the address on q[0, d), the control at ctl *)
  List.iter
    (fun d ->
      let w = 2 in
      let ancb = d and tb = 2 * d and ctl = (2 * d) + w in
      let entry =
        Call
          ( "jcQROM",
            [ Lit d; Lit w; Lit 0; Lit d; Lit 0; Lit ancb; Lit tb; Lit ctl; Lit 0; Lit 0; Lit 0 ],
            MapId )
      in
      let inputs = (Q, ctl) :: List.init d (fun i -> (Q, i)) in
      let data = inputs @ List.init w (fun j -> (Q, tb + j)) in
      for seed = 1 to 6 do
        let tables = table seed in
        let a = run f ~seed ~tables ~values:[] ~preset:[] ~inputs entry in
        let b = run out ~seed:(seed + 9) ~tables ~values:[] ~preset:[] ~inputs entry in
        check "the folded node keeps the state" (close (reduced a data) (reduced b data))
      done)
    [ 2; 3 ]

(* ── parallel-copies: which nests it may mark. ──────────────────────────────────── *)

let copies () =
  let f = Qppm_parse.parse_path (Test_support.repo "FormalRV/Audit/CainXu2026/CainXu2026.qppm") in
  let binder_of = function ForRange (v, _, _, _) -> v | _ -> "" in
  let out, n = Parallel_copies.apply f in
  check "Cain-Xu's decoder copies are marked" (n >= 2);
  let items = Phase_grid.list_of (gadget out "decQROMCopies").gbody in
  check "the address copies start together" (String.equal (binder_of (List.nth items 0)) "partrip_j");
  (match List.nth items 1 with
  | ForRange ("k", _, _, ForRange ("partrip_j", _, _, ForRange ("partrip_i", _, _, _))) -> incr checked
  | _ -> failwith "phase tables: the level's copies are not marked");
  (* a fan-out shares its control, so its trips stay in order *)
  let q k e = { reg = Q; kind = k; qubit = e; sel = None } in
  let i = Var "i" in
  let shared =
    ForRange
      ("i", Lit 0, Var "n", seq_all [ MeasP ([ q Z (Lit 0); q X (Add (i, Lit 1)) ], { creg = M; cidx = i }) ])
  in
  let _, none =
    Parallel_copies.apply { empty_file with gadgets = [ { gname = "g"; gparams = [ "n" ]; gbody = shared } ] }
  in
  check "shared control stays serial" (none = 0);
  (* a held factory state stays serial too *)
  let held =
    ForRange
      ( "i",
        Lit 0,
        Var "n",
        seq_all [ PrepMagic (AutoCczState, Mul (Lit 9, i)); MeasP ([ q Z i ], { creg = M; cidx = i }) ] )
  in
  let _, none =
    Parallel_copies.apply { empty_file with gadgets = [ { gname = "g"; gparams = [ "n" ]; gbody = held } ] }
  in
  check "a factory state stays serial" (none = 0)

let () =
  jacinto ();
  copies ();
  half_pending ();
  merge_grids ();
  pending ();
  pending_guarded ();
  half_requires ();
  fixups ();
  half ();
  Printf.printf "phase tables: %d checks passed\n" !checked
