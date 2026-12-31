(* Record transport on R1's default path: every program below is compiled and its concrete
   frame trace compared with the source's, for every outcome string and parameter point.
   Ambiguous or runtime-guarded latest writers read the source record register.  Formerly
   `record_selection.ml`, which also exercised the retired `--select-record-writers`. *)
open Formalrv_compile
open Gexpr

let check label b = if not b then failwith ("record traces: " ^ label)
let code = Code.rotated_surface 1
let parse = Qppm_parse.parse_file
let compile text = Rules1.compile code (parse text)

let rec value env = function
  | Lit n -> n
  | Var v -> List.assoc v env
  | Add (a, b) -> value env a + value env b
  | Sub (a, b) -> max 0 (value env a - value env b)
  | Mul (a, b) -> value env a * value env b
  | Div (a, b) ->
      let b = value env b in
      if b = 0 then 0 else value env a / b
  | Mod (a, b) ->
      let b = value env b in
      if b = 0 then value env a else value env a mod b
  | Pow (a, b) -> int_of_float (float_of_int (value env a) ** float_of_int (value env b))
  | Arr _ | TableMax _ -> failwith "oracle table not used"
  | (IfLt _ | RecBand _ | Sum _) as e -> Gexpr.no_index_image e

(* Independent record oracle. Source writes overwrite a dictionary. Target
   writes assign fresh measurement bands; corrections read their actual parity,
   or the source record register cell a store filled from such a parity.
   It checks record transport, not the quantum implementation of measurement. *)
let source_trace file env bits =
  let records = Hashtbl.create 8 and serial = ref 0 and trace = ref [] in
  let eval env e = value env (of_gexpr e) in
  let rec run env = function
    | Qppm_ast.Nop -> ()
    | App (a, b) ->
        run env a;
        run env b
    | ForRange (v, lo, hi, b) ->
        for i = eval env lo to eval env hi - 1 do
          run ((v, i) :: env) b
        done
    | Ite (pred, a, b) ->
        let test =
          match pred with
          | PIsZero e -> eval env e = 0
          | PNonzero e -> eval env e <> 0
          | PTestBit (e, k) -> eval env e land (1 lsl eval env k) <> 0
        in
        run env (if test then a else b)
    | Call (name, args, MapId) ->
        let callee = Option.get (Qppm_ast.find_gadget file name) in
        let actuals = List.map (eval env) args in
        run (List.combine callee.gparams actuals @ env) callee.gbody
    | MeasP (_, s) ->
        Hashtbl.replace records (s.creg, eval env s.cidx) (bits land (1 lsl !serial) <> 0);
        incr serial
    | Cond (s, b) ->
        if Option.value ~default:false (Hashtbl.find_opt records (s.creg, eval env s.cidx)) then run env b
    | FrameP fs -> List.iter (fun (f : Qppm_ast.pfactor) -> trace := eval env f.qubit :: !trace) fs
    | _ -> failwith "source oracle unsupported instruction"
  in
  run env (Option.get file.Qppm_ast.prog_body);
  List.rev !trace

let target_trace file env bits =
  let records = Hashtbl.create 16 and sources = Hashtbl.create 8 and serial = ref 0 and trace = ref [] in
  let selector env base = function
    | Qec_ast.SelBits (CRec, b, _) ->
        let parity = ref false in
        for i = base + value env b.lo to base + value env b.hi - 1 do
          parity := !parity <> Hashtbl.find records i
        done;
        !parity
    | Qec_ast.SelSrc (r, i) -> Option.value ~default:false (Hashtbl.find_opt sources (r, value env i))
    | _ -> failwith "target oracle unsupported selector"
  in
  let rec run env base = function
    | Qec_ast.Skip -> ()
    | Seq (a, b) ->
        run env base a;
        run env base b
    | ForRange (v, lo, hi, b) ->
        for i = value env lo to value env hi - 1 do
          run ((v, i) :: env) base b
        done
    | Guard (s, b) -> if List.for_all (selector env base) s then run env base b
    | Stmt (MergeOp (_, Some m)) ->
        for i = base + value env m.mout.lo to base + value env m.mout.hi - 1 do
          check "fresh target measurement record" (not (Hashtbl.mem records i));
          Hashtbl.add records i (i = base + value env m.mout.hi - 1 && bits land (1 lsl !serial) <> 0)
        done;
        incr serial
    | Stmt (CondFrame (s, fs)) ->
        if List.for_all (selector env base) s then
          List.iter (fun (f : Qec_ast.lfactor) -> trace := value env f.patch :: !trace) fs
    | Stmt (Frame fs) -> List.iter (fun (f : Qec_ast.lfactor) -> trace := value env f.patch :: !trace) fs
    | Stmt (StoreSrc (r, i, s)) -> Hashtbl.replace sources (r, value env i) (selector env base s)
    | Stmt _ -> ()
    | Call (name, args) ->
        let callee = List.find (fun (g : Qec_ast.gadget) -> g.gname = name) file.Qec_ast.gadgets in
        let actuals =
          List.filter_map
            (fun (formal, actual) ->
              match formal with Qec_ast.FIdx name -> Some (name, value env actual) | FFam _ -> None)
            (List.combine callee.gformals args)
        in
        run (actuals @ env) (base + List.assoc "rv_recbase" actuals) callee.gbody
  in
  run env 0 file.Qec_ast.body;
  List.rev !trace

let trials = ref 0

let compare text values outcomes =
  let source = parse text in
  let result = compile text in
  check "complete lowering"
    (result.unresolved = [] && result.refusals = [] && Qec_ast.drops_lost result.drops = 0);
  List.iter
    (fun env ->
      for bits = 0 to outcomes - 1 do
        check "concrete source/target frame trace"
          (source_trace source env bits = target_trace result.file env bits);
        incr trials
      done)
    values

let base = "params i, j, k\ncode surface d=1\nprogram[q: 2, c: i+j+k+4]:\n"
let write index = "  measure Z data[0] -> c[" ^ index ^ "]\n"
let read index = "  when c[" ^ index ^ "]:\n    frame X data[1]\n"

let values =
  List.concat_map
    (fun i ->
      List.concat_map (fun j -> List.init 4 (fun k -> [ ("i", i); ("j", j); ("k", k) ])) [ 0; 1; 2; 3 ])
    [ 0; 1; 2; 3 ]

let () =
  let aliases = base ^ write "i" ^ write "j" ^ write "k" ^ read "i" in
  compare aliases values 8;
  compare (base ^ write "i" ^ write "i-1" ^ read "i") values 4;
  compare (base ^ write "i" ^ write "i+1" ^ read "i") values 4;
  compare (base ^ write "i" ^ write "j" ^ write "i" ^ read "i") values 8;
  compare (base ^ write "i" ^ "  measure Z data[0] -> m[j]\n" ^ read "i") values 4;
  compare
    (base ^ write "i"
   ^ "  for 0 <= trip < 1:\n    measure Z data[0] -> c[j]\n    when c[i]:\n      frame X data[1]\n")
    values 4;
  compare
    (base
   ^ "  for 0 <= trip < 3:\n\
     \    measure Z data[0] -> c[i]\n\
     \    measure Z data[0] -> c[j]\n\
     \    when c[i]:\n\
     \      frame X data[1]\n")
    values 64;
  compare
    (base ^ write "i" ^ "  if k = 0:\n    measure Z data[0] -> c[j]\n  else:\n    measure Z data[0] -> c[k]\n"
   ^ read "i")
    values 4;
  compare
    (base ^ write "i"
   ^ "  if k = 0:\n\
     \    if j = 0:\n\
     \      measure Z data[0] -> c[j]\n\
     \    else:\n\
     \      frame X data[0]\n\
     \  else:\n\
     \    frame X data[0]\n" ^ read "i")
    values 4;
  compare (base ^ write "i" ^ "  for 0 <= trip < j:\n    measure Z data[0] -> c[trip]\n" ^ read "i") values 16;
  compare
    (base ^ write "i"
   ^ "  if k = 0:\n    for 0 <= trip < j:\n      measure Z data[0] -> c[trip]\n  else:\n    frame X data[0]\n"
   ^ read "i")
    values 16;
  let wider =
    List.concat_map (fun i -> List.init 5 (fun j -> [ ("i", i); ("j", j); ("k", 0) ])) (List.init 13 Fun.id)
  in
  compare
    (base ^ write "i" ^ "  for 1 <= trip < j:\n    measure Z data[0] -> c[3*trip+1]\n" ^ read "i")
    wider 16;
  compare
    (base ^ write "i" ^ "  for 1 <= trip < j:\n    measure Z data[0] -> c[3*(trip-1)+1]\n" ^ read "i")
    wider 16;
  compare
    (base ^ "  for 1 <= trip < j:\n    measure Z data[0] -> c[k+trip-1]\n"
   ^ "  for 1 <= reader < j:\n    when c[k+reader-1]:\n      frame X data[0]\n      frame X data[1]\n")
    values 8;
  compare
    (base ^ write "i"
   ^ "  for 0 <= trip < j:\n\
     \    if trip = 0:\n\
     \      measure Z data[0] -> c[trip]\n\
     \    else:\n\
     \      frame X data[0]\n" ^ read "i")
    values 4;
  compare
    (base ^ write "i"
   ^ "  for 0 <= outer < 2:\n    for 0 <= inner < j:\n      measure Z data[0] -> c[outer*2+inner]\n"
   ^ read "i")
    values 128;
  compare
    (base ^ write "i"
   ^ "  for 1 <= outer < 3:\n\
     \    for 1 <= inner < outer+1:\n\
     \      if outer-1 = 0:\n\
     \        measure Z data[0] -> c[inner-1]\n\
     \      else:\n\
     \        frame X data[0]\n" ^ read "i")
    values 8;
  compare
    (base ^ write "i"
   ^ "  for 0 <= outer < 3:\n\
     \    for 1 <= inner < 2^(2-outer):\n\
     \      measure Z data[0] -> c[(2^outer-1)*2^(3-outer)-outer+inner-1]\n" ^ read "i")
    values 32;
  compare
    (base ^ write "i"
   ^ "  for 0 <= outer < 0:\n    for 0 <= inner < j:\n      measure Z data[0] -> c[inner]\n" ^ read "i")
    values 2;
  compare
    (base ^ write "i"
   ^ "  for 0 <= outer < 2:\n\
     \    for 0 <= middle < 2:\n\
     \      for 0 <= inner < 2:\n\
     \        measure Z data[0] -> c[middle+inner]\n" ^ read "i")
    [ [ ("i", 0); ("j", 2); ("k", 0) ]; [ ("i", 2); ("j", 2); ("k", 0) ] ]
    512;
  let stable =
    base ^ write "i"
    ^ "  for 0 <= trip < j:\n    measure Z data[0] -> c[i+trip+1]\n    when c[i]:\n      frame X data[1]\n"
  in
  compare stable values 16;
  compare
    (base ^ write "i"
   ^ "  for 0 <= trip < j:\n    when c[i]:\n      frame X data[1]\n    measure Z data[0] -> c[i+trip+1]\n")
    values 16;
  compare
    (base ^ write "i"
   ^ "  for 0 <= trip < j:\n\
     \    if k = 0:\n\
     \      measure Z data[0] -> c[i+trip+1]\n\
     \    else:\n\
     \      measure Z data[0] -> m[i]\n\
     \    when c[i]:\n\
     \      frame X data[1]\n")
    values 16;
  compare
    ("params i, j, k\n\
      gadget writer(base, count):\n\
     \  for 0 <= inner < count:\n\
     \    measure Z data[0] -> c[base+inner+1]\n\
      program[q: 2, c: i+j+k+8]:\n" ^ write "i"
   ^ "  for 0 <= trip < j:\n    writer(i,2)\n    when c[i]:\n      frame X data[1]\n")
    values 128;
  let call =
    "params i, j\ngadget writer(x):\n  measure Z data[0] -> c[x]\nprogram[q: 2, c: i+j+2]:\n" ^ write "i"
    ^ "  writer(j)\n" ^ read "i"
  in
  let result = compile call in
  check "retained-call exports resolved" (result.unresolved = [] && result.refusals = []);
  compare call values 4;
  compare
    ("params i, j, k\n\
      gadget writer(x,flag):\n\
     \  if flag = 0:\n\
     \    for 1 <= trip < 3:\n\
     \      measure Z data[0] -> c[x+trip-1]\n\
     \  else:\n\
     \    frame X data[0]\n\
      program[q: 2, c: i+j+k+4]:\n" ^ write "i" ^ "  writer(j,k)\n" ^ read "i")
    values 8;
  let incoming =
    "params i, j\ngadget reader(x):\n  when c[x]:\n    frame X data[1]\nprogram[q: 2, c: i+j+2]:\n"
    ^ write "i" ^ write "j" ^ "  reader(i)\n"
  in
  let result = compile incoming in
  let reader = List.find (fun (g : Qec_ast.gadget) -> g.gname = "reader") result.file.gadgets in
  check "an incoming record is read from the source record register"
    (reader.gbody
    = Stmt
        (CondFrame
           ( [ SelSrc (Qppm_ast.C, Var "x") ],
             match reader.gbody with Stmt (CondFrame (_, axis)) -> axis | _ -> [] )));
  compare incoming values 4;
  (* Where no established writer covers a case, the read names its cell of the source record
     register, which every write of the register stores. *)
  compare (base ^ write "j" ^ read "i") values 2;
  compare (base ^ write "i" ^ "  when c[i]:\n    measure Z data[0] -> c[j]\n" ^ read "i") values 4;
  compare
    (base ^ write "i"
   ^ "  for 0 <= trip < 3:\n    measure Z data[0] -> c[j]\n    when c[i]:\n      frame X data[1]\n")
    values 16;
  compare
    (base ^ write "i"
   ^ "  for 0 <= trip < j:\n    measure Z data[0] -> c[trip+1]\n    measure Z data[0] -> c[trip]\n" ^ read "i"
    )
    values 128;
  compare (base ^ write "i" ^ write "j" ^ "  when c[i]:\n    measure Z data[0] -> c[k]\n" ^ read "k") values 8;
  compare
    (base ^ write "i"
   ^ "  for 0 <= outer < 2:\n\
     \    for 0 <= inner < j:\n\
     \      measure Z data[0] -> c[outer+inner]\n\
     \      measure Z data[0] -> c[outer+inner+1]\n" ^ read "i")
    (List.filter (fun env -> List.assoc "j" env <= 2) values)
    512;
  (* A loop export's binder is renamed before the caller's actuals are substituted. *)
  let entry : Lowering_context.cexport =
    {
      esrc = Var "trip";
      esrc_reg = Qppm_ast.C;
      emaybe_written = false;
      eopaque = false;
      eunsupported_escape = None;
      ebnd = Some ("trip", Lit 0, Lit 4);
      eband = { lo = Var "trip"; hi = Add (Var "trip", Lit 2) };
      edepth = 1;
    }
  in
  let renamed = Record_exports.protect_export_binder [ ("input", Var "trip") ] (Lit 0) entry in
  (match renamed.ebnd with
  | Some (name, _, _) -> check "capture-safe export binder" (name <> "trip" && renamed.esrc = Var name)
  | None -> failwith "lost producer binder");
  Printf.printf "record traces: %d exact source/target traces, retained calls and register reads passed\n"
    !trials
