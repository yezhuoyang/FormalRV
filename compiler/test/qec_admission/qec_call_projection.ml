open Formalrv_compile
open Gexpr

let check name ok = if not ok then failwith ("QEC call projection: " ^ name)
let family = Qec_ast.FFam (Code.five_qubit.Code.name, Lit 1, "LogicData")

let source formals actuals : Qec_ast.qec_file =
  let gadget : Qec_ast.gadget =
    {
      grequires = [];
      gmagic_in = [];
      gname = "reserve";
      gformals = formals;
      gbody = Qec_ast.Stmt (Qec_ast.Alloc (Qec_ast.APhys, { lo = Lit 0; hi = Var "n" }));
      gtotals = { t_bits = Lit 0; t_anc = Var "n"; t_qubits = Lit 0 };
    }
  in
  {
    params = [];
    witness = [];
    codes = [ Code.five_qubit ];
    fsurgery = [];
    merged_decls = [];
    gadgets = [ gadget ];
    prog_formals = [ family ];
    prog_q = Some (Lit 1);
    prog_c = Some (Lit 0);
    prog_anc = Some (Lit 3);
    ftotals = { t_bits = Lit 0; t_anc = Lit 3; t_qubits = Lit 1 };
    body = Qec_ast.seq_all (List.map (fun n -> Qec_ast.Call ("reserve", actuals n)) [ 1; 2 ]);
  }

let rec calls = function
  | Sys_ast.Call (name, args, _) -> [ (name, args) ]
  | Sys_ast.Seq (a, b) -> calls a @ calls b
  | Sys_ast.ForRange (_, _, _, _, body) | Sys_ast.Guard (_, body) -> calls body
  | _ -> []

let () =
  let layouts = ref 0 in
  for prefix = 0 to 3 do
    for middle = 0 to 3 do
      for suffix = 0 to 3 do
        let families label count =
          List.init count (fun i -> Qec_ast.FFam (Code.five_qubit.Code.name, Lit 1, label ^ string_of_int i))
        in
        let fs =
          families "A" prefix @ [ Qec_ast.FIdx "n" ] @ families "B" middle @ [ Qec_ast.FIdx "rv_synbase" ]
          @ families "C" suffix
        in
        let args =
          List.map
            (function
              | Qec_ast.FIdx "n" -> Lit 2 | Qec_ast.FIdx _ -> Lit 77 | Qec_ast.FFam (_, _, name) -> Var name)
            fs
        in
        check "full signature projection"
          (Qec_call_arguments.project fs args = Ok [ ("n", Lit 2); ("rv_synbase", Lit 77) ]);
        incr layouts
      done
    done
  done;
  List.iter
    (fun (label, fs, args) -> check label (Result.is_error (Qec_call_arguments.project fs args)))
    [
      ("missing actual", [ family; Qec_ast.FIdx "n" ], [ Var "LogicData" ]);
      ("extra actual", [ family ], [ Var "LogicData"; Lit 1 ]);
      ("numeric family actual", [ family ], [ Lit 0 ]);
    ];
  let first = source [ family; Qec_ast.FIdx "n" ] (fun n -> [ Var "LogicData"; Lit n ]) in
  let last = source [ Qec_ast.FIdx "n"; family ] (fun n -> [ Lit n; Var "LogicData" ]) in
  List.iter
    (fun (label, input) -> check label (Sys_statevector.refusal input <> None))
    [
      ("source call missing actual", source [ family; Qec_ast.FIdx "n" ] (fun _ -> [ Var "LogicData" ]));
      ( "source call extra actual",
        source [ family; Qec_ast.FIdx "n" ] (fun n -> [ Var "LogicData"; Lit n; Lit 0 ]) );
      ("source call nonidentifier family", source [ family; Qec_ast.FIdx "n" ] (fun n -> [ Lit 0; Lit n ]));
      ( "source duplicate formal roles",
        source
          [ Qec_ast.FFam (Code.five_qubit.Code.name, Lit 1, "n"); Qec_ast.FIdx "n" ]
          (fun n -> [ Var "LogicData"; Lit n ]) );
    ];
  let compiled input = (Sys_statevector.compile input).Sys_ast.body in
  check "family position preserves output" (compiled first = compiled last);
  check "only index arguments reach the listing"
    (calls (compiled first)
    = [
        ("reserve", List.map (fun n -> Lit n) [ 1; 0; 0; 0 ]);
        ("reserve", List.map (fun n -> Lit n) [ 2; 1; 0; 0 ]);
      ]);
  Printf.printf "QEC call projection: %d layouts, arity and type rejection and both family positions passed\n"
    !layouts
