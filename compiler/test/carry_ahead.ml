(* `carry-ahead` (Carry_ahead, Cnot_conj), on a state vector of GidneyEkera2021's own Cuccaro chain.

   The stored GE2021 stage is read whole; its UMA chain (`relocUmaChainRev` over `cuccaroUMA`) and the adder
   that calls it are run by the small `.qppm` interpreter before and after the rewrite, on the same superposed
   input, each with its own random outcomes, and must end in the same state.  A copy whose body skips the
   conjugation must not.  Without the chain's `requires` separating its two registers, the pass must leave the
   loop alone. *)
open Formalrv_compile
open Qppm_ast
open Qppm_sim

let checked = ref 0
let check name ok = if not ok then failwith ("carry ahead: " ^ name); incr checked

let stage = "FormalRV/Audit/GidneyEkera2021/GE2021.qppm"

let () =
  match Stage_reduce.find_root ~marker:stage (Sys.getcwd ()) with
  | None -> print_endline "skip carry ahead: the GidneyEkera2021 stage is not in reach"
  | Some root ->
      Random.init 20261102;
      let text = Artifact_io.read_file (Filename.concat root stage) in
      let full = Qppm_parse.parse_file text in
      let keep = [ "cuccaroMAJ"; "cuccaroUMA"; "relocMajChain"; "relocUmaChainRev"; "relocAdder" ] in
      let f = { full with gadgets = List.filter (fun (g : gadget) -> List.mem g.gname keep) full.gadgets } in
      let g, log = Carry_ahead.apply ~source:text f in
      List.iter print_endline log;
      let names = List.map (fun (d : gadget) -> d.gname) g.gadgets in
      check "the UMA chain is rewritten into three copies"
        (List.for_all (fun n -> List.mem n names) [ "cuccaroUMA__ca_first"; "cuccaroUMA__ca"; "cuccaroUMA__ca_tail" ]);
      check "the MAJ chain, whose cell opens with its CNOTs, is left alone"
        ((List.find (fun (d : gadget) -> d.gname = "relocMajChain") g.gadgets).gbody
         = (List.find (fun (d : gadget) -> d.gname = "relocMajChain") f.gadgets).gbody);
      let body (x : qppm_file) n = (List.find (fun (d : gadget) -> d.gname = n) x.gadgets).gbody in
      (* the copy's CCZ consumption couples its cin in X together with the previous cell's b *)
      let rec xs = function
        | App (a, b) -> xs a @ xs b
        | MeasP (fs, _) when List.exists (fun (f : pfactor) -> f.reg = Q && f.kind = X) fs -> [ fs ]
        | _ -> [] in
      check "the copy's X coupling reads X_cin X_p_b"
        (List.exists (fun fs ->
             List.exists (fun (f : pfactor) -> f.kind = X && f.qubit = Gexpr.Var "cin") fs
             && List.exists (fun (f : pfactor) -> f.kind = X && f.qubit = Gexpr.Var "p_b") fs) (xs (body g "cuccaroUMA__ca")));
      let agree name args nd wires =
        let st0 = input nd wires in
        let a = copy st0 in
        run f a name args;
        for _ = 1 to 2 do
          let b = copy st0 in
          run g b name args;
          check (Printf.sprintf "%s%s: same final state" name (String.concat "," (List.map string_of_int args)))
            (Float.abs (overlap a b -. 1.) < 1e-7);
          check (Printf.sprintf "%s: no ancilla left" name) (b.bits = nd)
        done;
        check (Printf.sprintf "%s: the program does something" name) (Float.abs (overlap a st0 -. 1.) > 1e-3) in
      (* n bits at 0, n + 1 at addBase = n *)
      List.iter (fun n ->
          let wires = List.init (2 * n + 1) Fun.id in
          agree "relocUmaChainRev" [ n; 0; n ] (2 * n + 1) wires;
          agree "relocAdder" [ n; 0; n ] (2 * n + 1) wires) [ 1; 2; 3 ];
      (* control: the copy without the images is wrong *)
      let wrong = { g with gadgets = List.map (fun (d : gadget) ->
          if d.gname = "cuccaroUMA__ca" then { d with gbody = body g "cuccaroUMA__ca_first" } else d) g.gadgets } in
      let st0 = input 7 (List.init 7 Fun.id) in
      let a = copy st0 and b = copy st0 in
      run f a "relocUmaChainRev" [ 3; 0; 3 ];
      run wrong b "relocUmaChainRev" [ 3; 0; 3 ];
      check "without the images the state differs" (Float.abs (overlap a b -. 1.) > 1e-3);
      (* without the requires that keeps the registers apart, the loop is left alone *)
      let unsep = Str.global_replace (Str.regexp_string "accBase + n ≤ addBase ∧ ") "" text in
      let h, log' = Carry_ahead.apply ~source:unsep f in
      check "no separating requires: the chain is left alone"
        (body h "relocUmaChainRev" = body f "relocUmaChainRev"
         && List.exists (fun l -> String.length l > 0 && Str.string_match (Str.regexp ".*left alone") l 0) log');
      Printf.printf "carry ahead: %d checks\n" !checked
