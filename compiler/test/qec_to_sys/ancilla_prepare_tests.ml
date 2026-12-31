open Formalrv_compile
open Gexpr
open Sys_ast

let check label yes = if not yes then failwith ("ancilla batching: " ^ label)

let qubits env op =
  List.concat_map
    (fun s ->
      let lo = idx_eval env s.sidx in
      let hi = match s.shi with None -> lo | Some e -> idx_eval env e in
      List.init (max 0 (hi - lo + 1)) (( + ) lo))
    op.sites

let () =
  let reset = 400 in
  List.iter
    (fun bandwidth ->
      let limit = Result.get_ok (Ancilla_prepare.capacity ~qubits_per_us:bandwidth ~latency_ns:reset) in
      let loop =
        Ancilla_prepare.make ~count:(Var "n") ~base:(Lit 0) ~at:(Lit 0) ~limit ~latency_ns:reset
          ~binder:"batch"
      in
      for n = 0 to 65 do
        let batches =
          match loop with
          | ForRange (v, lo, hi, period, Op op) ->
              let env name = if name = "n" then n else failwith name in
              check "period" (idx_eval env period = reset && idx_eval env lo = 0);
              List.init (idx_eval env hi) (fun i -> qubits (fun name -> if name = v then i else env name) op)
          | _ -> failwith "ancilla batching: not one loop"
        in
        check "batch count" (List.length batches = Decode_batch.count n limit);
        check "every batch within the bandwidth"
          (List.for_all (fun b -> b <> [] && List.length b <= limit) batches);
        check "every qubit once, in order" (List.concat batches = List.init n Fun.id)
      done;
      match Ancilla_prepare.allocation loop with
      | Some (present, count, whole) ->
          for n = 0 to 65 do
            let env _ = n in
            check "the batches are one allocation"
              (idx_eval env present = min n 1
              && idx_eval env count = n
              && (n = 0 || qubits env { (mk Route) with sites = [ whole ] } = List.init n Fun.id))
          done
      | None -> failwith "ancilla batching: the loop is not recognized")
    [ 5; 20; 40 ];
  let prepare =
    Ancilla_prepare.make ~count:(Var "n") ~base:(Lit 4) ~at:(Lit 3) ~limit:8 ~latency_ns:400 ~binder:"batch"
  in
  let relocate by = function
    | ForRange (v, l, h, p, Op op) ->
        let move s = { s with sidx = Add (by, s.sidx); shi = Option.map (fun e -> Add (by, e)) s.shi } in
        ForRange (v, l, h, p, Op { op with sites = List.map move op.sites })
    | _ -> assert false
  in
  check "recognized across nested relocations"
    (Option.is_some (Ancilla_prepare.allocation (relocate (Var "outer") (relocate (Lit 12) prepare))));
  (match prepare with
  | ForRange (v, l, h, p, Op op) ->
      List.iter
        (fun bad ->
          check "mutated allocation is not grouped"
            (Ancilla_prepare.allocation (ForRange (v, l, h, p, Op bad)) = None))
        [ { op with sites = [] }; { op with work = op.sites }; { op with kind = RequestAncilla (Lit 8) } ]
  | _ -> assert false);
  List.iter
    (fun b ->
      check "impossible bandwidth refused"
        (Result.is_error (Ancilla_prepare.capacity ~qubits_per_us:b ~latency_ns:400)))
    [ 0; 1; 2 ];
  check "overflow refused" (Result.is_error (Ancilla_prepare.capacity ~qubits_per_us:max_int ~latency_ns:400));
  let large =
    Ancilla_prepare.make ~count:(Lit 1000000000) ~base:(Lit 0) ~at:(Lit 0) ~limit:8 ~latency_ns:400
      ~binder:"batch"
  in
  check "billion-qubit input remains one loop" (Option.is_some (Ancilla_prepare.allocation large));
  print_endline "ancilla batching: 198 loops, relocation, mutations and overflow passed"
