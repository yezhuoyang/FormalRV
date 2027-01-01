open Formalrv_compile
open Gexpr

let require label condition = if not condition then failwith ("descending record read: " ^ label)

let rec selectors env = function
  | Qec_ast.Stmt (CondFrame ([ SelBits (CRec, band, _) ], _)) ->
      [ (idx_eval env band.lo, idx_eval env band.hi) ]
  | Seq (a, b) -> selectors env a @ selectors env b
  | ForRange (v, lo, hi, body) ->
      let lo = idx_eval env lo and hi = idx_eval env hi in
      List.concat
        (List.init
           (max 0 (hi - lo))
           (fun k -> selectors (fun name -> if name = v then lo + k else env name) body))
  | _ -> []

let source ~callee ~too_wide =
  let producer = "  for 0 <= i < n:\n    measure Z data[0] -> c[i]\n" in
  let definitions, prefix =
    if callee then ("gadget fill(n):\n" ^ producer ^ "\n", "  fill(n)\n") else ("", producer)
  in
  Qppm_parse.parse_file
    ("params n\ncode surface d=1\n" ^ definitions ^ "program[q: 1, c: n]:\n" ^ prefix ^ "  for "
    ^ (if too_wide then "n+1" else "n")
    ^ " > j >= 0:\n" ^ "    when c[j]:\n      frame X data[0]\n")

let () =
  List.iter
    (fun callee ->
      let result = Rules1.compile (Code.of_name "surface" 1) (source ~callee ~too_wide:false) in
      require "accepted producer and descending consumer"
        (result.refusals = [] && result.unresolved = [] && Qec_ast.drops_lost result.drops = 0);
      for n = 0 to 32 do
        let actual = selectors (fun name -> if name = "n" then n else 0) result.file.body in
        let expected =
          List.init n (fun k ->
              let j = n - 1 - k in
              (2 * j, (2 * j) + 2))
        in
        require (Printf.sprintf "exact reverse record order at n=%d" n) (actual = expected)
      done;
      (* Past the producer range no write is established, so the read names its cell of the
       source record register, which every write of the register stores. *)
      let result = Rules1.compile (Code.of_name "surface" 1) (source ~callee ~too_wide:true) in
      require "a descending read outside the producer range reads the source record register"
        (result.refusals = []
        && List.exists
             (fun (r, i) -> r = Qppm_ast.C && Gexpr.pp (Qec_print.fold_pr i) = "j")
             (Qec_ast.file_source_reads result.file)))
    [ false; true ];
  print_endline "descending record read: 66 exact reverse traces and two out-of-range register reads passed"
