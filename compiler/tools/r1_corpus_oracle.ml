(* R1 corpus oracle: compile every .qppm under a directory and compare the rendered .qec with
   the sibling artifact, byte for byte (CRLF-normalised).

   The exit code is 1 when a stored .qec is not what the compiler writes, when a program with a stored .qec is
   refused, and with --chain when the two lowerings differ. `dune test` runs it on the examples and the fixtures.

   Usage: r1_corpus_oracle.exe DIR [--out DIR2] [--chain] [--against DIR3 | --lowerings-only] [--census]
                               [--opt PASS]...
   --out      also write every rendered result under DIR2 (flat, path-keyed names), so a
              refactored compiler can be diffed against a frozen baseline without touching
              artifacts;
   --chain    compile with the pass chain (Lower_passes) instead of Rules1; for every refusal,
              also compile with Rules1 and require the same refusal message;
   --against  compare with DIR3/<path-key>.qec instead of the sibling .qec;
   --lowerings-only  with --chain: read no stored .qec, compare the two lowerings with each other;
   --census   instead, classify every program body R1 accepts against the Lean L5 rules
              (FormalRV/Compile/Passes/Layout/LayoutRules.lean): in, or the first VQEC construct
              no rule covers yet;
   --opt      select an optional pass (Optional_passes) before compiling. *)

open Formalrv_compile

let read_file = Artifact_io.read_file
let crlf s = String.concat "\n" (String.split_on_char '\r' s |> String.concat "" |> String.split_on_char '\n')

let rec gather dir =
  Sys.readdir dir |> Array.to_list |> List.sort compare
  |> List.concat_map (fun f ->
         let p = Filename.concat dir f in
         if Sys.is_directory p && not (Filename.check_suffix f ".qppm") then gather p
         else if Filename.check_suffix f ".qppm" then [ p ]
         else [])

let first_difference a b =
  let la = String.split_on_char '\n' a and lb = String.split_on_char '\n' b in
  let rec go i = function
    | x :: xs, y :: ys -> if x = y then go (i + 1) (xs, ys) else Some (i, x, y)
    | [], [] -> None
    | x :: _, [] -> Some (i, x, "<eof>")
    | [], y :: _ -> Some (i, "<eof>", y)
  in
  go 1 (la, lb)

let use_chain = Array.exists (( = ) "--chain") Sys.argv

let () =
  let rec select = function
    | "--opt" :: name :: rest -> (
        match Optional_passes.select name with
        | Ok () -> select rest
        | Error message ->
            prerr_endline message;
            exit 2)
    | _ :: rest -> select rest
    | [] -> ()
  in
  select (Array.to_list Sys.argv)

let render ?(chain = use_chain) path =
  let f = Qppm_parse.parse_path path in
  let name, d = match f.Qppm_ast.code_decl with Some (n, d) -> (n, d) | None -> ("surface", 3) in
  let code = Code.resolve ~declared:f.Qppm_ast.codes_decl name d in
  let layout_path = Filename.remove_extension path ^ ".layout" in
  let layout =
    if Sys.file_exists layout_path then
      Some (Code_layout.parse ~declared:f.Qppm_ast.codes_decl (read_file layout_path))
    else None
  in
  let r = if chain then Lower_passes.compile ?layout code f else Rules1.compile ?layout code f in
  let txt = Qec_print.render r.Rules1.file in
  let cnt = Qec_print.count_file r.Rules1.file in
  txt ^ "\n" ^ Qec_print.counts_pretty cnt ^ "\n"

let msg_of = function
  | Lowering_context.Refuse1 m | Gexpr.Refused m | Qppm_parse.Parse_error m | Failure m -> m
  | e -> Printexc.to_string e

(** The first VQEC construct of a body that no Lean L5 rule covers yet. *)
let rec blocker (p : Lower_ir.prog) : string option =
  let module V = Lower_ir in
  match p with
  | V.Skip | V.Dead -> None
  | V.Seq (a, b) | V.If (_, a, b) -> ( match blocker a with None -> blocker b | r -> r)
  | V.For (_, _, _, b, _) | V.ForDown (_, _, b, _) | V.When (_, b) -> blocker b
  | V.Leaf (V.Measure _) | V.Leaf (V.Frame _) | V.Leaf (V.CondFrame _) | V.Leaf (V.Readout _) -> None
  | V.Call _ -> Some "call"
  (* `when !r` and `|AutoCCZ>`: L4 selects them; the L5 rules do not cover them yet *)
  | V.WhenNot _ | V.Leaf (V.CondFrameNot _) -> Some "negated guard"
  | V.Leaf (V.Prepare { species = Qppm_ast.AutoCczState; _ }) -> Some "autoccz"
  | V.Leaf (V.Prepare _) -> None
  | V.Leaf (V.Rotate _) -> None
  | V.Leaf (V.Parity _) -> Some "parity"
  | V.Leaf (V.Fused _) -> Some "fused"
  | V.Leaf (V.Had _) -> Some "had"
  | V.Leaf (V.FusedPair _) -> Some "fused pair"
  | V.Leaf (V.Ccz _) -> Some "ccz"
  | V.Leaf (V.Fan _) -> Some "fan"
  | V.Leaf (V.RowFan _) -> Some "record fan"
  | V.Leaf (V.BlockFrame _) -> Some "block frame"
  | V.Leaf (V.Refused _) | V.Stop _ -> Some "refused"

(* The record discipline of the Lean rules: a read resolves by last-writer lookup with
   syntactic slots; guards, parameter branches and loops leave barriers on what they may write;
   a loop trip starts from those barriers.  [Error] names the first read that does not resolve. *)
type entry = Bound of Qppm_ast.csite | Barrier of Qppm_ast.csite

let slot_of = function Bound s | Barrier s -> s

let distinct (a : Qppm_ast.csite) (b : Qppm_ast.csite) =
  a.creg <> b.creg || match (a.cidx, b.cidx) with Gexpr.Lit x, Gexpr.Lit y -> x <> y | _ -> false

let rec lookup (s : Qppm_ast.csite) = function
  | [] -> false
  | e :: rest ->
      if slot_of e = s then match e with Bound _ -> true | Barrier _ -> false
      else distinct (slot_of e) s && lookup s rest

let rec written (p : Lower_ir.prog) : Qppm_ast.csite list =
  let module V = Lower_ir in
  match p with
  | V.Leaf (V.Measure { dst; _ }) | V.Leaf (V.Readout { dst; _ }) -> [ dst ]
  | V.Seq (a, b) | V.If (_, a, b) -> written a @ written b
  | V.When (_, b) | V.WhenNot (_, b) | V.For (_, _, _, b, _) | V.ForDown (_, _, b, _) -> written b
  | _ -> []

let barriers p recs = List.map (fun s -> Barrier s) (written p) @ recs

let rec resolves (recs : entry list) (p : Lower_ir.prog) : (entry list, string) result =
  let module V = Lower_ir in
  let read s k = if lookup s recs then k () else Error "read after barrier or alias" in
  match p with
  | V.Skip | V.Dead | V.Call _ | V.Stop _ -> Ok recs
  | V.Leaf (V.Measure { dst; _ }) | V.Leaf (V.Readout { dst; _ }) -> Ok (Bound dst :: recs)
  | V.Leaf (V.CondFrame (s, _)) | V.Leaf (V.CondFrameNot (s, _)) -> read s (fun () -> Ok recs)
  | V.Leaf _ -> Ok recs
  | V.Seq (a, b) -> Result.bind (resolves recs a) (fun r -> resolves r b)
  | V.When (s, b) | V.WhenNot (s, b) ->
      read s (fun () -> Result.map (fun _ -> barriers b recs) (resolves recs b))
  | V.For (_, _, _, b, _) | V.ForDown (_, _, b, _) ->
      Result.map (fun _ -> barriers b recs) (resolves (barriers b recs) b)
  | V.If (Gexpr.Lit 1, a, _) -> resolves recs a
  | V.If (Gexpr.Lit 0, _, b) -> resolves recs b
  | V.If (_, a, b) ->
      Result.bind (resolves recs a) (fun _ -> Result.map (fun _ -> barriers p recs) (resolves recs b))

let census_of path =
  let f = Qppm_parse.parse_path path in
  let name, d = match f.Qppm_ast.code_decl with Some (n, d) -> (n, d) | None -> ("surface", 3) in
  let code = Code.resolve ~declared:f.Qppm_ast.codes_decl name d in
  if Sys.file_exists (Filename.remove_extension path ^ ".layout") then "layout"
  else
    let gs = Lower_passes.gadgets_vqec code f in
    (* A call is inside the fragment when its callee's body is, transitively (acyclic). *)
    let rec deep seen (p : Lower_ir.prog) : string option =
      let module V = Lower_ir in
      match p with
      | V.Call (nm, _, _) -> (
          if List.mem nm seen then Some "recursive-call"
          else
            match List.find_opt (fun (g : V.gadget) -> g.name = nm) gs with
            | None -> Some "call-undeclared"
            | Some g -> Option.map (fun r -> "callee:" ^ r) (deep (nm :: seen) g.body))
      | V.Seq (a, b) | V.If (_, a, b) -> ( match deep seen a with None -> deep seen b | r -> r)
      | V.For (_, _, _, b, _) | V.ForDown (_, _, b, _) | V.When (_, b) -> deep seen b
      | V.WhenNot _ -> blocker p
      | _ -> blocker p
    in
    let calls_ok = Array.exists (( = ) "--calls") Sys.argv in
    match Lower_passes.body_vqec code f with
    | None -> "no-body"
    | Some b when calls_ok -> ( match deep [] b with Some r -> r | None -> "IN")
    | Some b -> (
        match blocker b with
        | Some r -> r
        | None -> ( match resolves [] b with Ok _ -> "IN" | Error _ -> "IN-syntax"))

let key path =
  String.map (fun c -> if c = '/' || c = '\\' || c = ':' then '_' else c) (Filename.remove_extension path)

let clip n s = if String.length s > n then String.sub s 0 n ^ "..." else s

let () =
  let dir = Sys.argv.(1) in
  let rec opt name = function
    | x :: v :: _ when x = name -> Some v
    | _ :: rest -> opt name rest
    | [] -> None
  in
  let args = Array.to_list Sys.argv in
  let out = opt "--out" args and against = opt "--against" args in
  Canon_emit.enable ();
  if Array.exists (( = ) "--census") Sys.argv then begin
    let tally = Hashtbl.create 8 in
    List.iter
      (fun path ->
        let cls =
          match render ~chain:false path with
          | exception _ -> "R1-refuses"
          | _ -> ( try census_of path with e -> "error: " ^ clip 60 (msg_of e))
        in
        Hashtbl.replace tally cls (1 + Option.value (Hashtbl.find_opt tally cls) ~default:0);
        Printf.printf "%-12s %s\n" cls path)
      (gather dir);
    Hashtbl.fold (fun k v acc -> (k, v) :: acc) tally []
    |> List.sort compare
    |> List.iter (fun (k, v) -> Printf.printf "%5d  %s\n" v k);
    exit 0
  end;
  let same = ref 0 and differ = ref 0 and refused = ref 0 and nosib = ref 0 and lost = ref 0 in
  let stored = not (List.mem "--lowerings-only" args) in
  let agree = ref 0 and disagree = ref 0 in
  List.iter
    (fun path ->
      let sibling =
        match against with
        | Some d -> Filename.concat d (key path ^ ".qec")
        | None -> Filename.remove_extension path ^ ".qec"
      in
      match render path with
      | exception e -> (
          incr refused;
          Printf.printf "REFUSED  %s\n    %s\n" path (clip 160 (msg_of e));
          if stored && Sys.file_exists sibling then (
            incr lost;
            Printf.printf "    AND A .qec IS STORED\n");
          if use_chain then
            match render ~chain:false path with
            | _ ->
                incr disagree;
                Printf.printf "    CHAIN REFUSES BUT R1 ACCEPTS\n"
            | exception e' ->
                if msg_of e = msg_of e' then incr agree
                else (
                  incr disagree;
                  Printf.printf "    REFUSAL DIFFERS; R1: %s\n" (clip 400 (msg_of e'));
                  Printf.printf "                  chain: %s\n" (clip 400 (msg_of e))))
      | txt ->
          (match out with
          | None -> ()
          | Some o -> Artifact_io.write_file (Filename.concat o (key path ^ ".qec")) txt);
          (if use_chain then
             match render ~chain:false path with
             | exception e ->
                 incr disagree;
                 Printf.printf "CHAIN ACCEPTS BUT R1 REFUSES %s\n    %s\n" path (clip 300 (msg_of e))
             | r1 ->
                 if r1 = txt then incr agree
                 else (
                   incr disagree;
                   match first_difference r1 txt with
                   | None -> Printf.printf "CHAIN/R1 DIFFER %s (trailing)\n" path
                   | Some (i, w, g) ->
                       Printf.printf "CHAIN/R1 DIFFER %s line %d\n    R1:    %s\n    chain: %s\n" path i
                         (clip 140 w) (clip 140 g)));
          if not (stored && Sys.file_exists sibling) then (
            incr nosib;
            Printf.printf "NO-QEC   %s\n" path)
          else
            let want = crlf (read_file sibling) and got = crlf txt in
            if want = got then (
              incr same;
              Printf.printf "SAME     %s\n" path)
            else begin
              incr differ;
              match first_difference want got with
              | None -> Printf.printf "DIFFERS  %s (trailing)\n" path
              | Some (i, w, g) ->
                  Printf.printf "DIFFERS  %s line %d\n    artifact: %s\n    compiled: %s\n" path i
                    (clip 140 w) (clip 140 g)
            end)
    (gather dir);
  Printf.printf "\n%d same, %d differ, %d refused, %d without sibling .qec\n" !same !differ !refused !nosib;
  if use_chain then
    Printf.printf "chain vs R1 (outputs and refusal messages): %d agree, %d differ\n" !agree !disagree;
  if !differ + !lost + !disagree > 0 || !agree + !same = 0 then exit 1
