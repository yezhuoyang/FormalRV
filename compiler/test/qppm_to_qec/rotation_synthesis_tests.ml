(* Rotation synthesis v2 (Rotation_synthesis, FORMALRV_SYNTH_ROTATIONS=1).

   - The words: for every depth 0..40 and sign, `word e neg` is the certified policy's block,
     item by item (`block_rots` of an axis, mapped through `item_rot`); depth 0 and depths past
     the certified words are empty.
   - The pass: requests are unchanged (their depths stay symbolic); for every request's sign and
     axis shape, every code its words can hold has an item gadget whose body is the ppmc template
     of that one rotation; no other gadget changes.
   - Unsupported shapes are refused by name. *)

open Formalrv_compile
open Qppm_ast

let failures = ref 0

let check name ok =
  if not ok then (
    incr failures;
    Printf.printf "FAIL %s\n%!" name)

let axis kinds = List.mapi (fun j kind -> { qubit = Gexpr.Lit j; kind; reg = Q; sel = None }) kinds

let () =
  (* The words are the policy's blocks. *)
  List.iter
    (fun kinds ->
      List.iter
        (fun neg ->
          for e = 0 to 40 do
            let expected =
              if e = 0 || e > Rotation_synthesis.max_depth then []
              else Rotation_synthesis.block_rots e neg (axis kinds)
            in
            let got =
              match axis kinds with
              | f :: rest ->
                  List.map (Rotation_synthesis.item_rot f rest)
                    (Array.to_list (Rotation_synthesis.word e neg))
              | [] -> []
            in
            check (Printf.sprintf "word %d %b %s" e neg (Rotation_synthesis.shape kinds)) (got = expected);
            Array.iter
              (fun code ->
                check
                  (Printf.sprintf "code %d of word %d listed" code e)
                  (List.mem code (Rotation_synthesis.codes neg)))
              (Rotation_synthesis.word e neg)
          done)
        [ false; true ])
    [ [ Z ]; [ Z; Z ]; [ X ]; [ Y; Z ] ];
  Printf.printf "words: depths 0-40, both signs, four axis shapes\n"

let case name text =
  let file = Qppm_parse.parse_file text in
  match Rotation_synthesis.apply file with
  | exception Rotation_synthesis.Unsupported m -> check (name ^ ": refused: " ^ m) false
  | synth, rep ->
      let rec requests acc = function
        | App (a, b) | Ite (_, a, b) -> requests (requests acc a) b
        | ForRange (_, _, _, b) | ForRangeH (_, _, _, b) | ForRangeDown (_, _, b) | Cond (_, b) | Embed (_, b)
          ->
            requests acc b
        | PpmRot r -> (r.pneg, List.map (fun (f : pfactor) -> f.kind) r.paxis) :: acc
        | _ -> acc
      in
      let all f =
        List.concat_map (fun g -> requests [] g.gbody) f.gadgets
        @ Option.fold ~none:[] ~some:(requests []) f.prog_body
      in
      check (name ^ ": requests unchanged") (all file = all synth && file.prog_body = synth.prog_body);
      check
        (name ^ ": source gadgets unchanged")
        (List.for_all (fun g -> List.mem g synth.gadgets) file.gadgets);
      List.iter
        (fun (neg, kinds) ->
          List.iter
            (fun code ->
              let n = Rotation_synthesis.item_name (Rotation_synthesis.shape kinds) code in
              match find_gadget synth n with
              | None -> check (Printf.sprintf "%s: item %s present" name n) false
              | Some g ->
                  let f = List.hd (axis kinds) in
                  let body, _, _ =
                    Ppmc.rots_to_ppm_from (Gexpr.Lit 0) (Gexpr.Lit 0)
                      [
                        Rotation_synthesis.item_rot { f with qubit = Gexpr.Var "w0" }
                          (List.tl
                             (List.mapi
                                (fun j (x : pfactor) -> { x with qubit = Gexpr.Var (Printf.sprintf "w%d" j) })
                                (axis kinds)))
                          code;
                      ]
                  in
                  check (Printf.sprintf "%s: item %s body" name n) (g.gbody = body))
            (Rotation_synthesis.codes neg))
        (List.filter (fun (_, k) -> k <> []) (all file));
      Printf.printf "%s: %d requests, %d axis shapes, %d item gadgets\n" name rep.requests rep.shapes
        rep.items

let refused name reason text =
  match Rotation_synthesis.apply (Qppm_parse.parse_file text) with
  | exception Rotation_synthesis.Unsupported m ->
      check (name ^ " refused: " ^ m) (Test_support.contains m reason)
  | _ -> check (name ^ " should be refused") false

let () =
  case "ge2021 read"
    {|params nE, nA, e
gadget read(wExp, e, m, nA):
  for 0 <= i < wExp:
    for nA·((m·wExp)/nA) <= u < i+m·wExp:
      ppmrot(-pi/2^(i+m·wExp-u+2)) Z q[e+u] with tSynth[i+m·wExp-u+2] magic states anc[0,synthAnc[i+m·wExp-u+2]) c[0,synthBits[i+m·wExp-u+2])
      ppmrot(pi/2^(i+m·wExp-u+2)) Z q[e+u] Z q[e+i+m·wExp] with tSynth[i+m·wExp-u+2] magic states anc[0,synthAnc[i+m·wExp-u+2]) c[0,synthBits[i+m·wExp-u+2])
program[q: 200, c: 1]:
  for 0 <= p < nE:
    read(1, e, p, nA) @ id()
|};
  case "mixed axes"
    {|params n
gadget g(n):
  for 3 <= u < n:
    ppmrot(pi/2^(u-1)) X q[u] with tSynth[u-1] magic states anc[0,1) c[0,1)
    frame Z q[u]
    ppmrot(-pi/2^(u+2)) Y q[u] Z q[0] with tSynth[u+2] magic states anc[0,1) c[0,1)
program[q: n, c: 1]:
  g(n) @ id()
|};
  refused "ancilla factor" "about an ancilla factor"
    {|program[q: 1, c: 1]:
  ppmrot(pi/2^5) Z anc[0] with 1 magic states anc[0,1) c[0,1)
|};
  refused "depth past the tables" "pi/2^65 is too fine: the finest is pi/2^64"
    {|program[q: 1, c: 1]:
  ppmrot(pi/2^65) Z q[0] with 1 magic states anc[0,1) c[0,1)
|};
  refused "name clash" "already declares a gadget named `synthItemZ6`"
    {|gadget synthItemZ6(w0):
  frame Z q[w0]
program[q: 1, c: 1]:
  ppmrot(pi/2^5) Z q[0] with 1 magic states anc[0,1) c[0,1)
|};
  if !failures > 0 then (
    Printf.printf "%d failures\n" !failures;
    exit 1)
  else print_endline "rotation synthesis: all checks passed"
