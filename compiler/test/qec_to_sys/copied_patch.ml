(* S11: an encoded block allocated in a copied loop body is still printed as a patch.
   `peel-first` and `presence-split` rename the groups of the copy they make (`<g>#peelN`,
   `<g>#splitN`).  P5 tags a request `patch` when P2 recorded its group as an encoded block
   (`Expand_env.port_groups`), and reads a copy's group through `Sysc_ir.group_origin`: without
   that the copy's block was a plain request (Gidney2025's `gidneyCompare`: 10 of its 20 blocks),
   which the VM does not charge as a maintained block and the round-block check does not see as
   held.  Controls: a group P2 did not record is not tagged, copied or not; nothing is without
   maintenance. *)
open Formalrv_compile
open Gexpr
open Sysc_ir

let check label ok = if not ok then failwith ("copied patch: " ^ label)

(* the patch flags of a body's requests, in program order *)
let rec flags (p : prog) : (string * bool) list =
  match p with
  | Seq _ -> List.concat_map flags (items p)
  | For (_, _, _, b) | Guard (_, b) -> flags b
  | Cases (_, arms) -> List.concat_map (fun (_, b) -> flags b) arms
  | Op (ReqA (_, n, pt)) -> [ (pp (fold n), pt) ]
  | _ -> []

let () =
  check "a name P2 invents is its own origin" (group_origin "p12" = "p12");
  check "a peeled copy's origin" (group_origin "p12#peel3" = "p12");
  check "a split copy of a peeled copy" (group_origin "p12#peel3#split1" = "p12");
  (* one trip: an encoded block `p1` of 625 qubits and a plain group `a2` of 7, requested and
     released, and an inner loop of `[i >= 1]` trips, which makes `peel-first` peel the first trip *)
  let trip =
    seq_all
      [
        Def ("p1", Lit 625, GPhys);
        Def ("a2", Lit 7, GPhys);
        Op (Req "p1");
        Op (Req "a2");
        Op (G1 ("H", QG ("p1", Lit 0)));
        Op (G1 ("H", QG ("a2", Lit 0)));
        For ("w", Lit 0, Sub (Lit 1, Sub (Lit 1, Var "i")), Op (G1 ("H", QG ("a2", Var "w"))));
        Op (Rel "a2");
        Op (Rel "p1");
      ]
  in
  let peeled = Sysc_opt.peel_first (For ("i", Lit 0, Var "n", trip)) in
  let copies = List.length (List.filter (function For _ -> true | _ -> false) (items peeled)) in
  check "the loop is peeled into its first trip and the rest" (copies = 2);
  let defined = fold_prog (fun acc -> function Def (g, _, _) -> g :: acc | _ -> acc) [] peeled in
  check "the peeled copy's block is a renamed group"
    (List.exists (fun g -> g <> "p1" && group_origin g = "p1") defined && List.mem "p1" defined);
  let placed ~maintain ~recorded =
    Expand_env.port_groups := if recorded then [ ("u", "p1") ] else [];
    let r =
      Sysc_alloc.file ~maintain ~qec_syn:(Lit 0) ~qec_rec:(Lit 0)
        [ { uname = "u"; uformals = [ "n" ]; ubody = peeled; uprogram = false } ]
    in
    Expand_env.port_groups := [];
    flags (List.hd r.Sysc_alloc.aunits).ubody
  in
  let blocks l = List.filter (fun (n, _) -> n = "625") l
  and plain l = List.filter (fun (n, _) -> n = "7") l in
  let on = placed ~maintain:true ~recorded:true in
  check "both copies request their block and their plain group"
    (List.length (blocks on) = 2 && List.length (plain on) = 2);
  check "the block is a patch in the peeled copy and in the rest" (List.for_all snd (blocks on));
  check "the plain group is not, in either" (List.for_all (fun (_, pt) -> not pt) (plain on));
  check "a block P2 did not record is not a patch, copied or not"
    (List.for_all (fun (_, pt) -> not pt) (placed ~maintain:true ~recorded:false));
  check "nothing is a patch without maintenance"
    (List.for_all (fun (_, pt) -> not pt) (placed ~maintain:false ~recorded:true));
  print_endline "ok   copied patch: an encoded block of a copied loop body keeps its patch tag; controls"
