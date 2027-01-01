(* `pauli-autoccz` (Pauli_autoccz, Ppmc.auto_ccz_axes): seven rotation helpers and the AutoCCZ consumption on
   their axes leave the same state, on every outcome, for Beverland2022's PSSPC cells as they stand; the fixture is
   that program's `cuccaroMAJ`, `cuccaroUMA` and their helpers. *)
open Formalrv_compile
open Qppm_ast
open Qppm_sim

let checked = ref 0

let check name ok =
  if not ok then failwith ("pauli autoccz: " ^ name);
  incr checked

let () =
  Random.init 20261102;
  let ic = open_in_bin "../fixtures/psspc_toffoli.qppm" in
  let source = really_input_string ic (in_channel_length ic) in
  close_in ic;
  let f = Qppm_parse.parse_file source in
  let f', n = Pauli_autoccz.apply f in
  check "both cells are rewritten" (n = 2);
  let body (x : qppm_file) name = (List.find (fun (d : gadget) -> d.gname = name) x.gadgets).gbody in
  let calls name x =
    let rec go = function
      | App (a, b) -> go a + go b
      | Call (g, _, _) when String.length g > 12 && String.sub g 0 12 = "pauliAutoCcz" -> 1
      | Call _ -> 100
      | _ -> 0
    in
    go (body x name)
  in
  check "a cell holds one consumption and no rotation helper"
    (calls "cuccaroMAJ" f' = 1 && calls "cuccaroUMA" f' = 1);
  List.iter
    (fun cell ->
      for _ = 1 to 4 do
        let st0 = input 3 [ 0; 1; 2 ] in
        let a = copy st0 and b = copy st0 in
        run f a cell [ 0; 1; 2 ];
        run f' b cell [ 0; 1; 2 ];
        check (cell ^ ": the same state") (Float.abs (overlap a b -. 1.) < 1e-7);
        check (cell ^ ": no ancilla left") (b.bits = 3)
      done)
    [ "cuccaroMAJ"; "cuccaroUMA" ];
  (* a wrong direction stops the window *)
  let flipped =
    let at = Str.search_forward (Str.regexp_string "gadget psspcExternalT1(") source 0 in
    let guard = Str.search_forward (Str.regexp_string "when !m[2]:") source at in
    String.sub source 0 guard ^ "when m[2]:"
    ^ String.sub source (guard + 11) (String.length source - guard - 11)
  in
  let _, m = Pauli_autoccz.apply (Qppm_parse.parse_file flipped) in
  check "a window with a wrong direction is left alone" (m = 0);
  Printf.printf "pauli autoccz: %d checks\n" !checked
