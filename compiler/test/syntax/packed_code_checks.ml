open Formalrv_compile

let () =
  let rng = Random.State.make [| 2026; 9; 19 |] in
  let row n =
    {
      Code.negative = Random.State.bool rng;
      sites =
        List.filter_map
          (fun q ->
            match Random.State.int rng 4 with
            | 0 -> None
            | 1 -> Some (q, Code.PX)
            | 2 -> Some (q, Code.PY)
            | _ -> Some (q, Code.PZ))
          (List.init n Fun.id);
    }
  in
  (* Cross machine-word and byte boundaries; mixed Paulis and negative rows
     exercise both symplectic halves. Compare with both old implementations. *)
  List.iter
    (fun n ->
      for _ = 1 to if n > 200 then 3 else 100 do
        let a = row n and b = row n in
        let packed = Code.commutes_packed (Code.packed_halves n a) (Code.packed_halves n b) in
        assert (packed = Code.commutes_dense n a (Code.halves n b));
        assert (packed = Code.commutes a b)
      done)
    [ 1; 7; 8; 9; 31; 63; 64; 65; 127; 128; 129; 5278 ];
  List.iter
    (fun code -> assert (Code.check_wf code).Code.wf_ok)
    [ Code.steane; Code.rotated_surface 3; Code.rotated_surface 27 ];
  let code = Code.steane in
  let invalid = { code with Code.log_z = code.log_x } in
  assert (not (Code.check_wf invalid).Code.wf_ok);
  print_endline "Packed symplectic parity agrees with sparse and dense checks; invalid bases rejected."
