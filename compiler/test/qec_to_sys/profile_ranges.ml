(* Service_load.add_range: adding x on [t, u) to a step function (a map from breakpoint to level) splits the range
   out, maps it and joins it back.  Checked against the key-by-key rebuild it replaced, on random step functions and
   ranges, open ranges [t, infinity) and empty ones among them. *)
open Formalrv_compile
module IM = Service_load.IM

let reference (m : int IM.t) (t : int) (u : int) (x : int) : int IM.t =
  let m = IM.add t (Service_load.level m t) m in
  let m = if u = max_int then m else IM.add u (Service_load.level m u) m in
  IM.to_seq_from t m
  |> Seq.take_while (fun (k, _) -> k < u)
  |> Seq.fold_left (fun acc (k, v) -> IM.add k (v + x) acc) m

let () =
  Random.init 20261102;
  let checks = ref 0 in
  for _ = 1 to 20_000 do
    let m = ref IM.empty in
    for _ = 1 to Random.int 12 do
      m := IM.add (Random.int 60) (Random.int 9 - 4) !m
    done;
    let t = Random.int 70 in
    let u =
      match Random.int 4 with 0 -> max_int | 1 -> t | 2 -> Random.int 70 | _ -> t + 1 + Random.int 30
    in
    let x = Random.int 11 - 5 in
    let a = Service_load.add_range !m t u x and b = reference !m t u x in
    if not (IM.equal ( = ) a b) then begin
      Printf.printf "FAIL add_range at t=%d u=%d x=%d\n" t u x;
      exit 1
    end;
    incr checks
  done;
  Printf.printf "profile ranges: %d random ranges as the key-by-key rebuild\n" !checks
