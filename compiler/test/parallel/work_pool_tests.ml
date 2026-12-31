(* Work_pool: a parallel map (OCaml 5 domains, kept between maps; sequential under OCaml 4) returns each job's
   value or exception in input order, whatever the domain that ran it; a map inside a job runs sequentially; the
   workers serve many maps in a row; `map` raises the first exception in input order. *)
open Formalrv_compile

let check label ok =
  if not ok then (
    Printf.printf "FAIL work pool: %s\n" label;
    exit 1)

exception Odd of int

let () =
  (* uneven jobs, so domains finish out of order *)
  let work i =
    let s = ref 0 in
    for k = 1 to i * 7919 mod 20000 do
      s := !s + (k land i)
    done;
    (i, !s)
  in
  let seq_work i =
    let s = ref 0 in
    for k = 1 to i * 7919 mod 20000 do
      s := !s + (k land i)
    done;
    (i, !s)
  in
  let xs = List.init 500 Fun.id in
  for _ = 1 to 200 do
    check "values in input order" (Work_pool.map work xs = List.map seq_work xs)
  done;
  let rs = Work_pool.map_results (fun i -> if i mod 2 = 1 then raise (Odd i) else i) xs in
  check "each job's value or exception"
    (List.for_all2
       (fun i r ->
         match r with
         | Ok v -> i mod 2 = 0 && v = i
         | Error (Odd j) -> i mod 2 = 1 && j = i
         | Error _ -> false)
       xs rs);
  check "the first exception in input order"
    (match Work_pool.map (fun i -> if i >= 17 && i mod 5 = 2 then raise (Odd i) else i) xs with
    | _ -> false
    | exception Odd 17 -> true
    | exception _ -> false);
  let nested =
    Work_pool.map
      (fun i -> List.fold_left ( + ) 0 (Work_pool.map (fun j -> i * j) (List.init 10 Fun.id)))
      (List.init 50 Fun.id)
  in
  check "a map inside a job" (nested = List.init 50 (fun i -> 45 * i));
  check "an empty map" (Work_pool.map_results (fun _ -> assert false) [] = []);
  check "one job" (Work_pool.map (fun x -> x + 1) [ 41 ] = [ 42 ]);
  Printf.printf
    "work pool: %d domains; 200 maps of 500 uneven jobs in input order, each job's exception kept, the first \
     raised, nested maps sequential\n"
    Work_pool.jobs
