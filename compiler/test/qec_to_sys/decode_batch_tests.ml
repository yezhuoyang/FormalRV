open Formalrv_compile

let check label condition = if not condition then failwith ("decode batching: " ^ label)

let () =
  check "two complete rounds fit each job"
    (Decode_batch.rounds_per_job ~bits_per_us:2 ~latency_ns:2000 ~checks:2 = Ok 2);
  check "one complete round cannot be fragmented silently"
    (Result.is_error (Decode_batch.rounds_per_job ~bits_per_us:1 ~latency_ns:500 ~checks:2));
  check "overflow is refused"
    (Result.is_error (Decode_batch.rounds_per_job ~bits_per_us:max_int ~latency_ns:2 ~checks:2));
  for rounds = 0 to 57 do
    for limit = 1 to 11 do
      let sizes = List.init (Decode_batch.count rounds limit) (Decode_batch.size rounds limit) in
      check "all rounds retained" (List.fold_left ( + ) 0 sizes = rounds);
      check "positive bounded batches" (List.for_all (fun n -> n > 0 && n <= limit) sizes)
    done
  done;
  print_endline "decode batching: whole rounds, in bounded batches, all retained"
