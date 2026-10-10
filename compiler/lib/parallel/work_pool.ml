(* Independent jobs in parallel (OCaml 5 domains; one after another under OCaml 4), results in input order.

   FORMALRV_JOBS=n sets the number of domains (1: sequential); the default is at most 4, one fewer than the
   machine's cores.  A job must be domain-safe: it may read shared values that no job writes, and write only
   what it allocates.  The compiler's symbolic normalization (Sysc_lin's memo tables, Gexpr's fold memos) is not:
   compute every key before mapping, and leave counters and reports to the caller, which reads the results in
   order.  A map inside a job runs sequentially. *)
let jobs = Work_pool_impl.jobs

(* each job's value or the exception it raised *)
let map_results = Work_pool_impl.map_results

(* each job's value; the first exception, in input order, once every job has run *)
let map (f : 'a -> 'b) (xs : 'a list) : 'b list =
  List.map (function Ok y -> y | Error e -> raise e) (map_results f xs)
