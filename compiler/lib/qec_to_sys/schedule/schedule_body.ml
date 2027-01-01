(* P6 schedule, a body: its segments and barriers in order. *)

open Gexpr
open Sysc_ir
module S = Sys_ast
module M = Sysc_machine
open Service_demand
open Service_load
open Derived_contract
open Schedule_profile
open Span_bounds
open Footprints
open Packed_items
open Loop_windows
open Conflicts
open Body_scope
open Segment_flush
open Loop_schedule
open Item_packing

(* An if/else the `.qec` writes as two complementary presence loops, `for v < [X = 0]` then
   `for w < [X >= 1]` (either order), is one choice: a `case` on the presence, both arms from
   the same entry, lasting the longer.  A recursion's rank dispatch is a `case` too (the VM
   then counts one arm's services, not both), lasting exactly its selected arm. *)
let presence_of e = match fold e with Sub (Lit 1, Sub (Lit 1, x)) -> Some x | _ -> None

let rec merge_exclusive = function
  | (For (v1, Lit 0, p1, b1) as a) :: (For (v2, Lit 0, p2, b2) as b) :: rest -> (
      let pair x_pos bz bp vz vp =
        Cases
          ( fold (Sub (Lit 1, Sub (Lit 1, x_pos))),
            [
              (1, Unit_rewrites.subst_prog [ (vp, Lit 0) ] bp);
              (0, Unit_rewrites.subst_prog [ (vz, Lit 0) ] bz);
            ] )
      in
      match (presence_of p1, presence_of p2) with
      | Some x1, Some x2 when fold x1 = fold (Sub (Lit 1, x2)) -> pair x2 b1 b2 v1 v2 :: merge_exclusive rest
      | Some x1, Some x2 when fold x2 = fold (Sub (Lit 1, x1)) -> pair x1 b2 b1 v2 v1 :: merge_exclusive rest
      | _ -> a :: merge_exclusive (b :: rest))
  | x :: rest -> x :: merge_exclusive rest
  | [] -> []

let rec schedule ctx ~(budget : int option) ~(live0 : int option) (base : idx) (p : prog) :
    S.prog * idx * int option =
  incr win_depth;
  Fun.protect ~finally:(fun () -> decr win_depth) @@ fun () ->
  let scope = make ctx ~budget ~live0 ~schedule base in
  let { out; base; seg; live; shadow; patch; barriers; segments; _ } = scope in
  let flush () = flush scope and barrier ?ledger ?lead item = barrier scope ?ledger ?lead item in
  List.iter
    (fun it ->
      if !win_depth = 1 then (
        win_item := Some it;
        busy_flag := false);
      if !win_depth = !gwin_depth then gwin_item := Some it;
      match it with
      | Op o -> (
          let f = prof "op facts" (fun () -> facts ctx o) in
          (* A decode of a band whose width is symbolic runs only when it is nonempty. *)
          let present =
            match o with
            | Decode (_, bs, _) -> (
                match lit (bits_of bs) with
                | Some _ -> None
                | None -> Some (fold (Sub (Lit 1, Sub (Lit 1, bits_of bs)))))
            | _ -> None
          in
          match (present, o) with
          | Some pr, Decode (r, bs, _) -> (
              (* The plain decode is valid while its input fits the decoder's latency,
                bits <= cap * latency / 1000; a wider band needs the input phase.  The two
                forms are exclusive presences, so the span is exact for every width. *)
              flush ();
              note_symbolic o;
              if not (never pr) then printed_symbolic ctx o;
              let bits = bits_of bs and m = ctx.m in
              (* every width up to t fits the latency of the narrowest band (the latency only grows
                with the width): the plain form there, at the latency of its own width *)
              let t = decode_fit m in
              let pres e = Sub (Lit 1, Sub (Lit 1, e)) in
              let plain = { f with kind = S.DecodeSyndrome r; dur = M.decode_latency_idx m bits } in
              let v = fresh ctx "rv_present" in
              (* a literal upper bound of the width: presences at most 1, `x % m` at most m - 1 *)
              let width_bound =
                match lit (bound_all_presence bits) with Some hi -> Some hi | None -> upper (fold bits)
              in
              match width_bound with
              | Some hi when hi <= t ->
                  (* every width the band can have fits: the plain decode only *)
                  barrier
                    (S.ForRange (v, Lit 0, pr, plain.dur, emit o plain !base), fold (Mul (pr, plain.dur)))
              | _ ->
                  let small = fold (Mul (pr, pres (Sub (Lit (t + 1), bits))))
                  and big = fold (pres (Sub (bits, Lit t))) in
                  let w = fresh ctx "rv_present" in
                  let input = fold (Sub (f.dur, plain.dur)) in
                  (* exactly one form runs when the band is nonempty: the latency once, the
                     input phase only for the wide form *)
                  barrier
                    ( S.Seq
                        ( S.ForRange (v, Lit 0, small, plain.dur, emit o plain !base),
                          S.ForRange (w, Lit 0, big, f.dur, emit o f !base) ),
                      fold (Add (Mul (pr, plain.dur), Mul (big, input))) ))
          | Some pr, _ ->
              flush ();
              if f.demand = None then note_symbolic o;
              (if not (never pr) then
                 match f.demand with Some d -> raise_printed d | None -> printed_symbolic ctx o);
              let v = fresh ctx "rv_present" in
              barrier (S.ForRange (v, Lit 0, pr, f.dur, emit o f !base), fold (Mul (pr, f.dur)))
          | None, _ -> (
              match (o, f.demand, lit f.dur) with
              | ReqA (b, n, false), _, _ when match lit n with Some k -> k > ctx.batch_limit | None -> true ->
                  flush ();
                  (match (lit n, !live, budget) with
                  | Some k, Some l, Some bud when l + k > bud ->
                      refuse "a request of %d ancillas exceeds the live-qubit budget %d (%d already live)" k
                        bud l
                  | Some k, Some l, _ ->
                      live := Some (l + k);
                      shadow := Option.map (( + ) k) !shadow
                  | Some k, None, _ -> shadow := Option.map (( + ) k) !shadow
                  | None, _, _ -> request_sym scope ~what:(pp n) ~size:n ());
                  note_peak !live;
                  if !derive_contracts then begin
                    (* the batches run one after another, each at most the batch limit *)
                    let ub = Sysc_box.upper (loop_env ()) n in
                    let d = M.zero_services () in
                    d.(5) <-
                      M.rate
                        (match ub with Some k -> min k ctx.batch_limit | None -> ctx.batch_limit)
                        ctx.m.M.reset_ns;
                    raise_printed d
                  end;
                  barrier (batched_request ctx b n !base)
              | _, Some _, Some _ -> seg := SOp (o, f) :: !seg
              | _ ->
                  flush ();
                  if f.demand = None then note_symbolic o;
                  (match f.demand with Some d -> raise_printed d | None -> printed_symbolic ctx o);
                  (match o with
                  | (ReqA (_, _, true) | RelA (_, _, true)) when !derive_contracts ->
                      note_patch None;
                      patch := None
                  | _ -> ());
                  barrier (emit o f !base, f.dur)))
      | For (v, lo, hi, body) when declared_step ctx v body <> None ->
          (* A declared-step loop (DECLARED_TRIP_CLOCKS.md): each trip lasts exactly as long
           as the arm its position selects, read from a derived table of arm spans; the
           loop lasts their sum. *)
          flush ();
          let b, _, _ =
            printed_unless
              (never (Sub (hi, lo)))
              (fun () -> with_enclosing v lo hi (fun () -> nested scope !base body))
          in
          let step = Option.get (declared_step ctx v body) in
          let w = fresh_sum "rv_step" in
          let total = Sum (w, count_bound lo hi, fold (subst_idx [ (v, Add (lo, Var w)) ] step)) in
          barrier ~ledger:(writes_ledger it) ~lead:(ledger_lead body) (S.ForRange (v, lo, hi, step, b), total)
      | For (v, lo, hi, Skip) when !case_windows || !frame_layers ->
          (* an empty presence takes no time and separates nothing: it stays in the listing (K6) but
           is no barrier, so a bit test with an empty else stays one presence to the pipeliner *)
          let presence = !last_presence and body = !last_body in
          let prog, _, _ = loop_at scope !base v lo hi Skip in
          last_presence := presence;
          last_body := body;
          out := prog :: !out
      | For (v, lo, hi, body) -> (
          let dead = never (Sub (hi, lo)) in
          match printed_unless dead (fun () -> try_pack_loop scope v lo hi body) with
          | Some lp ->
              seg :=
                SLoop (if dead then { lp with lprinted = M.zero_services (); lpatch = Some 0 } else lp)
                :: !seg
          | None ->
              flush ();
              let prog, total, _ = printed_unless dead (fun () -> loop_at scope !base v lo hi body) in
              barrier ~ledger:(writes_ledger it) ~lead:(ledger_lead body) (prog, total))
      | Guard (bs, body) | GuardNot (bs, body) -> (
          let neg = match it with GuardNot _ -> true | _ -> false in
          match if !guard_cuts && one_band_guard bs then None else try_pack_guard scope ~neg bs body with
          | Some lp -> seg := SLoop lp :: !seg
          | None ->
              flush ();
              let b, finish, _ = nested scope !base body in
              barrier ~ledger:(writes_ledger it) (sguard neg (List.map rband bs) b, relative_span finish !base)
          )
      | Cases (sel, alts) -> (
          match try_pack_case scope sel alts with
          | Some lp -> seg := SLoop lp :: !seg
          | None ->
              flush ();
              let prog, span, _ = case_at scope !base sel alts in
              barrier ~ledger:(writes_ledger it) (prog, span))
      | Call (name, args) -> (
          match
            pack ctx ~room:(match (budget, !live) with Some b, Some l -> Some (b - l) | _ -> None) name args
          with
          | Some pk -> seg := SCall pk :: !seg
          | None ->
              flush ();
              incr barrier_calls;
              let span = callee_span ctx name args in
              (* an unpacked call holds its private ancillas over its window: within the unit's
                live budget like a request (F50).  The callee's measured live peak only: the width of
                the addresses it opens (`private_bound`'s other bound) counts single-assignment
                names, not qubits held at once, and would refuse a correct program (F58).  Not
                compared when the peak or the live count is not a number (a symbolic count, a
                self call). *)
              (* `bounded-peaks`: a callee whose peak expression is not a number at the arguments
                adds it, in the caller's names, to the caller's own expression (outside loops) *)
              let sym =
                match (exact_peak_at ctx name args, peak_expr_at ctx name args) with
                | None, Some e when name <> !current_unit -> sym_term e
                | _ -> None
              in
              if name = !current_unit || (exact_peak_at ctx name args = None && sym = None) then begin
                if Sys.getenv_opt "SYSC_PEAK_TRACE" <> None && !unit_peak_exact then
                  Printf.eprintf "[peak] %s: inexact at the call of %s(%s): expression %s, peak %s\n%!"
                    !current_unit name
                    (String.concat ", " (List.map pp args))
                    (match peak_expr_at ctx name args with Some e -> pp e | None -> "none")
                    (match Option.join (Hashtbl.find_opt live_peaks name) with
                    | Some k -> string_of_int k
                    | None -> "none");
                unit_peak_exact := false
              end;
              (match (budget, !live, if name = !current_unit then None else exact_peak_at ctx name args) with
              | Some b, Some l, Some k when k > 0 && l + k > b ->
                  refuse
                    "a call of `%s` holding %d ancillas exceeds the live-qubit budget %d (%d already live)"
                    name k b l
              | _ -> ());
              (match sym with Some e -> unit_sym_sizes := e :: !unit_sym_sizes | None -> ());
              note_peak
                (match (!live, private_bound ctx name args, sym) with
                | Some l, Some k, _ -> Some (l + k)
                | Some l, None, Some _ -> Some l
                | _ -> None);
              if !derive_contracts then begin
                (* the callee at its printed peaks; a self call holds the recursion's own *)
                (* a self call made while this level holds nothing adds nothing to the recursion's
                  own peaks (P = max(own, P)); made while it holds something, no constant bounds it *)
                if name = !current_unit then begin
                  busy_flag := true;
                  if not (!patch = Some 0 && !patch_offset = 0) then note_patch None
                end
                else begin
                  note_patch
                    (match (!patch, Option.join (Hashtbl.find_opt printed_patch_peaks name)) with
                    | Some l, Some k -> Some (l + k)
                    | _ -> None);
                  match Hashtbl.find_opt printed_services name with
                  | Some d -> (
                      raise_printed d;
                      (* `patch-loads`: the call runs alone, beside the patches this unit holds; the callee at its
                        contract (`patch_extra`).  A callee whose patches its sweep does not hold leaves the unit's
                        sweep without them, as a packed call does *)
                      if !patch_loads && !derive_contracts then
                        match (!patch_maintenance, !patch) with
                        | Some (bn, load), Some l ->
                            if
                              Option.join (Hashtbl.find_opt printed_patch_peaks name) <> Some 0
                              && not (Hashtbl.mem patches_in_printed name)
                            then patch_tight_ok := false;
                            let e = Hashtbl.find_opt patch_extra name and held = (l + bn - 1) / bn in
                            Array.iteri
                              (fun i x ->
                                if i < Array.length load then
                                  patch_combined.(i) <-
                                    max patch_combined.(i)
                                      (x + (match e with Some e -> e.(i) | None -> 0) + (held * load.(i))))
                              d
                        | _ -> patch_tight_ok := false)
                  | None -> printed_mark [ 0; 1; 2; 3; 4; 5 ] ("call " ^ name)
                end
              end;
              (* F33: the callee's services are the caller's too,
                while the barrier runs; without this a unit whose body is barrier calls derived
                a zero contract (`actual-services`), and a caller's packing reserved zero for
                it.  The callee's contract when known, else every service symbolic (charged at
                capacity); a self call is the recursion's own peak *)
              (if name <> !current_unit then
                 match call_services name with
                 | Some d -> Array.iteri (fun i x -> unit_peaks.(i) <- max unit_peaks.(i) x) d
                 | None -> Array.fill unit_symbolic 0 (Array.length unit_symbolic) true);
              barrier (S.Call (name, call_args ctx name args, !base), span))
      | Skip -> ()
      | Seq _ | Def _ | IDef _ -> refuse "an unplaced statement reached scheduling")
    (merge_exclusive (items p));
  flush ();
  last_body := (!barriers, List.rev !segments);
  (balanced_seq (List.rev !out), !base, !live)
