(* Pins the replay of arXiv:2610.37839v1 (`alicebob_model.ml`) against the figures the paper
   prints for RSA-2048: the counts of Sec. `sec:C7-budget`, Tables `tab:rep-code-columns`,
   `tab:rep_cat_recap`, `tab:ldpc-cycles`, `tab:ldpc-scan`, `tab:arch-comparison`,
   `tab:rsa-space-efficient` and `tab:bitflip_requirements`. Integers are exact; a printed
   decimal is matched to its last printed digit. *)

open Alicebob_model

let require name condition = if not condition then failwith name

(** [x] equals the printed value [v] to within [tol] of its magnitude. *)
let near ?(tol = 5e-3) v x = abs_float (x -. v) <= tol *. abs_float v

let () =
  let i = rsa_2048 in
  let rows = slices i in
  require "24 rows of the cycle tables" (List.length rows = 24);
  let calls = List.map (fun s -> s.calls) rows in
  require "calls of Table tab:physical_cycle_breakdown"
    (calls
    = [
        4849026;
        4849026;
        249238;
        249238;
        22658;
        793030;
        793030;
        793030;
        90632;
        90632;
        90632;
        45316;
        45316;
        90632;
        1586060;
        1586060;
        1586060;
        793030;
        793030;
        1586060;
        22658;
        249238;
        249238;
        214;
      ]);
  require "storage columns of Table tab:rep-code-columns"
    (List.map (fun s -> s.storage) rows
    = [
        1338;
        1313;
        1323;
        1324;
        1338;
        1378;
        1364;
        1365;
        1359;
        1331;
        1332;
        1359;
        1331;
        1359;
        1378;
        1364;
        1365;
        1378;
        1364;
        1378;
        1344;
        1323;
        1324;
        1307;
      ]);
  require "active columns of Table tab:rep-code-columns"
    (List.map (fun s -> active_columns s.op) rows
    = [ 72; 120; 90; 87; 54; 57; 90; 87; 73; 129; 126; 73; 129; 22; 57; 90; 87; 54; 90; 26; 26; 90; 87; 26 ]);
  require "buffer positions of Table tab:ldpc-layout"
    (List.map (fun s -> buffer_positions s.op) rows
    = [ 17; 27; 27; 27; 17; 17; 27; 27; 16; 27; 27; 16; 27; 17; 17; 27; 27; 17; 27; 20; 20; 27; 27; 20 ]);
  (* Table tab:logical_qubit_count counts the top bit of the register a lookup is about to be
     subtracted from; Table tab:rep-code-columns does not: three rows, one qubit each. *)
  require "symbolic storage exceeds the tabulated one on the three lookups before a subtraction"
    (List.filter_map
       (fun s ->
         if s.storage_symbolic <> s.storage then Some (s.operation, s.storage_symbolic - s.storage) else None)
       rows
    = [ ("Lookup(6,21)", 1); ("Lookup(5,34)", 1); ("Lookup(6,21)", 1) ]);
  require "1 433 logical qubits and 1 460 columns at the peak"
    (logical_qubits i = 1433 && rep_peak_columns i = 1460);
  let c = counts i in
  require "Toffoli gates per shot (7.56e8 = 2^29.5: 37 %, 61 %, 1.8 %)"
    (c.toffoli_adders = 280942962 && c.toffoli_lookups = 462031476 && c.toffoli_phaseups = 13324616
   && c.toffoli_total = 756299054);
  require "|i> states per shot (2.17e9, seeds 5.46e7)"
    (c.i_adders = 1158643152 && c.i_lookups = 940422456 && c.i_phaseups = 66441816 && c.i_total = 2165507424
   && c.i_seeds = 54629936);
  (* 33 378 per prime and 20 330 for the last pass; with every correction applied, 36 191. *)
  require "Toffoli gates per shot as an expectation, and with every phase correction applied"
    (c.toffoli_total = (33378 * i.primes) + 20330
    && toffoli_every_correction i = (36191 * i.primes) + 20330
    && toffoli_every_correction i = 820036008);
  (* the authored program: 183 Toffoli gates a prime above the paper's rows, all in the wider
     add-backs and comparisons; the resource VM counts the same |CCZ> states on its listing
     (FormalRV/Audit/AliceBob/Resource/Inputs/Standard/vm.json) *)
  let g = program_toffoli i in
  require "Toffoli gates of AliceBob.prog: 36 374 a prime, the paper's rows and 183 for the wider registers"
    (g.per_prime = 36374 && g.tail = 20330 && g.total = 824182422 && g.wider = 183
    && g.total = toffoli_every_correction i + (g.wider * i.primes));
  let o = other i in
  require "N_PCX = 262 |P|, N_MZ = 400 |P| + 214, N_prep = 5 |P|"
    (o.n_pcx = 262 * i.primes && o.n_mz = (400 * i.primes) + 214 && o.n_prep = 5 * i.primes);
  let y = rep_layout i in
  require "repetition-cat zones"
    (y.l_comp = 103 && y.l_mem = 51 && y.l_buf = 27 && y.l_tot = 731 && y.l_exp1 = 550 && y.n_e2 = 730);
  (* Table tab:rep_cat_recap *)
  let rep nz d = repetition i nz ~d in
  let r13 = rep Pz_5e4 13 and r15 = rep Pz_5e4 15 and r17 = rep Pz_5e4 17 in
  require "repetition-cat physical qubits"
    (r13.physical_qubits = 43801 && r15.physical_qubits = 49649 && r17.physical_qubits = 55497);
  require "repetition-cat cycles per shot"
    (r13.t_shot = 23869900400 && r15.t_shot = 24926790112 && r17.t_shot = 25983679824);
  require "Eq. Tshot: 8.0909e8 T_cad + 5.2844e8 d + 9.18e6"
    (near ~tol:1e-4 ((8.0909e8 *. 21.) +. (5.2844e8 *. 15.) +. 9.18e6) (float_of_int r15.t_shot));
  require "repetition-cat global routing 4 678 and three buffers"
    (r15.gamma_global = 4678 && r15.adder_buffers_needed = 3 && r15.t_cad = 21);
  require "repetition-cat effective volumes"
    (near 3.02e12 r13.volume_rep && near 2.68e12 r15.volume_rep && near 2.43e12 r17.volume_rep);
  require "repetition-cat logical error per shot at 5e-4"
    (near 0.157 r13.eps_rep && near 2.11e-3 r15.eps_rep && near ~tol:2e-2 2.6e-5 r17.eps_rep);
  require "repetition-cat logical error per shot at 1e-3"
    (near 0.400 (rep Pz_1e3 15).eps_rep && near 1.25e-2 (rep Pz_1e3 17).eps_rep);
  require "factory failures per shot"
    (near ~tol:2e-2 1.5e-4 r15.failure.eps_ccx
    && near ~tol:2e-2 2.0e-3 r15.failure.eps_i
    && near ~tol:2e-2 1.1e-2 (rep Pz_1e3 17).failure.eps_ccx
    && near ~tol:2e-2 6.7e-3 (rep Pz_1e3 17).failure.eps_i);
  require "repetition-cat headline: 0.43 %, 9.24 shots, 6.92 h, 2.67 days"
    (near ~tol:1e-2 4.3e-3 r15.eps && near ~tol:1e-3 9.24 r15.shots
    && near ~tol:1e-3 6.92 r15.hours_per_shot
    && near ~tol:2e-3 2.67 r15.days);
  require "repetition-cat selection at both noise levels"
    ((match select (List.map (fun d -> (d, rep Pz_5e4 d)) [ 11; 13; 15; 17 ]) with
     | Some (15, _) -> true
     | _ -> false)
    &&
    match select (List.map (fun d -> (d, rep Pz_1e3 d)) [ 11; 13; 15; 17 ]) with
    | Some (17, _) -> true
    | _ -> false);
  (* Sec. sec:ldpc-cat-b, Tables tab:ldpc-cycles, tab:ldpc-scan, tab:arch-comparison *)
  let lay, l, transit, qft = ldpc i Pz_5e4 ~d_rep:13 ~d_ldpc:16 in
  require "LDPC-cat block [5045, 1434, 16] and layer of 8 656 qubits"
    (lay.width = 717 && lay.n_l = 5045 && lay.k_l = 1434 && lay.gamma_ldpc = 8656 && lay.l_exp = 640
   && lay.l_mem_l = 26 && lay.l_comp_l = 51);
  require "LDPC-cat 22 593 physical qubits" (l.physical_qubits = 22593);
  require "LDPC-cat routing: 5 603 = 977 + 2 560 + 2 066, and 5 760 for the transform"
    (l.gamma_global = 5603 && lay.factory_routing = 977 && lay.gamma_addr = 2560 && lay.gamma_work = 2066
   && lay.gamma_qft = 5760);
  require "identity eq:identity-ldpc: 11 230 + 5 603 + 5 760 = 22 593"
    (lay.gamma_ldpc + (2 * 13 * 27) + l.fac.n_fac = 11230
    && 11230 + l.gamma_global + lay.gamma_qft = l.physical_qubits);
  require "LDPC-cat cycles per shot (2.82e10, 7.84 h)"
    (l.t_shot = 28227082456 && near ~tol:1e-3 7.84 l.hours_per_shot);
  require "LDPC-cat measurements 1.34e9, moves 1.44e9, other 267 |P| x 16"
    (l.t_measurements = 1335949920 && l.t_moves = 1443261632 && l.t_other = 267 * i.primes * 16);
  require "LDPC-cat lookups of 1 554 and 727 cycles, phaseups of 280 and 153"
    (duration ~t_surg:16 ~t_cad:21 (Lookup (6, 31)) = 1554
    && duration ~t_surg:16 ~t_cad:21 (Lookup (5, 34)) = 727
    && duration ~t_surg:16 ~t_cad:21 (Phaseup 6) = 280
    && duration ~t_surg:16 ~t_cad:21 (Phaseup 5) = 153);
  require "moves between subroutines: 2 560 cycles per prime; transform 1 280 x 1 108"
    (transit = 2560 * i.primes && qft = 1280 * 1108);
  require "LDPC-cat volumes and logical errors"
    (near ~tol:1e-2 5.4e11 l.volume_rep && near ~tol:2e-2 2.5e12 l.volume_ldpc && near 5.67e-14 l.p_rep
   && near ~tol:1e-2 3.9e-15 l.p_ldpc && near 3.00e-2 l.eps_rep && near 9.79e-3 l.eps_ldpc
   && near 3.95e-2 l.eps_logical);
  require "LDPC-cat headline: 4.2 %, 9.60 shots, 3.14 days"
    (near 4.16e-2 l.eps && near ~tol:1e-3 9.60 l.shots && near ~tol:2e-3 3.14 l.days);
  (* The same formulas with two quantities taken from the code itself (`Alicebob_code`) instead
     of the paper's bound and assumption: a register on one column in three is reached in 6
     steps, not 2 ceil(13 / 3) = 10, a packed one in at most 17, not 26, and the left staircase
     holds 11 qubits, not 26 / 2 = 13. The shot is 3.7 % shorter and the chip 4 qubits smaller. *)
  let h7 = Alicebob_code.h7 in
  let groups k = fst (Alicebob_code.row_groups h7 k) in
  require "the code's own row groups: 6 on one column in three, at most 17 packed"
    (groups 3 = 6 && groups 1 = 17 && snd (Alicebob_code.row_groups h7 1) = 10);
  let _, own, _, _ =
    ldpc ~groups ~left_cells:(Alicebob_code.staircases h7).Alicebob_code.left_cells i Pz_5e4 ~d_rep:13
      ~d_ldpc:16
  in
  require "with the code's row groups and left staircase: 22 589 qubits, 2.72e10 cycles, 3.02 days"
    (own.physical_qubits = 22589 && own.t_shot = 27192037624 && own.t_measurements = 806645344
   && own.t_moves = 937521376
    && near ~tol:1e-3 7.553 own.hours_per_shot
    && near ~tol:2e-3 3.017 own.days);
  let pair nz (dr, dl) =
    let _, e, _, _ = ldpc i nz ~d_rep:dr ~d_ldpc:dl in
    ((dr, dl), e)
  in
  let scan =
    List.concat_map (fun dr -> List.map (fun dl -> (dr, dl)) [ 12; 16; 22 ]) [ 11; 13; 15; 17; 19 ]
  in
  require "LDPC-cat selection: (13,16) at 5e-4 and (17,22) at 1e-3"
    ((match select (List.map (pair Pz_5e4) scan) with Some ((13, 16), _) -> true | _ -> false)
    && match select (List.map (pair Pz_1e3) scan) with Some ((17, 22), _) -> true | _ -> false);
  let _, l15 = pair Pz_5e4 (15, 16) and _, h = pair Pz_1e3 (17, 22) in
  (* The printed totals combine the factory failures after rounding them (1.5e-4 and 0.20 %,
     1.1 % and 0.67 %): the replay's 1.227 % and 2.351 % are printed as 1.22 % and 2.34 %. *)
  require "(15,16): 22 701 qubits, 1.22 %, 3.04 days"
    (l15.physical_qubits = 22701 && near ~tol:1e-2 1.22e-2 l15.eps && near ~tol:2e-3 3.04 l15.days);
  require "(17,22) at 1e-3: 25 673 qubits, 3.32e10 cycles, 2.34 %, 9.42 shots, 3.63 days"
    (h.physical_qubits = 25673 && h.t_shot = 33249728072 && h.t_cad = 22 && near ~tol:1e-2 2.34e-2 h.eps
   && near ~tol:1e-3 9.42 h.shots && near ~tol:2e-3 3.63 h.days);
  require "(15,22) at 1e-3 misses the threshold: 10.9 %" (near 1.09e-1 (snd (pair Pz_1e3 (15, 22))).eps);
  (* Sec. sssec:rsa_smaller *)
  let _, small, _, _ = ldpc ~ccx:ccx_second i Pz_5e4 ~d_rep:13 ~d_ldpc:16 in
  require "space-efficient: 21 188 qubits, cadence 62, 6.89e10 cycles, 9.1 %, 10.13 shots, 8.08 days"
    (small.physical_qubits = 21188 && small.t_cad = 62 && small.t_shot = 68941785504 && small.fac.n_fac = 866
   && near ~tol:1e-2 9.1e-2 small.eps && near ~tol:1e-3 10.13 small.shots && near ~tol:2e-3 8.08 small.days
    && duration ~t_surg:16 ~t_cad:62 (Lookup (6, 31)) = 3550
    && duration ~t_surg:16 ~t_cad:62 (Lookup (5, 34)) = 1628);
  (* Table tab:bitflip_requirements *)
  let q, p, years, photons = bit_flip l in
  require "bit flips, LDPC-cat: 6.38e14 qubit-cycles, 1.57e-16, 101 years, 17.8 photons"
    (near 6.38e14 q && near 1.57e-16 p && near 101. years && near 17.8 photons);
  let q, p, years, photons = bit_flip r15 in
  require "bit flips, repetition-cat: 1.24e15 qubit-cycles, 8.08e-17, 196 years, 18.2 photons"
    (near 1.24e15 q && near 8.08e-17 p && near 196. years && near 18.2 photons);
  print_endline "alicebob_cases: all checks pass"
