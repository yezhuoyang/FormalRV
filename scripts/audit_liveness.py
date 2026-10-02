#!/usr/bin/env python3
"""LIVENESS AUDIT — every lemma must be reachable from a theorem about the SHIPPED program.

A proof obligation connects program to spec.  A lemma is only justified if it is transitively
USED by such an obligation.  Anything else is true-but-unwired: it costs review time and, worse,
can make a column LOOK proved when nothing joins it to the circuit.

The only legitimate exception is a NON-VACUITY WITNESS — a theorem whose job is to show some
hypothesis is load-bearing or some predicate discriminates.  Those are evidence for the reader,
not steps in a proof, and are listed explicitly below."""
import re,io,collections,sys

FILES=sys.argv[1:] or [
 'FormalRV/Shor/ProgramAdapters/Gidney2025/Program/LoopLiftKit.lean',
 'FormalRV/Shor/ProgramAdapters/Gidney2025/Program/Loop2/CircuitBridge.lean',
 'FormalRV/Shor/ProgramAdapters/Gidney2025/Program/Unloop2/CircuitBridge.lean']

OFFPATH={  # TRUE, reviewed, and NOT on the critical path.  Each needs a reason; adding to this
           # list is a deliberate act, not a way to silence the audit.
 'bandVal':'decoder abstraction; step_post_agrees works on the STATE agreement, not the decode',
 'bandVal_truncates':'built for a readout match the final assembly did not need',
 'gidney_target_val_lt':'supports bandVal_truncates only',
 'gidney_target_val_mod':'supports bandVal_truncates only',
 'gidney_target_val_truncate':'supports bandVal_truncates only',
 'condAdd_value_is_the_register':'superseded by post_value_is_loop2StepTwoPhase, which the step uses',
 'next_window_covers_reads_and_carries':'documents why post_agrees_same_width index range is right',
 'next_window_holds_exactly_the_next_targets':'same; reproved inline by omega',
 'quotient_bit_outside_next_window':'documents the §4d boundary; reproved inline',
 'post_agrees_at_next_level':'the NARROWING transfer; does not compose (see the_two_transfers_differ)',
 'step_operands_fit':'inlined as Nat.mod_lt at the use site',
 'post_agrees_widened':'the ASCENDING transfer; gUnloop2 needs it, its fold is not yet assembled',
 'u2ThresholdG':'component of gUnloop2StepInlined, used via that def',
 'gUnloop2StepInlined_noCall':'fuel bound for the gUnloop2 subject; consumed when its fold lands',
}

WITNESSES={  # deliberate non-vacuity evidence; unused BY DESIGN
 'flag_sits_immediately_above_the_block','stage1_window_gap_is_one_carry_wire',
 'the_two_transfers_differ','transfer_truncates_at_the_quotient_bit',
 'truncation_relates_different_values','value_congruence_does_not_imply_shape',
 'window_separates_at_five','bridge_needs_the_bound','bridge_fires_inside_the_bound',
 'loop2Step_at_zero_modulus_is_the_identity','borrow_bit_is_decided_by_the_comparison',
 'program_modulus_is_the_models','program_modulus_arg_avoids_the_loop_binder',
 'join_discards_the_high_part','level_condition_holds_at_the_shipped_layouts',
 'unloop2_differs_from_loop2','widening_reaches_one_cell_further'}

decls={}
for F in FILES:
    src=io.open(F,encoding='utf-8').read().split("\n"); i=0
    while i<len(src):
        m=re.match(r'^(theorem|def)\s+([A-Za-z0-9_\']+)',src[i])
        if not m: i+=1; continue
        name=m.group(2); j=i; stmt=[]
        while j<len(src):
            stmt.append(src[j])
            if re.search(r':=\s*(by)?\s*$',src[j]) or re.search(r':=\s*\S',src[j]): break
            j+=1
        k=j+1; body=[]
        while k<len(src) and not re.match(r'^(theorem|def|/--|/-!|#guard|#verify_clean|end |namespace )',src[k]):
            body.append(src[k]); k+=1
        decls[name]=("\n".join(stmt),"\n".join(stmt[-1:]+body)); i=k

PROG=re.compile(r'envD|gLoop2StepInlined|loadConstBodyG|admBodyX|ancBodyX|prepMaskedPBodyG')
roots=[n for n in decls if PROG.search(decls[n][0])]
uses=collections.defaultdict(set)
for n,(s,b) in decls.items():
    for o in decls:
        if o!=n and re.search(r'\b'+re.escape(o)+r'\b',b): uses[n].add(o)
live=set(); st=list(roots)
while st:
    x=st.pop()
    if x in live: continue
    live.add(x); st.extend(uses[x])
dead=sorted(n for n in decls if n not in live and n not in WITNESSES and n not in OFFPATH)
print(f"roots (statement mentions the shipped program): {len(roots)}")
print(f"live (transitively used by a root):             {len(live)}")
print(f"declared non-vacuity witnesses:                 {len(WITNESSES & set(decls))}")
print(f"declared OFF-PATH (true, reviewed, unused):     {len(set(OFFPATH) & set(decls))}")
for k in sorted(set(OFFPATH) & set(decls)): print(f"     {k}: {OFFPATH[k]}")
print(f"\nUNWIRED — neither live nor a declared witness ({len(dead)}):")
for d in dead: print("   ",d)
sys.exit(0 if not dead else 1)
