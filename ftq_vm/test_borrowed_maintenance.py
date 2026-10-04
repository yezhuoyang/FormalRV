"""Outer encoded blocks keep their addresses through nested PPM loop lowering."""
import os
import re
from pathlib import Path
import subprocess
import tempfile
import unittest

from ftq_vm.symbolic import build, run
from ftq_vm.sysprog import execute, parse_source, VMError
from ftq_vm.test_ocaml_symbolic import program


def caller_local(text):
    """The fixture program with `consume`'s read written in the program body, where the
    record is written, so the static lookup can name its writer."""
    text = text.replace('gadget consume(r):\n  when c[r]:\n    frame X data[0]\n\n', '')
    assert 'gadget consume' not in text
    return re.sub(r'^( *)consume\((\w+)\)$',
                  lambda m: f'{m.group(1)}when c[{m.group(2)}]:\n{m.group(1)}  frame X data[0]',
                  text, flags=re.M)

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / 'compiler/test/fixtures/translation/LoopBorrowedMaintenance.qppm'
# The public commands under test.  PREPARE_QEC_BIN / QEC_SYS name prebuilt binaries; otherwise
# setUpClass builds the current compiler sources into a private temporary dune build directory
# (the mechanism of test_multicode_layout), never into a shared or stale build directory.
PREPARE = Path(os.environ['PREPARE_QEC_BIN']) if os.environ.get('PREPARE_QEC_BIN') else None
SYSTEM = Path(os.environ['QEC_SYS']) if os.environ.get('QEC_SYS') else None


def build_compiler_commands(build_dir):
    """Build prepare_qec.exe and qec_sys.exe from the current compiler sources into `build_dir`."""
    env = os.environ.copy()
    if os.name == 'nt':
        env['PATH'] = str(Path(os.environ['LOCALAPPDATA']) / 'opam/4.14.1/bin') + os.pathsep + env['PATH']
    result = subprocess.run(['dune', 'build', '--build-dir', str(build_dir), '-j', '2',
                             'bin/prepare_qec.exe', 'bin/qec_sys.exe'], cwd=ROOT / 'compiler', env=env,
                            capture_output=True, text=True, encoding='utf-8', timeout=600)
    if result.returncode:
        raise RuntimeError(result.stderr[-2500:])
    return build_dir / 'default/bin/prepare_qec.exe', build_dir / 'default/bin/qec_sys.exe'


class BorrowedMaintenanceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        global PREPARE, SYSTEM
        if PREPARE is None or SYSTEM is None:
            cls.tmp = tempfile.TemporaryDirectory(prefix='formalrv_borrowed_build_')
            cls.addClassCleanup(cls.tmp.cleanup)
            built = build_compiler_commands(Path(cls.tmp.name) / 'ocaml-build')
            PREPARE, SYSTEM = PREPARE or built[0], SYSTEM or built[1]
        for binary in (PREPARE, SYSTEM):
            if not binary.is_file():
                raise RuntimeError(f'missing compiler command {binary}')
        cls.native_executable = build()

    def test_exact_small_nonlinear_address_partitions(self):
        with tempfile.TemporaryDirectory(prefix='formalrv_partition_') as directory:
            path = Path(directory) / 'partition.sysprog'
            def text(count, address='i*100+j*(i+1)', released=None):
                return program(
                    f'  for 0 <= i < {count} every 10000 ns:\n'
                    '    for 0 <= j < 2 every 5000 ns:\n'
                    f'      @0 ns request_ancilla count=1 ancilla[{address}]\n'
                    f'      @1000 ns release_ancilla count=1 ancilla[{released or address}]\n',
                    ancilla=10000, time=1000000)
            for count in [1, 2, 3, 32]:
                path.write_text(text(count), encoding='utf-8')
                report, code = run(path, self.native_executable, validate_resources=True)
                self.assertEqual(code, 0, report)
                reference = execute(parse_source(path))
                self.assertEqual(report['peak_qubits_upper_bound'], reference['peak_qubits'])
                self.assertEqual(report['runtime_upper_bound_ns'], reference['reserved_until_ns'])
            for address, released in [('j*(i+1)', None), ('i*100+j*(i+1)', 'i*100+j*(i+1)+1')]:
                path.write_text(text(3, address, released), encoding='utf-8')
                report, code = run(path, self.native_executable, validate_resources=True)
                self.assertNotEqual(code, 0, report)
                with self.assertRaises(VMError):
                    execute(parse_source(path))
            # Both dimensions exceed the bounded exact fallback.
            path.write_text(text(33).replace('j < 2 ', 'j < 33 '), encoding='utf-8')
            report, code = run(path, self.native_executable, validate_resources=True)
            self.assertNotEqual(code, 0, report)
            self.assertEqual(report['code'], 'NONUNIFORM_LOOP', report)

    def test_nested_loops_keep_live_outer_blocks_and_fresh_scratch(self):
        self.check_pipeline(SOURCE)

    def test_small_dependent_loop_bounds_keep_exact_resource_checks(self):
        executable = self.native_executable
        with tempfile.TemporaryDirectory(prefix='formalrv_dependent_loop_') as directory:
            path = Path(directory) / 'dependent.sysprog'
            def text(count, lower, upper, release='i*100+j'):
                return program(
                    f'  for 0 <= i < {count} every 200000 ns:\n'
                    f'    for {lower} <= j < {upper} every 5000 ns:\n'
                    '      @0 ns request_ancilla count=1 ancilla[i*100+j]\n'
                    f'      @2000 ns release_ancilla count=1 ancilla[{release}]\n',
                    ancilla=10000, time=8000000)
            for count in [0, 1, 2, 3, 32]:
                for lower, upper in [('0', 'i'), ('i', str(count)), ('i', 'i')]:
                    with self.subTest(count=count, lower=lower, upper=upper):
                        path.write_text(text(count, lower, upper), encoding='utf-8')
                        report, code = run(path, executable, validate_resources=True)
                        self.assertEqual(code, 0, report)
                        self.assertTrue(report['full_resource_validation'], report)
                        reference = execute(parse_source(path))
                        self.assertEqual(report['peak_qubits_upper_bound'], reference['peak_qubits'])
                        if lower == upper:
                            # Empty repeated bodies retain the symbolic loop's
                            # scheduled horizon, although the literal VM has no event.
                            self.assertEqual(reference['reserved_until_ns'], 0)
                            self.assertEqual(report['runtime_upper_bound_ns'], max(0, count-1)*200000)
                        else:
                            self.assertEqual(report['runtime_upper_bound_ns'], reference['reserved_until_ns'])
                        self.assertEqual(report['service_reservations'], reference['service_peaks'])
            path.write_text(text(3, '0', 'i', 'i*100+j+1'), encoding='utf-8')
            report, code = run(path, executable, validate_resources=True)
            self.assertNotEqual(code, 0, report)
            with self.assertRaises(VMError):
                execute(parse_source(path))
            # More than 32 trips: the engine VM sums the triangular loop symbolically (the earlier
            # VM refused NONUNIFORM_LOOP past its 32-region split limit); it must equal the literal VM.
            path.write_text(text(33, '0', 'i'), encoding='utf-8')
            report, code = run(path, executable, validate_resources=True)
            self.assertEqual(code, 0, report)
            reference = execute(parse_source(path))
            self.assertEqual(report['peak_qubits_upper_bound'], reference['peak_qubits'])
            self.assertEqual(report['runtime_upper_bound_ns'], reference['reserved_until_ns'])
            self.assertEqual(report['service_reservations'], reference['service_peaks'])

    def compiled(self, source, *extra):
        """The QEC text R1 prints for `source`; compilation must succeed."""
        with tempfile.TemporaryDirectory(prefix='formalrv_compiled_') as directory:
            target = Path(directory) / 'compiled.qec'
            result = subprocess.run([str(PREPARE), str(source), '--code', 'surface', '--distance', '3',
                                     *extra, '-o', str(target)], capture_output=True, text=True, timeout=60)
            self.assertEqual(result.returncode, 0, result.stderr)
            return target.read_text(encoding='utf-8')

    def compiled_consume(self, source, *extra):
        """Compile `source` and return its QEC text; `consume` must read the source record
        register, which the caller's writes store, and no call may be inlined."""
        with tempfile.TemporaryDirectory(prefix='formalrv_source_register_') as directory:
            target = Path(directory) / 'source.qec'
            command = [str(PREPARE), str(source), '--code', 'surface', '--distance', '3',
                       *extra, '-o', str(target)]
            result = subprocess.run(command, capture_output=True, text=True, timeout=60)
            self.assertEqual(result.returncode, 0, result.stderr)
            text = target.read_text(encoding='utf-8')
        self.assertIn('frame on source c[r] X[', text)
        self.assertIn('\n  consume(', text)
        self.assertRegex(text, r'\n *source c\[[^\]]+\] <- c\[')
        return text

    def test_incoming_record_reads_the_source_register(self):
        # Encapsulation: `consume` reads the cell of the source record register its own formal
        # names; the caller only stores its writes, and no call is ever inlined.
        source = ROOT / 'compiler/test/fixtures/translation/IncomingRecord.qppm'
        before = source.read_bytes()
        with tempfile.TemporaryDirectory(prefix='formalrv_incoming_') as directory:
            target = Path(directory) / 'refused.qec'
            inline = subprocess.run([str(PREPARE), str(source), '--code', 'surface', '--distance', '3',
                                     '--inline-gadget', 'consume', '-o', str(target)],
                                    capture_output=True, text=True, timeout=60)
            self.assertNotEqual(inline.returncode, 0)
            self.assertIn('usage', inline.stderr)
            self.assertFalse(target.exists())
        text = self.compiled_consume(source)
        self.assertEqual(text.count('source c[50] <- c['), 2)
        self.check_pipeline(source, extra_gadgets=['consume', 'wrap'])
        self.assertEqual(source.read_bytes(), before)

    def test_table_execution_inputs_from_ppm_without_editing_generated_stages(self):
        reference = self.check_pipeline(SOURCE)
        with tempfile.TemporaryDirectory(prefix='formalrv_table_ppm_') as directory:
            source = Path(directory) / 'tables.qppm'
            source.write_text(SOURCE.read_text(encoding='utf-8')
                              .replace('witness n=2\n', '')
                              .replace('inner < 2:', 'inner < T[outer]:'), encoding='utf-8')
            actual = self.check_pipeline(source, execution_inputs='n=2\nT=[2,2]\n')
            for key in ['peak_qubits_upper_bound', 'runtime_upper_bound_ns',
                        'service_reservations', 'dynamic_instruction_count']:
                self.assertEqual(actual[key], reference[key], key)

    def test_record_writer_selection_from_ppm(self):
        # The fixture's `consume` reads the source record register, whatever write is latest;
        # the local variant reads the record in the unit that writes it.
        source = ROOT / 'compiler/test/fixtures/translation/ScalarRecordWriters.qppm'
        authored = source.read_text(encoding='utf-8')
        original = caller_local(authored)
        before = source.read_bytes()
        self.compiled_consume(source)
        with tempfile.TemporaryDirectory(prefix='formalrv_record_choice_') as directory:
            target = Path(directory) / 'refused.qec'
            for i, j, n, k in [(2, 2, 3, 0), (2, 1, 0, 0), (1, 2, 3, 1), (4, 4, 1, 1)]:
                with self.subTest(source='register', i=i, j=j, n=n, k=k):
                    candidate = Path(directory) / 'register.qppm'
                    candidate.write_text(authored.replace('witness i=2, j=2, n=3, k=0',
                        f'witness i={i}, j={j}, n={n}, k={k}'), encoding='utf-8')
                    self.check_pipeline(candidate, extra_gadgets=['consume'])
            local = Path(directory) / 'local.qppm'
            local.write_text(original, encoding='utf-8')
            # The read that may alias a newer write names its cell of the source record
            # register.
            self.assertIn('frame on source c[i] X[', self.compiled(local))
            self.check_pipeline(local)
            for i, j, n, k in [(2, 2, 3, 0), (2, 1, 0, 0), (1, 2, 3, 0),
                               (1, 2, 3, 1), (4, 1, 3, 0), (4, 4, 1, 1)]:
                with self.subTest(i=i, j=j, n=n, k=k):
                    candidate = Path(directory) / 'selection.qppm'
                    candidate.write_text(original.replace('witness i=2, j=2, n=3, k=0',
                        f'witness i={i}, j={j}, n={n}, k={k}'), encoding='utf-8')
                    self.check_pipeline(candidate)
        self.assertEqual(source.read_bytes(), before)

    def test_nested_record_writer_selection_at_explicit_parameter_slice(self):
        source = ROOT / 'compiler/test/fixtures/translation/ScalarNestedRecordWriters.qppm'
        authored = source.read_text(encoding='utf-8')
        original = caller_local(authored)
        before = source.read_bytes()
        # `publish` stores what it measures and `consume` reads the register, so the
        # fixture needs no specialized slice.
        text = self.compiled_consume(source)
        self.assertIn('source c[b + inner] <- c[', text)
        with tempfile.TemporaryDirectory(prefix='formalrv_nested_records_') as directory:
            target = Path(directory) / 'refused.qec'
            for width, i, base in [(2, 0, 0), (2, 1, 0), (3, 4, 0), (2, 2, 2)]:
                with self.subTest(source='register', width=width, i=i, base=base):
                    candidate = Path(directory) / 'register.qppm'
                    candidate.write_text(authored.replace('witness width=2, i=0, base=0',
                        f'witness width={width}, i={i}, base={base}'), encoding='utf-8')
                    self.check_pipeline(candidate, extra_gadgets=['publish', 'consume'])
            local = Path(directory) / 'local.qppm'
            local.write_text(original, encoding='utf-8')
            command = [str(PREPARE), str(local), '--code', 'surface', '--distance', '3',
                       '-o', str(target)]
            for binding in ['width=3', 'missing=2', 'width=0x2', 'width=-1']:
                refused = subprocess.run(command + ['--specialize', binding], capture_output=True,
                                         text=True, timeout=60)
                self.assertNotEqual(refused.returncode, 0)
                self.assertFalse(target.exists())
            for i, base in [(0, 0), (1, 0), (4, 0), (2, 2)]:
                with self.subTest(i=i, base=base):
                    candidate = Path(directory) / 'nested.qppm'
                    candidate.write_text(original.replace('witness width=2, i=0, base=0',
                        f'witness width=2, i={i}, base={base}'), encoding='utf-8')
                    self.check_pipeline(candidate, specialization={'width': 2},
                                        extra_gadgets=['publish'])
        self.assertEqual(source.read_bytes(), before)

    def test_compact_expressions_from_symbolic_ppm(self):
        # Keep the same two-iteration workload at the witness while retaining a
        # large parameter expression that the text compiler must really share.
        expression = 'n'
        for _ in range(9):
            expression = f'({expression}+({expression}-y))'
        with tempfile.TemporaryDirectory(prefix='formalrv_shared_ppm_') as directory:
            source = Path(directory) / 'symbolic.qppm'
            source.write_text(SOURCE.read_text(encoding='utf-8')
                              .replace('params n', 'params n, y')
                              .replace('witness n=2', 'witness n=2, y=2')
                              .replace('outer < n:', f'outer < {expression}:'), encoding='utf-8')
            self.check_pipeline(source, expect_sharing=True)

    def test_loop_preserves_provably_separate_input_record(self):
        source = ROOT / 'compiler/test/fixtures/translation/LoopStableRecord.qppm'
        original = source.read_text(encoding='utf-8')
        before = source.read_bytes()
        with tempfile.TemporaryDirectory(prefix='formalrv_stable_record_') as directory:
            # The loop-carried read names its source record register cell.
            self.assertIn('source c[i]', self.compiled(source))
            self.check_pipeline(source, extra_gadgets=['scratch'])
            for count in [0, 1, 3]:
                with self.subTest(count=count):
                    candidate = Path(directory) / 'stable.qppm'
                    candidate.write_text(original.replace('witness i=2, count=3',
                        f'witness i=2, count={count}'), encoding='utf-8')
                    self.check_pipeline(candidate, extra_gadgets=['scratch'])
            # The callee may overwrite the record, so the read names the register.
            candidate.write_text(original.replace('c[start+inner+1]', 'c[start+inner]'), encoding='utf-8')
            self.assertIn('source c[i]', self.compiled(candidate))
            self.check_pipeline(candidate, extra_gadgets=['scratch'])
        self.assertEqual(source.read_bytes(), before)

    def test_compact_gadget_span_from_symbolic_ppm(self):
        expression = 'a'
        for _ in range(9):
            expression = f'({expression}+({expression}-y))'
        header, body = SOURCE.read_text(encoding='utf-8').split('program[q: 1, c: 4]:\n')
        text = (header.replace('params n', 'params n, y').replace('witness n=2', 'witness n=2, y=2')
                + 'gadget sharedWork(a):\n' + body.replace('outer < n:', f'outer < {expression}:')
                + '\nprogram[q: 1, c: 4]:\n  sharedWork(n)\n')
        with tempfile.TemporaryDirectory(prefix='formalrv_shared_span_') as directory:
            source = Path(directory) / 'span.qppm'
            source.write_text(text, encoding='utf-8')
            self.check_pipeline(source, expect_sharing=True, expect_span=True)

    def check_pipeline(self, source, expect_sharing=False, expect_span=False, execution_inputs=None,
                       specialization=None, extra_gadgets=()):
        with tempfile.TemporaryDirectory(prefix='formalrv_borrowed_') as directory:
            base = Path(directory) / 'borrowed'
            machine = ('machine { qubits: 1000 total, factories: 1 total, max_parallel_gates: 8 total, '
                       'decoders: 4 total, classical_data_bandwidth: 10000 bits/us, '
                       'qubit_routing_bandwidth: 10000 qubits/us, ancilla_bandwidth: 10000 qubits/us, '
                       'gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 500 ns, reset_ns: 500 ns, '
                       'route_latency_ns: 500 ns, decoder_latency_ns: 1000 ns, '
                       'magic_state_latency_ns: 100000 ns, pauli_frame_update_ns: 100 ns }\n')
            specification = ('spec program:\n  resource { qubits_min: 0 total, qubits: 1000 total, '
                             'runtime_min: 0 ns, runtime: 1000000000 ns }\n') + '\n'.join(
                f'spec {name}:\n  resource {{ qubits: 1000 total, '
                'runtime: 1000000000 ns, gates: 8 total, factories: 1 total, '
                'decoders: 4 total, classical_data_bandwidth: 10000 bits/us, '
                'qubit_routing_bandwidth: 10000 qubits/us, ancilla_bandwidth: 10000 qubits/us }\n'
                for name in ['surfaceRound', 'surfaceRoundLogicalAncilla'] + (['sharedWork'] if expect_span else []) + list(extra_gadgets))
            base.with_suffix('.machine').write_text(machine, encoding='utf-8')
            base.with_suffix('.sysspec').write_text(specification, encoding='utf-8')
            commands = [
                [str(PREPARE), str(source), '--code', 'surface', '--distance', '3',
                 '-o', str(base.with_suffix('.qec'))],
                [str(SYSTEM), str(base.with_suffix('.qec')), '--machine', str(base.with_suffix('.machine')),
                 '--system-spec', str(base.with_suffix('.sysspec')), '-o', str(base.with_suffix('.sysprog'))]]
            for name, value in (specialization or {}).items():
                commands[0] += ['--specialize', f'{name}={value}']
            for command in commands:
                result = subprocess.run(command, capture_output=True, text=True, encoding='utf-8', timeout=60)
                self.assertEqual(result.returncode, 0, result.stderr)
            if os.environ.get('BORROWED_DEBUG_DIR'):
                debug = Path(os.environ['BORROWED_DEBUG_DIR'])
                debug.mkdir(parents=True, exist_ok=True)
                for suffix in ['.qec', '.sysprog']:
                    (debug / ('borrowed' + suffix)).write_bytes(base.with_suffix(suffix).read_bytes())
            inputs = None
            if execution_inputs is not None:
                inputs = base.with_suffix('.witness')
                inputs.write_text(execution_inputs, encoding='utf-8')
                self.assertIn('tablemax(T,', base.with_suffix('.qec').read_text(encoding='utf-8'))
            report, code = run(base.with_suffix('.sysprog'), self.native_executable, validate_resources=True, inputs=inputs)
            self.assertEqual(code, 0, report)
            self.assertTrue(report['full_resource_validation'], report)
            if inputs is None:
                literal = execute(parse_source(base.with_suffix('.sysprog')))
                self.assertLessEqual(literal['peak_qubits'], report['peak_qubits_upper_bound'])
                self.assertLessEqual(literal['final_time_ns'], report['runtime_upper_bound_ns'])
            compact = base.with_suffix('.compact.sysprog')
            command = commands[1][:-1] + [str(compact), '--compact-expressions']
            result = subprocess.run(command, capture_output=True, text=True, encoding='utf-8', timeout=60)
            self.assertEqual(result.returncode, 0, result.stderr)
            if expect_sharing:
                self.assertTrue('rv_text' in compact.read_text(encoding='utf-8'),
                                'the generated SysProg must exercise actual expression sharing')
            if expect_span:
                compact_text = compact.read_text(encoding='utf-8')
                self.assertTrue(re.search(r'gadget sharedWork[^\n]*\(a, [^\n]*rv_text\d+\) spans rv_text\d+ ns:', compact_text),
                                'the generated gadget must receive and use a shared span argument')
            compact_report, code = run(compact, self.native_executable, validate_resources=True, inputs=inputs)
            self.assertEqual(code, 0, compact_report)
            for key in ['peak_qubits_upper_bound', 'runtime_upper_bound_ns',
                        'service_reservations', 'dynamic_instruction_count']:
                self.assertEqual(report[key], compact_report[key], key)
            if inputs is None:
                compact_literal = execute(parse_source(compact))
                for key in ['peak_qubits', 'reserved_until_ns', 'service_peaks', 'final_time_ns']:
                    self.assertEqual(literal[key], compact_literal[key], key)
            if expect_span:
                # A shared header duration remains a checked reservation, not a
                # trusted resource claim. Shorten it and require both VMs to refuse.
                corrupted, count = re.subn(r'(gadget sharedWork[^\n]* spans )rv_text\d+( ns:)',
                                           r'\g<1>0\2', compact_text)
                self.assertEqual(count, 1)
                compact.write_text(corrupted, encoding='utf-8')
                rejected, code = run(compact, self.native_executable, validate_resources=True)
                self.assertNotEqual(code, 0, rejected)
                self.assertEqual(rejected['code'], 'CALL_SPAN', rejected)
                with self.assertRaises(VMError) as failure:
                    execute(parse_source(compact))
                self.assertEqual(failure.exception.info['code'], 'CALL_SPAN')
            return report


if __name__ == '__main__':
    unittest.main()
