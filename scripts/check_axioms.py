#!/usr/bin/env python3
"""Require exactly one axiom report for each main result, using only the standard axioms.

Usage:
  python3 scripts/check_axioms.py          # build a probe file and run it with `lake env lean`
  python3 scripts/check_axioms.py LOG      # check a saved output of the probe instead
  python3 scripts/check_axioms.py --probe  # print the probe file

The probe imports `LatticeHC` and `LatticeHC.Support` and runs `#print axioms` on each declaration
below. The check fails on `sorryAx`, on any axiom other than `propext`, `Classical.choice` and
`Quot.sound`, on a warning or an error, and on a missing, unexpected or duplicate report. Run it
from the repository root after `lake build`.
"""
import pathlib
import re
import subprocess
import sys
import tempfile

# The five statements of Appendix A, in `LatticeHC/Frozen/`.
frozen = [
    'LatticeHC.Frozen.general_homogenization',
    'LatticeHC.Frozen.finite_range_rate',
    'LatticeHC.Frozen.coarse_grained_rate',
    'LatticeHC.Frozen.effective_conductivity',
    'LatticeHC.Frozen.weak_norm_input',
]
# The interior Schauder estimate, and Theorem A.1 without it.
schauder = [
    'LatticeHC.schauderInterior',
    'LatticeHC.general_homogenization_unconditional',
]
expected = frozen + schauder
imports = ['LatticeHC', 'LatticeHC.Support']
standard = {'propext', 'Classical.choice', 'Quot.sound'}


def probe():
    lines = ['import ' + module for module in imports]
    lines += ['#print axioms ' + name for name in expected]
    return '\n'.join(lines) + '\n'


def run_probe():
    with tempfile.TemporaryDirectory() as directory:
        path = pathlib.Path(directory) / 'AxiomsProbe.lean'
        path.write_text(probe(), encoding='utf-8')
        try:
            result = subprocess.run(['lake', 'env', 'lean', str(path)],
                                    capture_output=True, text=True)
        except FileNotFoundError:
            raise SystemExit('`lake` is not on PATH')
    log = result.stdout + result.stderr
    if result.returncode != 0:
        sys.stdout.write(log)
        raise SystemExit('The probe did not elaborate (exit code %d)' % result.returncode)
    return log


def check(log):
    if re.search(r'warning:|error:|sorryAx|declaration uses .sorry', log, re.IGNORECASE):
        sys.stdout.write(log)
        raise SystemExit('The probe emitted a warning or an error, or reported sorryAx')
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
    reports += [(name, '') for name in re.findall(r"'([^']+)' does not depend on any axioms", log)]
    seen = set()
    for name, axioms in reports:
        if name not in expected or name in seen:
            raise SystemExit('Unexpected or duplicate axiom report: ' + name)
        actual = {axiom.strip() for axiom in axioms.split(',') if axiom.strip()}
        if not actual <= standard:
            raise SystemExit('Unexpected axioms for %s: %s' % (name, ', '.join(sorted(actual))))
        seen.add(name)
        print('%s: %s' % (name, ', '.join(sorted(actual)) or 'no axioms'))
    missing = [name for name in expected if name not in seen]
    if missing:
        raise SystemExit('Missing axiom reports: ' + ', '.join(missing))
    print('%d statements of Appendix A and %d statements on the Schauder estimate use only '
          'propext, Classical.choice and Quot.sound.' % (len(frozen), len(schauder)))


def main(argv):
    if len(argv) > 2:
        raise SystemExit(__doc__)
    if len(argv) == 2 and argv[1] == '--probe':
        sys.stdout.write(probe())
        return
    if len(argv) == 2 and argv[1] in ('-h', '--help'):
        print(__doc__)
        return
    log = pathlib.Path(argv[1]).read_text() if len(argv) == 2 else run_probe()
    check(log)


if __name__ == '__main__':
    main(sys.argv)
