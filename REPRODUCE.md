# Reproduction

Use a clean checkout or an extracted source archive. The default command performs every check and exits nonzero on a failed assertion, negative control, changed recorded result, compiler error or inconsistent inventory.

```sh
python3 verify.py
```

Use standard Python 3.10 or later and a C++17 compiler accepting `-fno-fast-math -ffp-contract=off`. No third-party Python packages are required. Set `CXX` to a compiler executable if it is not `g++`. The recorded run used GCC 14.2.0, Python 3.12.11 and Linux x86-64. The primary numerical path uses exact integer and rational operations.

For Lean install Git and [elan](https://github.com/leanprover/elan), with its `lean` and `lake` commands on PATH. Lean 4.33.1 is required. From [lean](lean) the driver invokes `lake +leanprover/lean4:v4.33.1 --keep-toolchain exe cache get` to obtain the dependencies at [locked revisions](lean/lake-manifest.json). This can require significant disk space and network access. No lockfile refresh is needed. With a prebuilt Lake package tree one may instead set `MATHLIB_PACKAGES` to its absolute path. That directory must contain all nine Git checkouts with the matching heads and built libraries. The [reference environment](logs/environment.txt) used a prebuilt cache and a separate check of the Lake metadata. An online installation on an empty machine was not exercised.

The driver verifies hashes, imports, package heads and compiler version, clears the inherited Lean search path, and compiles the listed files with warnings as errors in [dependency order](lean/modules.txt), placing all project objects in a fresh temporary directory. [Inspect.lean](checks/Inspect.lean) rejects project axioms and permits only `propext`, `Classical.choice` and `Quot.sound` as transitive dependencies. It checks all constants, including generated ones. [Statements.lean](checks/Statements.lean) prints the definitions and theorem types. The proof and inspection logs must match exactly. Type display permits whitespace differences.

The arithmetic runner compares the fresh integer and rational reports to [python.log](logs/python.log) and [bridge.log](logs/bridge.log). C++ output can vary slightly across platforms. Every interval printed in its coefficient and moment rows must enclose the corresponding integer result and pass the stated thresholds, independent of its last decimal. [cpp.log](logs/cpp.log) is the reference run.

## Options

```sh
python3 verify.py --audit
python3 verify.py --numerical
python3 verify.py --article /path/to/main.tex
```

The first command checks saved evidence and hashes only. The second repeats both numerical implementations and their negative controls, with no Lean rebuild. The optional article argument requires the exact four table rows to occur once, with their original formatting. It can be combined with either option. It checks the table only. The article is distributed separately.

## Expected full-run ending

```text
PASS 15 modules, 159 entries, 159 distinct names, 143 theorem entries
88 theorem types and axiom reports, 16 definition displays.
```

The named theorem count excludes generated equations. The final example in [Statements.lean](checks/Statements.lean) checks the application of `uniform_gap` with only the single quadratic allowance in Lemma 6. It is compiled during every full run and is outside the project theorem count.

The Lean negative tests cover a changed source, an altered dependency revision, an omitted report, an unexpected axiom in a log, a missing module, a placeholder proof, an invalid proof and an unused axiom. The certificate runner rejects disabled C++ assertions, fast math, both optimized Python checkers and a one-unit change to a printed coefficient. Negative fixtures live in memory or temporary directories. A guard rejection is an expected diagnostic.

The hashes detect changes relative to this manifest. Compiler, runtime, dependencies, package cache and the integrity of the manifest itself are trust inputs. Read the [statement guide](SCOPE.md) for the remaining mathematical obligations.
