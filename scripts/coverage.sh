#!/usr/bin/env bash
# Runs the tests with coverage, writes the reports, and prints a table of
# each file's coverage. The same locally and in CI (the coverage job).
#
# Reports, in target/llvm-cov/:
#   html/index.html   line by line, for reading
#   lcov.info         for editors and coverage services
#   summary.json      the totals the table is made from
#
# Needs cargo-llvm-cov (with rustup's llvm-tools component) and jq:
#   cargo install cargo-llvm-cov --locked
#   rustup component add llvm-tools
#
# Usage: scripts/coverage.sh [--print-lines] [arguments for the test binaries]
#   scripts/coverage.sh                  every test `cargo test` runs; the
#     slow ones aren't in this build, or they'd count as code that never ran
#   scripts/coverage.sh config::         only tests whose names contain config::
#   scripts/coverage.sh --print-lines    also print the code that didn't run:
#     lines that never ran (red in the HTML report), then lines that ran but
#     contain code that didn't: a `?` whose error never came, or a closure
#     only called on an error. The table's Regions column counts those parts;
#     its Lines column counts such a closure's line as missed too, since it
#     counts lines per function and a closure is a function of its own.
set -euo pipefail

cd "$(dirname "$0")/.."

print_lines=0
test_args=()
for arg in "$@"; do
	case "$arg" in
	--print-lines) print_lines=1 ;;
	*) test_args+=("$arg") ;;
	esac
done

missing=0
if ! cargo llvm-cov --version >/dev/null 2>&1; then
	echo "coverage: needs cargo-llvm-cov: cargo install cargo-llvm-cov --locked" >&2
	missing=1
fi
if ! command -v jq >/dev/null 2>&1; then
	echo "coverage: needs jq (from your package manager)" >&2
	missing=1
fi
if [ "$missing" -ne 0 ]; then
	exit 1
fi

out=target/llvm-cov

# Coverage data from earlier runs would be merged into the reports (with
# --no-report, cargo llvm-cov keeps it), so clear it first. In CI it can come
# back with the cached target directory.
cargo llvm-cov clean --workspace

# Runs the tests, collecting coverage; the reports below all read it.
if [ "${#test_args[@]}" -gt 0 ]; then
	cargo llvm-cov --locked --no-report -- "${test_args[@]}"
else
	cargo llvm-cov --locked --no-report
fi

cargo llvm-cov report --html
cargo llvm-cov report --lcov --output-path "$out/lcov.info"
cargo llvm-cov report --json --summary-only --output-path "$out/summary.json"

if [ "$print_lines" -eq 1 ]; then
	# Where each region that never ran starts ("file<TAB>line"), from the
	# full export's segments: [line, col, count, has count, region entry, gap].
	region_starts=$(cargo llvm-cov report --json | jq -r --arg root "$PWD/" '
		.data[0].files[] | (.filename | ltrimstr($root)) as $file
		| .segments[] | select(.[3] and .[4] and (.[5] | not) and .[2] == 0)
		| "\($file)\t\(.[0])"')
	echo
	printf '%s\n' "$region_starts" | awk -F '\t' -v root="$PWD/" '
		FNR == 1 { input++ }
		# lcov.info: "SF:<file>" starts a file, "DA:<line>,<count>" is a line.
		input == 1 && /^SF:/ {
			file = substr($0, 4)
			if (index(file, root) == 1) file = substr(file, length(root) + 1)
			files[++nfiles] = file
		}
		input == 1 && /^DA:/ {
			split(substr($0, 4), da, ",")
			if (da[2] == 0) { never[file, da[1]] = 1; has_never[file] = 1 }
		}
		input == 2 && NF == 2 && !(($1, $2) in never) {
			partly[$1, $2] = 1; has_partly[$1] = 1
		}
		# The title with a count, then "file:line: code" in file and line
		# order.
		function section(title, lines, has,    i, f, n, code, count) {
			for (i in lines) count++
			print title " (" count + 0 "):"
			for (i = 1; i <= nfiles; i++) {
				f = files[i]
				if (!(f in has)) continue
				n = 0
				while ((getline code < f) > 0) {
					if (!((f, ++n) in lines)) continue
					sub(/^[ \t]+/, "", code)
					print f ":" n ": " code
				}
				close(f)
			}
		}
		END {
			section("Lines that never ran", never, has_never)
			print ""
			section("Lines that ran, with code that didn\047t", partly, has_partly)
		}
	' "$out/lcov.info" -
fi

echo
jq -r --arg root "$PWD/" -f scripts/coverage-table.jq "$out/summary.json"
echo
if [ -n "${GITHUB_ACTIONS:-}" ]; then
	echo "Line-by-line report: download the 'coverage' artifact from this run and open html/index.html"
else
	echo "Line-by-line report: $out/html/index.html"
fi
