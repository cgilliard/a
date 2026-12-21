# Turns `cargo llvm-cov report --json --summary-only` into an aligned plain-text
# table, for scripts/coverage.sh. Usage:
#   jq -r --arg root "$PWD/" -f scripts/coverage-table.jq summary.json

def cell: if .count == 0 then "-" else "\(.percent * 100 | round / 100)% (\(.covered)/\(.count))" end;
def lpad($n): if length < $n then (" " * ($n - length)) + . else . end;
def rpad($n): if length < $n then . + (" " * ($n - length)) else . end;
def row: [.lines, .functions, .regions | cell];

.data[0] as $d
| [["File", "Lines", "Functions", "Regions"]]
  + [$d.files[] | [(.filename | ltrimstr($root))] + (.summary | row)]
  + [["TOTAL"] + ($d.totals | row)]
| . as $rows
| [range(0; 4) as $i | [$rows[][$i] | length] | max] as $w
| ("-" * (($w | add) + 3 * 3)) as $rule
| ($rows[0], $rule, $rows[1:-1][], $rule, $rows[-1])
| if type == "array" then
    [(.[0] | rpad($w[0]))] + [range(1; 4) as $i | .[$i] | lpad($w[$i])] | join("   ")
  else . end
