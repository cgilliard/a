#!/usr/bin/env bash
# The load test as CI runs it (docs/load-test.md): 240 hosts give a node a steady
# 30 payments a second and take them from it, while blocks come. It fails if a
# payment is lost, an answer is wrong, a connection is ended or anything takes
# longer than the limits below.
#
# Usage:
#   etc/loadtest/run.sh                     two minutes of it
#   etc/loadtest/run.sh --against <commit>  five minutes of it, twice each at the
#     node as it is here and at that commit's, in turn; also fails if today's is
#     clearly slower. If that one didn't do all it was asked, as the rules have
#     changed since or it has faults of its own, it says so and doesn't compare.
#   --for <time>                            so long instead, such as 30s
#   --full-blocks                           blocks as full as they may be, on a state
#     of 2 million outputs, instead of nearly empty ones; and with each as many
#     files and stamps as nodes take by default
#   --hostile                               full blocks, and beside the 200 hosts that
#     send them others that cost the node as much as they can, each kind in its own way
#     (docs/load-test.md, "Hostile hosts"): the 200 are to be served as ever
#   --reorg <n>                             full blocks, and a reorg that undoes n of
#     them while payments come, for a chain half as long again. Two new nodes, which
#     have only the first state's root, take the state and the chain from the node
#     meanwhile, and have to come to its tip
#   --outputs <n>                           a state of so many outputs instead. 180
#     million, about what Bitcoin has, take 11 GB of disk, and as much before that to
#     make the log
#   --memory <size>                         the node has only so much memory, such as
#     3G, with what the system keeps of its files: so a large state isn't all in
#     memory. (By systemd-run, so on Linux, where the user has a systemd of their own.)
#
# What it made and measured is in etc/loadtest/target/run/, and what there is to
# read in summary.txt there. The payments' signatures are kept in
# target/signatures: they take most of the time, but only once; and all processors,
# unless TABMINER_LOAD_THREADS says how many at once. The nodes listen
# on 127.0.0.1, port TABMINER_LOAD_PORT or 62075; and new ones on the 11th and 12th
# below it.
set -euo pipefail

cd "$(dirname "$0")"

# The longest wait today is about 1.2 s, of a host that asks for a new block. To be
# tightened as the node gets better. (A few asks are lost on the way, when the
# system's buffers are full: the tool doesn't ask again, as a node would.)
scenario=mempool
has=()
#
# What's small (a payment, a ping) is answered within 15 ms, whatever else goes on. The
# limit is what docs/threads.md asks for on shared machines. And the node takes its memory
# as it starts: the payments of two minutes are 23 MB, which it would grow by otherwise. (It
# grows by 0 to 2 MB.)
all_limits=(--small-wait 250ms --lost 0 --ended 0 --unanswered 50 --grown 8)
limits=(--longest-wait 3s --block-told 2s --tx-told 2s "${all_limits[@]}")

# With full blocks, 24 hosts take 2 MB each, 8 at a time, a second or two each. The
# node tells of one as soon as it has it, about 0.15 s, not once it has applied it, two
# seconds and more later: so that would fail. Payments don't wait for either; but
# packets are lost as a block comes in, and the node asks again for a payment that
# doesn't come only after 2 s. Files and stamps are fetched once their block is
# applied, and have to be told of before the next one comes.
full_has=(--files 15 --stamps 28326)
full_limits=(--longest-wait 15s --block-told 2s --tx-told 4s --file-told 10s
	"${all_limits[@]}")

# A reorg of 30 takes the node most of a minute, and only then does it tell of its new
# tip: so here that's the limit of how long a reorg may take. What's small is still
# answered as ever.
reorg_limits=(--longest-wait 60s --block-told 5m --tx-told 4s --file-told 5m
	"${all_limits[@]}")

# A node has room for 256. The hostile ones take 34 of it, and one host comes at the end. The
# node has a state for those to ask for that ask for all they may, every 3 blocks.
hostile_has=(--hosts 200 --costly 64)
hostile_options=(--debug-sync-every 3)

against="" length="" memory="" reorg="" hostile=""
while [ $# -gt 0 ]; do
	case "$1 ${2:-}" in
		"--full-blocks "*)
			scenario=blocks has+=("${full_has[@]}") limits=("${full_limits[@]}")
			shift
			continue
			;;
		"--hostile "*)
			scenario=blocks hostile=1 limits=("${full_limits[@]}" --hostile all)
			has+=("${full_has[@]}" "${hostile_has[@]}")
			shift
			continue
			;;
		"--against "?*) against=$2 ;;
		"--for "?*) length=$2 ;;
		"--reorg "?*)
			scenario=blocks reorg=$2 limits=("${reorg_limits[@]}")
			has+=("${full_has[@]}" --reorg "$2")
			;;
		"--outputs "?*) has+=(--outputs "$2") ;;
		"--memory "?*) memory=$2 ;;
		*)
			echo "usage: run.sh [--full-blocks | --hostile | --reorg <n>] [--against <commit>]" \
				"[--for <time>] [--outputs <n>] [--memory <size>]" >&2
			exit 1
			;;
	esac
	shift 2
done
if [ -z "$length" ]; then
	length=2m
	[ -z "$against" ] || length=5m
	# As long as it takes at the least, and two minutes more.
	[ -z "$reorg" ] || length=$((13 + 21 * reorg / 2 + 120))s
fi

# What the node is run by: what it's held to is its own and the system's for its files.
within=()
if [ -n "$memory" ]; then
	within=(systemd-run --user --scope --quiet -p "MemoryMax=$memory" -p MemorySwapMax=0)
	"${within[@]}" true # It fails here if there's no such thing.
fi

port=${TABMINER_LOAD_PORT:-62075}
out=target/run
rm -rf "$out"
mkdir -p "$out"
node="" new=()
trap 'kill $node "${new[@]}" 2> /dev/null || true' EXIT

say() {
	printf '%s\n' "$*" | tee -a "$out/summary.txt"
}

# build <source directory> <target directory>: the node there, with the dev network.
build() {
	cargo build --release --locked --features dev --bin tabminer \
		--manifest-path "$1/Cargo.toml" --target-dir "$2"
}

# syncs <program> <name>: starts two new nodes, which take all from the node that <name>
# is of.
syncs() {
	local n dir
	for n in 1 2; do
		dir=$out/$2.new-$n
		mkdir -p "$dir"
		"$1" "${options[@]/--debug-fill-outputs/--debug-genesis-outputs}" \
			--max-outbound-peers 1 --peer "127.0.0.1:$port" \
			--listener "127.0.0.1:$((port - 10 - n))" --data-dir "$dir" \
			< /dev/null > "$out/$2.new-$n.out" 2>&1 &
		new+=($!)
	done
}

# tip <log>: the last block a node says that it took.
tip() {
	sed -n 's/^.* Took block \([0-9]* [0-9a-f]*\) .*/\1/p' "$1" | tail -n 1
}

# synced <name>: whether the node <name> undid as many blocks as it was to, and the new
# ones come to its tip: in a minute, now that nothing else goes on.
synced() {
	local n at dir result=0
	if ! grep -q "Undid $reorg blocks" "$out/$1.node/main.log"; then
		echo "FAILED: the node didn't undo $reorg blocks."
		result=1
	fi
	at=$(tip "$out/$1.node/main.log")
	for n in 1 2; do
		dir=$out/$1.new-$n
		for _ in {1..60}; do
			[ "$(tip "$dir/main.log")" != "$at" ] || break
			sleep 1
		done
		if [ "$(tip "$dir/main.log")" = "$at" ]; then
			echo "New node $n took the state at block" \
				"$(sed -n 's/^.* Took the state at \([0-9]*\) .*/\1/p' "$dir/main.log" |
					paste -sd ,), and came to the same tip."
		else
			echo "FAILED: new node $n is at block $(tip "$dir/main.log"), not at $at."
			result=1
		fi
		kill "${new[n - 1]}" 2> /dev/null || true
		wait "${new[n - 1]}" || true
		mv "$dir/main.log" "$out/$1.new-$n.main.log"
		rm -rf "$dir"
	done
	new=()
	return "$result"
}

# play <program> <name>: sends the log to a new node of that program. Its report,
# numbers and the node's log are named so. Fails if replay does.
play() {
	local dir=$out/$2.node result=0
	mkdir -p "$dir"
	"${within[@]}" "$1" "${options[@]}" --listener "127.0.0.1:$port" --data-dir "$dir" \
		< /dev/null > "$out/$2.out" 2>&1 &
	node=$!
	until grep -qs "ready!" "$dir/main.log"; do
		if ! kill -0 "$node" 2> /dev/null; then
			node=""
			say "$2: the node didn't start: $(tail -n 3 "$out/$2.out")"
			return 1
		fi
		sleep 0.1
	done
	[ -z "$reorg" ] || syncs "$1" "$2"
	target/release/replay "${limits[@]}" --save "$out/$2.numbers" \
		"127.0.0.1:$port" "$log" > "$out/$2.txt" || result=$?
	if ! kill -0 "$node" 2> /dev/null; then
		echo "FAILED: the node stopped by itself." >> "$out/$2.txt"
		result=1
	fi
	[ -z "$reorg" ] || synced "$2" >> "$out/$2.txt" || result=1
	kill "$node" 2> /dev/null || true
	wait "$node" || true
	node=""
	mv "$dir/main.log" "$out/$2.main.log"
	rm -rf "$dir"
	say "== $2"
	say "$(cat "$out/$2.txt")"
	say ""
	return "$result"
}

cargo build --release --locked
build ../.. target/node
today=target/node/release/tabminer

log=$out/$scenario.log
[ -z "${TABMINER_LOAD_THREADS:-}" ] || has+=(--threads "$TABMINER_LOAD_THREADS")
target/release/make "$scenario" "${has[@]}" --for "$length" \
	--signatures target/signatures "$log"
# What the node is started with is the log's first line: "# tabminer --network ..."
read -r _ _ first < "$log"
read -ra options <<< "$first"
[ -z "$hostile" ] || options+=("${hostile_options[@]}")
if [ -n "$reorg" ]; then
	# How far apart sync points are, so that the new nodes have one to take the state at. A
	# node that's two of those behind takes a state, and not the blocks. So two are a
	# little more than the chain that's gone over to, after which the node has the first
	# two blocks only: or it would take one, and the log's hosts have none to give. The new
	# nodes then begin with the third block that comes after that.
	options+=(--debug-sync-every $(((reorg + (reorg + 1) / 2 + 6) / 2)))
fi

failed=0
if [ -z "$against" ]; then
	play "$today" today || failed=1
	exit "$failed"
fi

# The older node, from its sources alone. (Their times are now, not the commit's:
# or cargo would take what it built of another commit for this one's.)
commit=$(git rev-parse --verify "$against^{commit}")
say "Against $(git log -1 --format='%h, of %cs: %s' "$commit")"
rm -rf target/older
mkdir -p target/older
git -C ../.. archive "$commit" | tar -x -m -C target/older
older=target/older-node/release/tabminer
# In turn, so what else the machine does is as likely to slow either. (How slow
# the older one is doesn't matter here, nor how much it grows. If anything else was wrong
# with it, it has no numbers.)
if grep -qs -- '"--no-proofs"' target/older/src/config.rs; then
	build target/older target/older-node
	play "$older" older-1 || true
else
	say "It's from before --no-proofs."
fi
play "$today" today-1 || failed=1
if [ -s "$out/older-1.numbers" ]; then
	play "$older" older-2 || true
	play "$today" today-2 || failed=1
	target/release/compare "$out"/older-*.numbers -- "$out"/today-*.numbers \
		> "$out/compared.txt" || failed=1
	say "$(cat "$out/compared.txt")"
else
	warning="The older node didn't do all it was asked: nothing was compared."
	say "WARNING: $warning"
	[ -z "${GITHUB_ACTIONS:-}" ] || echo "::warning::$warning"
fi
exit "$failed"
