#!/usr/bin/env bash
# Builds release binaries for the servers the nodes run on, as static
# executables, so they run on any Linux of that architecture, whatever its
# libraries:
#   target/x64/tabminer    amd64 (x86_64-unknown-linux-musl)
#   target/rv64/tabminer   riscv64 (riscv64gc-unknown-linux-musl)
#
# musl rather than glibc: a static glibc binary still needs the server's own
# glibc libraries to look names up (the seeds), and a dynamic one may need a
# newer glibc than the server has. musl's resolver is linked in. (Its slower
# allocator doesn't matter: the node doesn't allocate after startup.)
#
# Needs the two targets, once:
#   rustup target add x86_64-unknown-linux-musl riscv64gc-unknown-linux-musl
# riscv64 is linked with rust-lld, which comes with Rust.
#
# Usage: scripts/portable.sh
set -euo pipefail

cd "$(dirname "$0")/.."

# (output directory, Rust target)
builds=(
	"x64 x86_64-unknown-linux-musl"
	"rv64 riscv64gc-unknown-linux-musl"
)

installed=$(rustup target list --installed)
missing=()
for build in "${builds[@]}"; do
	target=${build#* }
	if ! grep -qx "$target" <<<"$installed"; then
		missing+=("$target")
	fi
done
if [ "${#missing[@]}" -gt 0 ]; then
	echo "portable: missing Rust targets; add them with:" >&2
	echo "  rustup target add ${missing[*]}" >&2
	exit 1
fi

# Static, with musl's own startup files; riscv64 linked with rust-lld (the
# host's cc can't link riscv64).
static="-C target-feature=+crt-static -C link-self-contained=yes"
export CARGO_TARGET_X86_64_UNKNOWN_LINUX_MUSL_RUSTFLAGS="$static"
export CARGO_TARGET_RISCV64GC_UNKNOWN_LINUX_MUSL_RUSTFLAGS="$static"
export CARGO_TARGET_RISCV64GC_UNKNOWN_LINUX_MUSL_LINKER=rust-lld

for build in "${builds[@]}"; do
	dir=${build%% *}
	target=${build#* }
	echo "== $dir ($target)"
	cargo build --release --locked --target "$target"
	mkdir -p "target/$dir"
	cp "target/$target/release/tabminer" "target/$dir/tabminer"
done

echo
for build in "${builds[@]}"; do
	dir=${build%% *}
	bin="target/$dir/tabminer"
	echo "$bin: $(du -h "$bin" | cut -f1)"
	if command -v file >/dev/null 2>&1; then
		echo "  $(file -b "$bin")"
	fi
	if command -v sha256sum >/dev/null 2>&1; then
		echo "  sha256 $(sha256sum "$bin" | cut -d' ' -f1)"
	fi
done
