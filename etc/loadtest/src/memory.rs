//! How much of the machine's memory a node has, as Linux says it: the pages of
//! it that are in memory (resident).

use std::fs;
use std::path::Path;

/// In bytes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Memory {
	/// The most it ever had, from when it was started.
	pub peak: u64,
	/// What it had as the log began, and at its end.
	pub before: u64,
	pub after: u64,
}

/// A process whose memory is looked at.
pub struct Process {
	id: u32,
	before: u64,
}

impl Process {
	/// The one that listens on the UDP port `port` of this machine, if it's one
	/// of this user's, and Linux.
	pub fn at(port: u16) -> Option<Self> {
		let socket = socket(&fs::read_to_string("/proc/net/udp").ok()?, port)?;
		let socket = format!("socket:[{socket}]");
		let has = |id: &u32| {
			let files = fs::read_dir(format!("/proc/{id}/fd")).into_iter().flatten();
			let mut files = files.flatten().map(|file| fs::read_link(file.path()));
			files.any(|file| file.is_ok_and(|file| file == Path::new(&socket)))
		};
		let all = fs::read_dir("/proc").ok()?.flatten();
		let id = all
			.filter_map(|entry| entry.file_name().to_str()?.parse().ok())
			.find(has)?;
		let (before, _) = resident(id)?;
		Some(Self { id, before })
	}

	/// What it has had: none, if it's gone.
	pub fn memory(&self) -> Option<Memory> {
		let (after, peak) = resident(self.id)?;
		Some(Memory {
			peak,
			before: self.before,
			after,
		})
	}
}

/// The number of the socket bound to `port`, of `text`, which is
/// `/proc/net/udp`: a line for each, the second word its address and the tenth
/// that number.
fn socket(text: &str, port: u16) -> Option<u64> {
	text.lines().skip(1).find_map(|line| {
		let mut words = line.split_whitespace();
		let (_, its) = words.nth(1)?.split_once(':')?;
		(u16::from_str_radix(its, 16) == Ok(port)).then_some(())?;
		words.nth(7)?.parse().ok()
	})
}

/// How much the process `id` has now, and the most it had.
fn resident(id: u32) -> Option<(u64, u64)> {
	sizes(&fs::read_to_string(format!("/proc/{id}/status")).ok()?)
}

/// The same, of the process's `status`: `VmRSS:     5120 kB`, and `VmHWM`.
fn sizes(status: &str) -> Option<(u64, u64)> {
	let size = |name: &str| {
		let line = status.lines().find_map(|line| line.strip_prefix(name))?;
		let kib: u64 = line.trim().strip_suffix(" kB")?.parse().ok()?;
		Some(kib * 1024)
	};
	Some((size("VmRSS:")?, size("VmHWM:")?))
}

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn what_linux_says_is_read() {
		let text = "\
   sl  local_address rem_address   st tx_queue rx_queue tr tm->when retrnsmt   uid  timeout inode ref pointer drops
 1023: 0100007F:F277 00000000:0000 07 00000000:00000000 00:00000000 00000000  1000        0 4821 2 0000000000000000 17
 1024: 00000000:0035 00000000:0000 07 00000000:00000000 00:00000000 00000000     0        0 77 2 0000000000000000 0
";
		assert_eq!(socket(text, 0xf277), Some(4821));
		assert_eq!(socket(text, 53), Some(77));
		assert_eq!(socket(text, 54), None);
		let status = "Name:\ttabminer\nVmHWM:\t    2048 kB\nVmRSS:\t    1024 kB\nThreads:\t9\n";
		assert_eq!(sizes(status), Some((1 << 20, 2 << 20)));
		assert_eq!(sizes("Name:\ta\n"), None);
	}

	/// This process, by a port of its own: where it can be told at all.
	#[test]
	fn the_process_at_a_port_is_found() {
		let socket = std::net::UdpSocket::bind("127.0.0.1:0").unwrap();
		let port = socket.local_addr().unwrap().port();
		let process = Process::at(port);
		assert_eq!(process.is_some(), Path::new("/proc/net/udp").exists());
		let Some(process) = process else {
			return;
		};
		assert_eq!(process.id, std::process::id());
		// (Other tests take and free memory meanwhile, so how much it grew by
		// isn't known.)
		let held = vec![1u8; 64 << 20];
		let memory = process.memory().unwrap();
		assert!(std::hint::black_box(&held).iter().all(|&byte| byte == 1));
		assert!(memory.after >= 64 << 20, "{memory:?}");
		assert!(memory.peak >= memory.after, "{memory:?}");
	}
}
