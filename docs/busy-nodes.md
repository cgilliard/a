# Busy nodes

A node at home needs none of this: the defaults are for it. This is for whoever runs one
that many others connect to, or that a business relies on: a seed, a mining pool, an
exchange.

## Unread packets (Linux)

A whole block comes in a burst of packets, and the system keeps those the node hasn't read
yet. The node asks for room for 1 MB of them. Many Linux systems allow 212,992 bytes, so
some of a burst may be lost. The node asks for those again, so nothing goes wrong, but
blocks and syncing take longer. (What was measured is in
[protocol](protocol.md#why-the-receive-buffer-is-1-mb).)

To see what the system allows:

```
sysctl net.core.rmem_max
```

If it's less than 1048576, raise it, also for after a reboot:

```
echo 'net.core.rmem_max=1048576' | sudo tee /etc/sysctl.d/99-tabminer.conf
sudo sysctl --system
```

Then start the node again: it asks only as it starts.

To see whether packets are being lost, look at the last column (`drops`) of the node's port
in `/proc/net/udp`. The port is in hexadecimal there: 3737 is `0E99`.

## Memory

A node that doesn't mine needs 512 MB, beside what the system takes. It has what it needs
from the start, some 400 MB on most systems, and takes no more as it gets busy. With room
for 1,024 peers it's some 60 MB more. What the machine has beside that is used by the system
to keep the node's files at hand, which makes a node with a large state quicker.

## Upload

A node sends as much as it's asked for, unless it's given a limit with `--serve-rate`. What
to set it to, and what that costs, is in
[protocol](protocol.md#how-fast).
