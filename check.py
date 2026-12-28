"""Compare two finite calculations using exact rational arithmetic."""
import kernel
import enumerate_chain

if not __debug__:
    raise RuntimeError("Enable assertions")

entries = 0
for n in range(1, 5):
    for k in (n, n+1):
        rows = kernel.matrix(n, k)
        entries += enumerate_chain.matrix(n, k, rows)
assert entries == 1420
print(entries, "used-set transition probabilities agree")

traces = 0
for k in range(2, 8):
    for f in range(1, k+1):
        for i in range(1, f+1):
            for j in range(1, f+1):
                enumerate_chain.trace(k, i, f, j)
                traces += 1
assert traces == 335
print(traces, "conditional trace identities agree")

import verify
verify.run()
