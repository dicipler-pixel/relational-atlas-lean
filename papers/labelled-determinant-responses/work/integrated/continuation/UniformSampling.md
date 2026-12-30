# Uniform sampling of the marked hidden turn

Jeromie Beasley · 30 December 2026 · Working supplement to [§12](../PAPER.md)

For the three explicit lifts in §12 and the principal-increment estimator, the smallest uniform grid has 126 samples if one may choose its starting time. If the grid must work for every starting time the minimum is 132. The placed-sample optimum remains 18, as proved in §12. These are properties of the recorded curves, time parameter and estimator. This note gives a self-contained verification of the two uniform thresholds. It adds no Lean or comparator claim.

## Proof

Time $x$ is measured in cycles, azimuth in turns. Extend $H(v)=10v^3-15v^4+6v^5$ from $[0,1]$ by endpoint constants. Put $j=\lfloor 3x\rfloor$ and use
$$
 L_A=-x,\qquad L_B=-x+2(j+H(18x-6j-4)),\qquad L_C=-5x .
$$
For a step of length $1/N$, reduce the true increment $d$ to $d-\lfloor d+1/2\rfloor$. The target sum for $B$ is five. This is impossible when $N\le 10$ since each summand is strictly below $1/2$. For larger $N$, all increments for $A,C$ are recovered and $d_B\ge-1/N$. Thus no negative wrap can cancel a positive wrap. A single step reaching $1/2$ suffices for failure.

For $11\le N\le17$ a step containing a ramp peak covers at least one half of the ramp since the step is longer than the entire ramp. Its increment is at least $1-1/N$. For $N\ge18$ a step meets at most one ramp interior. The density $H'(v)=30v^2(1-v)^2$ is symmetric and increases up to its peak. Sliding any fixed interval toward the peak increases its integral weakly, by comparing the density values at its endpoints. For intervals containing the peak, the least mass is attained when the peak lies at an endpoint. The largest mass over all placements occurs for a centred step. The resulting increments are
$$
 E_N=2H(1/2+18/N)-1-1/N,\quad
 M_N=2[H(1/2+9/N)-H(1/2-9/N)]-1/N .
$$
Every grid has a step containing a peak. The exact finite comparisons below give $E_N>1/2$ through 125. At 126 the grid starting at $1/4$ contains all three peaks $1/4+j/3$ as nodes. Every step then has increment at most $E_{126}=302125/605052<1/2$. For the worst offset one can centre a step on the first peak. This fails through 131. At 132 the maximum is $30766195/61843584<1/2$. The same strict inequality holds at 133. For $N\ge134$ use the global speed bound $66.5$.

## Exact comparisons in standard Python

Run with assertions enabled. The last control distinguishes one quarter of a cycle from one quarter of a step.

```python
from fractions import Fraction as F
from math import floor

def H(v):
    v = min(1, max(0, v))
    return 10*v**3 - 15*v**4 + 6*v**5

def L(x):
    j = floor(3*x)
    return -x + 2*(j + H(18*x - 6*j - 4))

h = F(1, 2)
def E(n):
    return 2*H(h + F(18,n)) - 1 - F(1,n)

def M(n):
    return 2*(H(h + F(9,n)) - H(h - F(9,n))) - F(1,n)

def read(n, start):
    x = [start + F(i,n) for i in range(n+1)]
    d = [L(b)-L(a) for a,b in zip(x, x[1:])]
    return sum(u-floor(u+h) for u in d)

assert all(E(n)>h for n in range(18,126))
assert all(M(n)>h for n in range(18,132))
assert E(126) == F(302125,605052) < h
assert M(132) == F(30766195,61843584) < h
assert M(133)<h
assert read(120,0)==-1
assert [read(126,s) for s in (0,F(1,504),F(1,4))] == [2,2,5]
```
