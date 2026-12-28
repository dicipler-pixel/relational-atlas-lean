# The smallest exchange that reverses the signed fringe statistic

**For the recorded 34-arc table, 5,071 pairwise label exchanges suffice, and 5,070 cannot suffice.** This is a deterministic sensitivity result for one choice of bins, analyzer setting and signed orientation. It makes no estimate of the number of actual experimental errors. The alternative tables are constructed controls.

## Fixed observations and allowed changes

Use the coincidence counts of Henke, Jeng, Sivis and Ropers, [measurement archive](https://doi.org/10.5281/zenodo.22145272), [article](https://doi.org/10.1038/s41567-026-03508-9). The source maps are two uncorrected electron images, selected by photon port. The earlier reader chose a pooled spatial mode at column frequency 55 and row frequency 107 over 1,028 bins. It placed each cell (x,y) in arc

$$j=\left\lfloor 34 ((55x+107y)\bmod 1028)/1028 \right\rfloor.$$

Hold these arcs fixed. Write the original port counts as \(f_j,g_j\), their pooled arc counts as \(s_j=f_j+g_j\), and the two port totals as \(a=135116,\ b=114003\). A replacement first row \(u\) must satisfy \(0\le u_j\le s_j\) in integers and \(\sum_j u_j=a\). The other row is \(s-u\). Each exchange moves one port-1 label from arc i to arc k and returns one port-2 label from arc k to arc i. The two port totals and all 34 pooled arc counts stay fixed. Each exchange changes two labels. There is no need to posit a physical operation on the detectors.

## Exact objective

At the arc midpoints set \(r_j=\exp(-2\pi\mathrm i(j+1/2)/34)\). Write \(F(u)=\sum_j u_jr_j\) and \(P=\sum_j s_jr_j\). Consider the signed unnormalized statistic

$$
J(u)=\operatorname{Im}\{F(u)\overline{(P-F(u))}\}
=\operatorname{Im}\{F(u)\overline P\}
=\sum_j u_j d_j,\qquad
d_j=\sum_k s_k\sin(\pi(k-j)/17).
$$

The dropped term is the real number \(|F(u)|^2\). Dividing by the two positive port totals leaves the sign unchanged. For nonzero J the sign agrees with that of the principal relative angle. This is a signed statistic on the binned table. The finer unbinned spatial coefficient is a different statistic. The reported angle is about +60.89° on the 34 arcs and +60.82° on the full images.

## Sharp lower bound and witness

Construct the descending list \(H\) by repeating each \(d_j\) exactly \(f_j\) times. Construct the ascending list \(L\) by repeating each \(d_j\) exactly \(g_j\) times. For any sequence of at most m exchanges, let \(t=\frac12\sum_j|u_j-f_j|\). The net change removes t units from the first row and places t units back, with \(t\le m\). The removals cannot exceed f at any arc. The additions cannot exceed g. Their largest possible removal sum is bounded above by the first t entries of H, and their smallest possible addition sum is bounded below by the first t entries of L. Therefore, for \(m\le\min(a,b)\),

$$
J(u)\ \ge\ J(f)-\sum_{q=1}^{m}\max(0,H_q-L_q).
$$

The bound applies even if some exchanges undo earlier ones. The certificate gives a lower bound greater than 64,158 for every sequence of at most 5,070 exchanges. The following sequence attains the other sign. Indices begin at zero.

| Port 1 from | Port 1 to | Port 2 moves back | Exchanges |
|---:|---:|---|---:|
| 7 | 24 | 24 → 7 | 3,756 |
| 7 | 23 | 23 → 7 | 895 |
| 6 | 23 | 23 → 6 | 420 |

All four count cells remain nonnegative at each step. The new table has \(J(u)<-4245\). Together these give the exact minimum. The net 5,071 exchanges reassign 10,142 of 249,119 count labels, about 4.07%. This construction is deliberately targeted. It is not a random noise tolerance or a measured rate. Changes in the analyzer, the spatial registration, the mode, or the reference convention are outside the exchange model.

## Rational certificate and replay

Run Python 3 with assertions enabled and supply the existing arcs table and a new output directory.

~~~bash
python3 swap.py /path/to/arcs.csv rebuilt
~~~

The script uses the standard library. It never evaluates a floating-point sign. Machin’s formula \(\pi=16\arctan(1/5)-4\arctan(1/239)\), bounded by 26 alternating terms and the next term, verifies a 24-place lower decimal p for π. Reduce each sine argument to an integer multiple of π/17 from zero to 16π/17, with a separate exact sign. Replacing π by p costs less than \(10^{-24}\). For the degree-52 Taylor polynomial of sine, the remainder is at most \(4^{53}/53!\). Combined these errors are less than \(1/S\) at \(S=10^{22}\). Flooring the scaled polynomial value adds less than \(1/S\). The integer approximation to \(S d_j\) thus has error at most \(2(a+b)\), and the approximation to \(S J(u)\) has error at most \(2a(a+b)\).

The program verifies strict separation of all coefficient intervals. It finds one explicit witness and checks the universal bound independently using the original row capacities. The file universal.csv gives the simultaneous lower bound at budget 5,070. The file bounds.csv gives sign intervals for the specific tables. Both use the displayed integer denominator. The four coefficient and count checks can be replayed from countertables.csv and exchanges.csv. These calculations are exact rational checks in Python. The Lean identities for fixed margins are separate.
