---
title: "Labelled determinant responses"
subtitle: "Reconstruction, optimal additional information and sharp regular drawings"
author: Jeromie Beasley
date: "28 December 2026 · Working manuscript"
geometry: "margin=1in"
fontsize: 11pt
colorlinks: true
linkcolor: blue
urlcolor: blue
header-includes:
- \usepackage{microtype}
- \setlength{\emergencystretch}{4em}
---

# Abstract

Choose a crossing of a labelled diagram and leave it untouched. Record the determinant before switching, after each other single switch and after each pair avoiding the chosen crossing. A four-valued normalization of those $1+\binom n2$ observations determines the entire natural-valued response on all $2^n$ subsets under the representation laws of §2. The labels stay fixed throughout.

With only the low bit, every attainable record in a presented system has exactly
$$
2^{\,k(A)-\delta(A)},\qquad k(A)=n-\operatorname{rank}_{\mathbb F_2} A-b(A)
$$
distinct tables. Here $b(A)$ counts components including isolated sites. The correction is one precisely when some vector in the binary kernel of $A$ cuts two edges modulo four. Otherwise it is zero. One fixed list of $k(A)-\delta(A)$ additional edge readings away from the chosen site suffices at every start. No shorter fixed-length binary record suffices. Diagonal completion forces $\delta=0$. For every $n\ge3$ we construct a regular $C^1$ plane immersion attaining the maximum $2^{n-3}$ with every crossing assignment realized by an embedded lift.

The six-site octahedral response satisfies the abstract laws without a completion. It has four tables per record, where the uncorrected expression predicts eight. With two disjoint copies, the two changes can cancel in the combined reading. The resulting count is 32. We also specify the based geometric Wirtinger presentation and a square Laurent presentation for the abelianized fundamental group of the constructed cyclic cover. Knot classification, global move invariance and the formal comparison with singular homology remain separate questions.

# 1. What the observations determine

If two complete tables agree at the measured entries after normalization, do their *unmeasured* entries agree before normalization? The answer depends on how many bits of each measurement survive. A missing edge incident to the omitted site can be recovered by complementing switch sets. A sign difference on an edge is lost when the measurement is reduced modulo two. The residual uncertainty is measured in distinct tables, so different sign vectors producing the same table count once.

The main argument is in §§2–6. Section 4.3 gives a counterexample to removing a hypothesis and §4.4 gives the corrected abstract count. Sections 7–10 separate local transfer laws, global geometric assumptions and the cyclic-cover construction. Sections 11–12 retain earlier controls for comparison, with their original limitations. Sections 13–16 identify the formal statements, unresolved questions and replay instructions.

This AI-assisted working revision uses the complete manuscript of 27 December and its native Lean sources. It replaces the earlier lens and smoothing argument in the main proof with an independently specified curve. The original text, diagrams and corrections remain available in the frozen edition. The thirteen local comparison targets cover the finite results only. The larger geometric development has separate Lean evidence. Human review, release and external registration remain pending.

# 2. Finite models and normalized readings

## 2.1 Presented determinant responses

Let $\iota$ be a finite set of $n$ sites and $\mathbb F=\mathbb F_2$. A starting sign vector is $x:\iota\to\mathbb F$. For $s\subseteq\iota$, write $\mathbf1_s$ for its indicator and $x+\mathbf1_s$ for the switched vector. A response $D:(\iota\to\mathbb F)\to\mathbb N$ determines

$$
T_x(s)=D(x+\mathbf1_s).
$$

The interlacement matrix is $A:\iota\times\iota\to\mathbb F$. `Response.Presented A D` says that every starting vector satisfies the normalized mirror and mixed-difference laws and that the squared table agrees with the explicit graph bracket. A diagonal completion $p$ satisfying `Cut.Completion A p` is the additional hypothesis for the uncorrected count in §4.1. Section 4.4 removes it by determining the exact period space.

For a positive odd magnitude $D$, the normalized value $q(D)\in\mathbb Z/4$ is

$$
q(D)=
\begin{cases}
(D-1)/4\pmod4,&D\equiv1\pmod4,\\
-(D+1)/4\pmod4,&D\equiv3\pmod4.
\end{cases}
$$

Its low reading is $\bar q(D)=q(D)\pmod2$. Choose an omitted site $r$. The short record consists of readings at

$$
\varnothing,\qquad \{i\}\ (i\ne r),\qquad \{i,j\}\ (i,j\ne r),
$$

hence at $1+n(n-1)/2$ subsets. No switch containing $r$ and no larger switch is observed.

“Unique” below means unique as a function on subsets of the **same labelled site set**. It does not mean unique up to relabelling, mutation, Reidemeister equivalence, or homeomorphism of a complement.

## 2.2 Regular projections and embedded lifts

A `ClassicalProjection` is a one-periodic $C^1$ planar curve with nonzero derivative, a seam away from crossings, at most two visits to any point, and transverse double points. A compatible lift has continuous closed height and is simple on the half-open parameter interval. These hypotheses exclude tangencies, triple points, wild embeddings, and arbitrary continuous maps.

On one fixed such projection, the native Lean declarations `Projection.realize_embedded`, `ClassicalProjection.candidates`, `.count`, `.upper`, and `.physical` identify algebraically compatible tables with tables of embedded lifts obtained by changing height. Section 6 constructs the extremal projection itself.

## 2.3 Exact representation laws

Identify a subset with its bit vector. Write $H(s)=q(T(s))$ for a particular table at a particular start $x$. The code on all natural numbers uses the first case when the residue is $1$ and the second case otherwise, with integer quotients rounded down before negation. Let $A$ be loopless. Require $H(s^c)=H(s)$ and, whenever distinct $i,j$ lie outside $s$, require
$$
H(s+i)+H(s+j)-H(s)-H(s+i+j)=A_{ij}(-1)^{x_i+x_j}\quad\bmod 4.
$$
Here $s+i$ inserts $i$. The left side is symmetric, so $A$ is symmetric. To specify the actual magnitudes, let $\mathcal R(A)$ contain all binary diagonals $d$ for which $A+\operatorname{diag}d$ has trivial kernel. Put
$$
B_A(z)=\sum_{d\in\mathcal R(A)} \mathrm i^{|d\oplus z|},
\qquad T(s)^2=|B_A(x\oplus s)|^2 .
$$
The bars in the exponent denote Hamming weight. The squared norm is the integer sum over ordered pairs of regular diagonals of the real part of the phase difference. This is exactly the state sum in `Bracket.squared`. These conditions constitute a representation at one start. Requiring it at every start for a common $D$ gives a presentation in the sense of `Response.Presented`. This use of *presentation* is separate from a group presentation.

# 3. Recovery from four-valued measurements

**Theorem 1.** Two represented tables on the same labelled finite set with the same short four-valued record at the same root are equal everywhere as natural-valued functions.

*Proof.* Let $c_{ij}$ be the right side of the mixed law. The empty-context mixed differences recover $c_{ij}$ directly when neither site is the root. For each $i\ne r$ put $d_i=H(\{i\})-H(\varnothing)$. Inserting a new $j$ decreases the increment for inserting $i$ by $c_{ij}$. Insert every site other than $i$ and apply mirror symmetry. The last increment is $-d_i$, so
$$
c_{ir}=2d_i-\sum_{j\ne i,r}c_{ij}.
$$
Thus both inputs give the same coefficients throughout. The distinct residues $0,1,-1$ determine adjacency and the XOR of the endpoint signs on every edge. Two possible sign vectors differ by a constant on each connected component. The same difference persists after applying any common switch set.

After ordering vertices by component, regular diagonals factor over the blocks of $A$. Thus $B_A$ factors as a product. Complementing the signs on a block of size $d$ replaces its factor by $\mathrm i^d$ times its complex conjugate. The squared norm stays fixed. Equality of the nonnegative magnitudes follows by taking square roots, including at switches through the root. The native proof exchanges the two state diagonals on precisely the complemented components. No completion or lower size bound is required. $\square$

## 3.1 Minimal word-ambiguity witnesses

Theorem 1 does not say that a table determines a double-occurrence word. Two finite witnesses delimit what can be recovered.

**Computed/Lean witness 2 (least overall ambiguity, $n=3$).** The words

$$
\texttt{aabbcc}\qquad\text{and}\qquad\texttt{aabccb}
$$

have zero interlacement matrix, admit completions, have different visits, and give the same constant-one response. Exhaustive canonical enumeration finds no smaller ambiguous class. The response equality is proved in `Words.lean`. Exhaustive minimality is Python computation, not a Lean enumeration theorem.

**Computed/Lean witness 3 (least non-edgeless ambiguity, $n=5$).** The words

$$
\texttt{aabcdecbed}\qquad\text{and}\qquad\texttt{aabdebcedc}
$$

have the same $K_{2,2}$-plus-isolated-vertex matrix and a common completion, but different visits. Their response values are $\{1,3,5\}$, with four low fibres each containing two full tables, so $k(A)=1$. Enumeration under cyclic rotation, reversal, relabelling, and graph isomorphism finds only edgeless ambiguity below $n=5$. The Lean statement proves equal response at equal oriented signs. It does not assert pointwise equality of Bool-overpass tables when the turn vectors differ.

These witnesses sharpen, rather than contradict, Theorem 1: the theorem reconstructs a table from readings, not the word or knot type that produced it.

# 4. Exact binary fibres and the completion equation

## 4.1 Fibre formula

For $x:\iota\to\mathbb F$, define

$$
(M_Ax)_i=\sum_jA_{ij}x_j,\qquad
(E_Ax)_{ij}=A_{ij}(x_i-x_j).
$$

Then $\rho(A)=\dim\operatorname{im}M_A$, while $\ker E_A$ consists of vectors constant on graph components, so $\dim\ker E_A=b(A)$. Put

$$
k(A)=n-\rho(A)-b(A).
$$

The candidate set $\mathcal C_x$ consists of all full labelled tables from any presented system having the same short low-bit record on these labels. For Theorem 4 assume in addition that the reference system admits a diagonal completion.

**Theorem 4 (exact low-bit fibre).** For a presented reference with a completion and an omitted site,
$$
|\mathcal C_x|=2^{k(A)},\qquad k(A)=n-\rho(A)-b(A),\qquad k(A)\leq\max(0,n-3).
$$

*Proof.* First recover the **entire low record**. Off the root, the singleton increments and the pair differences determine all values by adding one site at a time. The mixed law makes each increment an affine function of the sites already inserted. Complementation then gives all remaining values. The second differences modulo two are just adjacency. Hence every competitor has the same $A$, even if it was initially allowed a different presentation. The bracket formula fixes $D(z)$ for every $z$ once $A$ is known. It remains to count starts up to equality of tables.

Let $h(z)=q(D(z))$ and put $Q(z)=h(z)-h(0)\bmod2$. Applying the row identity of Theorem 1 at the zero start gives $2(h(e_i)-h(0))=\deg(i)\bmod4$. In particular degrees are even. Summing the mixed differences gives
$$
Q(v)=\sum_i\frac{\deg(i)}2v_i+\sum_{i<j}A_{ij}v_i v_j
=\frac{|\partial\operatorname{supp}(v)|}2\pmod2,
$$
where $\partial$ counts edges with exactly one endpoint in the support. Its polar form is $u^TAv$. Thus $v$ preserves the low record at every switch exactly when $Av=0$ and $Q(v)=0$.

For a completion, the latter condition follows from the former. Write $S=\operatorname{supp}(v)$ and let $m_i$ count its neighbours at $i$. All $m_i$ are even. Expanding $\sum_i m_i^2$ modulo four gives
$$
0\equiv\sum_{i\in S}\deg(i)+2\sum_{\{i,j\}\subseteq S}(A^2)_{ij}\pmod4.
$$
For $i\ne j$ completion gives $(A^2)_{ij}=A_{ij}(1+p_i+p_j)$ over the binary field. The $p$ terms vanish in the sum after doubling since each internal degree is even. The displayed expression therefore agrees modulo four with the cut size. Hence $Q(v)=0$.

The full-table periods are exactly the vectors constant on components. Necessity follows by comparing the mixed differences on every edge, and sufficiency follows by blockwise conjugation. The compatible tables are consequently counted by the quotient $\ker M_A/\ker E_A$. Its dimension is $n-\rho(A)-b(A)$. If there is an edge, the corresponding two-site principal minor is invertible and there is at least one component. If there are no edges, the exponent is zero. This proves the bound with natural subtraction for small sizes. $\square$

The native proof splits these steps between the short-record, universal-competitor, cut and finite-count results. The extension in §4.4 isolates exactly what can go wrong in the absence of completion.

## 4.2 Completion is exactly idempotence

**Theorem 5 (standalone Lean).** For every finite $\iota$ and arbitrary binary $A,p$,

$$
\operatorname{Cut.Completion}(A,p)
\iff (A+\operatorname{diag}p)^2=A+\operatorname{diag}p.
$$

Equivalently, $v\mapsto Av+(p\odot v)$ is idempotent. No symmetry or zero-diagonal hypothesis is required.

The expanded completion equation is

$$
\sum_k A_{ik}A_{kj}=A_{ij}+A_{ij}p_j+p_iA_{ij}.
$$

The forward implication substitutes this equation in the square of $A+\operatorname{diag}p$ and uses $u^2=u$ and $u+u=0$ in $\mathbb F_2$. The reverse implication tests operator idempotence on coordinate vectors. `Completion.lean` proves the matrix, `mulVec`, and operator forms. M1's independent `Pass2Completion.lean` proves the expanded operator form and shows that symmetry plus zero diagonal makes completion force even row sums. Both compiled with warnings as errors and standard axioms only. m10's exhaustive $n\le3$ control checked 4,164 arbitrary $(A,p)$ pairs, including nonsymmetric and nonzero-diagonal cases.

Instantiating the equivalence with `Family.hp` gives precisely the STZ diagonal-idempotence hypothesis for every extremal size. This clarifies the algebra. It does not itself construct geometry.

## 4.3 Presented responses without a completion

These are mathematical deductions about the precise definitions in `Knot.Response.Presented` and `Knot.Cut.Completion`. The calculations below do not assert that the new graphs come from classical knot projections. A classical drawing already supplies a completion.

### A family of counterexamples

Let $B$ be any finite simple graph. Replace each vertex $j$ by an independent set of $2a_j$ vertices, with $a_j$ a positive integer. Join every vertex of class $j$ to every vertex of class $k$ exactly when $jk\in E(B)$. Denote the resulting binary adjacency matrix by $A$. If $x$ is a sign vector of length $n=\sum_j2a_j$, let $u_j$ count its ones in class $j$. Write $B[S]$ for the principal submatrix on $S$. Define the integer
$$
L(x)=\sum_{\substack{S\subseteq V(B)\\ B[S]\ {\rm invertible\ over}\ \mathbb F_2}}
(-4)^{|S|/2}\prod_{j\in S}(a_j-u_j),
\qquad D(x)=|L(x)|.
$$
The empty principal matrix contributes $1$.

**Proposition.** Every such pair $A,D$ is Presented. A Completion exists exactly when $B$ is bipartite.

**Proof.** In a bracket state $d$ the surviving diagonals are exactly those for which $A+\operatorname{diag}(d)$ has zero kernel. If two entries of $d$ vanish in the same class, their standard basis sum is in this kernel. Otherwise let $S$ be the set of classes with a single zero. For a binary vector $v$ write $s_j=\sum_{i\in j}v_i$. At vertex $i$ of class $j$ the kernel equation is
$$d_i v_i=(Bs)_j.$$
A class outside $S$ contributes a constant vector on an even number of entries and so $s_j=0$. In a class in $S$ the right side must vanish, and its only free coordinate is the position of the zero in $d$. This gives a bijection from the kernel onto $\ker B[S]$ by restricting $s$ to $S$. In particular survival requires $|S|$ even since $B[S]$ is alternating.

The definition of `Bracket.squared` is the squared modulus of the sum of $\mathrm i^{|d\oplus x|}$ over surviving $d$. Relative to the all-ones diagonal, zeroing position $i$ changes its phase by $-\mathrm i(-1)^{x_i}$. Summing over the choice of one zero in class $j$ therefore contributes $-2\mathrm i(a_j-u_j)$. Multiplying across classes gives the sum $\mathrm i^{n-|x|}L(x)$. Its squared modulus is $D(x)^2$, including every switched context by replacing $x$ with $x\oplus s$.

Since $L(x)\equiv1\bmod4$, $L(x)$ is the signed representative of $D(x)$ that is $1$ modulo four. The normalized reading is $q(D(x))=(L(x)-1)/4\bmod 4$. Terms of degree at least four vanish modulo $16$. Two-element principal submatrices are invertible precisely at edges of $B$, giving
$$
h(x)=\operatorname{code}D(x)=-\sum_{jk\in E(B)}(a_j-u_j)(a_k-u_k)\pmod4.
$$
Complementing $x$ negates every factor, preserving the code. Toggling a bit in class $j$ changes $a_j-u_j$ by $-(-1)^{x_i}$. The mixed difference in the source order is zero within one class and across nonedges. For vertices $i,\ell$ above an edge it is $(-1)^{x_i+x_\ell}$. At a switch context avoiding both, their signs still equal the starting signs. This verifies all fields of `Pairs.Valid` and proves Presented.

Every common-neighbour count is a sum of even class sizes, so $A^2=0$. The Completion equations reduce to $p_i+p_\ell=1$ on each edge. Such a coloring exists exactly when $B$ is bipartite, by lifting a coloring or restricting to one vertex per class. $\square$

For $B=K_3$ and all $a_j=1$ the graph is $K_{2,2,2}$. There are $13$ surviving diagonals. The signed representative and code are
$$
L=-11+8(u+v+w)-4(uv+vw+wu),\qquad
h=1+2(u+v+w)-(uv+vw+wu)\pmod4.
$$
The word $012345103254$ realizes its interlacements as a double-occurrence word. The missing completion excludes a spherical drawing in the paper's model. The response and its counterexample concern the abstract laws. Adding any number of isolated vertices preserves the failure. Their regular diagonals are forced to be one, their phase factors have modulus one and they contribute no edges. This gives counterexamples for every $n\ge6$.

### The six-site proof in Lean

In zero-based order the three opposite pairs are $\{0,1\},\{2,3\},\{4,5\}$. OctahedronDiag enumerates the surviving diagonals. There is one with no zeros and there are $3\cdot2^2$ with a single zero in each of two classes. OctahedronBracket factors the 169 ordered phase pairs into the sum of squares of two integer amplitudes and checks the resulting equality for all 64 starts. The switch identity transfers it to every context. OctahedronCode checks complementation and the mixed law for all distinct tested coordinates. These two parts give `Octahedron.presented`. The edges of the triangle on $0,2,4$ would require three incompatible equations $p_i+p_j=1$. Lean combines presentation and this contradiction in `Octahedron.counterexample`.

## 4.4 The corrected exponent without completion

**Theorem 5a (periods and corrected count, Lean).** In any presented system the low-table periods are exactly the kernel vectors whose cuts have size divisible by four. Every attainable complete low record admits $2^{k(A)-\delta(A)}$ distinct full tables. The same formula holds for the short record at every choice of omitted site. Here $\delta(A)=1$ if a kernel vector cuts two edges modulo four, and $\delta(A)=0$ otherwise.

*Proof.* Put $h_2(x)=\operatorname{code}(D(x))\bmod2$ and $Q(x)=h_2(x)+h_2(0)$. Let $R=\ker A$ be the radical of the polar bilinear form. In characteristic two we must distinguish it from the radical of the quadratic form, which also requires $Q=0$. Write $\delta=\operatorname{rank}(Q|_R)$. The graph is symmetric and loopless by `Universal.symmetric` and `Universal.loopless`, and its degrees are even by `OffRoot.even`. At the all-zero start the source row law says twice the first code increment equals the degree modulo four. Integrating the mixed differences gives
$$
Q(v)=\sum_i(\deg(i)/2)v_i+\sum_{i<j}A_{ij}v_i v_j
      =|\partial\operatorname{supp}(v)|/2\pmod2.
$$
Indeed the cut size is the sum of degrees inside the support minus twice its internal edge count. Polarization gives $Q(u+v)+Q(u)+Q(v)=u^TAv$. Thus $Q|_R$ is linear and $\delta\in\{0,1\}$, a graph invariant.

Two starts $x,y$ have identical translated low tables exactly when $v=x+y$ satisfies $Q(v)+z^TAv=0$ for every $z$. The low-table period space is therefore $P=\ker(Q|_R)$, of dimension $n-\operatorname{rank}A-\delta$. The full-table period space is the space $H$ of vectors constant on each component by `Response.identified_of_presented`. It lies in $P$ and has dimension $b(A)$ including isolates. Every attainable low record therefore has exactly
$$
2^{n-\operatorname{rank}A-b(A)-\delta}
$$
distinct complete tables. With a designated site, `Short.extend`, `Protocol.fits_eq` and `Universal.compatible_eq` apply without a Completion witness. Hence the same count holds with the short record even when competitors vary over arbitrary Presented systems on the given labels.

The matching supplementary bits remain available. The edge-difference map on $P$ has kernel $H$. Off-root edge coordinates separate its image by `OffRoot.edges_zero` since $P\subseteq R$. Select a basis of coordinate functionals on that image and apply `OffRoot.extra_eq`. This fixed list works for every start, with length $\dim(P/H)$, and counting rules out a shorter fixed binary encoding. This claim uses a chosen root and the paper's baseline, singleton and pair observations. On an empty vertex set the complete-record count is one and there is no root to omit. $\square$

The formal calculation avoids division in $\mathbb Z/4$. `Drift.integrate` represents the binary difference by its double in the even subgroup. `Drift.low_iff` derives the exact graph condition. `Drift.rank_form` identifies the rank of the restricted linear functional with the graph test. `Corrected.quotient_compatible` supplies a bijection from the quotient of $P$ by the full periods to the set of tables, including competitors with different presentations. `Corrected.dimension` proves
$$
\dim E_A(P)+\delta(A)=k(A).
$$
In particular natural subtraction cannot conceal a negative dimension. `Corrected.count` and `Corrected.short_count` give the two counts. The upper bound $n-3$ still holds with natural subtraction, and the completed examples in §6 retain equality.

Completion forces $\delta=0$ by `Cut.kernel_cut`. Its converse fails. In the family above, write $s_j=u_j\bmod2$. Then $x\in R$ exactly when $Bs=0$, and on $R$ the linear-in-$s$ term $a^TBs$ vanishes, so
$$Q(x)=\sum_{jk\in E(B)}s_j s_k.$$
For $B=K_3$ the vector with one chosen vertex per class gives $Q=1$. Thus $K_{2,2,2}$ has rank two, one component and $\delta=1$, giving **four** tables per short record. In fact $v=\mathbf1_{\{0,2,4\}}$ selects one vertex from each opposite pair. Each vertex sees two selected neighbours, so $Av=0$. The three selected vertices each have two neighbours outside the support. The cut has size six and its half is odd. The kernel has 16 elements, the period space has eight, and identifying the two blockwise complements leaves four. `Octahedron.actual_fibre` proves the count for every omitted site and start. `Octahedron.four_tables` adds the full-record count, the minimum of two bits and a fixed choice for each omitted site.

![A kernel shift that flips every low reading. The filled vertices select one site per pair. The dashed edges cross the cut. Each grid shows all 64 switches, numbered with site $i$ at bit $i$.](octahedral-cut.png)

For $B=K_4$, $B$ is invertible over $\mathbb F_2$ and $\delta=0$, although triangles obstruct completion. In particular the correction is not an indicator for noncompletability.

### A second way to recognize the correction

Count the zeros and ones among the complete low readings at one start. Their difference is
$$
G=\sum_x(-1)^{h_2(x)}.
$$
Changing the start permutes the summands. Writing the second variable in $G^2$ as $x+v$ gives
$$
G^2=\sum_v(-1)^{Q(v)}\sum_x(-1)^{x^TAv}
=\begin{cases}
2^n|R|&\delta=0,\\
0&\delta=1.
\end{cases}
$$
Indeed, if $Av\ne0$, toggling any coordinate where $Av$ is one pairs opposite terms in the inner sum. On $R$ every inner term is one. A nonzero restriction of $Q$ to $R$ takes both values equally often by translation. Thus the correction is one exactly when the complete low record splits evenly between zeros and ones. This identity concerns the binary readings over starts. The state sum in §4.3 instead ranges over regular diagonals. The balance test does not lower the number of observations assumed in the short-record theorem.

This is the characteristic-two distinction between the quadratic radical and the kernel of the polar form. Existing library results [5] give that distinction, cancellation for products and the binary Gauss-sum criterion in general. The application here identifies those spaces and that sum directly from the determinant readings. The Lean theorem `Balance.delta_iff` proves the zero criterion directly for the actual readings. The finite check in Orbit9 verifies the displayed square identity on each presented representative.

### One bit shared across components

**Proposition 5b (Lean).** Two disjoint octahedra together give 32 tables per record and need exactly five further bits.

*Proof.* Let $J=\operatorname{diag}(A,A)$, where $A$ is the six-site octahedral adjacency. Use the product of the component magnitudes. A diagonal is regular exactly when both restrictions are regular. The state sum factors and the squared norms multiply. For the four possible component values $1,3,5,11$, normalization of the product gives the sum of the codes modulo four. This also follows by multiplying signed lifts $1+4a$ and $1+4b$. Thus the mixed laws hold within each block and cross terms vanish. The DoubleSplit, DoubleBracket and DoubleCode modules prove these assertions for this example.

Number the mask bits from zero. Let $u$ select $0,2,4$ and $v$ select $6,8,10$. Both shifts lie in the kernel. The following entries are for the empty switch set.

| Shift | Cut edges | Magnitude | Code | Low bit |
|:---|---:|---:|---:|---:|
| $0$ | 0 | 121 | 2 | 0 |
| $u$ | 6 | 11 | 1 | 1 |
| $v$ | 6 | 11 | 1 | 1 |
| $u+v$ | 12 | 1 | 0 | 0 |

By Theorem 5a the last shift preserves **every** low reading, while even the starting magnitude changes. The restriction of the single combined functional is nonzero, hence contributes one correction. The binary rank is four and there are two components. The exponent is $12-4-2-1=5$. The result follows by Theorem 5a and the selection argument, as formalized in DoublePresentation and DoubleCount. $\square$

Multiplying the separate counts gives $4\cdot4=16$. That calculation presumes two separately observed low records. Observing their sum loses the distinction between two simultaneous flips and no flip. The independent Disjoint.py check compared the $4{,}096$ starts at all $4{,}096$ switches, finding 169 regular diagonals, 1,024 distinct full tables and 32 low records. It records five separating edges for each root.

## 4.5 Finite boundary and independent check

The first search used parity of perfect matchings to test binary determinants, a subset transform for the diagonal choices and a tensor product of two-by-two Gaussian-integer transforms to evaluate the bracket at every start. A second implementation, G7Audit.cpp, enumerates permutation orbits fixing the last vertex. The free graph on the other vertices extends uniquely to an even graph by joining the last vertex to the odd-degree ones. For each orbit the audit tests every diagonal by binary elimination and literal idempotence, evaluates the four phase counts, checks the code polynomial, and directly groups full tables by the observed short records for every root. The polynomial test is equivalent to the mixed rule at the zero start by summing the affine first differences. At other starts the two toggled bits give its prescribed sign factor. The audit expands orbit multiplicities and matches every discrepancy label against `exceptions.csv`. It found no new discrepancy through eight sites. The `first_delta` columns give the first encoded example encountered, or $-1$ when absent.

| Sites | Even labelled graphs | Completable | Presented | Presented only, $\delta=0$ | Presented only, $\delta=1$ |
|---:|---:|---:|---:|---:|---:|
| 5 | 64 | 37 | 37 | 0 | 0 |
| 6 | 1,024 | 307 | 322 | 0 | 15 |
| 7 | 32,768 | 3,299 | 3,719 | 315 | 105 |
| 8 | 2,097,152 | 52,901 | 77,576 | 19,005 | 5,670 |
| 9 | 268,435,456 | 1,148,704 | 1,945,969 | 668,115 | 129,150 |

For sizes zero through four the two predicates also agree. Minimality at six is a finite computation. The six-site presentation, noncompletion and exact corrected count have Lean proofs independent of the search. The family with arbitrary even class sizes in §4.3 has a mathematical proof.

The last row comes from two further enumerations. Orbit9 builds the free graph by adjoining one vertex at a time to every smaller representative. Deleting a vertex shows this reaches every class. Sorting by degree and minimizing over permutations within equal-degree blocks gives a canonical mask. The number of minimizing permutations equals the automorphism count. Weighting each of 12,346 representatives by $8!/|\operatorname{Aut}|$ recovers all $2^{28}$ even graphs on the nine fixed labels. The test constructs magnitudes by binary elimination and integer phase sums. It compares complete rows and groups them by the measured short record at each possible root. All 140 exceptional classes, weights, correction flags and witness masks are retained.

Cross9 instead visits every free mask by generating permutation orbits with adjacent transpositions. It checks representatives by the matching and subset transform, solves the completion equations by propagation, and verifies the supplied witnesses in their original labels. Both enumerations agree on all exceptional classes and on the totals. Applying the old count indiscriminately would double the answer on 129,150 nine-site graphs. Subtracting a bit whenever completion fails would halve the answer on 668,115 others.

The separate `Expansion.py` test checked 109 even expansions with 56,356 starts, including 28 noncompletable systems. It used binary row reduction for each candidate diagonal and compared the literal Gaussian-integer amplitude to the principal-submatrix expression, including the phase. A negative control matters here. When $B=K_4$ and all $a_j=1$, the baseline is $L(0)=1-4\cdot6+16=-7$. Truncating after the edge term gives $-23$. These have the same quaternary code but different magnitudes. Only the **code** may discard the higher terms.

# 5. Optimal supplementary information

For an off-root edge $\{i,j\}$ with $A_{ij}=1$, `OffRoot.extra` reads one bit from a candidate table: it records whether the signed quaternary mixed difference is negative. On the residual space this equals $(E_Ax)_{ij}$.

**Theorem 6 (optimal off-root supplement, Native Lean).** For a presented reference with a completion and a fixed root, there exists one list of $k(A)$ such edges, independent of the starting vector, whose bits separate the candidate tables within each fibre. For any $\ell$,

$$
\mathcal C_x\hookrightarrow(\mathbb F_2)^\ell
\quad\Longleftrightarrow\quad k(A)\le\ell.
$$

*Proof.* Restrict $E_A$ to $\ker M_A$. Its range has dimension $k(A)$. Edge coordinates separate this residual space even after deleting coordinates incident to $r$: `OffRoot.edges_zero` uses the row identity and symmetry. Completion enters the low-record/dimension argument elsewhere. `Select.choose` selects a basis of separating functionals. Cardinality gives minimality: a set of size $2^{k(A)}$ cannot embed into one of size $2^\ell$ when $\ell<k(A)$. $\square$

For clarity, suppose a residual vector $v$ gives zero on every off-root edge. At a vertex $i$ adjacent to $r$, all neighbours except $r$ have value $v_i$. Since the degree is even and $(Av)_i=0$, the remaining value $v_r$ must be $v_i$ too. The kernel is therefore precisely the blockwise constants, also for the smaller period space in §4.4.

**Corollary 6a (Lean).** For an arbitrary presented system replace $k(A)$ by $k(A)-\delta(A)$ throughout Theorem 6. Restrict to $P$ in place of $\ker M_A$ in its proof. The inclusion $P\subseteq\ker M_A$ keeps the deleted-star argument valid. `Corrected.optimal_selection` puts the choice of list before the quantifier over starts. `Corrected.minimum` gives the converse even for arbitrary fixed-length encodings.

**A failed measurement choice.** At root 0 of the octahedron, edges $(1,2),(1,3)$ fail on starts $0$ and $\mathbf1_{\{4,5\}}$. Both the short low record and those edge readings coincide, while the baseline magnitudes are 11 and 5. Keeping $(1,2)$ and changing $(1,3)$ to $(1,4)$ works at every start. The proofs are `Octahedron.bad_two` and `Octahedron.good_two`. At each root exactly 20 of the 28 unordered pairs work. To see this, let $s$ record the three parities within the opposite pairs. The kernel condition forces the parities to be equal. All three odd gives $Q=1$, leaving just the all-even case for a low period. Such a period is constant within each pair. Modulo global complement the three class constants have two free bits. Two edge observations separate them exactly when they compare two different unordered class pairs. Deleting the root leaves multiplicities $2,2,4$ for the three comparisons. Hence $\binom22+\binom22+\binom42=8$ choices repeat a comparison and fail. The finite audit tests all 168 rooted choices. Across 42 rooted controls, two separation tests agreed on 18,523 choices of the predicted size. Exactly 7,329 worked. The other 11,194 and the edge ordering are retained in the test results.

The general list is existential and noncomputable in the present theorem. The extra readings are full-table observations, not a decoding of the low-bit record. No efficient physical probe, noise model, or robust implementation is claimed.

# 6. Sharpness and regular geometric realization

## 6.1 The finite extremal family

Use $q\ge1$ ordinary sites and two distinguished sites $a,b$, so $n=q+2$. Let $O=o_0\cdots o_{q-1}$ and $O^R$ its reversal. The double-occurrence word is

$$
W_q=
\begin{cases}
a\,b\,O\,b\,a\,O^R,&q\text{ even},\\
a\,b\,O\,a\,b\,O^R,&q\text{ odd}.
\end{cases}
$$

Its graph is $K_{2,q}$ for even $q$ and $K_{1,1,q}$ for odd $q$. In `Knot.Site m`, $q=m+1$, so every $n=m+3\ge3$ occurs.

![The first four extremal interlacement graphs. The picture displays finite graph data. The separate regular realization is proved in §6.2.](../../figures/fig2-extremal-family.png)

**Theorem 7 (finite sharpness, Native Lean).** The spherical rotation-system drawing associated with $W_q$ has

$$
\rho(A)=2,\qquad b(A)=1,\qquad k(A)=q-1=n-3.
$$

Every attainable short low-bit record therefore has $2^{n-3}$ compatible labelled tables, for every starting vector and omitted site.

Each ordinary label alternates with both hubs. Two ordinary labels never alternate because their relative order reverses. The hubs alternate exactly at odd $q$. The two hub rows are equal for even $q$, and their sum is the common ordinary row for odd $q$. In both cases the rank is at most two and an edge gives equality. The graph is connected. Assigning diagonal $1+q\bmod2$ to both hubs and zero to each ordinary site verifies the completion equation by counting common neighbours. `Sharp.rank_two` proves rank two, `Sharp.block_one` proves one component, and `Drawing.family_graph` identifies the visit matrix with `Family.A`. `Family.hp` supplies the diagonal completion. `Knot.sharp`, `Protocol.sharp_short`, and `Drawing.sharp` expose the statement in their respective interfaces.

## 6.2 A regular extremizer for every positive $q$

**Theorem 8 (regular realization).** For every $q\geq1$ there is a regular period-one projection with exactly the visits of $W_q$ and the ordered crossing turns of the finite extremal drawing. The construction works also at $q=1$.

*Proof.* Number the ordinary sites $o_0,\dots,o_{q-1}$ in order of first visit. Write $T=16t$ for raw time on one period. The four graphs $B,C,D,A$ are traversed in that order. At a given abscissa $0\le x\le 3$, their raw times are respectively
$$
x,\quad 7-x,\quad 8+x,\quad 15-x.
$$
Thus $A$ and $C$ run to the left. Put $c_j(u)=\cos(j\pi u)$ and $c=c_1$. Throughout, $y_C=3$. For $0\le x\le1$ put
$$
(y_B,y_D,y_A)=(-3,c_q(x),-c_q(x)).
$$
Let $(L,U)=(A,D)$ if $q$ is even and $(D,A)$ otherwise. For the next two strips set
$$
(y_B,y_L,y_U)=
\begin{cases}
(-2-c(x-1),-2+c(x-1),1) & 1\le x\le2,\\
(-c(x-2),-3,c(x-2)) & 2\le x\le3.
\end{cases}
$$
At the four intervening turns use $T=k+u$, $0\le u\le1$, $d=u(1-u)$ and the following caps.

| $k$ | $x$ | $y$ |
|---|---|---|
| 3 | $3+d$ | $2-c(u)$ |
| 7 | $-d$ | $2+c(u)$ |
| 11 | $3+d$ | $-2+(-1)^q c(u)$ |
| 15 | $-d$ | $-2+c(u)$ |

Extend periodically. Values agree at every endpoint. Each graph endpoint has raw horizontal velocity of magnitude one and zero vertical velocity, and the cap velocities agree there, including at the period seam. Inside a cap the horizontal velocity can vanish only at $u=1/2$, where the vertical velocity has magnitude $\pi$. Hence the period-one curve is a regular $C^1$ map on $\mathbb R$. In Lean, `Plait.lean` checks all endpoint jets and `PlaitSmooth.lean` proves the two-sided derivative and its continuity by gluing adjacent closed sectors.

Cap interiors lie outside $0\le x\le3$. On each side the two caps have opposite height signs, and each has strictly monotone height. Thus every multiple point occurs on the graphs. The $C$ graph is separate from the others. In each of the three strips only the two varying heights can meet. Their common abscissas are, respectively, $x_i=(i+1/2)/q$ for $0\le i<q$, $3/2$, and $5/2$. No endpoint is a crossing. The entire list, including the signs from the actual velocities, follows below. Divide both time entries by $16$ to obtain the visit parameters. In the second-visit column the two alternatives are for even and odd $q$, respectively.

| Site | Point | First raw time | Second raw time | Ordered determinant divided by $512\pi$ |
|---|---|---|---|---|
| $a$ | $(3/2,-2)$ | $3/2$ | $27/2$ or $19/2$ | $(-1)^q$ |
| $b$ | $(5/2,0)$ | $5/2$ | $21/2$ or $25/2$ | $-(-1)^q$ |
| $o_i$ | $(x_i,0)$ | $8+x_i$ | $15-x_i$ | $-q(-1)^i$ |

For example, at $o_i$ the raw velocities are $(1,-q\pi(-1)^i)$ and $(-1,-q\pi(-1)^i)$. Both must be multiplied by $16$ for the period-one parametrization. This gives the factor $512$ and fixes the sign without an orientation ambiguity. All determinants are nonzero. The ordered visit list is $a\,b\,O\,b\,a\,O^R$ for even $q$ and $a\,b\,O\,a\,b\,O^R$ for odd $q$, with $O=o_0\cdots o_{q-1}$. Each parameter is in the open period and occurs once. This proves the seam condition, the exact double-point condition and transversality.

The Lean proofs `Extremal.collisions` and `Extremal.paired` check both directions of this list over real parameters. `Extremal.det_eq` and `Extremal.sign` prove the determinant formula and its sign. In the source rotation, the shade at the first visit is the first visit index modulo two. Adding the bit of the family diagonal gives true exactly at $a$ for even $q$, at $b$ for odd $q$, and at $o_i$ for odd $i$. This matches the positive determinant criterion, independently of any overpass assignment. The ordinary parity statement here always uses zero-based indexing.

To justify the reindexing, assign the listed times to labelled endpoints. Ranking their raw times gives exactly the slots of the word. The slot function is injective and in range, hence bijective by the equal sizes. The actual event pairs are exactly these distinct pairs by both directions of the collision proof. Composing the projection rank with the inverse slot map gives a strictly increasing self-map of a finite linear order, so it is the identity. This is the step from measured times to the exact native visit indices. $\square$

![The explicit period-one projection for three and four ordinary sites. Dots mark the computed double points, with no overpass assignment.](regular-plat.png)

## 6.3 Geometric fibre and embedded switches

**Corollary 9.** For every $q\ge1$, every starting lift and every omitted site of this projection give exactly $2^{q-1}$ compatible tables. Each overpass vector has a closed embedded lift over this same projection, with a smooth periodic height.

*Proof.* The equivalence on sites preserves alternation, so it conjugates adjacency by the coordinate permutation. It transports the image dimension and component equivalence classes, hence the exponent. Apply the fixed-projection counting theorem and the height realization theorem from the original model. The stock physical-switch result realizes each switch set from a starting lift. The combined declaration Extremal.regular_sharpness is quantified over $m=q-1$. It constructs the projection, its site equivalence, ranks and turn vector before quantifying over lifts. In particular the count is nonvacuous. $\square$

## 6.4 Why ordered visits suffice

`Drawing.same_word` has only the hypothesis `g.visits = f.visits`. It proves equality of switched tables without any turn hypothesis on the same labels. The SameWord corollaries extend this to `ClassicalProjection.answers` and table equality. Thus **ordered-visit transport is sufficient for tables and fibres. Matching `orderAt` is unnecessary for those conclusions**.

Theorem 8 achieves the stronger rotation match as well. The two completions produce mirror turn vectors. `Mirror.lean` constructs the mirror finite drawing for every $m$, proves its turn differs at every site, and proves equal switched tables, equal bits, and equal fibre cardinality $2^m$. Thus table/fibre equality does not determine the rotation vector.

STZ Theorem 2 supplies an independent external mathematical existence route from diagonal idempotence. The local PDF was checked, but STZ and the spherical-immersion/chart/seam conversion are not formalized here. The explicit Theorem 8 construction does not depend on that external route.

# 7. Goeritz transfer and unsigned signs

## 7.1 The scalar $K_{ij}$ correction

Let $G$ be symmetric invertible real, let $b_i,b_j$ be column vectors, and let $s_i,s_j\in\{\pm1\}$. Define

$$
\mu=\det G,\qquad
K_{ij}=b_i^TG^{-1}b_j,\qquad
A_{ij}=b_i^T\operatorname{adj}(G)b_j.
$$

Here $K_{ij}$ is a **scalar bilinear form**, not an ordinary entry of the matrix $G^{-1}$. The distinction is necessary: for $G=2I$ and $b_i=b_j=(1,1)^T$, one has $\mu=4$ and $A_{ij}=4$, while $\mu$ times an ordinary inverse entry is $2$. The scalar definition gives $\mu K_{ij}=4$.

Define

$$
G_i=G-2s_i b_i b_i^T,\quad
G_j=G-2s_j b_j b_j^T,\quad
G_{ij}=G-2s_i b_i b_i^T-2s_j b_j b_j^T,
$$

with determinants $\mu_i,\mu_j,\mu_{ij}$.

**Theorem 10 (signed transfer identity. All-$n$ mathematical).**

$$
\boxed{\mu_i\mu_j-\mu\mu_{ij}=4s_is_jA_{ij}^2.}
$$

*Proof.* The matrix determinant lemma gives

$$
\mu_i=\mu(1-2s_iK_{ii}),\qquad
\mu_j=\mu(1-2s_jK_{jj}),
$$

and

$$
\mu_{ij}=\mu\left((1-2s_iK_{ii})(1-2s_jK_{jj})
-4s_is_jK_{ij}K_{ji}\right).
$$

Symmetry gives $K_{ij}=K_{ji}$, and $A_{ij}=\mu K_{ij}$. Expansion and cancellation leave $4s_is_jA_{ij}^2$. $\square$

## 7.2 Formal certificates in dimension two

Goeritz.lean proves the signed polynomial identity for symmetric two-by-two matrices over any commutative ring, the scalar bridge over fields at nonzero determinant, odd sign uniqueness and even ambiguity. The second independent real matrix certificate is retained with the frozen work. The all-size calculation above remains a mathematical proof.

## 7.3 Odd uniqueness and even ambiguity

For the congruences assume integer entries of $G,b_i,b_j$. Write

$$
D=|\mu|,\quad D_i=|\mu_i|,\quad D_j=|\mu_j|,\quad D_{ij}=|\mu_{ij}|,
$$

and $x=DD_{ij}$, $y=D_iD_j$. The signed identity gives

$$
|x-\varepsilon y|=4A_{ij}^2
$$

for the correct relative sign $\varepsilon\in\{\pm1\}$, with $x\equiv\varepsilon y\pmod4$. If $x,y$ are odd, exactly one sign satisfies the congruence: two signs would imply $2y\equiv0\pmod4$.

For the exact even control take $s_i=s_j=1$ and

$$
G=\begin{pmatrix}4&-2&-1\\-2&4&-1\\-1&-1&4\end{pmatrix},
\quad b_i=(1,-1,0)^T,\quad b_j=(1,0,-1)^T,
$$

the values are

$$
(\mu,\mu_i,\mu_j,\mu_{ij})=(36,12,6,-2),\qquad A_{ij}=6.
$$

The signed left side is $144$, but $x=y=72$. Both signs pass modulo four: $+1$ incorrectly gives zero and $-1$ gives $144$. The odd control has determinants $(3,-1,-1,-1)$, $A_{ij}=1$, and unique sign $-1$.

![Exact even and odd Goeritz controls.](../../figures/fig3-goeritz-control.png)

The even control rules out universal recovery by this congruence alone. A conservative implementation can flag even or singular inputs for a separate signed calculation. Some particular even inputs may still be resolvable using other data.

# 8. Reidemeister III: from predicates to local geometry

## 8.1 Preserved sign and slot boundaries

The original physical tag omitted over-strand reversal. Exact controls retain 48/96 ordered-pair complement failures and 384/768 designated tangent-sign failures. The patched `crossing_swap` repairs the encoded identity. `SwitchGeometry.physical_sign` remains conditional on nonzero tangent cross product and an explicit ordered-reference equation. It does not generate a common reference from geometry.

The six strict-height masks are

$$
000,001,011,100,110,111;
$$

the cyclic masks $010,101$ cannot occur at one triple instant. A noncanonical label-only slot rule has 1,728/3,456 mismatches, against 0/192 for the canonical finite control. These facts constrain any proposed geometric correspondence. They are not erased by the positive constructions below.

The displayed `R3CommonReference` Boolean predicate is always solvable with `mirror=true, slots=rank`, for every reversal and rank function. The earlier 16/48 failure claim was false for that predicate. This result is only Boolean algebra and supplies no geometric common-reference theorem.

![The corrected 48-case replay of the displayed Boolean predicate. This is not a geometric R3 certificate.](../../figures/fig4-r3-equation-grid.png)

## 8.2 Straight-line local correspondence

**Lemma 11 (weighted betweenness).** For lines $y=m_ix+b_i$ with $m_0<m_1<m_2$, write $x_{ij}=(b_i-b_j)/(m_j-m_i)$. Then

$$
x_{02}=\frac{(m_1-m_0)x_{01}+(m_2-m_1)x_{12}}{m_2-m_0}.
$$

The weights are positive, so distinct pairwise intersections satisfy strict betweenness.

**Theorem 12 (straight-line R3 correspondence, Mathematical).** Three oriented affine lines with distinct slopes, distinct constant heights, no triple concurrency, consecutive local visits, and a `Clear` exterior admit slope-rank labels, a side bit, frame reversal bits, and a common reference $t$ for which the physical net is exactly the patched `disk` net.

*Proof.* Label by slope rank. Write the traversal direction as $D_i=(-1)^{r_i}(1,m_i)$. The lemma gives the crossing order and side. Choosing `s.rev i = r_i` makes encoded slots equal the physical first and second visits. For over $i$ and under $j$,

$$
\det(D_i,D_j)=(-1)^{r_i+r_j}(m_j-m_i),
$$

so the negative-determinant bit is $r_i\oplus r_j\oplus[j<i]$, exactly the patched tag with $t=0$ in an orientation-preserving chart. An orientation-reversing chart changes the common $t$. The height order selects the three over/under pairs. $\square$

Exact rational controls checked 500 random configurations and the historical orbit families. This is a genuine geometric correspondence for the stated straight-line class, not a universal curved-disk result.

## 8.3 Named local transverse-triple class

**Theorem 13 (local $C^1/C^2$ transverse-triple correspondence, Mathematical).** Suppose three embedded arcs have distinct heights at a triple projection, pairwise non-collinear tangents, a generic small unfolding with no other local crossings, and nondegenerate first-order intersection ordering. On each sufficiently small side of the triple, the physical net has the straight-line form of Theorem 12 applied to the first-order unfolded affine graphs $y=m_i x+\varepsilon b_i$ in coordinates centred at the triple. At the event itself the tangents are concurrent, so Theorem 12 would not apply there. The two sides have opposite side bits and are related by the encoded `Step`, under the same consecutive-visit and `Clear` hypotheses.

The proof uses the implicit crossing equations: crossing parameters are $O(\varepsilon)$, the tangent-pair matrices are invertible, the leading-order intersection order is that of the unfolded affine graphs, and tangent/height signs persist for small $\varepsilon$. The nondegeneracy hypothesis excludes a vanishing side determinant at first order. This argument covers the cited $C^2$ bump family. It does not cover degenerate triples, arbitrary curved disks, singular/wild projections, or a global exterior.

## 8.4 An explicit analytic fixed-boundary cubic R3 isotopy

m11 supplied a second, fully explicit geometric example. Let $I=[-1/2,1/2]$ and $|c|\le C_0=13/96$. Define

$$
A(x)=(x,-x,2),\qquad
B_c(x)=(x,x^3+c(1-4x^2),1),\qquad
C(x)=(x,x,0).
$$

These are analytic graph embeddings at distinct constant heights. Since $1-4x^2$ vanishes at $x=\pm1/2$, all six endpoints are fixed. The $y$-coordinate of $B_c$ is bounded by $1/8+13/96=25/96<1/2$, so all projections remain in $I^2$.

Projected intersections satisfy

$$
AC:\ x=0,
$$

$$
AB:\ f_c(x)=x^3-4cx^2+x+c=0,
$$

$$
BC:\ g_c(x)=x^3-4cx^2-x+c=0.
$$

For $0<c\le C_0$,

$$
f_c'(x)=3x^2-8cx+1\ge1-8c|x|\ge\frac{11}{24}>0.
$$

Also $f_c(-1/2)=-5/8$ and $f_c(0)=c>0$, so there is exactly one $AB$ root $r<0$. On $[-1/2,0]$, $g_c''=6x-8c<0$ and both endpoint values are positive, so concavity excludes roots. On $[0,1/2]$,

$$
g_c'(x)=3x^2-8cx-1\le3x^2-1\le-\frac14,
$$

while $g_c(0)>0$ and $g_c(1/2)=-3/8$. Thus there is exactly one $BC$ root $s>0$. At $c=C_0$, $r=-1/8$ exactly and $1/8<s<1/4$.

At $c=0$, $f_0=x(x^2+1)$ and $g_0=x(x-1)(x+1)$ have only $x=0$ inside $I$, so there is one triple point with tangent slopes $-1,0,1$. Rotation by $\pi$ sends parameter $c$ to $-c$, preserves heights and transversality, and gives the negative side.

The determinant at $AC$ is $2$. At $AB$ it is $1+3r^2-8cr>0$. At $BC$ it is $q_c(x)=1-3x^2+8cx$. For $c>0$ concavity and positive endpoint values make it positive on $[0,1/2]$. For $c<0$ use $q_{-c}(-x)=q_c(x)$ on the reflected interval. The positive-interval argument alone would fail since $q_{-13/96}(1/2)=-7/24$. Therefore every $c\ne0$ has exactly three transverse double points, and the family is a fixed-boundary smooth R3 isotopy through one ordinary triple event.

With starts $(0,2,4)$, `rev=0`, `t=false`, labels $(A,B,C)=(0,1,2)$, and heights $(2,1,0)$, the exact rows are

| Side | $AB$ | $AC$ | $BC$ |
|---|---|---|---|
| $c>0$, `side=false` | $(0,2,0)$ | $(1,4,0)$ | $(3,5,0)$ |
| $c<0$, `side=true` | $(1,3,0)$ | $(0,5,0)$ | $(2,4,0)$ |

These equal the patched `FSwitch.disk` rows. The existing encoded `valid` theorem supplies local `Step Bool.not` for the empty exterior or any supplied `Clear` abstract exterior. No specific global geometric closure is inferred.

The exact Python controls and core Lean certificate passed. Lean verifies integer homogenizations and finite row arithmetic. The monotonicity, concavity, intermediate-value, and smooth-embedding arguments are mathematical, not project-level real-analysis Lean. An initial claim that the historical bump had a persistent triple was false and is withdrawn: at its center, $A_c(0)=(0,c)$, so for $c\ne0$ only $BC$ crosses there.

## 8.5 Derived reversals and the cyclic first-visit obstruction

The earlier fixed-label failures need a `rev=0` qualifier. For $y=-2x,5x,1$, natural labels with derived frame data

$$
\operatorname{rev}=(1,0,0),\qquad \operatorname{side}=0,\qquad t=1
$$

match the physical rows exactly, with reference crosses $-7,-2,-5$. Thus there is no unqualified fixed-natural-label Frame-level obstruction.

For the cyclic tangent triangle, a separate finite obstruction is real. Among eight fixed-point-free maps on three elements, exactly two are 3-cycles and six have type $2+1$. The `rev=0` `late^side` templates have type $2+1$. Relabelling conjugation preserves type. m3's core Lean certificate proves that no `rev=0` template realizes the 3-cycle after relabelling. Derived frame reversals nevertheless permit a Frame-level match. This reconciles the earlier $0/96$ result with Theorem 12.

## 8.6 Whole tables remain a separate issue

Encoded cyclic-mask determinant changes $1\to5$ and $3\to1$ remain. In the independently replayed braid control, exactly four of 16 subsets differ—values $(3,1),(1,5),(1,5),(3,1)$—and 12 agree. The differing subsets are exactly those whose local switched mask is cyclic. These examples obstruct unrestricted transport. For the precise three-crosscut hypotheses the companion geometry proof gives positive transport on all six strict height orders.

**Common-exterior comparison.** Assume three simple proper arcs in a disk with six distinct endpoints, one transverse meeting per pair, three distinct crossings, consecutive local visits and a clear common exterior. Alternation of endpoints follows by cutting the disk along each arc. Direct the arcs temporarily from a common left boundary interval towards the right, with order $A,B,C$ on entry and the reverse order on exit. For $X=AB$, $Y=AC$, $Z=BC$, the condition $X<_A Y$ says $X$ is above $C$, equivalently $X<_B Z$. The latter says $Z$ is above $A$, equivalently $Y<_C Z$. Thus the two elimination orders are $XYZ$ and $ZYX$. Signs must be transported when an arc orientation is reversed.

Write $S_{i,b}$ for the identity on three coordinates with the following block on positions $i,i+1$,
$$
S_0=\begin{pmatrix}2&-1\\1&0\end{pmatrix},
\qquad S_1=\begin{pmatrix}0&1\\-1&2\end{pmatrix}.
$$
The Fox rule takes incoming under-colour $v$ to $2u-v$ at over-colour $u$. Relative to $A$ over $B$ over $C$, switching $X,Y,Z$ by $x,y,z$ gives boundary operators
$$
S_{1,z}S_{2,y}S_{1,x},\qquad S_{2,x}S_{1,y}S_{2,z}.
$$
Multiplication gives equality except for $010$ and $101$. Each eliminated variable has unit coefficient. Equal boundary operators therefore give identical reduced integral presentations after adding the same exterior relations, hence the same knot determinant. In the companion closed example with external bit $e$, the address is $x+2y+4z+8e$. Addresses 2 and 13 give $(3,1)$, while 5 and 10 give $(1,5)$. The two excluded masks cannot occur at the triple under a single strict height order. The local cubic `Step` example likewise does not prove whole-table invariance for arbitrary exteriors.

# 9. Geometric Wirtinger presentation

**Geometric statement.** Let $C$ be a classical projection as in §2.2, with a compatible lift $k$. For a chosen site $r$ and a basepoint $x$ in the complement, there are coherently based meridians $m_i$ in the outgoing underpass slots. The homomorphism $F(\iota)\to\pi_1(X,x)$ sending the generators to these meridians is onto. Its kernel is exactly the normal closure of the range of the signed crossing relator map for this $r$. Here $X$ is the complement used by the native construction. A crossing-free projection has no such $r$ and gives the infinite cyclic case separately.

At a site let $b$ be the upper generator. The word is $b a b^{-1}d^{-1}$. Take $(a,d)$ to be the incoming and outgoing underpass generators in that order if the turn bit XOR the first-over bit is true, and in reverse order otherwise. The turn bit records a positive determinant in visit order. The XOR records a negative determinant in over/under order. The relator map ranges over all sites. Matrix row deletion is a later operation.

**Construction and proof route.** Choose a common point above the lift. In each slot choose a safe base for a transverse circle and approach from the common upper region. The positive-side descent convention takes the inverse of the positively oriented normal-height circle. The local crossing identities give the homomorphism from the presented group. The geometric generation argument factors complement loops into paths in the upper and lower regions and the elementary crossings between them, proving surjectivity. The reverse map reads crossing labels using the vertical covering constructed from the two sides of each wall. On the meridian after the underpass of $i$, the reading is the generator indexed by $i$. The composition fixes the generators and hence every word. This supplies the left inverse, so the two maps are inverse isomorphisms. The native assembly is in WExact.lean, with the explicit free-word kernel in WKernel.lean and the marked version in WMarked.lean. The full geometric argument uses the underlying path subdivision, local covering and wall lemmas, not a count of relations.

The transport to an arbitrary basepoint uses a single path for all meridians. Independent stems can change the presentation. Normal generation alone would not prove the surjectivity used here. There is no assertion of minimality of the displayed relator set.

## 9.1 Universal-property presentation equivalence

**Theorem 14 (standalone Lean).** If `FreeGroup.lift m` is surjective and its kernel is exactly `Subgroup.normalClosure R`, then there is an explicit multiplicative equivalence

$$
\operatorname{PresentedGroup}(R)\simeq G,
$$

with the expected quotient-word and generator formulas.

*Proof.* Descend the free homomorphism to the quotient. It is surjective. If a quotient word maps to one, its representative lies in the specified normal closure, hence the quotient word is one. The induced isomorphism takes each quotient generator to the specified meridian. $\square$

The marked and unmarked versions of a presentation need a compatibility argument. An existential theorem about some generating family does not identify the particular family used to construct a cover. In `ClassicalProjection.chosen_marked_wirtinger` we take the actual equivalence $P=C.\mathrm{wirtinger}(k,r,x)$. For every site $i$ the image $m_i$ of the corresponding generator equals the inverse of the safe positive-normal circle in its outgoing slot, after the same change of basepoint for all sites. Such points exist in every slot. On free words the lift of $m$ equals $P$ composed with the presentation quotient, as follows by equality on generators. Surjectivity and the normal closure formula for the kernel follow from the quotient and injectivity of $P$. Every $m_i$ has degree $+1$. This pins down the convention used to construct the cyclic cover, without choosing meridians independently at different sites.

The 199 native modules were rebuilt from source. The Lean kernel replayed 3,399 project constants over 57 external roots. The combined replay includes the new comparison with the particular equivalence used in the cover construction. The earlier linter failure in the historical based-presentation client, the arbitrary-stem counterexamples and the difference between conjugate-inverse relators and literal word equality remain recorded.

## 9.2 Agreement of the determinants for every switch

For an arbitrary switch set, choose any deleted site row and column. On the regular fixed projection with a compatible lift, the table entry is the absolute determinant of the reduced Fox matrix. It is also the absolute evaluation at $-1$ of the reduced Alexander determinant and of the determinant of the Laurent Jacobian. For any valid region coloring with opposite values on the two sides of each slot, every allowed deleted face row and column of the Goeritz matrix gives this same absolute minor.

The native proofs use the signed crossing rows, the Dehn comparison, and specialization of the Jacobian. See ClassicalProjection.determinants and all_cofactors. Substitution in the recovery theorem proves from_fox and from_alexander, allowing the observed root and the two deleted matrix indices to be chosen independently. These assertions require actual site indices. The empty case follows separately below.

# 10. Crossing-free and finite Alexander profiles

## 10.1 Zero-site constant-one bridge

**Theorem 15 (zero-site custom profile, Native-model Lean theorem).** In the regular model with `IsEmpty C.Site`, the constructed-cover counts, group-probe profile, and empty-diagram paint profile are all constant one. Each represents $1$ through `Cyclic.trivial_profile`, and the determinant table is the $0\times0$ determinant $1$.

**The zero-site case.** `Knot.Geometry.ClassicalProjection.empty_cover_profile` proves Theorem 15 in the original model. For any compatible lift and complement basepoint, the crossing-free one-generator equivalence gives $G=\pi_1(X,x)\cong\mathbb Z$. Hence $G'$ and its abelianization are trivial. Every equivariant probe is the unique zero homomorphism. A connected cyclic cover is built from the isomorphism, and its based fundamental group identifies with $G'$, so its counts are one for every integer translation and every return path. The empty paint profile is also constant one, and the empty Goeritz determinant gives table value one. All three profiles represent the polynomial $1$. No root site or deleted row is chosen in this case.

## 10.2 Empty ideal counterexample

On an empty site type, the custom `firstIdeal` ranges over an empty pair index, so its generated ideal is $\bot$. The ideal generated by representative $1$ is $\top$. Thus a naive empty-site `cover_ideal = (1)` assertion is false for that definition. This does not contradict the $0\times0$ determinant certificate. Any conventional Fitting-ideal statement must separately fix the presentation and indexing convention.

## 10.3 Exact one- and three-site controls

For the actual one-crossing example, the reduced key is empty, so the reduced Alexander matrix is $0\times0$, determinant $1$, and the specialized count is one for every tested integer/modulus. m13's standalone Lean and 38 numerical controls confirm this finite case.

For the actual three-site `012012` drawing, m5 computed five spherical faces and all nine alternating row/column deletions with normalized polynomial

$$
1-X+X^2.
$$

Exactly two of eight overpass vectors have $|\det(-1)|=3$ and six have value $1$. Fox specialization agrees with the reduced matrix, and 116 `(v,m,unit)` checks of `Move/Matrices.count` against the custom `Paint` definitions fail none. A standalone Lean certificate proves

$$
\det\begin{pmatrix}X&-1\\1-X&X\end{pmatrix}=X^2-X+1,
\qquad \det\begin{pmatrix}-1&-1\\2&-1\end{pmatrix}=3.
$$

These are exact finite controls, not a general diagram theorem.

## 10.4 The deck action and a square Laurent presentation

**The positive-site algebra.** Write $R=\mathbb Z[t,t^{-1}]$, $d:G\to\mathbb Z$ for the degree sending each marked meridian to $1$, and $M=(\ker d)_{\rm ab}$ with $t$ acting by conjugation by $m_c$. Here both $r$, the omitted row, and $c$, the pinned column, are arbitrary sites. The following argument uses an arbitrary group equipped with the stated Wirtinger equivalence. In particular the geometric construction supplies such an equivalence.

1. `Knot.Alex.deckModule` extends an additive automorphism to an action of $R$ using its integer powers in the endomorphism ring. `deckModule_T` computes the action of $t$, and `deck_linear` proves that an additive map commuting with that action is $R$-linear by induction on Laurent polynomials, including negative exponents.
2. `Knot.Alex.laurent_presentation` upgrades the equivariant character theorem to unique linear extension into every $R$-module $N$ in the source universe. The generators are the classes of the reduced meridians $m_i m_c^{-1}$. Their assigned images $x_i$ extend precisely when $x_c=0$ and each signed row satisfies $x_{\rm top}+t x_{\rm left}=x_{\rm right}+t x_{\rm top}$.
3. `Knot.Alex.laurent_rows` transfers the existing scalar row-restoration theorem to arbitrary $N$ by applying it in the commutative trivial square-zero extension $R\oplus N$. Embed coefficients as $(a,0)$ and unknowns as $(0,x)$. Then $(a,0)(0,x)=(0,ax)$, and the second inclusion is injective. The punctured system recovers the omitted row for every pinned assignment, including cases with coincident arcs.
4. `Knot.Alex.laurent_square` proves the Mathlib presentation criterion `IsPresentation` for the row relations `Knot.Alex.squareRelations`. The coefficients are the entries of the original reduced `Wir.alexanderMatrix` mapped by `Polynomial.toLaurent`. Its columns use the original swap of $r$ and $c$. Reinstating the pinned coordinate by zero takes any solution of these rows to the preceding unique extension property, and restriction to the remaining columns is inverse. The presentation therefore concerns the actual abelianized kernel, beyond the finite cardinality tests.

**The constructed cyclic cover.** `ClassicalProjection.geometric_laurent` supplies the connected cover from the marked degree and proves two statements for the same covering map. For every path from the translate by $-1$ of the basepoint back to the basepoint, the count profile represents the diagram polynomial. The actual abelianization of the upstairs fundamental group, with $t$ acting by that translation followed by basepoint transport, admits the square presentation above.

To prove the identification, projection on loops is injective, and its image equals the kernel of the monodromy number. That number equals $d$, so projection gives an isomorphism onto $\ker d$. A projected deck step conjugates by the projected return path. Its degree is $-(-1)=1$, the same as $m_c$, so the two conjugations agree after abelianization. The resulting isomorphism is Laurent linear by `deck_linear`. Transporting the square presentation along its inverse gives the required upstairs presentation. The statement quantifies over every such return path, and the proof makes no assumption about a preselected covering space.

**Remaining comparison.** The module identified here is the abelianized fundamental group of the cover with a specified deck action. A formal natural isomorphism with singular $H_1$ respecting this action, and a formal presentation-independent Fitting-ideal comparison, remain open. For an empty site type there are no ordered pairs of sites. An ideal generated by the range of that empty index set is the zero ideal, whereas the determinant of the empty square matrix is $1$. These conventions cannot be interchanged.

**Control on invertibility.** On the four-site extremizer, a nonunit action by $2$ on $\mathbb Z/4$ satisfies every row except the first ordinary row for a particular pinned assignment. The declaration Extremal.Nonunit.obstruction supplies the witness. In a separate finite check on 56 overpass vectors the valid row tests gave zero misses. The nonunit and reversed-row variants gave 224 and 540 failures, respectively. The test checks the row equations and the sign conventions independently of the homology question.

# 11. Mirror, reversal, Jones ties, and registration data

The next two sections retain the comparison material of the frozen manuscript. All catalogue counts, figures and instrument statements there refer to the earlier finite inputs. The new projection and cover proofs do not use any of these results. The additions concerning the common exterior and the finite isotopy classification use the geometry manuscript at commit db2a3d41. Its detailed instrument study remains a companion text.

## 11.1 Transformation laws and unresolved branches

Planar mirror uses generator-wise inversion and normal-closure transport. Parameter reversal uses the shifted map $g_i\mapsto(g'_{\operatorname{incoming}'(i)})^{-1}$. Naive global inversion fails the repaired figure-eight controls. Height negation needs slot/basepoint conjugators. Failure of a bare assignment is a rewriting diagnostic, not proof that no common conjugate exists.

m14's new `PASS2-MirrorComparison.lean`, independently replayed by m6 and the coordinator, proves for height negation the explicit alternatives

$$
\operatorname{Same}P Q\ \lor\ \operatorname{Same}P Q.\operatorname{reverse},
$$

and the corresponding abelianized meridian equality-or-inverse alternative. It does **not** select the reciprocal/inverse branch or prove deck inversion. Full based-generator, normal-closure, arbitrary-basepoint, and cyclic-cover transports remain open, as does an actual TTTF/Riley `ClassicalProjection` with compatible lift.

## 11.2 Jones cohort and failed discriminators

The exact cohort has 249 words and 12,371 unordered pairs, partitioned into 9,943 immediate splits, 322/722 intermediate classes, and 1,384 persistent pairs as defined by the source pipeline. All 1,384 persistent pairs have equal full Laurent polynomials on all 654,558 allowed common contexts. Direct-state controls and 307 gain switches were also replayed.

Consequently no scalar final-polynomial phase, magnitude, root evaluation, or ordered profile computed only from those compared polynomials can split the persistent pairs. Polynomial equality by itself supplies no isotopy. The companion geometry study gives a separate resolution for all 1,384 persistent pairs. In this finite catalogue the two letters are equal signed generators of index $h$. Either one intervening cyclic interval contains no generator of adjacent index, or only these two letters have absolute index $h$. In the first case commute and cancel the opposite powers after switching. In the second case the two crossings through a spherical collar can be moved by the explicit ambient isotopy of the companion study. Common sign switches at the other rows preserve the hypotheses. The converse classification was checked on these 249 words only. The closure comparison forgets the marked cut, while a reader preserving the seam can distinguish the switch histories.

Independent complex gains can erase a comparison only when both compared values are nonzero. If exactly one is zero, scaling cannot create equality. The alleged `6_3` README sign erratum is retracted: its polynomial and the CSV coefficient map are identical and reciprocal. The previously reported missing `tietze_certificate.py` was a path miss. The archived certificate exists and its abstract replay passes.

## 11.3 Affine reporting corrections

The affine residual CSV has 222 rows, and 220 displayed residual strings fail exact subtraction because the fields were independently rounded. Two symmetric maxima occur:

$$
+0.00026523716576884316925114890279798724
$$

at forward $j=-28,X=0.378$, and its negative at reverse $j=28,X=0.322$. The summary selects the reverse case. Its `maximum_signed_residual_at_root_midpoints` field is therefore a selected-maximum-absolute residual, not the maximum signed residual. Both extrema and the rounding convention must be reported.

# 12. Atlas, mesh, source history, and finite software records

## 12.1 The 34-face mesh: vertex and face actions

The stored object has 58 vertices and 34 directed faces. Exact tuple lookup gives:

- $z:(x,y,z)\mapsto(-x,-y,z)$ has **29 vertex transpositions**, beginning $(1,58)$;
- its induced directed-face action has **17 transpositions**, exactly the README list $(1,19),(2,18),\ldots,(17,34)$, with cyclic shifts allowed;
- central inversion has 29 vertex transpositions and sends every directed face to a reversed directed face.

Thus the older sentence “the documented 17-swap receipt is wrong” conflated index sets. The correct statement is **29 vertex transpositions and 17 directed-face transpositions. The README displays the face action**. The 17 face pairs are not a complete vertex certificate. m8's PASS2 and the coordinator's independent archived-mesh reconstruction agree.

![Source images for the 34-face and nested/offset models. These panels are computational illustrations, not physical-clearance evidence.](../../figures/fig5-source-computations.jpg)

## 12.2 Blind-pair and span-34 finite computations

For $(N,k,u)=(25,5,11)$, the natural full record has 35 rows, $t=-10,\ldots,24$. The historical `geometry_checks.py` covered 27 rows and an older consolidated sentence said 17. Full $H$ equality survives. Ordered rows differ only at $t=2,13$: occupancy $a_t$ changes $2\leftrightarrow1$ while $F_t=-1$ for both rulers.

The eight-mark ruler

$$
R=(0,1,4,9,15,22,32,34)
$$

has all 28 pairwise distances distinct, contains every distance through 15, and first misses 16. Exhaustive computation finds no eight-mark Golomb ruler of span at most 33 and exactly $R$ and its reflection at span 34. Ratio and ordered-gap qualifications are preserved in m7's PASS2. These are finite instrument-specific computations. They give no $h(N)$ bound and no Erdős #30 theorem.

## 12.3 Fixed and variable tree transport

The Two Trees scaled `B5` is five times the real boost, so a length-$L$ word has scale $5^L$. The $+i,+j$ canonical endpoint is

$$
(78/97,30/97,0),
$$

and the $+j,+i$ endpoint is $(30/97,78/97,0)$. Both have radius squared $72/97$. The One Tree display map agrees up to positive scale and proper axis rotation. Only the first two variable-ratio twin prefixes were computed exactly. Fixed ratio-5 transport and two prefixes do not prove a full variable twin-prime path or place that path on the fixed-ratio tree. No browser/WebGL equivalence follows.

The pair-7 reports also preserve the One Tree `ln(a/11)` code-versus-`ln a` prose distinction, missing `BallJoins`, unavailable external half-tick enumeration, and empty historical attempt logs. The internal 27-grid reconstruction gives 44/90 under all-distinctness and 52/90 under same-ranking. It is not the unavailable external 44/90 replay.

## 12.4 Source/package and figure audit

m8's PASS1 inventory contains 630 per-file rows plus 13 tree digests. M16's independently checked inventory has 862 rows. Static declaration inspection found all 291 selected declarations, with namespace/version qualifications. All five draft figures regenerated byte-identically from `make_figures.py`, and Figure-5 source images match their archived hashes.

These are source and artifact checks, not fresh kernel proofs. In m16's `PASS1-AUDIT.json`, 44 of 75 principal declaration `line` fields are one line too small because a whitespace regex consumed the preceding newline. All 75 names exist. Only the line index is defective.

Reversible cuts, visible-split catalogues, and large bank replays remain finite software records on their supplied inputs. They do not certify physical rope clearance or live-browser behavior. m8's new large cuts/blocks replays are excluded from compliant new evidence under the run's resource restriction. The stored historical values are not silently promoted.

# 13. Evidence for this revision

The Palomar candidate compares thirteen statements. The original five concern reconstruction, the completed short fibre, optimal selection, minimum length and finite sharpness. Eight additions cover the one-bit bound, exact period condition, bound by the original cost, corrected short count, selection, minimum, six-site counterexample and its four-table count. The local comparison uses independently elaborated declarations and checks both NanoDa and the Lean kernel. The balance criterion, concrete edge choices, paired example, regular realization, geometric Wirtinger proof and Laurent presentation have separate Lean evidence.

The combined kernel replay checks the 199 native modules together with the extensions. The accompanying module inventory records the source, types and axiom dependencies. The general expansion proposition and the finite minimality search have the status given in §4.5. The independent verifier checks the listed finite statements only. It does not certify a paper or confer registration.

# 14. Corrections and negative results

The frozen correction list in §14 of the 27 December edition is retained in full by reference. This revision changes the status of regular realization, the clean source replay, the empty-site profile, the cover module and the abstract completion question. Its construction of regular extremizers is different from the earlier lens argument. These controls delimit the new results.

- Replacing $n-3$ by $n-4$ already fails at $n=4$. On $K_{2,2}$, reverse only the two hub signs. For a common switch set the possible magnitude pairs are $(1,1),(3,5),(5,3)$. The codes of $3$ and $5$ are $3$ and $1$ and their low bits agree. The baselines differ. The protected comparison inputs were also tested against this altered bound and a statement mismatch was correctly reported.
- Swapping the even and odd second passes, changing a cap sign or reversing the orientation was detected in all twelve small tests. Reversing the ordinary tail is undetectable at one letter. The independent arithmetic check counted 20,286 event pairs and 2,176 jet joins. These controls supplement the analytic proof.
- Presentation need not force completion. On the six-site witness, deleting any one of the 13 regular diagonals corrupts all 64 starts. Reversing the edge sign breaks 24,576 of 30,720 ordered mixed tests. Taking the raw floor before sign normalization breaks 19,200. Holding the starting sign vector fixed when it should change breaks 2,600 of 4,096 squared phase tests. A common phase rotation survives because a squared norm discards it.
- The paired example refutes adding one correction per affected block. Two true edges can fail even at the optimal budget. Even noncompletion by itself cannot decide the one-bit correction. The nonunit action control in §10 shows a separate failure of row restoration.
- The sign, relator, mirror, cyclic-mask, mesh-index and absent-input warnings in §§7–12 still apply. In particular the $6_3$ documentation objection and persistent-triple objection were withdrawn. The earlier line-index discrepancy affects references to lines, not the existence of the declarations.

# 15. Scope and remaining work

The three-crosscut comparison covers a common exterior under the hypotheses of §8.6. General singular disks, curved families outside those hypotheses and a global formal move theorem remain open. So does a full labelled-table transport assertion beyond the classes proved. The visit-only fixed-label theorem and the extremal reindexing theorem do not supply a general arbitrary-label transport API. Singular and wild projections fall outside the regular hypotheses.

The cyclic-cover result specifies the abelianized fundamental group and a deck action. A formal comparison with singular homology and a presentation-independent proof about Fitting ideals still require work. Mirror and reversal branches, the full geometric TTTF example, the complete variable-ratio path and missing raw instrument records remain separate. The companion instrument analysis treats the marked-cut and load experiment with a fixed gain, cut and observer. It resolves a different measurement problem from the rank calculation in §4. Additional history attached to a cut is not an invariant of an unmarked closure.

No physical clearance, priority, arbitrary-isotopy classification or external acceptance follows. The current upstream library review, full final integration and owner release checks are separate from local proof checking.

# 16. Reproducibility

The frozen source is commit 3b7a86cb in the relational-atlas-lean repository. The branch directory work/proofs holds this revision. Use Lean 4.35.0 with Mathlib at revision 56a00585. The corresponding toolchain and full manifest are in native/lean. The project replay builds native sources and extensions in an empty directory and replays them against the external imports. The separate palomar directory records the comparison inputs, amended freeze, allowed axioms, policy versions, executable hashes and failures. Both projects preserve the parent repository toolchain.

The controls directory contains both labelled and orbit-based searches through eight sites. At nine sites the two orbit implementations use the same free-mask order and separate procedures for recovering the orbits. The direct labelled search stores every discrepancy as a size and a bit pattern for the graph on the first $n-1$ vertices in lower-triangular row order, followed by the completion flag and the presentation failure code. Edges to the last vertex are forced by degree parity. A zero failure code means all tests passed. The independent checker consumes these discrepancy records and must exhaust them exactly. Parameter controls, square-matrix tests and invalid-action witnesses remain available there. The accompanying claim ledger separates mathematical proofs, Lean results, finite computations, inherited historical controls and open questions.

# References and source anchors

[1] B. Shtylla, L. Traldi, and L. Zulli, *On the realization of double occurrence words*, arXiv:0709.2933v1, Theorem 2, PDF p. 3. The exact source hash is in the frozen edition. External mathematical realization criterion. Not formalized here. <https://arxiv.org/abs/0709.2933>

[2] A. Khan, *Experimental Mathematics Approach to Gauss Diagrams Realizability*, arXiv:2108.02873, especially §2.2 and Proposition 2. Prior-art context for the algebraic realizability condition. <https://arxiv.org/abs/2108.02873>

[3] J. Hass and T. Nowik, *Invariants of Knot Diagrams*, arXiv:0708.2509, §2. Background for crossing-local smoothing data, not evidence for whole-table invariance. <https://arxiv.org/abs/0708.2509>

[4] Jeromie Beasley, *Labelled determinant responses, geometry and instruments*, [companion working text](https://github.com/dicipler-pixel/relational-atlas-lean/tree/db2a3d41ac8d7274bf97f5f0b926f8afb91f707f/papers/labelled-determinant-responses/work/geometry), §§3–5, 28 December 2026.

[5] Tau Ceti Project, source snapshot aa5dd2c1. See the [quadratic radical and product results](https://github.com/TauCetiProject/TauCeti/blob/aa5dd2c1ea44a2807f18a11e6cd3bf0d4290318c/TauCeti/LinearAlgebra/QuadraticForm/Radical.lean) and [binary Gauss sum](https://github.com/TauCetiProject/TauCeti/blob/aa5dd2c1ea44a2807f18a11e6cd3bf0d4290318c/TauCeti/LinearAlgebra/QuadraticForm/Arf/Basic.lean). The proofs in this project use the pinned Mathlib environment.
