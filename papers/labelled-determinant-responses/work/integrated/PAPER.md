---
title: "What a crossing keeps"
subtitle: "Labelled determinant responses, geometric realization and reconstruction from a marked cut"
author: Jeromie Beasley
date: "28 December 2026 · Integrated working edition"
geometry: "left=0.94in,right=0.94in,top=0.98in,bottom=0.98in"
fontsize: 11pt
colorlinks: true
linkcolor: teal
urlcolor: teal
header-includes:
- \usepackage{microtype}
- \usepackage{fancyhdr}
- \usepackage{titlesec}
- \definecolor{ink}{HTML}{16334A}
- \definecolor{sea}{HTML}{006E72}
- \titleformat{\section}{\Large\bfseries\color{ink}}{}{0pt}{}
- \titleformat{\subsection}{\large\bfseries\color{sea}}{}{0pt}{}
- \titleformat{\subsubsection}{\normalsize\bfseries\color{ink}}{}{0pt}{}
- \setlength{\emergencystretch}{4em}
- \setlength{\headheight}{15pt}
- \pagestyle{fancy}
- \fancyhf{}
- \fancyhead[L]{\small\color{sea}WHAT A CROSSING KEEPS}
- \fancyhead[R]{\small\color{ink}Jeromie Beasley}
- \fancyfoot[L]{\footnotesize\color{ink}Labelled determinant responses\enspace / \enspace Working edition}
- \fancyfoot[R]{\thepage}
- \setcounter{tocdepth}{1}
---

\thispagestyle{plain}

# Abstract

Choose a crossing of a labelled diagram and leave it untouched. Record the determinant before switching, after each other single switch and after each pair avoiding the chosen crossing. A four-valued normalization of those $1+\binom n2$ observations determines the entire natural-valued response on all $2^n$ subsets under the representation laws of §2. The labels stay fixed throughout.

With only the low bit, every attainable record in a presented system has exactly
$$
2^{\,k(A)-\delta(A)},\qquad k(A)=n-\operatorname{rank}_{\mathbb F_2} A-b(A)
$$
distinct tables. Here $b(A)$ counts components including isolated sites. The correction is one precisely when some vector in the binary kernel of $A$ cuts two edges modulo four. Otherwise it is zero. One fixed list of $k(A)-\delta(A)$ additional edge readings away from the chosen site suffices at every start. No shorter fixed-length binary record suffices. Diagonal completion forces $\delta=0$. For every $n\ge3$ we construct a regular $C^1$ plane immersion attaining the maximum $2^{n-3}$ with every crossing assignment realized by an embedded lift.

The six-site octahedral response satisfies the abstract laws without a completion. It has four tables per record, where the uncorrected expression predicts eight. With two disjoint copies, the two changes can cancel in the combined reading. The resulting count is 32. We also specify the based geometric Wirtinger presentation and a square Laurent presentation for the abelianized fundamental group of the constructed cyclic cover. Knot classification, global move invariance and the formal comparison with singular homology remain separate questions.

On 249 closed braid words the short record detects exactly 1,384 pairs of crossings that remain interchangeable in every determinant experiment. We prove the criterion for every represented table. For this catalogue we also give isotopies and then separate the two marked histories by a single calibrated Fourier coefficient. When other signs can change independently, only 539 pairs retain this guarantee at the first frequency. We determine the obstruction and give a sharp fixed-frequency bound. A seam, a choice of frame and a change in load each affect which of these conclusions one can draw.

\clearpage
\tableofcontents
\clearpage

# 1. The crossing, the name and the cut

Close a two-strand braid with three negative crossings. Call its rows 1, 2 and 3, starting just after a marked cut. The determinant is 3. Changing either of the first two signs gives 1. Even if row 3 is changed first, the two answers are still the same. In fact the two resulting braids agree as group elements. Yet a probe travelling down the braid meets the exceptional sign in different places. A record that resolves this difference must contain something that the closed determinant table forgets.

This is the ambiguity behind the original nested-shape experiments. A command to change **the top crossing** after rotating a display can act on a different crossing from the one originally selected. To compare two runs we must specify whether we follow the same crossing, the same direction in space, or the same numbered position after a cut. We begin with the first convention. Each crossing gets a permanent label. A response is a function of a subset of those labels, and its values can be read in several ways.

Our first inverse problem is to recover that entire function. Sections 2–6 prove exact reconstruction, calculate the loss from rounding each reading to a single bit and realize the largest loss by regular drawings. Two separate issues arise. A low-bit record can describe many different tables, and even a complete table can have symmetries. We compute both. Sections 7–10 derive the determinant readings from the drawing and its complement and determine what survives a local change of drawing. The Alexander module retains information lost by evaluating at a single point. Its root tests in turn show why even a vanishing net change can conceal two transitions.

Sections 11–12 return to the two rows of the opening example. We keep the closure fixed, recover the precise obstruction to telling two switches apart, then restore a clock and change what is measured. The moving windows, named paths and face readings test whether that clock can actually be recovered from observations. They also supply examples in which taking more readings of the same kind cannot possibly work. Sections 13–16 identify what was proved by hand, what was formalized, what was computed and what remains conjectural.

The theorem numbers of the proof manuscript are retained for comparison with its formal ledger. Further propositions are identified by their statements. The proofs use a single labelled site set unless a bijection is explicitly given. Neither recovery of a labelled function nor separation of two marked records amounts to knot classification. This is an AI-assisted working edition. The local comparison of thirteen finite statements has a narrower scope than the mathematics developed here.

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

## 2.4 Why a plane drawing obeys the laws

Write the two visit times of each label in increasing order in the cut period. A coordinate with nonzero derivative is strictly monotone in a small interval. Compactness therefore excludes coincident points in a uniform neighborhood of the parameter diagonal on the circle. Away from this strip the coincidence set is compact, and the difference map $(u,v)\mapsto C(u)-C(v)$ has invertible derivative at every zero. Its zeros are isolated and hence finite. The hypotheses on multiple visits give two distinct, exclusively owned clock ticks per label. Define $A_{ij}=1$ just when the two letters alternate in this word. The bit $x_i$ is the exclusive-or of the positive tangent determinant in visit order and the first-over flag.

For $n>0$ the connected embedded plane graph has $n$ vertices and $2n$ edges, so on the sphere it has $n+2$ faces. The parity of winding gives a checkerboard shading. At each crossing pair the four half-edges along the two corners of the chosen shade. Set $p_i=0$ if incoming ends are joined to outgoing ends of the other visit and $p_i=1$ if incoming ends are joined together. Complementing the shade gives the other smoothing. Sending the ordered tangent pair by an orientation-preserving linear map to the two coordinate rays, with the second ray reversed for negative turn, gives the following rule. The chosen shade is on the left immediately before the upper visit precisely when $p_i=x_i$ (name that shade zero). Indeed for positive turn the incoming left sector at the first visit pairs incoming with outgoing, and at the second it pairs the incoming ends. Negative turn interchanges them. Thus the edge weight is $s_i=(-1)^{p_i+x_i}$.

**From circles to a projection.** Give the smoothed circles binary potentials, with the initial slot pinned to zero. In traversing the original curve the potential jump $y_i$ is the same at both visits to $i$. Conversely, integrate such jumps along the word. Each occurs twice, so the potential closes. Between the visits the intervening jumps sum to $(Ay)_i$ since double appearances cancel. Equality on the paired ends is exactly $(Ay)_i=p_i y_i$. Hence the space of jumps is $U=\ker M$ for $M=A+\operatorname{diag}p$. The circles are the boundary walks of the chosen faces, including repeated edges where necessary. The other shade gives $\ker(I+M)$. Their dimensions sum to $n+2-2=n$. They intersect trivially, so $M$ is idempotent, zero on $U$ and the identity on $U^\perp$ by symmetry. The reduced signed incidence matrix $B$ with one vertex per chosen circle, one edge between the two sides of each jump and one row removed has binary row space $U$. Its graph is connected since the original traversal visits every slot. Thus $BB^t$ is invertible modulo two, and
$$
B^t(BB^t)^{-1}B=I+M\quad\text{over }\mathbb F_2 .
$$

**From a projection to the bracket.** For $E$ a set of edges write $J$ for its diagonal indicator. The equation $Mv=Jv$ splits $v$ into $(I-J)v\in U$ and $Jv\in U^\perp$. Conversely any such two vectors supported off and on $E$ give a solution. Trivial kernel is therefore equivalent to both injectivity and surjectivity of the restriction $U\to\mathbb F_2^E$, the latter by duality. The regular diagonals are precisely $p+\mathbf1_E$ for these coordinate bases. A set of incidence columns is a basis just when it is a spanning tree. A cycle gives dependence, a disconnected set misses a cut, and a tree has reduced determinant $\pm1$ by leaf removal. In particular all bases have the same size $l$. With $G=B\operatorname{diag}(s)B^t$ the Cauchy–Binet formula now gives
$$
g=\det G=\sum_E\prod_{e\in E}s_e,\qquad
B_A(x)=\mathrm i^{|p+x|+l}g .
$$
Indeed toggling a coordinate of $p+x$ changes its phase by $\mathrm i\,s_e$. The same calculation works at every switched start. The integer $g$ is odd by the binary Gram calculation. Complementing all signs multiplies $g$ by $(-1)^l$.

**The mixed sign.** For any odd signed integer $v$ let $\lambda(v)$ be the unique choice of $\pm v$ equal to $1$ modulo four. This map is multiplicative. Use subscripts for changed signs. With $U_{ij}=b_i^t\operatorname{adj}(G)b_j$ for columns of $B$, rank-one and rank-two determinant expansion (proved in §7) gives
$$
g_i=g-2s_i U_{ii},\qquad
g_i g_j-g g_{ij}=4s_i s_j U_{ij}^2.
$$
Put $a=|g|, b=|g_i|, c=|g_j|, d=|g_{ij}|$. Since $\lambda(v)=1+4q(|v|)$ modulo 16, the mixed reading is $(\lambda(bc)-\lambda(ad))/4$ modulo four. The two signed products have the same residue modulo four, so they require the same normalizing multiplier, congruent to $g_i g_j$ modulo four. By the binary projector above, $U_{ij}\equiv A_{ij}$ for $i\ne j$ and $U_{ii}\equiv 1+p_i$ modulo two. Thus $g_i g_j\equiv(-1)^{p_i+p_j}$ modulo four. An odd square is $1$ modulo four and an even square zero. Combining these facts gives $A_{ij}(-1)^{x_i+x_j}$ exactly as required, also after any changes elsewhere. This proves presentation for the plane model. The zero-site bracket has one empty state of weight one. The interpretation using the complement and matrix minors is established in §§9–10.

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

## 3.2 Exactly which names the table forgets

We can now answer a question about the *whole* function without evaluating its remaining entries. Complete the symmetric matrix $C=(c_{ij})$ of Theorem 1 by putting zero on the diagonal. All comparisons of entries in this matrix are in $\mathbb Z/4$. Keeping only $A$ can lose the distinction between $1$ and $-1$.

**Proposition (permutations and context depth).** For a represented table,
$$
\{\pi:T(\pi s)=T(s)\text{ for every }s\}
 =\{\pi:c_{\pi i,\pi j}=c_{ij}\text{ for every }i,j\}.
$$
In particular, given $i\ne j$, the following are equivalent.

1. $T(S+i)=T(S+j)$ for every $S$ avoiding $i,j$.
2. The same equality holds for the empty set and for each singleton avoiding $i,j$.
3. $c_{ih}=c_{jh}$ for every $h$ other than $i,j$.

*Proof.* Equality of tables forces equality of every empty-context mixed difference. Conversely a permutation preserving the coefficients reindexes the bracket diagonals bijectively and preserves the edge parities. The block conjugation argument of Theorem 1 therefore applies. Now a transposition fixes sets containing both labels and sets containing neither. Its invariance is exactly condition 1. Symmetry of $C$ makes its invariance exactly condition 3. Under condition 2, subtract the two mixed differences with partner $h$. Both the single-switch terms and the two-switch terms cancel. This gives 3, and 1 implies 2. $\square$

Thus a failed interchange has a witness with **at most one** further switch. The criterion includes the cases of adjacent sites and of an empty set of outside labels. It requires neither a diagonal completion nor a passage from determinant equality to isotopy. It also explains how to compute every persistent pair directly from the original $1+\binom n2$ readings, even when one member of the pair was the omitted site. Section 11 checks this prediction against enumeration.

There is a useful diagnostic outside the hypotheses. A function equal to 1 everywhere except on $\{1,3,4\}$, where it equals 3, passes the empty and singleton comparisons for rows 1 and 2, but fails on $\{3,4\}$. The mixed law and bracket are doing real work. A universal depth bound for arbitrary responses would be false.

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

The forward implication substitutes this equation in the square of $A+\operatorname{diag}p$ and uses $u^2=u$ and $u+u=0$ in $\mathbb F_2$. The reverse implication tests operator idempotence on coordinate vectors. `Completion.lean` proves the matrix, `mulVec`, and operator forms. M1's independent `Pass2Completion.lean` proves the expanded operator form and shows that symmetry plus zero diagonal makes completion force even row sums. Both compiled with warnings as errors and standard axioms only. m10's exhaustive $1\le n\le3$ control checked 4,164 arbitrary $(A,p)$ pairs, including nonsymmetric and nonzero-diagonal cases.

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

![A kernel shift that flips every low reading. The filled vertices select one site per pair. The dashed edges cross the cut. Each grid shows all 64 switches, numbered with site $i$ at bit $i$.](figures/octahedral-cut.png)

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

### What one component reading buys back

**Corollary 5c (component baselines, written proof).** Keep the support fixed and suppose the separate factors of the response admit low readings whose shifts on their radicals are the corresponding half-cut parities. This holds, in particular, for the product experiment above. Call a component *active* if its half-cut functional is nonzero on its radical. Let $m$ be their number, and let $K=k(A)$. The pooled reading and any accessible subset sums of the component baselines give a binary matrix $M$ on these $m$ coordinates. Include the all-ones row for the pooled reading. For every attainable enhanced record the number of distinct full tables is
$$
2^{K-\operatorname{rank}_{\mathbb F_2}M}.
$$
Consequently separating every component low record costs exactly $m-1$ further binary readings when $m>0$ and none when $m=0$. This recovers the same partition as separate low readings. It can still leave many full tables per part.

*Proof.* Write $R=\bigoplus_i\ker A_i$ and let $H$ consist of the componentwise constants. Theorem 5a gives a linear map on $R/H$ by recording the active half-cut parities. Its domain has dimension $K$. Each active component has a witness with parity one. Extending by zero gives the corresponding coordinate vector, so the map is onto. For each shift $v_i$ in the component kernel the polar term $z_i^t A_i v_i$ vanishes at every setting $z_i$. Thus the shift in the baseline equals the shift in the entire component low record. Multiplicativity of $\lambda$ from §2.4 gives additivity of the codes modulo four and hence of the low bits for products.

Fix one start giving the desired readings. All other starts compatible with the pooled record differ by shifts in $R$ satisfying its parity equation. Two shifts give the same full table exactly when they differ in $H$, by the signed edge criterion in Theorem 1 and its converse. The enhanced constraints on the quotient are therefore the kernel equations for the composite with $M$. Its rank is the rank of $M$ by surjectivity. This proves the formula. If $m>0$ the pooled parity allows $2^{m-1}$ possible active patterns, all realized. Any $m-1$ active baseline bits determine the last by subtraction, and a shorter binary message cannot distinguish those patterns. $\square$

For one through four octahedral components, the pooled counts are $4,32,256,2048$. Separate low readings leave $4,16,64,256$. With four components the successive counts are $2048,1024,512,256,256$. Direct enumeration checks all attainable outputs of all 16,453 families of distinct nonempty subset rows containing the pooled row across these four sizes. The enhanced measurement requires genuine access to the factors. It cannot be inferred from the pooled value alone.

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

**A failed measurement choice.** The measurement archive includes 11,194 failed choices and 7,329 successes. At root 0 of the octahedron, edges $(1,2),(1,3)$ fail on starts $0$ and $\mathbf1_{\{4,5\}}$. Both the short low record and those edge readings coincide, while the baseline magnitudes are 11 and 5. Keeping $(1,2)$ and changing $(1,3)$ to $(1,4)$ works at every start. The proofs are `Octahedron.bad_two` and `Octahedron.good_two`. At each root exactly 20 of the 28 unordered pairs work. To see this, let $s$ record the three parities within the opposite pairs. The kernel condition forces the parities to be equal. All three odd gives $Q=1$, leaving just the all-even case for a low period. Such a period is constant within each pair. Modulo global complement the three class constants have two free bits. Two edge observations separate them exactly when they compare two different unordered class pairs. Deleting the root leaves multiplicities $2,2,4$ for the three comparisons. Hence $\binom22+\binom22+\binom42=8$ choices repeat a comparison and fail. The finite audit tests all 168 rooted choices. Across 42 rooted controls, two separation tests agreed on 18,523 choices of the predicted size. Exactly 7,329 worked. The other 11,194 and the edge ordering are retained in the test results.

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

![The first four extremal interlacement graphs. The picture displays finite graph data. The separate regular realization is proved in §6.2.](figures/fig2-extremal-family.png)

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

![The explicit period-one projection for three and four ordinary sites. Dots mark the computed double points, with no overpass assignment.](figures/regular-plat.png)

## 6.3 Geometric fibre and embedded switches

**Corollary 9.** For every $q\ge1$, every starting lift and every omitted site of this projection give exactly $2^{q-1}$ compatible tables. Each overpass vector has a closed embedded lift over this same projection, with a smooth periodic height.

*Proof.* The equivalence on sites preserves alternation, so it conjugates adjacency by the coordinate permutation. It transports the image dimension and component equivalence classes, hence the exponent. Apply the fixed-projection counting theorem and the height realization theorem from the original model. The stock physical-switch result realizes each switch set from a starting lift. The combined declaration Extremal.regular_sharpness is quantified over $m=q-1$. It constructs the projection, its site equivalence, ranks and turn vector before quantifying over lifts. In particular the count is nonvacuous. $\square$

## 6.4 Why ordered visits suffice

`Drawing.same_word` has only the hypothesis `g.visits = f.visits`. It proves equality of switched tables without any turn hypothesis on the same labels. The SameWord corollaries extend this to `ClassicalProjection.answers` and table equality. Thus **ordered-visit transport is sufficient for tables and fibres. Matching `orderAt` is unnecessary for those conclusions**.

Theorem 8 achieves the stronger rotation match as well. The two completions produce mirror turn vectors. `Mirror.lean` constructs the mirror finite drawing for every $m$, proves its turn differs at every site, and proves equal switched tables, equal bits, and equal fibre cardinality $2^m$. Thus table/fibre equality does not determine the rotation vector.

STZ Theorem 2 supplies an independent external mathematical existence route from diagonal idempotence. The local PDF was checked, but STZ and the spherical-immersion/chart/seam conversion are not formalized here. The explicit Theorem 8 construction does not depend on that external route.

## Regular projections and what survives a local move

A direct planar construction gives a second check on the extremal family. It also lets us follow what happens to the signed data when an arc moves. A site has two visits $l<r$ in traversal order. A positive turn means that the ordered traversal tangents have positive determinant. The overpass bit specifies which visit lies above. Each switch follows a named pair of strands.

### An explicit smoothing for every extremal word

**Proposition.** For each $q\ge1$ the extremal word has a regular one-periodic $C^1$ realization with the prescribed rotation. We index ordinary letters from zero, as in the source visit function. Write $O=o_0\cdots o_{q-1}$. Use $abObaO^R$ for even $q$ and $abOabO^R$ for odd $q$. The positive turns are exactly $a$ for even $q$, $b$ for odd $q$, and the $o_i$ with odd $i$.

**Proof.** At $q=1$ take the polar curve $(2+\cos 3t)(\cos 2t,\sin 2t)$, $0\le t\le2\pi$. Its positive radius and nonzero angular speed imply regularity. Distinct visits to the same point must differ by $\pi$ modulo $2\pi$. Equality of the radii requires $\cos 3t=0$. The first visits occur at $t=\pi/6+k\pi/3$ for $k=0,1,2$. The ordered tangent determinant is $-24\sin 3t$, giving signs $-,+,-$ for $a,b,o_0$. Rescale the period to one with seam at zero.

For $q\ge2$, use the following vertices with $m=(q-1)/2$, $H=10q$, $a=(m,-H)$, $b=(m,H)$ and $o_i=(i,0)$. Number each edge by the visit it enters, starting with edge 0 entering $a$. Define $T(t)=2\min(t,1-t)$ on $[0,1]$. The two arcs of a lens are $$(i+t,(-1)^{i+1}T(t)/10),\qquad (i+t,(-1)^iT(t)/10).$$ Traverse the first toward the right and the second toward the left. The first $a,b$ edge bulges right and the other bulges left, using $(m\pm2qT(t),-H+2Ht)$ in the direction specified by the word. Connect each ordinary endpoint to both $a$ and $b$ by straight segments.

The lens interiors are separated by their strips and by the sign of their height. With $d(x)=\min(x,q-1-x)$ in the chain strip, the lens heights have magnitude at most $d(x)/5$ and the connector magnitudes equal $Hd(x)/m$. At $x=0,q-1$ only the intended endpoints coincide. At height $y$ the connector offsets from $m$ have magnitude $m(1-|y|/H)$, while the bulge offsets have magnitude $2q(1-|y|/H)$. At lens heights the latter exceed $m$. This excludes all unintended intersections.

Define acute angles $\alpha,\gamma,\phi$ by their tangents $1/5,5,H/m$, in increasing order. Write $U,V$ for the first and second outgoing rays, $u,v$ for the corresponding incoming rays pointed *away* from the vertex. The angles below are modulo $2\pi$. In the last two rows $e=(-1)^i$. $$\begin{array}{c|cccc}
 &U&u&V&v\\ \hline
 a,\ q\ \text{even}&\gamma&\pi-\phi&\phi&\pi-\gamma\\
 a,\ q\ \text{odd}&\gamma&\pi-\phi&\pi-\gamma&\phi\\
 b,\ q\ \text{even}&\pi+\phi&-\gamma&\pi+\gamma&-\phi\\
 b,\ q\ \text{odd}&\pi+\phi&-\gamma&-\phi&\pi+\gamma\\
 o_0&-\alpha&\phi&-\phi&\alpha\\
 o_i,\ 0<i<q-1&-e\alpha&\pi-e\alpha&\pi+e\alpha&e\alpha\\
 o_i,\ i=q-1&\pi+e\phi&\pi-e\alpha&\pi+e\alpha&\pi-e\phi
\end{array}$$ Reading counterclockwise from $U$ gives $U,V,u,v$ for the stated positive turns, $U,v,u,V$ for the negative ones. The layout obtained by replacing $T(t)$ by $\sin(\pi t)$ has the same ordering with $\tan\alpha=\pi/10$ and $\tan\gamma=10/\pi$. Its lens bound follows from $\sin(\pi t)\le\pi\min(t,1-t)$ and its bulge bound from $\sin(\pi t)\ge T(t)$.

As a finite control, the polygon construction passed 744,996 exact segment-pair tests for $2\le q\le64$ with all ray orders correct. Keeping the same side of every lens at $q=3$ fails the rotation check at ordinary indices 1 and 2.

**The disk replacement.** Use the polygonal layout for the construction. Around every crossing and every bend take a disk of radius $R$ meeting only the short radial segments incident there. Such disjoint disks exist by finiteness and the separation just proved. In each disk list the ray angles $\theta_0<\cdots<\theta_{h-1}<\theta_0+2\pi$, where $h=4$ at a crossing and $h=2$ at a bend. Set $\beta_j=\theta_0+2\pi j/h$. Let $S(v)$ equal zero for $v\le0$, $3v^2-2v^3$ on $[0,1]$ and one for $v\ge1$. At radius $r$ replace ray $j$ by the angle $$\beta_j+S(3r/R-1)(\theta_j-\beta_j).$$ Every angular gap, including the last to the first plus $2\pi$, is a convex combination of strictly positive gaps. Distinct branches therefore meet only at the center. The radial derivative has component one along the radius, so each branch is regular. It agrees with the old ray near the boundary and is straight near the center. Each traversal joins opposite rays there. At a crossing the two lines are perpendicular with the required order, while a bend becomes one regular arc. Arclength parametrization and linear rescaling to period one now give a $C^1$ immersion, with seam inside the surviving part of edge 0. Each crossing disk contributes exactly one double point. No other double points or triples occur.

Thus the event-to-letter map is bijective. Its left visits at $a,b,o_i$ are $0,1,i+2$, its right visit at $o_i$ is $2q+3-i$, and its right visits at $a,b$ are $q+2,q+3$ in the order specified by parity. $\square$

**What transports.** For a bijection of labels, rename both visits of each letter and send each switch set to its image. Alternation is preserved, so the matrix is conjugated by a permutation. Rank, component count and the bit budget are unchanged. A prescribed lift exists directly by assigning opposite heights at each pair of visits with disjoint smooth parameter bumps. The only possible coincidences of the space curve project to these pairs and their heights differ. Connectivity is immediate from the word. Over $\mathbb F_2$ all ordinary rows equal $e_a+e_b$. For even $q$ the distinguished rows agree. For odd $q$ their sum is $e_a+e_b$. In either case the rank is two since a distinguished row has a nonzero ordinary coordinate. On the induced presented system, the completion forces $\delta(A)=0$. With $q+2$ sites, rank two and one component the corrected exponent is $q-1$, giving $2^{q-1}$ tables. The disk replacement is an ordinary mathematical proof. The four-strand construction provides another route to existence.

A recut exchanging the two visits at a site toggles both turn and first-visit overpass. Parameter reversal also negates both tangents, preserving their determinant before exchanging visits. Hence the exclusive-or sign is unchanged after consistent relabelling. Planar reflection changes turn alone and height negation changes overpass alone. Each complements the oriented signs globally. The determinant magnitude survives by the mirror law. An ordered record with a specified start can still change. None of these computations chooses a based meridian conjugator or a deck-action branch.

## Resolving multiple visits by changing the view

The extremal construction prescribes a view. A spatial curve raises the inverse question of when an ordinary view exists nearby. Write the curve as $K(t)=(f(t),h(t))$ on $\mathbb R/\mathbb Z$, with $f$ planar and $h$ real. In the slope chart put
$$
 F_w(t)=f(t)+h(t)w,\qquad w\in\mathbb R^2.
$$
This is projection along $(-w,1)$. The ambient shear $(x,z)\mapsto(x+zw,z)$ has inverse obtained by negating $w$. Scaling $w$ continuously from zero gives an ambient isotopy. Thus the variable here is the observation direction.

**Dense views (ordinary proof, historical Lean theorem).** If $K$ is a simple $C^2$ curve with nowhere-zero space velocity, the slopes with a regular projection, clear seam, finitely many transverse double points, distinct crossing heights and no triple points are dense. For a simple $C^1$ curve with $f'$ nowhere zero, good slopes accumulate at zero. The latter assertion requires regularity in the initial plane.

*Proof.* Distinct parameters with coincident projection have unequal heights by simplicity. The slope is therefore
$$
 B(a,b)=\frac{f(a)-f(b)}{h(b)-h(a)}.
$$
On its open domain this map is $C^1$. At $w=B(a,b)$ its two differential columns, multiplied by $h(b)-h(a)$, are $F'_w(a)$ and $-F'_w(b)$. The exceptional slopes with a nontransverse pair lie among its critical values. The equal-dimensional Sard theorem gives a null set. The additional seam slopes $B(0,b)$ form a null set by the one-dimensional image bound, using countably many compact subintervals of the domain. Speeds can vanish only at slopes $-f'(a)/h'(a)$ with $h'(a)\ne0$. This last map is $C^1$ under the $C^2$ assumption, so again the image is null. In the weaker case compactness gives a positive minimum of $\|f'\|$ and finite maximum of $|h'|$. A small ball of slopes already avoids vanishing speeds.

Choose a slope outside these sets as close to the target as desired. Write $F$ for its projection. At each parameter, projection onto a suitably chosen line has a derivative of fixed nonzero sign locally, uniformly for nearby slopes. A finite subcover excludes distinct colliding parameters close to the diagonal of the parameter circle, including across the seam. The remaining collision pairs form a compact set, and each is isolated by invertibility of the differential of $F(a)-F(b)$. Hence they are finite. The implicit function theorem tracks each pair uniquely under small changes of slope. Compactness away from the chosen neighborhoods excludes new pairs. Transversality, height order and every strict inequality among visit times persist.

It remains to separate visits that coincide in a triple. Denote the three velocities by $A,B_1,C$ and heights by $r,u,v$. Tilt by $s d$. For the tracked first and second branches let $\alpha_{12}(s)$ be the first parameter. Differentiating the equation of equal projections and taking a determinant gives
$$
 \alpha_{12}'(0)=\frac{(u-r)[d,B_1]}{[A,B_1]},
 \qquad
 \alpha_{13}'(0)=\frac{(v-r)[d,C]}{[A,C]},
$$
where brackets denote oriented area. Equality of these derivatives requires
$$
 [d,(u-r)[A,C]B_1-(v-r)[A,B_1]C]=0.
$$
The displayed second vector is nonzero because $B_1,C$ are independent and both coefficients are nonzero. Avoid one line per triple, finitely many even at higher multiplicity. Then each difference $\alpha_{12}(s)-\alpha_{13}(s)$ has a simple zero at zero. A common sufficiently small nonzero $s$ separates them all. This proves density in the first case and the stated closure at zero in the second. The historical declarations are $\texttt{KnotPilot.dense\_regular\_projections}$ and $\texttt{Knot.Geometry.Spatial.generic\_C1}$. Neither is a target of the thirteen-statement comparison. $\square$

The proof preserves the order of *strictly separated* endpoints. An old tie can split in either order. In particular, reconstruction is to be applied to the actual resolved view. It cannot use a fictitious fixed order at the singular point.

**Boundary controls.** A twice-traversed planar circle of constant height has coinciding branches in every view. Reparametrize a once-traversed constant-height circle by the angle $2\pi t-\sin(2\pi t)$ and its stationary parameter remains stationary in every view. The simple regular space circle $(\cos 2\pi t,0,\sin 2\pi t)$ has infinitely many double pairs in its edge-on view, even though any slope with nonzero second coordinate gives an ellipse. The projection of $(\sin 2\pi t,\sin 4\pi t,\cos 2\pi t)$ at zero slope puts the seam on the crossing at $t=1/2$.

A tangency illustrates the loss of a unique continuation rule. For $\theta=2\pi t$ take
$$
 K(t)=(\cos\theta,\sin\theta\cos^2\theta,\sin\theta),
 \qquad w=(0,s).
$$
The first and last coordinates alone embed the circle. Equal first coordinates at distinct times in $[0,1)$ force times $t,1-t$ with $0<t<1/2$. Equating the second projected coordinates gives $\cos^2\theta+s=0$. Thus $s=0$ gives one tangent pair, $s>0$ gives none and $-1<s<0$ gives two transverse pairs. At a collision the projected velocity determinant is $16\pi^2\sin^3\theta\cos\theta$. In particular the two sides of this wall cannot be matched bijectively by site labels.

For a fixed regular view, compatible height lifts with identical above-bits admit a useful vertical transport. For heights $h,k$ prescribe $A(F(t))=(k(t)-k(u))/(h(t)-h(u))>0$ at each double point $F(t)=F(u)$. Extend $\log A$ continuously from the finite set to the plane and exponentiate. The values $k(t)-A(F(t))h(t)$ agree on each fibre and hence descend continuously to the compact image by the quotient-map property. Extend this real function to a continuous $B$ on the plane. The map $(x,z)\mapsto(x,A(x)z+B(x))$ carries one lift to the other. Interpolation of $(A,B)$ with $(1,0)$ preserves positive slope and gives continuous inverses. No such argument interchanges the order of two branches over a fixed double point.

A finite polygonal replay tracked 28,464 local events in 1,872 pairs of tilts. Of 576 closed pairs it checked 2,304 polynomial minors. The two cyclic height patterns changed all 1,152 cyclic comparisons in this sample. Controls retained an exceptional direction preserving a triple, an oversized tilt losing an event, coincident or stationary branches, tied heights and endpoint hits. These checks concern the specified finite segments. The near-view argument above is the separate reason for the smooth conclusion.

# 7. Goeritz transfer and unsigned signs

## 7.1 The scalar $K_{ij}$ correction

Let $G$ be symmetric invertible real, let $b_i,b_j$ be column vectors, and let $s_i,s_j\in\{\pm1\}$. Define

$$
\mu=\det G,\qquad
K_{ij}=b_i^TG^{-1}b_j,\qquad
U_{ij}=b_i^T\operatorname{adj}(G)b_j.
$$

Here $K_{ij}$ is a **scalar bilinear form**, not an ordinary entry of the matrix $G^{-1}$. The distinction is necessary: for $G=2I$ and $b_i=b_j=(1,1)^T$, one has $\mu=4$ and $U_{ij}=4$, while $\mu$ times a diagonal entry of the inverse is $2$. The scalar definition gives $\mu K_{ij}=4$.

Define

$$
G_i=G-2s_i b_i b_i^T,\quad
G_j=G-2s_j b_j b_j^T,\quad
G_{ij}=G-2s_i b_i b_i^T-2s_j b_j b_j^T,
$$

with determinants $\mu_i,\mu_j,\mu_{ij}$.

**Theorem 10 (signed transfer identity).**

$$
\boxed{\mu_i\mu_j-\mu\mu_{ij}=4s_is_jU_{ij}^2.}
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

Symmetry gives $K_{ij}=K_{ji}$, and $U_{ij}=\mu K_{ij}$. Expansion and cancellation leave $4s_is_jU_{ij}^2$. $\square$

## 7.2 Formal certificates in dimension two

Goeritz.lean proves the signed polynomial identity for symmetric two-by-two matrices over any commutative ring, the scalar bridge over fields at nonzero determinant, odd sign uniqueness and even ambiguity. The second independent real matrix certificate is retained with the frozen work. The all-size calculation above remains a mathematical proof.

## 7.3 Odd uniqueness and even ambiguity

For the congruences assume integer entries of $G,b_i,b_j$. Write

$$
D=|\mu|,\quad D_i=|\mu_i|,\quad D_j=|\mu_j|,\quad D_{ij}=|\mu_{ij}|,
$$

and $x=DD_{ij}$, $y=D_iD_j$. The signed identity gives

$$
|x-\varepsilon y|=4U_{ij}^2
$$

for the correct relative sign $\varepsilon\in\{\pm1\}$, with $x\equiv\varepsilon y\pmod4$. If $x,y$ are odd, exactly one sign satisfies the congruence: two signs would imply $2y\equiv0\pmod4$.

For the exact even control take $s_i=s_j=1$ and

$$
G=\begin{pmatrix}4&-2&-1\\-2&4&-1\\-1&-1&4\end{pmatrix},
\quad b_i=(1,-1,0)^T,\quad b_j=(1,0,-1)^T,
$$

the values are

$$
(\mu,\mu_i,\mu_j,\mu_{ij})=(36,12,6,-2),\qquad U_{ij}=6.
$$

The signed left side is $144$, but $x=y=72$. Both signs pass modulo four: $+1$ incorrectly gives zero and $-1$ gives $144$. The odd control has determinants $(3,-1,-1,-1)$, $U_{ij}=1$, and unique sign $-1$.

![Exact even and odd Goeritz controls.](figures/fig3-goeritz-control.png)

The even control rules out universal recovery by this congruence alone. A conservative implementation can flag even or singular inputs for a separate signed calculation. Some particular even inputs may still be resolvable using other data.

## When signed Goeritz updates give a quadratic code

A checkerboard incidence sign $\eta_i$ is attached to the two shaded regions at a crossing. With one region removed, the reduced incidence column $v_i$ is a difference of two standard vectors, a single signed vector if one region was deleted, or zero for a loop. The signed Laplacian is $\sum_i\eta_i v_i v_i^T$. A crossing switch reverses this incidence sign. It need not be the oriented writhe sign. This gives a second route to part of the observation law and pinpoints the extra information supplied by a diagram.

**Signed-update lemma (ordinary proof).** Let $G$ be any symmetric integral matrix of odd determinant $a$, and let $v_i$ be integral columns of its size. For $S$ a set of switches put
$$
 g(S)=\det\left(G-2\sum_{i\in S}\eta_i v_i v_i^T\right),
 \qquad \eta_i\in\{1,-1\}.
$$
Then $q(|g(S)|)$ has Boolean degree at most two over $\mathbb Z/4$.

*Proof.* All $g(S)$ are odd by reduction modulo two. If $L=\pm g=1+4k$, then $(1-g^2)/8=-k-2k^2\equiv k\pmod4$, since $k(k+1)$ is even. Thus it suffices to control $g^2$ modulo $32$.

Work in the rationals with odd denominator. Let $H=(v_i^TG^{-1}v_j)_{ij}$ and $U=\operatorname{diag}(\eta_i)$. The identity $\det(I+AB)=\det(I+BA)$ gives
$$
 g(S)=a\,d(S),\qquad d(S)=\det(I-2U_S H_S).
$$
This order of factors corrects two failed derivations. A negative incidence cannot in general be absorbed in a real column of a symmetric outer product. And using $U_SH_SU_S$ cancels both signs on the diagonal. With $G=[1]$, $v_1=1$ and $\eta_1=-1$, the actual updated determinant is $3$, whereas the two-sided signing gives $-1$. The two normalized readings already differ.

Let $e_j$ be the sum of order-$j$ principal minors of $U_SH_S$. Its expansion in the selected-site indicators has degree at most $j$. Squaring the determinant expansion gives
$$
 d^2\equiv 1-4e_1+4e_1^2+8e_2-16(e_3+e_1e_2-e_2^2)\pmod {32}.
$$
Only the parenthesis requires analysis, and only modulo two. Here $U_S$ becomes the identity. Write $x_i$ for the indicators and $h_{ij}$ for the reduced entries of $H$. In the Boolean ring $x_i^2=x_i$, every square equals its base. The coefficient of $x_i x_j x_k$ for three distinct indices in $e_3$ is
$$
 h_{ii}h_{jj}h_{kk}+h_{ii}h_{jk}^2+h_{jj}h_{ik}^2+h_{kk}h_{ij}^2.
$$
The two oriented triangle terms cancel by symmetry. The same cubic coefficient occurs in $e_1e_2$ because the triple diagonal product appears three times. Finally $e_2^2=e_2$ in this ring. Hence every coefficient of degree greater than two in $g^2$ is divisible by $32$. The finite differences of $1-g^2$ are divisible by $8$ coefficient by coefficient. Dividing them by $8$ proves the claim. $\square$

**A failed extension.** Use updates $-2u_iv_i^T$ with
$$
 G=\begin{pmatrix}-3&4\\2&-1\end{pmatrix},\quad
 (u_1,u_2,u_3)=((0,1),(1,1),(-1,0)),\quad
 (v_1,v_2,v_3)=((0,1),(-1,-1),(0,1)).
$$
Read each tuple as a column. In increasing binary mask order the eight determinants are

 $$(-5,1,-25,-23,-9,-3,-33,-31).$$

The codes $(1,0,2,2,2,3,0,0)$ have third mixed coefficient $2$. Generic rank-one updates therefore do not suffice.

### Why the blind count was larger

For an unrestricted quadratic code, suppose all low bits and the four-valued short record are known. Möbius inversion determines the parity of each coefficient. The unobserved coefficients are those of $x_r$ and of $x_rx_i$ for $i\ne r$. Adding $2$ independently to any of them leaves the supplied data fixed, giving exactly $2^n$ quadratic completions. Observing the missing singleton too leaves $2^{n-1}$. These counts are for codes. They do not imply the existence of that many determinant tables. Separate four-site symmetric matrix pairs changed exactly one coefficient at masks $1,3,5,9$ respectively. The four pairs have different starting matrices and do not establish simultaneous realization in one fibre. The row, mirror and representation laws are the additional restrictions that lead to the sharp $n-3$ bound and the graph correction.

The blind test used unreduced Burau blocks $\left(\begin{smallmatrix}1-t&t\\1&0\end{smallmatrix}\right)$ and their inverses. After quotienting by the constant vector it evaluated $\det(I-R(t))/(1+t+\cdots+t^{s-1})$ for $s$ strands. For even $s$ the denominator has a simple zero at $-1$, with derivative $s/2$. A dual-number calculation gives the quotient at this removable singularity. The permutation of the word is unchanged under switches, so requiring one cycle keeps the whole table in the knot case.

| Strands | Length | Coverage | One-cycle words tested | Distinct code tables |
|---:|---:|:---|---:|---:|
| 2 | 3 | exhaustive | 8 | 4 |
| 3 | 4 | exhaustive | 160 | 24 |
| 3 | 6 | exhaustive | 2,688 | 528 |
| 4 | 7 | sampled | 1,199 | 1,058 |
| 5 | 6 | sampled | 991 | 188 |

Within each campaign there were no collisions of distinct code tables on the stated data at any omitted site. The initial log overstated the symmetric controls by a factor of three. It ran 1,000 each at sizes $3,4,5$, or 3,000 total. A second signed campaign used another 3,000. The binary cancellation test covered all $2^{10}$ symmetric matrices of size four. Those tests could pass even with the erroneous two-sided signing in the written proof. The scalar example above tests the exact determinant identity directly. An unreliable medial-graph tracing prototype supplied no census.

## A real-valued route back to the four-valued record

Take the four positive odd values $(a,b,c,d)=(T(\varnothing),T(i),T(j),T(ij))$. Write
$$
\Gamma(a,b)=\frac{b-a}{b+a},\quad
u\oplus v=\frac{u+v}{1+uv},\quad
R_{ij}=\frac{ad-bc}{ad+bc}.
$$
Since $(1+\Gamma)/(1-\Gamma)=b/a$, multiplication of ratios becomes $\oplus$. In particular $R_{ij}=(-\Gamma(a,b))\oplus\Gamma(c,d)$, also with $b,c$ exchanged. This is why a switch that appears flat in isolation can matter after another switch. The operations on the labels commute. Their **relative effects** can still differ.

**Proposition.** The exact rational $R_{ij}$ determines $c_{ij}$. Compute $v=(1-R_{ij})/(1+R_{ij})$ in the rationals with odd denominators, and choose $\lambda(v)=\pm v$ congruent to 1 modulo four. Then
$$
c_{ij}=\frac{\lambda(v)-1}{4}\pmod4.
$$

*Proof.* $v=bc/(ad)$ and $\lambda$ is multiplicative. Expand $\lambda(b)\lambda(c)/(\lambda(a)\lambda(d))$ modulo 16 using $(1+4w)^{-1}=1-4w$ there. The coefficient after subtracting one and dividing by four is precisely the mixed difference. $\square$

For a plane drawing, $R_{ij}=0$ if and only if $U_{ij}=0$. Indeed equal absolute products with opposite signed products would make twice an odd product divisible by four in the identity of §2.4. In contrast, $c_{ij}=0$ only forces $U_{ij}$ even. The positive values $1/2,2/3,7/8$ of $R$ have mixed residues $1,-1,0$ respectively (rows 1,2 of $3_1$, rows 1,2 and 1,3 of $4_1$). A sign or an ordering cannot replace the rational value.

The same formula has a controlled second use. On two adjacent fixed-electron-count entries $i,j$ with successive positive thresholds $A,B$, put $(a,b,c,d)=(A_i,A_j,B_i,B_j)$. Then $R=(m_j-m_i)/(1-m_i m_j)$ with $m_k=\Gamma(A_k,B_k)$. This matches 120 archived edge appearances in the threshold ledger. It is a change of coordinates on the same data. Those readings do not supply a binary interlacement graph, odd determinants or a common physical mechanism. For three positive scalar ratios to describe one cycle it is necessary and sufficient that their product be one, as is seen by setting the first scalar to 1 and propagating the ratios. This is stronger than testing for an acyclic ordering of the three signs. The next section uses a different condition, namely the existence of a single strict height order.

# 8. Reidemeister III: from predicates to local geometry

## 8.1 Preserved sign and slot boundaries

The original physical tag omitted over-strand reversal. Exact controls retain 48/96 ordered-pair complement failures and 384/768 designated tangent-sign failures. The patched `crossing_swap` repairs the encoded identity. `SwitchGeometry.physical_sign` remains conditional on nonzero tangent cross product and an explicit ordered-reference equation. It does not generate a common reference from geometry.

The six strict-height masks are

$$
000,001,011,100,110,111;
$$

the cyclic masks $010,101$ cannot occur at one triple instant. A noncanonical label-only slot rule has 1,728/3,456 mismatches, against 0/192 for the canonical finite control. These facts constrain any proposed geometric correspondence. They are not erased by the positive constructions below.

The displayed `R3CommonReference` Boolean predicate is always solvable with `mirror=true, slots=rank`, for every reversal and rank function. The earlier 16/48 failure claim was false for that predicate. This result is only Boolean algebra and supplies no geometric common-reference theorem.

![The corrected 48-case replay of the displayed Boolean predicate. This is not a geometric R3 certificate.](figures/fig4-r3-equation-grid.png)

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

## Three crosscuts and six transferable height orders

**Disk proposition.** Let three simple regular arcs in an oriented closed disk have distinct endpoints on its boundary and interiors in its interior. Each pair meets once, transversely, with three distinct intersection points. Assume a clear exterior and consecutive local visits along each arc. Then the signed local crossing data have one of the two templates derived below up to a common boundary labelling, traversal reversals and the choice of overpasses. No slope assumption is needed.

**Proof.** A proper arc separates a disk into two sides by the Jordan curve theorem. Each other arc switches sides exactly once, hence the ends of every pair alternate around the boundary. Between the two ends of one arc lie exactly one end of each of the other two. Their order on the complementary boundary interval is forced by their own alternation. A boundary chart therefore places $A,B,C$ from top to bottom on the left and $C,B,A$ from top to bottom on the right. Use a positively oriented chart and temporarily direct each arc from left to right. The positive side of an arc is its local left side, containing the upper boundary interval. For $i<j$ the strand $j$ starts below $i$ and ends above it, so $\det(D_i,D_j)>0$ at their unique crossing.

Write $X=AB$, $Y=AC$, $Z=BC$ and use $<_i$ for order on strand $i$. Then $$X<_A Y\quad\Longleftrightarrow\quad X\text{ lies above }C
 \quad\Longleftrightarrow\quad X<_B Z .$$ Likewise $X<_B Z$ is equivalent to $Z$ lying above $A$, which is equivalent to $Y<_C Z$. Here *above* refers to a component of the cut disk, independently of the actual shape of the arcs. All three comparisons therefore agree. With starts $0,2,4$ the respective pairs of slots for $X,Y,Z$ are $$((0,2),(1,4),(3,5))\qquad\text{or}\qquad
 ((1,3),(0,5),(2,4)).$$ For an arbitrary traversal reverse the slot pair on each reversed strand. For $i$ over $j$, the negative tangent-determinant bit is $r_i\oplus r_j\oplus [j<i]$ where $r_i$ is its reversal bit. A reversed plane chart adds the same bit at all three sites. This proves the correspondence. $\square$

**Boundary response.** In the integral Fox presentation an overpassing colour $u$ and an incoming underpassing colour $v$ give outgoing colour $2u-v$. On two adjacent levels the transfer from top to bottom is $$S_0=\begin{pmatrix}2&-1\\1&0\end{pmatrix},\qquad
 S_1=S_0^{-1}=\begin{pmatrix}0&1\\-1&2\end{pmatrix},$$ where 0 puts the upper input over. Let $S_{i,b}$ act by $S_b$ on levels $i,i+1$ of a triple, with levels numbered from 1. Relative to $A$ over $B$ over $C$, write $x,y,z$ for the switches of $X,Y,Z$. The two orders just proved permit elimination in order $XYZ$ or $ZYX$ respectively, regardless of any horizontal backtracking. Their boundary maps are $$S_{1,z}S_{2,y}S_{1,x},\qquad S_{2,x}S_{1,y}S_{2,z}.$$ For $000$ both send $(u,v,w)$ to $(2u-2v+w,2u-v,u)$. Writing $L=S_{1,0}$ and $R=S_{2,0}$, this is $LRL=RLR$. Taking inverses gives $111$. Multiplication on the left by $L^{-1}$ and on the right by $R^{-1}$ gives $RLR^{-1}=L^{-1}RL$. Interchanging $L,R$ and taking inverses gives all four mixed acyclic cases. Thus both boundary maps agree for exactly the six strict height orders, with failure for the other two witnessed below.

Every local output variable eliminated here has unit coefficient. Keeping the boundary variables gives identical reduced integral presentations after imposing any common exterior relations in these six cases. Consequently the Fox determinant agrees for each such choice, including a common choice of exterior switches. We use the knot determinant convention given by the torsion order of the abelian group presented by the arc generators and Fox relations. Equivalently this is the gcd of minors one below full size of a square corank-one presentation, by Smith reduction. This argument concerns determinant readings on matched entries. It does not assert that an arbitrary switch preserves the existence of one strict height order.

### An explicit closed test at the two excluded masks

**Cubic disk.** On $I=[-1/2,1/2]$ take $y_A=-x$, $y_B=x^3+c(1-4x^2)$, $y_C=x$ at heights $2,1,0$, where $|c|\le13/96$. For $c>0$, $f=y_B+x$ has $f'\ge1-4c\ge11/24$. It changes sign between $-1/4$ and 0. The function $g=y_B-x$ is concave on $[-1/2,0]$ and positive at both ends. On $[0,1/2]$ its derivative is at most $-1/4$ and $g(0)>0>g(1/4)$. Thus the crossings occur once each, transversely, in order $XYZ$. At $c=13/96$ the first root is $-1/8$ and the last is strictly between $1/8$ and $1/4$. Central rotation gives the opposite order for negative $c$, and $c=0$ has only the ordinary triple with slopes $-1,0,1$.

**A fixed exterior.** Use the same clipped cubic $S(v)=3v^2-2v^3$ on $[0,1]$, extended by its endpoint values. The original endpoints stay fixed but the middle strand's endpoint derivatives vary. To glue to a single regular exterior, multiply $c(1-4x^2)$ by $\chi(x)=1-S(8(|x|-1/4))$. All crossings are in $|x|<1/4$. Farther out the new middle graph interpolates between the original and the zero-parameter graphs, both strictly between the outer ones. This gives common collars. In space the change from parameter zero is the shear $$(x,y,z)\longmapsto
 (x,y+c(1-4x^2)\chi(x)\eta(y)\zeta(z),z),$$ where $\eta(y)=1-S((|y|-1/8)/(3/8))$ and $\zeta(z)=1-S(2|z-1|)$. It moves the middle strand as prescribed since $|x^3|\le1/8$ there. Both outer strands are fixed. The middle coordinate has $y$ derivative at least $1-4|c|\ge11/24$. As this change is the identity off a compact set it gives a $C^1$ ambient isotopy supported in the window, with a regular space curve even at the projected triple.

On each side extend the graphs along their endpoint tangents to $|x|=9/16$, then by straight interpolation in rank order to levels $1,0,-1$ at $|x|=15/16$. Continue horizontally to $|x|=1$. Both strips preserve the strict order. Append a crossing $E$ on $x=1+t$, $0\le t\le1$, with projected ordinates $1-S(t), S(t), -1$, respectively, the first passing over the second. For $d=1,2,3$ return level $h=2-d$ from $(2,h)$ to $(-1,h)$ through $$(2+d,h),\quad(2+d,1+d),\quad(-1-d,1+d),\quad(-1-d,h).$$ These returns are disjoint by nesting. Round the finitely many exterior corners in disjoint empty disks. The two-ray disk construction suffices at the straight corners. The crossing $E$ has horizontal tangents at the joins to the collars and returns. Interpolate space heights on the free segments, constant near each prescribed crossing. The final top-to-bottom labels are $B,C,A$, a three-cycle, giving one closed component.

At either regular endpoint each switch mask is individually realizable by local height changes. Add the bit $e$ at $E$ and set $m=x+2y+4z+8e$ with $x,y,z$ again denoting the switches. Left multiply each boundary map by $S_{1,e}$ to obtain $U$. The return imposes $(U-I)v=0$ on the input colours. For example $m=2$ gives the two matrices $U-I$ $$\begin{pmatrix}5&-3&-2\\4&-3&-1\\-1&0&1\end{pmatrix}
 \quad\text{and}\quad
 \begin{pmatrix}1&-3&2\\0&1&-1\\-1&4&-3\end{pmatrix}.$$ The gcds of their order-two minors are 3 and 1. Across all sixteen masks the unequal triples $(m,D_+,D_-)$ are precisely $(2,3,1),(5,1,5),(10,1,5),(13,3,1)$. Thus one regular closed example distinguishes equality on all strict-height entries from equality of the entire labelled table. At the exceptional entries a common strict ranking is impossible. This construction leaves tangencies, extra intersections and general singular disks outside the correspondence.

![The cubic on $I^2$ at the two extremes and at the triple, in the same units on both axes. White breaks mark overpasses. Below, the collared positive side with unrounded returns and the computed determinant values. Shading identifies the four cyclic entries. The diagrams use the equations above. Integer minors, independent of rendering resolution, give the table.](figures/regular.pdf)

# 9. Geometric Wirtinger presentation

**Geometric statement.** Let $C$ be a classical projection as in §2.2, with a compatible lift $k$. For a chosen site $r$ and a basepoint $x$ in the complement, there are coherently based meridians $m_i$ in the outgoing underpass slots. The homomorphism $F(\iota)\to\pi_1(X,x)$ sending the generators to these meridians is onto. Its kernel is exactly the normal closure of the range of the signed crossing relator map for this $r$. Here $X$ is the complement used by the native construction. A crossing-free projection has no such $r$ and gives the infinite cyclic case separately.

At a site let $b$ be the upper generator. The word is $b a b^{-1}d^{-1}$. Take $(a,d)$ to be the incoming and outgoing underpass generators in that order if the turn bit XOR the first-over bit is true, and in reverse order otherwise. The turn bit records a positive determinant in visit order. The XOR records a negative determinant in over/under order. The relator map ranges over all sites. Matrix row deletion is a later operation.

**Proof by vertical sheets.** Let $\gamma(t)$ be the planar projection and $h(t)$ the continuous height. Work in $X=\mathbb R^3\mathbin{\backslash}\{(\gamma(t),h(t)):t\in\mathbb R/\mathbb Z\}$, with the parameter on the circle. Put
$$
 W=\{(\gamma(t),z)\in X:z<h(t)\},\qquad U=X\mathbin{\backslash} W .
$$
The set $W$ is relatively closed. For a convergent sequence in $W$ take a convergent subsequence of the parameters. Equality of limiting heights would give an excluded point. Move vertically to a fixed plane above $\max h$. On $U$ this is a deformation retraction, since at any projected strand point a point in $U$ lies above every strand there. Thus $U$ is contractible. Fix a basepoint on that plane.

Near any point of $X$ there are zero, one or two sheets. Indeed only strands through its projection can persist in arbitrarily small neighborhoods, by compactness. A neighborhood may be taken disjoint from the lifted knot, so on each short branch the height comparison is fixed there. The planar inverse function theorem straightens a single branch or simultaneously straightens the two transverse branches into coordinate axes, retaining height as the third coordinate. We use small open boxes in these charts. A double sheet occurs only below both strands. Between their heights there is just the upper sheet.

**Generators.** The regular part of $W$ is obtained by deleting the double-sheet lines. Its connected pieces correspond exactly to the oriented arcs from one underpass to the next. To see this, each regular point has a unique parameter directly above it, varying continuously by the single-branch chart. No lower visit at a crossing can occur as such a parameter. Over a noncrossing value the fiber is the whole open downward ray. Over an upper visit it is the interval strictly between the two heights, because all lower points are double or excluded. On each open arc, the section $z=h(t)-\epsilon$ lies in the regular part for any fixed positive $\epsilon$ smaller than every crossing gap. Each fiber contracts to that section. Overpasses therefore leave the piece connected, and underpasses separate the consecutive arcs. A slot just after an underpass names exactly one piece.

The positive planar normal is the left normal $(-\gamma'_2,\gamma'_1)$. For a regular sheet point take a small crossing path from left to right, preceding and following it by paths in $U$ from and to the basepoint. This loop class is independent of the two paths by contractibility. It is locally constant along the sheet, since in a single-sheet box the crossing can slide and its two ends stay on their respective sides in $U$. Connectedness gives one class per piece. The reverse passage gives its inverse. At a lone point in the outgoing slot this loop descends on the positive-normal side, passes below the strand and ascends on the other side. In the plane with coordinates positive normal and height this is the inverse of the positive circle. Shrinking within a safe transverse strip gives the same class at any admissible radius.

These classes generate the whole fundamental group. Subdivide a based loop into finitely many portions in the boxes above. Move each internal subdivision point slightly off all sheets within a small connected neighborhood in the overlap, inserting the short change and its reverse into adjacent portions. In each box replace the path between the new ends by a polygonal path in chart coordinates, avoiding the double line and meeting each sheet transversely at finitely many points. One generic intermediate point suffices since the prohibited choices lie in finitely many planes. Contractibility of the box supplies the homotopy relative to its ends. Now split at the passages and join the intervening points back to the basepoint in $U$. The inserted paths cancel. The original loop is a product of the claimed generators and their inverses.

**Relators.** Use the product convention that traversing a path of word $w_1$ and then one of word $w_2$ gives $w_2w_1$. In a double-sheet box point the overstrand east, and call its generator $b$. Call the incoming and outgoing underpass generators $u,v$. A small horizontal circuit visiting southwest, northwest, northeast, southeast and southwest bounds a disk in $X$ below both strands. With the understrand directed north its letters in time order are
$$
 b^{-1},\ v,\ b,\ u^{-1}.
$$
Consequently $u^{-1}bvb^{-1}=1$, equivalent to $bvb^{-1}u^{-1}=1$. With the understrand directed south its letters are $b^{-1},u^{-1},b,v$, giving $vbu^{-1}b^{-1}=1$, or $bub^{-1}v^{-1}=1$. The second case is exactly the negative determinant of the over and under tangents. This checks both signs and does not require the arc names to be distinct. Writing $P$ for the group on these generators with the stated relators, we now have a surjection $\rho:P\to\pi_1(X)$.

**No other relations.** In each box assign a value in $P$ to each open sector of its complement of $W$. Start with one sector of value one. Across a regular sheet passage from left to right multiply the value on the left by the corresponding generator, and for the reverse passage by its inverse. In the two-sheet box the only cycle to check is the four-sector circuit. Its consistency follows from the defining relator just computed. In every box the assignment therefore exists.

Write $a_V$ for these sector values in a box $V$. On $V\cap V'$ the function $a_{V'}^{-1}a_V$ off the sheets extends uniquely to a locally constant function on the overlap. Indeed near each point of overlap the incident sectors are connected by successive adjacencies, and across an adjacency the same left multiplier cancels in this ratio. The extended ratios satisfy the transition identity on the dense set off the sheets and hence everywhere. Glue copies $V\times P$ with discrete fiber by the transition
$$
 g_{V'}=a_{V'}^{-1}a_V g_V .
$$
This gives a covering. Off the sheets the label $a_Vg_V$ is independent of chart. It stays constant along paths in $U$ and changes by exactly the prescribed left multiplier through a sheet. Thus lifting a loop from label one defines a homotopy-invariant word. Lifting from label $g$ gives that word times $g$ by the same transition formula. The product convention makes this a homomorphism $\pi_1(X)\to P$. It sends every displayed meridian to its own generator, so its composite with $\rho$ is the identity. This proves injectivity. On free words the kernel is therefore precisely the normal closure of the crossing relators.

Finally $U$ is dense and every point can be joined to it within a box. Change the basepoint by one common path to the specified $x$. This conjugates the whole construction at once and preserves both conclusions. The argument also explains the crossing-free group. With one uninterrupted regular sheet there is one meridian and no double-sheet relation, hence the group is infinite cyclic. There is then no outgoing underpass index. $\square$

The transport to an arbitrary basepoint uses a single path for all meridians. Independent stems can change the presentation. Normal generation alone would not prove the surjectivity used here. There is no assertion of minimality of the displayed relator set.

## 9.1 Universal-property presentation equivalence

**Theorem 14 (standalone Lean).** If `FreeGroup.lift m` is surjective and its kernel is exactly `Subgroup.normalClosure R`, then there is an explicit multiplicative equivalence

$$
\operatorname{PresentedGroup}(R)\simeq G,
$$

with the expected quotient-word and generator formulas.

*Proof.* Descend the free homomorphism to the quotient. It is surjective. If a quotient word maps to one, its representative lies in the specified normal closure, hence the quotient word is one. The induced isomorphism takes each quotient generator to the specified meridian. $\square$

The marked and unmarked versions of a presentation need a compatibility argument. An existential theorem about some generating family does not identify the particular family used to construct a cover. In `ClassicalProjection.chosen_marked_wirtinger` we take the actual equivalence $P=C.\mathrm{wirtinger}(k,r,x)$. For every site $i$ the image $m_i$ of the corresponding generator equals the inverse of the safe positive-normal circle in its outgoing slot, after the same change of basepoint for all sites. Such points exist in every slot. On free words the lift of $m$ equals $P$ composed with the presentation quotient, as follows by equality on generators. Surjectivity and the normal closure formula for the kernel follow from the quotient and injectivity of $P$. Every $m_i$ has degree $+1$. This pins down the convention used to construct the cyclic cover, without choosing meridians independently at different sites.

The original geometric replay rebuilt 199 native modules from source. The Lean kernel replayed 3,399 project constants over 57 external roots. The combined replay includes the new comparison with the particular equivalence used in the cover construction. The earlier linter failure in the historical based-presentation client, the arbitrary-stem counterexamples and the difference between conjugate-inverse relators and literal word equality remain recorded.

## 9.2 Agreement of the determinants for every switch

For an arbitrary switch set, choose any deleted site row and column. On the regular fixed projection with a compatible lift, the table entry is the absolute determinant of the reduced Fox matrix. It is also the absolute evaluation at $-1$ of the reduced Alexander determinant and of the determinant of the Laurent Jacobian. For any valid region coloring with opposite values on the two sides of each slot, every allowed deleted face row and column of the Goeritz matrix gives this same absolute minor.

The native proofs use the signed crossing rows, the Dehn comparison, and specialization of the Jacobian. See ClassicalProjection.determinants and all_cofactors. Substitution in the recovery theorem proves from_fox and from_alexander, allowing the observed root and the two deleted matrix indices to be chosen independently. These assertions require actual site indices. The empty case follows separately below.

### Eliminating the regions and the crossings

For $b a b^{-1}d^{-1}$, the product rule for Fox derivatives adds the prefix times each positive occurrence and subtracts the prefix including the inverse for each negative occurrence. After every generator goes to $t$, the row is $(1-t)e_b+t e_a-e_d$, adding contributions for coincident arcs. At $-1$ this becomes $2e_b-e_a-e_d$. Modulo two the rows are consecutive differences around one component, of rank $n-1$. The rational right kernel consists of constants. The signed row dependence of §10.4 specializes to a left kernel with all entries $\pm1$. The adjugate therefore has entries of the same absolute value. This includes the one-site matrix with empty reduced minor.

Use colours in any abelian group. Give each region a variable and each segment the sum on its two sides. The halves of the horizontal overpass must agree. For regions $P,Q,R,S$ in clockwise order starting northwest this says $P+S=Q+R$. The two under-colours $P+Q,R+S$ sum to twice the over-colour. Conversely, fix one region value and propagate by subtracting the known value from the separating segment colour. Around a crossing the return condition is the Fox row. Every closed dual walk on the sphere is generated by these face boundaries and retracings, so propagation is consistent. Count all four corners even for repeated names.

Pin the two neighboring regions of a segment to zero and thus set its arc to zero. Retain the variables of one shade. The overpass equation prescribes the difference of opposite remaining regions across each edge of the dual checkerboard graph. With $P,R$ retained it reads $Q-S=P-R$. Integration from the other pinned region is possible exactly when these differences sum to zero around each dual face. Orient boundaries consistently. Rotating the local equation preserves its rule, while interchanging the overpass negates it. Thus up to a common sign the sums are precisely $B\operatorname{diag}(s)B^t z=0$ of §2.4. Loops contribute zero. One redundant face sum may be deleted. A change of pinned reference translates potentials. The full signed Laplacian has constant left and right kernels so all cofactors agree in absolute value.

Consequently the reduced matrices have equally many solutions over every finite cyclic group. For an integral square matrix of nonzero determinant the supremum of these counts is its absolute determinant. A Smith diagonal with entries $d_j$ gives $\prod_j\gcd(m,|d_j|)$ modulo $m$, with equality at any common multiple. Both reduced determinants are odd by the preceding arguments. This proves the numerical comparison for every switch.

## Computing the marked quotient a second way

Here is an independent calculation in piecewise linear standard position. It explains the role of the signs in a failed four-crossing test. For this second calculation only, write successive path segments from left to right and use positive transverse meridians. Inverting a loop is an isomorphism from that convention to the opposite path product used above, where the named meridian is the inverse of the positive circle. It preserves the abstract generator names and relation words. Assume at least one crossing. Work in disjoint small disks on which the two branches are straight. Keep each upper strand at height zero and dip the other to height $-1$ with two short ramps, leaving everything outside the disks at zero. Put the splitting plane at $z=-1/2$. This plane meets the knot in $2n$ points. Each of the $n$ upper arcs projects injectively, with pairwise disjoint projected images. Indeed every repeated planar point has had its lower visit removed from the upper half. The lower arcs also project injectively and lie in separate disks.

In each half-space each arc and its vertical projection to the splitting plane bound a disk. These disks are disjoint on their respective side. Removing a small tube about each arc has the homotopy effect of removing the arc, by radial retraction in the punctured tubes. Cutting the resulting upper region along the trimmed disks gives a simply connected region. To see this, truncate far away in a half-ball. Each cut opens a boundary-parallel tunnel along its spanning disk, leaving a ball with a boundary indentation. The cuts can be made successively in disjoint disk neighborhoods. Gluing back the two copies of each disk attaches one handle, so the upper group is free on loops dual to these disks. A short transverse meridian approached from above crosses its disk once and misses the others. This identifies the free generators. The same argument from below gives a free basis in the lower group.

Extend the two half-spaces by a small common collar of the punctured splitting plane. The ramps are transverse there and a product chart is obtained by translating the moving punctures in disjoint small disks, tapering the translations to zero near their boundaries. Both open sets retract to the original sides and their overlap retracts to the punctured plane. An earlier cover argument enlarged one core by $2\varepsilon$ and its neighbor by $\varepsilon$, then identified their intersection with just the smaller collar. On the neighbor's side the larger collar already meets the core beyond $\varepsilon$. The claimed literal intersection does not follow. The common splitting plane avoids that step.

Choose disjoint paths forming a tree from a point of the punctured plane to the crossing disks. Inside each disk fork the path to the two punctures. Small circles at the leaves, transported along the paths, freely generate the overlap group. Orient each by the knot meridian, so the two planar winding signs at a disk are opposite. Below, the two circles represent the same lower generator by sliding along the lower arc. This can also be seen by counting signed intersections with its spanning disk. Choose the stems up to the fork to avoid the lower projected arcs. The final approaches lie beside the arc and the endpoint circles each cross its projection once with the same meridional sign.

Above, the common stem to the disk only conjugates the resulting relation. Choose the fork near the incoming puncture, with the branch to the outgoing puncture running beside the understrand. Against the upper spanning disks the incoming circle reads $i$ and the outgoing circle reads $t^\delta o t^{-\delta}$. Here $t$ denotes the top meridian and $\delta$ is the sign of the determinant of the over and under tangents in that order. Indeed for top tangent pointing right, a branch from below to above in the plane crosses its vertical disk in the positive meridional direction. In the normal plane with axes transverse coordinate and height the corresponding loop runs rightward along the bottom, hence counterclockwise. Reversing the crossing reverses that traversal. The short endpoint circles themselves each meet only the disk of their own upper arc.

Van Kampen now eliminates the lower generator at each crossing using one endpoint, leaving precisely
$$
 i=t^\delta o t^{-\delta}.
$$
Equivalently $o=t^{-\delta} i t^\delta$, matching the signed rows. Since these endpoint generators freely generate the overlap, no further relations have to be imposed. This is an ordinary proof for the standard-position construction. The smooth projection argument and native marked theorem above carry their own hypotheses. Collapsing a tree of stems gives a convenient presentation complex, with one vertex, $n$ loops and $n$ cells. Its Euler characteristic $1$ differs from the compact knot exterior's $0$, so the group calculation alone cannot identify the spaces up to homotopy.

## The hybrid presentation that passed the determinant test

Label four outgoing slots $x,y,z,w$. In this order prescribe first and second visit positions
$$
 L=(0,1,4,2),\qquad R=(3,6,7,5),\qquad v=(1,0,1,1)
$$
with $v$ the first-over bits. There are two independent checks to make before identifying a group from these data.

**The surface.** Use labels $(k,b)$ for the two sides of the interval ending at visit $k$, with indices modulo eight. At $(l,r)=(L_i,R_i)$ write $c$ for the turn and $\bar c=1-c$. Join the following pairs of labels and take the equivalence relation generated by all joins.
$$
\begin{array}{cc}
(l,c)\sim(r+1,c)&(l,\bar c)\sim(r,c)\\
(l+1,c)\sim(r+1,\bar c)&(l+1,\bar c)\sim(r,\bar c).
\end{array}
$$
These are the four local quadrants. The connected rotation surface has four vertices, eight edges and one disk for each side class. A sphere needs six classes. Among the sixteen turn vectors, four give two classes, ten give four and only $0001,1110$ give six. The tempting choice $c=v$ gives four, hence genus one. Matching the over bits with the turns silently changed the surface.

**The words.** Name a slot by its most recent strictly preceding underpass, cyclically. Apply the signed rule using that name at the overpass and immediately before the underpass. The outgoing slot is the site itself. This gives
$$
\begin{array}{ccl}
 c=1011 & H & zx=yz,\quad wy=zw,\quad xz=wx,\quad yw=xy,\\
 c=1110 & P & zx=yz,\quad wz=yw,\quad xz=wx,\quad yx=wy.
\end{array}
$$
The polynomial Fox row of $ba=db$ is $(1-t)e_b+t e_a-e_d$. Expanding the sixteen deleted minors, up to sign, gives $2t^2-2t+1$ for $H$ and either $p$ or $tp$ for $P$, where $p=t^2-3t+1$. Both pass every magnitude-five test at $-1$. A broader replay of 357 braids checked 33,633 polynomial cofactors and 6,321 other seams. The mutant that used the same conjugation direction at every crossing agreed at $-1$ in all 357 cases and disagreed on the polynomial in 295. The omitted direction is exactly what evaluation at $-1$ can erase.

**A false Riley identification.** Put $a=z$, $b=w$ and $W=a^{-1}ba b^{-1}$. The assertion that $H$ implies $Wa=bW$ is false. With permutations acting rightmost first, write the image lists of $0,\ldots,4$ as strings. Take
$$
 (x,y,z,w)=(31420,40213,02341,14032).
$$
Direct composition satisfies all four equations of $H$ and only two of $P$. It gives $W=24310$, $Wa=23104$, $bW=02341$. This failure is reproducible without a group simplifier. For each of $120^2$ ordered pairs $(a,b)$, the second and fourth relations of $H$ force $y=b^{-1}ab$ and $x=yby^{-1}$. Testing the other two leaves 360 assignments, of which 120 violate the proposed identity. The further shortcut $w=x$ fails even for reflections $j\mapsto d-j\bmod5$ with $d=0,1,3,2$ respectively.

Two coding errors had hidden the defect. The word $zxy^{-1}z^{-1}$ in place of $zxz^{-1}y^{-1}$ forces $x=y$, after which the fourth and second equations of $H$ force all four equal. A second error tested $Wa(Wb)^{-1}$, which vanishes precisely for $a=b$. The original, relator-only repair, expression-only repair and joint repair produced exit codes $0,1,0,1$. The counterexample concerns the proposed map for $H$. It leaves Riley's relation for the corrected presentation intact.

### Two-sided repair

Let $Q=\langle a,b\mid Wa=bW\rangle$. In $P$ the first two relations solve for
$$
 y=wzw^{-1},\qquad x=z^{-1}wzw^{-1}z.
$$
Thus the candidate map $P\to Q$ sends $(z,w,y,x)$ to $(a,b,Y,Wa)$ with $Y=bab^{-1}$. Write $R=Wa(bW)^{-1}$. Substituting in the four words, each written as $bab^{-1}d^{-1}$ with the letters local to its row, and freely reducing gives
$$
 1,\qquad 1,\qquad R,\qquad Y R Y^{-1}.
$$
For instance the third word becomes $(Wa)a(Wa)^{-1}b^{-1}=WaW^{-1}b^{-1}$. The fourth reduces by $Y=aW$. Thus this defines a homomorphism. The same elimination in $P$ forces $R(z,w)=1$, giving $Q\to P$ by $(a,b)\mapsto(z,w)$. One composite fixes $a,b$ literally and the other fixes $z,w$ and restores $x,y$ by the displayed elimination formulas. This proves the isomorphism on marked generators.

The archived Lean result on the two presentations is $\texttt{TietzeSET2.tietzeEquiv}$. It is separate from the thirteen comparison targets. The explicit turn vector $1110$ is also called TTTF. A machine-checked compatible spatial lift with this precise TTTF dictionary is still a distinct obligation. The side joins, all minors, permutations and freely reduced words have an independent finite replay in this edition.

### A concrete plane lift of the repair

For clarity we can realize the repaired signs without appealing to a planarity criterion. Use the four points
$$
 X=(0,0),\quad Y=(16,0),\quad Z=(4,4),\quad W=(0,16)
$$
and visit $X,Y,W,X,Z,W,Y,Z$ cyclically, with the seam immediately before the first $X$. Number the outgoing edges $0,\ldots,7$. Use straight segments except that edges $1,3,5,7$ have a single bend at $(7,7),(3,1),(9,9),(1,3)$ respectively. Only intended endpoints meet. Indeed, among the $\binom{12}{2}=66$ segment pairs, 28 share a prescribed endpoint with nonzero determinant. For each other pair one supporting line has both ends of the other segment strictly on the same side. These are integer checks using the sign of $[Q-P,R-P]$ for a line $PQ$ and test point $R$.

At each named point list the incident rays counterclockwise starting at the first outgoing edge. Directly from the coordinates the lists are
$$
\begin{array}{c|cccc}
X&0&3&7&2\\
Y&1&6&0&5\\
Z&4&7&3&6\\
W&2&4&1&5
\end{array}
$$
Thus each visit pairs opposite rays in cyclic order. To obtain actual tangent lines take small disjoint disks around the four points and the four bends, meeting only their incident segments. At a crossing choose increasing angular lifts $\theta_0,\ldots,\theta_3$ in one turn. On a smaller concentric disk replace the rays by the angles $\theta_0+j\pi/2$. In the annulus interpolate back to $\theta_j$ with the same smooth radial cutoff at all four angles, constant near the two boundaries. Every consecutive angular gap, including the wrap gap, is a convex combination of positive gaps. Distinct rays therefore stay disjoint and radial parametrization is regular. At each ordinary bend use the same construction with two angles separated by $\pi$. The opposite inner rays glue to straight diameters. Parametrize the resulting curve by normalized arclength.

In label order $X,Y,Z,W$ the first three ordered tangent determinants are positive and the fourth negative, so the turn vector is exactly TTTF. Put a positive unit bump at the upper parameter of each pair specified by $v$ and a negative unit bump at its other parameter, with disjoint parameter supports. The resulting height gives a smooth embedded lift. Thus the four words computed above occur on a concrete classical projection in the ordinary mathematical sense. The missing Lean construction concerns this exact dictionary. This witness makes no claim about recognizing a knot from its group alone.

![The integer-coordinate witness and the four local straightened charts. Each navy arrow follows the first visit. The second visit gives three positive determinants and one negative. The numbered segments are the eight edges in the cyclic word.](figures/plane-dictionary.pdf)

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

Here is the algebra behind the presentation. Every group element has unique form $h m_c^j$ with $h\in\ker d$. For an $R$-module $N$, use $(x,j)(y,k)=(x+t^j y,j+k)$ on $N\rtimes\mathbb Z$. An equivariant map $\phi:M\to N$ gives the homomorphism $h m_c^j\mapsto(\phi([h]),j)$. Conversely a homomorphism over the degree with $m_c\mapsto(0,1)$ restricts to an additive map on the abelianized kernel, and conjugation by $(0,1)$ gives equivariance. Sending $m_i$ to $(x_i,1)$ transforms $ba=db$ precisely into $x_b+t x_a=x_d+t x_b$. Thus one obtains all and only the maps out of $M$. The universal property identifies the module because using the two universal target assignments in turn gives mutually inverse linear maps.

Why can one omit a row? Give the planar complementary regions integer winding indices, increasing by one on crossing an oriented strand from right to left. Weight an oriented segment by $t^k$ where $k$ is its right-hand index. Form the sum, over all crossings, of incoming weighted colours minus outgoing weighted colours. Each segment cancels against itself. At a positive over/under tangent pair drawn east and north, take the southeast index to be $k$. The contribution is $t^k((t-1)x_b+x_{\rm in}-t x_{\rm out})$. With the lower tangent south and southwest index $k$ it is $t^k((1-t)x_b+t x_{\rm in}-x_{\rm out})$. Hence each contribution is a signed Laurent monomial times the displayed row with its prescribed order. The zero sum restores any omitted row because its multiplier is invertible. Pinning a column removes the constant assignment. This argument also explains why an arbitrary endomorphism in place of $t$ can fail.

1. `Knot.Alex.deckModule` extends an additive automorphism to an action of $R$ using its integer powers in the endomorphism ring. `deckModule_T` computes the action of $t$, and `deck_linear` proves that an additive map commuting with that action is $R$-linear by induction on Laurent polynomials, including negative exponents.
2. `Knot.Alex.laurent_presentation` upgrades the equivariant character theorem to unique linear extension into every $R$-module $N$ in the source universe. The generators are the classes of the reduced meridians $m_i m_c^{-1}$. Their assigned images $x_i$ extend precisely when $x_c=0$ and each signed row satisfies $x_{\rm top}+t x_{\rm left}=x_{\rm right}+t x_{\rm top}$.
3. `Knot.Alex.laurent_rows` transfers the existing scalar row-restoration theorem to arbitrary $N$ by applying it in the commutative trivial square-zero extension $R\oplus N$. Embed coefficients as $(a,0)$ and unknowns as $(0,x)$. Then $(a,0)(0,x)=(0,ax)$, and the second inclusion is injective. The punctured system recovers the omitted row for every pinned assignment, including cases with coincident arcs.
4. `Knot.Alex.laurent_square` proves the Mathlib presentation criterion `IsPresentation` for the row relations `Knot.Alex.squareRelations`. The coefficients are the entries of the original reduced `Wir.alexanderMatrix` mapped by `Polynomial.toLaurent`. Its columns use the original swap of $r$ and $c$. Reinstating the pinned coordinate by zero takes any solution of these rows to the preceding unique extension property, and restriction to the remaining columns is inverse. The presentation therefore concerns the actual abelianized kernel, beyond the finite cardinality tests.

**The constructed cyclic cover.** `ClassicalProjection.geometric_laurent` supplies the connected cover from the marked degree and proves two statements for the same covering map. For every path from the translate by $-1$ of the basepoint back to the basepoint, the count profile represents the diagram polynomial. The actual abelianization of the upstairs fundamental group, with $t$ acting by that translation followed by basepoint transport, admits the square presentation above.

To prove the identification, projection on loops is injective, and its image equals the kernel of the monodromy number. That number equals $d$, so projection gives an isomorphism onto $\ker d$. A projected deck step conjugates by the projected return path. Its degree is $-(-1)=1$, the same as $m_c$, so the two conjugations agree after abelianization. The resulting isomorphism is Laurent linear by `deck_linear`. Transporting the square presentation along its inverse gives the required upstairs presentation. The statement quantifies over every such return path, and the proof makes no assumption about a preselected covering space.

**Remaining comparison.** The module identified here is the abelianized fundamental group of the cover with a specified deck action. A formal natural isomorphism with singular $H_1$ respecting this action, and a formal presentation-independent Fitting-ideal comparison, remain open. For an empty site type there are no ordered pairs of sites. An ideal generated by the range of that empty index set is the zero ideal, whereas the determinant of the empty square matrix is $1$. These conventions cannot be interchanged.

**Control on invertibility.** On the four-site extremizer, a nonunit action by $2$ on $\mathbb Z/4$ satisfies every row except the first ordinary row for a particular pinned assignment. The declaration Extremal.Nonunit.obstruction supplies the witness. In a separate finite check on 56 overpass vectors the valid row tests gave zero misses. The nonunit and reversed-row variants gave 224 and 540 failures, respectively. The test checks the row equations and the sign conventions independently of the homology question.

## What the complete modular profile determines

A single value at $-1$ can hide a crossing convention error. The square presentation gives a way to use *all* finite unit specializations. For a square integral polynomial matrix $A$ put
$$
 c_A(m,u)=\#\ker(A(u):(\mathbb Z/m)^a\longrightarrow(\mathbb Z/m)^a),
 \qquad m\ge1,\quad u\in(\mathbb Z/m)^\times,
$$
where $a$ is its size. In the Laurent presentation these are the counts of assignments satisfying the pinned linear relations, with $t$ acting by multiplication by $u$. Multiplication of a row by a Laurent unit does not change its solutions. This explains the unit condition, and permits clearing negative powers whenever needed.

**Profile recovery (Lean, $\texttt{Knot.Cyclic.recover}$).** If $A,B$ have nonzero determinants and $c_A=c_B$ for every such $(m,u)$, then their determinants agree up to sign and a power of $t$ in $\mathbb Z[t,t^{-1}]$. The sizes may differ.

*Proof.* Write $\det A=t^\alpha p$ and $\det B=t^\beta q$, where $p(0)q(0)\ne0$. Set $C=|p(0)q(0)|$. For integers $s=1+jC$ with $j\ge1$, the value $p(s)q(s)$ is congruent to $p(0)q(0)$ modulo $s$, hence coprime to $s$. Avoid its finitely many zeros and take $m=|p(s)q(s)|$. Now $s$ is a unit modulo $m$.

To compute the kernel size, reduce $A(s)$ by integral unimodular row and column operations to Smith diagonal entries $d_i\ne0$. Each factor contributes $\gcd(|d_i|,m)$. At any prime dividing $m$, the valuation of $\prod_i d_i$ is the valuation of $p(s)$, since $s$ is a unit. This is at most the valuation of $m$, so no individual exponent is truncated. At every other prime the kernel contributes no factor. Thus $c_A(m,s)=|p(s)|$, including size zero by the empty product. Similarly $c_B(m,s)=|q(s)|$. Equality on infinitely many $s$ forces $p^2=q^2$ and therefore $p=\pm q$. The formal proof uses the integral image index and coprime decomposition in place of Smith reduction. $\square$

**An explicit bounded version (ordinary deduction).** Suppose the two determinants have degree at most $D$ and coefficient absolute values at most $H\ge1$, after removing monomial factors. Set
$$
 T=1+(4D+2)H^2,\qquad M=((D+1)H T^D)^2 .
$$
Equality for all units at moduli $m\le M$ suffices. Indeed take $j=1,\ldots,4D+2$ above. Then $s\le T$ and $|p(s)q(s)|\le M$. At most $2D$ values are excluded by $p(s)q(s)=0$, leaving more than $2D$ zeros of $p^2-q^2$. The bound is crude and requires bounds on the determinants themselves.

**Failures of the converses and cutoffs.** The matrices $[t]$ and $\operatorname{diag}(t,1)$ have identical profiles at all units, so size cannot be recovered. Conversely $\operatorname{diag}(t+1,t+1)$ and $\operatorname{diag}(1,(t+1)^2)$ have the same determinant, but at $m=3,u=2$ their kernel sizes are $9$ and $3$. For any proposed cutoff $N$, the scalar polynomial
$$
 t^2+N!(t^2-1)^2
$$
is a unit at all unit tests modulo $m\le N$, just as $1$ is. Its nonzero constant term and value $4+9N!$ at $2$ preclude Laurent-unit equivalence to $1$. This is an abstract matrix obstruction. No knot realization is needed or claimed. It rules out a uniform modulus bound even at degree four when height is unrestricted. It does not rule out the preceding bounded version.

**A modular distinction already visible on the catalogue.** Consider the supplied words
$$
\begin{array}{cl}
10_{75} & (1,-2,1,-2,3,-2,-2,4,-3,2,4,3),\\
10_{99} & (-1,-1,2,-1,-1,2,2,-1,2,2).
\end{array}
$$
Both determinants are $81$. Both have nine pinned Fox colourings modulo three. Modulo nine the counts become $27$ and $81$. To reproduce this directly, set the final lane to zero and enumerate all residues on the other lanes. A positive letter sends the adjacent pair $(a,b)$ to $(2a-b,a)$ and a negative one to $(b,2b-a)$. Count the assignments that return to the starting vector. This checks just $9^4$ and $9^2$ vectors at modulus nine. Equivalently the respective nonunit Smith factors are $(3,27)$ and $(9,9)$. This comparison uses $u=-1$ and two moduli. It illustrates why the complete specialization profile has more information than a single determinant magnitude.

## What disappears at a repeated Alexander root

Fix one classical knot $K$ in the family of switched diagrams. So far the determinant has supplied one number for each setting. We now keep the setting fixed and vary the character of its infinite cyclic cover. The question behind the Dirac Time investigation is especially concrete here. When the number of positive levels minus negative levels is unchanged across a singular parameter, did two levels pass through zero, or did one come back on the same side?

### The extra input and what it measures

The continuous height allowed in §2 poses no smoothness restriction here. Replace it by a smooth periodic height with the same strict orders at the double points, using disjoint parameter bumps. There is an ambient isotopy between the lifts. Indeed each projected point has a small neighborhood with one or two local arcs and no other branches by compactness. Extend the old and new heights from each arc to that neighborhood by its monotone planar coordinate. Near a double point the two extensions stay strictly ordered for both lifts after shrinking. At every base point use the increasing piecewise linear vertical map carrying the old extended levels to the new ones, fixing both ends of a common large interval and the exterior. Take a finite cover of the projected image and add its complement with the identity map. A partition of unity on the base averages these maps into a strictly increasing homeomorphism on every vertical line with the required values. Interpolating with the identity preserves those properties. The inverses depend continuously on the base and time by strict monotonicity and the common bound. This gives a compactly supported ambient isotopy. The resulting regular $C^1$ knot has a Seifert surface by the usual construction of oriented smoothings, disks at separated heights and half-twisted bands at the crossings.

Choose an oriented connected Seifert surface $F$, an integral basis $a_1,\ldots,a_n$ of $H_1(F)$ and a positive push-off. In this subsection and the root calculations below $n=2g(F)$ is the matrix size. Set
$$
 V_{ij}=\operatorname{lk}(a_i^+,a_j),\qquad
 D=V-V^{\mathsf T},\qquad S=V+V^{\mathsf T},\qquad
 B(t)=tV-V^{\mathsf T}.
$$
The difference of the two push-offs records surface intersection up to sign, so $D$ is unimodular. For background on the signature see [Conway’s survey](https://arxiv.org/abs/1903.04477). The following passage from the cover to $B$ is a classical mathematical argument. Its formal comparison with the topological and Fitting constructions in Lean remains a separate obligation.

Cut the exterior along $F$ to obtain $Y$. By Alexander duality, $H_1(Y)$ is free with coordinates given by linking with the $a_j$ and $Y$ is connected. Indeed one can use the complement in $S^3$ of an open thickening of $F$, retracting the boundary collar. The positive inclusion has rows $V$. The negative inclusion has rows $V^{\mathsf T}$ since translating the two curves in the collar gives $\operatorname{lk}(a_i^-,a_j)=\operatorname{lk}(a_i,a_j^+)$. Glue the negative bank in copy $k$ to the positive bank in copy $k+1$. The change of sheet of a loop counts signed intersections with $F$, hence its linking number with $K$ up to the overall sign. This is the meridian degree of §10.4 up to that same sign. For a path-connected cover the degree-one Hurewicz map identifies the abelianized fundamental group with singular $H_1$. It intertwines deck translations by naturality since the change of basepoint adds a path and its reverse, which cancel in homology.

Mayer–Vietoris for this chain of copies uses direct sums, as every singular chain has finite support in the chain of spaces. Writing translation as $t$ identifies the sums with Laurent modules. The next map on $H_0$ is multiplication by $1-t$, injective. Consequently the homology upstairs has generators from $H_1(Y)$ and precisely the gluing rows $V^{\mathsf T}-tV$, equivalent to $B$. Reversing the deck convention replaces $t$ by $t^{-1}$. This is the Seifert presentation of Burde and Zieschang, [*Knots*, second edition, Theorem 8.8](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/burdzies.pdf#page=122).

Thus the zeroth Fitting ideal, generated by maximal presentation minors, is $(\det B)$. Generator and relation changes preserve this ideal by multilinearity. Introducing a generator with its defining relation adds a unit pivot, and adding a redundant relation adds only linear combinations of minors. These operations and their inverses suffice by taking a common presentation with both generating lists. This gives the classical $\Delta_K$ up to $\pm t^j$. At $t=-1$ we recover $|\det S|$, the determinant at this switch setting. The values of the determinant response alone do not supply $V$.

For $z=e^{i\theta}$, $0<\theta\le\pi$, use the Hermitian forms
$$
 H(\theta)=(1-z)V+(1-\bar z)V^{\mathsf T},
 \qquad
 G(x)=\frac{H(\theta)}{1-\cos\theta}
     =S+ixD=\frac{2B(z)}{z-1},\qquad x=-\cot(\theta/2).
$$
They have the same inertia. We count positive minus negative eigenvalues, omitting zero eigenvalues, including at a root. Write $(L,M,R)$ for the two adjacent signatures with this **actual center** between them, and $\nu$ for the center nullity. A root is *silent* if $L=R$. Taking the average of the adjacent values in place of $M$ would erase the first distinction below. The variable $x$ increases with $\theta$. The frequency of a braid observation and the deck character $z$ live on different circles.

### A local theorem read in either direction

**Proposition.** At a root of multiplicity two, let $P$ and $F_+$ be the sums of multiplicities of all earlier and all later roots on the open upper semicircle. With $\sigma_\pi=\operatorname{sign}S$,
$$
 d=(2P-M)\bmod 4=(\sigma_\pi+2F_+-M)\bmod 4.
$$
The following classification holds for every such Seifert form. The last column is a separate finite count from the replay.

| $d$ | Levels vanishing at the center | $\nu$ | Roots |
|:---:|:---|:---:|---:|
| 0 | Linear crossings in opposite directions | 2 | 118 |
| 1 | Quadratic touch from above | 1 | 233 |
| 2 | Linear crossings in the same direction | 2 | 81 |
| 3 | Quadratic touch from below | 1 | 143 |

**Proof.** Near zero, $H(\theta)/\theta$ tends to $-iD$, nonsingular with eigenvalues in opposite pairs by conjugation. Hence the initial signature is zero. At $\pi$ the determinant is odd since $S\equiv D\pmod 2$. On each nonsingular arc the determinant sign is $(-1)^{n_-}$, where $n_-$ is the negative index. A zero of order $m$ changes this sign by $(-1)^m$, so the change of signature is $2m\bmod 4$ in either direction. This gives $L\equiv2P$ and $R\equiv\sigma_\pi+2F_+$ modulo four. In particular, odd multiplicity precludes silence.

For completeness set $u=x-x_0$ near a root. A real analytic Hermitian matrix with determinant not identically zero admits a diagonalization by invertible analytic congruence locally. Take the lowest order of any entry. Its coefficient matrix is Hermitian and nonzero, so some constant vector has nonzero quadratic value on that coefficient. Make this the first basis vector. Its diagonal entry divides every entry in the first row as analytic germs since its order is minimal. Eliminate the rest of this row and column by congruence and repeat. Absorbing the square roots of positive units leaves diagonal terms $\epsilon u^a$ with $\epsilon=\pm1$. The positive exponents sum to $m$ and their number is $\nu$. They are also the local elementary divisor orders, since the congruence multiplies on either side by invertible matrices. Here $z-1$ is a unit and $dz/dx\ne0$.

The constant terms contribute $M$ throughout. At a double root the remaining terms have either one exponent two, giving $L-M=R-M=\pm1$, or two exponents one, giving $L-M=-(R-M)\in\{0,\pm2\}$. This proves the table. The residue uses a center already measured and leaves the sign of a jump of size four undecided. $\square$

**A direct computation without the center.** The first derivative test is the usual crossing form, as in [Waterstraat](https://arxiv.org/abs/1406.3760). Put $G_0=G(x_0)$ and let $U$ have columns a basis of the kernel. Split off its orthogonal complement, where $G_0$ is invertible. Eliminating that block gives first derivative $iU^*DU$ on the kernel. For $\nu=2$ it must be invertible at a double root by the determinant order. A negative determinant gives opposite directions. For a positive determinant the trace gives the common sign. If $\nu=1$ write $U=b$. Then $ib^*Db=0$, so $G_0w=Db$ is solvable. The quadratic term after elimination is
$$
 -b^*(iD)G_0^\dagger(iD)b=b^*Dw,
$$
where the inverse acts on the complement and vanishes on the kernel. Adding a multiple of $b$ to $w$ changes nothing. This real coefficient is nonzero by the order and its sign gives the side of contact. This calculation works even for singular $V$, which occurs at 377 of the 575 doubles.

There is also an unsigned test. At a root of an irreducible factor $f$, the exponent of $f$ in the gcd of the $(n-1)$-minors is the sum of the local orders minus the largest, by diagonal reduction. Thus the second Alexander polynomial separates the two possible nullities at a double root. It loses the sign of a touch. For a rational check put $T=D^{-1}V$. Then
$$
 V-tV^{\mathsf T}=D[(1-t)T+tI],\qquad
 W=(T-I)^{\deg f} f\bigl(T/(T-I)\bigr)
$$
with the second formula evaluated as a cleared polynomial, even if $T-I$ is singular. The first pencil is $-B(t)^{\mathsf T}$. Each conjugate root $z$ contributes Jordan blocks of $T$ at $z/(z-1)$ whose sizes are precisely the positive local orders $a_j$. Indeed a Jordan block has a unit superdiagonal locally, leaving only its determinant as a nonunit invariant factor. The fractional linear change has nonzero derivative, the cleared polynomial has simple roots and no root at $1$, and the conjugates have equal block lists. Therefore
$$
 \frac{\dim_{\mathbb Q}\ker W^k}{\deg f}=\sum_j\min(k,a_j).
$$
Successive differences count blocks of size at least $k$. Neither check requires inverting $V$.

### Equal polynomials, unequal centers

The knots **10_62**, **11n_76** and **13n_959** all have $\Delta=\Phi_6^2\Phi_{10}$ up to units. At $\pi/5$ they give $(0,1,2)$ and at $3\pi/5$ they give $(2,3,4)$. Their open-arc signatures agree everywhere. At $\pi/3$ the three centers are $1,2,3$ respectively. Even the second Alexander polynomial equals $1$ for both outside examples. For **13n_959**, the two readings give $2-3\equiv4+2-3\equiv3$ modulo four.

![Eigenvalues of the unscaled form $H$ near $\pi/3$, computed from the three Seifert matrices on 321 angles. The vertical scales differ. Only levels vanishing at the center are shown. In the middle panel the two sorted indices are exchanged at zero to follow transverse branches. The classifications use exact arithmetic.](figures/silent-roots.png)

At order four even the center and nullity can coincide. At $\pi/3$ both **10_99** and **13a_1662** have $(0,0,0)$ and $\nu=2$. Put $h=x^2-3$. The leading terms of the coefficients of $1,y,y^2$ in $\det(yI+G(x))$ are respectively
$$
 (h^4,-8h^2,-1216),\qquad (-8h^4,512h,6400).
$$
The nonvanishing levels supply a unit factor. Hence the product of the two small levels has order four and negative leading sign, while the sum has order two and one respectively. A pair of orders $1,3$ would force the sum to have order one. A pair $2,2$ forces order at least two. Thus the first example has opposite quadratic touches and the second has opposed linear and cubic crossings. Of 19 silent fourth-order cases, 14 have one fourth-order touch, three have orders $1,3$ and two have orders $2,2$.

### A silent root can lie on a path of infinite algebraic order

Open question 6 in Beasley’s *The Volume of the Knot Potential* about 61 silent roots used a filter requiring an explicit infinite algebraic concordance order in the table. The November 10 calculations already separated 45 touches from 16 opposed crossings. The selection below reconstructs that rule on a dated snapshot. The original database installation and a separately frozen roster of the 61 were unavailable.

For *algebraic concordance*, a nonzero signature on any nonsingular arc proves infinite order. In fact signatures add under direct sum, and a metabolic form has a half-dimensional isotropic subspace giving zero signature wherever nonsingular. For the converse we use the classical algebraic concordance criterion as stated in [Collins, Chapter 4, drawing on Theorem 3.4.5](https://arxiv.org/abs/1206.0669). Vanishing on all these arcs gives finite order. This leaves the precise finite order and questions of smooth concordance and knot identity undecided. In particular $M$ serves the local question, whereas the open arcs serve the order test.

| Silent doubles | Knots | Above | Below | Opposed | Roots |
|:---|---:|---:|---:|---:|---:|
| Infinite, recorded | 60 | 35 | 10 | 16 | 61 |
| Infinite, blank field | 207 | 102 | 67 | 40 | 209 |
| All infinite | 267 | 137 | 77 | 56 | 270 |
| Finite, recorded | 62 | 22 | 22 | 21 | 65 |
| Finite, blank field | 158 | 74 | 44 | 41 | 159 |
| All finite | 220 | 96 | 66 | 62 | 224 |

The 209 belong to the same 494 silent doubles. For example **12a_878** contributes two historical rows. Its triples at $\pi/5,\pi/3,3\pi/5$ in order are $(0,1,0),(0,1,2),(2,1,2)$. The middle event witnesses the change responsible for its nonzero arc. Even the endpoint at $\pi$ can miss such an arc, as in **12a_1000**, **12n_675** and four additional rows. All 163 available order fields among the 697 knots below agreed with the finite versus infinite test.

**What was replayed.** A fresh scan of 12,965 nontrivial knots in [Livingston and Moore's KnotInfo](https://knotinfo.org/descriptions/signature_function.html), using [Oehms' November 2 snapshot](https://pypi.org/project/database-knotinfo/2026.11.2/), found 791 with a repeated factor and 697 with a repeated unit root. KnotInfo credits Malcolm Gabbard for the 13-crossing signature functions. We reproduced the exported 697-knot set and independently recomputed its inertia from both the full table and the export. An event is a distinct root on the open upper semicircle for a fixed knot. There were 450 simple, 575 double, 98 triple, 23 quadruple and eight quintuple events. At all 1,154 the signatures, nullities and intervening arcs agreed. All 704 repeated events agreed in the kernel check. The derivative check matched the jumps and center offsets on all 575 doubles. Of the 81 nonsilent doubles, 73 jump by $-4$ and eight by $+4$ with the stored convention. Thirty-six transformations tested mirrors, transposes, basis changes and stabilization.

Here is how to check the signs without approximating nearly zero eigenvalues. The first replay used $x^2$ and the even pencil $\det(yI+G(x))$. An independent replay uses $s=t+t^{-1}$ and
$$
 Q(y,s)=\det\bigl(yI+(1-t)V+(1-t^{-1})V^{\mathsf T}\bigr).
$$
Transposition gives reciprocity, hence polynomial dependence on $s$ of degree at most $n$ by the recurrence for $t^j+t^{-j}$. At $t=k=1,\ldots,n+1$ take the integer characteristic polynomial of $(k-1)(kV-V^{\mathsf T})$ and divide its coefficient of $y^{n-j}$ by $k^j$. Interpolate at the distinct $s=k+1/k$. Isolate the roots in $(-2,2)$ of the reciprocal Alexander polynomial expressed in $s$ after removing its middle power of $t$. For each coefficient in $y$, the first nonvanishing Taylor term at that algebraic root gives both adjacent signs since $s$ decreases with $\theta$. The lowest surviving power of $y$ gives nullity. Descartes' sign count gives the negative index exactly because all roots in $y$ are real. Indeed applying the bound at both $y$ and $-y$ exhausts the degree after removing zero roots, as the two variation counts sum to at most that degree. Decimal angles only align output rows. These are retrospective finite checks on shared data.

### The sixth turn and the failure of a fixed modulus

The original three-phase cancellation analogy suggested looking beyond the total jump. There is a precise arithmetic reason to try this at $\omega=e^{i\pi/3}$. Among the historical 61, 55 have factor $\Phi_6=t^2-t+1$. In the basis $1,\omega$, multiplication by $\omega$ has matrix
$$
 A=\begin{pmatrix}0&-1\\1&1\end{pmatrix},\qquad A^3=-I.
$$
This is also the matrix behind the shape coordinate $\tau(v)=1/(1-v)$ in the earlier disk construction. Conjugating $A$ by $\operatorname{diag}(-1,1)$ gives a matrix representing $\tau$. The fixed points are $\omega,\bar\omega$, and direct substitution gives
$$
 \frac{\tau(v)-\omega}{\tau(v)-\bar\omega}
 =\omega^2\frac{v-\omega}{v-\bar\omega}.
$$
Projectivization forgets the sign after three steps. In the Alexander calculation we retain both coordinates and the sign. The common linear operator gives this comparison without identifying a shape space with a knot module.

**Ordinary colors.** Reducing $\omega$ to $-1$ modulo three is allowed since $\Phi_6(-1)=3$. Nonzero maximal minors can disappear, so $c=\operatorname{null}_{\mathbb F_3}S$ is an upper bound on $\nu$. The Fox equations at $t=-1$ give $3^{1+c}$ colorings, including constants. Indeed in the lifted Wirtinger presentation each meridian edge has boundary $t-1$. Splitting off one edge, the differences span the kernel and give the Alexander module after imposing the lifted relations. At $-1$ the split edge supplies a free constant color, and the module specializes to the presentation by $S$. For general modulus $N$, Smith factors $s_j$ of $S$ thus give $N\prod_j\gcd(N,s_j)$ colors.

Diagram and matrix calculations agreed on 568 knots. Predicting a touch from nine colors and two crossings from 27 succeeded on 52 of 55. **12a_298**, **12a_594** and **12a_634** each give 27 colors and $(2,1,2)$. Among 446 silent sixth-root doubles there were 18 misses, all retained in the replay log. More ordinary moduli cannot suffice. **8_18**, **12n_388** and **11n_164** have identical primary polynomials and nonunit Smith factors $3,15$, so all ordinary counts agree. Their triples at $\pi/3$ are respectively $(0,0,0)$, $(0,-1,0)$ and $(0,-2,-4)$.

**Retained coordinates.** Write $B(\omega)(a+b\omega)=0$ in integer coordinates and let $N_m$ denote the kernel size modulo $m$ of
$$
 C=\begin{pmatrix}
 -V^{\mathsf T}&-V\\
 V&V-V^{\mathsf T}
 \end{pmatrix}.
$$
This follows from $\omega(a+b\omega)=-b+(a+b)\omega$. At an exact double the field kernel has dimension $\nu$ over $\mathbb Q(\omega)$ by the minors test. The rational nullity of $C$ is $2\nu$. If $\nu=2$ the four zero Smith entries give $N_m\ge m^4$. Thus $N_9<6561$ **certifies** one touch. The converse in this table is empirical.

| $N_9$ | Historical 55 | Silent 446 | All 524 | Exact $\nu$ in sample |
|---:|---:|---:|---:|:---:|
| 81 | 36 | 313 | 313 | 1 |
| 729 | 3 | 18 | 18 | 1 |
| 6,561 | 16 | 115 | 193 | 2 |

All 18 ordinary misses fall in the middle row. All 78 nonsilent controls fall in the last row. The count leaves the directions undecided and was designed after observing the errors.

**Counterexample for every fixed modulus.** Use the same $A$ and let
$$
 V(c)=\begin{pmatrix}0&A\\A^{\mathsf T}-I&\operatorname{diag}(c,0)\end{pmatrix},
 \qquad c\in\mathbb Z.
$$
The skew part is the standard symplectic matrix. Such Seifert forms can be realized on a disk with two interleaved pairs of bands. Starting with the standard basis of band cores, full twists change a diagonal entry by one with chosen sign, and a signed full clasp between two bands changes their two mutual linking numbers equally by one. These realize the entire symmetric difference from the initial form while preserving the intersection numbers.

For $tV(c)-V(c)^{\mathsf T}$ the off-diagonal blocks are $I+(t-1)A$ and $(t-1)A^{\mathsf T}-tI$. Each has determinant $\Phi_6$ and rank one at $\omega$, so the full determinant is $\Phi_6^2$. At $c=0$ the nullity there is two. The principal minor on $1,3,4$ is $-c(t-1)^3$, forcing nullity one for $c\ne0$. The first two basis vectors span an isotropic half-space so both contacts are silent. At $c=0$ the leading $4\times4$ block of $C$ has determinant one and the rational rank is four, hence $N_m=m^4$. Taking $c=m$ gives identical matrices modulo $m$ and different contacts. This includes $m=9$. Even a finite predetermined list of moduli fails by taking a common multiple.

**An adaptive repair.** For each input let $H_*$ be the product of the largest $2n-2$ squared row norms of $C$. Choose any $e\ge1$ with $3^{4e}>H_*$. Then at an exact sixth-root double
$$
 \nu=1\quad\Longleftrightarrow\quad N_{3^e}<3^{4e}.
$$
Only the forward implication remains. In this case the rank is $2n-2$. The product of the nonzero Smith factors divides every maximal nonzero minor and is therefore at most $\sqrt{H_*}$ by Hadamard's bound. Multiplying the gcds of these factors with $3^e$ and including two free coordinates gives $N_{3^e}\le3^{2e}\sqrt{H_*}<3^{4e}$. This proves the claim. In the 524 examples the least exponents satisfying this sufficient bound ranged from 3 to 24. They bound the precision needed in advance and can greatly exceed the sufficient precision observed afterwards.

**Why the second digit catches the eighteen misses.** A second integral computation explains the result. In this calculation the letter $A$ will denote a new alternating matrix. Put $T=D^{-1}V$, $W=T^2-T+I$. Since $\det D=1$ and $\omega-1$ is a unit,
$$
 B(\omega)=(\omega-1)D(T-\omega I).
$$
The last factor sends $a+\omega b$ to $(Ta+b)+\omega((T-I)b-a)$. Eliminate $a=(T-I)b$ by a unit pivot. The remaining equation is $Wb=0$. Thus $C$ is integrally equivalent to $I_n\oplus W$. This works modulo every $m$, even when the sixth cyclotomic polynomial acquires a repeated root.

There is more structure. Set $J=D^{-1}S=2T-I$. Then $J^tD=-DJ$ and $4W=J^2+3I$. Hence $A=DW$ is integral alternating. For $K=\ker(A\bmod 3)$ and $k=\dim K$, define
$$
 L(u,v)=\frac{\widetilde u^{\,t} A\widetilde v}{3}\pmod 3,\qquad u,v\in K,
$$
using any integral lifts. The numerator is divisible by three, and changing either lift adds a multiple of nine since both arguments lie in the kernel modulo three. Thus $L$ is a well-defined alternating form. If $r=\operatorname{rank}L$, then
$$
 N_3=3^k,\qquad N_9=3^{2k-r}.
$$
Indeed $v$ lifts to a solution modulo nine precisely when $Ay=-A\widetilde v/3$ is solvable modulo three. The image of $A$ modulo three is the annihilator of $K$ by skew symmetry and dimension. Solvability is therefore equivalent to $v$ lying in the radical of $L$. Each of the $3^{k-r}$ such vectors has $3^k$ lifts. In particular $r$ is even by splitting off alternating pairs.

An independent computation with the smaller matrix gave $(k,r)=(2,0)$ on 313 touches, $(4,2)$ on the other 18 and $(4,0)$ on all 193 two-branch double roots. The first digit alone still misses the same eighteen. Their lifting form has a nonzero pair, so not every first-digit solution continues. For **12a_298** use the stored basis and take $u=e_2+e_3+e_6$, $v=e_1-e_3+e_7$. Both $Au$ and $Av$ vanish modulo three, but $u^tAv=3$. Thus neither vector lifts. Of 81 first-digit solutions only nine lift, each in 81 ways. This explains the repair within the sample. It leaves intact the fixed-modulus counterexamples above.

For a touch $W$ has rank $n-2$. The Hadamard argument also permits using the smaller of $H_*$ and the product of the largest $n-2$ squared row norms of $W$. The reduced product alone lowered the sufficient exponent on 457 inputs, tied 32 and raised it on 35. Taking the better certified bound gives exponents from 1 through 24. The replay checks the lift ranks against direct modular elimination. It also checks the crossing form on $(T-I)b+\omega b$ for a rational basis of $\ker W$, using a complex independent pair in nullity two. All 524 nullities and silent versus jumping decisions agree with the inertia computation.


### What can be transported from the Dirac question

In a finite Hermitian path the signed spectral flow on a small interval bracketing an isolated event with nonsingular endpoints is $(R-L)/2$, taking an upward crossing as positive. This follows by subtracting the positive indices. Consequently both types of silent double have zero signed flow. An extra symmetry sometimes forces cancellation. The converse fails even for $\operatorname{diag}(u,-2u)$, whose trace for $u\ne0$ precludes conjugacy to its negative. Conjugation of the knot form relates $\theta$ to $-\theta$, which in general is a different point.

For comparison, consider the periodic two-component Dirac operator on the unit flat torus with real twists $(\alpha,\beta)$ and Sobolev domain $H^1$. Its Fourier block for mode $(j,k)$, in the $+i\partial$ convention, is
$$
 -2\pi \begin{pmatrix}0&p-iq\\p+iq&0\end{pmatrix},
 \qquad p=j+\alpha,\quad q=k+\beta .
$$
Squaring gives $4\pi^2(p^2+q^2)I$. Conjugating by $\operatorname{diag}(1,-1)$ negates the block. Thus the full nonzero spectrum pairs, its eta function vanishes by cancellation and continuation, and signed flow between invertible endpoints is zero. The kernel has dimension two at integral twist pairs and zero elsewhere. Yet on $p+iq=\rho e^{i\phi}$ for the zero mode, $0<\rho<1/2$, the positive line is isolated. Its periodic unit vector $v=(-e^{-i\phi},1)/\sqrt2$ has $iv^*\partial_\phi v=1/2$. Parallel transport has phase $\exp(i\pi)=-1$ while the eigenvalues remain constant on that block. This gives a concrete reason to record the path of the measured subspace separately from the scalar changes.

Another proposed identity, $\Delta\eta=2\,\mathrm{SF}$ without a variation term, fails already on the circle. For $-i\partial_\phi+a$ on periodic functions with $0<a<1$, the eigenvalues $j+a$ give $\eta(s)=\zeta(s,a)-\zeta(s,1-a)$. The Hurwitz value $\zeta(0,a)=1/2-a$ gives $\eta(0)=1-2a$. From $a=1/4$ to $3/4$ the change is $-1$ with no crossing.

The original spectral question also asked if Alexander and Jones data could come from one construction. There is a precise existing connection. Normalize the colored Jones polynomial $J_{K,N}$ to one on the unknot. Choose $\Delta_K(t^{-1})=\Delta_K(t)$ and $\Delta_K(1)=1$. The small-parameter theorem of [Garoufalidis and Lê, Theorem 1.3](https://arxiv.org/abs/math/0508100) gives, for complex $a$ sufficiently near zero,
$$
 \lim_{N\to\infty}J_{K,N}(e^{a/N})=\frac1{\Delta_K(e^a)}.
$$
The domain matters. Substituting a singular sixth-root character into that local limit is unjustified. A recurrence formulation acts on the entire colored sequence by $(Lf)_N=f_{N+1}$ and $(Mf)_N=q^N f_N$, giving $LM=qML$ by direct evaluation. Relating a specialized minimal recurrence to a character variety requires the additional hypotheses of the AJ program. No common Dirac realization of the knot signature and Jones sequence is established here.

The shared operation with a marked braid measurement is to compare the underlying path with a projection that forgets information. In this section the projection sends $(L,M,R,\nu)$ to $R-L$. The three plotted examples prove that its zero fiber already contains different contacts, and the order-four examples show why the larger record can still be insufficient. The algebra specifies exactly which missing measurement matters. It provides no identification of knots with atomic systems.

# 11. Mirror, reversal, Jones ties, and registration data

A root reading and a closed polynomial each forget part of the record. We now fix the presentation and ask what is preserved by a change of viewpoint, then by an interchange of two row names.

## 11.1 Transformation laws and unresolved branches

Planar mirror uses generator-wise inversion and normal-closure transport. Parameter reversal uses the shifted map $g_i\mapsto(g'_{\operatorname{incoming}'(i)})^{-1}$. Naive global inversion fails the repaired figure-eight controls. Height negation needs slot/basepoint conjugators. Failure of a bare assignment is a rewriting diagnostic, not proof that no common conjugate exists.

m14's new `PASS2-MirrorComparison.lean`, independently replayed by m6 and the coordinator, proves for height negation the explicit alternatives

$$
\operatorname{Same}P Q\ \lor\ \operatorname{Same}P Q.\operatorname{reverse},
$$

and the corresponding abelianized meridian equality-or-inverse alternative. It does **not** select the reciprocal/inverse branch or prove deck inversion. Full based-generator, normal-closure, arbitrary-basepoint, and cyclic-cover transports remain open, as does a Lean construction of the TTTF/Riley `ClassicalProjection` with compatible lift.

## Which tied switches give the same closed knot?

A transposition can preserve every entry of a switch table. Does this equality have an explanation in the complement or in the drawing? We first answer a finite version by exhibiting actual isotopies. We then keep the labels and ask how early the two histories can be distinguished.

### The finite question

A letter $s h$ denotes $\sigma_h^s$, with $s\in\{1,-1\}$. Order strands from the inner to the outer radius of an annulus. In a positive crossing the inner incoming strand passes over the outer one. For a word $w$ of length $n$, fix $i<j$ and $S\subseteq\{1,\ldots,n\}\mathbin{\backslash}\{i,j\}$. Write $w^T$ for sign changes at $T$. Compare $$\widehat{w^{S\cup\{i\}}}
       \qquad\hbox{and}\qquad
       \widehat{w^{S\cup\{j\}}}.$$ The depth of a reading is the least $|S|$ giving different answers, or $\infty$ if none does. Row labels are one-based. Forget the cut and the labels when comparing oriented closures.

### A second determinant calculation

We rebuilt the pair list from the braid words. Transport the ordered pair of incident colours $(a,b)$ to $(2a-b,a)$ at a positive row and to $(b,2b-a)$ at a negative row. These inverse blocks express the Fox relation that the two under-colours sum to twice the over-colour. Write $T$ for the full transfer on all positions. Closing gives $(T-I)c=0$. Eliminating intermediate colours uses only unit pivots. Adding or removing such pivots preserves the ideal generated by codimension-one minors, by expansion along the identity blocks. Each block fixes the constant column and preserves the alternating row. Modulo two the transfer is a single cycle on every saved word. Thus $T-I$ has corank one, by reduction and the constant vector. Its adjugate is a multiple of the constant column times the alternating row, so all cofactors have the same absolute value. Deleting the last row and column gives the ordinary Fox determinant. This route and the independent state sum agree on the entire persistent pair set.

For example $4_1=(-1,2,-1,2)$ has determinant 5. Switching row 1 or 2 alone gives 1 in either case. Switch row 3 as well and the readings are 3 and 1. By contrast, the first two positions of $3_1=(-1,-1,-1)$ remain tied under both possible further choices. A separate implementation using adjacent colour differences for three strands checked 2,260 pairs. In 357 further trials a generator and its inverse were inserted consecutively in words of length at most ten. No pair required two or more further changes to separate. These trials can repeat. Section 3.2 supplies the general depth bound for represented determinant tables.

**Finite theorem.** Among the 12,371 pairs from the 249 words in `braids.json`, the following tests give exactly the same 1,384 pairs.

1.  The determinant depth is infinite.

2.  The oriented closures are ambient isotopic for every common $S$.

3.  The marked letters are equal, say $s h$, and at least one of the following conditions holds.

    -   One open cyclic interval between the letters contains no letter of absolute index $h-1$ or $h+1$.

    -   The only occurrences of absolute index $h$ are $i,j$.

The third test implies the second for arbitrary braid words, including link closures. The second implies the first by isotopy invariance. The converse from the first to the third is a finite check. Every excluded pair has a separating determinant context of size zero or one. No inference of isotopy from scalar agreement is needed.

**First geometric argument.** After a cyclic recut the interval in the first condition gives a factor $U$ between the two letters. Each letter of $U$ commutes with $\sigma_h$, either as a power of that generator or by far commutation. Sign changes at other rows preserve this property. Hence both $\sigma_h^{-s} U \sigma_h^s$ and $\sigma_h^s U \sigma_h^{-s}$ equal $U$. Move the disjoint letters away and cancel inverse powers by Reidemeister II. The two recut words represent the same braid.

### Two crossings through a spherical collar

Suppose only two letters use the interface between lanes $h,h+1$. After switching either one their signs are $s_1=-s_2$. Place the rows at azimuths $0,\pi$, preserving cyclic order. All other letters act on the inner or the outer lanes separately. We exhibit a representative and an ambient isotopy. Intermediate links need not stay in braid position.

Write $c_1=e_x,\ c_2=-e_x,\ u_j=e_z\times c_j$ and take $\delta=1/10$ radian. In the spherical collar of radii 1 to 2, use the following two arcs near each $c_j$, with $0\le r\le1$. $$\begin{aligned}
 R &= 1+r,\qquad \theta_j=-s_j\pi r,\\
 p_j^\pm(r)&=R\bigl(\cos\delta\,c_j
  \ \pm\sin\delta\,(\cos\theta_j\,u_j+\sin\theta_j\, e_z)\bigr).
 \end{aligned}$$ At each radial end the two heights are zero and the endpoints lie at angular offsets $\pm\delta$. In projection along $e_z$ the offsets are $\pm\arctan(\tan\delta\cos(\pi r))$. The minus strand runs outward with strictly increasing azimuth. The plus strand runs inward with strictly increasing azimuth. The projected radius of either strand is $R f(r)$, with $f=\sqrt{1-\sin^2\delta\sin^2(\pi r)}$. Its derivative is at least $$\cos\delta-\pi\sin^2\delta/\cos\delta>0 .$$ Thus projected coincidence requires the same $r$ and then $r=1/2$. The angular derivatives there have opposite nonzero signs as functions of $r$, so the crossing is transverse. The outward strand has height $s_j R\sin\delta$ there and the other the opposite height. This gives exactly the prescribed sign.

The patches are disjoint. During these rows, all spectators have projected radii strictly below 1 or above 2, at height zero. At each end join the participating strands to ordinary circular lanes using disjoint radial graphs over azimuth, inside the unit ball on the inner side and outside the radius-two ball on the outer side. For instance, use distinct inner radii in $(1/4,3/4)$ and outer radii in $(9/4,11/4)$. Only the outermost inner lane and innermost outer lane need extend to the patch. Reserve separate small intervals for these extensions. Elsewhere realize each remaining row by an ordinary half twist in the adjacent lanes with height small enough to stay on the assigned side of the collar. This preserves the given order and creates no extra crossings. The representative is piecewise smooth and strictly monotone in braid angle along each oriented arc. For a smooth transverse braid, round the joins in disjoint crossing-free neighborhoods by interpolation as graphs over angle. This gives the same closed link by local isotopy.

**The ambient motion.** At time $t\in[0,1]$, rotate about $e_x$ by $-2\pi s_1 t$ inside the unit ball, by $-2\pi s_1t(1-r)$ at spherical radius $1+r$, and by zero outside radius 2. These maps are continuous across both spheres, preserve spherical radius and have continuous inverses by negating the angles. They give an ambient isotopy starting from the identity. At time one the inner ball returns pointwise. Since $c_2=-c_1$, the local angular effect in patch $j$ is $$-s_j\pi r-2\pi s_jt(1-r)\big|_{t=1}\equiv s_j\pi r\pmod{2\pi}.$$ This exchanges the two sign choices and fixes the other braid rows at the end. Orientations are carried along the arcs. The argument works for every common context and for interior and boundary interfaces.

**Independent boundary check.** For the last interface this is also the ordinary exchange move $X a Y a^{-1}\longleftrightarrow X a^{-1}Y a$, where $a=\sigma_{m-1}$ in an $m$-strand braid and $X,Y$ use only the first $m-1$ strands. The first interface reduces to the last by reversing lane indices, a half turn of the braid cross-section that preserves crossing signs. For comparison see L. Ng and D. Thurston, *Grid Diagrams, Braids, and Contact Geometry*, Section 2.2. One direct check uses $b=\sigma_m$ on the added strand. Cyclic recuts and conjugations are denoted by $\sim$. Then $$\begin{aligned}
 X a Y a^{-1}
 &\sim a X a Y a^{-2}
 \ \xrightarrow{\text{stabilize}}\ a X a Y a^{-2} b\\
 &\sim X a Y a^{-2} b a
 = X a Y b a b^{-2}
 \sim b^{-2}X a b Y a\\
 &= X a b a^{-2}Y a
 \sim a^{-2}Y a X a b
 \\ &\xrightarrow{\text{destabilize}}\ a^{-2}Y a X a
 \sim X a^{-1}Y a .
\end{aligned}$$ Here $b$ commutes with $X,Y$, and $aba=bab$.

### Enumeration and the separate phase controls

The following partition gives precedence to the commuting case. $$\begin{array}{lrr}
 \text{Geometric certificate}&\text{Pairs}&\text{Paired contexts}\\ \hline
 \text{Commuting interval}&1{,}148&517{,}174\\
 \text{Two occurrences, first interface}&21&7{,}908\\
 \text{Two occurrences, last interface}&158&102{,}916\\
 \text{Two occurrences, interior}&57&26{,}560\\ \hline
 \text{Total}&1{,}384&654{,}558
\end{array}$$ The permutation of each word is a single cycle, unchanged by sign switches. The enumeration covers 537,848 assignments and 8,657,086 paired contexts. The determinant and ordinary Jones measurements give the following minimum depths, with $\zeta_d=\exp(2\pi\mathrm{i}/d)$. $$\begin{array}{lrrr}
 \text{Reading}&0&1&\infty\\ \hline
 |V(-1)|&9{,}943&1{,}044&1{,}384\\
 V(t)\ \text{or}\ V(\zeta_7)&10{,}265&722&1{,}384\\
 |V(\zeta_7)|&10{,}049&938&1{,}384\\
 V(\zeta_5)&10{,}252&735&1{,}384
\end{array}$$ Of the 2,428 initial determinant ties, the complex seventh-root reading immediately splits 322 across 51 words and 307 individual switches. The magnitude splits 109 and also loses three earlier distinctions. The fifth-root value adds the 322 but loses 13 earlier distinctions. Of the 322 gains, 213 compare distinct reciprocal polynomials. For the saved $6_3$ word $(-1,-1,2,-1,2,2)$, switching position 1 or 5 gives $t+t^3-t^4$ or $t^{-1}+t^{-3}-t^{-4}$. These have equal magnitude on the unit circle. No specialization of the full polynomial distinguishes a persistently equal pair. Orders five and seven were selected retrospectively.

**Independent evaluation.** In `jones.py`, let $x$ be the negative-letter mask and $y$ the horizontal-smoothing mask. Count the circles $c(y)$ by alternating between fixed closure wiring and the local smoothing matching. With $\Delta=-A^2-A^{-2}$, the bracket is $$\sum_y A^{n-2|x\mathbin{\oplus} y|}\Delta^{c(y)-1}.$$ This is a convolution on the Boolean cube. The Walsh multiplier at frequency weight $b$ is $(A+A^{-1})^{n-b}(A-A^{-1})^b$ by factoring over bits. The second unnormalized transform contributes a factor $2^n$, divided out exactly. Integer magnitudes through these transforms are bounded by $2^{3n+\max c-1}$ using coefficient sums of the factors and the transform lengths. The code checks the exponent is below 63. Normalize by $(-A^3)^{-(n-2|x|)}$ and set $t=A^{-4}$. For prime order $d$, fold coefficients modulo $d$ and subtract the last residue from all others, using $1+t+\cdots+t^{d-1}=0$. Apply the same test to $V(t)V(t^{-1})$ for squared magnitudes. The common exponent shift in storage cancels in each comparison. Inverting every braid sign reflects the Laurent coefficients, as verified on the whole catalogue. This mirror check makes no choice of based meridian or deck action.

The signed, marked paths may distinguish two runs even when the final oriented closures are isotopic. The isotopies above have no requirement to preserve a reader, a marked time or the two marked rows during the motion. Neither the cardinality nor the converse classification is asserted for other catalogues.

### Linking the short experiment to the full enumeration

An independent implementation uses integer Laplace expansion after braid transport. For each of the 249 words it computes the empty, single and double values once, then withholds each label in turn and reconstructs all the incident coefficients by Theorem 1. All 24,742 directed recoveries agree. Among 12,371 unordered pairs the numbers with coefficient $0,1,-1$ are $5,288,3,913,3,170$. The outside-row test of §3.2 predicts exactly the 1,384 persistent pairs with no false predictions or omissions. Of the remaining pairs 9,943 split immediately and 1,044 require one more switch. Of those 1,044 the seventh-root test already separates 322 and leaves 722. The exhaustive contexts test the prediction independently of the transposition proof. A second computation builds the Gaussian integer bracket from the interlacement words. Its 537,848 full settings reproduce every Fox pair record and all 8,657,086 comparisons. Independent incidence checks include all 27,321 Fox and 19,997 checkerboard base cofactors. The nonunit Smith factors also agree for all 498 base comparisons with the two shadings. Mutating one incidence sign breaks the weighted orthogonality test at every one of these 2,579 catalogue sites. This control loses sensitivity at loops and bridges, where one of the two incidence columns vanishes.

Two notions which sound alike yield very different results here. A persistent pair is interchangeable in *every common context*. A zero $R$ means multiplicative factorization on *one square*. Exactly 1,380 persistent pairs have $R\ne0$, and four have $R=0$. Across all pairs there are 12,193 nonzero responses, 3,523 strict reversals of at least one conditional effect and 225 squares revealing a formerly flat effect. All 30 flat single switches become visible somewhere. For $4_1$ rows 1,3 the square $(5,1,1,3)$ reverses both effects. For $8_{20}$ rows 1,4 the square $(9,7,9,3)$ has $R=-2/5$.

Of 2,579 single switches, 2,331 decrease and 218 increase the determinant, with 30 unchanged. The exterior test $2\Gamma^2>1$ selects 606 decreases and 22 increases, since it requires the larger-to-smaller ratio to exceed $3+2\sqrt2$. The base, base with word length, and base with the multiset of signed exterior bins separate respectively 57, 177 and 237 classes. Sorted signed ratios, sorted absolute ratios and sorted single values each give 249 classes on these particular words. All twelve available contiguous same-sign braid replacements $aba\mapsto bab$ preserve the base but change the switched-value multiset. The first failure is $8_{19}$, starting at row 3. The remaining names and indices are in the replay. This test therefore cannot define a knot identifier.

## What the interaction components measure

The same four observations that test a context change have a graph-theoretic interpretation. Join distinct sites $i,j$ whenever $DD_{ij}\ne D_iD_j$. The following theorem concerns the resulting graph on *all* sites of a connected classical knot diagram. It uses no fitted threshold.

**Block theorem (ordinary proof).** Its connected components are the cycle-matroid blocks of either checkerboard graph. Here two edges are linked when they lie in a common minimal cycle, and the blocks are the equivalence classes generated by these links. A loop or bridge gives a singleton.

*Proof.* Write $B$ for the reduced vertex-edge incidence matrix of the checkerboard graph, $S=\operatorname{diag}(s_i)$ for the diagonal of incidence signs, and $L=BSB^T$. With $g=\det L$, put $u_{ij}=b_i^T\operatorname{adj}(L)b_j$. Applying the rank-two determinant identity to the two signed switches gives
$$
 g_i=g-2s_i u_{ii},\qquad gg_{ij}=g_i g_j-4s_i s_j u_{ij}^2 .
$$
If equality of absolute products hid a reversal of sign, it would imply $2g_i g_j=4s_is_j u_{ij}^2$, impossible modulo four since the determinants are odd. Thus an edge is exactly a nonzero off-diagonal $u_{ij}$.

Over the rationals set $P=B^T L^{-1}BS$. Then $P^2=P$ and $BS P=BS$, so $\ker P=\ker(BS)$. Its off-diagonal support is the interaction graph, since $P_{ij}=s_j u_{ij}/g$. A partition with no crossing edges makes this matrix block diagonal. Its kernel then splits by coordinate restriction. No vector of minimal nonempty kernel support can meet two parts, because either restriction would have smaller nonempty support. Minimal supports are the circuits of the graph, unchanged by signing columns.

Conversely, when no circuit crosses a partition, the column spans of the parts are in direct sum. Otherwise, choosing a column basis in each part produces a dependent union and hence a circuit meeting several parts. The connected graph has full reduced incidence row rank, so these bases together give coordinates in which $B$ is block diagonal. The matrices $L$ and $P$ then split as well, and changing the row basis of $B$ leaves $P$ unchanged. Taking the finest such partition proves the claim. $\square$

The distinction between a missing edge and a missing connection matters. The independent replay recovers one component in each of the 249 catalogue diagrams even though 178 of the 12,371 individual pairs have zero interaction. For the checkerboard computation, number the gaps across a braid starting from zero. A letter of index $h$ breaks just gap $h$ into successive regions. Give each piece the cyclically preceding occurrence of $h$ as name. One color joins the gap before and after that letter, the other joins gaps $h-1$ and $h+1$. A spanning forest gives fundamental cycles. Their vectors span the cycle space, so joining edges in each fundamental cycle suffices by the same minimum-support argument.

Splice two braid words by shifting generator indices in the second up by the strand count of the first minus one, keeping signs. The shared strand gives a connected sum. Deleting the joining vertex of the checkerboard graph makes the reduced matrix block diagonal. Thus determinants multiply, internal interaction differences scale by the other factor squared, and every cross difference vanishes. All $249^2=62{,}001$ ordered splices have two blocks, checked again here by graph construction in both colors. They account for $2579^2=6{,}651{,}241$ cross pairs. The original full-word determinant replay sampled 128 splices and tested all 25,371 double switches in that sample. Its six output tables and summaries, including the single and pair catalogues, were regenerated byte for byte.

Here are three closures of the same connected sum, all with determinant nine.

| Word | Block sizes | Edges |
|:---|:---|---:|
| $1,1,1,2,2,2$ | $3,3$ | 6 |
| $1,2,-2,1,1,2,2,2$ | $8$ | 19 |
| $1,1,1,2,2,2,3$ | $3,3,1$ | 6 |

Insertion of an inverse pair joins the two blocks. Stabilization creates a singleton. Reading off the prime decomposition of the unmarked knot from this diagram statistic would therefore be unsound. The archival adversarial tests also covered 5,008 multigraphs and 1,330,256 pairs in 52,052 one-component signed braid words. Their finite extent is distinct from the block proof.

## Testing least-cost switch plans

For a supplied word, fix its original positions, switch a subset once and then simplify by closure-preserving moves. This order of operations gives a tractable optimization problem. It provides an upper bound on classical unknotting number. A lower bound for fixed positions has no automatic force when diagrams may be changed before selecting the switches.

**Finite theorem.** The fixed-position minima $1,2,3,4$ occur on $79,131,35,4$ of the supplied words respectively. Their sum is $462$. The original descending schedules cost $811$ in total. Switching to a minimum plan improves 203 of them.

*Certificate and proof.* The new replay searches subsets by increasing cardinality. For an upper bound its states are cyclic words represented by their least rotation in lexicographic order. It cancels inverses, commutes generators of index difference at least two, and applies the braid relation or its signed variants. Writing $a,b$ for adjacent positive generators, the legal triples are
$$
 a^u b^v a^w=b^w a^v b^u,\quad u,v,w\in\{1,-1\},\quad u=v\ \text{or}\ v=w .
$$
The equal-sign cases are the braid relation and its inverse. Moving a factor of $aba=bab$ to each opposite side gives $a^{-1}ba=bab^{-1}$ and $aba^{-1}=b^{-1}ab$, and taking inverses supplies the other two. An extreme generator occurring just once can be rotated to the end and removed with that outer strand by destabilization. On removing the first strand, decrement the remaining absolute indices. Every stored path ends at the empty one-strand word.

For a lower bound all 4,563 strictly cheaper subsets are excluded. The determinant excludes 4,552. For each survivor expand both smoothings of each letter. In the convention used here the through smoothing has weight $A^\epsilon$ and the joined smoothing $A^{-\epsilon}$ for sign $\epsilon$. Multiply by $(-A^2-A^{-2})^{\ell-1}$ for $\ell$ circles and by $(-A^3)^{-\sum\epsilon}$ for writhe normalization. Each of the remaining eleven has a nonconstant polynomial. For example the unswitched $10_{124}$ gives $-A^{-40}+A^{-24}+A^{-16}$. These are valid exclusions because the unknot gives $1$ in both tests. A positive route requires its own certificate. $\square$

The original shorter-plan archive replayed successfully with 2,766 moves. The new independent search selected different switches in 46 cases and matched every optimum. Its 2,651 recorded moves count cyclic normalization implicitly. Seven additional stalled first searches at the successful cost are retained alongside their alternatives. The old solver stalled on positions $(1,3)$ of $10_{93}$ and used $(1,7)$ instead. In this replay the stalled choice itself succeeds. With indices starting at zero for the *current* least rotation, rotate left by the indicated amount, then operate at the front and normalize again. Let $B,C,K,E$ denote braid, commute, cancellation and removal of a unique extreme generator respectively. The route after the original one-based switches $(1,3)$ is
$$
\begin{gathered}
 10B,\ 1B,\ 3K,\ 4B,\ 3C,\ 2C,\ 8B,\ 1B,\ 8C,\\
 1B,\ 2E,\ 0K,\ 0B,\ 0B,\ 0E,\ 1K,\ 1K,\ 0E .
\end{gathered}
$$
The machine record uses zero-based switch positions as well. In particular a failed simplification is never used as a lower bound.

A separate diagram search recorded 2,790 certificates with 26,116 moves, then 14 with 387 moves. Its remaining search for a switched $10_{68}$ had stopped after 451,768 states. A later route used eight type-I deletions, three type-II deletions and twelve type-III moves. This resolves the switched diagram in question. A path of diagram operations supplies no clearance guarantee for a finite-thickness mechanism.

### A stricter screen and its failure modes

Does a more elaborate invariant reject additional candidate plans? In a different historical enumeration of 13,531 determinant-one rows at or below the recorded minimum or one switch beyond, the full Jones, two Alexander readings and two modular theta readings rejected exactly the same 52 rows. Eleven were below the minimum, nine at it and thirty-two one beyond. All 249 chosen witnesses passed. But among 500 oriented records there were 37 pairs tied on exact Jones and Alexander polynomials. An exact theta test distinguished 17. The remaining 20 ties at the tested arguments leave equality undecided. These results answer different questions about *rejection* and *discrimination*.

The retained checks include 360 exact versus modular comparisons with four inputs unavailable, 78 poles in 1,849 legal-move trials and ten abstentions alongside 239 comparable mirrors. No disagreement was recorded on comparable cases. Two timing replays on the same 6,533 candidates found the theta-first order slower by about 21 and 26 percent respectively. The absolute historical timings failed to reproduce.

**What a zero grid proves.** Here is the interpolation argument used by the older theta computation, conditional on the formula of Bar-Natan and van der Veen (arXiv 2509.18456, version 4, equations 2–6). Denote its crossing matrix by $A(T)$, its inverse by $G$, and its normalized determinant by $\Delta=T^e\det A$. For a word with $n_+$ positive and $n_-$ negative crossings write $n=n_++n_-$, $L=e-n_-$ and $U=e+n_+$. Only the incoming over-rows depend on $T$. A positive row uses powers $0,1$, a negative row powers $-1,0$. A determinant or cofactor takes at most one entry per row. Hence $\Delta$ and all entries of $\Delta G$ have support in $[L,U]$.

The three parameter families in this formula are $x,y,xy$. After multiplying by their determinant factors each term uses $\Delta$ or an entry of $\Delta G$ at each family, with no repeated inverse entry from the same family. Thus both variables contribute powers in $[2L,2U]$ before the explicit factors. Those factors after multiplication by $y-1$ have supports $[-2,2]$ and $[-1,2]$, respectively. In particular $(y-1)/(y^s-1)$ is $1$ or $-y$ according as $s=1$ or $-1$. It follows that
$$
 P=x^{2-2L}y^{1-2L}(y-1)\theta
$$
is a polynomial of bidegree at most $(2n+4,2n+3)$. Take distinct nonzero coordinates on each axis, avoid $y=1$, and require $\Delta(x)\Delta(y)\Delta(xy)\ne0$ at every pair. Vanishing on a $(2n+5)\times(2n+4)$ grid makes $P$ zero as a polynomial in $x$ at every chosen $y$. Each coefficient then vanishes at more $y$ values than its degree, so $P=0$. This proves the zero test under the given formula. It also permits precomputation of each shifted cofactor from $n+1$ nonsingular nodes.

The archival audit reported 78 diagrams and 66,728 nonsingular zero cells. The zero names and listed amphichiral names coincide among 12,965 records. Archived Lean checks cover literal counts, a generic interpolation implication and conditional symmetry statements. There is no Lean derivation here of the theta formula, the per-diagram evaluations or a universal chirality criterion.

Two defects limit extrapolation. The identity check in one certificate driver tested the ratio at $5$ alone despite a description mentioning $3,5,7$. And a fixed Laurent shift by $40$ with failure returning the root bound $4$ is unsafe. For
$$
 h=t^4-6t^3+9t^2-6t+1,\qquad \Delta=t^{-50}h
$$
that shift leaves negative powers, while $h(4)=-7$ and $h(5)=71$. A positive root exceeds the returned bound. This is a polynomial test of the routine, with no asserted knot realization. The earlier auditors reconstructed the bounds of the recorded 78 cases separately. A reproducible test should derive the shift from the support, compare the complete Laurent polynomial up to units and verify every denominator at its actual node.

The same precaution applies to the signed response threshold. For the odd integers $d=954010192448243$ and $e=5560378882949673$,
$$
 2(e-d)^2-(e+d)^2=3097915926946744>0,
$$
yet binary64 rounds the two products to equality. No current catalogue label changes. Exact integer comparison removes that numerical failure.

Finally a different experimental polynomial used roots $\exp(2iV_0/\pi)$ from the modified drawing potential $V_0=V-\sum_k(z_k\partial_k V)\log z_k$. A shift of $V_0$ by $\pi^2$ preserves these roots. On kink-free presentations of $4_1$ and $5_2$, numerical solutions before and after individual type-II and type-III moves agreed to 35 digits in the archived search. A type-I kink can instead force an argument ratio of $1$, giving $\log(1-1)$ in the differentiated dilogarithm. Completeness of the found critical points and a general invariant obtained from this search remain open.

**A second signature comparison.** Equal paths can coexist with distinct evaluations in the theta test of §11. In the pinned snapshot **13a_3542** and **13a_4018** have identical Alexander polynomials and the same two signature triples, $(0,-1,-2)$ and $(-2,-1,0)$. Track the signed braid visits starting from strand one, with a rotation of $-1$ at each intermediate return through the closure. The recorded words in order are
$$
 \begin{aligned}
 &(1,-2,1,3,1,-2,-2,1,3,-2,-2,-2,3),\\
 &(-1,2,-1,-3,-1,2,-1,2,2,-1,-3,2,2).
 \end{aligned}
$$
Their planar diagram traces agree with the supplied ones after cyclic shifts by 15 and two visits. Exact rational evaluation at $(2,3)$ gives
$$
 \theta_1=-13425402649/419904,\qquad
 \theta_2=-35220616193/839808.
$$
The historical comparison specified the mirror of the second knot. Reversing each generator sign in that input and evaluating again gives $\theta_1-\theta_{\overline 2}=-62071421491/839808$. For the original pair the difference is $2789936965/279936$. It is the original pair that agrees on the signed path. The three Laurent determinant controls at $2,3,6$ agree for all three runs. These finite comparisons identify a distinction at one admissible point and make no general claim about chirality.

Independent complex gains can erase a comparison only when both compared values are nonzero. If exactly one is zero, scaling cannot create equality. The alleged `6_3` README sign erratum is retracted: its polynomial and the CSV coefficient map are identical and reciprocal. The previously reported missing `tietze_certificate.py` was a path miss. The archived certificate exists and its abstract replay passes.

## Affine reporting corrections

The affine residual CSV has 222 rows, and 220 displayed residual strings fail exact subtraction because the fields were independently rounded. Two symmetric maxima occur:

$$
+0.00026523716576884316925114890279798724
$$

at forward $j=-28,X=0.378$, and its negative at reverse $j=28,X=0.322$. The summary selects the reverse case. Its `maximum_signed_residual_at_root_midpoints` field is therefore a selected-maximum-absolute residual, not the maximum signed residual. Both extrema and the rounding convention must be reported.

# 12. Recovering a marked history

We now reverse the experiment. Instead of asking what survives closing the braid, we hold its presentation fixed. First we construct a reader whose output provably distinguishes the histories. Then we ask how an actual sequence of poses can fail to provide the necessary marks.

## Which switch was made in the marked presentation?

In the trefoil word with three equal letters, switching the first or second gives cyclically identical words. The closures agree. A clock started before row one can still report which passage came early. We now quantify exactly how much of that record suffices on the saved words.

### Constructing the observation without using the switched indices

For each saved word of length $m$ we prescribe a piecewise linear chart for its braid, then embed the chart by $$(t,x,y)\longmapsto
 \big((R+x)\cos(2\pi t/m),(R+x)\sin(2\pi t/m),y\big),\quad R>0.$$ At row $a$, put $t=a-1+u$, $0\le u\le1$ and $v=\min(u,1-u)$. For the signed letter $s k$ use $$(x,y)=(k+u,s v),\quad(k+1-u,-s v).$$ Other strands stay in their integer slots at height zero. Endpoints join at equal slots, including the seam. The only projected coincidence in the open row is at $u=1/2$ and the heights there differ by one. This is a new realization of the archived braid data. We have no measured spatial trajectories for those 249 inputs.

In this rotating local chart place copies of the ideal native reader defined by the collision walls at all five possible stations $\ell=1,\ldots,5$. For each primitive outward normal $n$ test $$n\cdot(X,Y,0)\le\|n\|/(8\sqrt2),\qquad
 X=x-\ell-\tfrac14,\quad Y=y-h-\nu v.$$ The inradius, height $h$, load slope $\nu$ and cut are the same for every input. The readout is a list of side changes with faces, stations and times. The test receives neither candidate row index.

**Gate lemma.** For $(h,\nu)=(1/4,0)$ or $(1/8,1/2)$ there is exactly one passage per row, at station $k$. Positive rows enter through 29 and leave through 12. Negative rows enter through 12 and leave through 29. The closed intervals in row time are $$\begin{array}{lcc}
 &s=+1&s=-1\\ \hline
\text{fixed load}&[3/16,5/16]&[11/16,13/16]\\
\text{moving load}&[1/6,1/3]&[2/3,5/6].
\end{array}$$ *Proof.* Faces $9,12,26,29$ force $|X|+|Y|\le1/8$. Only a participating strand at station $k$ can reach that strip. It cannot be a spectator. The lower strand at any interior time has $Y<-1/8$. Of the upper strand's two halves, only $x=k+v$ can meet it. Write $X=v-1/4$ and $Y=(1-\nu)v-h$. The bounds on $X+Y$ give exactly the stated $v$ intervals. At their endpoints the other 33 faces are strict. One finite check for every $n=(b,c,d)$ with $D=bX+cY>0$ is $128D^2\le b^2+c^2+d^2$, with equality only for 29 at the lower end or 12 at the upper end (`marked.py`, function `contacts`). Convexity fills the interval. Negative rows read it in reverse. $\square$

**Failures under a different load.** For $\nu=1/2$ the necessary bound is $1/8\ge |X|+|X/2+1/8-h|\ge |X|/2+|1/8-h|$. At $h=1/4$ only $v=1/4$ remains. The active faces there are $\{9,18,19,29\}$, a single grazing event without entry. At $h=3/8$ the reader misses completely. Both settings give empty side-change streams. Reporting tangencies as an additional channel would define another experiment.

**First distinction.** For every tied pair $i<j$, the original letters agree, including sign. Changing either reverses its timing. For every common context the first unequal moving event occurs at $t=i-1+1/6$, and the first fixed event at $i-1+3/16$. Exactly one candidate enters then. Ignoring the times while retaining the ordered entry faces also suffices. Counting events per station fails on every pair. Across the catalogue the common station of $i,j$ is $1,2,3,4,5$ respectively in $900,259,150,70,5$ pairs. Dropping any station loses examples in this design.

![Two operations on a presentation. A and B show the outward strand heights in the two antipodal patches of the spherical collar for $s_1=1$ (solid) and $s_2=-1$ (dashed). C gives signed face events from the moving gate lemma. D counts unsplit pairs at empty context. The last row keeps the marked complex coefficient.](figures/collar.pdf)

### Cut, phase and the cost of forgetting either

Let $s_a=+1$ for early and $-1$ for late. Form the unnormalized coefficient $F_1=\sum_{a=1}^m s_a z^{a-1}$ with $z=\exp(-2\pi\mathrm i/m)$. For the two candidates, all other rows cancel. Thus, for every common context, $$|F_1^{(i)}-F_1^{(j)}|=2|z^{i-1}-z^{j-1}|
       =4|\sin(\pi(j-i)/m)|\ge4\sin(\pi/14)>0.89008 .$$ Here $m\le14$ on the tied words. Error disks of radius less than $2\sin(\pi/14)$ about the predicted values are disjoint in these units. This assumes calibrated phase, known cut, fixed gain, and correct row detection. One complex number aggregates an entire sweep.

| Record at empty context | Splits | Ties left |
|:---|---:|---:|
| Event count | 0 | 1,384 |
| First Fourier power of signs | 1,119 | 265 |
| All Fourier powers of signs | 1,140 | 244 |
| Cyclic signs | 1,212 | 172 |
| Cyclic signs allowing reversal | 1,140 | 244 |
| Cyclic signed generators | 1,310 | 74 |
| Cyclic signed generators allowing reversal | 1,263 | 121 |
| Cyclic signed visits with over/under | 1,306 | 78 |
| Same visits allowing reversal | 1,303 | 81 |
| Marked complex first coefficient | 1,384 | 0 |

A cyclic comparison minimizes over all rotations. Reversal here reads the stored list backwards, preserving the annotations. Signed visits trace the closed knot from slot one, naming sites in order of first appearance after each recut. This differs from rotating braid rows. First powers are compared by reducing the difference of the cyclic autocorrelation polynomials modulo the $m$th cyclotomic polynomial. All powers agree precisely when all cyclic autocorrelations agree, by Fourier inversion. Equality of two counts here implies no general phase retrieval theorem. In particular, $3_1$ with $i=1,j=2$ defeats every unmarked row of this table.

### One sweep with unknown changes elsewhere

The quantifier on the other switches matters. Suppose a word and two candidate rows $i<j$ with equal signed letters are known. We know the clock, cut, direction, normalization and gain of the gate. We receive **one** complex number from one sweep. We are told that exactly one of $i,j$ changed. Any subset of the other rows may also have changed. When comparing two explanations for that measurement, their additional subsets may be different.

Write $\beta_v\in\{-1,1\}$ for the original sign at row $v$, with $\beta_i=\beta_j=\beta$. The gate lemma reads the actual sign in the changed word. With $T$ the full set of changes, define
$$s_v(T)=\beta_v(-1)^{[v\in T]},\qquad
 F_k(T)=\sum_{v=1}^m s_v(T)z^{k(v-1)},\qquad z=e^{-2\pi\mathrm i/m}.$$
In particular, there are no generator-index weights or factors $1/m$. Fix $B=\{1,\ldots,m\}\mathbin{\backslash}\{i,j\}$. In a paired comparison with the same $S\subseteq B$, the difference is $2\beta(z^{j-1}-z^{i-1})$ for $k=1$. For the new question, compare the two sets
$$\{F_1(\{i\}\cup S):S\subseteq B\},\qquad
  \{F_1(\{j\}\cup T):T\subseteq B\}.$$
A decision correct for every allowed sweep is possible precisely when the sets are disjoint. The phase gap for a common background does not establish disjointness.

**Theorem (one complex reading).** For $m\ge2$ these sets are disjoint if and only if $m=p^a$ for a prime $p$ and $a\ge1$, and $i\equiv j\pmod{m/p}$.

**Proof.** Half the sign-vector difference between two explanations has polynomial
$$P(X)=\sum_{v=1}^m c_v X^{v-1},\qquad
 (c_i,c_j)=(-\beta,\beta),\qquad c_v\in\{-1,0,1\}.$$
Conversely, every vector of this form occurs. On each remaining row with $c_v\ne0$ prescribe signs $(c_v,-c_v)$ in the two explanations, and keep the same sign in both for a zero coefficient. Each prescription determines whether to switch the original $\beta_v$ in each explanation. Thus the equality to test is exactly $P(z)=0$.

Recall why one primitive root of order $d$ suffices for rational coefficients. Let $f$ be its monic minimal polynomial. For a prime $\ell\nmid d$, if the $\ell$th power has a different monic minimal polynomial $g$, then $fg$ divides $X^d-1$ and $f$ divides $g(X^\ell)$ over the integers by Gauss's lemma. Reduction modulo $\ell$ gives $\bar f\mid \bar g^\ell$, so their reductions share a factor. This contradicts squarefreeness of $X^d-1$ in that characteristic. Iterating over prime factors of a unit representative gives every primitive root. Hence the minimal polynomial is the cyclotomic polynomial $\Phi_d$.

For $m=p^a$ put $b=m/p$. Then $\Phi_m=1+X^b+\cdots+X^{(p-1)b}$. A multiple of degree below $m$ has a multiplier of degree below $b$ or is zero. Its coefficients are constant in each residue class modulo $b$. Opposite required signs in the same class preclude a tie.

Conversely, if some prime $p\mid m$ has $i\not\equiv j\bmod(m/p)$, put $-\beta$ on the whole residue class of $i$, $\beta$ on the class of $j$, and zero elsewhere. Each class sums to zero at $z$ by the geometric sum over a regular $p$-gon. This realizes a tie. If $m$ has two or more distinct primes, the least common multiple of the integers $m/p$ over its prime divisors is $m$, since every prime power in $m$ survives in one of them. Some such class separation therefore exists for all distinct rows. $\square$

**Two tests.** For $5_2=(-1,-1,-1,-2,1,-2)$ and $(i,j)=(1,2)$ the gap is two for common changes. Change rows $\{1,4,5\}$ in the first explanation and only row 2 in the second. The positive rows are then $\{1,4\}$ and $\{2,5\}$, each an antipodal pair. Both readings vanish. For $7_3$ of length eight, rows 1 and 5 remain distinguishable for all backgrounds. Rows 1 and 2 can be confused, for example by extra masks 156 and 172 respectively, with bit zero denoting row one.

![Positive rows for two explanations of a switch in the six-row example. The chord endpoints add to give half the first complex coefficient. The left comparison fixes all other rows. In the middle, different additional switches erase the distinction. At right, the exact one-sweep test on every persistent pair.](figures/fourier-context.pdf)

The exact enumeration gives 539 identifiable pairs and 845 ambiguities among the 1,384. The replay reduces monomials $X^{v-1}$ modulo $\Phi_m$ and sums their integer coefficient vectors for every binary sign string of each length $2$ through $14$. For each candidate pair it intersects the two sets of vectors obtained with opposite prescribed signs. It checks the criterion and records two extra masks for every ambiguity. This is independent of floating trigonometry. The common-background result still applies to all 654,558 paired contexts.

### How many frequencies suffice without the other rows?

**Theorem (fixed list, exact samples).** Fix a length $m\ge3$. For each word choose a list of complex Fourier coefficients before the pair is named. A decoder is given the word, the pair and the listed values. It must distinguish every persistent equal-letter pair when the additional changes can vary independently as above. In the worst case over braid words with connected closure the minimum list length is $\tau(m)-1$, where $\tau(m)$ counts the divisors of $m$. One frequency of order $d$ for each divisor $d>1$ suffices. Here order means $m/\gcd(k,m)$ for frequency $k$.

**Proof of sufficiency.** If two sign records agree on this list, their difference polynomial vanishes at all nontrivial $m$th roots by the primitive-root argument. Its degree is below $m$, so it is a constant multiple of $1+X+\cdots+X^{m-1}$. This contradicts the opposite entries at $i,j$. In fact, among unrestricted binary sign records the only remaining collision is the two constant records. One marked sign resolves that last ambiguity.

**Proof of necessity.** Omit order $d>1$ and take the degree-below-$d$ representative of
$$B_d(X)=\prod_{\substack{p\mid d\\ p\ {\rm prime}}}(1-X^{d/p})
                       \pmod{X^d-1}.$$
The subset sums of $d/p$ are distinct modulo $d$. For a prime $p$ in the symmetric difference, reduction modulo the full power of $p$ dividing $d$ kills all other terms but leaves $\pm d/p$. Thus the coefficients are ternary, and both signs occur. Repeat this block $m/d$ times by multiplying by $\sum_{r=0}^{m/d-1}X^{rd}$. At every $m$th root whose order does not divide $d$, the repeat factor vanishes. Every proper divisor of $d$ divides $d/p$ for some such prime, killing one factor in the block. At a primitive $d$th root no factor vanishes. Even the constant-frequency measurement misses this difference.

For odd $m$ use the two-strand word $\sigma_1^m$. For even $m$ use the three-strand word $\sigma_1^{m-1}\sigma_2$. Their permutations are single cycles. Every pair in the first run persists by commutation. Choose one positive and one negative coefficient in the repeated block and translate cyclically to put both inside that run. At most two shifts are forbidden by the one outside position. Translation preserves the vanishing frequencies, and an overall negation can set the two required signs. The sign prescriptions in the first theorem realize the translated block. Thus this same word defeats every list missing any nontrivial order. $\square$

For lengths through 14 the replay also verifies each block's exact vanishing orders and groups all binary records by the proposed frequency list. Each length yields one doubleton and otherwise singleton classes. The theorem concerns exact complex numbers in the specified measurement family. It supplies neither a uniform noise margin nor a lower bound on arbitrary binary measurements. Both theorems here are mathematical proofs with finite computational checks.

### Optimal additional readings for these comparisons

**Proposition.** Let $f$ be any response on subsets of $m$ named sites, $m\ge1$. Join $i,j$ when $f(S\cup\{i\})=f(S\cup\{j\})$ for all common $S$ avoiding both. Include isolated vertices. The graph consists of disjoint cliques. Write $b$ for their number and $r$ for the largest size. Given the word, fix one list of readings to separate both candidates on every edge in every common context. The minimum number of individual early/late rows is $m-b$. The minimum number of binary parity outputs of the marked sign vector is $\lceil\log_2 r\rceil$.

*Proof.* An edge means exactly that the transposition $(ij)$ preserves $f$. Subsets containing neither or both are fixed. Conjugating $(jk)$ by $(ij)$ proves transitivity. For each edge, the two observed binary vectors differ by $e_i+e_j$ over $\mathbb F_2$. Reading single coordinates requires and suffices to cover every edge. In a clique one can omit exactly one coordinate at optimum. For parity readings with matrix $M$, the edge is detected precisely when columns $i,j$ differ. Within each clique the columns must be distinct, requiring at least $r$ available tags. Assign successive binary tags in each clique, reusing tags across cliques. This attains the bound. $\square$

The 249 words have 2,579 rows and 1,611 classes. Summing per-word minima gives 968 individual rows or 414 parity outputs. The largest class has size nine in $9_1$, requiring eight rows or four parities. A separate exhaustive check tests the stored masks and row sets in all 654,558 tied contexts. Parities may use many inputs. These costs answer the pairwise marked question. The quantity $k(A)-\delta(A)$ concerns recovery of an entire determinant table from its abbreviated observations, a different task.

### An ordered integer history as a cut control



Use the ordinary even step $E(n)=n/2$ and odd step $O(n)=3n+1$. For $L=3^k$, $k\ge1$, the following legal paths exhibit the effect of the cut. $$\begin{array}{c|rrrr}
 EEO &4L/3 &2L/3 &L/3 &L+1\\
 EOE &2L &L &3L+1 &(3L+1)/2
\end{array}$$ Only the first drops strictly below $L$. The two words are cyclic recuts, hence give the same oriented closure under a fixed substitution of braid generators for $E,O$. Even with the cut retained, for $k\ge2$ the same $EOE$ starting at $2L-4$ passes through $L-2$, $3L-5$, $(3L-5)/2$. Its load differs. This checks logical dependence on initial data.

**A necessary boundary correction.** Take $E=\sigma_2$, $O=\sigma_1$ on three strands. The common permutation type above is a transposition, so these closures have two components. Both histories leave $[L,3L)$ if either direction counts, since $3L+1$ crosses the upper end. The distinction is a *downward* crossing.

For a one-component example use the cyclic recuts $EEEOEO$ and $EOEOEE$. Both permutations are three-cycles. Their exact histories are $$\begin{array}{r|rrrrrrr}
 &0&1&2&3&4&5&6\\ \hline
 EEEOEO&24&12&6&3&10&5&16\\
 EOEOEE&22&11&34&17&52&26&13
\end{array}$$ Again both leave $[9,27)$. Only the first drops below nine. The word and the initial value together determine a downward crossing. After any prefix with $a$ even steps and $b$ odd steps the current value has form $(3^b n+B)/2^a$. Initially $B=0$. An even step increases $a$ by one, and an odd step replaces $B$ by $3B+2^a$ and increases $b$. Writing $n=L+r$ gives the exact test $$(2^a-3^b)L>3^b r+B.$$ This is a control on the order and threshold convention. The braid reader's distances and times are calculated directly from its geometry.

For a finite check, start at integers 9 through 10,008, omit runs hitting 1, and group by initial and terminal base-three shell, initial parity and cyclic step word. At horizons $3,6,9,12$ respectively, $6,25,52,61$ groups mix a drop below the initial lower boundary with no such drop. Of these, $6,23,29,53$ even admit the same marked word with different decisions. Across the four horizons 90 selected pairs with distinct recuts include 31 whose three-strand permutation is a single cycle. The predicate is a downward passage. A path can leave through the upper boundary and still have no downward passage.

## How the 34 faces arise

The marked passages depend on the reader and on its frame. We derive the same instrument from equal-distance constraints and test which of its labels remain useful on continuous paths.

### Gap constraints and a fixed instrument

Take five ordered marks with fixed endpoints and four positive successive gaps $g=(g_1,g_2,g_3,g_4)^t$. Each positive pair difference is an interval sum. Use the isometric chart $\delta g=H\,\delta x$, $$H=\tfrac12\begin{pmatrix}
 1&1&1\\1&-1&-1\\-1&1&-1\\-1&-1&1
 \end{pmatrix}.$$ The columns are orthonormal and sum to zero individually. A collision has equation $w^tg=0$ with $w$ the difference of two interval indicators. A proper containment cannot give equality inside the positive orthant. Of the $\binom{10}2$ pairs, 20 survive this test. Removing duplicates up to sign leaves 15 equations. Add four gap-collapse rows $e_j$. Their projections $H^tw$ yield 17 unoriented directions. The only parallel identifications, up to signs, pair $e_1$ with $(1,-1,-1,-1)^t$ and $e_4$ with $(1,1,1,-1)^t$. This enumeration follows by taking the ten intervals $[i,j)$ for $0\le i<j\le4$ and reducing the integer vectors $2H^tw$ by their gcd and first nonzero sign.

For both unit normals $n$ of each direction take $n\cdot x\le1$. Each face is active since $x=n$ is strict on the other 33. The origin is interior. The normals span, so the intersection is bounded. The mesh in `nest/shape.raw` has 58 vertices and 90 edges, with 10 quadrilaterals, four pentagons and 20 hexagons. Intersecting independent triples of planes numerically recovers all 58 stored vertices within $6.3\cdot10^{-10}$ in Euclidean distance. The listed mesh and the ideal inequalities are distinct numerical conventions. In the wider 48-shape audit, 80 of 697 stored faces across five shapes have nonzero exact planarity residuals despite passing a $10^{-9}$ tolerance. All exact contact claims below specify their plane convention. Exact tuple lookup on the stored vertices under $(x,y,z)\mapsto(-x,-y,z)$ gives 29 transpositions. On the oriented face lists modulo cyclic rotation this same map gives 17 transpositions. Central inversion reverses the face cycles.

For a unit direction $N$, the first collision is the least positive $-w^tg/(w^tHN)$. For a valid starting point off all walls, minimizing over directions gives $\min_w|w^tg|/\|H^tw\|$ by Cauchy–Schwarz. A signed normal already attains this bound. Bending can still reveal a new *label* along a steered ray. The comparison of both minima on 12,178 five-mark Sidon inputs of spans 11 through 30 has maximum floating discrepancy below $5\cdot10^{-16}$.

**Two different uses of 34.** The separate integer ruler $(0,1,4,9,15,22,32,34)$ has 28 distinct positive distances. The first missing distance is 16. At span $D$ hold the endpoints fixed and try each choice of six internal marks, rejecting any repeated difference as soon as it appears. The 28 positive distances force $D\ge28$. For $28\le D\le33$ this exhausts all candidates with none surviving. At 34 the only survivors are the displayed ruler and its reflection (`controls.py`). The face count instead comes from the projected walls of five marks.

### What the angle samples actually contain

The Inward Eye and Knot Lab have different face orders. Eye 31 is Knot 5, with native normal $(1,-1,-1)/\sqrt3$. The knot scene applies $(x,y,z)\mapsto(z,y,-x)$ before yaw. The full conversion is in `angular/faces.csv`. We use the same directions for two experiments in different spaces.

Use the stored in-plane basis rows $A$, radius $r$, edge rows $B_j$, and flat unit normal $n$. On the ring set $$u=\tfrac34r(\cos\theta,\sin\theta)^t,\quad
 q_j=1+B_ju,\quad P=\prod_jq_j,\quad
 N=n+2srP\,A^t\nabla P .$$ This is the unnormalized normal to the height $-srP^2$. Maximize the positive rates $-w^tHN/(w^tg)$, retaining equalities. Their common normalization does not affect the winner. In the original discrete scan a new label must be a unique winner absent even from flat ties. Among 96 archived rulers, at sag $s=0.02$ three change a local first hit and none gains a new global label. At $s=0.08$ those counts are 69 and one. This covers $96\cdot34\cdot256\cdot2=1,671,168$ rays with numerical tolerances stated in `sector/rays.py`.

**The exceptional input.** The marks $(0,12,17,27,30)$ give $g=(12,5,10,3)^t$. On Eye 31 the flat winner $g_1=g_3+g_4$ occurs under two interval labels. The new winner is $g_2=g_3$. Here is a continuous test on the saved face, treating its decimal values as rational. With $t=\tan(\theta/2)$ the four factors have denominator $1+t^2$. Multiplying the rates by $(1+t^2)^7$ gives polynomials of degree at most 14 affine in $s$. At $s=0$ and $2/25$, both candidate rates are positive and each strictly exceeds all other rates except the duplicate of the first. The certificate checks a positive constant term, no real roots and positive degree-14 leading term for every required strict difference. The leading term covers $\theta=\pi$. Affinity extends the comparisons to the whole interval.

The difference of the two surviving rates is strictly in favour of the flat label at $s=0.042182842$ and has two simple roots enclosing a win for its competitor at $s=0.042182843$. Affinity from zero therefore brackets the onset. Root intervals over the rationals are in `sector/proof.txt`. At $4.2183\%$ the winning interval, approximately $(103.37059^\circ,104.01947^\circ)$, falls entirely between samples 73 and 74. A zero sampled indicator cannot encode it.

At $8\%$ the sector runs from about $40.54252^\circ$ to $190.16694^\circ$. The 256 sampled bits $b_j$ are one precisely at $j=29,\ldots,135$. With $\widehat b_k=\sum_j b_j\exp(-2\pi\mathrm i jk/256)$, the DC sum is 107. Pairing terms about index 82, or summing the geometric series, gives $-\arg\widehat b_1=115.3125^\circ$ modulo a turn. The plotted inverse uses only $k=0,\pm1,\ldots,\pm4$ and the factor $1/256$. Overshoot is a truncation effect. This example was selected after scanning the catalogue.

**An independent halfway test.** For homogeneous sextics in world coordinates the evaluations on the signed directions have rank 17 of 28. Adding a $45^\circ$ yaw gives rank 27 by exact elimination over $\mathbb Q(\sqrt2)$. The missing polynomial is proportional to $$D=xz(x^2-z^2)(x^2+z^2-10y^2).$$ It vanishes at both sets. On Knot 5 yawed by $\theta$ it takes the value $-8\sin(4\theta)/27$. Thus one measurement at $22.5^\circ$ raises the rank to 28. The matrix rows are the monomials $x^iy^jz^{6-i-j}$ for $i,j\ge0$, $i+j\le6$. This rank calculation concerns a specified finite function space. It does not reconstruct an arbitrary field or a knot.

**A positive ambiguity.** This null polynomial is harmonic by differentiation. On the unit sphere
$$|D|\le(1-y^2)^2|1-11y^2|/4\le1000/3267,$$
where the first inequality follows from $|xz(x^2-z^2)|\le(x^2+z^2)^2/4$ and the second by checking endpoints and critical points. Thus $1\pm D$ are positive and agree on both sampled frames. At the halfway reading they give $19/27$ and $35/27$. Even restricting to mixtures of squared cubic harmonics does not prevent this tie. Write $a=x^2+z^2$ and take the seven harmonic cubics
$$\begin{aligned}
v={}&(x^3-3xz^2,\ 3x^2z-z^3,\ x(a-4y^2),\ z(a-4y^2),\\
&\qquad y(x^2-z^2),\ 2xyz,\ y(3a-2y^2))^t.
\end{aligned}$$
Let $8M=\operatorname{diag}(5,5,3,3,30,30,2)$ and take symmetric $8C$ with off-diagonal entries $(1,4),(2,3),(5,6)$ respectively $1,1,-12$ and all other independent entries zero. Both $M\pm C$ are positive definite by strict diagonal dominance with positive diagonal. Expansion gives
$$v^t(M\pm C)v=(x^2+y^2+z^2)^3\pm D.$$
Factoring these matrices proves the claim without assigning a physical mechanism to either field.

## What a marked observation can predict

The same oriented trefoil, read from the same starting parameter, gives *sixteen consecutive identical signed words* in two runs. The next word changes at its third contact. Here we show exactly what extra reading predicts this change, and why any fixed number of past words can fail if the increment is allowed to shrink. These are assertions about a moving reader. No switch of an overpass is involved.

### A one-bit decision on a real edge

In the Knot Layers v4 convention, replace each stored vertex $(x,y,z)$ by $(z,y,-x)$. For the first three listed points $a,b,c$ of face $i$, set $n_i=N/(N\cdot a)$, where $N=(b-a)\times(c-a)$. We use the decimal vertices as rationals. At scale $s$ the closed detector has inequalities $n_i\cdot q\le s$. Number the faces from 1. Traverse $p(t)=(r\cos 2t,-r\sin 2t,0.78\sin 3t)$, where $r=1.32+0.78\cos 3t$ and $0\le t<2\pi$. Put $q=R_y(-\theta)p$, $u=\tan(\theta/2)$ and $s=0.627$. A positive face number means an entry and a negative number an exit. A shared edge gives one event carrying a set of faces. Contact without a side change is recorded separately. We omit event times from the word.

**Proposition (calibrated threshold).** On the strand arc $w=\tan((t-\pi/2)/2)\in[7/8,179/200]$ there is a unique entry for every $u\in[0.23,0.28]$. At $$0.264476955366397560978<u_*<0.264476955366397560979$$ the entry meets faces $27,30$ together. Below it the entry is on 27, above it on 30. Suppose $0.230\le u\le0.263$ and the next yaw increment is $2\arctan(1/64)$. Measure the perpendicular distance $d$ in face 27 from this entry to the edge with 30. The next entry is on 27 for $d>d_c$, on 30 for $d<d_c$ and on both at equality, where $0.02287753159<d_c<0.02287753161$.

**Proof.** Write $f_i=n_i\cdot q-s$. Clearing the positive factor $(1+w^2)^5(1+u^2)$ gives polynomials $P_i$ of bidegree at most $(10,2)$. For reproducibility the trigonometric numerators follow from $e^{it}=\mathrm i(1+\mathrm i w)^2/(1+w^2)$ and $e^{i\theta}=(1+\mathrm i u)^2/(1+u^2)$. The following are strict rational Bernstein coefficient checks across the entire rectangle, implemented in `windows.py`, function `arc`. Every other $P_i$ is negative. For $i=27,30$ the two $w$ ends have signs $+,-$, and $(1+w^2)\partial_w P_i-10w P_i<0$. Moreover $(1+u^2)\partial_u P_i-2uP_i$ is negative for 27 and positive for 30. Thus the unique roots $w_{27},w_{30}$ respectively decrease and increase in $u$. Entry is at the later root. Bisection of $w_{27}$ and evaluation of $P_{30}$ on its bracket give opposite signs at the two quoted bounds on $u_*$. Strict monotonicity gives the unique switch.

Put $v=n_{30}-(n_{30}\cdot n_{27})n_{27}/\|n_{27}\|^2$. The projection $q-f_{30}v/\|v\|^2$ satisfies the other 32 strict inequalities by the same coefficient test. The distance to the finite edge is therefore $d=-f_{30}(w_{27}(u),u)/\|v\|$ and decreases strictly. One step with half-tangent $h$ sends $u$ to $T_h(u)=(u+h)/(1-uh)$. Evaluating $d$ at $T_{-1/64}(u_*)$ by interval bounds on the squared distance gives the stated threshold. This proves the rule only on the specified arc, range and increment. $\square$

**First separating event.** Start at $u_0=1/127$ and $u_0'=1/97$. Apply $T_{1/64}$ repeatedly. All six contacts match at every frame $0$ through $15$. At frame $15$ both words are $(25,-5,27,-20,1,-12)$, but the distances are approximately $0.02385966405$ and $0.02044309981$. At frame $16$ the first word persists and the second replaces $27$ by $30$. Hence zero supplementary bits cannot decide these two futures from the past words alone. One threshold bit suffices on this pair. With exact absolute yaw supplied, the decision needs no new measurement.

The full words use four quarter-period charts $w=\tan((t-k\pi/2)/2)$, $0\le w\le1$. Dyadic subdivision discards a cell if one plane is strictly outside or every plane is strictly inside. An isolated event requires one active polynomial, opposite endpoint signs and a single sign variation in its Bernstein coefficients, with all others strictly inside. The positive-binomial change of basis and Descartes' rule give one simple root. The check aborts on unresolved cells. The actual words are in `marked_history.csv`.

On $u=0.2300,0.2301,\ldots,0.2630$, direct root order after advancing agrees with the distance decision in all 331 cases (179 on 27 and 152 on 30). The intervals $d\pm\epsilon$ straddle the threshold in $2,8,15,38$ cases for $\epsilon=0.0001,0.0005,0.001,0.0025$ respectively. All are retained in `seam.csv`. Using $h=1/48$ on run one or $h=1/128$ on run two reverses its forecast. The calibration matters.

![The two active faces in the archived shell, the decreasing distance in the 331-point sweep and the complete signed histories. A and B mark the current readings before the first disagreement. The horizontal line is the critical distance for this step.](figures/edge.pdf)

**Corollary (arbitrarily long word agreement).** For each finite $L\ge1$ there are two initial yaws and one common positive increment giving $L$ identical full words followed by different ones. Indeed on $0.264\le u\le0.265$ the full word is $(25,-5,\ast,-20,1,-12)$, where $\ast$ is the entry above. The function `strip` certifies this uniformly. It removes the special rectangle from the four charts and subdivides the remaining $w$ intervals with all yaw coefficients retained. On each root cell the single candidate has opposite endpoint signs and strictly monotone Bernstein coefficients in $w$ for every yaw, while all other planes are strictly inside. Take $\theta_*=2\arctan u_*$. Start at $\theta_*-(L+1/2)\delta$ and $\theta_*-(L-1/2)\delta$, with $\delta>0$ small enough to stay in the strip through step $L$. Steps $0,\ldots,L-1$ are below the switch. Step $L$ straddles it. This allows $\delta$ to depend on $L$. It gives no fixed-increment infinite ambiguity.$\square$

### When the complete outer record still fails

Shell multiplier $\lambda$ in the layered reader corresponds to support $0.57\lambda$ in the decimal-vertex convention. Thus $\lambda=1.10$ gives $s=0.627$. Contact parameters, world coordinates and coordinates painted on the moving face carry different information.

**A continuous turn.** Place the outer reader at zero or at $(0.20,0.05,0)$. Along the entire yaw interval $[0,45^\circ]$ the respective numbers of side changes are six and four.

$$\begin{array}{c|l|l}
\theta&\text{centered}&\text{shifted}\\ \hline
0^\circ&29,-5,27,-11,23,-12&22,-6,1,-7\\
22.5^\circ&25,-5,27,-20,1,-12&30,-6,1,-7\\
45^\circ&19,-9,30,-20,1,-12&31,-18,7,-12
\end{array}$$

Clear denominators on each quarter chart with $u\in[0,5/12]$, which contains the required half-tangents. Subdivide in strand parameter twice for each yaw subdivision. Discard cells certified outside or inside. In every remaining cell all possible active planes have strictly monotone Bernstein coefficients in the strand parameter, in a common direction. Thus the contact, even on an edge, has a locally unique continuation in yaw. Compactness gives locally constant count. The rational certificate takes 72 and 94 nodes respectively. Labels can change.

**A common point.** A centered shell with one unknown yaw has one equation per contact. For unrotated normal $(a,b,c)$, support $h$ and world point $(x,y,z)$ it is
$$A\cos\theta+B\sin\theta=C,\qquad
 A=ax+cz,\quad B=cx-az,\quad C=h-by.$$
Two independent equations determine yaw. A single equation can have two solutions. At outer face 9 take $t=2\arctan(5000039/10^7)$. Set $H=A^2+B^2$ and $D=H-C^2$. The data give $D>0$ and
$$(\cos\theta,\sin\theta)=(AC-\epsilon B\sqrt D,BC+\epsilon A\sqrt D)/H,\quad \epsilon=\pm1.$$
The yaws are about $148.46749^\circ$ and $149.46532^\circ$. The step with cosine $4095/4097$ and sine $128/4097$ keeps each sign test in the same quadratic field. Quarter-chart isolation, comparing squares of rational parts when signs disagree, verifies that both first entries are this point. For multipliers $1.10,1.05,1,0.90$ the stacks of signed words agree from step $-4$ through zero and differ at $-5$. The current outer word is $(9,-18,3,-33,8,-22)$. At the next step one run retains it and the other replaces $-33$ by $-28$. At multiplier $0.90$ the present first-entry half-tangents lie in $[2274387,2274388]/2^{22}$ and $[2271836,2271837]/2^{22}$. A second point separates them.

For another construction take yaw half-tangent $71/20$ and isolate the first face-9 hit. At this very point the plane equation in a variable half-tangent $v$ has coefficients $(A-C,2B,-A-C)$ in increasing degree. The other root is $20(A-C)/(71(-A-C))$, between $3.654881619$ and $3.654881620$. Subdivision over that interval and its one-step image verifies the same two possible next words.

**A shared set of four points.** Allow all six rigid pose coordinates. At the shifted center and identity rotation let $p_i$ be the four present outer hits, in order $22,-6,1,-7$. An alternative pose has these same four exact hits. Rotate either detector in the world about its own center by $8\arctan(1/64)$ around $y$. The first entry becomes 30 at the initial pose and stays 22 at the alternative. The remaining events stay $-6,1,-7$. A smaller reader of multiplier $0.90$ fixed at $30^\circ$ local yaw already distinguishes the initial positions through its two events $30,-18$.

Refine each original root bracket 50 times by rational bisection. Since $|dt/dw|\le 2$ and $\|p'\|<5$, the midpoint image with radius five times the bracket width encloses $p_i$. Take the alternative rotation $R$ from a quaternion proportional to $(1,x,y,z)$, with
$$\begin{aligned}
10^{17}(x,y)&=(500005399964107,-250002699982053),\\
 |10^{17}z-107209587891673|&\le10^4.
\end{aligned}$$
For center $c$ solve the first three plane equations for $u=R^tc$,
$$n_i\cdot u=(Rn_i)\cdot p_i-0.627.$$
The first three normals are independent. The fourth residual is continuous in $z$, with opposite strict signs at the two ends even with the point enclosures. Hence it vanishes somewhere. The resulting $c_x>0.20$. On this box, interval Bernstein subdivision isolates exactly four outer events containing the original brackets with all other planes strict, two inner events in brackets disjoint from their original brackets, and the stated different final words. The inner rotation uses a rational enclosure of $\sqrt3$. This establishes a simultaneous solution. Rounded pose coordinates would give only approximate coincidence.

**Local rank.** Let $g$ denote a rotated normal. For a translation $v$ and infinitesimal rotation $\omega$ about the center, differentiation gives
$$(g\cdot p'(t))\,\delta t=g\cdot v+((p(t)-c)\times g)\cdot\omega.$$
Each transverse contact on the known curve contributes one scalar row $J_i=[g^t,((p_i-c)\times g)^t]$. At the reference pose the four outer rows with the two smaller-shell rows are independent, both aligned and pre-turned. For the finite certificate scale each body normal to largest absolute coordinate one, approximate $J$ by the rational midpoint matrix $M$ on root brackets of maximum width $2^{-d}$, and use
$$\|J-M\|_\infty\le6(9\cdot2^{-d}+3\cdot10^{-18}).$$
This follows from the speed bound, normal norm bound $\sqrt3$ and 18-decimal radical enclosure. Multiplying by $\|M^{-1}\|_\infty$ gives upper bounds $0.00593$ and $0.000305$, both below one. Nesting is checked by expressing each pulled-back outer normal as a positive combination of three inner normals and comparing their supports, with clearance above $0.019$. The submersion theorem gives a two-dimensional family of identical outer hits locally. The inverse function theorem gives local uniqueness after adding the two inner readings. Independent unknown motions of the layers would change that conclusion.

In Euclidean translation and radian coordinates the reciprocal smallest singular value of $\operatorname{diag}(1/(g_i\cdot p'_i))J$ falls from about 1144.90 to 38.04 after the inner turn. That choice improved 124 of 128 paired simulated noisy fits, but only 11 of 46 centered yaw sensitivities. In the 300-transition panel at parameter rounding 0.001 radians, the outer fit got 292 next words right and the four-shell fit got 298. Eight old errors disappeared, two new ones appeared. At tenfold coarser rounding, four of 250 agreements were wrong. On a separate full-circle sweep the coarse fits scored 298 and 329 of 360 with ten wrong agreements. The same trajectories recur across settings. Neither their agreement nor a locally well-conditioned fit guarantees the next word globally.

### An inverse problem with two rings

For coprime positive $p,k$ consider the uniform torus model
$$x+\mathrm i y=(1.32+0.78\cos kt)e^{-\mathrm i pt},\qquad Z=0.78\sin kt.$$
Equal positions force both $p\Delta t$ and $k\Delta t$ to be multiples of $2\pi$, proving injectivity modulo the period. The positive radius and nonzero angular speed give regularity. Every detector depending only on radius and height loses $p$ at fixed $k$, even when the whole function of time is retained.

**Proposition.** With known vertical direction and calibrated height, the complete unordered slice at $Z=0.26$ determines $k$ and the magnitude of $p$, up to a common planar rotation or reflection. For $k=1$ supply the center as well.

**Proof.** Put $a=\arcsin(1/3)$. The outer and inner solutions have $kt=a+2\pi j,\pi-a+2\pi j$ respectively and radii $1.32\pm0.52\sqrt2$. Both rings advance by a primitive $k$th root. Half the number of points gives $k$, and for $k\ge2$ their centroid gives the center. Choose any unit directions $u_o,u_i$ on the two rings. With $\beta=\pi-2a$,
$$W=(u_o/u_i)^k=e^{\mathrm i p\beta},\qquad
 e^{\mathrm i\beta}=(-7+4\mathrm i\sqrt2)/9.$$
Both vertex choices and the common rotation disappear. A root of unity would have algebraic-integer sum with its inverse, whereas this sum is the rational noninteger $-14/9$. Consequently different $p$ give different answers, even allowing conjugation for a reflection, since equality after conjugation would require $(p+p')\beta$ to be an integral number of turns. The signed winding requires handedness. $\square$

At heights zero and $0.39$ this statistic reduces to $(-1)^p$ and $e^{2\pi\mathrm i p/3}$. The choices $p=1,7$ with $k=3$ collide. One ring alone up to rotation gives no $p$. A noncoprime pair retraces a reduced image. Exact recovery for unbounded $p$ has no uniform noise margin by pigeonholing infinitely many ratios on a circle.

For $p\le512$ the squared chord between candidate ratios is $2-2T_d(-7/9)$ with $d$ an absolute difference or sum of distinct candidates and $T_d(\cos u)=\cos du$. The recurrence $a_0=1,a_1=s,a_{j+1}=2sa_j-81a_{j-1}$ gives $a_j=9^jT_j(s/9)$. At $s=-7$ the least chord over $1\le d\le1023$ occurs at 416 and exceeds $0.000969842710050653$. Errors below $0.00024246/k$ radians per centered direction move the ratio by less than half that separation. With marked axes the first downward zero at $\pi/k$ identifies $p$ modulo $2k$ within angular error $\pi/(2k)$ strictly. For candidates in that residue the first upward $0.26$ direction gives squared chords $2-2T_j(7/9)$ for $1\le j\le255$, minimized at 37. The chord exceeds $0.015189924848330830$.

For $p=1,2,4,5$ at $k=3$, the first downward zero gives quadrant signs $(+,-),(-,-),(-,+),(+,+)$. Each direction has clearance $\pi/6$ from the nearest axis, hence parameter error below $\pi/30$ suffices. At error $-\pi/30$ candidate 5 hits an axis. The side gate $y=0,x>0$ gives exactly $p$ downward hits with $y'=-pr$, counting the seam once. One calibrated velocity gives $p=-(xy'-yx')/(x^2+y^2)$. These repairs rely on the uniform clock. We next break that assumption.

### A hidden turn and a side observation

Use the same meridian $r=1.32+0.78\cos 3t$, $Z=0.78\sin 3t$. With $x=t/(2\pi)$ write $X+\mathrm iY=r\exp(2\pi\mathrm i L(x))$. Set $H(v)=10v^3-15v^4+6v^5$ on $[0,1]$ and extend by the endpoint constants. For $j=\lfloor 3x\rfloor$ the three saved curves have lifts $$L_A=-x,\qquad L_B=-x+2\{j+H(18x-6j-4)\},\qquad L_C=-5x .$$ Their signed windings about the marked axis are $-1,+5,-5$. To see that $B$ is embedded, $L_B-5x$ is a twice continuously differentiable function of meridian phase $3x$ modulo one. Add that function to the azimuth in turns of the uniform $(5,3)$ curve, scaled by a parameter from zero to one and a smooth radial cutoff equal to one at tube radius $0.78$, supported between radii $0.4$ and $1.1$. The torus has major radius $1.32$. The map extends by identity, has inverse by subtraction, and the uniform curve is embedded by coprimality. Curve $C$ reverses the azimuth of that uniform model.

The six positions and parameter derivatives of $A,B$ agree on each horizontal section $Z=0,0.26,0.39$, since the ramps lie below $-0.78\sqrt3/2$. Even at the bottom the three tangency positions agree because $H(1/2)=1/2$, although the velocities differ. More generally any finite prescribed list of horizontal levels can be defeated by compressing the ramp into an interval of meridian phase avoiding all their preimages, with the same total advance. This permits unbounded angular speed across examples.

At $Z=-0.78\cos(\pi/12)$, let $W$ be the outer unit direction divided by the inner unit direction, cubing the ratio to remove the choice of point on either three-point ring. The two ramp arguments are $1/4,3/4$. Since $H(1/4)=53/512$, the inner and outer shifts are $+53\pi/128,-53\pi/128$ modulo $2\pi$. Thus $|W_B-W_A|=2\sin(31\pi/128)$. This compares coordinates directly.

The side gate $Y=0$, $X>0$ counts an increasing azimuth as positive. At the marked seam $A,B$ cross backwards once. On each ramp $L'_B=-1+1080v^2(1-v)^2$ changes sign from negative to positive and back. Throughout ramp $j$ the lift lies between $2j-1$ and $2j+2$, starting below $2j$ and ending above $2j+1$. Both integer levels are crossed once, forward. Off the ramps there are no other events. The first extra contact occurs at $x\simeq0.23686954607$. Curve $C$ crosses backwards five times. Exact rational brackets appear in `side_hits.csv`. Recutting cyclically permutes the event list. Reversing traversal reverses it and negates each sign.

**Sampling control.** Summing principal increments in $[-1/2,1/2)$ on 120 equally spaced times from zero reports $-1$ for $B$. On 126 samples, shifting by a quarter *cycle* gives $+5$ while a quarter *sample step* still gives $+2$. For a common schedule exact on all three curves, 18 samples suffice and are necessary for this estimator. Take $x=j/3+(4+v)/18$ modulo one for $j=0,1,2$ and $$v\in\{0,9/25,1/2,16/25,182/75,316/75\}.$$ Every absolute lift increment is at most $67/135<1/2$ by direct substitution. Dropping the last two positions per sector gives $-2$ on $C$. Conversely, exact recovery of $C$ forces every gap to be at most $1/10$ since all its wrapping corrections are nonpositive. Then every correction for $B$ is nonnegative, so every increment must be less than $1/2$. In each ramp the open strip $1/5<v<4/5$ has time width $1/30$. The nearest samples bracketing the whole strip are at most $7/30$ apart. Its advance between those samples is at least $2[H(4/5)-H(1/5)]-7/30>3/2$. Thus at least three samples lie strictly inside each strip. The last such sample to the next strip's first spans more than $3/10$, requiring at least four steps. Counting the internal and intervening steps gives $3(2+4)=18$. This is a model-specific sampling result. Axis winding alone does not classify knots.

![Two independent angular records. A shows the first ramp of the hidden lift and the two increasing side crossings there. B shows the measured indicator and its nine-mode Fourier reconstruction on the original gap reader. Shading marks the continuous winning interval.](figures/windows.pdf)

### Contacts, clearance and the reference frame

**A missed entry and exit.** At scale $0.57$, center $(c,0,0)$ and local-to-world quaternion proportional to $(1,1/2000,1,-1/2000)$, face 17 has residual $$f_{17}=\frac{3999999(c-p_x)+4000p_y}{4000001}-0.57.$$ For $c=2.6700008$ its two simple zeros occur at $t\simeq0.00018640258347,0.00035834446896$. The check in `grazing` isolates all real roots after clearing $(1+w^2)^5$ for $w=\tan(t/2)$, checks the leading coefficient at $t=\pi$, and proves all 33 other planes strictly inside on $0\le w\le1/3840$. The interior is the single open interval between the roots. A uniform 11,520-step grid from zero misses both events. A half-step shift detects the interior. With unknown common offset, four quarter-spaced grids suffice and three arbitrary starts fail, because the interval has length strictly between $1/4$ and $1/3$ of a grid period. For a single grid the minimum for every phase is 36,543 by comparing the interval length with one grid spacing. Changing $c$ to $2.6700009$ gives no contact. Setting the two small quaternion entries to zero and $c=2.67$ gives a single double touch at the seam, with no side change.

**A spherical control.** Replacing the polyhedron by a sphere need not cure missed hits. The sphere of radius $0.71$ centered at $(2.8099994,-0.0013,0.0007)$ has entry and exit near $0.00014178598769$ and $0.00027496146724$. Substituting the rational half-angle chart in the squared-distance equation and isolating gives two brackets of width $10^{-16}$ at lower endpoints $0.0001417859876928$ and $0.0002749614672356$ in $t$. The least uniform sample count ensuring a strictly interior point for every phase is 47,180. At 11,520 steps only about $0.24417$ of phases catch it.

### A positive Fourier bound for an empty window

Put one unit atom at each distinct contact parameter and count the seam once. An edge event with two addresses contributes one atom. For integer $k>0$ write $M_k=\sum_j e^{\mathrm i kt_j}$ and $M_0$ for the total. For a closed circular arc of center $c$ and half-width $0<w<\pi/k$ put
$$P(t)=\frac{1+\cos k(t-c)}{1+\cos kw},\qquad
 U=\frac{M_0+\operatorname{Re}(e^{-\mathrm i kc}M_k)}{1+\cos kw}.$$
The cosine decreases on $[0,\pi]$. Hence $P$ majorizes the closed-arc indicator and is nonnegative outside it. Its sum is $U$, so $U<1$ proves emptiness. Entry and exit signs would invalidate this comparison. If both endpoints avoid the surface and every event is transverse, a crossing flips the inside bit. With equal endpoint states $U<2$ proves emptiness. With different states $U<3$ forces exactly one under consistent premises. A tangent can break this parity argument for contact counts.

For the marked trefoil put $a=1.32,b=0.78$ and choose a centered sphere of squared radius $a^2+b^2+2abq$, $0<q<1$. Subtracting this from the squared norm gives $2ab(\cos3t-q)$. The six contacts occur at $\pm\arccos(q)/3+2\pi j/3$ for $j=0,1,2$. Thus $M_3=6q$, $M_6=6(2q^2-1)$, and all other moments of orders one through five vanish. At center zero take $k=6$ and $D=1+\cos6w=2\cos^2 3w$. Then $U=12q^2/D$. The nearest pair is outside, on the ends, or inside according as $D$ is greater than, equal to, or less than $2q^2$. At $q=1/1000$ the exact comparison is

$$\begin{array}{c|r|rrr}
D&U&\text{open}&\text{half-open}&\text{closed}\\ \hline
1/83250&999/1000&0&0&0\\
3/250000&1&0&0&0\\
1/100000&6/5&0&0&0\\
1/500000&6&0&1&2\\
1/1000000&12&2&2&2
\end{array}$$

In the first row numerator and denominator errors of sum below $1/83250000$ preserve the strict certificate. It requires the full moment, including contacts that a coarse sampler might miss.

**Two obstructions at degree five.** Put weight $1+q$ at each vertex of a unit regular triangle starting at angle zero and $1-q$ on the triangle rotated by $\pi/3$. This positive measure has the same moments through order five, but at least $1+q$ mass in the arc. No trigonometric majorant of degree five can certify emptiness by an integral below one. The comparison measure has noninteger weights. For a unit-weight example put $q=0$, giving a regular hexagon offset by $\pi/6$. Set $\cos(6c)=1-333/10^8$ and $D=2000/10^8$, taking principal angles divided by six. The bound again gives $999/1000$. Rotate the parameters to place a vertex at $c$. The six atoms and vanishing moments of orders one through five persist, while the arc now has a contact. This last operation changes the parameter reference.

### Clearance under changes of frame

**An attached crossing.** For $a=0.17324$ label the four ports clockwise in the listed order $(-a,a,0),(a,a,0),(a,-a,0),(-a,-a,0)$ as $A,B,C,D$. The square bipyramid with tips $(0,0,\pm0.19)$ contains the arcs $(\pm av,av,\pm0.115\cos^2(\pi v/2))$ for $|v|\le1$ by the mean value bound $\cos^2(\pi v/2)\le(\pi/2)(1-|v|)$. The carrier radius is below $0.246$. Extend a core turn of angle $\alpha$ to radius $r$ by using $\alpha\max(0,\min(1,(0.280-r)/0.034))$. Every intermediate map preserves radius, has inverse by negating the angle and fixes the exterior from $0.280$ onward. This is an ambient isotopy for any initially embedded attached strands. The exact plane norms are below $1.000001$, so throughout the motion the carrier has clearance above $0.323999$ and the moving region above $0.289999$ from the centered shell of scale $0.57$. Stationary leads may cross the detector intentionally.

A world $z$ quarter-turn followed by a world $x$ half-turn gives port strings $DABC$ then $ADCB$. Undoing $x$ then $z$ retraces every point. Undoing $z$ then $x$ leaves $CDAB$, even though all slots fit. For a separate square rotating in a cube of half-width $1.2a$, the clearance $a(1.2-\cos t-\sin t)$ is positive at both ends of the quarter-turn and negative halfway. Endpoint fit alone therefore fails.

**A bearing control from the named paths.** In the $z=0$ chart let $q=\sin(\pi/8)/\sin(\pi/4)$, $a=\sqrt q$, $b=a e^{\mathrm i\phi}$. Path $AB$ follows $ta$ then $(a+tb)/(1+t\bar a b)$, $0\le t\le 1$ on each leg. Interchange $a,b$ for $BA$ and rotate copy $j$ by $\mathrm i^j$. At both $\phi=3\pi/8$ and $7\pi/8$ the argument of $1+q e^{\mathrm i\phi}$ equals $\pi/8$ by $q\sin(\phi-\pi/8)=\sin(\pi/8)$. Thus the endpoint bearings of $AB,BA$ are $\phi/2\mp\pi/8$. The two sets of eight bearings coincide, so every common subsequent rotation gives the same unlabelled film of extended rays. Yet $AB0$ at the first setting and $BA3$ at the second both point at $\pi/16$ with different radii. Their squared radii $2q(1+\cos\phi)/(1+2q\cos\phi+q^2)$ give a first radius above $0.93$ and a second below $0.54$. These bounds follow by squaring the half-angle radicals. The first endpoint is beyond the $0.57$ shell by face 4, whose first coordinate exceeds $0.90$ and second is positive. The second endpoint is inside by the plane norm bound. The finite paths and their extrapolated directions therefore answer different questions.

### Two faces missed at every sampling rate

Following a named path and covering a detector are different tasks. For the eight extended unit bearings $\theta_j=\pi/16+j\pi/4$ of the planar pattern, rotate first by a positive quarter turn about $z$ and then by a positive half turn about $x$. Undo these steps in reverse. Which faces can ever win? Use the supporting planes $n_f\cdot d=1$ in the chart $(z,y,-x)$ of the saved vertices, computed from the first three ordered vertices of each face. The maximum support gives the first boundary on the ray. These rays are extended beyond the ends of the physical segments.

**Claim.** The entire sweep misses faces 8 and 25. A single separate tilt of $-45^\circ$ from home restores both.

*Proof.* For 8 the coefficient signs are $+,+,-$ and their magnitudes lie in $(.576,.578)$. For 25 negate the direction and the corresponding competitors. These bounds follow by rational cross products in the replay. For $x\le0$ the best of the four $yz$ diagonals gives at least $.706(|y|+|z|)$, beating the target. For $x>0,z\ge0$ an $xy$ diagonal gives at least $.706(x+|y|)-.001z$. This eliminates the entire first leg. In the second leg $x$ is fixed. A negative $z$ requires a negative starting $y$, so a positive $x$ is below $.196$ or above $.831$. In the former case $|y|+|z|>.980$ and $.578(.196)<.128(.980)$ gives the diagonal win. In the latter $|y|+|z|<.787$ and face 4 (opposite competitor 21) wins by at least $.326x-.277(|y|+|z|)>0$. Undoing the sweep adds no directions. The restored winners each have support lead above $.123$. The rays to those faces are shared by different names before and after the exchange. $\square$

![The 160 ray tests on the fixed mesh. Each square marks at least one winning ray. The six teal rows together with the separate orange row cover every face. The two shaded columns are missed throughout the original continuous path.](figures/face-cover.pdf)

For the 19 ten-degree frames from zero to $180^\circ$ and the extra tilt, the minimum is seven frames. Each supplies at most eight faces and the extra frame is forced. Enumerating subsets gives no five- or six-frame cover and 40 seven-frame covers. The choice $50,70,90,110,150,180,-45$ degrees has a best witness on each face with lead greater than $.01466$. Since $\|n_f\|<1.000001$, a directional error at most $.007$ cannot reverse any of those winners on this exact mesh. Plane uncertainty is separate.

### Five views determine a quartic and seven correct a damaged view

Suppose instead that the eight rays read a common calibrated homogeneous quartic $F$ at fixed time and radius. Write $e=(1,0,0)$ and $v_j=(0,\cos t_j,\sin t_j)$ for the seven tilts above. If two fields agree on one complete view, their difference $P$ restricted to $Xe+Yv_j$ vanishes on four lines, so is a multiple of
$$
B(X,Y)=\operatorname{Im}\big(e^{-\mathrm i\pi/4}(X+\mathrm iY)^4\big).
$$
The coefficient of $X^4$ in $B$ is $-1/\sqrt2$, so the multiplier is fixed by $P(e)$ and common to all agreeing views. The coefficient of $X^3Y$ in $B$ is $4/\sqrt2$, while that in $P$ is $\nabla P(e)\cdot v_j$. A nonzero level of a linear functional meets a circle in at most two points. Three views force the multiplier to vanish. The polynomial is then divisible by each agreeing plane equation $z\cos t_j-y\sin t_j$. Five distinct factors force $P=0$. The product of four plane equations proves sharpness. With one damaged whole view any two candidates fitting six of seven agree on at least five and hence coincide. The evaluation rank is 15, the number of monomials, so 15 independent scalar rows suffice and fewer are impossible for linear samples.

For the unscaled monomial basis, interval checks on all 21 five-view matrices $A$ give numerical left inverses $L$ with $\|I-LA\|_\infty<10^{-8}$ and $\|L\|_\infty/(1-\|I-LA\|_\infty)<75$. Substitute $c=LAc+(I-LA)c$. Two fields fitting six views each within $\epsilon$ then differ by at most $150\epsilon$ in coefficient maximum norm. A face name alone supplies none of these scalar values. This is a separate calibration from the 17 axes of the original sextic reader.

### Vertex and face actions on this mesh

The stored object has 58 vertices and 34 directed faces. Exact tuple lookup gives:

- $z:(x,y,z)\mapsto(-x,-y,z)$ has **29 vertex transpositions**, beginning $(1,58)$;
- its induced directed-face action has **17 transpositions**, exactly the README list $(1,19),(2,18),\ldots,(17,34)$, with cyclic shifts allowed;
- central inversion has 29 vertex transpositions and sends every directed face to a reversed directed face.

Thus the older sentence “the documented 17-swap receipt is wrong” conflated index sets. The correct statement is **29 vertex transpositions and 17 directed-face transpositions. The README displays the face action**. The 17 face pairs are not a complete vertex certificate. m8's PASS2 and the coordinator's independent archived-mesh reconstruction agree.

![Source images for the 34-face and nested/offset models. These panels are computational illustrations, not physical-clearance evidence.](figures/fig5-source-computations.jpg)

### Blind pairs and the span-34 comparison

For a $k$-mark ruler $A\subseteq\{0,\ldots,N-1\}$ and a window of width $u$, put
$$
 a_t=|A\cap[t,t+u)|,\quad
 c_j=\#\{x,y\in A:x<j\le y,\ y-x<u\},\quad
 F_t=c_{t+u}-c_t .
$$
Here $H_u$ is the histogram of the rows $R_u(t)=(a_t,F_t)$ over integer starts $1-u\le t<N$. Each close pair contributes $+1$ to $F_t$ if only its smaller endpoint is inside and $-1$ if only its larger endpoint is inside. This follows by subtracting its indicators for the two cuts.

With starts retained the occupancies alone recover $A$. Extend its indicator $f$ and the occupancies by zero outside their ranges. Then $f_j=a_{j-u+1}-a_{j-u}+f_{j-u}$, reconstructing the marks in increasing order. Dropping the addresses can even lose the Sidon property. Compare $A=\{0,1,3,12,16\}$ with $B=\{0,1,3,13,16\}$. The ten distances of $A$ are distinct, while $B$ repeats 3. At width 11 the contribution of the fourth mark to each cut count cancels between its two short incident pairs except for the unchanged combined interval from 3 to 16. Indeed the combined cuts are the indicators of $(3,12]$ and $(12,16]$ on one side and $(3,13]$ and $(13,16]$ on the other. All other close pairs agree. Consequently every $F_t$ agrees. Moving 12 to 13 exchanges exactly the occupancies at starts 2 and 13, and both have $F_t=-1$. The two rows simply trade places.

Even pairing measurements before dropping their starts can fail. With $N=16$, the rulers $(0,1,10,13)$ and $(0,2,11,13)$ have the same separate histograms at widths 8 and 9. Their joint multiset of $(R_8(t),R_9(t))$ over the 23 common starts also agrees. Direct substitution gives disagreements only at starts $-7,-6,2,3,11$. The longer window has one additional initial start, which is included in its own histogram.

For $(N,k,u)=(25,5,11)$, the natural full record has 35 rows, $t=-10,\ldots,24$. The historical `geometry_checks.py` covered 27 rows and an older consolidated sentence said 17. Full $H$ equality survives. Ordered rows differ only at $t=2,13$: occupancy $a_t$ changes $2\leftrightarrow1$ while $F_t=-1$ for both rulers.

The eight-mark ruler

$$
R=(0,1,4,9,15,22,32,34)
$$

has all 28 pairwise distances distinct, contains every distance through 15, and first misses 16. Exhaustive computation finds no eight-mark Golomb ruler of span at most 33 and exactly $R$ and its reflection at span 34. Ratio and ordered-gap qualifications are preserved in m7's PASS2. These are finite instrument-specific computations. They give no $h(N)$ bound and no Erdős #30 theorem.

## What the next move can recover

The braid comparison asked which common continuation first separates two records. Return to the equal-distance constraints that generated the reader. Here a continuation *adds* named sites. The following bound concerns the size of a witness for this operation. No braid-depth bound follows from it.

### A sharp three-site test

Call an integer ruler Sidon if its positive distances are distinct. Given such a prefix $S$ and a disjoint finite universe $U$, store three menus, the subsets of $U$ of each size one to three that can be adjoined legally.

**Theorem.** A suffix $X\subseteq U$ is legal precisely when $X$ is Sidon and every subset of $X$ of size one to three is on its menu. Two prefixes with the same future labels have identical legal continuation families precisely when their three menus agree.

**Proof.** Necessity follows by deletion. A repeated positive distance uses at most four marks. If each side is Sidon, the witness meets both and uses at most three new marks. Those new marks would have failed a menu. Conversely the menus are restrictions of the family. Checking the suffix itself matters. Every triple from $\{10,11,14,15\}$ can join $\{0\}$, though the four new marks repeat a distance. $\square$

For right extensions take $S\subseteq[0,D]$, $U\subseteq[D+1,D+W]$ and let $L$ be the old distances. A single $x$ passes if and only if $x-s\notin L$ for every $s\in S$. Given two successful singles $x<y$, also require $y-x\notin L$ and $2x-y\notin S$. Indeed $x-s=y-t$ would give $y-x=t-s$, while $y-x=x-s$ gives $s=2x-y$. A tie with $y-s$ would force $s=x$.

For $a<b<c$ with legal pairs exclude an arithmetic progression. The only remaining obstruction is $a+b-c\in S$. On the four ordered marks $s<a<b<c$ a collision using all four requires $s+c=a+b$. Thus the new triple names the old site to inspect. Given singles, the needed old information lies in $L\cap[1,W-1]$ and $S\cap[D+2-W,D]$. The earliest possible triple address is $D+3-W$.

**Sharpness with identical distances.** Take the reflected pair
$$P=\{0,2,24,28,38\},\qquad Q=\{0,10,14,36,38\}.$$
Keep the future on the right at 39 through 47. Both allow $39,41,43,44,45,47$ and exactly
$$\begin{aligned}
 &(39,44),(39,45),(39,47),(41,47),\\
 &(43,44),(44,45),(44,47).
\end{aligned}$$
Only $P$ allows a triple, namely $(39,44,47)$. The query $39+44-47=36$ hits $Q$, causing $39-36=47-44$ and $44-36=47-39$. Hence the two continuations have 28 and 26 distinct lengths respectively. Reflecting the entire problem including the future would preserve legality.

Only these two prefixes have that histogram among the $\binom{37}{3}=7{,}770$ candidates with endpoints 0 and 38. The ordinary intensity of $F(t)=\sum_{x\in S}e^{\mathrm i tx}$ is fixed by the distance histogram through expansion against its conjugate. With a reference at zero, $|1+F(\pi/2)|^2$ is 4 and 0 respectively, permitting absolute error strictly below 2. At error 2 the intervals meet. At $\pi$ both read 36.

**Finite menu costs.** Testing all 4,674 valid prefixes against all 512 suffixes gives 2,393,088 agreements with direct legality, independently checked by distinct unordered sums including diagonals. Exactly 653 prefixes can reach eight marks. The 453 single-menu classes refine to 1,539 after pairs and 1,545 after triples. The six disputed classes have sizes $6,9,4,5,12,6$ and unique disputed triples respectively
$$\begin{aligned}
 &(39,44,47),(39,41,46),(39,41,47),\\
 &(39,41,46),(40,41,47),(39,41,47).
\end{aligned}$$
Only the second split leaves reachability of eight unchanged. Given the first two menus, a single class-dependent membership bit suffices and zero can fail. A fixed set of positions works exactly when it intersects the symmetric difference of each of the 81 pairs with matching first two menus but different futures. Exhausting singles, pairs and triples gives no successful single or pair and exactly four triples,
$$\{25,28,34\},\ \{27,28,34\},\ \{28,34,36\},\ \{33,34,36\}.$$

**A longer window.** If the future reaches $4D+2$, add $x=2D+1$ and ask about $y=2x-t$ for each $0\le t\le D$. All old lengths are at most $D$, the lengths $x-S$ lie in $[D+1,x]$, and $y-S$ lies above $x$. The only possible repeat is $y-x=x-s$, exactly when $t=s\in S$. Thus this family of acceptance and rejection answers recovers every old mark. The replay checked 182,286 such probes.

For $\{0,1,4,10,12,17\}$ and $\{0,1,8,11,13,17\}$ all right singles agree, namely 31, 32 and every site at least 35. The first separating right pair by upper site is $(31,49)$, querying 13. With both reflections included, the reference at $\pi$ reads 9 on successes and 1 on failures. The reflection $\{0,5,7,13,16,17\}$ of the first ruler and the original second ruler both read 1 but disagree on $(31,51)$. The reflected first ruler accepts it and the second rejects it because $2\cdot31-51=11$. The $\pi/2$ reference that works for $P,Q$ reads 13 on all four. The successful measurement depends on the proposed continuation.

### A cyclic comparison with one corrupted measurement

A second finite test makes the phase issue explicit. Set $q=512$, $v=q^2+q+1=262657$. Use the polynomial basis of $\mathbb F_{2^{27}}$ with binary modulus $8000027$ in hexadecimal. For its polynomial variable $\alpha$ take $D\subseteq\mathbb Z/v$ of exponents $x$ satisfying $\alpha^x+\alpha^{qx}+\alpha^{q^2x}=0$. The finite check counts 513 marks, each nonzero directed displacement exactly once, and $2D=D$. Thus for every unit $u$ and nonzero frequency $j$,
$$F_j(u)=\sum_{x\in D}e^{-2\pi\mathrm i jux/v},\qquad
 |F_j(u)|^2=513+\sum_{t=1}^{v-1}e^{-2\pi\mathrm i jt/v}=512.$$
All these powers coincide. A known unit reference gives $I_j(u)=513+2\operatorname{Re} F_j(u)$. Signed doubling of $u$ preserves the readings and partitions the 262,656 choices into 4,864 classes of 54. Translation need not preserve these readings. Alternatively the indexed product $F_j^2 F_{-2j}$ is translation invariant and equals $qF_j$ in the canonical frame, since $F_{2j}=F_j$. This gives the same real component if that product is supplied.

The number of empty cyclic starts of length 3196 is $\sum_g\max(g-3196,0)$ over consecutive cyclic gaps $g$. Dilates 1229 and 515 have respective maximum gaps 2229 and 3612 with 0 and 416 empty starts. Exactly 3,147 classes have an empty start. Count coordinates separated by strictly more than 0.20 between pairs of classes. A good reading within 0.10 of truth cannot match both classes there.

$$\begin{array}{r|rrr}
\text{odd }j\text{ through}&\text{unresolved pairs}&\text{opposite window answers}&\text{least separated count}\\\hline
1&92187&42432&0\\
3&753&318&0\\
5&8&4&0\\
7&0&0&1\\
9&0&0&2\\
11&0&0&2\\
13&0&0&3
\end{array}$$

Four readings suffice for identification. With seven, require six matches. Two accepted classes would overlap in at least five coordinates, impossible at minimum separation count three. Hence one arbitrary corruption is correctable. At six readings the classes represented by 1311 and 9061 separate in only two places. Split these places between candidates and take midpoints on the others. Either class can explain the record with one corruption. This lower bound is specific to the displayed order.

For the numerical certificate, enclose the rotation through $2\pi/v$ using Machin's arctangent formula and alternating Taylor bounds. At grid size $1/H$, $H=10^{24}$, each rounded step component is within $1/H$. At current norm below two, the error increases by at most $(2\sqrt2+1/\sqrt2)/H<4/H$ per multiplication, including rounding. The bound $4v/H$ closes the norm induction. Rounding real parts at $M=10^{15}$ gives error below $1/M$ per cosine. No pair touched the comparison guard $4\cdot513/M$ around 0.20. An independent FFT checked 34,048 contrasts and 11,826,816 pairs. Earlier low-order sine and cosine enclosures failed, and a coarser grid left one threshold ambiguity per coordinate. Only the tighter integer enclosures support the table.

The bridge to the braid is the loss of phase when one squares a Fourier magnitude. The two experiments have different group actions, observation lists and error models. The cyclic count does not transfer to braid signs.

## Fixed and variable tree transport

The Two Trees scaled `B5` is five times the real boost, so a length-$L$ word has scale $5^L$. The $+i,+j$ canonical endpoint is

$$
(78/97,30/97,0),
$$

and the $+j,+i$ endpoint is $(30/97,78/97,0)$. Both have radius squared $72/97$. The One Tree display map agrees up to positive scale and proper axis rotation. Only the first two variable-ratio twin prefixes were computed exactly. Fixed ratio-5 transport and two prefixes do not prove a full variable twin-prime path or place that path on the fixed-ratio tree. No browser/WebGL equivalence follows.

The pair-7 reports also preserve the One Tree `ln(a/11)` code-versus-`ln a` prose distinction, missing `BallJoins`, unavailable external half-tick enumeration, and empty historical attempt logs. The internal 27-grid reconstruction gives 44/90 under all-distinctness and 52/90 under same-ranking. It is not the unavailable external 44/90 replay.

## What transfers from the Atlas

A useful comparison must specify the input, the map and the ambiguity that survives it. We give three such comparisons. They explain why the extra bit in §4, the missing sign at a silent root and the phase at a marked cut answer different questions.

### Squaring a level and eliminating a hidden coordinate

For a finite Hermitian family $D(t)$ put $F_t(x)=\|D(t)x\|^2/2$ on the underlying real space. Its Hessian is $D^*D$, so it has the same kernel and squares each eigenvalue. The paths $\operatorname{diag}(t,1)$ and its negative have identical Hessians for all $t$ and opposite signed crossings at zero. Even the positive path $\operatorname{diag}(2+t,2-t)$ for $|t|<1$ has a zero net count relative to threshold 2 while its leading line changes. This is exactly the loss tested by retaining both inertias in §10. For a regular crossing with $r_+$ upward and $r_-$ downward branches, knowing $N=r_++r_-$ and the signed count $\nu=r_+-r_-$ determines $(N\pm\nu)/2$ of each type. A signed count alone cannot do it.

A different loss occurs in the quadratic form with blocks $A,C,C^t,D$ and $D>0$. Holding $y=0$ gives the visible form $A$. Completing the square in $y+D^{-1}C^tx$ gives the relaxed form $A-CD^{-1}C^t$. For $\dot y=-Dy-C^tx$, the term $-Cy$ in the visible equation is
$$
-Ce^{-Dt}y(0)+\int_0^t Ce^{-D(t-s)}C^t x(s)\,ds.
$$
The integrated kernel is $CD^{-1}C^t$ but preparation remains a separate term. In a network of two visible and two hidden vertices with four unit visible-to-hidden edges and hidden edge weight $w$, the hidden contrast has eigenvalue $2+2w$ and the visible block kills it. Replace the first pair of unit weights by $1+\epsilon,1-\epsilon$. Pin visible potentials to $1,0$ and write the hidden ones as $s\pm d$. The two equations are $2s+\epsilon d=1$ and $\epsilon s+(2+2w)d=\epsilon$. The current into the zero terminal is $2s$, so the resistance is
$$
1+\frac{\epsilon^2}{2(2+2w-\epsilon^2)}.
$$
At exact symmetry no value of $w$ can be read. Small asymmetry restores sensitivity quadratically. In the braid experiment the cut and the displaced reader likewise change what is observed. There is no identification of these network parameters with crossings.

### A separate orientation bit

A rank-one projector $P=(I+n\cdot\sigma)/2$ on a two-dimensional complex space is specified by a unit real vector. The Pauli matrices here are the two off-diagonal matrices with upper entries $1,-\mathrm i$ and conjugate lower entries, and $\operatorname{diag}(1,-1)$. For complex planar coordinates $u,v$, put
$$
2C=|u|^2+|v|^2>0,\quad 2x=|u|^2-|v|^2,\quad y+\mathrm iz=\bar u v.
$$
Then $x^2+y^2+z^2=C^2$ and the projector of $(u,v)/\sqrt{2C}$ has $n=(y,z,x)/C$. Direct multiplication gives $G_{ij}=n_i\cdot n_j=2\operatorname{tr}(P_iP_j)-1$ and
$$
4\operatorname{tr}(P_aP_bP_c)=1+G_{ab}+G_{bc}+G_{ca}
  +\mathrm i\,n_a\cdot(n_b\times n_c).
$$

Equal Gram data define an isometry of the spans because every linear combination has the same squared norm. In rank at most two extend this isometry to a proper rotation using the unused dimension. In rank three a reflection gives a second class under proper rotations. For an independent anchor triple the imaginary part has absolute value $\sqrt{\det G_{abc}}/4$. Its sign is necessary and sufficient to resolve the two classes. Choose a matrix $V$ of anchor columns with $V^tV=G_{abc}$ and the chosen orientation. Every other vector is
$$
n_j=VG_{abc}^{-1}(G_{aj},G_{bj},G_{cj})^t .
$$
This uses $3N-6$ pair readings and one sign. If pair errors are bounded by $\delta$, the anchor Gram perturbation is at most $4\delta$ in spectral norm by the row sums. The measured least eigenvalue must exceed this amount for this certificate of rank, and a signed interval must exclude zero.

The Atlas test uses $x=.6\cos t,y=.6\sin t,z=\pm.8,C=1$, $u=\sqrt{1+x},v=(y+\mathrm iz)/u$. Conjugation preserves all pair readings and conjugates the ordered product trace. At resolutions $16,32,128,512,2048$ the two reconstructed loops give maximum complex trace error $5.21\cdot10^{-13}$. At 2,048 stations, anchors $0,683,1365$ use 6,138 pairs instead of 2,096,128. The imaginary parts are approximately $\pm.18706129$ and the ordered phases $\pm.6283178210$. These are computations on specified projectors. They illustrate the phase loss of an unsigned record independently of the binary period obstruction.

### Why the links are still missing

For a simple cycle of $N\ge3$ projectors and independently chosen unitary links $U_i$ mapping $i+1$ into $i$, let $D$ be block diagonal in $P_i$ and let $C$ have forward blocks $U_i$, reverse blocks $-U_i^*$. Put $H=D+C$ and $\Delta_i=U_iP_{i+1}U_i^*-P_i$. Expanding gives $HH^*-H^*H=2(CD-DC)$. The two directed blocks per link have equal Frobenius norm, whence
$$
\|HH^*-H^*H\|_F^2=8\sum_i\|\Delta_i\|_F^2.
$$
Conjugating each $\Delta_i$ by the partial product $U_0\cdots U_{i-1}$ telescopes to $WP_0W^*-P_0$, where $W$ is the full product. Its squared norm is at most $N\sum_i\|\Delta_i\|_F^2$ by Cauchy–Schwarz. Yet $P_i=\operatorname{diag}(1,0)$ and $U_i=\operatorname{diag}(e^{\mathrm i\pi/N},1)$ give zero differences and phase $-1$ on the marked line. Even complete projector reconstruction cannot infer these extra links. Likewise no reconstruction in this paper infers an unrecorded sensor trajectory or a common physical law from the equality of scalar formulas.

# 13. Evidence for this revision

The Palomar candidate compares thirteen statements. The original five concern reconstruction, the completed short fibre, optimal selection, minimum length and finite sharpness. Eight additions cover the one-bit bound, exact period condition, bound by the original cost, corrected short count, selection, minimum, six-site counterexample and its four-table count. The local comparison uses independently elaborated declarations and checks both NanoDa and the Lean kernel. The balance criterion, concrete edge choices, paired example, regular realization, geometric Wirtinger proof and Laurent presentation have separate Lean evidence.

The archived combined kernel replay checked the 199 native modules together with the extensions. The accompanying module inventory records the source, types and axiom dependencies. The general expansion proposition and the finite minimality search have the status given in §4.5. The independent verifier checks the listed finite statements only. It does not certify a paper or confer registration.

## Scope of the certificates

The combined Lean receipt covers 245 modules and 4,060 project declarations against the recorded external imports, with the standard axioms of propositional extensionality, choice and quotient soundness allowed. The earlier 199-module and 3,399-constant number is a subset. These counts are taken from preserved source-matched kernel receipts. This edition adds mathematical proofs and executable checks. It adds no new declarations to the protected target set.

| Assertion | Evidence in this edition |
|:--|:--|
| Recovery, exact corrected cost, optimal length, finite sharpness, six-site obstruction | Lean and protected local comparison of the listed statements |
| Two-copy cancellation, regular extremizers, geometric presentation, Laurent presentation | Additional Lean results with separate kernel records |
| Depth-one criterion, rational square decoding, independent-background Fourier bounds | Written proofs and finite replays |
| Exhaustion through nine sites, braid classification on 249 words and root census | Finite searches with explicit scope |
| Smoothing, collar motion, detector calibration, quartic views and orientation test | Mathematical arguments with controls, outside the thirteen statements |
| General move completeness, standard formal homology and Fitting comparison | Open |

The nine-site count $268,435,456=2^{28}$ enumerates even-degree labelled graphs, not drawings. The older unresolved checks still appear in the evidence ledger. In particular, failed elaboration of binders and generated decision terms, resource terminations, an input/output interruption, earlier incomplete comparisons and deliberately corrupted inputs are retained. The final local comparison applies to the precise frozen declarations and their permitted axioms. It confers no verdict on the new text or the registered status of a project.

## Historical source and figure audit

The counts immediately below refer to the December 27 package.

m8's PASS1 inventory contains 630 per-file rows plus 13 tree digests. M16's independently checked inventory has 862 rows. Static declaration inspection found all 291 selected declarations, with namespace/version qualifications. All five draft figures regenerated byte-identically from `make_figures.py`, and Figure-5 source images match their archived hashes.

These are source and artifact checks, not fresh kernel proofs. In m16's `PASS1-AUDIT.json`, 44 of 75 principal declaration `line` fields are one line too small because a whitespace regex consumed the preceding newline. All 75 names exist. Only the line index is defective.

Reversible cuts, visible-split catalogues, and large bank replays remain finite software records on their supplied inputs. They do not certify physical rope clearance or live-browser behavior. m8's new large cuts/blocks replays are excluded from compliant new evidence under the run's resource restriction. The stored historical values are not silently promoted.

# 14. Corrections and negative results

The following scope corrections are cumulative. The first analytic realization was a construction by smoothing. Its geometric argument is retained in §6, alongside the separately formalized direct construction. The formalization of the latter does not automatically certify each step of the former. Rotation matching is stronger than table transport. The empty-site profile now has a native bridge, while the singular homology question survives. The Goeritz transfer uses the scalar incidence contraction. A mesh vertex permutation and a face permutation act on different sets. The blind-pair count is 35. The fixed-label obstruction fixes the reversal flags, and the proposed persistent triple at the center fails because the displaced point is $(0,c)$. The old Tietze path miss, the reciprocal polynomial, the two extremal residuals and the switched mirror flag are resolved in the preceding text. Forty-four old line references were offset by one. A first-pass report is a record of the attempt, even when a later calculation invalidates it.

Specific attempts to falsify the results gave the following outcomes.

- Replacing $n-3$ by $n-4$ already fails at $n=4$. On $K_{2,2}$, reverse only the two hub signs. For a common switch set the possible magnitude pairs are $(1,1),(3,5),(5,3)$. The codes of $3$ and $5$ are $3$ and $1$ and their low bits agree. The baselines differ. The protected comparison inputs were also tested against this altered bound and a statement mismatch was correctly reported.
- Swapping the even and odd second passes, changing a cap sign or reversing the orientation was detected in all twelve small tests. Reversing the ordinary tail is undetectable at one letter. The independent arithmetic check counted 20,286 event pairs and 2,176 jet joins. These controls supplement the analytic proof.
- Presentation need not force completion. On the six-site witness, deleting any one of the 13 regular diagonals corrupts all 64 starts. Reversing the edge sign breaks 24,576 of 30,720 ordered mixed tests. Taking the raw floor before sign normalization breaks 19,200. Holding the starting sign vector fixed when it should change breaks 2,600 of 4,096 squared phase tests. A common phase rotation survives because a squared norm discards it.
- The paired example refutes adding one correction per affected block. Two true edges can fail even at the optimal budget. Even noncompletion by itself cannot decide the one-bit correction. The nonunit action control in §10 shows a separate failure of row restoration.
- The sign, relator, mirror, cyclic-mask, mesh-index and absent-input warnings in §§7–12 still apply. In particular the $6_3$ documentation objection and persistent-triple objection were withdrawn. The earlier line-index discrepancy affects references to lines, not the existence of the declarations.

# 15. Scope and remaining work

The comparison in §8 requires a common exterior and the stated three-crosscut hypotheses. General singular disks, curved families outside those hypotheses and a global formal move theorem remain open. So does a full labelled-table transport assertion beyond the classes proved. The visit-only fixed-label theorem and the extremal reindexing theorem do not supply a general arbitrary-label transport API. Singular and wild projections fall outside the regular hypotheses.

The formal cyclic-cover result specifies the abelianized fundamental group and a deck action. The Lean comparisons with singular homology and presentation-independent Fitting ideals remain open. Mirror and reversal branches, the Lean construction of the explicit TTTF example, the complete variable-ratio path and missing raw instrument records remain separate. Section 12 treats the marked-cut and load experiment with a fixed gain, cut and observer. It resolves a different measurement problem from the rank calculation in §4. Additional history attached to a cut is not an invariant of an unmarked closure.

No physical clearance, priority, arbitrary-isotopy classification or external acceptance follows. The current upstream library review, independent review and owner release checks are separate from local proof checking.

# 16. Reproducibility

The integrated directory contains the manuscript, figures, executable checks, claim ledger, failure register and checksums. Its two siblings preserve the proof tree at commit 4b073ea7 and the geometry tree at db2a3d41. The December 27 original at 3b7a86cb remains unchanged. The instructions in the local README run the finite controls, the independent determinant and Fourier checks, the word searches, the root calculations and the figure generators. The root comparison uses the specified data snapshot. Catalogue names refer to the supplied presentations. Row counts and agreement in those files are finite statements.

For the formal results use the source manifest in the proof directory, Lean 4.35.0 and Mathlib 56a00585. Read the checked declarations before comparing them with the text. The protected challenge, solution, configuration, permitted axioms, amended freeze and negative controls travel together. The independent verifier evaluates the frozen targets only. The current development libraries and the accepted proof environment are different snapshots. Neither a successful local rerun of the finite programs nor a change of compiler constitutes an independent audit of the whole paper.

## Literature and the limits of priority claims

The interlacement and smoothing methods have antecedents in the realizability and graph-bracket literature [1,2,6]. The marked short-record question keeps the switch labels throughout. The comparison of regions, arcs and the complement belongs to classical knot theory [7,8]. Likewise, a signature at a unit root requires a specified convention [9]. Cyclotomic restrictions on binary Fourier inversion have been studied independently [10]. Here the competing explanations are constrained to disagree at two prescribed rows with opposite differences, and the lower bound is realized within connected braid closures. Projector product traces are established relational measurements [11]. These distinctions describe the scope of our arguments. They do not establish a priority claim.

# References and source anchors

[1] B. Shtylla, L. Traldi, and L. Zulli, *On the realization of double occurrence words*, arXiv:0709.2933v1, Theorem 2, PDF p. 3. The exact source hash is in the frozen edition. External mathematical realization criterion. Not formalized here. <https://arxiv.org/abs/0709.2933>

[2] A. Khan, *Experimental Mathematics Approach to Gauss Diagrams Realizability*, arXiv:2108.02873, especially §2.2 and Proposition 2. Prior-art context for the algebraic realizability condition. <https://arxiv.org/abs/2108.02873>

[3] J. Hass and T. Nowik, *Invariants of Knot Diagrams*, arXiv:0708.2509, §2. Background for crossing-local smoothing data, not evidence for whole-table invariance. <https://arxiv.org/abs/0708.2509>

[4] Jeromie Beasley, *Labelled determinant responses, geometry and instruments*, [geometry source](https://github.com/dicipler-pixel/relational-atlas-lean/tree/db2a3d41ac8d7274bf97f5f0b926f8afb91f707f/papers/labelled-determinant-responses/work/geometry), §§3–5, 28 December 2026.

[5] Tau Ceti Project, source snapshot aa5dd2c1. See the [quadratic radical and product results](https://github.com/TauCetiProject/TauCeti/blob/aa5dd2c1ea44a2807f18a11e6cd3bf0d4290318c/TauCeti/LinearAlgebra/QuadraticForm/Radical.lean) and [binary Gauss sum](https://github.com/TauCetiProject/TauCeti/blob/aa5dd2c1ea44a2807f18a11e6cd3bf0d4290318c/TauCeti/LinearAlgebra/QuadraticForm/Arf/Basic.lean). The proofs in this project use the pinned Mathlib environment.

[6] L. Traldi and L. Zulli, [*A bracket polynomial for graphs*](https://arxiv.org/abs/0808.3392), 2008 preprint.

[7] J. S. Carter, D. S. Silver and S. G. Williams, [*Three dimensions of knot coloring*](https://arxiv.org/abs/1301.5378), 2013 preprint.

[8] D. Rolfsen, *Knots and Links*, Publish or Perish, 1976. See also the cut-surface argument and sources in §10.

[9] A. Conway, [*The Levine–Tristram signature*](https://arxiv.org/abs/1903.04477), 2019 survey. J. C. Cha and C. Livingston, [*Knot signature functions are independent*](https://arxiv.org/abs/math/0208225), 2002 preprint.

[10] H. W. Levinson and V. A. Markel, [*Binary Discrete Fourier Transform and its Inversion*](https://arxiv.org/abs/2011.10130), 2020 preprint.

[11] M. Oszmaniec, D. J. Brod and E. F. Galvão, [*Measuring relational information between quantum states, and applications*](https://doi.org/10.1088/1367-2630/ad1a27), New Journal of Physics 26 (2024), 013053.

[12] J. Beasley, [*Labelled determinant responses*](https://github.com/dicipler-pixel/relational-atlas-lean/tree/4b073ea716a630ebca8a7ff1f2ed774efaa8a615/papers/labelled-determinant-responses/work/proofs), native Lean sources, formal statements, negative controls and local comparison receipts, 28 December 2026. The earlier geometry text [4] predates the one-bit correction. All unqualified counts here use §4.4.
