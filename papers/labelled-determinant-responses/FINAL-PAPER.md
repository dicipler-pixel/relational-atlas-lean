---
title: "Labelled determinant responses: reconstruction, optimal information, and geometric realizations"
author: "Jeromie Beasley — AI-assisted integrated paper"
date: "27 December 2026"
geometry: margin=1in
fontsize: 11pt
colorlinks: true
linkcolor: blue
urlcolor: blue
---

# Status and scope

This is a **post-blind synthesis and verification paper**, not an independent blind replication, an official Open Math/Comparator/Palomar acceptance, a priority claim, or a publication receipt. It supersedes `FINAL-YEAR-KNOT-DRAFT.md` where the new evidence is stronger, while leaving that draft and every frozen PASS1/PASS2 record unchanged.

Sixteen workers in swarm `smy6fgmbl` completed eight builder/checker pairs. Every worker froze a current-peer-blind PASS1, swapped roles exactly once, froze PASS2, and submitted a final report. All 16 reports were accepted after bounded coordinator review. The exact roles, direction IDs, timestamps, verdict scopes, and process deviations are in `SWARM-RECORD.md`.

The following evidence classes are kept distinct:

- **Prior formal:** a named declaration in the supplied Lean sources, supported by earlier source/kernel receipts. The full source tree was not rebuilt for this paper.
- **New standalone formal:** a small Lean file freshly elaborated in this pass, with its axiom report. Depending on the file, it may use Mathlib only, core Lean only, or historical project `.olean` artifacts. None of these is a clean full-project build.
- **Mathematical:** an ordinary proof with explicit hypotheses, not a new Lean formalization of that whole statement.
- **Computed:** exact finite arithmetic or exhaustive enumeration on named inputs. A computation is not promoted to a general theorem beyond its domain.
- **Historical/source-only:** an earlier receipt or source assertion read as evidence about the corpus, not freshly established here.
- **Open:** a precisely identified missing construction, implication, input, or verification.

The previous 92-entry package remained byte-intact at SHA-256 `0c63f9a60e250c211b710795cd476769738f2ad8e366560143e75c0c8f1e793e`.

# Abstract

For a finite presented system with $n$ labelled sites, switching a set $s$ of over/under assignments gives a natural-valued determinant table $D_x(s)$. A normalized four-valued record at the empty set, singletons, and pairs avoiding one designated site determines the entire table. If only the binary reductions of these readings are retained, the exact number of compatible tables is

$$
2^{k(A)},\qquad k(A)=n-\operatorname{rank}_{\mathbb F_2}A-b(A),
$$

where $A$ is the interlacement matrix and $b(A)$ counts all graph components, including isolated vertices. A list of $k(A)$ supplementary binary edge measurements, all avoiding the designated site, separates every compatible table, and no shorter binary encoding can do so. Since $k(A)\le n-3$, at most $2^{n-3}$ tables remain. An explicit family with $K_{2,q}$ or $K_{1,1,q}$ interlacement graphs attains equality for every $n=q+2\ge3$ in the finite spherical model.

The principal new geometric result is mathematical rather than fully formalized: for every $q\ge1$, an explicit rotation-matched planar drawing and local smoothing produce a regular $C^1$ classical projection with exactly $q+2$ transverse double points, the prescribed family visits, and the prescribed `orderAt` vector. Consequently the extremal $2^{q-1}$ fibre is realized by embedded lifts of one regular projection for every $q$. A small Lean certificate proves the transport and counting consequences once such a projection and visit equivalence are supplied; constructing the geometric term inside Lean remains open. Separately, ordered visits alone suffice for table and fibre transport—rotation matching is not necessary for those conclusions.

A general GF(2) certificate identifies `Cut.Completion A p` with idempotence of $A+\operatorname{diag}p$. New finite witnesses locate word ambiguity at $n=3$ overall and at $n=5$ in the least non-edgeless case. A signed Goeritz downdate identity is retained with the essential scalar definition $K_{ij}=b_i^TG^{-1}b_j$; independent standalone Lean files prove the symmetric $2\times2$ identity, the scalar bridge, odd modulo-four sign selection, and an exact even ambiguity. The all-$n$ identity remains mathematical prose.

Geometric R3 work now covers straight-line local disks and a named nondegenerate local transverse-triple class, and includes an explicit analytic fixed-boundary cubic R3 isotopy with exact crossing and encoded-row calculations. It does not cover arbitrary curved disks or construct a global exterior. The zero-site custom cyclic profile is proved mathematically to be constant one; its identification with a standard Alexander module, Fitting ideal, or singular homology remains open. Mirror, Jones, Atlas, source-history, and software results are reported only within their measured domains.

# 1. Introduction and what this pass changed

A determinant is one number attached to a knot diagram. The object studied here is the **labelled response**: fix cyclic crossing labels and an initial over/under vector, then record the determinant after every subset of crossing switches. The questions are informational:

1. How much of the table is determined by baseline, singleton, and pair readings away from one label?
2. How many complete tables remain after binary reduction?
3. How many additional binary observations are necessary and sufficient to separate them?
4. Which finite bounds have genuine regular-geometric realizations?
5. Which adjacent geometric, homological, mirror, and computational claims actually follow?

The earlier draft established the finite algebra and left regular realization of every extremal member open. This pass changes that mathematical status. Pair 2 gives explicit formulas and an all-$q$ angle argument, not merely an STZ hypothesis or a face count. Pair 3 likewise moves beyond predicate-only R3 evidence: it proves a straight-line/local transverse correspondence and constructs an explicit cubic example. Pair 5 supplies the zero-site custom-profile deduction. Pair 8 repairs the scalar notation in the Goeritz proof and adds general $2\times2$ formal certificates.

These are not blanket closures. The regular extremal projection is not yet a Lean `ClassicalProjection` term; the R3 class is local and nondegenerate; the zero-site profile is still a custom counting object; and the 199-module Wirtinger receipt is not freshly rebuilt. The paper therefore states both the stronger result and the exact remaining verification gap.

Three boundaries remain fundamental. First, labelled tables do not in general recover a word, knot group, isotopy class, or physical trajectory. Second, supplementary bits are additional full-table observations, not information extracted for free from the ambiguous low-bit record. Third, geometric and computational evidence about one named model does not establish arbitrary singular, wild, physical, or catalogue-wide claims.

# 2. Finite models and normalized readings

## 2.1 Presented determinant responses

Let $\iota$ be a finite set of $n$ sites and $\mathbb F=\mathbb F_2$. A starting sign vector is $x:\iota\to\mathbb F$. For $s\subseteq\iota$, write $\mathbf1_s$ for its indicator and $x+\mathbf1_s$ for the switched vector. A response $D:(\iota\to\mathbb F)\to\mathbb N$ determines

$$
T_x(s)=D(x+\mathbf1_s).
$$

The interlacement matrix is $A:\iota\times\iota\to\mathbb F$. `Response.Presented A D` says that every starting vector satisfies the normalized mirror and mixed-difference laws and that the squared table agrees with the explicit graph bracket. A diagonal completion $p$ satisfying `Cut.Completion A p` is a separate hypothesis in the low-bit counting theorems.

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

On one fixed such projection, the prior formal declarations `Projection.realize_embedded`, `ClassicalProjection.candidates`, `.count`, `.upper`, and `.physical` identify algebraically compatible tables with tables of embedded lifts obtained by changing height. This fixed-projection theorem does not by itself construct the projection for the extremal family. Section 6 supplies that mathematical construction.

# 3. Full four-valued reconstruction and its ambiguity boundary

**Theorem 1 (short full-valued reconstruction; prior formal).** If two presented responses on $\iota$ have the same normalized four-valued readings at the empty set, singletons, and pairs avoiding $r$, then their entire labelled determinant tables agree.

*Proof.* Pair laws recover the interlacement matrix from second differences. `Pairs.recover` compares the hidden sign vectors up to complement on each connected component. Componentwise complement persists after adding the same switch indicator, and the explicit graph bracket is invariant under it. The `Represents` identities therefore give equality of squared natural determinant values, hence equality of the values themselves. This is `Bracket.reconstruct`; the executable interface is `Knot.reconstruction` through `Decoder.correct`. $\square$

The decoder recovers entries through $r$, higher-cardinality switches, and unnormalized natural magnitudes. No `Completion` or $n\ge3$ hypothesis is needed for this theorem.

## 3.1 New minimal word-ambiguity witnesses

Theorem 1 does not say that a table determines a double-occurrence word. Pair 1 constructed two precise boundaries.

**Computed/Lean witness 2 (least overall ambiguity, $n=3$).** The words

$$
\texttt{aabbcc}\qquad\text{and}\qquad\texttt{aabccb}
$$

have zero interlacement matrix, admit completions, have different visits, and give the same constant-one response. Exhaustive canonical enumeration finds no smaller ambiguous class. The response equality is proved in `m9/pass2_word_ambiguity.lean`; exhaustive minimality is Python computation, not a Lean enumeration theorem.

**Computed/Lean witness 3 (least non-edgeless ambiguity, $n=5$).** The words

$$
\texttt{aabcdecbed}\qquad\text{and}\qquad\texttt{aabdebcedc}
$$

have the same $K_{2,2}$-plus-isolated-vertex matrix and a common completion, but different visits. Their response values are $\{1,3,5\}$, with four low fibres each containing two full tables, so $k(A)=1$. Enumeration under cyclic rotation, reversal, relabelling, and graph isomorphism finds only edgeless ambiguity below $n=5$. The Lean statement proves equal response at equal oriented signs; it does not assert pointwise equality of Bool-overpass tables when the turn vectors differ.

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

The candidate set $\mathcal C_x$ consists of all full labelled tables from any presented system having the same short low-bit record, with the reference system also equipped with a diagonal completion.

**Theorem 4 (exact low-bit fibre; prior formal).**

$$
|\mathcal C_x|=2^{k(A)}=2^{n-\rho(A)-b(A)},
\qquad k(A)\le n-3.
$$

*Proof.* `Short.extend` extends the short low record uniquely to all subsets. `Universal.matrix_eq` and `.graph_eq` recover the same matrix even when candidates initially range over presentations. Within one presented system, complete tables agree exactly when starting vectors have the same $E_A$-image, while low records agree exactly when they have the same $M_A$-image. A coarse fibre is a coset of $\ker M_A$, and identifying tables quotients by $\ker E_A\subseteq\ker M_A$. Its cardinality is therefore

$$
2^{\dim\ker M_A-\dim\ker E_A}
=2^{(n-\rho(A))-b(A)}.
$$

For a nonempty graph with an edge, symmetry and zero diagonal give $\rho(A)\ge2$, and always $b(A)\ge1$; the zero-matrix case is handled separately in `Count.bound`. Natural truncated subtraction is used exactly as in Lean. $\square$

This is a finite vector-space count, not a sampling estimate. Outside the completion interface, the untruncated expression $n-\rho(A)-b(A)$ can be negative; explicit small counterexamples are preserved in the pair-1 reports.

## 4.2 Completion is exactly idempotence

**Theorem 5 (new standalone formal).** For every finite $\iota$ and arbitrary binary $A,p$,

$$
\operatorname{Cut.Completion}(A,p)
\iff (A+\operatorname{diag}p)^2=A+\operatorname{diag}p.
$$

Equivalently, $v\mapsto Av+(p\odot v)$ is idempotent. No symmetry or zero-diagonal hypothesis is required.

The expanded completion equation is

$$
\sum_k A_{ik}A_{kj}=A_{ij}+A_{ij}p_j+p_iA_{ij}.
$$

The forward implication substitutes this equation in the square of $A+\operatorname{diag}p$ and uses $u^2=u$ and $u+u=0$ in $\mathbb F_2$. The reverse implication tests operator idempotence on coordinate vectors. m10's `Pass2-completion-idempotence.lean` proves the matrix, `mulVec`, and operator forms; m1's independent `Pass2Completion.lean` proves the expanded operator form and shows that symmetry plus zero diagonal makes completion force even row sums. Both compiled with warnings as errors and standard axioms only. m10's exhaustive $n\le3$ control checked 4,164 arbitrary $(A,p)$ pairs, including nonsymmetric and nonzero-diagonal cases.

Instantiating the equivalence with `Family.hp` gives precisely the STZ diagonal-idempotence hypothesis for every extremal size. This clarifies the algebra; it does not itself construct geometry.

## 4.3 Presented versus Completion: only a bounded answer

Pair 1 enumerated all symmetric loopless matrices through $n=5$. The counts of matrices with a Presented response and with a Completion coincide at

$$
1,\ 1,\ 1,\ 2,\ 8,\ 37\qquad(n=0,\ldots,5),
$$

with no Presented-without-Completion example in that range. At $n=5$, all 27 even-row matrices without Completion—including the 5-cycle and the identified bowtie—have no Presented response. This answers the bounded $n\le5$ question only. The general implication for $n\ge6$ remains open, and all source theorems retain `Completion` as an explicit hypothesis.

# 5. Optimal supplementary information

For an off-root edge $\{i,j\}$ with $A_{ij}=1$, `OffRoot.extra` reads one bit from a candidate table: it records whether the signed quaternary mixed difference is negative. On the residual space this equals $(E_Ax)_{ij}$.

**Theorem 6 (optimal off-root supplement; prior formal).** There exists one list of $k(A)$ such edges, independent of the starting vector, whose bits separate every candidate table uniformly. For any $\ell$,

$$
\mathcal C_x\hookrightarrow(\mathbb F_2)^\ell
\quad\Longleftrightarrow\quad k(A)\le\ell.
$$

*Proof.* Restrict $E_A$ to $\ker M_A$. Its range has dimension $k(A)$. Edge coordinates separate this residual space even after deleting coordinates incident to $r$: `OffRoot.edges_zero` uses the row identity and symmetry; Completion enters the low-record/dimension argument elsewhere. `Select.choose` selects a basis of separating functionals. Cardinality gives minimality: a set of size $2^{k(A)}$ cannot embed into one of size $2^\ell$ when $\ell<k(A)$. $\square$

The selected list is existential and noncomputable in the present theorem. The extra readings are full-table observations, not a decoding of the low-bit record. No efficient physical probe, noise model, or robust implementation is claimed.

# 6. Sharpness and regular geometric realization

## 6.1 The finite extremal family

Use $q\ge1$ ordinary sites and two distinguished sites $a,b$, so $n=q+2$. Let $O=o_1\cdots o_q$ and $O^R$ its reversal. The double-occurrence word is

$$
W_q=
\begin{cases}
a\,b\,O\,b\,a\,O^R,&q\text{ even},\\
a\,b\,O\,a\,b\,O^R,&q\text{ odd}.
\end{cases}
$$

Its graph is $K_{2,q}$ for even $q$ and $K_{1,1,q}$ for odd $q$. In `Main.Site m`, $q=m+1$, so every $n=m+3\ge3$ occurs.

![The first four extremal interlacement graphs. The picture displays finite graph data; the separate regular realization is proved in §6.2.](figures/fig2-extremal-family.png)

**Theorem 7 (finite sharpness; prior formal).** The spherical rotation-system drawing associated with $W_q$ has

$$
\rho(A)=2,\qquad b(A)=1,\qquad k(A)=q-1=n-3.
$$

Every attainable short low-bit record therefore has $2^{n-3}$ compatible labelled tables, for every starting vector and omitted site.

The graph formulas give connectivity and the interlacements. `Sharp.rank_two` proves rank two, `Sharp.block_one` proves one component, and `World.family_graph` identifies the visit matrix with `Family.A`. `Family.hp` supplies the diagonal completion. `Main.sharp`, `Protocol.sharp_short`, and `Drawing.sharp` expose the statement in their respective interfaces.

## 6.2 Theorem A: explicit regular realization for every $q$

The following is the main new **mathematical** result. It is not yet a Lean construction of a `ClassicalProjection` term.

**Theorem 8 (regular extremal realization; mathematical).** For every $q\ge1$ there is a one-periodic regular $C^1$ planar curve satisfying the `ClassicalProjection` seam/double/transversality conditions, with exactly $q+2$ transverse double points, whose visits are `FamilyConway.visits q` and whose `orderAt` vector equals that of `World.extremal (q-1)`, with no mirror flip.

*Construction and proof sketch.* The complete formulas, derivative conventions, and checks are in `m2/PASS1.md`. The essential steps are as follows.

First, the source turn vector is

$$
t_a=(q\text{ even}),\qquad t_b=(q\text{ odd}),\qquad t_{o_i}=(i\text{ odd}).
$$

At a crossing with visits $l<r$, the local sector order is $[l+1,r+1,l,r]$ for true turn and $[l+1,r,l,r+1]$ for false turn. The sign convention uses the incoming first-pass tangent and incoming second-pass tangent; incoming arcs contribute the reverse traversal tangent when outward rays are listed. This resolves the apparent angle-branch ambiguity.

For $q\ge2$, put

$$
H=10q,\quad \epsilon=0.1,\quad M=2q,\quad \mathrm{mid}=(q-1)/2,
$$

and place

$$
o_i=(i,0),\qquad a=(\mathrm{mid},-H),\qquad b=(\mathrm{mid},H).
$$

Between successive ordinary vertices draw the two arcs

$$
A_i(t)=(i+t,(-1)^{i+1}\epsilon\sin\pi t),\qquad
B_i(t)=(i+t,(-1)^i\epsilon\sin\pi t),
$$

with $0\le t\le1$. The two passes use opposite lens arcs. Four endpoint connectors are straight, and the two $a$–$b$ arcs are opposite sinusoidal bulges

$$
(\mathrm{mid}+M\sin\pi t,-H+2Ht),
\qquad
(\mathrm{mid}-M\sin\pi t,-H+2Ht).
$$

For $q=1$, a separate six-arc doubled-triangle polyline is given explicitly in the report, with vertices $a=(14,0)$, $b=(8,4)$, $o_0=(5,5)$ and named dummy subdivision points.

Define

$$
\alpha=\arctan(0.1\pi),\qquad
\phi=\arctan(20q/(q-1)),\qquad
\gamma=\arctan(10/\pi).
$$

For $q\ge2$,

$$
0<\alpha<\gamma<\phi<\pi/2.
$$

Differentiating the lens and bulge formulas at their endpoints and sorting the four incoming/outgoing rays gives exactly the required sector order at interior $o_i$, at the two endpoints of the ordinary chain, and at $a,b$. Disjoint strips and the bulge inequalities exclude nonincident intersections. The embedded rotation system has $q+4$ faces, agreeing with Euler's formula.

Now choose disjoint small disks around the vertices. The two passes alternate around each boundary. Replace the four germs inside each disk by two $C^1$ Hermite-type arcs with matching boundary positions/derivatives, one transverse intersection, and the prescribed tangent-cross sign. Reparametrize the resulting regular closed curve to period 1 and place the seam inside arc 0. This gives exactly $q+2$ double points and no others, with the required visits and turn signs. $\square$

Exact numerical controls support but do not replace the symbolic proof: rotation matches through $q=40$, nonincident intersection checks through $q=24$, full smoothed-curve word/crossing audits through $q=10$, and turn-sign audits through $q=12$. Counterexamples show why simpler routes fail: same-side lenses have the right word but wrong rotation at every vertex; an extrapolated straight-line layout has nonincident crossings; and among all turn vectors through $q=8$, only the source vector and its complement give the planar face count.

## 6.3 Geometric fibre and embedded switches

**Corollary 9 (regular extremal fibre; mathematical geometry plus prior formal transport).** For every $q\ge1$, the regular projection of Theorem 8 has exactly $2^{q-1}$ compatible tables at each starting lift and omitted site. Every switch state is realized by a closed embedded space curve over that same projection, with only the height changed.

The new standalone `m2/lean/pair2_transport.lean` proves the formal consequences given a `ClassicalProjection C`, a site equivalence $e$, and visit transport: interlacement/rank/component transport, sharp exponent, `Nat.card (C.answers k r)=2^(q-1)`, turn transport, realization of every overpass vector, and embedded switches. It uses only standard axioms. The missing formal step is the construction of $C$ and the general reindexing wrapper, not the consequence proof.

## 6.4 Ordered visits suffice; rotation is stronger than necessary

`Drawing.same_word` has only the hypothesis `g.visits = f.visits`. It proves equality of switched tables without any turn hypothesis. m10's new corollaries extend this to `ClassicalProjection.answers` and table equality. Thus **ordered-visit transport is sufficient for tables and fibres; matching `orderAt` is unnecessary for those conclusions**.

Theorem 8 deliberately achieves the stronger rotation match as well. The two completions produce mirror turn vectors. m2's `mirror_family.lean` constructs the mirror finite drawing for every $m$, proves its turn differs at every site, and proves equal switched tables, equal bits, and equal fibre cardinality $2^m$. This is a clean demonstration that table/fibre equality does not determine the rotation vector.

STZ Theorem 2 supplies an independent external mathematical existence route from diagonal idempotence. The local PDF was checked, but STZ and the spherical-immersion/chart/seam conversion are not formalized here. The explicit Theorem 8 construction does not depend on that external route.

# 7. Goeritz transfer and unsigned signs

## 7.1 The scalar $K_{ij}$ correction

Let $G$ be symmetric invertible real, let $b_i,b_j$ be column vectors, and let $s_i,s_j\in\{\pm1\}$. Define

$$
\mu=\det G,\qquad
K_{ij}=b_i^TG^{-1}b_j,\qquad
A_{ij}=b_i^T\operatorname{adj}(G)b_j.
$$

Here $K_{ij}$ is a **scalar bilinear form**, not an ordinary entry of the matrix $G^{-1}$. The distinction is necessary: for $G=2I$ and $b_i=b_j=(1,1)^T$, one has $\mu=4$ and $A_{ij}=4$, while $\mu$ times an ordinary inverse entry is $2$; the scalar definition gives $\mu K_{ij}=4$.

Define

$$
G_i=G-2s_i b_i b_i^T,\quad
G_j=G-2s_j b_j b_j^T,\quad
G_{ij}=G-2s_i b_i b_i^T-2s_j b_j b_j^T,
$$

with determinants $\mu_i,\mu_j,\mu_{ij}$.

**Theorem 10 (signed transfer identity; all-$n$ mathematical).**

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

## 7.2 New $2\times2$ formal certificates

Two independent files sharpen the formal status:

- m8's `PASS2_Goeritz.lean` proves the signed $2\times2$ polynomial identity over every commutative ring, with no invertibility hypothesis; proves $A_{ij}=\mu K_{ij}$ over any field when $\mu\ne0$; and proves the odd-residue and explicit even/odd controls.
- m16's `PASS2_Goeritz.lean` proves the symmetric real $2\times2$ identity without invertibility, the matrix-inverse scalar bridge under nonzero determinant, existence and uniqueness of the odd sign in $\mathbb Z/4$, and even ambiguity.

Both compiled freshly with warnings as errors and only standard axioms. m8's polynomial identity uses only `propext` and `Quot.sound`; field/matrix results may also use `Classical.choice`. These are general $2\times2$ results, **not** an all-$n$ Lean formalization.

## 7.3 Odd uniqueness and even ambiguity

Write

$$
D=|\mu|,\quad D_i=|\mu_i|,\quad D_j=|\mu_j|,\quad D_{ij}=|\mu_{ij}|,
$$

and $x=DD_{ij}$, $y=D_iD_j$. The signed identity gives

$$
|x-\varepsilon y|=4A_{ij}^2
$$

for the correct relative sign $\varepsilon\in\{\pm1\}$, with $x\equiv\varepsilon y\pmod4$. If $x,y$ are odd, exactly one sign satisfies the congruence: two signs would imply $2y\equiv0\pmod4$.

For the exact even control

$$
G=\begin{pmatrix}4&-2&-1\\-2&4&-1\\-1&-1&4\end{pmatrix},
\quad b_i=(1,-1,0)^T,\quad b_j=(1,0,-1)^T,
$$

the values are

$$
(\mu,\mu_i,\mu_j,\mu_{ij})=(36,12,6,-2),\qquad A_{ij}=6.
$$

The signed left side is $144$, but $x=y=72$. Both signs pass modulo four: $+1$ incorrectly gives zero and $-1$ gives $144$. The odd control has determinants $(3,-1,-1,-1)$, $A_{ij}=1$, and unique sign $-1$.

![Exact even and odd Goeritz controls.](figures/fig3-goeritz-control.png)

An unsigned implementation must therefore reject even or singular inputs unless signs are supplied independently. It must not choose an arbitrary congruent sign.

# 8. Reidemeister III: from predicates to local geometry

## 8.1 Preserved sign and slot boundaries

The original physical tag omitted over-strand reversal. Exact controls retain 48/96 ordered-pair complement failures and 384/768 designated tangent-sign failures; the patched `crossing_swap` repairs the encoded identity. `SwitchGeometry.physical_sign` remains conditional on nonzero tangent cross product and an explicit ordered-reference equation. It does not generate a common reference from geometry.

The six strict-height masks are

$$
000,001,011,100,110,111;
$$

the cyclic masks $010,101$ cannot occur at one triple instant. A noncanonical label-only slot rule has 1,728/3,456 mismatches, against 0/192 for the canonical finite control. These facts constrain any proposed geometric correspondence; they are not erased by the positive constructions below.

The displayed `R3CommonReference` Boolean predicate is always solvable with `mirror=true, slots=rank`, for every reversal and rank function. The earlier 16/48 failure claim was false for that predicate. This result is only Boolean algebra and supplies no geometric common-reference theorem.

![The corrected 48-case replay of the displayed Boolean predicate. This is not a geometric R3 certificate.](figures/fig4-r3-equation-grid.png)

## 8.2 Straight-line local correspondence

**Lemma 11 (weighted betweenness).** For lines $y=m_ix+b_i$ with $m_0<m_1<m_2$, write $x_{ij}=(b_i-b_j)/(m_j-m_i)$. Then

$$
x_{02}=\frac{(m_1-m_0)x_{01}+(m_2-m_1)x_{12}}{m_2-m_0}.
$$

The weights are positive, so distinct pairwise intersections satisfy strict betweenness.

**Theorem 12 (straight-line R3 correspondence; mathematical).** Three oriented affine lines with distinct slopes, distinct constant heights, no triple concurrency, consecutive local visits, and a `Clear` exterior admit slope-rank labels, a side bit, frame reversal bits, and a common reference $t$ for which the physical net is exactly the patched `disk` net.

*Proof.* Label by slope rank. Write the traversal direction as $D_i=(-1)^{r_i}(1,m_i)$. The lemma gives the crossing order and side. Choosing `s.rev i = r_i` makes encoded slots equal the physical first and second visits. For over $i$ and under $j$,

$$
\det(D_i,D_j)=(-1)^{r_i+r_j}(m_j-m_i),
$$

so the negative-determinant bit is $r_i\oplus r_j\oplus[j<i]$, exactly the patched tag with $t=0$ in an orientation-preserving chart. An orientation-reversing chart changes the common $t$. The height order selects the three over/under pairs. $\square$

Exact rational controls checked 500 random configurations and the historical orbit families. This is a genuine geometric correspondence for the stated straight-line class, not a universal curved-disk result.

## 8.3 Named local transverse-triple class

**Theorem 13 (local $C^1/C^2$ transverse-triple correspondence; mathematical).** Suppose three embedded arcs have distinct heights at a triple projection, pairwise non-collinear tangents, a generic small unfolding with no other local crossings, and nondegenerate first-order intersection ordering. On each sufficiently small side of the triple, the physical net has the straight-line form of Theorem 12 applied to the tangent lines. The two sides have opposite side bits and are related by the encoded `Step`, under the same consecutive-visit and `Clear` hypotheses.

The proof uses the implicit crossing equations: crossing parameters are $O(\varepsilon)$, the tangent-pair matrices are invertible, leading-order intersection order is the tangent-line order, and tangent/height signs persist for small $\varepsilon$. The nondegeneracy hypothesis excludes a vanishing side determinant at first order. This argument covers the cited $C^2$ bump family. It does not cover degenerate triples, arbitrary curved disks, singular/wild projections, or a global exterior.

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

The determinant at $AC$ is $2$. At $AB$ it is $1+3r^2-8cr>0$. At $BC$ it is $q(x)=1-3x^2+8cx$, which is concave with positive values at $0$ and $1/2$, hence positive throughout. Therefore every $c\ne0$ has exactly three transverse double points, and the family is a fixed-boundary smooth R3 isotopy through one ordinary triple event.

With starts $(0,2,4)$, `rev=0`, `t=false`, labels $(A,B,C)=(0,1,2)$, and heights $(2,1,0)$, the exact rows are

| Side | $AB$ | $AC$ | $BC$ |
|---|---|---|---|
| $c>0$, `side=false` | $(0,2,0)$ | $(1,4,0)$ | $(3,5,0)$ |
| $c<0$, `side=true` | $(1,3,0)$ | $(0,5,0)$ | $(2,4,0)$ |

These equal the patched `FSwitch.disk` rows. The existing encoded `valid` theorem supplies local `Step Bool.not` for the empty exterior or any supplied `Clear` abstract exterior. No specific global geometric closure is inferred.

The exact Python controls and core Lean certificate passed. Lean verifies integer homogenizations and finite row arithmetic; the monotonicity, concavity, intermediate-value, and smooth-embedding arguments are mathematical, not project-level real-analysis Lean. An initial claim that the historical bump had a persistent triple was false and is withdrawn: at its center, $A_c(0)=(0,c)$, so for $c\ne0$ only $BC$ crosses there.

## 8.5 Derived reversals and the cyclic first-visit obstruction

The earlier fixed-label failures need a `rev=0` qualifier. For $y=-2x,5x,1$, natural labels with derived frame data

$$
\operatorname{rev}=(1,0,0),\qquad \operatorname{side}=0,\qquad t=1
$$

match the physical rows exactly, with reference crosses $-7,-2,-5$. Thus there is no unqualified fixed-natural-label Frame-level obstruction.

For the cyclic tangent triangle, a separate finite obstruction is real. Among eight fixed-point-free maps on three elements, exactly two are 3-cycles and six have type $2+1$. The `rev=0` `late^side` templates have type $2+1$; relabelling conjugation preserves type. m3's core Lean certificate proves that no `rev=0` template realizes the 3-cycle after relabelling. Derived frame reversals nevertheless permit a Frame-level match. This reconciles the earlier $0/96$ result with Theorem 12.

## 8.6 Whole tables remain a separate issue

Encoded cyclic-mask determinant changes $1\to5$ and $3\to1$ remain. In the independently replayed braid control, exactly four of 16 subsets differ—values $(3,1),(1,5),(1,5),(3,1)$—and 12 agree; the differing subsets are exactly those whose local switched mask is cyclic. This does not refute the six-strict-height-order theorem, but it prohibits an unqualified universal whole-labelled-table assertion. The local cubic `Step` example likewise does not prove whole-table invariance for arbitrary exteriors.

# 9. Geometric Wirtinger and presentation packaging

The later `Knot-Wirtinger` source declares arbitrary-basepoint `ClassicalProjection.marked_wirtinger` in the regular projection/lift model. Its statement includes actual based meridian circles, surjectivity of `FreeGroup.lift m`, and exact kernel equal to the normal closure of the crossing relators. `empty_wirtinger` treats the crossing-free group separately, while `geometric_order` requires two site arguments and produces the custom cyclic profile.

Pairs 4 and 8 found no counterexample inside those declarations. The prior 199-module/3,399-constant/57-root/35-axiom-report receipt remains historical and artifact-caveated. Fresh small checks against historical `.olean` files confirm interfaces, not a clean source rebuild.

## 9.1 Universal-property presentation equivalence

**Theorem 14 (new standalone formal).** If `FreeGroup.lift m` is surjective and its kernel is exactly `Subgroup.normalClosure R`, then there is an explicit multiplicative equivalence

$$
\operatorname{PresentedGroup}(R)\simeq G,
$$

with the expected quotient-word and generator formulas.

Surjectivity descends directly from surjectivity of the free-group map. For injectivity, if a quotient word maps to one, its representative lies in the kernel, hence in `normalClosure R`, so the quotient word is already one. m12's `PASS2-Presentation.lean` compiled with standard axioms only.

The coordinator also assembled the actual `marked_presentation_rebuilt` client against historical `WMarked` oleans. The original snippet encountered only an `unnecessarySimpa` linter failure; replacing `simpa` with `simp` gave exit 0 and standard axioms for the based presentation and generator formula. This is a formal repackaging of the same marked meridians returned by `marked_wirtinger`, not independent geometric generation, relator minimality, or coherence with the separately chosen `C.wirtinger`.

m4's separate abstract certificate gives explicit `Fin 4` permutations distinguishing naive signed-crossing rewrites and proves that the two negative-sign words are conjugate-inverses with equal normal closures. It does not prove geometric minimality or a full sign-transport theorem.

# 10. Crossing-free and finite Alexander profiles

## 10.1 Zero-site constant-one bridge

**Theorem 15 (zero-site custom profile; mathematical deduction from source declarations).** In the regular model with `IsEmpty C.Site`, the constructed-cover counts, group-probe profile, and empty-diagram paint profile are all constant one. Each represents $1$ through `Cyclic.trivial_profile`, and the determinant table is the $0\times0$ determinant $1$.

*Proof.* `GenZero.empty_wirtinger` supplies, after choice, an isomorphism of the fundamental group with $\mathbb Z$. Let $f$ be the resulting monodromy. `BuiltOrder.build_from_degree` gives a path-connected integer quotient cover whose `Cover.number` is $f$. Since the group is abelian, the derived probe is trivial. `Cover.same_counts`, or the direct downstairs/subsingleton argument, shows every deck-indexed return-path count is one. `Palette.empty_paint` and `Cyclic.trivial_profile` give the same constant-one diagram/group profiles. Only emptiness and the existing regular-model hypotheses are used. $\square$

This closes the earlier **mathematical** zero-site custom-profile gap. It does not provide a new original-module Lean file proving the entire deduction, and it does not identify the profile with standard homological objects.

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

## 10.4 Standard identification remains open

`Cyclic.Represents`/`Cover.counts` is the project's custom finite equivariant counting profile. No supplied result identifies it with a standard $\mathbb Z[t,t^{-1}]$-Alexander module presentation, its Fitting ideal, or singular $H_1$ of the infinite cyclic cover with deck action. The older `LaurentOrder` source is not present in the newer 199-module extraction. Those identifications remain open rather than being silently inferred from constant-one or finite-matrix examples.

# 11. Mirror, reversal, Jones ties, and registration data

## 11.1 Transformation laws and unresolved branches

Planar mirror uses generator-wise inversion and normal-closure transport. Parameter reversal uses the shifted map $g_i\mapsto(g'_{\operatorname{incoming}'(i)})^{-1}$; naive global inversion fails the repaired figure-eight controls. Height negation needs slot/basepoint conjugators. Failure of a bare assignment is a rewriting diagnostic, not proof that no common conjugate exists.

m14's new `PASS2-MirrorComparison.lean`, independently replayed by m6 and the coordinator, proves for height negation the explicit alternatives

$$
\operatorname{Same}P Q\ \lor\ \operatorname{Same}P Q.\operatorname{reverse},
$$

and the corresponding abelianized meridian equality-or-inverse alternative. It does **not** select the reciprocal/inverse branch or prove deck inversion. Full based-generator, normal-closure, arbitrary-basepoint, and cyclic-cover transports remain open, as does an actual TTTF/Riley `ClassicalProjection` with compatible lift.

## 11.2 Jones cohort and failed discriminators

The exact cohort has 249 words and 12,371 unordered pairs, partitioned into 9,943 immediate splits, 322/722 intermediate classes, and 1,384 persistent pairs as defined by the source pipeline. All 1,384 persistent pairs have equal full Laurent polynomials on all 654,558 allowed common contexts. Direct-state controls and 307 gain switches were also replayed.

Consequently no scalar final-polynomial phase, magnitude, root evaluation, or ordered profile computed only from those compared polynomials can split the persistent pairs. This is a limitation of the detector, **not** knot identity, isotopy, or mirror equivalence. A non-Jones resolution remains absent.

Independent complex gains can erase a comparison only when both compared values are nonzero; if exactly one is zero, scaling cannot create equality. The alleged `6_3` README sign erratum is retracted: its polynomial and the CSV coefficient map are identical and reciprocal. The previously reported missing `tietze_certificate.py` was a path miss; the file exists at `.ultramath/smy5nxh08/m6/round2/tietze_certificate.py` and its abstract replay passes.

## 11.3 Affine reporting corrections

The affine residual CSV has 222 rows, and 220 displayed residual strings fail exact subtraction because the fields were independently rounded. Two symmetric maxima occur:

$$
+0.00026523716576884316925114890279798724
$$

at forward $j=-28,X=0.378$, and its negative at reverse $j=28,X=0.322$. The summary selects the reverse case; its `maximum_signed_residual_at_root_midpoints` field is therefore a selected-maximum-absolute residual, not the maximum signed residual. Both extrema and the rounding convention must be reported.

# 12. Atlas, mesh, source history, and finite software records

## 12.1 The 34-face mesh: vertex and face actions

The stored object has 58 vertices and 34 directed faces. Exact tuple lookup gives:

- $z:(x,y,z)\mapsto(-x,-y,z)$ has **29 vertex transpositions**, beginning $(1,58)$;
- its induced directed-face action has **17 transpositions**, exactly the README list $(1,19),(2,18),\ldots,(17,34)$, with cyclic shifts allowed;
- central inversion has 29 vertex transpositions and sends every directed face to a reversed directed face.

Thus the older sentence “the documented 17-swap receipt is wrong” conflated index sets. The correct statement is **29 vertex transpositions and 17 directed-face transpositions; the README displays the face action**. The 17 face pairs are not a complete vertex certificate. m8's PASS2 and the coordinator's independent archived-mesh reconstruction agree.

![Source images for the 34-face and nested/offset models. These panels are computational illustrations, not physical-clearance evidence.](figures/fig5-source-computations.jpg)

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

and the $+j,+i$ endpoint is $(30/97,78/97,0)$; both have radius squared $72/97$. The One Tree display map agrees up to positive scale and proper axis rotation. Only the first two variable-ratio twin prefixes were computed exactly. Fixed ratio-5 transport and two prefixes do not prove a full variable twin-prime path or place that path on the fixed-ratio tree. No browser/WebGL equivalence follows.

The pair-7 reports also preserve the One Tree `ln(a/11)` code-versus-`ln a` prose distinction, missing `BallJoins`, unavailable external half-tick enumeration, and empty historical attempt logs. The internal 27-grid reconstruction gives 44/90 under all-distinctness and 52/90 under same-ranking; it is not the unavailable external 44/90 replay.

## 12.4 Source/package and figure audit

m8's PASS1 inventory contains 630 per-file rows plus 13 tree digests; m16's independently checked inventory has 862 rows. Static declaration inspection found all 291 selected declarations, with namespace/version qualifications. All five draft figures regenerated byte-identically from `make_figures.py`, and Figure-5 source images match their archived hashes.

These are source and artifact checks, not fresh kernel proofs. In m16's `PASS1-AUDIT.json`, 44 of 75 principal declaration `line` fields are one line too small because a whitespace regex consumed the preceding newline. All 75 names exist; only the line index is defective.

Reversible cuts, visible-split catalogues, and large bank replays remain finite software records on their supplied inputs. They do not certify physical rope clearance or live-browser behavior. m8's new large cuts/blocks replays are excluded from compliant new evidence under the run's resource restriction; the stored historical values are not silently promoted.

# 13. Consolidated theorem and evidence ledger

| Result | Strongest accepted status | Essential limit |
|---|---|---|
| Short full-valued reconstruction | Prior formal | Labelled tables, not words or knot types |
| Exact fibre $2^{n-\rho-b}$ and bound $2^{n-3}$ | Prior formal | Presented plus separate Completion; natural truncation |
| Optimal $k(A)$ off-root supplementary bits | Prior formal | Existential selection; extra observations |
| Completion $\iff$ matrix/operator idempotence | New standalone formal | General finite GF(2), not geometric realization |
| Least overall/non-edgeless word ambiguity | Lean witnesses plus exact Python minimality | Enumeration/minimality not formalized in Lean |
| Presented $\iff$ Completion through $n=5$ | Exact finite computation | $n\ge6$ open |
| Finite extremal sharpness | Prior formal | Finite spherical model |
| Regular realization of every extremal member | **New mathematical proof** | No Lean `ClassicalProjection` term yet |
| Extremal $2^{q-1}$ fibre on one regular projection | Mathematical geometry plus standalone formal transport | General reindexing/formal geometry still open |
| Ordered visits suffice for tables/fibres | New small formal corollary of prior `same_word` | Spherical common-word setting |
| Mirror turn vectors give same tables/fibres | New standalone formal | No isotopy conclusion |
| All-$n$ Goeritz signed identity | Mathematical proof | Scalar $K_{ij}$ required; not all-$n$ Lean |
| Symmetric $2\times2$ Goeritz identity/sign controls | Two new standalone formal certificates | Does not formalize all-$n$ |
| Straight-line/local transverse R3 correspondence | New mathematical proof | Named nondegenerate local class only |
| Explicit analytic cubic R3 isotopy | Mathematical proof plus exact/core Lean controls | No project geometry term or global closure |
| `rev=0` cyclic first-visit obstruction | New core formal finite theorem | Not a general derived-frame obstruction |
| Marked Wirtinger source theorem | Source audit with historical formal receipt | No clean 199-module rebuild |
| Presented-group equivalence and marked client | New standalone formal plus coordinator client check | Repackaging, not independent geometry/minimality |
| Zero-site custom profile constant one | New mathematical deduction | Original-module formalization and standard homology open |
| Empty `firstIdeal` is bottom | Standalone exact counterexample | Requires separate empty-case convention |
| One-/three-site matrix controls | Exact computation plus small standalone formal | Finite cases only |
| Height-negation polynomial/meridian alternatives | New small formal against historical oleans | Inverse/deck branch not selected |
| Jones persistent ties | Exact finite computation | No identity/isotopy or non-Jones resolution |
| Mesh, ruler, and fixed transport values | Exact finite computation | No Erdős theorem or full variable path |
| Figures/package inventory | Fresh artifact/source checks | Static audit, not kernel verification |

# 14. Corrections and retractions that must travel with the paper

1. **Regular extremal realization:** the older “mathematically open” wording is superseded by Theorem 8. Only its Lean formalization remains open.
2. **Rotation necessity:** ordered visits suffice for tables/fibres. `orderAt` matching is a stronger rotation-system condition, not a necessary table condition.
3. **Zero-site profile:** the custom constant-one bridge is now proved mathematically. Standard Alexander/Fitting/singular-homology identification is not thereby solved.
4. **Goeritz notation:** define $K_{ij}=b_i^TG^{-1}b_j$ as a scalar. Do not substitute ordinary inverse entries.
5. **Mesh indices:** use 29 vertex transpositions and 17 directed-face transpositions. The README's 17 pairs are correct for faces.
6. **Blind-pair rows:** the $(25,5,11)$ full record has 35 rows; 27 is historical script coverage and 17 is wrong.
7. **Fixed-label R3:** quote `rev=0` obstructions only with that qualifier. Derived frame reversals can rescue fixed natural labels.
8. **Historical bump:** m11's proposed persistent-triple objection is withdrawn; $A_c(0)=(0,c)$.
9. **`6_3` documentation:** the alleged sign erratum is false and retracted.
10. **Tietze path:** `tietze_certificate.py` exists; the earlier missing-file sentence was a path miss.
11. **Affine schema:** record both symmetric extrema and independently rounded display strings; rename the selected-maximum field before reuse.
12. **Mirror bit wording:** raw `above` flips under parameter reversal, while the accompanying construction also flips `turn`, preserving oriented `turn XOR above`.
13. **Audit line fields:** m16's 44 off-by-one JSON line values must be fixed before using that file as a line index; declaration presence is unaffected.
14. **Frozen false claims:** PASS1 errors remain frozen for provenance and are corrected only in PASS2/coordinator records. They are not silently deleted.

# 15. Remaining gaps and smallest next steps

## G1 — Formalize regular extremal geometry

Construct in Lean the explicit $C^1$ curve of Theorem 8, including planarity, angle inequalities, smoothing disks, periodicity, nonzero derivative, seam, transversality, events, and site equivalence. Supply the general drawing/visit reindexing wrapper. STZ/chart/seam formalization is an alternative route, not a substitute for these fields.

## G2 — Extend R3 beyond the named local classes

State and prove or refute a correspondence for a wider curved-disk class, including degeneracies. Construct a nontrivial geometric exterior and global closure where a global theorem is wanted. Formalize the cubic root and transversality arguments if a project-level certificate is required.

## G3 — Separate physical whole-table transport from encoded generality

Determine the exact theorem, if any, for whole labelled tables under the six strict-height orders and arbitrary admissible exteriors. Preserve the cyclic-mask counterexamples and do not use them as physical strict-height instances.

## G4 — Clean Wirtinger verification

Run a fresh, resource-bounded, in-bounds build/replay of the 199-module source with provenance and axiom reports. Small checks against historical `.olean` files do not close this. Prove coherence with `C.wirtinger` or relator minimality only if separately established.

## G5 — Original-module zero-site and standard Alexander identification

Formalize Theorem 15 in modules importing the original sources. Separately construct the singular-$H_1$/deck-action identification, a Laurent-module presentation, and the correct Fitting-ideal comparison. Handle the empty-range ideal convention explicitly.

## G6 — Mirror/TTTF completion

Select the inverse meridian/reciprocal polynomial branches from actual slot/basepoint conjugators; formalize deck inversion and arbitrary-basepoint normal-closure transports. Construct the repaired TTTF `ClassicalProjection` plus compatible lift and match visits, turns, overpasses, and relators. Fresh `PlanarTietze` elaboration also remains undone.

## G7 — Abstract Presented/Completion boundary

Settle whether Presented implies existence of Completion for $n\ge6$, or produce a counterexample. The $n\le5$ enumeration is not evidence of a general proof.

## G8 — Atlas variable path and unavailable raw inputs

Generalize the two exact variable-ratio prefixes to a complete path proof with an explicit positive-rational interface and all-sample extraction. Obtain the original external half-tick enumeration, `BallJoins`, raw 305 MB NetCDF, and other named missing inputs before making claims that depend on them. No Erdős bound follows from the finite computations already present.

## G9 — Physical and external acceptance claims

Preregister and run any desired physical clearance experiment separately. No arbitrary-isotopy, singular/wild, physical-rope, atom/gravity, official acceptance, priority, or publication claim is established by this paper.

# 16. Reproducibility and verification record

The full worker evidence is under `.ultramath/smy6fgmbl/m1` through `m16`. Each directory contains its two pass reports, failure/command records, manifests, scripts, and preserved failed attempts. `SWARM-RECORD.md` gives the actual accepted directions and verdict times. The compact new-only ZIP copies those worker directories and selected coordinator checks without duplicating the original corpus.

Examples of coordinator replay commands that completed successfully with warnings as errors are:

```bash
lean -j1 -DwarningAsError=true \
  .ultramath/smy6fgmbl/m1/Pass2Completion.lean
lean -j1 -DwarningAsError=true \
  .ultramath/smy6fgmbl/m8/PASS2_Goeritz.lean
lean -j1 -DwarningAsError=true \
  .ultramath/smy6fgmbl/m16/PASS2_Goeritz.lean
lean -j1 -DwarningAsError=true \
  .ultramath/smy6fgmbl/m11/PASS2-CubicR3Core.lean

python3 .ultramath/smy6fgmbl/m11/PASS2-cubic-r3.py
python3 .ultramath/smy6fgmbl/m11/PASS2-counterpart-check.py
```

The m1 independent numerical JSON and both m11 JSON outputs were byte-identical on replay. The four displayed Lean files report no `sorryAx`; their declarations use either no axioms, `propext` alone, or the standard `propext`/`Classical.choice`/`Quot.sound` set as applicable. Other accepted small certificates and bounded replays are documented in the individual verdicts and member command files.

No full 175/199-module build, dependency installation, credential request, public push, external backup, protected Comparator/Palomar run, or publication action was performed. Process deviations—including m8's byte-identical shared-file touch, prohibited large cuts/blocks replays, and the m6/coordinator full Jones replay—are explicitly recorded in `SWARM-RECORD.md` rather than omitted.

# References and source anchors

[1] B. Shtylla, L. Traldi, and L. Zulli, *On the realization of double occurrence words*, arXiv:0709.2933v1, Theorem 2, PDF p. 3. Local source SHA-256 `3b29a0089ba23c5bcd7064e7a73642e232b0728655917324acccd0b7bbf1aa72`. External mathematical realization criterion; not formalized here. <https://arxiv.org/abs/0709.2933>

[2] A. Khan, *Experimental Mathematics Approach to Gauss Diagrams Realizability*, arXiv:2108.02873, especially §2.2 and Proposition 2; prior-art context for the algebraic realizability condition. <https://arxiv.org/abs/2108.02873>

[3] J. Hass and T. Nowik, *Invariants of Knot Diagrams*, arXiv:0708.2509, §2; background for crossing-local smoothing data, not evidence for whole-table invariance. <https://arxiv.org/abs/0708.2509>

Principal original project declarations include `Knot.reconstruction`, `Knot.count_tables`, `Knot.optimal_bits`, `Knot.upper_bits`, `Knot.sharp`, `Bracket.reconstruct`, `Pairs.recover`, `Short.extend`, `Count.exact_count`, `Protocol.optimal_selection`, `Protocol.minimum`, `World.extremal`, `World.family_graph`, `Projection.realize_embedded`, `ClassicalProjection.candidates/count/upper/physical`, `SwitchGeometry.physical_sign`, `Move.FSwitch.crossing_swap`, and the later `ClassicalProjection.marked_wirtinger` source packet. Exact source paths, versions, and hashes are in the worker manifests and source ledgers.

# Appendix: accepted worker reports

| Pair | Builder PASS1 → checker PASS2 | Independent checker PASS1 → builder PASS2 |
|---|---|---|
| 1 | `.ultramath/smy6fgmbl/m1/REPORT.md` | `.ultramath/smy6fgmbl/m9/REPORT.md` |
| 2 | `.ultramath/smy6fgmbl/m2/REPORT.md` | `.ultramath/smy6fgmbl/m10/REPORT.md` |
| 3 | `.ultramath/smy6fgmbl/m3/REPORT.md` | `.ultramath/smy6fgmbl/m11/REPORT.md` |
| 4 | `.ultramath/smy6fgmbl/m4/REPORT.md` | `.ultramath/smy6fgmbl/m12/REPORT.md` |
| 5 | `.ultramath/smy6fgmbl/m5/REPORT.md` | `.ultramath/smy6fgmbl/m13/REPORT.md` |
| 6 | `.ultramath/smy6fgmbl/m6/REPORT.md` | `.ultramath/smy6fgmbl/m14/REPORT.md` |
| 7 | `.ultramath/smy6fgmbl/m7/REPORT.md` | `.ultramath/smy6fgmbl/m15/REPORT.md` |
| 8 | `.ultramath/smy6fgmbl/m8/REPORT.md` | `.ultramath/smy6fgmbl/m16/REPORT.md` |

The package is new-only in the sense that it contains the Dec 27 swarm outputs and coordinator deliverables. Original papers, archives, datasets, build trees, and previous packages are referenced by path/hash rather than duplicated.
