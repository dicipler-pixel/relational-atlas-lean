# Native geometric Wirtinger project

The 199 Lean modules reproduce the reference source, including its 132 base modules and the 67 modules added for the geometric proof. Use Lean v4.35.0 and Mathlib v4.35.0 at the manifest revision. All 199 proof sources and the two replay programs are byte-identical to the dated source. The Lake dependency manifest here fixes the upstream revisions for replay. Stay in this subproject to leave the parent toolchain unchanged.

```sh
sha256sum -c SHA256SUMS
cd lean
lake exe cache get
lake env python3 ../src/replay.py --plan
JOBS=3 KERNEL=1 lake env python3 ../src/replay.py
```

With INDIVIDUAL=1 the last command also requests individual replay of the 67 added modules. The project check collects the project constants and replays them against the external imports only. Its LeanChecker driver uses unsafe metaprogramming outside the proofs. WirtingerCheck prints 35 axiom reports. Inspect the theorem statements as well as the counts.

Start with [marked_wirtinger](lean/WMarked.lean), [exact_crossings and geometric_order](lean/WKernel.lean), [assembly](lean/WExact.lean), and [the crossing-free case](lean/GenZero.lean). The signed relations use one common basepoint transport for coherently oriented meridians. The degree cover in this project uses the stated counting profile. A conclusion about a Fitting ideal needs more argument.

The separate Palomar project compares a finite subset. Its import adjustments must never be copied over this reference tree.
