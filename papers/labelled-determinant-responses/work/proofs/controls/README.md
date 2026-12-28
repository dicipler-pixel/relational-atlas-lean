# Finite controls and illustration

Run inside this directory, with assertions enabled. Python tests other than the illustration and PDF packaging use the standard library.

```sh
g++ -O3 -std=c++17 Presented.cpp -o /tmp/presented
/tmp/presented 8 > /tmp/presented.csv 2> /tmp/exceptions.csv
cmp /tmp/presented.csv presented.csv
cmp /tmp/exceptions.csv exceptions.csv
g++ -O2 -std=c++17 -Wall -Wextra G7Audit.cpp -o /tmp/G7Audit
/tmp/G7Audit exceptions.csv > /tmp/independent.csv
cmp /tmp/independent.csv G7Audit.csv
python3 Octahedron.py | cmp - octahedron.json
python3 Expansion.py | cmp - Expansion.json
python3 check_plait.py | cmp - plait.json
python3 check_laurent.py --misses /tmp/row-misses.jsonl | cmp - laurent.json
cmp /tmp/row-misses.jsonl laurent.jsonl
```

The labelled enumeration sets the last vertex's neighbours by degree parity. Both predicates force even degrees. A graph on the other vertices uses one free bit per edge, at position i(i−1)/2+j for 0 ≤ j < i < n−1. Each line in exceptions.csv records n, that integer, a completion flag and a status for presentation (0 success, 1 nonsquare, 2 mirror, 3 mixed). The search checks the two predicates independently and stores all mismatches. G7Audit checks every mismatch again using permutation orbits and direct binary elimination. Its first-delta fields give a representative of each exceptional subclass. For n = 0 the empty graph has the single table and there is no root to omit.

The octahedral script independently uses the double state sum, a brute kernel test and all ordered starts and contexts with unordered pairs. Expansion.py compares the literal phase sum and the principal-minor formula. These programs check finite cases. The unbounded mathematical argument is in §4.

The plait test uses rational phase data at joins and events. Its mutations are deliberate. A one-letter tail cannot detect a reversal. The Laurent control tests unit actions, non-scalar shear, a nonunit action and reversal of one row. All observed failures of the deliberately invalid variants are in laurent.jsonl. The primary evidence for continuous event exhaustion and the module comparison is Lean.

The new §6 plot uses NumPy and Matplotlib. Its horizontal and vertical scales agree. The PDF build uses Pandoc with Tectonic and pdf_images.py (PyMuPDF and Pillow) to package the five RGB line figures with an indexed palette. Full-size source plots are preserved. The sixth figure is a photographic montage inherited from the frozen edition.
## One-bit correction and nine-site search

Run these commands from this directory. The second C++ program uses the old predicates with arrays enlarged to hold nine vertices and 512 states. The program enumerating orbits uses independent tests.

```sh
set -eu
out=$(mktemp -d)
g++ -std=c++17 -O3 -Wall -Wextra -Werror Orbit9.cpp -o "$out/orbit9"
"$out/orbit9" >"$out/rows" 2>"$out/exceptions"
cmp "$out/rows" orbit9.csv
cmp "$out/exceptions" orbit9-exceptions.csv
sed '/^int main/,$d;s/\[8\]/[9]/g;s/\[256\]/[512]/g' Presented.cpp >"$out/Predicates.inc"
g++ -std=c++17 -O3 -Wall -Wextra -Werror -I"$out" Cross9.cpp -o "$out/cross9"
"$out/cross9" > "$out/cross9.csv"
tail -1 orbit9.csv | cmp - "$out/cross9.csv"
python3 -B break_octahedron.py | cmp - break_octahedron.json
python3 -B mutation_masks.py | cmp - mutation_masks.json
python3 -B edge_audit.py | cmp - edge_audit.json
python3 -B Disjoint.py | cmp - disjoint.json
```

Each row of [orbit9-exceptions.csv](orbit9-exceptions.csv) represents a full class of labelled failures of the converse from presentation to completion, fixing the last label. The free mask uses the lower triangular order above. Expand by arbitrary permutations of the first n−1 sites, then join the last site to those of odd degree. The multiplicity is the number of distinct free masks obtained. The fourth column is the correction. The witness column records a kernel vector with cut size 2 modulo 4, or −1 if none exists. The last column gives distinct full tables per short record. Mask bits are numbered from 0, starting at the least significant bit. Every labelled miss can be recovered from the stored representatives.

Orbit9 uses vertex augmentation, canonical minimization within degree blocks and full diagonal elimination. It compares whole rows across all starts and all roots. It also checks the squared difference between the counts of zeros and ones against the polar-kernel size times the number of starts when the correction is zero, and against zero otherwise. Cross9 scans all 268,435,456 free masks at nine sites. Adjacent transpositions generate each orbit. Matching parity and completion propagation check one representative per orbit. It checks the orbit list in both directions, its multiplicities, corrections, counts and supplied witnesses. The counts through eight sites agree with both earlier implementations.

The edge audit retains ordered edge lists and a pass/fail bit for each combination in lexicographic order. Zero means failure. It checks separation both on periods and on observed conflicts. The single-copy mutation audit records every bad start for each deleted diagonal and aggregate violations of the other deliberately false laws. The paired test stores separating lists for all twelve roots. The kernel proofs for the concrete wrong and right pairs and the two-component case are separate from the Palomar targets.

## Six-site figure

Run `python3 -B cut_plot.py` here with NumPy and Matplotlib after replaying Octahedron.py. The adjacency and all 64 magnitudes come from octahedron.json. The plot reindexes the tuple output by the site weights 1, 2, 4, 8, 16 and 32. A filled vertex belongs to the shift. An orange dashed edge has exactly one filled endpoint. The code checks the row parities, six cut edges, equal bit counts and complementation of all 64 entries before rendering. Positions show the abstract graph only.

## Exact six-site failure locations

[mutation_masks.json](mutation_masks.json) records every wrong-sign, raw-floor and missing-switch failure. Decode each hex string in byte order. Bit 0 of the first byte is the first test, and a set bit denotes failure. For either mixed test enumerate $(x,s,i,j)$ lexicographically with $x,s$ from 0 to 63 and $i,j$ from 0 to 5. Skip equal sites and contexts $s$ containing either tested site. For the missing switch, use every $(x,s)$ in the same order. [The diagonal omissions](break_octahedron.json) give actual starting indices. Every case of the global quarter turn survives, as expected from the squared norm.
