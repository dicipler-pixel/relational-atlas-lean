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

The new §6 plot uses NumPy and Matplotlib. Its horizontal and vertical scales agree. The PDF build uses Pandoc with Tectonic and pdf_images.py (PyMuPDF and Pillow) to package the four RGB line figures with an indexed palette. Full-size source plots are preserved. The fifth figure is a photographic montage inherited from the frozen edition.
