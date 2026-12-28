# Silent Alexander roots

Use Python 3.12 with assertions enabled. From the integrated edition directory run

```sh
python3 -m pip install database-knotinfo==2026.11.2 sympy==1.14.0 numpy==2.3.5 matplotlib==3.10.8 pillow==13.0.0
python3 -B replay/roots/verify.py > roots-result.txt
diff -u replay/roots/expected.txt roots-result.txt
python3 -B replay/roots/draw.py --output silent-roots.png
```

The verification requires only SymPy and the pinned data package. NumPy, Matplotlib and Pillow are for the illustration. The package is [Sebastian Oehms' snapshot](https://pypi.org/project/database-knotinfo/2026.11.2/) of [KnotInfo](https://knotinfo.org/) by Charles Livingston and Allison H. Moore. The 13-crossing signature-function data are credited to Malcolm Gabbard. The CSV SHA-256 must match ed4447ff81dc50e2561764760d631356186c34e2dd35f89cc84e0a4d8fedd3d0. The scripts fetch no inputs. The edition ran both commands using CPython 3.12.16. The original PNG hash is 95ac08f37ecac6c0c9ef3a990719f70fa2bd073f420a9ca03e31669cd544feb3. Font and rendering versions can change pixels.

The optional `--subset DIR` on either command uses an existing 697-record export at `DIR/roots/repeated_knots.json` and the planar-diagram field from `DIR/diagrams.csv` with the checksums in the source. Only the first line's input count changes from 12965 to 697. The full run reproduces the numerical findings without the export.

The verification isolates roots in the real variable t + 1/t, reconstructs the two-variable characteristic polynomial by integer matrix calculations, and determines inertia from coefficient signs. Decimal tolerance only matches records. The algorithm uses the stored signatures and available order labels for retrospective comparison and for reconstituting the historical filter. It also computes a diagram Smith form, the quadratic-coordinate kernel sizes, the input-dependent precision bound and fixed-modulus counterexamples. The public script uses a different interpolation variable from the initial calculations in squared cotangent. Earlier independent matrix compression and transformation-control receipts are distinguished in the source ledger.

The failed ordinary color predictions are all enumerated in expected.txt. Agreement of the mod-nine screen on 524 cases does not establish its converse. The symbolic calculation exhibits a family contradicting the converse for every fixed modulus. The matrix argument and proof of the adaptive bound are in the paper. These computations carry no Lean or comparator status.
