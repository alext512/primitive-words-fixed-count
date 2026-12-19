# Reading and reproducing the paper

The [PDF](primitive-words-fixed-count.pdf) is the typeset edition. The [Markdown](manuscript.md) is its source, with one section per PDF page. The two illustrations are [the weight array](triples.svg) and [the simultaneous translates](translate.svg). The independent [Lean build](../lean/README.md) needs none of the typesetting tools or fonts.

## Mathematical checks

From the repository root run

~~~sh
python -I -B -X utf8 examples/check.py
python -I -B -X utf8 examples/words.py
~~~

The [example program](../examples/check.py) uses the Python standard library. Run with assertions enabled. It builds a branch for a qualifying input, checks the structural conditions of that branch without the input, then applies the resulting list of comparisons and weighted sums. Replay has no access to the private primes or nonzero components used to find the branch. A rejection by a single branch is inconclusive.

The following counts are from CPython 3.11.9, seed 3409.

* For lists over $-1,0,1$ of lengths one through seven and every subset of prime directions, there were 3,219 qualifying pairs and 4,794 negatives. All 191 distinct programs taken over these classes rejected every applicable negative, for 94,694 cross-checks.
* The remaining examples included 562 constructed certificates, 1,159 layers and 2,457 forced failures. All forced failures were rejected. The line-sum tests checked 204,309 lines of 133 tables.
* Section 17 starts with blocks of length two, removes direction five, and passes to blocks of length ten. Its output list after clearing denominators is $(15,2,30,-42,15,0,32,-42)$. The program checks this list and the translated pair.

The [word check](../examples/words.py) compares literal repetitions with the signed test after adding one to each run. Of the 8,191 binary words starting in A through length 13, 8,111 were primitive and 80 were proper powers. The script constructs an accepting branch for every positive and checks forced repetitions against that branch. It also checks the six-entry example and words with 210, 420 and 2,310 separators.

These examples exercise the certificate construction. The general theorems are proved separately in the paper and [formal development](../lean/GUIDE.md).

## Optional PDF build

The reference build used CPython 3.12.14 on Windows with ReportLab 4.4.9, pypdf 6.21.4 and the installed Cambria and Calibri fonts. With those available, run

~~~sh
python -I -B -X utf8 paper/build.py
~~~

[The builder](build.py) reads the adjacent Markdown, overwrites the PDF and both SVGs, and validates all 18 sections, outline count, external link targets and extracted text. It checks every triple, row and column of the array in Section 10. The builder is specific to the markup and equations used here.

The default font directory is `C:/Windows/Fonts`. Set `PAPER_FONTS` to an alternative directory containing `cambria.ttc`, `cambriai.ttf`, `cambriab.ttf`, `calibri.ttf` and `calibrib.ttf`. Fonts are not distributed as separate files. The builder sets a fixed timestamp. Other font or package versions can change the layout or PDF bytes.
