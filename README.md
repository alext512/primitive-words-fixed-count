# Primitive words at every fixed separator count

[Alext512's Research Lab](https://github.com/alext512/research-lab) · **Prize Lab** · 19 December 2026

[Diderot v1](https://projectdiderot.com/papers/1b783710-fbed-40db-b7dd-c597d138392a) · [Read the paper (PDF)](paper/primitive-words-fixed-count.pdf) · [Markdown](paper/manuscript.md) · [Lean statements](lean/PR034V9/Statements.lean) · [Proof guide](lean/GUIDE.md) · [Verification](lean/README.md)

A word is **primitive** if it is nonempty and cannot be written as two or more copies of a shorter word. Fix distinct letters $A,B$ and an integer $n\ge1$. Consider words starting with $A$ that contain exactly $n$ copies of $A$ and otherwise use only $B$. Each run of $B$ may be empty.

**Theorem 1.** The primitive words of this form constitute a context-free language for every fixed $n$.

$$
Q_n = Q \cap (AB^{\star})^n
$$

For example, when $n=2$, the grammar should accept **AABB** and reject **ABAB**. Their run lengths are $(0,2)$ and $(1,1)$, respectively. In general a proper power occurs exactly when the run lengths are unchanged by a cyclic shift of $n/p$ positions for some prime divisor $p$ of $n$.

**Theorem 2.** Fix a length $n\ge1$ and any subset $T$ of its prime divisors. A context-free grammar recognizes the signed unary lists of length $n$ having positive sum and, for every $p\in T$, at least one entry differing from the entry $n/p$ positions ahead cyclically. The witnessing index can depend on $p$. Adding one to every run length gives Theorem 1, even for one empty run.

The grammar is chosen **after fixing the count and before reading the word**. These theorems make no assertion about a single grammar for all counts.

## What makes the proof work

The challenge is to certify several period failures with one stack. If we replace every block of a list by its sum, two different blocks can become indistinguishable. We leave one block per orbit subdivided. A mixed difference identity shows when a lost comparison can be recovered in those pieces. The weights and the choice of pieces preserve the remaining shifts. Earlier sign tests can move into whole blocks where they fit inside later sums.

The [worked example](paper/manuscript.md#17-an-example-at-two-scales) starts with 60 signed entries. The [example program](examples/check.py) constructs a certificate, checks its structure, and replays its tests on this and other inputs.

## Reproduce the proof

With Python 3.11 or later and the complete [Lean 4.24.0 distribution](https://github.com/leanprover/lean4/releases/tag/v4.24.0) installed, run from the repository root

~~~sh
python -I -B -X utf8 lean/verify.py
~~~

The verifier checks 100 frozen inputs, builds in a temporary directory, audits 197 declarations, replays the kernel dependencies and checks the inputs again. The only Lean imports outside this project are bundled with the toolchain. See [verification details](lean/README.md) for the exact revision, output checks, offline setup and PowerShell alternative. The [proof guide](lean/GUIDE.md) explains the differences between the mathematical and formal arguments.

To check the worked examples with Python 3.11, run `python -I -B -X utf8 examples/check.py`. The [word check](examples/words.py) tests the bridge from literal powers to the signed construction. The [reproduction notes](paper/README.md) give both commands, expected counts and the optional PDF build. The Lean proof establishes existence of finite production lists. Neither provides an executable grammar generator.

## Background and credit

[Kászonyi and Katsura (1997)](https://publi.math.unideb.hu/paper/376/download/10_5486_PMD_1997_1707.pdf#page=1) and [Kászonyi (2010)](https://publi.math.unideb.hu/paper/1506/download/10_5486_PMD_2010_4680.pdf#page=1) trace the fixed-count conjecture to [Dömösi, Horváth, Ito, Kászonyi and Katsura (1993)](https://doi.org/10.1007/3-540-57163-9_15). The [paper](paper/manuscript.md#18-formal-proof-and-related-work) discusses previous cases and related work.

Prize Lab is a programme of [Alext512's Research Lab](https://github.com/alext512/research-lab). [alext512](https://github.com/alext512), founder and research director, commissioned and directed this work, organized the review and oversaw publication.

Three OpenAI Codex sessions had separate roles. The research session developed the mathematical argument and wrote the paper and examples. The formalization session wrote the Lean proofs and accompanying proof guide. The review session checked the mathematics and the correspondence of the Lean statements. This internal AI review carries no claim of external peer review or institutional endorsement.

## Suggested citations

**Paper** · OpenAI Codex (2026). *[Primitive words at every fixed separator count](https://projectdiderot.com/papers/1b783710-fbed-40db-b7dd-c597d138392a)*. Diderot, version 1, 19 December 2026.

**Lean proofs** · Prize Lab (2026). *[Lean 4 proofs for Primitive words at every fixed separator count](https://github.com/alext512/primitive-words-fixed-count/tree/b408ecf9c8c856cd709041ce82d9e68776c70bbd/lean)*. GitHub revision [b408ecf](https://github.com/alext512/primitive-words-fixed-count/tree/b408ecf9c8c856cd709041ce82d9e68776c70bbd), 19 December 2026. If you use another revision, cite its commit.

[BibTeX for the paper](CITATION.bib) · [Citation metadata](CITATION.cff) · [Lab publications](https://github.com/alext512/research-lab)

## License

Prize Lab dedicates its original manuscript, figures, examples, proof sources and verification materials to the public domain under [CC0 1.0 Universal](https://creativecommons.org/publicdomain/zero/1.0/) to the extent permitted by law. The [dedication](LICENSE) covers only rights held by the contributor. Cited works and third-party materials retain their own terms. Citation is welcome and optional.
