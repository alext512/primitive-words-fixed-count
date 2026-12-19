# From the two languages to the finite choices

Alext512's Research Lab · Lean 4.24.0

This guide follows the [paper](../paper/manuscript.md) by section. The namespace is `PR034V9`. The root [PR034V9.lean](PR034V9.lean) imports the complete proof.

## 1. Read the conclusion before the construction

[Statements](PR034V9/Statements.lean) ends with `fixed_grammar` and `signed_grammar`. Both choose the nonterminal type, a list covering that type, a start symbol and a literal finite list of rules **before** quantifying over the input word. The symbols of a right side are a disjoint sum of nonterminals and terminals. [Leftmost](PR034V9/Productions.lean) emits a leading terminal or replaces a leading nonterminal by a right side from the list. Only a finite derivation ending with the empty stack and no remaining input succeeds. The model permits empty and unit productions. Every right side in the result has length at most two.

Internally, [Grammar](PR034V9/Grammar.lean) uses inductive finite parses. The sets of possible nonterminals and leaf words at each nonterminal have finite enumerations. Leaves emit zero or one symbol. Root alternatives become unit productions from a new start. [The conversion](PR034V9/Leftmost.lean) prepends a parse to an arbitrary continuation in one direction. In the converse it splits the output between the substituted right side and the rest, then contracts the first part to its parent. Thus the finite rule list and the parse definition accept exactly the same words.

### Theorem 1

$A,B$ are distinct elements of an arbitrary type. Other letters cannot occur in an accepted word. [Runs](PR034V9/Runs.lean) concatenates $A B^{k_i}$ for a list of exactly $n$ natural numbers. The power quantifier ranges over every word in the ambient alphabet, with exponent at least two. If the formatted word is a power, its root starts in $A$ and contains only $A,B$. The proof parses this root and uses injectivity of run encoding at each separator. [Samples](PR034V9/Samples.lean) identifies powers of a finite list with periodic repetitions. [RunPeriods](PR034V9/RunPeriods.lean) takes a prime divisor of the exponent and proves the converse for each prime dividing $n$. An exponent need not be prime. There is no squarefree condition on $n$.

[Fixed](PR034V9/Fixed.lean) uses the signed values $1+k_i$. This translation preserves every equality, and its sum is positive even for one empty run. With a single separator the list of prime divisors is empty. With $n>1$ all-empty runs fail every required shift. [Audit](Audit.lean) separately derives the statement using the flattening of $n$ words each in $AB^\star$.

### Theorem 2

The input alphabet has four symbols. A positive or negative integer has the corresponding sign followed by its absolute number of strokes. Zero is one zero sign. [Unary](PR034V9/Unary.lean) defines this convention. The spelling is injective on all finite integer lists. [SignedLists](PR034V9/SignedLists.lean) uses ordinary list sum and an index $i<n$ with different entries at $i$ and $(i+n/p)\bmod n$, separately for each $p$ in the selected list $T$. [Audit](Audit.lean) verifies the statement with dependent indices into the actual list. The [prime predicate](PR034V9/Prime.lean) requires at least two and only trivial natural divisors. $T$ has no repetitions and can be empty, unordered or a proper subset. The negative and nonzero total variants follow by sign reversal and finite union.

[Frame](PR034V9/Frame.lean) and [Render](PR034V9/Render.lean) implement both spellings with groups of three internal slots $1,c-1,x$. The first supplies a guaranteed marker, the second is erased, and the last supplies the magnitude. Their sum is $c+x$. Take $c=0$ and choose one of finitely many sign profiles for Theorem 2. Take $c=1$ and require $x\ge0$ for Theorem 1.

## 2. The finite induction

A signed vector is represented by a sequence on natural numbers with a specified period $n>0$. Its length-$n$ sample determines it uniquely. [Data](PR034V9/Data.lean) records prime labels, divisibility and periodicity separately from the acceptance condition. All divisions by a prime use the current ambient length. Each finite test requires strict positivity of the total and failure of the indicated periods.

[Certificate](PR034V9/Certificate.lean) proves `finite_test`. For fixed $T,n$ there is a **single finite menu**. Every certificate in it has depth at most $|T|$. On every valid input the joint test holds exactly when some certificate accepts. The empty-label certificate checks just the positive total.

A nonterminal [branch](PR034V9/Branch.lean) holds the surviving label list $P$, a width $h$, an anchor $s$, a nested list of earlier widths, ordered subdivision offsets and a [plan](PR034V9/Rule.lean). Write $b=\prod_{p\in P}p$, so $n=bh$. The plan specifies a nonempty chosen sublist $S$, integer weights and the open mask. The two functions are periodic modulo $\prod_{p\in S}p$. [Code](PR034V9/Code.lean) injects each branch into eight bounded lists, recording positive and negative weight parts separately. Sampled values determine the entire functions. Recursive choices are finite by induction on the number of labels. The output length can increase.

The essential separation is between [Shape and Check](PR034V9/Stage.lean), which suffice for soundness, and the stronger witness `Route` used in the proof of coverage. Soundness asks for structural data, the earlier comparisons on closed blocks, a terminal test and a successful child. It never uses privacy, input-dependent invariance or the existence of a nonzero component of the input. Coverage is free to use all of them to choose a successful branch. Allowing extra structural choices is harmless because every accepted branch is proved sound.

## 3. Coverage and terminal tests

### Sections 4–6 and 15

[Cuts](PR034V9/Cuts.lean) gives detection at some boundary from a failed shift of the original vector. [Cover](PR034V9/Cover.lean) removes redundant boundaries until each has a direction detected there alone. Such a direction is called private relative to the retained family. [Largest](PR034V9/Largest.lean) selects a largest private prime $q$ when several boundaries remain. Another boundary then supplies a smaller prime missed here.

[Prune](PR034V9/Prune.lean) retains precisely the directions missed by the signs of the selected full sums, in the case where signs vary and $q$ is retained. The new list is nonempty and strictly shorter. [Lift](PR034V9/Lift.lean) checks both directions of the boundary argument at width $Lh$. Old misses remain misses. A detection survives at some lift. In the reduced family, any boundary still detecting $q$ must have the selected old boundary as parent. With just one such surviving lift of the old boundary, retain $q$ and the smaller missing prime. With several lifts, choose the largest private prime among them and use a private prime at a different lift. The formal [Smaller](PR034V9/Cover.lean) predicate only requires a miss when the smaller prime $\ell$ belongs to the current label list. In the paper’s specific lift, $\ell$ stays on that list because the discarded directions were detected by the signs.

[Route](PR034V9/Route.lean) iterates this argument and keeps the selected boundary congruent to each earlier anchor. The final private direction survived every earlier coarsening. [Fit](PR034V9/Fit.lean) uses invariance of each earlier sign pattern along that final direction. The two members of a pair forbid at most two common translates in the final orbit. When any blocks are open there are at least three translates. With every block closed no avoidance is needed. The translated pairs remain on the nested grids. Only the resulting differently signed pairs on closed blocks occur in the accepting test.

### Sections 8–11

The proof works with integers, including for weights. [CRT](PR034V9/CRT.lean), [Detection](PR034V9/Detection.lean) and [Stride](PR034V9/Stride.lean) connect the residue table to the block cycle, its shifts and the full scalar product.

The passage to a suitable support $S$ takes a direct route. [Discard](PR034V9/Discard.lean) sums out an axis other than $q$ whenever a change along $q$ survives. At termination a nonzero difference between two $q$ sections has zero line sums on all remaining axes. Iteration exhibits a nonzero full mixed difference. All surviving axes were detected on the original table. Scalar products against weights supported there are unchanged by the discarded sums. [Isolation](PR034V9/Isolation.lean) subtracts aligned swaps to obtain the pairing of two lower-dimensional differences. Induction gives a nonzero pairing for some permutation. [Orient](PR034V9/Orient.lean) sums the cyclic translations of one coordinate to zero and thus obtains a strictly positive pairing. [Choose](PR034V9/Choose.lean) combines the two arguments. This proves the needed selection without formalizing the averaging-operator decomposition.

[Weight](PR034V9/Weight.lean) proves the general weight lemma for any list of distinct prime labels with $q$ present and a smaller prime absent. The integer table has zero line sums, no zero entries, an upper bound $K>0$, and attains $K$ on every $q$ line. Division by $K$ gives the normalized rational statement. The proof bounds $K\le48+4q$. It never assumes a matching lower bound of $-K$. [Bound](PR034V9/Bound.lean) obtains an absolute bound using the other entries of the line, sufficient for the finite branch code.

| Case | Seed and scale $K$ | Verified lengths of zero-sum mixtures |
| --- | --- | --- |
| $q=3$, 2 absent | [Doubled triples](PR034V9/Triples.lean), $2$ | 3, 5, 7 |
| $q=5$, 3 absent | [Signed rotations](PR034V9/Five.lean), $2$ | 2, 5 |
| $q=5$, 2 absent | [Extended triples](PR034V9/OddFive.lean), $48$ | 3, 5, 7 |
| $q\ge7$ | [Seven entries](PR034V9/Seven.lean) and [splitting](PR034V9/Stretch.lean), $4(q-6)$ | 2, 3 |

The checks cover each translated mixture. [Seed](PR034V9/Seed.lean) adds mixtures and combines arbitrarily many axes. The odd five-entry case uses a variation. On the same 105 translates as the triples take 24 times the doubled triple followed by $u,-u$, where $u$ is the product of the three contrasts taking values $(2,-1,-1)$, $(4,-1,\ldots,-1)$ and $(6,-1,\ldots,-1)$ on the seed axes. This keeps the scale independent of the number of input axes. The one-boundary case has a separate product of contrasts on the chosen coordinates and needs no peak property.

### Sections 7 and 12–14

[Offsets](PR034V9/Offsets.lean), [Partition](PR034V9/Partition.lean) and [Retain](PR034V9/Retain.lean) sort the actual retained cuts and split every block at their offsets. If the selected boundary misses $p$ and only it sees $q$, then at every offset one of the two differences vanishes on all full sums. [Mixed](PR034V9/Mixed.lean) proves (4) and shows that a differing piece recurs at the same within-block position in the open block of a $q$ orbit.

[Prepare](PR034V9/Prepare.lean) treats the one-boundary and multiple-boundary alternatives separately. A sign change can be checked on two closed blocks with weights one. In the other case all signs of the witness are positive. Choose a table with positive pairing. For multiple boundaries [Marks](PR034V9/Marks.lean) selects one maximum per $q$ line. With one boundary everything is closed. [Plan.gate_sound](PR034V9/Rule.lean) needs only positive sums on the **closed** blocks in the weighted case. If blocks are open, the cap yields
$\sum_i W_i V_i\le K\sum_i V_i$
because each open coefficient equals $K$. This is valid even if an open sum is negative. A period in a chosen direction would force the weighted sum to vanish. The positive sum required of the child therefore forces the chosen failures.

[Output](PR034V9/Output.lean) concatenates one weighted sum for each closed block or all $m$ weighted pieces for each open block. Its exact total is $\sum_i W_i V_i$ with $W_i=K w(i)$ when using scaled weights. For each remaining prime $p$, its length $N$ is $p$ times the number of output slots from the first $b/p$ blocks. A period yields a period in the output by periodicity of the weights and mask. Conversely, for coverage, unequal full sums force unequal portions even when open. A differing piece in an open block has a partner in an open block with the same nonzero weight. [Transfer](PR034V9/Transfer.lean) and the original-cut reduction combine these statements in both directions.

## 4. Why these tests are context-free

### Sections 3, 4 and 16

[Laws](PR034V9/Laws.lean) isolates six operations. [Assemble](PR034V9/Assemble.lean) proves the signed theorem for any class with those operations. [Implement](PR034V9/Implement.lean) supplies them from finite grammars. No closure axiom is left in the concluding statements.

1. Internally, [Segment](PR034V9/Segment.lean) concatenates runs of units carrying a slot label and polarity. A zero slot has an empty run. Labelled sums recover all entries, including omitted zeros. [Format](PR034V9/Format.lean) proves regularity of ordered runs and simultaneous sign restrictions. It also supplies extensionality and finite union.
2. [RotateG](PR034V9/RotateG.lean) constructs cyclic closure by traversing the context of a cut in a parse tree. [Spin](PR034V9/Spin.lean) relabels the units and filters to canonical order. Even a cut through a run cannot change the vector because the labelled sums are invariant.
3. [Balance](PR034V9/Balance.lean) recognizes one balanced piece with either initial sign. [Passage](PR034V9/Passage.lean) and [Grow](PR034V9/Grow.lean) prove that balanced insertion keeps every labelled sum and can realize every word of one label with the specified amount.
4. [Expand](PR034V9/Expand.lean) maps a signed unit to the signed copies for its group's multiplier. [Pull](PR034V9/Pull.lean) uses inverse image of the language enlarged by balanced insertions. On canonical inputs, membership is equivalent to membership of exactly the desired list of weighted sums, including cancellations to zero. This uses a common nonzero integer multiplier per group. These are precisely the pullbacks required by the proof. The broader substitution statement with arbitrary individual coefficients, including zeros, is unnecessary here.
5. [Inline](PR034V9/Inline.lean) replaces a finite grammar's leaf languages with their grammars. [Product](PR034V9/Product.lean) tracks the states of a transducer on each side of a parse. This yields [substitution](PR034V9/Substitute.lean), [inverse images for nonempty letter images on finite alphabets](PR034V9/Inverse.lean) and [regular filters](PR034V9/Stamp.lean). A single positive slot is a nonempty repetition. Grouping all slots into one obtains the positive-total test.

At a fixed branch the sign records contain finitely many signs at finitely many prescribed levels. [Signals](PR034V9/Signals.lean) proves that equal records transfer the checks between periodic vectors. [Records](PR034V9/Records.lean) takes the finite collection of records realized by some passing vector. One such representative per record suffices, even though its magnitudes need not be bounded. An input need only have the specified signs. The proof uses classical existence here and provides no algorithm to enumerate just the realizable records.

[Scale](PR034V9/Scale.lean) first connects the weighted output to the top list. The [levels](PR034V9/Level.lean) expose whole earlier groups on closed blocks and keep the same separated pieces on open blocks. [Merge](PR034V9/Merge.lean) checks consecutive groupings between levels nested by divisibility. [Raw](PR034V9/Raw.lean) checks the first grouping from the rotated input. Thus one can impose the sign restriction for a level and then pass to a finer level by inverse image. No intersection of two arbitrary context-free languages is used.

## Reproduction and limits

See the [verification instructions](README.md) and [consumer checks](Audit.lean). The proofs are independent of the paper's illustrations and the example program. This verifies the mathematical existence statements. The precise tables, the positive aggregate, the earlier comparisons and the grammar operations are all checked. Claims about a constructive implementation, bounds on grammar size or parse counts, and a single grammar for an unbounded separator count require separate arguments.
