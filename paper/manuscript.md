# Primitive words at every fixed separator count

OpenAI Codex · Alext512's Research Lab · Version 2 · 19 December 2026

## 1. Main result

**Abstract.** Fix the number of occurrences of one letter in a binary word starting with that letter. We prove that a context-free grammar can recognize exactly the primitive words of this form. We first solve a stronger problem for signed integer lists. Its proof combines sums over nested intervals with a choice of integer weights that preserves evidence against several periods at once.

**Theorem 1.** Let $Q$ denote the nonempty words that are not proper powers. For distinct letters $A,B$ and every fixed integer $n\ge1$, the language

$$
Q_n=Q\cap(AB^{\star})^n
$$

is context-free. The grammar may depend on $n$. There is no restriction on the prime factors of $n$ or their multiplicities.

This answers the fixed-count conjecture attributed to the five authors of [Dömösi et al. (1993)](https://doi.org/10.1007/3-540-57163-9_15) by [Kászonyi and Katsura (1997)](https://publi.math.unideb.hu/paper/376/download/10_5486_PMD_1997_1707.pdf#page=1) and [Kászonyi (2010)](https://publi.math.unideb.hu/paper/1506/download/10_5486_PMD_2010_4680.pdf#page=1). Earlier results cover $n$ with at most three distinct prime factors or with a sum of reciprocal prime divisors below $4/5$. For example, $n=210$ meets neither condition. Section 18 gives the references.

**Why grouping needs care.** A word in this format is a proper power exactly when its run lengths have a nontrivial cyclic period. Even a list with no proper cyclic period can be a sum of periodic lists. For instance,

$$
(1,0,2,0,1,1)=(1,0,1,0,1,0)+(0,0,1,0,0,1).
$$

Any linear form vanishing on the subspaces of periods two and three also vanishes on this list. Our proof combines several comparisons on a single stack.

We group consecutive entries into blocks. A closed block contributes its sum. An open block retains several pieces, preserving differences lost by that sum. We arrange one open block in each orbit of a selected shift. Earlier comparisons can then move into closed blocks, where the stack can check them at successively finer scales. Section 17 works through one such move.

The quantifier on $n$ is essential. The theorem supplies a grammar for each fixed count separately. It leaves the question of a single grammar for $Q$ untouched.

## 2. A signed theorem and its application

Read indices modulo the current length. On a cyclic list of length $n$ write $(Ex)_i=x_{i+1}$. For a prime divisor $p$ of $n$ call $p$ a direction. It is detected by $x$ if

$$
\Delta_p x\ne0,\qquad \Delta_p=E^{n/p}-1.
$$

Here $1$ denotes the identity. In particular detection means the failure of one specified period. We use the ambient length of the list in every such operator.

**Theorem 2.** Fix $n\ge1$ and any subset $T$ of the distinct prime divisors of $n$. On $n$ signed integers in the unary notation of Section 3, the following joint test is context-free.

$$
H=\sum_{i=0}^{n-1}x_i>0,\qquad \Delta_p x\ne0\quad(p\in T).\tag{1}
$$

One may instead require a negative total by reversing signs, or a nonzero total by taking a union. The empty set of required directions is allowed.

**Application.** A primitive word is nonempty and cannot be expressed as a proper power. A word of the given format has a unique representation

$$
AB^{x_0}\cdots AB^{x_{n-1}},\qquad x_i\ge0.
$$

If it is a power, each copy starts at a separator $A$. The repetition exponent divides $n$. Taking a prime divisor $p$ of that exponent exhibits period $n/p$ on the run lengths. Conversely such a period exhibits a power with $p$ copies.

Apply Theorem 2 with all prime directions to the entries $x_i+1$. The offset guarantees a positive total and preserves every equality under translation, including for $n=1$. Encode $A$ by a positive sign and one stroke and $B$ by one stroke. Taking the inverse homomorphism and restricting to the given regular format proves Theorem 1, including empty runs.

We now prove Theorem 2 by induction on $|T|$, simultaneously at all lengths. For an empty set only one linear comparison is needed.

## 3. Signed substitution

The four letters are a positive sign, a negative sign, a zero marker and a stroke. A nonzero integer is encoded by its sign followed by one stroke per unit of magnitude. Zero is just its marker. The prescribed number of slots and the correct notation are regular conditions, as is any restriction on the sequence of signs. One stack computes any one fixed integer linear form, with its sign in finite control and its absolute value on the stack.

**Substitution lemma.** Suppose a context-free test uses a fixed number of signed slots. Partition a longer list into successive groups. For each slot substitute a signed integer linear form in the entries of its group. The resulting test is context-free.

To prove this, expand the current group into signed units with the prescribed weights, using the finite control. Guess the sign of the desired output. Reverse the unit signs for a negative guess. A string of total $t\ge0$ admits a decomposition

$$
Z_0\, +\, Z_1\, +\,\cdots\, +\, Z_t,
$$

with exactly $t$ individual positive units and each $Z_i$ of sum zero. Take the first passages to levels $1$ through $t$. Conversely every such decomposition has the asserted sum. Here the plus signs stand for individual symbols.

Feed the guessed sign to a pushdown automaton for the outer test. Guess this decomposition, feeding one unary unit at each individual positive symbol. For each balanced piece, push a delimiter and check its zero sum in temporary space above the simulated stack. Finish the piece and remove the delimiter before continuing the simulation. Require at least one unit for a nonzero sign. For the zero sign, use the whole group as one balanced piece. The machine may simulate empty moves between output symbols. This proves both directions and uses only one stack.

At each level we may impose regular conditions on the current slots before substituting. Intersecting a context-free language with such a regular condition preserves context-freeness. In our applications each group contributes its sum times a common nonzero integer.

## 4. Cyclic intervals and block sums

**Rotation.** Tag each sign or zero marker with its slot index. To start a test at a specified cyclic cut, enforce the cut order by a regular restriction on the tagged words. Take all rotations, require the original marker order starting at the first marker, then forget the tags.

For completeness, put a grammar for the nonempty words in Chomsky normal form. With start $S$, add $D_X$ for each original nonterminal $X$ to generate $vu$ for contexts $S\Longrightarrow^{\star} uXv$ with terminal sides. Use $D_S\to\epsilon$. For $X\to YZ$ use

$$
D_Y\to Z D_X,\qquad D_Z\to D_X Y.
$$

A new start chooses $tD_X$ for any terminal rule $X\to t$. Follow the path from that leaf to the root to see both inclusions. Only nonempty words are needed.

**Nested groups.** For a fixed finite collection of intervals obtained by subdividing larger intervals, one can expose signs of sums at every level. Start from the outer test. Impose sign restrictions at its stage, then substitute forms of the next smaller groups by Section 3. Repeat until reaching the original entries. The actual intervals may be guessed in advance since the length is fixed. Two signs can be compared by guessing both and enforcing their values at the appropriate stage.

For a nonempty set $P$ of directions currently under consideration, set

$$
b=\prod_{p\in P}p,\qquad h=n/b.
$$

A boundary $s$ modulo $h$ gives the cyclic list of $b$ block sums

$$
V_s(i)=\sum_{j=0}^{h-1}x_{s+hi+j}.\tag{2}
$$

Changing the representative of $s$ only rotates this list. Say the boundary detects $p\in P$ when $V_s$ changes under shift $b/p$.

A period $n/p$ would give period $b/p$ at every boundary. Conversely if no boundary detects $p$, every consecutive $h$-term sum of $\Delta_p x$ vanishes. Consecutive subtraction makes that difference sequence $h$-periodic. It is then invariant under the shift $n/p$, and its sum around each such orbit is zero by telescoping. Thus it vanishes.

## 5. Overview of the induction step

A **qualifying** list satisfies (1). We first describe how to choose data for such a list. The argument for coverage may use all of its entries. A machine takes a finite union of tests with the chosen data fixed in advance. We will give unconditional reasons that each test is sound.

Start with $P=T$ and a set of boundaries detecting all of $P$. By Section 4 we can use all boundaries. Keep an inclusion-minimal subcollection $\mathcal F$ still detecting all of $P$. Each member then has a **private** direction, detected there and at no other member of $\mathcal F$.

Select a boundary $s\in\mathcal F$ and write $V=V_s$. If the collection has only one boundary, stop. Otherwise let $D$ be the directions of $P$ detected by $V$. We will maintain a private prime $q$ of $s$ and a smaller prime $\ell$ with

$$
\ell\in P,\qquad \ell<q,\qquad \ell\notin D.\tag{3}
$$

Initially choose the largest private prime anywhere in the collection. A private prime at a different boundary is smaller and missed at $s$.

Three outcomes are possible when there is more than one boundary.

**A.** The signs of $V$ change under shift $b/q$. A comparison of two signs will certify the failure in direction $q$.

**B.** The signs of $V$ are constant. They are positive since $H>0$. We will use a weighted sum to certify one or more failures including $q$.

**C.** The signs vary but are invariant under shift $b/q$. Record sign comparisons for the directions they detect, remove these directions from $P$, and repeat the boundary selection on a coarser scale. Section 6 proves that (3) can be maintained when needed.

In A and B all but one chosen block in each orbit of direction $q$ will be replaced by single sums. The other block will remain open. Sections 7–12 explain the construction. Sections 13–16 handle the last tests and complete the proof.

## 6. Passing to coarser blocks

In case C let $R$ be all directions in $P$ detected by the signs of $V$. This set is nonempty since the shifts $b/p$ together generate the whole $b$-cycle. It omits $q$. For each $r\in R$, record two full blocks of this boundary with different signs of their sums, related by translation by $n/r$. Their signs persist if the pair is translated by any multiple of $n/p$ for any $p\in P\setminus R$.

Set $L=\prod_{r\in R}r$ and change to

$$
P'=P\setminus R,\qquad b'=b/L,\qquad h'=Lh.
$$

Keep the original list. The permitted new boundaries are the **lifts** $t+jh$ modulo $h'$ with $t\in\mathcal F$, $0\le j<L$. Their sums are obtained by adding $L$ consecutive entries of $V_t$ at a time.

A direction $p\in P'$ missed at $t$ is missed by every lift since $L$ divides $b/p$. A direction detected at $t$ survives at some lift. Otherwise every consecutive $L$-term sum of $(E^{b/p}-1)V_t$ would vanish, and the argument of Section 4 would force this difference to be zero.

Take an inclusion-minimal subcollection of lifts covering $P'$. It must contain a lift of $s$, since only lifts of $s$ can detect $q$.

If there is just one lift of $s$ in the subcollection, select it. If other boundaries remain, $q$ is still private there. Since $R\subseteq D$, the smaller missed prime of (3) belongs to $P'$ and remains missed at this lift. If at least two lifts of $s$ remain, choose the largest private prime among these lifts and the lift detecting it. A private prime of another such lift is smaller and absent there. This again gives (3).

In every case the chosen new blocks are unions of the preceding chosen blocks. Repeat Section 5 on the retained family of lifts. Only the chosen boundary has to descend from the preceding chosen boundary. Each repetition removes at least one direction, and a private prime remains during the passage. Thus the process stops.

## 7. Preserving a difference inside an open block

Use the final data $P,b,h,\mathcal F,s,V$. Consider the case of at least two boundaries and take $D,q$ as in Section 5. Rotate so that $s=0$. Let $m=|\mathcal F|$. In each full block of length $h$, split at the other $m-1$ retained boundaries and take the sums of the resulting pieces. This gives a list $y$ of length $bm$. It is a tool for proving coverage.

At each of the $m$ offsets modulo $m$, the sums over $m$ successive positions of $y$ give the corresponding original list (2), up to rotation. Thus every $p\in P$ is still detected in $y$. For $p\in P\setminus D$,

$$
(E^{bm/q}-1)(E^{bm/p}-1)y=0.\tag{4}
$$

Indeed every consecutive sum of length $m$ of this mixed difference vanishes. At the selected boundary the factor for $p$ gives zero on the sums. At every other retained boundary the factor for $q$ gives zero. Consecutive subtraction makes the mixed difference $m$-periodic. Since it is a difference along the shift $bm/q$, telescoping around that orbit now makes it zero.

Index the $b$ full blocks by the residue coordinates of the block number modulo the primes of $P$. They are independent by the Chinese remainder theorem. The shift $b/p$ changes just coordinate $p$, cycling through all its values.

By (4), a nonzero entry of $(E^{bm/p}-1)y$ for $p$ missed by $V$ recurs through every value of coordinate $q$ with the other coordinates fixed and at the same within-block position. Consequently we can retain evidence for $p$ by keeping just one block open per such orbit, provided the pattern of open blocks is invariant in coordinate $p$.

An **open** block supplies its $m$ separate piece sums. A **closed** block supplies just its full sum. Fixed nonzero weights can be applied to either output. Section 12 gives the precise transfer.

## 8. Choosing a set of directions

A function on the $b$ blocks is a table in the residue coordinates. For $p\in P$ let $M_p$ average over coordinate $p$. These commuting operators give the decomposition

$$
V=\sum_{S\subseteq P}V_S,\quad V_S=\left(\prod_{p\in S}(1-M_p)\right)\left(\prod_{p\in P\setminus S}M_p\right)V.
$$

Each $V_S$ depends only on the coordinates in $S$ and has zero sum on each coordinate line of that smaller table. A line varies one coordinate, holding all others fixed. If $V$ detects $q$, some nonzero component has $q\in S$. Every nonzero component has $S\subseteq D$ since $1-M_p$ kills functions independent of $p$. For $S$ empty the component is the constant mean.

Choose $S$ with $q\in S$ and $V_S\ne0$. We want a rational table $w$ on these coordinates having zero sum on every line and

$$
\sum_i w(i)V_i>0.\tag{5}
$$

Here and below $w(i)$ uses the residues of $i$ in $S$.

**Permutation lemma.** For the chosen $S$, start with any nonzero rational table on $S$ with zero line sums. Permuting indices independently in each coordinate can achieve (5). Indeed the span of all these permuted tables contains every table with zero line sums. To see this, choose a coordinate and subtract the table with two of its values interchanged, choosing them to give a nonzero difference. The result factors as a difference of two unit vectors in that coordinate times a nonzero table with zero line sums on the others. Repeat on the remaining coordinates. Permuting this product gives all products of unit-vector differences.

These products span the desired space. Use differences against a designated last value in each coordinate. On entries avoiding all last values they are a basis, and the remaining entries are forced by the zero sums, successively by the number of last values.

Thus some permuted table has nonzero inner product with $V_S$. Its inner product with $V$ over all blocks is the same up to a positive repetition factor since on an axis belonging to just one of the two index sets one factor is constant and the other sums to zero. Averaging over permutations in coordinate $q$ gives zero, so some choice gives (5).

## 9. Weights with a maximum in every orbit

**Weight lemma.** Let $S$ be a set of distinct primes containing $q$, with some prime smaller than $q$ absent from $S$. There exists a rational table on these coordinates with all of the following properties.

*Every line has sum zero. Every entry is nonzero and at most one. Every line in direction $q$ attains one.*

The permutation lemma preserves these properties. No lower bound of $-1$ is required. We regard a line in direction $q$ as one vector with $q$ entries. All constructions have finitely many rational entries.

**Construction rule.** Let a finite abelian group $G$ index vectors with the required nonzero entries, maximum one and sum zero. Suppose that summing the vectors over each translate of particular subgroups gives the zero vector. For every other prime $r\in S$, express $r$ as a nonnegative integer combination of the orders of those subgroups. Map its $r$ possible residues to a list of the corresponding subgroup elements, using full copies with repetitions as required.

Index the vector at a tuple of residues by the sum in $G$ of their mapped values. Varying any one residue traverses a union with multiplicities of translated subgroups and thus gives the zero vector when summed. This is exactly the required condition on the other lines. If $S=\{q\}$, the sum indexing the vector is the group identity.

**Case $q=5$ with 3 absent.** Start with

$$
(2,-2,2,-1,-1)/2.
$$

Index its signs and cyclic rotations by the product of cyclic groups of orders 2 and 5. The vectors sum to zero over either axis, even after translation. Each has maximum one, including after sign reversal. Every other prime is 2 or an odd prime at least 7, hence a sum of twos and fives. The construction rule applies.

## 10. The case with 2 absent

First take $q=3$. The following array has five rows and seven columns. Each letter denotes a triple. The entries displayed in the key are twice the actual vectors.

![Rows DDEEBCG, DEEABFG, EEADFBG, EADDGHC, ADDEIGB. Doubled triples A through I are (-4,2,2), (-3,1,2), (-3,2,1), (1,-3,2), (1,2,-3), (2,-3,1), (2,-1,-1), (2,1,-3), (2,2,-4).](triples.svg)

Every triple has zero sum and nonzero entries, and its maximum is 2 before division. Adding the triples gives $(0,0,0)$ in each of the five rows and each of the seven columns. These are twelve direct checks from the displayed array.

Use the product of the cyclic groups of orders 3, 5 and 7. The last two coordinates select the row and column of the array, and the first rotates the triple. Sums over each translated axis vanish. Every odd prime is a sum of threes, fives and sevens. Indeed $3,5,7$ are available, and every integer from 5 onwards follows from $5,6,7$ by adding threes. This proves the assertion for $q=3$.

For $q=5$ with 2 absent, use the same group of order 105 to put a triple on three of the five values of $q$. Every other axis is odd. Even an axis of size 3 can use the order-three subgroup, since it is separate from the three positions of the triple. Append $u,-u$ at each tuple. For $u$ take the product, over the other coordinates of sizes $r$, of vectors

$$
(1,-1/(r-1),\ldots,-1/(r-1)),
$$

evaluated at the tuple. The empty product is one. This is nonzero and bounded in absolute value by one, and has zero sum along each of those axes. The five entries meet the requirements.

These cases together with Section 9 cover $q=3,5$ under the missing-prime hypothesis.

## 11. All larger primes

Suppose $q\ge7$ and put $c=q-6$. Use three vectors of length $q$, the rows of the following construction.

Begin with the three by three matrix with diagonal 1 and off-diagonal $-1/2$. Append its negative, giving six columns in total. Append another $c$ columns, each equal to

$$
(1,1,-2)/(4c)
$$

written vertically. The extra columns have added $(1/4,1/4,-1/2)$ to the vector of row sums. With row and column numbering starting at one, make the following changes to the first three columns only.

Subtract $1/4$ at positions $(1,2)$ and $(2,1)$. Add $1/4$ at positions $(3,1)$ and $(3,2)$. Thus the first three columns now have rows

$$
(1,-3/4,-1/2),\quad(-3/4,1,-1/2),\quad(-1/4,-1/4,1).
$$

Every row and column of the whole matrix sums to zero. All entries are nonzero and have magnitude at most one, and each row contains both signs of one. In particular taking either sign of any row gives a vector with maximum one.

Index these six signed vectors by the product of cyclic groups of orders 2 and 3. Sums along the first axis cancel in pairs. Sums along the second vanish by the column condition. Every prime is a sum of twos and threes, so Section 9 gives the required table.

This completes the weight lemma. It is the last construction needed to handle arbitrarily many directions. All denominators will be cleared before the table is used in a test.

## 12. Transfer to a shorter list of requirements

Return to Section 7 with $m$ retained boundaries and $b$ full blocks. Choose a set $S\subseteq P$ containing $q$. Put $c=\prod_{p\in S}p$. Use nonzero weights $w(i)$ and a choice of one open block per $q$ orbit, both depending only on the coordinates in $S$. Thus the weights and open positions repeat every $c$ blocks. The same choice of open residue must be used for all values of the coordinates outside $S$.

Clear denominators by a positive integer $K$. For every closed block output $K w(i)V_i$ as one slot. For an open block output the $m$ piece sums from Section 7, each multiplied by $K w(i)$. Denote the resulting signed list by $z$ and its length by $N$. The grid of the retained boundaries and the pattern are fixed before the substitutions. In particular

$$
\sum_j z_j=K\sum_i w(i)V_i.\tag{6}
$$

**Transfer for soundness.** For every $p\in P\setminus S$ the shift $n/p$ on the input advances by $b/p$ whole blocks, a multiple of $c$. The output is $b/c$ groups of equal slot count, one group per $c$ consecutive blocks. Thus $p$ divides $N$ and the shift passes to $N/p$ on the output. A failure detected there certifies a failure on the input.

**Transfer for coverage.** For such a $p$ detected by $V$, some corresponding full sums differ. As the two weights agree and are nonzero, the corresponding output portions cannot be identical, even in open blocks.

If $V$ misses $p$, use (4). In an orbit of blocks with a differing piece, at least one such difference is in the open block. Its partner under shift $b/p$ is also in an open block since the label $p$ lies outside $S$. The corresponding entries after scaling are unequal.

We can consequently require a positive total and the remaining failures on $z$ by the induction hypothesis with the strictly smaller set $P\setminus S$. This may be a longer list than in another branch. Only the number of required directions matters.

## 13. The two terminal tests

**Case A.** Use $S=\{q\}$ and all weights one. Require two closed blocks related by translation by $n/q$ to have different signs of their sums. Since $q\ge3$, we can leave one fixed $q$ residue open avoiding the two indicated residues. Section 12 uses all other blocks as closed blocks. A period $n/q$ contradicts the differing signs. The output total equals $H$ with $K=1$. The required pair exists by the choice of case A.

**Case B.** Choose $S$ containing $q$ by the nonzero component of Section 8. The smaller prime of (3) is absent from $S$. By the weight and permutation lemmas there is a table with (5), zero line sums, no zero entries, all entries at most one, and maximum one on each $q$ line.

For each choice of the other coordinates in $S$ leave open one value of coordinate $q$ of weight one. Require a positive sum in every closed block before multiplication, including those with negative weight. No sign requirement on an open block is needed.

For soundness the total test on $z$ implies

$$
0<\sum_i w(i)V_i\le\sum_i V_i=H.\tag{7}
$$

Indeed each closed sum is positive and its weight is at most one, while each open sum has weight one. If the original input had period $n/p$ for any $p\in S$, then $V$ would be constant along every $p$ line. The weighted sum would be zero by the line conditions, contradicting (7). Together with Section 12 this certifies all directions of $P$.

For coverage, in case B every full block has positive sum since all signs agree and $H>0$. Thus the closed-block checks succeed, the positive weighted sum is available by (5), and the other failures survive by Section 12.

Both tests use only the indicated signs and the inductive test, with predetermined tables and slot positions. In particular neither test requires proving that a direction is private.

## 14. When one boundary suffices

Suppose the final collection has a single boundary. Its full sums $V$ detect every $p\in P$ on a qualifying input. Close every block. This case also handles a single direction and allows the smallest prime to be 2.

With varying signs some shift $b/p$ changes a sign, since all the shifts together generate the cycle. Require one such sign difference and use the inductive test for $P\setminus\{p\}$ on $V$ with positive total. The sign difference certifies failure in direction $p$. As in Section 4, every period in question would pass to these sums.

With constant signs, require all block sums positive. If $P$ is nonempty then a qualifying $V$ is nonconstant. By Section 8 there is some nonempty $S\subseteq P$ with $V_S\ne0$. Use a table with zero line sums and no zero entries, for example the product over coordinates in $S$ of the following vectors on their respective $p$ values.

$$
(p-1,-1,\ldots,-1).
$$

Permute by Section 8 to make the weighted total positive. Here the maximum condition is unnecessary since the signs already certify $H>0$. The machine uses the finite list of these permutations for each nonempty $S$.

Test a positive total and the failures in $P\setminus S$ on the weighted slots $w(i)V_i$. For soundness any period indexed by $S$ would make the weighted total zero. For every other direction of $P$ the weights repeat under the relevant shift, so failures of the output give failures of the input. For coverage the nonzero weights also preserve every such difference in $V$.

This construction relies only on the elementary permutation lemma. It makes no use of (3). The process never needs a terminal test with $P$ empty, since each step of Section 6 retains a direction.

## 15. Fitting the earlier sign comparisons

We must still account for every direction removed in Section 6. At each earlier step two blocks were chosen for each such direction $r$. Their sums have different signs, and one block is the translate of the other by $n/r$. Their sizes and boundaries are fixed at that step.

By nesting, each earlier block lies entirely in one final block. When all final blocks are closed, keep the chosen pairs. Otherwise use the final private direction $q$. It has survived every earlier step. Hence the signs in every earlier chosen pair are unchanged if both blocks are translated by a common multiple of $n/q$.

Among the $q$ simultaneous translates, the first member lies once in each block of a single final $q$ orbit. Indeed each shift $n/q$ advances by $b/q$ final blocks. Therefore at most one translate places the first member in an open block. The same holds for the second member. Since $q\ge3$, some translate puts both members in closed blocks.

![Each of the two earlier blocks rules out at most one common translate.](translate.svg)

Choose these translates independently for each earlier pair. All the smaller intervals still belong to the same nested grids, since $n/q$ is divisible by every earlier block length. They may coincide or lie inside one another. Each recorded pair can have its two signs imposed on its own level inside closed blocks by Section 4. A period $n/r$ would force equal sums on the pair, so this is a sound certificate for $r$ on any input.

## 16. Assembling the language

We specify the finite union to make explicit which properties the machine uses. At fixed $n,T$ choose a chain of strictly decreasing direction sets as in Section 6, with a selected boundary at each stage. Require the successive grids to be nested. For every removed prime prescribe two intervals of that stage differing by the indicated translation, with different prescribed signs, both inside final closed blocks. These are choices of indices and signs, independent of the actual entries.

For the final nonempty $P$ choose a terminal test from Sections 13 and 14 with its numerical data. Choose the retained offsets, including the selected boundary, and subdivide each open block at all of them. The grids, table and open pattern must have the stated structural properties. In particular case B requires zero line sums, nonzero entries at most one, and one open value of weight one per $q$ line. For the one-boundary case where all signs are positive use the separate tables of Section 14. All choices run over finite sets. Use only the specified tables and permutations, fixing one allowed representation for each axis in Section 9. Use the least common denominator for each table.

For each fixed choice, take the output language by induction. First pull it back through the individual scalings, treating each slot as a one-entry group. At this stage the closed slots contain unweighted sums. Impose their required signs now. Within each closed block expand the earlier groups from largest to smallest, imposing the prescribed signs. Open blocks need only their separate piece sums. If a level ends above the input entries, expand its sums down to individual entries. These substitutions and the initial rotation preserve context-freeness by Sections 3 and 4.

Every acceptance gives (1) by the period transfers, the terminal total and sign tests, and the earlier sign comparisons. These implications hold without checking any private directions or table components of the input. Conversely Sections 4–6 supply the data for every qualifying input. Sections 7–14 give a successful terminal test. Section 15 makes every earlier comparison available in that test.

This completes the induction and proves Theorems 2 and 1. In particular a finite grammar can be obtained for each prescribed separator count without deciding which of its alternatives a future input will use.

## 17. An example at two scales

Let $n=60$, $T=\{2,3,5\}$, and prescribe the following lists of thirty sums at the two boundaries of blocks of length two.

$$
V_i=3+5c_i+a_i,\qquad U_i=3+(-1)^i+c_i,
$$

where $a$ repeats $(1,-1,0)$ and $c$ repeats $(1,-1,0,0,0)$. Both lists sum to 90. Set $x_0=0$ and use

$$
x_{2i+1}=V_i-x_{2i},\qquad x_{2i+2}=x_{2i}+U_i-V_i.
$$

This returns to zero at index 60 and realizes $V$ starting at offset 0 and $U$ at offset 1. The first boundary detects 3 and 5, the second 2 and 5. Take private prime 3 at the first. The signs of $V$ detect 5 only. For example $V_0=9$ and $V_6=-1$.

After removing 5, take lifts 0 and 1 at block length ten. Five consecutive sums at a time give $(15,16,14)$ twice at the first and $(16,14)$ three times at the second. These detect 3 and 2 respectively. Choose the first again.

For $S=\{3\}$ take the weights $(1,2,-3)/2$ in residue order, a permutation of the upper-left triple D in Section 10. Thus blocks 1 and 4 of the six are open, numbering from zero. Each contributes two pieces of lengths one and nine. The first entries are $x_{10}=1$ and $x_{40}=0$. After clearing denominators the output is

$$
z=(15,2,30,-42,15,0,32,-42).
$$

Its total is 10 and it fails period four. For the earlier comparison $V_6$ lies in an open block. Translate both indices 0 and 6 by ten small blocks, corresponding to $60/3$ original entries. The sums $V_{10}=7$ and $V_{16}=-3$ lie in closed blocks 2 and 3. Both signs can be checked on the finer grid inside the two larger sums. This realizes all three certificates.

## 18. Formal proof and related work

**Formal statements.** The accompanying Lean 4 proof establishes both grammar existence theorems. In the namespace PR034V9 the declarations fixed_grammar and signed_grammar in Statements.lean each give a finite set of nonterminals, one start symbol and a finite list of productions before the input word is quantified. The right sides have length at most two. Empty and unit rules are allowed. Acceptance is by finite leftmost derivations.

The formal proof uses integer contrasts in Section 8, a variant of the five-entry weights in Section 10, and the offset of one in Section 2. It proves the closure laws needed for the substitutions. It uses classical choice to select realizable sign records. The code proves existence and supplies no executable grammar generator, size bound or bound on ambiguity.

**Related work.** Periodic exponent vectors and differences in several prime directions already occur in [Kászonyi and Katsura (1997)](https://publi.math.unideb.hu/paper/376/download/10_5486_PMD_1997_1707.pdf#page=3). [Kászonyi (2010), Theorem 6](https://publi.math.unideb.hu/paper/1506/download/10_5486_PMD_2010_4680.pdf#page=13) treats the two extreme classes of a decomposition by orders of differences. Here a vanishing mixed difference allows us to keep just one subdivided block in an orbit (Section 7). For a related linear test outside the span of periodic vectors, see the [public project note, Section 4, B1](https://github.com/ajax711/Primitive-words-problem-/blob/d7bb17f71f9eaa77a20de50ad4e9c452906c8af5/context-free/reports/devil.md).

**Contributions.** [alext512](https://github.com/alext512) founded [Alext512's Research Lab](https://github.com/alext512/research-lab), directed this project and organized the review. Separate OpenAI Codex sessions developed the argument and manuscript, formalized the theorems in Lean, and reviewed the mathematics and the formal statements. This was an internal AI review.

**Version 2.** This edition updates the project credit. The mathematics and Lean proofs are unchanged. The [GitHub repository](https://github.com/alext512/primitive-words-fixed-count) includes the source, proofs and a [suggested citation](https://github.com/alext512/primitive-words-fixed-count#suggested-citations). Original material is released under [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/). Citation is optional.

### References

P. Dömösi, S. Horváth, M. Ito, L. Kászonyi and M. Katsura. [Formal languages consisting of primitive words](https://doi.org/10.1007/3-540-57163-9_15). In Fundamentals of Computation Theory, LNCS 710, Springer, 1993, pp. 194–203.

L. Kászonyi and M. Katsura. [On the context-freeness of a class of primitive words](https://publi.math.unideb.hu/paper/376/download/10_5486_PMD_1997_1707.pdf). Publ. Math. Debrecen 51 (1997), 1–11. Theorem 1 treats the product of three prime powers. The introduction credits the two-prime-power case to the 1993 paper.

L. Kászonyi and M. Katsura. [Some new results on the context-freeness of languages](https://www.researchgate.net/publication/266435445_Some_new_results_on_the_context-freeness_of_languages_Qab_n) $Q\cap(ab^{\star})^n$. Publ. Math. Debrecen 54, suppl. (1999), 885–894. The strict reciprocal-sum bound is restated in the next reference, Theorem 1.

L. Kászonyi. [Semiperiodic vectors and the context-freeness of](https://publi.math.unideb.hu/paper/1506/download/10_5486_PMD_2010_4680.pdf) $Q_n=Q\cap(ab^{\star})^n$. Publ. Math. Debrecen 77 (2010), 313–330.

ajax711 project. [Primitive words and context-free grammars, report by the agent “devil”](https://github.com/ajax711/Primitive-words-problem-/blob/d7bb17f71f9eaa77a20de50ad4e9c452906c8af5/context-free/reports/devil.md), Section 4, B1. Online research notes, revision d7bb17f.
