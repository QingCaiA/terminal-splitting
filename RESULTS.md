# Results and proof guide

Use $k=n+1$. All indices in the formal code start at zero. All theorem names below are in `Splitting`. The [check transcript](verification.txt) gives the full types and axiom sets. Each table row identifies the source of the corresponding mathematical assertion.

## 1. From a solution to a replacement

Let $A$ be a finite set of primes with product $R$, and $p$ a prime outside it. In the product form of Erdős–Graham's problem, start with

$$\sum_{q\in A}\frac1q+\frac1p+\frac1{Rp}=1.$$

For a tuple of positive integers $x$ of length $k$, put $P=\prod_i x_i$ and $D=\sum_i\prod_{j\ne i}x_j$. The replacement asks for

$$\sum_{q\in A}\frac1q+\sum_i\frac1{x_i}+\frac1{RP}=1.$$

Clearing denominators gives a natural number $c$ with $c+\sum_{q\in A}R/q=R$, $cp=R+1$, and equivalence of the replacement equation with $cP=1+RD$. The formal `starts` predicate includes primality and exclusion from $A$. The `endsAt` predicate imposes only the displayed identity, so a negative result excludes even repetitions and composite entries. The results concern replacements with the reciprocal of the **product**. No statement about general unrestricted $m$ with repeated denominators is needed.

| Claim | Lean declarations |
|---|---|
| Polynomial over a commutative semiring, invariant under reindexing | [fill](Splitting/Basic.lean), [fill_reindex](Splitting/Rigidity.lean) |
| Passage from the two reciprocal identities | [starts, endsAt, replacement_port](Splitting/Replacement.lean) |
| Integer and prime bounds directly for these identities | [replacement_bound](Splitting/Replacement.lean), [prime_replacement_bound](Splitting/Application.lean) |

## 2. First strict crossing

Let $p\ge2$ be an integer. Define $s_0=p$ and $s_{i+1}=s_i(s_i+1)$. Set $u=s_n$. Suppose $0<d_0\le\cdots\le d_n$ are integers. Write $S_m(d)=\sum_{i<m}1/d_i$ and $P(d)=\prod_{i=0}^n d_i$. Assume $S_m(d)<1/p$ for $0\le m\le n$ and $S_{n+1}(d)>1/p$. Then

$$ S_{n+1}(d)-1/p\ \ge\ \frac1{u(u-1)},\qquad pP(d)\ \le\ u(u-1). $$

Both equalities hold together precisely for $e=(s_0+1,\ldots,s_{n-1}+1,u-1)$. When $n=0$ this means the single denominator $p-1$. Every other admissible sorted list has both inequalities strict. A prefix exactly equal to $1/p$ is excluded from this assertion.

**Proof.** For any positive comparison list $b$ with $S_m(d)\le S_m(b)$ through $m=n$, the central comparison is

$$ 1+d_n(S_{n+1}(d)-S_{n+1}(b)) \ \le\ \frac{P(b)}{P(d)}. $$

It is strict if the lists differ. The proof uses $\log t\le t-1$ on the individual ratios $d_i/b_i$ and on $P(b)/P(d)$, and summation by parts with the nondecreasing weights $d_i$. This handles unequal total reciprocal sums. It needs no ordering of $b$.

First compare from below with the strict greedy expansion. Its first $m$ terms sum to $1/p-1/s_m$ and their product is $s_m/p$. For any strictly lower sum, multiplying the deficit by $p$ times the product gives a positive integer. Applying the comparison inductively yields $S_m(d)\le1/p-1/s_m$ through $m=n$.

Now take $b=e$. The proper-prefix estimates still apply. Write $\epsilon=S_{n+1}(d)-1/p$, $w=u(u-1)$. The last denominator satisfies $d_n<u$. The positive integer $pP(d)\epsilon$ is at least one. Thus for a different list,

$$1+d_n(\epsilon-1/w)<P(e)/P(d)\le w\epsilon.$$

Since $d_n<w$, this forces $\epsilon>1/w$ and then $P(d)<P(e)$. Direct identities and the ordering of the candidate establish attainment.

| Claim | Lean declarations |
|---|---|
| Recurrence, greedy sum and product | [syl_step, le_syl, greedy_sum, greedy_prod](Splitting/Syl.lean) |
| Weighted comparison and strict form | [compare_products, compare_products_strict](Splitting/Major.lean) |
| Lower-side bound and excess including strictness | [strict_prefix_bound, upperShape_sum, sharp_excess, sharp_excess_strict](Splitting/Sharp.lean) |
| Attainment, order and joint uniqueness | [shape_product, shape_admissible, joint_extremum](Splitting/Extrema.lean) |
| Auxiliary weaker comparison with the exact expansion | [crossing_product](Splitting/Product.lean) |
| Earliest crossing for a longer list, and sorting | [weight_mono, sorted_excess, general_excess](Splitting/Bound.lean) |

## 3. Sharp terminal bound

Assume $p\ge2$, $n\ge1$, $cp=R+1$, $x_i>p$ all integers, and $cP=1+RD$. Then

$$p(R+p)\le u(u-1).$$

First, a subsum equal to $1/p$ would force each participating denominator to divide $p$ by reducing the cleared equations modulo that denominator. Also

$$0<\sum_i1/x_i-1/p<1/(pR).$$

Sort and stop at the first crossing. The unit-fraction bound for that prefix also gives the weaker bound for the whole length. It follows that $pR<u(u-1)$. For the displayed chain $e$, $pP(e)=u(u-1)$ and $pD(e)=P(e)+1$. It furnishes a terminal with $R_*=P(e)-p$ and $c_*=D(e)-1$. The congruence $R\equiv R_*\pmod p$ improves $R<R_*+p$ to $R\le R_*$.

At equality, no proper subfamily can cross, since the shorter bound on its excess would violate the strict upper bound above. Further, $P-p=R(pD-P)$ and $P>p$ give $P\ge R+p$. Joint uniqueness therefore fixes the sorted tuple. Any tuple omitting $p+1$ loses at least one step $p$ in $R$, giving $p(R+2p)\le u(u-1)$. Odd prime $p$ and prime entries suffice for this improvement. Only the integer bound is claimed sharp.

| Claim | Lean declarations |
|---|---|
| Exact subsums excluded, excess squeezed, optimal inequality, proper subsums at equality | [no_exact_subsum, filling_excess, optimal_bound, prefix_below](Splitting/Bound.lean) |
| Attainment and chain identities | [sharp_gt, sharp_product, sharp_sum, sharp_fill, sharp_port](Splitting/Attain.lean) |
| Sorted and permutation forms of rigidity | [ordered_rigidity, sharp_rigidity](Splitting/Rigidity.lean) |
| Improvement when the successor is missing | [bound_of_omit_successor, prime_bound](Splitting/Prime.lean) |
| Separate elementary bound $R<(kp)^{2^k-1}$ valid also for $p=1$, $k\ge2$ | [gap_bound](Splitting/Gap.lean) |

## 4. The two readings of the real component

In five variables write $L_a=\{x\in(a,\infty)^5:cP=1+RD\}$. We take a component to be a maximal connected subset using the subspace topology. The code uses `connectedComponentIn` in the ambient space of five-tuples. Smoothness is stated by an explicit local graph of class $C^\infty$ in the original coordinates, with an equivalence for every height over a neighborhood of the four free coordinates. Unboundedness in the positive box is expressed by a coordinate exceeding each prescribed real bound.

For $R\ge1$, $p>0$, $cp=R+1$ over the reals, $L_p$ has a smooth unbounded component. In reciprocal coordinates $y_i=1/x_i$ for the last four indices, the first coordinate is

$$x_0=\frac{R+\prod y_i}{c-R\sum y_i}.$$

On positive solutions the denominator is positive. The graph proof uses a small ball around the four free coordinates to keep its image in the same component. For $t>p$ set all four $y_i=(c-1/t)/(4R)$. The resulting curve stays inside the box, and its first coordinate exceeds $t$.

By contrast, for $R>0$ the full positive locus $L_0$ is a continuous image of the convex region $y_i>0$, $R\sum y_i<c$. For $p>0$ and $cp=R+1$ its component through any point contains a point with $x_1=p$. The formal proof takes $y=(1/p,1/(4pR),1/(4pR),1/(4pR))$. If the hypothesis refers to a component of $L_0$ lying entirely above $p$, that premise fails. Under this reading the implication is vacuous and the real-component assertion used in the proposed iteration fails.

| Claim | Lean declarations |
|---|---|
| Box definition, local graphs, unbounded component | [locus, SmoothGraph, AboveComponent, component_smooth, real_five](Splitting/Real.lean) |
| Full positive locus and boundary point | [positive_preconnected, full_component_hits_wall](Splitting/Real.lean) |
| Full-locus reading | [FullHypothesis, full_hypothesis_vacuous](Splitting/Hypothesis.lean) |

## 5. Congruences, counterexamples and the specific reduction

Take natural parameters with $cp=R+1$. For every odd $p$, including composite $p$, and every positive modulus the five-variable equation has a solution in units. For prime powers of a prime $q$ not dividing $p$, use $(1,1,-1,-1,p)$. For $q$ dividing $p$, the two sign patterns $(1,1,1,-1,z)$ and $(-1,-1,-1,1,z)$ require $(c\mp2R)z=R-1$. Modulo $q$, $R=-1$, so the right side and at least one coefficient are units. This works for the whole prime power. The Chinese remainder theorem finishes the proof. No distinctness condition is imposed on residues.

For each prime $p>3$, all terminals above the integer bound with $n=4$ satisfy both the real and finite conditions and have **no integer point** in the box. Such parameters occur for arbitrarily large $R$ at each fixed $p$. This infinite family refers to general terminals. Only a specific example is required for the ambient restriction.

For that example take $p=11$ and

$$A=\{2,3,17,101,157,1979,10093,16879,5998279018951962403\}.$$

Here $R=3270850108109028775871588536888506546$ and $c=297350009828093525079235321535318777$. The machine check includes the prime certificate for the last factor, the product, the cofactor sum, the terminal identity and the violation of the sharp bound. This is a different choice of terminal factor in Wang's known ten-factor solution. Wang's Definition 19.1 does not require $p$ to be largest. No claim is made that a particular increasing path must encounter this terminal.

| Claim | Lean declarations |
|---|---|
| Nonzero entries at primes, units at prime powers and all positive moduli | [local_five, local_five_prime_pow, local_five_all_moduli](Splitting/Local.lean) |
| Box reading, elementary threshold, infinitely many parameters and negation | [Hypothesis19_2, Obstruction, obstruction_of_noIntegers, obstruction_refutes, large_obstruction, arbitrarily_large, not_hypothesis19_2](Splitting/Hypothesis.lean) |
| Lucas certificate and exact arithmetic of the ambient example | [wang_large_prime, wang_ambient](Splitting/Ambient.lean) |
| Sharp threshold and the example in both polynomial and reciprocal form | [sharp_obstruction, wang_obstruction, wang_replacement](Splitting/Replacement.lean) |
| Negation restricted to ambient terminals with $R>4$ | [Ambient, AmbientHypothesis, not_ambient_hypothesis](Splitting/Application.lean) |
| Real input H1 and failure of prime input H2 in the [November 2026 reduction](https://github.com/lefttosolve2/open-math-agents/blob/b7a628a8df4f5635c98d047886b3b743d886a209/reductions/Erdos313.erdos_313.variants.primary_pseudoperfect_are_infinite.R1.H2.R1.H2.R1.H2.R1.lean) | [witnesses, H1, H2, real_input, no_prime_input](Splitting/Reduction.lean) |

The last pair is a restatement in this repository. The fifth coordinate is still index 4. H1 asks only for arbitrarily large real witnesses. H2 quantifies over all qualifying terminals, even though the reduction's internal induction maintains a narrower condition. The proofs do not import the other project, claim a flaw in the implication from H1 and H2, settle the narrower iteration, or address the classical Bateman–Horn conjecture.
