# How large can a terminal prime replacement be?

**A sharp integer bound, its equality case, and an ambient obstruction for Erdős problem 313.**
Lean 4.19.0 · Mathlib v4.19.0 · 12 December 2026

[中文摘要](CHINESE.md) · [Proof and theorem index](RESULTS.md) · [Prior work and scope](PRIORITY.md) · [Build](build.txt) · [Kernel log](verification.txt)

[Erdős and Graham, printed p. 40](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=36) ask if infinitely many sets of distinct primes have reciprocal sum $1-1/m$ for an integer $m$. **Infinitude remains open here.** This repository determines the sharp limit of an integer relaxation of a replacement operation used in [Wang, Section 19](https://arxiv.org/pdf/2605.21518v1#page=17). It also disproves the proposed universal prime implication on the region where all coordinates exceed the prime being replaced. The result survives a restriction to ambient terminals.

## A concrete failure

Take Wang's ten-factor solution $N=35979351189199316534587473905773572006$. Keep all factors except **11**. No five integers greater than 11 can take its place, even allowing repeated or composite entries, with the final reciprocal adjusted to the reciprocal of the new product. Yet the five-variable equation has a unit solution modulo **every positive integer**, and a smooth unbounded real component inside $(11,\infty)^5$.

See [wang_replacement](Splitting/Replacement.lean), [wang_obstruction](Splitting/Replacement.lean) and [not_ambient_hypothesis](Splitting/Application.lean). Here 11 is not the largest prime factor. The example leaves open a proposal restricted to removing the largest prime, or to a particular iterative path.

## Exact extremum

Write $cp=R+1$ with natural parameters $p\ge2$, let $k\ge2$, and take integers $x_i>p$. Write $P=\prod_i x_i$ and $D=\sum_i\prod_{j\ne i}x_j$. The terminal equation is

$$cP=1+RD.$$

Set $s_0=p$, $s_{j+1}=s_j(s_j+1)$ and $u=s_{k-1}$. Then

$$\boxed{p(R+p)\le u(u-1)}.$$

For every $p,k$ this bound is attained in the integer problem. The only maximizing tuple, up to permutation, is

$$ (s_0+1,\ldots,s_{k-2}+1,u-1). $$

If $p$ is an odd prime and every entry is prime, the left side can be strengthened to $p(R+2p)$. Optimality in that subclass is unresolved. See [optimal_bound](Splitting/Bound.lean), [sharp_fill](Splitting/Attain.lean), [sharp_rigidity](Splitting/Rigidity.lean) and [prime_bound](Splitting/Prime.lean).

The proof also gives a [joint extremum for unit fractions](Splitting/Extrema.lean). When a nondecreasing list of positive denominators first crosses $1/p$ strictly at its last term, with every proper prefix strictly below, the same list uniquely minimizes the excess and maximizes the product.

## Priority and interpretation

The failure of a universal five-prime argument has a [September 2026 counterexample](https://github.com/the-omega-institute/trureturing/blob/b28fd704fe9c5d07bae1fabb9f21716b26ea3b9e/Blueprint/D5/S3/PrimeForms/TerminalPortFiveSplitCompatibilityRefutation.md) with an abstract real condition. The extremizing denominators also have a [2007 antecedent in cyclic congruences](https://arxiv.org/pdf/0712.3954#page=2). This work gives an exact parameter bound, a concrete ambient example and checks the actual topology. [The comparison](PRIORITY.md) distinguishes the results, methods and formalizations. No worldwide priority claim is made.

## Reproduce

Install the pinned Lean toolchain through elan and use Python 3.9 or newer. In a fresh clone run

```sh
lake exe cache get
lake build
lake env python verify.py
```

Use `python3` where appropriate. The first command can be omitted if Mathlib is built locally. Lake reads the committed [manifest](lake-manifest.json). The [verifier](verify.py) uses only the Python standard library. It compiles all project sources into a fresh temporary directory with warnings as errors, prints every public theorem and its axioms, and runs [Replay.lean](Replay.lean). The replay imports the external dependencies into a fresh environment and rechecks project declarations with the same Lean kernel implementation.

All mathematical source is under [Splitting](Splitting). [Splitting.lean](Splitting.lean) imports the whole development. The external Lean and Mathlib environment is part of the trusted setup. The project contains no custom axioms, proof holes or native decision procedures. The records include source hashes with normalized LF line endings.

Research and formalization were carried out with OpenAI Codex. This is an unrefereed research note.
