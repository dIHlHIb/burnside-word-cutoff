# Burnside chains on words and set partitions

dIHlHIb · [Partition gap and median cut](gap.pdf) · [Word cutoff](paper.pdf)

**Review status.** AI generated the manuscripts, proofs and programs. No human has reviewed them. The papers give hand proofs of the asymptotic gap and cutoff. Lean checks the exact cut calculation and a conditional theorem giving the spectral bound from local estimates.

This repository is for researchers in Markov chain mixing, spectral methods and random partitions. In one step on words of length $n$ over $k\ge n$ symbols, choose a uniform permutation fixing every used symbol, then resample every letter independently and uniformly from its fixed symbols. Forgetting the symbol names leaves a chain $P$ on the $B_n$ set partitions of the positions.

## New result on partitions

Let $m>1$ solve $m\log m=n$ using natural logarithms. Let $\lambda_1$ be the second largest eigenvalue of $P$. Take the first $\lfloor B_n/2\rfloor$ partitions in increasing block count, breaking ties arbitrarily, as $A$. Write $C_{n,k}=\sum_{x\in A,\,y\notin A}P(x,y)$.

**Theorem.** Uniformly for integers $k\ge n$ as $n\to\infty$, the gap satisfies $1-\lambda_1\sim(\log m)/m$ and the stationary flow satisfies $C_{n,k}/B_n=\Theta(\sqrt{(\log m)/m})$, with $C_{n,k}<B_{n-1}$ for every $6\le n\le12,\ k\ge n$ and $C_{13,k}>B_{12}$ for every $k\ge13$.

At $n=k=13$ the ratio $C_{13,13}/B_{12}$ lies strictly between 1.0485 and 1.0486. The failure is not monotone in the length: at $n=k=15$ the ratio is about 0.986, and it exceeds one again at 16. The left side includes 3,515,466 partitions with six blocks. The [diagonal table](diagonal.csv) gives exact fractions.

[Paguyo's final manuscript, pp. 6–7 and 12–13](https://arxiv.org/pdf/2207.14269v3#page=12) gives the count projection and defines this cut. The counterexample concerns the simulation suggestion in the remark after Theorem 5.2. The proved theorem remains intact. The gap itself is asymptotic to $(\log n)^2/n$, so the proposed eigenvalue lower bound $1-5(\log n)/n$ fails eventually and the proposed upper bound $1-(\log n)/n$ holds eventually. We use the [author-designated final version](https://arxiv.org/abs/2207.14269v3) for numbering and wording of the [journal article](https://doi.org/10.1016/j.aam.2026.103047).

[Feng, Theorems 4.11 and 4.14](https://arxiv.org/pdf/2510.25202v4#page=31) gives the paired count kernels and transfers bounds to the dual. The fixed-alphabet limit in Corollary 4.9 is a different regime. Our argument tracks the positions of edges crossed when deleting a symbol from a permutation. Their mean contribution cancels a first-order error in the occupancy coupling. [Sections 2–4](gap.pdf#page=2) give the leading constant. [Sections 5–7](gap.pdf#page=6) give the cut proof and characteristic polynomials, including smaller matrices for the full word spectrum. [TeX source](gap.tex)

## Original result on words

[Paguyo, Section 6.3](https://arxiv.org/pdf/2207.14269v3#page=13) conjectures a word mixing lower bound of order $n/\log n$. The [word article](paper.pdf) proves worst-case total variation cutoff along every sequence $k\ge n$ at

$$T=m\log\min\{\sqrt{k},m\}.$$

For fixed $0<\delta<1$, the worst distance at $\lfloor(1-\delta)T\rfloor$ tends to one and at $\lceil(1+\delta)T\rceil$ tends to zero. The leading time is $n/2$ for $k=n$ and $n$ for $k\ge m^2$. The partition projection mixes in order $m$ steps. [Lacoin and Leblond](https://arxiv.org/abs/1010.4866) obtained related regimes for exclusion with conserved particle count. [Feng and Paguyo](https://arxiv.org/abs/2612.17338) treat permutations of positions in the Bose–Einstein application.

The version of 28 December 2026 corrects the coupling step in Lemma 2 of the [word article](paper.tex). At equal occupied counts $x$ the difference of the two increment probabilities is $x/(f(f+1))$. Both are one before the first throw. Weak inequality suffices throughout.

## Check offline

With Python 3.9 or later and Lean 4.19.0 installed and on the command path, run in this directory.

~~~sh
sh check.sh
~~~

The script runs serially with one Lean worker. It accepts the environment variable `LEAN` for a specific executable. It uses only the Python and Lean standard distributions. The PDFs are included. Both TeX files build separately with pdfLaTeX.

| What is checked | Method |
| --- | --- |
| [Cut.lean](Cut.lean) | `Median.reduce_pairs` factors the double sum of individual entries. `pair_failure13` proves the strict comparison for the sum at 13. `failure13` gives the narrow interval. `grid` proves the margins for all 52 cases with $6\le n\le13$ and $n\le k\le15$. |
| [Gap.lean](Gap.lean) | `Boxes.from_empty` proves a width-one invariant for all draw lists. `Gap.contract` composes the two coupled steps, including the crossed-edge calculation. `Gap.eigen_bound` bounds a normalized eigenfunction's eigenvalue given the coupling laws, local moment and tangent estimates, and scalar laws in [Section 8](gap.pdf#page=9). |
| [Partition and spectrum code](partition.py) and [independent tests](verify.py) | Two exact cut computations, brute permutation and word enumeration through length four, and polynomial identities on eight partition and five word matrices. |
| [Support kernel](kernel.py) and [enumeration](enumerate_chain.py) | 1,420 transition probabilities and 335 conditional trace identities, all rational. |

Neither Lean file adds axioms or uses native decision procedures. The command prints theorem dependencies. The correspondence between the counts and the random process, extension from the grid to unbounded alphabets, analytic estimates, eigenfunction normalization, Rayleigh quotient, general determinant formulas and limits are proved on paper. Small matrix checks alone establish no limit.

The results leave open the all-size eigenvalue upper bound, a sharp partition mixing constant and the word cutoff profile. The determinant procedure does not express arbitrary roots by radicals.

[License](LICENSE) · MIT for code, CC BY 4.0 for manuscripts, README and table · [Citation](CITATION.cff)
