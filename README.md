# Cutoff for the Burnside chain on words with a growing alphabet

dIHlHIb · [Paper](paper.pdf) · [TeX source](paper.tex)

## Prior work and result

[Paguyo, version 3, Section 6.3](https://arxiv.org/pdf/2207.14269v3#page=13) conjectures a mixing lower bound of order n / log n for words of length n on k ≥ n symbols. A step chooses a uniform permutation fixing the used symbols and resamples the word uniformly from its fixed symbols. This action is on symbol values. [Lacoin and Leblond](https://arxiv.org/abs/1010.4866) obtained related logarithmic regimes for exclusion with a conserved number of particles. [Feng and Paguyo](https://arxiv.org/abs/2612.17338) give a cutoff profile on a fixed alphabet for the chain in which permutations act on positions, a different action.

Let m solve m log m = n, with natural logarithms. We prove worst-case total variation cutoff at

**T = m log min(√k, m).**

At every fixed positive fractional distance before T, the worst distance tends to one. At every such distance after T, it tends to zero. The result holds along every sequence k ≥ n. When k = n the leading time is n/2. When k ≥ m² it is n.

## Reproduce the finite checks

Run in this folder with standard Python 3.9 or later.

```sh
python3 -B check.py
```

[Fixed-set counting](kernel.py) and [permutation and word enumeration](enumerate_chain.py) agree on 1,420 transition probabilities. Direct subset counting checks 335 conditional trace identities. All comparisons are exact.

## Limits

The finite checks verify identities used in the proof. The cutoff follows analytically. The theorem does not specify a sharp window or profile. For the projection that forgets symbol names the proof gives order m for mixing, without a sharp constant.

Proofs, programs and text were produced with heavy use of AI systems. Independent AI reviews re-derived the proofs. No human expert or journal has reviewed this work.

The [license](LICENSE) is MIT for code and CC BY 4.0 for the article and README. See [CITATION.cff](CITATION.cff) for citation details.
