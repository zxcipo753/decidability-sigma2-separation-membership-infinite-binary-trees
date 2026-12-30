# Decidability of $\Sigma_2[<]$ Separation, Membership, and Covering for Regular Languages of Infinite Binary Trees

Qian Peng and Peiwei Wu · December 30, 2026 · Version 1.0.1  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[TeX source](main.tex) · [Finite regression checks](verify.py) · [Citation](CITATION.cff) · [First release on Zenodo](https://doi.org/10.5281/zenodo.25807303)

## Decision problems

Given regular languages $P$ and $N$ of full infinite binary trees, can a sentence hold on all of $P$ and none of $N$? Formulas see letters, equality and strict ancestry. Input automata may distinguish left from right and use any parity or Rabin condition.

| Fragment | Decision and output |
| --- | --- |
| $\Sigma_2[<]$ | Separation and membership, with sentence synthesis. Finite covering, with cover synthesis. |
| $\Pi_2[<]$ | Separation and membership, by reversing the two inputs and negating a separator. |
| $\Delta_2[<]$ | Membership, by testing the two quantifier orders separately. |

For covering, the negative input is a finite list $N_1,\ldots,N_s$. Each member of the cover must miss at least one listed language, and their union must contain $P$. Members avoiding the same index can be grouped, so $s$ sentences suffice. An empty list permits only the empty cover. Complementing several members gives a joint intersection constraint. The polarity reversal for a single separator does not decide that constraint.

## Guide to the paper

- **Sections 2–3.** One tuple in a positive tree must defeat all replies from the chosen negative language. Lemma 6 replaces an unmarked continuation by an accepting graph introducing no new finite induced patterns. For $d\ge2$ parity states, $3\cdot 2^{d-2}-1$ vertices are necessary in the worst case and sufficient for every alphabet. A single state needs one vertex. The lower bound allows the alphabet to grow with $d$.
- **Theorem 5 and Corollary 10.** In a graph with $G$ vertices, $b$ points can be moved into the first $bG$ levels. Lemma 9 relates replies to finite displays in the positive tree. Domination decides whether one bound works on all of $P$. A subsequent search constructs sentences with computable block lengths. No running-time bound is claimed.
- **Sections 4–5.** A reduction raises the alternation level by two and permits Boolean closure at the target. Equal truncated context operations can conceal different first-order definability properties.
- **Sections 6–7.** For each fixed $k\ge2$, partition by two $\Sigma_k[<]$ sentences with prescribed answers on a regular domain is recursively enumerable complete, even given both directional separators. The proof adapts the clock and incidence construction from [Peng and Wu, Section 4](https://doi.org/10.5281/zenodo.25790792) and proves the bounded-prefix invariant and marker comparison here.
- **Sections 8–9.** The paper gives sufficient tests for first-order nonseparation and examples showing their limitations. The general higher-level and unrestricted first-order decision problems are outside the results proved here.

## Reproduction

### Source-only checkout

The five source and metadata files suffice. The bibliography is embedded in `main.tex`. Run the checks from this directory with Python 3.8 or later, the standard library and assertions enabled.

```sh
OMP_NUM_THREADS=1 python3 -I -B -W error verify.py
```

On a machine with Tectonic installed, `tectonic -X compile main.tex` builds `main.pdf`. Neither a PDF nor a checksum manifest is needed for the Python checks.

### Release files

Check distributed bytes **before** rebuilding the PDF, since compilation may change the timestamp. In the complete seven-file distribution, `SHA256SUMS.txt` covers the other six files, including `main.pdf` and `.zenodo.json`.

```sh
shasum -a 256 -c SHA256SUMS.txt
```

The first Zenodo deposit has six files. Its manifest lists the hidden metadata file `.zenodo.json`, which is absent from that download. For those six files only, verify the five available entries with

```sh
grep -v '  \.zenodo\.json$' SHA256SUMS.txt | shasum -a 256 -c -
```

This filtered check does not authenticate the missing file. Use a manifest only with files from the same release.

## What the finite checks measure

The verifier runs 22 deterministic groups. The seven counts in Section 9 refer to the stated finite comparisons. Several groups report more than one unit.

| Construction | Unit and scope |
| --- | --- |
| Comb indices | 402,555 nonempty index sets are represented. The loop calls `shift_indices` on all 25,489 sets containing the centre. The other 377,066 sets use the identity and are counted combinatorially. |
| Block shapes | 7,432 small graph and context cases, plus 100 presentations of $U$ and $V_n$. The latter check increasing phases from zero, a neutral side cone, an odd comb with a central slot, a fork and a periodic tail. The root-bit example tests the block shape and membership, not the full lifting game. |
| Incidence | 512 input masks on three vertices induce 64 distinct reflexive relations after adding the diagonal. |
| Finite displays | 10,890 comparisons of a transition table, board, named set and bound, including 612 hits. The 6,352 shapes with skipped edges and 2,823 with reversed children count eligible occurrences before stem cuts and name tests. They may overlap. |
| Parity and compression | 8,944 periodic inputs and permutations with singleton Rabin pairs, and 27,474 accepted presentations through three vertices, two states and three selected points. Further small examples test the two-exit case and the sharp graph and depth bounds. |
| Stems and witnesses | 4,640 marked stems, 1,792 pairs of two-vertex presentations with a name, and all 65,536 ordered pairs of families of eight labelled three-node structures at width one. Additional checks enumerate diagrams over two letters through four coordinates and test the disjunct codes on lists of up to three binary matrices. |

Other groups exercise register components, sign constraints, synchronized tracks and path observations. These finite checks cannot establish the infinite-tree theorems. The script implements neither a general separator solver nor the logic-to-automata and cost-domination algorithms used in the proof.

## Changes in 1.0.1

- Proved the sharp state bound for accepted continuations and the sharp depth bound for patterns. Shortened the stem and witness-prefix estimates and bounded the disjunct choice by counting diagrams of labelled forests. The first existential witness doubles as the pivot for that choice.
- Identified the automatic-graph and parity-index antecedents of the partition reduction, the horizontal-confusion condition in the substitution test, and the classical recurrent-branch example. Clarified the scope of duality and the comparisons with finite trees, infinite trees and words.
- Matched the block presentations to the proof, distinguished counted families from executed checks, and separated the source and release verification instructions.
