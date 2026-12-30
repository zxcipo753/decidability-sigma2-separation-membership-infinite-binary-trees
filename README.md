# Decidability of $\Sigma_2[<]$ Separation, Membership, and Covering for Regular Languages of Infinite Binary Trees

Qian Peng and Peiwei Wu · December 30, 2026  
Correspondence to Qian Peng at [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)

[Read the paper](main.pdf) · [TeX source](main.tex) · [Finite regression checks](verify.py) · [Citation](CITATION.cff)

## Decision problem

Given regular languages $P$ and $N$ of full infinite binary trees, can an existential block followed by a universal block define a language containing $P$ and disjoint from $N$? The formulas see letters, equality and strict ancestry. Input automata can distinguish left and right and may use arbitrary Rabin or parity conditions.

Theorem 5 decides this problem and constructs a separator when one exists. Taking the complement of $P$ as the negative language gives membership. Exchanging the two inputs and negating gives $\Pi_2[<]$ separation and membership. Corollary 10 decides $\Delta_2[<]$ membership by testing both quantifier orders.

For covering, each member of a finite family of $\Sigma_2[<]$ languages must avoid at least one of the supplied negative languages. Together the members must cover $P$. The decision procedure constructs such a family when possible.

## Guide to the argument

| Location | Result |
| --- | --- |
| Section 2 | One tuple of witnesses in a positive tree must rule out every negative reply at the given width. |
| Section 3 | A finite list of accepting graphs supplies the continuations of a marked run. Formula (7) uses only finite sets and positive cardinality bounds. The two changes of budget in Lemma 9 reduce separation to cost domination on the positive language. |
| Sections 4 and 5 | An effective construction raises the level from $k$ to $k+2$ and permits Boolean closure at the target. Two ground classes can have identical truncated context operations while first-order definability differs. |
| Sections 6 and 7 | Partition by two $\Sigma_k[<]$ sentences with prescribed answers on a regular domain is recursively enumerable complete for each fixed $k\ge 2$, even given individual separators in both directions. |
| Section 8 | A further quantifier block can reach outside a finite display. The paper gives sufficient tests for first-order nonseparation and proves their limitations. |

General separation and membership for $\Sigma_k[<]$ with $k\ge 3$ and for unrestricted $\mathrm{FO}[<]$ remain open. The higher-level reduction applies to the constructed instances.

## Reproduction

From this directory, check the distributed files before rebuilding the PDF.

```sh
shasum -a 256 -c SHA256SUMS.txt
OMP_NUM_THREADS=1 python3 -I -B -W error verify.py
tectonic -X compile main.tex
```

The checksum manifest covers the other six files. Compilation can change the PDF's embedded timestamp. The bibliography is included in the TeX source.

The verifier uses Python 3.8 or later with the standard library and assertions enabled. It takes no input and runs 22 deterministic groups of finite checks. Each group prints its case count or a tuple of counts. Section 9 explains the scope of the comparisons.

| Construction | Finite check |
| --- | --- |
| Games and order | Direct tuple play against records, comb indices, marked paths, substitution and child cones |
| Parity runs | Latest-appearance records on short periodic inputs, cycle tests and accepting graph reductions on reachable presentations through three vertices |
| Stems and displays | Shortening marked paths, checking induced orders with skipped edges and reversed children, and comparing two computations on two-vertex graphs with a named point |
| Witnesses | All 65,536 pairs of families of eight labelled three-node structures, with one variable per block and unions of tests |
| Other reductions | Bounded register graphs, incidence graphs, sign constraints, synchronized tracks, profile operations, path observations and pending claims |

These checks do not formalize the infinite-tree or automata theorems. The program does not decide arbitrary input languages or implement the published cost-automata algorithms. The proofs and the precise uses of those algorithms are in the paper.
