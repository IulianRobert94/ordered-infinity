# Square products from bounded blocks in prescribed order

**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania  
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)

[Paper, 8 pages](paper/ordered-infinity.pdf) · [LaTeX](paper/ordered-infinity.tex) · [Complete proof](OrderedInfinity.lean) · [Guide to the 31 modules](VERIFICATION.md) · [Axiom reports](verification/lean.txt)

## The result

Fix a positive integer $L$. There is a threshold $R(L)$ such that **every ordered list** $k_1,\ldots,k_r$ of at least $R(L)$ positive lengths bounded by $L$ can be placed on the positive integers, from left to right, as disjoint consecutive blocks with square product. There are infinitely many placements, with all entries as large as desired.

More generally, choose any positive integer $D$ and any nonnegative integer $H$, even after specifying the list. There are positive integers $x_1,\ldots,x_r,y$ with

$$
H<x_1,\qquad x_i+k_i\le x_{i+1},\qquad
D\prod_{i=1}^{r}\prod_{t=0}^{k_i-1}(x_i+t)=y^2.
$$

The threshold is independent of $D$ and $H$. The proof gives a very large sufficient threshold. It makes no prediction about the least possible one.

## A small illustration

The same four starting points can accommodate two different orders. The intervals in this table include their endpoints.

| Lengths from left to right | Blocks | Square root of the product |
|---|---|---:|
| 4, 5, 4, 5 | 2–5, 8–12, 14–17, 32–36 | 5,428,684,800 |
| 5, 4, 5, 4 | 2–6, 8–11, 14–18, 32–35 | 2,714,342,400 |

These two examples are direct multiplications. The proof of the general theorem is independent of them. In particular this illustration gives no infinitude assertion for four blocks.

## Relation to the question

[Bennett and van Luijk, equations (1) and (2) and the passage above Theorem 1.1](https://personal.math.ubc.ca/~bennett/BeVL-Oct18-2011b.pdf#page=2) discuss Ulas's suggestion of a block-count threshold depending only on the maximum length. We prove it with the spatial inequalities in the prescribed order.

[Cinna Davis](https://itsdavis.com/solved-conjectures/results/ulas-disjoint-square-blocks/mixed-lengths/) proved the bounded multiset statement and explicitly left aside a prescribed spatial order. For multisets our [earlier construction](https://github.com/IulianRobert94/disjoint-blocks) supplies a much smaller explicit sufficient count. The original [Erdős problem 363](https://www.erdosproblems.com/363) had already been answered by short examples. [Problem 930](https://www.erdosproblems.com/930) fixes the number of blocks and lets the lengths grow.

## Verification

The two final Lean declarations are `OrderedCells.ordered_square_classes` and `OrderedCells.ordered_infinity`. The first includes the lower bound and multiplier in the displayed order of quantifiers. The second proves that the set of starting vectors is infinite. All auxiliary arguments are proved with Lean and the pinned Mathlib dependency. None requires numerical data or an external arithmetic assertion.

```sh
lake build
lake env lean OrderedInfinity.lean
```

[GitHub Actions](https://github.com/IulianRobert94/ordered-infinity/actions) · [Software Heritage origin](https://archive.softwareheritage.org/browse/origin/?origin_url=https://github.com/IulianRobert94/ordered-infinity) · [Bibliographic record](PRIORITY.md)

OpenAI Codex was used as a research, proof development, verification and writing tool.
