# Statement comparison and prior work

**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania  
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)

Literature and source check on 26 December 2026. OpenAI Codex assisted as a research, verification and writing tool.

## What was already established

- [Ulas, Conjecture 4, p. 333](https://www.e-periodica.ch/view/ens-001/2005/51/417) asks about equal lengths. His constructions for length four already refute the original finiteness statement of [Erdős and Graham, no. 363](https://www.erdosproblems.com/363). The formal library's [statement of no. 363](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/363.lean) only needs one fixed list witnessing infinitude.
- [Bauer and Bennett](https://personal.math.ubc.ca/~bennett/Erdos-Graham.pdf) and [Bennett and van Luijk](https://personal.math.ubc.ca/~bennett/BeVL-Oct18-2011b.pdf) give short constructions. Bennett and van Luijk's Theorem 1.1 covers all lengths equal to five when there are at least five blocks. [Yıldız and Gürel](https://doi.org/10.1007/s00574-019-00158-9) study lengths six and seven.
- Cinna Davis gives the [common-length proof](https://itsdavis.com/solved-conjectures/results/ulas-disjoint-square-blocks/proof/) and a [bounded mixed-length proof](https://itsdavis.com/solved-conjectures/results/ulas-disjoint-square-blocks/mixed-lengths/). The latter explicitly treats the list as a multiset. Its section 2 allows the common-length threshold for a prescribed square class beyond an endpoint to depend on those two inputs. The [source of the mixed-length result](https://github.com/1337isnot1337/solved-conjectures/blob/a3bacd4e51b1fb969881c40632a42683a8151efa/results/ulas-disjoint-square-blocks/MIXED-LENGTHS.md) records the qualification about spatial order.
- My [disjoint-blocks paper](https://github.com/IulianRobert94/disjoint-blocks/tree/9728abaa2573e5e9a9d607d1aa2e3f827291be08) gives a sufficient count of $2k-1$ for common length $k$, and $L(L-1)+1$ for mixed lengths when a permutation is allowed.

## Precise contribution

The [present theorem](OrderedInfinity.lean) takes the ordered reading of the suggestion at the turn of PDF pages 1 and 2 in Bennett and van Luijk. Equation (1) is recovered with $D=1$. The Lean inequality for each pair $i<j$ implies their equation (2) for adjacent indices. Conversely, their adjacent inequalities imply all these inequalities by transitivity and positivity of the lengths. The result retains the order of every letter, with a threshold uniform in the positive multiplier and starting bound. It also covers lengths 1, 2 and 3. Section 7 of the [paper](paper/ordered-infinity.pdf) relates its proof to the formal construction.

I checked the cited sources and searched indexed papers, recent preprints, problem catalogs and GitHub code for the joint conditions of bounded mixed lengths, prescribed order, products of consecutive integer blocks and square classes, using both the authors' names and the mathematical terms. I found no earlier proof with prescribed spatial order for every sufficiently long bounded list. This search cannot exclude an unindexed proof, a different formulation or concurrent work. The ordered interpretation is an explicit strengthening regardless of the intended reading of the historical suggestion. The claim here concerns the mathematical statement only.

## Public record

The initial public version is dated 26 December 2026. See the [commit history](https://github.com/IulianRobert94/ordered-infinity/commits/main/) for the timestamp and [GitHub Actions](https://github.com/IulianRobert94/ordered-infinity/actions) for the status of the public verification. A public timestamp establishes availability of this version. Worldwide priority requires separate bibliographic evidence.
