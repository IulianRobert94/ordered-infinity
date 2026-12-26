# Formal verification of the ordered theorem

**Iulian Robert Andrei**  
Independent researcher, Bucharest, Romania  
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)

## What is checked

The [main manuscript](paper/ordered-infinity.pdf) proves the uniform height and infinitude statements for mixed lengths in prescribed order. The formal proof in [OrderedInfinity.lean](OrderedInfinity.lean) covers the entire theorem. Section 7 of the manuscript records the differences between the two constructions.

[Bennett and van Luijk](https://personal.math.ubc.ca/~bennett/BeVL-Oct18-2011b.pdf#page=2) give the spatial order in equation (2) and discuss the uniform threshold immediately above Theorem 1.1. Their square question takes $D=1$. The formal statement also permits any positive twist $D$ and any lower bound $H$, both chosen after the threshold and after the word. [Cinna Davis](https://itsdavis.com/solved-conjectures/results/ulas-disjoint-square-blocks/mixed-lengths/) proves an existence theorem for multisets and explicitly leaves aside the prescribed spatial order. The fixed number of blocks with growing lengths in [Erdős 930](https://www.erdosproblems.com/930) is a separate regime.

## How to inspect

The verification used Lean 4.36.0 and Mathlib at [fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The only external imports are Mathlib modules. Every project module compiled, and the final module alone imports all the preceding declarations through its dependencies. The following commands inside Lean show the exact statements and their dependencies.

```lean
import OrderedInfinity
#check OrderedCells.ordered_square_classes
#check OrderedCells.ordered_infinity
#print axioms OrderedCells.ordered_square_classes
#print axioms OrderedCells.ordered_infinity
```

All 33 declarations audited together reported only the three standard axioms displayed below. No numerical experiment, external conjecture, native decision procedure or unproved step enters these declarations.

## Proof map

| Modules | Role |
|---|---|
| RankChoice, ParitySwitch, Pruning | Basis selection and exact parity adjustment |
| LocalMass, LocalMove, LocalCycle, LocalSpan | Independent changes to a prescribed word inside a cell |
| ShortLabels, CellLabels, Arrangement, Auxiliary, Cells | Simultaneous pruning, shared quotient labels and distinct auxiliary cells |
| ReturnWord, Orbit, Sweep, Interleave, FreeGaps | Integer interleaving and gaps between free cells |
| WordCuts, Schedule, Division | A partition with the required length congruences |
| Contributions, QuotientTarget, LocalChanges, Realize | Exact prescribed label parity in every copy |
| PellShift, SquareClass, DecodePiece, Collect | Pell equation and square classes |
| Place, Reassemble, OrderedInfinity | Ordered positive starts and the original product identity |

OpenAI Codex assisted as a research, proof, formalization and writing tool.

## Lean output

```text
OrderedCells.ordered_square_classes (L : ℕ) (hL : 0 < L) :
  ∃ B,
    0 < B ∧
      ∀ r ≥ B,
        ∀ (k : Fin r → ℕ),
          (∀ (i : Fin r), 1 ≤ k i ∧ k i ≤ L) →
            ∀ (D : ℕ),
              0 < D →
                ∀ (H : ℕ),
                  ∃ x y,
                    0 < y ∧
                      (∀ (i : Fin r), H < x i) ∧
                        (∀ (i j : Fin r), i < j → x i + k i ≤ x j) ∧
                          D * ∏ i, ∏ t ∈ Finset.range (k i), (x i + t) = y ^ 2
OrderedCells.ordered_infinity (L : ℕ) (hL : 0 < L) :
  ∃ B,
    ∀ r ≥ B,
      ∀ (k : Fin r → ℕ),
        (∀ (i : Fin r), 1 ≤ k i ∧ k i ≤ L) →
          ∀ (D : ℕ),
            0 < D →
              {x |
                  (∀ (i : Fin r), 0 < x i) ∧
                    (∀ (i j : Fin r), i < j → x i + k i ≤ x j) ∧
                      ∃ y, 0 < y ∧ D * ∏ i, ∏ t ∈ Finset.range (k i), (x i + t) = y ^ 2}.Infinite
'OrderedCells.arrangements_exist' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.Arrangement.marking_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.paired_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.Arrangement.Marking.separated' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.Sweep.collect' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.Arrangement.Marking.image_extra' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.Arrangement.Marking.decode_piece' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.Sweep.slice_word' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.Sweep.gap_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.Sweep.companion_mark' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.Arrangement.Marking.main_moves' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.Arrangement.Marking.other_moves' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.cycle_choice' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.move_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.local_span' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.orbit_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.ordered_square_classes' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.ordered_infinity' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.parity_correction' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.Sweep.place' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.simultaneous_selection' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.Arrangement.Marking.choose_extra' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.rank_choice' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.Arrangement.Marking.realize' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.Sweep.Division.glued' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.return_word' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.Cuts.make' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.short_labels' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.choose_class' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.decode_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.Sweep.gap_of_index' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.word_cuts' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedCells.length_cuts' depends on axioms: [propext, Classical.choice, Quot.sound]
```
