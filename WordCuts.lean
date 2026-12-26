/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! A free cell followed by h constrained cells receives consecutive
pieces of a prescribed word. Each constrained piece has zero colour sum. -/

namespace OrderedCells

open Finset

/-- Cut a word into one free and h constrained pieces. The cuts are
at least T positions apart. The total lookahead is (|G| h + 1) T. -/
theorem word_cuts {G : Type*} [AddCommGroup G] [Fintype G]
    (weight : ℕ → G) (start T h : ℕ) (hT : 0 < T) :
    ∃ cut : Fin (h+1) → ℕ,
      (∀ i, start + T ≤ cut i ∧ cut i ≤ start + (Fintype.card G * h + 1)*T) ∧
      (∀ i j, i < j → cut i + T ≤ cut j ∧
        ∑ n ∈ Ico (cut i) (cut j), weight n = 0) := by
  classical
  let pos := fun i : ℕ => start + (i+1)*T
  let colour := fun i : ℕ => ∑ n ∈ range (pos i), weight n
  let s := range (Fintype.card G * h + 1)
  have hc : #(univ : Finset G) * h < #s := by simp [s]
  obtain ⟨y,_,hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := colour) (fun i (_ : i ∈ s) => mem_univ _) hc
  obtain ⟨u,hu,he⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hy)
  let f := u.orderEmbOfFin he
  have hf : ∀ i, f i ∈ s ∧ colour (f i) = y :=
    fun i => mem_filter.mp (hu (u.orderEmbOfFin_mem he i))
  refine ⟨fun i => pos (f i),?_,?_⟩
  · intro i
    have hi := mem_range.mp (hf i).1
    unfold pos
    constructor
    · exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (show f i + 1 ≤ _ by omega)) _
  · intro i j hij
    have hm := Nat.mul_le_mul_right T (Nat.succ_le_of_lt (f.strictMono hij))
    rw [Nat.succ_eq_add_one] at hm
    have hg : pos (f i) + T ≤ pos (f j) := by
      unfold pos
      rw [Nat.succ_mul (f j)]
      omega
    refine ⟨hg,?_⟩
    have heq : colour (f i) = colour (f j) := (hf i).2.trans (hf j).2.symm
    have hsum := Finset.sum_range_add_sum_Ico weight
      (show pos (f i) ≤ pos (f j) by omega)
    unfold colour at heq
    rw [← heq] at hsum
    exact add_left_cancel (hsum.trans (add_zero _).symm)

/-- In particular, take lengths modulo M. -/
theorem length_cuts (length : ℕ → ℕ) (start T h M : ℕ) (hT : 0 < T) (hM : 0 < M) :
    ∃ cut : Fin (h+1) → ℕ,
      (∀ i, start + T ≤ cut i ∧ cut i ≤ start + (M*h + 1)*T) ∧
      (∀ i j, i < j → cut i + T ≤ cut j ∧
        M ∣ ∑ n ∈ Ico (cut i) (cut j), length n) := by
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨cut,hb,hc⟩ := word_cuts (fun i => (length i : ZMod M)) start T h hT
  refine ⟨cut,by simpa [ZMod.card] using hb,?_⟩
  intro i j hij
  refine ⟨(hc i j hij).1,?_⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  exact (hc i j hij).2

#print axioms word_cuts
#print axioms length_cuts
end OrderedCells
