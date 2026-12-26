/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import RankChoice
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Exact parity correction for independent choices of placements. -/

namespace OrderedCells

open Finset Submodule Module
open scoped Classical
noncomputable section

abbrev Two := ZMod 2

variable {V ι : Type*} [AddCommGroup V] [Module Two V] [FiniteDimensional Two V]

def switches (A : ι → Set V) (i : ι) : Set V :=
  {z | ∃ x y, x ∈ A i ∧ y ∈ A i ∧ z = x - y}

/-- If independent cell differences satisfy the rank condition, any attainable
quotient class can be corrected to its specified representative. -/
theorem parity_correction (A : ι → Set V) (s : Finset ι) (G : Submodule Two V) (z : V)
    (h0 : ∀ i ∈ s, (A i).Nonempty)
    (hG : ∀ i ∈ s, switches A i ⊆ G)
    (hr : ∀ W, W ≤ G → finrank Two G ≤ finrank Two W + (outside (switches A) s W).card)
    (hq : ∀ y : ι → V, (∀ i ∈ s, y i ∈ A i) → z - ∑ i ∈ s, y i ∈ G) :
    ∃ w : ι → V, (∀ i ∈ s, w i ∈ A i) ∧ ∑ i ∈ s, w i = z := by
  have hn : ∀ i ∈ s, (switches A i).Nonempty := by
    intro i hi
    obtain ⟨x,hx⟩ := h0 i hi
    exact ⟨x-x,x,x,hx,hx,rfl⟩
  obtain ⟨f,hf,hs⟩ := rank_choice (switches A) s G hn hG hr
  have hex : ∀ i ∈ s, ∃ x y, x ∈ A i ∧ y ∈ A i ∧ f i = x - y := hf
  choose! x y hxy using hex
  have hq' := hq y fun i hi => (hxy i hi).2.1
  rw [← hs,generated, Submodule.mem_span_image_finset_iff_exists_fun'] at hq'
  obtain ⟨c,hc⟩ := hq'
  let w : ι → V := fun i => y i + c i • f i
  refine ⟨w,?_,?_⟩
  · intro i hi
    obtain ⟨hx,hy,he⟩ := hxy i hi
    have hc : c i = 0 ∨ c i = 1 := by
      exact (show ∀ x : Two, x = 0 ∨ x = 1 by decide) (c i)
    rcases hc with h | h
    · simpa [w,h] using hy
    · simpa [w,h,he,add_comm] using hx
  · unfold w
    rw [sum_add_distrib,hc]
    abel

#print axioms parity_correction

end
end OrderedCells
