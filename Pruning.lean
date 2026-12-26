/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import RankChoice

/-! Simultaneous pruning for the two arrangements. A single maximizing
score pays for active rows and for both label-space dimensions. -/

namespace OrderedCells

open Finset Submodule Module
open scoped Classical
noncomputable section

variable {F V X ι α : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup X] [Module F X]

def combined (F : Type*) [Field F] [Module F V] (A : ι → Set V) (s : Finset ι) :
    Submodule F V := ⨆ i ∈ s, Submodule.span F (A i)

lemma combined_le {A : ι → Set V} {s : Finset ι} {W : Submodule F V} :
    combined F A s ≤ W ↔ ∀ i ∈ s, A i ⊆ W := by
  simp only [combined,iSup_le_iff,Submodule.span_le]

lemma combined_mono (A : ι → Set V) {s t : Finset ι} (h : s ⊆ t) :
    combined F A s ≤ combined F A t := by
  apply combined_le.mpr
  intro i hi
  exact combined_le.mp (le_refl (combined F A t)) i (h hi)

lemma combined_drop (A : ι → Set V) (s : Finset ι) (W : Submodule F V) :
    combined F A (s \ outside A s W) ≤ W := by
  apply combined_le.mpr
  intro i hi
  have ⟨his,hno⟩ := mem_sdiff.mp hi
  exact of_not_not fun h => hno (mem_filter.mpr ⟨his,h⟩)

variable [FiniteDimensional F V] [FiniteDimensional F X] [DecidableEq α]

def rankBound (A : ι → Set V) (s : Finset ι) (G : Submodule F V) : Prop :=
  ∀ W, W ≤ G → finrank F G ≤ finrank F W + (outside A s W).card

def score (F : Type*) [Field F] [Module F V] [Module F X]
    [FiniteDimensional F V] [FiniteDimensional F X]
    (A : ι → Set V) (B : ι → Set X) (row : ι → α) (fee : ℕ) (s : Finset ι) : ℤ :=
  2 * (s.card : ℤ) - ↑(fee * (s.image row).card) -
    2 * (↑(finrank F (combined F A s)) + ↑(finrank F (combined F B s)))

lemma score_rank (A : ι → Set V) (B : ι → Set X) (row : ι → α) (fee : ℕ) (s : Finset ι)
    (hmax : ∀ t ⊆ s, score F A B row fee t ≤ score F A B row fee s) :
    rankBound A s (combined F A s) := by
  intro W _
  let t := s \ outside A s W
  have hts : t ⊆ s := sdiff_subset
  have he : t.card + (outside A s W).card = s.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have hc := Nat.mul_le_mul_left fee (card_le_card (image_mono (f := row) hts))
  have hr := Submodule.finrank_mono (combined_drop A s W)
  have hm := Submodule.finrank_mono (combined_mono (F := F) B hts)
  have ho := hmax t hts
  change finrank F (combined F A t) ≤ finrank F W at hr
  unfold score at ho
  omega

lemma score_rows (A : ι → Set V) (B : ι → Set X) (row : ι → α) (fee : ℕ) (s : Finset ι)
    (hmax : ∀ t ⊆ s, score F A B row fee t ≤ score F A B row fee s) :
    ∀ a ∈ s.image row, fee ≤ 2 * (s.filter fun i => row i = a).card := by
  intro a ha
  let t := s.filter fun i => ¬ row i = a
  have hts : t ⊆ s := filter_subset _ _
  have he : (s.filter fun i => row i = a).card + t.card = s.card :=
    card_filter_add_card_filter_not ..
  have hi : t.image row = (s.image row).erase a := by
    ext x
    simp only [t,mem_image,mem_filter,mem_erase]
    constructor
    · rintro ⟨i,⟨his,h⟩,rfl⟩
      exact ⟨h,i,his,rfl⟩
    · rintro ⟨h,i,his,rfl⟩
      exact ⟨i,⟨his,h⟩,rfl⟩
  have hcost : fee * (s.image row).card = fee * (t.image row).card + fee := by
    rw [hi,←Nat.mul_succ,Nat.succ_eq_add_one,card_erase_add_one ha]
  have hr := Submodule.finrank_mono (combined_mono (F := F) A hts)
  have hm := Submodule.finrank_mono (combined_mono (F := F) B hts)
  have ho := hmax t hts
  unfold score at ho
  omega

/-- Two arrangements survive on common indices with all rows large.
Use fee K+1 for the threshold strictly above K/2. -/
theorem simultaneous_selection (A : ι → Set V) (B : ι → Set X)
    (row : ι → α) (fee : ℕ) (s : Finset ι)
    (h : fee * (s.image row).card + 2 * (finrank F V + finrank F X) < 2 * s.card) :
    ∃ t ⊆ s, t.Nonempty ∧
      (∀ a ∈ t.image row, fee ≤ 2 * (t.filter fun i => row i = a).card) ∧
      rankBound A t (combined F A t) ∧ rankBound B t (combined F B t) := by
  obtain ⟨t,ht,hm⟩ := exists_max_image s.powerset (score F A B row fee)
    ⟨s,mem_powerset.mpr (Subset.rfl)⟩
  have hts := mem_powerset.mp ht
  have hp := hm s (mem_powerset.mpr (Subset.rfl))
  have hu : ∀ u ⊆ t, score F A B row fee u ≤ score F A B row fee t :=
    fun u hh => hm u (mem_powerset.mpr (Subset.trans hh hts))
  refine ⟨t,hts,?_,score_rows A B row fee t hu,score_rank A B row fee t hu,?_⟩
  · have h1 := Submodule.finrank_le (combined F A s)
    have h2 := Submodule.finrank_le (combined F B s)
    unfold score at hp
    exact card_pos.mp (by omega)
  · apply score_rank B A row fee t
    intro u hh
    simpa only [score,add_comm] using hu u hh

#print axioms simultaneous_selection

end
end OrderedCells
