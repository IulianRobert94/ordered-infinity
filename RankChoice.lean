/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! The selection argument of the ordered-block construction.
Working between submodules avoids changing ambient spaces at tight cuts. -/

open Finset Submodule Module
namespace OrderedCells

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]

noncomputable section
open scoped Classical

def outside (A : ι → Set V) (s : Finset ι) (W : Submodule F V) : Finset ι :=
  s.filter (fun i => ¬ A i ⊆ W)

def generated (F : Type*) [Field F] [Module F V] (f : ι → V) (s : Finset ι) :
    Submodule F V := Submodule.span F (f '' (s : Set ι))

lemma generated_le {f : ι → V} {s : Finset ι} {W : Submodule F V} :
    generated F f s ≤ W ↔ ∀ i ∈ s, f i ∈ W := by
  rw [generated,Submodule.span_le]
  exact ⟨fun h i hi => h ⟨i,hi,rfl⟩,by rintro h _ ⟨i,hi,rfl⟩; exact h i hi⟩

lemma mem_generated (f : ι → V) {s : Finset ι} {i : ι} (hi : i ∈ s) :
    f i ∈ generated F f s :=
  Submodule.subset_span ⟨i,hi,rfl⟩

private lemma split_count {A : ι → Set V} {s : Finset ι} {B W : Submodule F V} (h : B ≤ W) :
    (outside A (s \ outside A s W) B).card + (outside A s W).card =
      (outside A s B).card := by
  have he : outside A (s \ outside A s W) B = (outside A s B) \ (outside A s W) := by
    ext i
    simp only [outside, mem_filter, mem_sdiff]
    tauto
  have hs : outside A s W ⊆ outside A s B := by
    intro i hi
    have hh := mem_filter.mp hi
    exact mem_filter.mpr ⟨hh.1,fun hb => hh.2 (fun _ hx => h (hb hx))⟩
  rw [he,card_sdiff_of_subset hs]
  exact Nat.sub_add_cancel (card_le_card hs)

private lemma outer_count {A : ι → Set V} {s : Finset ι} {W B : Submodule F V} (h : W ≤ B) :
    outside A (outside A s W) B = outside A s B := by
  ext i
  simp only [outside,mem_filter]
  exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,fun hw => t.2 (fun _ hx => h (hw hx))⟩,t.2⟩⟩

variable [FiniteDimensional F V]

private theorem select_between (A : ι → Set V) (s : Finset ι) (S T : Submodule F V)
    (hst : S ≤ T) (h0 : ∀ i ∈ s, (A i).Nonempty)
    (hT : ∀ i ∈ s, A i ⊆ T)
    (hr : ∀ W, S ≤ W → W ≤ T → finrank F T ≤ finrank F W + (outside A s W).card) :
    ∃ f : ι → V, (∀ i ∈ s, f i ∈ A i) ∧ T ≤ S ⊔ generated F f s := by
  obtain ⟨f0,hf0⟩ : ∃ f : ι → V, ∀ i ∈ s, f i ∈ A i := by
    choose! f hf using h0
    exact ⟨f,hf⟩
  by_cases he : S = T
  · exact ⟨f0,hf0, he ▸ le_sup_left⟩
  have hlt : S < T := lt_of_le_of_ne hst he
  by_cases ht : ∃ W, S < W ∧ W < T ∧
      finrank F T = finrank F W + (outside A s W).card
  · obtain ⟨W,hsw,hwt,htight⟩ := ht
    let u := outside A s W
    have hu : u ⊆ s := filter_subset _ _
    have hl : ∀ i ∈ s \ u, A i ⊆ W := by
      intro i hi
      have ⟨his,hno⟩ := mem_sdiff.mp hi
      exact of_not_not fun h => hno (mem_filter.mpr ⟨his,h⟩)
    obtain ⟨f,hf,hfs⟩ := select_between A (s \ u) S W hsw.le
      (fun i hi => h0 i (mem_sdiff.mp hi).1) hl (by
        intro B hb hbw
        have h1 := hr B hb (hbw.trans hwt.le)
        have h2 := split_count (A := A) (s := s) hbw
        unfold u
        omega)
    obtain ⟨g,hg,hgs⟩ := select_between A u W T hwt.le
      (fun i hi => h0 i (hu hi)) (fun i hi => hT i (hu hi)) (by
        intro B hwb hb
        rw [show outside A u B = outside A s B from outer_count hwb]
        exact hr B (hsw.le.trans hwb) hb)
    let w : ι → V := fun i => if i ∈ u then g i else f i
    refine ⟨w,?_,?_⟩
    · intro i hi
      by_cases hiu : i ∈ u
      · simpa [w,hiu] using hg i hiu
      · simpa [w,hiu] using hf i (mem_sdiff.mpr ⟨hi,hiu⟩)
    · apply hgs.trans
      refine sup_le (hfs.trans (sup_le le_sup_left ?_)) ?_
      · apply le_sup_of_le_right
        rw [generated_le]
        intro i hi
        have hw := mem_generated (F := F) w (mem_sdiff.mp hi).1
        simpa [w,(mem_sdiff.mp hi).2] using hw
      · apply le_sup_of_le_right
        rw [generated_le]
        intro i hi
        simpa [w,hi] using mem_generated (F := F) w (hu hi)
  have hc := hr S le_rfl hst
  have hs := Submodule.finrank_lt_finrank_of_lt hlt
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (outside A s S).card by omega)
  obtain ⟨his,hno⟩ := mem_filter.mp hi
  obtain ⟨v,hv,hvs⟩ := Set.not_subset.mp hno
  let W := S ⊔ Submodule.span F ({v} : Set V)
  have hsw : S < W := by
    refine lt_iff_le_not_ge.mpr ⟨le_sup_left, fun h => hvs (h ?_)⟩
    exact (show Submodule.span F ({v} : Set V) ≤ W from le_sup_right)
      (Submodule.subset_span (by simp))
  have hwt : W ≤ T := sup_le hst (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hT i his hv)))
  obtain ⟨f,hf,hfs⟩ := select_between A (s.erase i) W T hwt
    (fun j hj => h0 j (mem_of_mem_erase hj)) (fun j hj => hT j (mem_of_mem_erase hj)) (by
      intro B hwb hbt
      by_cases heq : B = T
      · subst B
        omega
      have h1 := hr B (hsw.le.trans hwb) hbt
      have h2 : finrank F T ≠ finrank F B + (outside A s B).card :=
        fun he => ht ⟨B,hsw.trans_le hwb,lt_of_le_of_ne hbt heq,he⟩
      have he : outside A (s.erase i) B = (outside A s B).erase i := by
        ext j
        simp only [outside,mem_filter,mem_erase]
        tauto
      rw [he]
      have h3 := Finset.pred_card_le_card_erase (s := outside A s B) (a := i)
      omega)
  let w : ι → V := fun j => if j = i then v else f j
  refine ⟨w,?_,hfs.trans ?_⟩
  · intro j hj
    by_cases hji : j = i
    · subst j
      simpa [w] using hv
    · simpa [w,hji] using hf j (mem_erase.mpr ⟨hji,hj⟩)
  · refine sup_le (sup_le le_sup_left (le_sup_of_le_right ?_)) (le_sup_of_le_right ?_)
    · rw [Submodule.span_le,Set.singleton_subset_iff]
      simpa [w] using mem_generated (F := F) w his
    · rw [generated_le]
      intro j hj
      simpa [w,(mem_erase.mp hj).1] using mem_generated (F := F) w (mem_of_mem_erase hj)
termination_by finrank F T - finrank F S
decreasing_by
  all_goals
    first
    | have h1 := Submodule.finrank_lt_finrank_of_lt hsw
      have h2 := Submodule.finrank_lt_finrank_of_lt hwt
      omega
    | have h1 := Submodule.finrank_lt_finrank_of_lt hsw
      have h2 := Submodule.finrank_mono hwt
      unfold W at h1 h2
      omega

/-- Select one candidate vector per cell, spanning the target space. -/
theorem rank_choice (A : ι → Set V) (s : Finset ι) (G : Submodule F V)
    (h0 : ∀ i ∈ s, (A i).Nonempty)
    (hG : ∀ i ∈ s, A i ⊆ G)
    (hr : ∀ W, W ≤ G → finrank F G ≤ finrank F W + (outside A s W).card) :
    ∃ f : ι → V, (∀ i ∈ s, f i ∈ A i) ∧ generated F f s = G := by
  obtain ⟨f,hf,hs⟩ := select_between A s ⊥ G bot_le h0 hG (fun W _ hw => hr W hw)
  refine ⟨f,hf,le_antisymm (generated_le.mpr fun i hi => hG i hi (hf i hi)) ?_⟩
  simpa using hs

#print axioms rank_choice

end
end OrderedCells
