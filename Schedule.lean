/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import WordCuts
import FreeGaps

/-! A bounded lookahead assigns a piece to every cell, starting at
the last letter of the word. -/

namespace OrderedCells

open Finset Submodule Module
open scoped Classical
noncomputable section


structure Cuts (f : ℕ → Prop) (w : ℕ → ℕ) (T M B J : ℕ) where
  cut : ℕ → ℕ
  zero : cut 0 = 0
  lo : ∀ i < J, cut i + T ≤ cut (i+1)
  hi : ∀ i < J, cut (i+1) ≤ cut i + B
  div : ∀ i < J, f i ∨ M ∣ ∑ n ∈ Ico (cut i) (cut (i+1)), w n

variable {T M B J G : ℕ} {f : ℕ → Prop} {w : ℕ → ℕ}

namespace Cuts
variable (c : Cuts f w T M B J)

lemma mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ J) : c.cut i ≤ c.cut j := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero h]
  | succ j ih =>
    rcases h.lt_or_eq with hh|hh
    · have h1 := ih (by omega) (by omega)
      have h2 := c.lo j (by omega)
      omega
    · rw [hh]

lemma bound {i : ℕ} (hi : i ≤ J) : c.cut i ≤ i*B := by
  induction i with
  | zero => simp [c.zero]
  | succ i ih =>
    rw [Nat.succ_mul]
    exact (c.hi i hi).trans (Nat.add_le_add_right (ih (by omega)) _)

lemma concat {j : ℕ} (u : Cuts f w T M B j) (hj : j < J) (hf : f j)
    (hB : (M*(J-j-1)+1)*T ≤ B) (hT : 0 < T) (hM : 0 < M) :
    Nonempty (Cuts f w T M B J) := by
  obtain ⟨x,hx,he⟩ := length_cuts w (u.cut j) T (J-j-1) M hT hM
  let g (i : ℕ) := if i ≤ j then u.cut i
    else if h : i ≤ J ∧ j < i then x ⟨i-j-1,by omega⟩ else 0
  have hg (i : ℕ) (hi : i ≤ j) : g i = u.cut i := by simp [g,hi]
  have hg' (i : ℕ) (hi : j < i) (hb : i ≤ J) : g i = x ⟨i-j-1,by omega⟩ := by
    simp [g,not_le.mpr hi,hb,hi]
  have hstep (i : ℕ) (hi : i < J) :
      g i + T ≤ g (i+1) ∧ g (i+1) ≤ g i+B ∧
        (f i ∨ M ∣ ∑ n ∈ Ico (g i) (g (i+1)), w n) := by
    rcases lt_trichotomy i j with ht|ht|ht
    · rw [hg i ht.le,hg (i+1) ht]
      exact ⟨u.lo _ ht,u.hi _ ht,u.div _ ht⟩
    · subst i
      rw [hg j le_rfl,hg' _ (by omega) hj]
      have h0 := hx ⟨j+1-j-1,by omega⟩
      exact ⟨h0.1,h0.2.trans (Nat.add_le_add_left hB _),.inl hf⟩
    · let i₁ : Fin (J-j-1+1) := ⟨i-j-1,by omega⟩
      let i₂ : Fin (J-j-1+1) := ⟨i+1-j-1,by omega⟩
      have hh := he i₁ i₂ (Fin.lt_def.mpr (by unfold i₁ i₂; simp; omega))
      have h1 := (hx i₁).1
      have h2 := (hx i₂).2
      rw [hg' _ ht hi.le,hg' _ (by omega) hi]
      exact ⟨hh.1,show x i₂ ≤ x i₁+B by omega,.inr hh.2⟩
  exact ⟨⟨g,(hg _ (Nat.zero_le _)).trans u.zero,fun i hi => (hstep i hi).1,
    fun i hi => (hstep i hi).2.1,fun i hi => (hstep i hi).2.2⟩⟩

theorem make (w : ℕ → ℕ) (hT : 0 < T) (hM : 0 < M)
    (hf : f 0) (hgap : ∀ a b, b ≤ J → (∀ i, a ≤ i → i < b → ¬ f i) → b-a ≤ G) :
    Nonempty (Cuts f w T M ((M*G+1)*T) J) := by
  induction J using Nat.strong_induction_on with
  | ind J ih =>
    by_cases hz : J = 0
    · subst J
      exact ⟨⟨fun _ => 0,rfl,by simp,by simp,by simp⟩⟩
    let s := (range J).filter f
    have hs : s.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),hf⟩⟩
    let j := s.max' hs
    have hm : j ∈ s := s.max'_mem hs
    have hj : j < J := mem_range.mp (mem_filter.mp hm).1
    have hb : J-j-1 ≤ G := by
      rw [Nat.sub_sub]
      apply hgap _ _ le_rfl
      intro i hi hu hfi
      have : i ≤ j := s.le_max' i (mem_filter.mpr ⟨mem_range.mpr hu,hfi⟩)
      omega
    obtain ⟨u⟩ := ih j hj (fun a b ha => hgap a b (ha.trans hj.le))
    exact concat u hj (mem_filter.mp hm).2 (by gcongr) hT hM

end Cuts

#print axioms Cuts.make

end
end OrderedCells
