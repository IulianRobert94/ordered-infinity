/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import Pruning

/-! A finite set of denominators with few products by a fixed,
possibly very large, finite alphabet. No primes or asymptotic results
are needed: a polynomial-size product box cannot double forever. -/

namespace OrderedCells

open Finset Submodule Module
open scoped Classical
noncomputable section

def productBox (L H : ℕ) : Finset ℕ :=
  (univ : Finset (Fin L → Fin (H+1))).image
    (fun f => ∏ i : Fin L, (i.val+1)^(f i).val)

lemma box_upper (L H : ℕ) : (productBox L H).card ≤ (H+1)^L := by
  apply Finset.card_image_le.trans
  simp [Fintype.card_pi]

lemma box_positive {L H d : ℕ} (h : d ∈ productBox L H) : 0 < d := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp h
  exact Finset.prod_pos fun i _ => pow_pos (Nat.succ_pos _) _

lemma box_one (L H : ℕ) : 1 ∈ productBox L H := by
  exact mem_image.mpr ⟨fun _ => 0,mem_univ _,by simp⟩

lemma box_step {L H d b : ℕ} (hd : d ∈ productBox L H) (h0 : 0 < b) (hb : b ≤ L) :
    d * b ∈ productBox L (H+1) := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp hd
  let j : Fin L := ⟨b-1,by omega⟩
  let g : Fin L → Fin (H+1+1) :=
    fun i => ⟨(f i).val + if i=j then 1 else 0, by
      have := (f i).isLt
      split <;> omega⟩
  refine mem_image.mpr ⟨g,mem_univ _,?_⟩
  have he : ∀ i : Fin L, (i.val+1)^(g i).val =
      (i.val+1)^(f i).val * if i=j then b else 1 := by
    intro i
    by_cases h : i = j
    · subst i
      have hx : j.val+1=b := by unfold j; simp; omega
      simp [g,pow_succ,hx]
    · simp [g,h]
  simp_rw [he,prod_mul_distrib]
  simp

lemma bigger_than_poly (L : ℕ) : ∃ n : ℕ, (n+1)^L < 2^n := by
  let n := 2^(2*L+5)
  refine ⟨n,?_⟩
  have hn : n+1 ≤ 2^(2*L+6) := by
    unfold n
    rw [show 2*L+6=2*L+5+1 by omega,pow_succ _ (2*L+5)]
    have : 0 < 2^(2*L+5) := by positivity
    omega
  have h1 := Nat.lt_two_pow_self (n := L)
  have he : (2*L+6)*L < n := by
    calc
      _ ≤ (8*2^L)*2^L := Nat.mul_le_mul (by omega) h1.le
      _ = 2^(2*L+3) := by rw [two_mul,pow_add,pow_add]; ring
      _ < n := by unfold n; exact Nat.pow_lt_pow_right (by decide) (by omega)
  refine (Nat.pow_le_pow_left hn L).trans_lt ?_
  rw [←pow_mul]
  exact Nat.pow_lt_pow_right (by decide) he

lemma small_box (L : ℕ) :
    ∃ H, (productBox L (H+1)).card ≤ 2*(productBox L H).card := by
  by_contra! h
  have hg (n : ℕ) : 2^n ≤ (productBox L n).card := by
    induction n with
    | zero => exact card_pos.mpr ⟨1,box_one L 0⟩
    | succ n ih =>
      rw [pow_succ']
      exact (Nat.mul_le_mul_left 2 ih).trans (h n).le
  obtain ⟨n,hn⟩ := bigger_than_poly L
  exact hn.not_ge ((hg n).trans (box_upper L n))

def Separated (s : Finset ℕ) (R : ℕ) : Prop :=
  ∀ d ∈ s, ∀ e ∈ s, ∀ a ∈ Icc 1 R, ∀ b ∈ Icc 1 R, d*a=e*b → d=e

lemma separated_subset (s : Finset ℕ) (R : ℕ) (hR : 0 < R) :
    ∃ t ⊆ s, Separated t R ∧ s.card ≤ t.card * (R*R) := by
  let good := s.powerset.filter fun t => Separated t R
  obtain ⟨t,ht,hm⟩ := exists_max_image good Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Separated]⟩⟩
  obtain ⟨hts,htg⟩ := mem_filter.mp ht
  have hs := mem_powerset.mp hts
  refine ⟨t,hs,htg,?_⟩
  let r := Icc 1 R
  let key : ℕ × ℕ × ℕ → ℕ := fun p => p.1*p.2.2/p.2.1
  have cover : s ⊆ (t ×ˢ r ×ˢ r).image key := by
    intro d hd
    by_cases h : d ∈ t
    · have h1 : 1 ∈ r := mem_Icc.mpr ⟨le_rfl,hR⟩
      exact mem_image.mpr ⟨(d,1,1),mem_product.mpr ⟨h,mem_product.mpr ⟨h1,h1⟩⟩,by simp [key]⟩
    by_contra he
    have hn (e : ℕ) (he' : e ∈ t) (a : ℕ) (ha : a ∈ r) (b : ℕ) (hb : b ∈ r) :
        d*a ≠ e*b := by
      intro hx
      apply he
      refine mem_image.mpr ⟨(e,a,b),mem_product.mpr ⟨he',mem_product.mpr ⟨ha,hb⟩⟩,?_⟩
      dsimp [key]
      rw [←hx,Nat.mul_div_cancel _ (mem_Icc.mp ha).1]
    have hsep : Separated (insert d t) R := by
      intro x hx y hy a ha b hb heq
      rcases mem_insert.mp hx with hxd|hxt <;> rcases mem_insert.mp hy with hyd|hyt
      · exact hxd.trans hyd.symm
      · exact (hn y hyt a ha b hb (hxd ▸ heq)).elim
      · exact (hn x hxt b hb a ha (hyd ▸ heq.symm)).elim
      · exact htg x hxt y hyt a ha b hb heq
    have hh := hm (insert d t)
      (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hd hs),hsep⟩)
    rw [card_insert_of_notMem h] at hh
    omega
  refine (card_le_card cover).trans (card_image_le.trans ?_)
  simp [r,Nat.card_Icc]

/-- A separated finite set of row labels and a common short index
set containing their products by all positive multipliers up to L. -/
theorem short_labels (L R : ℕ) (hR : 0 < R) :
    ∃ D E : Finset ℕ, D.Nonempty ∧ (∀ d ∈ D, 0 < d) ∧ Separated D R ∧
      (∀ d ∈ D, ∀ b, 0 < b → b ≤ L → d*b ∈ E) ∧ E.card ≤ 2*(D.card*(R*R)) := by
  obtain ⟨H,hH⟩ := small_box L
  obtain ⟨D,hD,hsep,hcard⟩ := separated_subset (productBox L H) R hR
  have hn := card_pos.mpr (show (productBox L H).Nonempty from ⟨1,box_one _ _⟩)
  refine ⟨D,productBox L (H+1),card_pos.mp (by
    by_contra! hc
    have he : D.card = 0 := by omega
    rw [he,zero_mul] at hcard
    omega),fun d hd => box_positive (hD hd),hsep,?_,hH.trans (Nat.mul_le_mul_left 2 hcard)⟩
  exact fun d hd b h0 h => box_step (hD hd) h0 h

#print axioms short_labels

end
end OrderedCells
