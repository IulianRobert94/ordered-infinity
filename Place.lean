/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import Collect

/-! Scale separation and completion of the suffix. -/

namespace OrderedCells

open Finset Submodule Module
open scoped Classical
noncomputable section


open Arrangement Arrangement.Cell

variable {L P C T D H : ℕ}

namespace Sweep
variable (A : Sweep P C)

def modulus : ℕ := ∏ t, A.den t

def extent : ℕ := univ.sup (fun t : A.Token => start t.2 + room t.2)

def threshold (H : ℕ) := (H+1+A.extent*A.modulus)*A.modulus

lemma modulus_pos : 0 < A.modulus := Finset.prod_pos fun t _ => A.den_pos t

lemma den_dvd (t : A.Token) : A.den t ∣ A.modulus := dvd_prod_of_mem _ (mem_univ t)

lemma bound_den (t : A.Token) : A.den t ≤ A.modulus :=
  Nat.le_of_dvd A.modulus_pos (A.den_dvd t)

lemma base_large (h : A.threshold H < T) (t : A.Token) :
    H+1+A.extent*A.modulus ≤ T / A.den t :=
  (Nat.le_div_iff_mul_le (A.den_pos t)).mpr
    ((Nat.mul_le_mul_left _ (A.bound_den t)).trans h.le)

lemma anchor_gap (h : A.threshold H < T) {t u : A.Token} (hidx : A.index t < A.index u) :
    A.anchor T u + room u.2 ≤ A.anchor T t := by
  rcases A.gap_of_index hidx with ht|⟨he,hg⟩
  · have hh : A.extent*A.den t ≤ T/A.den u :=
      le_trans (Nat.mul_le_mul_left _ (A.bound_den t))
        ((Nat.le_add_left _ _).trans (A.base_large h u))
    have hb : T/A.den u + A.extent ≤ T/A.den t := by
      rw [Nat.le_div_iff_mul_le (A.den_pos t),Nat.add_mul]
      calc
        _ ≤ T/A.den u * A.den t + T/A.den u := Nat.add_le_add_left hh _
        _ = T/A.den u * (A.den t+1) := (Nat.mul_succ _ _).symm
        _ ≤ T/A.den u * A.den u := Nat.mul_le_mul_left _ ht
        _ ≤ T := Nat.div_mul_le_self _ _
    have hw : start u.2 + room u.2 ≤ A.extent :=
      Finset.le_sup (f:=fun t : A.Token => start t.2 + room t.2) (mem_univ u)
    unfold anchor
    omega
  · unfold anchor
    rw [he]
    omega

lemma normalize (hL : 0 < L) (hd : ∀ a, 1 ≤ a → a ≤ L → a ∣ P) (d : A.Parts L)
    (hD : 0 < D) (H : ℕ) :
    ∃ (T : ℕ) (s : A.Token → ℕ → ℕ), A.threshold H < T ∧
      (∀ t, Fits (d t).k (d t).n (room t.2) (s t)) ∧ IsSquare (D*A.product d T s) := by
  obtain ⟨q,hq,hn⟩ := A.except_single
  have hc := A.clearing_pos d
  obtain ⟨T,ht,hdiv,hw⟩ := choose_class hq (Nat.mul_pos hD hc) A.modulus_pos
    (A.size d) (A.threshold H)
  have he : ∃ α, IsSquare (D*A.clearing d*T^(A.size d)*A.except T α) := by
    rcases hw with hw|hw
    · exact ⟨0,by rwa [A.except_zero,mul_one]⟩
    · exact ⟨A.firstOnly,by rwa [hn]⟩
  obtain ⟨α,hα⟩ := he
  have hT := (Nat.zero_le _).trans_lt ht
  obtain ⟨s,hs,hh⟩ := A.collect hL hd d hT (fun t => dvd_trans (A.den_dvd t) hdiv) α
  have hp := A.except_pos hT α
  refine ⟨T,s,ht,hs,cancel_class (by positivity) ?_ hh⟩
  convert hα using 1
  ring

structure Placement (d : A.Parts L) (H D : ℕ) where
  x : A.Token → ℕ → ℕ
  lo : ∀ t i, i < (d t).n → H < x t i
  within : ∀ t i j, i < j → j < (d t).n → x t i + (d t).k i ≤ x t j
  across : ∀ t u, A.index t < A.index u → ∀ i j, i < (d t).n → j < (d u).n →
    x u j + (d u).k j ≤ x t i
  square : IsSquare (D * ∏ t, runProd (d t).k (x t) (d t).n)

theorem place (hL : 0 < L) (hd : ∀ a, 1 ≤ a → a ≤ L → a ∣ P) (d : A.Parts L)
    (hD : 0 < D) (H : ℕ) : Nonempty (A.Placement d H D) := by
  obtain ⟨T,s,ht,hs,hh⟩ := A.normalize hL hd d hD H
  refine ⟨⟨fun t i => A.anchor T t + s t i,?_,?_,?_,hh⟩⟩
  · intro t i _
    have := A.base_large ht t
    unfold anchor
    omega
  · intro t i j hij hj
    have := (hs t).2 _ _ hij hj
    omega
  · intro t u hu i j _ hj
    have hw := (hs u).1 _ hj
    have hg := A.anchor_gap ht hu
    omega

end Sweep

#print axioms Sweep.place

end
end OrderedCells
