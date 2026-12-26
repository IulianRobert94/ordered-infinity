/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import PellShift
import Realize

/-! Decoding parity vectors as square classes. Multiplying each site
by T makes offset zero contribute a square automatically. -/

namespace OrderedCells

open Finset Submodule Module
open scoped Classical
noncomputable section


variable {ι : Type*} {E : Finset ℕ} {a b c T : ℕ}

lemma cancel_class (ha : 0 < a) (hb : IsSquare (b*a)) (hc : IsSquare (c*a)) :
    IsSquare (b*c) := by
  apply remove_square ha
  rw [show a^2*(b*c)=b*a*(c*a) by ring]
  exact hb.mul hc

lemma all_square (s : Finset ι) (f : ι → ℕ) (h : ∀ i ∈ s, IsSquare (f i)) :
    IsSquare (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert i t hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

def picked (m : ℕ) (v : Two) := if v=0 then 1 else m

lemma picked_sum (m : ℕ) (x y : Two) :
    IsSquare (picked m x * picked m y * picked m (x+y)) := by
  have h : ∀ z : Two, z=0 ∨ z=1 := by decide
  rcases h x with rfl|rfl <;> rcases h y with rfl|rfl
  · exact ⟨1,by simp [picked]⟩
  all_goals exact ⟨m,by simp [picked,show (1:Two)+1=0 by decide]⟩

def decode (T a : ℕ) (v : Labels E) := ∏ q : E, picked (T*(T+a*q.val)) (v q)

lemma decode_pos (hT : 0 < T) (a : ℕ) (v : Labels E) : 0 < decode T a v := by
  apply Finset.prod_pos
  intro i _
  unfold picked
  split <;> positivity

@[simp] lemma decode_zero (T a : ℕ) : decode T a (0 : Labels E) = 1 := by
  simp [decode,picked]

lemma decode_one (T a : ℕ) {q : ℕ} (hq : q ∈ E) :
    decode T a (label E q) = T*(T+a*q) := by
  unfold decode
  rw [Finset.prod_eq_single (⟨q,hq⟩ : ↥E)]
  · simp [picked,label]
  · intro j _ hj
    have hh : q ≠ j.val := fun h => hj (Subtype.ext h.symm)
    simp [label,hh,picked]
  · simp

lemma decode_sum (T a : ℕ) (x y : Labels E) :
    IsSquare (decode T a x * decode T a y * decode T a (x+y)) := by
  unfold decode
  rw [←prod_mul_distrib,←prod_mul_distrib]
  exact all_square _ _ (fun q _ => picked_sum _ (x q) (y q))

lemma decode_total (hT : 0 < T) (a : ℕ) (s : Finset ι)
    (f : ι → ℕ) (g : ι → Labels E)
    (h : ∀ i ∈ s, IsSquare (f i * decode T a (g i))) :
    IsSquare ((∏ i ∈ s, f i) * decode T a (∑ i ∈ s, g i)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert i t hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have h1 := (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))
    have h2 := decode_sum T a (g i) (∑ j ∈ t, g j)
    let k := decode T a (g i) * decode T a (∑ j ∈ t, g j)
    have hk : 0 < k := Nat.mul_pos (decode_pos hT _ _) (decode_pos hT _ _)
    apply cancel_class hk
    · convert h1 using 1
      unfold k
      ring
    · rw [mul_comm]
      exact h2

lemma choose_class (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (s H : ℕ) :
    ∃ T : ℕ, H < T ∧ a ∣ T ∧
      (IsSquare (b*T^s) ∨ IsSquare (b*T^s*(T*(T+c)))) := by
  rcases Nat.even_or_odd s with he|ho
  · by_cases hh : IsSquare b
    · let t := a*(H+1)
      have ht : H < t := Nat.le_mul_of_pos_left _ ha
      exact ⟨t,ht,dvd_mul_right _ _,.inl (hh.mul (even_power t he))⟩
    obtain ⟨t,ht,hd,hs⟩ := pell_shift hb hh hc ha H
    exact ⟨t,ht,hd,.inr (by convert hs.mul (even_power t he) using 1; ring)⟩
  · let t := a*(H+1)
    have ht : H < t := Nat.le_mul_of_pos_left _ ha
    refine ⟨b*t^2,?_,?_,.inl (odd_twist ho)⟩
    · exact ht.trans_le ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
        (Nat.le_mul_of_pos_left _ hb))
    · exact dvd_mul_of_dvd_right (dvd_trans (dvd_mul_right a (H+1))
        (dvd_pow_self t (by decide : 2 ≠ 0))) b

#print axioms choose_class
#print axioms decode_total

end
end OrderedCells
