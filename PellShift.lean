/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import Mathlib.NumberTheory.Pell
import Mathlib.Tactic

/-!
Any nonsquare class can be obtained from a single shift. Multiplying the
Pell coefficient by a large square supplies both size and divisibility.
-/

namespace OrderedCells

lemma remove_square {A D : ℕ} (hA : 0 < A) (h : IsSquare (A^2 * D)) : IsSquare D := by
  obtain ⟨x,hx⟩ := h
  have hd : A ∣ x :=
    (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨D, by rw [hx,sq]⟩
  obtain ⟨y,rfl⟩ := hd
  refine ⟨y,Nat.eq_of_mul_eq_mul_left (by positivity : 0 < A^2) ?_⟩
  rw [hx]
  ring

lemma square_of_power {x : ℕ} : IsSquare (x^2) := ⟨x,sq x⟩

lemma even_power (x : ℕ) {k : ℕ} (hk : Even k) : IsSquare (x^k) := by
  obtain ⟨m,rfl⟩ := hk
  exact ⟨x^m,pow_add _ _ _⟩

lemma odd_twist {k D x : ℕ} (hk : Odd k) : IsSquare (D * (D*x^2)^k) := by
  obtain ⟨m,rfl⟩ := hk
  rw [mul_pow,← mul_assoc,← pow_succ',show 2*m+1+1 = 2*(m+1) by omega,pow_mul]
  exact ((square_of_power).pow _).mul ((square_of_power).pow _)

lemma pell_nat {D : ℕ} (hD : 0 < D) (hn : ¬ IsSquare D) :
    ∃ x y : ℕ, 0 < y ∧ x^2 = 1 + D*y^2 := by
  have hi : ¬ IsSquare (D : ℤ) := by
    rintro ⟨x,hx⟩
    exact hn ⟨x.natAbs,by simpa only [Int.natAbs_natCast,Int.natAbs_mul] using congrArg Int.natAbs hx⟩
  obtain ⟨z,hx,hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare (by positivity) hi
  refine ⟨z.x.toNat,z.y.toNat,by omega,?_⟩
  have he : (↑z.x.toNat : ℤ)^2 = 1 + (D : ℤ)*(↑z.y.toNat : ℤ)^2 := by
    rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg hy.le]
    exact z.prop_x
  exact_mod_cast he

/-- Produce some T, divisible by A and larger than H, for which the
class of T(T+c) is exactly the prescribed nonsquare class D. -/
theorem pell_shift {D c A : ℕ} (hD : 0 < D) (hn : ¬ IsSquare D)
    (hc : 0 < c) (hA : 0 < A) (H : ℕ) :
    ∃ T : ℕ, H < T ∧ A ∣ T ∧ IsSquare (D*T*(T+c)) := by
  let M := A*(H+1)
  have hM : 0 < M := by unfold M; positivity
  have hd : ¬ IsSquare (M^2*D) := fun h => hn (remove_square hM h)
  obtain ⟨x,y,hy,he⟩ := pell_nat (by positivity) hd
  let T := c*(M^2*D)*y^2
  have ht : T+c = c*x^2 := by
    rw [he]; unfold T; ring
  refine ⟨T,?_,?_,?_⟩
  · have h0 : M ≤ T := by
      have hh : T = M*(c*M*D*y^2) := by unfold T; ring
      rw [hh]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    have h1 : H+1 ≤ M := Nat.le_mul_of_pos_left _ hA
    omega
  · have hh : T = M*(c*M*D*y^2) := by unfold T; ring
    rw [hh]
    exact dvd_trans (dvd_mul_right A (H+1)) (dvd_mul_right M _)
  · rw [ht]
    exact ⟨D*c*M*x*y,by unfold T; ring⟩

end OrderedCells
