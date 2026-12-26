/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import ReturnWord

/-! Integer scales. The last scale is just above the first one.
An integer perturbation breaks denominator ties in decreasing copy order. -/

namespace OrderedCells

open Finset Submodule Module
open scoped Classical
noncomputable section


structure Orbit (P K : ℕ) where
  N : ℕ
  nonempty : 0 < N
  x : ℕ → ℕ
  sign : ℕ → Bool
  pos : ∀ i, 0 < x i
  step : ∀ i < N, x (i+1)*P = x i*factor P (sign i)
  rise : x 0 < x N
  near : K*x N < (K+1)*x 0

variable {P K : ℕ}

theorem orbit_exists (hP : 2 ≤ P) (hK : 0 < K) : Nonempty (Orbit P K) := by
  obtain ⟨a,N,hN,ha,h₁,h₂⟩ := return_word hP hK
  let x (i : ℕ) := (P+1)^(min i a) * P^(N-i)
  have he : x N = (P+1)^a := by simp [x,min_eq_right ha]
  have hz : x 0 = P^N := by simp [x]
  have hp : 0 < P := by omega
  refine ⟨⟨N,hN,x,fun i => decide (i < a),fun i => by unfold x; positivity,?_,
    by rwa [hz,he],by rwa [hz,he]⟩⟩
  intro i hi
  unfold x
  have hn : P^(N-i) = P^(N-(i+1))*P := by
    rw [←pow_succ, show N-(i+1)+1=N-i by omega]
  by_cases hm : i < a
  · rw [min_eq_left hm, min_eq_left hm.le,pow_succ,hn]
    simp only [factor,decide_eq_true hm,ite_true]
    ring
  · rw [min_eq_right (by omega : a ≤ i+1), min_eq_right (by omega : a ≤ i),hn]
    simp [factor,hm,mul_assoc]

namespace Orbit
variable (O : Orbit P K)

lemma earlier {e d : ℕ} (he : e < d) (hd : d ≤ K+1) :
    O.x O.N * e < O.x 0 * d := by
  have h := O.near
  have hg := Nat.mul_le_mul_right (O.x O.N - O.x 0) (show e ≤ K by omega)
  rw [Nat.mul_sub, Nat.mul_sub] at hg
  have hl := Nat.mul_le_mul_left (O.x 0) (show e+1 ≤ d from he)
  rw [Nat.mul_add,mul_one] at hl
  rw [Nat.add_mul,one_mul] at h
  nlinarith [Nat.mul_le_mul_left e O.rise.le,Nat.mul_le_mul_left K O.rise.le]

def scale (M i : ℕ) : ℕ := O.x i * (M-i)

lemma break_tie (M i j a b : ℕ) (hi : i < M)
    (h : O.x i*a = O.x j*b) (hp : 0 < b) (hij : j < i) :
    O.scale M i * a < O.scale M j * b := by
  unfold scale
  rw [Nat.mul_right_comm,h,Nat.mul_right_comm (O.x j) (M-j)]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (O.pos j) hp)

lemma preserve (M i j a b : ℕ) (hM : j*(O.x j*b) < M)
    (h : O.x i*a < O.x j*b) :
    O.scale M i * a < O.scale M j * b := by
  unfold scale
  rw [Nat.mul_right_comm,Nat.mul_right_comm (O.x j),Nat.mul_sub,Nat.mul_sub]
  have hg := Nat.mul_le_mul_right M (show O.x i*a+1 ≤ O.x j*b from h)
  rw [Nat.add_mul,one_mul] at hg
  rw [Nat.mul_comm j] at hM
  omega

end Orbit

#print axioms orbit_exists

end
end OrderedCells
