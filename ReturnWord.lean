/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import Auxiliary
import Mathlib.Data.Nat.Log

/-! Two integer dilations give a word returning arbitrarily close
to its initial value, strictly from above. -/

namespace OrderedCells

open Finset Submodule Module
open scoped Classical
noncomputable section


variable {P K : ℕ}

def height (P n : ℕ) := Nat.log P ((P+1)^n)

def bucket (P K n : ℕ) := (K * (P+1)^n) / P^height P n

lemma base_le (P n : ℕ) : P^height P n ≤ (P+1)^n :=
  Nat.pow_log_le_self _ (by positivity)

lemma bucket_bounds (hP : 2 ≤ P) (hK : 0 < K) (n : ℕ) :
    K ≤ bucket P K n ∧ bucket P K n < K*P := by
  have hp : 0 < P := by omega
  unfold bucket
  constructor
  · rw [Nat.le_div_iff_mul_le (by positivity)]
    exact Nat.mul_le_mul_left _ (base_le P n)
  · rw [Nat.div_lt_iff_lt_mul (by positivity),Nat.mul_assoc,mul_comm P,←pow_succ]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self hP _) hK

lemma equal_buckets (hP : 2 ≤ P) {i j : ℕ}
    (h : bucket P K j = bucket P K i) :
    K * ((P+1)^j * P^height P i) < (K+1) * ((P+1)^i * P^height P j) := by
  have hp : 0 < P := by omega
  have ha : K*(P+1)^j < (bucket P K j + 1)*P^height P j :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have hb : bucket P K i * P^height P i ≤ K*(P+1)^i := Nat.div_mul_le_self _ _
  rw [h] at ha
  calc
    _ = K*(P+1)^j * P^height P i := by ring
    _ < (bucket P K i + 1)*P^height P j*P^height P i :=
      Nat.mul_lt_mul_of_pos_right ha (by positivity)
    _ = (bucket P K i * P^height P i + P^height P i)*P^height P j := by ring
    _ ≤ (K*(P+1)^i+(P+1)^i)*P^height P j :=
      Nat.mul_le_mul_right _ (Nat.add_le_add hb (base_le P i))
    _ = _ := by ring

lemma bucket_pair (hP : 2 ≤ P) (hK : 0 < K) :
    ∃ a N : ℕ, 0 < a ∧ a ≤ N ∧ K*(P+1)^a < (K+1)*P^N ∧ K*P^N < (K+1)*(P+1)^a := by
  obtain ⟨i,j,hij,he⟩ : ∃ i j, i < j ∧ bucket P K i = bucket P K j := by
    obtain ⟨i,_,j,_,hne,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := range (K*P+1)) (t := range (K*P)) (f := bucket P K)
      (by simp) (fun n _ => mem_range.mpr (bucket_bounds hP hK n).2)
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨i,j,h,he⟩
    · exact ⟨j,i,h,he.symm⟩
  let a := j-i
  have ha : 0 < a := by unfold a; omega
  have hj : j = i+a := by unfold a; omega
  have hhi : height P i + a ≤ height P j := by
    apply Nat.le_log_of_pow_le hP
    rw [hj,pow_add,pow_add]
    exact Nat.mul_le_mul (base_le P i) (Nat.pow_le_pow_left (by omega) _)
  let N := height P j - height P i
  have hN : a ≤ N := by unfold N; omega
  have hn : height P j = height P i + N := by unfold N; omega
  have hp : 0 < P := by omega
  have hpos : 0 < (P+1)^i * P^height P i := by positivity
  have e1 : (P+1)^j * P^height P i = (P+1)^a * ((P+1)^i * P^height P i) := by
    rw [hj,pow_add]
    ring
  have e2 : (P+1)^i * P^height P j = P^N * ((P+1)^i * P^height P i) := by
    rw [hn,pow_add]
    ring
  refine ⟨a,N,ha,hN,?_,?_⟩
  · have h := equal_buckets hP he.symm
    rw [e1,e2,← Nat.mul_assoc K,← Nat.mul_assoc (K+1)] at h
    exact lt_of_mul_lt_mul_right h hpos.le
  · have h := equal_buckets hP he
    rw [e1,e2,← Nat.mul_assoc K,← Nat.mul_assoc (K+1)] at h
    exact lt_of_mul_lt_mul_right h hpos.le


lemma later_hit {A B : ℕ} (hP : 2 ≤ P) (hA : 0 < A) (hab : A < B) :
    ∃ m : ℕ, P*B^m < (P+1)*A^m ∧ (P+1)*A^(m+1) ≤ P*B^(m+1) := by
  have h : ∃ n : ℕ, (P+1)*A^n ≤ P*B^n := by
    have hg (n : ℕ) : (A+n)*A^n ≤ A*B^n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ,pow_succ,←Nat.mul_assoc A]
        apply le_trans _ (Nat.mul_le_mul_right B ih)
        calc
          _ = ((A+(n+1))*A)*A^n := by ring
          _ ≤ ((A+n)*B)*A^n := Nat.mul_le_mul_right _ (by nlinarith)
          _ = _ := by ring
    have h2 : 2*A^A ≤ B^A := by
      apply le_of_mul_le_mul_left _ hA
      convert hg A using 1
      ring
    exact ⟨A,by
      apply le_trans _ (Nat.mul_le_mul_left P h2)
      rw [←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)⟩
  have hm := Nat.find_spec h
  cases he : Nat.find h with
  | zero =>
    rw [he] at hm
    simp at hm
  | succ m =>
    have hh := Nat.find_min h (show m < Nat.find h by omega)
    rw [he] at hm
    exact ⟨m,lt_of_not_ge hh,hm⟩

theorem return_word (hP : 2 ≤ P) (hK : 0 < K) :
    ∃ a N : ℕ, 0 < N ∧ a ≤ N ∧ P^N < (P+1)^a ∧ K*(P+1)^a < (K+1)*P^N := by
  obtain ⟨a,N,ha,hN,h1,h2⟩ := bucket_pair hP hK
  have hn : 0 < N := by omega
  have hp : 0 < P := by omega
  rcases lt_or_ge (P^N) ((P+1)^a) with h|h
  · exact ⟨a,N,hn,hN,h,h1⟩
  have hne : (P+1)^a ≠ P^N := by
    intro he
    have hdiv : P ∣ (P+1)^a := he.symm ▸ dvd_pow_self _ hn.ne'
    have hm := Nat.mod_eq_zero_of_dvd hdiv
    rw [Nat.pow_mod,Nat.add_mod_left, Nat.mod_eq_of_lt hP, one_pow, Nat.mod_eq_of_lt hP] at hm
    contradiction
  obtain ⟨m,hm,ht⟩ := later_hit hP (by positivity) (lt_of_le_of_ne h hne)
  refine ⟨a*m+1,N*m+1,by omega,by gcongr,?_,?_⟩
  · rw [pow_succ,pow_succ,pow_mul,pow_mul]
    simpa [mul_comm] using hm
  · rw [pow_succ,pow_succ,pow_mul,pow_mul]
    rw [pow_succ,pow_succ] at ht
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (P+1)^a by omega)
    calc
      _ = K*((P+1)*(((P+1)^a)^m * (P+1)^a)) := by ring
      _ ≤ K*(P*((P^N)^m * P^N)) := Nat.mul_le_mul_left K ht
      _ = P*(P^N)^m * (K*P^N) := by ring
      _ < P*(P^N)^m * ((K+1)*(P+1)^a) := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
      _ = _ := by ring

#print axioms return_word

end
end OrderedCells
