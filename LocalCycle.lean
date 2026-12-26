/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import LocalMove
import Mathlib.Combinatorics.Pigeonhole

/-! A selected collection of letters has total length P.
We first place it together, then restore the original order by translations
through multiples of P, keeping a single-site shift available. -/

namespace OrderedCells

open Finset Submodule Module
open scoped Classical
noncomputable section

variable {k : ℕ → ℕ} {n L P W z C : ℕ} {A : Finset ℕ} {free : Prop}

def takePart (k : ℕ → ℕ) (A : Finset ℕ) (i : ℕ) := if i ∈ A then k i else 0
def leavePart (k : ℕ → ℕ) (A : Finset ℕ) (i : ℕ) := if i ∈ A then 0 else k i

lemma parts_sum (k : ℕ → ℕ) (A : Finset ℕ) (n : ℕ) :
    initialSum (takePart k A) n + initialSum (leavePart k A) n = initialSum k n := by
  rw [initialSum,initialSum,←sum_add_distrib,initialSum]
  apply sum_congr rfl
  intro i _
  simp [takePart,leavePart]
  split <;> simp

lemma choose_part (hP : 0 < P) (hL : 0 < L)
    (hd : ∀ a, 1 ≤ a → a ≤ L → a ∣ P)
    (hk : ∀ i < n, 1 ≤ k i ∧ k i ≤ L) (hn : L*P ≤ n) :
    ∃ A : Finset ℕ, initialSum (takePart k A) n = P := by
  have hc : #(Icc 1 L) * (P-1) < #(range n) := by
    rw [Nat.card_Icc,card_range]
    have := Nat.mul_lt_mul_of_pos_left (show P-1<P by omega) hL
    simpa using this.trans_le hn
  obtain ⟨a,ha,hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := k) (fun i (hi : i ∈ range n) => mem_Icc.mpr (hk i (mem_range.mp hi))) hc
  obtain ⟨ha1,haL⟩ := mem_Icc.mp ha
  have hdiv := hd a ha1 haL
  have hq : P/a ≤ #((range n).filter fun i => k i = a) :=
    (Nat.div_le_self P a).trans (by omega)
  obtain ⟨A,hA,hcard⟩ := exists_subset_card_eq hq
  have hs : A ⊆ range n := hA.trans (filter_subset _ _)
  have he : (range n).filter (· ∈ A) = A := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp fun hi => hs hi)
  refine ⟨A,?_⟩
  unfold initialSum takePart
  rw [← sum_filter,he]
  calc
   ∑ i ∈ A, k i = ∑ _i ∈ A, a := sum_congr rfl fun _ hi => (mem_filter.mp (hA hi)).2
   _ = P := by rw [sum_const,nsmul_eq_mul,hcard,Nat.cast_id,Nat.div_mul_cancel hdiv]

def cyclePos (k : ℕ → ℕ) (A : Finset ℕ) (n z h i : ℕ) : ℕ :=
  if i ∈ A then z+h+initialSum (takePart k A) i
  else z+initialSum (takePart k A) n+initialSum (leavePart k A) i

lemma cycle_bounds (k : ℕ → ℕ) (A : Finset ℕ) (z h : ℕ) {i : ℕ} (hi : i < n) :
    z ≤ cyclePos k A n z h i ∧ cyclePos k A n z h i + k i ≤ z+h+initialSum k n := by
  have h1 := initialSum_gap (takePart k A) hi
  have h2 := initialSum_gap (leavePart k A) hi
  have h3 := parts_sum k A n
  by_cases hm : i ∈ A
  · simp only [takePart,hm,ite_true] at h1
    unfold cyclePos
    rw [ite_eq_left hm]
    unfold takePart at *
    omega
  · simp only [leavePart,hm,ite_false] at h2
    unfold cyclePos
    rw [ite_eq_right hm]
    unfold leavePart at *
    omega

def stride (C P : ℕ) := (C+2)*P
def cellSize (C P : ℕ) := 10*(C+P+1)+C*stride C P
def spread (s : ℕ → ℕ) (C P i : ℕ) := s i+i*stride C P

lemma spread_fits (hP : 0 < P) (hc : initialSum k n ≤ C) (hn : n ≤ C)
    (hW : cellSize C P ≤ W) (hz : z ≤ 3*C) (A : Finset ℕ)
    {h : ℕ} (hh : h ≤ 1) :
    Fits k n W (spread (cyclePos k A n z h) C P) := by
  unfold cellSize at hW
  constructor
  · intro i hi
    have := cycle_bounds k A z h hi
    have hmul := Nat.mul_le_mul_right (stride C P) (show i ≤ C by omega)
    unfold spread
    omega
  · intro i j hij hj
    have h1 := cycle_bounds k A z h (hij.trans hj)
    have h2 := cycle_bounds k A z h hj
    have hmul := Nat.mul_le_mul_right (stride C P) (show i+1 ≤ j by omega)
    rw [Nat.succ_mul] at hmul
    have hs : C+2 ≤ stride C P := Nat.le_mul_of_pos_right _ hP
    unfold spread
    omega

variable {V : Type*} [AddCommGroup V] (f : ℕ → V)

lemma cycle_mass (k : ℕ → ℕ) (A : Finset ℕ) (n z h : ℕ) :
    mass f k (cyclePos k A n z h) n =
    window f (z+h) (initialSum (takePart k A) n) +
    window f (z+initialSum (takePart k A) n) (initialSum (leavePart k A) n) := by
  rw [←mass_packed,←mass_packed]
  unfold mass
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ A <;> simp [cyclePos,takePart,leavePart,hi]

lemma cycle_base (k : ℕ → ℕ) (A : Finset ℕ) (n z : ℕ) :
    mass f k (cyclePos k A n z 0) n = window f z (initialSum k n) := by
  rw [cycle_mass,Nat.add_zero,←window_join,parts_sum]

lemma cycle_diff (hc : initialSum (takePart k A) n = P) (z : ℕ) :
    mass f k (cyclePos k A n z 1) n - mass f k (cyclePos k A n z 0) n =
    f (z+P) - f z := by
  rw [cycle_mass,cycle_mass,add_sub_add_right_eq_sub,Nat.add_zero z,window_step,hc]

variable [Module Two V]

lemma window_shift_many {l x t : ℕ} (h : x+t*P+l ≤ W) :
    window f (x+t*P) l - window f x l ∈ periodSpace f P W := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul,←add_assoc] at h ⊢
    have hs := window_shift f (show x+t*P+l+P ≤ W by omega)
    exact (by simpa using add_mem hs (ih (by omega)))

lemma spread_shift {s : ℕ → ℕ} (h : Fits k n W (spread s C P)) :
    mass f k (spread s C P) n - mass f k s n ∈ periodSpace f P W := by
  rw [mass,mass,←sum_sub_distrib]
  apply Submodule.sum_mem
  intro i hi
  have hw := h.1 i (mem_range.mp hi)
  unfold spread stride at hw ⊢
  rw [←Nat.mul_assoc i] at hw ⊢
  exact window_shift_many f hw

lemma cycle_choice (hP : 0 < P) (hc : initialSum k n ≤ C) (hn : n ≤ C)
    (hW : cellSize C P ≤ W) (hz : z ≤ 3*C) (ha : initialSum (takePart k A) n = P)
    (hdiv : free ∨ 2*P ∣ initialSum k n) {h : ℕ} (hh : h ≤ 1) :
    mass f k (spread (cyclePos k A n z h) C P) n ∈ candidates f k n P W free := by
  have hs := spread_fits hP hc hn hW hz A hh
  refine ⟨_,hs,rfl,hdiv.imp_right fun hd => ?_⟩
  unfold cellSize at hW
  have h0 : mass f k (cyclePos k A n z 0) n ∈ periodSpace f P W := by
    rw [cycle_base]
    exact even_window f (by omega) hd
  have h1 : mass f k (cyclePos k A n z h) n ∈ periodSpace f P W := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hh with rfl|rfl
    · exact h0
    · have hd := delta_in f (show z+P < W by omega)
      rw [←cycle_diff f ha] at hd
      simpa using add_mem hd h0
  simpa using add_mem (spread_shift f hs) h1

#print axioms cycle_choice

end
end OrderedCells
