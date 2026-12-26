/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import ParitySwitch

/-! Sums on cells. Positions inside the cell are zero based. -/

namespace OrderedCells

open Finset Submodule Module
open scoped Classical
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module Two V]

def initialSum (k : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range i, k j

def window (f : ℕ → V) (x k : ℕ) : V := ∑ j ∈ range k, f (x+j)

def mass (f : ℕ → V) (k s : ℕ → ℕ) (n : ℕ) : V :=
  ∑ i ∈ range n, window f (s i) (k i)

def Fits (k : ℕ → ℕ) (n W : ℕ) (s : ℕ → ℕ) : Prop :=
  (∀ i < n, s i + k i ≤ W) ∧ (∀ i j, i < j → j < n → s i + k i ≤ s j)

def periodSpace (f : ℕ → V) (P W : ℕ) : Submodule Two V :=
  Submodule.span Two {z | ∃ x, x + P < W ∧ z = f (x+P) - f x}

def candidates (f : ℕ → V) (k : ℕ → ℕ) (n P W : ℕ) (free : Prop) : Set V :=
  {z | ∃ s, Fits k n W s ∧ z = mass f k s n ∧ (free ∨ z ∈ periodSpace f P W)}

def changes (A : Set V) : Set V := {z | ∃ x y, x ∈ A ∧ y ∈ A ∧ z = x - y}

lemma initialSum_zero (k : ℕ → ℕ) : initialSum k 0 = 0 := by simp [initialSum]

lemma initialSum_succ (k : ℕ → ℕ) (i : ℕ) :
    initialSum k (i+1) = initialSum k i + k i := by
  simp only [initialSum,sum_range_succ]

lemma initialSum_mono (k : ℕ → ℕ) : Monotone (initialSum k) := by
  exact monotone_nat_of_le_succ (by intro i; rw [initialSum_succ]; omega)

lemma initialSum_gap (k : ℕ → ℕ) {i j : ℕ} (h : i < j) : initialSum k i + k i ≤ initialSum k j := by
  rw [← initialSum_succ]
  exact initialSum_mono k h

lemma initialSum_le (k : ℕ → ℕ) {n L : ℕ} (h : ∀ i < n, k i ≤ L) :
    initialSum k n ≤ n*L := by
  exact (sum_le_sum (s := range n) (f := k) (g := fun _ => L)
    (fun i hi => h i (mem_range.mp hi))).trans_eq (by simp)

variable (f : ℕ → V)

section BasicSums
omit [Module Two V]

@[simp] lemma window_zero (x : ℕ) : window f x 0 = 0 := by simp [window]

lemma window_succ (x n : ℕ) : window f x (n+1) = window f x n + f (x+n) := by
  rw [window,window,sum_range_succ]

lemma window_join (x n l : ℕ) :
    window f x (n+l) = window f x n + window f (x+n) l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [←Nat.add_assoc n l,window_succ,ih,window_succ,add_assoc,add_assoc]

lemma window_step (x k : ℕ) :
    window f (x+1) k - window f x k = f (x+k) - f x := by
  have he := window_join f x 1 k
  rw [Nat.add_comm 1 k,window_succ,window_succ,window_zero,zero_add,Nat.add_zero] at he
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm,←he,add_comm])

lemma mass_packed (k : ℕ → ℕ) (x n : ℕ) :
    mass f k (fun i => x + initialSum k i) n = window f x (initialSum k n) := by
  induction n with
  | zero => simp [mass,initialSum_zero]
  | succ n ih =>
    rw [mass,sum_range_succ,initialSum_succ,window_join]
    exact congrArg (· + window f (x+initialSum k n) (k n)) ih

lemma packed_fits (k : ℕ → ℕ) {x n W : ℕ} (h : x + initialSum k n ≤ W) :
    Fits k n W (fun i => x + initialSum k i) := by
  constructor
  · intro i hi
    have := initialSum_gap k hi
    dsimp
    omega
  · intro i j hij _
    have := initialSum_gap k hij
    dsimp
    omega

end BasicSums

lemma delta_in {P W x : ℕ} (h : x+P < W) : f (x+P)-f x ∈ periodSpace f P W :=
  Submodule.subset_span ⟨x,h,rfl⟩

lemma even_window {P W x l : ℕ} (h : x+l ≤ W) (hd : 2*P ∣ l) :
    window f x l ∈ periodSpace f P W := by
  obtain ⟨t,rfl⟩ := hd
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, ←add_assoc] at h
    rw [Nat.mul_succ,window_join]
    refine add_mem (ih (by omega)) ?_
    let a := x+2*P*t
    change window f a (2*P) ∈ _
    rw [two_mul, window_join]
    have hz : window f (a+P) P - window f a P ∈ periodSpace f P W := by
      rw [window,window,←sum_sub_distrib]
      apply Submodule.sum_mem
      intro i hi
      have := mem_range.mp hi
      rw [show a+P+i = a+i+P by omega]
      exact delta_in f (by unfold a; omega)
    have htwo : ∀ v : V, v + v = 0 := by
      intro v
      have h0 := congrArg (· • v) (show (1:Two)+1 = 0 by decide)
      simpa [add_smul] using h0
    have he : window f a P + window f (a+P) P = window f (a+P) P - window f a P := by
      rw [eq_sub_iff_add_eq,add_right_comm,htwo,zero_add]
    rwa [he]

lemma packed_in_candidates {k : ℕ → ℕ} {n W P x : ℕ} {free : Prop}
    (h : x+initialSum k n ≤ W) (hdiv : free ∨ 2*P ∣ initialSum k n) :
    window f x (initialSum k n) ∈ candidates f k n P W free := by
  refine ⟨_,packed_fits k h,(mass_packed f k x n).symm,?_⟩
  exact hdiv.imp_right (even_window f h)

end
end OrderedCells
