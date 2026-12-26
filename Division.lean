/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import Schedule

/-! Partition of the given word into a prefix and bounded pieces.
Every piece is read in its original left-to-right order. -/

namespace OrderedCells

open Finset Submodule Module
open scoped Classical
noncomputable section


open Arrangement Arrangement.Cell

variable {L P C r : ℕ}

def quota (L P : ℕ) := (2*P*(4*budget P)+1)*(L*P)

structure Piece (L P C : ℕ) (free : Prop) where
  n : ℕ
  k : ℕ → ℕ
  lengths : ∀ i < n, 1 ≤ k i ∧ k i ≤ L
  lo : L*P ≤ n
  hi : n ≤ C
  cap : initialSum k n ≤ C
  div : free ∨ 2*P ∣ initialSum k n

lemma Piece.mass_positive {free : Prop} (d : Piece L P C free) (hL : 0 < L)
    (hP : 0 < P) : 0 < initialSum d.k d.n := by
  have hn := (Nat.mul_pos hL hP).trans_le d.lo
  have hh := initialSum_gap d.k (show 0 < d.n from hn)
  have := d.lengths 0 hn
  omega

lemma sum_reverse (k : ℕ → ℕ) {a b r : ℕ} (h : a ≤ b) (hb : b ≤ r) :
    initialSum (fun i => k (r-b+i)) (b-a) =
      ∑ n ∈ Ico a b, k (r-1-n) := by
  apply Finset.sum_bij (fun i _ => b-1-i)
  · intro i hi
    have := mem_range.mp hi
    exact mem_Ico.mpr (by omega)
  · intro i hi j hj he
    have := mem_range.mp hi
    have := mem_range.mp hj
    omega
  · intro i hi
    have := mem_Ico.mp hi
    exact ⟨b-1-i,mem_range.mpr (by omega),by omega⟩
  · intro i hi
    have := mem_range.mp hi
    exact congrArg k (by omega)

namespace Sweep
variable (A : Sweep P C)

structure Division (L r : ℕ) (k : ℕ → ℕ) where
  initial : ℕ
  origin : A.Token → ℕ
  data : ∀ t : A.Token, Piece L P C (A.Free t)
  pre : ∀ t, initial ≤ origin t
  cap : ∀ t, origin t + (data t).n ≤ r
  order : ∀ t u, A.index t < A.index u → origin u + (data u).n ≤ origin t
  letter : ∀ t i, (data t).k i = k (origin t+i)
  total : initial + ∑ t, (data t).n = r


theorem slice_word (hL : 0 < L) (hC : quota L P * L ≤ C) (k : ℕ → ℕ)
    (hk : ∀ i < r, 1 ≤ k i ∧ k i ≤ L) (hr : A.J * quota L P ≤ r) :
    Nonempty (A.Division L r k) := by
  let w (n : ℕ) := k (r-1-n)
  have hc : Nonempty (Cuts A.allowed w (L*P) (2*P) (quota L P) A.J) :=
    Cuts.make w (Nat.mul_pos hL A.pp) (Nat.mul_pos (by decide) A.pp)
      A.first_allowed (fun _ _ hb => A.gap_bound hb)
  obtain ⟨c⟩ := hc
  let d (i : ℕ) := c.cut (i+1)-c.cut i
  have hd : ∀ n ≤ A.J, ∑ i ∈ range n, d i = c.cut n := by
    intro n hn
    induction n with
    | zero => simp [c.zero]
    | succ n ih =>
      rw [sum_range_succ, ih (by omega)]
      exact Nat.add_sub_of_le (c.mono (by omega) hn)
  have hmax := (c.bound (i:=A.J) le_rfl).trans hr
  let p (t : A.Token) := (A.index t).val
  let u (t : A.Token) := r-c.cut (p t + 1)
  have hi (t : A.Token) : p t < A.J := (A.index t).isLt
  have he (t : A.Token) : u t + d (p t) = r - c.cut (p t) := by
    have h1 := c.lo (p t) (hi t)
    have h2 := c.mono (show p t + 1 ≤ A.J from hi t) le_rfl
    unfold u d
    omega
  have hlen (t : A.Token) (i : ℕ) (hi : i < d (p t)) :
      1 ≤ k (u t+i) ∧ k (u t+i) ≤ L := hk _ (by have := he t; omega)
  have hq (t : A.Token) : d (p t) ≤ quota L P :=
    Nat.sub_le_iff_le_add'.mpr (c.hi (p t) (hi t))
  have hdiv (t : A.Token) : A.Free t ∨
      2*P ∣ initialSum (fun i => k (u t+i)) (d (p t)) := by
    have h1 := c.lo (p t) (hi t)
    have h2 := c.mono (show p t + 1 ≤ A.J from hi t) le_rfl
    rcases c.div (p t) (hi t) with hh|hh
    · exact .inl (by simpa [allowed,p,A.atPos_index] using hh)
    · apply Or.inr
      unfold u d
      rw [sum_reverse k (by omega) (by omega)]
      exact hh
  let data (t : A.Token) : Piece L P C (A.Free t) :=
    ⟨d (p t),fun i => k (u t+i),hlen t,
      Nat.le_sub_of_add_le' (c.lo (p t) (hi t)),
      (hq t).trans ((Nat.le_mul_of_pos_right _ hL).trans hC),
      (initialSum_le _ (fun i hi => (hlen t i hi).2)).trans
        ((Nat.mul_le_mul_right L (hq t)).trans hC),hdiv t⟩
  refine ⟨⟨r-c.cut A.J,u,data,?_,?_,?_,fun _ _ => rfl,?_⟩⟩
  · intro t
    exact Nat.sub_le_sub_left (c.mono (hi t) le_rfl) _
  · intro t
    exact (he t).le.trans (Nat.sub_le _ _)
  · intro t v hv
    exact (he v).le.trans (Nat.sub_le_sub_left (c.mono hv (hi v).le) _)
  · have hs : ∑ t, (data t).n = c.cut A.J := by
      exact (A.index.sum_comp (fun i => d i.val)).trans
        ((Fin.sum_univ_eq_sum_range d A.J).trans (hd A.J le_rfl))
    rw [hs]
    omega

end Sweep

#print axioms Sweep.slice_word

end
end OrderedCells
