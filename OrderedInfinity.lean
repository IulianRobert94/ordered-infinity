/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import Reassemble

/-! The ordered, mixed-length square-block theorem.

Compare M. A. Bennett and R. van Luijk, "Squares from blocks of
consecutive integers: a problem of Erdős and Graham", equations (1),(2)
and the discussion on PDF pages 1–2. The threshold is independent
of the twist D and the lower bound H. No reordering of the lengths is permitted. -/

namespace OrderedCells

open Finset Submodule Module
open scoped Classical
noncomputable section

theorem ordered_square_classes (L : ℕ) (hL : 0 < L) :
    ∃ B : ℕ, 0 < B ∧ ∀ r ≥ B, ∀ k : Fin r → ℕ, (∀ i, 1 ≤ k i ∧ k i ≤ L) →
      ∀ D : ℕ, 0 < D → ∀ H : ℕ, ∃ (x : Fin r → ℕ) (y : ℕ), 0 < y ∧
        (∀ i, H < x i) ∧ (∀ i j, i < j → x i + k i ≤ x j) ∧
        D * (∏ i, ∏ t ∈ range (k i), (x i+t)) = y^2 := by
  let P := 2*Nat.factorial L
  have hp : 2 ≤ P := Nat.le_mul_of_pos_right _ (Nat.factorial_pos L)
  have hd : ∀ a, 1 ≤ a → a ≤ L → a ∣ P :=
    fun a ha hl => dvd_mul_of_dvd_right (Nat.dvd_factorial ha hl) _
  let C := quota L P * L
  obtain ⟨A⟩ := Sweep.exists_sweep hp C
  refine ⟨A.J*quota L P,?_,?_⟩
  · have := A.J_pos
    have := A.pp
    unfold quota
    positivity
  intro r hr k hk D hD H
  let w (i : ℕ) := if hi : i < r then k ⟨i,hi⟩ else 1
  have hw (i : ℕ) (hi : i < r) : 1 ≤ w i ∧ w i ≤ L := by
    simpa [w,hi] using hk ⟨i,hi⟩
  obtain ⟨d⟩ := A.slice_word hL (le_refl C) w hw hr
  obtain ⟨x,hx,ho,y,hy⟩ := d.glued hL hd hD H
  have hpos : 0 < D * ∏ i : Fin r, run (x i) (w i.val) :=
    Nat.mul_pos hD (Finset.prod_pos fun i _ =>
      run_pos ((Nat.zero_le H).trans_lt (hx i)) _)
  rw [hy] at hpos
  refine ⟨x,y,Nat.pos_of_mul_pos_right hpos,hx,?_,?_⟩
  · intro i j hij
    simpa [w] using ho i j hij
  · simpa [run,w,sq] using hy

theorem ordered_infinity (L : ℕ) (hL : 0 < L) :
    ∃ B : ℕ, ∀ r ≥ B, ∀ k : Fin r → ℕ, (∀ i, 1 ≤ k i ∧ k i ≤ L) →
      ∀ D : ℕ, 0 < D →
        Set.Infinite { x : Fin r → ℕ | (∀ i, 0 < x i) ∧
          (∀ i j, i < j → x i + k i ≤ x j) ∧
          ∃ y : ℕ, 0 < y ∧ D * (∏ i, ∏ t ∈ range (k i), (x i+t)) = y^2 } := by
  obtain ⟨B,hB,h⟩ := ordered_square_classes L hL
  refine ⟨B,?_⟩
  intro r hr k hk D hD hf
  let i : Fin r := ⟨0,hB.trans_le hr⟩
  obtain ⟨H,hH⟩ := (hf.image (fun x => x i)).bddAbove
  obtain ⟨x,y,hy,hx,ho,he⟩ := h r hr k hk D hD H
  exact (hx i).not_ge (hH ⟨x,⟨fun j => (Nat.zero_le H).trans_lt (hx j),ho,y,hy,he⟩,rfl⟩)

#print axioms ordered_square_classes
#print axioms ordered_infinity

end
end OrderedCells
