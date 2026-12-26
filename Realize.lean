/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import LocalChanges

/-! Any prescribed pattern of exceptional labels can be realized exactly,
one optional unit coordinate for each marked primary cell. -/

namespace OrderedCells

open Finset Submodule Module
open scoped Classical
noncomputable section


open Arrangement Arrangement.Cell

variable {L P C : ℕ}

namespace Arrangement.Marking
variable {R : Arrangement P C} (M : R.Marking) (b : Bool) (d : M.Parts L) (α : R.Row → Two)

def pairIndex : R.Cell → ℕ × ℕ
  | .inl (.inl q) => q.val
  | .inl (.inr q) => q.val
  | .inr _ => (0,0)

lemma changes_rank (hp : 0 < P) (hL : 0 < L)
    (hd : ∀ a, 1 ≤ a → a ≤ L → a ∣ P) :
    rankBound (switches (M.admissible b d α)) univ (R.space b) := by
  intro W hW
  apply (R.robust b W hW).trans
  apply Nat.add_le_add_left
  let f := switches (M.admissible b d α)
  apply le_trans _ (Finset.card_image_le (s:=outside f univ W) (f:=pairIndex))
  apply card_le_card
  intro p h
  obtain ⟨hp0,hn⟩ := mem_filter.mp h
  let q : R.Pair := ⟨p,hp0⟩
  by_cases hm : f (main q) ⊆ W
  · have ho : ¬ f (other q) ⊆ W := by
      intro ho
      apply hn
      have h1 := (M.main_moves b d α hp hL hd q).2.trans (Submodule.span_le.mpr hm)
      have h2 := (M.other_moves b d α hp hL hd q).2.trans (Submodule.span_le.mpr ho)
      exact sup_le h1 h2
    exact mem_image.mpr ⟨other q,mem_filter.mpr ⟨mem_univ _,ho⟩,rfl⟩
  · exact mem_image.mpr ⟨main q,mem_filter.mpr ⟨mem_univ _,hm⟩,rfl⟩

lemma changes_sub (x : R.Cell) : switches (M.admissible b d α) x ⊆ R.space b := by
  rintro _ ⟨z,y,⟨_,_,_,hz⟩,⟨_,_,_,hy⟩,rfl⟩
  change z-y ∈ R.space b
  rw [←Submodule.Quotient.mk_eq_zero,←Submodule.mkQ_apply,map_sub,hz,hy,sub_self]

theorem realize (hp : 0 < P) (hL : 0 < L)
    (hd : ∀ a, 1 ≤ a → a ≤ L → a ∣ P) :
    ∃ s : R.Cell → ℕ → ℕ, (∀ x, Fits (d x).k (d x).n (room x) (s x)) ∧
      ∑ x, mass (M.e b x) (d x).k (s x) (d x).n = M.target b α := by
  have hn : ∀ x ∈ (univ : Finset R.Cell), (M.admissible b d α x).Nonempty := by
    rintro ((q|q)|u) _
    · exact (M.main_moves b d α hp hL hd q).1
    · exact (M.other_moves b d α hp hL hd q).1
    · exact M.choose_extra b d α hp hL u
  have hq (y : R.Cell → Labels R.E) (hy : ∀ x ∈ univ, y x ∈ M.admissible b d α x) :
      M.target b α - ∑ x, y x ∈ R.space b := by
    rw [←Submodule.Quotient.mk_eq_zero,←Submodule.mkQ_apply,map_sub,map_sum,
      sub_eq_zero,←M.sum_quotient b d α]
    apply sum_congr rfl
    intro x hx
    obtain ⟨_,_,_,he⟩ := hy x hx
    exact he.symm
  obtain ⟨y,hy,he⟩ := parity_correction _ _ _ _ hn (fun x _ => M.changes_sub b d α x)
    (M.changes_rank b d α hp hL hd) hq
  have hall (x : R.Cell) : ∃ s : ℕ → ℕ, Fits (d x).k (d x).n (room x) s ∧
      mass (M.e b x) (d x).k s (d x).n = y x := by
    obtain ⟨s,hs,hh,_⟩ := hy x (mem_univ _)
    exact ⟨s,hs,hh.symm⟩
  choose s hs heq using hall
  exact ⟨s,hs,(sum_congr rfl (fun x _ => heq x)).trans he⟩

end Arrangement.Marking

#print axioms Arrangement.Marking.realize

end
end OrderedCells
