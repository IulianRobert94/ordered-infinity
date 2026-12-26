/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import QuotientTarget

/-! Local spaces of switches survive the common quotient constraint. -/

namespace OrderedCells

open Finset Submodule Module
open scoped Classical
noncomputable section


open Arrangement Arrangement.Cell

variable {L P C : ℕ}

namespace Arrangement.Marking
variable {R : Arrangement P C} (M : R.Marking) (b : Bool) (d : M.Parts L) (α : R.Row → Two)

lemma main_projection (hp : 0 < P) (q : R.Pair) {s k : ℕ → ℕ} {n : ℕ}
    (h : Fits k n (room (main q)) s) :
    (R.space b).mkQ (mass (M.e b (main q)) k s n) =
      (initialSum k n : Two) • R.tagQ b q := by
  rw [mass,M.main_e b hp,map_sum,initialSum,Nat.cast_smul_eq_nsmul,Finset.sum_smul]
  apply sum_congr rfl
  intro i hi
  rw [window,map_sum,show k i • R.tagQ b q = ∑ _j ∈ range (k i), R.tagQ b q by simp]
  apply sum_congr rfl
  intro j hj
  exact R.image_main hp b q (lt_of_lt_of_le (Nat.add_lt_add_left (mem_range.mp hj) _)
    (h.1 i (mem_range.mp hi)))

def feasible (x : R.Cell) := candidates (M.e b x) (d x).k (d x).n P (room x) (M.Free x)

lemma ordinary_feasible (hp : 0 < P) (x : R.Cell)
    (hle : periodSpace (M.e b x) P (room x) ≤ R.space b)
    (h : M.Free x → ∃ q, x = main q) : M.feasible b d x ⊆ M.admissible b d α x := by
  intro z hz
  obtain ⟨s,hs,he,hz⟩ := hz
  refine ⟨s,hs,he,?_⟩
  by_cases hf : M.Free x
  · obtain ⟨q,rfl⟩ := h hf
    rw [he,M.main_projection b hp q hs]
    change _ = M.mainQ b d q
    rw [mainQ,ite_eq_left hf]
    rfl
  · have hh : M.goal b d α x = 0 := by
      rcases x with (q|q)|u
      · exact ite_eq_right hf
      · exact rfl
      · exact (hf trivial).elim
    rw [hh,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact hle (hz.resolve_left hf)

lemma ordinary_moves (hp : 0 < P) (hL : 0 < L)
    (hd : ∀ a, 1 ≤ a → a ≤ L → a ∣ P) (x : R.Cell)
    (hw : cellSize C P ≤ room x)
    (hle : periodSpace (M.e b x) P (room x) ≤ R.space b)
    (h : M.Free x → ∃ q, x = main q) :
    (M.admissible b d α x).Nonempty ∧
    periodSpace (M.e b x) P (room x) ≤ Submodule.span Two (switches (M.admissible b d α) x) := by
  have hh := M.ordinary_feasible b d α hp x hle h
  obtain ⟨hn,hs⟩ := local_span (M.e b x) hp hL hd (d x).lengths (d x).lo (d x).hi
    (d x).cap hw (d x).div
  refine ⟨hn.mono hh,le_trans hs (Submodule.span_mono ?_)⟩
  rintro z ⟨a,c,ha,hc,he⟩
  exact ⟨a,c,hh ha,hh hc,he⟩

lemma main_moves (hp : 0 < P) (hL : 0 < L)
    (hd : ∀ a, 1 ≤ a → a ≤ L → a ∣ P) (q : R.Pair) :
    (M.admissible b d α (main q)).Nonempty ∧
    cellV R.E P C q.val.2 (primary P q.val.1) ≤
      Submodule.span Two (switches (M.admissible b d α) (main q)) := by
  have hh : periodSpace (M.e b (main q)) P (room (main q)) =
      cellV R.E P C q.val.2 (primary P q.val.1) := by rw [M.main_e b hp]; rfl
  rw [←hh]
  exact M.ordinary_moves b d α hp hL hd _ (width_bound hp C q.val.2)
    (hh.le.trans (primary_le q.property)) (fun _ => ⟨q,rfl⟩)

lemma other_moves (hp : 0 < P) (hL : 0 < L)
    (hd : ∀ a, 1 ≤ a → a ≤ L → a ∣ P) (q : R.Pair) :
    (M.admissible b d α (other q)).Nonempty ∧
    cellV R.E P C q.val.2 (partner P b q.val.1) ≤
      Submodule.span Two (switches (M.admissible b d α) (other q)) := by
  have hh : periodSpace (M.e b (other q)) P (room (other q)) =
      cellV R.E P C q.val.2 (partner P b q.val.1) := by rw [M.other_e b hp]; rfl
  rw [←hh]
  exact M.ordinary_moves b d α hp hL hd _ (width_bound hp C q.val.2)
    (hh.le.trans (partner_le q.property)) (fun h => False.elim h)

end Arrangement.Marking

#print axioms Arrangement.Marking.main_moves
#print axioms Arrangement.Marking.other_moves

end
end OrderedCells
