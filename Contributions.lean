/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import Division

/-! Local contributions in the quotient by all switch spaces. -/

namespace OrderedCells

open Finset Submodule Module
open scoped Classical
noncomputable section


open Arrangement Arrangement.Cell

variable {L P C : ℕ}

namespace Arrangement
variable (R : Arrangement P C)

abbrev space (b : Bool) := totalV R.E P C b R.s
abbrev Q (b : Bool) := Labels R.E ⧸ R.space b

def tagVec (b : Bool) (q : R.Pair) : Labels R.E :=
  weights R.E P C q.val.2 (partner P b q.val.1) 0

def tagQ (b : Bool) (q : R.Pair) : R.Q b := (R.space b).mkQ (R.tagVec b q)

lemma image_main (hp : 0 < P) (b : Bool) (q : R.Pair) {x : ℕ} (hx : x < width P C q.val.2) :
    (R.space b).mkQ (weights R.E P C q.val.2 (primary P q.val.1) x) = R.tagQ b q := by
  unfold tagQ
  rw [←sub_eq_zero,←map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact paired_zero hp q.property hx

lemma tagVec_support (hp : 0 < P) (b : Bool) (q : R.Pair) :
    ∃ z, z ∈ R.E ∧ 0 < z ∧ R.tagVec b q = label R.E z := by
  have hf := factor_range P b
  have hw : 0 < width P C q.val.2 :=
    Nat.mul_pos (by unfold cellFactor; positivity) (start_pos hp C _)
  exact ⟨_,R.support _ q.property _ hf.1 hf.2 0 hw,
    Nat.mul_pos (Nat.mul_pos (R.pos _ (R.has_row q.property)) hf.1)
      (by have := start_pos hp C q.val.2; omega),rfl⟩

namespace Marking
variable {R : Arrangement P C} (M : R.Marking) (b : Bool)

def entry (x : R.Cell) (i : ℕ) := M.slope b x * (start x+i)

def e (x : R.Cell) (i : ℕ) : Labels R.E :=
  if start x + i = 0 then 0 else label R.E (M.entry b x i)

lemma main_e (hp : 0 < P) (q : R.Pair) :
    M.e b (main q) = weights R.E P C q.val.2 (primary P q.val.1) := by
  funext i
  have h : startPos P C q.val.2 + i ≠ 0 := by have := start_pos hp C q.val.2; omega
  exact ite_eq_right h

lemma other_e (hp : 0 < P) (q : R.Pair) :
    M.e b (other q) = weights R.E P C q.val.2 (partner P b q.val.1) := by
  funext i
  have h : startPos P C q.val.2 + i ≠ 0 := by have := start_pos hp C q.val.2; omega
  exact ite_eq_right h

lemma link (hp : 0 < P) (d : R.Row) {i : ℕ} (hi : 0 < i) (hC : i ≤ C) :
    ∃ x < width P C (M.level d),
      M.entry b (extra d) i = primary P d.val * (startPos P C (M.level d)+x) := by
  let A := startPos P C (M.level d)
  let t := tag (M.side d)
  have ht := tag_bounds (M.side d)
  have ha : 0 < A := start_pos hp C _
  have hl : A ≤ A*t*i := (Nat.le_mul_of_pos_right _ ht.1).trans
    (Nat.le_mul_of_pos_right _ hi)
  have hu : A*t*i ≤ (2*C)*A := by
    rw [Nat.mul_assoc,mul_comm A]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul ht.2 hC)
  have hw : A*t*i ≤ width P C (M.level d) :=
    hu.trans ((Nat.mul_le_mul_right _ (by omega)).trans (width_large P C _))
  refine ⟨A*t*i-A,by omega,?_⟩
  change (primary P d.val * (A*t))*(0+i) = primary P d.val*(A+_)
  rw [Nat.add_sub_of_le hl,zero_add,mul_assoc]

lemma image_extra (hp : 0 < P) (d : R.Row) {i : ℕ} (hi : 0 < i) (hC : i ≤ C) :
    (R.space b).mkQ (M.e b (extra d) i) = R.tagQ b (M.marked d) := by
  obtain ⟨x,hx,he⟩ := M.link b hp d hi hC
  unfold e
  rw [ite_eq_right (show start (extra d) + i ≠ 0 by change 0+i ≠ 0; omega),he]
  exact R.image_main hp b (M.marked d) hx

lemma support (hp : 0 < P) (x : R.Cell) {i : ℕ} (hi : i < room x) (h : 0 < start x+i) :
    M.entry b x i ∈ R.E := by
  rcases x with (q|q)|d
  · exact R.support _ q.property P hp (by omega) i hi
  · exact R.support _ q.property _ (factor_range P b).1 (factor_range P b).2 i hi
  · change 0 < 0+i at h
    change i < C+1 at hi
    obtain ⟨z,hz,he⟩ := M.link b hp d (i:=i) (by omega) (by omega)
    rw [he]
    exact R.support _ (M.marked d).property P hp (by omega) z hz

end Marking
end Arrangement

#print axioms Arrangement.Marking.image_extra

end
end OrderedCells
