/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import Orbit

/-! Three kinds of cells within an arrangement. Offsets in distinct
cells of the same denominator are separated before the word is assigned. -/

namespace OrderedCells

open Finset Submodule Module
open scoped Classical
noncomputable section


variable {P C : ℕ}

namespace Arrangement
variable (R : Arrangement P C)

abbrev Pair := ↥R.s

def rowOf (q : R.Pair) : R.Row := ⟨q.val.1,R.has_row q.property⟩

abbrev Cell := (R.Pair ⊕ R.Pair) ⊕ R.Row

variable {R : Arrangement P C}

namespace Cell

abbrev main (q : R.Pair) : R.Cell := .inl (.inl q)
abbrev other (q : R.Pair) : R.Cell := .inl (.inr q)
abbrev extra (d : R.Row) : R.Cell := .inr d

def start : R.Cell → ℕ
  | .inl (.inl q) => startPos P C q.val.2
  | .inl (.inr q) => startPos P C q.val.2
  | .inr _ => 0

def room : R.Cell → ℕ
  | .inl (.inl q) => width P C q.val.2
  | .inl (.inr q) => width P C q.val.2
  | .inr _ => C+1

lemma room_pos (hp : 0 < P) (c : R.Cell) : 0 < room c := by
  rcases c with (q|q)|d
  · exact Nat.mul_pos (by unfold cellFactor; positivity) (start_pos hp C q.val.2)
  · exact Nat.mul_pos (by unfold cellFactor; positivity) (start_pos hp C q.val.2)
  · exact Nat.succ_pos _

end Cell
open Cell

namespace Marking
variable (M : R.Marking)

def marked (d : R.Row) : R.Pair := ⟨(d.val,M.level d),active_iff.mp (M.kept d)⟩

def Free : R.Cell → Prop
  | .inl (.inl q) => q.val.2 = M.level (R.rowOf q)
  | .inl (.inr _) => False
  | .inr _ => True

def slope (b : Bool) : R.Cell → ℕ
  | .inl (.inl q) => primary P q.val.1
  | .inl (.inr q) => partner P b q.val.1
  | .inr d => pivot P C d.val (M.level d) (M.side d)

lemma free_marked (d : R.Row) : M.Free (main (M.marked d)) := rfl

lemma slope_pos (hP : 0 < P) (b : Bool) (x : R.Cell) : 0 < M.slope b x := by
  rcases x with (q|q)|d
  · exact Nat.mul_pos (R.pos _ (R.has_row q.property)) hP
  · exact Nat.mul_pos (R.pos _ (R.has_row q.property)) (factor_range P b).1
  · exact Nat.mul_pos (Nat.mul_pos (R.pos _ d.property) hP)
      (Nat.mul_pos (start_pos hP C _) (tag_bounds _).1)

lemma level_order (hP : 0 < P) {q t : R.Pair} (h : q.val.1 = t.val.1) (hne : q ≠ t)
    (hs : startPos P C t.val.2 ≤ startPos P C q.val.2) :
    startPos P C t.val.2 + width P C t.val.2 ≤ startPos P C q.val.2 := by
  apply before_cell
  have hh := (start_strict hP C).le_iff_le.mp hs
  exact lt_of_le_of_ne hh (fun e => hne (Subtype.ext (Prod.ext h e.symm)))

lemma separated (hP : 2 ≤ P) (b : Bool) {x y : R.Cell} (he : M.slope b x = M.slope b y)
    (hne : x ≠ y) (hs : start y ≤ start x) : start y + room y ≤ start x := by
  have hp : 0 < P := by omega
  rcases x with (q|q)|d <;> rcases y with (t|t)|e
  · exact level_order hp (Nat.eq_of_mul_eq_mul_right hp he)
      (fun hh => hne (by rw [hh])) hs
  · exact (R.primary_ne_partner hP (R.has_row q.property) (R.has_row t.property) b he).elim
  · change 0 + (C+1) ≤ startPos P C q.val.2
    have := start_bound hp C q.val.2
    omega
  · exact (R.primary_ne_partner hP (R.has_row t.property) (R.has_row q.property) b he.symm).elim
  · exact level_order hp (Nat.eq_of_mul_eq_mul_right (factor_range P b).1 he)
      (fun hh => hne (by rw [hh])) hs
  · change 0 + (C+1) ≤ startPos P C q.val.2
    have := start_bound hp C q.val.2
    omega
  · exact (not_le_of_gt (start_pos hp C t.val.2) hs).elim
  · exact (not_le_of_gt (start_pos hp C t.val.2) hs).elim
  · exact (hne (congrArg Sum.inr (M.unique he))).elim

end Marking
end Arrangement

#print axioms Arrangement.Marking.separated

end
end OrderedCells
