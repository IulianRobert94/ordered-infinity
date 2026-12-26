/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import Contributions

/-! Quotient target of every piece. Auxiliary cells supply either
parity and are in one-to-one correspondence with the marked main cells. -/

namespace OrderedCells

open Finset Submodule Module
open scoped Classical
noncomputable section


open Arrangement Arrangement.Cell

variable {L P C : ℕ}

namespace Arrangement.Marking
variable {R : Arrangement P C} (M : R.Marking) (b : Bool)

abbrev Parts (L : ℕ) := ∀ x : R.Cell, Piece L P C (M.Free x)

variable (d : M.Parts L) (α : R.Row → Two)

def count (c : R.Cell) := initialSum (d c).k (d c).n

def mainQ (q : R.Pair) : R.Q b :=
  if M.Free (main q) then (M.count d (main q) : Two) • R.tagQ b q else 0

def extraQ (u : R.Row) : R.Q b :=
  (α u - M.count d (main (M.marked u))) • R.tagQ b (M.marked u)

def goal : R.Cell → R.Q b
  | .inl (.inl q) => M.mainQ b d q
  | .inl (.inr _) => 0
  | .inr u => M.extraQ b d α u

def target : Labels R.E := ∑ u, α u • R.tagVec b (M.marked u)

lemma marked_inj : Function.Injective M.marked := by
  intro u v h
  exact congrArg R.rowOf h

lemma sum_marked : ∑ q, M.mainQ b d q = ∑ u, M.mainQ b d (M.marked u) := by
  rw [←sum_image M.marked_inj.injOn]
  symm
  apply sum_subset (subset_univ _)
  intro q _ hn
  apply ite_eq_right
  intro h
  apply hn
  exact mem_image.mpr ⟨R.rowOf q,mem_univ _,Subtype.ext (Prod.ext rfl (Eq.symm h))⟩

lemma sum_quotient : ∑ x, M.goal b d α x = (R.space b).mkQ (M.target b α) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  change ((∑ q, M.mainQ b d q) + (∑ _q : R.Pair, (0 : R.Q b))) +
    (∑ u, M.extraQ b d α u) = _
  rw [sum_const_zero,add_zero,M.sum_marked b d,←sum_add_distrib,target,map_sum]
  apply sum_congr rfl
  intro u _
  rw [mainQ,ite_eq_left (M.free_marked _),extraQ, ←add_smul,add_sub_cancel,
    map_smul]
  rfl

def admissible (x : R.Cell) : Set (Labels R.E) :=
  {z | ∃ s, Fits (d x).k (d x).n (room x) s ∧
    z = mass (M.e b x) (d x).k s (d x).n ∧ (R.space b).mkQ z = M.goal b d α x}

lemma project_extra (hp : 0 < P) (u : R.Row) {n : ℕ} (hn : n ≤ C) :
    (R.space b).mkQ (window (M.e b (extra u)) 1 n) = (n:Two) • R.tagQ b (M.marked u) := by
  rw [window,map_sum,Nat.cast_smul_eq_nsmul]
  have he : n • R.tagQ b (M.marked u) = ∑ _i ∈ range n, R.tagQ b (M.marked u) := by simp
  rw [he]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  exact M.image_extra b hp u (by omega) (by omega)

lemma project_at_zero (hp : 0 < P) (u : R.Row) {n : ℕ} (hn : n+1 ≤ C) :
    (R.space b).mkQ (window (M.e b (extra u)) 0 (n+1)) =
      (n:Two) • R.tagQ b (M.marked u) := by
  rw [Nat.add_comm n,window_join,map_add,Nat.zero_add,M.project_extra b hp u (by omega)]
  simp [window,e,start]

lemma choose_extra (hp : 0 < P) (hL : 0 < L) (u : R.Row) :
    (M.admissible b d α (extra u)).Nonempty := by
  let c := d (extra u)
  have hc := c.cap
  let a : Two := α u - M.count d (main (M.marked u))
  have hn := c.mass_positive hL hp
  obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [he] at hc
  have hh : a = ((n+1:ℕ) : Two) ∨ a = (n:Two) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (show ∀ x y : Two, x = y+1 ∨ x = y by decide) a n
  have hx : ∃ t, t+initialSum c.k c.n ≤ room (extra u) ∧
      (R.space b).mkQ (window (M.e b (extra u)) t (initialSum c.k c.n)) = M.goal b d α (extra u) := by
    change ∃ t, t+initialSum c.k c.n ≤ C+1 ∧ _ = a • R.tagQ b (M.marked u)
    rcases hh with h|h
    · exact ⟨1,by omega,by rw [he,h,M.project_extra b hp u hc]⟩
    · exact ⟨0,by omega,by rw [he,h,M.project_at_zero b hp u hc]⟩
  obtain ⟨t,ht,ht'⟩ := hx
  exact ⟨_,_,packed_fits c.k ht,(mass_packed (M.e b (extra u)) c.k t c.n).symm,ht'⟩

end Arrangement.Marking

#print axioms Arrangement.Marking.choose_extra

end
end OrderedCells
