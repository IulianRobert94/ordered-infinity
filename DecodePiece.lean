/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import SquareClass

/-! Arithmetic of an assigned piece in one copy. -/

namespace OrderedCells

open Finset Submodule Module
open scoped Classical
noncomputable section


open Arrangement Arrangement.Cell

variable {L P C T : ℕ}

def run (x l : ℕ) := ∏ j ∈ range l, (x+j)

def runProd (k x : ℕ → ℕ) (n : ℕ) := ∏ i ∈ range n, run (x i) (k i)

lemma run_pos {x : ℕ} (h : 0 < x) (l : ℕ) : 0 < run x l :=
  Finset.prod_pos fun _ _ => by omega

lemma runProd_pos {k x : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, 0 < x i) :
    0 < runProd k x n := Finset.prod_pos fun i hi => run_pos (h i (mem_range.mp hi)) _

namespace Arrangement.Marking
variable {R : Arrangement P C} (M : R.Marking) (b : Bool)

lemma decode_site (hp : 0 < P) (a : ℕ) (x : R.Cell) {i : ℕ} (hi : i < room x)
    (hd : a*M.slope b x ∣ T) :
    IsSquare ((T*(a*M.slope b x)*(T/(a*M.slope b x)+start x+i)) *
      decode T a (M.e b x i)) := by
  let m := a*M.slope b x
  have he : T*m*(T/m + start x + i) = T*(T+a*M.entry b x i) := by
    rw [add_assoc, mul_assoc,Nat.mul_add,Nat.mul_div_cancel' hd]
    unfold entry m
    rw [mul_assoc a]
  rw [he]
  by_cases hz : 0 < start x+i
  · rw [e,ite_eq_right hz.ne',decode_one _ _ (M.support b hp x hi hz)]
    exact ⟨_,rfl⟩
  · have hh := Nat.eq_zero_of_not_pos hz
    rw [e,ite_eq_left hh,decode_zero,entry,hh,mul_zero,mul_zero,add_zero,mul_one]
    exact ⟨T,rfl⟩

lemma decode_run (hp : 0 < P) (hT : 0 < T) (a : ℕ) (x : R.Cell) {u l : ℕ}
    (hu : u+l ≤ room x) (hd : a*M.slope b x ∣ T) :
    IsSquare (((T*(a*M.slope b x))^l * run (T/(a*M.slope b x) + start x + u) l) *
      decode T a (window (M.e b x) u l)) := by
  let m := a*M.slope b x
  let f (j : ℕ) := T*m*(T/m + start x + u + j)
  have he : ∏ j ∈ range l, f j = (T*m)^l * run (T/m + start x + u) l := by
    simp [f,run,Finset.prod_mul_distrib]
  rw [←he]
  apply decode_total hT
  intro j hj
  have := mem_range.mp hj
  unfold f
  rw [Nat.add_assoc (T/m + start x)]
  exact M.decode_site b hp a x (by omega : u+j < room x) hd

lemma decode_piece (hp : 0 < P) (hT : 0 < T) (a : ℕ) (x : R.Cell) {k s : ℕ → ℕ} {n : ℕ}
    (hs : Fits k n (room x) s) (hd : a*M.slope b x ∣ T) :
    IsSquare (((T*(a*M.slope b x))^(initialSum k n) *
        runProd k (fun i => T/(a*M.slope b x) + start x + s i) n) *
      decode T a (mass (M.e b x) k s n)) := by
  let m := a*M.slope b x
  let f (i : ℕ) := (T*m)^(k i) * run (T/m + start x + s i) (k i)
  have he : ∏ i ∈ range n, f i = (T*m)^(initialSum k n) *
      runProd k (fun i => T/m + start x + s i) n := by
    simp only [f,initialSum,runProd,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  rw [←he]
  exact decode_total hT _ _ _ _ (fun i hi => M.decode_run b hp hT a x
    (hs.1 i (mem_range.mp hi)) hd)

end Arrangement.Marking

#print axioms Arrangement.Marking.decode_piece

end
end OrderedCells
