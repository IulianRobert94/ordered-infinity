/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import DecodePiece

/-! The Pell shift and the assignment of exceptional labels can be
chosen after all word lengths have been fixed. -/

namespace OrderedCells

open Finset Submodule Module
open scoped Classical
noncomputable section


open Arrangement Arrangement.Cell

variable {L P C T D : ℕ}

namespace Sweep
variable (A : Sweep P C)

abbrev Parts (L : ℕ) := ∀ t : A.Token, Piece L P C (A.Free t)

def anchor (T : ℕ) (t : A.Token) := T / A.den t + start t.2

def product (d : A.Parts L) (T : ℕ) (s : A.Token → ℕ → ℕ) :=
  ∏ t, runProd (d t).k (fun i => A.anchor T t + s t i) (d t).n

def exponent (d : A.Parts L) (t : A.Token) := initialSum (d t).k (d t).n

def size (d : A.Parts L) := ∑ t, A.exponent d t

def clearing (d : A.Parts L) := ∏ t, (A.den t)^(A.exponent d t)

lemma clearing_pos (d : A.Parts L) : 0 < A.clearing d :=
  Finset.prod_pos fun t _ => pow_pos (A.den_pos t) _

def prescribed (α : A.Copy → A.R.Row → Two) (i : A.Copy) :=
  A.M.target (A.side i) (α i)

def except (T : ℕ) (α : A.Copy → A.R.Row → Two) :=
  ∏ i, decode T (A.coef i) (A.prescribed α i)

lemma except_pos (hT : 0 < T) (α : A.Copy → A.R.Row → Two) : 0 < A.except T α :=
  Finset.prod_pos fun _ _ => decode_pos hT _ _

lemma except_zero (T : ℕ) : A.except T 0 = 1 := by
  simp [except,prescribed,Marking.target]

def firstOnly (i : A.Copy) (u : A.R.Row) : Two :=
  if i=A.first ∧ u=A.R.firstRow then 1 else 0

lemma except_single : ∃ q, 0 < q ∧ ∀ T, A.except T A.firstOnly = T*(T+q) := by
  obtain ⟨z,hz,hp,he⟩ :=
    A.R.tagVec_support A.pp (A.side A.first) (A.M.marked A.R.firstRow)
  refine ⟨A.coef A.first*z,Nat.mul_pos (A.coef_pos _) hp,?_⟩
  intro T
  rw [except,Finset.prod_eq_single A.first]
  · have hh : A.prescribed A.firstOnly A.first = label A.R.E z := by
      rw [prescribed,Marking.target,Finset.sum_eq_single A.R.firstRow]
      · simp [firstOnly,he]
      · intro u _ hu
        simp [firstOnly,hu]
      · simp
    rw [hh,decode_one _ _ hz]
  · intro j _ hj
    simp [prescribed,Marking.target,firstOnly,hj]
  · simp

lemma collect (hL : 0 < L) (hd : ∀ a, 1 ≤ a → a ≤ L → a ∣ P) (d : A.Parts L)
    (hT : 0 < T) (hdiv : ∀ t, A.den t ∣ T) (α : A.Copy → A.R.Row → Two) :
    ∃ s : A.Token → ℕ → ℕ, (∀ t, Fits (d t).k (d t).n (room t.2) (s t)) ∧
      IsSquare (A.product d T s * (A.clearing d*T^(A.size d)*A.except T α)) := by
  let chunk (i : A.Copy) : A.M.Parts L := fun x => d (i,x)
  choose s hs htarget using (fun i => A.M.realize (A.side i) (chunk i) (α i) A.pp hL hd)
  let f (t : A.Token) := runProd (d t).k (fun j => A.anchor T t + s t.1 t.2 j) (d t).n
  let g (t : A.Token) := mass (A.M.e (A.side t.1) t.2) (d t).k (s t.1 t.2) (d t).n
  let h (t : A.Token) := (T*A.den t)^(A.exponent d t) * f t
  have hc (i : A.Copy) : IsSquare ((∏ x, h (i,x)) * decode T (A.coef i) (A.prescribed α i)) := by
    have hu : ∑ x, g (i,x) = A.prescribed α i := htarget i
    rw [←hu]
    apply decode_total hT
    intro x _
    exact A.M.decode_piece (A.side i) A.pp hT (A.coef i) x (hs i x) (hdiv (i,x))
  have hsquare : IsSquare ((∏ t, h t) * A.except T α) := by
    rw [Fintype.prod_prod_type,except,←prod_mul_distrib]
    exact all_square _ _ (fun i _ => hc i)
  refine ⟨fun t => s t.1 t.2,fun t => hs _ _,?_⟩
  have hprod : ∏ t, h t = T^(A.size d)*A.clearing d*(∏ t, f t) := by
    simp only [h,size,clearing,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum]
  rw [hprod] at hsquare
  change IsSquare ((∏ t, f t)*_)
  convert hsquare using 1
  ring

end Sweep

#print axioms Sweep.collect

end
end OrderedCells
