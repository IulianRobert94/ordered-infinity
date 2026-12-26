/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import Place

/-! Gluing all the pieces back to the original word. -/

namespace OrderedCells

open Finset Submodule Module
open scoped Classical
noncomputable section


open Arrangement Arrangement.Cell

variable {L P C r D H : ℕ} {k : ℕ → ℕ} {A : Sweep P C}

namespace Sweep.Division
variable (d : A.Division L r k)

abbrev Index := Fin d.initial ⊕ ((t : A.Token) × Fin (d.data t).n)

def pos : d.Index → ℕ
  | .inl i => i.val
  | .inr ⟨t,i⟩ => d.origin t + i.val

lemma initial_le : d.initial ≤ r := (Nat.le_add_right _ _).trans d.total.le

lemma inside (z : d.Index) : d.pos z < r := by
  rcases z with i|⟨t,i⟩
  · exact i.isLt.trans_le d.initial_le
  · exact (Nat.add_lt_add_left i.isLt _).trans_le (d.cap t)

lemma separate {t u : A.Token} (h : A.index t < A.index u) (i : Fin (d.data t).n)
    (j : Fin (d.data u).n) : d.pos (.inr ⟨u,j⟩) < d.pos (.inr ⟨t,i⟩) := by
  have hh := d.order t u h
  have hj := j.isLt
  simp only [pos]
  omega

lemma earlier (i : Fin d.initial) (t : A.Token) (j : Fin (d.data t).n) :
    d.pos (.inl i) < d.pos (.inr ⟨t,j⟩) :=
  i.isLt.trans_le ((d.pre t).trans (Nat.le_add_right _ _))

lemma pos_inj : Function.Injective d.pos := by
  rintro (i|⟨t,i⟩) (j|⟨u,j⟩) he
  · exact congrArg Sum.inl (Fin.ext he)
  · exact ((d.earlier i u j).ne he).elim
  · exact ((d.earlier j t i).ne he.symm).elim
  · rcases lt_trichotomy (A.index t) (A.index u) with h|h|h
    · exact ((d.separate h i j).ne he.symm).elim
    · obtain rfl := A.index.injective h
      have hh : i = j := Fin.ext (Nat.add_left_cancel he)
      rw [hh]
    · exact ((d.separate h j i).ne he).elim

lemma index_card : Fintype.card d.Index = Fintype.card (Fin r) := by
  simp only [Index,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,d.total]


def shuffle : d.Index ≃ Fin r := Equiv.ofBijective (fun z => ⟨d.pos z,d.inside z⟩)
  ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => d.pos_inj (congrArg Fin.val h),d.index_card⟩)

def head (k : ℕ → ℕ) (H i : ℕ) := H+1+initialSum k i

def payment (D H : ℕ) := D * runProd k (head k H) d.initial

lemma pay_pos (hD : 0 < D) (H : ℕ) : 0 < d.payment D H :=
  Nat.mul_pos hD (runProd_pos (fun i _ => by unfold head; omega))

variable (p : A.Placement d.data (head k H d.initial) (d.payment D H))

def put : d.Index → ℕ
  | .inl i => head k H i.val
  | .inr ⟨t,i⟩ => p.x t i.val

lemma put_lo (z : d.Index) : H < d.put p z := by
  rcases z with i|⟨t,i⟩
  · simp only [put,head]; omega
  · exact lt_trans (show H < head k H d.initial by unfold head; omega)
      (p.lo t _ i.isLt)

lemma put_order (z w : d.Index) (h : d.pos z < d.pos w) :
    d.put p z + k (d.pos z) ≤ d.put p w := by
  rcases z with i|⟨t,i⟩ <;> rcases w with j|⟨u,j⟩
  · have := initialSum_gap k (show i.val < j.val from h)
    simp only [put,head,pos]
    omega
  · have h1 := initialSum_gap k i.isLt
    have h2 := p.lo u _ j.isLt
    unfold head at h2
    simp only [put,head,pos]
    omega
  · exact ((d.earlier j t i).not_ge h.le).elim
  · simp only [put,pos,←d.letter]
    rcases lt_trichotomy (A.index t) (A.index u) with hh|hh|hh
    · exact ((d.separate hh i j).not_ge h.le).elim
    · obtain rfl := A.index.injective hh
      exact p.within t i.val j.val (Nat.lt_of_add_lt_add_left h) j.isLt
    · exact p.across u t hh _ _ j.isLt i.isLt

lemma put_square : IsSquare (D * ∏ z, run (d.put p z) (k (d.pos z))) := by
  rw [Fintype.prod_sum_type,Fintype.prod_sigma,←Nat.mul_assoc]
  have h1 : ∏ i : Fin d.initial, run (d.put p (.inl i)) (k (d.pos (.inl i))) =
      runProd k (head k H) d.initial :=
    Fin.prod_univ_eq_prod_range (fun i => run (head k H i) (k i)) _
  have h2 (t : A.Token) :
      ∏ j : Fin (d.data t).n, run (d.put p (.inr ⟨t,j⟩)) (k (d.pos (.inr ⟨t,j⟩))) =
      runProd (d.data t).k (p.x t) (d.data t).n := by
    simp only [put,pos,←d.letter]
    exact Fin.prod_univ_eq_prod_range (fun j => run (p.x t j) ((d.data t).k j)) _
  simp_rw [h1,h2]
  exact p.square

include d in
theorem glued (hL : 0 < L) (hd : ∀ a, 1 ≤ a → a ≤ L → a ∣ P)
    (hD : 0 < D) (H : ℕ) :
    ∃ x : Fin r → ℕ, (∀ i, H < x i) ∧ (∀ i j, i < j → x i + k i.val ≤ x j) ∧
      IsSquare (D * ∏ i : Fin r, run (x i) (k i.val)) := by
  obtain ⟨p⟩ := A.place hL hd d.data (d.pay_pos hD H) (head k H d.initial)
  have he (i : Fin r) : d.pos (d.shuffle.symm i) = i.val :=
    congrArg Fin.val (d.shuffle.apply_symm_apply i)
  refine ⟨fun i => d.put p (d.shuffle.symm i),fun _ => d.put_lo p _,?_,?_⟩
  · intro i j hij
    have hh := d.put_order p (d.shuffle.symm i) (d.shuffle.symm j)
      (by rw [he,he]; exact hij)
    rwa [he] at hh
  · rw [←d.shuffle.prod_comp]
    simp only [Equiv.symm_apply_apply]
    exact d.put_square p

end Sweep.Division

#print axioms Sweep.Division.glued

end
end OrderedCells
