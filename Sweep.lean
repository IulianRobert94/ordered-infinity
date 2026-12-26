/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import Cells
import Mathlib.Data.Finset.Sort

/-! The finite order of all cells in the sweep from right to left. -/

namespace OrderedCells

open Finset Submodule Module
open scoped Classical
noncomputable section


open Arrangement Arrangement.Cell

structure Sweep (P C : ℕ) where
  hp : 2 ≤ P
  R : Arrangement P C
  M : R.Marking
  O : Orbit P ((rows R.s).max' R.rows_nonempty)

variable {P C : ℕ}

namespace Sweep
variable (A : Sweep P C)

theorem exists_sweep (hp : 2 ≤ P) (C : ℕ) : Nonempty (Sweep P C) := by
  obtain ⟨R⟩ := arrangements_exist (show 0<P by omega) C
  obtain ⟨M⟩ := R.marking_exists (by omega)
  obtain ⟨O⟩ := orbit_exists hp (R.pos _ ((rows R.s).max'_mem R.rows_nonempty))
  exact ⟨⟨hp,R,M,O⟩⟩

abbrev Copy := Fin A.O.N
abbrev Token := A.Copy × A.R.Cell

def side (i : A.Copy) := A.O.sign i.val

def base (t : A.Token) := A.M.slope (A.side t.1) t.2

def raw (t : A.Token) := A.O.x t.1.val * A.base t

def margin : ℕ := A.O.N + 1 + univ.sup (fun t : A.Token => t.1.val*A.raw t)

def coef (i : A.Copy) := A.O.scale A.margin i.val

def den (t : A.Token) := A.coef t.1 * A.base t

def Free (t : A.Token) := A.M.Free t.2

include A in
lemma pp : 0 < P := lt_of_lt_of_le (by decide : 0 < 2) A.hp

lemma margin_gt (i : A.Copy) : i.val < A.margin := by
  have := i.isLt
  unfold margin
  omega

lemma base_pos (t : A.Token) : 0 < A.base t := A.M.slope_pos A.pp _ _

lemma coef_pos (i : A.Copy) : 0 < A.coef i :=
  Nat.mul_pos (A.O.pos _) (Nat.sub_pos_of_lt (A.margin_gt i))

lemma den_pos (t : A.Token) : 0 < A.den t := Nat.mul_pos (A.coef_pos _) (A.base_pos _)

lemma den_lt {t u : A.Token} (h : A.raw t < A.raw u) : A.den t < A.den u := by
  apply A.O.preserve _ _ _ _ _ _ h
  have hh : u.1.val * A.raw u ≤ univ.sup (fun t : A.Token => t.1.val*A.raw t) :=
    Finset.le_sup (f := fun t : A.Token => t.1.val*A.raw t) (mem_univ u)
  unfold margin
  exact lt_of_le_of_lt hh (by omega)

lemma den_tie {t u : A.Token} (h : A.raw t = A.raw u) (hi : u.1.val < t.1.val) :
    A.den t < A.den u :=
  A.O.break_tie _ _ _ _ _ (A.margin_gt _) h (A.base_pos u) hi

lemma den_eq {t u : A.Token} (h : A.den t = A.den u) :
    t.1 = u.1 ∧ A.base t = A.base u := by
  have he : A.raw t = A.raw u :=
    le_antisymm (not_lt.mp fun ht => (A.den_lt ht).ne h.symm)
      (not_lt.mp fun ht => (A.den_lt ht).ne h)
  have hi : t.1 = u.1 := Fin.ext
    (le_antisymm (not_lt.mp fun ht => (A.den_tie he ht).ne h)
      (not_lt.mp fun ht => (A.den_tie he.symm ht).ne h.symm))
  unfold den at h
  rw [hi] at h
  exact ⟨hi,Nat.eq_of_mul_eq_mul_left (A.coef_pos _) h⟩

lemma den_same {t u : A.Token} (hi : t.1 = u.1) (he : A.base t = A.base u) :
    A.den t = A.den u := by rw [den,den,hi,he]

lemma separated {t u : A.Token} (he : A.den t = A.den u)
    (hne : t ≠ u) (hs : start u.2 ≤ start t.2) : start u.2 + room u.2 ≤ start t.2 := by
  obtain ⟨hi,hb⟩ := A.den_eq he
  unfold base at hb
  rw [hi] at hb
  exact A.M.separated A.hp _ hb (fun h => hne (Prod.ext hi h)) hs


def key (t : A.Token) : ℕ ×ₗ ℕᵒᵈ := toLex (A.den t,OrderDual.toDual (start t.2))

lemma key_inj : Function.Injective A.key := by
  intro t u he
  obtain ⟨hd,hs⟩ := Prod.mk.inj (congrArg ofLex he)
  have he' : start t.2 = start u.2 := hs
  by_contra hn
  have hh := A.separated hd hn he'.symm.le
  have hp := room_pos A.pp u.2
  omega

def J : ℕ := Fintype.card A.Token

def sortKey {α : Type*} [Fintype α] (f : α → ℕ ×ₗ ℕᵒᵈ) (hf : Function.Injective f) :
    α ≃ Fin (Fintype.card α) :=
  letI : LinearOrder α := LinearOrder.lift' f hf
  (Fintype.orderIsoFinOfCardEq α rfl).symm.toEquiv

lemma sortKey_lt {α : Type*} [Fintype α] (f : α → ℕ ×ₗ ℕᵒᵈ) (hf : Function.Injective f)
    (t u : α) : sortKey f hf t < sortKey f hf u ↔ f t < f u := by
  let : LinearOrder α := LinearOrder.lift' f hf
  exact (Fintype.orderIsoFinOfCardEq α rfl).symm.lt_iff_lt

def index : A.Token ≃ Fin A.J := sortKey A.key A.key_inj

lemma index_lt {t u : A.Token} : A.index t < A.index u ↔
    A.den t < A.den u ∨ A.den t = A.den u ∧ start u.2 < start t.2 := by
  apply (sortKey_lt A.key A.key_inj t u).trans
  exact Prod.Lex.toLex_lt_toLex

lemma lt_of_den {t u : A.Token} (h : A.den t < A.den u) : A.index t < A.index u :=
  A.index_lt.mpr (.inl h)

lemma den_le {t u : A.Token} (h : A.index t < A.index u) : A.den t ≤ A.den u :=
  (A.index_lt.mp h).elim le_of_lt (fun hh => hh.1.le)

lemma gap_of_index {t u : A.Token} (h : A.index t < A.index u) :
    A.den t < A.den u ∨ A.den t = A.den u ∧ start u.2 + room u.2 ≤ start t.2 := by
  rcases A.index_lt.mp h with hh|⟨he,hs⟩
  · exact .inl hh
  · exact .inr ⟨he,A.separated he (fun he' => h.ne (by rw [he'])) hs.le⟩

end Sweep

#print axioms Sweep.gap_of_index

end
end OrderedCells
