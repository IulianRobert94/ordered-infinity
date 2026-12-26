/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import Interleave

/-! Any stretch without a free cell injects into four copies of the
level set. This bounds all gaps, including the final one. -/

namespace OrderedCells

open Finset Submodule Module
open scoped Classical
noncomputable section


open Arrangement Arrangement.Cell

variable {P C : ℕ}

namespace Sweep
variable (A : Sweep P C)

lemma leading_primary (i : A.Copy) (q : A.R.Pair) :
    ∃ p : A.Token, A.Free p ∧ A.index p ≤ A.index (A.slot i q) := by
  let d := A.R.firstRow
  let s := A.M.marked d
  refine ⟨A.slot i s,A.M.free_marked d,?_⟩
  have hd : d.val ≤ q.val.1 :=
    Finset.min'_le (rows A.R.s) _ (A.R.has_row q.property)
  rcases hd.lt_or_eq with h|h
  · exact (A.lt_of_den (t:=A.slot i s) (u:=A.slot i q) (Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_right h A.pp) (A.coef_pos i))).le
  have hh : q.val.2 ∈ active A.R.s d.val := by
    rw [h,active_iff]
    exact q.property
  have he : s.val.2 = A.R.firstLevel d := A.M.first
  have hj : q.val.2 ≤ s.val.2 := he.symm ▸ (active A.R.s d.val).le_max' _ hh
  rcases hj.lt_or_eq with ht|ht
  · have hb : A.den (A.slot i s) = A.den (A.slot i q) :=
      A.den_same rfl (congrArg (primary P) h)
    exact (A.index_lt.mpr (.inr ⟨hb,start_strict A.pp C ht⟩)).le
  · have hq : s = q := Subtype.ext (Prod.ext h ht.symm)
    exact (congrArg (fun x => A.index (A.slot i x)) hq).le

lemma leading_free {x : A.Token} (hx : (A.index x).val = 0) : A.Free x := by
  have he : ∀ p : A.Token, A.index p ≤ A.index x → p = x := by
    intro p hp
    exact A.index.injective (Fin.ext (Nat.eq_zero_of_le_zero ((show (A.index p).val ≤ (A.index x).val from hp).trans_eq hx) |>.trans hx.symm))
  rcases x with ⟨i,(q|q)|d⟩
  · obtain ⟨p,hp,hl⟩ := A.leading_primary i q
    exact he _ hl ▸ hp
  · obtain ⟨p,hp,hl,_⟩ := A.companion_mark i q
    exact he _ (A.lt_of_den hl).le ▸ hp
  · trivial

def code (x : A.Token) : (Bool × Bool) × Fin (budget P) :=
  match x with
  | (i,.inl (.inl q)) =>
    ((false,decide (A.index (A.slot i q) < A.index (A.mark i q))),
      ⟨q.val.2,A.R.kmax _ q.property⟩)
  | (i,.inl (.inr q)) =>
    ((true,decide (A.terminal i)),⟨q.val.2,A.R.kmax _ q.property⟩)
  | (_,.inr _) => ((false,false),⟨0,by unfold budget; omega⟩)

lemma level_gap {t u : A.Token} (h : A.index t < A.index u) (hs : start t.2 = start u.2) :
    A.den t < A.den u := (A.index_lt.mp h).resolve_right (fun k => k.2.ne hs.symm)

lemma between_same {t u : A.Token} (h : A.index t < A.index u)
    (ht : ¬ A.Free t) (hu : ¬ A.Free u) (hc : A.code t = A.code u) :
    ∃ p : A.Token, A.Free p ∧ A.index t < A.index p ∧ A.index p < A.index u := by
  rcases t with ⟨i,(q|q)|d⟩ <;> rcases u with ⟨j,(r|r)|e⟩
  all_goals try exact (ht (show A.Free (_,extra _) from trivial)).elim
  all_goals try exact (hu (show A.Free (_,extra _) from trivial)).elim
  all_goals simp only [code,Prod.mk.injEq,decide_eq_decide,Fin.mk.injEq,
    Bool.false_eq_true,Bool.true_eq_false,false_and,true_and] at hc
  · have hden : A.den (A.slot i q) < A.den (A.slot j r) :=
      A.level_gap h (congrArg (startPos P C) hc.2)
    by_cases hn : A.index (A.slot i q) < A.index (A.mark i q)
    · exact ⟨_,A.mark_free i q,hn,A.lt_of_den hden⟩
    · have hne : A.index (A.slot j r) ≠ A.index (A.mark j r) := by
        intro he
        apply hu
        change A.Free (A.slot j r)
        rw [A.index.injective he]
        exact A.mark_free j r
      exact ⟨_,A.mark_free j r,A.lt_of_den hden,
        lt_of_le_of_ne (le_of_not_gt (fun h => hn (hc.1.mpr h))) hne.symm⟩
  · have hden : A.den (A.mate i q) < A.den (A.mate j r) :=
      A.level_gap h (congrArg (startPos P C) hc.2)
    obtain ⟨p,hp,hl,hr⟩ := A.companion_mark j r
    exact ⟨p,hp,A.lt_of_den (hr _ _ hc.1 hden),A.lt_of_den hl⟩


lemma J_pos : 0 < A.J := (A.index (A.first, extra A.R.firstRow)).isLt.bot_lt

def atPos (i : ℕ) : A.Token :=
  A.index.symm (if h : i < A.J then ⟨i,h⟩ else ⟨0,A.J_pos⟩)

def allowed (i : ℕ) := A.Free (A.atPos i)

lemma index_atPos {i : ℕ} (hi : i < A.J) : (A.index (A.atPos i)).val = i := by
  simp [atPos,hi]

lemma atPos_index (t : A.Token) : A.atPos (A.index t).val = t := by
  simp [atPos,(A.index t).isLt]

lemma first_allowed : A.allowed 0 := A.leading_free (A.index_atPos A.J_pos)

theorem gap_bound {a b : ℕ} (hb : b ≤ A.J)
    (h : ∀ i, a ≤ i → i < b → ¬ A.allowed i) : b-a ≤ 4 * budget P := by
  let f (i : ℕ) := A.code (A.atPos i)
  have he {i j : ℕ} (hi : i ∈ Ico a b) (hj : j ∈ Ico a b) (hij : i < j)
      (hf : f i = f j) : False := by
    obtain ⟨hi0,hi1⟩ := mem_Ico.mp hi
    obtain ⟨hj0,hj1⟩ := mem_Ico.mp hj
    have xi := A.index_atPos (hi1.trans_le hb)
    have xj := A.index_atPos (hj1.trans_le hb)
    have hlt : A.index (A.atPos i) < A.index (A.atPos j) :=
      Fin.lt_def.mpr (by omega)
    obtain ⟨p,hp,hl,hr⟩ := A.between_same hlt (h _ hi0 hi1) (h _ hj0 hj1) hf
    rw [Fin.lt_def,xi] at hl
    rw [Fin.lt_def,xj] at hr
    apply h (A.index p).val (by omega) (by omega)
    simpa [allowed,A.atPos_index] using hp
  have hh : Set.InjOn f (↑(Ico a b) : Set ℕ) := by
    intro i hi j hj hf
    rcases lt_trichotomy i j with ht|ht|ht
    · exact (he hi hj ht hf).elim
    · exact ht
    · exact (he hj hi ht hf.symm).elim
  have hc := Finset.card_le_univ ((Ico a b).image f)
  rw [card_image_of_injOn hh,Nat.card_Ico] at hc
  simpa [Fintype.card_prod] using hc

end Sweep

#print axioms Sweep.gap_bound

end
end OrderedCells
