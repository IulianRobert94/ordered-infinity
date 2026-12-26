/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import Sweep

/-! Interleaving. Every companion has a marked primary cell at a
smaller denominator, after all earlier companions of its own class. -/

namespace OrderedCells

open Finset Submodule Module
open scoped Classical
noncomputable section


open Arrangement Arrangement.Cell

variable {P C : ℕ}

namespace Sweep
variable (A : Sweep P C)

def first : A.Copy := ⟨0,A.O.nonempty⟩

def terminal (i : A.Copy) : Prop := i.val + 1 = A.O.N

def slot (i : A.Copy) (q : A.R.Pair) : A.Token := (i,main q)

def mate (i : A.Copy) (q : A.R.Pair) : A.Token := (i,other q)

def mark (i : A.Copy) (q : A.R.Pair) : A.Token := A.slot i (A.M.marked (A.R.rowOf q))

lemma mark_free (i : A.Copy) (q : A.R.Pair) : A.Free (A.mark i q) := A.M.free_marked _

lemma slot_den (i : A.Copy) (q : A.R.Pair) : A.den (A.slot i q) = A.den (A.mark i q) := rfl

lemma raw_mark (i : A.Copy) (q : A.R.Pair) :
    A.raw (A.mark i q) = A.O.x i.val * q.val.1 * P := (Nat.mul_assoc _ _ _).symm

lemma raw_mate (i : A.Copy) (q : A.R.Pair) :
    A.raw (A.mate i q) = A.O.x (i.val+1) * q.val.1 * P := by
  change A.O.x i.val * (q.val.1 * factor P (A.O.sign i.val)) = _
  rw [Nat.mul_right_comm (A.O.x (i.val+1)),A.O.step _ i.isLt]
  ring

lemma raw_monotone {t u : A.Token} (h : A.den t < A.den u) : A.raw t ≤ A.raw u :=
  le_of_not_gt (fun hh => (A.den_lt hh).not_ge h.le)

lemma raw_equal_later {t u : A.Token} (h : A.den t < A.den u) (he : A.raw t = A.raw u) :
    u.1.val < t.1.val := by
  rcases lt_trichotomy u.1.val t.1.val with hh | hh | hh
  · exact hh
  · apply (h.ne (A.den_same (Fin.ext hh.symm) _)).elim
    unfold raw at he
    rw [hh] at he
    exact Nat.eq_of_mul_eq_mul_left (A.O.pos _) he
  · exact ((A.den_tie he.symm hh).not_ge h.le).elim

lemma mate_no_overlap (i : A.Copy) (q t : A.R.Pair) :
    A.raw (A.mate i t) ≠ A.raw (A.mark i q) := by
  intro he
  have hh := Nat.eq_of_mul_eq_mul_left (A.O.pos i.val) he
  exact A.R.primary_ne_partner A.hp (A.R.has_row q.property) (A.R.has_row t.property)
    (A.side i) hh.symm

lemma next_mark (i : A.Copy) (q : A.R.Pair) (hi : ¬ A.terminal i) :
    ∃ p : A.Token, A.Free p ∧ A.den p < A.den (A.mate i q) ∧
      ∀ j t, A.den (A.mate j t) < A.den (A.mate i q) → A.den (A.mate j t) < A.den p := by
  have hn := i.isLt
  unfold terminal at hi
  let k : A.Copy := ⟨i.val+1,by omega⟩
  have he : A.raw (A.mark k q) = A.raw (A.mate i q) := by
    rw [A.raw_mark,A.raw_mate]
  refine ⟨A.mark k q,A.mark_free _ _,A.den_tie he (Nat.lt_succ_self _),?_⟩
  intro j t h
  rcases (A.raw_monotone h).lt_or_eq with hh|hh
  · exact A.den_lt (hh.trans_eq he.symm)
  have he' := hh.trans he.symm
  have hj : i.val < j.val := A.raw_equal_later h hh
  by_cases hjk : j = k
  · subst j
    exact (A.mate_no_overlap _ _ _ he').elim
  · have hh' : j.val ≠ i.val + 1 := fun e => hjk (Fin.ext e)
    exact A.den_tie he' (show i.val+1 < j.val by omega)

lemma last_mark (i : A.Copy) (q : A.R.Pair) (hi : A.terminal i) :
    ∃ p : A.Token, A.Free p ∧ A.den p < A.den (A.mate i q) ∧
      ∀ j t, A.terminal j → A.den (A.mate j t) < A.den (A.mate i q) →
        A.den (A.mate j t) < A.den p := by
  have hq := A.R.pos _ (A.R.has_row q.property)
  have hb : q.val.1 ≤ (rows A.R.s).max' A.R.rows_nonempty :=
    Finset.le_max' (rows A.R.s) _ (A.R.has_row q.property)
  unfold terminal at hi
  refine ⟨A.mark A.first q,A.mark_free _ _,A.den_lt ?_,?_⟩
  · rw [A.raw_mark,A.raw_mate,hi]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right A.O.rise hq) A.pp
  · intro j t hj h
    unfold terminal at hj
    have hij : j = i := Fin.ext (by omega)
    subst j
    have hlt : t.val.1 < q.val.1 := by
      change A.coef i * (t.val.1 * factor P (A.side i)) <
        A.coef i * (q.val.1 * factor P (A.side i)) at h
      exact lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_left h (Nat.zero_le _)) (Nat.zero_le _)
    apply A.den_lt
    rw [A.raw_mate,A.raw_mark,hi]
    exact Nat.mul_lt_mul_of_pos_right (A.O.earlier hlt (by omega)) A.pp

theorem companion_mark (i : A.Copy) (q : A.R.Pair) :
    ∃ p : A.Token, A.Free p ∧ A.den p < A.den (A.mate i q) ∧
      ∀ j t, (A.terminal j ↔ A.terminal i) → A.den (A.mate j t) < A.den (A.mate i q) →
        A.den (A.mate j t) < A.den p := by
  by_cases hi : A.terminal i
  · obtain ⟨p,hf,hd,hm⟩ := A.last_mark i q hi
    exact ⟨p,hf,hd,fun j t he => hm j t (he.mpr hi)⟩
  · obtain ⟨p,hf,hd,hm⟩ := A.next_mark i q hi
    exact ⟨p,hf,hd,fun j t _ => hm j t⟩

end Sweep

#print axioms Sweep.companion_mark

end
end OrderedCells
