/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import CellLabels

/-! A matching pair of arrangements can be chosen before the word.
The two signs share their active row/cell indices. -/

namespace OrderedCells

open Finset Submodule Module
open scoped Classical
noncomputable section

def budget (P : ℕ) := 16*((P+1)*(P+1))+2

def rows (s : Finset (ℕ × ℕ)) := s.image Prod.fst

def active (s : Finset (ℕ × ℕ)) (d : ℕ) :=
  (s.filter fun q => q.1=d).image Prod.snd

lemma active_iff {s : Finset (ℕ × ℕ)} {d j : ℕ} : j ∈ active s d ↔ (d,j) ∈ s := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,hb⟩ := mem_image.mp h
    obtain ⟨h0,ha⟩ := mem_filter.mp hab
    dsimp at ha hb
    rwa [←ha,←hb]
  · intro h
    exact mem_image.mpr ⟨(d,j),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

lemma active_card (s : Finset (ℕ × ℕ)) (d : ℕ) :
    (active s d).card = (s.filter fun q => q.1=d).card := by
  apply card_image_of_injOn
  rintro ⟨a,b⟩ ha ⟨c,e⟩ hc he
  have ha' := (mem_filter.mp ha).2
  have hc' := (mem_filter.mp hc).2
  exact Prod.ext (ha'.trans hc'.symm) he

structure Arrangement (P C : ℕ) where
  E : Finset ℕ
  s : Finset (ℕ × ℕ)
  nonempty : s.Nonempty
  pos : ∀ d ∈ rows s, 0 < d
  sep : Separated (rows s) (P+1)
  size : ∀ d ∈ rows s, budget P < 2*(active s d).card
  kmax : ∀ q ∈ s, q.2 < budget P
  support : ∀ q ∈ s, ∀ a, 1 ≤ a → a ≤ P+1 →
    ∀ x < width P C q.2, q.1*a*(startPos P C q.2 + x) ∈ E
  robust : ∀ b, rankBound (pairSet E P C b) s (totalV E P C b s)

variable {P C d j : ℕ}

theorem arrangements_exist (hP : 0 < P) (C : ℕ) : Nonempty (Arrangement P C) := by
  obtain ⟨D,E,hD,hpos,hsep,hsupp,hsz⟩ :=
    short_labels ((P+1)*startPos P C (budget P)) (P+1) (Nat.succ_pos P)
  let t := D ×ˢ range (budget P)
  have hrows : rows t ⊆ D := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp hq).1
  have hn := card_pos.mpr hD
  have hfee : (budget P+1)*(rows t).card +
      2*(finrank Two (Labels E)+finrank Two (Labels E)) < 2*t.card := by
    have hc : finrank Two (Labels E)=E.card := by
      rw [Module.finrank_fintype_fun_eq_card]
      simp
    rw [hc,show t.card=D.card*budget P by simp [t]]
    have hm := Nat.mul_le_mul_left (budget P+1) (card_le_card hrows)
    apply lt_of_le_of_lt (Nat.add_le_add_right hm _)
    unfold budget
    nlinarith
  obtain ⟨s,hst,hne,hb,hf,ht⟩ := simultaneous_selection
    (pairSet E P C false) (pairSet E P C true) Prod.fst (budget P+1) t hfee
  have hrs : rows s ⊆ D := (image_mono Prod.fst hst).trans hrows
  refine ⟨⟨E,s,hne,fun d hd => hpos d (hrs hd),
    fun d hd e he => hsep d (hrs hd) e (hrs he),?_,?_,?_,?_⟩⟩
  · intro d hd
    rw [active_card]
    exact hb d hd
  · intro q hq
    exact mem_range.mp (mem_product.mp (hst hq)).2
  · intro q hq a ha hmax x hx
    obtain ⟨hd,hj⟩ := mem_product.mp (hst hq)
    have h1 := before_cell P C (mem_range.mp hj)
    have h2 := start_pos hP C q.2
    rw [Nat.mul_assoc]
    exact hsupp _ hd _ (Nat.mul_pos ha (by omega)) (Nat.mul_le_mul hmax (by omega))
  · intro b
    cases b
    · exact hf
    · exact ht

namespace Arrangement

variable (R : Arrangement P C)

lemma rows_nonempty : (rows R.s).Nonempty := R.nonempty.image _

lemma has_row {q : ℕ × ℕ} (h : q ∈ R.s) : q.1 ∈ rows R.s := mem_image_of_mem _ h

lemma active_nonempty (hd : d ∈ rows R.s) : (active R.s d).Nonempty := by
  have := R.size d hd
  exact card_pos.mp (by omega)

lemma level_bound (hj : j ∈ active R.s d) : j < budget P :=
  R.kmax (d,j) (active_iff.mp hj)

lemma row_coeff_unique (hd : d ∈ rows R.s) {e : ℕ} (he : e ∈ rows R.s)
    {a b : ℕ} (ha : 1 ≤ a ∧ a ≤ P+1) (hb : 1 ≤ b ∧ b ≤ P+1) (h : d*a=e*b) :
    d=e ∧ a=b := by
  have hh := R.sep d hd e he a (mem_Icc.mpr ha) b (mem_Icc.mpr hb) h
  subst e
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (R.pos d hd) h⟩

lemma primary_ne_partner (hP : 2 ≤ P) (hd : d ∈ rows R.s)
    {e : ℕ} (he : e ∈ rows R.s) (b : Bool) : primary P d ≠ partner P b e := by
  intro h
  have hh := (R.row_coeff_unique hd he ⟨by omega,by omega⟩ (factor_range P b) h).2
  cases b <;> simp [factor] at hh
  omega

end Arrangement

#print axioms arrangements_exist

end
end OrderedCells
