/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import Arrangement
import Mathlib.Combinatorics.Hall.Finite

/-! Distinct auxiliary denominators with a prescribed first free cell. -/

namespace OrderedCells

open Finset Submodule Module
open scoped Classical
noncomputable section

variable {P C d j : ℕ}

def tag (b : Bool) : ℕ := if b then 2 else 1

lemma tag_bounds (b : Bool) : 1 ≤ tag b ∧ tag b ≤ 2 := by cases b <;> decide

def pivot (P C d j : ℕ) (b : Bool) : ℕ := primary P d * (startPos P C j * tag b)

namespace Arrangement
variable (R : Arrangement P C)

abbrev Row := ↥(rows R.s)

def firstRow : R.Row := ⟨_,(rows R.s).min'_mem R.rows_nonempty⟩
def firstLevel (d : R.Row) := (active R.s d.val).max' (R.active_nonempty d.property)

lemma firstLevel_mem (d : R.Row) : R.firstLevel d ∈ active R.s d.val :=
  (active R.s d.val).max'_mem _

def options (d : R.Row) : Finset (ℕ × Bool) :=
  active R.s d.val ×ˢ (univ : Finset Bool)

def choices (d : R.Row) : Finset ℕ :=
  (R.options d).image fun t => pivot P C d.val t.1 t.2

lemma choices_mem {d : R.Row} {j : ℕ} (hj : j ∈ active R.s d.val) (b : Bool) :
    pivot P C d.val j b ∈ R.choices d :=
  mem_image.mpr ⟨(j,b),mem_product.mpr ⟨hj,mem_univ _⟩,rfl⟩

lemma tag_unique (hP : 0 < P) {d e : R.Row} {a b : Bool} (j : ℕ)
    (h : pivot P C d.val j a = pivot P C e.val j b) : d=e ∧ a=b := by
  have he : d.val * tag a = e.val * tag b := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hP (start_pos hP C j))
    unfold pivot primary at h
    convert h using 1 <;> ring
  have ha := tag_bounds a
  have hb := tag_bounds b
  obtain ⟨hd,ht⟩ := R.row_coeff_unique d.property e.property
    ⟨ha.1,by omega⟩ ⟨hb.1,by omega⟩ he
  refine ⟨Subtype.ext hd,?_⟩
  cases a <;> cases b <;> simp [tag] at *

lemma strict_hall (hP : 0 < P) (s : Finset R.Row) (hs : s.Nonempty) :
    s.card < (s.biUnion R.choices).card := by
  let code : (Σ _ : R.Row, ℕ × Bool) → ℕ × ℕ := fun x =>
    (pivot P C x.1.val x.2.1 x.2.2,x.2.1)
  have he : Function.Injective code := by
    rintro ⟨d,j,a⟩ ⟨e,k,b⟩ h
    obtain ⟨hp,hj⟩ := Prod.mk.inj h
    change j=k at hj
    subst k
    obtain ⟨rfl,rfl⟩ := R.tag_unique hP (d:=d) (e:=e) j (a:=a) (b:=b) hp
    rfl
  have hsub : (s.sigma R.options).image code ⊆
      (s.biUnion R.choices) ×ˢ range (budget P) := by
    intro x hx
    obtain ⟨⟨d,j,b⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨hd,hj⟩ := mem_sigma.mp h
    have hm : j ∈ active R.s d.val := (mem_product.mp hj).1
    exact mem_product.mpr ⟨mem_biUnion.mpr ⟨d,hd,R.choices_mem hm b⟩,
      mem_range.mpr (R.level_bound hm)⟩
  have hc := card_le_card hsub
  rw [card_image_of_injective _ he,card_product,card_range,card_sigma] at hc
  have hlt : ∑ _i ∈ s, budget P < ∑ i ∈ s, (R.options i).card := by
    apply sum_lt_sum_of_nonempty hs
    intro i _
    simpa [options,mul_comm] using R.size i.val i.property
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at hlt
  exact lt_of_mul_lt_mul_right (hlt.trans_le hc) (Nat.zero_le _)

def fixedPivot : ℕ := pivot P C R.firstRow.val (R.firstLevel R.firstRow) false

def restricted (d : R.Row) : Finset ℕ :=
  if d = R.firstRow then {R.fixedPivot} else R.choices d

lemma restricted_hall (hP : 0 < P) (s : Finset R.Row) :
    s.card ≤ (s.biUnion R.restricted).card := by
  by_cases hn : (s.erase R.firstRow).Nonempty
  · have hs : (s.erase R.firstRow).biUnion R.choices ⊆ s.biUnion R.restricted := by
      intro x hx
      obtain ⟨d,hd,hm⟩ := mem_biUnion.mp hx
      obtain ⟨h0,h1⟩ := mem_erase.mp hd
      exact mem_biUnion.mpr ⟨d,h1,by simpa [restricted,h0] using hm⟩
    have h1 := R.strict_hall hP (s.erase R.firstRow) hn
    have h2 := card_le_card hs
    have h3 := Finset.pred_card_le_card_erase (s := s) (a := R.firstRow)
    omega
  · have hh : ∀ d ∈ s, d = R.firstRow := by
      intro d hd
      exact by_contra fun h => hn ⟨d,mem_erase.mpr ⟨h,hd⟩⟩
    by_cases h : s.Nonempty
    · obtain ⟨d,hd⟩ := h
      have he : s = {R.firstRow} := by
        ext i
        rw [mem_singleton]
        exact ⟨hh i,fun hi => by rw [hi,← hh d hd]; exact hd⟩
      simp [he,restricted]
    · simp [not_nonempty_iff_eq_empty.mp h]

/-- Every primary row designates one retained cell and one distinct
auxiliary denominator. The first denominator marks its highest cell. -/
structure Marking where
  level : R.Row → ℕ
  side : R.Row → Bool
  kept : ∀ d, level d ∈ active R.s d.val
  unique : Function.Injective (fun d => pivot P C d.val (level d) (side d))
  first : level R.firstRow = R.firstLevel R.firstRow

theorem marking_exists (hP : 0 < P) : Nonempty R.Marking := by
  obtain ⟨f,hf,hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    R.restricted).mp (R.restricted_hall hP)
  have hx (d : R.Row) : ∃ j b, j ∈ active R.s d.val ∧
      pivot P C d.val j b = f d ∧ (d = R.firstRow → j = R.firstLevel R.firstRow) := by
    have hd := hm d
    by_cases he : d = R.firstRow
    · subst d
      have h := show f R.firstRow = R.fixedPivot by simpa [restricted] using hd
      exact ⟨_,false,R.firstLevel_mem _,h.symm,fun _ => rfl⟩
    · have h := show f d ∈ R.choices d by simpa [restricted,he] using hd
      obtain ⟨⟨j,b⟩,hj,hq⟩ := mem_image.mp h
      exact ⟨j,b,(mem_product.mp hj).1,hq,by simp [he]⟩
  choose j b h using hx
  refine ⟨⟨j,b,fun d => (h d).1,?_,(h R.firstRow).2.2 rfl⟩⟩
  intro d e hde
  exact hf ((h d).2.1.symm.trans (hde.trans (h e).2.1))

end Arrangement

#print axioms Arrangement.marking_exists

end
end OrderedCells
