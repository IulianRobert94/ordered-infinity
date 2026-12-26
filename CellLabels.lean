/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import LocalSpan
import ShortLabels

/-! Primary and companion rows identify all residue classes in each
retained primary cell. The two companion factors used here are P+1
and 1, each congruent to 1 modulo P. -/

namespace OrderedCells

open Finset Submodule Module
open scoped Classical
noncomputable section

variable {P C d j l z : ℕ}

def cellFactor (P C : ℕ) := 4*(C+P+1)
def startPos (P C j : ℕ) :=
  P*(cellSize C P + P + C + 1)*(cellFactor P C + 1)^j
def width (P C j : ℕ) := cellFactor P C * startPos P C j
def primary (P d : ℕ) := d*P
def factor (P : ℕ) (b : Bool) := if b then P+1 else 1
def partner (P : ℕ) (b : Bool) (d : ℕ) := d*factor P b

lemma start_bound (hP : 0 < P) (C j : ℕ) :
    cellSize C P + P + C + 1 ≤ startPos P C j := by
  unfold startPos
  exact (Nat.le_mul_of_pos_left _ hP).trans (Nat.le_mul_of_pos_right _ (by positivity))

lemma start_pos (hP : 0 < P) (C j : ℕ) : 0 < startPos P C j := by
  have := start_bound hP C j
  omega

lemma width_bound (hP : 0 < P) (C j : ℕ) :
    cellSize C P ≤ width P C j := by
  have := start_bound hP C j
  exact le_trans (show cellSize C P ≤ startPos P C j by omega)
    (Nat.le_mul_of_pos_left _ (by unfold cellFactor; positivity))

lemma start_step (P C j : ℕ) :
    startPos P C (j+1) = startPos P C j + width P C j := by
  unfold width startPos
  rw [pow_succ]
  ring

lemma start_mono (P C : ℕ) : Monotone (startPos P C) := by
  exact monotone_nat_of_le_succ (by intro i; rw [start_step]; omega)

lemma before_cell (P C : ℕ) (h : j < l) :
    startPos P C j + width P C j ≤ startPos P C l := by
  rw [←start_step]
  exact start_mono P C h

lemma start_strict (hP : 0 < P) (C : ℕ) : StrictMono (startPos P C) := by
  intro i j hij
  have h := before_cell P C hij
  have hp := start_pos hP C i
  have hw : 0 < width P C i := by unfold width cellFactor; positivity
  omega

lemma width_large (P C j : ℕ) :
    (2*C+2*P+3)*startPos P C j ≤ width P C j :=
  Nat.mul_le_mul_right _ (by unfold cellFactor; omega)

lemma factor_range (P : ℕ) (b : Bool) : 1 ≤ factor P b ∧ factor P b ≤ P+1 := by
  cases b <;> simp [factor]

abbrev Labels (E : Finset ℕ) := (↥E → Two)

def label (E : Finset ℕ) (q : ℕ) : Labels E :=
  fun i => if q=i.val then 1 else 0

def weights (E : Finset ℕ) (P C j a i : ℕ) : Labels E :=
  label E (a*(startPos P C j + i))

def cellV (E : Finset ℕ) (P C j a : ℕ) : Submodule Two (Labels E) :=
  periodSpace (weights E P C j a) P (width P C j)

def pairV (E : Finset ℕ) (P C : ℕ) (b : Bool) (q : ℕ × ℕ) : Submodule Two (Labels E) :=
  cellV E P C q.2 (primary P q.1) ⊔ cellV E P C q.2 (partner P b q.1)

def pairSet (E : Finset ℕ) (P C : ℕ) (b : Bool) (q : ℕ × ℕ) : Set (Labels E) :=
  pairV E P C b q

def totalV (E : Finset ℕ) (P C : ℕ) (b : Bool) (s : Finset (ℕ × ℕ)) :=
  combined Two (pairSet E P C b) s

variable {E : Finset ℕ} {s : Finset (ℕ × ℕ)} {b : Bool}

lemma pair_le (h : (d,j) ∈ s) :
    pairV E P C b (d,j) ≤ totalV E P C b s :=
  combined_le.mp (le_refl (totalV E P C b s)) _ h

lemma primary_le (h : (d,j) ∈ s) :
    cellV E P C j (primary P d) ≤ totalV E P C b s :=
  le_trans le_sup_left (pair_le h)

lemma partner_le (h : (d,j) ∈ s) :
    cellV E P C j (partner P b d) ≤ totalV E P C b s :=
  le_trans le_sup_right (pair_le h)

lemma residue_move {V : Type*} [AddCommGroup V] [Module Two V]
    (f : ℕ → V) {x t W : ℕ} (h : x+t*P < W) :
    f (x+t*P) - f x ∈ periodSpace f P W := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul,←add_assoc] at h ⊢
    simpa using add_mem (delta_in f h) (ih (by omega))

lemma common_residue {V : Type*} [AddCommGroup V] [Module Two V]
    (f : ℕ → V) {x y W : ℕ} (hx : x < W) (hy : y < W) (he : x%P=y%P) :
    f x - f y ∈ periodSpace f P W := by
  have h1 (z : ℕ) (hz : z < W) : f z - f (z%P) ∈ periodSpace f P W := by
    have hm : z%P+(z/P)*P=z := by rw [Nat.mul_comm,Nat.mod_add_div]
    simpa only [hm] using residue_move f (show z%P+(z/P)*P<W by omega)
  have hy' := h1 _ hy
  rw [←he] at hy'
  simpa using sub_mem (h1 _ hx) hy'

lemma matching_offset (hP : 0 < P) (C j z : ℕ) (b : Bool) :
    ∃ a c : ℕ, a < width P C j ∧ c < width P C j ∧
      a%P=z%P ∧ c%P=0 ∧
      P*(startPos P C j+a)=factor P b*(startPos P C j+c) := by
  let A := startPos P C j
  let r := z%P
  let y := A+r
  have ha : P ≤ A := by have := start_bound hP C j; unfold A; omega
  have hr : r < P := Nat.mod_lt _ hP
  have hy : y ≤ 2*A := by unfold y; omega
  have hup : (P+1)*y < A + width P C j := by
    have h1 := Nat.mul_le_mul_left (P+1) hy
    have h2 := width_large P C j
    unfold A at *
    nlinarith
  have hdiv : A%P=0 := by
    unfold A startPos
    rw [Nat.mul_assoc,Nat.mul_mod_right]
  refine ⟨r + (if b then P*y else 0), P*y-A,?_,?_,?_,?_,?_⟩
  · have h : r+P*y < width P C j := by unfold y at *; nlinarith
    split <;> omega
  · have h0 : A ≤ P*y := le_trans (show A ≤ y by unfold y; omega)
      (Nat.le_mul_of_pos_left _ hP)
    have h1 : P*y ≤ (P+1)*y := Nat.mul_le_mul_right _ (by omega)
    omega
  · cases b <;> simp [r,Nat.add_mul_mod_self_left]
  · have h1 : A ≤ P*y := le_trans (show A ≤ y by unfold y; omega)
      (Nat.le_mul_of_pos_left _ hP)
    have h2 : (A+(P*y-A))%P=0 := by rw [Nat.add_sub_of_le h1,Nat.mul_mod_right]
    rw [Nat.add_mod,hdiv,zero_add,Nat.mod_mod] at h2
    exact h2
  · have h1 : A ≤ P*y := le_trans (show A ≤ y by unfold y; omega)
      (Nat.le_mul_of_pos_left _ hP)
    change P*(A+_) = factor P b*(A+(P*y-A))
    rw [Nat.add_sub_of_le h1]
    cases b <;> simp [factor,y]
    ring

lemma paired_zero (hP : 0 < P) (h : (d,j) ∈ s) (hz : z < width P C j) :
    weights E P C j (primary P d) z - weights E P C j (partner P b d) 0 ∈ totalV E P C b s := by
  obtain ⟨a,c,ha,hc,hez,hec,he⟩ := matching_offset hP C j z b
  have h1 := primary_le (E:=E) (P:=P) (C:=C) (b:=b) h
    (common_residue (weights E P C j (primary P d)) hz ha hez.symm)
  have h2 := partner_le (E:=E) (P:=P) (C:=C) (b:=b) h
    (common_residue (weights E P C j (partner P b d)) hc (show 0 < width P C j by omega)
      (P:=P) (by rwa [Nat.zero_mod]))
  have hw : weights E P C j (primary P d) a = weights E P C j (partner P b d) c := by
    unfold weights primary partner
    rw [Nat.mul_assoc,he,Nat.mul_assoc]
  rw [hw] at h1
  simpa using add_mem h1 h2

#print axioms paired_zero

end
end OrderedCells
