/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import LocalCycle

/-! The cell lemma. The proof uses differences of explicit placements,
without passing to a dual space. -/

namespace OrderedCells

open Finset Submodule Module
open scoped Classical
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module Two V]
variable {k : ℕ → ℕ} {n L P W z C x : ℕ} {A : Finset ℕ} {free : Prop}

def edge (f : ℕ → V) (x r : ℕ) := f (x+r) - f x

variable (f : ℕ → V)

lemma move_at {i : ℕ} (hi : i < n) (hl : initialSum k i ≤ x)
    (hu : x-initialSum k i+initialSum k n+P < W) (hdiv : free ∨ 2*P ∣ initialSum k n) :
    edge f (x+k i) P - edge f x P ∈ moveSpace f k n P W free := by
  have he := move_recurrence f hu hdiv hi
  dsimp only at he
  rwa [Nat.sub_add_cancel hl] at he

lemma slide_edge {i t : ℕ} (hi : i < n) (hl : initialSum k i ≤ x)
    (hu : x+t*P+initialSum k n+P < W) (hdiv : free ∨ 2*P ∣ initialSum k n) :
    edge f (x+t*P) (k i) - edge f x (k i) ∈ moveSpace f k n P W free := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul,←add_assoc] at hu ⊢
    have h1 := ih (by omega)
    have h2 := move_at f (W:=W) hi (show initialSum k i ≤ x+t*P by omega) (by omega) hdiv
    unfold edge at h1 h2 ⊢
    rw [show x+t*P+P+k i = x+t*P+k i+P by omega]
    convert add_mem h2 h1 using 1
    abel

lemma cycle_central (hP : 0 < P) (hc : initialSum k n ≤ C) (hn : n ≤ C)
    (hW : cellSize C P ≤ W) (hlo : C ≤ z) (hz : z ≤ 3*C)
    (ha : initialSum (takePart k A) n = P) (hdiv : free ∨ 2*P ∣ initialSum k n) :
    edge f z P ∈ moveSpace f k n P W free := by
  let a := cyclePos k A n z 0
  let b := cyclePos k A n z 1
  let U := moveSpace f k n P W free
  have h1 := cycle_choice f hP hc hn hW hz ha hdiv (show 1 ≤ 1 by omega)
  have h0 := cycle_choice f hP hc hn hW hz ha hdiv (show 0 ≤ 1 by omega)
  have h2 : mass f k (spread b C P) n - mass f k (spread a C P) n ∈ U :=
    Submodule.subset_span ⟨_,_,h1,h0,rfl⟩
  have h3 : mass f k (spread b C P) n - mass f k (spread a C P) n -
      (mass f k b n - mass f k a n) ∈ U := by
    unfold mass
    rw [←sum_sub_distrib,←sum_sub_distrib,←sum_sub_distrib]
    apply Submodule.sum_mem
    intro i hi
    have hi0 := mem_range.mp hi
    by_cases hm : i ∈ A
    · have hba : b i = a i+1 := by simp [a,b,cyclePos,hm]; omega
      have hsp : spread b C P i = spread a C P i+1 := by unfold spread; omega
      rw [hsp,hba,window_step,window_step]
      have hbounds : z ≤ a i ∧ a i+k i ≤ z+0+initialSum k n := cycle_bounds k A z 0 hi0
      have hstart := initialSum_gap k hi0
      have hmul := Nat.mul_le_mul_right (stride C P) (show i ≤ C by omega)
      have hh := slide_edge f (t := i*(C+2)) hi0
        (show initialSum k i ≤ a i by omega) (P := P) (W := W) (by
          unfold cellSize at hW
          rw [Nat.mul_assoc i]
          change a i + i * stride C P + _ + _ < _
          omega) hdiv
      rw [Nat.mul_assoc i] at hh
      exact hh
    · simp [a,b,cyclePos,spread,hm]
  have h4 : mass f k b n - mass f k a n ∈ U := by
    simpa using sub_mem h2 h3
  unfold edge
  rw [←cycle_diff f ha z]
  exact h4

lemma move_left (hc : initialSum k n ≤ C) (hW : cellSize C P ≤ W)
    (hn : 0 < n) (hk : 0 < k 0) (hdiv : free ∨ 2*P ∣ initialSum k n)
    (center : ∀ z, C ≤ z → z ≤ 3*C → edge f z P ∈ moveSpace f k n P W free)
    {x : ℕ} (hx : x ≤ 3*C) : edge f x P ∈ moveSpace f k n P W free := by
  by_cases h : C ≤ x
  · exact center x h hx
  have hgap := initialSum_gap k hn
  have h0 := initialSum_zero k
  have h1 := move_at f hn (show initialSum k 0 ≤ x by omega) (W := W) (by
    unfold cellSize at hW
    omega) hdiv
  have h2 := move_left hc hW hn hk hdiv center (show x+k 0 ≤ 3*C by omega)
  simpa using sub_mem h2 h1
termination_by C-x

lemma move_all (hc : initialSum k n ≤ C) (hW : cellSize C P ≤ W)
    (hn : 0 < n) (hk : ∀ i < n, 0 < k i) (hdiv : free ∨ 2*P ∣ initialSum k n)
    (center : ∀ z, C ≤ z → z ≤ 3*C → edge f z P ∈ moveSpace f k n P W free)
    {x : ℕ} (hx : x+P < W) : edge f x P ∈ moveSpace f k n P W free := by
  by_cases h : x ≤ 3*C
  · exact move_left f hc hW hn (hk _ hn) hdiv center h
  let j := n-1
  have hj : j < n := by unfold j; omega
  have he : initialSum k n = initialSum k j + k j := by
    rw [←initialSum_succ, show j+1=n by omega]
  have hpos := hk _ hj
  have h1 := move_at f hj (show initialSum k j ≤ x-k j by omega)
    (W := W) (by omega) hdiv
  rw [Nat.sub_add_cancel (show k j ≤ x by omega)] at h1
  have h2 := move_all hc hW hn hk hdiv center (show x-k j+P < W by omega)
  simpa using add_mem h1 h2
termination_by x
decreasing_by exact Nat.sub_lt (by omega) hpos

/-- Each gap-preserving word has enough local changes to generate all
period-P differences between labels in the cell. -/
theorem local_span (hP : 0 < P) (hL : 0 < L)
    (hd : ∀ a, 1 ≤ a → a ≤ L → a ∣ P)
    (hk : ∀ i < n, 1 ≤ k i ∧ k i ≤ L) (hnt : L*P ≤ n) (hn : n ≤ C)
    (hc : initialSum k n ≤ C) (hW : cellSize C P ≤ W)
    (hdiv : free ∨ 2*P ∣ initialSum k n) :
    (candidates f k n P W free).Nonempty ∧ periodSpace f P W ≤ moveSpace f k n P W free := by
  have hsize := hW
  unfold cellSize at hsize
  refine ⟨⟨_,packed_in_candidates f (show 0+initialSum k n ≤ W by omega) hdiv⟩,?_⟩
  obtain ⟨A,ha⟩ := choose_part hP hL hd hk hnt
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  have hn0 := (Nat.mul_pos hL hP).trans_le hnt
  exact move_all f hc hW hn0 (fun i hi => (hk i hi).1) hdiv
    (fun z hz hzz => cycle_central f hP hc hn hW hz hzz ha hdiv) hx

#print axioms local_span

end
end OrderedCells
