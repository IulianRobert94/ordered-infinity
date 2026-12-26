/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import LocalMass

/-! Sliding a single gap through the word without changing residues. -/

namespace OrderedCells

open Finset Submodule Module
open scoped Classical
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module Two V]
variable {k : ℕ → ℕ} {n W P x : ℕ} {free : Prop}

def gapPos (k : ℕ → ℕ) (x P i j : ℕ) : ℕ :=
  x + initialSum k j + if i ≤ j then P else 0

lemma gap_fits (h : x+initialSum k n+P ≤ W) (i : ℕ) :
    Fits k n W (gapPos k x P i) := by
  constructor
  · intro j hj
    have := initialSum_gap k hj
    unfold gapPos
    split <;> omega
  · intro a b hab _
    have := initialSum_gap k hab
    unfold gapPos
    split <;> split <;> omega

variable (f : ℕ → V)

lemma window_shift {l : ℕ} (h : x+l+P ≤ W) :
    window f (x+P) l - window f x l ∈ periodSpace f P W := by
  rw [window,window,←sum_sub_distrib]
  apply Submodule.sum_mem
  intro i hi
  have := mem_range.mp hi
  rw [show x+P+i = x+i+P by omega]
  exact delta_in f (by omega)

lemma gap_in (h : x+initialSum k n+P ≤ W) (hdiv : free ∨ 2*P ∣ initialSum k n) (i : ℕ) :
    mass f k (gapPos k x P i) n ∈ candidates f k n P W free := by
  refine ⟨_, gap_fits h i,rfl, hdiv.imp_right fun hd => ?_⟩
  have hp := even_window f (show x+initialSum k n ≤ W by omega) hd
  rw [← mass_packed f k] at hp
  suffices hh : mass f k (gapPos k x P i) n -
      mass f k (fun j => x+initialSum k j) n ∈ periodSpace f P W from
    by simpa only [sub_add_cancel] using add_mem hh hp
  rw [mass,mass,←sum_sub_distrib]
  apply Submodule.sum_mem
  intro j hj
  have := initialSum_gap k (mem_range.mp hj)
  unfold gapPos
  split
  · exact window_shift f (by omega)
  · simp

def moveSpace (f : ℕ → V) (k : ℕ → ℕ) (n P W : ℕ) (free : Prop) : Submodule Two V :=
  Submodule.span Two (changes (candidates f k n P W free))

lemma move_gap (h : x+initialSum k n+P ≤ W) (hdiv : free ∨ 2*P ∣ initialSum k n)
    {i : ℕ} (hi : i < n) :
    window f (x+initialSum k i+P) (k i) - window f (x+initialSum k i) (k i)
      ∈ moveSpace f k n P W free := by
  have ha := gap_in f h hdiv i
  have hb := gap_in f h hdiv (i+1)
  apply Submodule.subset_span
  refine ⟨_,_,ha,hb,?_⟩
  rw [mass,mass,←sum_sub_distrib,sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp [gapPos]
  · intro j _ hj
    have he : i ≤ j ↔ i+1 ≤ j := by omega
    simp [gapPos,he]

lemma move_recurrence (h : x+initialSum k n+P < W) (hdiv : free ∨ 2*P ∣ initialSum k n)
    {i : ℕ} (hi : i < n) :
    let a := x+initialSum k i
    (f (a+k i+P)-f (a+k i)) - (f (a+P)-f a) ∈ moveSpace f k n P W free := by
  dsimp
  have ha := move_gap f h.le hdiv hi
  have hb := move_gap f (show (x+1)+initialSum k n+P ≤ W by omega) hdiv hi
  have hx := sub_mem hb ha
  have he (y : ℕ) : window f (y+1) (k i) = window f y (k i) + (f (y+k i)-f y) := by
    rw [← window_step,add_comm (window f y _),sub_add_cancel]
  rw [show x+1+initialSum k i+P = x+initialSum k i+P+1 by omega,
    show x+1+initialSum k i = x+initialSum k i+1 by omega, he, he,
    show x+initialSum k i+P+k i = x+initialSum k i+k i+P by omega] at hx
  convert hx using 1
  abel

#print axioms move_recurrence

end
end OrderedCells
