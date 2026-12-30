module
public import CommutingLifts.FusionCharactersDistance
public import Mathlib.Data.Finset.Max

/-!
# Fiber ranks and the exact degree shift under one deletion
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCharacters

open Finset
open scoped Classical

namespace Network

variable {ι : Type*} [Fintype ι] [Nonempty ι]
  {D : Option ι → Option ι → ℤ} {p : Option ι → ℤ}
  {x : ι → ℤ} {k t : ℤ}

def leftEnd (D : Option ι → Option ι → ℤ) (x : ι → ℤ) : ℤ :=
  univ.sup' univ_nonempty (lower D x)

theorem attains (D : Option ι → Option ι → ℤ) (x : ι → ℤ) :
    ∃ i, leftEnd D x = lower D x i := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty (lower D x)
  exact ⟨i,hi⟩

theorem lower_le (D : Option ι → Option ι → ℤ) (x : ι → ℤ) (i : ι) :
    lower D x i ≤ leftEnd D x :=
  le_sup' _ (mem_univ i)

theorem Closed.left_parity (h : Closed D p)
    (e : ∀ i, (x i - p (some i))%2 = 0) : (leftEnd D x - p none)%2 = 0 := by
  obtain ⟨i,hi⟩ := attains D x
  have a := h.parity (some i) none
  have b := e i
  rw [hi, lower]
  omega

omit [Fintype ι] [Nonempty ι] in
theorem cut_iff (D : Option ι → Option ι → ℤ) (p : Option ι → ℤ)
    (x : ι → ℤ) (k : ℤ) :
    Legal (cut D k) (fun i => p (some i)) x ↔
    (∀ i, (x i - p (some i))%2 = 0) ∧
    (∀ i j, x i - x j ≤ D (some i) (some j)) ∧
    (∀ i j, lower D x i + 2*k ≤ upper D x j) := by
  unfold Legal cut lower upper
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a, fun i j => (le_min_iff.mp (b i j)).1, fun i j => by
      have e := (le_min_iff.mp (b i j)).2
      omega⟩
  · rintro ⟨a,b,c⟩
    exact ⟨a, fun i j => le_min (b i j) (by have := c i j; omega)⟩

theorem Closed.rank_iff (h : Closed D p) :
    Allowed D k ∧ Legal (cut D k) (fun i => p (some i)) x ↔
    0 ≤ k ∧ Legal D p (insertValue x (leftEnd D x + 2*k)) := by
  rw [cut_iff D p, h.insertion]
  constructor
  · rintro ⟨⟨a,_⟩,b,c,d⟩
    have hp := h.left_parity b
    refine ⟨a, by omega, b, c, fun i => ?_, fun j => ?_⟩
    · have := lower_le D x i
      omega
    · obtain ⟨i,hi⟩ := attains D x
      rw [hi]
      exact d i j
  · rintro ⟨a,_,b,c,_,d⟩
    have bounds (i j : ι) : lower D x i + 2*k ≤ upper D x j := by
      have l := lower_le D x i
      have u := d j
      omega
    refine ⟨⟨a, fun i => ?_⟩, b, c, bounds⟩
    have hi := bounds i i
    unfold lower upper at hi
    omega

def index (D : Option ι → Option ι → ℤ) (x : ι → ℤ) (t : ℤ) :=
  (t - leftEnd D x) / 2

theorem Closed.recover (h : Closed D p) (a : Legal D p (insertValue x t)) :
    0 ≤ index D x t ∧ leftEnd D x + 2 * index D x t = t := by
  obtain ⟨e,f,_,g,_⟩ := (h.insertion x t).mp a
  have b := h.left_parity f
  obtain ⟨i,hi⟩ := attains D x
  have c := g i
  unfold index
  omega

end Network

end FusionCharacters

end
end CommutingLifts
