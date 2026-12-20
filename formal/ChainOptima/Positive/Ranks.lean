import ChainOptima.Positive.Model
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! An algebraic proof for dimension at most three. Two incomparable
zero sets through one nonzero point already give all the tests needed
to distinguish the other zero sets. -/

noncomputable section
namespace ChainOptima.Positive

open Module
open scoped Classical

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {p x y : E} {f g h : E →ₗ[ℝ] ℝ}

theorem vanishes_three (hd : finrank ℝ E ≤ 3) (hp : p ≠ 0)
    (fp : f p = 0) (gp : g p = 0)
    (fx : f x = 0) (gx : g x ≠ 0) (fy : f y ≠ 0)
    (h0 : h p = 0) (h1 : h x = 0) (h2 : h y = 0) : h = 0 := by
  let A := LinearMap.ker h
  let B := A ⊓ LinearMap.ker f
  let D := B ⊓ LinearMap.ker g
  have hD : ⊥ < D := by
    refine lt_of_le_of_ne bot_le ?_
    intro he
    have hm : p ∈ D := ⟨⟨h0,fp⟩,gp⟩
    rw [← he,Submodule.mem_bot] at hm
    exact hp hm
  have hB : D < B := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro he
    have hm : x ∈ B := ⟨h1,fx⟩
    rw [← he] at hm
    exact gx hm.2
  have hA : B < A := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro he
    have hm : y ∈ A := h2
    rw [← he] at hm
    exact fy hm.2
  have h3 := Submodule.finrank_lt_finrank_of_lt hD
  have h4 := Submodule.finrank_lt_finrank_of_lt hB
  have h5 := Submodule.finrank_lt_finrank_of_lt hA
  have h6 := A.finrank_le
  apply LinearMap.ker_eq_top.mp
  change A = ⊤
  exact Submodule.eq_top_of_finrank_eq (by omega)

theorem expression_three (hd : finrank ℝ E ≤ 3) (hp : p ≠ 0)
    (fp : f p = 0) (gp : g p = 0)
    (fx : f x = 0) (gx : g x ≠ 0) (fy : f y ≠ 0) (gy : g y = 0)
    (h0 : h p = 0) (z : E) :
    (f y * g x) * h z = (h y * g x) * f z + (h x * f y) * g z := by
  let k := (f y * g x) • h - ((h y * g x) • f + (h x * f y) • g)
  have hk : k = 0 := by
    apply vanishes_three hd hp fp gp fx gx fy
    · simp [k,fp,gp,h0]
    · simp [k,fx]; ring
    · simp [k,gy]; ring
  exact sub_eq_zero.mp (show k z = 0 by rw [hk]; rfl)

def Contact (S : Set E) (p : E) (f : E →ₗ[ℝ] ℝ) : Prop :=
  f p = 0 ∧ ∀ z ∈ S, 0 ≤ f z

def zeros (S : Set E) (f : E →ₗ[ℝ] ℝ) := {z ∈ S | f z = 0}

theorem pattern_three (hd : finrank ℝ E ≤ 3) (hp : p ≠ 0) {S : Set E}
    (hf : Contact S p f) (hg : Contact S p g) (hh : Contact S p h)
    (hx : x ∈ S) (hy : y ∈ S) (fx : f x = 0) (gx : g x ≠ 0)
    (fy : f y ≠ 0) (gy : g y = 0) {z : E} (hz : z ∈ S) :
    h z = 0 ↔ (h y = 0 ∨ f z = 0) ∧ (h x = 0 ∨ g z = 0) := by
  have he := expression_three hd hp hf.1 hg.1 fx gx fy gy hh.1 z
  have hu := mul_nonneg (mul_nonneg (hh.2 y hy) (hg.2 x hx)) (hf.2 z hz)
  have hv := mul_nonneg (mul_nonneg (hh.2 x hx) (hf.2 y hy)) (hg.2 z hz)
  have hs : (f y * g x) * h z = 0 ↔ h z = 0 := by simp [fy,gx]
  rw [← hs,he,add_eq_zero_iff_of_nonneg hu hv]
  simp [mul_eq_zero,gx,fy]

end ChainOptima.Positive
