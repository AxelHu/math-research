import ReflectedPins.Charged

/-! Passing to support points using ordered cumulative probes only. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


namespace Charged

variable {p : ℕ} {q C x y : ℝ} {X M : ℝ → ℝ} (H : Charged p q C X M)
include H

theorem interval (hc : 0 ≤ C) (hx : x ∈ clock) (hy : y ∈ clock)
    (hs : 2*x ∈ clock) (hm : M x < M y) :
    C*M x+X (2*x) ≤ p*y := by
  by_contra! ht
  let δ := (C*M x+X (2*x)-p*y)/(2*(C+2))
  have hd : 0 < δ := div_pos (sub_pos.mpr ht) (by positivity)
  let ε := min ((M y-M x)/4) δ
  have he : 0 < ε := lt_min (div_pos (sub_pos.mpr hm) (by norm_num)) hd
  obtain ⟨n,E,R,hn,h,h₀⟩ := H ε he
  have hu : ε ≤ (M y-M x)/4 := min_le_left _ _
  have hw : ε ≤ δ := min_le_right _ _
  have h₁ := abs_le.mp (h₀ x hx).1
  have h₂ := abs_le.mp (h₀ y hy).1
  have hj : R.M (index n x) < R.M (index n y) := by
    linarith only [h₁.2,h₂.1,mul_le_mul_of_nonneg_right hu hn.le,mul_pos he hn]
  obtain ⟨b,hb,hbx,hby⟩ := R.increase hj
  have h₃ : (b:ℝ) < n*y := Nat.lt_ceil.mp hby
  have h₄ : index n (2*x) ≤ 2*b := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul,Nat.cast_two]
    linarith only [Nat.ceil_le.mp hbx]
  have h₅ := R.mass_mono hbx
  have h₆ := R.source_mono h₄
  have hh : C*M x+X (2*x) ≤ p*y+ε*(C+2) := by
    apply le_of_mul_le_mul_right _ hn
    have hz := h b hb
    unfold Rows.z at hz
    linarith only [hz,(h₀ _ hs).2,h₆,mul_le_mul_of_nonneg_left h₅ hc,
      mul_le_mul_of_nonneg_left h₁.1 hc,mul_le_mul_of_nonneg_left h₃.le
        (Nat.cast_nonneg (α:=ℝ) p)]
  linarith only [hh,ht,(le_div_iff₀ (by positivity : 0 < 2*(C+2))).mp hw]

theorem charge (hM : Counter M) (hX : ContinuousOn X clock)
    (hc : 0 ≤ C) {u : ℝ} (hu : u ∈ active M) :
    C*M u ≤ Z p X u := by
  let left (ε : ℝ) := max 0 (u-max 0 ε)
  let right (ε : ℝ) := min 1 (u+max 0 ε)
  have hl : Continuous left :=
    continuous_const.max (continuous_const.sub (continuous_const.max continuous_id))
  have hw : Continuous right :=
    continuous_const.min (continuous_const.add (continuous_const.max continuous_id))
  have hl₀ (ε : ℝ) : 0 ≤ left ε := le_max_left _ _
  have hl₁ (ε : ℝ) : left ε ≤ u :=
    max_le hu.1.1 (sub_le_self _ (le_max_left _ _))
  have hl' (ε : ℝ) : left ε ∈ clock := ⟨hl₀ ε,(hl₁ ε).trans hu.1.2⟩
  have hw' (ε : ℝ) : right ε ∈ clock :=
    ⟨le_min zero_le_one (add_nonneg hu.1.1 (le_max_left _ _)),min_le_left _ _⟩
  have ht (ε : ℝ) : 2*left ε ∈ clock :=
    ⟨by linarith only [hl₀ ε],by linarith only [hl₁ ε,hM.half hu]⟩
  let good := {ε : ℝ | C*M (left ε)+X (2*left ε) ≤ p*right ε}
  have hcl : IsClosed good := isClosed_le
    ((continuous_const.mul (hM.cont.comp_continuous hl hl')).add
      (hX.comp_continuous (continuous_const.mul hl) ht)) (continuous_const.mul hw)
  have hi : Set.Ioi (0:ℝ) ⊆ good := by
    intro ε hε
    have hv : 0 < max 0 ε := lt_max_of_lt_right hε
    exact H.interval hc (hl' ε) (hw' ε) (ht ε)
      (hu.2 _ _ (sub_lt_self u hv) (lt_add_of_pos_right u hv))
  have hh := closure_minimal hi hcl
  rw [closure_Ioi] at hh
  have he : C*M (left 0)+X (2*left 0) ≤ p*right 0 := hh (Set.self_mem_Ici)
  simp only [left,right,max_self,sub_zero,add_zero,max_eq_right hu.1.1,
    min_eq_right hu.1.2] at he
  exact le_sub_iff_add_le.mpr he

end Charged

end ReflectedPins
