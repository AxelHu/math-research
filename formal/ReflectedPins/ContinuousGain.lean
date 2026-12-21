import ReflectedPins.Probes

/-! Integer improvement on every support point of the limiting clock. No convergence of individual ranks is needed. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


namespace Trace

variable {X M : ℝ → ℝ} {p r : ℕ} {q C x y : ℝ} (H : Trace p q X M)
include H

theorem interval (g : Gain p q C r) (hr : C ≤ r) (hx : x ∈ clock)
    (hy : y ∈ clock) (hs : 2*x ∈ clock) (hm : M x < M y) :
    C*M x+X (2*x) ≤ p*y := by
  by_contra! ht
  let A := |testFactor p q C r+C+1|+1
  have ha : 0 < A := by unfold A;positivity
  let B := (C*M x+X (2*x)-p*y)/(2*A)
  have hb : 0 < B := div_pos (sub_pos.mpr ht) (by positivity)
  let δ := min 1 (min ((M y-M x)/4) B)
  have hd : 0 < δ := lt_min zero_lt_one
    (lt_min (div_pos (sub_pos.mpr hm) (by norm_num)) hb)
  have hd₀ : δ ≤ 1 := min_le_left _ _
  have hd₁ : δ ≤ (M y-M x)/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hd₂ : δ ≤ B := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨n,E,R,he,hi,hh⟩ := H _ (pow_pos hd 2)
  have hn : 0 < (n:ℝ) := pos_of_mul_pos_right (R.pos.trans_le he) (sq_nonneg _)
  have hl : δ^2*n ≤ δ*n :=
    mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left hd₀ hd.le]) hn.le
  have h₁ := abs_le.mp (hh x hx).1
  have h₂ := abs_le.mp (hh y hy).1
  have h₃ := (hh (2*x) hs).2
  have hj : R.M (index n x) < R.M (index n y) := by
    linarith only [h₁.2,h₂.1,hl,mul_le_mul_of_nonneg_right hd₁ hn.le,mul_pos hd hn]
  have hk := R.probes (a:=M x) (b:=X (2*x)) g (hi.gap hr) hd hd₀ he
    (by linarith only [h₁.1,hl]) (by linarith only [h₃,hl]) hj
  have hh' : testFactor p q C r+C+1 ≤ A :=
    (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  have hB := (le_div_iff₀ (by positivity : 0 < 2*A)).mp hd₂
  linarith only [ht,hk,hB,mul_le_mul_of_nonneg_right hh' hd.le]

theorem charge (hM : Counter M) (hX : ContinuousOn X clock)
    (g : Gain p q C r) (hr : C ≤ r) {u : ℝ} (hu : u ∈ active M) :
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
  have hc : IsClosed good := isClosed_le
    ((continuous_const.mul (hM.cont.comp_continuous hl hl')).add
      (hX.comp_continuous (continuous_const.mul hl) ht)) (continuous_const.mul hw)
  have hi : Set.Ioi (0:ℝ) ⊆ good := by
    intro ε hε
    have hv : 0 < max 0 ε := lt_max_of_lt_right hε
    exact H.interval g hr (hl' ε) (hw' ε) (ht ε)
      (hu.2 _ _ (sub_lt_self u hv) (lt_add_of_pos_right u hv))
  have hh := closure_minimal hi hc
  rw [closure_Ioi] at hh
  have he : C*M (left 0)+X (2*left 0) ≤ p*right 0 := hh (Set.self_mem_Ici)
  simp only [left,right,max_self,sub_zero,add_zero,max_eq_right hu.1.1,
    min_eq_right hu.1.2] at he
  exact le_sub_iff_add_le.mpr he

end Trace

end ReflectedPins
