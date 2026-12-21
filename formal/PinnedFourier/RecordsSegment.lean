import PinnedFourier.RecordsChart

/-! Comparison on the segment between witnesses in a chart. The first
derivative is resolved into its positive magnitude and unit direction.
All coordinates use the original scale. -/

open Finset
noncomputable section
namespace PinnedFourier.Records

theorem segment_value {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x y : E}
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ f (x + t • (y - x))) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      fderiv ℝ f (x + t • (y - x)) (y - x) = f y - f x := by
  let u := fun t : ℝ => x + t • (y - x)
  let g := fun t => fderiv ℝ f (u t) (y - x)
  have hu : ∀ t, HasDerivAt u (y - x) t := by
    intro t
    simpa only [u,one_smul] using (((hasDerivAt_id' t).smul_const (y-x)).const_add x)
  have hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (f ∘ u) (g t) t :=
    fun t ht => (hd t ht).hasFDerivAt.comp_hasDerivAt t (hu t)
  have hc : ContinuousOn (f ∘ u) (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope (f ∘ u) g zero_lt_one hc
    (fun t ht => hf t (Set.Ioo_subset_Icc_self ht))
  exact ⟨t,ht,by simpa [g,u] using h⟩

theorem dot_bound {v w : Vec} {A D : ℝ} (ha : 0 ≤ A)
    (hv : ∀ i, |v i| ≤ A) (hw : ∀ i, |w i| ≤ D) : |dotProduct v w| ≤ 4 * A * D := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Four, A * D := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hv i) (hw i) (abs_nonneg _) ha
    _ = _ := by norm_num [Four,mul_assoc]

theorem free_bound {v w : Fin 7 → Vec} {A D : ℝ} (ha : 0 ≤ A)
    (hv : ∀ i j, |v i j| ≤ A) (hw : ∀ i j, |w i j| ≤ D) :
    |∑ i, dotProduct (v i) (w i)| ≤ 28 * A * D := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin 7, 4 * A * D := sum_le_sum fun i _ => dot_bound ha (hv i) (hw i)
    _ = _ := by simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]; ring

/-- A segment at a single substep. D and r are the current and next
sides. The other seven displacements need only be bounded by r. -/
structure Segment (f : Octet Vec → ℝ) (x y : Octet Vec) (v : Vec)
    (d u μ C η D r : ℝ) : Prop where
  smooth : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ f (x + t • (y - x))
  rows : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
    ∃ (a : ℝ) (w : Vec) (g : Fin 7 → Vec),
      μ ≤ a ∧ (∀ i, |v i - w i| ≤ η) ∧ (∀ i j, |g i j| ≤ C) ∧
      ∀ z : Octet Vec, d * fderiv ℝ f (x + t • (y - x)) z =
        a * dotProduct w z.1 + ∑ i, dotProduct (g i) (z.2 i)
  left : |f x| ≤ u
  right : |f y| ≤ u
  first : ∀ i, |y.1 i - x.1 i| ≤ D
  rest : ∀ i j, |y.2 i j - x.2 i j| ≤ r
  derivative : 0 < μ
  error : 0 ≤ η
  free : 0 ≤ C
  base : 0 ≤ d
  side : 0 < r
  scale : d * u ≤ r
  ratio : η * D ≤ r

namespace Segment
variable {f : Octet Vec → ℝ} {x y : Octet Vec} {v : Vec} {d u μ C η D r : ℝ}

theorem projected (h : Segment f x y v d u μ C η D r) :
    |dotProduct v (y.1 - x.1)| ≤ (4 + (2 + 28*C)/μ) * r := by
  obtain ⟨t,ht,he⟩ := segment_value h.smooth
  obtain ⟨a,w,g,ha,hw,hg,hl⟩ := h.rows t ht
  have hh := hl (y-x)
  rw [he] at hh
  have hf : |d * (f y - f x)| ≤ 2*r := by
    rw [abs_mul,abs_of_nonneg h.base]
    have hd := (abs_sub _ _).trans (add_le_add h.right h.left)
    linarith [mul_le_mul_of_nonneg_left hd h.base,h.scale]
  have hfree := free_bound (w := (y-x).2) h.free hg h.rest
  have hmain : |a * dotProduct w (y.1-x.1)| ≤ (2+28*C)*r := by
    change |a * dotProduct w (y-x).1| ≤ _
    rw [eq_sub_of_add_eq hh.symm]
    apply (abs_sub _ _).trans
    linarith
  rw [abs_mul,abs_of_pos (h.derivative.trans_le ha)] at hmain
  have hm : |dotProduct w (y.1-x.1)| ≤ (2 + 28*C)/μ*r := by
    rw [← mul_div_right_comm,le_div_iff₀' h.derivative]
    exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans hmain
  have hd : |dotProduct (v-w) (y.1-x.1)| ≤ 4*r := by
    apply (dot_bound (D := D) h.error hw h.first).trans
    linarith [h.ratio]
  calc
    _ = |dotProduct (v-w) (y.1-x.1) + dotProduct w (y.1-x.1)| := by
      rw [← add_dotProduct,sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- In units of the child side, the witness displacement differs from
the centre displacement by at most one in each coordinate. -/
theorem centres (h : Segment f x y v d u μ C η D r) (hv : IsUnitVec v)
    {cx cy : Vec} (herr : ∀ i, |(r • (cy-cx) - (y.1-x.1)) i| ≤ r) :
    |dotProduct v cy - dotProduct v cx| ≤ 8 + (2 + 28*C)/μ := by
  have he := dot_bound (by norm_num : (0 : ℝ) ≤ 1) hv.bound herr
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,dotProduct_sub] at he
  have hm := h.projected
  have ht := abs_add_le (r * (dotProduct v cy - dotProduct v cx) -
    dotProduct v (y.1-x.1)) (dotProduct v (y.1-x.1))
  rw [sub_add_cancel,abs_mul,abs_of_pos h.side] at ht
  exact le_of_mul_le_mul_left (by linarith) h.side

end Segment
end PinnedFourier.Records
