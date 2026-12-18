import MultiplicativeConvolutions.SparseFourierBoxes
import MultiplicativeConvolutions.RowTubeBoxUnion

/-! Conditional annular Fourier decay: on a good calendar the exceptional
input mass is a power of R, obtained by applying the uniform row
transversality bound to the boxed frequencies before integrating calendars. -/
noncomputable section
namespace MultiplicativeConvolutions.SlicedAnnularFourier
open Set Finset Metric Matrix MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.SparseFourierBoxes
open MultiplicativeConvolutions.InfiniteSparseFourier
open MultiplicativeConvolutions.RowTubeBoxUnion
open scoped Matrix

variable {I Z X : Type*} [Fintype I] [Fintype Z] [MeasurableSpace X]

omit [Fintype I] in
theorem vecMul_mem_rowSpan (A : Matrix Z I ℝ) (v : Z→ℝ) :
    v ᵥ* A∈Submodule.span ℝ (Set.range A.row) := by
  rw [Matrix.vecMul_eq_sum]
  exact Submodule.sum_mem _ (fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))

theorem annular_slice_bound (μ : Measure X) [IsFiniteMeasure μ] (K : Set X)
    (A : X→Matrix Z I ℝ) (L : (I→ℝ)≃L[ℝ](I→ℝ))
    (a : I→ℕ→ℝ) (ha : ∀ i,Summable (fun j=>|a i j|))
    (S : I→Finset ℝ) {M T N α P D ℓ η R : ℝ} (hP : 0≤P)
    (hD : 0<D) (hℓ : 0<ℓ) (hR : 0<R) (hLarge : 2*D≤ℓ*R)
    (hNorm : ‖L.symm.toContinuousLinearMap‖≤D)
    (hCount : ∀ i,(S i).card≤N)
    (hCover : ∀ i t,|t|≤M → T<‖infiniteFourier (a i) t‖ → ∃ y∈S i,t∈Set.Icc y (y+1))
    (hTube : ∀ v : I→ℝ,‖v‖=1 → ∀ u>0,
      μ.real {x∈K | Metric.infDist v (Submodule.span ℝ (Set.range (A x).row))≤u}≤P*u^α) :
    μ.real {x∈K | ∃ ξ : Z→ℝ,η≤‖ξ‖ ∧
      ℓ*R≤‖ξ ᵥ* A x‖ ∧ ‖L (ξ ᵥ* A x)‖≤M ∧
      T<‖productSparseFourier a (L (ξ ᵥ* A x))‖}
      ≤ N^(Fintype.card I)*(P*((2*D/ℓ)/R)^α) := by
  obtain ⟨B,hB,HB⟩ := product_sparse_boxes a ha S hCount hCover
  refine (measureReal_mono (s₂:={x∈K | ∃ c∈B,∃ w∈Submodule.span ℝ (Set.range (A x).row),
    ℓ*R≤‖w‖ ∧ ‖L.symm c-w‖≤D}) ?_ (measure_ne_top _ _)).trans ?_
  · rintro x ⟨hx,ξ,_,hξ,hξM,hξF⟩
    obtain ⟨c,hc,hNear⟩ := HB _ hξM hξF
    have H : ‖L.symm c-ξ ᵥ* A x‖≤D := by
      calc
        _ = ‖L.symm (c-L (ξ ᵥ* A x))‖ := by rw [map_sub,L.symm_apply_apply]
        _ ≤ ‖L.symm.toContinuousLinearMap‖*‖c-L (ξ ᵥ* A x)‖ :=
          L.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ D*1 := mul_le_mul hNorm (by rwa [norm_sub_rev]) (norm_nonneg _) hD.le
        _ = D := mul_one _
    exact ⟨hx,c,hc,ξ ᵥ* A x,vecMul_mem_rowSpan _ _,hξ,H⟩
  · exact (box_union_row_tubes μ K (fun x=>Submodule.span ℝ (Set.range (A x).row))
      L.symm.toContinuousLinearMap B hD hℓ hR hLarge hP hTube).trans
      (mul_le_mul_of_nonneg_right hB (by positivity))

theorem absorb_box_count_at_scale {α P D ℓ γ R : ℝ} {k : ℕ}
    (hP : 0≤P) (hD : 0<D) (hℓ : 0<ℓ)
    (hRate : γ*(k:ℝ)≤α/2) (hR : 1≤R) :
    (R^γ)^k*(P*((2*D/ℓ)/R)^α)≤(P*(2*D/ℓ)^α)*R^(-(α/2)) := by
  have hR0 : 0<R := zero_lt_one.trans_le hR
  rw [←Real.rpow_mul_natCast hR0.le,Real.div_rpow (by positivity) hR0.le,
    div_eq_mul_inv,←Real.rpow_neg hR0.le]
  calc
    _ = (P*(2*D/ℓ)^α)*(R^(γ*(k:ℝ))*R^(-α)) := by ring
    _ ≤ _ := by
      rw [←Real.rpow_add hR0]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hR (by linarith only [hRate])) (by positivity)

end MultiplicativeConvolutions.SlicedAnnularFourier
