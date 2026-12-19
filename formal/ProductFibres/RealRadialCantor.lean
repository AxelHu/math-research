import GaussianPins.Sizing
import ProductFibres.PinCubeDimension
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! The nonintegral part of the pin sharpness construction uses the
two-map Cantor set in the positive radial interval [1,2]. -/
noncomputable section
namespace ProductFibres.RealRadialCantor

open GaussianPins MeasureTheory Set
open scoped ENNReal NNReal

def halfDigit (N : ℝ) : ℝ := (1-N⁻¹)/2
def digit (N : ℝ) (i : Fin 2) : ℝ := if i=0 then -halfDigit N else halfDigit N

def system (N : ℝ) (hN : 2 < N) : System 2 where
  b := (N : ℂ)
  N := N
  digit i := (digit N i : ℂ)
  C := halfDigit N
  hN := by linarith
  hb := by rw [Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  hC := div_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))) (by norm_num)
  bd i := by
    have hc : 0 ≤ halfDigit N :=
      div_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))) (by norm_num)
    rw [Complex.norm_real]
    unfold digit
    split_ifs <;> simp [Real.norm_of_nonneg hc]

theorem spaced (N : ℝ) (hN : 2 < N) : (system N hN).Spaced (1-2/N) := by
  have h0 : 0 < N := by linarith
  refine ⟨by apply sub_pos.mpr; exact (div_lt_one h0).mpr hN, ?_⟩
  intro a b hab
  have e : 2*(halfDigit N/(N-1)) = 1/N := by
    unfold halfDigit
    field_simp [h0.ne',show N-1≠0 by linarith]
  have hC : 0 ≤ halfDigit N := (system N hN).hC
  change 1-2/N + 2*(halfDigit N/(N-1)) ≤ dist (digit N a : ℂ) (digit N b : ℂ)
  rw [e,Complex.isometry_ofReal.dist_eq,Real.dist_eq]
  fin_cases a <;> fin_cases b
  · exact (hab rfl).elim
  · change 1-2/N+1/N ≤ |-halfDigit N-halfDigit N|
    rw [abs_of_nonpos (by linarith)]
    unfold halfDigit
    simp only [div_eq_mul_inv,one_mul]
    linarith
  · change 1-2/N+1/N ≤ |halfDigit N- -halfDigit N|
    rw [abs_of_nonneg (by linarith)]
    unfold halfDigit
    simp only [div_eq_mul_inv,one_mul]
    linarith
  · exact (hab rfl).elim

private theorem code_real (N : ℝ) (hN : 2<N) (x : ℕ → Fin 2) :
    ((∑' j : ℕ,N⁻¹^j*digit N (x j)):ℝ) = ((system N hN).code x).re := by
  have he : ((∑' j : ℕ,N⁻¹^j*digit N (x j) : ℝ):ℂ) = (system N hN).code x := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro j
    push_cast
    rfl
  exact congrArg Complex.re he

def radii (N : ℝ) (hN : 2<N) : Set ℝ :=
  (fun z : ℂ => z.re+3/2) '' (system N hN).attractor

private theorem chart_of_radii (N : ℝ) (hN : 2<N) :
    (fun a : ℝ => ((a-3/2:ℝ):ℂ)) '' radii N hN = (system N hN).attractor := by
  ext z
  constructor
  · rintro ⟨y,⟨_,⟨x,rfl⟩,rfl⟩,rfl⟩
    refine ⟨x,?_⟩
    have he : (((∑' j : ℕ,N⁻¹^j*digit N (x j)):ℝ):ℂ) = (system N hN).code x := by
      rw [Complex.ofReal_tsum]
      apply tsum_congr
      intro j
      push_cast
      rfl
    simp only [add_sub_cancel_right]
    rw [←code_real N hN x,he]
  · rintro ⟨x,rfl⟩
    refine ⟨_,⟨_,⟨x,rfl⟩,rfl⟩,?_⟩
    have he : (((∑' j : ℕ,N⁻¹^j*digit N (x j)):ℝ):ℂ) = (system N hN).code x := by
      rw [Complex.ofReal_tsum]
      apply tsum_congr
      intro j
      push_cast
      rfl
    simp only [add_sub_cancel_right]
    rw [←code_real N hN x,he]

theorem radii_interval (N : ℝ) (hN : 2<N) : radii N hN ⊆ Icc (1:ℝ) 2 := by
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  have hb := (system N hN).code_bound x
  have hd : 0 < 1-N⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  change ‖(system N hN).code x‖ ≤ halfDigit N/(1-N⁻¹) at hb
  have hf : halfDigit N/(1-N⁻¹)=1/2 := by
    unfold halfDigit
    rw [div_right_comm, div_self hd.ne']
  rw [hf] at hb
  have hRe := (Complex.abs_re_le_norm ((system N hN).code x)).trans hb
  obtain ⟨hlo,hhi⟩ := abs_le.mp hRe
  exact ⟨by linarith,by linarith⟩

theorem radii_dim (N : ℝ) (hN : 2<N) {δ : ℝ≥0}
    (hδ : 0<δ) (he : N^(δ:ℝ)=2) : dimH (radii N hN) = δ := by
  have iso : Isometry (fun a : ℝ => ((a-3/2:ℝ):ℂ)) := by
    apply Isometry.of_dist_eq
    intro a b
    rw [Complex.isometry_ofReal.dist_eq,Real.dist_eq,Real.dist_eq]
    congr 1
    ring
  rw [←iso.dimH_image,chart_of_radii]
  exact (system N hN).similarity_dimension hδ (by exact_mod_cast he) (spaced N hN) (by norm_num)

theorem radii_self_similar (N : ℝ) (hN : 2<N) :
    radii N hN = ⋃ i : Fin 2,
      (fun a : ℝ => 3/2+digit N i+N⁻¹*(a-3/2)) '' radii N hN := by
  unfold radii
  conv_lhs => rw [(system N hN).self_similar,Set.image_iUnion]
  congr 1
  funext i
  simp only [Set.image_image]
  congr 1
  funext z
  change ((digit N i : ℂ)+(N:ℂ)⁻¹*z).re+3/2 =
    3/2+digit N i+N⁻¹*(z.re+3/2-3/2)
  rw [←Complex.ofReal_inv]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    add_sub_cancel_right]
  ring

/-- A compact null radial input of every strictly subunit dimension,
with the actual two affine contraction maps from the manuscript. -/
theorem exists_radial_cantor {δ : ℝ≥0} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ N : ℝ, ∃ A : Set ℝ, 2<N ∧ A.Nonempty ∧ IsCompact A ∧ A ⊆ Icc (1:ℝ) 2 ∧
      dimH A=δ ∧ volume A=0 ∧ A=⋃ i:Fin 2, (fun a : ℝ => 3/2+digit N i+N⁻¹*(a-3/2)) '' A := by
  have d0 : 0 < (δ:ℝ) := hδ
  have d1 : (δ:ℝ) < 1 := hδ'
  let N := (2:ℝ)^((δ:ℝ)⁻¹)
  have hN : 2<N := by
    conv_lhs => rw [←Real.rpow_one (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ((one_lt_inv₀ d0).mpr d1)
  have hPow : N^(δ:ℝ)=2 := by
    dsimp [N]
    rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤2), inv_mul_cancel₀ d0.ne',Real.rpow_one]
  have hD := radii_dim N hN hδ hPow
  refine ⟨N,radii N hN,hN,?_,?_,radii_interval N hN,hD,?_,radii_self_similar N hN⟩
  · exact ⟨_,⟨_,⟨fun _ => 0,rfl⟩,rfl⟩⟩
  · exact (system N hN).compact.image (Complex.continuous_re.add_const _)
  · have hLt₀ : (δ:ℝ≥0∞) < 1 := ENNReal.coe_lt_one_iff.mpr hδ'
    have hLt : dimH (radii N hN) < (1:ℝ≥0∞) := lt_of_eq_of_lt hD hLt₀
    rw [←hausdorffMeasure_real]
    exact hausdorffMeasure_of_dimH_lt (d:=(1:ℝ≥0)) hLt


/-- The actual two-map radial Cantor input completes the set-side
sharpness construction at every noninteger dimension k+δ with
0<δ<1, for the indicated embedded supporting plane. -/
theorem nonintegral_radial_cube_example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} {δ : ℝ≥0} (hδ : 0<δ) (hδ' : δ<1)
    (T : Set (Fin k → ℝ)) (hT : (interior T).Nonempty)
    (W : Submodule ℝ E) (e : E) (heW : e ∈ W) (he : ‖e‖=1)
    (R : ℝ) (hR : 0 ≤ R) (L : (Fin k → ℝ) → E) {K K' : ℝ≥0}
    (hlip : LipschitzWith K L) (hanti : AntilipschitzWith K' L)
    (hPlane : ∀ u ∈ T, L u ∈ W ∧ inner ℝ (L u) e = 0 ∧ ‖L u‖ ≤ R) :
    ∃ (N : ℝ) (A : Set ℝ), 2 < N ∧ IsCompact A ∧ A ⊆ Icc (1:ℝ) 2 ∧
      A=⋃ i:Fin 2, (fun a : ℝ => 3/2+digit N i+N⁻¹*(a-3/2)) '' A ∧
      let Y := (fun z : ℝ × (Fin k → ℝ) => z.1 • ProductFibres.PinSphere.chart e (L z.2)) '' (A ×ˢ T)
      dimH Y = (δ:ℝ≥0∞)+k ∧
        ((Module.finrank ℝ E-Module.finrank ℝ W : ℕ):ℝ≥0∞) ≤
          dimH {p : E | volume ((fun y => dist y p) '' Y) = 0} := by
  obtain ⟨N,A,hN,hA,hComp,hI,hDim,hVol,hMaps⟩ := exists_radial_cantor hδ hδ'
  refine ⟨N,A,hN,hComp,hI,hMaps,?_⟩
  rw [←hDim]
  exact ProductFibres.PinCubeDimension.radial_cube_sharpness A hA hVol hI T hT W e heW he R hR L hlip hanti hPlane

end ProductFibres.RealRadialCantor
