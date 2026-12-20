import ThreeIndicators.Clock

/-! Homogeneity transports the two-gap proof to all positive sorted triples. -/

noncomputable section
namespace ThreeIndicators

variable {x y z s l a b c k : ℝ}

theorem pair_scale (hk : 0 < k) (x y : ℝ) : pairRoot (k*x) (k*y) = k*pairRoot x y := by
  rw [pairRoot,pairRoot,mul_pow,mul_pow,← mul_add,Real.sqrt_mul (by positivity),
    Real.sqrt_sq hk.le]

theorem triple_scale (hk : 0 < k) (x y z : ℝ) :
    tripleRoot (k*x) (k*y) (k*z) = k*tripleRoot x y z := by
  rw [tripleRoot,tripleRoot,mul_pow,mul_pow,mul_pow,← mul_add,← mul_add,
    Real.sqrt_mul (by positivity),Real.sqrt_sq hk.le]

theorem block_scale (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : 0 < s)
    (hl : 0 < l) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    block (k*s) (k*x) (k*y) (k*z) (k*l) (k*a) (k*b) (k*c) = block s x y z l a b c := by
  have h₁ : startProb (k*s) (k*x) = startProb s x := by unfold startProb; field_simp
  have h₂ : nextProb (k*s) (k*x) (k*y) (k*z) = nextProb s x y z := by
    unfold nextProb
    rw [← mul_add]
    field_simp
  have h₃ : nextProb (k*s) (k*x) (k*z) (k*y) = nextProb s x z y := by
    unfold nextProb
    rw [← mul_add]
    field_simp
  have h₄ : endProb (k*s) (k*x) (k*y) (k*z) = endProb s x y z := by
    unfold endProb
    simp only [← mul_add]
    field_simp
  have h₅ : firstCoeff (k*x) (k*l) = firstCoeff x l := by unfold firstCoeff; field_simp
  have h₆ : secondCoeff (k*y) (k*a) (k*l) = secondCoeff y a l := by
    unfold secondCoeff
    field_simp
  have h₇ : secondCoeff (k*z) (k*a) (k*l) = secondCoeff z a l := by
    unfold secondCoeff
    field_simp
  have h₈ : lastCoeff (k*x) (k*b) (k*c) (k*l) = lastCoeff x b c l := by
    unfold lastCoeff
    field_simp
  rw [block,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,block]

theorem clock_scale (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    clock (k*x) (k*y) (k*z) = clock x y z := by
  have hs := add_pos (add_pos hx hy) hz
  have hl := tripleRoot_pos hx hy hz
  have ha := pairRoot_pos hy hz
  have hb := pairRoot_pos hz hx
  have hc := pairRoot_pos hx hy
  simp only [clock,← mul_add,triple_scale hk,pair_scale hk,
    block_scale hk hx hy hz hs hl ha hb hc,block_scale hk hy hz hx hs hl hb hc ha,
    block_scale hk hz hx hy hs hl hc ha hb]

theorem normalize_clock (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    clock x y z = clock (1+(x-y)/z+(y-z)/z) (1+(y-z)/z) 1 ∧
    penalty x y z = penalty (1+(x-y)/z+(y-z)/z) (1+(y-z)/z) 1 := by
  have ex : 1+(x-y)/z+(y-z)/z = z⁻¹*x := by field_simp; ring
  have ey : 1+(y-z)/z = z⁻¹*y := by field_simp; ring
  rw [ex,ey]
  constructor
  · simpa only [inv_mul_cancel₀ hz.ne'] using (clock_scale (inv_pos.mpr hz) hx hy hz).symm
  · have er : z⁻¹*y/(z⁻¹*x) = y/x := by field_simp
    have et : 1/(z⁻¹*y) = z/y := by field_simp
    simp only [penalty,er,et]

theorem clock_bound (hz : 0 < z) (hyz : z ≤ y) (hxy : y ≤ x) :
    clock x y z ≤ gain - chi * penalty x y z := by
  have hy := hz.trans_le hyz
  have hx := hy.trans_le hxy
  obtain ⟨ec,ep⟩ := normalize_clock hx hy hz
  have hu := div_nonneg (sub_nonneg.mpr hxy) hz.le
  have hv := div_nonneg (sub_nonneg.mpr hyz) hz.le
  rw [ec,ep,clock_eq (by positivity) (by positivity) (by positivity)]
  exact stage_bound hu hv

theorem clock_strict (hz : 0 < z) (hyz : z ≤ y) (hxy : y ≤ x) (h : z < x) :
    clock x y z < gain - chi * penalty x y z := by
  have hy := hz.trans_le hyz
  have hx := hy.trans_le hxy
  obtain ⟨ec,ep⟩ := normalize_clock hx hy hz
  have hu := div_nonneg (sub_nonneg.mpr hxy) hz.le
  have hv := div_nonneg (sub_nonneg.mpr hyz) hz.le
  rw [ec,ep,clock_eq (by positivity) (by positivity) (by positivity)]
  apply stage_strict hu hv
  rw [← add_div]
  exact div_pos (by linarith) hz

end ThreeIndicators
