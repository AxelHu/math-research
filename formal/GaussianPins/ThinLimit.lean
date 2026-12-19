import GaussianPins.ThinPair

/-! End-to-end density in dimension for the two matched projection examples. -/
noncomputable section
open Complex Set Metric MeasureTheory
open scoped NNReal ENNReal
namespace GaussianPins.Thin

private def slope (y : Scales) : ℝ := 1 + (a y:ℝ)/(b y:ℝ)
private lemma slope_bounds (y : Scales) : 1 < slope y ∧ slope y < 2 := by
  have ha : (0:ℝ) < a y := by exact_mod_cast y.2.1
  have hb : (a y:ℝ) < b y := by exact_mod_cast y.2.2.1
  have hpos := ha.trans hb
  have h := (div_lt_one hpos).mpr hb
  have h' := div_pos ha hpos
  unfold slope; constructor <;> linarith

private lemma ln_width (y : Scales) :
    Real.log (m y) = (b y:ℝ)*(k y:ℝ)*Real.log 5 := by simp [m,Real.log_pow]
private lemma ln_height (y : Scales) :
    Real.log (h y) = (a y:ℝ)*(k y:ℝ)*Real.log 5 := by simp [h,Real.log_pow]
private lemma ln_base (y : Scales) :
    Real.log (N y) = Real.log 25 + (b y:ℝ)*(k y:ℝ)*Real.log 5 := by
  rw [N,Real.log_mul (by norm_num) (by exact_mod_cast (m_pos y).ne'),ln_width]
private lemma ln_count (y : Scales) :
    Real.log (m y) + Real.log (h y) ≤ Real.log (M y) ∧
    Real.log (M y) ≤ Real.log 36 + (Real.log (m y) + Real.log (h y)) := by
  have hm : (1:ℝ) ≤ m y := by exact_mod_cast m_pos y
  have hh : (1:ℝ) ≤ h y := by exact_mod_cast h_pos y
  have hmp : (0:ℝ) < m y := zero_lt_one.trans_le hm
  have hhp : (0:ℝ) < h y := zero_lt_one.trans_le hh
  have he : (M y:ℝ)=4*((2*(m y:ℝ)+1)*(2*(h y:ℝ)+1)) := by exact_mod_cast count_eq (m y) (h y)
  have hl : (m y:ℝ)*h y ≤ M y := by rw [he]; nlinarith [mul_nonneg hmp.le hhp.le]
  have hu : (M y:ℝ) ≤ 36*((m y:ℝ)*h y) := by
    have t₁ : 2*(m y:ℝ)+1 ≤ 3*m y := by linarith
    have t₂ : 2*(h y:ℝ)+1 ≤ 3*h y := by linarith
    rw [he]; nlinarith [mul_le_mul t₁ t₂ (by positivity) (by positivity)]
  rw [←Real.log_mul hmp.ne' hhp.ne', ←Real.log_mul (by norm_num) (mul_pos hmp hhp).ne']
  exact ⟨Real.log_le_log (mul_pos hmp hhp) hl,Real.log_le_log ((mul_pos hmp hhp).trans_le hl) hu⟩

private def C : ℝ := Real.log 36 + 2*Real.log 25
private lemma dim_error (y : Scales) {ε : ℝ} (he : C < ε * Real.log (N y)) :
    |(sigma y:ℝ)-slope y| < ε := by
  have hN := Real.log_pos (N_gt y)
  have hl := ln_count y
  have hsb := slope_bounds y
  have h25 : (0:ℝ) < Real.log 25 := Real.log_pos (by norm_num)
  have h36 : (0:ℝ) < Real.log 36 := Real.log_pos (by norm_num)
  have hb : (b y:ℝ) ≠ 0 := by exact_mod_cast (y.2.1.trans y.2.2.1).ne'
  have hiden : slope y * Real.log (N y) =
      slope y * Real.log 25 + (Real.log (m y)+Real.log (h y)) := by
    rw [ln_base,ln_width,ln_height,mul_add]; unfold slope; field_simp
  change |Real.log (M y)/Real.log (N y) - slope y| < ε
  rw [abs_lt]
  unfold C at he
  constructor
  · have hu := mul_le_mul_of_nonneg_right hsb.2.le h25.le
    have hx : (slope y - ε) * Real.log (N y) < Real.log (M y) := by
      rw [sub_mul,hiden]; linarith [hl.1]
    have hh := (lt_div_iff₀ hN).mpr hx
    linarith
  · have hp := mul_nonneg (zero_lt_one.trans hsb.1).le h25.le
    have hx : Real.log (M y) < (ε+slope y)*Real.log (N y) := by
      rw [add_mul,hiden]; linarith [hl.2]
    have hh := (div_lt_iff₀ hN).mpr hx
    linarith

private lemma rational_target {t ε : ℝ} (ht : t ∈ Icc 1 2) (he : 0 < ε) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ |(1+(a:ℝ)/(b:ℝ))-t| < ε := by
  obtain ⟨ht₁,ht₂⟩ := ht
  have h : max 1 (t-ε) < min 2 (t+ε) := by
    apply max_lt <;> apply lt_min <;> linarith
  obtain ⟨v,hv,hv'⟩ := exists_rat_btwn h
  obtain ⟨hu,hl⟩ := max_lt_iff.mp hv
  obtain ⟨hv₂,hr⟩ := lt_min_iff.mp hv'
  have hden : 0 < (v.den:ℝ) := by exact_mod_cast v.den_pos
  have hv₀ : (0:ℝ) < v := by linarith
  have hn : 0 ≤ v.num := (Rat.num_pos.mpr (Rat.cast_pos.mp hv₀)).le
  let p := v.num.toNat
  have ep : (p:ℤ) = v.num := Int.toNat_of_nonneg hn
  have hvp : (v:ℝ) = (p:ℝ)/v.den := by
    have ep' : (p:ℝ) = (v.num:ℝ) := by exact_mod_cast ep
    rw [Rat.cast_def,ep']
  have e₁ : v.den < p := by exact_mod_cast (one_lt_div hden).mp (hvp ▸ hu)
  have e₂ : p < 2*v.den := by exact_mod_cast (div_lt_iff₀ hden).mp (hvp ▸ hv₂)
  refine ⟨p-v.den,v.den,by omega,by omega,?_⟩
  have e : 1+((p-v.den:ℕ):ℝ)/v.den = v := by
    rw [Nat.cast_sub e₁.le,hvp]; field_simp; ring
  rw [e,abs_lt]; constructor <;> linarith

/-- Paper 153, Theorem 1.1: a single dense Gδ works for a matched pair
arbitrarily close to every prescribed dimension in [1,2]. -/
theorem matched_dense_dimensions :
    ∃ G : Set Circle, IsGδ G ∧ Dense G ∧
      ∀ t ∈ Icc (1:ℝ) 2, ∀ ε : ℝ, 0 < ε →
        ∃ s : ℝ≥0, 1 < s ∧ s < 2 ∧ |(s:ℝ)-t| < ε ∧ PairAt G s := by
  obtain ⟨G,hG,hd,hp⟩ := pairs_uniform
  refine ⟨G,hG,hd,?_⟩
  intro t ht ε he
  obtain ⟨a,b,ha,hb,hfit⟩ := rational_target ht (half_pos he)
  have hlog : (0:ℝ) < Real.log 5 := Real.log_pos (by norm_num)
  have epos := mul_pos (half_pos he) hlog
  obtain ⟨k,hk⟩ := exists_nat_gt (max 30 (C/((ε/2)*Real.log 5)))
  have hk₁ : 30 ≤ k := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hk).le
  let y : Scales := ⟨((a,b),k),ha,hb,hk₁⟩
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (ha.trans hb)
  have hk₂ := (div_lt_iff₀ epos).mp (lt_of_le_of_lt (le_max_right _ _) hk)
  have hk₃ : (k:ℝ)*Real.log 5 ≤ Real.log (N y) := by
    rw [ln_base]
    change (k:ℝ)*Real.log 5 ≤ Real.log 25 + (b:ℝ)*k*Real.log 5
    have t₁ : (k:ℝ) ≤ (b:ℝ)*k := by simpa using mul_le_mul_of_nonneg_right hb' (by positivity : (0:ℝ) ≤ k)
    linarith [mul_le_mul_of_nonneg_right t₁ hlog.le, Real.log_pos (by norm_num : (1:ℝ)<25)]
  have eh : C < (ε/2)*Real.log (N y) := by
    linarith [mul_le_mul_of_nonneg_left hk₃ (half_pos he).le,
      show (k:ℝ)*(ε/2*Real.log 5) = ε/2*((k:ℝ)*Real.log 5) by ring]
  have happrox := dim_error y eh
  have hs : |slope y-t| < ε/2 := hfit
  obtain ⟨h₁,h₂⟩ := sigma_range y
  refine ⟨_,h₁,h₂,?_,hp y⟩
  have ht := abs_add_le ((sigma y:ℝ)-slope y) (slope y -t)
  rw [sub_add_sub_cancel] at ht
  linarith

end GaussianPins.Thin
