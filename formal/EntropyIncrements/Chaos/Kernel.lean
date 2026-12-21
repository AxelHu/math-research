import EntropyIncrements.Chaos.Density

/-!
# Gaussian correlation on exponential vectors

Both coordinates are pulled back isometrically to the product probability
space. This defines the correlation continuously on all of L², with no
pointwise choice of representatives entering its definition.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace EntropyIncrements.Gauss.Chaos

abbrev PairH := Lp ℝ 2 (std.prod std)

def xVec : H := std_mem.toLp _

def first : H →ₗᵢ[ℝ] PairH :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.fst measurePreserving_fst

def mixed (ρ τ : ℝ) (h : ρ ^ 2 + τ ^ 2 = 1) : H →ₗᵢ[ℝ] PairH :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun z => ρ * z.1 + τ * z.2) (mix_std ρ τ h)

/-- Bilinear Gaussian noise correlation. -/
def corr (ρ τ : ℝ) (h : ρ ^ 2 + τ ^ 2 = 1) (f g : H) : ℝ :=
  ⟪first f, mixed ρ τ h g⟫

lemma corr_one (f g : H) : corr 1 0 (by norm_num) f g = ⟪f, g⟫ := by
  have he : mixed 1 0 (by norm_num) g = first g := by
    apply Lp.ext
    have he' := Lp.coeFn_compMeasurePreserving g (mix_std 1 0 (by norm_num))
    have hf := Lp.coeFn_compMeasurePreserving g
      (show MeasurePreserving Prod.fst (std.prod std) std from measurePreserving_fst)
    exact he'.trans ((by simpa only [one_mul, zero_mul, add_zero] using hf.symm) :
      (⇑g ∘ (fun z : ℝ × ℝ => 1 * z.1 + 0 * z.2)) =ᵐ[std.prod std] ⇑(first g))
  rw [corr, he, first.inner_map_map]

private lemma pull_ae {X : ℝ × ℝ → ℝ} (hm : MeasurePreserving X (std.prod std) std)
    {f : ℝ → ℝ} (hf : MemLp f 2 std) :
    ⇑((Lp.compMeasurePreservingₗᵢ ℝ X hm) (hf.toLp _)) =ᵐ[std.prod std] f ∘ X :=
  (Lp.coeFn_compMeasurePreserving _ hm).trans
    (hm.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)

lemma corr_toLp (ρ τ : ℝ) (h : ρ ^ 2 + τ ^ 2 = 1)
    {f g : ℝ → ℝ} (hf : MemLp f 2 std) (hg : MemLp g 2 std) :
    corr ρ τ h (hf.toLp _) (hg.toLp _) =
      ∫ z : ℝ × ℝ, f z.1 * g (ρ * z.1 + τ * z.2) ∂std.prod std := by
  rw [corr, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [pull_ae measurePreserving_fst hf, pull_ae (mix_std ρ τ h) hg] with z hx hy
  unfold first mixed
  rw [hx, hy, mul_comm]
  rfl

lemma inner_toLp {f g : ℝ → ℝ} (hf : MemLp f 2 std) (hg : MemLp g 2 std) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, f x * g x ∂std := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy, mul_comm]
  rfl

lemma mean_toLp {f : ℝ → ℝ} (hf : MemLp f 2 std) :
    ⟪vec 0, hf.toLp f⟫ = ∫ x, f x ∂std := by
  rw [vec, inner_toLp]
  simp

lemma first_toLp {f : ℝ → ℝ} (hf : MemLp f 2 std) :
    ⟪xVec, hf.toLp f⟫ = ∫ x, f x * x ∂std := by
  simp only [xVec, inner_toLp, mul_comm]

def tilt (t : ℝ) : ℝ := exp (t ^ 2 / 2)

private lemma int_exp (t : ℝ) : (∫ x : ℝ, exp (t * x) ∂std) = tilt t := by
  simpa [tilt, mgf, std] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t

lemma mean_vec (t : ℝ) : ⟪vec 0, vec t⟫ = tilt t :=
  (mean_toLp (exp_mem t)).trans (int_exp t)

lemma first_vec (t : ℝ) : ⟪xVec, vec t⟫ = tilt t * t := by
  rw [vec, xVec, inner_toLp]
  have ht := deriv_mgf (X := fun x : ℝ => x) (μ := std) (t := t) (by simp [std])
  have he : mgf (fun x : ℝ => x) std = fun x => exp (x ^ 2 / 2) := by
    simp [std, mgf_fun_id_gaussianReal]
  rw [← ht, he]
  have hd := ((((hasDerivAt_id' t).pow 2).div_const 2).exp).deriv
  simp only [Pi.pow_apply] at hd
  rw [hd]
  simp only [tilt, Nat.cast_ofNat]
  ring

/-- The generating kernel. Its power series in `ρ` has a rank-one term at each degree. -/
lemma corr_vec (ρ τ : ℝ) (h : ρ ^ 2 + τ ^ 2 = 1) (s t : ℝ) :
    corr ρ τ h (vec s) (vec t) = tilt s * tilt t * exp (ρ * (s * t)) := by
  rw [vec, vec, corr_toLp]
  have hp : (fun z : ℝ × ℝ => exp (s * z.1) * exp (t * (ρ * z.1 + τ * z.2))) =
      fun z : ℝ × ℝ => exp ((s + ρ * t) * z.1) * exp ((τ * t) * z.2) := by
    funext z
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hp, integral_prod_mul (fun x : ℝ => exp ((s + ρ * t) * x))
    (fun y : ℝ => exp ((τ * t) * y)), int_exp, int_exp]
  unfold tilt
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  linear_combination t ^ 2 / 2 * h

end EntropyIncrements.Gauss.Chaos
