import SeparatedIndicators.Projection

/-!
A tied merge changes the two suffix support coefficients by a positive
multiple of the normal vector (-tau,1). Its multiplier determines its
required marginal probability in any optimal mixture.
-/

noncomputable section
namespace SeparatedIndicators

variable {q w a b τ : ℝ}

theorem tied_total (hw : 0 < w) (ha : 0 < a) (ht : 0 < τ)
    (he : (w+τ)^q = 1+τ^q) (hb : b = τ*a) :
    (w*a+b)^q = a^q+b^q := by
  rw [hb,← add_mul,Real.mul_rpow (by positivity) ha.le,he,add_mul,one_mul,
    Real.mul_rpow ht.le ha.le]

theorem tied_delta (hq : 1 < q) (hw : 0 < w) (ha : 0 < a) (ht : 0 < τ)
    (he : (w+τ)^q = 1+τ^q) (hb : b = τ*a) :
    0 < (w*a+b)^(q-1)-b^(q-1) ∧
    w*(w*a+b)^(q-1)-a^(q-1) = -τ*((w*a+b)^(q-1)-b^(q-1)) := by
  have hb' : 0 < b := hb.symm ▸ mul_pos ht ha
  have hz : 0 < w*a+b := by positivity
  constructor
  · apply sub_pos.mpr
    exact Real.rpow_lt_rpow hb'.le (lt_add_of_pos_left b (mul_pos hw ha)) (sub_pos.mpr hq)
  have hm : (w*a+b)*(w*a+b)^(q-1) = a*a^(q-1) + b*b^(q-1) := by
    rw [Real.rpow_sub_one hz.ne',Real.rpow_sub_one ha.ne',Real.rpow_sub_one hb'.ne',
      mul_div_cancel₀ _ hz.ne',mul_div_cancel₀ _ ha.ne',mul_div_cancel₀ _ hb'.ne']
    exact tied_total hw ha ht he hb
  have hn := congrArg (fun x : ℝ => x*(w*a+b)^(q-1)) hb
  have hs := congrArg (fun x : ℝ => x*b^(q-1)) hb
  apply mul_left_cancel₀ ha.ne'
  linarith only [hm,hn,hs]

theorem aggregate_edge {ι : Type*} [Fintype ι] (π : ι → ℝ) (selected : ι → Prop)
    [DecidablePred selected] (V Z : ℝ) (hp : ∑ i, π i = 1) :
    ∑ i, π i*(if selected i then Z else V) =
      V + (∑ i, if selected i then π i else 0)*(Z-V) := by
  calc
    _ = ∑ i, (π i*V + (if selected i then π i else 0)*(Z-V)) := by
      apply Finset.sum_congr rfl
      intro i _
      split <;> ring
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,hp,one_mul]

theorem adjacent_capacity {ι : Type*} [Fintype ι] {π : ι → ℝ}
    {left right : ι → Prop} [DecidablePred left] [DecidablePred right]
    (hπ : ∀ i, 0 ≤ π i) (hp : ∑ i, π i = 1) (hd : ∀ i, left i → ¬right i) :
    (∑ i, if left i then π i else 0) + (∑ i, if right i then π i else 0) ≤ 1 := by
  rw [← Finset.sum_add_distrib,← hp]
  apply Finset.sum_le_sum
  intro i _
  by_cases hl : left i
  · simp [hl,hd i hl]
  by_cases hr : right i <;> simp [hl,hr,hπ]

theorem two_pool_loss (x y t : ℝ) :
    x^2+y^2-(x+t*y)^2/(1+t^2) = (y-t*x)^2/(1+t^2) := by
  have hn : 0 < 1+t^2 := by positivity
  field_simp
  ring

end SeparatedIndicators
