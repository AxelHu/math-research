import EntropySecondOrder.IntegralLimit

/-!
# Passage to a countable convolution factor

The integral of each majorant is a fixed multiple of full-channel
entropy. Thus pointwise convergence and convergence of the entropies
give convergence of the costs, with no moment hypothesis.
-/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder
open EntropyIncrements EntropyIncrements.Gauss

theorem Estimate.limit {a m : ℕ → ℝ} {l h : ℝ}
    (P : ∀ n, Profile (m n)) (B : Profile h)
    {η Q : ℕ → ℝ → ℝ} {y q : ℝ → ℝ}
    (est : ∀ n, Estimate (a n) (P n).M (η n) (Q n))
    (ha : Tendsto a atTop (𝓝 l)) (hm : Tendsto m atTop (𝓝 h))
    (hM : ∀ t, Tendsto (fun n => (P n).M t) atTop (𝓝 (B.M t)))
    (hy : ∀ t, Tendsto (fun n => η n t) atTop (𝓝 (y t)))
    (hq : ∀ t, Tendsto (fun n => Q n t) atTop (𝓝 (q t))) :
    Estimate l B.M y q := by
  let T := fun s n => value (P n).M (η n) (Q n) s
  let U := value B.M y q
  have ht (s t : ℝ) : Tendsto (fun n => T s n t) atTop (𝓝 (U s t)) :=
    ((((hM t).const_sub (1:ℝ)).pow 2).add (hy t)).add ((hq t).const_mul (exp (2*s)))
  have hb (s t : ℝ) : Tendsto (fun n => exp (2*s)*(P n).f t) atTop
      (𝓝 (exp (2*s)*B.f t)) := ((hM t).const_sub 1).const_mul _
  have hh {s : ℝ} (hs : 0 ≤ s) :
      Integrable (U s) ∧ Tendsto (fun n => ∫ t, T s n t) atTop (𝓝 (∫ t, U s t)) := by
    refine between_integrals (fun n => (est n).integrable hs)
      (fun n => (profile_integrable (P n)).const_mul (exp (2*s)))
      ((profile_integrable B).const_mul (exp (2*s)))
      (fun n => (est n).bounds hs) (ht s) (hb s) ?_
    simp only [integral_const_mul, profile_integral]
    exact hm.const_mul _
  constructor
  · intro s hs t
    exact ⟨ge_of_tendsto' (ht s t) fun n => ((est n).bounds hs t).1,
      le_of_tendsto_of_tendsto' (ht s t) (hb s t) fun n => ((est n).bounds hs t).2⟩
  · exact fun hs => (hh hs).1
  · intro s c hs hc
    have hc' := (splice_continuous (show 0 < c by linarith)).comp continuous_exp
    exact le_of_tendsto_of_tendsto'
      ((hc'.continuousAt.tendsto.comp ha).const_mul (exp (2*s)))
      (hc'.continuousAt.tendsto.comp (hh hs).2)
      (fun n => (est n).splice_bound hs hc)

end EntropySecondOrder
