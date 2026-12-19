import ConditionalPowers.OriginalWindowAverage
import ConditionalPowers.BandLimit
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace ConditionalPowers.OriginalWindowCriterion
open TubeGridLabels WindowLayer BandLimit
/-- Eventual word-weighted band bounds on each actual frequency window
give, for almost every original parameter, one successful stop before the
sum over all fine source words, at every sufficiently large frequency. -/
theorem ae_stop {b L:ℕ} [Nonempty (Fin L)] (μ:Measure (E b)) (cost:ℕ→Fin L→E b→ℝ≥0∞)
    (M D K:ℝ≥0∞) (hM:M<∞) (hD:D<∞) (hK:K<∞) (c:ℝ) (hc:0<c)
    (hm:∀ n i,AEMeasurable (cost n i) μ) (cap:∀ n i x,cost n i x≤M)
    (layers:∀ᶠ n:ℕ in atTop,∃ (a:ℕ→Layer b) (B:Set (E b)),
      μ=(∑ i∈Finset.range L,total (a i))+μ.restrict B ∧
      (∑ i∈Finset.range L,weight (a i))≤(L:ℝ≥0∞) ∧
      μ B≤K*((2:ℝ≥0∞)^n)^(-c) ∧ ∀ i:Fin L,∀ j∈(a i).keys,
        (∫⁻ x,cost n i x ∂(a i).law j)≤D*((2:ℝ≥0∞)^n)^(-c)):
    ∀ᵐ x ∂μ,∀ᶠ n:ℕ in atTop,∃ i:Fin L,cost n i x≤((2:ℝ≥0∞)^n)^(-(c/2)):=by
  classical
  obtain ⟨N,hN⟩:=eventually_atTop.mp layers
  let f:=fun (n:ℕ) (x:E b)=>if N≤n then ⨅ i,cost n i x else 0
  let A:=(L:ℝ≥0∞)*D+M*K
  have hA:A≠∞:=ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) hD.ne,ENNReal.mul_ne_top hM.ne hK.ne⟩
  have hf (n:ℕ):AEMeasurable (f n) μ:=by
    by_cases hn:N≤n
    · simp only [f,if_pos hn];exact AEMeasurable.iInf (hm n)
    · simp only [f,if_neg hn];exact aemeasurable_const
  have mean (n:ℕ):(∫⁻ x,f n x ∂μ)≤A*(decay c)^n:=by
    by_cases hn:N≤n
    · obtain ⟨a,B,dec,W,loss,loc⟩:=hN n hn
      rw [←band_decay_power]
      simp only [f,if_pos hn]
      exact (OriginalWindowAverage.mean μ a B dec (cost n) M _ (cap n) loc).trans (by
        dsimp only [A];rw [add_mul,mul_assoc,mul_assoc]
        exact add_le_add (mul_le_mul_left W _) (mul_le_mul_right loss _))
    · simp [f,hn]
  have hab:decay c<decay (c/2):=ENNReal.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num) (by linarith)
  apply (LocalCriterion.ae_geometric_of_integral μ f hA hab (decay_lt_one (half_pos hc)) hf mean).mono
  intro x h;filter_upwards [h,eventually_ge_atTop N] with n hn ht
  obtain ⟨i,_,hi⟩:=Finset.exists_min_image (Finset.univ:Finset (Fin L)) (fun i=>cost n i x) Finset.univ_nonempty
  rw [band_decay_power]
  have hh:cost n i x≤⨅ j,cost n j x:=le_iInf fun j=>hi j (Finset.mem_univ _)
  exact ⟨i,hh.trans (by simpa only [f,if_pos ht] using hn.le)⟩
#print axioms ae_stop
end ConditionalPowers.OriginalWindowCriterion
