import SparseReturns.Packing

/-!
# A common information budget for all witnesses

One event may admit unrelated decoders at its different sample points.
Only the finite window, alphabet, reference law and lower bound are shared.
-/

open Real Finset MeasureTheory FibreEntropy Filter

namespace SparseReturns
noncomputable section

variable {U V W A J Ω : Type*} [Fintype U] [Fintype V] [Fintype W]
    [Fintype A] [Fintype J]

/-- A property of one finite string, tested against every reference law. -/
def Rich (b : W → A) (L : ℝ) : Prop :=
  ∀ w : A → ℝ, (∀ a, 0 ≤ w a) → (∑ a, w a = 1) →
    (∀ i, 0 < w (b i)) → L ≤ ∑ i, cost w (b i)

theorem rich_of_packed [Nonempty V] [Nonempty J] {b : W → A}
    {e : J → U → W} (he : ∀ j, Function.Injective (e j))
    {p : U → V → W}
    (hp : Function.Injective
      (fun r : U × V => (p r.1 r.2, fun j => b (e j r.1))))
    {R L : ℝ} (hR : 0 < R)
    (hbound : R * Fintype.card W ≤ (Fintype.card U : ℝ) * Fintype.card V)
    (hL : (Fintype.card J : ℝ)*L ≤ (Fintype.card U : ℝ)*log R) :
    Rich b L := by
  intro w hw hs ha
  have hc : ∀ i, 0 ≤ cost w (b i) := by
    intro i
    have h := Finset.single_le_sum (s := Finset.univ) (fun a _ => hw a)
      (Finset.mem_univ (b i))
    exact cost_nonneg (ha i) (h.trans_eq hs)
  have ht := packed_information (c := fun u j => b (e j u))
    hw hs hp (fun _ _ => ha _) hR hbound
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Fintype.card_pos (α := J)) : (0:ℝ)<_)
  refine (hL.trans ht).trans ?_
  rw [Finset.sum_comm]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun j _ => sum_injective (he j) hc

theorem rich_event [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → A} (hf : Observation f)
    {b : W → Ω → A} (hb : ∀ i, Observation (b i))
    (hm : ∀ i a, mass μ (b i) a = mass μ f a)
    {s : Set Ω} (hs : MeasurableSet s)
    {L : ℝ} (h : ∀ x ∈ s, Rich (fun i => b i x) L) :
    μ.real s * L ≤ (Fintype.card W : ℝ) * entropy μ f := by
  let w := mass μ f
  let C : Ω → ℝ := fun x => ∑ i, cost w (b i x)
  have hi : ∀ i, Integrable (fun x => cost w (b i x)) μ :=
    fun i => (hb i).integrable μ (cost w)
  have he : ∫ x, C x ∂μ = (Fintype.card W : ℝ) * entropy μ f := by
    unfold C
    rw [integral_finset_sum _ (fun i _ => hi i)]
    have hu : ∀ i, (∫ x, cost w (b i x) ∂μ) = entropy μ f := by
      intro i
      rw [(hb i).integral μ (cost w)]
      simp only [hm, cost, w, entropy]
    simp only [hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : ∀ᵐ x ∂μ, ∀ i, 0 < w (b i x) := by
    rw [ae_all_iff]
    intro i
    simpa only [w, hm] using mass_positive_ae μ (b i)
  rw [← he, ← smul_eq_mul, ← integral_indicator_const L hs]
  apply integral_mono_ae ((integrable_const _).indicator hs)
    (integrable_finset_sum _ (fun i _ => hi i))
  filter_upwards [hpos] with x hx
  by_cases hsx : x ∈ s
  · rw [Set.indicator_of_mem hsx]
    exact h x hsx w (mass_nonneg _ _) (hf.sum_mass μ) hx
  · rw [Set.indicator_of_notMem hsx]
    refine Finset.sum_nonneg fun i _ => cost_nonneg (hx i) ?_
    have hu := Finset.single_le_sum (s := Finset.univ)
      (fun a _ => mass_nonneg μ f a) (Finset.mem_univ (b i x))
    exact hu.trans_eq (hf.sum_mass μ)

end
end SparseReturns
