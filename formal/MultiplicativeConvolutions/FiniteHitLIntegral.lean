import MultiplicativeConvolutions.CalendarGridList
import MultiplicativeConvolutions.FiniteGridObservationEntropy

/-! Under a finite list of labels, inverse label weights integrate to at
most the list size, even when some allowed labels have probability zero. -/
noncomputable section
namespace MultiplicativeConvolutions.FiniteHitLIntegral

open Set MeasureTheory
open MultiplicativeConvolutions.CalendarGridList
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open scoped Classical ENNReal BigOperators

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSingletonClass A]
  (Q : Measure X) [IsFiniteMeasure Q] (f : X→A)

def inverseHitWeight (L : Finset A) (x : X) : ℝ≥0∞ :=
  if f x∈L then (Q (f ⁻¹' {f x}))⁻¹ else 0

theorem inverseHitWeight_lintegral_le (hf : Measurable f) (L : Finset A) :
    (∫⁻ x,inverseHitWeight Q f L x ∂Q)≤(L.card:ℝ≥0∞) := by
  let h (a : A) := (f ⁻¹' {a}).indicator (fun _=>(Q (f ⁻¹' {a}))⁻¹)
  have hM (a : A) : Measurable (h a) :=
    measurable_const.indicator (hf (measurableSet_singleton a))
  have hEq : inverseHitWeight Q f L=(fun x=>∑ a∈L,h a x) := by
    funext x
    unfold inverseHitWeight
    by_cases hx : f x∈L
    · rw [if_pos hx,Finset.sum_eq_single (f x)]
      · simp [h]
      · intro b _ hb
        simp [h,Ne.symm hb]
      · intro H
        exact False.elim (H hx)
    · rw [if_neg hx,Finset.sum_eq_zero]
      intro b hb
      have hne : f x≠b := fun H=>hx (H ▸ hb)
      simp [h,hne]
  rw [hEq,lintegral_finset_sum _ (fun a _=>hM a)]
  have hA (a : A) : (∫⁻ x,h a x ∂Q)≤1 := by
    unfold h
    rw [lintegral_indicator_const (hf (measurableSet_singleton a))]
    by_cases hz : Q (f ⁻¹' {a})=0
    · simp [hz]
    · exact (ENNReal.inv_mul_cancel hz (measure_ne_top Q _)).le
  exact (Finset.sum_le_sum (fun a _=>hA a)).trans_eq (by simp)

omit [IsFiniteMeasure Q] in
theorem measurable_inverseHitWeight [Countable A] (hf : Measurable f) (L : Finset A) :
    Measurable (inverseHitWeight Q f L) := by
  exact (measurable_of_countable (fun a : A=>if a∈L then (Q (f ⁻¹' {a}))⁻¹ else 0)).comp hf

theorem inverseHitWeight_product_step {Y : Type*} [MeasurableSpace Y] [Countable A]
    (hf : Measurable f) (R : Measure Y) [SFinite R] (L : Finset A) (G : X×Y→ℝ≥0∞)
    (hG : Measurable G) (H : ℝ≥0∞) (hTail : ∀ x,(∫⁻ y,G (x,y) ∂R)≤H) :
    (∫⁻ z,inverseHitWeight Q f L z.1*G z ∂Q.prod R)≤(L.card:ℝ≥0∞)*H := by
  have hm := measurable_inverseHitWeight Q f hf L
  have hg : Measurable (fun z : X×Y=>inverseHitWeight Q f L z.1*G z) := (hm.comp measurable_fst).mul hG
  rw [lintegral_prod _ hg.aemeasurable]
  calc
    _ ≤ ∫⁻ x,inverseHitWeight Q f L x*H ∂Q := by
      apply lintegral_mono
      intro x
      let v (y : Y) := G (x,y)
      have hv : Measurable v := hG.comp (measurable_const.prodMk measurable_id)
      change (∫⁻ y,inverseHitWeight Q f L x*v y ∂R)≤ inverseHitWeight Q f L x*H
      rw [lintegral_const_mul _ hv]
      exact mul_le_mul_right (hTail x) _
    _ = (∫⁻ x,inverseHitWeight Q f L x ∂Q)*H := lintegral_mul_const H hm
    _ ≤ _ := mul_le_mul_left (inverseHitWeight_lintegral_le Q f hf L) _

variable {J : Type*} [Fintype J]

def allowedGridWords (K M : ℕ) (q : ℝ) (y : J→ℝ) : Finset (GridWord J K) :=
  (candidates (M+2) (gridIndex q y)).image (fun v j=>clipCoordinate K (v j))

theorem allowedGridWords_card (K M : ℕ) (q : ℝ) (y : J→ℝ) :
    (allowedGridWords K M q y).card≤(2*(M+2)+1)^(Fintype.card J) :=
  Finset.card_image_le.trans_eq (candidates_card _ _)

theorem floorWord_mem_allowedGridWords (K M : ℕ) {q t ε : ℝ}
    (hq : 0<q) (ht : 0≤t) (hqt : q*t≤1) (hr : q*ε≤1)
    (x z y : J→ℝ) (hz : ∀ j,|z j|≤M) (hHit : ∀ j,|x j+t*z j-y j|≤ε) :
    floorWord K (fun j=>q*x j)∈allowedGridWords K M q y := by
  unfold allowedGridWords
  apply Finset.mem_image.mpr
  exact ⟨gridIndex q x,gridIndex_from_affine_hit hq ht hqt x z y hr M hz hHit,rfl⟩

end MultiplicativeConvolutions.FiniteHitLIntegral
