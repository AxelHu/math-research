import CutOverlaps.PacketHistory

/-! Averaging over all realised fine histories gives a lower bound
for an actual entropy increment. No model distribution remains. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open MeasureTheory Transfer
variable {E L K F : Type*} [Fintype K] {m : ℕ}
    [MeasurableSpace F] [MeasurableSingletonClass F] [Fintype F]
    (P : Measure F) [IsProbabilityMeasure P] (X : F → Space K)
    (p : Fin m → Law E) (f : Fin m → E → L) (Y : Fin m → E → Space K)

theorem marginal_income (c : F → ℝ) (a : Samples p → ℝ) (e : F → ℝ) (w q B : ℝ) :
    (∫ z, (c z.1 + w*(a z.2-q) - e z.1 - B) ∂P.prod (Narrow.copies p)) =
      (∫ x, c x ∂P) + w*((∫ y, a y ∂Narrow.copies p)-q) - (∫ x, e x ∂P) - B := by
  let Q := P.prod (Narrow.copies p)
  have fst (g : F → ℝ) : (∫ z, g z.1 ∂Q) = ∫ x, g x ∂P := by
    rw [←integral_map measurable_fst.aemeasurable
      (Integrable.of_finite (f := g)).aestronglyMeasurable,(Grid.fst_law _ _).map_eq]
  have snd : (∫ z, a z.2 ∂Q) = ∫ y, a y ∂Narrow.copies p := by
    have h : MeasurePreserving Prod.snd Q (Narrow.copies p) :=
      ⟨measurable_snd,Measure.snd_prod⟩
    rw [←integral_map measurable_snd.aemeasurable
      (Integrable.of_finite (f := a)).aestronglyMeasurable,h.map_eq]
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,integral_const_mul,
    integral_sub Integrable.of_finite Integrable.of_finite,integral_const,integral_const,
    probReal_univ,one_smul,one_smul,fst c,fst e,snd]

def current_gap (u k : ℕ) (δ : ℝ) (e : F → ℝ) :=
  ∀ x, 0 < P.real ((observation u X).atPoint x) →
    gap (current P X u x).mass (currentCell P X u x) k δ (e x)

theorem packet_income [Nonempty K] {t u b k : ℕ} {δ q : ℝ} {e : F → ℝ}
    (a : Samples p → ℝ) (hc : current_gap P X u k δ e) (hδ : 0 ≤ δ)
    (hb : 2 * Fintype.card K * 2^k ≤ 2^b)
    (hf : diameter p f Y (t+u+b)) (ha : ∀ y, a y-q ≤ 1)
    (enough : ∀ y, q < a y → (4:ℝ)^b ≤ totalVariance p f Y (t+u+b) y) :
    increment P u k X + 2*δ*k*((∫ y, a y ∂Narrow.copies p)-q) -
      (∫ x, e x ∂P) - overhead (Fintype.card K) ≤
      increment (P.prod (Narrow.copies p)) u k (combined X p Y t) := by
  rw [←mean_current,←marginal_income]
  apply averaged_bound _ (history X p f u)
  intro z live
  rw [realised_bound _ _ _ live (conditional P X p f Y t u z live)]
  have h := current_live P X p f live
  have single : oneCell (currentCell P X u z.1) := fun i j =>
    (current_inside P X h i).trans (current_inside P X h j).symm
  have h₀ := blocks_zero p f Y (t+u) z.2
  have h₁ := blocks_short p f Y (u := t+u) hf hb z.2
  refine realised_gain _ _ h₀ h₁ single (hc z.1 h) hδ (ha z.2) ?_ _ _
    (decomposition P X p f Y t u z)
  intro hit
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (4:ℝ)^b)
  rw [mul_one,blocks_trace]
  exact enough z.2 hit

end CutOverlaps.Dictionary.Packet
