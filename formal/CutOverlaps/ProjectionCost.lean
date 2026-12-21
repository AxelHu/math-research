import CutOverlaps.ProjectionQuote

/-! The cross-law lower bound uses an insured code on the projected
alphabet. No comparison of individual probabilities is used. -/
noncomputable section
open Finset MeasureTheory
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet
open Transfer Cells

variable {K : Type*} [Fintype K]
variable {F : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype F] (P : Measure F) [IsProbabilityMeasure P]
    (X : F → Space K) (k : ℕ) (δ : ℝ)

def sizeBound (K : Type*) [Fintype K] := Tariff.dim K * (1+4*extent K)
def discount (K : Type*) [Fintype K] := 1 + sizeBound K + blur K

theorem symbol_size (u : Mode K) {x : Space K} (small : mesh 1 x = 0) :
    Tariff.size (symbol k u x) / 2^k ≤ sizeBound K := by
  have ground : (Natural.grid K).cell 0 x = (Natural.grid K).cell 0 0 := by
    funext j
    have a := congrFun small j
    simpa [Natural.label,mesh] using a
  have b : (2:ℝ)^0 * dist x 0 ≤ extent K := (Natural.grid K).small _ _ _ ground
  have c : (2:ℝ)^k * dist (snap k x) x ≤ extent K :=
    (Natural.grid K).small _ _ _ (same_snap _ _)
  have d : dist (snap k x) x ≤ extent K :=
    (le_mul_of_one_le_left dist_nonneg (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans c
  have e := view_dist u (snap k x) 0
  rw [view_zero] at e
  have h : dist (view u (snap k x)) 0 ≤ 4*extent K := by
    rw [pow_zero,one_mul] at b
    linarith only [b,d,e,dist_triangle (snap k x) x 0]
  have eq : Tariff.diff (0+k) (view u (snap k x)) 0 = symbol k u x := by
    funext j
    simp [Tariff.diff,symbol,Natural.label]
  rw [←eq]
  refine (Tariff.divided_difference _ _ _ _).trans ?_
  rw [pow_zero,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h) Tariff.dim_nn

variable {G : Type*} [MeasurableSpace G] [MeasurableSingletonClass G] [Fintype G]
    (Q : Measure G) [IsProbabilityMeasure Q] (Y : G → Space K)

theorem quote_lower (small : ∀ i, mesh 1 (Y i) = 0) :
    depthValue Q Y k δ + 2*δ*k ≤ (∫ i, quote P X k δ (Y i) ∂Q) + discount K := by
  let u := chosen P X k δ
  let f i := symbol k u (X i)
  let g i := symbol k u (Y i)
  have e := Tariff.estimate Q g (density_ok P f) k
  have h : (∫ i, Tariff.size (g i) ∂Q) / 2^k ≤ sizeBound K := by
    rw [←integral_div]
    refine le_trans (integral_mono (μ := Q) Integrable.of_finite Integrable.of_finite
      (g := fun _ => sizeBound K) fun i => symbol_size k u (small i)) ?_
    rw [integral_const,probReal_univ,one_smul]
  have near := H_close Q k (fun i => view u (Y i)) (fun i => view u (snap k (Y i)))
    (fun _ => view_near _ _ _)
  change _ ≤ price Q g + blur K at near
  change _ ≤ (∫ i, Tariff.capped (Tariff.limit K k) (density P f (g i)) + bonus k δ u ∂Q) + _
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const,probReal_univ,
    one_smul,discount]
  linarith only [view_floor Q Y k δ u,near,e,h]

end CutOverlaps.Dictionary.Packet
