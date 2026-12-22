import CutOverlaps.PairCurveCoding
import AnalyticOverlaps.FieldMetric

/-! The pointwise intertwining identity transports every prefix,
the exact product partition and the limiting point. Uniform metric
bounds are needed only on a compact set containing coded points. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts RealMultipliers
namespace CutOverlaps.Curve
open Components History

variable {A : Type*} {Ω U : Set ℂ} {f g : A → ℂ → ℂ} {h k : ℂ → ℂ}
    (F : OpenFamily Ω f) (C : Chart Ω U h k)
    (eq : ∀ i, ∀ z ∈ Ω, g i (h z) = h (f i z))

include F eq in
theorem compose_chart (n : ℕ) (w : Path A) {z : ℂ} (hz : z ∈ Ω) :
    composeMaps g n w (h z) = h (composeMaps f n w z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [composeMaps,composeMaps,Function.comp_apply,Function.comp_apply,eq _ z hz]
    exact ih ((F.letter _).maps hz)

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

include F C eq in
theorem labels : originalLabel f Ω = originalLabel g U := by
  funext n
  apply Cells.ext
  intro w
  ext v
  rw [original_eq,original_eq]
  constructor
  · intro same z hz
    have hz' := C.backward hz
    rw [←C.right hz,compose_chart F eq n v hz',compose_chart F eq n w hz',same hz']
  intro same z hz
  have result := same (C.forward hz)
  rw [compose_chart F eq n v hz,compose_chart F eq n w hz] at result
  have inv := fun (w : Path A) => compose_invariant (fun i => (F.letter i).maps) n w hz
  exact C.left.injOn (inv _) (inv _) result

namespace Coding

variable {o : ℂ} (u : Coding Ω f o)

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
include u in
theorem mem (w : Path A) : codingPoint f o w ∈ Ω := u.sub (u.point w)

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
include F C eq u in
theorem point_eq (v : Coding U g (h o)) (ho : o ∈ Ω) (w : Path A) :
    codingPoint g (h o) w = h (codingPoint f o w) := by
  have target := ((C.hol _ (u.mem w)).continuousAt.tendsto.comp (u.limit o ho w))
  apply tendsto_nhds_unique (v.limit _ (C.forward ho) w)
  exact target.congr' (Eventually.of_forall fun n => (compose_chart F eq n w ho).symm)

omit [Fintype A] [MeasurableSingletonClass A] in
include C u in
theorem metric :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ u.K, ∀ y ∈ u.K,
      dist (h x) (h y) ≤ B * dist x y ∧ dist x y ≤ B * dist (h x) (h y) := by
  have smooth := C.hol.mono u.sub
  obtain ⟨P,pos,upper⟩ := AnalyticOverlaps.Field.compact_upper u.compact smooth
  have live : u.K.Nonempty := ⟨_,u.point (Classical.arbitrary _)⟩
  obtain ⟨D,pd,lower⟩ := AnalyticOverlaps.Field.compact_lower u.compact live smooth
    (C.left.injOn.mono u.sub) (fun _ hz => C.nonzero (u.sub hz))
  refine ⟨max P D⁻¹,lt_max_of_lt_left pos,fun x hx y hy => ?_⟩
  rw [dist_eq_norm,dist_eq_norm]
  refine ⟨(upper y hy x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  rw [le_inv_mul_iff₀ pd]
  exact lower x hx y hy

end Coding
end CutOverlaps.Curve