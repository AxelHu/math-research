import CutOverlaps.PastLightLimit

/-! The mean code price is the genuine spelling entropy less
the expected light-word discount, up to one overhead bit. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical
namespace CutOverlaps.Dictionary.Past
open Transfer Packet Components
variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)
open Phase
variable (u : Space K) {a d : ℕ} {β : ℝ}
open Topology Cells

theorem tariff_nonneg (hp : p.Positive) (hu : ‖u‖ = 1) (inv : invariantLine s u)
    (d : ℕ) (β : ℝ) (w : Word A a) :
    0 ≤ tariff p r norm u d β w := by
  let x := extend w
  let v := (multiply s 0 x).unitaryPart.symm u
  let z := project v (Natural.B s c a x)
  have cap := tariff_fits p r norm u hp hu hu inv
    (show dist u u ≤ period d by rw [dist_self]; exact (period_pos d).le) β a 0 x z
  have inside : compatible s c d v z w := by
    right
    change (2:ℝ)^d * dist z z ≤ _
    rw [dist_self,mul_zero]
    have nn := extent_nn K
    positivity
  have e : tolerance (tariff p r norm u d β w) ≤ 1 :=
    (Finset.single_le_sum (f := fun t : Word A a => tolerance (tariff p r norm u d β t))
      (fun _ _ => (tolerance_pos _).le)
      (show w ∈ Finset.univ.filter (compatible s c d v z) from
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside⟩)).trans cap
  simpa only [Angles.bits_tolerance] using bits_nonneg (tolerance_pos _).le e

theorem mean_tariff (a d : ℕ) (β : ℝ) :
    averagePrice (tariff (a := a) p r norm u d β) p =
      (∫ x, information p a x ∂p.law) + 1 -
      p.law.real (lightEvent p r norm u a d β) * (β*d) := by
  let E := lightEvent p r norm u a d β
  have m : MeasurableSet E := event_meas _ _ _ _ _ _ _
  have e : (fun x => tariff p r norm u d β (block 0 a x)) =
      fun x => information p a x + 1 - E.indicator (fun _ => β*d) x := by
    funext x
    simp only [E,lightEvent,tariff,information,Set.indicator,Set.mem_setOf_eq]
  have it := (information_depends p a).integrable p.law
  rw [averagePrice,←word_mean,e,integral_sub
    (show Integrable (fun x => information p a x + 1) p.law from it.add (integrable_const 1))
    ((integrable_const _).indicator m),integral_add it (integrable_const _),
    integral_const,probReal_univ,one_smul,integral_indicator m,setIntegral_const,smul_eq_mul]

theorem tariff_rate {τ D : ℝ} (pos : 0 < τ) (low : τ < Natural.chi p s)
    (exactDim : Ball.Exact (p.law.map (sight r norm u)) D) (margin : β < D) :
    Tendsto (fun a : ℕ =>
      averagePrice (tariff (a := a) p r norm u (depthAt τ a) β) p / a)
      atTop (𝓝 (Information.sourceRate p - β*τ)) := by
  have wordsRate : Tendsto (fun a : ℕ => (∫ x, information p a x ∂p.law) / a)
      atTop (𝓝 (Information.sourceRate p)) := by
    refine (Information.ordinary_rate p).congr fun a => ?_
    rw [← Natural.normal p (words A a) a,←integral_div]
    simp only [word_score]
  have tiny : Tendsto (fun a : ℕ => 1/(a:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := (wordsRate.add tiny).sub ((light_limit p r norm u pos low exactDim margin).mul
    ((depth_rate pos).const_mul β))
  rw [add_zero,one_mul] at h
  apply h.congr
  intro j
  rw [mean_tariff]
  ring

end CutOverlaps.Dictionary.Past
