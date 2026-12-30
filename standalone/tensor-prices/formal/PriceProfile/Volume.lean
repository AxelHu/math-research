module

public import PriceProfile.Cube

/-!
# Inversion on the separation event for product Lebesgue measure

This is the signed integral itself, over the set of all labeled cut
positions that hit every gap. The integrand is the mixed derivative
divided by the factorial of the number of positions.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Profile

open MeasureTheory

theorem measurable_eachGap {ι : Type*} [Fintype ι] (a b : Point ι) :
    MeasurableSet (eachGap a b) := by
  rw [eachGap,Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun j => measurableSet_Ioc.preimage (measurable_pi_apply j)

variable {n : ℕ} {c d : ℝ}

theorem eachGap_subset_cube {a b : Point (Fin n)} (hd : DisjointGaps a b)
    (hab : ∀ i, c ≤ a i ∧ a i ≤ b i ∧ b i ≤ d) :
    eachGap a b ⊆ cube n c d := by
  intro z hz
  obtain ⟨π,hπ⟩ := hd.box.mp hz
  intro i _
  exact Set.Ioc_subset_Ioc (hab (π i)).1 (hab (π i)).2.2 (hπ i (by simp))

theorem integrable_cube {G : FieldOn (Fin n)} (hg : Continuous G) :
    IntegrableOn G (cube n c d) := by
  have he : cube n c d ⊆ Set.Icc (fun _ => c) (fun _ => d) := by
    intro z hz
    exact ⟨fun i => (hz i (Set.mem_univ _)).1.le,fun i => (hz i (Set.mem_univ _)).2⟩
  exact hg.integrableOn_Icc.mono_set he

variable {F G : FieldOn (Fin (n+1))} {x : Point (Fin (n+1))} {τ : ℝ}

/-- Fubini only needs joint integrability on the ambient cube. -/
theorem volume_to_cutIntegral (hx : Monotone x) (hw : x (Fin.last n) ≤ x 0 + τ)
    (hi : IntegrableOn G (cube (n+1) (x 0) (x 0 + τ))) :
    (∫ z in eachGap x (right τ x), ((n+1).factorial : ℝ)⁻¹ * G z) =
      cutIntegral τ x G := by
  have hcd := (hx (Fin.zero_le _)).trans hw
  have hm := measurable_eachGap x (right τ x)
  have hs := eachGap_subset_cube (gaps_disjoint hx τ) (gaps_inside hx hw)
  have hg : IntegrableOn (fun z => ((n+1).factorial : ℝ)⁻¹ * G z)
      (cube (n+1) (x 0) (x 0 + τ)) := Integrable.const_mul hi _
  have he := cube_integral hcd _ x (hg.indicator hm)
  rw [setIntegral_indicator hm,Set.inter_eq_right.mpr hs] at he
  exact he

/-- The normalized signed integral of the separator event is exactly
twice F at the original angles. No positivity condition on F is needed. -/
theorem Mixed.volume_eq (h : Mixed (List.finRange (n+1)) F G) (hm : Even (n+1))
    (hp : PeriodicIn τ F) (hz : Vanishes F)
    (hs : ∀ (π : Equiv.Perm (Fin (n+1))) y, F (y ∘ π) = F y)
    (hg : Continuous G) (hx : Monotone x) (hw : x (Fin.last n) ≤ x 0 + τ) :
    (∫ z in eachGap x (right τ x), ((n+1).factorial : ℝ)⁻¹ * G z) = 2 * F x :=
  (volume_to_cutIntegral hx hw (integrable_cube hg)).trans
    (h.cutIntegral_eq hm hp hz hs hx hw)

end PhasePrices.Profile
