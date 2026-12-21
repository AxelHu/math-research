import CutOverlaps.PastLight

/-! The light-word discount is paid for by a single projected
ball. All undiscounted words together cost at most half the budget. -/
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
open Finset
variable (hp : p.Positive)

def tariff (d : ℕ) (β : ℝ) (w : Word A a) :=
  bits (wordProb p w) + 1 - if light p r norm u d β w then β*d else 0

omit [Nonempty A] [Fintype A] in
theorem mass_words (T : Finset (Word A a)) :
    ∑ w ∈ T, wordProb p w = p.law.real {x | block 0 a x ∈ T} := by
  have eq : {x | block 0 a x ∈ T} = ⋃ w ∈ T, cylinder 0 w := by
    ext x
    simp [MobiusOverlaps.Cuts.cylinder]
  have dis : Set.PairwiseDisjoint (↑T : Set (Word A a)) (cylinder 0) := by
    intro i _ j _ ne
    exact Set.disjoint_left.mpr fun x hx hy => ne
      ((show block 0 a x = i from hx).symm.trans hy)
  rw [eq,measureReal_biUnion_finset dis (fun _ _ => cylinder_measurable _ _)]
  rfl

include hp in
theorem code_weight (d : ℕ) (β : ℝ) (w : Word A a) :
    tolerance (tariff p r norm u d β w) =
      wordProb p w / 2 * (if light p r norm u d β w then (tolerance (β*d))⁻¹ else 1) := by
  have pos : 0 < wordProb p w := p.cylinder_pos hp w
  have eq : tolerance (bits (wordProb p w)) = wordProb p w := by
    apply le_antisymm
    · apply (Ball.order (tolerance_pos _) pos).mp
      rw [Angles.bits_tolerance]
    apply (Ball.order pos (tolerance_pos _)).mp
    rw [Angles.bits_tolerance]
  have half : tolerance 1 = 1/2 := by
    simpa using (tolerance_nat 1)
  rw [tariff,sub_eq_add_neg,Grid.tolerance_add,Grid.tolerance_add,eq,half]
  split
  · rw [show tolerance (-(β*d)) = (tolerance (β*d))⁻¹ by
      unfold tolerance
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]]
    ring
  simp [tolerance]
  ring

include hp in
theorem tariff_fits (hu : ‖u‖ = 1) {v : Space K} (hv : ‖v‖ = 1)
    (inv : invariantLine s u) (close : dist u v ≤ period d) (β : ℝ) (a : ℕ) :
    permits s c d (tariff (a := a) p r norm u d β) v := by
  intro j x z
  let T : Finset (Word A a) :=
    univ.filter (compatible s c d ((multiply s j x).unitaryPart.symm v) z)
  let L := light p r norm u d β (a := a)
  let q := tolerance (β*d)
  have hq : 0 < q := tolerance_pos _
  have all : ∑ w ∈ T, wordProb p w ≤ 1 := by
    rw [mass_words]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have small : ∑ w ∈ T.filter L, wordProb p w ≤ q := by
    rw [mass_words]
    simpa only [T,L,mem_filter,mem_univ,true_and,window] using
      light_total p r norm u hu hv inv close j x z a (β := β)
  have eq : ∑ w ∈ T, (if L w then wordProb p w else 0) ≤ q := by
    rwa [←sum_filter]
  calc
    _ ≤ ∑ w ∈ T, (wordProb p w / 2 + (if L w then wordProb p w else 0) / q / 2) := by
      apply sum_le_sum
      intro w _
      rw [code_weight p r norm u hp]
      have n : 0 ≤ wordProb p w := measureReal_nonneg
      change wordProb p w / 2 * (if L w then q⁻¹ else 1) ≤ _
      split
      · rw [div_eq_mul_inv (wordProb p w) q]
        linarith only [n]
      simp
    _ ≤ 1 := by
      rw [sum_add_distrib,←sum_div,←sum_div,←sum_div]
      linarith only [all,(div_le_one hq).mpr eq]

end CutOverlaps.Dictionary.Past
