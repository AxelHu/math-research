import CutOverlaps.LocalizedWords
import CutOverlaps.CoreMovement
import CutOverlaps.SlopeDecay

/-! Quantifier order for simultaneous localization. The number q of
disks per unit height is independent of the radius. The two loss
constants may be chosen after that radius. -/

noncomputable section
open Set Filter MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Geometric
open Components Avoid

universe u
variable {A : Type u} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    {g : A → 𝕜 → 𝕜} {I J K : Set 𝕜} [CompactSpace I] [CompactSpace J]
    {r : RegularSystem g I J} {B q : ℕ}

def Localization (p : Process A) (r : RegularSystem g I J)
    (B R : ℕ) (L η : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ b ≤ N, ∀ m : ℕ, R*N ≤ m →
    p.law.real (block 0 m ⁻¹' {H | Localized r B N b L H})ᶜ ≤ η

variable [CompleteSpace 𝕜]

theorem OffDiscs.uniform (off : OffDiscs r B q) (hq : 0 < q)
    (p : Process A) (hp : p.Positive)
    (compact : IsCompact K) (live : K.Nonempty) (sub : K ⊆ I)
    (forward : ∀ a, MapsTo (g a) K K)
    (small : ∀ a, ∀ x ∈ K, ‖deriv (g a) x‖ < 1)
    (moves : ¬ ∃ x ∈ K, ∀ a, g a x = x)
    {η : ℝ} (pos : 0 < η) (le : η ≤ 1) :
    ∃ R : ℕ, 0 < R ∧ ∃ L : ℝ, 0 ≤ L ∧ Localization p r B R L η := by
  have moving := r.moves_of_core compact live (sub.trans r.sub) forward moves
  obtain ⟨C₀,R₀,_,hR₀,budget⟩ := RegularSystem.outer_scale.{u} r p hp (live.mono sub) moving
    (count_nonneg A q B) pos le
  obtain ⟨C,large,T,L,hL,est⟩ := off C₀
  obtain ⟨R,_,decay⟩ := r.decay compact live (sub.trans r.sub) forward small (T+B+C)
  refine ⟨max R₀ R,hR₀.trans_le (le_max_left _ _),L,hL,?_⟩
  filter_upwards [est,eventually_gt_atTop 0] with N all hn
  intro b size m long
  have left := (Nat.mul_le_mul_right N (le_max_left R₀ R)).trans long
  have right := (Nat.mul_le_mul_right N (le_max_right R₀ R)).trans long
  have hm := (Nat.mul_pos hR₀ hn).trans_le left
  obtain ⟨centers,transfer⟩ := (all b size).pull hn hm (decay N m hn right)
  have prob := (budget.narrower large).discs hn (count_discs A hn size hq B)
    isometry_subtype_coe centers left
  exact (measureReal_mono (compl_subset_compl.mpr
    (preimage_mono (fun _ hh => transfer _ hh)))).trans prob

end CutOverlaps.Geometric
