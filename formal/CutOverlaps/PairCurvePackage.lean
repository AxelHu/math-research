import CutOverlaps.PairCurveRecovery

/-! The support need only contain the coded points of the
realization. The angular presentation may use a larger compact
core in the plane. -/

noncomputable section
open Set Filter Topology Metric MobiusOverlaps.Cuts
namespace CutOverlaps.Curve
open TestGeometry GroupGain Components

variable {A 𝕜 : Type*} [Nonempty A] [RCLike 𝕜] {f : A → 𝕜 → 𝕜} {Z : Set 𝕜}
    {l b m n : ℕ} (d : Distortion.Data f Z) {x y : 𝕜}

variable (L : Bool → Word A l) (origin : (0:𝕜) ∈ Z)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {E : Set 𝕜}
    (r : Realized f E Unit) (coded : ∀ y, (r.observation.point y).val ∈ Z)
    (p : Process A) (hp : p.Positive)

include d origin coded hp

theorem packets (sep : (scalar f Z L).Separated) : Curve.Hypothesis r p L := by
  have inc := (scalar f Z L).increments d ⟨_,origin⟩ p hp sep
  intro δ pos
  have tiny : min δ (1/2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨c,hc,C,step⟩ := inc _ (lt_min pos (by norm_num)) tiny
  refine ⟨c,hc,?_⟩
  intro n _
  obtain ⟨D,upper⟩ := lengths d n C
  refine ⟨D,?_⟩
  filter_upwards [step,eventually_gt_atTop 0] with N gain hN
  obtain ⟨b,big,size,close,error⟩ := upper N hN
  refine ⟨b,size,term f L b,?_,?_,?_⟩
  · intro a
    have e : (fun x => term f L b a false x - term f L b a true x) =
        (fun x : Word A b => signal f L a.1 (product f x (product f a.2 0))) :=
      funext (gap d L origin a)
    rw [e]
    intro Y _ _ _ μ _ x small
    exact gain b big a.1 _ (forward d a.2 origin) μ x (small.trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) 1) (Nat.cast_nonneg N)))
  · intro y u v same
    exact (tight d L u v same (coded y)).trans close
  intro y
  obtain ⟨offset,bound⟩ := recovery d L origin b n (coded y)
  exact ⟨offset,fun w => (bound w).trans error⟩

theorem angles (ne : L false ≠ L true) (sep : (scalar f Z L).Separated) :
    Geometric.FiniteAngles p r.observation (Angles.modulus 𝕜) :=
  Curve.grouped_angles r p hp L ne (packets d L origin r coded p hp sep)

end CutOverlaps.Curve
