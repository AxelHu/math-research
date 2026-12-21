import CutOverlaps.QuotientTransverse

/-! The neighbourhood theorem for actual projected balls. The
operator radius is independent of the terminal ball multiplier.
In particular it applies to all nearby orthogonal quotients. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)


theorem neighbourhood (hp : p.Positive) {Q : Endo K} (inv : respects s Q)
    (cpt : ‖Q‖ ≤ 1) {D b : ℝ}
    (dim : Ball.Exact (p.law.map (shadow r norm Q)) D) (below : b < D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ H : ℝ, 0 < H → ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop,
      ∀ B : Endo K, ‖Q-B‖ ≤ δ → p.law.real (crowded p r norm B k H b) ≤ η := by
  obtain ⟨w,gt,lt⟩ := exists_between below
  obtain ⟨δ,pd,st⟩ := stable_quotient p r norm hp inv cpt dim lt
  refine ⟨δ,pd,?_⟩
  intro H pos η pe
  let C := (extent K+1)*(2*H)
  have pc : 0 < C := mul_pos (add_pos_of_nonneg_of_pos (extent_nn _) zero_lt_one) (by positivity)
  let fee := (Fintype.card (K → Fin 7):ℝ) / Real.log 2
  filter_upwards [st C pc (η/2) (half_pos pe),
    small_bound (sub_pos.mpr gt) (half_pos pe) fee] with k hk cheap B close
  obtain ⟨A₀,ma,out,near⟩ := hk
  let S := crowded p r norm B k H b
  let G := S ∩ A₀
  have ms : MeasurableSet S :=
    measurableSet_lt measurable_const (local_meas _ _ (shadow_meas _ _ _) _)
  have mg := ms.inter ma
  have h : thin p.law (shadow r norm B) G k ((extent K+1)*(2*H)) w :=
    fun _ inc => near B close _ (inc.trans Set.inter_subset_right)
  have lower := transverse_cost p r norm (by positivity) mg h
  have upper := crowded_cost p r norm pos mg
    (show G ⊆ crowded p r norm B k H b from Set.inter_subset_left)
  have g : p.law.real G ≤ η/2 := by
    apply cheap
    unfold fee G
    linarith only [lower.trans upper]
  have inc : S ⊆ G ∪ A₀ᶜ := fun x hx => by
    by_cases a : x ∈ A₀
    · exact Or.inl ⟨hx,a⟩
    exact Or.inr a
  exact (measureReal_mono inc).trans ((measureReal_union_le _ _).trans
    ((add_le_add g out).trans_eq (add_halves η)))

end CutOverlaps.Dictionary.Past.Quotient
