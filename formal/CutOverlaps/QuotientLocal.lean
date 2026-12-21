import CutOverlaps.QuotientIntersection

/-! A strict gap for each nonzero invariant subspace suffices.
At a fixed normal we use precisely the span of its backwards orbit,
and only one application of the gap assumption. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

open Module

def quotientGap (D : ℝ) :=
  ∀ V : Plane K, V ≠ ⊥ → invariant s V →
    ∃ E : ℝ, D < (finrank ℝ V:ℝ) + E ∧
      Ball.Exact (p.law.map (shadow r norm (perpendicular V))) E

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem orbit_nonempty (s : A → RatioMark K) (u : Axis K) :
    Nonempty (Fin (finrank ℝ (plane s u))) := by
  have pos : 0 < finrank ℝ (plane s u) :=
    finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr (plane_ne s u))
  exact ⟨⟨0,pos⟩⟩

theorem local_decay (hp : p.Positive) {D : ℝ}
    (dim : Ball.Exact (Natural.image r norm p) D)
    (gap : quotientGap p r norm D) (centre : Axis K) :
    ∃ (f : Fin (finrank ℝ (plane s centre)) → Prefix A) (t ρ : ℝ),
      D-1 < t ∧ 0 < ρ ∧ ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop,
        ∀ u : Axis K, dist u.val centre.val ≤ ρ →
          p.law.real (pulled f (heavy p r norm u k t)) ≤ η := by
  let I := Fin (finrank ℝ (plane s centre))
  letI : Nonempty I := orbit_nonempty s centre
  have inv := plane_invariant s centre
  obtain ⟨E,strict,qe⟩ := gap _ (plane_ne s centre) inv
  obtain ⟨a,b,t,ad,be,dt,slack⟩ := choose_gap I (D := D) (E := E)
    (by simpa only [I,Fintype.card_fin] using strict)
  obtain ⟨f,eq,li⟩ := orbit_basis s centre
  obtain ⟨rows⟩ := rows_exist li eq
  have full := exact_diffuse p.law (Natural.code r norm) (Natural.measurable r norm) dim ad
  have tran := stable_quotient p r norm hp inv.respects (projection_size _) qe be
  obtain ⟨ρ,pr,decay⟩ := intersection_decay p r norm centre f rows slack full tran
  exact ⟨f,t,ρ,dt,pr,decay⟩

theorem local_high (hp : p.Positive) {D : ℝ}
    (dim : Ball.Exact (Natural.image r norm p) D)
    (gap : quotientGap p r norm D) (centre : Axis K) :
    ∃ t q ρ : ℝ, D-1 < t ∧ 0 < q ∧ 0 < ρ ∧ ∀ᶠ k : ℕ in atTop,
      ∀ u : Axis K, dist u.val centre.val ≤ ρ →
        q ≤ p.law.real (heavy p r norm u k t)ᶜ := by
  letI := orbit_nonempty s centre
  obtain ⟨f,t,ρ,dt,pr,decay⟩ := local_decay p r norm hp dim gap centre
  obtain ⟨q,pq,ac⟩ := pulled_large p r norm hp f
  refine ⟨t,q,ρ,dt,pq,pr,?_⟩
  filter_upwards [decay (1/4) (by norm_num)] with k bound u near
  by_contra! st
  have lo := ac _ (measurable_heavy p r norm u k t) (depends_heavy p r norm u k t) st.le
  linarith only [lo,bound u near]

end CutOverlaps.Dictionary.Past.Quotient
