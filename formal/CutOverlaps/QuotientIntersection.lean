import CutOverlaps.QuotientConflict

/-! Uniform decay of the intersection of the preimages of
the heavy centres. The exceptional sets and all width constants
are chosen before the varying normal. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable {I : Type*} [Fintype I] [Nonempty I]

theorem intersection_decay {V : Plane K} (centre : Axis K) (f : I → Prefix A)
    (rows : DualRows V (fun i => turn s (f i) centre.val))
    {a b t : ℝ} (gap : 0 < slackAt I a b t)
    (full : diffuse p.law (Natural.code r norm) a)
    (tran : stable p r norm (perpendicular V) b) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop,
      ∀ u : Axis K, dist u.val centre.val ≤ ρ →
        p.law.real (pulled f (heavy p r norm u k t)) ≤ η := by
  obtain ⟨δ,pd,uniform⟩ := tran
  obtain ⟨ρ,pr,change⟩ := rows.radius pd
  obtain ⟨M,mp,size⟩ := common_size rows s f
  have pe : 0 < extentFull K I M := by
    unfold extentFull
    have nn := extent_nn K
    positivity
  have pt : 0 < (extent K+1)*M :=
    mul_pos (add_pos_of_nonneg_of_pos (extent_nn _) zero_lt_one) mp
  refine ⟨ρ,pr,?_⟩
  intro η pos
  have third : 0 < η/3 := by positivity
  have room := small_bound gap third (Fintype.card I * colours K I)
  filter_upwards [full _ pe _ third,uniform _ pt _ third,room] with k h1 h2 paid u close
  obtain ⟨X,mx,sx,fx⟩ := h1
  obtain ⟨Y,my,sy,fy⟩ := h2
  let w := fun i => turn s (f i) u.val
  have near (i) : dist (w i) (turn s (f i) centre.val) ≤ ρ := by
    unfold w
    rw [(turn s (f i)).isometry.dist_eq]
    exact close
  obtain ⟨U⟩ := change w near
  let S := pulled f (heavy p r norm u k t)
  let G := S ∩ X ∩ Y
  have ms : MeasurableSet S := pulled_meas f (measurable_heavy p r norm u k t)
  have mg : MeasurableSet G := (ms.inter mx).inter my
  apply intersect_small p.law sx sy
  apply paid
  refine box_bound p r norm rows U ?_ mp u f size (fun _ => rfl)
    mg (fun _ h => h.1.1) ?_ ?_
  · intro i
    rw [LinearIsometryEquiv.norm_map,centre.property]
  · intro Z inc
    exact fx Z (fun _ hz => (inc hz).1.2)
  intro Z inc
  exact fy (cross U) U.near Z (fun _ hz => (inc hz).2)

end CutOverlaps.Dictionary.Past.Quotient
