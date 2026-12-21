import CutOverlaps.DynamicReserve

/-! Reserve, actual rebate and terminal code cost are the only
three exceptional probabilities. They are uniform in the initial
normal at the chosen block length. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical Function
namespace CutOverlaps.Dictionary.Past.Dynamic
open Finset
open Transfer Packet Components Phase
variable {A K : Type*} [Fintype K] [Nonempty A] [Fintype A]
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)

variable {a d L : ℕ} {H ζ t : ℝ} {b : Axis K → Word A a → ℝ}

theorem net_tail (ha : 0 < a) (nn : 0 ≤ H)
    (pos : 0 < L) (speed : a * Natural.chi p s < L) (ht : 0 ≤ t)
    (gain : t*L-ζ*a+averagePrice (a := a) (basePrice p H) p < a*Information.sourceRate p)
    (fit : fits s c d (price p H b))
    {η : ℝ} (pe : 0 < η)
    (earned : ∀ᶠ m : ℕ in atTop, ∀ u : Policy A (Axis K) a,
      p.law.real {x | bill b u m x < ζ*a*m} ≤ η) :
    ∀ᶠ k : ℕ in atTop, ∀ u : Axis K,
      p.law.real {x | bits (p.law.real (projectedCell r norm k u.val x)) < t*k} ≤ 3*η := by
  obtain ⟨z,cheap⟩ := (Ball.periods_zero.eventually_lt_const pe).exists
  let R := reserved p s a L d t H ζ z
  have meas (k : ℕ) : MeasurableSet (R k) :=
    funded_meas (a := a) (basePrice p H) p s L d t (z-ζ*a*(k/L:ℕ)) k
  have h := typical_reserve p r ha nn pos speed ht gain d z
  have lim := rare_events p.law (B := fun k => (R k)ᶜ) (fun k => (meas k).compl)
    (h.mono fun _ hx => hx.mono fun _ h' => not_not.mpr h')
  filter_upwards [lim.eventually_lt_const pe,(batches pos).eventually earned] with k inTime ok u
  let v := rotate s u a
  let Y := {x | ζ*a*(k/L:ℕ) ≤ bill b v (k/L) x}
  let G := R k ∩ Y
  have mG : MeasurableSet G := (meas k).inter (earns_meas b v _ _)
  have time : ∀ y ∈ G, Natural.L s (k/L*a) y + d ≤ k := fun _ hy => hy.1.1
  have paid : ∀ y ∈ G, z+t*k+bill (price p H b) v (k/L) y ≤ information p (k/L*a) y := by
    rintro y ⟨⟨_,cost⟩,high⟩
    change ζ*a*(k/L:ℕ) ≤ bill b v (k/L) y at high
    rw [net_bill]
    linarith only [cost,high]
  have ycost : p.law.real Yᶜ ≤ η := by
    have eq : Yᶜ = {x | bill b v (k/L) x < ζ*a*(k/L:ℕ)} := by
      ext x
      simp only [Y,Set.mem_compl_iff,Set.mem_setOf_eq,not_le]
    rw [eq]
    exact ok v
  refine (word_tail r norm p u fit mG time paid).trans ?_
  unfold G
  rw [Set.compl_inter]
  have hG := (measureReal_union_le _ _).trans (add_le_add inTime.le ycost)
  exact (add_le_add hG cheap.le).trans_eq (by ring)

end CutOverlaps.Dictionary.Past.Dynamic
