import CutOverlaps.QuotientTubes

/-! Compare the two dimension bounds with the sum over all
deleted-coordinate readings. Both lower costs and all upper
costs are charged on the same set G. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
open Finset
variable {K I : Type*} [Fintype K] [Fintype I] {V : Plane K}
    {v w : I → Space K} {δ : ℝ}

variable {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable (R : DualRows V v) (U : Change V v w δ)


variable [Nonempty I]

def slackAt (I : Type*) [Fintype I] (a b t : ℝ) :=
  ((Fintype.card I:ℝ)-1)*a+b-Fintype.card I*t

theorem box_bound (unit : ∀ i, ‖v i‖ = 1)
    {M : ℝ} (mp : 0 < M) (u : Axis K) (f : I → Prefix A)
    (size : ∀ i, 2*coefficient s (f i) ≤ M ∧ R.weight*2*coefficient s (f i) ≤ M)
    (turns : ∀ i, w i = turn s (f i) u.val)
    {a b t : ℝ} {k : ℕ} {G : Set (Path A)} (mg : MeasurableSet G)
    (inside : G ⊆ pulled f (heavy p r norm u k t))
    (full : thin p.law (Natural.code r norm) G k (extentFull K I M) a)
    (tran : thin p.law (shadow r norm (cross U)) G k ((extent K+1)*M) b) :
    p.law.real G * (slackAt I a b t * k) ≤ Fintype.card I * colours K I :=
  cost_conflict p.law mg (dualRead r norm R U)
    ((transverse r norm (cross U)).cells k M univ) M k
    (transverse_cost p r norm mp mg tran)
    (thin_cost p.law _ mg full _ (recover_box r norm R U unit mp))
    (deleted_cost p r norm R U mp u f size turns mg inside)

theorem choose_gap (I : Type*) [Fintype I] [Nonempty I] {D E : ℝ}
    (gap : D < Fintype.card I + E) :
    ∃ a b t : ℝ, a < D ∧ b < E ∧ D-1 < t ∧ 0 < slackAt I a b t := by
  let n := (Fintype.card I:ℝ)
  have pn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let e := (n+E-D)/(4*n)
  have delta : 0 < n+E-D := sub_pos.mpr gap
  have pe : 0 < e := div_pos delta (by positivity)
  have eq : 4*n*e = n+E-D := mul_div_cancel₀ _ (by positivity)
  refine ⟨D-e,E-e,D-1+e,sub_lt_self _ pe,sub_lt_self _ pe,lt_add_of_pos_right _ pe,?_⟩
  change 0 < (n-1)*(D-e)+(E-e)-n*(D-1+e)
  linarith only [delta,eq]

theorem intersect_small {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {S X Y : Set Ω} {η : ℝ}
    (first : μ.real Xᶜ ≤ η/3) (second : μ.real Yᶜ ≤ η/3)
    (rest : μ.real (S ∩ X ∩ Y) ≤ η/3) :
    μ.real S ≤ η := by
  have inc : S ⊆ (S ∩ X ∩ Y) ∪ (Xᶜ ∪ Yᶜ) := by
    intro z hz
    by_cases h : z ∈ X
    · by_cases hy : z ∈ Y
      · exact Or.inl ⟨⟨hz,h⟩,hy⟩
      exact Or.inr (Or.inr hy)
    exact Or.inr (Or.inl h)
  refine (measureReal_mono inc).trans ((measureReal_union_le _ _).trans ?_)
  have h := (measureReal_union_le _ _).trans (add_le_add first second)
  linarith only [rest,h]

end CutOverlaps.Dictionary.Past.Quotient
