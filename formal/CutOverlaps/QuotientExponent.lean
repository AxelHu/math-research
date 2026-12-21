import CutOverlaps.QuotientWords

/-! The quantitative form of the intersection estimate, before
restoring the exceptional sets. Applying the entropy tangent at
a shifted price retains exactly the exponent of Loomis--Whitney.
It applies unchanged also to one deleted coordinate. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic

open Cells Finset

theorem shifted_cost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {G : Set Ω} (mg : MeasurableSet G)
    (P : Cells Ω) {t C : ℝ} (cap : (active G P).card * tolerance t ≤ C)
    (d : ℝ) : cost μ G P ≤ μ.real G * (t+d) + (C / Real.log 2) * tolerance d := by
  rw [div_mul_eq_mul_div]
  refine cost_upper μ mg P (t+d) _ ?_
  rw [Grid.tolerance_add,←mul_assoc]
  exact mul_le_mul_of_nonneg_right cap (tolerance_pos _).le

theorem exponential_bound {Ω I : Type*} [MeasurableSpace Ω]
    [Fintype I] [Nonempty I] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : Set Ω} (mg : MeasurableSet G) (R : Raster Ω I) (J : Cells Ω)
    (M : ℝ) (k : ℕ) {a b t C : ℝ}
    (tran : μ.real G * (b*k) ≤ cost μ G J)
    (total : μ.real G * (a*k) ≤ cost μ G (R.full J M k))
    (cap : ∀ i, (active G (R.omitCoord J M k i)).card * tolerance (t*k) ≤ C) :
    μ.real G ≤ 2 * (C / Real.log 2) * tolerance (slackAt I a b t / Fintype.card I * k) := by
  let n := (Fintype.card I : ℝ)
  have pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have nn : 0 ≤ n-1 := sub_nonneg.mpr
    (by unfold n; exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := I))))
  let e := slackAt I a b t / n * k
  have cancel : n*e = ((n-1)*a+b-n*t)*k := by
    rw [show e = slackAt I a b t / n * k from rfl,←mul_assoc,mul_div_cancel₀ _ pos.ne']
    rfl
  have h := (R.loomis J M k μ mg).trans (sum_le_sum (s := univ)
    (fun i _ => shifted_cost μ mg _ (cap i) (e-1)))
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  have tol : tolerance (e-1) = tolerance e * 2 := by
    rw [sub_eq_add_neg,Grid.tolerance_add]
    simp [tolerance]
  rw [tol] at h
  change _ ≤ n * (μ.real G * (t*k+(e-1)) + C / Real.log 2 * (tolerance e * 2)) at h
  change μ.real G ≤ 2 * (C / Real.log 2) * tolerance e
  apply le_of_mul_le_mul_left _ pos
  linarith only [h,tran,mul_le_mul_of_nonneg_left total nn,
    congrArg (fun x => μ.real G*x) cancel]

variable {K I : Type*} [Fintype K] [Fintype I] {V : Plane K}
    {v w : I → Space K} {δ : ℝ}

variable {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable (R : DualRows V v) (U : Change V v w δ)

variable [Nonempty I]

theorem exponential_box (unit : ∀ i, ‖v i‖ = 1)
    {M : ℝ} (mp : 0 < M) (u : Axis K) (f : I → Prefix A)
    (size : ∀ i, 2*coefficient s (f i) ≤ M ∧ R.weight*2*coefficient s (f i) ≤ M)
    (turns : ∀ i, w i = turn s (f i) u.val)
    {a b t : ℝ} {k : ℕ} {G : Set (Path A)} (mg : MeasurableSet G)
    (inside : G ⊆ pulled f (heavy p r norm u k t))
    (full : thin p.law (Natural.code r norm) G k (extentFull K I M) a)
    (tran : thin p.law (shadow r norm (cross U)) G k ((extent K+1)*M) b) :
    p.law.real G ≤ 2 * colours K I * tolerance (slackAt I a b t / Fintype.card I * k) := by
  unfold colours
  apply exponential_bound p.law mg (dualRead r norm R U)
    ((transverse r norm (cross U)).cells k M univ) M k
    (transverse_cost p r norm mp mg tran)
    (thin_cost p.law _ mg full _ (recover_box r norm R U unit mp))
  intro i
  let W (x : Path A) := witness r norm u k (insertWord (f i) x)
  have paid (x) (hx : x ∈ G) : tolerance (t*k) ≤ p.law.real (W x) :=
    le_of_lt (show insertWord (f i) x ∈ heavy p r norm u k t from
      Set.mem_iInter.mp (inside hx) i)
  apply capacity p.law _ (labels r norm R U k M) W (t*k)
    (fun _ => witness_meas _ _ _ _ _) paid
  intro x y col meet
  apply deleting r norm R U mp (size i).1 (size i).2 i col
  rw [turns]
  exact inserted_near r norm _ meet

end CutOverlaps.Dictionary.Past.Quotient
