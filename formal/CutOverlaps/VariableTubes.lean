import CutOverlaps.AffineCoding

noncomputable section

/-! Thicken every natural observation atom by a ball
of its own reading scale, centred at each true image
point of that atom. There are only boundedly many
nearby cells at each possible integer duration. -/

open MeasureTheory MobiusOverlaps.Cuts Filter Set
open scoped Classical
namespace CutOverlaps.Dictionary.Natural
open Transfer Phase

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

def tube (n : ℕ) (U : Set (Path A)) :=
  code r norm ⁻¹' ⋃ x ∈ U, Metric.ball (code r norm x) (period (L s n x))

theorem enlarge (n : ℕ) (U : Set (Path A)) : U ⊆ tube r norm n U :=
  fun x hx => mem_iUnion₂.mpr ⟨x,hx,Metric.mem_ball_self (period_pos _)⟩

theorem compared (n : ℕ) (x y : Path A)
    (near : code r norm y ∈ Metric.ball (code r norm x) (period (L s n x))) :
    (2:ℝ)^L s n x * dist (code r norm y) (B s c n x) ≤ (2:ℕ) := by
  have d := (dist_triangle _ _ _).trans (add_le_add (Metric.mem_ball.mp near).le
    (error r norm x n))
  refine (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ (2:ℝ)^L s n x)).trans ?_
  rw [mul_add,TestGeometry.cancel_period]
  norm_num

def cellsNear (n : ℕ) (y : Path A) (v : Fin (r.horizon n+1) × (K → Fin 5)) :=
  {x | reading s c n x =
    (v.1.val, fun k => (grid K).cell v.1.val (code r norm y) k + (v.2 k).val - (2:ℤ))}

theorem nearby (n : ℕ) (x y : Path A)
    (near : code r norm y ∈ Metric.ball (code r norm x) (period (L s n x))) :
    ∃ v, cellsNear r norm n y v =
      {z : Path A | reading s c n z = reading s c n x} := by
  let j := L s n x
  let f := (grid K).cell j (code r norm y)
  let g := (grid K).cell j (B s c n x)
  have h := compared r norm n x y near
  have lo (k) : f k ≤ g k + 2 := by
    simpa only [Nat.cast_ofNat] using neighbor (w := 2) h k
  have hi (k) : g k ≤ f k + 2 := by
    rw [dist_comm] at h
    simpa only [Nat.cast_ofNat] using neighbor (w := 2) h k
  let e : K → Fin 5 := fun k => ⟨(g k + 2 - f k).toNat,by have := hi k; omega⟩
  refine ⟨(⟨j,Nat.lt_succ_of_le (level_bound r _ _)⟩,e),?_⟩
  have eq : g = fun k => f k + (e k).val - (2:ℤ) := by
    funext k
    have := lo k
    dsimp only [e]
    omega
  change {z | reading s c n z = (j, _)} = {z | reading s c n z = (j,g)}
  rw [eq]

end CutOverlaps.Dictionary.Natural

/-! The sum of tube masses is at most linear in n.
This yields an almost sure sublinear logarithmic gap,
without any independence assumption. -/

open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical
namespace CutOverlaps.Dictionary.Natural
open Transfer Cells

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

def multiplicity (n : ℕ) := (r.horizon n+1)*5^Fintype.card K

theorem subexponential {u : ℝ} (hu : 1 < u) :
    ∀ᶠ n : ℕ in atTop, (multiplicity r n:ℝ) ≤ u^n := by
  let C := (r.hi+2)*(5:ℝ)^Fintype.card K
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1 hu).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const zero_lt_one,eventually_ge_atTop 1] with n low big
  rw [pow_one,←mul_div_assoc] at low
  have pos : 0 < u := zero_lt_one.trans hu
  have cost := (div_lt_iff₀ (pow_pos pos n)).mp low
  rw [one_mul] at cost
  refine le_trans ?_ cost.le
  have bn : 1 ≤ (n:ℝ) := by exact_mod_cast big
  unfold multiplicity C
  push_cast
  rw [mul_right_comm (r.hi+2)]
  exact mul_le_mul_of_nonneg_right (by linarith only [r.upper_bound n,bn]) (by positivity)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

theorem tube_sum (n : ℕ) :
    (∑ U ∈ (word s c n).parts, p.law.real (tube r norm n U)) ≤ multiplicity r n := by
  apply mass_of_overlap
  · intro U _
    exact (isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      Metric.isOpen_ball).measurableSet.preimage (measurable r norm)
  intro y
  refine ⟨Finset.univ.image (cellsNear r norm n y),Finset.card_image_le.trans ?_,?_⟩
  · simp [multiplicity]
  intro U hU hit
  obtain ⟨x,inU,near⟩ := mem_iUnion₂.mp (show code r norm y ∈
    ⋃ x ∈ U, Metric.ball (code r norm x) (Phase.period (L s n x)) from hit)
  obtain ⟨v,eq⟩ := nearby r norm n x y near
  rw [←(word s c n).eq_of_mem hU inU]
  refine Finset.mem_image.mpr ⟨v,Finset.mem_univ _,eq.trans ?_⟩
  exact Set.ext fun z => (word_at s c n x z).symm

theorem tube_price {ε : ℝ} (pos : 0 < ε) :
    ∀ᵐ x ∂p.law, ∀ᶠ n : ℕ in atTop,
      bits (p.law.real ((word s c n).atPoint x)) -
        bits (p.law.real (tube r norm n ((word s c n).atPoint x))) ≤ n*ε := by
  obtain ⟨u,one,high⟩ := exists_between (Real.one_lt_exp_iff.mpr (mul_pos pos log_two_pos))
  apply Moment.eventual (zero_le_one.trans one.le) high
  filter_upwards [subexponential r one] with n le
  exact enlarged_moment p _ _ (enlarge r norm n) ((tube_sum r norm p n).trans le)

end CutOverlaps.Dictionary.Natural
