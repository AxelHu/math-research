import CutOverlaps.ClockPacketExtend

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Phase Components

variable {K : Set unitInterval} (q : Source K)

theorem sample_integral (L : ℕ) (f : ℤ → ℝ) :
    (∫ y, f (digit L 0 (samplePoint q L y)) ∂sampleLaw q L) =
      ∫ x, f (idx q L x) ∂q.paths := by
  have mf : Measurable (fun y => f (digit L 0 (samplePoint q L y))) :=
    measurable_of_countable _
  rw [sampleLaw,integral_map (atIndex_meas q L).aemeasurable mf.aestronglyMeasurable]
  simp only [sample_same q L le_rfl]
  rfl

def delta (r : ℝ) (g : ℝ → ℝ) (x : ℝ) := g (x+r) - g x

theorem Test.delta_bound {r : ℝ} {g : ℝ → ℝ} (p : Test r g) (x : ℝ) :
    |delta r g x| ≤ 4 := by
  refine (abs_sub _ _).trans ?_
  linarith only [p.bound (x+r),p.bound x]

theorem Test.integrable {r : ℝ} {g : ℝ → ℝ} (p : Test r g) :
    Integrable (fun x => delta r g (q.output x)) q.paths :=
  Integrable.of_bound
    ((p.continuous.measurable.comp (q.output_measurable.add_const r)).sub
      (p.continuous.measurable.comp q.output_measurable)).aestronglyMeasurable 4
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (p.delta_bound (q.output x)))

theorem Test.delta_speed {r : ℝ} {g : ℝ → ℝ} (p : Test r g) (x y : ℝ) :
    |delta r g x - delta r g y| * r ≤ 2*|x-y| := by
  have h := p.speed (x+r) (y+r)
  rw [add_sub_add_right_eq_sub] at h
  unfold delta
  rw [sub_sub_sub_comm]
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) p.pos.le).trans ?_
  linarith only [h,p.speed x y]

theorem rounded_test {L k : ℕ} (ok : k ≤ L) (g : ℝ → ℝ) (f : ℤ → ℝ)
    (t : Test (period (L-k)) g) (read : ∀ z : ℤ, g (z * period L) = f z) (x : ℝ) :
    f (digit L 0 x + ↑(2^k:ℕ)) - f (digit L 0 x+0) ≤
      delta (period (L-k)) g x + 2 * period k := by
  let r := period (L-k)
  have mesh : r = (↑(2^k:ℕ):ℝ) * period L := by
    rw [Nat.cast_pow,Nat.cast_ofNat,shift_period ok]
  let w := digit L 0 x
  have h := (t.delta_speed (w*period L) x).trans (mul_le_mul_of_nonneg_left
    (show |(w:ℝ) * period L - x| ≤ period L by
      rw [abs_sub_comm]; exact rounding _ _) (by norm_num))
  have hh : |delta r g (w*period L) - delta r g x| ≤ 2*period k := by
    apply le_of_mul_le_mul_right _ t.pos
    have m : period k * period (L-k) = period L := by
      rw [←split_period,Nat.add_sub_of_le ok]
    rw [mul_assoc,m]
    exact h
  change f (w+↑(2^k:ℕ)) - f (w+0) ≤ delta r g x + 2*period k
  rw [add_zero,← read,← read,Int.cast_add,Int.cast_natCast,add_mul,←mesh]
  exact (sub_le_iff_le_add'.mp (abs_le.mp hh).2)

theorem pass_integral {L k : ℕ} (ok : k ≤ L) (g : ℝ → ℝ) (f : ℤ → ℝ)
    (t : Test (period (L-k)) g) (read : ∀ z : ℤ, g (z * period L) = f z) :
    Step.response (sampleLaw q L) (fun y => digit L 0 (samplePoint q L y)) f ↑(2^k:ℕ) -
      Step.response (sampleLaw q L) (fun y => digit L 0 (samplePoint q L y)) f 0 ≤
      (∫ x, delta (period (L-k)) g (q.output x) ∂q.paths) + 2*period k := by
  have it : ∀ (F : ℤ → ℝ), Integrable (fun x => F (idx q L x)) q.paths := by
    intro F
    have known : (location q.model L).Known (fun x => F (idx q L x)) :=
      fun x y h => congrArg F (idx_known q L x y h)
    exact known.integrable _
  unfold Step.response
  rw [sample_integral q L (fun i => f (i+↑(2^k:ℕ))),sample_integral q L (fun i => f (i+0)),
    ←integral_sub (it (fun i => f (i+↑(2^k:ℕ)))) (it (fun i => f (i+0)))]
  have e : (2:ℝ) * period k = ∫ _ : Path q.A, 2*period k ∂q.paths := by simp
  rw [e,←integral_add (t.integrable q) (integrable_const _)]
  refine integral_mono (f := fun x => f (idx q L x + ↑(2^k:ℕ)) - f (idx q L x + 0))
    (g := fun x => delta (period (L-k)) g (q.output x) + 2*period k)
    ((it (fun i => f (i+↑(2^k:ℕ)))).sub (it (fun i => f (i+0))))
    ((t.integrable q).add (integrable_const (2*period k))) ?_
  intro x
  exact rounded_test ok g f t read (q.output x)

theorem real_test {L k : ℕ} (ok : k ≤ L) :
    ∃ g : ℝ → ℝ, Test (period (L-k)) g ∧
      responseAt q L k ≤ (∫ x, delta (period (L-k)) g (q.output x) ∂q.paths) + 2*period k := by
  let z y := digit L 0 (samplePoint q L y)
  let f := Step.test (sampleLaw q L) z (2^k)
  have p : Step.Probe (2^k) f := ⟨Step.test_mem _ _ (by positivity),Step.test_dist _ _ (by positivity)⟩
  obtain ⟨g,t,read⟩ := physical ok p
  exact ⟨g,t,pass_integral q ok g f t read⟩

end DistinctPressure.PacketGain.Clock
