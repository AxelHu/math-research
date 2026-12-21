import CutOverlaps.FirstTargets

/-! The output is a canonical label for each integer exponent.
At every positive real exponent a larger integer gives a report
that depends only on the exact product and hence on the word. -/

noncomputable section
open Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.First
open Components Phase

universe uX

variable {A I X ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype I] [MetricSpace X] [CompactSpace X] {f : A → Action X}
    {p : Process A} {θ S : ℝ} {D : ℕ} {s : Presentation f I}

def AllTargets (ι : Type*) (p : Process A) (s : Presentation f I) (θ : ℝ) : Prop :=
  ∀ a : ℕ, 0 < a → Tests.{uX,_,_,_,_} ι p s θ (target f a)

theorem AllTargets.integer (h : AllTargets ι p s θ)
    (d : s.coding.Distortion D) (good : s.coding.Good p.law θ)
    (reports : OrdinaryReports f p S) : ExpReports f p S := by
  intro a ha
  let v := fun n => entropyOf p (target f a n)
  refine ⟨excess v S,(h a ha).control (target_product f a) d good reports,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n pos
  exact ⟨target f a n,target_accurate f a n,excess_bound v S pos⟩

theorem AllTargets.real (h : AllTargets ι p s θ)
    (d : s.coding.Distortion D) (good : s.coding.Good p.law θ)
    (reports : OrdinaryReports f p S) (a : ℝ) (ha : 0 < a) :
    ∃ (P : ℕ → Cells (Path A)) (err : ℕ → ℝ), Tendsto err atTop (𝓝 0) ∧
      (∀ n, (words A n).refines (P n) ∧ (productLabel f n).refines (P n) ∧
        Accurate f n (P n) (tolerance ((2:ℝ)^(a*(n:ℝ))))) ∧
      ∀ n : ℕ, 0 < n → entropyOf p (P n) ≤ (S+err n) * (n:ℝ) := by
  obtain ⟨b,hb⟩ := exists_nat_gt a
  have pos : 0 < b := Nat.cast_pos.mp (ha.trans hb)
  let v := fun n => entropyOf p (target f b n)
  refine ⟨target f b,excess v S,(h b pos).control (target_product f b) d good reports,
    ?_,fun _ hn => excess_bound v S hn⟩
  intro n
  have prod := target_product f b n
  have word : (words A n).refines (productLabel f n) :=
    fun _ _ u => (product_eq _ _ _ _).mpr (multiply_depends _ _ u)
  refine ⟨word.trans prod,prod,?_⟩
  intro x y same
  refine (target_accurate f b n x y same).trans (tolerance_anti ?_)
  rw [magnitude,←Real.rpow_natCast,Nat.cast_mul]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right hb.le (Nat.cast_nonneg _))

end CutOverlaps.First
