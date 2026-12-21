import CutOverlaps.WindowBounds

/-! The initial target is a component at the prescribed
accuracy, or the exact product when the tests have no lower
distance cutoff. Finiteness gives a separating exponent for
the latter target without any uniform separation hypothesis. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Geometric
open Components Grid Phase

variable {A X : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MetricSpace X] [CompactSpace X]
    {f : A → Action X} {a n D : ℕ}

def goal (f : A → Action X) (a n : ℕ) :=
  if a = 0 then productLabel f n else First.target f a n

theorem cutoff_depth (A : Type*) [Fintype A] [Nonempty A] (n : ℕ) (t : ℝ) :
    tolerance (t + (n:ℝ)*symbolBits (Fintype.card A)) = cutoff A n (tolerance t) := by
  rw [tolerance_add,tolerance_count Fintype.card_pos,cutoff_eq,div_eq_mul_inv]

theorem exact_apart (f : A → Action X) (n : ℕ) :
    ∃ t : ℝ, 0 ≤ t ∧ Apart f n (productLabel f n) (tolerance t) := by
  have lim : Tendsto period atTop (𝓝 0) := by
    simp only [show period = fun i : ℕ => (1/2:ℝ)^i from funext tolerance_nat]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨i,eq⟩ := (terminal f n (fun i => (period_pos i).le) lim).exists
  have bits := bits_nonnegative A
  refine ⟨(i:ℝ) + (n:ℝ)*symbolBits (Fintype.card A),by positivity,?_⟩
  rw [←eq,cutoff_depth]
  exact fun _ _ h => (report_apart h).le

theorem exact_window (f : A → Action X) (D : ℕ) (pos : 1 ≤ n) :
    ∃ q ≥ n, ∃ h : ℕ, ∃ t : ℝ,
      Window A 0 n D (2^q) h t ∧ Apart f n (productLabel f n) (tolerance t) := by
  obtain ⟨t,nn,apart⟩ := exact_apart f n
  obtain ⟨h,far⟩ := exists_nat_gt (((D*n:ℕ):ℝ)*(1+t))
  have lo : D*n ≤ h := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (le_add_of_nonneg_right nn)).trans far.le
  let q := n + (2*h+D*n)
  have endLevel : 2*h+D*n ≤ 2^q := (Nat.le_add_left _ _).trans q.lt_two_pow_self.le
  exact ⟨q,Nat.le_add_right _ _,h,t,⟨pos,lo,endLevel,nn,Or.inl rfl,far,Or.inl rfl⟩,apart⟩

theorem first_window (f : A → Action X) (a : ℕ) (size : width A ≤ D)
    (large : 4*(D+1) ≤ n) :
    ∃ q ≥ n, ∃ h : ℕ, ∃ t : ℝ,
      Window A a n D (2^q) h t ∧ Apart f n (goal f a n) (tolerance t) := by
  by_cases zero : a = 0
  · subst a
    rw [goal,if_pos rfl]
    exact exact_window f D (by omega)
  let t := magnitude (a*n) + (n:ℝ)*symbolBits (Fintype.card A)
  have bits := bits_nonnegative A
  have nn : 0 ≤ t := by unfold t magnitude; positivity
  refine ⟨(a+2)*n,Nat.le_mul_of_pos_left _ (by omega),stop a n,t,
    regular_window (Nat.pos_of_ne_zero zero) size large nn le_rfl,?_⟩
  unfold t
  rw [goal,if_neg zero,cutoff_depth]
  exact First.target_apart _ _ _

end CutOverlaps.Geometric
