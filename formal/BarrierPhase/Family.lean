import BarrierPhase.Success

/-!
# A finitely supported law of families

Each outcome can specify a different subset of active slots. This
allows random family size, including zero, and all joint displacement
laws of finite support. No independence within a family is imposed.
-/

namespace BarrierPhase

open Real

noncomputable section

structure Family (Ω ι : Type*) [Fintype Ω] [Fintype ι] where
  P : Prob Ω
  a : Ω → ι → ℝ
  indicator : ∀ u i, a u i = 0 ∨ a u i = 1
  d : Ω → ι → ℝ
  normal : ∑ j : Ω × ι, P.p j.1*a j.1 j.2*exp (-(d j.1 j.2)) = 1
  center : ∑ j : Ω × ι, P.p j.1*a j.1 j.2*exp (-(d j.1 j.2))*d j.1 j.2 = 0
  variance : 0 < ∑ j : Ω × ι, P.p j.1*a j.1 j.2*exp (-(d j.1 j.2))*d j.1 j.2^2

namespace Family

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] (F : Family Ω ι)

theorem active_nonneg (u : Ω) (i : ι) : 0 ≤ F.a u i := by
  rcases F.indicator u i with h|h <;> simp [h]

def step : Step (Ω × ι) where
  Q := {
    p := fun j ↦ F.P.p j.1*F.a j.1 j.2*exp (-(F.d j.1 j.2))
    nonneg := fun j ↦ mul_nonneg (mul_nonneg (F.P.nonneg j.1)
      (F.active_nonneg j.1 j.2)) (exp_pos _).le
    mass := F.normal
  }
  X := fun j ↦ F.d j.1 j.2
  center := F.center
  variance := F.variance

theorem atom : ∃ u i, 0 < F.P.p u ∧ F.a u i = 1 ∧ F.d u i < 0 := by
  obtain ⟨⟨u,i⟩,h,h'⟩ := F.step.negative
  change 0 < F.P.p u*F.a u i*exp (-(F.d u i)) at h
  have hp : 0 < F.P.p u := (F.P.nonneg u).lt_of_ne fun hp ↦ by
    rw [← hp,zero_mul,zero_mul] at h
    exact (lt_irrefl _ h)
  refine ⟨u,i,hp,?_,h'⟩
  rcases F.indicator u i with ha|ha
  · rw [ha,mul_zero,zero_mul] at h
    exact False.elim (lt_irrefl _ h)
  · exact ha

def offspring (g : ℝ → ℝ) (u : Ω) := ∑ i, F.a u i*g (F.d u i)

theorem weighted (x δ c : ℝ) (g : ℝ → ℝ) :
    F.P.avg (F.offspring (fun t ↦ c*exp (-(x+t-δ))*g (x+t-δ))) =
      c*exp (δ-x)*F.step.Q.avg (fun j ↦ g (x+F.step.X j-δ)) := by
  unfold Prob.avg offspring
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change F.P.p u*(F.a u i*(c*exp (-(x+F.d u i-δ))*g (x+F.d u i-δ))) =
    c*exp (δ-x)*(F.P.p u*F.a u i*exp (-(F.d u i))*g (x+F.d u i-δ))
  rw [show -(x+F.d u i-δ) = δ-x + -(F.d u i) by ring,exp_add]
  ring

def trial (g : ℝ → ℝ) (u : Ω) (i : ι) := F.a u i*g (F.d u i)

theorem trial_valid {g : ℝ → ℝ} (hg : ∀ t, 0 ≤ g t ∧ g t ≤ 1) (u : Ω) :
    Valid (F.trial g u) := by
  intro i
  unfold trial
  rcases F.indicator u i with h|h
  · simp [h]
  · rw [h,one_mul]
    exact hg _

def next (g : ℝ → ℝ) := F.P.avg (fun u ↦ success (F.trial g u))

theorem next_bounds {g : ℝ → ℝ} (hg : ∀ t, 0 ≤ g t ∧ g t ≤ 1) :
    0 ≤ F.next g ∧ F.next g ≤ 1 :=
  ⟨F.P.const_le (fun u ↦ (F.trial_valid hg u).bounds.1),
   F.P.le_const (fun u ↦ (F.trial_valid hg u).bounds.2)⟩

theorem next_mono {g h : ℝ → ℝ} (hh : ∀ t, 0 ≤ h t ∧ h t ≤ 1)
    (hgh : ∀ t, g t ≤ h t) : F.next g ≤ F.next h :=
  F.P.mono fun u ↦ (F.trial_valid hh u).mono fun i ↦
    mul_le_mul_of_nonneg_left (hgh _) (F.active_nonneg u i)

theorem next_single {g : ℝ → ℝ} (hg : ∀ t, 0 ≤ g t ∧ g t ≤ 1)
    {u : Ω} {i : ι} (ha : F.a u i = 1) :
    F.P.p u*g (F.d u i) ≤ F.next g := by
  have hs := (F.trial_valid hg u).single i
  rw [trial,ha,one_mul] at hs
  exact (mul_le_mul_of_nonneg_left hs (F.P.nonneg u)).trans
    (F.P.term_le (fun v ↦ (F.trial_valid hg v).bounds.1) u)

theorem next_upper {g : ℝ → ℝ} (hg : ∀ t, 0 ≤ g t ∧ g t ≤ 1) :
    F.next g ≤ F.P.avg (F.offspring g) :=
  F.P.mono fun u ↦ (F.trial_valid hg u).upper

theorem next_lower {g : ℝ → ℝ} (hg : ∀ t, 0 ≤ g t ∧ g t ≤ 1) :
    F.P.avg (F.offspring (fun t ↦ g t - (Fintype.card ι:ℝ)*g t^2)) ≤ F.next g := by
  apply F.P.mono
  intro u
  apply le_trans _ (F.trial_valid hg u).lower
  apply Finset.sum_le_sum
  intro i _
  unfold trial
  rcases F.indicator u i with h|h <;> simp [h]

end Family

end

end BarrierPhase
