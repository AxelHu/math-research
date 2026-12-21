import CutOverlaps.MissedBudget

/-! Linear time suffices for exponentially many simultaneous
tests. No assumption is made about independence across tests
or trials. The only deterministic input is one successful
continuation at each possible prefix. -/

noncomputable section
open MeasureTheory Filter Topology Set MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Avoid

universe v
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype A] [Nonempty A] (p : Process A)

theorem trial_length {d κ : ℝ} (hd : 0 ≤ d) (k₀ : 0 < κ) (k₁ : κ < 1)
    {η : ℝ} (pos : 0 < η) (small : η ≤ 1) :
    ∃ L : ℕ, 0 < L ∧ ∀ N : ℕ, 0 < N → d^N * (1-κ)^(L*N) ≤ η/2 := by
  have e := sub_pos.mpr k₁
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one e.le
    (by linarith : 1-κ < 1)).const_mul d
  rw [mul_zero] at t
  obtain ⟨L,hL,h⟩ := ((eventually_gt_atTop 0).and
    (t.eventually (gt_mem_nhds (half_pos pos)))).exists
  refine ⟨L,hL,fun N hN => ?_⟩
  rw [pow_mul,←mul_pow]
  have hl : d*(1-κ)^L < η/2 := h
  exact (pow_le_of_le_one (by positivity) (by linarith : d*(1-κ)^L ≤ 1)
    hN.ne').trans hl.le

theorem many_targets (hp : p.Positive) (a : ℕ) {d : ℝ} (hd : 0 ≤ d)
    {η : ℝ} (pos : 0 < η) (small : η ≤ 1) :
    ∃ L : ℕ, 0 < L ∧ ∀ (N : ℕ), 0 < N → ∀ (J : Type v) [Fintype J],
      (Fintype.card J : ℝ) ≤ d^N → ∀ E : J → Set (Path A),
      (∀ j i, i < 2*(L*N) → ∀ u : Word A (a*i), ∃ w : Word A a,
        cylinder 0 u ∩ cylinder (a*i) w ⊆ E j) →
      p.law.real (⋂ j, E j)ᶜ ≤ η := by
  obtain ⟨κ,hk,kk,budget⟩ := p.tail hp a (by positivity : (0:ℝ) < η/4)
  obtain ⟨L,hL,e⟩ := trial_length hd hk kk pos small
  refine ⟨L,hL,?_⟩
  intro N hN J _ size E hit
  have witnesses (j : J) (i : ℕ) (u : Word A (a*i)) :
      ∃ w : Word A a, i < 2*(L*N) → cylinder 0 u ∩ cylinder (a*i) w ⊆ E j := by
    by_cases h : i < 2*(L*N)
    · obtain ⟨w,hw⟩ := hit j i h u
      exact ⟨w,fun _ => hw⟩
    · exact ⟨Classical.arbitrary _,fun t => False.elim (h t)⟩
  choose f hf using witnesses
  have q := sub_pos.mpr kk
  have upper := (mul_le_mul_of_nonneg_right size (pow_pos q (L*N)).le).trans (e N hN)
  have bound := simultaneous_miss p (a := a) (ε := η/4) budget hk kk f (Nat.mul_pos hL hN)
  refine (measureReal_mono (compl_subset_compl.mpr ?_)).trans
    (bound.trans ((add_le_add le_rfl upper).trans (by linarith)))
  intro x hx
  refine mem_iInter.mpr fun j => ?_
  obtain ⟨i,hi,_,success⟩ := hx j
  exact hf j i (block 0 (a*i) x) hi ⟨rfl,success⟩

end CutOverlaps.Avoid
