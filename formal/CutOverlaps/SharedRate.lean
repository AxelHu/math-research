import CutOverlaps.TestedCharge
import CutOverlaps.Negligible

/-! One typical set for the entire progression of lengths. Both
the block length h and the common set are allowed to depend on
the requested accuracy. Convergence of the unrestricted rate is
therefore used before the endpoint budget is taken to zero. -/

noncomputable section
open Filter Topology
namespace CutOverlaps

theorem choose_guard (m h : ℕ) {ρ : ℝ} (hp : 0 < ρ) :
    ∃ K : ℕ, 8 ≤ K ∧ rateEnough m h K ρ := by
  obtain ⟨K,e⟩ := exists_nat_gt ((h:ℝ) * (3 * Real.log m + 4 * Real.log 2) / ρ)
  refine ⟨max 8 K,le_max_left _ _,?_⟩
  unfold rateEnough
  rw [mul_comm ρ,←div_le_iff₀ hp]
  exact e.le.trans (Nat.cast_le.mpr (le_max_right _ _))

theorem progression {h : ℕ} (hh : 0 < h) :
    Tendsto (fun a : ℕ => a*h) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [eventually_ge_atTop b] with i hi
  exact hi.trans (le_mul_of_one_le_right (Nat.zero_le _) hh)

theorem fixed_good {m : ℕ} (hm : 0 < m) {η g : ℝ} (small : g ≤ Real.sqrt η) (n : ℕ) :
    allowance m n (Real.sqrt η) g ≤ allowance m n (5 * Real.sqrt η / 4) 0 := by
  unfold allowance
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (limit_nonneg hm n)) le_rfl
  linarith only [small]

theorem fixed_limit (m : ℕ) (η C : ℝ) {c h : ℕ} (hc : 0 < c) (hh : 0 < h)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun a : ℕ => (remoteBound C e c (a*h) +
      allowance m (a*h) (5 * Real.sqrt η / 4) 0) / ((a*h:ℕ):ℝ)) atTop
      (𝓝 (factor m * (5 * Real.sqrt η))) := by
  have a := (remote_limit C hc he (progression hh)).add
    (allowance_limit m (5 * Real.sqrt η / 4) (progression hh)
      (tendsto_const_nhds (x := (0:ℝ))))
  simpa only [add_div,zero_add,show 4 * (5 * Real.sqrt η / 4) = 5 * Real.sqrt η by ring] using a

theorem common_rate {m : ℕ} (hm : 0 < m) {R S : ℝ} {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 R))
    (bound : ∀ᶠ η : ℝ in 𝓝[>] 0,
      ∃ (h c : ℕ) (C g : ℝ) (e err : ℕ → ℝ),
        0 < h ∧ 0 < c ∧ g ≤ Real.sqrt η ∧ Tendsto e atTop (𝓝 0) ∧
          Tendsto err atTop (𝓝 0) ∧ ∀ᶠ a : ℕ in atTop,
            f (a*h) ≤ S + err a + (remoteBound C e c (a*h) +
              allowance m (a*h) (Real.sqrt η) g) / ((a*h:ℕ):ℝ)) :
    R ≤ S := by
  by_contra! bad
  have z : ContinuousAt (fun t => S + factor m * (5 * Real.sqrt t)) (0:ℝ) := by fun_prop
  have u := z.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have v := u.eventually (gt_mem_nhds
    (show S + factor m * (5 * Real.sqrt 0) < R by simpa using bad))
  obtain ⟨η,sm,h,c,C,g,e,err,hh,hc,sg,he,er,good⟩ := (v.and bound).exists
  have t := ((tendsto_const_nhds (x := S)).add er).add (fixed_limit m η C hc hh he)
  rw [add_zero] at t
  refine sm.not_ge (le_of_tendsto_of_tendsto (hf.comp (progression hh)) t ?_)
  filter_upwards [good] with a ha
  exact ha.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (add_le_add le_rfl (fixed_good hm sg _)) (by positivity)))

end CutOverlaps
