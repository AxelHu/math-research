import CutOverlaps.PlaceSelectBalanceSelect

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
open DistinctPressure.Pressure

namespace Balance
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {F : OpenFamily Ω q.map} {s : ℝ}
    {u v w : List A} {m n j : ℕ} {W : Finset (List A)}

theorem transfer {ε : ℝ} {p : A → ℝ} (positive : 0 < ε)
    (small : s ≤ ε/2) (close : ∀ a, |freq w a - p a| ≤ ε/2)
    (same : u.Perm w) (good : even s u) (light : j ≤ w.length) (a : A) :
    |((u.take j).count a : ℝ) - p a * j| ≤ ε * w.length := by
  have e : freq u a = freq w a := by rw [freq,freq,same.length_eq,List.perm_iff_count.mp same a]
  have low := good j (by rw [same.length_eq]; exact light) a
  rw [e,same.length_eq] at low
  have error : |(freq w a - p a) * j| ≤ ε/2 * w.length := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j)]
    exact mul_le_mul (close a) (by exact_mod_cast light) (by positivity) (by positivity)
  rw [show ((u.take j).count a : ℝ) - p a * j =
    (((u.take j).count a : ℝ) - freq w a * j) + (freq w a - p a) * j by ring]
  exact (abs_add_le _ _).trans ((add_le_add low error).trans (by
    linarith [mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α:=ℝ) w.length)]))
end Balance

open Balance
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {F : OpenFamily Ω q.map} {s : ℝ}

/-- Balanced pools in a normalized similarity chart. The pressure
and the weight of a pool both count distinct maps. -/
theorem series [Fintype A] [Nonempty A] (c : Core F K) (hs : 0 < s)
    (g : 0 < pressure K F s) : Nonempty (Series q s) := by
  obtain ⟨d,b,h⟩ := Balance.peak c hs.le g
  obtain ⟨δ,hd,run⟩ := h.select
  let t (i : ℕ) := (1:ℝ)/(i+1)
  choose W w pool len good high using fun i => run (t i) (by unfold t; positivity) i
  obtain ⟨p,_,φ,inc,lim⟩ := isCompact_Icc.tendsto_subseq
    (x := fun i => freq (w i)) (fun i => Balance.unit (w i))
  refine ⟨fun i => (w (φ i)).length, tendsto_atTop_mono (fun i => len (φ i)) inc.tendsto_atTop,
    fun i => W (φ i), fun i => (pool _).live,?_,?_,fun i => (pool _).shift_inj,
    ⟨δ,hd,Eventually.of_forall ?_⟩,p,?_⟩
  · exact fun i u hu => ((pool _).same u hu).length_eq
  · exact fun i x hx y hy => lin_eq q (((pool _).same _ hx).trans ((pool _).same _ hy).symm)
  · intro i x hx
    have low := high (φ i)
    rw [← (pool _).log_mass s] at low
    rw [lin_eq q ((pool (φ i)).same _ hx)]
    exact (Real.exp_le_exp.mpr low).trans_eq
      (Real.exp_log (mul_pos (pool _).pos (Real.rpow_pos_of_pos (norm_pos _ _) _)))
  intro ε he
  have half : 0 < ε/2 := half_pos he
  have close : ∀ᶠ i in atTop, ∀ a : A, |freq (w (φ i)) a - p a| ≤ ε/2 := by
    rw [eventually_all]
    intro a
    simpa only [Function.comp_apply,Real.norm_eq_abs] using
      (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_pi_nhds.mp lim a)).eventually_le_const half
  have reduced : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [close,(reduced.comp inc.tendsto_atTop).eventually_le_const half] with i e small
  intro x hx j hj a
  exact Balance.transfer he small e ((pool _).same _ hx) (good _ _ hx) hj a

end CutOverlaps.History.Sets.Guard
