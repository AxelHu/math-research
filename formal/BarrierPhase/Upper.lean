import BarrierPhase.UpperProfile
import BarrierPhase.Contraction

/-!
# The padded profile bounds survival from above
-/

namespace BarrierPhase.Family

open Real Filter

noncomputable section

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] (F : Family Ω ι)
  {w A p B δ : ℝ}

private theorem next_profile (H : Padding w A p) (hB : B+1 ≤ p)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hb : ∀ i, |F.step.X i|+1 ≤ B)
    {y : ℝ} (hy : y ≤ 0) (hx : p ≤ w-p+y) :
    F.P.avg (F.offspring (fun t ↦ upper w A p (y+t-δ))) ≤
      exp p*exp (δ-(w-p+y))*F.step.Q.avg (fun j ↦
        profile w A (w-p+y+F.step.X j-δ)) := by
  rw [← F.weighted (w-p+y) δ (exp p) (profile w A)]
  apply F.P.mono
  intro u
  apply Finset.sum_le_sum
  intro i _
  have ht : |F.d u i|+1 ≤ B := hb (u,i)
  have hs := abs_le.mp (show |F.d u i| ≤ B-1 by linarith)
  apply mul_le_mul_of_nonneg_left _ (F.active_nonneg u i)
  change upper w A p (y+F.d u i-δ) ≤
    exp p*exp (-(w-p+y+F.d u i-δ))*profile w A (w-p+y+F.d u i-δ)
  rw [show w-p+y+F.d u i-δ = w-p+(y+F.d u i-δ) by ring]
  exact H.extension _ (by linarith [hs.1]) (by linarith [hs.2])

theorem survival_upper (H : Padding w A p) (hB : B+1 ≤ p)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hb : ∀ i, |F.step.X i|+1 ≤ B)
    (hm : ∀ x : ℝ, 0 ≤ x → x ≤ w →
      F.step.Q.avg (fun j ↦ profile w A (x+F.step.X j-δ)) + (w⁻¹)^2 ≤
        exp (-δ)*profile w A x)
    (y : ℝ) : F.survival δ y ≤ upper w A p y := by
  obtain ⟨hr,hr'⟩ := rate_bounds (show 1 ≤ w by linarith [H.left,H.right])
  apply F.contract hr hr' (exp_pos w).le H.nonneg H.lower
  intro z hz hu
  rw [upper,if_pos hz] at hu ⊢
  have hx : p ≤ w-p+z := by
    by_contra h
    rw [if_neg h] at hu
    exact lt_irrefl _ hu
  rw [if_pos hx]
  apply le_trans (F.next_profile H hB hd hd' hb hz hx)
  have ht := profile_contraction H.wide hd (H.value hz hx).2
    (hm (w-p+z) (by linarith [H.left]) (by linarith [H.left]))
  rw [sub_eq_add_neg δ, exp_add]
  unfold factor
  linarith only [mul_le_mul_of_nonneg_left ht
    (show 0 ≤ exp p*exp (-(w-p+z)) by positivity)]

theorem eventual_upper :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ W in atTop,
      F.survival (drift F.step.C W) 0 ≤ K*exp (-W) := by
  obtain ⟨B,hB,hbound⟩ := F.step.bounded
  obtain ⟨J,L,hJ,_,hm⟩ := F.step.margins
  let p := B+1
  have hp : 1 ≤ p := by unfold p; linarith
  have hp' : 0 < p := by linarith
  refine ⟨exp (2*p+L)*(8*p),by positivity,?_⟩
  filter_upwards [hm,eventually_ge_atTop (4*p)] with W H hW
  have hh := H.signs (-1) (by simp)
  simp only [neg_one_mul] at hh
  obtain ⟨hw,hJ',hstep⟩ := hh
  have h : Padding (W+ -L) (-J) p := ⟨hp,by linarith,by rwa [abs_neg,abs_of_pos hJ]⟩
  have hu := F.survival_upper h (δ := drift F.step.C W) (B := B) le_rfl
    (div_nonneg F.step.C_pos.le (sq_nonneg _)) H.slow hbound
  have hu' : F.survival (drift F.step.C W) 0 ≤ upper (W+ -L) (-J) p 0 := by
    apply hu _ 0
    intro x hx hx'
    have hg := hstep x (interval_nonneg h.wide hx hx')
    unfold profile
    have hd : 0 ≤ drift F.step.C W := div_nonneg F.step.C_pos.le (sq_nonneg _)
    linarith only [hg,hd]
  apply le_trans (hu'.trans h.initial)
  rw [show 2*p-(W+ -L) = (2*p+L)+ -W by ring,exp_add]
  exact le_of_eq (by ring)

end

end BarrierPhase.Family
