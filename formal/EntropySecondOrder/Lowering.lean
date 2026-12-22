import EntropySecondOrder.Beta
import EntropySecondOrder.Secant

/-!
# Averaged lowering for a family of finite posterior matrices
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
open EntropyIncrements.Gauss EntropyIncrements.Gauss.Chaos

namespace EntropySecondOrder
open Normal Modes

open EntropyIncrements.Gauss.Correlated

namespace Modes
variable {d : ℕ}

def weighted (b : V d) := ∑ i : I d, 1 / ((i.val:ℝ)+2) * (b i)^2
def combined (v : V d) := ⟪number d v,v⟫ + ⟪v,v⟫

theorem combined_eq (v : V d) :
    combined v = ∑ i : I d, ((i.val:ℝ)+2) * (v i)^2 := by
  rw [combined,dot,dot,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [number_apply,degree,Nat.cast_add,Nat.cast_one]
  ring

theorem weighted_cs (v b : V d) : ⟪v,b⟫ ^ 2 ≤ combined v * weighted b := by
  let z := fun i : I d => (i.val:ℝ)+2
  let u := fun i : I d => √(z i) * v i
  let w := fun i : I d => b i / √(z i)
  have hp (i : I d) : 0 < z i := by unfold z; positivity
  have hw (i : I d) : u i * w i = v i * b i := by
    unfold u w
    have hh := sqrt_pos.mpr (hp i)
    field_simp
  have hu (i : I d) : u i ^ 2 = z i * (v i)^2 := by
    unfold u
    rw [mul_pow,sq_sqrt (hp i).le]
  have hb (i : I d) : w i ^ 2 = 1 / z i * (b i)^2 := by
    unfold w
    rw [div_pow,sq_sqrt (hp i).le]
    ring
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ u w
  simp only [hw,hu,hb] at h
  rw [dot,combined_eq]
  exact h

theorem averaged_weight (x : ℝ → ℝ) (t : ℝ) (b : V d) (a : ℝ)
    (hc : Continuous x) (hb : ∀ u, ‖x u‖ ≤ 1)
    (hl : ∀ u, 0 ≤ u → ∑ i : I d, share i.val u * (b i)^2 ≤ x (t+u) * a) :
    weighted b ≤ smooth x t * a := by
  have hi (i : I d) := (share_int i.val).mul_const ((b i)^2)
  have h : ∫ u, ∑ i : I d, kernel u * share i.val u * (b i)^2 ∂halfLine ≤
      ∫ u, kernel u * x (t+u) * a ∂halfLine := by
    apply integral_mono_ae (integrable_finset_sum _ fun i _ => hi i)
      ((smooth_point_int hc hb t).mul_const a)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simp only [mul_assoc,← mul_sum]
    exact mul_le_mul_of_nonneg_left (hl u (le_of_lt hu)) (kernel_nonneg u)
  rw [integral_finset_sum _ (fun i _ => hi i),integral_mul_const] at h
  simp_rw [integral_mul_const,share_integral] at h
  exact h

theorem weighted_bound (v b : V d) {y : ℝ} (hy : 0 ≤ y)
    (h : weighted b ≤ y * ⟪v,b⟫) :
    ⟪v,b⟫ ≤ y * combined v := by
  have hw : 0 ≤ combined v := by
    rw [combined_eq]
    exact sum_nonneg fun i _ => by positivity
  rcases le_or_gt ⟪v,b⟫ 0 with h₀|h₀
  · exact h₀.trans (mul_nonneg hy hw)
  have he := (weighted_cs v b).trans (mul_le_mul_of_nonneg_left h hw)
  exact le_of_mul_le_mul_right (by linarith only [he]) h₀

end Modes

variable {Ω : Type*} [Fintype Ω] {S : Signal Ω}

theorem Coherent.averaging {T : ℝ → Table S} (h : Coherent T)
    {d : ℕ} (U : Path (frame d)) (hK : ∀ t, U.K t = (T t).K d) :
    U.Averaging := by
  intro s hs t v
  let r := exp (-2*s)
  have hr : 0 < r := exp_pos _
  have h₁ : r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hs])
  have ha (x : ℝ) : U.A s x = (T x).A d r := by rw [Path.A,hK]; rfl
  have hp (x : ℝ) : 0 < U.x s x :=
    (U.contra x).adjust_pos hr (U.pos x)
  have hy : 0 ≤ smooth (U.x s) t := integral_nonneg fun u =>
    mul_nonneg (kernel_nonneg _) (hp _).le
  apply weighted_bound v (U.A s t v) hy
  apply averaged_weight _ _ _ _ (U.contX s) (U.smallX s)
  intro u hu
  have hx : 0 < (frame d).x ((T (t+u)).A d r) := by rw [← ha]; exact hp _
  have hl := (h t u hu).retained hr h₁ v hx
  have he : (stepPair u hu).ρ^2 = exp (-2*u) := by
    change exp (-u) ^ 2 = _
    rw [sq,← exp_add]
    congr 1
    ring
  rw [← ha,← ha] at hl
  simp only [he] at hl
  exact hl

end EntropySecondOrder
