import CutOverlaps.PairRadial

/-! Uniform real distortion without a coding process. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Line
open Components TestGeometry

variable {A : Type*} {f : A → ℝ → ℝ}

theorem Interval.word_data [Fintype A] (s : Interval f) :
    Nonempty (Distortion.Data f segment) := by
  have step (i : A) {x y : ℝ} (hx : x ∈ segment) (hy : y ∈ segment) (ne : x ≠ y) :
      f i x ≠ f i y ∧ dist (f i x) (f i y) < dist x y := by
    have ordered := @real_pair segment (f i) (convex_Icc _ _) (s.analytic i)
      (fun u hu => (Swap.letter s i).nz u hu) (fun u hu => (s.slope i u hu).2)
    rcases ne.lt_or_gt with lt|gt
    · exact ordered hx hy lt
    obtain ⟨diff,short⟩ := ordered hy hx gt
    rw [dist_comm, dist_comm x]
    exact ⟨diff.symm,short⟩
  have bounds (i : A) (x : ℝ) (hx : x ∈ segment) :
      0 < ‖deriv (f i) x‖ ∧ ‖deriv (f i) x‖ < 1 := by
    rw [Real.norm_eq_abs]
    exact s.slope i x hx
  have inj (i : A) : InjOn (f i) segment :=
    fun _ hx _ hy eq => by_contra fun ne => (step i hx hy ne).1 eq
  obtain ⟨C,ρ,c,r,test⟩ := Distortion.common (g := f) (Z := segment) fun i =>
    Distortion.uniform_secant isCompact_Icc (s.analytic i) (bounds i) (inj i)
      fun _ hx _ hy ne => (step i hx hy ne).2
  exact ⟨C,c,ρ,r,isCompact_Icc,s.forward,fun i _ hx => (Swap.letter s i).diff hx,test⟩

namespace Swap

variable [Nonempty A] {m : ℕ} (d : Distortion.Data f segment)
    {x y : ℝ}

theorem contracts (v : Word A m) (hx : x ∈ segment) (hy : y ∈ segment) :
    dist (product f v x) (product f v y) ≤ d.ρ ^ m * dist x y := by
  suffices ∀ n : ℕ,
      dist (composeMaps f n (extend v) x) (composeMaps f n (extend v) y) ≤
        d.ρ ^ n * dist x y from this m
  intro n
  induction n generalizing x y with
  | zero => simp [composeMaps]
  | succ n ih =>
    let i := extend v n
    rw [composeMaps,Function.comp_apply,Function.comp_apply,pow_succ,mul_assoc]
    exact (ih (d.forward i hx) (d.forward i hy)).trans
      (mul_le_mul_of_nonneg_left (d.step i y hy x hx).contracts (pow_nonneg d.small.1.le n))

include d in
theorem shrinks (v : Word A m) (hx : x ∈ segment) (hy : y ∈ segment) :
    dist (product f v x) (product f v y) ≤ dist x y :=
  (contracts d v hx hy).trans (mul_le_of_le_one_left dist_nonneg
    (pow_le_one₀ d.small.1.le d.small.2.le))

theorem derivative (v : Word A m) (hx : x ∈ segment) :
    (d.C^m)⁻¹ ≤ |deriv (product f v) x| := by
  have c : 0 < d.C := zero_lt_one.trans_le d.big
  rw [inv_le_iff_one_le_mul₀ (pow_pos c _),←Real.norm_eq_abs,mul_comm]
  exact d.derivative_lower m (extend v) hx

theorem distortion (v : Word A m) (hx : x ∈ segment) (hy : y ∈ segment) :
    dist (reading (product f v) x) (reading (product f v) y) ≤
      (d.rate / Real.log 2) * dist x y := by
  have h := (d.all_words m (extend v) hy hx).2
  have pos (t : ℝ) (ht : t ∈ segment) : 0 < ‖deriv (composeMaps f m (extend v)) t‖ :=
    pos_of_mul_pos_right (zero_lt_one.trans_le (d.derivative_lower m (extend v) ht))
      (pow_nonneg (zero_le_one.trans d.big) m)
  have a := Real.log_le_log (pos x hx) h.forward.growth
  have b := Real.log_le_log (pos y hy) h.reverse.growth
  rw [Real.log_mul (Real.exp_pos _).ne' (pos y hy).ne',Real.log_exp] at a
  rw [Real.log_mul (Real.exp_pos _).ne' (pos x hx).ne',Real.log_exp] at b
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold reading Angles.radial product
  rw [Real.dist_eq,←sub_div,abs_div,abs_of_pos logpos,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (abs_le.mpr
    ⟨by linarith only [b],by linarith only [a]⟩) logpos.le

end Swap
end CutOverlaps.Line
