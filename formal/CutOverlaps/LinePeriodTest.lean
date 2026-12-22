import CutOverlaps.LineLinearizer

/-!
A tail moving the fixed point gives an accumulating sequence of
periodic points. One repeated absolute value on any unbounded
subsequence already forces an affine identity in the linearizer.
-/

noncomputable section
open Set Filter Topology Function Metric

namespace CutOverlaps.Line

def Repeated (g P : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ d : ℝ, ∃ᶠ n : ℕ in atTop, ∃ x ∈ segment,
    (g^[n] ∘ P) x = x ∧ |deriv (g^[n] ∘ P) x| = |deriv g c| ^ n * d

namespace Linearizer

variable {g P : ℝ → ℝ} {c : ℝ} (q : Linearizer g c)
    (forward : MapsTo g segment segment) (smooth : AnalyticOnNhd ℝ g segment)

include forward in
theorem iterated (n : ℕ) {x : ℝ} (hx : x ∈ segment) :
    q.h (g^[n] x) = deriv g c ^ n * q.h x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',q.linearizes _ ((forward.iterate n) hx),ih,pow_succ']
    ring

include forward smooth in
theorem iterated_rule (n : ℕ) {x : ℝ} (hx : x ∈ segment) :
    DifferentiableAt ℝ g^[n] x ∧
    deriv q.h (g^[n] x) * deriv g^[n] x = deriv g c ^ n * deriv q.h x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx' := forward.iterate n hx
    have diff := (smooth _ hx').differentiableAt
    rw [iterate_succ']
    refine ⟨diff.comp x ih.1,?_⟩
    rw [deriv_comp x diff ih.1,comp_apply,← mul_assoc,q.rule _ hx',
      mul_assoc,ih.2,pow_succ',mul_assoc]

include forward smooth in
theorem periodic_value (inv : MapsTo P segment segment) (an : AnalyticOnNhd ℝ P segment)
    (nz : deriv g c ≠ 0) {n : ℕ} {x d : ℝ} (hx : x ∈ segment)
    (fixed : (g^[n] ∘ P) x = x)
    (eq : |deriv (g^[n] ∘ P) x| = |deriv g c| ^ n * d) :
    |deriv (q.h ∘ P) x| = |deriv q.h x| * d := by
  obtain ⟨diff,rule⟩ := q.iterated_rule forward smooth n (inv hx)
  rw [comp_apply] at fixed
  rw [fixed] at rule
  have identity : deriv g c ^ n * deriv (q.h ∘ P) x =
      deriv q.h x * deriv (g^[n] ∘ P) x := by
    have h := (an _ hx).differentiableAt
    rw [deriv_comp x (q.analytic _ (inv hx)).differentiableAt h,
      deriv_comp x diff h,← mul_assoc,← rule,mul_assoc]
  have absid := congrArg abs identity
  rw [abs_mul,abs_mul,abs_pow,eq,mul_left_comm] at absid
  exact mul_left_cancel₀ (pow_ne_zero n (abs_ne_zero.mpr nz)) absid

include q forward in
theorem near_center (hc : c ∈ segment) (small : |deriv g c| < 1) (nz : deriv g c ≠ 0)
    (inv : MapsTo P segment segment) (moved : P c ≠ c) (ε : ℝ) (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ segment, (g^[n] ∘ P) x = x → x ≠ c ∧ dist x c < ε := by
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) small
  have l : Tendsto (fun n : ℕ => q.C * (|deriv g c| ^ n * q.C)) atTop (𝓝 0) := by
    simpa using (lim.mul_const q.C).const_mul q.C
  filter_upwards [l.eventually (gt_mem_nhds pos)] with n hn
  intro x hx fixed
  have iden := q.iterated forward n (inv hx)
  rw [comp_apply] at fixed
  rw [fixed] at iden
  constructor
  · rintro rfl
    rw [q.center] at iden
    have zero := (mul_eq_zero.mp iden.symm).resolve_left (pow_ne_zero n nz)
    have bad := q.lower (inv hc) hc
    rw [zero,q.center,dist_self,mul_zero] at bad
    exact moved (dist_le_zero.mp bad)
  · have left := q.lower hx hc
    have right := q.upper (inv hx) hc
    have unit : dist (P x) c ≤ 1 := by
      rw [Real.dist_eq,abs_le]
      exact ⟨by linarith [(inv hx).1,hc.2],by linarith [(inv hx).2,hc.1]⟩
    rw [q.center,dist_zero_right,Real.norm_eq_abs] at left right
    rw [iden,abs_mul,abs_pow] at left
    have top := right.trans (mul_le_of_le_one_right q.pos.le unit)
    exact left.trans_lt (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left top (pow_nonneg (abs_nonneg _) _)) q.pos.le) hn)

end Linearizer
end CutOverlaps.Line
