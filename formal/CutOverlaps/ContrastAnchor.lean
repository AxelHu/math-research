import CutOverlaps.PeakChain

/-! Relate the growth rank to the actual two supremum norms on
the compact domains. Half the inner supremum suffices as a witness. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Zeros
open Components Geometric

variable {A : Type*} {g : A → ℂ → ℂ} {I J : Set ℂ} {b : ℕ}

theorem outer_value (r : RegularSystem g I J) (n : ℕ) (w : Path A) (x : J) :
    (((multiply r.outer n w).map x):ℂ) = composeMaps g n w x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [multiply,Action.product_apply,ih]
    rfl

theorem growth_rank {d M : ℝ} (pos : 0 < d) (order : d ≤ M) :
    1 ≤ height M d ∧ ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ 2*height M d ∧
      M ≤ (2:ℝ)^n * (d/2) := by
  have big : 1 ≤ M/d := (one_le_div pos).mpr order
  have nz := zero_lt_one.trans_le big
  have unit : 1 ≤ height M d := le_add_of_nonneg_right
    (div_nonneg (Real.log_nonneg big) log_two_pos.le)
  let n := ⌈height M d⌉₊
  have lo : height M d ≤ n := Nat.le_ceil _
  have hi : (n:ℝ) < height M d + 1 := Nat.ceil_lt_add_one (zero_le_one.trans unit)
  have positive : 0 < (n:ℝ) := zero_lt_one.trans_le (unit.trans lo)
  refine ⟨unit,n,by exact_mod_cast positive,by linarith only [unit,hi],?_⟩
  have rank : 2*(M/d) ≤ (2:ℝ)^n := by
    rw [←Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by norm_num) nz.ne',Real.log_pow]
    have h := mul_le_mul_of_nonneg_right lo log_two_pos.le
    rwa [height,add_mul,one_mul,div_mul_cancel₀ _ log_two_pos.ne'] at h
  rw [←mul_div_assoc,div_le_iff₀ pos] at rank
  linarith only [rank]

variable [Nonempty A] [CompactSpace I] [CompactSpace J]

theorem bounded_contrast (r : RegularSystem g I J) (u v : Word A b)
    (pos : 0 < normGap r.inner u v) :
    normGap r.inner u v ≤ normGap r.outer u v ∧
      Bounded J (contrast g u v) (normGap r.outer u v) := by
  have le : normGap r.inner u v ≤ normGap r.outer u v :=
    inner_le_outer r.extension b (extend u) (extend v)
  refine ⟨le,pos.trans_le le,fun _ hx => (contrast_diff r u v hx).differentiableWithinAt,?_⟩
  intro x hx
  have q := Action.at_le (point r.outer b u) (point r.outer b v) ⟨x,hx⟩
  change dist (((multiply r.outer b (extend u)).map ⟨x,hx⟩):ℂ)
    (((multiply r.outer b (extend v)).map ⟨x,hx⟩):ℂ) ≤ normGap r.outer u v at q
  rw [outer_value,outer_value,dist_eq_norm] at q
  exact q

omit [CompactSpace J] in
theorem inner_peak (r : RegularSystem g I J) (u v : Word A b)
    (pos : 0 < normGap r.inner u v) :
    ∃ x ∈ I, normGap r.inner u v / 2 < ‖contrast g u v x‖ := by
  by_contra! low
  have le : normGap r.inner u v ≤ normGap r.inner u v / 2 := by
    apply (r.close b (extend u) (extend v) (half_pos pos).le).mpr
    intro x hx
    rw [dist_eq_norm]
    exact low x hx
  exact (half_lt_self pos).not_ge le

end CutOverlaps.Zeros
