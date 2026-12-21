import CutOverlaps.SiteRadius

/-! On a retained proposal the inverse magnification is bounded
by the loss of a fixed bridge times the typical upper cost. -/

noncomputable section
open Filter Set MobiusOverlaps.Cuts
namespace CutOverlaps.Guarded
open Components Angles Grid Phase TestGeometry

variable {A 𝕜 : Type*} [RCLike 𝕜] [Nonempty A] {g : A → 𝕜 → 𝕜}
    {I : Set 𝕜} (d : Distortion.Data g I) {z : I}
    {n m j : ℕ} {a b h : ℝ} {x : Path A}

theorem span (H : Word A m) (retained : x ∈ kept g z a n)
    (small : h ≤ tolerance (b*n)) (size : d.C^m*tolerance ((b-a)*n) ≤ period j) :
    anchor g (block 0 n x) H z*h ≤ period j := by
  let P := ‖deriv (product g (block 0 n x)) z‖
  let Q := ‖deriv (product g H) z‖
  have p : 0 < P := (d.norm_range _ z.property).1
  have q : 0 < Q := (d.norm_range _ z.property).1
  have lower : tolerance (a*n) ≤ P := by
    unfold P
    rw [read_product]
    exact retained
  have aux : 1 ≤ d.C^m*Q := d.derivative_lower m (extend H) z.property
  change (P*Q)⁻¹*h ≤ _
  rw [inv_mul_le_iff₀ (mul_pos p q)]
  refine small.trans ?_
  rw [show b*n = a*n+(b-a)*n by ring,tolerance_add]
  have pay : tolerance ((b-a)*n) ≤ Q*period j := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left size q.le)
    calc
      tolerance ((b-a)*n) ≤ (d.C^m*Q)*tolerance ((b-a)*n) :=
        le_mul_of_one_le_left (tolerance_pos _).le aux
      _ = Q*(d.C^m*tolerance ((b-a)*n)) := by ring
  rw [mul_assoc]
  exact mul_le_mul lower pay (tolerance_pos _).le p.le

omit [Nonempty A] in
theorem scale_span {δ : ℝ} (B m : ℕ) (gap : a < b) (positive : 0 < δ)
    (room : ((B+2:ℕ):ℝ)*δ < (b-a)/2) :
    ∀ᶠ n : ℕ in atTop, d.C^m*tolerance ((b-a)*n) ≤
      period ((B+2)*Signal.linearLevel δ n) := by
  have p := sub_pos.mpr gap
  filter_upwards [scale_width 0 positive room,Anchor.pay_inside (half_lt_self p)
    (half_pos p).le (d.C^m)] with n width small
  rw [zero_add] at width
  exact small.trans (tolerance_anti (Nat.cast_le.mpr width))

end CutOverlaps.Guarded
