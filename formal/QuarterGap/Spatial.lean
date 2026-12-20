import QuarterGap.Near

/-! Finite projection theorem. The input is a law on pairs, including
a high coordinate in the window and an adaptively sampled low one.
Only the low conditional small-ball estimates are required. -/

noncomputable section

namespace QuarterGap

open Finset Real

variable {A : Type*} [Fintype A] {k : ℕ} {X Y : A → ℝ} {P : Law A}
  {r e C w : ℝ} {bad : Finset A}

def Regular (P : Law A) (X Y : A → ℝ) (k : ℕ) (r e C : ℝ) (bad : Finset A) : Prop :=
  ∀ a, a ∉ bad → ∀ i ≤ k, ∀ b, P.bucket (cell X) k b = P.bucket (cell X) k a →
    P.weight (univ.filter fun j => cell X j = cell X b ∧ |Y j - Y a| ≤ C * width k i) ≤
      exp (e - r * bits (min i (P.bucket (cell X) k a))) * P.mass (cell X) (cell X b)

theorem Regular.shells (h : Regular P X Y k r e C bad) (hC : 1 ≤ C)
    (he : 5 + 4*C ≤ exp e) (hy : ∀ a b, |Y b - Y a| ≤ C * 2^k) (a : A) (ha : a ∉ bad) :
    Nonempty (Shells P (uniform k) (cell X) (observe X Y) k r e a) := by
  choose s hs hy' hl using fun b => level_exists k hC (hy a b)
  refine ⟨⟨s,hs,?_,?_,?_⟩⟩
  · intro i hi b hb
    have h₁ := (candidate_spec hb).1
    apply transverse _ (by linarith : 5 ≤ exp e) hi
    rw [← h₁]
    exact hl b
  · intro i hi
    apply cell_count _ (zero_le_one.trans hC) he hi
    intro b hb
    rw [← hb]
    exact hy' b
  · intro i hi b hb
    refine (P.weight_mono ?_).trans (h a ha i hi b hb)
    intro j hj
    obtain ⟨hm,hx,hs'⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hm,hx,by rw [← hs']; exact hy' j⟩

theorem window_count (hx : ∀ a, 0 ≤ X a ∧ X a < (2 : ℝ)^k) :
    ((univ.image (cell X)).card : ℝ) * exp (-bits k) ≤ 1 := by
  have hsub : univ.image (cell X) ⊆ Icc (0 : ℤ) (2^k - 1) := by
    intro n hn
    obtain ⟨a,_,rfl⟩ := mem_image.mp hn
    have hu : ⌊X a⌋ < (2 : ℤ)^k := by
      apply Int.floor_lt.mpr
      push_cast
      exact (hx a).2
    exact mem_Icc.mpr ⟨Int.floor_nonneg.mpr (hx a).1,Int.le_sub_one_of_lt hu⟩
  have hn := card_le_card hsub
  rw [Int.card_Icc,sub_add_cancel,sub_zero] at hn
  have hc : ((univ.image (cell X)).card : ℝ) ≤ (2 : ℝ)^k := by
    apply (Nat.cast_le.mpr hn).trans
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by positivity)]
    push_cast
    exact le_rfl
  rw [exp_neg,bits_exp,← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr hc

/-- All errors are explicit. The parameter is uniform and independent.
The information and the corresponding costs are measured in nats. -/
theorem spatial_window (h : Regular P X Y k r e C bad) (hC : 1 ≤ C)
    (he : 5 + 4*C ≤ exp e) (hr : r ≤ 1) (hw : 0 ≤ w)
    (hx : ∀ a, 0 ≤ X a ∧ X a < (2 : ℝ)^k) (hy : ∀ a b, |Y b - Y a| ≤ C * 2^k) :
    let f := r-w
    bits k * f + (1-f)*P.entropy (cell X) -
      (3*e + log 2 + 2*log (k+1) + P.weight bad * bits k + (1-f)) ≤
      (uniform k).avg (fun m => P.entropy (observe X Y m)) -
        w * P.avg (fun a => bits (P.bucket (cell X) k a)) := by
  have he' : 0 ≤ e := by
    apply Real.one_le_exp_iff.mp
    linarith
  have hu := adaptive_window P (uniform k) (cell X) (observe X Y) k hr he' hw bad
    (h.shells hC he hy)
  have hc := mul_le_mul_of_nonneg_left (window_count hx) (show 0 ≤ 1-(r-w) by linarith)
  dsimp only [loss] at hu ⊢
  linarith

end QuarterGap
