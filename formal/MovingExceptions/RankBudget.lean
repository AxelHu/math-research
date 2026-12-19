import MovingExceptions.Threshold

/-! Retain the number of missing rows in the tangent count. In this
file c is a lower bound on the number of missing rows. -/
namespace MovingExceptions
open Module Submodule

noncomputable def missing (a : ℝ) : ℕ := max 1 ⌈a⌉₊

theorem rank_budget {u k : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hu : u < k) (he : (u : ℝ) + a ≤ k) :
    0 < missing a ∧ u + missing a ≤ k := by
  have hb := (cost_limits_rank ha he).2
  unfold missing
  omega

theorem pin_budget {u v k : ℕ} {a : ℝ}
    (ha : 0 ≤ a) (hu : u < k) (he : (u : ℝ) + a ≤ k) :
    missing a * (v + missing a - k + 1) ≤ (k-u) * (v-u+1) := by
  obtain ⟨_,h⟩ := rank_budget ha hu he
  exact Nat.mul_le_mul (by omega) (by omega)

/-- The field dimension p is bounded by the actual rank u. -/
def RankBudget (Δ : ℕ → ℕ) (k v c b : ℕ) : Prop :=
  ∀ p, p+c ≤ k → b+p ≤ (k-p-1)*Δ (v+c-k) + Δ (v+c-k+p)

theorem budget_arithmetic (Δ : ℕ → ℕ) (hm : Monotone Δ)
    {n k p z z₀ u v j c b : ℕ} (hc : 0 < c) (hu : u+c ≤ k)
    (bound : RankBudget Δ k v c b) (hp : p ≤ u) (hz : z ≤ n)
    (cost : j + z ≤ k*z + p*(n-z+1) + z₀)
    (first : Δ (v-u) + z ≤ n) (stationary : Δ (v-u+p) + z₀ ≤ n) :
    j + b ≤ k*n := by
  have ha := bound p (by omega)
  have h₁ := hm (show v+c-k ≤ v-u by omega)
  have h₂ := hm (show v+c-k+p ≤ v-u+p by omega)
  have h₃ := Nat.mul_le_mul_left (k-p-1) (show Δ (v+c-k) ≤ n-z by omega)
  have he : (k-p-1)*(n-z) + p*(n-z) + (n-z) = k*(n-z) := by
    rw [← Nat.add_mul,← Nat.succ_mul,show (k-p-1+p).succ = k by omega]
  have hn : k*(n-z) + k*z = k*n := by rw [← Nat.mul_add,Nat.sub_add_cancel hz]
  rw [Nat.mul_add,Nat.mul_one] at cost
  omega

theorem budget_endpoint (Δ : ℕ → ℕ) (hm : Monotone Δ)
    (hi : ∀ j, Δ (j+1) ≤ Δ j + Δ 1)
    {k v c b : ℕ} (hc : 0 < c) (hck : c ≤ k) (hw : k < v+c)
    (he : b+(k-c) ≤ (c-1)*Δ (v+c-k) + Δ v) :
    RankBudget Δ k v c b := by
  intro p hp
  have hstep (i a : ℕ) : Δ (i+a) ≤ Δ i + a * Δ (v+c-k) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [← Nat.add_assoc,Nat.succ_mul]
      have hle := hm (show 1 ≤ v+c-k by omega)
      exact (hi (i+a)).trans (by omega)
  have hs := hstep (v+c-k+p) (k-c-p)
  rw [show v+c-k+p+(k-c-p)=v by omega] at hs
  rw [show k-p-1=c-1+(k-c-p) by omega,Nat.add_mul]
  omega

variable {ι W K E : Type*} [Fintype ι]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [Field K] [Algebra ℝ K] [AddCommGroup E] [Module K E] [Module ℝ E]
  [IsScalarTower ℝ K E] [FiniteDimensional K E]

theorem rank_budget_codimension (Δ : ℕ → ℕ) (hm : Monotone Δ)
    (closed : ∀ x : K, IsIntegral ℝ x → ∃ y : ℝ, algebraMap ℝ K y = x)
    (D : W →ₗ[ℝ] E) (a : ι → W) (J : Submodule ℝ (ι → W))
    (vel : ∀ b : J, AdmissibleVelocity K D a b.val)
    (bad : Defect K D a J) {v b : ℕ} {h : ℝ}
    (hv : finrank K (rowSpace K D a) ≤ v)
    (hr : finrank K (rowSpace K D a) < Fintype.card ι)
    (hh : 0 ≤ h) (he : (finrank K (rowSpace K D a) : ℝ) + h ≤ Fintype.card ι)
    (bound : RankBudget Δ (Fintype.card ι) v (missing h) b)
    (price : ∀ U : Submodule K E, U ≤ rowSpace K D a →
      Δ (v - finrank K U) + finrank ℝ (preRows D U) ≤ finrank ℝ W) :
    finrank ℝ J + b ≤ finrank ℝ (ι → W) := by
  obtain ⟨hc,hu⟩ := rank_budget hh hr he
  obtain ⟨U,hU,_,hcost⟩ := moving_row_estimate closed D a J vel bad
  have hst := price U hU
  have hud := finrank_mono hU
  rw [show v - finrank K U = v - finrank K (rowSpace K D a) +
      (finrank K (rowSpace K D a) - finrank K U) by omega] at hst
  simpa [finrank_pi_fintype] using budget_arithmetic Δ hm hc hu bound
    (Nat.sub_le (finrank K (rowSpace K D a)) (finrank K U))
    (preRows D (rowSpace K D a)).finrank_le hcost (price _ le_rfl) hst

end MovingExceptions
