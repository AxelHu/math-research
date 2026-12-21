import CutOverlaps.SlopeBands
import CutOverlaps.SlopeCost

/-! Exponential derivative decay on the enlargement. The finite
suffix needed for entry into the contracting region costs a fixed
factor, independent of the word and the desired test scale. -/

noncomputable section
open Set Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Components.RegularSystem

variable {A 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {g : A → 𝕜 → 𝕜} {I J K : Set 𝕜} (r : RegularSystem g I J)

include r in
theorem suffix_bound {M ρ : ℝ} (pos : 0 < ρ)
    (up : ∀ a, ∀ z ∈ J, ‖deriv (g a) z‖ ≤ M) {t : ℕ}
    (entry : ∀ m ≥ t, ∀ w : Path A, MapsTo (composeMaps g m w) J
      {z | ∀ a, ‖deriv (g a) z‖ ≤ ρ}) (n : ℕ) (w : Path A)
    {z : 𝕜} (hz : z ∈ J) : ‖deriv (composeMaps g (t+n) w) z‖ ≤ ρ^n * M^t := by
  induction n generalizing w with
  | zero =>
    rw [Nat.add_zero,pow_zero,one_mul]
    exact r.derivative_max up _ _ hz
  | succ n ih =>
    rw [Nat.add_succ,r.derivative_first _ _ hz,norm_mul,pow_succ',mul_assoc]
    exact mul_le_mul (entry (t+n) (by omega) (shift 1 w) hz (w 0))
      (ih (shift 1 w)) (norm_nonneg _) pos.le

variable [Fintype A] [Nonempty A]

include r in
theorem decay (compact : IsCompact K) (live : K.Nonempty) (sub : K ⊆ J)
    (forward : ∀ a, MapsTo (g a) K K)
    (small : ∀ a, ∀ x ∈ K, ‖deriv (g a) x‖ < 1) (B : ℕ) :
    ∃ R : ℕ, 0 < R ∧ ∀ N m : ℕ, 0 < N → R*N ≤ m → ∀ w : Path A,
      ∀ z ∈ J, ‖deriv (composeMaps g m w) z‖ ≤ tolerance ((B*N:ℕ):ℝ) := by
  obtain ⟨M,hM,up⟩ := r.outer_bound (live.mono sub)
  obtain ⟨ρ,⟨pos,lt⟩,near⟩ := r.inner_slope compact live sub small
  obtain ⟨t,entry⟩ := eventually_atTop.1 (r.uniform_entry compact live sub forward near)
  obtain ⟨R,hR,cost⟩ := slope_cost hM pos lt t B
  refine ⟨R,hR,?_⟩
  intro N m hn long w z hz
  obtain ⟨n,rfl,pay⟩ := cost N m hn long
  exact (r.suffix_bound pos up entry n w hz).trans pay

end CutOverlaps.Components.RegularSystem
