import SmoothImages.Joint
import SmoothImages.Edge

noncomputable section

open Real

namespace SmoothImages

variable {ι : Type*} [Fintype ι]

variable {Ω : Type*} [Fintype Ω] [DecidableEq ι] {p : Ω → ℝ} {n : ℕ}

/-- Power sum of a conditional label row, after resampling a single letter. -/
def rowPower (p : Ω → ℝ) (S : (Fin n → Ω) → ι) (q : ℝ) (k : Fin n) (i : ι) : ℝ :=
  ∑ j, (joint p S k i j / masses (productWeight p n) S i) ^ q

variable {L R V : ℝ}

/-- A finite bound for one conditional Rényi order below one suffices.
Neither a deterministic bound on the number of changed labels nor a bound on
the change in the log mass of an individual outcome is required. -/
theorem row_charge (hp : ∀ b, 0 < p b) (hs : ∑ b, p b = 1)
    (S : (Fin n → Ω) → ι) (hm : ∀ i, 0 < masses (productWeight p n) S i)
    (hL : 0 < L) (k : Fin n) (i : ι) (hr : rowPower p S (1 - 2 * L) k i ≤ R) :
    piece (productWeight p n) S (infoCharge p S L k) i ≤
      (4 / L ^ 2 * R) * masses (productWeight p n) S i := by
  let m := masses (productWeight p n) S
  rw [charge_row]
  calc
    _ ≤ 4 / L ^ 2 * m i * rowPower p S (1 - 2 * L) k i := by
      rw [rowPower, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      exact edge_cost hL (hm i) (hm j) (joint_nonneg hp S k i j)
        (joint_le hp hs S k i j) (entropy m)
    _ ≤ 4 / L ^ 2 * m i * R :=
      mul_le_mul_of_nonneg_left hr (mul_nonneg (by positivity) (hm i).le)
    _ = _ := by dsimp [m]; ring

theorem rows_concentrated (hp : ∀ b, 0 < p b) (hs : ∑ b, p b = 1)
    (S : (Fin n → Ω) → ι) (hm : ∀ i, 0 < masses (productWeight p n) S i)
    (hL : 0 < L) (hr : ∀ k i, rowPower p S (1 - 2 * L) k i ≤ R)
    (hV : 0 ≤ V) (hR : ↑n * (4 / L ^ 2 * R) ≤ V)
    (hb : ∀ i, |centered (masses (productWeight p n) S) i| ≤ V * L) :
    Concentrated (masses (productWeight p n) S) V :=
  label_concentration hp hs S hm hV hR hb
    (fun k i => row_charge hp hs S hm hL k i (hr k i))

end SmoothImages
