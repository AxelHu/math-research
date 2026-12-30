import PrimeObstruction.IntegralFull
import PrimeObstruction.Denominator

/-! # Lower bound on the full table, including all prime powers -/
noncomputable section
namespace PrimeObstruction.Integral

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Any signed word with constant O counts and vanishing integral
coefficients through degree c on every permutation needs the full
least common multiple as soon as there are at least c + 1 labels. -/
theorem multiplier_dvd_counts {c : ℕ} {k : ℤ} {l : Signed (Symbol σ)}
    (h : PassesFull ℤ c l) (hk : OddCounts k l) (hs : c < Fintype.card σ) :
    (multiplier c : ℤ) ∣ k := by
  have hn : multiplier c ∣ k.natAbs := by
    apply multiplier_dvd
    intro d hd hc
    have hh := Int.natAbs_dvd_natAbs.mpr (dvd_at h hk hs hd hc)
    simpa using hh
  exact Int.natAbs_dvd_natAbs.mp (by simpa using hn)

end PrimeObstruction.Integral
