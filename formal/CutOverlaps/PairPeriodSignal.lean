import CutOverlaps.PairPeriodLimit
import CutOverlaps.PairPeriodRatio

/-! The rate can be recognized from the readings alone, without
knowing their common limit or guessing a decay exponent. -/

noncomputable section
open Set Filter Topology
namespace CutOverlaps.Line.Period

def Signature (M : ℕ → ℝ) (t : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∃ k : ℕ, 0 < k ∧
    Leading (fun n => M n-D) (t^k) ∧
    Tendsto M atTop (𝓝 D) ∧
    (∀ᶠ n in atTop, ∀ m > n, |M m-D| < |M n-D|) ∧
    Tendsto (fun n => (M (n+2)-M (n+1))/(M (n+1)-M n)) atTop (𝓝 (t^k))

theorem signature {M : ℕ → ℝ} {t : ℝ} (slope : 0 < |t| ∧ |t| < 1)
    (lead : ∃ D : ℝ, 0 < D ∧ ∃ k : ℕ, 0 < k ∧ Leading (fun n => M n-D) (t^k)) :
    Signature M t := by
  obtain ⟨D,pd,k,pk,h⟩ := lead
  have nz := pow_ne_zero k (abs_pos.mp slope.1)
  have small : |t^k| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ slope.1.le slope.2 pk.ne'
  refine ⟨D,pd,k,pk,h,?_,h.strict nz small,?_⟩
  · simpa using (h.zero nz small).add_const D
  have ratio := (h.adjacent nz small).ratio nz
  simpa only [sub_sub_sub_cancel_right] using ratio

theorem repeated_pairs {g P : ℝ → ℝ} {c : ℝ} (nz : deriv g c ≠ 0)
    (yes : Repeated g P c) :
    ∀ N : ℕ, ∃ n ≥ N, ∃ m > n, ∃ z ∈ segment, ∃ w ∈ segment,
      (g^[n] ∘ P) z = z ∧ (g^[m] ∘ P) w = w ∧ value g P c n z = value g P c m w := by
  obtain ⟨d,many⟩ := yes
  intro N
  obtain ⟨n,hn,z,hz,fz,vz⟩ := frequently_atTop.mp many N
  obtain ⟨m,hm,w,hw,fw,vw⟩ := frequently_atTop.mp many (n+1)
  exact ⟨n,hn,m,hm,z,hz,w,hw,fz,fw,
    ((value_eq nz).mpr vz).trans ((value_eq nz).mpr vw).symm⟩

end CutOverlaps.Line.Period
