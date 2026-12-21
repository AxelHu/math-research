import CutOverlaps.SinglePhase

/-! Reuse the stationary comparison with a finite change of the
four sampled levels. The terminal value of the reindexed profile
cancels. A single decaying error from the original grid bounds
every resulting price difference. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.First
open Grid Phase

variable {A : Type*} [MeasurableSpace A]

def remap (g : Scales A) {φ : ℕ → ℕ} (h : Monotone φ) : Scales A where
  atLevel i := g.atLevel (φ i)
  nested _ _ le := g.nested (h le)
  future i := g.future (φ i)

structure Schedule (n B q : ℕ) where
  big : 6 ≤ n
  later : n ≤ q
  l : ℕ
  two : 2 ≤ l
  growth : n+1 ≤ 2^l
  short : 2^l ≤ 2*n
  left : 2^l ≤ B*n
  right : B*n ≤ 2^q

namespace Schedule
variable {n B q : ℕ} (a : Schedule n B q)

def index (i : ℕ) :=
  if highLevel n ≤ i then 2 * 2^q else if fine n ≤ i then 2^q
  else if mid n ≤ i then B*n else 2^a.l

theorem monotone : Monotone a.index := by
  intro i j le
  have h := a.left
  have t := a.right
  unfold index
  split_ifs <;> omega

def scales (g : Scales A) := remap g a.monotone

include a in
theorem order :
    low n < mid n ∧ mid n < fine n ∧ fine n < highLevel n := by
  have h := low_big a.big
  have t := mid_double a.big
  have r := high_double a.big
  have s := fine_big n
  have m : mid n < fine n := (Nat.div_lt_self (by positivity : 0 < (2:ℕ)^n)
    (by decide : 1 < 4)).trans_le (le_self_pow₀
      (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) (by decide))
  omega

theorem at_low (g : Scales A) :
    (a.scales g).atLevel (low n) = g.atLevel (2^a.l) := by
  change g.atLevel (a.index _) = _
  have h := a.order
  congr 1
  unfold index
  split_ifs <;> omega

theorem at_mid (g : Scales A) :
    (a.scales g).atLevel (mid n) = g.atLevel (B*n) := by
  change g.atLevel (a.index _) = _
  have h := a.order
  congr 1
  unfold index
  split_ifs <;> omega

theorem at_fine (g : Scales A) :
    (a.scales g).atLevel (fine n) = g.atLevel (2^q) := by
  change g.atLevel (a.index _) = _
  have h := a.order
  congr 1
  unfold index
  split_ifs <;> omega

theorem at_high (g : Scales A) :
    (a.scales g).atLevel (highLevel n) = g.atLevel (2 * 2^q) := by
  change g.atLevel (a.index _) = _
  simp [index]

variable [MeasurableSingletonClass A] [Fintype A]

theorem drop_bound (g : Scales A) (p : Process A) {C : ℝ} (hc : 0 ≤ C) :
    Grid.drop ((a.scales g).profile p C hc) n ≤ (g.profile p 0 le_rfl).e n := by
  have l : (a.scales g).price p (low n) = g.price p (2^a.l) := by
    simp only [Scales.price,Scales.cost,a.at_low]
  have r : (a.scales g).price p (highLevel n) = g.price p (2 * 2^q) := by
    simp only [Scales.price,Scales.cost,a.at_high]
  change ((a.scales g).price p (low n) - (a.scales g).terminal p) -
    ((a.scales g).price p (highLevel n) - (a.scales g).terminal p) ≤
    g.price p n - g.terminal p
  rw [l,r,sub_sub_sub_cancel_right]
  exact sub_le_sub (g.price_anti p (Nat.le_of_succ_le a.growth)) (ciInf_le (g.bdd p) _)

end Schedule
end CutOverlaps.First
