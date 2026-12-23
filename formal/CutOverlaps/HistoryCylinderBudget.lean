import CutOverlaps.HistoryCylinderFast

/-! Choose one accuracy for all row lengths. The propagation
order is fixed before the normalized derivative constant. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Cylinder
open Jet

variable {n d D : ℕ} {x y z R r K B M a b c h t η : ℝ} {F G H : ℝ → ℝ}
local notation "seg" => Icc (0:ℝ) 1
variable {q δ σ L : ℝ} {u v : ℝ → ℝ}
open Scaled
open Phase (period period_pos)
variable {U V A S : ℝ → ℝ}

def widthExponent (L E : ℕ) := E + L + 1

def precision (L E n : ℕ) := L + 2^n * widthExponent L E

variable {w : ℕ → ℝ} {P E : ℕ}

structure Budget (w M : ℝ) (n P E m N : ℕ) : Prop where
  room : n * period (widthExponent P E * N) ≤ period (P*N)
  bill : fee n M (period (widthExponent P E * N)) w ≤
    period (E*m) / 4 * period (P*m)
  measured : period (precision P E n*N) = period (P*N) * period (widthExponent P E * N)^(2^n)

theorem budget (fast : Fast w) (P E : ℕ) :
    ∃ n : ℕ, ∀ M : ℝ, 1 ≤ M → ∀ᶠ m : ℕ in atTop,
      ∀ N ≥ m, Budget (w m) M n P E m N := by
  let b := widthExponent P E
  obtain ⟨n,_,width⟩ := fast.2 b
  refine ⟨n,?_⟩
  intro M big
  have m0 := zero_le_one.trans big
  let A := (n+1:ℝ) * 3^n
  have a0 : 0 ≤ A := by unfold A; positivity
  have bp : P < b := by unfold b widthExponent; omega
  have be : E + P < b := Nat.lt_succ_self _
  obtain ⟨N₀,threshold⟩ := eventually_atTop.1 (Jet.absorb bp n)
  filter_upwards [width,eventually_ge_atTop N₀,
    Jet.absorb be (4 * (A+1) * (2*M))] with m w0 m₀ cost
  intro N ge
  refine ⟨threshold N (m₀.trans ge),?_,?_⟩
  · have power := (pow_le_pow_of_le_one (fast.1 m).1 (fast.1 m).2
      (Nat.le_succ n)).trans w0
    have h := Jet.anti (Nat.mul_le_mul_left b ge)
    have sum := add_le_add (mul_le_mul_of_nonneg_left h a0) power
    refine (mul_le_mul_of_nonneg_right sum (by positivity : 0 ≤ 2*M)).trans ?_
    rw [Nat.add_mul E P m,Angles.period_add] at cost
    change (A * period (b*m) + period (b*m)) * (2*M) ≤ _
    linarith only [cost]
  rw [precision,Nat.add_mul,Angles.period_add,Nat.mul_assoc (2^n),Jet.power (2^n)]

end CutOverlaps.History.Cylinder
