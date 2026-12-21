import CutOverlaps.SignalGridPrice

/-! Endpoint readings at a linear mesh. A fixed exceptional set
of arbitrarily small mass suffices for a sublinear price. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Signal

def linearLevel (a : ℝ) (n : ℕ) := ⌈a*n⌉₊

theorem lower (a : ℝ) (n : ℕ) : a*n ≤ (linearLevel a n:ℝ) := Nat.le_ceil _

theorem upper {a : ℝ} (nn : 0 ≤ a) (n : ℕ) : (linearLevel a n:ℝ) ≤ a*n+1 :=
  (Nat.ceil_lt_add_one (mul_nonneg nn (Nat.cast_nonneg n))).le

theorem line {a b : ℝ} (lt : a < b) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, a*n+C ≤ b*n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (C/(b-a)))] with n high
  linarith only [(div_le_iff₀ (sub_pos.mpr lt)).mp high]

theorem diverge {a : ℝ} (pos : 0 < a) : Tendsto (linearLevel a) atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [line pos (m:ℝ)] with n le
  apply Nat.cast_le (α := ℝ) |>.mp
  simpa only [zero_mul,zero_add] using le.trans (lower a n)

end CutOverlaps.Signal

namespace CutOverlaps.Phase.Coding
open Components Angles Cells Presentation Signal

variable {A K : Type*} [MeasurableSpace A] [Fintype K] [Nonempty A]
    (d : Coding A K) (p : Process A)
    {P : ℕ → Cells (Path A)} {i : ℕ → ℕ} {a : ℝ}

theorem sublinear (nn : 0 ≤ a)
    (good : ∀ η : ℝ, 0 < η →
      ∃ B : Set (Path A), MeasurableSet B ∧ p.law.real Bᶜ ≤ η ∧
        ∀ᶠ n : ℕ in atTop, d.shortOn B (P n) (i n) (linearLevel a n)) :
    Tendsto (fun n => entropy p.law univ (Grid.moved (d.cell 0 (linearLevel a n)) (i n))
      (P n) / n) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ lt => Eventually.of_forall fun _ => lt.trans_le
    (div_nonneg (entropy_nonneg _ MeasurableSet.univ _ _) (Nat.cast_nonneg _)),?_⟩
  intro ε pos
  obtain ⟨j,big⟩ := pow_unbounded_of_one_lt d.bound (by norm_num : (1:ℝ) < 2)
  let c : ℝ := Fintype.card K
  have cp := (Nat.cast_nonneg (Fintype.card K) : (0:ℝ) ≤ c)
  let η := ε/(c*a+1)
  have hp : 0 < η := by unfold η; positivity
  have lt : η*c*a < ε := by
    have eq : η*(c*a+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [eq,hp]
  obtain ⟨B,mB,price,near⟩ := good η hp
  filter_upwards [near,eventually_gt_atTop 0,line lt (listCost K+η*c*(j+4)+1)]
    with n hit hn high
  have le := d.local_price p big mB hit
  have adj := mul_le_mul price (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (le_refl (j:ℝ)) (Signal.upper nn n)) (le_refl (3:ℝ))) cp)
    (by positivity) hp.le
  refine (div_lt_iff₀ (by positivity : (0:ℝ) < n)).mpr ?_
  unfold c at high adj
  linarith only [le,high,adj]

end CutOverlaps.Phase.Coding
