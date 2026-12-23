import CutOverlaps.HistoryGuardCost

/-! Extract one arbitrarily heavy collision-free alphabet. The
length and the optional tag are common to all its letters. -/
noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {s : ℝ}
    {u w z : List A} {i j n : ℕ}

variable [Fintype A] [Nonempty A]

namespace Series
variable (r : Series q s)

theorem winner (cut : Arithmetic) (hs : 0 < s) (z : List A) (N : ℕ) (B : ℝ) :
    ∃ t i, N ≤ r.n i ∧ ∃ H ⊆ r.W i, H.Nonempty ∧ (r.bundle t z i).fits ∅ H ∧
      B ≤ (H.card : ℝ) * ‖(r.bundle t z i).R‖^s := by
  obtain ⟨δ,pos,big⟩ := r.large
  obtain ⟨k,sep⟩ := r.separated cut z
  obtain ⟨t,e,cost⟩ := (sep.and (r.padding hs z (half_pos pos))).exists
  have p : 0 < δ/4 := by positivity
  have top := Real.tendsto_exp_atTop.comp (r.top.const_mul_atTop p)
  obtain ⟨i,⟨H,sub,ne,good,count⟩,pay,large,loss,n,high⟩ := (e.and (cost.and
    (big.and ((r.top.eventually (poly k p)).and ((r.go.eventually (eventually_ge_atTop N)).and
      (top.eventually (eventually_ge_atTop B))))))).exists
  refine ⟨t,i,n,H,sub,ne,good,high.trans ?_⟩
  have gain : Real.exp (δ*(r.n i:ℝ)) ≤ ((r.W i).card:ℝ) * ‖r.L i‖^s :=
    large _ (r.live i).choose_spec
  exact price (Real.rpow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _) k gain pay loss count

end Series

end CutOverlaps.History.Sets.Guard
