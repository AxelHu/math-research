import CutOverlaps.ProjectionBill

/-! Packet parameters are chosen after the gap and the desired
threshold. The start of the spelling limit may depend on all these
parameters, while the unit gain constant is already fixed. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace CutOverlaps.Dictionary.Frames.Pace

variable {d : ℕ} {η δ τ : ℝ}

theorem stretch (B : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ n : ℕ, 0 < n ∧ B ≤ a*n := by
  obtain ⟨n,h⟩ := exists_nat_gt (max (B/a) 0)
  exact ⟨n,Nat.cast_pos.mp (lt_of_le_of_lt (le_max_right _ _) h),
    (div_le_iff₀' ha).mp ((le_max_left _ _).trans h.le)⟩

theorem padded (d k : ℕ) : 2*d*2^k ≤ 2^(2*d+k) := by
  rw [pow_add]
  exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

theorem tune (d : ℕ) (L C : ℝ) (hη : 0 < η) (hδ : 0 < δ) (ht : 0 < τ)
    (k₀ : ℕ) :
    ∃ a : Pace d, k₀ ≤ a.k ∧ a.δ = δ ∧ a.η = η ∧
      L*a.fixed + (δ*τ/2)*a.k*a.q + a.r*C ≤ τ*a.weight*a.q := by
  let γ := δ*τ/2
  have hg : 0 < γ := by unfold γ; positivity
  obtain ⟨k₁,hk₁,ak⟩ := stretch (L*Packet.overhead d) hg
  let k := max k₀ k₁
  have hk : 0 < k := hk₁.trans_le (le_max_right _ _)
  have k' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have small : L*Packet.overhead d ≤ γ*k :=
    ak.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_right _ _)) hg.le)
  let b := 2*d+k
  have hb : 0 < b := Nat.add_pos_right _ hk
  obtain ⟨r,hr,ar⟩ := stretch (L*(2*δ)*4^b) (mul_pos hg hη)
  let w := 2*δ*k
  have loss : L*(w*((4:ℝ)^b/(r*η))) ≤ γ*k := by
    rw [←mul_assoc,←mul_div_assoc,div_le_iff₀ (by positivity)]
    unfold w
    linarith only [mul_le_mul_of_nonneg_right ar k'.le]
  obtain ⟨q,hq,aq⟩ := stretch (L*(4*d+(r:ℝ)*(3*d))+r*C) (mul_pos hg k')
  let a : Pace d := ⟨q,k,b,b,r,δ,η,hq,hk,hb,le_rfl,hr,hδ,hη,padded d k⟩
  refine ⟨a,le_max_left _ _,rfl,rfl,?_⟩
  have B := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg q)
  have R := mul_le_mul_of_nonneg_right loss (Nat.cast_nonneg q)
  change L*(q*(w*((4:ℝ)^b/(r*η))+Packet.overhead d)+4*d+r*(3*d)) +
    γ*k*q + r*C ≤ τ*w*q
  have eq : τ*w = 4*γ*k := by unfold γ w; ring
  rw [eq]
  linarith only [R,B,aq]

end CutOverlaps.Dictionary.Frames.Pace
