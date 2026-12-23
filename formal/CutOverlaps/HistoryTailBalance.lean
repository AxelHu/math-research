import CutOverlaps.HistoryTailAlphabet

/-! A single recursion proves both invariance of the unread point
and Wald's identity. The drift is measured per bit of spelling entropy. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

namespace Draw

variable (p : Draw G) {g : Piece G → ℝ} {U : Piece G}

def info := ∑ i, p.w i * (-Pressure.bits (p.w i))

theorem price : Dictionary.price p.ν id = p.info := by
  have eq (i : p.A) :
      CollisionSum.mass (fun j => p.ν.real {j}) id i = p.ν.real {i} := by
    rw [← atom_sum]
    rfl
  rw [price_eq,CollisionSum.entropy]
  simp only [eq]
  simp only [p.weight,info,Pressure.bits,mul_neg,← mul_div_assoc,Finset.sum_neg_distrib,
    Finset.sum_div,neg_div]

@[simp] theorem info_unit : (unit G).info = 0 := by
  simp [info,unit,Pressure.bits_one]

theorem info_chain (q : p.A → Draw G) :
    (p.chain q).info = p.info + ∑ i, p.w i * (q i).info := by
  change (∑ z : Σ i, (q i).A, p.w z.1 * (q z.1).w z.2 *
    (-Pressure.bits (p.w z.1 * (q z.1).w z.2))) = _
  rw [Fintype.sum_sigma,info,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pressure.bits_mul (p.positive i) ((q i).positive _),neg_add,mul_add,
    Finset.sum_add_distrib]
  congr 1
  · simp only [←Finset.sum_mul,←Finset.mul_sum,Draw.total,mul_one]
  simp only [info,Finset.mul_sum,mul_assoc]

theorem info_append (q : Draw G) : (p.append q).info = p.info + q.info := by
  have e : (p.append q).info = (p.chain (fun _ => q)).info := by
    change (∑ z : p.A × q.A, p.w z.1 * q.w z.2 *
      (-Pressure.bits (p.w z.1 * q.w z.2))) =
      ∑ z : Σ _ : p.A, q.A, p.w z.1 * q.w z.2 * (-Pressure.bits (p.w z.1 * q.w z.2))
    rw [Fintype.sum_prod_type,Fintype.sum_sigma]
  rw [e,info_chain,← Finset.sum_mul,p.total,one_mul]

def BalancedAt (g : Piece G → ℝ) (c : ℝ) (U : Piece G) :=
  p.avg (fun V => g (U.join V)) = g U + c*p.info

theorem unit_balanced (U : Piece G) : (unit G).BalancedAt g c U := by
  simp only [BalancedAt,avg_unit,Piece.empty_right,info_unit,mul_zero,add_zero]

theorem chain_balanced {q : p.A → Draw G} (hp : p.BalancedAt g c U)
    (hq : ∀ i, (q i).BalancedAt g c (U.join (p.piece i))) :
    (p.chain q).BalancedAt g c U := by
  unfold BalancedAt at hp hq ⊢
  rw [avg_chain,info_chain]
  simp only [← Piece.join_assoc,hq,mul_add,Finset.sum_add_distrib]
  rw [←add_assoc,←hp,Finset.mul_sum]
  unfold avg
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem append_balanced {q : Draw G} (hp : p.BalancedAt g c U)
    (hq : ∀ W, q.BalancedAt g c W) :
    (p.append q).BalancedAt g c U := by
  have h := chain_balanced p (q := fun _ => q) hp (fun i => hq _)
  unfold BalancedAt at h ⊢
  rw [avg_chain,info_chain,← Finset.sum_mul,p.total,one_mul] at h
  rw [avg_append,info_append]
  exact h

theorem info_lower (atom : ∀ i, p.w i ≤ tolerance a) : a ≤ p.info := by
  calc
    a = ∑ i, p.w i * a := by rw [←Finset.sum_mul,p.total,one_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (p.positive i).le
      have pay := Pressure.bits_le (p.positive i) (atom i)
      rw [tolerance,Pressure.bits_two_rpow] at pay
      exact le_neg.mpr pay

end Draw

end CutOverlaps.History.Tail
