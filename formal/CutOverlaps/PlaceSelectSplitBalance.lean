import CutOverlaps.PlaceSelectSplitBounds
import CutOverlaps.HistoryTailBalance

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Split
open Cells DistinctPressure DistinctPressure.PacketGain
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {U W H : List A} {a b t : ℝ} {x y : ℂ}

local notation "run" => RealMultipliers.word φ

namespace Draw
open Tail
omit [Fintype A]
variable (p : Draw A) {g : List A → ℝ} {c : ℝ}

def info := ∑ i, p.w i * (-Pressure.bits (p.w i))

theorem price : Dictionary.price p.ν id = p.info := by
  have eq (i : p.X) :
      CollisionSum.mass (fun j => p.ν.real {j}) id i = p.ν.real {i} := by
    rw [← atom_sum]
    rfl
  rw [price_eq,CollisionSum.entropy]
  simp only [eq]
  simp only [p.weight,info,Pressure.bits,mul_neg,← mul_div_assoc,Finset.sum_neg_distrib,
    Finset.sum_div,neg_div]

@[simp] theorem info_unit : (unit A).info = 0 := by
  simp [info,unit,Pressure.bits_one]

theorem info_chain (q : p.X → Draw A) :
    (p.chain q).info = p.info + ∑ i, p.w i * (q i).info := by
  change (∑ z : Σ i, (q i).X, p.w z.1 * (q z.1).w z.2 *
    (-Pressure.bits (p.w z.1 * (q z.1).w z.2))) = _
  rw [Fintype.sum_sigma,info,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pressure.bits_mul (p.positive i) ((q i).positive _),neg_add,mul_add,
    Finset.sum_add_distrib]
  congr 1
  · simp only [←Finset.sum_mul,←Finset.mul_sum,Draw.total,mul_one]
  simp only [info,Finset.mul_sum,mul_assoc]

theorem info_append (q : Draw A) : (p.append q).info = p.info + q.info := by
  have e : (p.append q).info = (p.chain (fun _ => q)).info := by
    change (∑ z : p.X × q.X, p.w z.1 * q.w z.2 *
      (-Pressure.bits (p.w z.1 * q.w z.2))) =
      ∑ z : Σ _ : p.X, q.X, p.w z.1 * q.w z.2 * (-Pressure.bits (p.w z.1 * q.w z.2))
    rw [Fintype.sum_prod_type,Fintype.sum_sigma]
  rw [e,info_chain,← Finset.sum_mul,p.total,one_mul]

def BalancedAt (g : List A → ℝ) (c : ℝ) (U : List A) :=
  p.avg (fun V => g (U ++ V)) = g U + c*p.info

theorem unit_balanced (U : List A) : (unit A).BalancedAt g c U := by
  simp only [BalancedAt,avg_unit,List.append_nil,info_unit,mul_zero,add_zero]

theorem chain_balanced {q : p.X → Draw A} (hp : p.BalancedAt g c U)
    (hq : ∀ i, (q i).BalancedAt g c (U ++ (p.word i))) :
    (p.chain q).BalancedAt g c U := by
  unfold BalancedAt at hp hq ⊢
  rw [avg_chain,info_chain]
  simp only [← List.append_assoc,hq,mul_add,Finset.sum_add_distrib]
  rw [←add_assoc,←hp,Finset.mul_sum]
  unfold avg
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem append_balanced {q : Draw A} (hp : p.BalancedAt g c U)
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

end Split

end CutOverlaps.History.Sets
