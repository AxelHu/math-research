import CutOverlaps.PacketStability

/-! The integer part of the current cell plus the selected noise
costs a dimension-dependent constant, independent of the copy count. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open Transfer MeasureTheory Cells
variable {K F : Type*} [Fintype K] [MeasurableSpace F] [MeasurableSingletonClass F]
variable [Fintype F] (P : Measure F) [IsProbabilityMeasure P]
variable {m : ℕ} {p : Fin m → Law (Space K)}

theorem coordinate_moment (hc : zeroMean p) (j : K) :
    ∫ x, (aggregate p x j)^2 ∂Narrow.copies p ≤ energy p := by
  let U := LinearIsometryEquiv.refl ℝ (Space K)
  let g (i : Fin m) (a : Fin (p i).size) := (p i).value a j
  have centered (i : Fin m) : ∑ a, (p i).weight a * g i a = 0 := by
    have e := centred_arr U hc (fun l => if l = j then 1 else 0) i
    simpa [projected,arg,arr,U,g,ite_mul] using e
  have coord (x : Samples p) : aggregate p x j = ∑ i, g i (x i) := by
    have h := congrFun (sum_arr U x) j
    simpa only [packetSum,sum_apply,arr,U,g] using h.symm
  simp_rw [coord]
  rw [sum_squares g centered]
  refine sum_le_sum fun i _ => sum_le_sum fun a _ => ?_
  apply mul_le_mul_of_nonneg_left _ ((p i).positive a).le
  have h := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le ((p i).value a) j) 2
  simpa only [Real.norm_eq_abs,sq_abs,g] using h

def coarseLoss (d : ℕ) := (d:ℝ)*(span 1 2 + (2 + 1 / Real.log 2))

theorem vector_price (f : F → Space K) (bound : ∀ j, ∫ x, (f x j)^2 ∂P ≤ 2^2) :
    H P 0 f ≤ coarseLoss (Fintype.card K) := by
  let g (j : K) (x : F) := mesh 1 (f x) j
  have a : price P (fun x => mesh 1 (f x)) ≤ ∑ j, price P (g j) := by
    apply Shared.sum P (fun j => label (g j)) univ (blank _)
      (label (fun x => mesh 1 (f x)))
    intro x y hy
    change mesh 1 (f y) = mesh 1 (f x)
    exact funext fun j => hy j (mem_univ j)
  have h (j : K) : price P (g j) ≤ span 1 2 + (2 + 1 / Real.log 2) :=
    scalar_price P (fun x => f x j) (by norm_num : (0:ℝ) ≤ 2) (bound j) 1
  rw [as_mesh,pow_zero]
  refine a.trans ((sum_le_sum fun j _ => h j).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,coarseLoss]

theorem coarse_noise (hc : zeroMean p) (hi : energy p ≤ 2) :
    H (Narrow.copies p) 0 (aggregate p) ≤ coarseLoss (Fintype.card K) :=
  vector_price _ _ fun j => (coordinate_moment hc j).trans (by linarith)

def oneCell (C : F → Space K) := ∀ x y, mesh 1 (C x) = mesh 1 (C y)

theorem coarse_sum {C : F → Space K} (hc : zeroMean p) (hi : energy p ≤ 2)
    (hC : oneCell C) :
    H (P.prod (Narrow.copies p)) 0 (noisy C p) ≤
      coarseLoss (Fintype.card K) + Fintype.card K := by
  let B (z : F × Samples p) := aggregate p z.2
  let A (z : F × Samples p) := C z.1
  let Q := P.prod (Narrow.copies p)
  have h : entropy Q Set.univ (observation 0 (noisy C p)) (observation 0 B) ≤
      Fintype.card K := by
    apply binary_price Q _ _
      (fun x b l => mesh 1 (A x) l + mesh 1 (B x) l + if b l then 1 else 0)
      (fun x => flags 1 (A x) (B x))
    intro x y hy
    have h₁ : mesh 1 (A y) = mesh 1 (A x) := hC _ _
    have h₂ : mesh 1 (B y) = mesh 1 (B x) := hy
    funext l
    rw [←h₁,←h₂]
    exact (total_mesh 1 (A y) (B y) l).symm
  have e : H Q 0 B = H (Narrow.copies p) 0 (aggregate p) :=
    snd_price P (Narrow.copies p) (fun z => (Natural.grid K).cell 0 (aggregate p z))
  rw [read_price]
  apply (Shared.joint Q _ (observation 0 B)).trans
  rw [←read_price,e]
  exact add_le_add (coarse_noise hc hi) h

end CutOverlaps.Dictionary.Packet
