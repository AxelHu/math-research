import CutOverlaps.PacketReflection

/-! Finite short-packet gain in the original Euclidean grid. The
reference vector is independent, can be arbitrarily large, and
need not have distinct realisations. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open Transfer MeasureTheory
variable {K I F : Type*} [Fintype K] [Fintype I] {m : ℕ}
variable [MeasurableSpace F] [MeasurableSingletonClass F] [Fintype F]
variable (P : Measure F) [IsProbabilityMeasure P] (C : F → Space K)
variable {p : Fin m → Law (Space K)}

def loss (d : ℕ) := arrayLoss d + logSide d + 2 * widthCost d

def noisy (C : F → Space K) (p : Fin m → Law (Space K)) (z : F × Samples p) :=
  C z.1 + aggregate p z.2

theorem frame_gain (k : ℕ) (hc : zeroMean p) (hs : short p (2^k))
    (lo : 1 ≤ energy p) (hi : energy p ≤ 2)
    (U : Space K ≃ₗᵢ[ℝ] Space I) {r : I → ℝ} (hd : aligned p U r) (j : I)
    (hm : ∀ l, r l ≤ r j) :
    H P k (fun x => U (project (axis U j) (C x))) + k -
      (arrayLoss (Fintype.card K) + logSide (Fintype.card K)) ≤
      H (P.prod (Narrow.copies p)) k (fun z => U (noisy C p z)) := by
  rw [as_mesh,as_mesh,←same_dim U]
  have main := packet_add P (by positivity : 0 < (2:ℕ)^k)
    (centred_arr U hc) (short_arr U hs) (diagonal_arr U hd)
    (fun _ => Real.sqrt_nonneg _) (coordinate_upper U hd hi) j
    (fun x => (U (C x)).ofLp)
  have left (x : F) :
      mesh (2^k) (U (project (axis U j) (C x))) = visible (2^k) j (U (C x)) := by
    rw [project_read,visible]
  have right (z : F × Samples p) :
      mesh (2^k) (U (noisy C p z)) =
        mesh (2^k) ((U (C z.1)).ofLp + packetSum (arr U p) z.2) := by
    rw [noisy,map_add,sum_arr]
    rfl
  simp_rw [left,right]
  linarith only [main,lower_span (eigen_nonneg U hd j) (largest_lower U lo hd j hm) k]

theorem dyadic_gain [Nonempty K] (k : ℕ) (hc : zeroMean p) (hs : short p (2^k))
    (lo : 1 ≤ energy p) (hi : energy p ≤ 2)
    {u : Space K} (hu : Leading p u) :
    H P k (fun x => project u (C x)) + k - loss (Fintype.card K) ≤
      H (P.prod (Narrow.copies p)) k (noisy C p) := by
  obtain ⟨U,r,j,hd,hm,hj⟩ := aligned_leading hu
  have a := frame_gain P C k hc hs lo hi U hd j hm
  rw [hj] at a
  have b := change_frame P k (fun x => U (project u (C x))) U.symm
  simp only [U.symm_apply_apply,same_dim U] at b
  have c := change_frame (P.prod (Narrow.copies p)) k (noisy C p) U
  unfold loss
  linarith only [a,b,c]

theorem from_refinement [Nonempty K] (k b : ℕ) (hc : zeroMean p)
    (hs : ∀ i a, (2:ℝ)^b * ‖(p i).value a‖ ≤ extent K)
    (hb : 2 * Fintype.card K * 2^k ≤ 2^b)
    (lo : 1 ≤ energy p) (hi : energy p ≤ 2) :
    ∃ u, Leading p u ∧
      ∀ {F : Type*} [MeasurableSpace F] [MeasurableSingletonClass F] [Fintype F]
        (P : Measure F) [IsProbabilityMeasure P] (C : F → Space K),
        H P k (fun x => project u (C x)) + k - loss (Fintype.card K) ≤
          H (P.prod (Narrow.copies p)) k (noisy C p) := by
  obtain ⟨u,hu⟩ := exists_leading p
  have hsmall : short p (2^k) := by
    intro i a
    rw [Nat.cast_pow,Nat.cast_ofNat]
    apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^b by positivity)
    have d : extent K ^ 2 = Fintype.card K := Real.sq_sqrt (Nat.cast_nonneg _)
    have h := mul_le_mul_of_nonneg_left (hs i a)
      (show 0 ≤ 2*(extent K*(2:ℝ)^k) by unfold extent; positivity)
    have e : 2*(Fintype.card K:ℝ)*2^k ≤ (2:ℝ)^b := by exact_mod_cast hb
    rw [←d] at e
    linarith only [e,h]
  exact ⟨u,hu,fun P _ C => dyadic_gain P C k hc hsmall lo hi hu⟩

end CutOverlaps.Dictionary.Packet
