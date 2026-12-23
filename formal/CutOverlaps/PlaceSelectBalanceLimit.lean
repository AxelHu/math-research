import CutOverlaps.PlaceSelectBalanceBad
import CutOverlaps.PlaceSelectBalancePeak

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
open DistinctPressure.Pressure

namespace Balance
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {F : OpenFamily Ω q.map} {s : ℝ}
    {u v w : List A} {m n j : ℕ} {W : Finset (List A)}

variable [Fintype A] {U V : Finset (List A)} {d y C ε : ℝ}

theorem join_bound (h : Pool F W w) (hu : Pool F U u) (hv : Pool F V v)
    (same : (u++v).Perm w)
    (count : (W.card:ℝ) ≤ loss (Fintype.card A) w.length * ((U.card:ℝ) * V.card))
    (drop : ε^2 * w.length ≤ energy u + energy v - energy w)
    (hd : 0 ≤ d) :
    score q s d W w + d * (ε^2 * w.length) ≤
      score q s d U u + score q s d V v + Real.log (loss (Fintype.card A) w.length) := by
  have size := Real.log_le_log h.pos count
  rw [Real.log_mul (lt_of_lt_of_le (by norm_num) (loss_ge _ _)).ne'
    (mul_pos hu.pos hv.pos).ne',Real.log_mul hu.pos.ne' hv.pos.ne'] at size
  have e : Real.log ‖lin q w‖ = Real.log ‖lin q u‖ + Real.log ‖lin q v‖ := by
    rw [←lin_eq q same,lin_append,norm_mul,
      Real.log_mul (norm_pos q u).ne' (norm_pos q v).ne']
  unfold score height
  rw [e]
  linarith [mul_le_mul_of_nonneg_left drop hd]

theorem Pool.limit (h : Pool F W w) (pos : 0 < ε)
    (hd : 0 ≤ d) (cap : ∀ U u, Pool F U u → score q s d U u ≤ y * u.length + C)
    (few : ¬ W.card ≤ 2 * (W.filter (even ε)).card) :
    score q s d W w + d * (ε^2 * w.length) ≤
      y * w.length + 2*C + Real.log (loss (Fintype.card A) w.length) := by
  have sum := Finset.card_filter_add_card_filter_not (s:=W) (even ε)
  obtain ⟨V,z,j,hz,perm,big,split,drop⟩ := h.bad pos (W.filter (fun x => ¬ even ε x))
    (Finset.filter_subset _ _) (by omega) (fun _ hi => (Finset.mem_filter.mp hi).2)
  obtain ⟨U,V',a,b,prod⟩ := hz.split j split
  rw [energy_perm perm,perm.length_eq] at drop
  have cnt : (V.card:ℝ) ≤ (U.card:ℝ) * V'.card := by exact_mod_cast prod
  have k : (z.take j ++ z.drop j).Perm w := by rw [List.take_append_drop]; exact perm
  apply le_trans (join_bound h a b k (big.trans (mul_le_mul_of_nonneg_left cnt
    (le_trans (by norm_num) (loss_ge _ _)))) drop hd)
  have len := k.length_eq
  rw [List.length_append] at len
  rw [← len,Nat.cast_add]
  linarith [cap U _ a,cap V' _ b]

end Balance

end CutOverlaps.History.Sets.Guard
