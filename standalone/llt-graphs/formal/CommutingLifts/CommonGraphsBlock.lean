module
public import CommutingLifts.CommonGraphsShared

/-!
# Binary inversion histograms on one active block
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Block
open Cuts Net
variable {n : ℕ} {S U W : Finset (Fin n)} {x : Fin n}

/-- Earlier high letters count all later low letters inside the block. -/
def cost (U W : Finset (Fin n)) : ℕ :=
  ∑ x ∈ U, if x ∈ W then ((U \ W).filter (x < ·)).card else 0

def histogram (S U : Finset (Fin n)) (k d : ℕ) : ℕ :=
  ∑ W ∈ S.powersetCard k, hit (cost U W) d

theorem measure (U W : Finset (Fin n)) :
    (graph (complete n) W).score (keep U) = cost U W := by
  unfold cost
  have e (f : Fin n → ℕ) : ∑ x ∈ U, f x = ∑ x, if x ∈ U then f x else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [Multi.score,internal,e]
  simp only [graph,zero_add]
  refine sum_congr rfl fun x _ => ?_
  have ht : ((U \ W).filter (x < ·)).card =
      ∑ y : Fin n, if y ∈ U ∧ y ∉ W ∧ x < y then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    congr 1
    ext y
    simp [and_assoc]
  rw [ht]
  by_cases hx : x ∈ U ∧ x ∈ W
  · rw [ite_eq_left hx.1,ite_eq_left hx.2]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : x < y
    · simp [h,keep_eq h,hx,complete,ite_and]
    simp [h]
  rw [sum_eq_zero]
  · simp only [← ite_and,hx,ite_false]
  intro y _
  by_cases h : x < y
  · simp only [and_iff_right h,keep_eq h]
    split_ifs <;> tauto
  simp [h]

theorem slice_read (U : Finset (Fin n)) (k d : ℕ) :
    (slice (complete n) (keep U) k).coeff d = (histogram univ U k d : ℤ) := by
  rw [Cuts.all,finsetSum_coeff,histogram,Nat.cast_sum]
  refine sum_congr rfl fun W _ => ?_
  rw [measure,coeff_X_pow]
  simp [hit,eq_comm]

theorem cost_min (h : ∀ y ∈ S, x < y) (hw : W ⊆ S) :
    cost (insert x S) W = cost S W ∧
    cost (insert x S) (insert x W) = S.card - W.card + cost S W := by
  have hx : x ∉ S := fun e => (h _ e).false
  have ha : x ∉ W := fun e => hx (hw e)
  unfold cost
  rw [sum_insert hx,sum_insert hx]
  constructor
  · rw [ite_eq_right ha,zero_add]
    refine sum_congr rfl fun y hy => ?_
    have e : (((insert x S) \ W).filter (y < ·)) = ((S \ W).filter (y < ·)) := by
      ext z
      by_cases hz : z = x
      · subst z
        simp [(h y hy).asymm]
      simp [hz]
    rw [e]
  rw [ite_eq_left (mem_insert_self _ _)]
  have sd : insert x S \ insert x W = S \ W := by
    ext z
    by_cases hz : z = x <;> simp [hz,hx]
  rw [sd,filter_true_of_mem (fun y hy => h y (mem_sdiff.mp hy).1),
    card_sdiff_of_subset hw]
  congr 1
  exact sum_congr rfl fun y hy => by simp [(h y hy).ne']

theorem cost_fixed (hx : x ∉ U) (W : Finset (Fin n)) : cost U (insert x W) = cost U W := by
  have sd : U \ insert x W = U \ W := by
    ext y
    by_cases hy : y = x <;> simp [hy,hx]
  rw [cost,cost,sd]
  refine sum_congr rfl fun y hy => ?_
  simp [show y ≠ x by rintro rfl; contradiction]

theorem empty (S U : Finset (Fin n)) (d : ℕ) :
    histogram S U 0 d = hit 0 d := by
  simp [histogram,cost]

theorem insert_hist (hx : x ∉ S) (U : Finset (Fin n)) (k d : ℕ) :
    histogram (insert x S) U (k+1) d = histogram S U (k+1) d +
    ∑ W ∈ S.powersetCard k, hit (cost U (insert x W)) d := by
  have hd : Disjoint (S.powersetCard (k+1)) ((S.powersetCard k).image (insert x)) := by
    refine disjoint_left.mpr fun w hw h => ?_
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    exact hx ((mem_powersetCard.mp hw).1 (mem_insert_self _ _))
  rw [histogram,powersetCard_succ_insert hx,sum_union hd,sum_image]
  · rfl
  intro u hu v hv he
  have h (w : Finset (Fin n)) (hw : w ∈ S.powersetCard k) :
      (insert x w).erase x = w :=
    erase_insert (fun hxw => hx ((mem_powersetCard.mp hw).1 hxw))
  exact (h _ hu).symm.trans ((congrArg (fun s => erase s x) he).trans (h _ hv))

end Block

end CommonGraphs

end
end CommutingLifts
