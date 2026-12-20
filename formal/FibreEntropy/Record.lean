import FibreEntropy.Dimensions

/-!
# A single finite record for all projection steps

The enlarged union here uses the full common padding at each long end.
It contains every pair of integer strips appearing in the paper.
-/

namespace FibreEntropy
noncomputable section
open Stage Real

variable {ι : Type*} [DecidableEq ι] {v : ι → ℕ} {w : ι → ℝ}
  {s : Finset ι} {d : ℕ} {base A T : ℝ} {l : List (Stage ι)}

def both (b : Sites) : Sites := b ∪ b.image Prod.swap

theorem both_mono {b b' : Sites} (hb : b ⊆ b') : both b ⊆ both b' :=
  Finset.union_subset_union hb (Finset.image_mono _ hb)

theorem both_card (b : Sites) : (both b).card ≤ b.card + b.card :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)

theorem both_order {b : Sites} {L : ℝ}
    (hb : ∀ p ∈ b, ((p.1+p.2+1 : ℕ) : ℝ) ≤ L) :
    ∀ p ∈ both b, ((p.1+p.2+1 : ℕ) : ℝ) ≤ L := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp|hp
  · exact hb p hp
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    simpa [Nat.add_comm] using hb q hq

def record (v : ι → ℕ) (w : ι → ℝ) (A T : ℝ) (l : List (Stage ι)) : Sites :=
  both (footprint v w (width A) (depth T) l)

def strips (v : ι → ℕ) (w : ι → ℝ) (A T : ℝ) (u : Stage ι) : Sites :=
  both (rect (width A (u.total w)) (axisLength T (u.ratio v w) + width A (u.total w)))

theorem Plan.total_le (plan : Plan v w s d base l) (hw : ∀ i, 0 < w i) :
    ∀ u ∈ l, u.total w ≤ ∑ i ∈ s, w i := by
  induction plan with
  | nil => simp
  | @cons s d base x tail hd hx hv hb hnext ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact le_rfl
    · refine (ih _ hu).trans ?_
      rw [← s.add_sum_erase w hx]
      exact le_add_of_nonneg_left (hw x).le

theorem Plan.covers (plan : Plan v w s d base l) (hA : 0 < A) (hT : 1 ≤ T)
    (hw : ∀ i, 0 < w i) (hW : ∑ i ∈ s, w i ≤ 8*A*T) :
    ∀ u ∈ l, strips v w A T u ⊆ record v w A T l := by
  intro u hu
  apply both_mono
  refine Finset.Subset.trans ?_ (footprint_includes hu)
  intro p hp
  obtain ⟨h₁, h₂⟩ := mem_rect.mp hp
  exact mem_rect.mpr ⟨h₁, h₂.trans_le
    (width_fits hA hT ((plan.total_le hw u hu).trans hW) _)⟩

theorem Plan.limit (plan : Plan v w s d base l) (hA : 0 < A) (hT : 1 ≤ T)
    (hw : ∀ i, 0 < w i)
    (hc : ∀ i, A ≤ w i ∨ 0 < v i ∧ log (v i) ≤ w i)
    (hD : log d ≤ A*T^2) :
    ∀ u ∈ l, depth T (u.ratio v w) ≤ depth T (2*T^2) := by
  intro u hu
  apply depth_mono
  refine (plan.ratio_bounds hA hw hc u hu).trans ?_
  have h : log d / A ≤ T^2 := (div_le_iff₀ hA).mpr (by rwa [mul_comm])
  nlinarith

theorem Plan.record_card (plan : Plan v w s d 0 l) (hA : 0 < A) (hT : 1 ≤ T)
    (hw : ∀ i, 0 < w i)
    (hc : ∀ i, A ≤ w i ∨ 0 < v i ∧ log (v i) ≤ w i)
    (hW : ∑ i ∈ s, w i ≤ 8*A*T) (hD : log d ≤ A*T^2) :
    ((record v w A T l).card : ℝ) ≤ 100000000000*T^2 := by
  let b := footprint v w (width A) (depth T) l
  have h₁ := plan.area hw (width_mono hA) (depth_mono T)
    (fun _ h => width_bound hA h) (fun _ h => depth_bound hT h)
    (by positivity) (by norm_num) (plan.limit hA hT hw hc hD)
  have h₂ : (b.card : ℝ) ≤ 50000000000*T^2 := by
    refine h₁.trans ?_
    have hu := depth_small hT (show 2*T^2 ≤ 2*T^2 from le_rfl)
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (by norm_num))).trans
      (concrete_area hA hT hW hD)
  refine (Nat.cast_le.mpr (both_card b)).trans ?_
  rw [Nat.cast_add]
  linarith

theorem Plan.record_order (plan : Plan v w s d base l) (hA : 0 < A) (hT : 1 ≤ T)
    (hw : ∀ i, 0 < w i)
    (hc : ∀ i, A ≤ w i ∨ 0 < v i ∧ log (v i) ≤ w i)
    (hW : ∑ i ∈ s, w i ≤ 8*A*T) (hD : log d ≤ A*T^2) :
    ∀ p ∈ record v w A T l, ((p.1+p.2+1 : ℕ) : ℝ) ≤ 40000000*T^2 := by
  apply both_order
  intro p hp
  have h₁ : (p.1 : ℝ) < 4011*T :=
    (Nat.cast_lt.mpr (plan.first_coord hw (width_mono hA) _ hp)).trans_le
      (width_small hA hT hW)
  have h₂ : (p.2 : ℝ) < 31000000*T^2 :=
    (Nat.cast_lt.mpr (second_coord (plan.limit hA hT hw hc hD) _ hp)).trans_le
      (depth_small hT le_rfl)
  push_cast
  nlinarith

end
end FibreEntropy
