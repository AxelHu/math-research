import SharpChain.SeparatorSum
import SharpChain.Payments
import SharpChain.Energy

/-! A direct lower bound in terms of the edge costs of the chain
complement. The diagonal term retains the full largest atom. -/

noncomputable section
namespace SharpChain.Separation

open scoped Classical

universe u
variable {α : Type u} {V : Finset α} {r : α → ℕ} {w : α → ℝ} {d : ℕ}

def levelPeak (V : Finset α) (r : α → ℕ) (w : α → ℝ) (i : ℕ) : ℝ :=
  peak w (level V r i)

theorem peak_square_le (V : Finset α) (r : α → ℕ) (w : α → ℝ) (i : ℕ) :
    levelPeak V r w i ^ 2 ≤ levelSquare V r w i := by
  unfold levelPeak peak levelSquare
  split
  · rename_i h
    exact Finset.single_le_sum (f := fun x => w x ^ 2) (fun x _ => sq_nonneg (w x))
      ((level V r i).exists_max_image w h).choose_spec.1
  · rw [zero_pow (by decide : 2 ≠ 0)]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem level_empty_ends (hf : ∀ x ∈ V, 1 ≤ r x ∧ r x < d) {j : ℕ}
    (hj : j = 0 ∨ j = d) :
    levelMass V r w j = 0 ∧ levelPeak V r w j = 0 := by
  have he : level V r j = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hv,hj'⟩ := mem_level.mp hx
    have := hf x hv
    omega
  simp [levelMass, levelPeak, peak, he]

theorem mass_nonneg (hw : ∀ x, 0 ≤ w x) (V : Finset α) (r : α → ℕ) (i : ℕ) :
    0 ≤ levelMass V r w i := Finset.sum_nonneg fun x _ => hw x

variable [PartialOrder α] {K : Finset α} (W : ∀ x ∈ V, Window K x)

theorem adjacent_three_quarters {L : Mesh} (h : ∀ x ∈ V, w x ∈ L.points)
    (hw : ∀ x, 0 ≤ w x) (hK : LinearSet K) (hr : RectRank r) (i : ℕ) :
    3/4 * (levelMass V r w i * levelMass V r w (i+1)) ≤
      adjacent V r w i + upMass V r w W i + downMass V r w W (i+1) := by
  have h1 := (height_bound L (cut V r w i)).2
  have h2 := (height_bound L (cut V r w (i+1))).2
  have hc : (3:ℝ)/4 ≤ 89/100 - height L (cut V r w i) * height L (cut V r w (i+1)) := by
    linarith only [h1, h2, sq_nonneg (height L (cut V r w i) - height L (cut V r w (i+1)))]
  rw [← mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
    (mass_nonneg hw V r i)) (mass_nonneg hw V r (i+1))) (adjacent_estimate W h hw hK hr i)

theorem edge_energy (hd : 2 ≤ d) (hr : RectRank r) (hK : Heaviest K V w)
    (hf : ∀ x ∈ V, 1 ≤ r x ∧ r x < d) (hw : ∀ x, 0 ≤ w x)
    (hW : ∀ x ∈ V, Window K x) :
    ∑ i ∈ Finset.range d, edgeCost (levelMass V r w) (levelPeak V r w) i ≤
      crossMass (K ∪ V) (K ∪ V) w - 2 * (∑ z ∈ V, w z) + (d:ℝ)/2 := by
  obtain ⟨L,hL⟩ := Mesh.exists_on (V.image w) (by
    intro t ht
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
    exact hw _)
  have h : ∀ x ∈ V, w x ∈ L.points := fun x hx => by
    rw [hL]
    exact Finset.mem_image_of_mem w hx
  obtain ⟨h0,k0⟩ := level_empty_ends (w := w) hf (Or.inl rfl)
  obtain ⟨hx,km⟩ := level_empty_ends (w := w) hf (Or.inr rfl)
  rw [sum_cost hd h0 hx k0 km, sum_levelMass hf w]
  have ha := Finset.sum_le_sum (s := Finset.range (d-1)) fun i _ =>
    add_le_add_right (peak_square_le V r w (i+1)) (levelMass V r w (i+1)^2)
  have hb := Finset.sum_le_sum (s := Finset.range (d-2)) fun i _ =>
    adjacent_three_quarters hW h hw hK.ordered hr (i+1)
  rw [← Finset.mul_sum] at hb
  have hs := level_energy hW hr hK hf (fun x _ => hw x)
  linarith only [ha,hb,hs]

end SharpChain.Separation
