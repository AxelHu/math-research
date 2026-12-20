import SharpChain.SeparatorDetect
import SharpChain.SeparatorGap

/-! Construct the path model and its diagonal bounds on a genuine
finite support, using the threshold integrals from the sharp bound. -/

noncomputable section
namespace SharpChain.Separation

open scoped Classical

universe u
variable {α : Type u} [PartialOrder α] {K V : Finset α}
    {r : α → ℕ} {w : α → ℝ} {d : ℕ}

theorem profile_model (hd : 2 ≤ d) (ho : d%2 = 1)
    (hK : Heaviest K V w) (W : ∀ x ∈ V, Window K x) (hr : RectRank r)
    (hf : ∀ x ∈ V, 1 ≤ r x ∧ r x < d) (hw : ∀ x, 0 ≤ w x)
    (hp : crossMass (K ∪ V) (K ∪ V) w - 2*(∑ x ∈ V, w x) + Path.sharp d ≤ 1/1600) :
    ∃ h, Near d h (levelMass V r w) ∧
      ∀ i, 1 ≤ i → i < d → levelPeak V r w i ^ 2 ≤ (h i * levelMass V r w i)^2 + 1/1600 := by
  obtain ⟨L,hL⟩ := Mesh.exists_on (V.image w) (by
    intro t ht
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
    exact hw _)
  have hV : ∀ x ∈ V, w x ∈ L.points := fun x hx => by
    rw [hL]
    exact Finset.mem_image_of_mem w hx
  let h := fun i => height L (cut V r w i)
  let x := levelMass V r w
  let loss := fun i => levelSquare V r w i - (h i * x i)^2
  have hcap (i) : h i^2 ≤ 7/50 := (height_bound L _).2
  have hpos := mass_nonneg hw V r
  have hn (i) : 0 ≤ loss i := by
    have hh := height_diag hV r i
    unfold loss h x
    linarith only [hh]
  have h0 := (level_empty_ends (w := w) hf (Or.inl rfl)).1
  have he := (level_empty_ends (w := w) hf (Or.inr rfl)).1
  have hdg : (∑ i ∈ Finset.range (d-1),
          (levelMass V r w (i+1)^2 + levelSquare V r w (i+1))) =
      (∑ i ∈ Finset.range (d-1), (1+h (i+1)^2)*x (i+1)^2) +
        ∑ i ∈ Finset.range (d-1), loss (i+1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold loss x
    ring
  have ha : (∑ i ∈ Finset.range (d-2), g (h (i+1)) (h (i+2))*x (i+1)*x (i+2)) ≤
        ∑ i ∈ Finset.range (d-2), (adjacent V r w (i+1)
          + upMass V r w W (i+1) + downMass V r w W (i+2)) :=
    Finset.sum_le_sum fun i _ => adjacent_estimate W hV hw hK.ordered hr (i+1)
  have hs := level_energy W hr hK hf (fun a _ => hw a)
  rw [hdg] at hs
  have htot : total h x d + (∑ i ∈ Finset.range (d-1), loss (i+1)) ≤ tax + 1/1600 := by
    rw [total_eq hd h h0 he, sum_levelMass hf w, ← tax_eq ho]
    unfold x at hs ha
    linarith only [hs,ha,hp]
  have hs0 : 0 ≤ ∑ i ∈ Finset.range (d-1), loss (i+1) :=
    Finset.sum_nonneg fun i _ => hn _
  have hclose : total h x d ≤ tax + 1/1600 := (le_add_of_nonneg_right hs0).trans htot
  refine ⟨h, ⟨hd,ho,hpos,fun _ => (height_bound _ _).1,hcap,h0,he,hclose⟩, ?_⟩
  intro i hi hj
  have hle : loss i ≤ ∑ j ∈ Finset.range (d-1), loss (j+1) := by
    have ht := Finset.single_le_sum (f := fun j => loss (j+1)) (fun j _ => hn _)
      (Finset.mem_range.mpr (show i-1 < d-1 by omega))
    simpa only [Nat.sub_add_cancel hi] using ht
  have hb : loss i ≤ 1/1600 := by
    linarith only [hle,htot,total_ge hd ho hcap hpos h0 he]
  unfold loss x at hb
  linarith only [hb, peak_square_le V r w i]

end SharpChain.Separation
