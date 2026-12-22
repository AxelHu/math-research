import EntropySubgroups.Circle.Coarse
import EntropySubgroups.Circle.Saturation
import EntropySubgroups.Circle.Windows
import EntropySubgroups.Cover.Blocks

/-!
# Simultaneous estimates on finite intervals

The real signals lift a single character, so all the projection budgets
are compatible. At each time the growth in smoothed entropy lies between
zero and the original discrete entropy increment, with constant one.
-/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open EntropyIncrements.Gauss
namespace EntropySubgroups.Circle
open Heat

open EntropyIncrements Filter Topology

variable {I G : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*}
  [∀ i, Fintype (Ω i)] {w : ∀ i, Ω i → ℝ} [AddCommGroup G]

def lifted (X : ∀ i, Ω i → G) (χ : G →+ Torus) (i : I) (x : Ω i) :=
  repr₁ (χ (X i x))

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem lifted_block (X : ∀ i, Ω i → G) (χ : G →+ Torus) (s : Finset I)
    (a : ∀ i, Ω i) :
    (blockSum (lifted X χ) s a : Torus) = χ (Cover.Z X s a) := by
  let π₁ := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))
  change π₁ (∑ i ∈ s, lifted X χ i (a i)) = χ (∑ i ∈ s, X i (a i))
  rw [map_sum, map_sum]
  exact sum_congr rfl fun i _ => repr₁_eq _

theorem h_split (hs : ∀ i, ∑ x, w i x = 1) (U : ∀ i, Ω i → ℝ) (s : Finset I) (t : ℝ) :
    h (weight w) (blockSum U univ) t =
      h (pairWeight (weight w) (weight w)) (plus (blockSum U sᶜ) (blockSum U s)) t := by
  have h₀ := Cover.full_law hs U sᶜ
  rw [compl_compl] at h₀
  have he : p (weight w) (blockSum U univ) t =
      p (pairWeight (weight w) (weight w)) (plus (blockSum U sᶜ) (blockSum U s)) t := by
    funext x
    exact h₀ (fun y => k t (x-y))
  rw [h, h, he]

theorem h_block (hw : ∀ i x, 0 < w i x) (hs : ∀ i, ∑ x, w i x = 1)
    (X : ∀ i, Ω i → G) (χ : G →+ Torus) (s : Finset I) (t : ℝ) :
    h (weight w) (blockSum (lifted X χ) univ) t -
      h (weight w) (blockSum (lifted X χ) s) t ∈ Set.Icc 0 (Cover.D w X s) := by
  rw [h_split hs _ s, Cover.D_eq_gain hs X s]
  exact ⟨sub_nonneg.mpr (h_plus_ge _ _ _ _ (weight_pos hw) (weight_sum hs)
    (weight_pos hw) (weight_sum hs) _),
    h_gain_le _ _ _ _ (weight_pos hw) (weight_sum hs) (weight_pos hw)
      (weight_sum hs) _ _ χ (lifted_block X χ sᶜ) (lifted_block X χ s) t⟩

theorem block_areas {C : ℝ} (hC : ∀ L, 0 ≤ L → L + noiseH L - noiseH 0 ≤ C)
    (hw : ∀ i x, 0 < w i x) (hs : ∀ i, ∑ x, w i x = 1)
    (X : ∀ i, Ω i → G) (χ : G →+ Torus) {L R : ℝ} (hL : 0 ≤ L)
    (h₀ : h (weight w) (blockSum (lifted X χ) univ) L - noiseH L ≤
      2 * doubling (weight w) (Cover.Y X) + 3)
    (h₁ : L - 1 ≤ h (weight w) (blockSum (lifted X χ) univ) R - noiseH R)
    (hR : L ≤ R) (s : Finset I) :
    let U := lifted X χ
    let K := doubling (weight w) (Cover.Y X)
    let f := blockProfile hw hs U
    area 0 L (f s) ≤ 2*K + 3 + C ∧
    L - 2*K - 4 - Cover.D w X s ≤ area L R (f s) ∧
    area 0 R (f univ) - area 0 R (f s) ≤ Cover.D w X s := by
  have hn : 0 ≤ R-L + noiseH R - noiseH L := by
    let v : Unit → ℝ := fun _ => 1
    have hv : ∀ i, 0 < v i := fun _ => zero_lt_one
    have ht : ∑ i, v i = 1 := by simp [v]
    rw [noiseH_eq_h_zero v ht R, noiseH_eq_h_zero v ht L, ← profile_area v 0 hv ht]
    exact area_nonneg hR fun t => (profile_unit v 0 hv ht t).1
  have hx := h_sub_noiseH_nonneg (weight w) (blockSum (lifted X χ) s)
    (weight_pos hw) (weight_sum hs) 0
  have ha := (h_block hw hs X χ s L).1
  have hb := (h_block hw hs X χ s R).2
  have hd := (h_block hw hs X χ s 0).1
  simp only [blockProfile, profile_area]
  exact ⟨by linarith only [hC L hL, h₀, ha, hx],
    by linarith only [hn, h₀, h₁, ha, hb], by linarith only [hb, hd]⟩

end EntropySubgroups.Circle
