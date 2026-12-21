import CutOverlaps.PrefixTotals

/-! Recovering the coarse reading of one piece. The losing side in
concatenation is bounded by a fixed list. No image dimension hypothesis,
independence, or asymptotic entropy bound is involved. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Natural
open Transfer Cells

variable {K : Type*} [Fintype K]

theorem depth_cost (r : RatioMark K) : (2:ℝ)^depth r*r.ratio ≤ 2 :=
  le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.floor_le_ceil (bits r.ratio))) r.pos.le) r.rounded.2

theorem after_scale (q r : RatioMark K) :
    (2:ℝ)^depth r ≤ 4*2^depth (q*r)*q.ratio := by
  apply le_of_mul_le_mul_right _ r.pos
  have h : 1 ≤ (2:ℝ)^(depth (q*r)+1)*(q.ratio*r.ratio) := lower (q*r)
  rw [pow_succ] at h
  linarith only [h,depth_cost r]

def tolerance (K : Type*) [Fintype K] := ⌈4*extent K+4⌉₊

theorem pre_close (r R : RatioMark K) (x y z v : Space K)
    (hr : R.ratio ≤ r.ratio) (hz : ‖z‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (same : (grid K).cell (depth R) (x+r.act z) =
      (grid K).cell (depth R) (y+r.act v)) :
    (2:ℝ)^depth r * dist x y ≤ tolerance K := by
  have h1 : (2:ℝ)^depth R * dist (x+r.act z) (y+r.act v) ≤ extent K :=
    (grid K).small _ _ _ same
  have h2 := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by norm_num : (1:ℝ) ≤ 2) (Nat.floor_mono (Angles.bits_mono R.pos hr)))
    (dist_nonneg (x := x+r.act z) (y := y+r.act v))).trans h1
  have h3 : dist x (x+r.act z) ≤ r.ratio := by
    rw [dist_self_add_right,Layout.scaled_difference]
    exact mul_le_of_le_one_right r.pos.le hz
  have h4 : dist (y+r.act v) y ≤ r.ratio := by
    rw [dist_comm,dist_self_add_right,Layout.scaled_difference]
    exact mul_le_of_le_one_right r.pos.le hv
  have h5 : dist x y ≤ r.ratio + dist (x+r.act z) (y+r.act v) + r.ratio := by
    linarith only [dist_triangle x (x+r.act z) y,dist_triangle (x+r.act z) (y+r.act v) y,h3,h4]
  have pos : 0 ≤ extent K := by unfold extent; positivity
  refine le_trans (mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ (2:ℝ)^depth r))
    (le_trans ?_ (Nat.le_ceil _))
  change (2:ℝ)^depth r * dist (x+r.act z) (y+r.act v) ≤ extent K at h2
  linarith only [pos,h2,depth_cost r]

theorem post_close (q r : RatioMark K) (x z v : Space K)
    (same : (grid K).cell (depth (q*r)) (x+q.act z) =
      (grid K).cell (depth (q*r)) (x+q.act v)) :
    (2:ℝ)^depth r * dist z v ≤ tolerance K := by
  have h : (2:ℝ)^depth (q*r)*dist (x+q.act z) (x+q.act v) ≤ extent K :=
    (grid K).small _ _ _ same
  rw [dist_add_left,q.metric] at h
  refine le_trans (mul_le_mul_of_nonneg_right (after_scale q r) dist_nonneg)
    (le_trans ?_ (Nat.le_ceil _))
  linarith only [h]

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- List bound on arbitrary path spaces, including a duration in the label. -/
theorem bounded_read {M Z : Cells Ω} (level : Ω → ℕ) (y : Ω → Space K) (w : ℕ)
    (read : ∀ x z, z ∈ M.atPoint x ↔
      (level z,(grid K).cell (level z) (y z)) = (level x,(grid K).cell (level x) (y x)))
    (fixed : ∀ x z, z ∈ Z.atPoint x → level z = level x)
    (near : ∀ x z, z ∈ Z.atPoint x → (2:ℝ)^level x * dist (y x) (y z) ≤ w) :
    entropy P Set.univ M Z ≤ fee K w := by
  have list : Lists M Z (options K w) := by
    intro x
    let g (z : Ω) := (grid K).cell (level z) (y z)
    let U (e : K → Fin (2*w+1)) := {z : Ω |
      (level z,g z) = (level x,fun k => g x k + ((e k).val:ℤ) - (w:ℤ))}
    refine ⟨Finset.univ.image U,Finset.card_image_le.trans ?_,?_⟩
    · simp [options]
    intro z hz
    have a (k) : g x k ≤ g z k + (w:ℤ) := by
      unfold g
      rw [fixed _ _ hz]
      exact neighbor (near _ _ hz) k
    have b (k) : g z k ≤ g x k + (w:ℤ) := by
      unfold g
      rw [fixed _ _ hz]
      exact neighbor (by rw [dist_comm]; exact near _ _ hz) k
    let e : K → Fin (2*w+1) := fun k =>
      ⟨(g z k + (w:ℤ) - g x k).toNat,by have := b k; omega⟩
    refine Finset.mem_image.mpr ⟨e,Finset.mem_univ _,?_⟩
    have eq : g z = fun k => g x k + ((e k).val:ℤ) - (w:ℤ) := by
      funext k
      have := a k
      dsimp only [e]
      omega
    ext u
    rw [read]
    change (level u,g u) = (level x,fun k => g x k + ((e k).val:ℤ) - (w:ℤ)) ↔
      (level u,g u) = (level z,g z)
    rw [fixed _ _ hz,eq]
  have pos : 0 < options K w := by unfold options; positivity
  simpa only [probReal_univ,one_mul,fee] using list.price P pos MeasurableSet.univ

end CutOverlaps.Dictionary.Natural
