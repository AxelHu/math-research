import ConditionalPowers.GPConditionalSupport

/-! Count all level-n address cylinders hitting a given local slice.
Projected images can overlap. Their contributions are kept separate. -/

noncomputable section
set_option maxHeartbeats 930000
namespace ConditionalPowers.GPBranchCount

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw

variable {n : ℕ}

def hit (v : Circle) (y : ℝ) (U : Set ℂ) (n : ℕ) : Finset (Word n) := by
  classical
  exact Finset.univ.filter fun w => (slice v y ∩ U ∩ cell w).Nonempty

def count (v : Circle) (y : ℝ) (U : Set ℂ) (n : ℕ) := (hit v y U n).card

theorem mem_hit {v : Circle} {y : ℝ} {U : Set ℂ} {w : Word n} :
    w ∈ hit v y U n ↔ (slice v y ∩ U ∩ cell w).Nonempty := by
  classical
  simp [hit]

theorem count_le (v : Circle) (y : ℝ) (U : Set ℂ) (n : ℕ) :
    count v y U n ≤ count v y univ n := by
  apply Finset.card_le_card
  intro w hw
  obtain ⟨z,⟨hz,_⟩,hc⟩ := mem_hit.mp hw
  exact mem_hit.mpr ⟨z,⟨hz,mem_univ _⟩,hc⟩

theorem cover (v : Circle) (y : ℝ) (U : Set ℂ) (n : ℕ) :
    slice v y ∩ U ⊆ ⋃ w : ↥(hit v y U n), cell w.val := by
  rintro _ ⟨⟨⟨x,rfl⟩,hy⟩,hu⟩
  have m := prefix_mem (addr n x) x (fun _ => rfl)
  have a : addr n x ∈ hit v y U n :=
    mem_hit.mpr ⟨_,⟨⟨mem_range_self _,hy⟩,hu⟩,m⟩
  exact mem_iUnion.mpr ⟨⟨_,a⟩,m⟩

theorem inside (w : Word n) : cell w ⊆ tiny.attractor := by
  rintro _ ⟨z,hz,rfl⟩
  induction n with
  | zero => simpa only [System.wordMap] using hz
  | succ n ih =>
    rw [tiny.self_similar]
    exact mem_iUnion.mpr ⟨w 0,_,ih (fun i => w i.succ),rfl⟩

theorem small (w : Word n) :
    ediam (cell w) ≤ ENNReal.ofReal (GPRecurrentDensity.r n) := by
  apply ediam_le_of_forall_dist_le
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩ _ ⟨_,⟨y,rfl⟩,rfl⟩
  have h := tiny.prefix_bound 0 x y (by simp)
  rw [pow_zero,inv_one,one_mul] at h
  have bound := h.trans (by norm_num [System.diamBound,tiny] : tiny.diamBound ≤ 25)
  have eq : tiny.N⁻¹ ^ n = radius n := by rw [inv_pow]; rfl
  rw [tiny.word_sim,eq,GPRecurrentDensity.r,mul_comm 25]
  exact mul_le_mul_of_nonneg_left bound (rad_pos n).le

def Y (v : Circle) (w : Word n) := project v '' cell w

theorem Y_meas (v : Circle) (w : Word n) : MeasurableSet (Y v w) :=
  ((GPConditionalSupport.compact w).image (continuous_project v)).measurableSet

theorem hit_iff {v : Circle} {y : ℝ} {w : Word n} :
    w ∈ hit v y univ n ↔ y ∈ Y v w := by
  rw [mem_hit]
  constructor
  · rintro ⟨z,⟨⟨_,hy⟩,_⟩,hc⟩
    exact ⟨z,hc,hy⟩
  · rintro ⟨z,hc,rfl⟩
    exact ⟨z,⟨⟨inside w hc,rfl⟩,mem_univ _⟩,hc⟩

theorem Y_eq (v : Circle) (w : Word n) :
    Y v w = branch v w '' N (v * spin n) := by
  unfold Y cell N
  rw [← image_comp,← image_comp]
  exact congrArg (· '' tiny.attractor) (funext (project_affine v w))

theorem Y_length (v : Circle) (w : Word n) :
    volume (Y v w) = ENNReal.ofReal (radius n) * volume (N (v * spin n)) := by
  have inj : Injective (branch v w) := by
    intro a b h
    exact mul_left_cancel₀ (rad_pos n).ne' (add_left_cancel h)
  have eq := GPProjectedCylinders.length v w (Y v w)
  rw [Y_eq,preimage_image_eq _ inj,← Y_eq] at eq
  rw [eq,← mul_assoc,← ENNReal.ofReal_mul (rad_pos n).le,radius,
    inv_mul_cancel₀ (scale_pos n).ne',ENNReal.ofReal_one,one_mul]

theorem N_length (v : Circle) : volume (N v) ≤ 25 := by
  have sub : N v ⊆ Icc (-(25/2)) (25/2) := by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact abs_le.mp (((projection_le v _).trans (tiny.code_bound x)).trans
      (by norm_num [tiny]))
  exact (measure_mono sub).trans (by rw [Real.volume_Icc]; norm_num)

end ConditionalPowers.GPBranchCount
