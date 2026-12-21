import CutOverlaps.AngleLogs

/-! A compact normalized annulus and a linear bound on the scale
index imply every coordinate estimate for logarithmic modulus. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Angles
open Components Phase

variable {A 𝕜 K : Type*} [NontriviallyNormedField 𝕜]
    [MeasurableSpace A] [Nonempty A]
    {g : A → 𝕜 → 𝕜} {I J : Set 𝕜} {r : RegularSystem g I J}
    {s : Presentation r.inner K} {l L R B : ℕ} {rank : Word A l → ℕ}

structure Annulus (s : Presentation r.inner K) (rank : Word A l → ℕ) (L R : ℕ) : Prop where
  levels : ∀ G, rank G ≤ R*L
  high : ∀ y G, ‖scaled g rank G (s.point y)‖ ≤ R
  low : ∀ y G, 1 ≤ R * ‖scaled g rank G (s.point y)‖

theorem Annulus.log_size (h : Annulus s rank L R) (two : ‖(2:𝕜)‖ = 2)
    (pos : 0 < L) (slack : 4*(R+1) ≤ B) (y : Path A) (G : Word A l) :
    |radial (slope g G (s.point y))| ≤ B*(L:ℝ) := by
  have lo := h.low y G
  have size := radial_bound (Nat.cast_nonneg _) lo (h.high y G)
  have shift := radial_scale two (rank G) (z := slope g G (s.point y)) lo
  change radial (scaled g rank G (s.point y)) = _ at shift
  have le : (rank G:ℝ) ≤ R * (L:ℝ) := by exact_mod_cast h.levels G
  have one : (1:ℝ) ≤ L := by exact_mod_cast pos
  have width : 4*((R:ℝ)+1) ≤ B := by exact_mod_cast slack
  have high := mul_le_mul_of_nonneg_right width (Nat.cast_nonneg L)
  have room := mul_le_mul_of_nonneg_left one (Nat.cast_nonneg R)
  obtain ⟨a,b⟩ := abs_le.mp size
  have nn := Nat.cast_nonneg (α := ℝ) (rank G)
  exact abs_le.mpr ⟨by linarith only [a,shift,high,le,room,one],
    by linarith only [b,shift,high,nn,room,one,Nat.cast_nonneg (α := ℝ) R]⟩

theorem Annulus.log_pair (h : Annulus s rank L R) (two : ‖(2:𝕜)‖ = 2)
    (slack : 4*(R+1) ≤ B) (y : Path A) (G T : Word A l) (eq : rank G = rank T) :
    |radial (slope g G (s.point y))-radial (slope g T (s.point y))| ≤
      B*‖scaled g rank G (s.point y) - scaled g rank T (s.point y)‖ := by
  have cmp := radial_lipschitz (Nat.cast_nonneg _) (h.low y G) (h.low y T)
  unfold scaled at cmp
  rw [radial_scale two (rank G) (h.low y G),radial_scale two (rank T) (h.low y T),
    eq,add_sub_add_left_eq_sub] at cmp
  unfold scaled
  rw [eq]
  exact cmp.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast
    (show 2*R ≤ B by omega)) (norm_nonneg _))

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

def modulus (𝕜 : Type*) [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] :
    Readout 𝕜 Unit where
  value z _ := radial z
  tag _ := false
  measurable _ := (Real.measurable_log.comp measurable_norm).div_const _

theorem Annulus.line {s : Presentation r.inner Unit} (h : Annulus s rank L R)
    (two : ‖(2:𝕜)‖ = 2) (pos : 0 < L) (slack : 4*(R+1) ≤ B) :
    Bands (modulus 𝕜) s rank L B where
  levels G := (h.levels G).trans (Nat.mul_le_mul_right _ (by omega))
  size y G _ := h.log_size two pos slack y G
  norm y G := (h.high y G).trans (Nat.cast_le.mpr (by omega))
  chart y G T eq _ _ := h.log_pair two slack y G T eq

end CutOverlaps.Angles
