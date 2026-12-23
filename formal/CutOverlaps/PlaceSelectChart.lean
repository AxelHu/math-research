import CutOverlaps.PlaceSelectFocus
import CutOverlaps.PlaceSelectRatio

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

structure Chart (v : Place) where
  L : Mat
  R : Mat
  C : ℝ
  l : L.det ≠ 0
  r : R.det ≠ 0
  sign : Signed (L*R)
  axis : Controlled v C (L*R)

variable {v : Place} {X Y H : Mat}

namespace Chart

def reading (q : Chart v) (M : Mat) : Mat := q.L * M * q.R

def transmits (q : Chart v) (H : Mat) : Prop :=
  ∀ z : Vec, Outside v q.C (q.L.mulVec z) →
    Inside v q.C ((q.R⁻¹ * H).mulVec z)

theorem sign_reading (q : Chart v) (u : Signed X) : Signed (q.reading X) := by
  have e : (q.reading X).det = (q.L*q.R).det * X.det := by
    unfold reading
    rw [det_mul,det_mul,det_mul]
    ring
  unfold Signed
  rw [e]
  rcases q.sign with a|a <;> rcases u with b|b <;> simp [a,b]

theorem interior (q : Chart v) (z : Vec) (s : q.transmits H)
    (hz : Outside v q.C (q.L.mulVec z)) (g : Controlled v q.C (q.reading X)) :
    Outside v q.C (q.L.mulVec ((X * H).mulVec z)) := by
  have t := g.image (s z hz)
  simpa only [reading, mulVec_mulVec, mul_assoc,coadj_assoc q.r] using t

theorem transmits_mul (q : Chart v) (a : q.transmits X) (b : q.transmits Y) :
    q.transmits (X*Y) := by
  intro z hz
  have t : Controlled v q.C (q.reading 1) := by simpa only [reading,mul_one] using q.axis
  have h := q.interior z b hz t
  rw [one_mul] at h
  simpa only [mulVec_mulVec,mul_assoc] using a _ h

theorem transmits_focus (q : Chart v) (s : Focus v q.C (q.R⁻¹ * H * q.L⁻¹)) :
    q.transmits H := by
  intro z hz
  have t := s.image hz q.axis.big
  simpa only [mulVec_mulVec,mul_assoc,adj q.l,mul_one] using t

def limit (q : Chart v) : ℝ := 2 * (2 * mag v q.R * (20*q.C)) * mag v q.R⁻¹

theorem transfer (q : Chart v)
    (h : mag v ((q.reading Y)⁻¹ * q.reading X) ≤ 20*q.C) :
    mag v (Y⁻¹*X) ≤ q.limit := by
  have f := mag_prod (mag_prod (le_refl (mag v q.R)) h) (le_refl (mag v q.R⁻¹))
  simpa only [reading,Matrix.mul_inv_rev,mul_assoc,coadj_assoc q.r,adj_assoc q.l,
    coadj q.r,mul_one,limit] using f

end Chart

end CutOverlaps.PlaceSelect
