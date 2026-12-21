import CutOverlaps.ProductTests

/-! The same inequalities handle the first and the remote
refinements. The bound uses only the number of letters and the
single geometric constant. -/

noncomputable section
namespace CutOverlaps.Geometric
open Components Grid

theorem window_algebra {d u v t w : ℝ} (v4 : 4 ≤ v) (vu : v ≤ u)
    (nn : 0 ≤ d) (small : 4*d ≤ v) (upper : t ≤ u+d) (width : w ≤ d) :
    d ≤ u*v ∧ 2*(u*v)+d ≤ u*v*v ∧ t ≤ u*v*v ∧
      d*(1+t) < u*v ∧ u*v+w+d ≤ u*v*v := by
  have pu : 0 < u := by linarith only [v4,vu]
  have half : 2*u ≤ u*v := by nlinarith only [pu,v4]
  have enlarge : 4*(u*v) ≤ u*v*v :=
    by nlinarith only [mul_le_mul_of_nonneg_right v4 (by linarith only [pu,half] : 0 ≤ u*v)]
  refine ⟨by linarith only [small,vu,pu,half],
    by linarith only [small,vu,pu,half,enlarge],
    by linarith only [small,vu,pu,half,enlarge,upper],?_,
    by linarith only [small,vu,pu,half,enlarge,width]⟩
  have p : 1+t ≤ 2*u := by linarith only [v4,vu,small,upper]
  linarith only [mul_le_mul_of_nonneg_left p nn,mul_le_mul_of_nonneg_right small pu.le,
    half,pu]

def stop (a N : ℕ) := (2:ℕ)^((a+1)*N)

def resolution (a N : ℕ) := (2:ℕ)^((a+2)*N)

theorem stop_eq (a N : ℕ) :
    (stop a N:ℝ) = magnitude (a*N)*magnitude N := by
  rw [stop,Nat.cast_pow,Nat.cast_ofNat,Nat.add_mul,one_mul,pow_add]
  rfl

theorem resolution_eq (a N : ℕ) :
    (resolution a N:ℝ) = magnitude (a*N)*magnitude N*magnitude N := by
  change (stop (a+1) N:ℝ) = _
  rw [stop_eq]
  simp only [Nat.add_mul,one_mul,magnitude,pow_add]

theorem cap_eq (a N : ℕ) : cap a N = (resolution a N:ℝ) := by
  simp [cap,magnitude,resolution]

theorem growth {D N : ℕ} (large : 4*(D+1) ≤ N) :
    4 * ((D*N:ℕ):ℝ) ≤ magnitude N := by
  have h := Nat.mul_le_mul_right N large
  have sq := Phase.square_le (by omega : 4 ≤ N)
  rw [Nat.mul_assoc,Nat.add_mul] at h
  unfold magnitude
  exact_mod_cast (by omega : 4*(D*N) ≤ (2:ℕ)^N)

variable {A : Type*} [Fintype A]

theorem bits_nonnegative (A : Type*) [Fintype A] [Nonempty A] :
    0 ≤ symbolBits (Fintype.card A) := by
  have le : (1:ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos
  exact div_nonneg (Real.log_nonneg le) log_two_pos.le

theorem regular_window {a D N : ℕ} {t : ℝ} (pos : 0 < a)
    (size : width A ≤ D) (large : 4*(D+1) ≤ N)
    (nn : 0 ≤ t) (target : t ≤ magnitude (a*N) + (N:ℝ)*symbolBits (Fintype.card A)) :
    Window A a N D (resolution a N) (stop a N) t := by
  have v4 : 4 ≤ magnitude N := (by norm_num [magnitude] : 4 ≤ magnitude 2).trans
    (magnitude_mono (by omega : 2 ≤ N))
  have vu := magnitude_mono (Nat.le_mul_of_pos_left N pos)
  have w : width A*N ≤ ((D*N:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right size (Nat.cast_nonneg _)
  have upper : t ≤ magnitude (a*N) + ((D*N:ℕ):ℝ) := by
    unfold width at w
    linarith only [target,w,Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨lo,high,span,far,band⟩ := window_algebra v4 vu (Nat.cast_nonneg _) (growth large) upper w
  rw [←stop_eq] at lo high far band
  rw [←resolution_eq] at span
  rw [←cap_eq] at span
  refine ⟨by omega,by exact_mod_cast lo,?_,nn,Or.inr span,far,Or.inr ?_⟩
  · apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,resolution_eq,←stop_eq]
    exact high
  rw [cap_eq,resolution_eq,←stop_eq]
  exact band

end CutOverlaps.Geometric
