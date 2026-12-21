import CutOverlaps.PriceChoice

/-! Allocate the linear level budget after the length of the
derivative experiment is known. No choice depends on the cell
or on the final precision. -/

noncomputable section
open Set MobiusOverlaps.Cuts Filter Topology
namespace CutOverlaps.TestGeometry
open Components Angles Phase Amplitude

variable {𝕜 A : Type*} [RCLike 𝕜] [Nonempty A] {g : A → 𝕜 → 𝕜}
    {x : 𝕜} {Z : Set 𝕜} {d : Distortion.Data g Z}
    {C : ℝ} {N b l T R D B U : ℕ}

structure Budget (d : Distortion.Data g Z) (x : 𝕜) (N b l R D B U : ℕ) : Prop where
  len : b+(R*N+l) ≤ D*N
  cost : d.C^(b+R*N) ≤ (2:ℝ)^(D*N)
  early : 2*(U*N) ≤ D*N
  depth : ∀ G : Word A l, Distortion.rank g x G + U*N ≤ D*N
  room : B*(U*N) ≤ D*N

theorem choice (d : Distortion.Data g Z) (hx : x ∈ Z) (D₀ R T B U : ℕ) :
    ∃ D : ℕ, D₀ ≤ D ∧ 0 < D ∧ ∀ N b l : ℕ, b ≤ N → l ≤ T*(U*N) →
      Budget d x N b l R D B U := by
  obtain ⟨P,big⟩ := exists_nat_gt (Real.log d.C / Real.log 2)
  have price := ((div_lt_iff₀ Distortion.two_pos).mp big).le
  have pay : d.C ≤ (2:ℝ)^P := by
    rw [←Real.log_le_log_iff (zero_lt_one.trans_le d.big) (by positivity), Real.log_pow]
    exact price
  let D := D₀+1+R+T*U+P*(1+R)+2*U+(P*T+1)*U+B*U
  refine ⟨D,by unfold D; omega,by unfold D; omega,?_⟩
  intro N b l len width
  have level : (1+R+T*U)*N ≤ D*N := Nat.mul_le_mul_right _ (by unfold D; omega)
  have anchor : P*(1+R)*N ≤ D*N := Nat.mul_le_mul_right _ (by unfold D; omega)
  have rank : (P*T+1)*U*N ≤ D*N := Nat.mul_le_mul_right _ (by unfold D; omega)
  constructor
  · rw [add_mul,add_mul,one_mul,mul_assoc T] at level
    omega
  · refine (pow_le_pow_left₀ (zero_le_one.trans d.big) pay _).trans ?_
    rw [←pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    rw [mul_assoc P,add_mul,one_mul] at anchor
    exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right len _)).trans anchor
  · rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold D; omega)
  · intro G
    rw [mul_assoc,add_mul,mul_assoc,one_mul] at rank
    exact (Nat.add_le_add_right ((d.index_range price G hx).trans
      (Nat.mul_le_mul_left P width)) (U*N)).trans rank
  rw [←mul_assoc]
  exact Nat.mul_le_mul_right _ (by unfold D; omega)

theorem enlarging (h : 0 < U) : Tendsto (fun n : ℕ => U*n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n h) tendsto_id

end CutOverlaps.TestGeometry
