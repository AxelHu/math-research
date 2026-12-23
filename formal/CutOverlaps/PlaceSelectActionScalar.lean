import CutOverlaps.PlaceSelectActionRay

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate Pointwise
namespace Projective

variable {M N : Mat} {x y : ℂ} {Ω : Set ℂ}

theorem Sends.inverse (u : M.det ≠ 0) (h : Sends M x y) : Sends M⁻¹ y x := by
  obtain ⟨a,p,e⟩ := h
  refine ⟨a⁻¹,inv_ne_zero p,?_⟩
  apply smul_right_injective _ p
  dsimp only
  rw [← mulVec_smul,← e,mulVec_mulVec,adj u,one_mulVec,smul_smul,
    mul_inv_cancel₀ p,one_smul]

theorem fixed_pair (x y : ℂ) (m : Sends M x x) (n : Sends M y y) (d : x ≠ y) :
    M 1 0*(x+y) + M 1 1 = M 0 0 := by
  have z := (sends_iff.mp m).2
  have w := (sends_iff.mp n).2
  unfold den num at z w
  apply mul_left_cancel₀ (sub_ne_zero.mpr d)
  linear_combination w-z

theorem three_points (h : Ω.Infinite) (fix : ∀ z ∈ Ω, Sends M z z) :
    M = M 0 0 • (1:Mat) := by
  obtain ⟨x,hx⟩ := h.nonempty
  obtain ⟨y,hy,n⟩ := h.exists_notMem_finset {x}
  obtain ⟨z,hz,k⟩ := h.exists_notMem_finset {x,y}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at n k
  have a := fixed_pair x y (fix x hx) (fix y hy) (Ne.symm n)
  have b := fixed_pair x z (fix x hx) (fix z hz) (Ne.symm k.1)
  have c : M 1 0 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr k.2)
    linear_combination b-a
  rw [c,zero_mul,zero_add] at a
  have e := (sends_iff.mp (fix x hx)).2
  simp [num,den,c,a] at e
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a,c,e]

theorem same (h : Ω.Infinite) (m : M.det = 1) (n : N.det = 1)
    (eq : ∀ z ∈ Ω, ∃ y, Sends M z y ∧ Sends N z y) : Same M N := by
  have u : N.det ≠ 0 := by rw [n]; simp
  have e : ∀ z ∈ Ω, Sends (N⁻¹*M) z z := by
    intro z hz
    obtain ⟨y,p,q⟩ := eq z hz
    exact (q.inverse u).mul p
  obtain ⟨d,f⟩ : ∃ d : ℂ, N⁻¹*M = d • (1:Mat) := ⟨_,three_points h e⟩
  have t := congrArg Matrix.det f
  rw [det_smul,det_mul,det_nonsing_inv,Ring.inverse_eq_inv,n,m,det_one,
    Fintype.card_fin,inv_one,one_mul,mul_one] at t
  have q := congrArg (fun P => N*P) f
  dsimp only at q
  rw [coadj_assoc u,mul_smul_comm,mul_one] at q
  rcases sq_eq_one_iff.mp t.symm with rfl|rfl
  · exact .inl (by simpa using q)
  exact .inr (by simpa using q)

end Projective

end CutOverlaps.PlaceSelect
