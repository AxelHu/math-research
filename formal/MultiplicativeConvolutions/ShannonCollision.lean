import MultiplicativeConvolutions.FiniteEntropyCapacity
/-! Collision entropy does not exceed Shannon entropy; zero-mass labels are included without applying a logarithm inequality at zero. -/
noncomputable section
namespace MultiplicativeConvolutions.ShannonCollision
open MultiplicativeConvolutions.FiniteEntropyChain
variable {A : Type*} [Fintype A]
def collision (p : A→ℝ):=∑ i,p i*p i
theorem collision_pos (p : A→ℝ) (hp : ∀ i,0≤p i) (hm : ∑ i,p i=1) : 0<collision p:=by
  have hex : ∃ i,0<p i:=by
    by_contra! h
    have hz (i) : p i=0:=le_antisymm (h i) (hp i)
    simp [hz] at hm
  obtain ⟨i,hi⟩:=hex
  exact (mul_pos hi hi).trans_le (Finset.single_le_sum (fun j _=>mul_self_nonneg (p j)) (Finset.mem_univ i))
theorem collision_entropy_le (p : A→ℝ) (hp : ∀ i,0≤p i) (hm : ∑ i,p i=1) : -Real.log (collision p)≤entropy p:=by
  let C:=collision p
  have hC:=collision_pos p hp hm
  change 0<C at hC
  have hx (i) : -entropyTerm (p i)-p i*Real.log C ≤ (p i*p i)/C-p i:=by
    rcases (hp i).eq_or_lt with hh|hh
    · simp [←hh,entropyTerm]
    have H:=mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hh hC)) hh.le
    rw [Real.log_div hh.ne' hC.ne'] at H
    unfold entropyTerm
    linarith only [H,show p i*(p i/C-1)=p i*p i/C-p i by ring]
  have H:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hx i)
  rw [Finset.sum_sub_distrib,Finset.sum_neg_distrib,←Finset.sum_mul,hm,one_mul,Finset.sum_sub_distrib,hm] at H
  simp_rw [div_eq_mul_inv] at H
  rw [←Finset.sum_mul] at H
  change -entropy p-Real.log C≤C*C⁻¹-1 at H
  rw [mul_inv_cancel₀ hC.ne'] at H
  change -Real.log C≤entropy p
  linarith
end MultiplicativeConvolutions.ShannonCollision
