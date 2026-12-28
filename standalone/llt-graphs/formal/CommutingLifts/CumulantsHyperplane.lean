module
public import CommutingLifts.CumulantsFusion

/-!
# The equation of a fusion hyperplane over an arbitrary coefficient ring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Restrictions.Fusion
open Coordinate MvPolynomial
open scoped Classical

variable {s : ℕ} {i j : Clr (s+1)} (H : Fusion i j) (K : Type*) [CommRing K]

def reduce : Pol K (s+1) →ₐ[K] Pol K s :=
  aeval fun x => color (H.q (some x))

def expand : Pol K s →ₐ[K] Pol K (s+1) :=
  aeval fun x => color (H.pick (some x))

theorem reduce_color (x : Clr (s+1)) : H.reduce K (color x) = color (H.q x) := by
  cases x
  · rw [H.q_zero,color,color,map_zero]
  · exact aeval_X _ _

theorem expand_color (x : Clr s) : H.expand K (color x) = color (H.pick x) := by
  cases x
  · rw [H.pick_zero,color,color,map_zero]
  · exact aeval_X _ _

theorem retract (p : Pol K s) : H.reduce K (H.expand K p) = p := by
  have he : (H.reduce K).comp (H.expand K) = AlgHom.id K (Pol K s) := by
    apply MvPolynomial.algHom_ext
    intro x
    change H.reduce K (H.expand K (color (some x))) = color (some x)
    rw [expand_color,reduce_color,H.section_q]
  exact DFunLike.congr_fun he p

theorem rem (p : Pol K (s+1)) : color i - color j ∣ p - H.expand K (H.reduce K p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [expand,reduce]
  | add p q hp hq =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p x hp =>
    have hd : color i - color j ∣ X x - H.expand K (H.reduce K (X x)) := by
      change color i - color j ∣ color (some x) - H.expand K (H.reduce K (color (some x)))
      rw [H.reduce_color,H.expand_color]
      rcases H.moves (some x) with he|⟨hx,he⟩|⟨hx,he⟩
      · rw [he,sub_self]; exact dvd_zero _
      · rw [he,hx]
      · rw [he,hx,← neg_sub (color i) (color j),dvd_neg]
    have hu := dvd_add (dvd_mul_of_dvd_left hp (X x))
      (dvd_mul_of_dvd_right hd (H.expand K (H.reduce K p)))
    rw [map_mul,map_mul]
    rwa [sub_mul,mul_sub,sub_add_sub_cancel] at hu

theorem kernel (p : Pol K (s+1)) : H.reduce K p = 0 ↔ color i - color j ∣ p := by
  constructor
  · intro h
    simpa only [h,map_zero,sub_zero] using H.rem K p
  · rintro ⟨u,rfl⟩
    rw [map_mul,map_sub,H.reduce_color,H.reduce_color,H.eq,sub_self,zero_mul]

theorem homogeneous (a d : ℕ) (p : Pol K (s+1)) :
    H.reduce K (Degree.slice a d p) = Degree.slice a d (H.reduce K p) := by
  apply Degree.specialize
  intro x
  cases H.q (some x)
  · exact isHomogeneous_zero _ _ _
  · exact isHomogeneous_X _ _

theorem specialize_identify {T : Type*} (c : T → Clr (s+1)) (p : MvPolynomial T K) :
    H.reduce K (aeval (fun t => color (c t)) p) =
      aeval (fun t => color (H.q (c t))) p := by
  have he : (H.reduce K).comp (aeval (fun t => color (c t))) =
      aeval (fun t => color (H.q (c t))) := by
    apply MvPolynomial.algHom_ext
    intro x
    rw [AlgHom.comp_apply,aeval_X,aeval_X,H.reduce_color]
  exact DFunLike.congr_fun he p

end Restrictions.Fusion

end Cumulants

end
end CommutingLifts
