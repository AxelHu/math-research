module

public import PricePlane.Channel

/-!
# A converse for two-end programming with a single shared gate

The tested family consists only of signed cyclic shifts. Even the
unwanted entries of the programmed matrices are left unconstrained.
A common amplitude α with retained dimension k needs at least
k d² |α|² dimensions on *each* transmission leg.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane.Channel

open Fintype LinearMap
variable {R S T J : Type*} [Fintype R] [Fintype S] [Fintype T] [Fintype J]

def Passive (M : J → J → Map S T) : Prop :=
  ∀ x : J → Box S, (∑ i, ‖∑ j, M i j (x j)‖^2) ≤ ∑ j, ‖x j‖^2

def work (M : J → J → Map S T) := ∑ j, ∑ i, mass (M i j)

variable {M : J → J → Map S T}

theorem Passive.column (h : Passive M) (j : J) (v : Box S) :
    ∑ i, ‖M i j v‖^2 ≤ ‖v‖^2 := by
  classical
  have h₁ (i : J) : (∑ k, M i k (if k = j then v else 0)) = M i j v := by
    rw [Fintype.sum_eq_single j]
    · simp
    · intro k hk
      simp [hk]
  have h₂ : (∑ k, ‖if k = j then v else (0 : Box S)‖^2) = ‖v‖^2 := by
    rw [Fintype.sum_eq_single j]
    · simp
    · intro k hk
      simp [hk]
  simpa only [h₁,h₂] using h (fun k => if k = j then v else 0)

theorem Passive.row (h : Passive M) (i : J) (y : Box T) :
    ∑ j, ‖adjoint (M i j) y‖^2 ≤ ‖y‖^2 := by
  let x := fun j => adjoint (M i j) y
  let z := ∑ j, M i j (x j)
  have h₁ : ‖z‖^2 ≤ ∑ j, ‖x j‖^2 := by
    apply le_trans _ (h x)
    exact Finset.single_le_sum (f := fun i => ‖∑ j, M i j (x j)‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h₂ : (inner ℂ z y).re = ∑ j, ‖x j‖^2 := by
    unfold z
    rw [sum_inner,Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have h₃ := sq_nonneg ‖z-y‖
  rw [norm_sub_sq (𝕜 := ℂ),RCLike.re_to_complex,h₂] at h₃
  change ∑ j, ‖x j‖^2 ≤ _
  linarith

private theorem sum_bound {E F : Type*} [Fintype E] [Fintype F] (B : J → Map E F)
      (hb : ∀ x, ∑ j, ‖B j x‖^2 ≤ ‖x‖^2) : ∑ j, mass (B j) ≤ card E := by
    unfold mass
    rw [Finset.sum_comm]
    exact (Finset.sum_le_card_nsmul _ _ 1 (fun i _ =>
      (hb _).trans_eq (by rw [OrthonormalBasis.norm_eq_one,one_pow]))).trans_eq (by simp)

theorem Passive.work_le (h : Passive M) :
    work M ≤ card J * (min (card S : ℝ) (card T : ℝ)) := by
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
  unfold work
  apply le_min
  · simpa only [Finset.card_univ,nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ
      (fun j => ∑ i, mass (M i j)) _ (fun j _ => sum_bound (fun i => M i j) (h.column j))
  · rw [Finset.sum_comm]
    simpa only [Finset.card_univ,nsmul_eq_mul,mass_adjoint] using Finset.sum_le_card_nsmul
      Finset.univ (fun i => ∑ j, mass (adjoint (M i j))) _
      (fun i _ => sum_bound _ (h.row i))

variable [AddGroup J]

def Implements (R : Type*) [Fintype R] (M : J → J → Map S T) (α : ℂ) : Prop :=
  ∀ (r : J) (σ : J → Bool), ∃ (E : Map R S) (D : Map T R),
    Small E ∧ Small D ∧ ∀ j x,
      D (M (r+j) j (E x)) = if σ j then α • x else -(α • x)

variable {α : ℂ}

theorem Implements.shift (h : Implements R M α) (r : J) :
    (card R : ℝ) * ((card J : ℝ)*‖α‖)^2 ≤ ∑ j, mass (M (r+j) j) := by
  obtain ⟨σ,hσ⟩ := sign_choice (fun j => M (r+j) j) Finset.univ
  obtain ⟨E,D,he,hd,h₁⟩ := h r σ
  let B := ∑ j, if σ j then M (r+j) j else -M (r+j) j
  have h₂ (x : Box R) : D (B (E x)) = card J • (α • x) := by
    unfold B
    rw [LinearMap.sum_apply,map_sum]
    have hj (j : J) :
        D ((if σ j then M (r+j) j else -M (r+j) j) (E x)) = α • x := by
      cases hσ : σ j <;> simp [h₁,hσ]
    simp only [hj,Finset.sum_const,Finset.card_univ]
  have h₃ : mass (D.comp (B.comp E)) = card R * ((card J : ℝ)*‖α‖)^2 := by
    unfold mass
    simp only [LinearMap.comp_apply,h₂,← Nat.cast_smul_eq_nsmul ℝ,norm_smul,
      OrthonormalBasis.norm_eq_one,mul_one,Real.norm_natCast,Finset.sum_const,Finset.card_univ,
      smul_eq_mul]
  exact h₃.symm.le.trans ((hd.output _).trans ((he.input _).trans hσ))

theorem converse (h : Passive M) (g : Implements R M α) :
    (card R : ℝ) * ((card J : ℝ)*‖α‖)^2 ≤ min (card S : ℝ) (card T : ℝ) := by
  have hz := Finset.sum_le_sum (s := Finset.univ) fun r _ => g.shift r
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_comm] at hz
  have he (j : J) : ∑ r, mass (M (r+j) j) = ∑ i, mass (M i j) :=
    Equiv.sum_comp (Equiv.addRight j) (fun i => mass (M i j))
  simp only [he] at hz
  exact le_of_mul_le_mul_left (hz.trans h.work_le)
    (by exact_mod_cast card_pos (α := J))

end PhasePrices.Plane.Channel
