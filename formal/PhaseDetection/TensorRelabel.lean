import PhaseDetection.TensorMoment
import PhaseDetection.TensorMonomial

/-!
# Label transformations for grouped quadratic phases

Relabel all readouts at once and put the local unit factors on just
one participant per pair.
-/

open Finset
open scoped Classical ComplexConjugate

namespace PhaseDetection.Tensor

variable {F V J D : Type*} [Field F] [AddCommGroup V] [Module F V]
variable [Fintype F] [Fintype V] [Fintype J] [Fintype D]
variable {L : J → V →ₗ[F] F} {ψ : AddChar F ℂ} {Q R : QuadraticForm F V}

theorem convert_with_relabel {u : F} (h : Local.Products L (ψ ∘ (R - u • Q)))
    (σ : (D → V) ≃ (D → V)) (e : (D → F) ≃ (D → F))
    (hr : ∀ j x, (fun d => L j (σ x d)) = e (fun d => L j (x d)))
    (hq : ∀ x, (∑ d, Q (σ x d)) = u * ∑ d, Q (x d)) :
    Grouped D L ψ R Q := by
  obtain ⟨h, hfac⟩ := h
  let a : (J × Bool) → (D → F) → ℂ :=
    fun j y => if j.2 then ∏ d, conj (h j.1 (y d) : ℂ) else 1
  have hn : ∀ j y, ‖a j y‖ = 1 := by
    rintro ⟨j, _ | _⟩ y
    · simp [a]
    · simp [a, norm_prod]
  refine converts_of_monomial _ _ _ σ (fun _ => e) a hn (fun j x => hr j.1 x) ?_
  intro x
  have hcorr (v : V) :
      ψ (R v) * (∏ j, conj (h j (L j v) : ℂ)) = ψ (u * Q v) := by
    rw [← map_prod, ← hfac v, Function.comp_apply, ← AddChar.map_neg_eq_conj,
      ← AddChar.map_add_eq_mul]
    change ψ (R v + -(R v - u * Q v)) = _
    congr 1
    ring
  have hw : (∏ j, a j (groupedRead D (doubled L) j x)) =
      ∏ d, ∏ j, conj (h j (L j (x d)) : ℂ) := by
    rw [Fintype.prod_prod_type, prod_comm (s := univ) (t := univ)
      (f := fun d j => conj (h j (L j (x d)) : ℂ))]
    simp [a, groupedRead, doubled]
  rw [hw]
  simp only [groupedWeight, Function.comp_apply, ← prod_mul_distrib, hcorr]
  rw [← Local.char_sum, ← Local.char_sum, hq, mul_sum]

theorem convert_square (D : Type*) [Fintype D] {u : F} (hu : u ≠ 0)
    (h : Local.Products L (ψ ∘ (R - u^2 • Q))) :
    Grouped D L ψ R Q := by
  let σ : (D → V) ≃ (D → V) := Equiv.smulRight hu
  let e : (D → F) ≃ (D → F) := Equiv.smulRight hu
  refine convert_with_relabel h σ e ?_ ?_
  · intro j x
    funext d
    change L j (u • x d) = u • L j (x d)
    exact map_smul _ _ _
  · intro x
    rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    change Q (u • x d) = _
    rw [Q.map_smul, smul_eq_mul, sq]

section Pairs

variable {K : Type*}

def pairEntries (e : D ≃ K × Bool) (x : D → V) (k : K) : V × V :=
  (x (e.symm (k, false)), x (e.symm (k, true)))

def rotatePairs (e : D ≃ K × Bool) (s t : F) (x : D → V) (d : D) : V :=
  let z := rotate s t (pairEntries e x (e d).1)
  if (e d).2 then z.2 else z.1

omit [Fintype D] [Fintype F] [Fintype V] in
theorem pairEntries_rotatePairs (e : D ≃ K × Bool) (s t : F) (x : D → V) (k : K) :
    pairEntries e (rotatePairs e s t x) k = rotate s t (pairEntries e x k) := by
  simp only [pairEntries, rotatePairs, Equiv.apply_symm_apply, Bool.false_eq_true,
    if_false, if_true]

omit [Fintype D] [Fintype F] [Fintype V] in
theorem rotatePairs_injective (e : D ≃ K × Bool) {s t : F} (h : s^2+t^2 ≠ 0) :
    Function.Injective (rotatePairs (V := V) e s t) := by
  intro x y hxy
  have he (k : K) : pairEntries e x k = pairEntries e y k := by
    have hh := congrArg (fun f => pairEntries e f k) hxy
    simp only [pairEntries_rotatePairs] at hh
    rw [← recover_rotate h (pairEntries e x k), hh, recover_rotate h]
  funext d
  obtain ⟨⟨k, b⟩, rfl⟩ := e.symm.surjective d
  cases b
  · exact congrArg Prod.fst (he k)
  · exact congrArg Prod.snd (he k)

noncomputable def rotateEquiv (e : D ≃ K × Bool) {s t : F} (h : s^2+t^2 ≠ 0) :
    (D → V) ≃ (D → V) :=
  Equiv.ofBijective (rotatePairs e s t)
    ⟨rotatePairs_injective e h, Finite.injective_iff_surjective.mp (rotatePairs_injective e h)⟩

omit [Fintype F] [Fintype V] in
theorem rotatePairs_sum [Fintype K] (e : D ≃ K × Bool) (s t : F) (x : D → V)
    (Q : QuadraticForm F V) :
    ∑ d, Q (rotatePairs e s t x d) = (s^2 + t^2) * ∑ d, Q (x d) := by
  have hv (y : D → V) : ∑ d, Q (y d) =
      ∑ k, (Q (pairEntries e y k).1 + Q (pairEntries e y k).2) := by
    rw [← Equiv.sum_comp e.symm (fun d => Q (y d)), Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_bool]
    exact add_comm _ _
  rw [hv, hv x, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [pairEntries_rotatePairs]
  exact rotate_apply Q s t _ _

end Pairs

/-- For even grouped powers a general nonzero multiplier is realized by
the same two-coordinate mixing map on every pair of copies. -/
theorem convert_even (D : Type*) [Fintype D] (heven : Even (Fintype.card D)) {u : F}
    (hu : u ≠ 0) (h : Local.Products L (ψ ∘ (R - u • Q))) :
    Grouped D L ψ R Q := by
  obtain ⟨n, hn⟩ := heven
  let e : D ≃ Fin n × Bool := Fintype.equivOfCardEq (by
    rw [hn, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_two])
  obtain ⟨s, t, hst⟩ := Mixing.sum_two_squares u
  have hs : s^2 + t^2 ≠ 0 := hst.symm ▸ hu
  refine convert_with_relabel h (rotateEquiv e hs) (rotateEquiv e hs) ?_ ?_
  · intro j x
    funext d
    change L j (rotatePairs e s t x d) = rotatePairs e s t (fun i => L j (x i)) d
    simp only [rotatePairs, rotate, pairEntries, apply_ite (L j), map_add, map_smul]
  · intro x
    rw [← hst]
    exact rotatePairs_sum e s t x Q

end PhaseDetection.Tensor
