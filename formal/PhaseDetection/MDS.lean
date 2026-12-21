import PhaseDetection.MDSFixed
import PhaseDetection.LocalComplex
import PhaseDetection.Circuits

/-!
# The MDS three-copy theorem

Over any finite field of odd characteristic, arbitrary local phases are
equivalent to sums of readout squares on this family. Every quadratic
form is hidden. For d at least three the least complete order is three,
and each nonlocal form has a test of moment ratio exactly 1/|F|.
-/

namespace PhaseDetection.MDS

open Glue Refinement Finset
open scoped Classical

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype J]
variable {L : J → V →ₗ[F] F} {d : ℕ}

theorem Full.finrank (h : Full L d) : Module.finrank F V = d := by
  obtain ⟨S, hs⟩ := h.basis_set
  let proj := LinearMap.pi (fun i : S => L i.val)
  let e := LinearEquiv.ofBijective proj (h.project S hs)
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe, hs]

/-- Every d columns are linearly independent. -/
theorem Full.independent (h : Full L d) {S : Finset J} (hs : S.card = d) :
    LinearIndepOn F L (↑S) := by
  change LinearIndependent F (fun i : S => L i.val)
  apply Fintype.linearIndependent_iff.mpr
  intro c he i
  obtain ⟨x, hx⟩ := (h.project S hs).2 (fun j => if j = i then 1 else 0)
  have read (j : S) : L j.val x = if j = i then 1 else 0 := congrFun hx j
  have ev := DFunLike.congr_fun he x
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, read, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, if_true, LinearMap.zero_apply] using ev

/-- A set of d+1 columns is a circuit. -/
theorem Full.circuit (h : Full L d) {C : Finset J} (hc : C.card = d+1) :
    Circuit L (↑C) := by
  have deletion (j : J) (hj : j ∈ C) : (C.erase j).card = d := by
    rw [card_erase_of_mem hj, hc, Nat.add_sub_cancel]
  constructor
  · intro hi
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
    have hn := hi.notMem_span (show j ∈ (↑C : Set J) from hj)
    rw [Set.image_eq_range] at hn
    apply hn
    apply mem_span_of_iInf_ker_le_ker
    intro x hx
    change L j x = 0
    apply h.forces j (deletion j hj) x
    intro i hmem
    obtain ⟨hne, hi⟩ := mem_erase.mp hmem
    exact ((Submodule.mem_iInf _).mp hx) (⟨i, hi, hne⟩ : ↥((↑C : Set J) \ {j}))
  · intro j hj
    rw [← Finset.coe_erase]
    exact h.independent (deletion j hj)

/-- In dimension at least two, the hypotheses also imply the common
circuit condition used for general multi-direction comparisons. -/
theorem Full.connected (h : Full L d) (hd : 2 ≤ d) : Connected L := by
  intro j k hne
  have ht := h.size
  obtain ⟨C, sub, _, hc⟩ := exists_subsuperset_card_eq (subset_univ ({j,k} : Finset J))
    (show ({j,k} : Finset J).card ≤ d+1 by rw [card_pair hne]; omega)
    (show d+1 ≤ (univ : Finset J).card by rw [card_univ]; omega)
  exact ⟨↑C, h.circuit hc, sub (by simp), sub (by simp)⟩

variable [Fintype F] [Fintype V] {ψ : AddChar F ℂ}

/-- Here the full freedom of arbitrary local unit phases introduces
no extra quadratic forms beyond the linear span of readout squares. -/
theorem Full.local_iff (h : Full L d) (hF : ringChar F ≠ 2)
    (Q : QuadraticForm F V) (hψ : ψ.IsPrimitive) :
    Local.Products L (ψ ∘ Q) ↔ Q ∈ squareSpace L := by
  letI := h.nonempty
  rw [← Local.invisible_iff_products L Q hψ, h.invisible_iff hF]

/-- A direct statement in terms of actual local phases and moments.
The same three-row permutation is used by both copies of each readout. -/
theorem Full.three_copy_theorem (h : Full L d) (hd : 3 ≤ d)
    (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive) :
    detectionOrder L = 3 ∧
    ∀ Q : QuadraticForm F V, Hidden L Q ∧
      (Local.Products L (ψ ∘ Q) ↔ Q ∈ squareSpace L) ∧
      (∀ k ≤ 2, ∀ π τ : J → Equiv.Perm (Fin k), moment L Q π τ ψ 1 = moment L Q π τ ψ 0) ∧
      (¬ Local.Products L (ψ ∘ Q) →
        ∃ π : J → Equiv.Perm (Fin 3),
          moment L Q π π ψ 0 =
            (Fintype.card F : ℂ)^2 / ((Fintype.card F : ℂ)^d)^2 ∧
          moment L Q π π ψ 1 = moment L Q π π ψ 0 / Fintype.card F ∧
          moment L Q π π ψ 1 ≠ moment L Q π π ψ 0) := by
  letI := h.nonempty
  refine ⟨h.detectionOrder_eq hd hF, fun Q => ⟨h.hidden Q, h.local_iff hF Q hψ,
    fun _ hk π τ => h.small_moments Q ψ hk π τ, fun hq => ?_⟩⟩
  have hn := mt (Local.invisible_iff_products L Q hψ).mp hq
  obtain ⟨π, hzero, hratio⟩ := h.strong_test hF hn hψ
  refine ⟨π, hzero, hratio, ?_⟩
  have hf : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ne : (Fintype.card F : ℂ) ≠ 1 := by exact_mod_cast Fintype.one_lt_card.ne'
  have hm : moment L Q π π ψ 0 ≠ 0 := by
    rw [hzero]
    exact div_ne_zero (pow_ne_zero _ hf) (pow_ne_zero _ (pow_ne_zero _ hf))
  rw [hratio]
  intro eq
  exact ne (mul_left_cancel₀ hm (by rw [← (div_eq_iff hf).mp eq, mul_one]))

end PhaseDetection.MDS
