import PhaseDetection.MDSFrame
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Complementary pairs determine the polar form

For each vector in the basis dual to a first information set, use a
second information set consisting of its possible nonzero coordinates.
Testing on the second dual basis leaves at most one shared readout.
-/

namespace PhaseDetection.MDS

open Glue Refinement Finset
open scoped Classical

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {L : J → V →ₗ[F] F} {d : ℕ}

/-- The span is taken inside the vector space of quadratic forms. -/
def squareSpace (L : J → V →ₗ[F] F) : Submodule F (QuadraticForm F V) :=
  Submodule.span F (Set.range (fun j => QuadraticMap.linMulLin (L j) (L j)))

variable [Fintype J]

theorem mem_squareSpace_iff (L : J → V →ₗ[F] F) (Q : QuadraticForm F V) :
    Q ∈ squareSpace L ↔ ∃ c : J → F, ∀ x, Q x = ∑ i, c i * (L i x)^2 := by
  unfold squareSpace
  rw [Submodule.mem_span_range_iff_exists_fun F]
  refine exists_congr fun c => ?_
  constructor
  · rintro rfl x
    simp only [QuadraticMap.sum_apply, QuadraticMap.smul_apply, smul_eq_mul,
      QuadraticMap.linMulLin_apply, sq]
  · intro he
    apply QuadraticMap.ext
    intro x
    simpa only [QuadraticMap.sum_apply, QuadraticMap.smul_apply, smul_eq_mul,
      QuadraticMap.linMulLin_apply, sq] using (he x).symm

/-- Columnwise cancellation works over any field. -/
theorem invisible_of_mem_squareSpace {Q : QuadraticForm F V} (hq : Q ∈ squareSpace L) :
    Invisible L Q := by
  obtain ⟨c, hc⟩ := (mem_squareSpace_iff L Q).mp hq
  intro _ k _ π X Y hm
  rw [defect, sub_eq_zero]
  simp_rw [hc]
  rw [Finset.sum_comm, Finset.sum_comm (s := univ (α := Fin k))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp (π j) (fun i => c j * (L j (X i))^2)]
  exact Finset.sum_congr rfl fun i _ => by rw [(hm j i).1]

/-- A linear functional vanishes if it vanishes on the individual axes
in the coordinates of any information set. -/
theorem Full.linear_zero (h : Full L d) (S : Finset J) (hs : S.card = d)
    (f : V →ₗ[F] F)
    (hf : ∀ i ∈ S, ∀ x, (∀ j ∈ S, j ≠ i → L j x = 0) → f x = 0)
    (x : V) : f x = 0 := by
  have unit (i : S) : ∃ e : V, ∀ j : S, L j.val e = if j = i then 1 else 0 := by
    obtain ⟨e, he⟩ := (h.project S hs).2 (fun j => if j = i then 1 else 0)
    exact ⟨e, fun j => congrFun he j⟩
  choose e he using unit
  have decomp : (∑ i : S, L i.val x • e i) = x := by
    apply (h.project S hs).1
    funext j
    change L j.val (∑ i : S, L i.val x • e i) = L j.val x
    rw [map_sum, Finset.sum_eq_single j]
    · rw [map_smul, he, if_pos rfl, smul_eq_mul, mul_one]
    · intro i _ hne
      rw [map_smul, he, if_neg (Ne.symm hne), smul_zero]
    · simp
  rw [← decomp, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hzero : f (e i) = 0 := by
    apply hf i.val i.property
    intro j hj hne
    exact (he i ⟨j, hj⟩).trans (if_neg (fun eq => hne (congrArg Subtype.val eq)))
  rw [map_smul, hzero, smul_zero]

/-- Each input axis meets an output axis of the second information set in
at most one coordinate. This gives an exact bilinear spanning criterion. -/
theorem Full.bilinear_zero (h : Full L d) (B : V →ₗ[F] V →ₗ[F] F)
    (hb : ∀ j (P : Frame L d j), B P.a P.b = 0) (x y : V) : B x y = 0 := by
  obtain ⟨S, hs⟩ := h.basis_set
  apply h.linear_zero S hs (B.flip y) _ x
  intro i hi u hu
  let T := (S.erase i)ᶜ
  have ht : T.card = d := by
    have hsize := h.size
    rw [show T = (S.erase i)ᶜ from rfl, card_compl, card_erase_of_mem hi]
    omega
  apply h.linear_zero T ht (B u) _ y
  intro j hj v hv
  have overlap (k : J) (hk : k ≠ j) : L k u * L k v = 0 := by
    by_cases he : k ∈ S.erase i
    · obtain ⟨hne, hin⟩ := mem_erase.mp he
      rw [hu k hin hne, zero_mul]
    · rw [hv k (mem_compl.mpr he) hk, mul_zero]
  by_cases hz : L j u * L j v = 0
  · have all (k : J) : L k u * L k v = 0 := by
      by_cases he : k = j
      · exact he ▸ hz
      · exact overlap k he
    rcases h.intersection u v all with rfl | rfl <;> simp
  have h₁ : L j u ≠ 0 := left_ne_zero_of_mul hz
  have h₂ : L j v ≠ 0 := right_ne_zero_of_mul hz
  obtain ⟨P, ha, hc⟩ := h.frame_of_pair
    (show L j ((L j u)⁻¹ • u) = 1 by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h₁])
    (show L j ((L j v)⁻¹ • v) = 1 by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h₂])
    (fun k hk => by
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_mul_mul_comm, overlap k hk,
        mul_zero])
  have eq := hb j P
  rw [ha, hc, map_smul B, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at eq
  exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (inv_ne_zero h₁))).resolve_left
    (inv_ne_zero h₂)

/-- The bilinear form with the prescribed value at each anchor. -/
def columnForm (L : J → V →ₗ[F] F) (c : J → F) : V →ₗ[F] V →ₗ[F] F :=
  ∑ j, c j • (L j).smulRight (L j)

theorem columnForm_apply (c : J → F) (x y : V) :
    columnForm L c x y = ∑ j, c j * (L j x * L j y) := by
  simp only [columnForm, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    smul_eq_mul]

theorem Frame.columnForm_eq {j : J} (P : Frame L d j) (c : J → F) :
    columnForm L c P.a P.b = c j := by
  rw [columnForm_apply, Finset.sum_eq_single j]
  · rw [P.ua, P.ub, one_mul, mul_one]
  · intro i _ hn
    by_cases hi : i ∈ P.U
    · rw [P.za i hi, zero_mul, mul_zero]
    · rw [P.zb i hn hi, mul_zero, mul_zero]
  · simp

/-- A constant polar value for each anchor forces the quadratic form to
be a sum of readout squares. -/
theorem Full.squareSpace_of_constant (h : Full L d) (hF : ringChar F ≠ 2)
    (Q : QuadraticForm F V)
    (hc : ∀ j (P R : Frame L d j), Q.polarBilin P.a P.b = Q.polarBilin R.a R.b) :
    Q ∈ squareSpace L := by
  let base := fun j => Classical.choice (h.some_frame j)
  let c := fun j => Q.polarBilin (base j).a (base j).b
  have eq (x y : V) : Q.polarBilin x y = columnForm L c x y := by
    apply sub_eq_zero.mp
    apply h.bilinear_zero (Q.polarBilin - columnForm L c) _ x y
    intro j P
    change Q.polarBilin P.a P.b - columnForm L c P.a P.b = 0
    rw [P.columnForm_eq, sub_eq_zero]
    exact hc j P (base j)
  apply (mem_squareSpace_iff L Q).mpr
  refine ⟨fun j => c j / 2, fun x => ?_⟩
  have he := eq x x
  rw [QuadraticMap.polarBilin_apply_apply, Q.polar_self, two_smul, ← two_mul,
    columnForm_apply] at he
  apply mul_left_cancel₀ (Ring.two_ne_zero hF)
  rw [he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc (2 : F), mul_div_cancel₀ _ (Ring.two_ne_zero hF), sq]

/-- Every form outside the square span has an explicit pair of
complementary partitions with different polar responses. -/
theorem Full.separating_frames (h : Full L d) (hF : ringChar F ≠ 2)
    {Q : QuadraticForm F V} (hq : Q ∉ squareSpace L) :
    ∃ j, ∃ P R : Frame L d j, Q.polarBilin P.a P.b ≠ Q.polarBilin R.a R.b := by
  by_contra! hc
  exact hq (h.squareSpace_of_constant hF Q hc)

end PhaseDetection.MDS
