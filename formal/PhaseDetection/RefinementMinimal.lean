import PhaseDetection.RefinementBasic
import Mathlib.Data.Finset.Card

/-!
# A minimal-support lemma for quadratic forms

This is the linear-algebra core of the rank-one refinement. A detectable
vector with the fewest active coordinates spans all vectors supported on
those coordinates. We require additivity on disjoint supports, but make
no restriction on the field, its characteristic or the ambient dimension.
-/

namespace PhaseDetection.Refinement

variable {K E A : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- If both arguments are isotropic, the defect on their two-dimensional
span contains only the mixed term. -/
private theorem isotropic_line (q : QuadraticForm K E) (u v : E)
    (hu : q u = 0) (hv : q v = 0) (t : K) :
    q (u - t • v) = t * q (u - v) := by
  obtain ⟨B, add⟩ := q.exists_companion
  simp only [sub_eq_add_neg, add, hu, q.map_neg, q.map_smul, hv,
    mul_zero, zero_add, map_neg, map_smul, smul_eq_mul, mul_neg]

private theorem cancel (f : E →ₗ[K] K) (u v : E) (h : f v ≠ 0) :
    f (u - (f u / f v) • v) = 0 := by
  rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h, sub_self]

/-- Every zero coordinate of the first vector is also zero on the second. -/
def SupportedOn (ℓ : A → E →ₗ[K] K) (x y : E) : Prop :=
  ∀ i, ℓ i x = 0 → ℓ i y = 0

theorem SupportedOn.sub_smul {ℓ : A → E →ₗ[K] K} {x u v : E}
    (hu : SupportedOn ℓ x u) (hv : SupportedOn ℓ x v) (t : K) :
    SupportedOn ℓ x (u - t • v) := by
  intro i hi
  rw [map_sub, map_smul, hu i hi, hv i hi, smul_zero, sub_zero]

/-- Among the vectors of nonzero defect choose one with a minimal support.
Cancelling any of its active coordinates must then give zero defect on
the restricted space. -/
private theorem choose_support [Fintype A] (S : Submodule K E)
    (ℓ : A → E →ₗ[K] K) (q : QuadraticForm K E)
    (det : ∃ x ∈ S, q x ≠ 0) :
    ∃ x ∈ S, q x ≠ 0 ∧ ∀ u ∈ S, SupportedOn ℓ x u →
      ∀ i, ℓ i x ≠ 0 → ℓ i u = 0 → q u = 0 := by
  classical
  let active (x : E) := Finset.univ.filter (fun i => ℓ i x ≠ 0)
  have mem (x : E) (i : A) : i ∈ active x ↔ ℓ i x ≠ 0 := by simp [active]
  have occurs : ∃ n : ℕ, ∃ x ∈ S, q x ≠ 0 ∧ (active x).card = n := by
    obtain ⟨x, hx, hq⟩ := det
    exact ⟨_, x, hx, hq, rfl⟩
  obtain ⟨x, hx, hq, hcard⟩ := Nat.find_spec occurs
  refine ⟨x, hx, hq, ?_⟩
  intro u hu hsup i hix hiu
  by_contra hqu
  have sub : active u ⊆ active x := by
    intro j hj
    exact (mem x j).mpr (fun e => (mem u j).mp hj (hsup j e))
  have proper : active u ⊂ active x :=
    (Finset.ssubset_iff_of_subset sub).mpr
      ⟨i, (mem x i).mpr hix, fun h => (mem u i).mp h hiu⟩
  have smaller := Finset.card_lt_card proper
  rw [hcard] at smaller
  exact (Nat.not_le_of_gt smaller) (Nat.find_min' occurs ⟨u, hu, hqu, rfl⟩)

/-- Paper, steps 2 and 3. The smallest detectable coordinate restriction
is one-dimensional. The proof uses three cancellations: if a second
direction exists, first cancel two distinct coordinates in that plane,
then cancel a coordinate shared by the two resulting isotropic vectors.
The latter exists by disjoint-support additivity. -/
theorem minimal_support_line [Fintype A] (S : Submodule K E)
    (ℓ : A → E →ₗ[K] K) (q : QuadraticForm K E)
    (separates : ∀ x ∈ S, (∀ i, ℓ i x = 0) → x = 0)
    (disjoint : ∀ u ∈ S, ∀ v ∈ S, (∀ i, ℓ i u * ℓ i v = 0) →
      q (u - v) = q u + q v)
    (det : ∃ x ∈ S, q x ≠ 0) :
    ∃ x ∈ S, q x ≠ 0 ∧ ∀ y ∈ S, SupportedOn ℓ x y → ∃ t : K, y = t • x := by
  obtain ⟨x, hx, hq, minimal⟩ := choose_support S ℓ q det
  have anchor : ∃ i, ℓ i x ≠ 0 := by
    by_contra! h
    exact hq (by rw [separates x hx h, map_zero])
  obtain ⟨i, hi⟩ := anchor
  have self : SupportedOn ℓ x x := fun _ h => h
  refine ⟨x, hx, hq, ?_⟩
  intro y hy hxy
  let a := ℓ i y / ℓ i x
  let u := y - a • x
  have hu : u ∈ S := S.sub_mem hy (S.smul_mem _ hx)
  have hxu : SupportedOn ℓ x u := hxy.sub_smul self a
  have u0 : q u = 0 := minimal u hu hxu i hi (cancel _ _ _ hi)
  refine ⟨a, sub_eq_zero.mp (separates u hu ?_)⟩
  intro j
  by_contra hj
  have hjx : ℓ j x ≠ 0 := fun h => hj (hxu j h)
  let b := ℓ j u / ℓ j x
  have hb : b ≠ 0 := div_ne_zero hj hjx
  let v := u - b • x
  have hv : v ∈ S := S.sub_mem hu (S.smul_mem _ hx)
  have hxv : SupportedOn ℓ x v := hxu.sub_smul self b
  have v0 : q v = 0 := minimal v hv hxv j hjx (cancel _ _ _ hjx)
  have nonzero : q (u - v) ≠ 0 := by
    rw [show u - v = b • x from sub_sub_cancel u _, q.map_smul, smul_eq_mul]
    exact mul_ne_zero (mul_ne_zero hb hb) hq
  have overlap : ∃ r, ℓ r u * ℓ r v ≠ 0 := by
    by_contra! hd
    exact nonzero (by rw [disjoint u hu v hv hd, u0, v0, add_zero])
  obtain ⟨r, hr⟩ := overlap
  have hru : ℓ r u ≠ 0 := left_ne_zero_of_mul hr
  have hrv : ℓ r v ≠ 0 := right_ne_zero_of_mul hr
  let t := ℓ r u / ℓ r v
  have hzero : q (u - t • v) = 0 :=
    minimal _ (S.sub_mem hu (S.smul_mem _ hv)) (hxu.sub_smul hxv t) r
      (fun h => hru (hxu r h)) (cancel _ _ _ hrv)
  rw [isotropic_line q u v u0 v0 t] at hzero
  exact (mul_ne_zero (div_ne_zero hru hrv) nonzero) hzero

end PhaseDetection.Refinement
