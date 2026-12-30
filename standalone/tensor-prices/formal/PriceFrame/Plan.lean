module
public import PriceFrame.Projection

@[expose] public section

/-!
# Allowing arbitrary unused levels

On active bands the code of row errors is used. On any unused band
we enlarge it to the full space and take the empty cut, retaining
the whole group for the bounded factors. In particular all unmatched
letters can be assigned to one unused final band.
-/

namespace PhasePrices.Frame

noncomputable section
open Finset Module Submodule

open PhasePrices.Transfer

variable {I F : Type} {J W : Type*} [LinearOrder I] [Fintype I] [Field F]
    [LinearOrder J]

def emptyCut {B : Type} [Fintype B] [DecidableEq B] : Cut (⊤ : Submodule F (B → F)) where
  Q := ∅
  left := ∅
  right := ∅
  sep := by simp
  first := fun _ _ _ => Subsingleton.elim _ _
  second := fun _ _ _ => Subsingleton.elim _ _
  size_left := by simp [finrank_eq_zero_of_subsingleton]
  size_right := by simp [finrank_eq_zero_of_subsingleton]
  budget := by
    rw [finrank_top, finrank_pi, card_compl, card_empty, card_empty]
    omega

variable (M : (Matrix I I F)ˣ) (t : I → J) (A : Finset J)

def levelSpace (j : J) : Submodule F (↥(band t j) → F) :=
  if j ∈ A then relations M t j else ⊤

lemma contains (j : J) : relations M t j ≤ levelSpace M t A j := by
  unfold levelSpace
  split
  · exact le_rfl
  exact le_top

def plan (j : J) : Cut (levelSpace M t A j) := by
  unfold levelSpace
  split
  · exact selected M t j
  exact emptyCut (B := ↥(band t j)) (F := F)

lemma cast_cut {B : Type} [Fintype B] [DecidableEq B] {R S : Submodule F (B → F)}
    (h : R = S) (P : Cut S) : (Eq.mpr (congrArg Cut h) P).Q = P.Q := by
  cases h
  rfl

theorem blank {j : J} (hj : j ∉ A) : kept (plan M t A) j = ∅ := by
  simp only [kept, plan, hj, ↓reduceDIte]
  exact cast_cut (show levelSpace M t A j = ⊤ from ite_eq_right hj) emptyCut

theorem price_size {j : J} (hj : j ∈ A) :
    (kept (plan M t A) j)ᶜ.card + 2 * (plan M t A j).left.card ≤
      4 * errRank M (through t j) := by
  have h := (plan M t A j).budget
  have ht : finrank F (levelSpace M t A j) ≤ 2 * errRank M (through t j) := by
    rw [show levelSpace M t A j = relations M t j from ite_eq_left hj]
    exact relations_dim M t j
  unfold kept
  omega

theorem unused_size {j : J} (hj : j ∉ A) : (plan M t A j).left.card = 0 := by
  have h := card_le_univ (plan M t A j).left
  have he : (plan M t A j).Q.card = 0 := by
    change (kept (plan M t A) j).card = 0
    rw [blank M t A hj, card_empty]
  rw [Fintype.card_coe, he] at h
  exact Nat.eq_zero_of_le_zero h

/-- Unused bands contribute arbitrary joint functions on their slots.
The boundedness hypothesis is needed only for those bands. -/
def value (a : I → W → ℂ) (f : ∀ j, (↥(band t j) → W) → ℂ) (z : I → W) (j : J) : ℂ :=
  if j ∈ A then ∏ i ∈ band t j, a i (z i) else f j (fun i => z i.val)

variable {t A} (Q : ∀ j, Finset (band t j))
    (hQ : ∀ j ∉ A, Q j = ∅) (a : I → W → ℂ) (f : ∀ j, (↥(band t j) → W) → ℂ)

def retained (j : J) (i : Q j) := a i.val.val

variable [AddCommGroup W]

def residual (A : Finset J) (j : J) (v : ↥((Q j)ᶜ : Finset (band t j)) → W) : ℂ :=
  if j ∈ A then ∏ i, a i.val.val (v i)
  else f j (fun i => if h : i ∈ (Q j)ᶜ then v ⟨i,h⟩ else 0)

variable {ε : J → ℝ} (ha : ∀ i, t i ∈ A → Close (a i) (ε (t i)))

include ha in
omit [LinearOrder I] [AddCommGroup W] in
lemma close_band {j : J} (hj : j ∈ A) (i : band t j) : Close (a i.val) (ε j) := by
  have he := (mem_filter.mp i.property).2
  have hi : t i.val ∈ A := by rw [he]; exact hj
  have hv := ha _ hi
  rw [he] at hv
  exact hv

include ha in
lemma residual_bound (hf : ∀ j ∉ A, ∀ v, ‖f j v‖ ≤ 1)
    (j : J) (v : ↥((Q j)ᶜ : Finset (band t j)) → W) :
    ‖residual Q a f A j v‖ ≤ 1 := by
  unfold residual
  split
  · rename_i hj
    rw [norm_prod]
    exact (prod_eq_one fun i _ => (close_band a ha hj i.val).unit _).le
  exact hf j (by assumption) _

include hQ ha in
omit [LinearOrder I] [AddCommGroup W] in
lemma retained_close (j : J) (i : Q j) : Close (retained Q a j i) (ε j) := by
  by_cases hj : j ∈ A
  · exact close_band a ha hj i.val
  have bad : ∀ k, k ∉ Q j := by simp [hQ j hj]
  exact (bad _ i.property).elim

include hQ in
lemma value_eq [Fintype J] [Fintype W] {X : Type*} [AddCommGroup X]
    (x : X ≃+ (I → W)) (z : X) (j : J) :
    punctured (retained Q a j) (residual Q a f A j) (grouped Q x z j) =
      value t A a f (x z) j := by
  rw [grouped_value, punctured, many, residual, value]
  dsimp only
  by_cases hj : j ∈ A
  · rw [ite_eq_left hj, ite_eq_left hj, prod_subtype (band t j) (fun _ => Iff.rfl),
      ← prod_mul_prod_compl (Q j)]
    congr 1
    · exact (prod_subtype (Q j) (fun _ => Iff.rfl) (fun i => a i.val (x z i.val))).symm
    exact (prod_subtype (Q j)ᶜ (fun _ => Iff.rfl) (fun i => a i.val (x z i.val))).symm
  have bad : ∀ k, k ∉ Q j := by simp [hQ j hj]
  let _ : IsEmpty (Q j) := ⟨fun i => bad _ i.property⟩
  rw [ite_eq_right hj, ite_eq_right hj, prod_of_isEmpty, one_mul]
  congr 1
  funext i
  rw [dite_eq_left (show i ∈ (Q j)ᶜ from by simp [hQ j hj])]

end
end PhasePrices.Frame
