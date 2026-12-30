import PrimeObstruction.SymRows

/-!
# The common filtration by rank

At each rank r the source subgroup consists of words invisible in
all smaller configurations. Its image in a rank-r projection p is
contained in the image of the kernel of every other configuration
of rank at most r, up to a relabelling. We prove this by factoring
through a two-letter merger in a quotient of the *source* group.
-/

noncomputable section
namespace PrimeObstruction.Symmetric

open Finset Subgroup

variable {A X Y Z : Type*}

def Refines (p : A → Y) (q : A → Z) : Prop := ∀ i j, p i = p j → q i = q j

lemma Refines.factor {p : A → Y} {q : A → Z} (h : Refines p q) (defaultValue : Y → Z) :
    ∃ f : Y → Z, q = f ∘ p := by
  classical
  have hh (y : Y) : ∃ z : Z, ∀ a, p a = y → q a = z := by
    by_cases hy : ∃ a, p a = y
    · obtain ⟨a, rfl⟩ := hy
      exact ⟨q a, fun i => h i a⟩
    · exact ⟨defaultValue y, fun i hi => (hy ⟨i, hi⟩).elim⟩
  choose f hf using hh
  exact ⟨f, funext fun i => hf (p i) i rfl⟩

lemma Refines.project {p q : A → Y} (h : Refines p q) {v w : FreeGroup A}
    (he : FreeGroup.map p v = FreeGroup.map p w) : FreeGroup.map q v = FreeGroup.map q w := by
  obtain ⟨f, rfl⟩ := h.factor id
  rw [← FreeGroup.map.comp, ← FreeGroup.map.comp, he]

def kernel (p : A → Y) := (FreeGroup.map p).ker

instance kernel_normal (p : A → Y) : (kernel p).Normal :=
  inferInstanceAs (FreeGroup.map p).ker.Normal

lemma kernel_le (p : A → Y) {B : Subgroup (FreeGroup A)} [B.Normal]
    (h : ∀ i j, p i = p j → (FreeGroup.of i)⁻¹ * FreeGroup.of j ∈ B) :
    kernel p ≤ B := by
  let q := QuotientGroup.mk' B
  have hf : Refines p (fun i => q (FreeGroup.of i)) :=
    fun i j e => QuotientGroup.eq.mpr (h i j e)
  obtain ⟨f, hq⟩ := hf.factor (fun _ => 1)
  have he : q = (FreeGroup.lift f).comp (FreeGroup.map p) := by
    apply FreeGroup.ext_hom
    intro i
    simpa only [MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of] using
      congrFun hq i
  intro w hw
  change FreeGroup.map p w = 1 at hw
  rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply]
  change q w = 1
  rw [he, MonoidHom.comp_apply, hw, map_one]

variable [Fintype A] [DecidableEq Y]

def rank (p : A → Y) := (univ.image p).card

lemma Refines.compare {p q : A → Y} (h : Refines p q) :
    rank q ≤ rank p ∧ (rank p ≤ rank q → Refines q p) := by
  obtain ⟨f, rfl⟩ := h.factor id
  unfold rank
  rw [← image_image]
  refine ⟨card_image_le, fun he i j e => ?_⟩
  exact (card_image_iff.mp (le_antisymm card_image_le he)) (mem_image_of_mem _ (mem_univ i))
    (mem_image_of_mem _ (mem_univ j)) e

lemma merge {p q : A → Y} (h : ¬ Refines q p) :
    ∃ f : Y → Y, rank (f ∘ p) < rank p ∧ kernel (f ∘ p) ≤ kernel q ⊔ kernel p := by
  unfold Refines at h
  push Not at h
  obtain ⟨x, y, hxy, hne⟩ := h
  let f (z : Y) := if z = p y then p x else z
  have he : f (p x) = f (p y) := by simp [f]
  have href : Refines p (f ∘ p) := fun _ _ e => congrArg f e
  refine ⟨f, lt_of_not_ge (fun hh => hne (href.compare.2 hh x y he)), ?_⟩
  let B := kernel q ⊔ kernel p
  let v (i : A) := QuotientGroup.mk' B (FreeGroup.of i)
  have hp (i j : A) (e : p i = p j) : v i = v j := by
    apply QuotientGroup.eq.mpr
    apply le_sup_right (a := kernel q) (b := kernel p)
    change FreeGroup.map p _ = 1
    rw [map_mul, map_inv, FreeGroup.map.of, FreeGroup.map.of, e, inv_mul_cancel]
  have hv : v x = v y := by
    apply QuotientGroup.eq.mpr
    apply le_sup_left (a := kernel q) (b := kernel p)
    change FreeGroup.map q _ = 1
    rw [map_mul, map_inv, FreeGroup.map.of, FreeGroup.map.of, hxy, inv_mul_cancel]
  apply kernel_le
  intro i j hij
  apply QuotientGroup.eq.mp
  change v i = v j
  change f (p i) = f (p j) at hij
  by_cases hi : p i = p y <;> by_cases hj : p j = p y
  · exact (hp i y hi).trans (hp j y hj).symm
  · simp only [f, if_pos hi, if_neg hj] at hij
    exact (hp i y hi).trans (hv.symm.trans (hp x j hij))
  · simp only [f, if_pos hj, if_neg hi] at hij
    exact (hp i x hij).trans (hv.trans (hp j y hj).symm)
  · exact hp i j (by simpa only [f, if_neg hi, if_neg hj] using hij)

variable (X Y : Type*) [Fintype X] [Fintype Y] [DecidableEq Y]

def lower (r : ℕ) : Subgroup (FreeGroup (X ⊕ Y)) :=
  ⨅ p : X ⊕ Y → Y, ⨅ (_ : Good p ∧ rank p < r), kernel p

instance lower_normal (r : ℕ) : (lower X Y r).Normal :=
  normal_iInf_normal fun _ => normal_iInf_normal fun _ => inferInstance

variable {X Y}

lemma lower_le {p q : X ⊕ Y → Y} (hp : Good p) (h : ¬ Refines q p) :
    lower X Y (rank p) ≤ kernel q ⊔ kernel p := by
  obtain ⟨f, hf, hle⟩ := merge h
  exact iInf_le_of_le (f ∘ p) (iInf_le_of_le ⟨hp.map f, hf⟩ hle)

end PrimeObstruction.Symmetric
