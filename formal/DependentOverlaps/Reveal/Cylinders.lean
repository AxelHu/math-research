import DependentOverlaps.Reveal.Average

/-!
Finite cylinders obtained by keeping the coordinates outside a set fixed.
No positivity assumption on the ambient law is needed.
-/

noncomputable section
namespace DependentOverlaps.Reveal
open Finset

variable {ι α : Type*} {s e : Finset (ι → α)} {t u : Finset ι} {x y z : ι → α}

def Agrees (t : Finset ι) (x y : ι → α) : Prop := ∀ i ∉ t, x i = y i

theorem Agrees.refl (t : Finset ι) (x : ι → α) : Agrees t x x :=
  fun _ _ => rfl

theorem Agrees.symm (h : Agrees t x y) : Agrees t y x :=
  fun i hi => (h i hi).symm

theorem Agrees.trans (h : Agrees t x y) (h' : Agrees t y z) : Agrees t x z :=
  fun i hi => (h i hi).trans (h' i hi)

theorem Agrees.mono (h : Agrees t x y) (htu : t ⊆ u) : Agrees u x y :=
  fun i hi => h i (fun h' => hi (htu h'))

def fiber (s : Finset (ι → α)) (t : Finset ι) (x : ι → α) : Finset (ι → α) := by
  classical
  exact s.filter fun y => Agrees t y x

theorem mem_fiber : y ∈ fiber s t x ↔ y ∈ s ∧ Agrees t y x := by
  classical
  exact mem_filter

theorem self_fiber (t : Finset ι) (hx : x ∈ s) : x ∈ fiber s t x :=
  mem_fiber.mpr ⟨hx, Agrees.refl _ _⟩

theorem fiber_eq (s : Finset (ι → α)) (h : Agrees t x y) :
    fiber s t x = fiber s t y := by
  ext z
  rw [mem_fiber, mem_fiber]
  exact and_congr_right fun _ => ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩

theorem fiber_empty [DecidableEq (ι → α)] (hx : x ∈ s) :
    fiber s ∅ x = {x} := by
  ext y
  rw [mem_fiber, mem_singleton]
  exact ⟨fun h => funext fun i => h.2 i (notMem_empty _),
    fun he => he.symm ▸ ⟨hx, Agrees.refl _ _⟩⟩

theorem fiber_card [Fintype α] (s : Finset (ι → α)) (t : Finset ι) (x : ι → α) :
    (fiber s t x).card ≤ Fintype.card α ^ t.card := by
  classical
  have h : (fiber s t x).card ≤ (univ : Finset (↥t → α)).card := by
    refine card_le_card_of_injOn (fun y (i : ↥t) => y i) (fun _ _ => mem_univ _) ?_
    intro y hy z hz he
    have h' := (mem_fiber.mp hy).2.trans (mem_fiber.mp hz).2.symm
    funext i
    by_cases hi : i ∈ t
    · exact congrFun he ⟨i,hi⟩
    exact h' i hi
  simpa only [card_univ, Fintype.card_fun, Fintype.card_coe] using h

theorem fiber_swap (s e : Finset (ι → α)) (t : Finset ι)
    (F : (ι → α) → (ι → α) → ℝ) :
    (∑ x ∈ s, ∑ y ∈ fiber e t x, F x y) =
      ∑ y ∈ e, ∑ x ∈ fiber s t y, F x y := by
  classical
  simp only [fiber, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  exact if_congr ⟨Agrees.symm, Agrees.symm⟩ rfl rfl

variable [DecidableEq ι] [DecidableEq α] {i : ι}

theorem fiber_update (s : Finset (ι → α)) (x : ι → α) (hi : i ∈ t) (b : α) :
    (fiber s t x).filter (fun y => y i = b) = fiber s (t.erase i) (Function.update x i b) := by
  ext y
  rw [mem_filter, mem_fiber, mem_fiber]
  constructor
  · rintro ⟨⟨hy,ha⟩,hb⟩
    refine ⟨hy, fun j hj => ?_⟩
    by_cases hji : j = i
    · subst j
      simpa using hb
    rw [Function.update_of_ne hji]
    exact ha j fun h' => hj (mem_erase.mpr ⟨hji,h'⟩)
  · rintro ⟨hy,ha⟩
    refine ⟨⟨hy, fun j hj => ?_⟩, ?_⟩
    · have hji : j ≠ i := fun h => hj (h.symm ▸ hi)
      rw [← Function.update_of_ne hji b x]
      exact ha j fun h => hj (mem_of_mem_erase h)
    simpa using ha i (notMem_erase _ _)

theorem fiber_erase (s : Finset (ι → α)) (x : ι → α) (hi : i ∈ t) :
    (fiber s t x).filter (fun y => y i = x i) = fiber s (t.erase i) x := by
  rw [fiber_update s x hi, Function.update_eq_self]

end DependentOverlaps.Reveal
