import PenultimateEven.Center

/-! From the original exchange family to a single universal center
with a 2-regular graph on its neighbors. -/

open Finset PlaneDiagonals LineArrangementCutoff

namespace PenultimateEven

def totalValue (e a : ℕ) : ℤ :=
  (e : ℤ) * (e - (1 : ℤ)) - (a : ℤ) * (a + (3 : ℤ))

theorem balance_four (a h j : ℕ) :
    balance (2*h+4) (a+h+4) (totalValue (a+h+4) a) j =
      ((h : ℤ) - j + 1) * ((h : ℤ) - j + 4) := by
  unfold balance totalValue
  push_cast
  ring

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {a : ι → ℕ} {P : Graph ι → Prop} {g z : Graph ι}
variable {h t : ℕ} {H : Finset ι}

def Saturated (a : ι → ℕ) (P : Graph ι → Prop) (h : ℕ) : Prop :=
  ∃ g i, P g ∧ a i = 0 ∧ (g i).card = h+2

theorem reduce_four (R : Rules (2*h+4) a P) (T : Total a P (totalValue (Fintype.card ι) t))
    (he : Fintype.card ι = t+h+4) (C : Clique a P H) (hh : H.card = h)
    (Z : Best P H z) (no : ¬Saturated a P h) :
    Four (shifted a H z) (fiber P H z) := by
  have hd : 2*h+4 = 2*H.card + 4 := by rw [hh]
  have hs : balance (2*h+4) (Fintype.card ι) (totalValue (Fintype.card ι) t)
      H.card = (4 : ℤ) := by
    rw [hh,he,balance_four]
    ring
  have lower {u} (hu : fiber P H z u) (i : Outside H) : 3 ≤ (u i).card := by
    obtain ⟨x,F,rfl⟩ := hu
    have hc := card_induced H x i
    have hl := card_le_card (inter_subset_right (s₁ := x i.val) (s₂ := H))
    have base := R.lower F.mem i.val
    have hp := R.positive F.mem i.val
    by_contra hn
    exact no ⟨x,i.val,F.mem,by omega,by omega⟩
  refine ⟨?_,Z.total R T C hd hs,lower⟩
  refine ⟨⟨induced H z,z,⟨Z.mem,fun _ _ => rfl⟩,rfl⟩,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨x,F,rfl⟩ i hi
    exact R.loopless F.mem _ (mem_induced.mp hi)
  · rintro _ ⟨x,F,rfl⟩ i j hi
    exact mem_induced.mpr (R.symm F.mem _ _ (mem_induced.mp hi))
  · intro u hu i
    have := lower hu i
    omega
  · rintro _ ⟨x,F,rfl⟩ i hi
    have hb : (4 : ℤ) ≤ degree (shifted a H z) (induced H x) i := by
      by_contra! hb
      exact (ne_of_gt hi) (F.low Z R hd i hb).1
    unfold degree at hb
    omega
  rintro _ i j ⟨x,F,rfl⟩ _ hij hn A hA
  obtain ⟨y,v,hy,ex⟩ := F.move Z R hd hij hn (by omega)
  refine ⟨_,v,⟨y,hy,rfl⟩,?_,ex⟩
  intro hv
  have hp := card_pos.mpr ⟨v,mem_inter.mpr ⟨ex.remove,hv⟩⟩
  have := lower (u := induced H x) ⟨x,F,rfl⟩ i
  omega

def Star (P : Graph ι → Prop) (h : ℕ) : Prop :=
  ∃ H : Finset ι, H.card = h ∧ ∃ g, P g ∧
    (∀ i ∈ H, ∀ j, j ≠ i → j ∈ g i) ∧
    ∃ v : Outside H, (∀ j, j ≠ v → j ∈ induced H g v) ∧
      Cycles (induced {v} (induced H g))

theorem saturation_or_star (R : Rules (2*h+4) a P)
    (T : Total a P (totalValue (Fintype.card ι) t))
    (he : Fintype.card ι = t+h+4) (ht : 2 ≤ t) :
    Saturated a P h ∨ ((∀ i, a i = 0) ∧ Star P h) := by
  by_cases hp : Saturated a P h
  · exact Or.inl hp
  have pos : ∀ j < h, 0 < balance (2*h+4) (Fintype.card ι)
      (totalValue (Fintype.card ι) t) j := by
    intro j hj
    rw [he,balance_four]
    exact mul_pos (by omega) (by omega)
  obtain ⟨H,hh,C⟩ := R.clique T h pos
  obtain ⟨z,Z⟩ := C.choose
  have four := reduce_four R T he C hh Z hp
  have ho := card_outside H
  obtain ⟨zero,_,v,⟨g,F,rfl⟩,universal,cycles⟩ := four.star (by omega)
  have restore (i : Outside H) : a i.val = 0 ∧ H ⊆ g i.val := by
    have hz := zero i
    rw [shifted,← F.cross Z R] at hz
    have eq : g i.val ∩ H = H :=
      eq_of_subset_of_card_le inter_subset_right (by omega)
    exact ⟨by omega, inter_eq_right.mp eq⟩
  refine Or.inr ⟨?_,H,hh,g,F.mem,?_,v,universal,cycles⟩
  · intro i
    by_cases hi : i ∈ H
    · exact C.1 i hi
    exact (restore ⟨i,hi⟩).1
  intro i hi j hj
  by_cases hm : j ∈ H
  · exact (F.best Z).full i hi j hm hj.symm
  exact R.symm F.mem _ _ ((restore ⟨j,hm⟩).2 hi)

end PenultimateEven
