import PlaneDiagonals.Centers

/-! The maximizing clique can be prescribed. Every extension with the
right outside graph is in the family. -/
open Finset LineArrangementCutoff

namespace PlaneDiagonals

variable {ι : Type*} [DecidableEq ι]

def UnionStars (s : ℕ) (B : Finset ι) (g : Graph ι) : Prop :=
  (∀ i, i ∉ g i) ∧ (∀ i j, i ∈ g j → j ∈ g i) ∧
    (∀ c ∈ B, Center g c) ∧ (∀ i ∉ B, (g i).card + 2 = B.card + s)

def Joined (H : Finset ι) (g : Graph ι) := ∀ c ∈ H, Center g c

variable {D h s : ℕ} {a : ι → ℕ} {P : Graph ι → Prop} {g y z : Graph ι} {H : Finset ι}

omit [DecidableEq ι] in
theorem full_at (J : Joined H g) : Full H g :=
  fun i _ j hj h => J j hj i h

theorem recover (l : ∀ i, i ∉ g i) (l' : ∀ i, i ∉ y i)
    (S : ∀ i j, i ∈ g j → j ∈ g i) (S' : ∀ i j, i ∈ y j → j ∈ y i)
    (J : Joined H g) (J' : Joined H y) (e : induced H g = induced H y) : g = y := by
  funext i
  ext j
  by_cases hij : i = j
  · subst j
    simp [l, l']
  by_cases hi : i ∈ H
  · exact iff_of_true (S _ _ (J i hi j (Ne.symm hij))) (S' _ _ (J' i hi j (Ne.symm hij)))
  by_cases hj : j ∈ H
  · exact iff_of_true (J j hj i hij) (J' j hj i hij)
  have he := congrFun e ⟨i, hi⟩
  have hh : (⟨j, hj⟩ : Outside H) ∈ induced H g ⟨i, hi⟩ ↔
      (⟨j, hj⟩ : Outside H) ∈ induced H y ⟨i, hi⟩ := by rw [he]
  simpa only [mem_induced] using hh

theorem shifted_zero (h : ∀ i, shifted a H z i = 0) (i : Outside H) :
    a i.val = 0 ∧ H ⊆ z i.val := by
  have h0 := h i
  unfold shifted at h0
  have he : z i.val ∩ H = H :=
    eq_of_subset_of_card_le inter_subset_right (by omega)
  exact ⟨by omega, inter_eq_right.mp he⟩

theorem Frozen.joined (F : Frozen P H z g) (Z : Best P H z) (R : Rules D a P)
    (h : ∀ i, shifted a H z i = 0) : Joined H g := by
  intro c hc i hi
  by_cases hm : i ∈ H
  · exact (F.best Z).full _ hm _ hc hi
  have hu := (shifted_zero h ⟨i, hm⟩).2 hc
  have hh := R.symm Z.mem _ _ hu
  rw [← F.same c hc] at hh
  exact R.symm F.mem _ _ hh

theorem outside_shape {B : Finset ι} {c : Outside H} (hn : B = insert c.val H)
    (X : UnionStars s B g) : Shape s (induced H g) c := by
  subst B
  obtain ⟨hl, symm, J, hd⟩ := X
  refine ⟨fun i he => hl i.val (mem_induced.mp he),
    fun _ _ he => mem_induced.mpr (symm _ _ (mem_induced.mp he)), ?_, ?_⟩
  · intro i hi
    exact mem_induced.mpr (J _ (mem_insert_self _ _) _ fun h => hi (Subtype.ext h))
  intro i hi
  have hn : i.val ∉ insert c.val H :=
    fun h => (mem_insert.mp h).elim (fun he => hi (Subtype.ext he)) i.property
  have hx := hd i.val hn
  have he : H ⊆ g i.val := fun j hj =>
    J j (mem_insert_of_mem hj) i.val (ne_of_mem_of_not_mem hj i.property).symm
  have hc := card_induced H g i
  rw [inter_eq_right.mpr he] at hc
  rw [card_insert_of_notMem c.property] at hx
  omega

variable [Fintype ι] {S : ℤ}

structure Top (a : ι → ℕ) (P : Graph ι → Prop) (h s : ℕ) (S : ℤ) : Prop where
  rules : Rules (2 * h + s) a P
  total : Total a P S
  size : Size s (Fintype.card ι - h)
  budget : balance (2 * h + s) (Fintype.card ι) S h = s

theorem Top.support (T : Top a P h s S) (C : Clique a P H) (hh : H.card = h) :
    (∀ i, a i = 0) ∧
    (∀ c : Outside H, Clique a P (insert c.val H)) ∧
    (∀ (c : Outside H) g, UnionStars s (insert c.val H) g → P g) := by
  subst h
  have hsize : Size s (Fintype.card (Outside H)) := by
    have hx := card_outside H
    rw [show Fintype.card (Outside H) = Fintype.card ι - H.card by omega]
    exact T.size
  obtain ⟨z, Z⟩ := C.choose
  have hs : s ≤ 3 := by rcases hsize with hn | ⟨hn, _⟩ <;> omega
  have R := T.rules
  obtain ⟨h0, h2⟩ := (Z.reduce R rfl hs).support (Z.total R T.total C rfl T.budget) hsize
  have hz (i : ι) : a i = 0 := by
    by_cases hi : i ∈ H
    · exact C.1 _ hi
    exact (shifted_zero h0 ⟨i, hi⟩).1
  refine ⟨hz, ?_, ?_⟩
  · intro c
    exact C.extend Z.mem Z.full (R.symm Z.mem) (hz _) (shifted_zero h0 c).2
  · intro c x hx
    obtain ⟨y, F, he⟩ := h2 (induced H x) c (outside_shape rfl hx)
    have hj : Joined H x := fun j hj => hx.2.2.1 _ (mem_insert_of_mem hj)
    have heq := recover (R.loopless F.mem) hx.1 (R.symm F.mem) hx.2.1 (F.joined Z R h0) hj he
    exact heq ▸ F.mem

end PlaneDiagonals
