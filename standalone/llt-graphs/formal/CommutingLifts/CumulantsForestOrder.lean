module
public import CommutingLifts.CumulantsShiftCube

/-!
# Existence of a forest order for every multiset of admissible increases
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Grid
open ColorTable Restrictions Setting Cube Cube.Vertex
open scoped Classical

variable {V C T L K : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] [LinearOrder L] [Fintype L]
    {g : Grid V C T} {s n : ℕ}

namespace Plan
open Equiv

/-- The first directions are a spanning forest in contraction order. -/
inductive Ordered : {s n : ℕ} → (T → Clr s) → (Fin n → Pairs T) → Prop where
  | stop {s n : ℕ} {c : T → Clr s} {a : Fin n → Pairs T}
      (h : ∀ i, c (a i).val.1 = c (a i).val.2) : Ordered c a
  | next {s n : ℕ} {c : T → Clr (s+1)} {a : Fin (n+1) → Pairs T}
      (H : Fusion (c (a 0).val.1) (c (a 0).val.2))
      (h : Ordered (H.q ∘ c) (fun i => a i.succ)) : Ordered c a

def keepFirst (e : Perm (Fin n)) : Perm (Fin (n+1)) where
  toFun := Fin.cons 0 (fun i => (e i).succ)
  invFun := Fin.cons 0 (fun i => (e.symm i).succ)
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

omit [Fintype T] in
theorem order_exists (c : T → Clr s) (a : Fin n → Pairs T) :
    ∃ σ : Perm (Fin n), Ordered c (a ∘ σ) := by
  induction n generalizing s with
  | zero => exact ⟨1,.stop fun i => Fin.elim0 i⟩
  | succ n ih =>
    by_cases h : ∀ i, c (a i).val.1 = c (a i).val.2
    · exact ⟨1,.stop h⟩
    push Not at h
    obtain ⟨i,hi⟩ := h
    cases s with
    | zero =>
      have hs : Subsingleton (Clr 0) := ⟨by
        intro x y
        cases x <;> cases y <;> first | rfl | exact Fin.elim0 ‹Fin 0›⟩
      exact (hi (hs.elim _ _)).elim
    | succ s =>
      let f : Perm (Fin (n+1)) := Equiv.swap 0 i
      have he : c (a (f 0)).val.1 ≠ c (a (f 0)).val.2 := by simpa [f] using hi
      obtain ⟨H⟩ := Fusion.available he
      obtain ⟨σ,hσ⟩ := ih (H.q ∘ c) (fun j => a (f j.succ))
      refine ⟨(keepFirst σ).trans f,.next H ?_⟩
      simpa only [Function.comp_def,Equiv.trans_apply,keepFirst,Equiv.coe_fn_mk,Fin.cons_succ]
        using hσ

omit [Fintype T] in
theorem terminal_exists (P : g.Plan s n) (h : Ordered P.c P.pair) :
    ∃ t m, ∃ Z : g.Plan t m, P.Contracts Z := by
  induction n generalizing s with
  | zero =>
    exact ⟨_,_,P,.stop (fun i => Fin.elim0 i)⟩
  | succ n ih =>
    cases h with
    | stop h => exact ⟨_,_,P,.stop h⟩
    | next H h =>
      obtain ⟨t,m,Z,hZ⟩ := ih (P.shrink H) h
      exact ⟨t,m,Z,.step H hZ⟩

def Admits (D : g.Setting s) (a : Fin n → Pairs T) :=
  ∀ t, D.b t + ∑ i, (if t = a i then 1 else 0) ≤ g.minimum t

omit [Fintype T] in
theorem family (D : g.Setting s) (a : Fin n → Pairs T) (h : Admits D a) :
    ∃ σ : Perm (Fin n), ∃ h' : Admits D (a ∘ σ),
    ∃ t m, ∃ Z : g.Plan t m, (make D (a ∘ σ) h').Contracts Z := by
  obtain ⟨σ,hσ⟩ := order_exists D.c a
  have he : Admits D (a ∘ σ) := by
    intro u
    have hsum : (∑ i, if u = (a ∘ σ) i then 1 else 0 : ℕ) = ∑ i, if u = a i then 1 else 0 :=
      Fintype.sum_equiv σ _ _ (fun _ => rfl)
    rw [hsum]
    exact h u
  exact ⟨σ,he,terminal_exists _ hσ⟩

end Plan
end Grid

end Cumulants

end
end CommutingLifts
