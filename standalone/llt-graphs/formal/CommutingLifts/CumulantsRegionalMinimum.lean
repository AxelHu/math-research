module
public import CommutingLifts.CumulantsProducts

/-!
# Simultaneous pair minima on every subtuple with extension of legal words
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Grid
open ColorTable Restrictions Finset Blocks Alternant Polynomial
open scoped Classical
variable {T V C L : Type*} [LinearOrder T] [LinearOrder V] [LinearOrder C] [LinearOrder L]
    [Fintype V] [Fintype C] [Fintype T] (g : Grid V C T) {s n : ℕ} {p : T → Prop}

omit [Fintype T] [Fintype C] [Fintype V] in
theorem legal_level (p : T → Prop) : g.legal (g.onRegion p g.level) :=
  ⟨fun i j => g.canonical.vert i.val j.val,fun i j => g.canonical.horiz i.val j.val⟩

omit [Fintype T] [Fintype C] [Fintype V] in
theorem extend_legal {u : g.Region p → ℕ} (hu : g.legal u) :
    ∃ f : V → ℕ, g.Valid f ∧ g.onRegion p f = u := by
  let f (v : V) := if e : p (g.tag v) then u ⟨v,e⟩ else g.level v
  have h (v : V) (e : p (g.tag v)) : f v = u ⟨v,e⟩ := dite_eq_left e
  have k (v : V) (e : ¬p (g.tag v)) : f v = g.level v := dite_eq_right e
  refine ⟨f,⟨?_,?_⟩,funext fun i => h i.val i.property⟩
  · intro x y a
    have ht : g.tag x = g.tag y := congrArg g.diag a.1
    by_cases e : p (g.tag x)
    · rw [h x e,h y (ht ▸ e)]
      exact hu.1 _ _ a
    rw [k x e,k y (ht ▸ e)]
    exact g.canonical.vert x y a
  · intro x y a
    by_cases e : p (g.tag x)
    · rw [h x e,h y (a.1 ▸ e)]
      exact hu.2 _ _ a
    rw [k x e,k y (a.1 ▸ e)]
    exact g.canonical.horiz x y a

omit [Fintype T] in
theorem regional_minimum (z : Pairs (Subtype p)) :
    IsLeast {k | ∃ u : g.Region p → ℕ, g.legal u ∧ g.localInv u z = k}
      (g.minimum (Blocks.forget z)) := by
  refine ⟨⟨_,g.legal_level p,(g.localInv_eq _ z).trans (g.inv_eq _ _).symm⟩,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨f,hf,rfl⟩ := g.extend_legal hu
  rw [g.localInv_eq]
  exact (g.true_minimum _).2 ⟨f,hf,rfl⟩

omit [Fintype T] in
theorem region_bound [Fintype L] {u : g.Region p → L} (hu : g.legal u)
    (z : Pairs (Subtype p)) : g.minimum (Blocks.forget z) ≤ g.localInv u z := by
  let e := (Fintype.orderIsoFinOfCardEq L rfl).symm
  let w := fun v => (e (u v)).val
  refine (g.regional_minimum z).2 ⟨w,⟨?_,?_⟩,?_⟩
  · exact fun i j h => e.strictMono (hu.1 i j h)
  · exact fun i j h => e.monotone (hu.2 i j h)
  unfold localInv
  simp only [w,← Fin.lt_def,e.lt_iff_lt]

end Grid

end Cumulants

end
end CommutingLifts
