import CompactOrbit.Transfer

/-!
# Coincidence of projected maps

Readings record the full function. On invariant planes, equality is equivalent
to annihilating the orbit span of the differences of the values.
-/

noncomputable section

namespace CompactOrbit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : Subgroup (E ≃ₗ[ℝ] E)}

def OrthogonalAction (G : Subgroup (E ≃ₗ[ℝ] E)) : Prop :=
  ∀ g ∈ G, ∀ x y, inner ℝ (g x) (g y) = inner ℝ x y

theorem Stable.orthogonal {Q : Submodule ℝ E} (hQ : Stable G Q) (ho : OrthogonalAction G) :
    Stable G Qᗮ := by
  intro g hg x hx
  rw [Submodule.mem_orthogonal]
  intro y hy
  have hgy : g.symm y ∈ Q := hQ _ (G.inv_mem hg) y hy
  have he := ho g hg (g.symm y) x
  rw [g.apply_symm_apply] at he
  exact he.trans ((Q.mem_orthogonal x).mp hx _ hgy)

def differenceSpace (f g : E → E) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range (fun x => f x - g x))

def acceptance (G : Subgroup (E ≃ₗ[ℝ] E)) (f g : E → E) : Submodule ℝ E :=
  (hull G (differenceSpace f g))ᗮ

theorem stable_acceptance (ho : OrthogonalAction G) (f g : E → E) :
    Stable G (acceptance G f g) := stable_hull.orthogonal ho

variable [FiniteDimensional ℝ E]

def reading (Q : Submodule ℝ E) (f : E → E) : E → E :=
  Q.starProjection ∘ f

theorem reading_eq_iff {Q : Submodule ℝ E} (f g : E → E) :
    reading Q f = reading Q g ↔ differenceSpace f g ≤ Qᗮ := by
  rw [differenceSpace, Submodule.span_le]
  constructor
  · intro he z hz
    obtain ⟨x, rfl⟩ := hz
    change f x - g x ∈ Qᗮ
    rw [← Submodule.starProjection_apply_eq_zero_iff, map_sub, sub_eq_zero]
    exact congrFun he x
  · intro h
    funext x
    have hx : f x - g x ∈ Qᗮ := h ⟨x, rfl⟩
    rw [← Submodule.starProjection_apply_eq_zero_iff, map_sub, sub_eq_zero] at hx
    exact hx

theorem acceptance_iff (ho : OrthogonalAction G) {Q : Submodule ℝ E}
    (hQ : Stable G Q) (f g : E → E) :
    Q ≤ acceptance G f g ↔ reading Q f = reading Q g := by
  rw [acceptance, Submodule.le_orthogonal_iff_le_orthogonal, reading_eq_iff]
  exact ⟨fun h => le_hull.trans h, fun h => hull_le h (hQ.orthogonal ho)⟩

end CompactOrbit
