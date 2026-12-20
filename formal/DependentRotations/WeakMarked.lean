import DependentRotations.WeakNormalCompare

/-!
# Adding the word counts to a group extension

The auxiliary coordinate can be any commutative group. We do not equip
it or the resulting extension with any topology.
-/

noncomputable section
namespace DependentRotations.Mixing
open MeasureTheory

variable {G K I α U : Type*} [Group G] [Group K] [Group I] [MeasurableSpace G]
  {μ : Measure G} {d : G → G → ℝ}

/-- Mark an element by its auxiliary coordinate. -/
def CosetData.marked (c : CosetData K I μ d) (A : Type*) [Group A] :
    CosetData (A × K) (A × I) μ d where
  incl := { toFun g := (1, c.incl g), map_one' := by simp, map_mul' := by intros; simp }
  label := { toFun k := (k.1, c.label k.2), map_one' := by simp, map_mul' := by intros; simp }
  lift i := (i.1, c.lift i.2)
  injective _ _ he := c.injective (congrArg Prod.snd he)
  kernel g := by change ((1:A), c.label (c.incl g)) = 1; rw [c.kernel]; rfl
  exact_at k hk := by
    have h₁ : k.1 = 1 := congrArg Prod.fst hk
    have h₂ : c.label k.2 = 1 := congrArg Prod.snd hk
    obtain ⟨g,hg⟩ := c.exact_at _ h₂
    exact ⟨g, Prod.ext h₁.symm hg⟩
  right_inv i := Prod.ext rfl (c.right_inv _)
  lift_one := Prod.ext rfl c.lift_one
  twist k := c.twist k.2
  twist_eq k g := by
    refine Prod.ext ?_ (c.twist_eq k.2 g)
    change 1 = k.1 * 1 * k.1⁻¹
    simp
  twist_mp k := c.twist_mp k.2
  twist_dist k := c.twist_dist k.2

variable {A : Type*} [CommGroup A]

theorem CosetData.marked_polynomial (c : CosetData K I μ d) [Fintype α]
    (v : α → A × K) (J : Subgroup I) [J.FiniteIndex] [IsMulCommutative J] :
    (c.marked A).PolynomialLabels v := by
  let M := (⊤ : Subgroup A).prod J
  haveI : M.FiniteIndex := ⟨by
    rw [show M = _ from rfl, Subgroup.index_prod, Subgroup.index_top, one_mul]
    exact Subgroup.FiniteIndex.index_ne_zero⟩
  haveI : IsMulCommutative M := by
    refine ⟨⟨fun x y => ?_⟩⟩
    apply Subtype.ext
    apply Prod.ext
    · exact mul_comm x.val.1 y.val.1
    · let u : J := ⟨x.val.2,(Subgroup.mem_prod.mp x.property).2⟩
      let v' : J := ⟨y.val.2,(Subgroup.mem_prod.mp y.property).2⟩
      exact congrArg Subtype.val (mul_comm u v')
  exact (c.marked A).polynomial_of_finite_index v M

theorem wordValue_pair (t : α → A) (v : α → K) (w : List α) :
    wordValue (fun a => (t a,v a)) w = (wordValue t w, wordValue v w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (t a, v a) * wordValue (fun a => (t a,v a)) w = _
    rw [ih]
    rfl

end DependentRotations.Mixing
