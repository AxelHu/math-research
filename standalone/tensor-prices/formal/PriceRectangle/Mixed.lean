module

public import PriceParity.Diagonal

/-! A rectangular record contains two copies of each ordinary readout
and one extra station for each whole argument. Taking the mixed part
removes exactly the two unconstrained one-argument phases. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Rectangle

open PhasePrices.Parity Module

universe u

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
  {U X Y Z : Type u} [AddCommGroup U] [Module K U]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z] {L : J → I → K}

abbrev Table (I X : Type*) := (I → X) → (I → X) → UnitAddCircle

def Correction (L : J → I → K) (F : Table I X) : Prop :=
  ∃ (a c : Phase I X) (h : J → X → X → UnitAddCircle), ∀ x y,
    F x y = a x + c y + ∑ j, h j (read L j x) (read L j y)

def Joint (L : J → I → K) (F : Table I X) : Prop :=
  ∃ h : J → X → X → UnitAddCircle, ∀ x y,
    F x y = ∑ j, h j (read L j x) (read L j y)

def mixed (F : Table I X) : Table I X :=
  fun x y => F x y - F x 0 - F 0 y + F 0 0

omit [Nonempty J] in
theorem correction_iff (L : J → I → K) (F : Table I X) :
    Correction L F ↔ Joint L (mixed F) := by
  constructor
  · rintro ⟨a,c,h,he⟩
    refine ⟨fun j u v => h j u v - h j u 0 - h j 0 v + h j 0 0,fun x y => ?_⟩
    simp only [mixed,he,map_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    abel
  · rintro ⟨h,he⟩
    refine ⟨fun x => F x 0,fun y => F 0 y - F 0 0,h,fun x y => ?_⟩
    rw [← he,mixed]
    exact (show ∀ t u v w : UnitAddCircle, t = u + (v - w) + (t - u - v + w)
      from fun t u v w => by abel) (F x y) (F x 0) (F 0 y) (F 0 0)

/-- Joint locality is equivalent to vanishing in the phase quotient on
every routed pair. The converse uses just the two coordinate projections. -/
theorem joint_iff (L : J → I → K) (F : Table I X) :
    Joint L F ↔ ∀ {W : Type u} [AddCommGroup W] [Module K W] (x y : Route L W X),
      cls L (fun w => F (x.val w) (y.val w)) = 0 := by
  constructor
  · rintro ⟨h,he⟩ W _ _ x y
    choose a ha using x.property
    choose b hb using y.property
    refine (QuotientAddGroup.eq_zero_iff _).mpr ⟨fun j t => h j (a j t) (b j t),fun w => ?_⟩
    change F (x.val w) (y.val w) = ∑ j, h j (a j (read L j w)) (b j (read L j w))
    simp only [he,ha,hb]
  · intro h
    let z : Route L (X × X) (X × X) := identity L
    obtain ⟨a,ha⟩ := (QuotientAddGroup.eq_zero_iff _).mp (h (fst z) (snd z))
    refine ⟨fun j s t => a j (s,t),fun x y => ?_⟩
    let w : I → X × X := fun i => (x i,y i)
    have hw (j : J) : read L j w = (read L j x,read L j y) :=
      Prod.ext (read_linear L j (LinearMap.fst K X X) w).symm
        (read_linear L j (LinearMap.snd K X X) w).symm
    have ht := ha w
    change F x y = ∑ j, a j (read L j w) at ht
    simpa only [hw] using ht

def difference (f : Phase I X) : Table I X :=
  fun x y => f (x+y) - f x - f y + f 0

def record (f : Phase I X) (g : Phase I Y) (P Q : X →ₗ[K] Y) (b : I → Y) :
    Table I X :=
  fun x y => f (x+y) - g ((P ∘ x) + (Q ∘ y) + b)

variable {f : Phase I X} {g : Phase I Y} {P Q : X →ₗ[K] Y} {b : I → Y}

omit [Fintype I] in
theorem mixed_record (f : Phase I X) (g : Phase I Y) (P Q : X →ₗ[K] Y) (b : I → Y) :
    mixed (record f g P Q b) = fun x y =>
      difference f x y - difference (translate g b) (P ∘ x) (Q ∘ y) := by
  funext x y
  have h (T : X →ₗ[K] Y) : T ∘ (0 : I → X) = 0 := funext fun _ => map_zero _
  simp only [mixed,record,difference,translate,h,add_zero,zero_add]
  abel

omit [Nonempty J] in
theorem correction_record_iff :
    Correction L (record f g P Q b) ↔
      Joint L (fun x y => difference f x y - difference (translate g b) (P ∘ x) (Q ∘ y)) := by
  rw [correction_iff,mixed_record]

theorem cls_difference (f : Phase I X) (x y : Route L U X) :
    cls L (fun w => difference f (x.val w) (y.val w)) = polar f x y := by
  have he : (fun w => difference f (x.val w) (y.val w)) =
      ((f ∘ (x+y).val - f ∘ x.val) - f ∘ y.val) + fun _ => f 0 := rfl
  have hc : cls L (fun _ : I → U => f 0) = 0 := val_const (identity L) (f 0)
  rw [he,map_add,map_sub,map_sub,hc,add_zero]
  rfl

/-- The universal route equation, with no restriction to disjoint
arguments or to a particular source alphabet. -/
def Independent (L : J → I → K) (f : Phase I X) (g : Phase I Y)
    (P Q : X →ₗ[K] Y) : Prop :=
  ∀ {W : Type u} [AddCommGroup W] [Module K W] (x y : Route L W X),
    polar f x y = polar g (post P x) (post Q y)

theorem correction_iff_independent :
    Correction L (record f g P Q b) ↔ Independent L f (translate g b) P Q := by
  rw [correction_record_iff,joint_iff]
  have he {W : Type u} [AddCommGroup W] [Module K W] (x y : Route L W X) :
      cls L (fun w => difference f (x.val w) (y.val w) -
        difference (translate g b) (P ∘ x.val w) (Q ∘ y.val w)) =
      polar f x y - polar (translate g b) (post P x) (post Q y) := by
    change cls L ((fun w => difference f (x.val w) (y.val w)) -
      (fun w => difference (translate g b) ((post P x).val w) ((post Q y).val w))) = _
    rw [map_sub,cls_difference,cls_difference]
  constructor
  · intro h W _ _ x y
    exact sub_eq_zero.mp ((he x y).symm.trans (h x y))
  · intro h W _ _ x y
    exact (he x y).trans (sub_eq_zero.mpr (h x y))

end PhasePrices.Rectangle
