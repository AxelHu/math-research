module

public import PriceRectangle.Raw

/-! The two whole-word stations are not required to start with
permutation supports. The paired readouts force any two relations
with no empty rows or columns to be graphs of bijections. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Rectangle

open PhasePrices.Parity Module

universe u

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
  {U X Y Z : Type u} [AddCommGroup U] [Module K U]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z] {L : J → I → K}

omit [Fintype J] [Nonempty J] in
theorem Normalized.separates (n : Normalized L) {x y : I → X}
    (h : ∀ j, read L j x = read L j y) : x = y := by
  funext i
  obtain ⟨j,hj,hk⟩ := n.coordinates i
  simpa only [read_coordinate hj hk] using h j

/-- A relation with nonempty forward and backward fibers. -/
structure Total {A B : Type*} (u : A → B → Prop) : Prop where
  forward : ∀ a, ∃ b, u a b
  backward : ∀ b, ∃ a, u a b

theorem Total.graph {A B : Type*} {u : A → B → Prop} (hu : Total u)
    (h : ∀ a b x y, u a x → u b y → (a = b ↔ x = y)) :
    ∃ e : A ≃ B, ∀ a x, u a x ↔ e a = x := by
  choose e he using hu.forward
  have hi : Function.Injective e := fun a b => (h a b _ _ (he a) (he b)).mpr
  have hs : Function.Surjective e := by
    intro x
    obtain ⟨a,ha⟩ := hu.backward x
    exact ⟨a,(h a a _ _ (he a) ha).mp rfl⟩
  exact ⟨Equiv.ofBijective e ⟨hi,hs⟩,fun a x =>
    ⟨fun ha => (h a a _ _ (he a) ha).mp rfl,fun hx => hx ▸ he a⟩⟩

omit [Fintype J] [Nonempty J] in
theorem forced_graphs (n : Normalized L) (s : J → (X × X) ≃ (Y × Y))
    {u v : (I → X) → (I → Y) → Prop} (hu : Total u) (hv : Total v)
    (h : ∀ x y a b, u x a → v y b → ∀ j,
      s j (read L j x,read L j y) = (read L j a,read L j b)) :
    ∃ P Q : (I → X) ≃ (I → Y),
      (∀ x a, u x a ↔ P x = a) ∧ (∀ y b, v y b ↔ Q y = b) := by
  have he (x y a b w z c d) (hxa : u x a) (hyb : v y b) (hwc : u w c) (hzd : v z d) :
      (x = w ∧ y = z) ↔ (a = c ∧ b = d) := by
    constructor
    · rintro ⟨rfl,rfl⟩
      have ht (j) := (h x y a b hxa hyb j).symm.trans (h x y c d hwc hzd j)
      exact ⟨n.separates (fun j => congrArg Prod.fst (ht j)),
        n.separates (fun j => congrArg Prod.snd (ht j))⟩
    · rintro ⟨rfl,rfl⟩
      have ht (j) := (s j).injective ((h x y a b hxa hyb j).trans (h w z a b hwc hzd j).symm)
      exact ⟨n.separates (fun j => congrArg Prod.fst (ht j)),
        n.separates (fun j => congrArg Prod.snd (ht j))⟩
  obtain ⟨a,ha⟩ := hu.forward 0
  obtain ⟨b,hb⟩ := hv.forward 0
  obtain ⟨P,hP⟩ := hu.graph (fun x w c d hc hd => by
    simpa using he x 0 c b w 0 d b hc hb hd hb)
  obtain ⟨Q,hQ⟩ := hv.graph (fun y z c d hc hd => by
    simpa using he 0 y a c 0 z a d ha hc ha hd)
  exact ⟨P,Q,hP,hQ⟩

/-- The two whole-word phases may depend on both indices of a
nonzero entry. A coefficient condition is imposed only on its support. -/
def Supported (L : J → I → K) (f : Phase I X) (g : Phase I Y) : Prop :=
  ∃ (u v : (I → X) → (I → Y) → Prop) (s : J → (X × X) ≃ (Y × Y))
    (a c : (I → X) → (I → Y) → UnitAddCircle) (h : J → X → X → UnitAddCircle),
    Total u ∧ Total v ∧ ∀ x y z w, u x z → v y w →
      (∀ j, s j (read L j x,read L j y) = (read L j z,read L j w)) ∧
      f (x+y) - g (z+w) = a x z + c y w + ∑ j, h j (read L j x) (read L j y)

variable {f : Phase I X} {g : Phase I Y}

omit [Nonempty J] in
theorem supported_iff_raw (n : Normalized L) : Supported L f g ↔ RawRecord L f g := by
  constructor
  · rintro ⟨u,v,s,a,c,h,hu,hv,e⟩
    obtain ⟨P,Q,hP,hQ⟩ := forced_graphs n s hu hv
      (fun x y z w hx hy => (e x y z w hx hy).1)
    have ht (x y) := e x y (P x) (Q y) ((hP _ _).mpr rfl) ((hQ _ _).mpr rfl)
    exact ⟨P,Q,s,fun j x y => (ht x y).1 j,fun x => a x (P x),fun y => c y (Q y),
      h,fun x y => (ht x y).2⟩
  · rintro ⟨P,Q,s,hs,a,c,h,he⟩
    refine ⟨fun x z => P x = z,fun y w => Q y = w,s,fun x _ => a x,fun y _ => c y,h,
      ⟨fun x => ⟨P x,rfl⟩,P.surjective⟩,⟨fun y => ⟨Q y,rfl⟩,Q.surjective⟩,?_⟩
    rintro x y _ _ rfl rfl
    exact ⟨fun j => hs j x y,he x y⟩

theorem supported_iff_bilateral (n : Normalized L) :
    Supported L f g ↔
      ∃ (Q : X ≃ₗ[K] Y) (b : I → Y) (A : End K X),
        Bilateral L f (affine g Q.toLinearMap b) A :=
  (supported_iff_raw n).trans (raw_record_iff_bilateral n)

end PhasePrices.Rectangle
