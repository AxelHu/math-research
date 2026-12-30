module

public import PriceAttain.Basic

/-! Equal orders from a rectangular test, valid also in characteristic two. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Attain

open PhasePrices.Polar PhasePrices.Witt.Path Finset
open scoped Classical

variable {G H T : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup T]
variable {I : Type*} [Fintype I] {L : I → G →+ H} {f : G → UnitAddCircle} {r n d : ℕ}

theorem rectangle (x : Fin r → G) (hx : ∀ i, ∃ j, L i (x j) = 0)
    (hf : dd r f x ≠ 0) : ¬ Joint L r f := by
  intro hl
  let z : Fin r → Table ℤ G := fun j => step ℤ (x j)
  have hz (i : I) : push ℤ (axes r (L i)) (box z) = 0 := by
    obtain ⟨j,hj⟩ := hx i
    rw [push_box,box]
    refine prod_eq_zero (mem_univ j) ?_
    simp [z,hj,step]
  have h := observe_kills_local hl _ hz
  rw [eval_dd,polar_box _ (fun _ => step_mem _)] at h
  exact hf h

variable {K : Type*} [Field K]

/-- A product of r additive coordinates followed by an additive character. -/
def productPhase (l : Fin r → G →+ K) (ψ : K →+ UnitAddCircle) (x : G) : UnitAddCircle :=
  ψ (∏ j, l j x)

theorem product_degree (l : Fin r → G →+ K) (ψ : K →+ UnitAddCircle) :
    DegreeLT (r+1) (productPhase l ψ) :=
  degree_character ψ (degree_product l univ (by simp))

theorem product_difference (l : Fin r → G →+ K) (x : Fin r → G)
    (hx : ∀ i j, l i (x j) = if i = j then 1 else 0) (ψ : K →+ UnitAddCircle) :
    dd r (productPhase l ψ) x = ψ 1 := by
  change eval (ψ ∘ fun y => ∏ i, l i y) (∏ j, step ℤ (x j)) = _
  rw [eval_character, difference_product]
  rw [sum_eq_single id]
  · simp [hx]
  · intro u _ hu
    have hn : ∃ i, i ≠ u i := by
      by_contra! he
      exact hu (funext fun i => (he i).symm)
    obtain ⟨i,hi⟩ := hn
    exact prod_eq_zero (mem_univ i) (by rw [hx, ite_eq_right hi])
  simp [Function.surjective_id]

/-- The witness covers both r = 2 and larger orders. All readouts need
only miss one of the given directions. -/
theorem product_exact (l : Fin r → G →+ K) (x : Fin r → G)
    (hx : ∀ i j, l i (x j) = if i = j then 1 else 0) (hm : ∀ i, ∃ j, L i (x j) = 0)
    (ψ : K →+ UnitAddCircle) (hψ : ψ 1 ≠ 0) :
    Exact L (productPhase l ψ) r r := by
  have hd := product_degree l ψ
  have hn : ¬ Joint L r (productPhase l ψ) :=
    rectangle x hm (by rw [product_difference l x hx ψ]; exact hψ)
  exact ⟨⟨Joint.of_degree L hd,hd,fun h => hn (joint_of_lower h)⟩,hn⟩

/-- The input with small joint order and high representative degree. When
r=n the right-hand block alone certifies the lower bound, so the left
input may be a dummy phase of value zero. -/
def Seed (L : I → G →+ H) (f : G → UnitAddCircle) (r n : ℕ) : Prop :=
  Joint L (r+1) f ∧ DegreeLT (n+1) f ∧
    (r < n → ¬ ∃ g, Local L g ∧ DegreeLT n (f-g))

theorem seed_of_gap (hg : Gap L f d n) (hd : d ≤ r) : Seed L f r n :=
  ⟨Joint.mono hg.1 hd, hg.2.1, fun _ => hg.2.2⟩

theorem seed_zero (L : I → G →+ H) : Seed L (0 : G → UnitAddCircle) r r :=
  ⟨Joint.of_degree L (zero_degree _), zero_degree _, fun h => (lt_irrefl r h).elim⟩

variable {J : Type*} [Fintype J] {D : Type*} [AddCommGroup D]
  {M : J → T →+ D} {g : T → UnitAddCircle}

/-- A split input and a rectangular product on the complementary input.
The joint lower bound uses a box of differences. Restricting any proposed
degree reduction to the section gives the other lower bound. -/
theorem assemble [NeZero r] (hr : r ≤ n) (U : G →+ T) (V : T →+ G)
    (hu : Reads L U M) (hv : Reads M V L) (hs : ∀ y, U (V y) = y)
    (hg : Seed M g r n)
    (l : Fin r → G →+ K) (x : Fin r → G)
    (hx : ∀ i j, l i (x j) = if i = j then 1 else 0)
    (hm : ∀ i, ∃ j, L i (x j) = 0)
    (hux : ∀ j, U (x j) = 0) (hlv : ∀ i y, l i (V y) = 0)
    (ψ : K →+ UnitAddCircle) (hψ : ψ 1 ≠ 0) :
    Exact L ((g ∘ U) + productPhase l ψ) r n := by
  have hp := product_degree l ψ
  have hj := (Joint.pull hu hg.1).add (Joint.of_degree L hp)
  have hd := degree_add (degree_pull U hg.2.1) (degree_mono hp hr)
  have hh : ¬ Joint L r ((g ∘ U) + productPhase l ψ) := by
    apply rectangle x hm
    have he : dd r (g ∘ U) x = 0 := by
      rw [dd_pullback]
      exact dd_vanish _ _ ⟨0,hux 0⟩
    have ht : dd r ((g ∘ U) + productPhase l ψ) x =
        dd r (g ∘ U) x + dd r (productPhase l ψ) x := by
      rw [dd,eval_add,LinearMap.add_apply]
      rfl
    rw [ht, he, zero_add,product_difference l x hx ψ]
    exact hψ
  refine ⟨⟨hj,hd,?_⟩,hh⟩
  rcases hr.eq_or_lt with h | h
  · subst n
    exact fun h => hh (joint_of_lower h)
  rintro ⟨t,ht,hdt⟩
  apply hg.2.2 h
  refine ⟨t ∘ V,hv.pull ht,?_⟩
  have he : ((g ∘ U) + productPhase l ψ - t) ∘ V = g - t ∘ V := by
    funext y
    simp only [Function.comp_apply,Pi.sub_apply,Pi.add_apply,hs,productPhase]
    rw [prod_eq_zero (mem_univ 0) (hlv 0 y),map_zero,add_zero]
  rw [← he]
  exact degree_pull _ hdt

end PhasePrices.Attain
