module
public import PricePolar.Pullback
public import PriceChain.Observation

@[expose] public section

/-!
# Two disjoint readout directions

Joint locality of the third difference suffices for an actual
translation-invariant pairing between disjoint supports. No polynomial
representative of the phase is chosen.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

open Polar

variable {G H A X ι : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup A]
    [AddCommGroup X] [Fintype ι] {L : ι → G →+ H} {f : G → A}

def rectangle (f : G → A) (x y z : G) : A :=
  f (x+y+z) - f (x+z) - f (y+z) + f z

lemma local_rectangle (hf : Local L f) {x y : G}
    (hs : ∀ i, L i x = 0 ∨ L i y = 0) (z : G) :
    rectangle f x y z = 0 := by
  obtain ⟨a,h⟩ := hf
  simp only [rectangle,h,← sum_sub_distrib,← sum_add_distrib]
  refine sum_eq_zero fun i _ => ?_
  rcases hs i with hi|hi <;> simp [hi]

def Joint (L : ι → G →+ H) (f : G → A) : Prop :=
  Local (fun i => axes 3 (L i)) (dd 3 f)

lemma cube (f : G → A) (x y z : G) :
    dd 3 f ![x,y,z] = rectangle f x y z - rectangle f x y 0 := by
  rw [dd,Fin.prod_univ_three]
  change eval f (step ℤ x * step ℤ y * step ℤ z) = _
  have hu : eval f 1 = f 0 := by rw [← pt_zero,eval_pt]
  simp only [step,sub_mul,mul_sub,one_mul,mul_one,← pt_sum,map_sub,eval_pt,hu,
    rectangle,add_zero]
  abel

lemma Joint.stable (hf : Joint L f) {x y : G}
    (hs : ∀ i, L i x = 0 ∨ L i y = 0) (z : G) :
    rectangle f x y z = rectangle f x y 0 := by
  let u : Fin 3 → G := ![x,0,0]
  let v : Fin 3 → G := ![0,y,0]
  let w : Fin 3 → G := ![0,0,z]
  have h : ∀ i, axes 3 (L i) u = 0 ∨ axes 3 (L i) v = 0 := by
    intro i
    rcases hs i with hi|hi
    · left; funext j; fin_cases j <;> simp [axes,u,hi]
    · right; funext j; fin_cases j <;> simp [axes,v,hi]
  have hr := local_rectangle hf h w
  have he : u + v + w = ![x,y,z] := by
    funext j
    fin_cases j <;> simp [u,v,w]
  rw [rectangle,he,cube,
    dd_vanish f (u+w) ⟨1,by simp [u,w]⟩,
    dd_vanish f (v+w) ⟨0,by simp [v,w]⟩,
    dd_vanish f w ⟨0,rfl⟩,sub_zero,sub_zero,add_zero] at hr
  exact sub_eq_zero.mp hr

lemma pair_of_stable (p : ℕ) [Fact p.Prime] [Module (ZMod p) X]
    {g : G → UnitAddCircle} (a b : X →+ G)
    (hs : ∀ x y z, rectangle g (a x) (b y) z = rectangle g (a x) (b y) 0) :
    ∃ c : Bi (ZMod p) X, ∀ x y z,
      rectangle g (a x) (b y) z = ZMod.toAddCircle (c x y) := by
  have hl (x y z : X) : rectangle g (a (x+y)) (b z) 0 =
      rectangle g (a x) (b z) 0 + rectangle g (a y) (b z) 0 := by
    rw [map_add,← hs x z (a y)]
    simp only [rectangle,add_zero,add_assoc]
    rw [add_comm (a y) (b z)]
    abel
  have hr (x y z : X) : rectangle g (a x) (b (y+z)) 0 =
      rectangle g (a x) (b y) 0 + rectangle g (a x) (b z) 0 := by
    rw [map_add,← hs x y (b z)]
    simp only [rectangle,add_zero,add_assoc]
    abel
  let B : X →+ X →+ UnitAddCircle := AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (fun y => rectangle g (a x) (b y) 0) (hr x))
    (by intro x y; ext z; exact hl x y z)
  obtain ⟨Q,hQ⟩ := lift_bilinear (p := p) B
  refine ⟨AddMonoidHom.mk' (fun x => (Q x).toAddMonoidHom)
    (by intro x y; ext z; simp), ?_⟩
  intro x y z
  exact (hs x y z).trans (hQ x y).symm

lemma Joint.pair (p : ℕ) [Fact p.Prime] [Module (ZMod p) X]
    {g : G → UnitAddCircle} (hg : Joint L g)
    (a b : X →+ G) (hs : ∀ x y i, L i (a x) = 0 ∨ L i (b y) = 0) :
    ∃ c : Bi (ZMod p) X, ∀ x y z,
      rectangle g (a x) (b y) z = ZMod.toAddCircle (c x y) :=
  pair_of_stable p a b (fun x y => hg.stable (hs x y))

end
end PhasePrices.Chain
