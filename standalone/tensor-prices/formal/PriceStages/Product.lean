module

public import PriceStages.Exhaust

/-! Coordinatewise maximum under products with all letters grouped together. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Stages

open PhasePrices.Polar PhasePrices.Fiber PhasePrices.Spectrum PhasePrices.Attain Finset
open scoped Classical

variable {p a m n b r : ℕ} [hp : Fact p.Prime] [NeZero a]
variable {K : Type*} [Field K] [Fintype K] [CharP K p]
variable {V : Type*} [AddCommGroup V] [Module K V] [Fintype V]
variable {ι : Type*} [Fintype ι] [Nonempty ι] {L : ι → V →ₗ[K] K}
variable {f : (Fin m → V) → UnitAddCircle} {h : ℕ → ℕ}
local notation "U" => Fiber.readings L m

variable {G H G' H' : Type*} [AddCommGroup G] [AddCommGroup G'] [AddCommGroup H]
  [AddCommGroup H'] {u : G → UnitAddCircle} {v : G' → UnitAddCircle}
variable {S : ι → G →+ H} {T : ι → G' →+ H'} {h' : ℕ → ℕ}


open AddMonoidHom

omit [Nonempty ι] in
theorem joint_product (hu : Profile S u h) (hv : Profile T v h') :
    Profile (fun i => (S i).prodMap (T i))
      (u ∘ fst G G' + v ∘ snd G G') (fun j => max (h j) (h' j)) := by
  let J := fun i => (S i).prodMap (T i)
  have iu : Reads S (inl G G') J := fun i =>
    ⟨i,fun z => (z,0),fun x => by simp [J]⟩
  have iv : Reads T (inr G G') J := fun i =>
    ⟨i,fun z => (0,z),fun x => by simp [J]⟩
  have fu : Profile J (u ∘ fst G G') h :=
    hu.pull (fst G G') (inl G G') (fun i => ⟨i,Prod.fst,fun _ => rfl⟩) iu (fun _ => rfl)
  have fv : Profile J (v ∘ snd G G') h' :=
    hv.pull (snd G G') (inr G G') (fun i => ⟨i,Prod.snd,fun _ => rfl⟩) iv (fun _ => rfl)
  intro j hj
  refine ⟨?_,?_,?_⟩
  · rw [dd_sum_pair]
    exact AtMost.add (fu j hj).1 (fv j hj).1
  · intro he
    change max (h j) (h' j) = 0 at he
    rw [dd_sum_pair]
    exact ((fu j hj).2.1 (by omega)).add ((fv j hj).2.1 (by omega))
  intro n g hg hd
  refine max_le ?_ ?_
  · refine hu.restrict (inl G G') iu hj ?_ ⟨g,hg,hd⟩
    exact dd_section _ _ (fun _ => rfl) (fun _ => rfl) hj
  · refine hv.restrict (inr G G') iv hj ?_ ⟨g,hg,hd⟩
    rw [add_comm]
    exact dd_section _ _ (fun _ => rfl) (fun _ => rfl) hj

end PhasePrices.Stages
