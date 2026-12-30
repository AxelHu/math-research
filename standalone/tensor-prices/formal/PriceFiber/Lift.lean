module

public import PriceFiber.Box

/-! Lifts with all projections constrained to a common line. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Fiber

open Finset PhasePrices.Spectrum PhasePrices.Polar AddMonoidAlgebra

variable {G H R ι : Type*} [AddCommGroup G] [AddCommGroup H] [CommRing R] {d n : ℕ}
variable {L : ι → G →+ H} {W : Table R (Fin d → H)} {x y : Table R G}

def Lifts (n : ℕ) (L : ι → G →+ H) (W : Table R (Fin d → H)) (x : Table R G) :=
  ∃ z ∈ aug R (Fin d → G) ^ n, polar R d z = x ∧ ∀ i, ∃ c : R, push R (axes d (L i)) z = c • W

theorem Lifts.zero (L : ι → G →+ H) (W : Table R (Fin d → H)) :
    Lifts n L W 0 := ⟨0,zero_mem _,map_zero _,fun _ => ⟨0,by simp⟩⟩

theorem Lifts.smul (h : Lifts n L W x) (b : R) : Lifts n L W (b • x) := by
  obtain ⟨u,hp,rfl,hu⟩ := h
  refine ⟨b • u,Submodule.smul_of_tower_mem _ b hp,polar_scale _ _,fun i => ?_⟩
  obtain ⟨c,hc⟩ := hu i
  exact ⟨b*c,by rw [push_scale,hc,mul_smul]⟩

theorem Lifts.add (h : Lifts n L W x) (g : Lifts n L W y) : Lifts n L W (x+y) := by
  obtain ⟨u,hp,rfl,hu⟩ := h
  obtain ⟨v,hq,rfl,hv⟩ := g
  refine ⟨u+v,add_mem hp hq,map_add ..,fun i => ?_⟩
  obtain ⟨b,hb⟩ := hu i
  obtain ⟨c,hc⟩ := hv i
  exact ⟨b+c,by rw [map_add,hb,hc,add_smul]⟩

theorem Lifts.sub (h : Lifts n L W x) (g : Lifts n L W y) : Lifts n L W (x-y) := by
  simpa [sub_eq_add_neg] using h.add (g.smul (-1))

theorem Lifts.balance (h : Lifts n L W x) (hx : ∀ i, push R (L i) x = 0)
    (hw : ∀ b : R, b • polar R d W = 0 → b = 0) :
    ∃ z ∈ aug R (Fin d → G) ^ n, (∀ i, push R (axes d (L i)) z = 0) ∧ polar R d z = x := by
  obtain ⟨z,hp,rfl,hz⟩ := h
  refine ⟨z,hp,fun i => ?_,rfl⟩
  obtain ⟨b,hb⟩ := hz i
  have e := hx i
  rw [polar_push,hb,polar_scale] at e
  rw [hb,hw b e,zero_smul]

theorem Lifts.change {W' : Table R (Fin d → H)}
    (h : Lifts n L W (x-y)) (he : ∀ i, push R (L i) x = push R (L i) y)
    (hw : ∀ b : R, b • polar R d W = 0 → b = 0) (hy : Lifts n L W' y) :
    Lifts n L W' x := by
  obtain ⟨z,hp,hz,ep⟩ := h.balance (fun i => by rw [map_sub,he,sub_self]) hw
  have hg : Lifts n L W' (x-y) := ⟨z,hp,ep,fun i => ⟨0,by rw [hz,zero_smul]⟩⟩
  simpa using hg.add hy

end PhasePrices.Fiber
