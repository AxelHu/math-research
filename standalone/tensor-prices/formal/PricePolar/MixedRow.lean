module

public import PricePolar.Mix
public import Mathlib.Tactic.FinCases

/-! A genuinely mixed output slot forces an ordinary quadratic phase up to local factors. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {p : ℕ} [hp : Fact p.Prime]
variable {G : Type*} [AddCommGroup G] [Module (ZMod p) G]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]


theorem choose_signals (M : κ → κ → ZMod p) (j a b : κ)
    (ha : M j a ≠ 0) (hb : M j b ≠ 0) (hab : a ≠ b)
    (e : κ → ZMod p) (he : rowPairing (M j) e = 1)
    (hz : ∀ i, i ≠ j → rowPairing (M i) e = 0) :
    ∃ v : Fin 3 → κ → ZMod p, (∀ i, ∃ k, v k i = 0) ∧
      (∀ k, rowPairing (M j) (v k) = 1) ∧
      (∀ i, i ≠ j → ∃ k, rowPairing (M i) (v k) = 0) := by
  classical
  let u (l : κ) : κ → ZMod p := fun i => if i = l then (M j l)⁻¹ else 0
  have hu (l : κ) (hl : M j l ≠ 0) : rowPairing (M j) (u l) = 1 := by
    simp [rowPairing,u,mul_ite,hl]
  let v : Fin 3 → κ → ZMod p := Fin.cons (u a) (Fin.cons (u b) (fun _ => e))
  refine ⟨v,fun i => ?_,fun k => ?_,fun i hi => ⟨2,hz i hi⟩⟩
  · by_cases hi : i = a
    · exact ⟨1,show u b i = 0 by simp [u,hi,hab]⟩
    · exact ⟨0,show u a i = 0 by simp [u,hi]⟩
  · fin_cases k
    · exact hu a ha
    · exact hu b hb
    · exact he

variable [Fintype G] [Nonempty ι]

/-- The output functions include the shifts at their slots. A right inverse
column is only needed at the selected output. -/
theorem mixed_row (L : ι → G →ₗ[ZMod p] ZMod p)
    (hs : Function.Injective (LinearMap.pi L)) (M : κ → κ → ZMod p)
    (f g : κ → G → UnitAddCircle)
    (hq : Local (fun i => multi (L i)) (moved M g - packet f))
    (j a b : κ) (ha : M j a ≠ 0) (hb : M j b ≠ 0) (hab : a ≠ b)
    (e : κ → ZMod p) (he : rowPairing (M j) e = 1)
    (hz : ∀ i, i ≠ j → rowPairing (M i) e = 0) :
    ∃ Q : G →ₗ[ZMod p] G →ₗ[ZMod p] ZMod p,
      Local (fun i => (L i).toAddMonoidHom) (g j - roots Q) := by
  obtain ⟨v,hv,hj,ht⟩ := choose_signals M j a b ha hb hab e he hz
  apply (quadratic_iff L hs _).mp
  convert project_signals L _ hq v using 1
  funext x
  rw [dd_sub,packet_zero f v hv,moved_focus M g v j hj ht,sub_zero]

end PhasePrices.Polar
