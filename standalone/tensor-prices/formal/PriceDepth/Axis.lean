module

public import PriceDepth.Plane

/-! A basis exposing an omitted scalar direction. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Depth

open Finset AddMonoidAlgebra PhasePrices.Polar PhasePrices.Fiber

variable {K V ι : Type*} [Field K] [Fintype K]
variable [AddCommGroup V] [Module K V] [Fintype V] [Fintype ι] [Nonempty ι]
variable (L : ι → V →ₗ[K] K)
open scoped Classical


omit [Fintype K] [Fintype ι] in
theorem expose_direction {e : V →ₗ[K] K} (he : ∀ i (c : K), e ≠ c • L i) :
    ∃ (s : ℕ) (b : Module.Basis (Fin s) K V) (r : Fin 1 → Fin s),
      ∀ j, ¬ ∀ c i, L j (b i) ≠ 0 ↔ i = r c := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨x,hx⟩ : ∃ x, e x ≠ 0 := by
    by_contra! hn
    exact he i₀ 0 (by rw [zero_smul]; exact LinearMap.ext hn)
  let v := (e x)⁻¹ • x
  have hv : e v = 1 := by unfold v; rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hx]
  let w := Module.finBasis K (LinearMap.ker e)
  have hi : ∀ (c : K), ∀ y ∈ LinearMap.ker e, c • v + y = 0 → c = 0 := by
    intro c y hy hz
    have h := congrArg e hz
    rwa [map_add,map_smul,hv,smul_eq_mul,mul_one,LinearMap.mem_ker.mp hy,add_zero,map_zero] at h
  have hs : ∀ z, ∃ c : K, z + c • v ∈ LinearMap.ker e := by
    intro z
    exact ⟨-e z,by rw [LinearMap.mem_ker,map_add,map_smul,hv,smul_eq_mul,mul_one,add_neg_cancel]⟩
  let b := Module.Basis.mkFinCons v w hi hs
  refine ⟨_,b,fun _ => 0,?_⟩
  intro j h
  have hne : L j (b 0) ≠ 0 := (h 0 0).mpr rfl
  apply he j (L j (b 0))⁻¹
  refine b.ext (fun i => ?_)
  rw [LinearMap.smul_apply,smul_eq_mul]
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [inv_mul_cancel₀ hne]
    simpa [b,Module.Basis.coe_mkFinCons] using hv
  have hzero : L j (b k.succ) = 0 := by
    by_contra hn
    exact (Fin.succ_ne_zero k) ((h 0 k.succ).mp hn)
  rw [hzero,mul_zero]
  simp [b,Module.Basis.coe_mkFinCons]

end PhasePrices.Depth
