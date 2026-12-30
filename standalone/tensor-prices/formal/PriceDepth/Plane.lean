module

public import PriceDepth.Power
public import PriceInfinite.Relations

/-! Separating a missing projective direction by integral plane sums. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Depth

open Finset AddMonoidAlgebra PhasePrices.Polar PhasePrices.Fiber

variable {K V ι : Type*} [Field K] [Fintype K]
variable [AddCommGroup V] [Module K V] [Fintype V] [Fintype ι] [Nonempty ι]
variable (L : ι → V →ₗ[K] K)
open scoped Classical


def detect (x : K) : ℤ := (if x = 0 then 1 else 0) - (if x = 1 then 1 else 0)

omit [Fintype K] [Fintype V] [Nonempty ι] [Fintype ι] in
theorem direction_total [Fintype (V →ₗ[K] K)]
    (h : Function.Injective (fun x i => L i x)) (x : V) :
    ∑ e : V →ₗ[K] K, detect (e x) =
      if x = 0 then (Fintype.card (V →ₗ[K] K) : ℤ) else 0 := by
  by_cases hz : x = 0
  · simp [hz,detect]
  rw [ite_eq_right hz]
  obtain ⟨i,hi⟩ : ∃ i, L i x ≠ 0 := by
    by_contra! hn
    exact hz (h (funext fun i => by simpa only [map_zero] using hn i))
  let d := (L i x)⁻¹ • L i
  have hd : d x = 1 := by simpa [d] using inv_mul_cancel₀ hi
  simp only [detect,sum_sub_distrib,sub_eq_zero]
  apply Fintype.sum_equiv (Equiv.addRight d)
  intro e
  simp [hd]

omit [Fintype K] [Fintype V] [Nonempty ι] [Fintype ι] in
theorem total_zero [Fintype (V →ₗ[K] K)]
    (h : Function.Injective (fun x i => L i x)) (y : Table ℤ (Fin 1 → V)) :
    ∑ e : V →ₗ[K] K, eval (fun x : Fin 1 → V => detect (e (x 0))) y =
      (Fintype.card (V →ₗ[K] K) : ℤ) * y.coeff 0 := by
  induction y using table_ind with
  | point x =>
    have he : x 0 = 0 ↔ x = 0 :=
      ⟨fun hx => funext fun j => by rw [Subsingleton.elim j 0]; exact hx,by rintro rfl; rfl⟩
    simp only [eval_pt,direction_total L h,he]
    by_cases hx : x = 0 <;> simp [pt,coeff_single,hx]
  | add x y hx hy => rw [coeff_add,add_apply,mul_add,← hx,← hy]; simp [sum_add_distrib]
  | smul a x hx =>
    simp only [map_smul,← smul_sum,hx,coeff_smul,smul_apply]
    simp only [zsmul_eq_mul]
    ring

omit [Nonempty ι] in
theorem missing (h : Function.Injective (fun x i => L i x))
    {φ : (Fin 1 → V) → UnitAddCircle} (hf : ¬ Local (readings L 1) φ) :
    ∃ e : V →ₗ[K] K, ∀ i (c : K), e ≠ c • L i := by
  classical
  let _ : Fintype (V →ₗ[K] K) :=
    Fintype.ofInjective (fun e => (e : V → K))
      (fun _ _ h => LinearMap.ext (congrFun h))
  obtain ⟨y,hy,hz⟩ := balanced_unit_of_nonlocal hf 0
  have he := total_zero L h y
  rw [hz,mul_one] at he
  by_contra! hn
  have ha (e : V →ₗ[K] K) :
      eval (fun x : Fin 1 → V => detect (e (x 0))) y = 0 := by
    obtain ⟨i,c,rfl⟩ := hn e
    change eval ((fun z : Fin 1 → K => detect (c*z 0)) ∘ readings L 1 i) y = 0
    rw [eval_pullback,hy,map_zero]
  rw [sum_eq_zero (fun e _ => ha e)] at he
  exact (Int.natCast_ne_zero.mpr Fintype.card_ne_zero) he.symm

end PhasePrices.Depth
