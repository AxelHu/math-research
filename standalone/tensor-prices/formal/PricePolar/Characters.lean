module

public import PricePolar.Integral
public import OrderedPhases.Incidence

/-! Reading a phase on the integral group ring and descending through a list of observations. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {G H A : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup A]
variable {ι : Type*} [Fintype ι] {d : ℕ}


def eval (f : G → A) : Table ℤ G →ₗ[ℤ] A :=
  (Finsupp.linearCombination ℤ f).comp AddMonoidAlgebra.coeffAddEquiv.toIntLinearEquiv.toLinearMap

omit [AddCommGroup G] in
@[simp] theorem eval_pt (f : G → A) (v : G) : eval f (pt ℤ v) = f v := by
  change Finsupp.linearCombination ℤ f (Finsupp.single v 1) = _
  rw [Finsupp.linearCombination_single,one_smul]

theorem eval_ext {C : Table ℤ G →ₗ[ℤ] A} {f : G → A}
    (h : ∀ x, C (pt ℤ x) = f x) : eval f = C := by
  apply LinearMap.ext
  intro x
  induction x using table_ind with
  | point v => exact (eval_pt _ _).trans (h v).symm
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | smul a x hx => rw [map_smul,map_smul,hx]

def Local (L : ι → G →+ H) (f : G → A) : Prop :=
  ∃ h : ι → H → A, ∀ v, f v = ∑ i, h i (L i v)

theorem observe_kills_local {L : ι → G →+ H} {f : G → A}
    (hf : Local L f) (x : Table ℤ G) (hx : ∀ i, push ℤ (L i) x = 0) :
    eval f x = 0 := by
  obtain ⟨h,hh⟩ := hf
  have he : ∀ y : Table ℤ G, eval f y = ∑ i, eval (h i) (push ℤ (L i) y) := by
    intro y
    induction y using table_ind with
    | point v => simp only [push_pt,eval_pt,hh]
    | add x y hx hy => simp only [map_add,hx,hy,Finset.sum_add_distrib]
    | smul a x hx =>
      simp only [map_smul,push_scale,hx,Finset.smul_sum]
  simp [he,hx]

theorem local_of_kills [IsDivisibleBy A ℕ] {L : ι → G →+ H} {f : G → A}
    (h : ∀ x : Table ℤ G, (∀ i, push ℤ (L i) x = 0) → eval f x = 0) :
    Local L f := by
  classical
  have hh : (observe L).ker ≤ (eval f).ker := by
    intro x hx
    exact h x (fun i => congrFun (LinearMap.mem_ker.mp hx) i)
  obtain ⟨u,hu⟩ := OrderedPhases.extend _ _ hh
  refine ⟨fun i a => u (Pi.single i (pt ℤ a)),fun v => ?_⟩
  have he : observe L (pt ℤ v) = ∑ i, Pi.single i (pt ℤ (L i v)) := by
    ext i
    simp [observe_apply,Finset.sum_apply,Pi.single_apply]
  rw [← map_sum,← he,hu,eval_pt]

end PhasePrices.Polar
