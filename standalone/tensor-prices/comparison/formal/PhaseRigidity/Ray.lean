module

public import PhaseRigidity.Circle
public import PhaseRigidity.Catalyst
public import PhaseRigidity.Compare

@[expose] public section

/-!
# Unit complex phases and arbitrary local factors

One participant in each pair can take the whole local correction.
Conversely, every complex unit has an angle, and the
two factors belonging to the same column can be combined there.
-/

noncomputable section

namespace PhaseRigidity

open PhaseDetection.Tensor

def ray (a : UnitAddCircle) : ℂ := AddCircle.toCircle a

theorem ray_injective : Function.Injective ray :=
  fun _ _ h => AddCircle.injective_toCircle one_ne_zero (Circle.ext h)

theorem ray_norm (a : UnitAddCircle) : ‖ray a‖ = 1 := Circle.norm_coe _

theorem ray_surj (u : ℂ) (hu : ‖u‖ = 1) : ∃ a, ray a = u := by
  let x : Circle := ⟨u,mem_sphere_zero_iff_norm.mpr hu⟩
  let e := AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
  refine ⟨e.symm x,?_⟩
  unfold ray
  rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
  exact congrArg (fun z : Circle => (z : ℂ)) (e.apply_symm_apply x)

theorem ray_add (a b : UnitAddCircle) : ray (a+b) = ray a * ray b := by
  rw [ray,AddCircle.toCircle_add,Circle.coe_mul]
  rfl

theorem ray_sum {K : Type*} (s : Finset K) (a : K → UnitAddCircle) :
    ray (∑ j ∈ s, a j) = ∏ j ∈ s, ray (a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ray]
  | insert j s hj ih => rw [Finset.sum_insert hj,Finset.prod_insert hj,ray_add,ih]

variable {K Y D : Type*} [Fintype K]

def repeatRead (R : K → Y → D) (j : K × Bool) : Y → D := R j.1

theorem local_unit_iff (R : K → Y → D) (a b : Y → UnitAddCircle) :
    Factors R (fun y => a y - b y) ↔
      ∃ w : K × Bool → D → ℂ, (∀ j t, ‖w j t‖ = 1) ∧
        ∀ y, ray (a y) * ∏ j, w j (repeatRead R j y) = ray (b y) := by
  constructor
  · rintro ⟨h,hh⟩
    refine ⟨fun j t => if j.2 then ray (-h j.1 t) else 1,?_,?_⟩
    · rintro ⟨_,_|_⟩ t <;> simp [ray_norm]
    intro y
    have he : a y - b y = ∑ j, h j (R j y) := hh y
    simp only [Fintype.prod_prod_type,Fintype.prod_bool,repeatRead,ite_true,
      Bool.false_eq_true,ite_false,mul_one]
    rw [← ray_sum,← ray_add,Finset.sum_neg_distrib,← he]
    congr 1
    abel
  rintro ⟨w,hw,h⟩
  choose c hc using fun j t => ray_surj (w j t) (hw j t)
  refine ⟨fun k t => -(c (k,true) t + c (k,false) t), fun y => ?_⟩
  have he := h y
  simp only [← hc,Fintype.prod_prod_type,Fintype.prod_bool,repeatRead,← ray_add] at he
  rw [← ray_sum,← ray_add] at he
  simp only [Finset.sum_neg_distrib,← ray_injective he]
  abel

end PhaseRigidity
