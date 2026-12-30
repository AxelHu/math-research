module

public import PhaseRigidity.Saturation

@[expose] public section

/-!
# Monomial certificates for exact doubled conversions

The proof uses no decomposition into convex combinations. A determinant
selects the alphabet permutations on one half. The equality case of the
overlap bound forces a compatible input bijection and the required
local phases on this support.
-/

noncomputable section

namespace PhaseRigidity

open PhaseDetection.Tensor
open scoped ComplexConjugate

def unitPart (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

theorem norm_unitPart (z : ℂ) : ‖unitPart z‖ = 1 := by
  by_cases hz : z = 0
  · simp [unitPart,hz]
  simp [unitPart,hz,norm_ne_zero_iff.mpr hz]

variable {K D X : Type*} [Fintype K]

theorem unitPart_product (a : K → ℂ) {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : u * ∏ j, a j = v) : u * ∏ j, unitPart (a j) = v := by
  have hn := congrArg norm h
  rw [norm_mul,hu,hv,one_mul] at hn
  have he : ∀ j, a j ≠ 0 := fun j => Finset.prod_ne_zero_iff.mp
    (norm_ne_zero_iff.mp (show ‖∏ j, a j‖ ≠ 0 by rw [hn]; exact one_ne_zero)) j
    (Finset.mem_univ _)
  simp only [unitPart,ite_eq_right (he _),Finset.prod_div_distrib,← Complex.ofReal_prod,
    ← norm_prod,hn,Complex.ofReal_one,div_one,h]

variable [Fintype D] [Fintype X] {R : K → X → D} {f g : X → ℂ}

theorem doubled_monomial (hs : Function.Injective (word R)) (hf : ∀ x, ‖f x‖ = 1)
    (hg : ∀ y, ‖g y‖ = 1) (h : Converts (repeatRead R) f g) :
    Nonempty (Monomial (repeatRead R) f g) := by
  classical
  obtain ⟨U,hu,h⟩ := h
  choose e he using fun j : K => support_permutation hu (j,true)
  let out (x : X) (j : K) := e j (R j x)
  have hn (x : X) : half R U true x (out x) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => he j (R j x)
  have hc (x : X) := common_support hs hf hg hu h (hn x)
  choose σ hσ using fun x => (hc x).2
  have hinj : Function.Injective σ := by
    intro x y hxy
    have hout : out x = out y := by rw [hσ,hxy,← hσ]
    exact hs (funext fun j => (e j).injective (congrFun hout j))
  let s := Equiv.ofBijective σ ⟨hinj,Finite.surjective_of_injective hinj⟩
  let a (j : K) (t : D) := U (j,true) (e j t) t / conj (U (j,false) (e j t) t)
  let w (j : K × Bool) (t : D) := if j.2 then unitPart (a j.1 t) else 1
  refine ⟨s,fun j => e j.1,w,?_,fun j x => congrFun (hσ x).symm j.1,?_⟩
  · rintro ⟨_,_|_⟩ t <;> simp [w,norm_unitPart]
  intro x
  have hx := saturation hs hf hg hu h x (out x)
  have ht : target R g (out x) = g (s x) := by rw [hσ,target_on R g hs]; rfl
  rw [ht] at hx
  simp only [Fintype.prod_prod_type,Fintype.prod_bool,repeatRead,w,ite_true,
    Bool.false_eq_true,ite_false,mul_one]
  apply unitPart_product _ (hf x) (hg (s x))
  simp only [a,Finset.prod_div_distrib,← map_prod]
  change f x * (half R U true x (out x) / conj (half R U false x (out x))) = g (s x)
  rw [← mul_div_assoc,div_eq_iff ((map_ne_zero (starRingEnd ℂ)).mpr (hc x).1)]
  exact hx

theorem doubled_iff (hs : Function.Injective (word R)) (hf : ∀ x, ‖f x‖ = 1)
    (hg : ∀ y, ‖g y‖ = 1) :
    Converts (repeatRead R) f g ↔ Nonempty (Monomial (repeatRead R) f g) :=
  ⟨doubled_monomial hs hf hg,fun h => h.some.converts⟩

end PhaseRigidity
