module

public import PhaseRigidity.Dual

@[expose] public section

/-!
# Equality for distinct code supports

Project the output back onto one source word. Saturation now holds
pointwise for that word. This gives a support injection and, by applying
the same argument in reverse, equal cardinalities.
-/

noncomputable section

namespace PhaseRigidity

open PhaseDetection.Tensor
open scoped ComplexConjugate

variable {K D X Y : Type*} [Fintype K] [Fintype D] [Fintype X] [Fintype Y]
variable {R : K → X → D} {S : K → Y → D} {f : X → ℂ} {g : Y → ℂ} {c : ℂ}
variable {U : Matrices (K × Bool) D}

theorem dual_tight (hr : Function.Injective (word R)) (hs : Function.Injective (word S))
    (hf : ∀ x, ‖f x‖ = 1) (hg : ∀ y, ‖g y‖ = 1) (hc : ‖c‖ = 1) (hu : Unitary U)
    (h : ∀ b, expand (repeatRead R) f U b = c * expand (repeatRead S) g identity b)
    (x : X) (b : K → D) :
    c⁻¹ * f x * half R U true x b = target S g b * conj (half R U false x b) := by
  classical
  let a := c⁻¹ * f x
  have ha : ‖a‖ = 1 := by simp [a,hc,hf]
  have hc' : c ≠ 0 := norm_ne_zero_iff.mp (hc.symm ▸ one_ne_zero)
  have hh := reverse_transfer hu hc' h (duplicate (word R x))
  rw [dual_expansion R hs] at hh
  change _ = c⁻¹ * target R f (word R x) at hh
  rw [target_on R f hr] at hh
  let v (z : K → D) := 2 *
    (a * half R U true x z * half R U false x z * conj (target S g z)).re
  let w (z : K → D) := Complex.normSq (half R U true x z) + Complex.normSq (half R U false x z)
  have hv : ∑ z, v z = 2 := by
    have he : a * conj (∑ z, target S g z * conj (half R U true x z) *
        conj (half R U false x z)) = 1 := by
      rw [hh]
      change a * conj a = 1
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,ha,one_pow,Complex.ofReal_one]
    have hsum : ∑ z, a * half R U true x z * half R U false x z * conj (target S g z) = 1 := by
      rw [← he,map_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_mul,map_mul,starRingEnd_self_apply,starRingEnd_self_apply]
      ring
    unfold v
    rw [← Finset.mul_sum,← Complex.re_sum,hsum,Complex.one_re,mul_one]
  have hw : ∑ z, w z = 2 := by
    unfold w
    rw [Finset.sum_add_distrib,half_norm R hu,half_norm R hu,one_add_one_eq_two]
  have hle (z : K → D) := scalar_bound a (target S g z) (half R U true x z)
    (half R U false x z) ha (target_bound S g hs hg z)
  exact (hle b).2 ((Finset.sum_eq_sum_iff_of_le (fun z _ => (hle z).1)).mp
    (hv.trans hw.symm) b (Finset.mem_univ b))

theorem support_saturation (hr : Function.Injective (word R)) (hs : Function.Injective (word S))
    (hf : ∀ x, ‖f x‖ = 1) (hg : ∀ y, ‖g y‖ = 1) (hc : ‖c‖ = 1) (hu : Unitary U)
    (h : ∀ b, expand (repeatRead R) f U b = c * expand (repeatRead S) g identity b)
    {x : X} {b : K → D} (hne : half R U true x b ≠ 0) :
    half R U false x b ≠ 0 ∧ ∃ y, b = word S y := by
  have he := dual_tight hr hs hf hg hc hu h x b
  have h0 : c⁻¹ * f x * half R U true x b ≠ 0 := by
    apply mul_ne_zero _ hne
    exact norm_ne_zero_iff.mp (by simp [hc,hf])
  rw [he] at h0
  constructor
  · intro hz
    rw [hz,map_zero,mul_zero] at h0
    exact h0 rfl
  by_contra hn
  rw [target_off S g hn,zero_mul] at h0
  exact h0 rfl

theorem Transfer.card_le (h : Transfer (repeatRead R) (repeatRead S) f g c)
    (hr : Function.Injective (word R)) (hs : Function.Injective (word S))
    (hf : ∀ x, ‖f x‖ = 1) (hg : ∀ y, ‖g y‖ = 1) (hc : ‖c‖ = 1) :
    Fintype.card X ≤ Fintype.card Y := by
  obtain ⟨U,hu,h⟩ := h
  choose e he using fun j : K => support_permutation hu (j,true)
  let out (x : X) (j : K) := e j (R j x)
  have hn (x : X) : half R U true x (out x) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => he j (R j x)
  choose σ hσ using fun x => (support_saturation hr hs hf hg hc hu h (hn x)).2
  apply Fintype.card_le_of_injective σ
  intro x y hxy
  have hout : out x = out y := by rw [hσ,hxy,← hσ]
  exact hr (funext fun j => (e j).injective (congrFun hout j))

end PhaseRigidity
