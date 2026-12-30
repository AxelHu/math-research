module
public import CommutingLifts.BalancedFusionOrbit
public import CommutingLifts.CumulantsGenerators

/-!
# Signed pivot on every word, including invalid rows
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace BalancedFusion

open Finset Module Cumulants
open scoped Classical

open ColorTable Equiv
variable {V C T L : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
  [LinearOrder L] {g : Grid V C T} {p : Pairs T} {S : Finset V}
open MvPolynomial
variable [Fintype V] [Fintype C]
  {A : Stock V L} {K : Type*} [CommRing K] [IsDomain K]
  {B : Setoid T} {w v : A.Word} {ρ : Perm V} {f : A.Word → MvPolynomial V K}

namespace Strip

theorem early (h : Strip g p S) (hw : Largest S (A.read w))
    (hv : g.Valid (A.read w)) (hr : Fresh S ρ)
    (hf : ∀ y, y < v → f y = 0)
    (he : w < v ∨ (w = v ∧ ρ⁻¹ ∉ g.group)) :
    g.project A f (A.act w ρ) = 0 := by
  apply g.all_zero
  rw [g.expand]
  refine sum_eq_zero fun τ ht => ?_
  have hs : A.act w (ρ * τ) < v := by
    by_cases hz : ρ * τ = 1
    · rw [hz,A.act_one]
      exact he.resolve_right fun b => b.2 ((eq_inv_of_mul_eq_one_right hz) ▸ ht)
    exact lt_of_lt_of_le (h.orbit hw hv hr ht hz) (he.elim LT.lt.le (fun a => a.1.le))
  rw [← A.act_mul,hf _ hs,map_zero,mul_zero]

omit [Fintype C] [IsDomain K] in
theorem signed (h : Strip g p S) (hw : Largest S (A.read w))
    (hv : g.Valid (A.read w)) (hr : Fresh S ρ)
    (hf : ∀ y, y < w → f y = 0) (ha : ρ⁻¹ ∈ g.group) :
    g.alt A f (A.act w ρ) =
      MvPolynomial.C (((Perm.sign ρ⁻¹ : ℤ) : K)) * g.column K (f w) := by
  rw [g.expand, sum_eq_single_of_mem _ ha,← A.act_mul,mul_inv_cancel,A.act_one]
  intro τ ht hn
  have he : ρ * τ ≠ 1 := fun e => hn (eq_inv_of_mul_eq_one_right e)
  rw [← A.act_mul,hf _ (h.orbit hw hv hr ht he),map_zero,mul_zero]

variable [Fintype T]

theorem diagonal (h : Strip g p S) (hw : Largest S (A.read w))
    (hv : g.Valid (A.read w)) (hr : Fresh S ρ)
    (hf : g.Generator A B w f) :
    MvPolynomial.C (((Perm.sign ρ : ℤ) : K)) * g.project A f (A.act w ρ) =
      if ρ⁻¹ ∈ g.group then Grid.blocks K B (g.inv (A.read w)) else 0 := by
  split
  · rename_i ha
    have hs : (((Perm.sign ρ : ℤ) : K)) * (((Perm.sign ρ⁻¹ : ℤ) : K)) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one]
      simp
    rw [Grid.project,h.signed hw hv hr hf.early ha,hf.lead,g.good_value B hv,
      mul_left_comm, g.cancel, map_mul, g.regroup]
    simp only [Grid.diagram,aeval_C,algebraMap_eq]
    rw [← mul_assoc, ← map_mul, hs, map_one, one_mul]
    rfl
  · rename_i ha
    rw [h.early hw hv hr hf.early (.inr ⟨rfl,ha⟩),mul_zero]

end Strip

end BalancedFusion

end
end CommutingLifts
