module
public import CommutingLifts.BicumulantsExtraction
public import CommutingLifts.CumulantsSymmetric
public import Mathlib.LinearAlgebra.Trace

/-!
# Summing a character over the stabilizer of an inventory
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

namespace Frobenius
open Equiv Stock

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [Module.Finite K M]

theorem fixed_trace {G : Type*} [Group G] (ρ : G →* Module.End K M)
    (S : Subgroup G) [Fintype S] :
    ∑ g : S, LinearMap.trace K M (ρ g.val) =
      (Fintype.card S : K) * (finrank K (Schur.fixed ρ S) : K) := by
  let U := Schur.fixed ρ S
  let f := ∑ g : S, ρ g.val
  let p : M →ₗ[K] U := f.codRestrict U fun x => by
    simpa only [f,LinearMap.sum_apply] using Schur.averaged ρ S x
  have hp : p.comp U.subtype = (Fintype.card S : K) • (LinearMap.id : U →ₗ[K] U) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change f x.val = (Fintype.card S : K) • x.val
    simp only [f,LinearMap.sum_apply,show ∀ g : S, ρ g.val x.val = x.val from x.property,
      sum_const,card_univ,Nat.cast_smul_eq_nsmul]
  rw [← map_sum]
  change LinearMap.trace K M (U.subtype.comp p) = _
  rw [LinearMap.trace_comp_comm',hp,map_smul,LinearMap.trace_id,smul_eq_mul]

variable {B : Type*} [Fintype B] {n : ℕ} (ρ : Perm B →* Module.End K M)

def cycleVal (u : B → Fin n) : K :=
  ∑ g : Perm B, if g ∈ young u then LinearMap.trace K M (ρ g) else 0

theorem restrict (u : B → Fin n) :
    cycleVal ρ u = (Fintype.card (young u) : K) * (Alternant.rank ρ u : K) := by
  rw [cycleVal,← sum_filter,sum_subtype _ (show ∀ g : Perm B,
    g ∈ univ.filter (· ∈ young u) ↔ g ∈ young u from fun _ => by simp)]
  simp only [Alternant.rank,Int.cast_natCast]
  exact fixed_trace ρ (young u)

omit [Fintype B] in
theorem conjugate (u : B → Fin n) (s g : Perm B) :
    g ∈ young (u ∘ s) ↔ s * g * s⁻¹ ∈ young u := by
  constructor
  · intro h i
    simpa [Function.comp] using h (s⁻¹ i)
  · intro h i
    simpa [Function.comp] using h (s i)

omit [Fintype B] [Module.Finite K M] in
theorem trace_conjugate (s g : Perm B) :
    LinearMap.trace K M (ρ (s * g * s⁻¹)) = LinearMap.trace K M (ρ g) := by
  rw [map_mul,LinearMap.trace_mul_comm,← map_mul,inv_mul_cancel_left]

omit [Module.Finite K M] in
theorem stable (u : B → Fin n) (s : Perm B) :
    cycleVal ρ (u ∘ s) = cycleVal ρ u := by
  refine Fintype.sum_equiv (MulAut.conj s).toEquiv _ _ fun g => ?_
  change _ = if s * g * s⁻¹ ∈ young u then
    LinearMap.trace K M (ρ (s * g * s⁻¹)) else 0
  simp only [trace_conjugate,conjugate]

theorem orbit_size {L : Type*} [Fintype L] (u : B → L) :
    Fintype.card (inventory u).Word * Fintype.card (young u) = Fintype.card (Perm B) := by
  have he := Fintype.card_congr (Equiv.sigmaFiberEquiv (collapseWord u))
  rw [Fintype.card_sigma] at he
  rw [Fintype.card_congr (std B),← he,← smul_eq_mul,
    ← card_univ,← sum_const]
  exact sum_congr rfl fun x _ => (Stock.fiber u x).symm

theorem collect_trace (u : B → Fin n) :
    Alternant.collect (cycleVal ρ) u =
      (Fintype.card (Perm B) : K) * (Alternant.rank ρ u : K) := by
  have h (x : (inventory u).Word) : cycleVal ρ ((inventory u).read x) = cycleVal ρ u := by
    obtain ⟨s,hs⟩ := Stock.onto u x
    rw [← hs]
    exact stable ρ u s
  simp only [Alternant.collect,h,sum_const,card_univ,restrict,← Nat.cast_smul_eq_nsmul K,
    smul_eq_mul,← mul_assoc,← Nat.cast_mul,orbit_size]

theorem rank_same [CharZero K] {u v : B → Fin n} (h : Alternant.freq u = Alternant.freq v) :
    Alternant.rank ρ u = Alternant.rank ρ v := by
  apply (Int.cast_injective (α := K))
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R := K) |>.mpr (Fintype.card_pos (α := Perm B)).ne')
  rw [← collect_trace,← collect_trace]
  rw [← Alternant.fiber_sum _ (fun x => Alternant.freq x = Alternant.freq u) u (fun _ => Iff.rfl),
    ← Alternant.fiber_sum _ (fun x => Alternant.freq x = Alternant.freq v) v (fun _ => Iff.rfl)]
  simp only [h]

omit [Module.Finite K M] [Fintype B] in
theorem rank_relabel (u : B → Fin n) (s : Perm (Fin n)) :
    Alternant.rank ρ (s ∘ u) = Alternant.rank ρ u := by
  have h : young (s ∘ u) = young u := by
    ext g
    change (∀ i, s (u (g i)) = s (u i)) ↔ ∀ i, u (g i) = u i
    simp only [s.injective.eq_iff]
  rw [Alternant.rank,h]
  rfl

end Frobenius

end Bicumulants

end
end CommutingLifts
