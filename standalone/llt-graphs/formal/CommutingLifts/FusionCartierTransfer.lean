module
public import CommutingLifts.FusionCartierSystems
public import CommutingLifts.FusionCartierReturn
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Infinite

/-!
# Characteristic-zero descent of the full simultaneous basis theorem
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCartier

open Finset
open scoped Classical

variable {ι τ κ M : Type*} [Fintype ι] [LinearOrder ι] [AddCommMonoid M]
variable {K F : Type} [Field K] [Field F] {S : Submodule K (ι → K)}
    {U : Submodule F (ι → F)} {W : κ → ι → ℤ}

theorem transport_pivot (h : ∀ a s, occurs K S a s → occurs F U a s)
    {f : ι → K} {a : ι} (hf : f ∈ S) (hp : Pivot a f) :
    ∃ g ∈ U, Pivot a g ∧ ∀ w b, Below f w b → Below g w b := by
  let s := univ.filter fun i => f i ≠ 0
  obtain ⟨g,hg,hg',hs⟩ := h a s
    ⟨f,hf,hp,fun i hi => mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  exact ⟨g,hg,hg',fun _ _ hb i hi => hb i (mem_filter.mp (hs i hi)).2⟩

/-- Only support feasibility is transported. In particular no lifting of
the coefficients of a modular Cartier operator is needed. -/
theorem contracts_transfer (h : ∀ a s, occurs K S a s ↔ occurs F U a s)
    (hc : Contracts U W) : Contracts S W := by
  intro a f hf hfa g hg hga
  obtain ⟨f',hf',hfa',hfW⟩ := transport_pivot (fun a s => (h a s).mp) hf hfa
  obtain ⟨g',hg',hga',hgW⟩ := transport_pivot (fun a s => (h a s).mp) hg hga
  obtain ⟨u,hu,hua,hc'⟩ := hc a f' hf' hfa' g' hg' hga'
  obtain ⟨x,hx,hxa,hxW⟩ := transport_pivot (fun a s => (h a s).mpr) hu hua
  refine ⟨x,hx,hxa,?_⟩
  intro k b hb
  obtain ⟨hle,hlt⟩ := hc' k b (hfW _ _ hb)
  exact ⟨hxW _ _ hle, fun he => hxW _ _ (hlt (hgW _ _ he))⟩

theorem large_prime_preserves {n : ℤ} (hn : n ≠ 0) {p : ℕ} (hp : n.natAbs < p) :
    (n : ZMod p) ≠ 0 := by
  intro h
  have hd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp h)
  rw [Int.natAbs_natCast] at hd
  exact (not_le.mpr hp) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd)

/-- An integral presentation of a finite Laurent window suffices. A chart
in characteristic zero needs extraction stability only at large primes. -/
theorem contracts_char_zero [CharZero K] (A : τ → ι → ℤ) (e : ι → M)
    (l : M →+ ℤ) (hl : StrictMono (l ∘ e)) (w : κ → M →+ ℤ) (p₀ : ℕ)
    (hs : ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      Stable (equations (ZMod p) A) (hit (Fin p) e)) :
    Contracts (equations K A) (fun k => w k ∘ e) := by
  obtain ⟨n, hn, C, hc⟩ := common_exception A
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (max (n.natAbs+1) p₀)
  let : Fact p.Prime := ⟨hpr⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hp
  have hm := hc (ZMod p) (large_prime_preserves hn h₁)
  have hk := hc K (Int.cast_ne_zero.mpr hn)
  apply contracts_transfer (fun a s => (hk a s).trans (hm a s).symm)
  exact contracts_by_return (⟨0,hpr.pos⟩ : Fin p) (by simpa using hpr.two_le) (hs p h₂)
    (hit_constant e) hl (hit_weight e l) (fun k => hit_weight e (w k))

/-- Simultaneous minimization for the entire dual lattice at once. -/
theorem integral_laurent_basis [CharZero K] (A : τ → ι → ℤ) (e : ι → M)
    (l : M →+ ℤ) (hl : StrictMono (l ∘ e)) (p₀ : ℕ)
    (hs : ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      Stable (equations (ZMod p) A) (hit (Fin p) e)) :
    let W := fun k : M →+ ℤ => k ∘ e
    let S := equations K A
    ∃ v : Tags S → ι → K, LinearIndependent K v ∧ Submodule.span K (Set.range v) = S ∧
      (∀ a, Best S W a.val (v a)) ∧
      ∀ s b, Submodule.span K (v '' {a | v a ∈ cut S W s b}) = cut S W s b :=
  simultaneous_basis (contracts_char_zero A e l hl id p₀ hs)

end FusionCartier

end
end CommutingLifts
