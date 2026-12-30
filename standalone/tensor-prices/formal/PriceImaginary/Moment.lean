module
public import PriceImaginary.Interpolation
public import PriceImaginary.Sector
public import Mathlib.Data.Fintype.BigOperators

/-!
# Unnormalized moments from duplicated evaluation tables

Each readout has two copies and hence two independently chosen permutations.
The sum below is the complex moment in matched-table coordinates before
the common positive normalization. Conjugating the phase replaces the
base I by -I. We do not need any assumption on the second permutations
for the lower bound on observation order.
-/

@[expose] public section

namespace PhasePrices.Imaginary

open Complex Polynomial Finset
open scoped ComplexConjugate

variable {K V J H : Type*} [Fintype H]

/-- The permutations run from positive rows to negative rows. -/
def Compatible (L : J → V → K) (π τ : J → Equiv.Perm H)
    (x : (H → V) × (H → V)) : Prop :=
  ∀ j i, L j (x.1 i) = L j (x.2 (π j i)) ∧ L j (x.1 i) = L j (x.2 (τ j i))

/-- Exponent of a summand. -/
def imbalance (hit : V → ℤ) (x : (H → V) × (H → V)) : ℤ :=
  (∑ i, hit (x.1 i)) - ∑ i, hit (x.2 i)

/-- Matched-table form of the moment, omitting a common positive factor. -/
noncomputable def moment [Finite V] (L : J → V → K) (π τ : J → Equiv.Perm H)
    (hit : V → ℤ) (z : ℂ) : ℂ := by
  classical
  let : Fintype {x // Compatible L π τ x} := Fintype.ofFinite _
  exact ∑ x : {x // Compatible L π τ x}, z ^ imbalance hit x.val

/-- Evaluate a moment through any exhaustive parametrization. -/
theorem moment_equiv [Finite V] (L : J → V → K) (π τ : J → Equiv.Perm H)
    (hit : V → ℤ) (z : ℂ) {U : Type*} [Fintype U]
    (e : U ≃ {x // Compatible L π τ x}) :
    moment L π τ hit z = ∑ u, z ^ imbalance hit (e u).val := by
  classical
  unfold moment
  let : Fintype {x // Compatible L π τ x} := Fintype.ofFinite _
  symm
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem moment_conj [Finite V] (L : J → V → K) (π τ : J → Equiv.Perm H)
    (hit : V → ℤ) (z : ℂ) :
    moment L π τ hit (conj z) = conj (moment L π τ hit z) := by
  classical
  unfold moment
  simp only [map_sum, map_zpow₀]

theorem moment_norm [Finite V] (L : J → V → K) (π τ : J → Equiv.Perm H)
    (hit : V → ℤ) (n : ℕ) :
    ‖moment L π τ hit I ^ n‖ = ‖moment L π τ hit (-I) ^ n‖ := by
  rw [← conj_I, moment_conj, ← map_pow, Complex.norm_conj]

variable [Field K] [Fintype J]

private theorem matched_sums {e : ℕ} (x : J → K) (hx : Function.Injective x)
    (P : V → K[X]) (hP : Function.Injective P) (hd : ∀ v, (P v).natDegree ≤ e)
    (L : J → V → K) (hL : ∀ j v, L j v = (P v).eval (x j))
    (hn : Fintype.card H * e < Fintype.card J)
    (π τ : J → Equiv.Perm H) {v : (H → V) × (H → V)}
    (hv : Compatible L π τ v) (hit : V → ℤ) : imbalance hit v = 0 := by
  classical
  let s := (univ : Finset H).val.map (fun i => P (v.1 i))
  let t := (univ : Finset H).val.map (fun i => P (v.2 i))
  have he : s = t := by
    apply matched_exact (e := e) hx
    · intro p hp
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hp
      exact hd _
    · intro p hp
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hp
      exact hd _
    · simp [s,t]
    · simpa [t] using hn
    intro j
    have hval : (univ : Finset H).val.map (π j) = univ.val :=
      congrArg Finset.val (map_univ_equiv (π j))
    have hm : ∀ i, (P (v.1 i)).eval (x j) = (P (v.2 (π j i))).eval (x j) :=
      fun i => by rw [← hL, ← hL]; exact (hv j i).1
    dsimp only [s, t]
    rw [Multiset.map_map, Multiset.map_map]
    have he' : eval (x j) ∘ (fun i => P (v.1 i)) =
        (eval (x j) ∘ (fun i => P (v.2 i))) ∘ π j := funext hm
    rw [he', ← Multiset.map_map, hval]
  let g := Function.extend P hit (fun _ => 0)
  have hg (a : V) : g (P a) = hit a := hP.extend_apply _ _ _
  have he' := congrArg (fun S => (Multiset.map g S).sum) he
  simp only [s, t, Multiset.map_map, sum_map_val, Function.comp_apply, hg] at he'
  exact sub_eq_zero.mpr he'

/-- Below the interpolation threshold, every compatible table has zero
imbalance. The whole moment is therefore independent of the phase. -/
theorem moment_low [Finite V] {e : ℕ} (x : J → K) (hx : Function.Injective x)
    (P : V → K[X]) (hP : Function.Injective P) (hd : ∀ v, (P v).natDegree ≤ e)
    (L : J → V → K) (hL : ∀ j v, L j v = (P v).eval (x j))
    (hn : Fintype.card H * e < Fintype.card J) (π τ : J → Equiv.Perm H)
    (hit : V → ℤ) (z w : ℂ) : moment L π τ hit z = moment L π τ hit w := by
  classical
  unfold moment
  apply sum_congr rfl
  intro a _
  rw [matched_sums x hx P hP hd L hL hn π τ a.property hit, zpow_zero, zpow_zero]

end PhasePrices.Imaginary
