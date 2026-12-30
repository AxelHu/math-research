module

public import PriceProfile.Inversion

/-!
# The factorial normalization

A labeled rectangle is obtained by assigning the gaps to the coordinates
by a permutation. Keep the same order of integration in every rectangle.
The cycle itself is conjugated, so the corner proof needs symmetry of
the original profile only. No symmetry or permutation of the iterated
derivative is invoked.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Profile

open Finset Function

variable {ι : Type*} {next : ι → ι}

/-- The successor in the new coordinate labels. -/
def relabel (π : Equiv.Perm ι) (next : ι → ι) : ι → ι :=
  fun i => π.symm (next (π i))

theorem Cycle.relabel (hc : Cycle next) (π : Equiv.Perm ι) :
    Cycle (Profile.relabel π next) := by
  intro i j
  obtain ⟨n,hn⟩ := hc (π i) (π j)
  have he (k : ℕ) : π ((Profile.relabel π next)^[k] i) = next^[k] (π i) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply',iterate_succ_apply',Profile.relabel,Equiv.apply_symm_apply,ih]
  exact ⟨n,π.injective ((he n).trans hn)⟩

variable [DecidableEq ι] [Fintype ι]

theorem relabel_upper (π : Equiv.Perm ι) (next : ι → ι) (τ : ℝ)
    (wrap : Finset ι) (x : Point ι) :
    upper next τ wrap x ∘ π =
      upper (relabel π next) τ (univ.filter fun i => π i ∈ wrap) (x ∘ π) := by
  funext i
  simp [upper,shift,relabel]

/-- The sum of the labeled iterated integrals, with the normalization
inside the integrand. This definition does not require a product measure. -/
def separated (a b : Point ι) (L : List ι) (G : FieldOn ι) (base : Point ι) : ℝ :=
  ∑ π : Equiv.Perm ι, rectangle (a ∘ π) (b ∘ π) L
    (fun z => ((Fintype.card ι).factorial : ℝ)⁻¹ * G z) base

variable [Nonempty ι] {F G : FieldOn ι} {τ : ℝ} {L : List ι}

/-- Permuted boxes all give the same contribution, even if the only
derivative information is a chain in one fixed coordinate order. -/
theorem Mixed.permuted (h : Mixed L F G) (hn : L.Nodup) (ha : L.toFinset = univ)
    (hc : Cycle next) (hm : Even (Fintype.card ι)) (hp : PeriodicIn τ F) (hz : Vanishes F)
    (x : Point ι) (hr : F (x ∘ next) = F x)
    (hs : ∀ (π : Equiv.Perm ι) y, F (y ∘ π) = F y)
    (wrap : Finset ι) (base : Point ι) (π : Equiv.Perm ι) :
    rectangle (x ∘ π) (upper next τ wrap x ∘ π) L G base = 2 * F x := by
  have he : (x ∘ π) ∘ relabel π next = (x ∘ next) ∘ π := by
    funext i
    simp [relabel]
  have hr' : F ((x ∘ π) ∘ relabel π next) = F (x ∘ π) := by
    rw [he,hs,hr,hs]
  rw [relabel_upper,h.invert hn ha (hc.relabel π) hm hp hz (x ∘ π) hr',hs]

theorem Mixed.separated_eq (h : Mixed L F G) (hn : L.Nodup) (ha : L.toFinset = univ)
    (hc : Cycle next) (hm : Even (Fintype.card ι)) (hp : PeriodicIn τ F) (hz : Vanishes F)
    (x : Point ι) (hr : F (x ∘ next) = F x)
    (hs : ∀ (π : Equiv.Perm ι) y, F (y ∘ π) = F y)
    (wrap : Finset ι) (base : Point ι) :
    separated x (upper next τ wrap x) L G base = 2 * F x := by
  have hf : ((Fintype.card ι).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  simp only [separated,rectangle_mul,h.permuted hn ha hc hm hp hz x hr hs,
    sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul,mul_inv_cancel_left₀ hf]

end PhasePrices.Profile
