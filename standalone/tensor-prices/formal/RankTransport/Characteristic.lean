module
public import RankTransport.Attained

/-!
# Characteristic-dependent sharp constants at orders two and infinity
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical

/-- Attainment on the full flat profile via genuine linear readouts. -/
def attainedByCube (K : Type*) [Field K] [Fintype K] (n : ℕ)
    (budget : ((Fin n → Bool) → ℝ) → ((Fin n → Bool) → ℝ) → ℝ → Prop) (z : ℝ) :=
  ∃ (P : (Fin n → Bool) → ℝ) (hn : ∀ x, 0 ≤ P x) (h1 : ∑ x, P x = 1),
    let L := halfCube K P hn h1
    L.atProfile (oneError (Fin n)) (halfMass (Fin n)) ∧
    rankAt L.matrix L.b L.s (1/n) (1/2) = n ∧ budget L.μ L.ν z

variable {K : Type*} [Field K] [Fintype K]

lemma flat_rank {n : ℕ} (hn : 3 ≤ n) (P : (Fin n → Bool) → ℝ)
    (hp : ∀ x, 0 ≤ P x) (h1 : ∑ x, P x = 1)
    (h : (halfCube K P hp h1).atProfile (oneError (Fin n)) (halfMass (Fin n))) :
    let L := halfCube K P hp h1
    rankAt L.matrix L.b L.s (1/n) (1/2) = n := by
  have hf : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have he : 1 / (n : ℝ) < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hf
  simp only
  rw [h _ _ (by positivity) he le_rfl]
  simp [profileCount,oneError,halfMass]

theorem even_attainment (K : Type*) [Field K] [Fintype K] (n : ℕ) (hn : 3 ≤ n) :
    attainedByCube K n capBudget (evenInf n) ∧
    attainedByCube K n quadraticBudget (evenTwo n) := by
  have hf : 3 ≤ Fintype.card (Fin n) := by simpa using hn
  have hh := three_pairs _ hf
  have hu := balance_range _ hf
  constructor
  · obtain ⟨hp,h1,h⟩ := low_profile K (Fin n) hf 1
      (inv_le_one_of_one_le₀ (by linarith)) le_rfl
    refine ⟨_,hp,h1,h,flat_rank hn _ hp h1 h,?_⟩
    have hc := low_inf hf
    rw [Fintype.card_fin] at hc
    exact hc
  obtain ⟨hp,h1,h⟩ := low_profile K (Fin n) hf _ hu.1 hu.2
  refine ⟨_,hp,h1,h,flat_rank hn _ hp h1 h,?_⟩
  have hc := low_two hf
  conv at hc => rhs; rw [Fintype.card_fin]
  exact hc

theorem odd_attainment (K : Type*) [Field K] [Fintype K] (hK : (2 : K) ≠ 0)
    (n : ℕ) (hn : 3 ≤ n) :
    attainedByCube K n capBudget (oddMax n) ∧
    attainedByCube K n quadraticBudget (oddMax n) := by
  have hf : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  obtain ⟨P,hp,h1,h,hc,hq⟩ := odd_attained K (Fin n) hK hf
  have hr := flat_rank hn _ hp h1 h
  rw [Fintype.card_fin] at hc hq
  exact ⟨⟨_,hp,h1,h,hr,hc⟩,⟨_,hp,h1,h,hr,hq⟩⟩

/-- Upper bounds only need one rectangular rank inequality. Attainment
matches the entire triangular profile and uses the actual best targets. -/
theorem characteristic_two (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (n : ℕ) (hn : 3 ≤ n) :
    attainedByCube K n capBudget (evenInf n) ∧
    attainedByCube K n quadraticBudget (evenTwo n) ∧
    ∀ {Ω R C J : Type*} [Fintype Ω] [Fintype R] [Fintype C] [Fintype J] [DecidableEq J]
      {Y : J → Type*} [∀ j, Fintype (Y j)] (L : Comparison K Ω R C Y),
        n ≤ rankAt L.matrix L.b L.s (1/n) (1/2) → ∀ z : ℝ,
        (capBudget L.μ L.ν z → z ≤ evenInf n) ∧ (quadraticBudget L.μ L.ν z → z ≤ evenTwo n) := by
  obtain ⟨hi,ht⟩ := even_attainment K n hn
  refine ⟨hi,ht,?_⟩
  intro Ω R C J _ _ _ _ _ Y _ L hr z
  exact ⟨fun hc => L.even_inf_upper hc n hr,fun hc => L.even_two_upper hc n hn hr⟩

theorem characteristic_odd (K : Type*) [Field K] [Fintype K] (hK : (2 : K) ≠ 0)
    (n : ℕ) (hn : 4 ≤ n) :
    attainedByCube K n capBudget (oddMax n) ∧
    attainedByCube K n quadraticBudget (oddMax n) ∧
    evenInf n < oddMax n ∧ evenTwo n < oddMax n ∧
    ∀ {Ω R C J : Type*} [Fintype Ω] [Fintype R] [Fintype C] [Fintype J] [DecidableEq J]
      {Y : J → Type*} [∀ j, Fintype (Y j)] (L : Comparison K Ω R C Y),
        n ≤ rankAt L.matrix L.b L.s (1/n) (1/2) → ∀ z : ℝ,
        (capBudget L.μ L.ν z → z ≤ oddMax n) ∧
        (quadraticBudget L.μ L.ν z → z ≤ oddMax n) := by
  obtain ⟨hi,ht⟩ := odd_attainment K hK n (by omega)
  refine ⟨hi,ht,evenInf_gap _ (by omega),evenTwo_gap _ hn,?_⟩
  intro Ω R C J _ _ _ _ _ Y _ L hr z
  exact ⟨fun hc => L.all_inf_upper hc n (by omega) hr,fun hc => L.all_two_upper hc n hn hr⟩

end
end PhasePrices.RankTransport
