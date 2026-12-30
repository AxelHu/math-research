module

public import FourAnalysis.Near
public import FourAnalysis.FromLayer

@[expose] public section

/-!
# Polynomial inversion for finite abelian groups of bounded exponent

Two standard additive-combinatorial statements suffice as explicit
hypotheses. The exponent depends on the torsion bound and the two
covering exponents, never on the size or decomposition of the group.
-/

namespace FourAnalysis.Inversion

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

variable {X : Type*} [AddCommGroup X] [Fintype X]
  {f : X → ℂ} {m b c : ℕ} {δ : ℝ}

def inverseCost (m b c : ℕ) : ℕ :=
  (8 * 101) * (residueCost (layerCost (cosetCost b c)) m + 1)

lemma inverseCost_pos (m b c : ℕ) : 0 < inverseCost m b c := by
  unfold inverseCost
  positivity

lemma small_power (hδ : δ ^ 8 ≤ 99/100) :
    δ ^ (8 * 101) ≤ δ ^ 8 / 2 := by
  have hc : (δ ^ 8) ^ 100 ≤ 1/2 :=
    (pow_le_pow_left₀ (by positivity) hδ 100).trans (by norm_num)
  rw [pow_mul, show 101 = 100 + 1 by rfl, pow_succ]
  linarith [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ δ ^ 8)]

theorem inverse_of_graph_inputs
    (hb : BSG (Space X) b) (hc : Marton (Space X) c) (hb' : 0 < b)
    (hm : 0 < m) (hexp : ∀ x : X, m • x = 0) :
    Inverse X (inverseCost m b c) := by
  intro f hf δ hd hd' hu
  by_cases hn : 99/100 ≤ U3Power f
  · obtain ⟨q,hq,h⟩ := near_inverse hf hn
    have hk : 8 ≤ inverseCost m b c := by
      unfold inverseCost
      omega
    exact ⟨q,hq,(pow_le_pow_of_le_one hd hd' hk).trans (hu.trans h)⟩
  rcases hd.eq_or_lt with h|h
  · subst δ
    refine ⟨fun x => 1, ⟨fun _ => norm_one, ?_⟩, ?_⟩
    · simp [diff]
    · rw [zero_pow (inverseCost_pos _ _ _).ne']
      exact norm_nonneg _
  let ε := δ ^ 8 / 2
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1/2 := div_le_div_of_nonneg_right (pow_le_one₀ hd hd') (by norm_num)
  obtain ⟨H,T,g,hg,ht,hi,hw⟩ := large_layer hb hc hb' hf he he'
    (by unfold ε; linarith)
  obtain ⟨q,hq,hcorr⟩ := from_layer hm hexp he hf hg ht hi hw
  refine ⟨q,hq,?_⟩
  rw [inverseCost, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) (small_power (hu.trans (not_le.mp hn).le)) _).trans
    hcorr

omit [Fintype X] in
lemma space_exponent (hexp : ∀ x : X, m • x = 0) (u : Space X) : m • u = 0 := by
  ext x
  · exact hexp _
  · change (m • u.2) x = (0 : AddChar X ℂ) x
    rw [AddChar.nsmul_apply, ← AddChar.map_nsmul_eq_pow, hexp, AddChar.map_zero_eq_one,
      AddChar.zero_apply]

/-- Dimension-free inversion with only the two generic inputs, in the
same universe as the input group. -/
theorem bounded_inverse.{u}
    (hb : ∀ (Y : Type u) [AddCommGroup Y] [Fintype Y], BSG Y b)
    (hc : ∀ (Y : Type u) [AddCommGroup Y] [Fintype Y],
      (∀ y : Y, m • y = 0) → Marton Y c)
    (hb' : 0 < b) (hm : 0 < m) :
    ∃ C : ℕ, 0 < C ∧ ∀ (W : Type u) [AddCommGroup W] [Fintype W],
      (∀ x : W, m • x = 0) → Inverse W C := by
  refine ⟨inverseCost m b c, inverseCost_pos _ _ _, ?_⟩
  intro W _ _ he
  exact inverse_of_graph_inputs (hb _) (hc _ (space_exponent he)) hb' hm he

end
end FourAnalysis.Inversion
