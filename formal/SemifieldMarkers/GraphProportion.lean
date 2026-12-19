import SemifieldMarkers.GraphAssembly
import SemifieldMarkers.FixedBudget

namespace SemifieldMarkers.GraphProportion

open SemifieldMarkers.FiniteGeometry SemifieldMarkers.GraphAssembly

variable {k U V Z W : Type*} [Field k] [Fintype k]
  [AddCommGroup U] [Module k U] [Fintype U]
  [AddCommGroup V] [Module k V] [Finite V]
  [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W] [Finite W]

variable (g : Graphs k U V Z W)
variable {p a b t s q r m : ℕ} [Fact p.Prime] [Algebra (ZMod p) k]
variable [Module (ZMod p) V]
variable (cfg : Marking (k := k) (U := U) (V := V) p a b t s q)

variable (eH : g.H ≃ₗ[k] (Fin r → k)) (eU : U ≃ₗ[k] (Fin m → k))

include eH eU in
omit [Fintype U] [Finite V] [Finite W] in
/-- A fixed positive bracket in the original finite theorem gives
a positive proportion of the q^(r+m) candidate differences. -/
theorem graph_proportion_of_density {d u : ℕ} {ρ N : ℝ}
    (hρ : 0 < ρ) (hr : 0 < r) (hu : 1 ≤ u)
    (K η : ℝ)
    (hDensity :
      let α := (Nat.card cfg.keepLow : ℝ)/(Nat.card U : ℝ)
      let β := (Nat.card cfg.keepHigh : ℝ)/(p:ℝ)^t
      let ε := K/(Nat.card (NZDir g.H) : ℝ)+η
      ρ/3 ≤ α*β - Real.sqrt (α*β*(p:ℝ)^t*ε) - (q:ℝ) *
        ((SemifieldMarkers.Progressions.progressionCap p u (d*(2*t+s)) : ℝ)/(p:ℝ)^u))
    (hBound : lowerBound g cfg d u K η ≤ N) :
    (ρ / (6*((p:ℝ)^u-1)))*(Fintype.card k:ℝ)^(r+m) ≤ N := by
  classical
  let Q : ℝ := Fintype.card k
  have hq : 2 ≤ Q := by
    have hk : 1 < Fintype.card k := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
    change (2:ℝ) ≤ (Fintype.card k:ℝ)
    exact_mod_cast (show 2 ≤ Fintype.card k by omega)
  have hq1 : 1 ≤ Q := by linarith only [hq]
  have hr' : 2 ≤ Q^r := hq.trans (by
    simpa only [pow_one] using (pow_le_pow_right₀ hq1 (show 1 ≤ r from hr)))
  have hU : (Nat.card U : ℝ) = Q^m := by
    have hc : Fintype.card (Fin m → k) = Nat.card (Fin m → k) := Fintype.card_eq_nat_card
    rw [Nat.card_congr eU.toEquiv, ← hc]
    simp [Q]
  have hH : (Nat.card g.H : ℝ) = Q^r := by
    have hc : Fintype.card (Fin r → k) = Nat.card (Fin r → k) := Fintype.card_eq_nat_card
    rw [Nat.card_congr eH.toEquiv, ← hc]
    simp [Q]
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hDen : 0 < (p:ℝ)^u-1 := sub_pos.mpr (one_lt_pow₀ hp (by omega))
  have hM : 0 ≤ Q^m := by positivity
  have hR : 0 ≤ Q^r-1 := by linarith only [hr']
  have hCoef : Q^r/2*Q^m/((p:ℝ)^u-1) ≤ (Q^r-1)*Q^m/((p:ℝ)^u-1) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hr']) hM) hDen.le
  calc
    _ = (Q^r/2*Q^m/((p:ℝ)^u-1))*(ρ/3) := by change _*Q^(r+m)=_; rw [pow_add]; field_simp [hDen.ne']; ring
    _ ≤ ((Q^r-1)*Q^m/((p:ℝ)^u-1))*(ρ/3) := mul_le_mul_of_nonneg_right hCoef (by positivity)
    _ ≤ lowerBound g cfg d u K η := by
      unfold lowerBound
      rw [hU,hH]
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (mul_nonneg hR hM) hDen.le)
      simpa only [hU] using hDensity
    _ ≤ _ := hBound


/-- Fixed-budget analytic threshold at a field size Q. -/
def BudgetReady (p d t s L u : ℕ) (ρ c Q : ℝ) : Prop :=
  ∀ n r t' s' : ℕ, 0 < r → (n:ℝ) ≤ Q^c → t' ≤ t → s' ≤ s →
    ∀ α β ζ L' : ℝ, ρ ≤ α*β → 0 ≤ ζ → ζ ≤ (p:ℝ)^t → 0 ≤ L' → L' ≤ L →
      let η := min (1/2:ℝ) (1/(2:ℝ)^(d-1))
      let ε := (d:ℝ)*n*Q^(r-1)/(Q^r-1)+2*Q^(-η)
      let τ := (SemifieldMarkers.Progressions.progressionCap p u (d*(2*t'+s')) : ℝ)/(p:ℝ)^u
      ρ/3 ≤ α*β-Real.sqrt (α*β*ζ*ε)-L'*τ

theorem eventually_budgetReady (p d t s L : ℕ) (hp : 1 < p) (hd : 1 ≤ d)
    (ρ c : ℝ) (hρ : 0 < ρ) (hc : c ≤ 1/2) :
    ∃ u : ℕ, 1 ≤ u ∧ ∀ᶠ Q : ℝ in Filter.atTop, BudgetReady p d t s L u ρ c Q :=
  SemifieldMarkers.FixedBudget.fixed_density_bracket p d t s L hp hd ρ c hρ hc

include eH eU in
omit [Fintype U] [Finite V] [Finite W] in
/-- The manuscript's fixed-budget positive-proportion corollary:
use its common-difference finite bound at the fixed progression
dimension selected by eventually_budgetReady. -/
theorem fixed_budget_proportion {d u n L : ℕ} {α₀ c : ℝ}
    (hr : 0 < r) (hu : 1 ≤ u) (hα₀ : 0 < α₀)
    (hQ : (n:ℝ) ≤ (Fintype.card k:ℝ)^c) (hL : q ≤ L)
    (hα : α₀ ≤ (Nat.card cfg.keepLow : ℝ)/(Nat.card U : ℝ))
    (hHas : ∃ v, filterOf cfg v ∈ cfg.keepHigh)
    (hReady : BudgetReady p d t s L u (α₀/(p:ℝ)^t) c (Fintype.card k))
    (hFinite : ∃ t' : ℕ, t'≤t ∧ ∃ cfg' : Marking (k := k) (U := U) (V := V) p a b t' s q,
      cfg'.keepLow=cfg.keepLow ∧
      (∀ v, filterOf cfg v ∈ cfg.keepHigh ↔ filterOf cfg' v ∈ cfg'.keepHigh) ∧
      lowerBound g cfg' d u (d*n*Fintype.card k^(r-1) : ℕ)
        (2*(Fintype.card k : ℝ)^(-min (1/2:ℝ) (1/(2:ℝ)^(d-1)))) ≤
          (Nat.card (Common g cfg) : ℝ)) :
    ((α₀/(p:ℝ)^t) / (6*((p:ℝ)^u-1)))*(Fintype.card k:ℝ)^(r+m) ≤
      (Nat.card (Common g cfg) : ℝ) := by
  classical
  obtain ⟨t',ht',cfg',hLow,hKeep,hCount⟩ := hFinite
  have hp1 : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0:ℝ) < p := zero_lt_one.trans hp1
  have hρ : 0 < α₀/(p:ℝ)^t := div_pos hα₀ (pow_pos hp0 _)
  let α : ℝ := (Nat.card cfg'.keepLow : ℝ)/(Nat.card U : ℝ)
  let β : ℝ := (Nat.card cfg'.keepHigh : ℝ)/(p:ℝ)^t'
  have hβNonempty : 1 ≤ Nat.card cfg'.keepHigh := by
    obtain ⟨v,hv⟩ := hHas
    exact keepHigh_nonempty_if_vertex_kept cfg' ⟨v,(hKeep v).1 hv⟩
  have hPowers : (p:ℝ)^t' ≤ (p:ℝ)^t := pow_le_pow_right₀ hp1.le ht'
  have hBeta : 1/(p:ℝ)^t ≤ β :=
    (one_div_le_one_div_of_le (pow_pos hp0 _) hPowers).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hβNonempty) (pow_pos hp0 _).le)
  have hAlpha : α₀ ≤ α := by simpa only [α,hLow] using hα
  have hAB : α₀/(p:ℝ)^t ≤ α*β := by
    rw [div_eq_mul_inv,← one_div]
    exact mul_le_mul hAlpha hBeta (by positivity) (hα₀.le.trans hAlpha)
  have h := hReady n r t' s hr hQ ht' le_rfl α β ((p:ℝ)^t') (q:ℝ) hAB
    (by positivity) hPowers (Nat.cast_nonneg _) (by exact_mod_cast hL)
  have hDir := nonzero_direction_card g eH
  have hQ1 : 1 ≤ Fintype.card k := Fintype.card_pos
  have hSub : 1 ≤ Fintype.card k^r := one_le_pow₀ hQ1
  refine graph_proportion_of_density g cfg' eH eU hρ hr hu
    (d*n*Fintype.card k^(r-1) : ℕ)
    (2*(Fintype.card k : ℝ)^(-min (1/2:ℝ) (1/(2:ℝ)^(d-1)))) ?_ hCount
  dsimp only
  rw [hDir,Nat.cast_sub hSub]
  push_cast at h ⊢
  simpa only [α,β] using h

end SemifieldMarkers.GraphProportion
