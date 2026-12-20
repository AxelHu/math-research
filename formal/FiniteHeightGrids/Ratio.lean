import FiniteHeightGrids.Scaling

/-!
Equivalence with the original powered quotient on finite probability
spaces. The allowed sets of levels are arbitrary and can be shared by
the columns. No bound on the number of rows is used in either class.
-/

noncomputable section
namespace FiniteHeightGrids

variable {I : Type} [Fintype I] [DecidableEq I] {p q x y : ℝ} {w : I → ℝ}
variable {allowed : (I → Finset ℝ) → Prop}

def limited (p q : ℝ) (w : I → ℝ) (allowed : (I → Finset ℝ) → Prop) : Set ℝ :=
  {x | ∃ R : Type, ∃ _ : Fintype R, ∃ _ : Nonempty R,
    ∃ (μ : R → ℝ) (h : R → I → ℝ) (A : I → Finset ℝ),
    Valid μ h A ∧ allowed A ∧ bounded q 1 (effective μ h) ∧
    objective p w (effective μ h) = x}

def quotients (p q : ℝ) (w : I → ℝ) (allowed : (I → Finset ℝ) → Prop) : Set ℝ :=
  {y | ∃ R : Type, ∃ _ : Fintype R, ∃ _ : Nonempty R,
    ∃ (μ : R → ℝ) (h : R → I → ℝ) (A : I → Finset ℝ) (D : ℝ),
    Valid μ h A ∧ allowed A ∧ (∑ r, μ r) = 1 ∧ 0 < D ∧
    bounded q D (effective μ h) ∧ (∃ s, expense q (assign (effective μ h) s) = D) ∧
    (objective p w (effective μ h) / D^q⁻¹)^p = y}

theorem quotient_le (hp : 1 < p) (hq : 1 < q) (hw : ∀ i, 0 < w i)
    (hx : IsGreatest (limited p q w allowed) x) (hy : y ∈ quotients p q w allowed) :
    y ≤ x^p := by
  obtain ⟨R,fR,nR,μ,h,A,D,ha,hA,_,hD,hc,_,rfl⟩ := hy
  let t := (D^q⁻¹)⁻¹
  have ht : 0 < t := inv_pos.mpr (Real.rpow_pos_of_pos hD _)
  have he : t^q*D=1 := by
    unfold t
    rw [Real.inv_rpow (Real.rpow_nonneg hD.le _),
      Real.rpow_inv_rpow hD.le (zero_lt_one.trans hq).ne',inv_mul_cancel₀ hD.ne']
  have hc' := scaled_bound ha ht hc
  rw [he] at hc'
  have hm : t * objective p w (effective μ h) ∈ limited p q w allowed :=
    ⟨R,fR,nR,rescale t μ,h,A,ha.rescaleMass ht,hA,hc',scaled_objective hp hw ha ht⟩
  have hn : 0 ≤ objective p w (effective μ h) :=
    Finset.sum_nonneg fun r _ => (root_pos hw (ha.eff r) (ha.eff_live r) p).le
  rw [div_eq_mul_inv,mul_comm]
  exact Real.rpow_le_rpow (mul_nonneg ht.le hn) (hx.2 hm) (zero_lt_one.trans hp).le

theorem quotient_max [Nonempty I] (hp : 1 < p) (hq : 1 < q) (hw : ∀ i, 0 < w i)
    (hx : IsGreatest (limited p q w allowed) x) (hx' : 0 < x) :
    IsGreatest (quotients p q w allowed) (x^p) := by
  refine ⟨?_,fun _ hy => quotient_le hp hq hw hx hy⟩
  obtain ⟨R,fR,nR,μ,h,A,ha,hA,hc,he⟩ := hx.1
  obtain ⟨D,hD,hb,s,hs⟩ := best_cost ha q
  have hμ : 0 < ∑ r, μ r := Finset.sum_pos (fun r _ => ha.mass r) Finset.univ_nonempty
  let t := (∑ r, μ r)⁻¹
  have ht : 0 < t := inv_pos.mpr hμ
  have htq := Real.rpow_pos_of_pos ht q
  have hd := Real.rpow_pos_of_pos hD q⁻¹
  have hm : ∑ r, rescale t μ r = 1 := by
    simp only [rescale,← Finset.mul_sum,t,inv_mul_cancel₀ hμ.ne']
  have hy : (x / D^q⁻¹)^p ∈ quotients p q w allowed := by
    refine ⟨R,fR,nR,rescale t μ,h,A,t^q * D,ha.rescaleMass ht,hA,hm,mul_pos htq hD,
      scaled_bound ha ht hb,⟨s,?_⟩,?_⟩
    · rw [scaled_expense ha ht,hs]
    · rw [scaled_objective hp hw ha ht,he,Real.mul_rpow htq.le hD.le,
        Real.rpow_rpow_inv ht.le (zero_lt_one.trans hq).ne',mul_div_mul_left _ _ ht.ne']
  have hd' : D^q⁻¹ ≤ 1 :=
    Real.rpow_le_one hD.le (hs.symm.le.trans (hc s)) (inv_pos.mpr (zero_lt_one.trans hq)).le
  have hl : x ≤ x / D^q⁻¹ := (le_div_iff₀ hd).mpr
    (mul_le_of_le_one_right hx'.le hd')
  have hu := quotient_le hp hq hw hx hy
  rwa [le_antisymm hu (Real.rpow_le_rpow hx'.le hl (zero_lt_one.trans hp).le)] at hy

def budget (m : I → ℕ) (A : I → Finset ℝ) := ∀ i, (A i).card ≤ m i

theorem quotient_attained [Nonempty I] {m : I → ℕ} (hp : 1 < p)
    (hq : 1 < q) (hw : ∀ i, 0 < w i) (hm : ∀ i, 0 < m i) :
    IsGreatest (quotients p q w (budget m)) (optimum p q w m) := by
  obtain ⟨x,hx,hmx⟩ := attained hp hq hw hm
  rw [optimum,hmx.csSup_eq]
  exact quotient_max hp hq hw hmx hx

end FiniteHeightGrids
