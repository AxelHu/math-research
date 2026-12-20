import FiniteHeightGrids.SharedMax

/-!
A direct statement in terms of the physical levels hᵢ, row probabilities
and the greatest score of an assignment. There are no effective
coefficients or implicit normalizations in this formulation.
-/

noncomputable section
namespace FiniteHeightGrids

variable {I : Type} [Fintype I] [DecidableEq I]
variable {p q : ℝ} {w : I → ℝ} {k : ℕ} {m : I → ℕ}

def direct (p q : ℝ) (w : I → ℝ) (allowed : (I → Finset ℝ) → Prop) : Set ℝ :=
  {y | ∃ R : Type, ∃ _ : Fintype R, ∃ _ : Nonempty R,
    ∃ (μ : R → ℝ) (h : R → I → ℝ) (A : I → Finset ℝ) (D : ℝ),
    (∀ r, 0 < μ r) ∧ (∑ r, μ r) = 1 ∧
    (∀ r i, 0 ≤ h r i) ∧ (∀ r, ∃ i, 0 < h r i) ∧
    (∀ r i, h r i = 0 ∨ h r i ∈ A i) ∧ allowed A ∧ 0 < D ∧
    (∀ s : R → I, (∑ i, (∑ r, if s r = i then μ r * h r i else 0)^q) ≤ D) ∧
    (∃ s : R → I, (∑ i, (∑ r, if s r = i then μ r * h r i else 0)^q) = D) ∧
    ((∑ r, μ r * (∑ i, w i * h r i ^ p)^p⁻¹) / D^q⁻¹)^p = y}

theorem direct_eq (hp : 1 < p) (hw : ∀ i, 0 < w i)
    (q : ℝ) (allowed : (I → Finset ℝ) → Prop) :
    direct p q w allowed = quotients p q w allowed := by
  have hj {R : Type} [Fintype R] {μ : R → ℝ} {h : R → I → ℝ} {A : I → Finset ℝ}
      (ha : Valid μ h A) :
      objective p w (effective μ h) = ∑ r, μ r * (∑ i, w i * h r i ^ p)^p⁻¹ :=
    Finset.sum_congr rfl fun r _ => root_scale hp hw (ha.nonneg r) (ha.mass r).le
  ext y
  constructor
  · rintro ⟨R,fR,nR,μ,h,A,D,hm,h₁,hn,hl,hf,hA,hD,hc,he,hv⟩
    have ha : Valid μ h A := ⟨hm,hn,hl,hf⟩
    refine ⟨R,fR,nR,μ,h,A,D,ha,hA,h₁,hD,?_,?_,?_⟩
    · simpa only [bounded,expense,moment,assign,take,effective,one_mul] using hc
    · simpa only [expense,moment,assign,take,effective,one_mul] using he
    · rwa [hj ha]
  · rintro ⟨R,fR,nR,μ,h,A,D,ha,hA,h₁,hD,hc,he,hv⟩
    refine ⟨R,fR,nR,μ,h,A,D,ha.mass,h₁,ha.nonneg,ha.live,ha.fits,hA,hD,?_,?_,?_⟩
    · simpa only [bounded,expense,moment,assign,take,effective,one_mul] using hc
    · simpa only [expense,moment,assign,take,effective,one_mul] using he
    · rwa [hj ha] at hv

theorem finite_columns [Nontrivial I] (hp : 1 < p) (hq : 1 < q)
    (hw : ∀ i, 0 < w i) (hm : ∀ i, 0 < m i) (j : I) :
    ∃ x y, IsGreatest (direct p q w (budget m)) x ∧
      IsGreatest (direct p q w (budget (raiseBudget m j))) y ∧ x < y := by
  rw [direct_eq hp hw,direct_eq hp hw]
  have hm' (i : I) : 0 < raiseBudget m j i := (hm i).trans_le (Nat.le_add_right _ _)
  exact ⟨_,_,quotient_attained hp hq hw hm,quotient_attained hp hq hw hm',
    optimum_strict hp hq hw hm j⟩

theorem finite_shared [Nontrivial I] (hp : 1 < p) (hq : 1 < q)
    (hw : ∀ i, 0 < w i) (hk : 0 < k) :
    ∃ x y, IsGreatest (direct p q w (common k)) x ∧
      IsGreatest (direct p q w (common (k+1))) y ∧ x < y := by
  rw [direct_eq hp hw,direct_eq hp hw]
  exact ⟨_,_,shared_quotient hp hq hw hk,shared_quotient hp hq hw (Nat.succ_pos k),
    shared_strict hp hq hw hk⟩

end FiniteHeightGrids
