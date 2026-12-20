import FiniteHeightGrids.Recover

/-!
Attainment and strict improvement for arbitrary finite positive weights
and arbitrary finite budgets. The cost cut is normalized to one. The
exponents need not be conjugate in these statements.
-/

noncomputable section
namespace FiniteHeightGrids

variable {I : Type} [Fintype I] [DecidableEq I]
variable {m : I → ℕ} {p q : ℝ} {w : I → ℝ}

def raiseBudget (m : I → ℕ) (j : I) (i : I) := m i + if i = j then 1 else 0

def optimum (p q : ℝ) (w : I → ℝ) (m : I → ℕ) := (sSup (values p q w m)) ^ p

theorem attained [Nonempty I] (hp : 1 < p) (hq : 1 < q) (hw : ∀ i, 0 < w i)
    (hm : ∀ i, 0 < m i) :
    ∃ x : ℝ, 0 < x ∧ IsGreatest (values p q w m) x := by
  obtain ⟨x,hx,h₀⟩ := baseline hq hw hm p
  obtain ⟨a,ha,he⟩ := values_compress hp hq hw hm hx
  obtain ⟨b,hb,hh⟩ := body_max hp hq w (locate m) ⟨a,ha⟩
  have hy : 0 < objective p w b := h₀.trans_le (he.symm.le.trans (hh a ha))
  refine ⟨_,hy,recover hp hb hy,?_⟩
  intro z hz
  obtain ⟨c,hc,hc'⟩ := values_compress hp hq hw hm hz
  exact hc'.symm.le.trans (hh c hc)

theorem improve_value [Nontrivial I] (hp : 1 < p) (hq : 1 < q) (hw : ∀ i, 0 < w i)
    (hm : ∀ i, 0 < m i) {x : ℝ} (hx : x ∈ values p q w m)
    (hx' : 0 < x) (j : I) :
    ∃ y ∈ values p q w (raiseBudget m j), x < y := by
  obtain ⟨R,fR,nR,μ,h,A,ha,hA,hc,he⟩ := hx
  obtain ⟨B,hB,S,fS,ν,g,hg,_,hcost,hgain⟩ := strict_column hp hq hw ha hm hA j
  rw [he] at hgain
  have hs : Nonempty S := by
    by_contra! hs
    have h₀ := hx'.trans hgain
    simp [objective] at h₀
  exact ⟨_,⟨S,fS,hs,ν,g,B,hg,hB,(hcost 1).mp hc,rfl⟩,hgain⟩

theorem optimum_strict [Nontrivial I] (hp : 1 < p) (hq : 1 < q)
    (hw : ∀ i, 0 < w i) (hm : ∀ i, 0 < m i) (j : I) :
    optimum p q w m < optimum p q w (raiseBudget m j) := by
  obtain ⟨x,hx,hmax⟩ := attained hp hq hw hm
  obtain ⟨y,hy,hxy⟩ := improve_value hp hq hw hm hmax.1 hx j
  have hm' (i : I) : 0 < raiseBudget m j i := (hm i).trans_le (Nat.le_add_right _ _)
  obtain ⟨z,_,hmax'⟩ := attained hp hq hw hm'
  rw [optimum,optimum,hmax.csSup_eq,hmax'.csSup_eq]
  exact Real.rpow_lt_rpow hx.le (hxy.trans_le (hmax'.2 hy)) (zero_lt_one.trans hp)

end FiniteHeightGrids
