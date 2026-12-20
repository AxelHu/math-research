import FiniteHeightGrids.Budget

/-!
Finite probability models, with free zeros and specified sets of
permitted positive levels. An improvement keeps both mass and cost,
so it also improves the powered ratio at conjugate exponents.
-/

noncomputable section
namespace FiniteHeightGrids

universe u v
variable {R : Type u} {I : Type v} {μ : R → ℝ} {h : R → I → ℝ}
variable {A : I → Finset ℝ} {p q z : ℝ} {w d : I → ℝ}

structure Valid (μ : R → ℝ) (h : R → I → ℝ) (A : I → Finset ℝ) : Prop where
  mass : ∀ r, 0 < μ r
  nonneg : ∀ r i, 0 ≤ h r i
  live : ∀ r, ∃ i, 0 < h r i
  fits : ∀ r i, h r i = 0 ∨ h r i ∈ A i

theorem Valid.eff (ha : Valid μ h A) (r : R) (i : I) :
    0 ≤ effective μ h r i := mul_nonneg (ha.mass r).le (ha.nonneg r i)

theorem Valid.eff_live (ha : Valid μ h A) (r : R) :
    ∃ i, 0 < effective μ h r i := by
  obtain ⟨i,hi⟩ := ha.live r
  exact ⟨i,mul_pos (ha.mass r) hi⟩

theorem Valid.split (ha : Valid μ h A) (hd : ∀ i, d i = 0 ∨ d i = 1 ∨ d i = -1)
    (z : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Valid (halfMass μ) (newLevels h (mask h d z) t) (alphabet A d z t) := by
  have hs (u : R × Bool) (i : I) :
      0 < 2 * scale t (mask h d z u.1 i) u.2 :=
    mul_pos two_pos (scale_pos ht.1 ht.2 (mask_bounds h z hd u.1 i) u.2)
  refine ⟨fun u => half_pos (ha.mass u.1),
    fun u i => mul_nonneg (hs u i).le (ha.nonneg u.1 i),?_,mask_coverage t z ha.fits hd⟩
  intro u
  obtain ⟨i,hi⟩ := ha.live u.1
  exact ⟨i,mul_pos (hs u i) hi⟩

variable [Fintype R] [Fintype I] [DecidableEq I]

def improves (p q : ℝ) (w : I → ℝ) (μ : R → ℝ) (h : R → I → ℝ) (B : I → Finset ℝ) :=
  ∃ S : Type u, ∃ _ : Fintype S, ∃ (ν : S → ℝ) (g : S → I → ℝ),
    Valid ν g B ∧ (∑ s, ν s) = ∑ r, μ r ∧
    sameCost q (effective μ h) (effective ν g) ∧
    objective p w (effective μ h) < objective p w (effective ν g)

theorem improve_mask [Nonempty I] (hp : 1 < p) (hq : 1 < q) (hw : ∀ i, 0 < w i)
    (ha : Valid μ h A) (hd : ∀ i, d i = 0 ∨ d i = 1 ∨ d i = -1)
    (hm : ∃ r i j, 0 < h r i ∧ 0 < h r j ∧ mask h d z r i ≠ mask h d z r j) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, improves p q w μ h (alphabet A d z t) := by
  obtain ⟨r,i,j,hi,hj,hn⟩ := hm
  obtain ⟨t,ht,hc,hg⟩ := improving_split hp hq hw ha.eff ha.eff_live (mask_bounds h z hd)
    ⟨r,i,j,mul_pos (ha.mass r) hi,mul_pos (ha.mass r) hj,hn⟩
  refine ⟨t,ht,R × Bool,inferInstance,halfMass μ,newLevels h (mask h d z) t,
    ha.split hd z ht,same_mass μ,?_⟩
  rw [halves_factor]
  exact ⟨hc,hg⟩

end FiniteHeightGrids
