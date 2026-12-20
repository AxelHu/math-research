import FiniteHeightGrids.Zeros

/-!
Filling zero entries in one column increases the unpowered objective
strictly, at the cost of at most one new positive level.
-/

noncomputable section
namespace FiniteHeightGrids
open Filter Topology
open scoped Classical

variable {R I : Type*} [Fintype R] [Fintype I] [DecidableEq I]
variable {μ : R → ℝ} {h : R → I → ℝ} {A : I → Finset ℝ}
variable {p q t : ℝ} {w : I → ℝ} {j : I}

def enlarged (A : I → Finset ℝ) (j : I) (t : ℝ) (i : I) :=
  if i = j then insert t (A i) else A i

omit [Fintype R] [Fintype I] in
theorem fill_le (h : R → I → ℝ) (j : I) (ht : 0 < t) (r : R) (i : I) :
    h r i ≤ fill h j t r i := by
  unfold fill
  split
  · rename_i he
    rw [he.2]
    exact ht.le
  · exact le_rfl

omit [Fintype R] [Fintype I] in
theorem Valid.enlarge (ha : Valid μ h A) (j : I) (ht : 0 < t) :
    Valid μ (fill h j t) (enlarged A j t) := by
  refine ⟨ha.mass,fun r i => (ha.nonneg r i).trans (fill_le h j ht r i),?_,?_⟩
  · intro r
    obtain ⟨i,hi⟩ := ha.live r
    exact ⟨i,hi.trans_le (fill_le h j ht r i)⟩
  · intro r i
    by_cases he : i = j
    · subst i
      by_cases hz : h r j = 0
      · simp [enlarged,fill,hz]
      · simp [enlarged,fill,hz,(ha.fits r j).resolve_left hz]
    · simpa [enlarged,fill,he] using ha.fits r i

theorem fill_gain (hp : 1 < p) (hw : ∀ i, 0 < w i) (ha : Valid μ h A)
    (hz : ∃ r, h r j = 0) (ht : 0 < t) :
    objective p w (effective μ h) < objective p w (effective μ (fill h j t)) := by
  have hp0 := zero_lt_one.trans hp
  have hb (r : R) := (moment_pos hw (ha.eff r) (ha.eff_live r) p).le
  have hle (r : R) (i : I) : effective μ h r i ≤ effective μ (fill h j t) r i :=
    mul_le_mul_of_nonneg_left (fill_le h j ht r i) (ha.mass r).le
  refine Finset.sum_lt_sum (fun r _ =>
    Real.rpow_le_rpow (hb r) (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ha.eff r i) (hle r i) hp0.le) (hw i).le)
      (inv_pos.mpr hp0).le) ?_
  obtain ⟨r,hr⟩ := hz
  have hj : effective μ h r j < effective μ (fill h j t) r j := by
    simp only [effective,fill,hr,if_true,eq_self, and_self,mul_zero]
    exact mul_pos (ha.mass r) ht
  exact ⟨r,Finset.mem_univ r,Real.rpow_lt_rpow (hb r)
    (moment_increase hp0 hw (ha.eff r) (hle r) ⟨j,hj⟩) (inv_pos.mpr hp0)⟩

theorem fill_improves (hp : 1 < p) (hq : 1 < q) (hw : ∀ i, 0 < w i)
    (ha : Valid μ h A) (hz : ∃ r, h r j = 0) :
    ∃ t > 0, improves p q w μ h (enlarged A j t) := by
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), sameCost q (effective μ h) (effective μ (fill h j t)) :=
    (fill_cost hq ha j).filter_mono nhdsWithin_le_nhds
  have hp' : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hc⟩ := (hp'.and he).exists
  exact ⟨t,ht,R,inferInstance,μ,fill h j t,ha.enlarge j ht,rfl,hc,fill_gain hp hw ha hz ht⟩

end FiniteHeightGrids
