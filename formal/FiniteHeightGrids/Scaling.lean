import FiniteHeightGrids.Attainment

/-!
Exact normalizations for the mixture and for the maximizing assignment.
They allow unrestricted finite masses under a unit cost bound to be
replaced by probability masses with the original quotient.
-/

noncomputable section
namespace FiniteHeightGrids

variable {R I : Type} [Fintype R] [Fintype I] [DecidableEq I]
variable {μ : R → ℝ} {h : R → I → ℝ} {A : I → Finset ℝ}
variable {p q t D : ℝ} {w : I → ℝ}

def rescale (t : ℝ) (μ : R → ℝ) (r : R) := t * μ r

omit [Fintype R] [Fintype I] [DecidableEq I] in
theorem Valid.rescaleMass (ha : Valid μ h A) (ht : 0 < t) :
    Valid (rescale t μ) h A :=
  ⟨fun r => mul_pos ht (ha.mass r),ha.nonneg,ha.live,ha.fits⟩

omit [DecidableEq I] in
theorem scaled_objective (hp : 1 < p) (hw : ∀ i, 0 < w i) (ha : Valid μ h A)
    (ht : 0 < t) :
    objective p w (effective (rescale t μ) h) = t * objective p w (effective μ h) := by
  rw [objective,objective,Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have he : effective (rescale t μ) h r = fun i => t * effective μ h r i := by
    ext i
    simp only [effective,rescale,mul_assoc]
  rw [he,root_scale hp hw (ha.eff r) ht.le]

omit [Fintype I] in
theorem scaled_assignment (μ : R → ℝ) (h : R → I → ℝ) (s : R → I) (t : ℝ) (i : I) :
    assign (effective (rescale t μ) h) s i = t * assign (effective μ h) s i := by
  rw [assign,assign,Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [take,effective,rescale,mul_assoc,mul_ite,mul_zero]

theorem scaled_expense (ha : Valid μ h A) (ht : 0 < t) (s : R → I) (q : ℝ) :
    expense q (assign (effective (rescale t μ) h) s) =
      t^q * expense q (assign (effective μ h) s) := by
  simp only [expense,moment,Finset.mul_sum,one_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [scaled_assignment,Real.mul_rpow ht.le (assign_nonneg ha.eff s i)]

theorem scaled_bound (ha : Valid μ h A) (ht : 0 < t)
    (hc : bounded q D (effective μ h)) :
    bounded q (t^q * D) (effective (rescale t μ) h) := by
  intro s
  rw [scaled_expense ha ht]
  exact mul_le_mul_of_nonneg_left (hc s) (Real.rpow_nonneg ht.le _)

theorem best_cost [Nonempty R] [Nonempty I] (ha : Valid μ h A) (q : ℝ) :
    ∃ D > 0, bounded q D (effective μ h) ∧
      ∃ s, expense q (assign (effective μ h) s) = D := by
  classical
  obtain ⟨s,_,hs⟩ := Finset.exists_max_image Finset.univ
    (fun s : R → I => expense q (assign (effective μ h) s)) Finset.univ_nonempty
  refine ⟨_,?_,fun u => hs u (Finset.mem_univ u),s,rfl⟩
  obtain ⟨r⟩ := ‹Nonempty R›
  obtain ⟨j,hj⟩ := ha.eff_live r
  let t : R → I := fun _ => j
  have hh : 0 < assign (effective μ h) t j := by
    simp only [assign,take,t,if_true]
    exact hj.trans_le (Finset.single_le_sum (fun u _ => ha.eff u j) (Finset.mem_univ r))
  exact (moment_pos (fun _ : I => zero_lt_one) (assign_nonneg ha.eff t)
    ⟨j,hh⟩ q).trans_le (hs t (Finset.mem_univ t))

end FiniteHeightGrids
