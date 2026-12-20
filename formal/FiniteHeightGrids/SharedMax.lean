import FiniteHeightGrids.Shared

/-!
Attainment for a common alphabet, and improvement even for a model
without mixed rows. In that case one may fill all zeros of a column
at the new, sufficiently small, common level.
-/

noncomputable section
namespace FiniteHeightGrids
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {p q : ℝ} {w : I → ℝ}

def commonOptimum (p q : ℝ) (w : I → ℝ) (k : ℕ) :=
  (sSup (limited p q w (common k))) ^ p

theorem shared_baseline [Nonempty I] (hq : 1 < q) (hw : ∀ i, 0 < w i)
    (hk : 0 < k) (p : ℝ) :
    ∃ x ∈ limited p q w (common k), 0 < x := by
  let μ : Unit → ℝ := fun _ => 1
  let h : Unit → I → ℝ := fun _ _ => 1
  let A : I → Finset ℝ := fun _ => {1}
  have ha : Valid μ h A :=
    ⟨fun _ => zero_lt_one,fun _ _ => zero_le_one,
      fun _ => ⟨Classical.arbitrary I,zero_lt_one⟩,fun _ _ => Or.inr (by simp [A,h])⟩
  have hc : bounded q 1 (effective μ h) := by
    intro s
    unfold expense moment
    rw [Finset.sum_eq_single (s ())]
    · simp [assign,take,effective,μ,h]
    · intro i _ hi
      simp [assign,take,Ne.symm hi,Real.zero_rpow (zero_lt_one.trans hq).ne']
    · simp
  have hA : common k A := ⟨{1},by simpa using hk,rfl⟩
  refine ⟨objective p w (effective μ h),⟨Unit,inferInstance,inferInstance,μ,h,A,ha,hA,hc,rfl⟩,
    ?_⟩
  simpa only [objective,Fintype.sum_unique] using root_pos hw (ha.eff ()) (ha.eff_live ()) p

theorem shared_attained [Nonempty I] (hp : 1 < p) (hq : 1 < q)
    (hw : ∀ i, 0 < w i) (hk : 0 < k) :
    ∃ x : ℝ, 0 < x ∧ IsGreatest (limited p q w (common k)) x := by
  obtain ⟨x,hx,h₀⟩ := shared_baseline hq hw hk p
  obtain ⟨a,ha,he⟩ := shared_compress hp hq hw hk hx
  obtain ⟨b,hb,hh⟩ := body_max hp hq w (sharedSlot I k) ⟨a,ha⟩
  have hy : 0 < objective p w b := h₀.trans_le (he.symm.le.trans (hh a ha))
  refine ⟨_,hy,shared_recover hp hb hy,?_⟩
  intro z hz
  obtain ⟨c,hc,hc'⟩ := shared_compress hp hq hw hk hz
  exact hc'.symm.le.trans (hh c hc)

theorem shared_quotient [Nonempty I] (hp : 1 < p) (hq : 1 < q)
    (hw : ∀ i, 0 < w i) (hk : 0 < k) :
    IsGreatest (quotients p q w (common k)) (commonOptimum p q w k) := by
  obtain ⟨x,hx,hmx⟩ := shared_attained hp hq hw hk
  rw [commonOptimum,hmx.csSup_eq]
  exact quotient_max hp hq hw hmx hx

theorem shared_advance [Nontrivial I] {R : Type} [Fintype R] [Nonempty R]
    {μ : R → ℝ} {h : R → I → ℝ} {B : Finset ℝ}
    (hp : 1 < p) (hq : 1 < q) (hw : ∀ i, 0 < w i) (ha : Valid μ h (fun _ => B)) :
    ∃ B' : Finset ℝ, B'.card ≤ B.card + 1 ∧ improves p q w μ h (fun _ => B') := by
  by_cases hm : ∃ r j i, 0 < h r j ∧ 0 < h r i ∧ i ≠ j
  · exact shared_split hp hq hw ha hm
  obtain ⟨r⟩ := ‹Nonempty R›
  obtain ⟨i,hi⟩ := ha.live r
  obtain ⟨j,hj⟩ := exists_ne i
  have hz : h r j = 0 := by
    by_contra he
    exact hm ⟨r,i,j,hi,lt_of_le_of_ne (ha.nonneg r j) (Ne.symm he),hj⟩
  obtain ⟨t,_,S,fS,ν,g,hg,hmass,hc,hgain⟩ := fill_improves hp hq hw ha ⟨r,hz⟩
  refine ⟨insert t B,Finset.card_insert_le t B,S,fS,ν,g,?_,hmass,hc,hgain⟩
  refine ⟨hg.mass,hg.nonneg,hg.live,?_⟩
  intro u a
  rcases hg.fits u a with hu|hu
  · exact Or.inl hu
  · right
    unfold enlarged at hu
    split at hu
    · exact hu
    · exact Finset.mem_insert_of_mem hu

theorem shared_strict [Nontrivial I] (hp : 1 < p) (hq : 1 < q)
    (hw : ∀ i, 0 < w i) (hk : 0 < k) :
    commonOptimum p q w k < commonOptimum p q w (k+1) := by
  obtain ⟨x,hx,hmax⟩ := shared_attained hp hq hw hk
  obtain ⟨z,_,hmax'⟩ := shared_attained hp hq hw (Nat.succ_pos k)
  obtain ⟨R,fR,nR,μ,h,A,ha,⟨B,hB,rfl⟩,hc,he⟩ := hmax.1
  obtain ⟨B',hh,S,fS,ν,g,hg,_,hcost,hgain⟩ := shared_advance hp hq hw ha
  rw [he] at hgain
  have hs : Nonempty S := by
    by_contra! hs
    have h₀ := hx.trans hgain
    simp [objective] at h₀
  have hB' := hh.trans (Nat.add_le_add_right hB 1)
  have hv : objective p w (effective ν g) ∈ limited p q w (common (k+1)) :=
    ⟨S,fS,hs,ν,g,fun _ => B',hg,⟨B',hB',rfl⟩,(hcost 1).mp hc,rfl⟩
  rw [commonOptimum,commonOptimum,hmax.csSup_eq,hmax'.csSup_eq]
  exact Real.rpow_lt_rpow hx.le (hgain.trans_le (hmax'.2 hv)) (zero_lt_one.trans hp)

end FiniteHeightGrids
