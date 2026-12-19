import PeakFlat.AffineWindowLaw
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Bounded first-prefix recursion as a finite weighted list. Duplicate
states are retained as different prefixes, exactly as in the manuscript. -/
noncomputable section
namespace PeakFlat.FirstStoppedMixture
open Filter Topology
variable {S : Type*}

def stoppedLeaves {R : Type*} [Monoid R] (stop : S→Bool) (p : S→List (R×S)) : ℕ→S→List (R×S)
  | 0,s=>[(1,s)]
  | n+1,s=>if stop s then [(1,s)]
    else (p s).flatMap (fun q=>(stoppedLeaves stop p n q.2).map (fun u=>(q.1*u.1,u.2)))

theorem stoppedLeaves_sums_recursion {R E : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
    (stop : S→Bool) (p : S→List (R×S)) (f : S→E)
    (h : ∀ s,stop s=false → f s=((p s).map fun q=>q.1 • f q.2).sum) :
    ∀ n s, ((stoppedLeaves stop p n s).map (fun q=>q.1 • f q.2)).sum=f s := by
  intro n
  induction n with
  | zero => intro s; simp [stoppedLeaves]
  | succ n ih =>
    intro s
    cases hs : stop s with
    | true => simp [stoppedLeaves,hs]
    | false =>
      simp only [stoppedLeaves,hs,Bool.false_eq_true,if_false]
      rw [h s hs]
      rw [List.map_flatMap]
      have hSum (l : List (R×S)) (g : R×S→List E) :
          (l.flatMap g).sum=(l.map fun q=>(g q).sum).sum := by
        induction l with
        | nil => simp
        | cons q qs hq => simp only [List.flatMap_cons,List.sum_append,hq,List.map_cons,List.sum_cons]
      rw [hSum]
      congr 1
      apply List.map_congr_left
      intro q _
      simp only [List.map_map]
      change ((stoppedLeaves stop p n q.2).map (fun u=>(q.1*u.1) • f u.2)).sum=q.1 • f q.2
      have he (l : List (R×S)) :
          ((l.map fun u=>(q.1*u.1) • f u.2)).sum=q.1 • ((l.map fun u=>u.1 • f u.2)).sum := by
        induction l with
        | nil => simp
        | cons z zs hz => simp only [List.map_cons,List.sum_cons,hz,smul_add]; rw [mul_smul]
      rw [he,ih]

theorem stoppedLeaves_nonneg
    (stop : S→Bool) (p : S→List (ℝ×S))
    (h : ∀ s q,q∈p s → 0≤q.1) :
    ∀ n s u,u∈stoppedLeaves stop p n s → 0≤u.1 := by
  intro n
  induction n with
  | zero => intro s u hu; simp [stoppedLeaves] at hu; subst u; norm_num
  | succ n ih =>
    intro s u hu
    cases hs : stop s with
    | true =>
      simp [stoppedLeaves,hs] at hu
      subst u
      norm_num
    | false =>
      simp only [stoppedLeaves,hs,Bool.false_eq_true,if_false,List.mem_flatMap,List.mem_map] at hu
      obtain ⟨q,hq,r,hr,rfl⟩ := hu
      exact mul_nonneg (h s q hq) (ih _ _ hr)

theorem stoppedLeaves_are_terminal_above_safety_margin
    (p : S→List (ℝ×S)) (scl : S→ℝ)
    {a β ρ : ℝ} (ha : 0<a) (hβ : 0≤β)
    (hStep : ∀ s q,q∈p s → a*scl s≤scl q.2 ∧ scl q.2≤β*scl s)
    (n : ℕ) (s : S) (hLower : a*ρ≤scl s)
    (hDepth : β^n*scl s≤ρ) :
    ∀ q∈stoppedLeaves (fun s=>decide (scl s≤ρ)) p n s,a*ρ≤scl q.2 ∧ scl q.2≤ρ := by
  classical
  induction n generalizing s with
  | zero =>
    intro q hq
    simp [stoppedLeaves] at hq
    subst q
    exact ⟨hLower,by simpa using hDepth⟩
  | succ n ih =>
    intro u hu
    by_cases hs : scl s≤ρ
    · simp [stoppedLeaves,hs] at hu
      subst u
      exact ⟨hLower,hs⟩
    · simp only [stoppedLeaves,decide_eq_true_eq,hs,if_false,List.mem_flatMap,List.mem_map] at hu
      obtain ⟨q,hq,r,hr,rfl⟩ := hu
      have hL : a*ρ≤scl q.2 :=
        (mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hs)) ha.le).trans (hStep _ _ hq).1
      have hD : β^n*scl q.2≤ρ :=
        (mul_le_mul_of_nonneg_left (hStep _ _ hq).2 (pow_nonneg hβ _)).trans
          (by rw [←mul_assoc,←pow_succ]; exact hDepth)
      exact ih _ hL hD r hr


/-- One common finite depth suffices for arbitrarily many initial states
with a common upper bound on their starting scale. -/
theorem exists_uniform_stopping_depth {β ρ U : ℝ}
    (hβ : 0≤β) (hβ₁ : β<1) (hρ : 0<ρ) :
    ∃ N : ℕ,∀ s≤U,β^N*s≤ρ := by
  have h : Tendsto (fun n : ℕ=>β^n*U) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ hβ₁).mul_const U
  obtain ⟨n,hn⟩ := (h.eventually_lt_const hρ).exists
  exact ⟨n,fun _ hs=>(mul_le_mul_of_nonneg_left hs (pow_nonneg hβ _)).trans hn.le⟩

#print axioms stoppedLeaves_sums_recursion
#print axioms stoppedLeaves_are_terminal_above_safety_margin
end PeakFlat.FirstStoppedMixture
