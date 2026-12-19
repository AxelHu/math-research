import QuadraticRank.Lower

/-! Numerical deduction for any nonzero residual span, using only the
input estimates of Sections 2–4. The dimensions are viewed in ℝ. -/
noncomputable section
namespace QuadraticRank.Count

/-- On one maximum-dimensional stratum of relations, the rank, zero
multiplicity, skew-solution dimension, opposite-pair count and parameter
dimension satisfy the listed estimates. -/
def stratum (n l s c R : ℝ) : Prop :=
  ∃ m t h p δ : ℝ, 1 ≤ m ∧ m ≤ l ∧
    2*s ≤ m*(2*l-m-1) ∧ 0 ≤ t ∧ t ≤ m ∧
    4*h ≤ 2*t*(n-m) + (m-t)^2 ∧ 2*p ≤ m ∧
    δ ≤ m*(n+l-m) - 2*h + p ∧
    c*(m*n - m*(m-1)/2 - h) - δ + s ≤ R

/-- Numerical part of the sharp codimension bound. The last strict
inequality is the cost of a further, nontrivial CEF equation on the
background chart. On the homogeneous chart it is never needed. -/
theorem estimate {b u l ε c w R s codim : ℝ}
    (hu : 1 ≤ u) (hl : 1 ≤ l) (hju : l+ε ≤ u)
    (kind : ε = 0 ∧ 1 ≤ b ∨ ε = 1 ∧ b = 0)
    (hc : c = 1 ∨ c = 2 ∨ 3 ≤ c) (hw : w = 1 ∨ 2 ≤ w)
    (hs : 0 ≤ s) (cap : s ≤ M (l-1)) (hR : 0 ≤ R)
    (rel : 0 < s → stratum (l+b+ε-1) l s c R) :
    let A := rows b (u+w) (u+c) u
    let B := inputs b (u+w) (u+c) u
    let h := w*(u+b-1) + M w
    let d := l*(l+b+ε-1) - M (l-1)
    let price := normalized A h u (l+ε) l c d w R s
    price ≤ codim →
    (ε = 0 → l < u → s = 0 → price < codim) →
    min A B ≤ codim ∧ (codim ≤ min A B → s = 0 ∧ R = 0 ∧ l+ε = u) := by
  intro A B h d price bound extra
  let n := l+b+ε-1
  let θ := d/(l*n)
  have hn : l ≤ n := by unfold n; rcases kind with ⟨rfl,h⟩ | ⟨rfl,rfl⟩ <;> linarith
  have hl' : 0 < l := by linarith
  have hn' := hl'.trans_le hn
  have charged : d = θ*(l*n) := (div_mul_cancel₀ _ (mul_pos hl' hn').ne').symm
  have factor : 2*n*θ = 2*n-l+1 := by
    apply mul_left_cancel₀ hl'.ne'
    have eq : d = l*n - M (l-1) := rfl
    unfold M at eq
    linarith only [charged,eq]
  have two (he : c = 2) (pos : 0 < s) : s < R := by
    obtain ⟨m,t,h,p,δ,hm,hm',_,_,_,_,hp,strat,inc⟩ := rel pos
    rw [he] at inc
    exact Incidence.two_maps hm hn hp rfl strat inc
  have many (he : 3 ≤ c) (pos : 0 < s) : c*θ*s < R := by
    obtain ⟨m,t,h,p,δ,hm,hm',hsl,ht,htm,hj,hp,strat,inc⟩ := rel pos
    exact Incidence.many_maps he hm hm' hn factor hsl ht htm hj hp rfl strat inc
  have hj : l ≤ l+ε := by rcases kind with ⟨rfl,h⟩ | ⟨rfl,rfl⟩ <;> linarith
  have hh : 0 ≤ h := by
    have hw' : 1 ≤ w := by rcases hw with h | h <;> linarith
    have hb : 0 ≤ b := by rcases kind with ⟨_,h⟩ | ⟨_,rfl⟩ <;> linarith
    have hpos : 0 ≤ u+b-1 := by linarith
    unfold h M
    positivity
  have hd : 0 ≤ d := by
    change 0 ≤ l*n - M (l-1)
    unfold M
    linarith [mul_le_mul_of_nonneg_left hn hl'.le, sq_nonneg l]
  have full : d ≤ l*n-s := by
    change l*n-M (l-1) ≤ _
    linarith
  have hdj : d = (l+ε)*b + M (l+ε-1) :=
    chart b l ε (kind.imp And.left And.symm)
  obtain ⟨lo,tight⟩ := normalized_bound (show 0 < u by linarith) hl' hj hju hc hw
    (show h = _ from rfl) hh (show n = l+b+(l+ε-l)-1 by unfold n;ring)
    hd hdj (difference b u w c) hs full charged hR two many
  refine ⟨lo.trans bound,fun he => ?_⟩
  obtain ⟨zero,rz,hit⟩ := tight (bound.trans he)
  refine ⟨zero,rz,?_⟩
  rcases hit with hd | ⟨_,eq⟩
  · exact hd
  by_contra ne
  have strict : l < u := by linarith [lt_of_le_of_ne hju ne]
  exact (extra (by linarith) strict zero).not_ge (he.trans lo)

end QuadraticRank.Count
