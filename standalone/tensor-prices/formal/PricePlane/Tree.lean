module

public import PricePlane.Coupling

/-!
# Finite trees of admissible splits

The objective at a leaf is a specified endpoint average plus a single
round of local errors. Each internal vertex must program an admissible
center and pay for that coordinate. Both children are retained, so the
total cost is the maximum child bound plus the local error. The existence
theorem constructs every vertex, with a common list of split coordinates
but centers depending on the branch.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

variable {I : Type*} [DecidableEq I] [Fintype I]

/-- A derivation of a particular numerical upper bound by a finite
binary tree. The same terminal law is used at every leaf. -/
inductive Plan (D E : I → ℝ) (p : Law I) : Table I → List I → ℝ → Prop
  | leaf (T : Table I) : Plan D E p T [] (p.mean T + ∑ i, E i)
  | branch {T : Table I} {i : I} {tail : List I} {c u v : ℝ}
      (cap : |c| ≤ D i)
      (left : Plan D E p (child T i c false) tail u)
      (right : Plan D E p (child T i c true) tail v) :
      Plan D E p T (i :: tail) (max u v + E i)

variable {D E a r : I → ℝ} {p q : Law I} {T : Table I}

omit [Fintype I] in
private theorem pass (r : I → ℝ) (l : List I) (h : l.Nodup) (i : I) :
    l.foldl halve r i = if i ∈ l then r i / 2 else r i := by
  induction l generalizing r with
  | nil => simp
  | cons j l ih =>
    rw [List.foldl_cons,ih _ h.of_cons]
    by_cases he : i = j
    · subst j
      simp [h.notMem,halve]
    · simp [he,halve]

def rounds (I : Type*) [Fintype I] : ℕ → List I
  | 0 => []
  | s+1 => rounds I s ++ Finset.univ.toList

theorem radius_rounds (r : I → ℝ) (s : ℕ) :
    (rounds I s).foldl halve r = fun i => r i / 2^s := by
  induction s with
  | zero => simp [rounds]
  | succ s ih =>
    rw [rounds,List.foldl_append,ih]
    funext i
    rw [pass _ _ Finset.univ.nodup_toList]
    simp [pow_succ,div_eq_mul_inv, mul_assoc]
    exact Or.inl (mul_comm _ _)

omit [DecidableEq I] in
theorem fee_rounds (E : I → ℝ) (s : ℕ) :
    ((rounds I s).map E).sum = s * ∑ i, E i := by
  induction s with
  | zero => simp [rounds]
  | succ s ih =>
    rw [rounds,List.map_append,List.sum_append,ih,Finset.sum_map_toList]
    push_cast
    ring

theorem BoundedGaps.plan (h : BoundedGaps T a r) (hc : ∀ i, |a i| + r i ≤ D i)
    (p q : Law I) (hm : marginal p = marginal q) (E : I → ℝ) (l : List I) :
    ∃ z, Plan D E p T l z ∧ z ≤ q.mean T + (∑ i, l.foldl halve r i) / 2 +
      (l.map E).sum + ∑ i, E i := by
  induction l generalizing T a r with
  | nil =>
    refine ⟨_,Plan.leaf _,?_⟩
    simp only [List.foldl_nil,List.map_nil,List.sum_nil,add_zero]
    linarith [h.half_sum p q hm]
  | cons i l ih =>
    have hp := (abs_nonneg _).trans (h i (fun _ => false))
    have cap : |a i| ≤ D i := (le_add_of_nonneg_right hp).trans (hc i)
    have aux (b : Bool) := ih (h.split_center i b) (shift_cap h hc i b)
    obtain ⟨u,hu,bu⟩ := aux false
    obtain ⟨v,hv,bv⟩ := aux true
    refine ⟨_,Plan.branch cap hu hv,?_⟩
    rw [List.foldl_cons,List.map_cons,List.sum_cons]
    rw [← max_add_add_right,max_le_iff]
    constructor
    · linarith [q.mono (child_le T i (a i) false)]
    · linarith [q.mono (child_le T i (a i) true)]

/-- The terminal and target laws can be any two couplings with the
same marginals. In particular the terminal law may be the product law. -/
theorem split_tree (h : ∀ i x, |gap T i x| ≤ D i)
    (p q : Law I) (hm : marginal p = marginal q) (E : I → ℝ) (s : ℕ) :
    ∃ z, Plan D E p T (rounds I s) z ∧
      z ≤ q.mean T + (∑ i, D i) / 2^(s+1) + ((s : ℝ)+1) * ∑ i, E i := by
  have h0 : BoundedGaps T 0 D := by simpa [BoundedGaps] using h
  obtain ⟨z,hz,he⟩ := h0.plan (by simp) p q hm E (rounds I s) (D := D)
  refine ⟨z,hz,he.trans_eq ?_⟩
  rw [radius_rounds,fee_rounds,pow_succ]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_inv]
  ring

end PhasePrices.Plane
