module

public import PricePlane.Tree

/-!
# Independent averaging by successive binary choices

Averaging a table on one axis is dual to independently refreshing the
corresponding bit of a random corner. Starting from a point mass and
refreshing every axis gives the terminal law for the split tree.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

variable {I : Type*} [DecidableEq I] [Fintype I]

def Law.point (x : Corner I) : Law I where
  weight y := if x = y then 1 else 0
  nonneg y := by split <;> norm_num
  total := Fintype.sum_ite_eq x (fun _ => (1 : ℝ))

@[simp] theorem Law.point_mean (x : Corner I) (T : Table I) :
    (Law.point x).mean T = T x := by
  simp [Law.mean, Law.point,ite_mul]

def Law.push (p : Law I) (f : Corner I → Corner I) : Law I where
  weight y := ∑ x, if f x = y then p.weight x else 0
  nonneg y := Finset.sum_nonneg fun x _ => by split; exact p.nonneg x; exact le_rfl
  total := by
    rw [Finset.sum_comm]
    simpa using p.total

theorem Law.push_mean (p : Law I) (f : Corner I → Corner I) (T : Table I) :
    (p.push f).mean T = p.mean (fun x => T (f x)) := by
  simp only [mean, push, Finset.sum_mul,ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

def Law.mix (p q : Law I) (t : ℝ) (ht : t ∈ Set.Icc 0 1) : Law I where
  weight x := (1-t) * p.weight x + t * q.weight x
  nonneg x := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (p.nonneg x))
    (mul_nonneg ht.1 (q.nonneg x))
  total := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,p.total,q.total]
    ring

theorem Law.mix_mean (p q : Law I) (t : ℝ) (ht : t ∈ Set.Icc 0 1) (T : Table I) :
    (p.mix q t ht).mean T = (1-t) * p.mean T + t * q.mean T := by
  simp [mean,mix,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

/-- Blend the two slices, leaving the resulting table constant in i. -/
def blend (t : I → ℝ) (i : I) (T : Table I) (x : Corner I) : ℝ :=
  (1 - t i) * T (Function.update x i false) + t i * T (Function.update x i true)

def Law.refresh (p : Law I) (i : I) (t : I → ℝ) (ht : ∀ j, t j ∈ Set.Icc 0 1) : Law I :=
  (p.push (fun x => Function.update x i false)).mix
    (p.push (fun x => Function.update x i true)) (t i) (ht i)

theorem Law.refresh_mean (p : Law I) (i : I) (t : I → ℝ)
    (ht : ∀ j, t j ∈ Set.Icc 0 1) (T : Table I) :
    (p.refresh i t ht).mean T = p.mean (blend t i T) := by
  rw [refresh,mix_mean,push_mean,push_mean]
  unfold blend
  rw [p.add,p.scale,p.scale]

theorem marginal_refresh (p : Law I) (i : I) (t : I → ℝ)
    (ht : ∀ j, t j ∈ Set.Icc 0 1) (j : I) :
    marginal (p.refresh i t ht) j = if j = i then t j else marginal p j := by
  rw [marginal,Law.refresh,Law.mix_mean,Law.push_mean,Law.push_mean]
  by_cases he : j = i
  · subst j
    simp [bit,Law.const]
  · simp only [bit,Function.update_of_ne he,ite_eq_right he,marginal]
    ring_nf
    rfl

def independent (t : I → ℝ) (ht : ∀ j, t j ∈ Set.Icc 0 1) : List I → Law I
  | [] => Law.point (fun _ => false)
  | i::l => (independent t ht l).refresh i t ht

theorem independent_marginal (t : I → ℝ) (ht : ∀ j, t j ∈ Set.Icc 0 1)
    (l : List I) (i : I) (hi : i ∈ l) : marginal (independent t ht l) i = t i := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [independent,marginal_refresh]
    split
    · rfl
    · rename_i h
      exact ih ((List.mem_cons.mp hi).resolve_left h)

theorem independent_mean (t : I → ℝ) (ht : ∀ j, t j ∈ Set.Icc 0 1)
    (l : List I) (T : Table I) :
    (independent t ht l).mean T = l.foldl (fun U i => blend t i U) T (fun _ => false) := by
  induction l generalizing T with
  | nil => simp [independent]
  | cons i l ih => rw [independent,Law.refresh_mean,List.foldl_cons,ih]

def productLaw (t : I → ℝ) (ht : ∀ j, t j ∈ Set.Icc 0 1) : Law I :=
  independent t ht Finset.univ.toList

theorem product_marginal (t : I → ℝ) (ht : ∀ j, t j ∈ Set.Icc 0 1) :
    marginal (productLaw t ht) = t :=
  funext fun i => independent_marginal _ _ _ _ (by simp)

end PhasePrices.Plane
