import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A family of matrices of rank at most one whose sums have rank
at most one. A single fixed combination of their two columns with
two independent values forces one common kernel. -/
namespace QuinticScales

variable {k I : Type*} [Field k]

def det (v w : k × k) := v.1*w.2-v.2*w.1

def comb (x y : k) (A C : I → k × k) (s : I) : k × k :=
  (x*(A s).1+y*(C s).1, x*(A s).2+y*(C s).2)

def times (a : k) (v : k × k) : k × k := (a*v.1,a*v.2)

theorem plucker (u v w z : k × k) :
    det u v*det w z - det u w*det v z + det u z*det v w = 0 := by
  unfold det; ring

theorem separate (u v w : k × k) (h : det v w ≠ 0)
    (h₁ : det u v = 0) (h₂ : det u w = 0) : u = 0 := by
  apply Prod.ext
  · change u.1 = 0
    apply mul_left_cancel₀ h
    unfold det at *
    linear_combination (v.1*h₂ - w.1*h₁)
  · change u.2 = 0
    apply mul_left_cancel₀ h
    unfold det at *
    linear_combination (v.2*h₂ - w.2*h₁)

theorem first_column (x y : k) (A C : I → k × k)
    (rk : ∀ i, det (A i) (C i) = 0)
    (sums : ∀ i j, det (A i+A j) (C i+C j) = 0)
    {s t : I} (ind : det (comb x y A C s) (comb x y A C t) ≠ 0) :
    ∃ r : k, ∀ i, A i = times r (comb x y A C i) := by
  let B := comb x y A C
  have same (i : I) : det (A i) (B i) = 0 := by
    unfold B comb det
    have h := rk i
    unfold det at h
    linear_combination y*h
  have mix (i j : I) : det (A i) (B j) = det (B i) (A j) := by
    have h := sums i j
    have hi := rk i
    have hj := rk j
    unfold B comb det
    simp only [det,Prod.fst_add,Prod.snd_add] at h hi hj
    linear_combination y*(h-hi-hj)
  let r := det (A s) (B t) / det (B s) (B t)
  have hr : r * det (B s) (B t) = det (A s) (B t) := div_mul_cancel₀ _ ind
  have u (i : I) : det (A i) (B s) = r*det (B i) (B s) := by
    rw [mix]
    apply mul_right_cancel₀ ind
    change det (B i) (A s) * det (B s) (B t) = r*det (B i) (B s)*det (B s) (B t)
    have h := plucker (B i) (A s) (B s) (B t)
    rw [same] at h
    linear_combination h - det (B i) (B s)*hr
  have v (i : I) : det (A i) (B t) = r*det (B i) (B t) := by
    rw [mix]
    apply mul_right_cancel₀ ind
    change det (B i) (A t) * det (B s) (B t) = r*det (B i) (B t)*det (B s) (B t)
    have h := plucker (B i) (A t) (B s) (B t)
    rw [same,mix] at h
    have hs : det (B t) (A s) = -det (A s) (B t) := by unfold det; ring
    rw [hs] at h
    linear_combination h - det (B i) (B t)*hr
  refine ⟨r,fun i => sub_eq_zero.mp (separate _ (B s) (B t) ind ?_ ?_)⟩
  · have h := u i
    change det (A i - times r (B i)) (B s) = 0
    simp only [det,Prod.fst_sub,Prod.snd_sub,times] at h ⊢
    linear_combination h
  · have h := v i
    change det (A i - times r (B i)) (B t) = 0
    simp only [det,Prod.fst_sub,Prod.snd_sub,times] at h ⊢
    linear_combination h

theorem common_kernel (x y : k) (A C : I → k × k)
    (rk : ∀ i, det (A i) (C i) = 0)
    (sums : ∀ i j, det (A i+A j) (C i+C j) = 0)
    {s t : I} (ind : det (comb x y A C s) (comb x y A C t) ≠ 0) :
    ∃ r u : k, x*r+y*u=1 ∧ ∀ i,
      A i = times r (comb x y A C i) ∧ C i = times u (comb x y A C i) := by
  have swap (v w : k × k) : det w v = -det v w := by unfold det; ring
  have eq : comb y x C A = comb x y A C := by
    funext i
    simp only [comb, add_comm]
  obtain ⟨r, hr⟩ := first_column x y A C rk sums ind
  obtain ⟨u, hu⟩ := first_column y x C A (fun i => by rw [swap,rk,neg_zero])
      (fun i j => by rw [swap,sums,neg_zero]) (s:=s) (t:=t) (by rw [eq]; exact ind)
  rw [eq] at hu
  refine ⟨r,u,?_,fun i => ⟨hr i,hu i⟩⟩
  let B := comb x y A C
  have z : det (B s) (B t) = (x*r+y*u) * det (B s) (B t) := by
    calc det (B s) (B t) = x * det (A s) (B t) + y * det (C s) (B t) := by
           unfold B det comb; ring
         _ = _ := by rw [hr s,hu s]; unfold det B times; ring
  exact mul_right_cancel₀ ind (z.symm.trans (one_mul _).symm)

end QuinticScales
