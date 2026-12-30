module

public import PricePlane.Gram

/-!
# Lowering the column weight

A matrix unit a,b with a<b decreases the sum of column indices by
b-a. On a tuple the component index must also be included. All such
units therefore kill an eigenvector minimizing its maximal support
weight within an eigenspace.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane.Gate

open Matrix
variable {B : Type*} [LinearOrder B] [Fintype B] {d : ℕ} (e : Fin d × Fin d ≃ B)

def weight (s : Finset B) : ℕ := ∑ p ∈ s, (e.symm p).2.val

theorem entry {a b : Fin d} (h : a < b) {s t : Finset B} (h₁ : lift e a b t s ≠ 0) :
    weight e t < weight e s := by
  rw [lift,Matrix.sum_apply] at h₁
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₁
  rw [mul_remove] at hi
  by_cases hb : e (i,b) ∈ s
  · have ha : e (i,a) ∉ s.erase (e (i,b)) := by
      intro ha
      simp [hb,create,ha] at hi
    have ht : t = insert (e (i,a)) (s.erase (e (i,b))) := by
      by_contra ht
      simp [hb,create,ha,ht] at hi
    have he : weight e s = b.val + weight e (s.erase (e (i,b))) := by
      unfold weight
      rw [← Finset.add_sum_erase _ _ hb,e.symm_apply_apply]
    rw [he,ht,weight,Finset.sum_insert ha,e.symm_apply_apply]
    exact Nat.add_lt_add_right h _
  · simp [hb] at hi

theorem lower {a b : Fin d} (h : a < b) (x : Space B) (t : Finset B)
    (ht : act (lift e a b) x t ≠ 0) :
    ∃ s, x s ≠ 0 ∧ weight e t < weight e s := by
  change ∑ s, lift e a b t s * x s ≠ 0 at ht
  obtain ⟨s,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  exact ⟨s,right_ne_zero_of_mul hs,entry e h (left_ne_zero_of_mul hs)⟩

def Below (v : Fin d → Space B) (n : ℕ) :=
  ∀ j s, v j s ≠ 0 → j.val + weight e s < n

omit [LinearOrder B] in
theorem bounded (v : Fin d → Space B) : ∃ n, Below e v n := by
  let f : Fin d × Finset B → ℕ := fun p => p.1.val + weight e p.2
  exact ⟨Finset.univ.sup f + 1, fun j s _ =>
    Nat.lt_succ_of_le (Finset.le_sup (f := f) (Finset.mem_univ (j,s)))⟩

theorem descends {a b : Fin d} (h : a < b) {v : Fin d → Space B} {n : ℕ}
    (hn : Below e v n) : Below e (shift e a b v) (n-1) := by
  intro j t ht
  by_cases hx : act (lift e a b) (v j) t = 0
  · by_cases hj : j = a
    · subst j
      have hv : v b t ≠ 0 := by simpa [shift,hx] using ht
      have := hn b t hv
      omega
    · simp [shift,hj,hx] at ht
  · obtain ⟨s,hs,hl⟩ := lower e h (v j) t hx
    have := hn j s hs
    omega

def Eigen (μ : ℝ) (v : Fin d → Space B) :=
  back e (middle e v) = (μ : ℂ) • v

theorem lowers_eigen {μ : ℝ} {v : Fin d → Space B} (hv : Eigen e μ v) (a b : Fin d) :
    Eigen e μ (shift e a b v) := by
  rw [Eigen,commute,hv]
  funext j
  by_cases h : j = a <;> simp [shift,h,smul_add]

theorem highest {μ : ℝ} {v : Fin d → Space B} (hv : Eigen e μ v) (h0 : v ≠ 0) :
    ∃ w : Fin d → Space B, Eigen e μ w ∧ w ≠ 0 ∧ ∀ a b, a < b → shift e a b w = 0 := by
  classical
  let p : ℕ → Prop := fun n => ∃ w : Fin d → Space B, Eigen e μ w ∧ w ≠ 0 ∧ Below e w n
  obtain ⟨n,hn⟩ := bounded e v
  have hp : ∃ n, p n := ⟨n,v,hv,h0,hn⟩
  obtain ⟨w,hw,hw0,hb⟩ := Nat.find_spec hp
  refine ⟨w,hw,hw0,?_⟩
  intro a b hab
  by_contra ht
  have hs := descends e hab hb
  have h₁ := Nat.find_min' hp ⟨_,lowers_eigen e hw a b,ht,hs⟩
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw0
  have hj' : (w j).ofLp ≠ 0 := fun h => hj (WithLp.ofLp_injective 2 h)
  obtain ⟨s,hv⟩ := Function.ne_iff.mp hj'
  have h₂ := hb j s hv
  omega

end PhasePrices.Plane.Gate
