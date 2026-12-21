import CriticalNullity.Exponential

/-! Passing from a potential estimate on thin transverse columns to
estimates for cubes. We use leaf weights. No disintegration is needed. -/

open Finset

namespace CriticalNullity

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ}

def fibre (s : Finset ι) (label : ι → ℕ) (x : ι) :=
  s.filter (fun y => label y = label x)

def mass (w : ι → ℝ) (s : Finset ι) := ∑ x ∈ s, w x

lemma mass_nonneg (hw : ∀ x, 0 ≤ w x) (s : Finset ι) : 0 ≤ mass w s :=
  sum_nonneg fun x _ => hw x

lemma mass_mono (hw : ∀ x, 0 ≤ w x) {u : Finset ι} (h : s ⊆ u) :
    mass w s ≤ mass w u :=
  sum_le_sum_of_subset_of_nonneg h fun x _ _ => hw x

/-- A collision estimate allowing any number of populated children. -/
lemma collision (w : ι → ℝ) (s : Finset ι) (label : ι → ℕ) :
    mass w s ^ 2 ≤ (s.image label).card *
      ∑ x ∈ s, w x * mass w (fibre s label x) := by
  let m := fun a => mass w (s.filter fun x => label x = a)
  have h : ∀ x ∈ s, label x ∈ s.image label := fun x hx => mem_image_of_mem _ hx
  have hsum : ∑ a ∈ s.image label, m a = mass w s := sum_fiberwise_of_maps_to h w
  have he : (∑ a ∈ s.image label, m a ^ 2) =
      ∑ x ∈ s, w x * mass w (fibre s label x) := by
    rw [← sum_fiberwise_of_maps_to h]
    apply sum_congr rfl
    intro a _
    unfold m
    rw [sq]
    unfold mass
    rw [sum_mul]
    apply sum_congr rfl
    intro x hx
    unfold fibre
    rw [(mem_filter.mp hx).2]
  have hc := sum_mul_sq_le_sq_mul_sq (s.image label) (fun _ => (1 : ℝ)) m
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hsum, he] using hc

lemma cost_compare (hw : ∀ x, 0 ≤ w x)
    (s : Finset ι) (label last : ι → ℕ) (a b : ℝ) (ha : 0 ≤ a)
    (h : ∀ k, a * (((s.filter fun x => label x = k).image last).card : ℝ) ≤ b) :
    (∑ x ∈ s, w x * (a * mass w (fibre s label x))) ≤
      ∑ x ∈ s, w x * (b * mass w (fibre (fibre s label x) last x)) := by
  have hm : ∀ x ∈ s, label x ∈ s.image label := fun x hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hm, ← sum_fiberwise_of_maps_to hm
    (fun x => w x * (b * mass w (fibre (fibre s label x) last x)))]
  apply sum_le_sum
  intro k _
  let u := s.filter fun x => label x = k
  have hu (x : ι) (hx : x ∈ u) : fibre s label x = u := by
    unfold fibre
    rw [(mem_filter.mp hx).2]
  calc
    _ = ∑ x ∈ u, w x * (a * mass w u) :=
        sum_congr rfl fun x hx => by rw [hu x hx]
    _ = a * mass w u ^ 2 := by rw [← sum_mul]; unfold mass; ring
    _ ≤ a * ((u.image last).card * ∑ x ∈ u, w x * mass w (fibre u last x)) :=
        mul_le_mul_of_nonneg_left (collision w u last) ha
    _ ≤ b * ∑ x ∈ u, w x * mass w (fibre u last x) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (h k) (sum_nonneg fun x _ =>
          mul_nonneg (hw x) (mass_nonneg hw _))
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x hx
      rw [hu x hx]
      ring

/-- The tangential bound on every terminal column suffices for the
whole row of isotropic collisions. -/
lemma column_energy (hw : ∀ x, 0 ≤ w x) (s : Finset ι) (r : Finset ℕ)
    (label : ℕ → ι → ℕ) (last : ι → ℕ) (a b : ℕ → ℝ) (K : ℝ)
    (ha : ∀ i ∈ r, 0 ≤ a i)
    (hcount : ∀ i ∈ r, ∀ k,
      a i * (((s.filter fun x => label i x = k).image last).card : ℝ) ≤ b i)
    (hpot : ∀ x ∈ s,
      ∑ i ∈ r, b i * mass w (fibre (fibre s (label i) x) last x) ≤ K) :
    ∑ x ∈ s, w x * (∑ i ∈ r, a i * mass w (fibre s (label i) x)) ≤
      K * mass w s := by
  simp only [mul_sum]
  rw [sum_comm]
  apply le_trans (sum_le_sum (fun i hi =>
    cost_compare hw s (label i) last (a i) (b i) (ha i hi) (hcount i hi)))
  rw [sum_comm]
  unfold mass
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  rw [← mul_sum, mul_comm K]
  exact mul_le_mul_of_nonneg_left (hpot x hx) (hw x)

end CriticalNullity
