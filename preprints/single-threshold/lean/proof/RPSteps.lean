import LatticeRead.Contraction

/-! # An inverse-time bound for contraction with shifted indices -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead.RightPhase


lemma poly_decay (k : ℕ) :
    ((k:ℝ)+1)^2 * (1/2:ℝ)^k ≤ 4 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases h : k < 2
    · interval_cases k <;> norm_num
    have hk : (2:ℝ) ≤ k := by exact_mod_cast (Nat.le_of_not_gt h)
    have hx : ((k:ℝ)+1+1)^2 * (1/2) ≤ ((k:ℝ)+1)^2 := by nlinarith
    rw [Nat.cast_succ,pow_succ (1/2:ℝ),mul_comm ((1/2:ℝ)^k),← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans ih

lemma slab_bound {A B J n : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hj : 0 < J)
    (k : ℕ) (hn : 0 < n) (hw : n ≤ ((k:ℝ)+1)*(2*J)) :
    n*((A+B*(n+(k:ℝ)*J))*(1/2:ℝ)^k) ≤ 2*J*(A+3*J*B)*4 := by
  have hs : n+(k:ℝ)*J ≤ ((k:ℝ)+1)*(3*J) := by linarith only [hw,hj]
  have ht : A+B*(n+(k:ℝ)*J) ≤ ((k:ℝ)+1)*(A+3*J*B) := by
    have hk : 0 ≤ (k:ℝ)*A := by positivity
    linarith only [hk,mul_le_mul_of_nonneg_left hs hb]
  calc
    _ ≤ (((k:ℝ)+1)*(2*J))*((((k:ℝ)+1)*(A+3*J*B))*(1/2:ℝ)^k) :=
      mul_le_mul hw (mul_le_mul_of_nonneg_right ht (by positivity))
        (by positivity) (by positivity)
    _ = 2*J*(A+3*J*B)*(((k:ℝ)+1)^2 * (1/2:ℝ)^k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (poly_decay k) (by positivity)

variable {L Y : Type*} [Fintype L] {m : L → ℤ} {A B K : ℝ}

/-- A transfer of the inverse-time bound uniform over both tests and phases.
The linear bound and the step estimate only have to hold at positive indices. -/
theorem step_rate (m : L → ℤ) (P : Y → Prop)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hk : 0 ≤ K) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ a : ℤ → Y → ℝ,
      (∀ n : ℤ, 0 < n →  ∀ y, P y → a n y ≤ A+B*n) →
      (∀ n : ℤ, 0 < n →  ∀ ε, K ≤ (n:ℝ)*ε → StepBound m P a ε n) →
      ∀ n : ℤ, 0 < n →  ∀ y, P y → (n:ℝ)*a n y ≤ U := by
  let J : ℤ := (∑ i, |m i|)+1
  have hj : ∀ i, |m i| ≤ J := fun i ↦ le_trans
    (Finset.single_le_sum (f := fun j ↦ |m j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
    (le_add_of_nonneg_right zero_le_one)
  have hJ : 0 < J := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) one_pos
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  refine ⟨4*K+2*J*(A+3*J*B)*4,by positivity,?_⟩
  intro a hl hd n hn y hy
  let k := (n/(2*J)).toNat
  let N : ℤ := n - k*J
  have h2 : 0 < 2*J := by omega
  have he : (k:ℤ) = n/(2*J) := Int.toNat_of_nonneg (Int.ediv_nonneg hn.le h2.le)
  have hh : (k:ℤ)*(2*J) ≤ n := (Int.le_ediv_iff_mul_le h2).mp he.le
  have hv : n < ((k:ℤ)+1)*(2*J) := (Int.ediv_lt_iff_lt_mul h2).mp (by omega)
  have hw : n ≤ 2*N := by unfold N; linarith only [hh]
  have hN : 0 < N := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let ε := 2*K/n
  have hp : 0 ≤ ε := by unfold ε; positivity
  have hε : (n:ℝ)*ε = 2*K := by unfold ε; field_simp
  have hs : ∀ r ≥ N, StepBound m P a ε r := by
    intro r hr
    apply hd _ (by omega)
    have hu : (n:ℝ) ≤ 2*r := by exact_mod_cast (show n ≤ 2*r by omega)
    linarith only [hε,mul_le_mul_of_nonneg_right hu hp]
  have hi := iterate hp hb hj hJ (fun r hr ↦ hl r (hN.trans_le hr))
    hs k n (by unfold N; omega) y hy
  have hx : (n:ℝ) ≤ ((k:ℝ)+1)*(2*J) := by exact_mod_cast hv.le
  refine (mul_le_mul_of_nonneg_left hi hn'.le).trans ?_
  linarith only [slab_bound ha hb hJ' k hn' hx,hε]

end LatticeRead.RightPhase
end
