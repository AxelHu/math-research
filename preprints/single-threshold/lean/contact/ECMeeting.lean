import ECDigits

/-! # An expanding final half of the walk forces contact -/

noncomputable section
open Filter Real
open scoped Classical BigOperators Topology
namespace ContactLaw


variable {ι : Type*} [Fintype ι]

/-- The disjoint classes at one splitting time have total prefix mass
at most one. If every retained prefix has ratio at most R and the
normalized tail incidence is at most V, the charge is at most R V. -/
theorem charge (p c : ι → ℝ) {R V : ℝ} 
    (hs : ∑ i, p i ≤ 1) (hr : 0 ≤ R) (hv : 0 ≤ V)
    (hc : ∀ i, c i ≤ p i * (R * V)) : ∑ i, c i ≤ R * V := by
  calc
    _ ≤ ∑ i, p i * (R * V) := Finset.sum_le_sum fun i _ ↦ hc i
    _ = (∑ i, p i) * (R * V) := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hr hv) hs

/-- The early budget has exponential decay beyond t² steps. The late
budget comes from expansion on the retained last block. -/
theorem split_bound {m k : ℕ} {C c d V F : ℝ}
    (_hc : 0 < c) (hV : 0 ≤ V) (_hd : 0 ≤ d)
    (hm : C+d ≤ c*m)
    (he : k < m^2 → F ≤ exp (C*m)*(V*exp (-c*(m:ℝ)^2)))
    (hl : m^2 ≤ k → F ≤ exp (-d*m)*V) :
    F ≤ V*exp (-d*m) := by
  rcases lt_or_ge k (m^2) with h|h
  · apply (he h).trans
    rw [mul_left_comm,← exp_add]
    apply mul_le_mul_of_nonneg_left _ hV
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) m)]
  exact (hl h).trans_eq (mul_comm _ _)

/-- First split following a prefix of length k. The terminal index 2m²
includes all pairs sharing the entire prefix. Each type may have its own
prefix indexing set. -/
theorem forced_contact {m : ℕ} {C c d V L : ℝ}
    (A : ℕ → ℝ)
    (_hc : 0 < c) (hV : 0 ≤ V) (_hd : 0 ≤ d)
    (hm : C+d ≤ c*m)
    (hEarly : ∀ k < m^2, A k ≤ exp (C*m)*(V*exp (-c*(m:ℝ)^2)))
    (hLate : ∀ k, m^2 ≤ k → k ≤ 2*m^2 → A k ≤ exp (-d*m)*V)
    (hLower : L ≤ ∑ k ∈ Finset.range (2*m^2+1), A k) :
    L ≤ (2*(m:ℝ)^2+1)*V*exp (-d*m) := by
  apply hLower.trans
  calc
    _ ≤ ∑ _k ∈ Finset.range (2*m^2+1), V*exp (-d*m) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : k ≤ 2*m^2 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      exact split_bound (k:=k) _hc hV _hd hm (hEarly k) (fun h ↦ hLate k h hk')
    _ = _ := by simp [mul_assoc]

/-- Small-ball mass after summing cylinders and retaining at least half
of each admissible cylinder. -/
theorem product_cost {U V r D a C mass : ℝ}
    (hV : 0 ≤ V) (hD : 0 < D) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (h1 : U/2 ≤ C*D*a) (h2 : V/2 ≤ C*D*a)
    (h3 : mass ≤ r*a/D*(U*V)) (hr : 0 ≤ r) :
    mass ≤ 4*r*C^2*D*a^3 := by
  apply h3.trans
  calc
    _ ≤ r*a/D*((2*(C*D*a))*(2*(C*D*a))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (by linarith only [h1]) (by linarith only [h2]) hV (by positivity)
    _ = _ := by field_simp; ring

end ContactLaw
end
