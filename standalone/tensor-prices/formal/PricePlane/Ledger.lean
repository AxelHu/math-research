module

public import PricePlane.Station

/-!
# Uniform-record ledger

These statements use a concrete word order and the product alphabet
of the layout. The last statement isolates the remaining logical input
needed to pass from a finite protocol to the average price inequality.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane.Layout

open Filter Fintype Real

variable {Z : Type*} {m : ℕ} [Fintype Z] (L : Layout Z m)

abbrev SlotsOf (r : ℕ) := Fin L.records × Fin r

def reference (r : ℕ) : L.SlotsOf r → Fin L.records := Prod.fst

theorem multiplicity (r : ℕ) (x : Fin L.records) :
    card (Slots (L.reference r) x) = r := standard r x

theorem compressed (r : ℕ)
    (U : Fin L.records → ((i : Fin m) → Fin (L.d i)) → ℂ)
    (w y : Words (L.reference r)) (x : (i : Fin m) → L.SlotsOf r → Fin (L.d i)) :
    repeated U w.val y.val (fun i => pullback (L.reference r) w (Fin (L.d i)) (x i)) =
      (√(typeSize (Fin L.records) r / (L.records : ℝ)^(L.records*r)) : ℂ) *
        aligned U (L.reference r) w y x := by
  have hn : card (L.SlotsOf r) = L.records*r := by simp [SlotsOf]
  have h := measurement U (L.reference r) w y x
  simp only [hn,card_fin] at h
  exact h

theorem normalization (r : ℕ) (lam : ℝ) :
    lam * log (1 / √(typeSize (Fin L.records) r / (L.records : ℝ)^(L.records*r))) =
      lam/2 * deficit L.records (L.records*r) (typeSize (Fin L.records) r) :=
  projection_loss L.records_pos (typeSize_pos _ _) _ _

theorem ordered_sum (r : ℕ) (p : Fin L.records → ℝ) :
    ∑ j, p (L.reference r j) =
      ((L.records*r : ℕ) : ℝ) * ((∑ i, p i) / L.records) := by
  have hp : (L.records : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr L.records_pos.ne'
  unfold reference SlotsOf
  rw [Fintype.sum_prod_type,Nat.cast_mul,mul_comm (L.records : ℝ),mul_assoc,
    mul_div_cancel₀ _ hp]
  simp [Finset.mul_sum]

/-- The input premise is the finite, *gross* price comparison on the
specific operations, before estimating distances or either limit.
No lower bound or upper bound on the comparison prices is required. -/
theorem average_of_ledger (p : Fin L.records → ℝ) (P lam : ℝ)
    (gross_comparison : ∀ (A : ℝ), 0 < A → (∀ j, |(L.z j).1| ≤ A/2) →
      (∀ i, |(L.t i).1| ≤ (i.val+2)*A) → ∀ r : ℕ, 0 < r →
      ∑ j, p (L.reference r j) ≤ ((L.records*r : ℕ) : ℝ)*P +
        L.net A lam (L.records*r) (typeSize (Fin L.records) r)) :
    (∑ i, p i) / L.records ≤ P + (3/2)*lam*L.output := by
  by_contra! h
  have he := half_pos (sub_pos.mpr h)
  obtain ⟨A,hA,hs,ht,h₁⟩ := (L.asymptotic lam he).exists
  obtain ⟨r,hr,h₂⟩ := ((eventually_gt_atTop 0).and h₁).exists
  have h₃ := gross_comparison A hA hs ht r hr
  rw [L.ordered_sum] at h₃
  have hn : 0 < ((L.records*r : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos L.records_pos hr
  have h₄ : (∑ i, p i) / L.records ≤ P + L.load A lam r := by
    apply le_of_mul_le_mul_left _ hn
    rw [mul_add,load,mul_div_cancel₀ _ hn.ne']
    exact h₃
  linarith

end PhasePrices.Plane.Layout
