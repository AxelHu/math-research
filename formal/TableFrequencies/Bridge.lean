import TableFrequencies.Seven

/-! It suffices to represent charge comparisons up to twenty on the
translated grid. Larger individual charges never win at the given budget. -/

namespace TableFrequencies.Grid

theorem pay_nonneg (t d : ℤ) : 0 ≤ pay t d := le_max_left _ _

theorem pay_le {t d k : ℤ} (hk : 0 ≤ k) :
    pay t d ≤ k ↔ d-20000001*k ≤ t := by
  unfold pay
  rw [max_le_iff]
  omega

def Tests (t d a : ℤ) : Prop :=
  0 ≤ a ∧ ∀ k : ℤ, 0 ≤ k → k ≤ 20 → (a ≤ k ↔ d-20000001*k ≤ t)

theorem exact_or_large {t d a : ℤ} (h : Tests t d a) :
    a = pay t d ∨ (20 < a ∧ 20 < pay t d) := by
  have he : ∀ k : ℤ, 0 ≤ k → k ≤ 20 → (a ≤ k ↔ pay t d ≤ k) :=
    fun k hk h' => (h.2 k hk h').trans (pay_le hk).symm
  by_cases ha : a ≤ 20
  · have hpa := (he a h.1 ha).mp le_rfl
    exact Or.inl (le_antisymm ((he _ (pay_nonneg _ _) (hpa.trans ha)).mpr le_rfl) hpa)
  · have hp : ¬ pay t d ≤ 20 := fun hp => ha ((he 20 (by decide) le_rfl).mpr hp)
    exact Or.inr ⟨lt_of_not_ge ha,lt_of_not_ge hp⟩

def Realizes (u : Point) (f : Point → Point) : Prop :=
  ∀ v, Small v →
    Tests u.x (row v).x (f v).x ∧
    Tests u.y (row v).y (f v).y ∧
    Tests u.z (row v).z (f v).z

def charge (f : Point → Point) (v : Point) : ℤ :=
  2*v.x + v.y + v.z + (f v).x + (f v).y + (f v).z

theorem cost_or_large {u v : Point} {f : Point → Point}
    (h : Realizes u f) (hv : Small v) :
    charge f v = cost u v ∨ (4 < charge f v ∧ 4 < cost u v) := by
  obtain ⟨h₁,h₂,h₃⟩ := h v hv
  have ha := h₁.1
  have hb := h₂.1
  have hc := h₃.1
  have h₄ := pay_nonneg u.x (row v).x
  have h₅ := pay_nonneg u.y (row v).y
  have h₆ := pay_nonneg u.z (row v).z
  unfold Small at hv
  simp only [charge, cost]
  rcases exact_or_large h₁ with e₁ | e₁
  · rcases exact_or_large h₂ with e₂ | e₂
    · rcases exact_or_large h₃ with e₃ | e₃
      · exact Or.inl (by rw [e₁,e₂,e₃])
      · right
        omega
    · right
      omega
  · right
    omega

def winners (j : ℤ) (f : Point → Point) :=
  shifts.filter fun v => decide (charge f v = j)

/-- Eight choices compute the optimal value in the companion work. This
bound counts every tying shift, also those outside the eight choices. -/
theorem seven_from_tests {u : Point} {f : Point → Point} {j : ℤ}
    (hu : Below u top) (hj : 0 ≤ j) (hj' : j ≤ 4)
    (h : Realizes u f) (h₀ : charge f origin = j)
    (hmin : ∀ v, Small v → j ≤ charge f v) :
    j ≤ 3 ∧ (winners j f).length ≤ 7 := by
  have hvalid : Valid j u := by
    constructor
    · rcases cost_or_large h (show Small origin by decide) with e | e
      · exact e.symm.trans h₀
      · omega
    · intro v hv
      rcases cost_or_large h hv with e | e
      · exact (hmin v hv).trans e.le
      · omega
  have he : winners j f = shifts.filter fun v => decide (cost u v ≤ j) := by
    apply List.filter_congr
    intro v hv
    have hsmall := (mem_shifts v).mp hv
    have hle := hmin v hsmall
    have hiff : charge f v = j ↔ cost u v ≤ j := by
      rcases cost_or_large h hsmall with e | e <;> omega
    simp only [hiff]
  rw [he]
  exact seven hu hj hj' hvalid

end TableFrequencies.Grid
