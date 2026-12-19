import TableFrequencies.Bridge
import TableFrequencies.FourSteps

/-! Transfer to actual nonnegative branch charges. The two total tests
need only a common separating cut through charge 22. -/

namespace TableFrequencies.Steps
open TableFrequencies.Grid

def Matches (t d a : ℤ) : Prop :=
  0 ≤ a ∧ ∀ k : ℤ, 0 ≤ k → k ≤ 22 → (a ≤ k ↔ d-B*k ≤ t)

theorem Matches.exact_or_large {t d a : ℤ} (h : Matches t d a) :
    a = bill t d ∨ (22 < a ∧ 22 < bill t d) := by
  have he : ∀ k : ℤ, 0 ≤ k → k ≤ 22 → (a ≤ k ↔ bill t d ≤ k) :=
    fun k hk h' => (h.2 k hk h').trans (bill_le hk).symm
  by_cases ha : a ≤ 22
  · have hpa := (he a h.1 ha).mp le_rfl
    exact Or.inl (le_antisymm ((he _ (bill_nonneg _ _) (hpa.trans ha)).mpr le_rfl) hpa)
  · have hp : ¬ bill t d ≤ 22 := fun hp => ha ((he 22 (by decide) le_rfl).mpr hp)
    exact Or.inr ⟨lt_of_not_ge ha,lt_of_not_ge hp⟩

def CutAt (u : Point) (m : ℤ) (f : Point → Point) : Prop :=
  ∀ v, Small v →
    Matches u.x (shift m v).x (f v).x ∧
    Matches u.y (shift m v).y (f v).y ∧
    Matches u.z (shift m v).z (f v).z

theorem CutAt.exact_or_large {u v : Point} {f : Point → Point} {m : ℤ}
    (h : CutAt u m f) (hv : Small v) :
    charge f v = score m u v ∨ (6 < charge f v ∧ 6 < score m u v) := by
  obtain ⟨h₁,h₂,h₃⟩ := h v hv
  have ha := h₁.1
  have hb := h₂.1
  have hc := h₃.1
  have h₄ := bill_nonneg u.x (shift m v).x
  have h₅ := bill_nonneg u.y (shift m v).y
  have h₆ := bill_nonneg u.z (shift m v).z
  unfold Small at hv
  simp only [charge,score,weight]
  rcases h₁.exact_or_large with a | a
  · rcases h₂.exact_or_large with b | b
    · rcases h₃.exact_or_large with c | c
      · exact Or.inl (by rw [a,b,c])
      · right
        omega
    · right
      omega
  · right
    omega

theorem CutAt.le_iff {u v : Point} {f : Point → Point} {m k : ℤ}
    (h : CutAt u m f) (hv : Small v) (hk : k ≤ 7) :
    k ≤ charge f v ↔ k ≤ score m u v := by
  rcases h.exact_or_large hv with he | he <;> omega

theorem CutAt.eq_iff {u v : Point} {f : Point → Point} {m k : ℤ}
    (h : CutAt u m f) (hv : Small v) (hk : k ≤ 6) :
    charge f v = k ↔ score m u v = k := by
  rcases h.exact_or_large hv with he | he <;> omega

theorem CutAt.start {u : Point} {f : Point → Point} (h : CutAt u 0 f)
    (hb : charge f origin ≤ 4) : charge f origin = initial u := by
  have h' := (h.eq_iff (v := origin) (by decide) (hb.trans (by decide))).mp rfl
  rw [score_origin] at h'
  exact h'.symm

def LocalFive (j : ℤ) (f : Point → Point) :=
  j+2 ≤ charge f origin ∧ j+2 ≤ charge f e₁ ∧ j+2 ≤ charge f e₂ ∧
  j+2 ≤ charge f e₃ ∧ j+2 ≤ charge f e₁₂

theorem local_iff_boxes {u : Point} {f g : Point → Point}
    (hf : CutAt u 0 f) (hg : CutAt u 1 g) (hb : charge f origin ≤ 4) :
    LocalFive (charge f origin) g ↔ InBoxes u := by
  have ha := hf.start hb
  have he : ∀ v, Small v → (charge f origin+2 ≤ charge g v ↔ Test u v) := by
    intro v hv
    rw [hg.le_iff hv (by omega),ha]
    rfl
  rw [← drop_iff_boxes,drop_iff_five]
  unfold LocalFive Five
  rw [he origin (by decide),he e₁ (by decide),he e₂ (by decide),
      he e₃ (by decide),he e₁₂ (by decide)]

theorem local_certifies_decrease {u : Point} {f g : Point → Point}
    (hf : CutAt u 0 f) (hg : CutAt u 1 g) (hb : charge f origin ≤ 4)
    (h : LocalFive (charge f origin) g) :
    charge f origin ≤ 1 ∧ (∀ v, Small v → charge f origin ≤ charge f v) ∧
    charge g origin = charge f origin+2 ∧
    (∀ v, Small v → charge f origin+2 ≤ charge g v) := by
  have hd := ((local_iff_boxes hf hg hb).mp h).drop
  have he := hf.start hb
  rw [he]
  have hi := hd.five.budget.2
  exact ⟨hi,fun v hv => (hf.le_iff hv (by omega)).mpr (hd.anchor.1 v hv),
    (hg.eq_iff (by decide) (by omega)).mpr hd.anchor.2,
    fun v hv => (hg.le_iff hv (by omega)).mpr (hd v hv)⟩

theorem tie_forces_midpoint {u : Point} {f g r : Point → Point}
    (hf : CutAt u 0 f) (hg : CutAt u 2 g) (hr : CutAt u 4 r)
    (hb : charge f origin ≤ 3)
    (h : ∀ v, Small v → charge f origin+4 ≤ charge r v) :
    charge f origin = 0 ∧ charge g origin = 3 ∧
    (∀ v, Small v → 3 ≤ charge g v) := by
  have he := hf.start (hb.trans (by decide))
  have ht : NoGain u := by
    intro v hv
    rw [← he]
    exact (hr.le_iff hv (by omega)).mp (h v hv)
  obtain ⟨_,_,hmin,hval,_⟩ := ht.midpoint
  rw [ht.zero,zero_add] at hmin hval
  exact ⟨he.trans ht.zero,(hg.eq_iff (by decide) (by decide)).mpr hval,
    fun v hv => (hg.le_iff hv (by decide)).mpr (hmin v hv)⟩

end TableFrequencies.Steps
