import TableFrequencies.DropCertificate

/-! A return to the same maximum after four steps forces a deficit
of one at the midpoint. The test compares three shifts at time four.
A single upper corner handles every local competitor. -/

namespace TableFrequencies.Steps
open TableFrequencies.Grid

def ones : Point := ⟨1,1,1⟩
def e₂₃ : Point := ⟨0,1,1⟩

def fourth : Point :=
  ⟨S-B-1,S-B-1,4*S-10577614682914138079965856-1⟩

def NoGain (u : Point) := ∀ v, Small v → initial u + 4 ≤ score 4 u v

theorem NoGain.zero {u : Point} (h : NoGain u) : initial u = 0 := by
  have hx := bill_save (d := (shift 4 ones).x) (by decide) u.x
  have hy := bill_save (d := (shift 4 ones).y) (by decide) u.y
  have hz := bill_save (d := (shift 4 ones).z) (by decide) u.z
  have nx := bill_nonneg u.x 0
  have ny := bill_nonneg u.y 0
  have nz := bill_nonneg u.z 0
  have hc := h ones (by decide)
  simp only [score,initial,show weight ones = 4 by decide] at hc ⊢
  omega

theorem NoGain.exclude {u : Point} (h : NoGain u)
    {v : Point} (hv : Small v) {i j k : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hbudget : weight v + i + j + k ≤ 3) :
    ¬ Below ⟨(shift 4 v).x-B*i,(shift 4 v).y-B*j,(shift 4 v).z-B*k⟩ u := by
  intro he
  have hx := (bill_le (d := (shift 4 v).x) hi).mpr he.1
  have hy := (bill_le (d := (shift 4 v).y) hj).mpr he.2.1
  have hz := (bill_le (d := (shift 4 v).z) hk).mpr he.2.2
  have hc := h v hv
  rw [h.zero] at hc
  simp only [score] at hc
  omega

theorem NoGain.box {u : Point} (h : NoGain u) : Box u origin fourth := by
  have a := h.exclude (v := e₃) (i := 0) (j := 1) (k := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have b := h.exclude (v := e₃) (i := 0) (j := 2) (k := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have c := h.exclude (v := e₂₃) (i := 1) (j := 0) (k := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hx := bill_nonneg u.x 0
  have hy := bill_nonneg u.y 0
  have hz := bill_nonneg u.z 0
  have hz' := h.zero
  unfold initial at hz'
  have hx₀ := (bill_zero (t := u.x)).mp (by omega)
  have hy₀ := (bill_zero (t := u.y)).mp (by omega)
  have hz₀ := (bill_zero (t := u.z)).mp (by omega)
  simp only [Box,Below,shift,fourth,origin,e₃,e₂₃,A,B,D,S] at a b c ⊢
  omega

def lowerAt (h b : ℤ) :=
  shifts.all fun v => decide (b ≤ score h fourth v)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 3000000 in
theorem fourth_checks :
    lowerAt 0 0 = true ∧ lowerAt 1 1 = true ∧ lowerAt 2 3 = true ∧
    lowerAt 3 3 = true ∧ lowerAt 4 4 = true := by
  decide +kernel

theorem lowerAt_sound {h b : ℤ} (hc : lowerAt h b = true) {u : Point}
    (hu : Below u fourth) {v : Point} (hv : Small v) :
    b ≤ score h u v := by
  simp only [lowerAt,List.all_eq_true,decide_eq_true_eq] at hc
  exact (hc v ((mem_shifts v).mpr hv)).trans (score_anti hu h v)

theorem noGain_iff_box (u : Point) : NoGain u ↔ Box u origin fourth := by
  refine ⟨NoGain.box, ?_⟩
  intro hu v hv
  have ha := score_anti hu.1 0 origin
  rw [score_origin,score_origin,show initial origin = 0 by decide] at ha
  have hb := lowerAt_sound fourth_checks.2.2.2.2 hu.2 hv
  omega

theorem NoGain.midpoint {u : Point} (h : NoGain u) :
    (∀ v, Small v → initial u ≤ score 0 u v) ∧
    (∀ v, Small v → initial u+1 ≤ score 1 u v) ∧
    (∀ v, Small v → initial u+3 ≤ score 2 u v) ∧
    score 2 u origin = initial u+3 ∧
    (∀ v, Small v → initial u+3 ≤ score 3 u v) ∧
    score 3 u e₃ = initial u+3 ∧ score 4 u ones = initial u+4 := by
  obtain ⟨a,b,c,d,_⟩ := fourth_checks
  obtain ⟨hlo,hhi⟩ := h.box
  rw [h.zero]
  refine ⟨fun _ hv => lowerAt_sound a hhi hv, fun _ hv => lowerAt_sound b hhi hv,
    fun _ hv => lowerAt_sound c hhi hv, ?_, fun _ hv => lowerAt_sound d hhi hv,
    ?_, ?_⟩
  · exact le_antisymm ((score_anti hlo 2 origin).trans (by decide))
      (lowerAt_sound c hhi (by decide))
  · exact le_antisymm ((score_anti hlo 3 e₃).trans (by decide))
      (lowerAt_sound d hhi (by decide))
  · have hl := h ones (by decide)
    rw [h.zero] at hl
    exact le_antisymm ((score_anti hlo 4 ones).trans (by decide)) hl

end TableFrequencies.Steps
