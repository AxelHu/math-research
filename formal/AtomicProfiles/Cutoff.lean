import AtomicProfiles.Twisted
import SpectralThresholds.Circle

/-! Retain the coordinate exactly on points fixed at a chosen time and
replace it by one elsewhere. Noninjective maps are allowed. -/

noncomputable section
namespace AtomicProfiles
open MeasureTheory SpectralThresholds Function Set
open scoped Classical

variable {α : Type*}
  {T : α → α} {f : α → ℂ} {k r : ℕ}

def cutoff (T : α → α) (f : α → ℂ) (k : ℕ) :=
  {x | T^[k] x = x}.piecewise f (fun _ => 1)

def loss (T : α → α) (f : α → ℂ) (k : ℕ) (x : α) :=
  ‖(f - cutoff T f k) x‖^2

lemma cutoff_loss (T : α → α) (f : α → ℂ) (k : ℕ) (x : α) :
    loss T f k x ≤ ‖f x - 1‖^2 := by
  simp only [loss, Pi.sub_apply, cutoff, piecewise, mem_setOf]
  split
  · rw [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  · exact le_rfl

lemma cutoff_exact {x : α} (hp : IsPeriodicPt T k x) (f : α → ℂ) :
    loss T f k x = 0 := by
  have he : T^[k] x = x := hp
  simp [loss, cutoff, piecewise, he]

variable [MeasurableSpace α] {μ : Measure α} [MeasurableEq α] [IsFiniteMeasure μ]

lemma cutoff_mem (hT : MeasurePreserving T μ μ) (hf : MemLp f 2 μ) (k : ℕ) :
    MemLp (cutoff T f k) 2 μ :=
  MemLp.piecewise (measurableSet_eq_fun (hT.iterate k).measurable measurable_id)
    (hf.restrict _) (memLp_const _)

lemma cutoff_shift (hT : MeasurePreserving T μ μ) (f : α → ℂ) (k : ℕ) :
    ∀ᵐ x ∂μ, cutoff T f k (T^[k] x) = 1 * cutoff T f k x := by
  let s := {x | T^[k] x = x}
  have hs : MeasurableSet s :=
    measurableSet_eq_fun (hT.iterate k).measurable measurable_id
  have hsub : s ⊆ (T^[k]) ⁻¹' s := by
    intro x hx
    change T^[k] x = x at hx
    change T^[k] x ∈ s
    rw [hx]
    exact hx
  have he := ae_eq_of_subset_of_measure_ge hsub
    ((hT.iterate k).measure_preimage hs.nullMeasurableSet).le
    hs.nullMeasurableSet (measure_ne_top μ _)
  filter_upwards [he] with x hx
  have hiff : x ∈ s ↔ T^[k] x ∈ s := iff_of_eq hx
  rw [one_mul]
  by_cases hx' : x ∈ s
  · rw [show T^[k] x = x from hx']
  · exact (Set.piecewise_eq_of_notMem s f (fun _ => 1) (mt hiff.mpr hx')).trans
      (Set.piecewise_eq_of_notMem s f (fun _ => 1) hx').symm

theorem cutoff_bound (hT : MeasurePreserving T μ μ) (hf : MemLp f 2 μ)
    (hk : 0 < k) (hr : k ≤ r) :
    bestSq μ T f r ≤ ∫ x, loss T f k x ∂μ := by
  obtain ⟨F, hc, hv⟩ := twisted_packet hk norm_one hT
    (cutoff_mem hT hf k) (cutoff_shift hT f k)
  apply csInf_le ⟨0, achieved_lower μ T f r⟩
  exact ⟨F, hc.trans_le hr, by rw [squaredError, hv]; rfl⟩

end AtomicProfiles
