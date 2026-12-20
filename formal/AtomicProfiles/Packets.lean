import AtomicProfiles.Recurrence
import SpectralThresholds.Circle

/-! A packet of rank at most m admits m cancelling unit frequencies.
Unused places can be padded by one. -/

noncomputable section
namespace AtomicProfiles
open MeasureTheory Function Filter Finset SpectralThresholds
open scoped Topology

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α} {m : ℕ}

theorem cancelling_packet (hT : MeasurePreserving T μ μ) (F : Packet μ T)
    (hm : F.freq.card ≤ m) :
    ∃ w : Fin m → Circle, ∀ᵐ x ∂μ,
      eliminate (fun i => (w i:ℂ)) (fun n => F.value (T^[n] x)) 0 = 0 := by
  classical
  have hn : Fintype.card (↥F.freq) ≤ Fintype.card (Fin m) := by simpa using hm
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le hn
  let g : ↥F.freq → Circle := fun c => ⟨c.val, by
    change c.val ∈ Metric.sphere (0:ℂ) 1
    simpa only [Metric.mem_sphere, dist_zero_right] using F.unit c.val c.property⟩
  let w : Fin m → Circle := Function.extend e g (fun _ => 1)
  have hw (c : ℂ) (hc : c ∈ F.freq) : ∃ i, (w i:ℂ) = c := by
    refine ⟨e ⟨c,hc⟩,?_⟩
    rw [show w (e ⟨c,hc⟩) = g ⟨c,hc⟩ from e.injective.extend_apply _ _ _]
  have h (n : ℕ) : ∀ᵐ x ∂μ, ∀ c ∈ F.freq, F.part c (T^[n] x) = c^n * F.part c x :=
    (ae_ball_iff F.freq.countable_toSet).mpr (fun _ hc => F.eigen_iterate hT hc n)
  refine ⟨w,?_⟩
  filter_upwards [ae_all_iff.mpr h] with x hx
  have he : (fun n => F.value (T^[n] x)) =
      (fun n => ∑ c ∈ F.freq, c^n * F.part c x) := by
    funext n
    rw [Packet.value, sum_apply]
    exact sum_congr rfl fun c hc => hx n c hc
  rw [he]
  exact eliminate_zero (fun i => (w i:ℂ)) _ (fun c => F.part c x) hw 0

theorem cancelling_limit {F : ℕ → Packet μ T} {f : α → ℂ}
    (hT : MeasurePreserving T μ μ) (hm : ∀ j, (F j).freq.card ≤ m)
    (h : ∀ᵐ x ∂μ, Tendsto (fun j => (F j).value x) atTop (𝓝 (f x))) :
    ∃ w : Fin m → Circle, ∀ᵐ x ∂μ,
      eliminate (fun i => (w i:ℂ)) (fun n => f (T^[n] x)) 0 = 0 := by
  choose w hw using fun j => cancelling_packet hT (F j) (hm j)
  obtain ⟨v,_,φ,hφ,ht⟩ := isCompact_univ.tendsto_subseq (x := w) (fun _ => Set.mem_univ _)
  have hv (i) : Tendsto (fun j => (w (φ j) i:ℂ)) atTop (𝓝 (v i:ℂ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp (tendsto_pi_nhds.mp ht i)
  have hs (n : ℕ) : ∀ᵐ x ∂μ, Tendsto (fun j => (F j).value (T^[n] x))
      atTop (𝓝 (f (T^[n] x))) :=
    (hT.iterate n).quasiMeasurePreserving.ae h
  refine ⟨v,?_⟩
  filter_upwards [ae_all_iff.mpr hw, ae_all_iff.mpr hs] with x hx hy
  have he := eliminate_tendsto (w := fun j i => (w (φ j) i:ℂ))
    (f := fun j n => (F (φ j)).value (T^[n] x)) hv
    (fun n => (hy n).comp hφ.tendsto_atTop) 0
  exact tendsto_nhds_unique he
    ((tendsto_const_nhds (x := (0:ℂ))).congr (fun j => (hx (φ j)).symm))

end AtomicProfiles
