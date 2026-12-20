import AtomicProfiles.Projection
import SpectralThresholds.Best

/-! A twisted return in a general measure-preserving system gives an
actual approximating packet of zero squared error. -/

noncomputable section
namespace AtomicProfiles
open MeasureTheory SpectralThresholds Finset Function

variable {m : ℕ} {ω : ℂ} {α : Type*} [MeasurableSpace α]
  {μ : Measure α} {T : α → α} {f : α → ℂ}

theorem twisted_packet (hm : 0 < m) (hω : ‖ω‖ = 1)
    (hT : MeasurePreserving T μ μ) (hf : MemLp f 2 μ)
    (he : ∀ᵐ x ∂μ, f (T^[m] x) = ω * f x) :
    ∃ F : Packet μ T, F.freq.card = m ∧ F.value = f := by
  obtain ⟨S⟩ := Frequencies.exists hm hω
  let g := fun (x : α) (r : ℕ) => f (T^[r] x)
  let a := fun z x => projection m (g x) z
  have hunit (z) (hz : z ∈ S.freq) : ‖z‖ = 1 :=
    unit_of_power hm ((S.roots z).mp hz) hω
  have hs (z : ℂ) : MemLp (a z) 2 μ := by
    have hs' := memLp_finset_sum (range m)
      (f := fun r x => (z⁻¹)^r * g x r)
      (fun r _ => (hf.comp_measurePreserving (hT.iterate r)).const_mul ((z⁻¹)^r))
    exact hs'.const_mul _
  have ha (z : ℂ) (hz : z ∈ S.freq) : a z ∘ T =ᵐ[μ] z • a z := by
    have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hunit z hz]; exact one_ne_zero)
    filter_upwards [he] with x hx
    exact projection_shift (g x) hn (by
      rw [(S.roots z).mp hz]
      exact hx)
  let F : Packet μ T := ⟨S.freq, a, hunit, fun z _ => hs z, ha⟩
  have hv : F.value = f := by
    funext x
    rw [Packet.value, sum_apply]
    exact projection_sum hm S (g x)
  exact ⟨F, S.size, hv⟩

theorem twisted_best_zero (hm : 0 < m) (hω : ‖ω‖ = 1)
    (hT : MeasurePreserving T μ μ) (hf : MemLp f 2 μ)
    (he : ∀ᵐ x ∂μ, f (T^[m] x) = ω * f x) :
    bestSq μ T f m = 0 := by
  obtain ⟨F, hc, hv⟩ := twisted_packet hm hω hT hf he
  have hz : squaredError f F = 0 := by simp [squaredError, hv]
  exact le_antisymm (csInf_le ⟨0, achieved_lower μ T f m⟩
    ⟨F, hc.le, hz⟩) (best_nonneg μ T f m)

end AtomicProfiles
