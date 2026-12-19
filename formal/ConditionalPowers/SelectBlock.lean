import ConditionalPowers.FiniteWindowLaw

/-! A distribution can pay for the fixed boundary loss with a common
length bounded independently of the number of pasts. -/
noncomputable section
namespace ConditionalPowers.LawWindows
open MeasureTheory Filter Topology Set

variable {K : Type*} [MetricSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]

theorem select_step (H : ℕ → K → ℝ) (hn : ∀ m x, 0 ≤ H m x) {a s : ℝ}
    (hs : 0 ≤ s) (hsa : s < a) (C : ℝ)
    (h : ∀ x : K, ∀ᶠ m in atTop, ∀ᶠ y in 𝓝 x, a*m ≤ H m y) :
    ∃ N : ℕ, ∀ {W : Type*} [Fintype W] (p : W → ℝ), (∀ w, 0 ≤ p w) →
      (∑ w, p w = 1) → ∀ f : W → K, ∃ m : ℕ, 1 ≤ m ∧ m ≤ N ∧
        s*m+C ≤ ∑ w, p w * H m (f w) := by
  classical
  obtain ⟨b,hb,hba⟩ := exists_between hsa
  have ha := hs.trans_lt hsa
  let U (m : ℕ) := interior {x : K | a*m ≤ H m x}
  have hu (x : K) : ∀ᶠ m in atTop, x ∈ U m :=
    (h x).mono fun _ he => mem_interior_iff_mem_nhds.mpr he
  have hc : b/a < 1 := (div_lt_one ha).mpr hba
  have hx : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ C ≤ (b-s)*m :=
    (eventually_ge_atTop 1).and
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
        (eventually_ge_atTop (C/(b-s))) |>.mono fun _ hm =>
          (div_le_iff₀' (sub_pos.mpr hb)).mp hm)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hx
  obtain ⟨N,hN⟩ := common_length U (fun _ => isOpen_interior) hu
    (div_nonneg (hs.trans hb.le) ha.le) hc M
  refine ⟨N,?_⟩
  intro W inst p hp hp' f
  obtain ⟨ν,hν⟩ := finite_law p hp hp' f
  obtain ⟨m,hm,hm',hgood⟩ := hN ν
  obtain ⟨hl,hc'⟩ := hM m hm
  rw [hν _ isOpen_interior] at hgood
  refine ⟨m,hl,hm',?_⟩
  calc
    _ ≤ b*m := by linarith only [hc']
    _ = b/a*(a*m) := by rw [← mul_assoc,div_mul_cancel₀ _ ha.ne']
    _ ≤ _ := lower_mean p hp f (U m) (by positivity) (fun w => H m (f w))
      (fun _ => hn _ _) (fun w hx => show f w ∈ {x : K | a*m ≤ H m x} from
        interior_subset (s:={x : K | a*m ≤ H m x}) hx) hgood.le

end ConditionalPowers.LawWindows
