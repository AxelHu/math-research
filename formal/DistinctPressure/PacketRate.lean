import DistinctPressure.PacketAverage
import DistinctPressure.DefectLimit
import DistinctPressure.FromGuards

/-!
# A shift criterion for the packet information inequality

We do not assume convergence of the entropy per observation level.
It follows from the fixed-prefix identities and a uniform distortion
bound. The analytic construction of these identities and the entropy
upper bound on the attractor are explicit inputs.
-/

noncomputable section
namespace DistinctPressure.Profile
open Filter Defect Scale Pressure Pressure.Interval Pressure.Covers
open scoped Topology ENNReal

/-- The fixed-prefix estimates in the elementary proof of the
entropy-rate identity, before taking Cesàro averages. -/
structure Tests (H : ℕ → ℝ) (I χ : ℝ) : Prop where
  grid : Grid H
  positive : 0 < χ
  estimates : ∃ C : ℝ, ∀ j : ℕ, 0 < j → Nonempty (Prefix H I χ C j)

variable {H : ℕ → ℝ} {I χ D : ℝ}

theorem Tests.residual (h : Tests H I χ) :
    Tendsto (fun N : ℕ => χ * (H N / N)) atTop (𝓝 I) := by
  obtain ⟨C, hall⟩ := h.estimates
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt ((3 * C + 2) / ε)
  have hm' : 3 * C + 2 < (m + 1 : ℕ) * ε :=
    (div_lt_iff₀ hε).mp (hm.trans (Nat.cast_lt.mpr (Nat.lt_succ_self m)))
  obtain ⟨p⟩ := hall (m+1) (Nat.succ_pos _)
  filter_upwards [p.uniform h.grid] with N hn
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_mul_lt_mul_left (hn.trans_lt hm') (Nat.cast_nonneg _)

theorem Tests.rate (h : Tests H I χ) :
    Tendsto (fun N : ℕ => H N / N) atTop (𝓝 (I / χ)) := by
  simpa only [mul_div_cancel_left₀ _ h.positive.ne'] using h.residual.div_const χ

theorem Tests.information_le (h : Tests H I χ)
    (cover : ∃ B : ℝ, ∀ N : ℕ, H N ≤ D * N + B) :
    I ≤ D * χ := by
  obtain ⟨B, hB⟩ := cover
  have hu : Tendsto (fun N : ℕ => D + B / N) atTop (𝓝 D) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := D)).add
      ((tendsto_const_nhds (x := B)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply (div_le_iff₀ h.positive).mp
  refine le_of_tendsto_of_tendsto h.rate hu ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hn
  have hn' : (0 : ℝ) < N := by positivity
  exact (div_le_div_of_nonneg_right (hB N) hn'.le).trans_eq (by
    rw [add_div, mul_div_cancel_right₀ _ hn'.ne'])

def Supported (Q : Packet) (D : ℝ) : Prop :=
  ∃ H : ℕ → ℝ, Tests H Q.information Q.lyapunov ∧
    ∃ B : ℝ, ∀ N : ℕ, H N ≤ D * N + B

theorem Supported.bound {Q : Packet} (h : Supported Q D) :
    Q.information ≤ D * Q.lyapunov := by
  obtain ⟨_, hc, hB⟩ := h
  exact hc.information_le hB

variable {σ ι : Type*} [Fintype σ] [Nonempty σ] [Nonempty ι]
    (G : Generators σ) (K : Set unitInterval) {pack : ι → Packet}

/-- One branch uses a direct test. In the guarded branch the packet
information bound comes from prefix information and the grid bound. -/
def Inputs (pack : ι → Packet) : Prop :=
  let D := (dimH K).toReal
  let S := G.family.system
  D < 1 → SingleRead S D (S.law D) ∨
    ∃ b > 0, (∀ i, Supported (pack i) D) ∧ HasRows S D b pack (S.law D)

/-- The pressure limit, four dimensions and covering limit all refer to
the given interval maps and the given real set. The inputs are conditional. -/
theorem pressure_and_dimensions
    (hinv : ∀ z : unitInterval, z ∈ K ↔ ∃ i, ∃ x ∈ K, G.restrict i x = z)
    (hne : K.Nonempty) (htest : Inputs G K pack) :
    ∃! s : ℝ, 0 ≤ s ∧ ZeroPressure G s ∧
      let A := (Subtype.val : unitInterval → ℝ) '' K
      let d := ENNReal.ofReal (min 1 s)
      (dimH A = d ∧ packing A = d ∧ lowerBox A = d ∧ upperBox A = d) ∧
        Tendsto (quotient A) (𝓝[>] 0) (𝓝 (min 1 s)) := by
  apply Defect.pressure_dimension G K (pack := pack) hinv hne
  intro hD
  rcases htest hD with h | ⟨b, hb, hinfo, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨b, hb, fun i => (hinfo i).bound, h.toScales
      (G.family.system.law_admissible ENNReal.toReal_nonneg hD.le)⟩

end DistinctPressure.Profile
