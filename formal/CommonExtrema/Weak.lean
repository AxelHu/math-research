import CommonExtrema.System
import CommonExtrema.Characterization

/-!
# The actual extended weak second moment

The lower bound applies even when the supremum is infinite.
The necessary laws and the constructive sufficient condition are
separate statements. The latter also locates an entire ray of
tail parameters attaining the same supremum.
-/

open MeasureTheory CommonStates Set
open scoped ENNReal
noncomputable section

namespace CommonExtrema

universe u v
variable {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]
variable {e : Experiment Ω S} {n : ℕ}

def weak (d : Density e) : ℝ≥0∞ :=
  ⨆ t : {x : ℝ // 0 < x},
    ENNReal.ofReal (t.val^2 * e.q.real {x | t.val < |d.h x - 1|})

theorem weak_le (d : Density e) {V : ℝ} (hv : 0 ≤ V) :
    weak d ≤ ENNReal.ofReal V ↔ d.CenteredTail V := by
  rw [weak, iSup_le_iff]
  constructor
  · intro h t ht
    exact (ENNReal.ofReal_le_ofReal_iff hv).mp (h ⟨t, ht⟩)
  · intro h t
    exact ENNReal.ofReal_le_ofReal (h t.val t.property)

theorem critical_positive {n : ℕ} (hn : 0 < n) : 0 < critical n :=
  div_pos (sq_pos_of_pos (critical_data hn).pos) (by norm_num)

variable [MeasurableSingletonClass S]

theorem minimum [Fintype S] (d : Density e) (hn : 0 < n)
    (hc : Fintype.card S = n+1) (hpos : ∀ a, 0 < e.mass a) :
    ENNReal.ofReal (critical n) ≤ weak d := by
  by_cases htop : weak d = ⊤
  · rw [htop]; exact le_top
  have ht : d.CenteredTail (weak d).toReal :=
    (weak_le d ENNReal.toReal_nonneg).mp (by rw [ENNReal.ofReal_toReal htop])
  simpa only [ENNReal.ofReal_toReal htop] using
    ENNReal.ofReal_le_ofReal (weak_lower_bound d hn hc hpos ht)

theorem minimum_rn [Fintype S] (e : Experiment Ω S) (hp : e.p ≪ e.q) (hn : 0 < n)
    (hc : Fintype.card S = n+1) (hpos : ∀ a, 0 < e.mass a) :
    ENNReal.ofReal (critical n) ≤ weak (e.rn hp) :=
  minimum _ hn hc hpos

namespace Listing

variable (L : Listing e n) (d : Density e)

theorem equality_necessary (hn : 0 < n) (hpos : ∀ a, 0 < e.mass a)
    (heq : weak d = ENNReal.ofReal (critical n)) :
    (∀ k < n, L.y k = criticalMass n k) ∧ L.y n = Real.sqrt (1 - critical n) ∧
      L.Allocated d :=
  L.forced_laws d hn hpos ((weak_le d (critical_positive hn).le).mp heq.le)

theorem plateau (hn : 0 < n) (hpos : ∀ a, 0 < e.mass a)
    (ha : L.Allocated d) (hb : L.RootBound d)
    (hroot : L.y n = Real.sqrt (1 - critical n)) {t : ℝ}
    (ht : Real.sqrt (critical n) / Real.sqrt (area L.y n) ≤ t) :
    t^2 * e.q.real {x | t < |d.h x - 1|} = critical n := by
  have hS : 0 < area L.y n :=
    lt_of_lt_of_le (sq_pos_of_pos (show 0 < L.y 0 from hpos _))
      (Finset.single_le_sum (f := fun i => (L.y i)^2) (fun _ _ => sq_nonneg _)
        (Finset.mem_range.mpr hn))
  have htotal : total L.y n = total (criticalMass n) n := by
    linarith only [L.root_mass, hroot, critical_total hn]
  have hsmall : total L.y n < 1/4 := htotal.trans_lt (critical_total_lt hn)
  have htotal0 : 0 ≤ total L.y n :=
    Finset.sum_nonneg (fun j _ => L.y_nonneg j)
  have harea : area L.y n ≤ (total L.y n)^2 :=
    area_le_sq_total (fun j _ => L.y_nonneg j)
  have hcrit : 1/16 ≤ critical n := by
    unfold critical
    nlinarith [(rate_spec hn).1.1]
  have hu : Real.sqrt (area L.y n) ≤ Real.sqrt (critical n) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hs := Real.sqrt_pos.mpr hS
  have ht1 : 1 ≤ t := ((one_le_div hs).mpr hu).trans ht
  have htm := (div_le_iff₀ hs).mp ht
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htm 2
  rw [Real.sq_sqrt (critical_positive hn).le, mul_pow, Real.sq_sqrt hS.le] at hsq
  have ht0 := zero_lt_one.trans_le ht1
  have hc : critical n / t^2 ≤ area L.y n :=
    (div_le_iff₀ (sq_pos_of_pos ht0)).mpr (by rw [mul_comm]; exact hsq)
  rw [L.sharp_tail d hn hpos ha hb ht1, cap, min_eq_right hc]
  field_simp

/-- With the root bound in the construction one has an equivalence.
The implication from equality to the allocation does not need that bound. -/
theorem equality_iff [Fintype S] (hn : 0 < n) (hc : Fintype.card S = n+1)
    (hpos : ∀ a, 0 < e.mass a) (hb : L.RootBound d) :
    weak d = ENNReal.ofReal (critical n) ↔
      L.y n = Real.sqrt (1 - critical n) ∧ L.Allocated d := by
  constructor
  · exact fun heq => (L.equality_necessary d hn hpos heq).2
  · rintro ⟨hroot, ha⟩
    exact le_antisymm ((weak_le d (critical_positive hn).le).mpr
      (L.attain d hn hpos hroot ha hb)) (minimum d hn hc hpos)

end Listing

end CommonExtrema
