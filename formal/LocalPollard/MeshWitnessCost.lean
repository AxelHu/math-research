import LocalPollard.ArcReal

/-! Exact cost of the two shortened-period examples. The terminal phase
and the excess frequency over the inverse window are independent inputs. -/

open Set
noncomputable section

open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.MeshWitness

open PeriodicScore

def phase (a : ℝ) := (1-a)/2
def base (a : ℝ) := (1+a)/2
def residual (a d : ℝ) := a^3*phase a/2 - 2*a*d*(phase a)^2

variable {a d r h : ℝ}

theorem phase_mem (ha : a ∈ Icc (0 : ℝ) (1/2)) : phase a ∈ Icc (0 : ℝ) (1/2) := by
  unfold phase
  exact ⟨by linarith only [ha.2], by linarith only [ha.1]⟩

theorem base_mem (ha : a ∈ Icc (0 : ℝ) (1/2)) : base a ∈ Icc (0 : ℝ) 1 := by
  unfold base
  exact ⟨by linarith only [ha.1], by linarith only [ha.2]⟩

private theorem base_ge (ha : 0 ≤ a) : phase a ≤ base a := by
  unfold phase base
  linarith only [ha]

theorem fold_base (ha : 0 ≤ a) (r : ℝ) :
    foldedMass (phase a) r (base a) = base a + r*(phase a)^2 := by
  rw [foldedMass,tent,min_eq_right (base_ge ha)]
  unfold phase base
  ring

theorem cost_base (ha : a ∈ Icc (0 : ℝ) (1/2)) (r : ℝ) :
    layerCost (phase a) r (base a) (base a) a =
      (1-phase a*r)^2*a^2 + r*(1-phase a*r)*a^2/2 := by
  have hf : arcCost (base a) (base a) a = a^2 := by
    have hl : a ≤ base a := by unfold base; linarith only [ha.2]
    exact arcCost_vertex (by unfold base; ring) ha.1 hl hl le_rfl
  have hm : arcCost (phase a) (base a) a = (a/2)^2 := by
    exact arcCost_vertex (by unfold phase base; ring) (by linarith only [ha.1])
      (by unfold phase; linarith only [ha.2]) (by unfold base; linarith)
      (by linarith only [ha.1])
  have hz : arcCost (phase a) (phase a) a = (0:ℝ)^2 :=
    arcCost_vertex (by unfold phase; ring) le_rfl (phase_mem ha).1 (phase_mem ha).1 ha.1
  rw [layerCost,min_eq_right (base_ge ha.1),hf,arcCost_swap (base a) (phase a),hm,hz]
  ring

private theorem upper_corner {p b : ℝ} (hb : 0 ≤ b) (h : 1+b ≤ 2*p) (hu : b ≤ 1) :
    arcCost p p b = b*(2*p-1) := by
  have h₁ : b ≤ (p+p+b-1)/2 := by linarith only [h]
  have h₂ : b ≤ p := by linarith only [h,hu]
  unfold arcCost
  rw [min_self,min_eq_left h₁,min_eq_right h₂,max_eq_right hb]
  dsimp only
  ring

/-- The optimizing relation makes the first derivative exactly a/4.
The formula includes the actual clipped quadratic cost of the physical masses. -/
theorem gap_base (ha : a ∈ Icc (0 : ℝ) (1/2)) (hd : d ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Icc (0 : ℝ) 1) (hop : 4*a*(1-phase a+d) = 1) :
    layerGap (phase a) r (base a) (base a) a (a*(1-d*r)) =
      r*(a/4+r*residual a d) := by
  have hb : a*(1-d*r) ∈ Icc (0 : ℝ) a :=
    ⟨mul_nonneg ha.1 (sub_nonneg.mpr ((mul_le_of_le_one_left hr.1 hd.2).trans hr.2)),
      mul_le_of_le_one_right ha.1 (by linarith only [mul_nonneg hd.1 hr.1])⟩
  have hp : 1+a*(1-d*r) ≤ 2*(base a+r*(phase a)^2) := by
    unfold base
    linarith only [hb.2,mul_nonneg hr.1 (sq_nonneg (phase a))]
  rw [layerGap,cost_base ha,fold_base ha.1,
    upper_corner hb.1 hp (by linarith only [hb.2,ha.2])]
  unfold residual base
  unfold phase at hop ⊢
  linear_combination -r*a/4 * hop

theorem residual_bounds (ha : a ∈ Icc (0 : ℝ) (1/2)) (hd : d ∈ Icc (0 : ℝ) 1) :
    |residual a d| ≤ 1/4 := by
  have hw := phase_mem ha
  have hn : 0 ≤ a^3*phase a := mul_nonneg (pow_nonneg ha.1 _) hw.1
  have hu : a^3*phase a ≤ (1/2:ℝ)^3*(1/2) :=
    mul_le_mul (pow_le_pow_left₀ ha.1 ha.2 _) hw.2 hw.1 (by norm_num)
  have hv := mul_le_mul (mul_le_mul_of_nonneg_left ha.2 (by norm_num : (0:ℝ) ≤ 2))
    hd.2 hd.1 (by norm_num)
  have ht := mul_le_mul hv (pow_le_pow_left₀ hw.1 hw.2 2) (sq_nonneg _) (by norm_num)
  have he : 0 ≤ 2*a*d*(phase a)^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha.1) hd.1) (sq_nonneg _)
  unfold residual
  exact abs_le.mpr ⟨by linarith only [hn,ht], by linarith only [hu,he]⟩

end LocalPollard.MeshWitness
