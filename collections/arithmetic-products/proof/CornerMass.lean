import CornerHull

/-! The OSC at the two endpoints can be proved directly in the critical
measure statement. Split the possible left endpoints at a ball into two
short intervals, each of which accounts for at most one cylinder. -/

noncomputable section
namespace CornerProjection.Ratio
open Set Filter MeasureTheory Metric Topology
open scoped ENNReal NNReal MeasureTheory
open MultiplicativeConvolutions CompactSubsystemCoding CompactSubsystemDimension
open PrefixFrostmanMass

variable (p : Ratio)

def block (n : ℕ) (w : ℕ → Fin 4) : Word n := fun i => w i

theorem cylinder_contains (t : ℝ) (n : ℕ) (w : ℕ → Fin 4) :
    ∃ y ∈ p.image t, (p.projectedCode t).code w = p.atLevel t (block n w) y := by
  let C := p.projectedCode t
  induction n generalizing w with
  | zero => exact ⟨C.code w,C.code_mem _,by simp [atLevel,start,C]⟩
  | succ n ih =>
    obtain ⟨y,hy,he⟩ := ih (tail w)
    refine ⟨y,hy,?_⟩
    rw [p.level_step,CodingData.code_shift,he]
    rfl

def packet (t : ℝ) (n : ℕ) (a b : ℝ) : Set (ℕ → Fin 4) :=
  {w | p.start t n (block n w) ∈ Icc a b}

theorem packet_mass {t : ℝ} (ht : 0 ≤ t) (h : p.Hulls t) (n : ℕ) {a b : ℝ}
    (hgap : b-a < (1+t)*p.d^n) :
    productLaw 4 (p.packet t n a b) ≤ (4 : ℝ≥0∞)⁻¹ ^ n := by
  by_cases hh : (p.packet t n a b).Nonempty
  · obtain ⟨v,hv⟩ := hh
    have sub : p.packet t n a b ⊆ symbolic (block n v) := by
      intro w hw
      have he : block n w = block n v := by
        by_contra hne
        have hs := p.spacing ht h n _ _ hne
        exact hs.not_gt (abs_lt.mpr ⟨by linarith [hw.1,hv.2],by linarith [hw.2,hv.1]⟩)
      exact fun i => congrFun he i
    exact (measure_mono sub).trans_eq (mass _)
  · rw [Set.not_nonempty_iff_eq_empty.mp hh,measure_empty]
    exact zero_le _

theorem double_mass {t : ℝ} (ht : 0 ≤ t) (h : p.Hulls t) (n : ℕ) (x : ℝ) :
    codedLaw (p.projectedCode t) (closedBall x (p.d^n/4)) ≤
      (4 : ℝ≥0∞)⁻¹ ^ n + (4 : ℝ≥0∞)⁻¹ ^ n := by
  rw [codedLaw,Measure.map_apply (p.projectedCode t).code_measurable
    measurableSet_closedBall]
  let a := x - p.d^n/4 - (1+t)*p.d^n
  let b := x + p.d^n/4
  let m := x - (1+t)*p.d^n/2
  have hp := pow_pos p.pos n
  have hn := mul_nonneg ht hp.le
  have sub : (p.projectedCode t).code ⁻¹' closedBall x (p.d^n/4) ⊆
      p.packet t n a m ∪ p.packet t n m b := by
    intro w hw
    obtain ⟨y,hy,he⟩ := p.cylinder_contains t n w
    obtain ⟨hy₁,hy₂⟩ := p.image_bounds ht hy
    rw [mem_preimage,mem_closedBall,Real.dist_eq,he,atLevel,abs_le] at hw
    rcases le_total (p.start t n (block n w)) m with hm|hm
    · exact Or.inl ⟨by dsimp [a]; linarith [mul_le_mul_of_nonneg_left hy₂ hp.le],hm⟩
    · exact Or.inr ⟨hm,by dsimp [b]; linarith [mul_nonneg hp.le hy₁]⟩
  exact (measure_mono sub).trans ((measure_union_le _ _).trans
    (add_le_add (p.packet_mass ht h n (by dsimp [m,a]; linarith))
      (p.packet_mass ht h n (by dsimp [m,b]; linarith))))

theorem hulls_positive {t : ℝ} (ht : 0 ≤ t) (h : p.Hulls t) :
    0 < p.critical t := by
  let C := p.projectedCode t
  have hr : 0 < p.d/4 := by linarith [p.pos]
  have he := p.exponent_pos (m := 4) (by decide)
  let a : ℝ≥0 := ⟨p.exponent 4,he.le⟩
  have ha : 0 < a := he
  have hB (n : ℕ) (x : ℝ) :
      codedLaw C (closedBall x (p.d/4*p.d^n)) ≤ ENNReal.ofReal (((4:ℝ)⁻¹)^n) := by
    rw [show p.d/4*p.d^n = p.d^(n+1)/4 by rw [pow_succ]; ring]
    apply (p.double_mass ht h (n+1) x).trans
    have hm : 0 < (4:ℝ) := by norm_num
    have hpow (k : ℕ) : ENNReal.ofReal (((4:ℝ)⁻¹)^k) = (4:ℝ≥0∞)⁻¹ ^ k := by
      rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos hm]
      norm_num
    rw [← hpow,← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [pow_succ]
    linarith [show 0 ≤ ((4:ℝ)⁻¹)^n by positivity]
  obtain ⟨D,hD,hBall⟩ := frostman_of_prefix_scales (codedLaw C) hr p.pos p.lt_one
    he (by norm_num : 0 ≤ (4:ℝ)⁻¹) (by simpa using (p.price (m := 4) (by decide)).ge) hB
  have hAtom (x : ℝ) : codedLaw C {x} = 0 := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (4:ℝ)⁻¹) (by norm_num)
    have hl : Tendsto (fun n : ℕ => ENNReal.ofReal (((4:ℝ)⁻¹)^n)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero, Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto _).comp hp
    apply nonpos_iff_eq_zero.mp
    refine ge_of_tendsto' hl (fun n => ?_)
    exact (measure_mono (singleton_subset_iff.mpr (mem_closedBall_self
      (mul_pos hr (pow_pos p.pos n)).le))).trans (hB n x)
  have hd : 0 < max D 1 := one_pos.trans_le (le_max_right _ _)
  have hd' : max D 1 ≠ ⊤ := (max_lt hD.lt_top (by norm_num)).ne
  exact positive_of_frostman (codedLaw C) (p.image t)
    (by rw [codedLaw_carries]; exact zero_lt_one) a ha hr hd hd' hAtom
    (fun x r hr' hle => (hBall x r hr' hle).trans (mul_le_mul_left (le_max_left _ _) _))

theorem contact_positive : 0 < p.critical ((1-2*p.d)/p.d) := by
  have hb : 0 < 1-2*p.d := by linarith [p.small]
  have hl : p.d/(1-2*p.d) ≤ 1-2*p.d := by
    rw [div_le_iff₀ hb]
    nlinarith [mul_nonneg (sub_nonneg.mpr p.lt_one.le) (show 0 ≤ 1-4*p.d by linarith [p.small])]
  have hu := p.unfolded_hulls (p.folded_hulls le_rfl hl) (div_pos p.pos hb)
  rw [inv_div] at hu
  exact p.hulls_positive (div_pos hb p.pos).le hu

end CornerProjection.Ratio
