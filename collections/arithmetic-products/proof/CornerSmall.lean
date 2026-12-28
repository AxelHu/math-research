import CornerDifference

/-! A direct countable cover of the finite slope chart by pairs of prefixes.
No dimension theorem about products, radial projections or limit sets is used. -/
noncomputable section
namespace CornerProjection.Ratio

open Set Filter MeasureTheory Metric Topology
open scoped ENNReal
open MultiplicativeConvolutions CompactSubsystemCoding

variable (p : Ratio)

abbrev Stream := ℕ → Fin 3
abbrev Block (n : ℕ) := Fin n → Fin 3
def first (n : ℕ) (w : Stream) : Block n := fun i => w i

theorem common (n : ℕ) (w v : Stream) (h : first n w = first n v) :
    |p.model.code w - p.model.code v| ≤ 2 * p.d ^ n := by
  induction n generalizing w v with
  | zero =>
    have hw := p.model.code_mem w
    have hv := p.model.code_mem v
    rw [pow_zero,mul_one,abs_le]
    constructor <;> linarith [hw.1,hw.2,hv.1,hv.2]
  | succ n ih =>
    have h₀ : w 0 = v 0 := congrFun h 0
    have ht : first n (tail w) = first n (tail v) :=
      funext fun i => congrFun h i.succ
    rw [p.diff_step w,p.diff_step v,h₀,add_sub_add_left_eq_sub,← mul_sub,
      abs_mul,abs_of_pos p.pos,pow_succ']
    exact (mul_le_mul_of_nonneg_left (ih _ _ ht) p.pos.le).trans_eq (by ring)

def patch (R : ℝ) (n : ℕ) (b : Block n × Block n) : Set ℝ :=
  {t | ∃ u v : Stream, first n u = b.1 ∧ first n v = b.2 ∧
    1 ≤ R * |p.model.code u| ∧ |t| ≤ R ∧ t * p.model.code u = p.model.code v}

def strip (R : ℝ) := {t : ℝ | ∃ x ∈ p.F, 1 ≤ R * |x| ∧ |t| ≤ R ∧ t*x ∈ p.F}

def factor (R : ℝ) := R * (2 + 2 * R)

theorem patch_bound {R : ℝ} (hR : 0 ≤ R) {n : ℕ} (b : Block n × Block n)
    {t s : ℝ} (ht : t ∈ p.patch R n b) (hs : s ∈ p.patch R n b) :
    |t-s| ≤ factor R * p.d ^ n := by
  obtain ⟨u,v,hu,hv,hx,_,he⟩ := ht
  obtain ⟨w,z,hw,hz,_,hss,he'⟩ := hs
  have h₁ := p.common n u w (hu.trans hw.symm)
  have h₂ := p.common n v z (hv.trans hz.symm)
  calc
    |t-s| ≤ |t-s| * (R * |p.model.code u|) := le_mul_of_one_le_right (abs_nonneg _) hx
    _ = R * |(p.model.code v - p.model.code z) - s*(p.model.code u - p.model.code w)| := by
      rw [← he, ← he', show t * p.model.code u - s * p.model.code w -
        s * (p.model.code u - p.model.code w) = (t-s) * p.model.code u by ring,abs_mul]
      ring
    _ ≤ R * (2*p.d^n + R*(2*p.d^n)) := by
      apply mul_le_mul_of_nonneg_left _ hR
      refine (abs_sub _ _).trans (add_le_add h₂ ?_)
      rw [abs_mul]
      exact mul_le_mul hss h₁ (abs_nonneg _) hR
    _ = _ := by unfold factor; ring

theorem patch_volume {R : ℝ} (hR : 0 ≤ R) (n : ℕ) (b : Block n × Block n) :
    volume (p.patch R n b) ≤ ENNReal.ofReal (2 * factor R * p.d ^ n) := by
  rcases (p.patch R n b).eq_empty_or_nonempty with he|⟨s,hs⟩
  · rw [he,measure_empty]; exact zero_le _
  let l := factor R * p.d ^ n
  have hsub : p.patch R n b ⊆ Icc (s-l) (s+l) := by
    intro t ht
    have h : |t-s| ≤ l := p.patch_bound hR b ht hs
    rw [abs_le] at h
    constructor <;> linarith [h.1,h.2]
  refine (measure_mono hsub).trans_eq ?_
  rw [Real.volume_Icc]
  congr 1
  unfold l
  ring

theorem strip_cost {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    volume (p.strip R) ≤ ENNReal.ofReal (2 * factor R * (9 * p.d) ^ n) := by
  have hsub : p.strip R ⊆ ⋃ b, p.patch R n b := by
    rintro t ⟨_,⟨u,rfl⟩,h₁,h₂,⟨v,hv⟩⟩
    exact mem_iUnion.mpr ⟨(first n u,first n v),u,v,rfl,rfl,h₁,h₂,hv.symm⟩
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le volume _).trans ?_)
  refine (Finset.sum_le_sum (fun b _ => p.patch_volume hR n b)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
  have hc : Fintype.card (Block n × Block n) = 9 ^ n := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← mul_pow]
    rfl
  rw [hc]
  congr 1
  push_cast
  rw [mul_pow]
  ring

theorem strip_null (hd : p.d < 1 / 9) {R : ℝ} (hR : 0 ≤ R) : volume (p.strip R) = 0 := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 9*p.d by linarith [p.pos]) (show 9*p.d < 1 by linarith)
  have ht' : Tendsto (fun n : ℕ => ENNReal.ofReal (2*factor R*(9*p.d)^n)) atTop (𝓝 0) := by
    simpa using (ENNReal.continuous_ofReal.tendsto _).comp (ht.const_mul (2*factor R))
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' ht' (fun n => p.strip_cost hR n))

theorem collisions_null (hd : p.d < 1 / 9) : volume p.collisions = 0 := by
  have hsub : p.collisions ⊆ ⋃ m : ℕ, p.strip m := by
    intro t ht
    obtain ⟨x,hx,hne,htx⟩ := (p.collision_iff _).mp ht
    obtain ⟨m,hm⟩ := exists_nat_gt (max (1 / |x|) |t|)
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hm
    exact mem_iUnion.mpr ⟨m,x,hx,((div_lt_iff₀ (abs_pos.mpr hne)).mp h₁).le,h₂.le,htx⟩
  exact measure_mono_null hsub (measure_iUnion_null (fun m => p.strip_null hd (Nat.cast_nonneg m)))

end CornerProjection.Ratio
