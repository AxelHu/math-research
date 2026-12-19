import PeakCoeff.Link.ActualPeakSystem

/-! The number of peak orbits is intrinsic. Half-open annuli work at
every positive radius. One can remove both boundaries after avoiding
a finite list of radii in a single reference annulus. -/
noncomputable section
namespace PeakLink.Presentation
open PeakBridge Filter Topology Set
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

variable {I V G : Type*} [Fintype I] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {T : PeakSystem I V}
  (P : Presentation T G)

def slice (a : ℝ) : Set (peakSpace T) :=
  {v | P.Peak v ∧ a ≤ ‖v‖ ∧ ‖v‖ < a/P.S.scale P.step}

theorem slice_finite {a : ℝ} (ha : 0<a) : (P.slice a).Finite :=
  (P.finite_annulus ha _).subset (fun _ h => ⟨h.1,h.2.1,h.2.2.le⟩)

theorem time_zpow (n : ℤ) : P.C.time (P.step^n)=n := by
  cases n with
  | ofNat n =>
    change P.C.time (P.step^(n:ℤ))=(n:ℤ)
    rw [zpow_natCast,P.time_step]
  | negSucc n =>
    rw [zpow_negSucc,P.C.time_inv,P.time_step]
    omega

theorem scale_zpow (n : ℤ) : P.S.scale (P.step^n)=P.S.scale P.step^n := by
  cases n with
  | ofNat n =>
    change P.S.scale (P.step^(n:ℤ))=P.S.scale P.step^(n:ℤ)
    rw [zpow_natCast,zpow_natCast,map_pow]
  | negSucc n => rw [zpow_negSucc,zpow_negSucc,P.scale_inv,map_pow]

theorem enter_slice {a : ℝ} (ha : 0<a) {v : peakSpace T} (hv : P.Peak v) :
    ∃ n : ℤ, P.act (P.step^n) v ∈ P.slice a := by
  have hr := P.S.pos P.step
  obtain ⟨n,hl,hu⟩ := exists_mem_Ico_zpow (div_pos (norm_pos_iff.mpr hv.1) ha)
    ((one_lt_inv₀ hr).mpr P.step_lt)
  refine ⟨n,P.invariant hv _,?_⟩
  rw [P.norm_act,P.scale_zpow]
  rw [inv_zpow,le_div_iff₀ ha,inv_mul_le_iff₀ (zpow_pos hr _)] at hl
  rw [inv_zpow,zpow_add₀ hr.ne',zpow_one,mul_inv_rev,div_lt_iff₀ ha,
    mul_assoc,lt_inv_mul_iff₀ hr,lt_inv_mul_iff₀ (zpow_pos hr _)] at hu
  refine ⟨hl,?_⟩
  rw [lt_div_iff₀ hr,mul_assoc,mul_comm ‖v‖]
  exact hu

theorem unique_shift {a : ℝ} {v : peakSpace T} (hv : v ∈ P.slice a)
    (n : ℤ) (hn : P.act (P.step^n) v ∈ P.slice a) : n=0 := by
  have no (u : peakSpace T) (hu : u ∈ P.slice a) (m : ℤ) (hm : 0<m)
      (hs : P.act (P.step^m) u ∈ P.slice a) : False := by
    have he := hs.2.1
    rw [P.norm_act] at he
    have hh := P.antitone P.step (P.step^m) (by rw [P.step_time,P.time_zpow]; omega)
    have hl := he.trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
    exact ((lt_div_iff₀' (P.S.pos _)).mp hu.2.2).not_ge hl
  rcases lt_trichotomy n 0 with h|h|h
  · apply False.elim
    apply no _ hn (-n) (neg_pos.mpr h)
    rw [← P.act_mul,zpow_neg,mul_inv_cancel,P.act_one]
    exact hv
  · exact h
  · exact (no _ hv n h hn).elim

theorem slice_mono {a b : ℝ} (hb : 0<b) : (P.slice a).ncard ≤ (P.slice b).ncard := by
  classical
  have h (v : peakSpace T) : ∃ n : ℤ, v ∈ P.slice a → P.act (P.step^n) v ∈ P.slice b := by
    by_cases hv : v ∈ P.slice a
    · obtain ⟨n,hn⟩ := P.enter_slice hb hv.1
      exact ⟨n,fun _ => hn⟩
    exact ⟨0,fun h => (hv h).elim⟩
  choose n hn using h
  apply Set.ncard_le_ncard_of_injOn (fun v => P.act (P.step^(n v)) v) hn _ (P.slice_finite hb)
  intro u hu v hv he
  dsimp only at he
  have he' : P.act (P.step^(n u - n v)) u = v := by
    rw [zpow_sub,P.act_mul,he,← P.act_mul,mul_inv_cancel,P.act_one]
  have ht := P.unique_shift hu (n u - n v) (by rw [he']; exact hv)
  rwa [ht,zpow_zero,P.act_one] at he'

theorem slice_count {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (P.slice a).ncard=(P.slice b).ncard :=
  (P.slice_mono hb).antisymm (P.slice_mono ha)

theorem slice_positive {x : ℕ → V} (hx : T.Extremal x) {a : ℝ} (ha : 0<a) :
    0 < (P.slice a).ncard := by
  obtain ⟨v,hv,_⟩ := P.nonempty hx
  obtain ⟨n,hn⟩ := P.enter_slice ha hv
  exact (Set.ncard_pos (P.slice_finite ha)).mpr ⟨_,hn⟩

theorem avoid_boundaries {l h : ℝ} (hl : 0<l) (hh : l<h) :
    ∃ a ∈ Set.Ioo l h, ∀ v, P.Peak v → ‖v‖ ≠ a ∧ ‖v‖ ≠ a/P.S.scale P.step := by
  have hf := (P.finite_annulus hl h).image (fun u : peakSpace T => ‖u‖)
  obtain ⟨a,ha,he⟩ := (Set.Ioo_infinite hh).exists_notMem_finite hf
  have hne (v) (hv : P.Peak v) : ‖v‖≠a := by
    intro e
    exact he ⟨v,⟨hv,ha.1.le.trans e.ge,e.le.trans ha.2.le⟩,e⟩
  refine ⟨a,ha,fun v hv => ⟨hne v hv,fun hd => hne _ (P.invariant hv P.step) ?_⟩⟩
  rw [P.norm_act,hd,mul_div_cancel₀ _ (P.S.pos _).ne']

end PeakLink.Presentation
