import CutOverlaps.PlaceSelectGuardCharge

/-! A common inner word gives a change of scale for two-sided
infinitesimal comparisons. The receiving domain may contain real
points outside the invariant real neighborhood. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

open Components

variable {A : Type*} {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

open Function

variable {p q : ℕ → List A} {P Q : MapSeq} {T : ℕ → ℂ} {G : ℂ → ℂ}
    {b : ℝ}

def rebase (b : ℝ) (P : MapSeq) : MapSeq := fun j z => P j (b * z) / b

theorem rebase_limit (nz : b ≠ 0)
    (h : TendstoUniformlyOn (fun j z => (P j z - z)/T j) G atTop ((fun z : ℂ => b*z) '' K)) :
    TendstoUniformlyOn (fun j z => (rebase b P j z - z)/(T j/b)) (fun z => G (b*z)) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε pos
  filter_upwards [h ε pos] with j hj z hz
  have val : (rebase b P j z - z)/(T j/b) = (P j (b*z) - b*z)/T j := by
    have hn : (b:ℂ) ≠ 0 := by exact_mod_cast nz
    rw [rebase,div_sub' hn,div_div_div_cancel_right₀ hn]
  rw [val]
  exact hj _ (mem_image_of_mem _ hz)

theorem rebase_maps (nz : b ≠ 0) (op : IsOpen Ω)
    (hc : IsCompact K) (hs : K ⊆ Ω)
    (hw : ∀ ε > 0, ∀ᶠ j in atTop, ∀ z ∈ ((fun z : ℂ => b*z) '' K), ‖P j z - z‖ ≤ ε) :
    ∀ᶠ j in atTop, MapsTo (rebase b P j) K Ω := by
  obtain ⟨r,hr,sub⟩ := hc.exists_cthickening_subset_open op hs
  have hn : (b:ℂ) ≠ 0 := by exact_mod_cast nz
  have hp := norm_pos_iff.mpr hn
  filter_upwards [hw (r*‖(b:ℂ)‖) (mul_pos hr hp)] with j hj z hz
  apply sub
  apply closedBall_subset_cthickening hz r
  rw [mem_closedBall,dist_eq_norm,rebase,div_sub' hn,norm_div,div_le_iff₀ hp]
  exact hj _ (mem_image_of_mem _ hz)

theorem transported (h : Infinitesimal U φ p q P Q T G)
    (u : IsOpen U) (op : IsOpen Ω) (nz : b ≠ 0)
    (into : MapsTo (fun z : ℂ => b*z) Ω U)
    (eq : ∀ z ∈ Ω, AnalyticOverlaps.Field.word φ f z = (b:ℂ)*z) :
    Infinitesimal Ω φ (fun j => f ++ p j) (fun j => f ++ q j)
      (rebase b P) (rebase b Q) (fun j => T j/b) (fun z => G (b*z)) := by
  have hn : (b:ℂ) ≠ 0 := by exact_mod_cast nz
  have cold : AnalyticOnNhd ℂ (fun z : ℂ => b*z) univ := analyticOnNhd_const.mul analyticOnNhd_id
  have hc {K : Set ℂ} (compact : IsCompact K) := compact.image (continuousOn_univ.mp cold.continuousOn)
  have hu {K : Set ℂ} (sub : K ⊆ Ω) := (into.mono_left sub).image_subset
  refine ⟨⟨fun j => by simp [h.words.length],?_⟩,?_,?_,?_,?_,?_⟩
  · intro K hk hs
    filter_upwards [h.words.equations _ (hc hk) (hu hs),
      rebase_maps nz op hk hs (fun _ he => h.motion.forward.eventual_displacement u (hc hk) (hu hs) he),
      rebase_maps nz op hk hs (fun _ he => h.motion.backward.eventual_displacement u (hc hk) (hu hs) he)]
      with j hj hP hQ
    refine ⟨hP,hQ,?_,?_⟩
    · intro z hz
      rw [AnalyticOverlaps.Field.word_append,AnalyticOverlaps.Field.word_append,comp_apply,comp_apply,eq _ (hP hz),eq _ (hs hz),rebase,
        mul_div_cancel₀ _ hn]
      exact hj.2.2.1 _ (mem_image_of_mem _ hz)
    intro z hz
    rw [AnalyticOverlaps.Field.word_append,AnalyticOverlaps.Field.word_append,comp_apply,comp_apply,eq _ (hQ hz),eq _ (hs hz),rebase,
      mul_div_cancel₀ _ hn]
    exact hj.2.2.2 _ (mem_image_of_mem _ hz)
  · simpa only [zero_div] using h.small.div_const (b:ℂ)
  · filter_upwards [h.signed] with j hj
    exact ⟨div_ne_zero hj.1 hn,by simp [Complex.div_im,hj.2]⟩
  · intro K hk hs
    filter_upwards [h.analytic _ (hc hk) (hu hs)] with j hj
    have an := cold.mono (subset_univ K)
    refine ⟨(hj.1.comp an (mapsTo_image _ _)).div_const,
      (hj.2.1.comp an (mapsTo_image _ _)).div_const,?_,?_⟩
    · intro z hz
      rw [rebase,rebase,mul_div_cancel₀ _ hn,hj.2.2.1 (mem_image_of_mem _ hz),mul_div_cancel_left₀ _ hn]
    intro z hz
    rw [rebase,rebase,mul_div_cancel₀ _ hn,hj.2.2.2 (mem_image_of_mem _ hz),mul_div_cancel_left₀ _ hn]
  · intro K hk hs
    exact rebase_limit nz (h.forward _ (hc hk) (hu hs))
  intro K hk hs
  simpa only [neg_div] using rebase_limit (T := fun j => -T j) nz (h.backward _ (hc hk) (hu hs))

end CutOverlaps.History.Sets.Shield
