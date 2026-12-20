import AnalyticOverlaps.FieldConjugate

/-!
# Two-sided infinitesimal actions of word ratios

In addition to the two uniform first-order limits, keep all exact
word equations and an actual inverse at the moving endpoint. These
data are uniform on the chosen compact set.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology Function

structure Infinitesimal {ι : Type*} (Ω : Set ℂ) (φ : ι → ℂ → ℂ)
    (p q : ℕ → List ι) (A B : MapSeq) (T : ℕ → ℂ) (W : ℂ → ℂ) : Prop where
  words : WordRatios φ p q A B Ω
  small : Tendsto T atTop (𝓝 0)
  signed : ∀ᶠ j : ℕ in atTop, T j ≠ 0 ∧ (T j).im = 0
  analytic : ∀ K : Set ℂ, IsCompact K → K ⊆ Ω → ∀ᶠ j : ℕ in atTop,
    AnalyticOnNhd ℂ (A j) K ∧ AnalyticOnNhd ℂ (B j) K ∧
      LeftInvOn (B j) (A j) K ∧ LeftInvOn (A j) (B j) K
  forward : ∀ K : Set ℂ, IsCompact K → K ⊆ Ω →
    TendstoUniformlyOn (fun j z => (A j z - z) / T j) W atTop K
  backward : ∀ K : Set ℂ, IsCompact K → K ⊆ Ω →
    TendstoUniformlyOn (fun j z => (B j z - z) / (-T j)) W atTop K

variable {ι : Type*} {φ : ι → ℂ → ℂ} {p q : ℕ → List ι}
variable {Ω K : Set ℂ} {U V G W : MapSeq} {κ R : ℝ}

lemma WordRatios.conjugated_words {T : ℕ → ℂ}
    (hw : WordRatios φ p q U V Ω) (w : List ι) (hF : Branch Ω (word φ w))
    (hu : ∀ K, IsCompact K → K ⊆ Ω → TransportOn Ω (word φ w) U T K)
    (hv : ∀ K, IsCompact K → K ⊆ Ω → TransportOn Ω (word φ w) V (fun j => -T j) K) :
    WordRatios φ (fun j => w ++ p j) (fun j => w ++ q j)
      (conjugated Ω (word φ w) U) (conjugated Ω (word φ w) V) Ω := by
  refine ⟨fun j => by simp [hw.length j], ?_⟩
  intro K hc hk
  have hfk := hc.image_of_continuousOn (hF.analytic.continuousOn.mono hk)
  have hsub : word φ w '' K ⊆ Ω := image_subset_iff.mpr fun _ hz => hF.maps (hk hz)
  filter_upwards [hw.equations _ hfk hsub, (hu K hc hk).exact, (hv K hc hk).exact]
    with j he h₁ h₂
  refine ⟨h₁.2.1, h₂.2.1, ?_, ?_⟩
  · intro z hz
    rw [word_append, word_append, comp_apply, comp_apply, h₁.2.2 z hz]
    exact he.2.2.1 _ (mem_image_of_mem _ hz)
  · intro z hz
    rw [word_append, word_append, comp_apply, comp_apply, h₂.2.2 z hz]
    exact he.2.2.2 _ (mem_image_of_mem _ hz)

variable {P Q : MapSeq}

theorem Translations.infinitesimal (h : Translations P Q W G U V R)
    (ho : IsOpen Ω) (hR : 0 < R) (hΩ : Ω ⊆ closedBall 0 (R / 2))
    (hw : WordRatios φ p q U V Ω) (w : List ι) (hF : Branch Ω (word φ w))
    (hκ : 0 < κ) (hl : LowerOn Ω (word φ w) κ) :
    Infinitesimal Ω φ (fun j => w ++ p j) (fun j => w ++ q j)
      (conjugated Ω (word φ w) U) (conjugated Ω (word φ w) V) (steps G W)
      (inverseDerivative (word φ w)) := by
  have hsub := hΩ.trans (closedBall_subset_closedBall (by linarith : R / 2 ≤ R))
  have hu (K : Set ℂ) (hc : IsCompact K) (hk : K ⊆ Ω) :=
    h.up.conjugate ho hsub hF hκ hl hc hk
  have hv (K : Set ℂ) (hc : IsCompact K) (hk : K ⊆ Ω) :=
    h.down.conjugate ho hsub hF hκ hl hc hk
  refine ⟨hw.conjugated_words w hF hu hv, h.small,
    h.nondegenerate.mono (fun _ hj => hj.2.2), ?_,
    fun K hc hk => (hu K hc hk).limit, fun K hc hk => (hv K hc hk).limit⟩
  intro K hc hk
  obtain ⟨_, _, he⟩ := h.estimates
  filter_upwards [he, (hu K hc hk).exact, (hv K hc hk).exact] with j hj h₁ h₂
  refine ⟨h₁.1, h₂.1, ?_, ?_⟩
  · intro z hz
    change Function.invFunOn (word φ w) Ω (V j (word φ w (conjugated Ω (word φ w) U j z))) = z
    rw [h₁.2.2 z hz, hj.leftInv (hΩ (hF.maps (hk hz)))]
    exact (hl.injOn hκ).leftInvOn_invFunOn (hk hz)
  · intro z hz
    change Function.invFunOn (word φ w) Ω (U j (word φ w (conjugated Ω (word φ w) V j z))) = z
    rw [h₂.2.2 z hz, hj.rightInv (hΩ (hF.maps (hk hz)))]
    exact (hl.injOn hκ).leftInvOn_invFunOn (hk hz)

end AnalyticOverlaps.Field
