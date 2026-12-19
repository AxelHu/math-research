import PeakCoeff.Link.PeakExtraction

/-! A uniform off-center gap in the original ambient space. The
remaining group coordinate after a stopped word a is a⁻¹g. This
choice absorbs its rotation exactly, with arbitrary overshoot. -/
noncomputable section
namespace PeakLink.Presentation
open PeakBridge Filter Topology
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

variable {I V G : Type*} [Fintype I] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {T : PeakSystem I V} (P : Presentation T G)

def band (l b : ℝ) := {v | P.Peak v ∧ l ≤ ‖v‖ ∧ ‖v‖ ≤ b}

theorem extremal_of_band {a : ℕ → G} (ha : Tendsto (fun n => P.C.time (a n)) atTop atTop)
    {l : ℝ} (hl : 0 < l) {x : ℕ → V} (h : ∀ n, l ≤ P.S.scale (a n)*‖x n‖)
    (hF : ∀ n : ℕ, T.θ-P.S.scale (P.step^n) < ‖T.F (x n)‖) : T.Extremal x := by
  have hs : Tendsto (fun n => P.S.scale (a n)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨P.small ha,Eventually.of_forall (fun n => P.S.pos _)⟩
  have hx : Tendsto (fun n => ‖x n‖) atTop atTop :=
    tendsto_atTop_mono (fun n => (inv_mul_le_iff₀ (P.S.pos _)).mpr (h n))
      (hs.inv_tendsto_nhdsGT_zero.atTop_mul_const hl)
  refine ⟨hx,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b hb
    filter_upwards [(P.small P.step_large).eventually_lt_const (sub_pos.mpr hb)] with n hn
    exact (lt_sub_comm.mp hn).trans (hF n)
  · intro b hb
    obtain ⟨c,hc,hcb⟩ := exists_between hb
    obtain ⟨R,hR⟩ := T.tail _ (sub_pos.mpr hc)
    filter_upwards [hx.eventually_ge_atTop R] with n hn
    have u := hR _ hn
    rw [add_sub_cancel] at u
    exact u.trans_lt hcb

theorem gap {l : ℝ} (hl : 0<l) (b : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ (N : ℕ) (δ : ℝ), 0<δ ∧ ∀ g : G, (N:ℤ) ≤ P.C.time g → ∀ x : V,
      l ≤ P.S.scale g*‖x‖ → P.S.scale g*‖x‖ ≤ b →
      (∀ v ∈ P.band l b, ε ≤ ‖x-P.center g v‖) → ‖T.F x‖ ≤ T.θ-δ := by
  by_contra! h
  choose a ht x h₁ h₂ hd hF using (fun n : ℕ => h n _ (P.S.pos (P.step^n)))
  have ha : Tendsto (fun n => P.C.time (a n)) atTop atTop :=
    tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  have hx := P.extremal_of_band ha hl h₁ hF
  obtain ⟨v,hv,hv₁,hv₂,f,_,he⟩ := P.extract hx ha hl (fun n => ⟨h₁ n,h₂ n⟩)
  obtain ⟨n,hn⟩ := (he.eventually_lt_const hε).exists
  exact hn.not_ge (hd (f n) v ⟨hv,hv₁,hv₂⟩)

theorem remaining {a : G} {f : V →L[ℝ] V} (hf : P.Lift a f) (g : G) (v : peakSpace T) :
    P.center (a⁻¹*g) v=f (P.center g v) := by
  unfold center
  rw [mul_inv_rev,inv_inv,P.act_mul,hf.agrees]

theorem stopped_gap {l : ℝ} (hl : 0<l) (b : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ (N : ℕ) (δ : ℝ), 0<δ ∧ ∀ g a : G, (N:ℤ) ≤ P.C.time g-P.C.time a →
      ∀ f, P.Lift a f → ∀ x : V,
      l ≤ P.S.scale g*‖x‖ → P.S.scale g*‖x‖ ≤ b →
      (∀ v ∈ P.band l b, ε ≤ P.S.scale a*‖x-P.center g v‖) → ‖T.F (f x)‖ ≤ T.θ-δ := by
  obtain ⟨N,δ,hδ,h⟩ := P.gap hl b hε
  refine ⟨N,δ,hδ,fun g a ht f hf x h₁ h₂ hd => ?_⟩
  have he : P.S.scale (a⁻¹*g)*‖f x‖=P.S.scale g*‖x‖ := by
    rw [hf.norm,map_mul,P.scale_inv,mul_assoc,mul_left_comm (P.S.scale g),
      inv_mul_cancel_left₀ (P.S.pos _).ne']
  apply h (a⁻¹*g) _ _ (he.ge.trans' h₁) (he.le.trans h₂)
  · intro v hv
    rw [P.remaining hf,← map_sub,hf.norm]
    exact hd v hv
  · rw [P.C.time_mul,P.C.time_inv]
    omega

/-- In the notation of the paper the stopping time lies between
n-B and n-B+L. No restriction on the letters of the word is needed. -/
theorem overshoot_gap {l : ℝ} (hl : 0<l) (b : ℝ) {η : ℝ} (hη : 0<η) (L : ℕ) :
    ∃ (N : ℕ) (δ : ℝ), 0<δ ∧ ∀ n B : ℕ, N ≤ B → B ≤ n →
      ∀ a : G, P.C.time a ≤ ((n-B+L:ℕ):ℤ) → ∀ f, P.Lift a f → ∀ x : V,
      l ≤ P.S.scale P.step^n*‖x‖ → P.S.scale P.step^n*‖x‖ ≤ b →
      (∀ v ∈ P.band l b, η ≤ P.S.scale P.step^(n-B)*‖x-P.center (P.step^n) v‖) →
      ‖T.F (f x)‖ ≤ T.θ-δ := by
  obtain ⟨N,δ,hδ,h⟩ := P.stopped_gap hl b (mul_pos (pow_pos (P.S.pos P.step) L) hη)
  refine ⟨N+L,δ,hδ,fun n B hB hn a ht f hf x h₁ h₂ hd => ?_⟩
  have hs : P.S.scale P.step^L*P.S.scale P.step^(n-B) ≤ P.S.scale a := by
    rw [← pow_add,add_comm,← map_pow]
    apply P.antitone
    rw [P.time_step]
    exact ht
  apply h (P.step^n) a _ _ hf
  · rw [map_pow]
    exact h₁
  · rw [map_pow]
    exact h₂
  · intro v hv
    refine (mul_le_mul_of_nonneg_left (hd v hv) (pow_pos (P.S.pos _) L).le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
  · rw [P.time_step]
    omega

end PeakLink.Presentation
