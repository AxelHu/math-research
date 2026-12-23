import CutOverlaps.PlaceSelectGuardProjective

/-! A small disk in an invariant real neighborhood suffices for the
Lie algebra dichotomy. A power of the distinguished letter puts the
whole observation domain in that disk. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

open Components

variable {A : Type*} {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

variable {i : A} {a : ℝ}

theorem small_word (F : RealMultipliers.OpenFamily Ω φ) (bounded : Bornology.IsBounded Ω)
    (lin : ∀ z ∈ Ω, φ i z = (a:ℂ)*z) (ha : 0 < |a|) (small : |a| < 1)
    {r : ℝ} (hr : 0 < r) :
    ∃ (f : List A) (b : ℝ), b ≠ 0 ∧ |b| ≤ 1 ∧
      (∀ z ∈ Ω, AnalyticOverlaps.Field.word φ f z = (b:ℂ)*z) ∧
      MapsTo (fun z : ℂ => b*z) Ω (ball 0 r) := by
  obtain ⟨R,_,sub⟩ := bounded.subset_closedBall_lt 0 (0:ℂ)
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) small).mul_const R
  obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds (by rwa [zero_mul] : 0*R < r))).exists
  refine ⟨List.replicate n i,a^n,pow_ne_zero _ (abs_pos.mp ha),?_,?_,?_⟩
  · rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) small.le
  · intro z hz
    rw [Complex.ofReal_pow]
    clear hn
    induction n generalizing z with
    | zero => simp [AnalyticOverlaps.Field.word]
    | succ n ih =>
      rw [List.replicate_succ,AnalyticOverlaps.Field.word,Function.comp_apply,
        ih _ ((F.letter i).maps hz),lin _ hz,pow_succ,mul_assoc]
  intro z hz
  rw [mem_ball,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_pow]
  have h := mem_closedBall.mp (sub hz)
  rw [dist_zero_right] at h
  exact (mul_le_mul_of_nonneg_left h (pow_nonneg (abs_nonneg _) _)).trans_lt hn

theorem axis_traces {J : Set ℂ} {p q : ℕ → List A} {E : MapSeq} {l : ℕ}
    (F : RealMultipliers.OpenFamily Ω φ) (bounded : Bornology.IsBounded Ω)
    (lin : ∀ z ∈ Ω, φ i z = (a:ℂ)*z) (ha : 0 < |a|) (small : |a| < 1)
    (np : ¬ Fractional Ω φ) (u : IsOpen U) (zero : (0:ℂ) ∈ U) (sub : U ⊆ Ω)
    (letters : ∀ j, Branch U (φ j)) (family : CommonFamily U φ p q E J l)
    (op : IsOpen Δ) (inside : Δ ⊆ Ω) : AllTraces Δ φ := by
  obtain ⟨r,hr,room⟩ := Metric.isOpen_iff.mp u _ zero
  obtain ⟨f,b,nz,smallb,eq,into⟩ := small_word F bounded lin ha small hr
  have mid : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self hr
  have localLetters (j : A) : Branch (ball 0 r) (compress φ f j) := by
    have h := branch_word letters (j::f)
    refine ⟨h.analytic.mono room,?_,fun _ hx => h.noncritical _ (room hx),
      fun _ hx => h.real _ (room hx)⟩
    intro z hz
    have y := (F.letter j).maps (sub (room hz))
    rw [compress,AnalyticOverlaps.Field.word,Function.comp_apply,eq _ y]
    exact into y
  have law : EqOn (compress φ f i) (fun z => ((b*a:ℝ):ℂ)*z) (ball 0 r) := by
    intro z hz
    have h := sub (room hz)
    rw [compress,AnalyticOverlaps.Field.word,Function.comp_apply,
      eq _ ((F.letter i).maps h),lin _ h,Complex.ofReal_mul,← mul_assoc]
  have hab : ‖b*a‖ < 1 := by
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left ha.le smallb).trans_lt small
  have all := (generated_dichotomy isOpen_ball (convex_ball (0:ℂ) r).isPreconnected
    mid localLetters i (mul_ne_zero nz (abs_pos.mp ha)) hab law).resolve_right
      (fun h => np (projective F nz eq (sub zero) (ball_mem_nhds _ hr) h))
  have cut := captures_attainable (φ := φ) op
  have one : power 0 ∈ attainable Δ φ op := by
    have h := scale_words family u op nz ((into.mono_left inside).mono_right room) (fun _ hz => eq _ (inside hz)) []
    change (fun z : ℂ => inverseDerivative (AnalyticOverlaps.Field.word φ []) (b*z)) ∈ attainable Δ φ op at h
    simpa [inverseDerivative,AnalyticOverlaps.Field.word,power] using h
  have adm : Admissible (ball 0 r) (compress φ f) (scaled b (attainable Δ φ op)) := by
    refine ⟨scaled_lie nz ⟨one,cut.bracket_mem⟩,scaled_closed (into.mono_left inside) cut.closed,?_⟩
    intro w
    rw [compressed]
    exact scale_words family u op nz ((into.mono_left inside).mono_right room) (fun _ hz => eq _ (inside hz)) _
  exact scaled_full nz (G := attainable Δ φ op) (fun P => generated_le adm (all P))

end CutOverlaps.History.Sets.Shield
