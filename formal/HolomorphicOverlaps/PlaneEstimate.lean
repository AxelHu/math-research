import HolomorphicOverlaps.PlaneSchedule

/-!
# An estimate for actual finite trials

The lower precision bound T₀ is independent of both the total length
and the number of outcomes. The base B can be increased arbitrarily.
-/

noncomputable section
namespace HolomorphicOverlaps.History
open AnalyticOverlaps.Guard Set Filter

variable {ι : Type*} {U : Type} {Ω O K : Set ℂ} {φ : ι → ℂ → ℂ}
  [DecidableEq U] {m M : ℕ} {c : Coding ι U m} {α σ cost : ℝ}

def Estimate (Ω O : Set ℂ) (φ : ι → ℂ → ℂ) (c : Coding ι U m)
    (α B₀ T₀ δ η rate : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (w₀ : I → ℝ) (E : I → Prop) (n : ℕ) (J : Finset ℕ)
    (p : ℕ → I → I) (R : ℕ → I → ℂ → ℂ) (s d : ℕ → ℕ) (B T : ℝ),
    B₀ ≤ B → T₀ ≤ T → (∀ i, 0 ≤ w₀ i) → (∑ i, w₀ i) = 1 →
    Clock n s d → Trial Ω O φ c α δ (threshold η B T s) w₀ E n J p R d →
    (∀ i, E i → ∀ x ∈ closure Ω, ‖R n i x - x‖ ≤ (2:ℝ)^(-(2*(B^(s n)*T)))) →
    probability w₀ E ≤ (2:ℝ)^(-(rate*J.card))

def Suppression (Ω O : Set ℂ) (φ : ι → ℂ → ℂ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ (U : Type) [Fintype U] [DecidableEq U] (c : Coding ι U m),
    ∀ α > 0, ∃ B₀ > 1, ∃ T₀ > 1, ∃ δ > 0, ∃ η > 0, ∃ rate > 0,
      Estimate Ω O φ c α B₀ T₀ δ η rate

lemma base_two (j : ℕ) (v : ℝ) :
    Real.exp (-(j*v)/2) = (2:ℝ)^(-(v/(2*Real.log 2)*j)) := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  congr 1
  have he := (Real.log_pos (show (1:ℝ) < 2 by norm_num)).ne'
  field_simp

theorem Monitor.estimate [Fintype ι] (g : Monitor Ω O K φ)
    (law : ReturnLaw Ω K φ c α σ M cost) (hM : 0 < M)
    (hσ : 0 < σ) (hc : 0 < cost) :
    ∃ B₀ > 1, ∃ T₀ > 1, ∃ δ > 0, ∃ η > 0, ∃ rate > 0,
      Estimate Ω O φ c α B₀ T₀ δ η rate := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt
    (g.gain * ((Fintype.card ι ^ 2 : ℕ):ℝ)) (by norm_num : (1:ℝ) < 2)
  have hg := g.price_pos
  have hw := g.width_pos (M := M)
  let C := r+1
  let D := (C:ℝ)*g.width M
  have ha : g.gain * ((Fintype.card ι ^ 2 : ℕ):ℝ) ≤ 2^C :=
    hr.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  let δ := min (min (1/2) g.slack) σ
  have hd : 0 < δ := lt_min (lt_min (by norm_num) g.positive) hσ
  have hu : (1:ℝ) < ((2*g.price : ℕ):ℝ) := by
    exact_mod_cast (show 1 < 2*g.price by omega)
  refine ⟨_,hu, D+2, ?_, δ,hd, 1/(2*(g.width M:ℝ)), by positivity, cost/(2*Real.log 2),
    by positivity, ?_⟩
  · have hD : 0 ≤ D := by unfold D; positivity
    linarith
  intro I _ _ _ w₀ E n J p R s d B T hB hT hw₀ ht clock h hf
  rw [← base_two]
  exact h.schedule g law hM clock hw₀ ht ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _) (Nat.succ_pos r)
    ha hB ((show D ≤ D+2 by linarith).trans hT) hf

theorem Monitor.suppression [Finite ι] (g : Monitor Ω O K φ)
    (h : ReturnFamily Ω K φ) : Suppression Ω O φ := by
  letI := Fintype.ofFinite ι
  filter_upwards [h] with m hm
  intro U hU hd c α hα
  obtain ⟨σ,hσ,M,hM,cost,hc,law⟩ := hm U c α hα
  exact g.estimate law hM hσ hc

end HolomorphicOverlaps.History
