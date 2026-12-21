import LocalPollard.MeshWitnessPulse

/-! The two phase thresholds and the parameters of the genuine witnesses. -/

open Set
noncomputable section

open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.MeshWitness

open PeriodicScore

def earlyCut : ℝ := (3-Real.sqrt 3)/4
def lateCut : ℝ := (3-Real.sqrt 2)/2

/-- The four branches, using the known two-piece exact-period coefficient. -/
def leading (η : ℝ) :=
  if η ≤ earlyCut then 1/(16*(1-η))
  else if η ≤ lateCut then periodValue η else 1/(16*(2-η))

def width (u : ℝ) := 1/(4*u)
def drift (u : ℝ) := phase (width u)+u-1

theorem earlyCut_bounds : earlyCut ∈ Icc (3/10:ℝ) (1/3) := by
  have hn := Real.sqrt_nonneg 3
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  unfold earlyCut
  constructor <;> nlinarith only [hn,hs]

theorem lateCut_bounds : lateCut ∈ Ioo (3/4:ℝ) (4/5) := by
  have hn := Real.sqrt_nonneg 2
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  unfold lateCut
  constructor <;> nlinarith only [hn,hs]

theorem cut_lt : earlyCut < lateCut := by
  linarith only [earlyCut_bounds.2,lateCut_bounds.1]

theorem earlyCut_root : 8*earlyCut^2-12*earlyCut+3 = 0 := by
  unfold earlyCut
  linarith only [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

theorem lateCut_root : 4*(2-lateCut)*(1-lateCut) = 1 := by
  unfold lateCut
  linarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

variable {η u : ℝ}

/-- A common admissible interval for u = 1-η or 2-η.
In particular the fractional part of the last window never saturates. -/
theorem parameters (hu : u ∈ Icc (1-earlyCut) (5/4)) :
    width u ∈ Icc (0 : ℝ) (1/2) ∧ drift u ∈ Icc (0 : ℝ) (1-width u) ∧
      4*width u*(1-phase (width u)+drift u) = 1 ∧ width u/4 = 1/(16*u) := by
  have hl : 1/2 ≤ u := by linarith only [hu.1,earlyCut_bounds.2]
  have hp : 0 < u := by linarith only [hl]
  have hw : width u ∈ Icc (0 : ℝ) (1/2) :=
    ⟨one_div_nonneg.mpr (by positivity),
      (div_le_iff₀ (by positivity : 0 < 4*u)).mpr (by linarith only [hl])⟩
  have he : 4*u*width u = 1 := mul_one_div_cancel (by positivity)
  have hq : 8*u^2-4*u-1 ≥ 0 := by
    have ht := mul_nonneg (sub_nonneg.mpr hu.1)
      (show 0 ≤ 8*(u+1-earlyCut)-4 by linarith only [hl,earlyCut_bounds.2])
    linarith only [ht,earlyCut_root]
  refine ⟨hw,⟨?_,?_⟩,?_,?_⟩
  · apply nonneg_of_mul_nonneg_right _ hp
    unfold drift phase
    linarith only [hq,he]
  · unfold drift phase
    linarith only [hu.2,hw.2]
  · unfold drift
    linarith only [he]
  · unfold width
    ring

theorem early_range (hη : η ∈ Icc (0:ℝ) earlyCut) :
    1-η ∈ Icc (1-earlyCut) (5/4) :=
  ⟨by linarith only [hη.2],by linarith only [hη.1]⟩

theorem late_range (hη : η ∈ Icc (3/4:ℝ) 1) :
    2-η ∈ Icc (1-earlyCut) (5/4) :=
  ⟨by linarith only [hη.2,earlyCut_bounds.1],by linarith only [hη.1]⟩

theorem early_cross : 1/(16*(1-earlyCut)) = periodValue earlyCut := by
  have h₁ : 0 < 1-earlyCut := by linarith only [earlyCut_bounds.2]
  have h₂ : 0 < 9-8*earlyCut := by linarith only [earlyCut_bounds.2]
  rw [periodValue,if_pos (by linarith only [earlyCut_bounds.2])]
  apply (div_eq_div_iff (by positivity) h₂.ne').mpr
  linarith only [congrArg (fun x : ℝ => x^2) earlyCut_root]

theorem late_cross : periodValue lateCut = 1/(16*(2-lateCut)) := by
  have h₁ : 0 < 2-lateCut := by linarith only [lateCut_bounds.2]
  rw [periodValue,if_neg (not_le.mpr lateCut_bounds.1)]
  apply (div_eq_div_iff (by norm_num) (by positivity)).mpr
  linarith only [lateCut_root]

theorem leading_early (h : η ≤ earlyCut) : leading η = 1/(16*(1-η)) :=
  if_pos h

theorem leading_exact (h : η ∈ Icc earlyCut lateCut) : leading η = periodValue η := by
  rcases h.1.eq_or_lt with he | ht
  · subst η
    exact (leading_early le_rfl).trans early_cross
  rw [leading,if_neg (not_le.mpr ht),if_pos h.2]

theorem leading_middle (h : η ∈ Icc earlyCut (3/4)) :
    leading η = 4*η*(1-η)^2/(9-8*η) := by
  rw [leading_exact ⟨h.1,h.2.trans lateCut_bounds.1.le⟩,periodValue,if_pos h.2]

theorem leading_tail (h : η ∈ Icc (3/4) lateCut) : leading η = (1-η)/4 := by
  rw [leading_exact ⟨by linarith only [h.1,earlyCut_bounds.2],h.2⟩,periodValue]
  rcases h.1.eq_or_lt with he | ht
  · subst η
    norm_num
  exact if_neg (not_le.mpr ht)

theorem leading_late (h : lateCut ≤ η) : leading η = 1/(16*(2-η)) := by
  rcases h.eq_or_lt with he | ht
  · subst η
    exact (leading_exact ⟨cut_lt.le,le_rfl⟩).trans late_cross
  rw [leading,if_neg (not_le.mpr (cut_lt.trans ht)),if_neg (not_le.mpr ht)]

end LocalPollard.MeshWitness
