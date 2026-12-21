import LocalPollard.MeshWitnessPhase

/-! A trial uses the same input twice. The input and target come from
periodic indicators of the same period, with the input cut to (0,1]. -/

open Set
noncomputable section

open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.MeshWitness

open Arc ArcReal PeriodicScore

def Indicators (P T : ℝ → ℝ) (h : ℝ) : Prop :=
  ∃ (r : ℝ) (V : ℝ → ℝ), r ∈ Ioc (0 : ℝ) h ∧ Profile V ∧
    Function.Periodic V r ∧ Function.Periodic T r ∧
    (∀ x, V x = 0 ∨ V x = 1) ∧ (∀ x, T x = 0 ∨ T x = 1) ∧
    P = (Ioc (0 : ℝ) 1).indicator V

theorem indicators {θ p a k r h : ℝ} (hr : k*r = 1) (hu : r ∈ Ioc (0:ℝ) h) :
    Indicators (pulses θ p k) (target θ a k) h := by
  refine ⟨r, fun x => bandArc θ p (0+k*x), hu,
    (arc_profile p ((θ+p)/2)).comp (g := fun x => 0+k*x) (by fun_prop),
    ?_, target_periodic _ _ hr, ?_, ?_, rfl⟩
  · intro x
    simp only [zero_add,mul_add,hr]
    exact arc_periodic _ _ _
  · intro x
    simp only [bandArc,arc]
    split <;> simp
  · intro x
    unfold target Drift.output farArc arc
    split <;> simp

structure Trial where
  input : ℝ → ℝ
  test : ℝ → ℝ
  level : ℝ

def Trial.value (e : Trial) (h : ℝ) := ratio e.input e.input e.test h e.level

def Trial.Valid (e : Trial) (h : ℝ) : Prop :=
  Band e.input ∧ Profile e.test ∧ e.level ∈ Icc (0 : ℝ) 1 ∧
    Tested e.test h e.level ∧ (∀ t, Tested e.test h t ↔ t ≤ e.level) ∧
    Indicators e.input e.test h

def shifted (m : ℕ) (u h : ℝ) : Trial :=
  ⟨pulseInput m (width u),pulseTest m (width u),pulseLevel (width u) (drift u) h⟩

def exactTrial (η : ℝ) (n : ℕ) : Trial :=
  ⟨fullInput η n,fullTest η n,1-2*periodPoint η⟩

variable {m n : ℕ} {η u h : ℝ}

theorem shifted_witness (hu : u ∈ Icc (1-earlyCut) (5/4))
    (hh : h ∈ Ioc (0:ℝ) 1) (hm : ((m:ℝ)+1-u)*h = 1) :
    (shifted m u h).Valid h ∧
    |(shifted m u h).value h - 1/(16*u)| ≤ 3*h/8 := by
  obtain ⟨ha,hd,hop,he⟩ := parameters hu
  have hk : ((m : ℝ)+phase (width u))*h = 1+drift u*h := by
    unfold drift
    linarith only [hm]
  obtain ⟨hp,ht,_,hb,hw,hmx,_⟩ := pulse_witness ha hd hh hk
  have hd' : drift u ∈ Icc (0:ℝ) 1 := ⟨hd.1,by linarith only [hd.2,ha.1]⟩
  have hu' := (shortPeriod_bounds hd' ⟨hh.1.le,hh.2⟩).2.1
  have hr : 0 < shortPeriod (drift u) h := by
    unfold shortPeriod
    exact div_pos hh.1 (by linarith only [mul_nonneg hd.1 hh.1.le])
  refine ⟨⟨hp,ht,hb,hw,hmx,indicators (pulse_scale hd.1 hh.1 hk) ⟨hr,hu'⟩⟩,?_⟩
  rw [← he]
  exact pulse_ratio_bounds ha hd hh hk hop

/-- Frequency n + (1-a)/2 in the early range. -/
theorem early_witness (hη : η ∈ Icc (0:ℝ) earlyCut) (hn : 0 < n) :
    let h := mesh η n
    (shifted n (1-η) h).Valid h ∧
    |(shifted n (1-η) h).value h - 1/(16*(1-η))| ≤ 3*h/8 := by
  apply shifted_witness (early_range hη) (mesh_mem hη.1 hn)
  rw [show (n:ℝ)+1-(1-η) = n+η by ring,mesh_scale hη.1 hn]

/-- Frequency n + 1 + (1-a)/2 is already admissible at phase 3/4. -/
theorem late_witness (hη : η ∈ Icc (3/4:ℝ) 1) (hn : 0 < n) :
    let h := mesh η n
    (shifted (n+1) (2-η) h).Valid h ∧
    |(shifted (n+1) (2-η) h).value h - 1/(16*(2-η))| ≤ 3*h/8 := by
  have h₀ : 0 ≤ η := by linarith only [hη.1]
  apply shifted_witness (late_range hη) (mesh_mem h₀ hn)
  rw [Nat.cast_add,Nat.cast_one,show (n:ℝ)+1+1-(2-η) = n+η by ring,mesh_scale h₀ hn]

/-- Frequency n + η in the two middle ranges. -/
theorem exact_witness (hη : η ∈ Icc (0:ℝ) 1) (hn : 0 < n) :
    let h := mesh η n
    (exactTrial η n).Valid h ∧
    |(exactTrial η n).value h - periodValue η| ≤ 3*h/2 := by
  obtain ⟨hp,ht,_,hb,hw,_⟩ := full_witness hη hn
  have hr := mesh_scale hη.1 hn
  have hh := mesh_mem hη.1 hn
  refine ⟨⟨hp,ht,hb,hw,exact_tested hb hh hr η,indicators hr ⟨hh.1,le_rfl⟩⟩,?_⟩
  change |fullSeq η n - periodValue η| ≤ _
  obtain ⟨hl,hu⟩ := fullSeq_bounds hη hn
  exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hu,hh.1]⟩

def selected (η : ℝ) (n : ℕ) : Trial :=
  if η ≤ earlyCut then shifted n (1-η) (mesh η n)
  else if η ≤ lateCut then exactTrial η n else shifted (n+1) (2-η) (mesh η n)

def loss (η : ℝ) (n : ℕ) := (selected η n).value (mesh η n)

/-- The error bound holds for every positive integer n, uniformly over
the closed phase interval, including both descriptions of an integer. -/
theorem witness (hη : η ∈ Icc (0:ℝ) 1) (hn : 0 < n) :
    (selected η n).Valid (mesh η n) ∧ |loss η n - leading η| ≤ 3*mesh η n/2 := by
  have hh := (mesh_mem hη.1 hn).1
  unfold loss selected leading
  by_cases he : η ≤ earlyCut
  · rw [if_pos he,if_pos he]
    obtain ⟨hv,hb⟩ := early_witness ⟨hη.1,he⟩ hn
    exact ⟨hv,by linarith only [hh,hb]⟩
  rw [if_neg he,if_neg he]
  by_cases hl : η ≤ lateCut
  · rw [if_pos hl,if_pos hl]
    exact exact_witness hη hn
  rw [if_neg hl,if_neg hl]
  obtain ⟨hv,hb⟩ := late_witness ⟨lateCut_bounds.1.le.trans (le_of_not_ge hl),hη.2⟩ hn
  exact ⟨hv,by linarith only [hh,hb]⟩

end LocalPollard.MeshWitness
