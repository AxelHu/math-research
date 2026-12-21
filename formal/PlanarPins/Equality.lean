import PlanarPins.Branches

/-! All source depths follow from one relative information test and the endpoint equality. -/

noncomputable section
open Set Filter SharpProfiles
open scoped Classical

namespace PlanarPins


/-- Downward propagation of distance information from the finest cells.
There is no need to take a limit for the rounded distance entropies. -/
def Distance (g X : ℝ → ℝ) :=
  ∀ y ∈ Icc (0:ℝ) 1, g 1-X 1 ≤ g y-X y+(1-y)

structure Shape (t : ℝ) (f g X : ℝ → ℝ) : Prop where
  finalPin : f 1 = t
  finalSource : g 1 = source t
  pin : ∀ y ∈ Icc (0:ℝ) 1, pinFloor t y ≤ f y
  spatialEq : ∀ y ∈ Icc (0:ℝ) 1, X y = spatial t y
  sourceBound : ∀ y ∈ Icc (0:ℝ) 1, sourceFloor t y ≤ g y

variable {t u : ℝ} {f g X : ℝ → ℝ}

theorem source_decomposition (t u : ℝ) : sourceFloor t u = u+spatial t u := by
  unfold sourceFloor spatial
  rw [add_min,two_mul]

theorem equality (S : Steps t f X) (hz : g 0 = 0) (h₁ : source t ≤ g 1)
    (hI : Distance g X) : Shape t f g X := by
  have h₀ := hI 0 ⟨le_rfl,zero_le_one⟩
  rw [hz,S.space.zero] at h₀
  have hh : source t = 1+rho t := by unfold source rho; ring
  have hx : rho t ≤ X 1 := by linarith only [hh,h₀,h₁]
  obtain ⟨hf,hx',_,_,_,ha⟩ := S.rigid hx
  refine ⟨hf,by linarith only [hh,h₀,h₁,hx'],fun _ hy => (ha _ hy).1,
    fun _ hy => (ha _ hy).2,?_⟩
  intro y hy
  rw [source_decomposition,←(ha y hy).2]
  linarith only [hI y hy,hh,h₁,hx']

theorem symmetric (S : Steps (5/4) f X) (hz : g 0 = 0) (h₁ : 5/4 ≤ g 1)
    (hI : Distance g X) :
    f 1 = 5/4 ∧ g 1 = 5/4 ∧
    ∀ y ∈ Icc (0:ℝ) 1,
      min (2*y) (min (y+1/2) (5/4)) ≤ f y ∧
      min (2*y) (y+1/4) ≤ g y ∧ X y = min y (1/4) := by
  have hh : source (5/4) = 5/4 := by norm_num [source]
  have hs := equality S hz (hh.le.trans h₁) hI
  refine ⟨hs.finalPin,hs.finalSource.trans hh,?_⟩
  intro y hy
  have hb : bend (5/4) = 1/2 := by norm_num [bend,stop]
  have hr : rho (5/4) = 1/4 := by norm_num [rho]
  simpa only [pinFloor,sourceFloor,spatial,hb,hr] using
    And.intro (hs.pin y hy) (And.intro (hs.sourceBound y hy) (hs.spatialEq y hy))

end PlanarPins
