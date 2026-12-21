import PlanarPins.Rounding

/-! At a coarse and a fine depth, bound the lost information using the original source law. -/

noncomputable section
open Set Filter SharpProfiles SpreadProjections PinnedProfiles PairedEntropy IrregularPins Real
open scoped Classical

namespace PlanarPins


/-- P is the original joint law, Q the tilt and R the rounded reference.
Noise is the event on which the observation predicts the distance cell
up to exp c choices. The source tags need not be nested. -/
structure Trial (Ω A B I J : Type*) [Fintype Ω] [Fintype J] where
  Q : Law Ω
  P : Law Ω
  R : Law Ω
  pin : Ω → A
  obs : Ω → B
  fine : Ω → I
  coarse : Ω → I
  last : Ω → J
  first : Ω → J
  keep : Ω → Prop
  K : ℝ
  M : ℝ
  L : ℝ
  c : ℝ
  l : ℝ
  density : Density Q P K
  rounded : Density P R M
  indep : Rounded R pin fine last obs
  nesting : Refines first last
  positive : 0 ≤ L
  bounded : 0 ≤ c
  total : 0 ≤ l
  descendants : branching (bundle pin first) last L
  spatialCount : branching (bundle pin coarse) first c
  allCount : branching (bundle pin obs) first l
  prediction : ∀ x, 0 < Q.w x →
    ((selected Q (bundle pin obs) first keep x).card:ℝ) ≤ exp c

namespace Trial

variable {Ω A B I J : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [Fintype I] [Fintype J] (T : Trial Ω A B I J)

/-- The source information is taken relative to P, with the spatial
conditional entropy evaluated under Q. -/
def score (D : Ω → I) :=
  T.Q.ev (info T.P T.pin D) - givenH T.Q (bundle T.pin T.obs) D

def loss := 2*T.K+T.M+log 2+2*T.c + T.l*(exp T.K * T.P.mass (fun x => ¬T.keep x))

theorem upper :
    flow T.Q T.pin T.fine T.obs ≤ givenH T.Q T.pin T.first + T.L+(T.K+T.M) := by
  have h := rounding T.Q T.P T.R T.pin T.fine T.last T.obs
    T.density T.rounded T.indep
  rw [givenH_add T.Q T.pin T.nesting] at h
  exact h.trans (add_le_add (add_le_add le_rfl
    (givenH_cap T.Q T.positive T.descendants)) le_rfl)

theorem lower :
    givenH T.Q T.pin T.first ≤ flow T.Q T.pin T.coarse T.obs + T.c +
      (log 2 + T.c + T.l*(exp T.K * T.P.mass (fun x => ¬T.keep x))) :=
  (PlanarPins.coarse T.Q T.pin T.coarse T.first T.obs).trans
    (add_le_add (add_le_add le_rfl (givenH_cap T.Q T.bounded T.spatialCount))
      (noise T.Q T.P _ _ T.keep T.density T.bounded T.total T.allCount T.prediction))

theorem bridge : T.score T.fine ≤ T.score T.coarse + T.L + T.loss := by
  have ac := T.density.ac _ _
  have h₁ := (cross T.Q T.P ac T.pin T.fine).2
  have h₂ := (cross T.Q T.P ac T.pin T.coarse).1
  have h₃ := T.upper
  have h₄ := T.lower
  unfold flow at h₃ h₄
  unfold score loss
  linarith only [h₁,h₂,h₃,h₄,T.density.cost _ _]

end Trial

end PlanarPins
