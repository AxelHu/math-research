import CutOverlaps.StepPlaneSeparate
import CutOverlaps.PlaneGainProjection

/-! At a detected crossing the geometric hypothesis yields an
observable difference between two actual continuation words. The
choice of the second word may depend on the stopped cylinder. -/

noncomputable section
open Set Filter MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
namespace CutOverlaps.Step.Plane
open GroupGain GroupGain.Prefix TestGeometry Phase Continuations

variable {A Y : Type*} [Nonempty A] {f : A → ℂ → ℂ} {Z : Set ℂ} {q : Planar f Z}
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {x : Y → GridPoint}
    {a h η κ ε : ℝ} {z : ℂ} {b l D L m n u : ℕ} {U : Finset ℕ}

def observation (q : Planar f Z) (L : ℕ) (W : Word A m) (z : ℂ) (v : Word A b) :=
  planeBin L (q.signal W (product f v z))

theorem distinguish (inv : ∀ a, MapsTo (f a) Z Z) (hz : z ∈ Z)
    (pa : 0 < a) (ph : 0 < h) (pos : 0 < η) (M : Settings a h η D)
    {v₀ v₁ v₂ : Word A l} (pair : PlaneBound q a h (M.γ/8) v₀ v₁ v₂)
    (W : Word A m) (P : Word A n) (room : n+l ≤ b)
    (low : M.β * period u ≤ 2^D * size f Z P)
    (high : size f Z P ≤ M.β * period u)
    (hu : u ≤ L) (hk : M.K ≤ L-u) (read : η ≤ contrast μ x (2^(L-u))) :
    ∃ r : Word A l, ∃ g : GridPoint → ℝ, (∀ t, g t ∈ Icc 0 1) ∧
      ∀ v ∈ cylinder 0 P ∩ cylinder n v₀, ∀ w ∈ cylinder 0 P ∩ cylinder n r,
        M.γ ≤ response μ x g (observation q L W z (block 0 b w)) -
          response μ x g (observation q L W z (block 0 b v)) := by
  obtain ⟨z₀,z₁,z₂,area,h₁,h₂,A₀,A₁,A₂⟩ := pair W P
  have s : period u / period L = ((2^(L-u) : ℕ):ℝ) := by
    rw [Margins.rescale hu]
    push_cast
    rfl
  have fine : 4 ≤ η/4*((2^(L-u) : ℕ):ℝ) ∧ 4 ≤ M.γ/4*((2^(L-u) : ℕ):ℝ) := by
    push_cast
    exact M.fine _ hk
  have alt := choose_edge M pa ph pos (by positivity) (period_pos u) s fine
    low high area h₁ h₂ read
  obtain ⟨r,t,seen,anchor⟩ : ∃ r : Word A l, ∃ t : ℂ,
      Distinguishes μ x L M.γ (size f Z P) z₀ t ∧
      ∀ y ∈ Z, dist (q.signal W (product f P (product f r y))) t ≤ M.γ/8 * size f Z P := by
    rcases alt with left|right
    · exact ⟨v₁,z₁,left,A₁⟩
    exact ⟨v₂,z₂,right,A₂⟩
  obtain ⟨g,range,hit⟩ := seen
  refine ⟨r,g,range,?_⟩
  intro v hv w hw
  obtain ⟨y,hy,eq⟩ := inside_tail inv hz P v₀ room v hv
  obtain ⟨y',hy',eq'⟩ := inside_tail inv hz P r room w hw
  unfold observation
  rw [eq,eq']
  exact hit _ _ (A₀ y hy) (anchor y' hy')

omit [MeasurableSingletonClass Y] [Finite Y] [IsProbabilityMeasure μ] in
theorem decode {V : Type*} {s : V → GridPoint} {e : PlaneGain.Code}
    (fits : InjOn e (range (fun t : Y × V => x t.1 + s t.2)))
    {g : GridPoint → ℝ} (hg : ∀ t, g t ∈ Icc 0 1) :
    ∃ h : ℤ → ℝ, (∀ t, h t ∈ Icc 0 1) ∧
      ∀ v, Step.response μ (e ∘ x) h (e (s v)) = response μ x g (s v) := by
  let h := g ∘ Function.invFunOn e (range (fun t : Y × V => x t.1 + s t.2))
  refine ⟨h,fun _ => hg _,?_⟩
  intro v
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  change h (e (x y) + e (s v)) = g (x y + s v)
  rw [← map_add]
  exact congrArg g (fits.leftInvOn_invFunOn (mem_range_self (y,v)))

end CutOverlaps.Step.Plane
