import CutOverlaps.EliminationGerm

/-! Algebraic graph elimination needs invariance, injectivity and
regularity, regardless of whether a new coordinate is contracting. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Elimination
open Components

variable {A : Type*} {g : A → ℂ → ℂ} {U : Set ℂ} (op : IsOpen U)
    (forward : ∀ a, MapsTo (g a) U U) (smooth : ∀ a, AnalyticOnNhd ℂ (g a) U)
    (inj : ∀ a, InjOn (g a) U)

include forward smooth in
theorem analytic_words (n : ℕ) (w : Path A) : AnalyticOnNhd ℂ (composeMaps g n w) U := by
  induction n with
  | zero => exact fun _ _ => analyticAt_id
  | succ n ih => exact ih.comp (smooth _) (forward _)

include op forward smooth inj

theorem invariant_graphs {m : ℕ} (pos : 0 < m) (letters : ∀ i, Graph m (g i) U)
    (n : ℕ) (u : Path A) : Graph ((8*m)^n) (composeMaps g n u) U := by
  induction n with
  | zero =>
    rw [pow_zero,composeMaps]
    exact identity _
  | succ n ih =>
    rw [pow_succ',composeMaps]
    exact ih.compose (letters (u n)) (by positivity) pos op
      (analytic_words forward smooth _ _).continuousOn (smooth _).continuousOn
      (forward _) (inj _)

theorem Letters.invariant_differences [Finite A] (h : Letters g U) :
    Barrier.Differences g U := by
  obtain ⟨m,pos,letters⟩ := h.uniform
  refine ⟨16*(8*m)^2,fun n hn u v => ?_⟩
  have eq := invariant_graphs op forward smooth inj pos letters n
  have cont (w : Path A) := (analytic_words forward smooth n w).continuousOn
  apply ((eq u).difference (eq v) (by positivity) (by positivity) op (cont u) (cont v)).equation
  calc
    _ = 16*((8*m)^2)^n := by rw [←pow_mul,Nat.mul_comm 2 n,pow_mul]; ring
    _ ≤ 16^n*((8*m)^2)^n := Nat.mul_le_mul_right _ (by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ 16) hn)
    _ = (16*(8*m)^2)^n := (mul_pow _ _ _).symm
    _ < _ := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)

omit op forward inj in
open MvPolynomial in
theorem Seed.on_connected {I : Set ℂ} (s : Seed g I) (inside : I ⊆ U)
    (conn : IsPreconnected U) : Letters g U := by
  obtain ⟨x,hx,S,letters,frequent⟩ := s
  intro i
  obtain ⟨d,p,ne,size,eq⟩ := letters i
  refine ⟨d,p,ne,size,?_⟩
  let w (z : ℂ) := ![z,g i z,0]
  have good : ∀ j, AnalyticOnNhd ℂ (fun z => w z j) U := by
    intro j
    fin_cases j
    · exact fun _ _ => analyticAt_id
    · exact smooth i
    exact fun _ _ => analyticAt_const
  have zero : AnalyticOnNhd ℂ (fun _ => (0:ℂ)) U := fun _ _ => analyticAt_const
  have same := (analytic p good).eqOn_of_preconnected_of_frequently_eq zero conn
    (inside hx) (frequent.mono eq)
  exact fun z hz => same hz

end CutOverlaps.Elimination
