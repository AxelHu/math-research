import SliceOscillations.Entropy.Main

/-! Independent symbols at fixed resolution must have zero upper Banach
density. The estimate is uniform in the location of the testing interval. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Entropy.Thin

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Dynamics Paths Tracks

variable {x : Torus} {y : ℝ} {ε η ρ : ℝ}

def separated {A : Type*} (d s n : ℕ) (ε : ℝ) (p : A → Space) : Prop :=
  ∀ b c, b ≠ c → ∃ i < n,
    ε ≤ dist (Tracks.take d (move (s+i) (p b))) (Tracks.take d (move (s+i) (p c)))

theorem bound (h : Paths.Main.Good x y) (d : ℕ)
    (a : 0 < ε) (g : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, ∀ (A : Type) [Fintype A], ∀ p : A → Space,
      (∀ b, p b ∈ Entropy.Main.history x y) → separated d s n ε p →
        (Fintype.card A : ℝ) ≤ Real.exp (η*n) := by
  let U : SetRel Space Space := {w | dist (Tracks.take d w.1) (Tracks.take d w.2) < ε/2}
  have u (p q : Space) (m : dist (Tracks.take d p) (Tracks.take d q) < 3*(ε/6)) :
      (p,q) ∈ U := by
    show dist _ _ < ε/2
    linarith
  have z := Small.cover (Entropy.Main.stable x y) (Entropy.Main.inhabited x y)
    ((Weyl.Optimal.compact h).image (continuous_take d)) (Entropy.Main.returns h d)
    (by positivity : 0 < ε/6) u g
  filter_upwards [z] with n b s A _ p m t
  obtain ⟨B,c,l⟩ := b
  have choose (w : A) : ∃ v : B, ∀ i < n,
      dist (Tracks.take d (move (s+i) (p w))) (Tracks.take d (move i v.val)) < ε/2 := by
    obtain ⟨v,f,o⟩ := c (Weyl.Windows.move_mem _ s (m w))
    refine ⟨⟨v,f⟩,fun i r => ?_⟩
    have k := mem_dynEntourage.mp o i r
    rw [FiniteViews.move_iterate,FiniteViews.move_iterate,move_add] at k
    exact k
  choose f e using choose
  have inj : Injective f := by
    intro u v j
    by_contra r
    obtain ⟨i,k,w⟩ := t u v r
    have q := e u i k
    rw [j] at q
    exact w.not_gt ((dist_triangle_right _ _ _).trans_lt
      ((add_lt_add q (e v i k)).trans_eq (add_halves ε)))
  have o : Fintype.card A ≤ B.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj
  exact (Nat.cast_le.mpr o).trans l

theorem thin (h : Paths.Main.Good x y) (d : ℕ) (a : 0 < ε) (g : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, ∀ s m : ℕ, ∀ p : (Fin m → Bool) → Space,
      (∀ b, p b ∈ Entropy.Main.history x y) → separated d s n ε p →
        (m:ℝ) ≤ ρ*n := by
  have t : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have b := bound h d a (mul_pos g t)
  filter_upwards [b] with n w s m p z i
  have c := w s (Fin m → Bool) p z i
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_ofNat] at c
  apply le_of_mul_le_mul_right _ t
  rw [← Real.exp_le_exp,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  convert c using 2
  ring

end SliceOscillations.Entropy.Thin
