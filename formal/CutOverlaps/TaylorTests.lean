import CutOverlaps.ProposalWindow
import CutOverlaps.CommonTarget

/-! False proposals in the shifted grid. Label diameters are
needed only for the same coded input. No input is discretized
until after the common target has been chosen. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.TestGeometry
open Components Angles Phase Geometric Amplitude

variable {𝕜 A K : Type*} [RCLike 𝕜] [Nonempty A] [MeasurableSpace A] [Fintype K]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    {s : Presentation r.inner K} {d : Distortion.Data g Z}
    {b m n l j k L M B : ℕ} {x : 𝕜} {V C t θ : ℝ}
    {W : Word A n} {F : 𝕜 → 𝕜} {label : Cells (Word A l)}
    {u v : Word A b} {H : Word A m}

def Tight (s : Presentation r.inner K) (label : Cells (Word A l)) (L : ℕ) : Prop :=
  ∀ y g₀ G, G ∈ label.atPoint g₀ →
    dist (product g G (s.point y)) (product g g₀ (s.point y)) ≤ period L

theorem mismatch (word : product g W = product g u ∘ product g H)
    (eq : F = contrast g v u ∘ product g H) {y z : Path A} {G : Word A l}
    (fit : fits s θ M u H v y G z) :
    ‖product g W (product g G (s.point z)) - product g W (product g G (s.point y)) -
      F (product g G (s.point y))‖ ≤ 2*period M := by
  rw [word,eq]
  simp only [Function.comp_apply]
  change ‖product g u (product g H (product g G (s.point z))) -
    product g u (product g H (product g G (s.point y))) -
    (product g v (product g H (product g G (s.point y))) -
      product g u (product g H (product g G (s.point y))))‖ ≤ _
  rw [sub_sub_sub_cancel_right]
  exact match_accuracy s fit

theorem Window.taylor [CompactSpace I] [Fintype A] (h : Window d x W F V C t j L k M)
    (sub : Z ⊆ I) (word : product g W = product g u ∘ product g H)
    (eq : F = contrast g v u ∘ product g H) (labels : Tight s label L)
    (depth : ∀ G : Word A l, Distortion.rank g x G+L ≤ j)
    (budget : finalCost C ≤ B) :
    Taylor s label θ M u H v (Distortion.rank g x) j L B t := by
  have coded (y) := Distortion.in_core s d.compact ⟨x,h.mem⟩ sub d.forward y
  have test (y) (G : Word A l) (z) (fit : fits s θ M u H v y G z) :=
    h.proposal G (coded y) (coded z) (depth G) (mismatch word eq fit)
  obtain ⟨price,total⟩ := cost_bounds h.constants.big
  constructor
  · intro y G z hit
    exact (test y G z hit).location.1.trans
      (mul_le_mul_of_nonneg_right (price.trans budget) (period_pos _).le)
  · intro y G z hit
    exact (test y G z hit).location.2.trans
      (mul_le_mul_of_nonneg_right (price.trans budget) (norm_nonneg _))
  intro y g₀ i
  refine ⟨target g W F (j-i) (product g g₀ (s.point y)),?_⟩
  intro G tag level z hit
  have le : Distortion.rank g x G ≤ j := (Nat.le_add_right _ _).trans (depth G)
  have which : j-i = Distortion.rank g x G := by omega
  rw [which,←level,period_add]
  have mem (T : Word A l) : product g T (s.point y) ∈ Z :=
    compose_invariant d.forward _ (extend T) (coded y)
  have moved := h.move le (mem G) (mem g₀) (labels y g₀ G tag)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (target g W F (Distortion.rank g x G)
    (product g G (s.point y))) _).trans ?_
  refine (add_le_add (test y G z hit).residual moved).trans ?_
  rw [←add_mul,←add_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (total.trans budget)
    (mul_nonneg (period_pos _).le (period_pos _).le)

end CutOverlaps.TestGeometry
