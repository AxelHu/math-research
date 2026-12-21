import CutOverlaps.CircleExterior

/-! Algebraic complexity of the product differences
suffices for all-pairs testing, including differences
with no lower bound on their actual norm. -/

noncomputable section
open Set Metric Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Barrier
open Components Geometric

variable {I J U V : Set ℂ} {A : Type*} {g : A → ℂ → ℂ} {a : ℕ}

def Differences (g : A → ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∃ B : ℕ, ∀ N : ℕ, 1 ≤ N → ∀ u v : Path A,
    Equation ((B+1)^N) (fun z => composeMaps g N u z - composeMaps g N v z) U

theorem Differences.growth [CompactSpace I] [CompactSpace V]
    (eq : Differences g U) (r : RegularSystem g I J) (sub : U ⊆ J)
    (t : RegularSystem g I V) (all : Spread I V U a) : HeightGrowth t := by
  obtain ⟨B,yes⟩ := eq
  obtain ⟨b,pos,cost⟩ := budget a B
  refine ⟨b,pos,?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hn
  intro u v positive
  let f := fun z => composeMaps g N u z - composeMaps g N v z
  have smooth : DifferentiableOn ℂ f U := fun z hz =>
    ((r.word_diff N u (sub hz)).sub (r.word_diff N v (sub hz))).differentiableWithinAt
  have control (z) (hz : z ∈ I) : ‖f z‖ ≤ difference t.inner N u v := by
    rw [show f z = composeMaps g N u z - composeMaps g N v z by rfl,←dist_eq_norm]
    exact (t.close _ _ _ positive.le).mp le_rfl z hz
  have out : difference t.outer N u v ≤
      2^(a*loss ((B+1)^N)) * difference t.inner N u v := by
    rw [difference,Action.sup_le (mul_nonneg (by positivity) positive.le)]
    intro z
    rw [Subtype.dist_eq,t.outer_value,t.outer_value,dist_eq_norm,mul_comm]
    exact all _ f (yes N hn u v) smooth _ positive control z z.property
  have outer := positive.trans_le (inner_le_outer t.extension N u v)
  refine (Growth.logarithm outer positive out).trans ?_
  rw [magnitude]
  exact_mod_cast cost N hn

end CutOverlaps.Barrier
