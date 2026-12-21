import CutOverlaps.BinaryRecovery

/-! Point avoidance requires only injectivity. No lower
Lipschitz or distortion bound on a single letter is used. -/

noncomputable section
open Set MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
namespace CutOverlaps.Phase.Presentation
open Components

variable {A X K : Type*} [MeasurableSpace A] [MetricSpace X] [Nonempty A]
    {f : A → Action X} (s : Presentation f K)

theorem avoid_point (inj : ∀ i, Function.Injective (f i).map)
    {a t : ℕ} {δ : ℝ} (pos : 0 < δ) (gap : Avoid.Separated f a δ)
    (z : X) (u : Word A t) :
    ∃ w : Word A a, cylinder 0 u ∩ cylinder t w ⊆ {x | s.point x ≠ z} := by
  obtain ⟨v,w,separated⟩ := gap
  by_cases ok : cylinder 0 u ∩ cylinder t v ⊆ {x | s.point x ≠ z}
  · exact ⟨v,ok⟩
  obtain ⟨x,⟨hx,hv⟩,bad⟩ := not_subset.mp ok
  have eq : s.point x = z := not_not.mp bad
  refine ⟨w,?_⟩
  rintro y ⟨hy,hw⟩ (ey : s.point y = z)
  have prod : multiply f t x = multiply f t y :=
    multiply_depends f t (Eq.trans hx (Eq.symm hy))
  have same : s.point (shift t x) = s.point (shift t y) := by
    apply injective_word inj t x
    rw [s.word,prod,s.word,eq,ey]
  obtain ⟨p,hp⟩ := PairReader.tail_range s (show block t a x = v from hv)
  obtain ⟨q,hq⟩ := PairReader.tail_range s (show block t a y = w from hw)
  have gt := pos.trans (separated p q)
  rw [hp,hq,same,dist_self] at gt
  exact lt_irrefl _ gt

variable [CompactSpace X] [Fintype A] [MeasurableSingletonClass A] (p : Process A)

theorem singleton_null (hp : p.Positive) (shrink : Shrinking f) (moves : Avoid.Moving f)
    (inj : ∀ i, Function.Injective (f i).map) (z : X) :
    p.law {x | s.point x = z} = 0 := by
  obtain ⟨a,_,δ,pos,gap⟩ := Avoid.separated shrink z moves
  apply (measureReal_eq_zero_iff (μ := p.law) (s := {x | s.point x = z})).mp
  refine le_antisymm ?_ measureReal_nonneg
  by_contra! bad
  let η := min (p.law.real {x | s.point x = z}/2) 1
  have ηpos : 0 < η := lt_min (half_pos bad) zero_lt_one
  obtain ⟨L,_,all⟩ := Avoid.many_targets.{0} p hp a zero_le_one ηpos (min_le_right _ _)
  have le := all 1 zero_lt_one Unit (by simp) (fun _ => {x | s.point x ≠ z})
    (fun _ _ _ u => s.avoid_point inj pos gap z u)
  have sub : {x | s.point x = z} ⊆ (⋂ _ : Unit, {x | s.point x ≠ z})ᶜ := by
    exact fun _ e h => (mem_iInter.mp h ()) e
  exact (half_lt_self bad).not_ge
    ((measureReal_mono sub).trans (le.trans (min_le_left _ _)))

end CutOverlaps.Phase.Presentation
