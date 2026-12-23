import CutOverlaps.PacketGainCopies
import CutOverlaps.PacketGainRowLayer
import CutOverlaps.PacketGainRowFree
import CutOverlaps.PacketGainRowTrials

/-! Geometry-only inputs for one packet at all scales. The independent
template supplies the correct target law, uniform control of the row
map, and independence of the nontarget labels simultaneously. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Defect Angles Line

variable {α : Type*} [Monoid α] {S : Pressure.System α}
    {K : Set unitInterval} {p : ℕ → α → ℝ}


open TestGeometry

def RowWindow (S : Pressure.System α) (p : α → ℝ) (o q : Source K) (n m J c : ℕ)
    [MetricSpace (Scale.Support S n)] (θ ζ C τ : ℝ) : Prop :=
  ∃ (u : q.A → Scale.Support S n) (G : Type) (_ : Fintype G) (g : q.A → G)
      (r : ℕ) (R U : Cells (Path q.A)) (π : q.A → Word o.A m)
      (E : Type) (v : Word o.A m → E) (width η : ℝ),
    let V := symbol (v ∘ π)
    Factors q.ν g u (q.prior g) (Scale.law S n p) ∧
    q.Sensitive g u ∧ q.Inverse r ∧ r ≤ n^2 ∧
    MeasurePreserving π q.ν (marginal (bernoulli o.ν) m) ∧
    Reports o c m v ∧
    (symbol g).refines (U.pair V) ∧
    (classes q u (Defect.resolution n 0 / 8)).refines R ∧
    Separate q.paths U V ∧
    η * width ≤ θ * n ∧
    ((dimH K).toReal - η) * width ≤ entropy q.paths univ U (blank _) ∧
    entropy q.paths univ (base R U V) (q.atScale (Defect.resolution n 0/2)) ≤
      3 * θ * n + τ * n ∧
    (∀ j < J, let h := Defect.resolution n j
      (1 - θ) * entropy q.paths univ (classes q u (h/8)) R ≤
        cmi q.paths (symbol u) ((base R U V).pair (q.atScale (h/2))) R + τ * n) ∧
    (∀ a, ∀ x ∈ Line.segment, ∀ y ∈ Line.segment,
      Source.loss (q.f a) x ≤ Pressure.loss S.scale (u a).val +
        Source.loss (product o.f (π a)) y + (width + 7 * θ * n * (-Pressure.bits S.lo) + τ * n)) ∧
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ b ≤ (((S.letters.card : ℝ) ^ 2 * 8) ^ n)⁻¹ ∧
      ∀ t : ℝ, n ≤ t → q.Layer g u ((S.letters.card : ℝ) ^ n) b θ ζ C t

variable {o q : Source K} {n m J c : ℕ} [MetricSpace (Scale.Support S n)]
    {θ ζ C τ : ℝ} {w : α → ℝ}

theorem RowWindow.run (test : RowWindow S w o q n m J c θ ζ C τ) (ht : 0 < τ)
    (source : S.Target n w) (eps : θ < 1/2) (small : ζ < 1/20) (fits : Source.Room n ζ)
    (old : ∀ (q : Source K) (π : q.A → Word o.A m),
        MeasurePreserving π q.ν (marginal (bernoulli o.ν) m) →
        ∀ {V : Type} (v : Word o.A m → V), Reports o c m v →
        m * o.data.information ≤ entropy q.paths univ (symbol (v ∘ π)) (blank _) + τ*n) :
    ∃ x : ℕ → Reading, (∀ j < J, (x j).error ≤ τ*n + three) ∧
      Scale.Trials S w o.data q.data n m J (dimH K).toReal θ ζ (C+4*three) q.track x := by
  obtain ⟨u,G,fin,g,r,R,U,π,E,v,width,η,factors,sensitive,inv,per,mp,report,
    extra,coarse,segments,wide,new,posterior,middle,charge,b,hb,cap,tiny,guards⟩ := test
  letI := fin
  have law := q.target_marginal g u factors
  have free := q.template_free g u factors extra
  have cost := q.reused_cost o u law π mp charge
  rw [← add_assoc,← add_assoc] at cost
  have target : (symbol u).refines R := by
    refine refines.trans ?_ coarse
    intro x y eq
    exact congrArg (Scale.part ((S.letters.card : ℝ)^n) (Defect.resolution n 0 / 8))
      (show u (y 0) = u (x 0) from eq)
  have pos : 0 < (S.letters.card:ℝ)^n := pow_pos (Nat.cast_pos.mpr S.nonempty.card_pos) _
  refine ⟨shifted_readings q u R U (symbol (v ∘ π)) width η (τ*n+three),fun _ _ => le_rfl,?_⟩
  exact shifted_trials q u R U (symbol (v ∘ π)) law ((symbol_known g).trans extra)
    target coarse free segments (mul_nonneg ht.le (Nat.cast_nonneg n)) wide new
    (old q π mp v report) posterior middle cost
    ⟨b,hb,cap,tiny,q.layers g u factors (Scale.law_positive source) pos
      (Scale.support_card S n) sensitive inv per eps small fits guards⟩

end DistinctPressure.PacketGain
