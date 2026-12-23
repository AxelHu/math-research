import CutOverlaps.PacketGainProbeRates
import CutOverlaps.PacketGainRowWindow

/-! In the row probe, only the targets are proposed. The fixed
templates are part of the coarse label. In the middle probe, the
single target is the index, and the non-target labels are observable. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Defect Angles Line

variable {α : Type*} [Monoid α] {S : Pressure.System α}
    {K : Set unitInterval} {p : ℕ → α → ℝ}


namespace Source
open CollisionSum (wordLaw guardWitness Row)

variable (q : Source K) {G : Type} {X : Type*} {V : Type} [Fintype X] [MetricSpace X]
    (u : q.A → X) {k : ℕ} {ε ζ x b R C : ℝ}

def targets (k : ℕ) (w : Path q.A) : Row X k := u ∘ block 0 k w

omit [Fintype X] [MetricSpace X] in
theorem targets_known (k : ℕ) : Decision.Indexing (words q.A k) (q.targets u k) :=
  fun _ _ h => congrArg (fun w : Word q.A k => u ∘ w) h

omit [Fintype X] in
theorem determined (g : q.A → G) (z : Row G k → Row X k → V) :
    Probe.Determines (q.coarseRow g u k R x) (q.actual g u z) (q.targets u k) := by
  intro w v same eq
  have pair : (g ∘ block 0 k v,Scale.part R x ∘ u ∘ block 0 k v) =
      (g ∘ block 0 k w,Scale.part R x ∘ u ∘ block 0 k w) := same
  exact congrArg₂ z (Prod.mk.inj pair).1 eq

variable [Fintype G]

def ProbedLayer (g : q.A → G) (R b ε ζ C x : ℝ) : Prop :=
  let j := ⌈x^2⌉₊
  let F := q.coarseRow g u j R x
  ∃ l : ℕ, (l:ℝ) ≤ ε/10*j ∧ ∃ (V : Type) (z : Row G j → Row X j → V),
    (∀ a d : Row X j, (∀ i, Scale.part R x (d i) = Scale.part R x (a i)) →
      guardWitness (wordLaw (q.prior g) j) z (Scale.part R (2*x)) b a d) ∧
    Probe.Observes q.paths (words q.A j) (q.actual g u z)
      ((q.later j l).pair (q.atScale ((2+5*ζ)*x))) F (q.targets u j) (ε/10) C

theorem probed_layer (g : q.A → G) (test : q.ProbedLayer u g R b ε ζ C x) :
    q.Layer g u R b ε ζ C x := by
  letI : Nonempty X := ⟨u (Classical.arbitrary q.A)⟩
  obtain ⟨l,extra,V,z,guards,probes⟩ := test
  refine ⟨l,extra,V,z,guards,?_⟩
  exact probes.gain (q.coarse_known g u _ _ _) (q.targets_known u _) (q.determined u g z)

end Source

variable (q : Source K) {n : ℕ} [MetricSpace (Scale.Support S n)]
    (u : q.A → Scale.Support S n) {θ : ℝ} {R U V : Cells (Path q.A)}

def Middle (R U V : Cells (Path q.A)) (θ : ℝ) (j : ℕ) : Prop :=
  let h := Defect.resolution n j
  Probe.Observes q.paths (symbol u) (classes q u (h/8))
    ((base R U V).pair (q.atScale (h/2))) R (fun w => u (w 0)) θ 6

theorem middle_test {j : ℕ}
    (coarse : (classes q u (Defect.resolution n 0 / 8)).refines R)
    (test : Middle q u R U V θ j) :
    let h := Defect.resolution n j
    (1-θ) * entropy q.paths univ (classes q u (h/8)) R ≤
      cmi q.paths (symbol u) ((base R U V).pair (q.atScale (h/2))) R + 6 := by
  letI : Nonempty (Scale.Support S n) := ⟨u (Classical.arbitrary q.A)⟩
  have report : (symbol u).refines R := by
    refine refines.trans ?_ coarse
    intro x y eq
    exact congrArg (Scale.part ((S.letters.card : ℝ)^n) (Defect.resolution n 0 / 8))
      (show u (y 0) = u (x 0) from eq)
  exact Probe.Observes.gain test report (fun _ _ h => h)
    (fun _ _ _ eq => congrArg (Scale.part _ _) eq)

end DistinctPressure.PacketGain
