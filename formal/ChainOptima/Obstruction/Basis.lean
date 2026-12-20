import ChainOptima.Obstruction.Winner
import Mathlib.Algebra.BigOperators.Fin

/-! Three nonnegative finite measures form a basis. All the positive
laws in their real span have gaps, while the optimum sizes are unbounded. -/

noncomputable section
namespace ChainOptima.Obstruction

open SharpChain SharpChain.Sample MeasureTheory Node

theorem legal_base : Legal 1 0 0 := by simpa using (legal_curve le_rfl)

theorem legal_side : Legal 0 0 1 := by
  apply Legal.of_tests le_rfl le_rfl zero_le_one
  intro i
  simp

theorem legal_end : Legal 1 1 1 := by simpa using (legal_curve zero_le_one)

def basis : Fin 3 → Measure Node := ![law 1 0 0,law 0 0 1,law 1 1 1]

instance basis_finite (i : Fin 3) : IsFiniteMeasure (basis i) := by
  refine Fin.cases legal_base.finite (fun i => ?_) i
  exact Fin.cases legal_side.finite (fun i => by
    have hi := Subsingleton.elim i 0
    subst i
    exact legal_end.finite) i

def coordinates (a b c : ℝ) : Fin 3 → ℝ := ![a-b,c-b,b]

def combine (p : Fin 3 → ℝ) (x : Node) := ∑ i, p i * atom (basis i) x

theorem combine_eq (p : Fin 3 → ℝ) (x : Node) :
    combine p x = weight (p 0 + p 2) (p 2) (p 1 + p 2) x := by
  rw [combine,Fin.sum_univ_three]
  change p 0 * atom (law 1 0 0) x + p 1 * atom (law 0 0 1) x +
    p 2 * atom (law 1 1 1) x = _
  rw [legal_base.realizes x,legal_side.realizes x,legal_end.realizes x]
  cases x <;> simp only [weight] <;> ring

theorem combine_coords (a b c : ℝ) (x : Node) :
    combine (coordinates a b c) x = weight a b c x := by
  rw [combine_eq]
  change weight (a-b+b) b (c-b+b) x = _
  simp

theorem basis_independent : Function.Injective combine := by
  intro p q he
  have hh (x : Node) := congrFun he x
  have h0 := hh root
  have h1 := hh (spine 0)
  have h2 := hh (leaf 0)
  simp only [combine_eq,weight,show r 0 = 1/2 by norm_num [r]] at h0 h1 h2
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl|rfl|rfl <;> linarith only [h0,h1,h2]

theorem span_iff (μ : Measure Node) :
    InAtomSpan basis μ ↔ ∃ a b c, Realizes μ a b c := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p 0+p 2,p 2,p 1+p 2,fun x => (hp x).trans (combine_eq p x)⟩
  rintro ⟨a,b,c,h⟩
  exact ⟨coordinates a b c,fun x => (h x).trans (combine_coords a b c x).symm⟩

theorem span_gap (μ : Measure Node) [IsFiniteMeasure μ] (h : InAtomSpan basis μ) :
    ∃ e, DistanceGap μ e := by
  obtain ⟨_,_,_,hr⟩ := (span_iff μ).mp h
  exact hr.gap

def sample (n : ℕ) := law 1 (u n) (u n ^ 2)

instance sample_finite (n : ℕ) : IsFiniteMeasure (sample n) :=
  (legal_curve (u_pos n).le).finite

theorem sample_realizes (n : ℕ) : Realizes (sample n) 1 (u n) (u n ^ 2) :=
  (legal_curve (u_pos n).le).realizes

theorem sample_span (n : ℕ) : InAtomSpan basis (sample n) :=
  (span_iff _).mpr ⟨_,_,_,sample_realizes n⟩

theorem sample_unique (n : ℕ) (T : Finset Node) :
    BestChain (sample n) T ↔ T = branch n := by
  refine ⟨(sample_realizes n).unique,?_⟩
  rintro rfl
  exact (sample_realizes n).winner

theorem sample_card (n : ℕ) {T : Finset Node} (ht : BestChain (sample n) T) :
    (positiveCore (atom (sample n)) T).card = n+3 := by
  obtain rfl := (sample_unique n T).mp ht
  have he : positiveCore (atom (sample n)) (branch n) = branch n := by
    apply Finset.filter_true_of_mem
    intro x hx
    rw [sample_realizes n x]
    exact branch_pos n hx
  rw [he,branch_card]

theorem unbounded (N : ℕ) :
    ∃ μ : Measure Node, IsFiniteMeasure μ ∧ InAtomSpan basis μ ∧ (∃ e, DistanceGap μ e) ∧
      ∀ T, BestChain μ T → N < (positiveCore (atom μ) T).card := by
  refine ⟨sample N,inferInstance,sample_span N,(sample_realizes N).gap,?_⟩
  intro T ht
  rw [sample_card N ht]
  omega

end ChainOptima.Obstruction
