import VariationTests.Center
import VariationTests.Drift

/-! Predictable parts are sums with signed coefficients. A single
summable row bound per block suffices for arbitrary suffix laws. -/

noncomputable section
namespace VariationTests
open Finset Real
open scoped InnerProductSpace

variable {Ω D Y E : Type*} [Fintype Ω] [Fintype D] [Fintype Y]
  [DecidableEq Y] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {w : Ω → ℝ} {y : ℕ → Ω → Y} {d : ℕ → Ω → D}

variable {B : Type*} [Fintype B] [DecidableEq B]

structure Window (n : ℕ) (g : ℕ → B) (v : ℕ → Y → D → E)
    (K : ℕ → ℕ → ℝ) (L : ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ K i j
  symm : ∀ i j, K i j = K j i
  rows : ∀ i < n, ∑ j ∈ (range n).filter (fun j => g j = g i), K i j ≤ L
  gram : ∀ i < n, ∀ j < n, g i = g j →
    ∀ s t a b, |⟪v i s a, v j t b⟫_ℝ| ≤ K i j

variable {g : ℕ → B} {v : ℕ → Y → D → E} {K : ℕ → ℕ → ℝ} {L : ℝ}

omit [Fintype Y] [Fintype D] [DecidableEq Y] [DecidableEq D] [Fintype B] in
theorem Window.diag (hw : Window n g v K L) :
    ∀ i < n, ∀ s a, ‖v i s a‖ ^ 2 ≤ L := by
  intro i hi s a
  rw [← real_inner_self_eq_norm_sq]
  refine (le_abs_self _).trans ((hw.gram i hi i hi rfl s s a a).trans ?_)
  exact (single_le_sum (f := K i) (fun j _ => hw.nonneg i j)
    (show i ∈ (range n).filter (fun j => g j = g i) by simp [hi])).trans (hw.rows i hi)

omit [Fintype Y] [DecidableEq Y] [DecidableEq D] in
theorem Window.predictable (h : Window n g v K L)
    (hn : 0 ≤ L) (p : ℕ → D → ℝ) (u : D → ℝ) (s : ℕ → Y)
    (hp : ∀ i a, 0 ≤ p i a) (hu : ∀ a, 0 < u a)
    (sp : ∀ i, ∑ a, p i a = 1) (su : ∑ a, u a = 1)
    (zero : ∀ i < n, ∀ t, blend u (v i t) = 0) :
    ‖∑ i ∈ range n, blend (p i) (v i (s i))‖ ^ 2 ≤
      ((Fintype.card B : ℝ) * L * 4) * ∑ i ∈ range n, stepKL (p i) u := by
  let a := fun i => blend (p i) (v i (s i))
  let l := fun i => ∑ d, |p i d - u d|
  have center (i : ℕ) (hi : i < n) :
      a i = blend (fun d => p i d - u d) (v i (s i)) := by
    have hz := zero i hi (s i)
    simp only [a, blend, sub_smul, sum_sub_distrib]
    unfold blend at hz
    rw [hz, sub_zero]
  have one (b : B) :
      ‖∑ i ∈ (range n).filter (fun i => g i = b), a i‖^2 ≤
      L * ∑ i ∈ (range n).filter (fun i => g i = b), l i ^ 2 := by
    refine block_bound _ a l K L h.symm h.nonneg ?_ ?_
    · intro i hi
      obtain ⟨hi, he⟩ := mem_filter.mp hi
      simpa only [he] using h.rows i (mem_range.mp hi)
    · intro i hi j hj
      obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      obtain ⟨hj,hj'⟩ := mem_filter.mp hj
      have h1 := mem_range.mp hi
      have h2 := mem_range.mp hj
      rw [center i h1, center j h2]
      exact blend_inner _ _ _ _ _ (h.gram i h1 j h2 (hi'.trans hj'.symm) (s i) (s j))
  refine (grouped_bound _ g a l L one).trans ?_
  rw [mul_assoc ((Fintype.card B : ℝ) * L), mul_sum  _ _ (4 : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => drift_cost (p i) u (hp i) hu (sp i) su) (by positivity)

theorem Refines.predictable (h : Refines n y d) (win : Window n g v K L)
    (hn : 0 ≤ L) (hw : ∀ x, 0 ≤ w x) {u : D → ℝ}
    (hu : ∀ a, 0 < u a) (su : ∑ a, u a = 1)
    (zero : ∀ i < n, ∀ t, blend u (v i t) = 0) :
    (∑ x, w x * ‖∑ i ∈ range n,
      guess w (y (i+1)) (d i) u (v i) (y (i+1) x)‖ ^ 2) ≤
      ((Fintype.card B : ℝ) * L * 4) * price n w y d u := by
  rw [← h.charge hw hu, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hw x)
  refine win.predictable hn _ u _ ?_ hu ?_ su zero
  · exact fun i => onFiber_nonneg hw (fun a => (hu a).le) _
  · exact fun i => onFiber_sum su _

end VariationTests
