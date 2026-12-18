import ConditionalPowers.Coarea
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Applying the integrated-cover estimate directly to finite mixed
distance/inner-product graphs, with any number of vertices pinned.
No degeneracy condition is needed for the upper bound alone. -/

noncomputable section
open MeasureTheory Metric Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace ConditionalPowers.GraphUpper
open Coarea

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a n e : ℕ}

def locate (pins : Fin a → E) (x : Fin n → E) : Fin a ⊕ Fin n → E :=
    Sum.elim pins x

/-- Each edge chooses its own endpoint pair and its own norm (or an inner
product). The norm is represented by any Lipschitz real-valued function
of the displacement, so the upper bound works even more generally. -/
inductive Edge (E : Type*) [PseudoEMetricSpace E] (a n : ℕ) where
  | displacement (v w : Fin a ⊕ Fin n) (N : E → ℝ)
      (C : ℝ≥0) (hN : LipschitzWith C N)
  | inner (v w : Fin a ⊕ Fin n)

def observe (pins : Fin a → E) (edge : Edge E a n) (x : Fin n → E) : ℝ :=
  match edge with
  | .displacement v w N _ _ => N (locate pins x v-locate pins x w)
  | .inner v w => ⟪locate pins x v, locate pins x w⟫_ℝ

def graph (pins : Fin a → E) (edges : Fin e → Edge E a n) (x : Fin n → E) (i : Fin e) : ℝ :=
    observe pins (edges i) x

omit [InnerProductSpace ℝ E] in
lemma locate_lip (pins : Fin a → E) (v : Fin a ⊕ Fin n) :
    LipschitzWith 1 (fun x : Fin n → E => locate pins x v) := by
  cases v with
  | inl v => exact LipschitzWith.const' (pins v)
  | inr v => exact LipschitzWith.eval v

private def bound (pins : Fin a → E) (r : ℝ≥0) : ℝ≥0 :=
    r+∑ i, ‖pins i‖₊

omit [InnerProductSpace ℝ E] in
private lemma locate_norm (pins : Fin a → E) {r : ℝ≥0} {x : Fin n → E}
    (hx : ‖x‖ ≤ r) (v : Fin a ⊕ Fin n) : ‖locate pins x v‖ ≤ bound pins r := by
  cases v with
  | inl i =>
      have hi : ‖pins i‖₊ ≤ ∑ j, ‖pins j‖₊ :=
        Finset.single_le_sum (f:=fun j => ‖pins j‖₊) (fun j _ => zero_le _) (Finset.mem_univ i)
      exact NNReal.coe_le_coe.mpr (hi.trans le_add_self)
  | inr i =>
      exact (norm_le_pi_norm x i).trans (hx.trans (NNReal.coe_le_coe.mpr le_self_add))

lemma edge_lip (pins : Fin a → E) (edge : Edge E a n) (r : ℝ≥0) :
    ∃ K : ℝ≥0, LipschitzOnWith K (observe pins edge) {x | ‖x‖ ≤ r} := by
  cases edge with
  | displacement v w N C hN =>
      refine ⟨C*(1+1),(hN.comp ((locate_lip pins v).sub (locate_lip pins w))).lipschitzOnWith⟩
  | inner v w =>
      let B := bound pins r
      refine ⟨2*B,LipschitzOnWith.of_dist_le_mul ?_⟩
      intro x hx y hy
      let a₀ := locate pins x v
      let b₀ := locate pins x w
      let c₀ := locate pins y v
      let d₀ := locate pins y w
      have hb : ‖b₀‖≤B := locate_norm pins hx w
      have hc : ‖c₀‖≤B := locate_norm pins hy v
      have hd₁ : ‖a₀-c₀‖ ≤ dist x y := by
        rw [←dist_eq_norm]
        simpa only [NNReal.coe_one, one_mul] using (locate_lip pins v).dist_le_mul x y
      have hd₂ : ‖b₀-d₀‖ ≤ dist x y := by
        rw [←dist_eq_norm]
        simpa only [NNReal.coe_one, one_mul] using (locate_lip pins w).dist_le_mul x y
      change dist ⟪a₀,b₀⟫_ℝ ⟪c₀,d₀⟫_ℝ ≤ ((2*B:ℝ≥0):ℝ)*dist x y
      rw [Real.dist_eq,show ⟪a₀,b₀⟫_ℝ-⟪c₀,d₀⟫_ℝ =
        ⟪a₀-c₀,b₀⟫_ℝ+⟪c₀,b₀-d₀⟫_ℝ by rw [inner_sub_left,inner_sub_right]; ring]
      calc
        _ ≤ |⟪a₀-c₀,b₀⟫_ℝ|+|⟪c₀,b₀-d₀⟫_ℝ| := abs_add_le ..
        _ ≤ ‖a₀-c₀‖*‖b₀‖+‖c₀‖*‖b₀-d₀‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
        _ ≤ dist x y*B + B*dist x y := by gcongr
        _ = _ := by push_cast; ring

/-- The whole finite observation list is Lipschitz on every bounded box
for each fixed set of pins. -/
theorem graph_lip (pins : Fin a → E) (edges : Fin e → Edge E a n) (r : ℝ≥0) :
    ∃ K : ℝ≥0, LipschitzOnWith K (graph pins edges) {x | ‖x‖ ≤ r} := by
  classical
  choose C hC using fun i : Fin e => edge_lip pins (edges i) r
  refine ⟨∑ i,C i,LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  apply (dist_pi_le_iff (by positivity)).2
  intro i
  have hi : C i≤∑ j,C j := Finset.single_le_sum (fun j _ => zero_le (C j)) (Finset.mem_univ i)
  exact ((hC i).dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right
    (NNReal.coe_le_coe.mpr hi) dist_nonneg)

variable [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- For each fixed pin tuple, every essentially observed fibre has
Hausdorff dimension at most the configuration-space dimension minus
the length of the observed edge list (truncated at zero). -/
theorem graph_essSup (s : Set (Fin n → E)) (pins : Fin a → E) (edges : Fin e → Edge E a n) :
    essSup (fun y => dimH (fibre s (graph pins edges) y)) (volume : Measure (Fin e → ℝ)) ≤
      dimH s-e := by
  let t (r : ℕ) := s∩{x : Fin n → E | ‖x‖≤(r:ℝ≥0)}
  have ht : (⋃ r,t r) = s := by
    apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
    intro x hx
    obtain ⟨N,hN⟩ := exists_nat_ge ‖x‖
    exact mem_iUnion.mpr ⟨N,hx,by simpa using hN⟩
  have hl (r : ℕ) : ∃ K : ℝ≥0, LipschitzOnWith K (graph pins edges) (t r) := by
    obtain ⟨K,hK⟩ := graph_lip pins edges r
    exact ⟨K,hK.mono inter_subset_right⟩
  simpa only [ht] using essSup_fibre hl

end ConditionalPowers.GraphUpper
