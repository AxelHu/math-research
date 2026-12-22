import CutOverlaps.HistorySourceWords
import CutOverlaps.HistoryComplexDecay
import CutOverlaps.ExactPoint
import CutOverlaps.Realized

/-! The same coded point is obtained from every initial point of
the open domain. The limit is along all lengths, not just blocks. -/
noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History
open Components TestGeometry

variable {A : Type*} {φ : A → ℂ → ℂ} {Δ K : Set ℂ} {L : ℕ}

def codingPoint (φ : A → ℂ → ℂ) (o : ℂ) (w : Path A) : ℂ :=
  limUnder atTop (fun n : ℕ => composeMaps φ n w o)

variable [MeasurableSpace A] [Fintype A] [Nonempty A] {o : ℂ}
    {D : Type*} (r : Realized (product φ : Word A L → ℂ → ℂ) K D)
    (family : RealMultipliers.OpenFamily Δ φ) (sub : K ⊆ Δ) (pos : 0 < L) (ho : o ∈ Δ)

include family sub pos ho in
theorem grouped_limit (w : Path A) :
    Tendsto (fun n : ℕ => composeMaps φ n w o) atTop
      (𝓝 (r.observation.point (groupWords L w) : ℂ)) := by
  obtain ⟨q,hq,q1,C,_,diameter⟩ := open_diameter family
  have bound := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le q1).const_mul C
  rw [mul_zero] at bound
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [bound.eventually (gt_mem_nhds he),eventually_gt_atTop 0] with n close hn
  let v := groupWords L w
  let z : ℂ := r.observation.point (shift n v)
  have hz : z ∈ Δ := sub (r.coded _)
  have eq : composeMaps φ (n*L) w z = (r.observation.point v : ℂ) := by
    rw [← grouped_composition]
    exact (r.system.value n v (r.observation.point (shift n v))).symm.trans
      (congrArg Subtype.val (r.observation.word n v))
  have len : n*L = n + (n*L - n) := (Nat.add_sub_of_le (Nat.le_mul_of_pos_right n pos)).symm
  rw [len,compose_add,Function.comp_apply] at eq
  rw [← eq,composed_word]
  have lat := compose_invariant (fun i => (family.letter i).maps) (n*L-n) (shift n w) hz
  have ne : List.ofFn (block 0 n w) ≠ [] := by
    intro h
    have bad := congrArg List.length h
    simp at bad
    omega
  apply (diameter _ ne o ho _ lat).trans_lt
  rwa [List.length_ofFn]

include family sub pos ho in
theorem grouped_point (w : Path A) :
    codingPoint φ o w = (r.observation.point (groupWords L w) : ℂ) :=
  (grouped_limit r family sub pos ho w).limUnder_eq

include family sub pos ho r in
theorem original_limit (w : Path A) :
    Tendsto (fun n : ℕ => composeMaps φ n w o) atTop (𝓝 (codingPoint φ o w)) := by
  rw [grouped_point r family sub pos ho]
  exact grouped_limit r family sub pos ho w

include family sub pos ho r in
theorem coding_mem (w : Path A) : codingPoint φ o w ∈ K := by
  rw [grouped_point r family sub pos ho]
  exact r.coded _

include family sub pos ho r in
theorem coding_step (w : Path A) :
    φ (w 0) (codingPoint φ o (shift 1 w)) = codingPoint φ o w := by
  have atTail := original_limit r family sub pos ho (shift 1 w)
  have hol := (family.letter (w 0)).hol _ (sub (coding_mem r family sub pos ho (shift 1 w)))
  apply tendsto_nhds_unique (hol.continuousAt.tendsto.comp atTail)
  have conv := (original_limit r family sub pos ho w).comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def,compose_first] using conv

variable [MeasurableSingletonClass A]

include family sub pos ho r in
theorem coding_measurable : Measurable (codingPoint φ o) := by
  rw [funext (grouped_point r family sub pos ho)]
  exact (measurable_subtype_coe.comp r.observation.on_core).comp (group_measurable L)

include family sub pos ho in
theorem grouped_image (p : Process A) :
    r.observation.imageLaw (p.blocked L) = p.law.map (codingPoint φ o) := by
  change (p.law.map (groupWords L)).map (Subtype.val ∘ r.observation.point) = _
  rw [Measure.map_map (measurable_subtype_coe.comp r.observation.on_core)
    (group_measurable L),funext (grouped_point r family sub pos ho)]
  rfl

end CutOverlaps.History
