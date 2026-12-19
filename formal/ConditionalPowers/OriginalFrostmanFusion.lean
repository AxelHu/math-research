import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Metric Filter Topology
open scoped ENNReal
namespace ConditionalPowers.OriginalFrostmanFusion
abbrev Baire:=ℕ→ℕ
def box (a:Baire) (n:ℕ):Set Baire:={x|∀ j,j<n → x j≤a j}
def full (a:Baire):Set Baire:={x|∀ j,x j≤a j}
theorem cp (a:Baire):IsCompact (full a):=isCompact_pi_infinite (fun j=>(Set.finite_Iic (a j)).isCompact)
theorem split (a:Baire) (n:ℕ):box a n=⋃ m:ℕ,box (update a n m) (n+1):=by
  ext x;constructor
  · intro h;refine mem_iUnion.mpr ⟨x n,?_⟩;intro j hj;by_cases eq:j=n
    · subst j;simp
    · rw [update_of_ne eq];exact h _ (by omega)
  · intro h;obtain ⟨m,h⟩:=mem_iUnion.mp h;intro j hj;simpa [update_of_ne (ne_of_lt hj)] using h j (Nat.lt_succ_of_lt hj)
theorem increasing (f:Baire→Y) (a:Baire) (n:ℕ):Monotone (fun m=>f '' box (update a n m) (n+1)):=by
  intro i j le;apply image_mono;intro x h l hl;by_cases eq:l=n
  · subst l;have hi : x n ≤ i := by simpa using h n n.lt_succ_self
    simpa using hi.trans le
  · simpa [update_of_ne eq] using h l hl
/-- Closure is taken in the image space. Truncating bounds does not assume the restricted Baire domains themselves compact. -/
theorem intersect {Y:Type*} [MetricSpace Y] (f:Baire→Y) (cont:Continuous f) (a:Baire):
    (⋂ n:ℕ,closure (f '' box a n))⊆f '' full a:=by
  intro y hy
  have get (n:ℕ):∃ x∈box a n,dist y (f x)<(1/2:ℝ)^n:=by
    obtain ⟨_,⟨x,hx,rfl⟩,near⟩:=Metric.mem_closure_iff.mp (mem_iInter.mp hy n) _ (by positivity : 0<(1/2:ℝ)^n)
    exact ⟨x,hx,near⟩
  choose x hx near using get
  let u:=fun n j:ℕ=>if j<n then x n j else 0
  have mem (n):u n∈full a:=by intro j;by_cases lt:j<n <;> simp [u,lt,hx n j]
  obtain ⟨v,hv,φ,mono,lim⟩:=(cp a).tendsto_subseq mem
  have raw:Tendsto (x ∘ φ) atTop (𝓝 v):=by
    apply tendsto_pi_nhds.mpr;intro j
    have l:=tendsto_pi_nhds.mp lim j
    exact l.congr' (by filter_upwards [mono.tendsto_atTop.eventually_gt_atTop j] with n hn; simp [u,hn])
  have toY:Tendsto (fun n=>f (x n)) atTop (𝓝 y):=by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _=>dist_nonneg) (fun n=>by simpa only [dist_comm] using (near n).le) (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num))
  exact ⟨v,hv,tendsto_nhds_unique (cont.continuousAt.tendsto.comp raw) (toY.comp mono.tendsto_atTop)⟩
#print axioms intersect
end ConditionalPowers.OriginalFrostmanFusion
