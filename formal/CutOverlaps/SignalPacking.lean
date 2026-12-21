import CutOverlaps.IndexedSignal

/-! Each report row is covered separately by centers chosen
from that row. A light spelling is reported literally. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CutOverlaps.Signal
open Cells Decision

variable {Ω M : Type*} [MeasurableSpace Ω] [MetricSpace M] {μ : Measure Ω}
    {X R : Cells Ω} {F : Ω → M} {r ε : ℝ}

structure Packing (μ : Measure Ω) (R : Cells Ω) (F : Ω → M) (r ε : ℝ) where
  sites : Set Ω → Finset M
  size : ∀ V, (sites V).card ≤ ⌊1/ε⌋₊
  hit : ∀ x, x ∉ light μ R F r ε → F x ∈ ⋃ z ∈ sites (R.atPoint x), Metric.ball z (2*r)

def pack [IsProbabilityMeasure μ] (R : Cells Ω) (known : Knows X F)
    (pr : 0 < r) (pe : 0 < ε) : Packing μ R F r ε := by
  choose sites size hit using cover (R := R) μ known pr pe
  exact ⟨sites,size,fun x good => hit (R.atPoint x) x rfl good⟩

namespace Packing

variable (q : Packing μ R F r ε)

def key (x : Ω) := center r (q.sites (R.atPoint x)) (F x)

def tag (X : Cells Ω) (x : Ω) : Set Ω ⊕ M :=
  if x ∈ light μ R F r ε then Sum.inl (X.atPoint x) else Sum.inr (q.key x)

theorem tagged (h : X.refines R) (known : Knows X F) : Indexing X (q.tag X) := by
  intro x y hy
  simp only [tag,key,light,near,mem_setOf_eq,R.stable (h x hy),X.stable hy,known x y hy]

def report (h : X.refines R) (known : Knows X F) := R.pair (recording (q.tagged h known))

theorem between (h : X.refines R) (known : Knows X F) :
    X.refines (q.report h known) ∧ (q.report h known).refines R :=
  ⟨h.pair (records (q.tagged h known)),fst _ _⟩

theorem precision (h : X.refines R) (known : Knows X F) (pr : 0 < r)
    {x y : Ω} (eq : y ∈ (q.report h known).atPoint x) : dist (F y) (F x) ≤ 4*r := by
  have matchTag : q.tag X y = q.tag X x := eq.2
  unfold tag at matchTag
  split_ifs at matchTag with hy hx hx <;> try contradiction
  · have cells := Sum.inl.inj matchTag
    have mem : y ∈ X.atPoint x := cells ▸ X.mem y
    rw [known _ _ mem,dist_self]
    positivity
  have e : q.key y = q.key x := Sum.inr.inj matchTag
  have u : dist (F y) (q.key y) < 2*r := (center_spec (q.hit y hy)).2
  have v : dist (F x) (q.key x) < 2*r := (center_spec (q.hit x hx)).2
  rw [e] at u
  rw [dist_comm] at v
  exact (dist_triangle _ (q.key x) _).trans (by linarith only [u,v])

end Packing
end CutOverlaps.Signal
