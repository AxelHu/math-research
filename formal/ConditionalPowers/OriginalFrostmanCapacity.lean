import ConditionalPowers.OriginalFrostmanFusion
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Metric Filter Topology
open scoped ENNReal
namespace ConditionalPowers.OriginalFrostmanCapacity
open OriginalFrostmanFusion
/-- Only the two continuity directions of a capacity are used. No measurability of the truncated continuous images is assumed. -/
structure Capacity (Y:Type*) [TopologicalSpace Y] where
  mass:Set Y→ℝ≥0∞
  monotone:Monotone mass
  below:∀ U:ℕ→Set Y,Monotone U → mass (⋃ i,U i)≤⨆ i,mass (U i)
  above:∀ K:ℕ→Set Y,Antitone K → (∀ n,IsCompact (K n)) → (⨅ n,mass (K n))≤mass (⋂ n,K n)
variable {Y:Type*} [MetricSpace Y]
theorem stage (C:Capacity Y) (f:Baire→Y) (n:ℕ) (a:Baire) {t:ℝ≥0∞} (good:t<C.mass (f '' box a n)):
    ∃ m,t<C.mass (f '' box (update a n m) (n+1)):=by
  rw [split a n,image_iUnion] at good
  exact lt_iSup_iff.mp (good.trans_le (C.below _ (increasing _ _ _)))
theorem bounded (C:Capacity Y) (f:Baire→Y) {t:ℝ≥0∞} (h:t<C.mass (range f)):
    ∃ a:Baire,∀ n,t<C.mass (f '' box a n):=by
  classical
  let S:=fun n:ℕ=>{a:Baire // t<C.mass (f '' box a n)}
  let seq:(n:ℕ)→S n:=fun n=>Nat.rec (motive:=S)
    ⟨fun _=>0,by simpa [box] using h⟩
    (fun n a=>⟨update a.val n (stage C f n a.val a.property).choose,(stage C f n a.val a.property).choose_spec⟩) n
  let a:Baire:=fun j=>(seq (j+1)).val j
  have step (n j:ℕ) (lt:j<n):(seq (n+1)).val j=(seq n).val j:=by
    change update (seq n).val n _ j=_;rw [update_of_ne (ne_of_lt lt)]
  have consistent (j:ℕ) (n:ℕ) (lt:j<n):(seq n).val j=a j:=by
    induction n with
    | zero=>omega
    | succ n ih=>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp lt) with eq|le
      · subst n;rfl
      · exact (step n j le).trans (ih le)
  refine ⟨a,fun n=>?_⟩
  have incl:box (seq n).val n⊆box a n:=by intro x hx j lt;rw [←consistent j n lt];exact hx j lt
  exact (seq n).property.trans_le (C.monotone (image_mono incl))
/-- Choquet compact extraction for a continuous Baire-space parametrization, including closures that touch outside the original analytic set. -/
theorem extract [CompactSpace Y] (C:Capacity Y) (f:Baire→Y) (cont:Continuous f) {t:ℝ≥0∞} (h:t<C.mass (range f)):
    ∃ K⊆range f,IsCompact K ∧ t≤C.mass K:=by
  obtain ⟨a,large⟩:=bounded C f h
  let K:=fun n=>closure (f '' box a n)
  have anti:Antitone K:=by intro i j le;apply closure_mono;apply image_mono;intro x hx l lt;exact hx l (lt_of_lt_of_le lt le)
  refine ⟨f '' full a,image_subset_range _ _,(cp a).image cont,?_⟩
  have hmass:t≤⨅ n,C.mass (K n):=le_iInf fun n=>(large n).le.trans (C.monotone subset_closure)
  exact hmass.trans ((C.above K anti (fun _=>isClosed_closure.isCompact)).trans (C.monotone (intersect f cont a)))
#print axioms extract
end ConditionalPowers.OriginalFrostmanCapacity
