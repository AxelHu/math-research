module

public import PricePlane.Geometry

/-!
# A single-power certificate for joint interpolation

The terminal phase interpolates a coordinate at a time, choosing the best
layer separately for each remaining corner. During the preceding splits
a single degree is required across every corner of the current table and
for both children. The same input power n is used throughout, and all
costs are per copy. The parameter err can account for one addition at
each step, including during terminal interpolation.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

variable {I : Type*} [DecidableEq I]

inductive Terminal (G : Geometry I) (n : ℕ) (t E : I → ℝ) : Table I → List I → ℝ → Prop
  | done (T : Table I) : Terminal G n t E T [] (T (fun _ => false))
  | step {T : Table I} {i : I} {tail : List I} {u : ℝ} (k : Corner I → ℕ)
      (valid : ∀ x, k x + 2 ≤ G.d i ^ n)
      (bound : ∀ x, G.interior n t i (k x) T x ≤ blend t i T x)
      (next : Terminal G n t E (blend t i T) tail u) :
      Terminal G n t E T (i :: tail) (u + E i)

variable {G : Geometry I} {n : ℕ} {t E : I → ℝ} {T : Table I}

theorem terminal (hn : 0 < n) (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hc : Caps G.cap T) (E : I → ℝ) (l : List I) :
    Terminal G n t E T l
      (l.foldl (fun U i => blend t i U) T (fun _ => false) + (l.map E).sum) := by
  induction l generalizing T with
  | nil => simpa using Terminal.done (G := G) (n := n) (t := t) (E := E) T
  | cons i l ih =>
    choose k valid bound using G.convex_step hn ht hc i
    rw [List.foldl_cons,List.map_cons,List.sum_cons,add_comm (E i),← add_assoc]
    exact Terminal.step k valid bound (ih (hc.blend ht i))

variable [Fintype I]

inductive Runs (G : Geometry I) (n : ℕ) (t E : I → ℝ) : Table I → List I → ℝ → Prop
  | finish {T : Table I} {u : ℝ}
      (sequence : Terminal G n t E T Finset.univ.toList u) :
      Runs G n t E T [] u
  | fork {T L R : Table I} {i : I} {tail : List I} {u v : ℝ} (k : ℕ)
      (valid : k+2 ≤ G.d i ^ n)
      (first : G.routed n i k false T ≤ L) (second : G.routed n i k true T ≤ R)
      (left : Runs G n t E L tail u) (right : Runs G n t E R tail v) :
      Runs G n t E T (i :: tail) (max u v + E i)

theorem Plan.realize (hn : 0 < n) (ht : ∀ i, t i ∈ Set.Icc 0 1)
    {l : List I} {z : ℝ} (plan : Plan G.cap E (productLaw t ht) T l z)
    (hc : Caps G.cap T) : Runs G n t E T l z := by
  induction plan with
  | leaf T =>
    apply Runs.finish
    rw [productLaw,independent_mean,← Finset.sum_map_toList]
    exact terminal hn ht hc E _
  | branch cap _ _ left right =>
    obtain ⟨k,hk,h⟩ := G.routed_le hn _ cap
    exact Runs.fork k hk (h false) (h true) (left (hc.child cap false))
      (right (hc.child cap true))

open Real in
/-- A concrete choice of legal degrees at all nodes, for any coupling
with the given one-site marginals. No independent distribution assumption
is made on the target law. -/
theorem joint_interpolation (hn : 0 < n) (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hc : Caps G.cap T) (q : Law I) (hm : marginal q = t)
    (s : ℕ) (lam err : ℝ) :
    ∃ z, Runs G n t (fun i => G.fee lam i + err) T (rounds I s) z ∧
      z ≤ q.mean T + (∑ i, G.cap i) / 2^(s+1) +
        ((s : ℝ)+1) * (lam * (∑ i, log (G.d i)) + Fintype.card I * err) := by
  obtain ⟨z,hz,he⟩ := split_tree hc (productLaw t ht) q
    ((product_marginal t ht).trans hm.symm) (fun i => G.fee lam i + err) s
  refine ⟨z,hz.realize hn ht hc,?_⟩
  simpa [Geometry.fee,Finset.sum_add_distrib,← Finset.mul_sum] using he

end PhasePrices.Plane
