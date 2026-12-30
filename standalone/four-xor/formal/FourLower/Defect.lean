module

public import FourLower.Copies

@[expose] public section

/-!
# A local defect of additivity

Only an additive-form identity on the four readouts is needed. The
defect functions may be arbitrary. In particular the normalized binary
target, which need not be a quadratic function, still satisfies it.
-/

noncomputable section

namespace FourLower

open Finset FourGame FourAnalysis
open scoped BigOperators ComplexConjugate

variable {X W : Type*} [AddCommGroup X] [AddCommGroup W]
    {A B R S : X →+ W} {q : X → Angle}

def LocalDefect (A B R S : X →+ W) (q : X → Angle) : Prop :=
  ∃ a b r s : W → W → Angle, ∀ x y,
    q x + q y = q (x+y) + (a (A x) (A y) + b (B x) (B y) + r (R x) (R y) + s (S x) (S y))

theorem add_local (h : LocalDefect A B R S q) (a b r s : W → Angle) :
    LocalDefect A B R S
      (fun x => q x + (a (A x) + b (B x) + r (R x) + s (S x))) := by
  obtain ⟨f,g,j,k,he⟩ := h
  let c := fun (l : W → W → Angle) (v : W → Angle) x y =>
    l x y + v x + v y - v (x+y)
  refine ⟨c f a,c g b,c j r,c k s,fun x y => ?_⟩
  simp only [c,map_add]
  rw [add_add_add_comm (q x),he]
  abel

theorem refinement_defect {G : Type*} [AddCommGroup G] {T : Table G}
    {u : G × G → Angle} (hu : Refines T.total u) :
    LocalDefect (T.read 0) (T.read 1) (T.read 2) (T.read 3) u := by
  refine ⟨fun x y => T.mult 0 x y,fun x y => T.mult 1 x y,
    fun x y => T.mult 2 x y,fun x y => T.mult 3 x y,fun x y => ?_⟩
  rw [hu,T.total_apply,Fin.sum_univ_four]

theorem target_defect {G : Type*} [AddCommGroup G] {T : Table G} (P : T.Phases) :
    LocalDefect (T.read 0) (T.read 1) (T.read 2) (T.read 3) P.target := by
  have he : P.target = fun x => P.q x + (P.a 0 (T.read 0 x) + P.a 1 (T.read 1 x) +
      P.a 2 (T.read 2 x) + P.a 3 (T.read 3 x)) := by
    funext x
    rw [Table.Phases.target,Table.corrected,Fin.sum_univ_four]
  rw [he]
  exact add_local (refinement_defect P.law) _ _ _ _

namespace LocalDefect

variable (h : LocalDefect A B R S q)
include h

theorem shift (t : X) :
    LocalEq A B R S (cis ∘ q) (fun x => cis (q (x+t))) := by
  obtain ⟨a,b,r,s,he⟩ := h
  refine ⟨fun d => cis (q t - a d (A t)),fun d => cis (-b d (B t)),
    fun d => cis (-r d (R t)),fun d => cis (-s d (S t)),
    fun _ => cis_norm _,fun _ => cis_norm _,fun _ => cis_norm _,fun _ => cis_norm _,?_⟩
  intro x
  simp only [Function.comp_apply,← cis_add]
  congr 1
  rw [eq_sub_of_add_eq (he x t).symm]
  abel

theorem accumulate {I : Type*} [Fintype I] (J : Finset I) :
    ∃ a b r s : (I → W) → Angle, ∀ x : I → X,
      (∑ i ∈ J, q (x i)) = q (∑ i ∈ J, x i) +
        (a (copies I A x) + b (copies I B x) + r (copies I R x) + s (copies I S x)) := by
  classical
  obtain ⟨f,g,j,k,he⟩ := h
  induction J using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => -q 0,fun _ => 0,fun _ => 0,fun _ => 0,by simp⟩
  | @insert i J hi ih =>
    obtain ⟨a,b,r,s,hs⟩ := ih
    let update := fun (l : W → W → Angle) (v : (I → W) → Angle) z =>
      v z + l (z i) (∑ t ∈ J, z t)
    refine ⟨update f a,update g b,update j r,update k s,fun x => ?_⟩
    have hm (L : X →+ W) : (∑ t ∈ J, copies I L x t) = L (∑ t ∈ J, x t) :=
      (map_sum L x J).symm
    simp only [sum_insert hi,hs,update,hm]
    rw [← add_assoc,he]
    change _ = _ + (a _ + f (A (x i)) _ + (b _ + g (B (x i)) _) +
      (r _ + j (R (x i)) _) + (s _ + k (S (x i)) _))
    abel

variable (I : Type*) [Fintype I]

theorem equivalent :
    LocalEq (copies I A) (copies I B) (copies I R) (copies I S)
      (summed I (cis ∘ q)) (repeated I (cis ∘ q)) := by
  obtain ⟨a,b,r,s,he⟩ := h.accumulate (univ : Finset I)
  refine ⟨cis ∘ a,cis ∘ b,cis ∘ r,cis ∘ s,fun _ => cis_norm _,fun _ => cis_norm _,
    fun _ => cis_norm _,fun _ => cis_norm _,fun x => ?_⟩
  have hx : repeated I (cis ∘ q) x = cis (∑ i, q (x i)) := by
    rw [cis, FourCircle.exp_sum]
    exact (map_prod Circle.coeHom (fun i => (q (x i)).toCircle) univ).symm
  rw [hx,he]
  simp only [Function.comp_apply,cis_add,mul_assoc]
  rfl

theorem copies_defect :
    LocalDefect (copies I A) (copies I B) (copies I R) (copies I S)
      (fun x => ∑ i, q (x i)) := by
  obtain ⟨a,b,r,s,he⟩ := h
  let combine := fun (l : W → W → Angle) (x y : I → W) => ∑ i, l (x i) (y i)
  refine ⟨combine a,combine b,combine r,combine s,fun x y => ?_⟩
  dsimp only [combine]
  simp only [← sum_add_distrib, Pi.add_apply]
  exact sum_congr rfl (fun i _ => he _ _)

theorem repeated_exact [Fintype X] [Nonempty I] [DecidableEq I] :
    complexBias (copies I A) (copies I B) (copies I R) (copies I S) (repeated I (cis ∘ q)) =
      complexBias A B R S (cis ∘ q) :=
  (h.equivalent I).invariant.symm.trans (summed_exact I A B R S _)

end LocalDefect

end FourLower
