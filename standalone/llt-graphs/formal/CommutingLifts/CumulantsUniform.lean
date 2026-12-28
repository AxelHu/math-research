module
public import CommutingLifts.CumulantsDegree

/-!
# Homogeneous choices on good words and grading of the whole projected column
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants
namespace Grid
open ColorTable

variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T] (g : Grid V C T)

open Equiv Finset MvPolynomial
open scoped Classical

variable {L K : Type*} [CommRing K] (A : Stock V L)

variable [Fintype V] [Fintype C]

variable [LinearOrder L] [IsDomain K] [UniqueFactorizationMonoid K]

open Degree

def Uniform {U Y : Type*} (f : U → MvPolynomial Y K) := ∃ m, ∀ u, (f u).IsHomogeneous m

omit [Fintype C] [IsDomain K] [UniqueFactorizationMonoid K] in
theorem degree_pivot (E : V → V → Prop) (w : V → L) :
    ∃ m, (Stock.pivot (g.root K) E w).IsHomogeneous m := by
  rw [Stock.pivot,← Finset.prod_filter]
  refine ⟨_,IsHomogeneous.prod _ _ (fun _ => 1) ?_⟩
  intro i _
  unfold root
  split <;> exact (isHomogeneous_X K _).sub (isHomogeneous_X K _)

omit [Fintype V] [Fintype C] [IsDomain K] [UniqueFactorizationMonoid K] [LinearOrder L] in
theorem extract {E : V → V → Prop} {f : A.Word → MvPolynomial V K}
    (hf : A.Spl E f) (m : ℕ) : A.Spl E (fun w => homogeneousComponent m (f w)) := by
  intro i j he w
  obtain ⟨z,hz⟩ := hf i j he w
  rw [← map_sub,hz,← at_zero,times ((isHomogeneous_X K i).sub (isHomogeneous_X K j))]
  exact dvd_mul_right _ _

variable [Fintype L]

theorem gradedGenerators (B : Setoid T) (w : A.Word) :
    ∃ f : A.Word → MvPolynomial V K, g.Generator A B w f ∧
      (g.Valid (A.read w) → Uniform f) := by
  obtain ⟨f,hf⟩ := g.generators (K := K) A B w
  by_cases h : g.Valid (A.read w)
  · obtain ⟨m,hm⟩ := g.degree_pivot (K := K) (g.graph B) (A.read w)
    refine ⟨fun y => homogeneousComponent m (f y),
      ⟨extract A hf.spline m,?_,?_,fun hn => (hn h).elim⟩,?_⟩
    · intro y hy
      rw [hf.early _ hy,map_zero]
    · rw [hf.lead,homogeneousComponent_eq_self hm]
    · exact fun _ => ⟨m,fun _ => homogeneousComponent_isHomogeneous _ _⟩
  · exact ⟨f,hf,fun hh => (h hh).elim⟩

omit [Fintype L] [IsDomain K] [UniqueFactorizationMonoid K] in
theorem degree_D :
    ∃ d, (g.denominator K).IsHomogeneous d := by
  refine ⟨_, IsHomogeneous.prod _ _ (fun p => if g.inner p then g.base p else 0) ?_⟩
  intro p _
  simpa only [one_mul,factor] using
    ((isHomogeneous_X (R := K) p.val.1).sub (isHomogeneous_X K p.val.2)).pow
      (if g.inner p then g.base p else 0)

omit [Fintype C] [Fintype L] [IsDomain K] [UniqueFactorizationMonoid K] [LinearOrder L] in
theorem same_degree {f : A.Word → MvPolynomial V K} {n : ℕ}
    (hf : ∀ w, (f w).IsHomogeneous n) (w : A.Word) :
    (g.alt A f w).IsHomogeneous n := by
  rw [g.expand]
  apply IsHomogeneous.sum
  intro τ _
  apply IsHomogeneous.C_mul
  simpa only [one_mul,column] using
    (hf (A.act w τ)).aeval (fun u => X (g.col u)) (fun u => isHomogeneous_X K _)

omit [Fintype L] [LinearOrder L] in
theorem projected {f : A.Word → MvPolynomial V K} {B : Setoid T}
    (hf : A.Spl (g.graph B) f) (hu : Uniform f) : Uniform (g.project A f) := by
  obtain ⟨n,hn⟩ := hu
  obtain ⟨d,hd⟩ := g.degree_D (K := K)
  refine ⟨n-d,?_⟩
  intro w
  have hv := g.same_degree A hn w
  have ht := g.divide A g.intact
    (fun _ _ h _ => g.graph_mono (show (⊥ : Setoid T) ≤ B from bot_le) h) hf w
  let q := g.quotient (g.alt A f w)
  have he : slice d n q = q := by
    apply mul_left_cancel₀ (g.regular (K := K))
    have he' := times hd 0 n q
    rw [zero_add] at he'
    rw [← he',← show g.alt A f w = g.denominator K * q from g.recover _ ht,
      at_zero, homogeneousComponent_eq_self hv]
  have hq : q.IsHomogeneous (n-d) := by
    rw [← he,slice]
    split
    · exact homogeneousComponent_isHomogeneous _ _
    · exact isHomogeneous_zero _ _ _
  simpa only [one_mul,project,diagram,q] using hq.aeval (fun c => X (g.diag c)) (fun _ => isHomogeneous_X K _)

end Grid

end Cumulants

end
end CommutingLifts
