import SharpChain.AtomicLaw

/-! Every extremizing finite weighted lattice yields an actual
probability measure attaining the same ratio on the same support. -/

noncomputable section
namespace SharpChain.Profile

open MeasureTheory Sample
open scoped Classical

def Reaches {α : Type*} [MeasurableSpace α] [PartialOrder α]
    (μ : Measure α) (S : Finset α) (D : ℝ) : Prop :=
  MeasurableSet (orderedEvent α) ∧ IsProbabilityMeasure μ ∧ Carried μ S ∧
  (∀ x ∈ S, 0 < atom μ x) ∧ 0 < (μ.prod μ).real (crossings α) ∧
  chainDistance μ ^ 2 = D * (μ.prod μ).real (crossings α) ∧
  ∃ T ⊆ S, LinearSet T ∧ chainDistance μ = μ.real (T : Set α)ᶜ

namespace Witness

variable {W : ℕ → ℕ} {d c : ℕ} {D : ℝ} (U : Witness W d c D)

theorem normalizer (hp : 0 < D) : ∃ t : ℝ, 0 < t ∧ ∑ x ∈ U.S, t * U.w x = 1 := by
  have h := U.outside ∅ (fun _ _ hx _ => (Finset.notMem_empty _ hx).elim)
  rw [Finset.sdiff_empty] at h
  have hs := hp.trans_le h
  refine ⟨(∑ x ∈ U.S, U.w x)⁻¹,inv_pos.mpr hs,?_⟩
  rw [← Finset.mul_sum,inv_mul_cancel₀ hs.ne']

def ProbAttained : Prop :=
  letI : MeasurableSpace U.carrier := ⊤
  ∃ μ : Measure U.carrier, Reaches μ U.S D

theorem probability (hp : 0 < D) {T : Finset U.carrier} (hc : LinearSet T)
    (ht : (∑ x ∈ U.S \ T, U.w x) = D) : U.ProbAttained := by
  letI : MeasurableSpace U.carrier := ⊤
  haveI : MeasurableSingletonClass U.carrier := ⟨fun _ => trivial⟩
  obtain ⟨t,htp,hn⟩ := U.normalizer hp
  let w := fun x => t * U.w x
  let μ := atomic U.S w
  have hw : ∀ x ∈ U.S, 0 ≤ w x := fun x _ => mul_nonneg htp.le (U.nonneg x)
  haveI hm : IsProbabilityMeasure μ := atomic_prob hw hn
  have ho : MeasurableSet (orderedEvent U.carrier) := (Set.toFinite _).measurableSet
  have hb : (μ.prod μ).real (crossings U.carrier) = t^2 * D := by
    rw [show μ = atomic U.S w from rfl,atomic_pairs hw hn,scale_cross,U.cross]
  have hout (K : Finset U.carrier) :
      μ.real (K : Set U.carrier)ᶜ = t * ∑ x ∈ U.S \ K, U.w x := by
    rw [show μ = atomic U.S w from rfl,atomic_outside hw hn,Finset.mul_sum]
  have hd : chainDistance μ = t * D := by
    apply le_antisymm
    · have h := distance_le μ T hc
      rwa [hout,ht] at h
    apply le_csInf (outside_nonempty μ)
    rintro _ ⟨K,hK,rfl⟩
    rw [hout]
    exact mul_le_mul_of_nonneg_left (U.outside K hK) htp.le
  have hs : Carried μ U.S := atomic_carried U.S w
  refine ⟨μ,ho,hm,hs,?_,?_,?_,hs.closest⟩
  · intro x hx
    rw [show μ = atomic U.S w from rfl,atomic_atom hw hx]
    exact mul_pos htp (U.pos _ hx)
  · rw [hb]
    exact mul_pos (pow_pos htp _) hp
  rw [hd,hb]
  ring

end Witness
end SharpChain.Profile
