import TangentChains.ProjectedForms
import TangentChains.Universal

/-! Every full-span cone having the marked projection fails the
n-form stability test. For a closed pointed cone the same fixed
countable order realizes the failure by an injective family. -/

noncomputable section
namespace TangentChains.Marked

open ChainOptima.Positive ChainOptima.Obstruction
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {K : Set E} {s : E →ₗ[ℝ] ℝ} {Y : Fin n → E →ₗ[ℝ] ℝ} {R : E → ℝ}

theorem Projection.contacts (h : Projection K s Y) (hn : 2 ≤ n)
    (hm : MaximumOn K (cut s Y) R) (t : ℝ) (ht : 0 < t) (hb : t < 1/2) :
    ∃ p ∈ K, surface s Y t p = 0 ∧ surface s Y 0 p = R p ∧ 0 < R p := by
  let k : Fin n := ⟨n-1,by omega⟩
  have hk : k.val + 1 = n := Nat.sub_add_cancel (by omega)
  obtain ⟨hpos,hneg,hne⟩ := support_strict ht hb hn k hk
  obtain ⟨p,hp,hs,he⟩ := h.reach _ (support_mem ht.le hb) hne
  have hc : 0 < cut s Y k p := (cut_eval he k).symm ▸ mul_pos hs hpos
  have hr : cut s Y k p = R p := by
    obtain ⟨i,hi⟩ := (hm p hp).2
    by_cases hi' : i = k
    · rwa [hi'] at hi
    have hu : cut s Y i p ≤ 0 := by
      rw [cut_eval he]
      exact mul_nonpos_of_nonneg_of_nonpos hs.le (hneg i hi')
    exact (hc.not_ge (((hm p hp).1 k).trans (hi.symm.trans_le hu))).elim
  refine ⟨p,hp,?_,(surface_base hn k hk p).trans hr,hc.trans_eq hr⟩
  rw [surface_scaled t he,contact n ht.le hb,sub_self,mul_zero]

variable [FiniteDimensional ℝ E]

theorem Projection.unstable (h : Projection K s Y) (hn : 2 ≤ n)
    (hk : Submodule.span ℝ K = ⊤) (hm : MaximumOn K (cut s Y) R) : ¬Stable K R := by
  refine unstable_by_contacts hk (surface s Y)
    (fun p _ => (surface_continuous s Y p).continuousAt)
    (h.surface_face hm) ?_ (h.contacts hn hm)
  intro p hp
  let k : Fin n := ⟨n-1,by omega⟩
  rw [surface_base hn k (Nat.sub_add_cancel (by omega))]
  exact (hm p hp).1 k

theorem Projection.test_failure (h : Projection K s Y) (hn : 2 ≤ n)
    (hk : Submodule.span ℝ K = ⊤) : ¬StableFor K (Fin n) := by
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨R,hm⟩ := maximum_exists K (cut s Y)
  exact fun hs => h.unstable hn hk hm (hs _ _ hm fun _ hp => (h.zero_set hm hp).1)

theorem Projection.example_model (h : Projection K s Y) (hn : 2 ≤ n)
    (hc : ConeHyp K) (hk : Submodule.span ℝ K = ⊤) :
    ∃ (C : Family E Node) (g : Fin n → E →ₗ[ℝ] ℝ), C.cone = K ∧
      Function.Injective (fun p => fun x => C.mass {x} p) ∧ Set.InjOn C.law K ∧
      C.formula g ∧ ¬C.boundedCores C.cone ∧ ¬BoundedSizes C :=
  instability_example hc hk (h.test_failure hn hk)

end TangentChains.Marked
