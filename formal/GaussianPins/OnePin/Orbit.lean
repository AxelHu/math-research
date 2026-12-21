import GaussianPins.OnePin.Interior

/-! Abstract compact-orbit argument. A uniform lower bound on one
nonempty open set propagates to the whole circle with bounded loss. -/
noncomputable section
namespace OnePin
open GaussianPins Set
variable {u : Circle} {A : Set Circle}

def Rotates (u : Circle) := DenseRange (fun j : ℕ => u^j)

lemma orbit_dense (h : Rotates u) (v : Circle) :
    DenseRange (fun j : ℕ => v*u^j) := by
  have hs : Function.Surjective (fun w : Circle => v*w) :=
    fun y => ⟨v⁻¹*y,mul_inv_cancel_left _ _⟩
  exact hs.denseRange.comp h (continuous_const.mul continuous_id)

lemma dense_step (h : Rotates u) (hi : ∀ v∈A, v*u∈A) (ha : A.Nonempty) : Dense A := by
  obtain ⟨v,hv⟩ := ha
  refine Dense.mono ?_ (show Dense (range (fun j : ℕ => v*u^j)) from orbit_dense h v)
  rintro _ ⟨j,rfl⟩
  change v*u^j∈A
  induction j with
  | zero => simpa
  | succ j ih => rw [pow_succ,←mul_assoc]; exact hi _ ih

lemma bounded_return (h : Rotates u) (ho : IsOpen A) (ha : A.Nonempty) :
    ∃ N : ℕ, ∀ v : Circle, ∃ k≤N, v*u^k∈A := by
  let U (k : ℕ) := (fun v : Circle => v*u^k) ⁻¹' A
  have hu (k : ℕ) : IsOpen (U k) := ho.preimage (continuous_id.mul continuous_const)
  have hc : (univ : Set Circle) ⊆ ⋃ k, U k :=
    fun v _ => mem_iUnion.mpr ((orbit_dense h v).exists_mem_open ho ha)
  obtain ⟨T,ht⟩ := isCompact_univ.elim_finite_subcover U hu hc
  refine ⟨T.sup id,fun v => ?_⟩
  obtain ⟨k,hk,hv⟩ := mem_iUnion₂.mp (ht (mem_univ v))
  exact ⟨k,Finset.le_sup (f:=id) hk,hv⟩

lemma open_patch {ι : Type*} [Countable ι] {U : ι → Set Circle}
    (hu : ∀ i, IsOpen (U i)) (he : ¬(⋂ i, U i).Nonempty) :
    ∃ i, ∃ V : Set Circle, IsOpen V ∧ V.Nonempty ∧ ∀ v∈V, v∉U i := by
  by_contra! hn
  have hd (i : ι) : Dense (U i) := by
    rw [dense_iff_inter_open]
    intro V ho hv
    obtain ⟨v,hm,h⟩ := hn i V ho hv
    exact ⟨v,hm,h⟩
  exact he (dense_iInter_of_Gδ (fun i => (hu i).isGδ) hd).nonempty

lemma propagate {F : Circle → ℝ → Prop} {r c : ℝ}
    (h : Rotates u) (hr : 0<r) (hr' : r≤1)
    (hm : ∀ v a b, a≤b → F v b → F v a)
    (hs : ∀ v a, F (v*u) a → F v (r*a))
    (ho : IsOpen A) (ha : A.Nonempty) (hc : 0<c) (hp : ∀ v∈A, F v c) :
    ∃ d : ℝ, 0<d ∧ ∀ v, F v d := by
  obtain ⟨N,hN⟩ := bounded_return h ho ha
  have he (k : ℕ) (v : Circle) (hv : v*u^k∈A) : F v (r^k*c) := by
    induction k generalizing v with
    | zero =>
      rw [pow_zero,one_mul]
      exact hp _ (by simpa using hv)
    | succ k ih =>
      rw [pow_succ',←mul_assoc] at hv
      rw [pow_succ',mul_assoc]
      exact hs _ _ (ih _ hv)
  refine ⟨r^N*c,by positivity,fun v => ?_⟩
  obtain ⟨k,hk,hv⟩ := hN v
  exact hm _ _ _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hr.le hr' hk) hc.le) (he _ _ hv)

end OnePin
