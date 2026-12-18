import ConditionalPowers.IndependentSuffix
import ConditionalPowers.EntropyObservations
import Mathlib.Tactic

/-! Actual shortest stopped words on an infinite i.i.d. address:
every realized stopping fiber is a prefix cylinder, so no
information about the unused letters is introduced by stopping. -/
noncomputable section
namespace ConditionalPowers.OrdinaryStop
open MeasureTheory Measure Set Finset ProbabilityTheory IndependentSuffix

variable {A : Type*}

def elapsed (duration : A→ℝ) (z : ℕ→A) (n : ℕ) : ℝ :=
  ∑ i∈Finset.range n,duration (z i)

theorem elapsed_eq_prefix (duration : A→ℝ) (x y : ℕ→A) (n : ℕ)
    (h : ∀ k<n,x k=y k) :
    elapsed duration x n=elapsed duration y n :=
  Finset.sum_congr rfl (fun i hi=>by rw [h i (Finset.mem_range.mp hi)])

theorem elapsed_lower (duration : A→ℝ) (z : ℕ→A) (n : ℕ) (δ : ℝ)
    (h : ∀ a,δ≤duration a) :
    (n:ℝ)*δ≤elapsed duration z n := by
  calc
    _ = ∑ _i∈Finset.range n,δ := by simp [nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _=>h (z i)

def cutIndex (duration : A→ℝ) (t : ℝ) (N : ℕ)
    (hN : ∀ x, t≤elapsed duration x N) (z : ℕ→A) : ℕ :=
  Nat.find (show ∃ n,t≤elapsed duration z n from ⟨N,hN z⟩)

theorem cutIndex_le (duration : A→ℝ) (t : ℝ) (N : ℕ)
    (hN : ∀ x,t≤elapsed duration x N) (z : ℕ→A) :
    cutIndex duration t N hN z≤N :=
  Nat.find_min' _ (hN z)

theorem cutIndex_hits (duration : A→ℝ) (t : ℝ) (N : ℕ) (hN : ∀ x,t≤elapsed duration x N)
    (z : ℕ→A) :
    t≤elapsed duration z (cutIndex duration t N hN z) := by
  unfold cutIndex
  exact Nat.find_spec (show ∃ n,t≤elapsed duration z n from ⟨N,hN z⟩)

theorem cutIndex_eq_of_prefix (duration : A→ℝ) (t : ℝ) (N : ℕ)
    (hN : ∀ x,t≤elapsed duration x N) (x y : ℕ→A)
    (h : ∀ k<cutIndex duration t N hN x, x k=y k) :
    cutIndex duration t N hN y=cutIndex duration t N hN x := by
  have h₁ := cutIndex_hits duration t N hN x
  rw [elapsed_eq_prefix duration x y _ h] at h₁
  have hLe : cutIndex duration t N hN y≤cutIndex duration t N hN x :=
    Nat.find_min' _ h₁
  have h₂ := cutIndex_hits duration t N hN y
  rw [elapsed_eq_prefix duration y x _ (fun k hk=>(h k (hk.trans_le hLe)).symm)] at h₂
  exact hLe.antisymm (Nat.find_min' _ h₂)

def Word (A : Type*) (N : ℕ) := Fin (N+1) × (Fin N→A)
instance (N : ℕ) [Fintype A] : Fintype (Word A N) := by unfold Word; infer_instance
instance (N : ℕ) [MeasurableSpace A] : MeasurableSpace (Word A N) := by unfold Word; infer_instance

instance (N : ℕ) [MeasurableSpace A] [MeasurableSingletonClass A] :
    MeasurableSingletonClass (Word A N) where
  measurableSet_singleton w := by
    have e : ({w}:Set (Word A N)) = {w.1} ×ˢ (⋂ i : Fin N, (fun z : Fin N→A=>z i) ⁻¹' {w.2 i}) := by
      ext v
      change v∈({w}:Set (Word A N)) ↔
        v.1∈({w.1}:Set (Fin (N+1))) ∧ v.2∈⋂ i : Fin N,(fun z : Fin N→A=>z i) ⁻¹' {w.2 i}
      simp only [Set.mem_singleton_iff,Set.mem_iInter,Set.mem_preimage]
      exact ⟨fun h=>⟨congrArg Prod.fst h,congrFun (congrArg Prod.snd h)⟩,
        fun h=>Prod.ext h.1 (funext h.2)⟩
    rw [e]
    exact (measurableSet_singleton _).prod
      (MeasurableSet.iInter (fun i=>(measurable_pi_apply i) (measurableSet_singleton _)))

def stoppedWord (dur : A→ℝ) (t : ℝ) (N : ℕ)
    (hN : ∀ x,t≤elapsed dur x N) (pad : A) (x : ℕ→A) : Word A N :=
  (⟨cutIndex dur t N hN x,Nat.lt_succ_of_le (cutIndex_le dur t N hN x)⟩,
    fun i=>if (i:ℕ)<cutIndex dur t N hN x then x i else pad)

theorem stop_fiber (dur : A→ℝ) (t : ℝ) (N : ℕ) (hN : ∀ x,t≤elapsed dur x N)
    (pad : A) (x : ℕ→A) :
    stoppedWord dur t N hN pad ⁻¹' {stoppedWord dur t N hN pad x} =
      {y | ∀ i : Fin (cutIndex dur t N hN x),y i=x i} := by
  ext y
  change (stoppedWord dur t N hN pad y=stoppedWord dur t N hN pad x) ↔
    ∀ i : Fin (cutIndex dur t N hN x),y i=x i
  constructor
  · intro e i
    have hN' : cutIndex dur t N hN y=cutIndex dur t N hN x :=
      congrArg (fun w : Word A N=>w.1.val) e
    let k : Fin N := ⟨i,i.isLt.trans_le (cutIndex_le dur t N hN x)⟩
    have h := congrArg (fun w : Word A N=>w.2 k) e
    change (if (k:ℕ)<cutIndex dur t N hN y then y k else pad)=
      (if (k:ℕ)<cutIndex dur t N hN x then x k else pad) at h
    rw [hN',if_pos (show (k:ℕ)<cutIndex dur t N hN x from i.isLt),
      if_pos (show (k:ℕ)<cutIndex dur t N hN x from i.isLt)] at h
    exact h
  · intro h
    have he := cutIndex_eq_of_prefix dur t N hN x y (fun k hk=>(h ⟨k,hk⟩).symm)
    apply Prod.ext
    · apply Fin.ext
      exact he
    · funext k
      change (if (k:ℕ)<cutIndex dur t N hN y then y k else pad)=
        (if (k:ℕ)<cutIndex dur t N hN x then x k else pad)
      rw [he]
      split
      · rename_i hk
        exact h ⟨k,hk⟩
      · rfl

variable [MeasurableSpace A]

theorem stop_measurable [Fintype A] [MeasurableSingletonClass A]
    (dur : A→ℝ) (t : ℝ) (N : ℕ) (hN : ∀ x,t≤elapsed dur x N) (pad : A) :
    Measurable (stoppedWord dur t N hN pad) := by
  apply measurable_to_countable (f:=stoppedWord dur t N hN pad)
  intro x
  rw [stop_fiber]
  have e : {y : ℕ→A | ∀ i : Fin (cutIndex dur t N hN x),y i=x i}=
      ⋂ i : Fin (cutIndex dur t N hN x), (fun y : ℕ→A=>y i) ⁻¹' {x i} := by
    ext y
    simp only [Set.mem_setOf_eq,Set.mem_iInter,Set.mem_preimage,Set.mem_singleton_iff]
  rw [e]
  exact MeasurableSet.iInter (fun i => (measurable_pi_apply (i:ℕ)) (measurableSet_singleton _))

/-- Independent unused coordinates for the actual variable-length
stopping fibers, with the original infinite product law as source. -/
theorem stopped_suffix [MeasurableSingletonClass A]
    (p : Measure A) [IsProbabilityMeasure p]
    (dur : A→ℝ) (t : ℝ) (N : ℕ) (hN : ∀ x,t≤elapsed dur x N) (pad : A)
    (w : Word A N) (h : infinitePi (fun _ : ℕ=>p) (stoppedWord dur t N hN pad ⁻¹' {w})≠0) :
    (ProbabilityTheory.cond (infinitePi (fun _ : ℕ=>p)) (stoppedWord dur t N hN pad ⁻¹' {w})).map
      (fun x (n : ℕ)=>x (w.1.val+n))=infinitePi (fun _ : ℕ=>p) := by
  classical
  obtain ⟨x,hx⟩ : (stoppedWord dur t N hN pad ⁻¹' {w}).Nonempty :=
    nonempty_of_measure_ne_zero h
  have he : stoppedWord dur t N hN pad x=w := hx
  subst w
  rw [stop_fiber] at h ⊢
  exact iid_drop_conditioned p (cutIndex dur t N hN x) (fun i=>x i) h

#print axioms cutIndex_eq_of_prefix
#print axioms stop_fiber
#print axioms stop_measurable
#print axioms stopped_suffix
end ConditionalPowers.OrdinaryStop
