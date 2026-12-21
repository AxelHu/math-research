import DependentRotations.WeakNoRemainder

/-!
# Minimization with a linear price on the two free factors
-/

noncomputable section
namespace DependentRotations.Mixing.Two
open scoped commutatorElement

variable {K : Type*} [Group K] {H : Subgroup K} {d : K → K → ℝ}
  [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace H]

theorem minimize (hd : BracketDistance d) (hc : ∀ y, Continuous fun x => d x y)
    (a b x : H) {w : ℝ} (hw : 0 ≤ w) :
    ∃ u v : H, d (moves a b u v).val x.val + w * (d u.val 1 + d v.val 1) ≤ d x.val 1 ∧
      Barrier H d a.val b.val u.val v.val x.val w := by
  let f (p : H × H) := d (moves a b p.1 p.2).val x.val +
    w * (d p.1.val 1 + d p.2.val 1)
  have hh : Continuous (fun p : H × H => (moves a b p.1 p.2).val) := by
    simp only [moves,commutatorElement_def]
    fun_prop
  have hf : Continuous f :=
    ((hc x.val).comp hh).add
      (continuous_const.mul (((hc 1).comp (continuous_subtype_val.comp continuous_fst)).add
        ((hc 1).comp (continuous_subtype_val.comp continuous_snd))))
  obtain ⟨⟨u,v⟩,_,hm⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  refine ⟨u,v,?_,?_⟩
  · have h₀ : f (1,1) = d x.val 1 := by
      simp [f,moves,commutatorElement_def,hd.diag,hd.symm 1 x.val]
    exact (hm (Set.mem_univ (1,1))).trans_eq h₀
  · intro p q
    have hi := hm (Set.mem_univ (u*p,v*q))
    have h₁ := hd.mul_le u.val 1 p.val 1
    have h₂ := hd.mul_le v.val 1 q.val 1
    rw [one_mul] at h₁ h₂
    change d (moves a.val b.val u.val v.val) x.val + w * (d u.val 1 + d v.val 1) ≤
      d (moves a.val b.val (u.val*p.val) (v.val*q.val)) x.val +
      w * (d (u.val*p.val) 1 + d (v.val*q.val) 1) at hi
    linarith [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hw]

end DependentRotations.Mixing.Two
