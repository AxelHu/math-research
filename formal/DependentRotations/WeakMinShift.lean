import DependentRotations.WeakBarrierCone

/-!
# A penalty measured from an arbitrary pair of free entries
-/

noncomputable section
namespace DependentRotations.Mixing.Two
open scoped commutatorElement

variable {K : Type*} [Group K] {H : Subgroup K} {d : K → K → ℝ}
  [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace H]

theorem minimize_at (hd : BracketDistance d) (hc : ∀ y, Continuous fun x => d x y)
    (a b u₀ v₀ x : H) {w : ℝ} (hw : 0 ≤ w) :
    ∃ u v : H, d (moves a b u v).val x.val + w * (d u.val u₀.val + d v.val v₀.val) ≤ d (moves a b u₀ v₀).val x.val ∧
      Barrier H d a.val b.val u.val v.val x.val w := by
  let f (p : H × H) := d (moves a b p.1 p.2).val x.val +
    w * (d p.1.val u₀.val + d p.2.val v₀.val)
  have hh : Continuous (fun p : H × H => (moves a b p.1 p.2).val) := by
    simp only [moves,commutatorElement_def]
    fun_prop
  have hf : Continuous f :=
    ((hc x.val).comp hh).add
      (continuous_const.mul (((hc u₀.val).comp (continuous_subtype_val.comp continuous_fst)).add
        ((hc v₀.val).comp (continuous_subtype_val.comp continuous_snd))))
  obtain ⟨⟨u,v⟩,_,hm⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  refine ⟨u,v,?_,?_⟩
  · have h₀ : f (u₀,v₀) = d (moves a b u₀ v₀).val x.val := by
      simp [f,hd.diag]
    exact (hm (Set.mem_univ (u₀,v₀))).trans_eq h₀
  · intro p q
    have hi := hm (Set.mem_univ (u*p,v*q))
    have h₁ := hd.mul_le u.val u₀.val p.val 1
    have h₂ := hd.mul_le v.val v₀.val q.val 1
    rw [mul_one] at h₁ h₂
    change d (moves a.val b.val u.val v.val) x.val + w * (d u.val u₀.val + d v.val v₀.val) ≤
      d (moves a.val b.val (u.val*p.val) (v.val*q.val)) x.val +
      w * (d (u.val*p.val) u₀.val + d (v.val*q.val) v₀.val) at hi
    linarith [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hw]

end DependentRotations.Mixing.Two
