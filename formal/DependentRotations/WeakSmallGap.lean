import DependentRotations.WeakPrecision

/-!
# A smallest displacement outside an open subgroup

If the identity component is not open, arbitrarily small positive
displacements stay separated from every power of any smaller element.
-/

noncomputable section
namespace DependentRotations.Mixing
open Set Topology

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] {d : K → K → ℝ}

theorem open_subgroup_excludes {x : K} (hx : x ∉ connectedComponent (1 : K)) :
    ∃ U : OpenSubgroup K, x ∉ U := by
  rw [connectedComponent_eq_iInter_isClopen,mem_iInter] at hx
  obtain ⟨s,hs⟩ := not_forall.mp hx
  obtain ⟨U,hU⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one
    s.property.1 s.property.2
  exact ⟨U,fun h => hs (hU h)⟩

theorem small_separated_of_not_open (hd : BracketDistance d) (hc : Continuous fun x => d x 1)
    (hk : ∀ x, d x 1 = 0 → x ∈ connectedComponent (1 : K))
    (ho : ¬IsOpen (connectedComponent (1 : K))) {r : ℝ} (hr : 0 < r) :
    ∃ x : K, 0 < d x 1 ∧ d x 1 < r ∧
      ∀ y, d y 1 < d x 1 → ∀ k : ℕ, d x 1 ≤ d x (y^k) := by
  have he : ∃ z : K, d z 1 < r ∧ z ∉ connectedComponent (1 : K) := by
    by_contra! h
    apply ho
    apply (Subgroup.connectedComponentOfOne K).isOpen_of_mem_nhds (g := 1)
    have hm : (1 : K) ∈ {z | d z 1 < r} := (hd.diag 1).trans_lt hr
    exact Filter.mem_of_superset ((isOpen_lt hc continuous_const).mem_nhds hm)
      (fun z hz => h z hz)
  obtain ⟨z,hz,hz'⟩ := he
  obtain ⟨U,hU⟩ := open_subgroup_excludes hz'
  obtain ⟨x,hx,hmin⟩ := U.isOpen.isClosed_compl.isCompact.exists_isMinOn
    ⟨z,hU⟩ hc.continuousOn
  have hp : 0 < d x 1 := (hd.nonneg _ _).lt_of_ne (fun heq =>
    hx (U.isClopen.connectedComponent_subset (U.one_mem) (hk x heq.symm)))
  refine ⟨x,hp,lt_of_le_of_lt (hmin hU) hz,fun y hy k => ?_⟩
  have hm : y ∈ U := by
    by_contra h
    exact hy.not_ge (hmin h)
  have hn : x * (y^k)⁻¹ ∉ U := by
    intro h
    exact hx (by simpa using U.mul_mem h (U.pow_mem hm k))
  rw [← hd.right (y^k)⁻¹ x (y^k),mul_inv_cancel]
  exact hmin hn

end DependentRotations.Mixing
