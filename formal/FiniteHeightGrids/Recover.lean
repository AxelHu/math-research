import FiniteHeightGrids.Trim

/-!
The set of unpowered objective values with normalized assignment cost
bounded by one. Every positive objective in the compact body is realized
by a finite model obeying the given budgets.
-/

noncomputable section
namespace FiniteHeightGrids
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {m : I → ℕ} {p q : ℝ} {w : I → ℝ}

def values (p q : ℝ) (w : I → ℝ) (m : I → ℕ) : Set ℝ :=
  {x | ∃ R : Type, ∃ _ : Fintype R, ∃ _ : Nonempty R,
    ∃ (μ : R → ℝ) (h : R → I → ℝ) (A : I → Finset ℝ),
    Valid μ h A ∧ (∀ i, (A i).card ≤ m i) ∧ bounded q 1 (effective μ h) ∧
    objective p w (effective μ h) = x}

theorem recover [Nonempty I] (hp : 1 < p) {a : Pattern m → I → ℝ}
    (ha : a ∈ body q (locate m)) (ho : 0 < objective p w a) :
    objective p w a ∈ values p q w m := by
  have hn : ∀ r i, 0 ≤ a r i := ha.1.1.1
  obtain ⟨μ,v,hμ,hv,hf⟩ := factors_positive ha.1.2
  let A (i : I) := Finset.univ.image (fun k : Fin (m i) => v ⟨i,k⟩)
  let ν (r : Subtype (live a)) := μ r.val
  let g (r : Subtype (live a)) (i : I) :=
    if 0 < a r.val i then v (locate m r.val i) else 0
  have he : effective ν g = trim a := by
    ext r i
    simp only [effective,ν,g,trim]
    split
    · rename_i hi
      exact (hf _ _ hi).symm
    · rename_i hi
      rw [mul_zero]
      exact le_antisymm (hn _ _) (le_of_not_gt hi)
  have hg : Valid ν g A := by
    refine ⟨fun r => hμ r.val,?_,?_,?_⟩
    · intro r i
      unfold g
      split
      · exact (hv _).le
      · exact le_rfl
    · intro r
      obtain ⟨i,hi⟩ := r.property
      exact ⟨i,by unfold g; rw [if_pos hi]; exact hv _⟩
    · intro r i
      unfold g
      split
      · exact Or.inr (Finset.mem_image.mpr ⟨(r.val i).2,Finset.mem_univ _,rfl⟩)
      · exact Or.inl rfl
  have hA (i : I) : (A i).card ≤ m i :=
    Finset.card_image_le.trans (by rw [Finset.card_univ,Fintype.card_fin])
  refine ⟨Subtype (live a),inferInstance,trim_nonempty hp hn ho,ν,g,A,hg,hA,?_⟩
  rw [he]
  exact ⟨trim_bound hn ha.2,trim_objective hp hn w⟩

theorem baseline [Nonempty I] (hq : 1 < q) (hw : ∀ i, 0 < w i)
    (hm : ∀ i, 0 < m i) (p : ℝ) :
    ∃ x ∈ values p q w m, 0 < x := by
  let μ : Unit → ℝ := fun _ => 1
  let h : Unit → I → ℝ := fun _ _ => 1
  let A : I → Finset ℝ := fun _ => {1}
  have ha : Valid μ h A :=
    ⟨fun _ => zero_lt_one,fun _ _ => zero_le_one,
      fun _ => ⟨Classical.arbitrary I,zero_lt_one⟩,fun _ _ => Or.inr (by simp [A,h])⟩
  have hc : bounded q 1 (effective μ h) := by
    intro s
    unfold expense moment
    rw [Finset.sum_eq_single (s ())]
    · simp [assign,take,effective,μ,h]
    · intro i _ hi
      simp [assign,take,Ne.symm hi,Real.zero_rpow (zero_lt_one.trans hq).ne']
    · simp
  have hA (i : I) : (A i).card ≤ m i := by simpa [A] using hm i
  refine ⟨objective p w (effective μ h),⟨Unit,inferInstance,inferInstance,μ,h,A,ha,hA,hc,rfl⟩,
    ?_⟩
  simpa only [objective,Fintype.sum_unique] using root_pos hw (ha.eff ()) (ha.eff_live ()) p

theorem values_compress (hp : 1 < p) (hq : 1 < q) (hw : ∀ i, 0 < w i)
    (hm : ∀ i, 0 < m i) {x : ℝ} (hx : x ∈ values p q w m) :
    ∃ a ∈ body q (locate m), objective p w a = x := by
  obtain ⟨R,fR,_,μ,h,A,ha,hA,hc,rfl⟩ := hx
  exact compress hp hq hw ha hm hA hc

end FiniteHeightGrids
