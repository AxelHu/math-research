import GaussianPins.OnePin.Uniform

/-! Dichotomy for interior, with uniform lower bounds on interval
lengths on the positive side. -/
noncomputable section
namespace OnePin
open MeasureTheory Measure GaussianPins Metric Set
open scoped ENNReal

def Width (A : Set ℂ) (v : Circle) (c : ℝ) : Prop :=
  ∃ x y : ℝ, c≤y-x ∧ Icc x y ⊆ shadow A v

def FullInterval (A : Set ℂ) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ v : Circle, Width A v c

lemma interval_patch {A : Set ℂ} (hc : IsCompact A) (hp : ¬(emptySet A).Nonempty) :
    ∃ (c : ℝ) (V : Set Circle), IsOpen V ∧ V.Nonempty ∧ 0<c ∧ ∀ v∈V, Width A v c := by
  let U (q : Endpoints) := {v : Circle | ¬Icc (q.val.1:ℝ) (q.val.2:ℝ) ⊆ shadow A v}
  have he : ¬(⋂ q, U q).Nonempty := by
    rintro ⟨v,hv⟩
    apply hp
    refine ⟨v,?_⟩
    rintro ⟨a,b,hab,hi⟩
    obtain ⟨x,hx,hxb⟩ := exists_rat_btwn hab
    obtain ⟨y,hy,hyb⟩ := exists_rat_btwn hxb
    let q : Endpoints := ⟨(x,y),by change x<y; exact_mod_cast hy⟩
    exact mem_iInter.mp hv q ((Icc_subset_Icc hx.le hyb.le).trans hi)
  obtain ⟨q,V,ho,hv,h⟩ := open_patch (U:=U) (fun _ => interval_locus hc _) he
  have hh : (q.val.1:ℝ)<q.val.2 := by exact_mod_cast q.2
  exact ⟨_,V,ho,hv,sub_pos.mpr hh,fun v hm => ⟨_,_,le_rfl,not_not.mp (h v hm)⟩⟩

variable {m : ℕ} [NeZero m] (S : System m)

lemma lower_width (v : Circle) (a : ℝ) (ha : Width S.attractor (v*S.unit⁻¹) a) :
    Width S.attractor v (S.N⁻¹*a) := by
  obtain ⟨x,y,hxy,he⟩ := ha
  have hr := inv_pos.mpr S.pos
  refine ⟨_,_,?_,image_interval hr _ (one_branch S v 0) he⟩
  rw [add_sub_add_right_eq_sub,←mul_sub]
  exact mul_le_mul_of_nonneg_left hxy hr.le

theorem interval_dichotomy (hu : Rotates S.unit⁻¹) :
    (IsGδ (emptySet S.attractor) ∧ Dense (emptySet S.attractor)) ∨ FullInterval S.attractor := by
  by_cases h : (emptySet S.attractor).Nonempty
  · exact .inl ⟨empty_gdelta S.compact,dense_step hu (fun _ => empty_step S) h⟩
  obtain ⟨c,V,ho,hv,hc,hp⟩ := interval_patch S.compact h
  have hm (v : Circle) (a b : ℝ) (h : a≤b) (hw : Width S.attractor v b) :
      Width S.attractor v a := by
    obtain ⟨x,y,hb,he⟩ := hw
    exact ⟨x,y,h.trans hb,he⟩
  exact .inr (propagate hu (inv_pos.mpr S.pos) S.small.le hm (lower_width S) ho hv hc hp)

lemma positive_interval {E : Set ℝ} (h : HasInterval E) : 0<volume E := by
  obtain ⟨x,y,hxy,he⟩ := h
  exact lt_of_lt_of_le (by rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy))
    (measure_mono he)

lemma FullInterval.has {A : Set ℂ} (h : FullInterval A) (v : Circle) :
    HasInterval (shadow A v) := by
  obtain ⟨c,hc,w⟩ := h
  obtain ⟨x,y,hw,he⟩ := w v
  exact ⟨x,y,sub_pos.mp (hc.trans_le hw),he⟩

end OnePin
