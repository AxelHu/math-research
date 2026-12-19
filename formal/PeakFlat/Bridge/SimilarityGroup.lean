import PeakFlat.Bridge.PositiveQuotients
import PeakFlat.ClockFrequencyOrbit
import PeakFlat.ScaledSimilarityClosure

/-! Build a faithful representation and a scale character from a finite
alphabet of strictly positive similarity ratios. -/

noncomputable section
namespace PeakBridge
open PeakFlat.ScaledSimilarityClosure PeakFlat.ClockFrequencyOrbit

variable {I G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem similarity_unit {A : V →L[ℝ] V} {r : ℝ} (hr : 0 < r) (h : adjointRatio A r) :
    IsUnit A := by
  have hinj : Function.Injective A.adjoint := by
    intro x y he
    have hs : ‖A.adjoint (x-y)‖ = 0 := by rw [map_sub,he,sub_self,norm_zero]
    rw [h] at hs
    exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left hr.ne'))
  have hsurj := LinearMap.injective_iff_surjective (f:=A.adjoint.toLinearMap) |>.mp hinj
  rw [← isUnit_star,ContinuousLinearMap.star_eq_adjoint]
  exact ⟨(ContinuousLinearEquiv.ofBijective A.adjoint
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)).toUnit,rfl⟩

variable [Nontrivial V]

omit [FiniteDimensional ℝ V] in
theorem ratio_unique [CompleteSpace V] {A : V →L[ℝ] V} {s t : ℝ}
    (hs : adjointRatio A s) (ht : adjointRatio A t) : s=t := by
  obtain ⟨x,hx⟩ := exists_ne (0:V)
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) ((hs x).symm.trans (ht x))

omit [Nontrivial V] [FiniteDimensional ℝ V] in
theorem ratio_one [CompleteSpace V] : adjointRatio (1 : V →L[ℝ] V) 1 := by
  intro v
  rw [ContinuousLinearMap.one_def,ContinuousLinearMap.adjoint_id,one_mul]
  rfl

omit [FiniteDimensional ℝ V] in
theorem scale_character [CompleteSpace V]
    (rep : G →* (V →L[ℝ] V)) (g : I → G) (hG : Subgroup.closure (Set.range g)=⊤)
    (r : I → ℝ) (hr : ∀ i, 0 < r i) (hRatio : ∀ i, adjointRatio (rep (g i)) (r i)) :
    ∃ s : G →* ℝ, (∀ a, 0 < s a) ∧ (∀ a, adjointRatio (rep a) (s a)) ∧
      ∀ i, s (g i)=r i := by
  have hx (a : G) : ∃ c : ℝ, 0 < c ∧ adjointRatio (rep a) c := by
    have ha : a ∈ Subgroup.closure (Set.range g) := by rw [hG]; exact Subgroup.mem_top _
    induction ha using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      exact ⟨_,hr i,hRatio i⟩
    | one => exact ⟨1,one_pos,by rw [map_one]; exact ratio_one⟩
    | mul a b _ _ ha hb =>
      obtain ⟨r,hr,ha⟩ := ha
      obtain ⟨s,hs,hb⟩ := hb
      exact ⟨s*r,mul_pos hs hr,by rw [map_mul]; exact adjointRatio_comp ha hb⟩
    | inv a _ ha =>
      obtain ⟨r,hr,ha⟩ := ha
      exact ⟨_,inv_pos.mpr hr,inverse_shift_norm rep a hr ha⟩
  choose s hs hR using hx
  let u : G →* ℝ := {
    toFun := s
    map_one' := ratio_unique (hR 1) (by rw [map_one]; exact ratio_one)
    map_mul' := fun a b => ratio_unique (hR (a*b)) (by
      rw [map_mul,mul_comm (s a)]
      exact adjointRatio_comp (hR a) (hR b))
  }
  exact ⟨u,hs,hR,fun i => ratio_unique (hR _) (hRatio i)⟩

theorem similarity_group (A : I → V →L[ℝ] V) (r : I → ℝ)
    (hr : ∀ i, 0 < r i) (hR : ∀ i, adjointRatio (A i) (r i)) :
    ∃ H : Subgroup (V →L[ℝ] V)ˣ, ∃ g : I → H, ∃ S : ScaledAction H V,
      Subgroup.closure (Set.range g)=⊤ ∧ Function.Injective S.rep ∧
      (∀ i, S.rep (g i) = A i) ∧ (∀ i, S.scale (g i) = r i) ∧
      ∀ a, adjointRatio (S.rep a) (S.scale a) := by
  let f := fun i => (similarity_unit (hr i) (hR i)).unit
  let H := Subgroup.closure (Set.range f)
  let g : I → H := fun i => ⟨f i,Subgroup.subset_closure ⟨i,rfl⟩⟩
  let rep := (Units.coeHom _).comp H.subtype
  have hRep : ∀ i, rep (g i) = A i := fun i => rfl
  have hgen : Subgroup.closure (Set.range g)=⊤ := by
    apply Subgroup.map_injective H.subtype_injective
    have he : H.subtype '' Set.range g = Set.range f := by
      ext x
      constructor
      · rintro ⟨y,⟨i,rfl⟩,rfl⟩
        exact ⟨i,rfl⟩
      · rintro ⟨i,rfl⟩
        exact ⟨_,⟨i,rfl⟩,rfl⟩
    rw [MonoidHom.map_closure,he,← MonoidHom.range_eq_map,Subgroup.range_subtype]
  obtain ⟨s,hs,hb,he⟩ := scale_character rep g hgen r hr (by intro i; rw [hRep]; exact hR i)
  have hbound (a : H) : ‖rep a‖ ≤ s a := by
    rw [← ContinuousLinearMap.adjoint.norm_map (rep a)]
    exact (rep a).adjoint.opNorm_le_bound (hs a).le (fun x => (hb a x).le)
  exact ⟨H,g,⟨rep,s,hs,hbound⟩,hgen,Units.val_injective.comp H.subtype_injective,hRep,he,hb⟩

end PeakBridge
