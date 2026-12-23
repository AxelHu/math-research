import CutOverlaps.SevenDigits

noncomputable section
open Set Filter Topology MeasureTheory RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.Seven
open History.Sets

def carpet := {z : ℂ | z.re ∈ unitInterval ∧ z.im ∈ cantorSet}

theorem compact_carpet : IsCompact carpet := by
  have h : carpet = (fun p : ℝ × ℝ => (⟨p.1,p.2⟩ : ℂ)) '' (unitInterval ×ˢ cantorSet) := by
    ext z
    exact ⟨fun hz => ⟨(z.re,z.im),hz,rfl⟩,by rintro ⟨p,hp,rfl⟩; exact hp⟩
  rw [h]
  apply (isCompact_Icc.prod isCompact_cantorSet).image
  have e : (fun p : ℝ × ℝ => (⟨p.1,p.2⟩ : ℂ)) =
      fun p => (p.1:ℂ) + (p.2:ℂ) * Complex.I := by
    funext p
    apply Complex.ext <;> simp
  rw [e]
  fun_prop

theorem origin : (0:ℂ) ∈ carpet := ⟨⟨le_rfl,zero_le_one⟩,zero_mem_cantorSet⟩

theorem into (i : Letters) : MapsTo (f i) carpet carpet := by
  intro z hz
  obtain ⟨a,b⟩ := left i
  obtain ⟨u,v⟩ := hz.1
  constructor
  · rw [(components i z).1]
    exact ⟨by linarith only [a,u],by linarith only [b,v]⟩
  rw [(components i z).2,cantorSet_eq_union_halves]
  rcases right i with h|h
  · exact Or.inl ⟨z.im,hz.2,by rw [h,add_zero]⟩
  exact Or.inr ⟨z.im,hz.2,by rw [h,add_comm]⟩

theorem third {r : ℝ} (h : r ∈ unitInterval) :
    ∃ j : Fin 3, 3*r-j.val ∈ unitInterval := by
  rcases h with ⟨a,b⟩
  by_cases small : 3*r ≤ 1
  · exact ⟨0,by change 3*r-((0:ℕ):ℝ) ∈ unitInterval; simp; constructor <;> linarith⟩
  by_cases mid : 3*r ≤ 2
  · exact ⟨1,by change 3*r-((1:ℕ):ℝ) ∈ unitInterval; simp; constructor <;> linarith⟩
  exact ⟨2,by change 3*r-((2:ℕ):ℝ) ∈ unitInterval; simp; constructor <;> linarith⟩

theorem halves {r : ℝ} (h : r ∈ cantorSet) :
    ∃ b : Fin 2, 3*r-2*b.val ∈ cantorSet := by
  rw [cantorSet_eq_union_halves] at h
  rcases h with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
  · refine ⟨0,?_⟩
    convert ht using 1
    norm_num
    ring
  refine ⟨1,?_⟩
  convert ht using 1
  norm_num
  ring

theorem covers {z : ℂ} (h : z ∈ carpet) : ∃ i, ∃ u ∈ carpet, six i u = z := by
  obtain ⟨j,hj⟩ := third h.1
  obtain ⟨b,hb⟩ := halves h.2
  let u : ℂ := ⟨3*z.re-j.val,3*z.im-2*b.val⟩
  refine ⟨(j,b),u,⟨hj,hb⟩,?_⟩
  apply Complex.ext
  · rw [six,(components _ _).1,rect]
    simp only [u]
    ring
  rw [six,(components _ _).2,rect]
  simp only [u]
  ring

end CutOverlaps.Seven
