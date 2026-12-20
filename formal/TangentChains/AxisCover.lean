import TangentChains.AxisImages
import TangentChains.SectionSmooth

/-! With fewer than n forms the missing direction does not
obstruct passage of the cover to the whole complementary cone. -/

noncomputable section
namespace TangentChains.Marked

variable {n : ℕ} {k : Fin n} {ι : Type*} {F : ι → Space n →ₗ[ℝ] ℝ}
    {h : Space n →ₗ[ℝ] ℝ}

theorem vanish_real (hh : h ∈ DualPos (lifted k)) (hz : h (axis n) = 0)
    (hf : ∀ i, F i (axis n) = 0) (hy : PositiveCover (lifted k) F h)
    (p : Space n) (hp : p ∈ realizable k) (hn : ∀ i, F i p ≤ 0) : h p = 0 := by
  obtain ⟨q,hq,t,rfl⟩ := hp
  rw [map_add,map_smul,hz,smul_zero,add_zero]
  exact hy.vanish hh hq fun i => by simpa [hf i] using hn i

theorem section_cover [Fintype ι] (hc : Fintype.card ι < n)
    (hh : h ∈ DualPos (lifted k)) (hz : h (axis n) = 0)
    (hf : ∀ i, F i (axis n) = 0) (hy : PositiveCover (lifted k) F h) :
    PositiveCover (unmarked n) (fun i => sectionForm (F i)) (sectionForm h) := by
  rintro p ⟨hs,y,hb,he⟩ hu
  have hp : p = p.1 • ((1,y) : Section n) := by
    simpa using congrArg (fun z => (p.1,z)) he
  have hpos : 0 < p.1 := by
    refine lt_of_le_of_ne hs fun h0 => ?_
    rw [hp,← h0,zero_smul,map_zero] at hu
    exact hu.false
  rw [hp,map_smul,smul_eq_mul] at hu
  have ht : 0 < h (0,1,y) := pos_of_mul_pos_right hu hs
  have ha : ∃ i, 0 < F i (0,1,y) := by
    by_contra! hn
    have hv := vanish_real hh hz hf hy
    by_cases heq : y = mark
    · subst y
      exact hc.not_ge (actual_rank k 0 F hv hn ht.ne')
    exact ht.ne' (hv _ ((realized_section k 0 y).mpr ⟨hb,heq⟩) hn)
  obtain ⟨i,hi⟩ := ha
  refine ⟨i,?_⟩
  rw [hp,map_smul,smul_eq_mul]
  exact mul_pos hpos hi

theorem axis_margin [Fintype ι] (hc : Fintype.card ι < n) (hk : k.val + 1 = n)
    (hh : h ∈ DualPos (lifted k)) (hf : ∀ i, F i (axis n) ≤ 0)
    (hy : PositiveCover (lifted k) F h) : Margin (lifted k) F h := by
  have ha : axis n ∈ lifted k := axis_mem k zero_le_one
  have hz := hy.vanish hh ha hf
  have hy' := hy.to_active (cone_hyp k) ha hf hz
  have hw := section_cover hc hh hz (active_zero F (axis n)) hy'
  obtain ⟨C,hC,hm⟩ := (section_cone k).margin_regular (fun _ => section_smooth hk)
    (section_positive hh hz) hw
  refine ⟨C,hC,?_⟩
  intro p hp hpos
  obtain ⟨i,hi⟩ := hm p.2 (cone_projects hp) ((section_eval hz p).symm ▸ hpos)
  rw [section_eval hz p,section_eval (active_zero F (axis n) i) p] at hi
  have he := active_positive (pos_of_mul_pos_right (hpos.trans_le hi) hC.le)
  rw [he] at hi
  exact ⟨i,hi⟩

end TangentChains.Marked
