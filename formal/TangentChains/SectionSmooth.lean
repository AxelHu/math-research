import TangentChains.SectionCone
import TangentChains.BallNormal
import TangentChains.RowChange

/-! Smoothness of the complementary section follows from its
last ball, also at the marked point. -/

noncomputable section
namespace TangentChains.Marked

variable {n : ℕ} {k : Fin n} {b : Rows n} {p : Section n} {F : Section n →ₗ[ℝ] ℝ}

theorem section_normal (hk : k.val + 1 = n) (hb : b ∈ rows k)
    (hf : F ∈ DualPos (unmarked n)) (he : F (1,position b) = 0) (hn : F ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ q : Section n,
      F q = r * (-pairing (b.1 k) (q.2 - q.1 • position b)) := by
  let H : Vec n × ℝ →ₗ[ℝ] ℝ := - F.comp
    ((LinearMap.inr ℝ ℝ (Vec n)).comp (LinearMap.fst ℝ (Vec n) ℝ))
  have hm (x : Vec n) (t : ℝ) (hx : sq x + t^2 ≤ 1) :
      H (x,t) ≤ H (b.1 k,0) := by
    let w := changeRow b k x t
    have hw : (1,position w) ∈ unmarked n :=
      ⟨zero_le_one,position w,position_mem (changeRow_mem hk hb hx),(one_smul ℝ _).symm⟩
    have hh := sub_nonneg.mpr (he.trans_le (hf _ hw))
    rw [← map_sub] at hh
    change 0 ≤ F (1-1,position w - position b) at hh
    rw [sub_self,show position w - position b = x - b.1 k from changeRow_position b k x t] at hh
    change -F (0,x) ≤ -F (0,b.1 k)
    rw [neg_le_neg_iff,← sub_nonneg,← map_sub]
    simpa using hh
  obtain ⟨r,hr,hh⟩ := ball_normal H (by simpa using (hb.1 k).1) hm
  have hq (q : Section n) :
      F q = r * (-pairing (b.1 k) (q.2 - q.1 • position b)) := by
    let x := q.2 - q.1 • position b
    have hu := hh x 0
    change -F (0,x) = r * (pairing (b.1 k) x + 0*0) at hu
    rw [zero_mul,add_zero] at hu
    have hv : q = ((0,x) : Section n) + q.1 • ((1,position b) : Section n) := by
      simp [x]
    conv_lhs => rw [hv,map_add,map_smul,he,smul_zero,add_zero]
    rw [mul_neg]
    exact neg_eq_iff_eq_neg.mp hu
  refine ⟨r,lt_of_le_of_ne hr ?_,hq⟩
  intro h0
  apply hn
  apply LinearMap.ext
  intro q
  rw [hq,← h0,zero_mul,LinearMap.zero_apply]

theorem section_smooth (hk : k.val + 1 = n) (hp : p ∈ unmarked n) (hn : p ≠ 0) :
    SmoothAt (unmarked n) p := by
  have hs : 0 < p.1 := lt_of_le_of_ne hp.1 fun h => hn (section_zero hp h.symm)
  obtain ⟨b,hb,_,he⟩ := (section_iff k p).mp hp
  have hq : p = p.1 • ((1,position b) : Section n) := by
    simpa using congrArg (fun y => (p.1,y)) he
  have hu (G : Section n →ₗ[ℝ] ℝ) (hg : G p = 0) : G (1,position b) = 0 := by
    rw [hq,map_smul,smul_eq_mul] at hg
    exact (mul_eq_zero.mp hg).resolve_left hs.ne'
  intro f hf g hg hf0 hg0 hf' hg'
  obtain ⟨r,hr,hr'⟩ := section_normal hk hb hf (hu f hf0) hf'
  obtain ⟨t,ht,ht'⟩ := section_normal hk hb hg (hu g hg0) hg'
  refine ⟨r/t,div_pos hr ht,?_⟩
  apply LinearMap.ext
  intro q
  rw [LinearMap.smul_apply,smul_eq_mul,hr',ht',← mul_assoc,div_mul_cancel₀ _ ht.ne']

end TangentChains.Marked
