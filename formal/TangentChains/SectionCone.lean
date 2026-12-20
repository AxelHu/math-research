import TangentChains.LiftExample
import TangentChains.Inward

/-! The unpunctured complementary cone has a compact normalized
base. It includes the missing ray, as required for the reduction. -/

noncomputable section
namespace TangentChains.Marked

open scoped Classical

abbrev Section (n : ℕ) := ℝ × Vec n

def unmarked (n : ℕ) : Set (Section n) :=
  {p | 0 ≤ p.1 ∧ ∃ y ∈ body n, p.2 = p.1 • y}

variable {n : ℕ} {p q : Section n} {k : Fin n}

theorem position_surj (k : Fin n) {y : Vec n} (hy : y ∈ body n) :
    ∃ b ∈ rows k, position b = y := by
  obtain ⟨z,hz,he⟩ := hy
  exact ⟨(z,0),⟨hz,by simpa using (hz k).1⟩,(funext he).symm⟩

theorem section_iff (k : Fin n) (p : Section n) :
    p ∈ unmarked n ↔ ∃ b ∈ rows k, 0 ≤ p.1 ∧ p.2 = p.1 • position b := by
  constructor
  · rintro ⟨hs,y,hy,he⟩
    obtain ⟨b,hb,rfl⟩ := position_surj k hy
    exact ⟨b,hb,hs,he⟩
  rintro ⟨b,hb,hs,he⟩
  exact ⟨hs,_,position_mem hb,he⟩

theorem section_zero (hp : p ∈ unmarked n) (hz : p.1 = 0) : p = 0 := by
  obtain ⟨_,_,_,he⟩ := hp
  rw [hz,zero_smul] at he
  exact Prod.ext hz he

theorem section_closed (k : Fin n) : IsClosed (unmarked n) := by
  letI := isCompact_iff_compactSpace.mp (compact_rows k)
  let M := {q : Section n × ↥(rows k) | 0 ≤ q.1.1 ∧ q.1.2 = q.1.1 • position q.2.val}
  have he : unmarked n = Prod.fst '' M := by
    ext p
    rw [section_iff k]
    constructor
    · rintro ⟨b,hb,hs,h⟩
      exact ⟨(p,⟨b,hb⟩),⟨hs,h⟩,rfl⟩
    rintro ⟨⟨p,⟨b,hb⟩⟩,h,rfl⟩
    exact ⟨b,hb,h⟩
  rw [he]
  apply isClosedMap_fst_of_compactSpace
  have hs : Continuous (fun q : Section n × ↥(rows k) => q.1.1) :=
    continuous_fst.comp continuous_fst
  have hy : Continuous (fun q : Section n × ↥(rows k) => q.1.2) :=
    continuous_snd.comp continuous_fst
  have hp : Continuous (fun q : Section n × ↥(rows k) => position q.2.val) :=
    (position_continuous n).comp (continuous_subtype_val.comp continuous_snd)
  exact (isClosed_le continuous_const hs).inter (isClosed_eq hy (hs.smul hp))

theorem section_add (k : Fin n) (hp : p ∈ unmarked n) (hq : q ∈ unmarked n) :
    p + q ∈ unmarked n := by
  rcases hp.1.eq_or_lt with hs|hs
  · rwa [section_zero hp hs.symm,zero_add]
  obtain ⟨x,hx,_,hy⟩ := (section_iff k p).mp hp
  obtain ⟨w,hw,ht,hz⟩ := (section_iff k q).mp hq
  let d := p.1+q.1
  have hd : 0 < d := add_pos_of_pos_of_nonneg hs ht
  have hm : p.1/d + q.1/d = 1 := by rw [← add_div,div_self hd.ne']
  refine (section_iff k _).mpr ⟨_,rows_convex k hx hw
    (div_nonneg hs.le hd.le) (div_nonneg ht hd.le) hm,hd.le,?_⟩
  rw [position_mix hm]
  change p.2+q.2 = d • _
  rw [smul_add,← mul_smul,← mul_smul,mul_div_cancel₀ _ hd.ne',mul_div_cancel₀ _ hd.ne',hy,hz]

theorem section_cone (k : Fin n) : ConeHyp (unmarked n) where
  zero := ⟨le_rfl,mark,mark_mem,(zero_smul ℝ _).symm⟩
  add := fun ⦃_ _⦄ hp hq => section_add k hp hq
  scale := by
    rintro s q hs ⟨hq,y,hy,he⟩
    refine ⟨mul_nonneg hs hq,y,hy,?_⟩
    change s • q.2 = (s * q.1) • y
    rw [he,mul_smul]
  closed := section_closed k
  pointed := fun ⦃_⦄ hp hn => section_zero hp (le_antisymm (neg_nonneg.mp hn.1) hp.1)

end TangentChains.Marked
