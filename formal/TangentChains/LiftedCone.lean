import TangentChains.RowDefect
import TangentChains.RowMix

/-! A compact normalized representation gives a closed pointed image
of the second-order cone lift, including the fiber at zero scale. -/

noncomputable section
namespace TangentChains.Marked

open scoped Classical

abbrev Space (n : ℕ) := ℝ × ℝ × Vec n

variable {n : ℕ}

def Fits (p : Space n) (b : Rows n) : Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ defect b ∧ p.2.1 ≤ p.1 * defect b ∧
    p.2.2 = p.2.1 • position b

def lifted (k : Fin n) : Set (Space n) := {p | ∃ b ∈ rows k, Fits p b}

theorem axis_mem (k : Fin n) {a : ℝ} (ha : 0 ≤ a) : (a,0,0) ∈ lifted k := by
  have h := marked_rows k
  refine ⟨_,h,ha,le_rfl,?_,?_,?_⟩
  · exact (marked_defect h position_marked).ge
  · exact mul_nonneg ha (marked_defect h position_marked).ge
  exact (zero_smul ℝ _).symm

theorem lifted_closed (k : Fin n) : IsClosed (lifted k) := by
  letI := isCompact_iff_compactSpace.mp (compact_rows k)
  let M := {q : Space n × ↥(rows k) | Fits q.1 q.2.val}
  have he : lifted k = Prod.fst '' M := by
    ext p
    constructor
    · rintro ⟨b,hb,h⟩
      exact ⟨(p,⟨b,hb⟩),h,rfl⟩
    rintro ⟨⟨p,⟨b,hb⟩⟩,h,rfl⟩
    exact ⟨b,hb,h⟩
  rw [he]
  apply isClosedMap_fst_of_compactSpace
  have hd : Continuous (fun q : Space n × ↥(rows k) => defect q.2.val) :=
    (defect_continuous n).comp (continuous_subtype_val.comp continuous_snd)
  have hp : Continuous (fun q : Space n × ↥(rows k) => position q.2.val) :=
    (position_continuous n).comp (continuous_subtype_val.comp continuous_snd)
  have ha : Continuous (fun q : Space n × ↥(rows k) => q.1.1) :=
    continuous_fst.comp continuous_fst
  have hs : Continuous (fun q : Space n × ↥(rows k) => q.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have hy : Continuous (fun q : Space n × ↥(rows k) => q.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  exact (isClosed_le continuous_const ha).inter ((isClosed_le continuous_const hs).inter
    ((isClosed_le continuous_const hd).inter ((isClosed_le hs (ha.mul hd)).inter
      (isClosed_eq hy (hs.smul hp)))))

theorem lifted_pointed {k : Fin n} {p : Space n} (hp : p ∈ lifted k)
    (hn : -p ∈ lifted k) : p = 0 := by
  obtain ⟨b,_,ha,hs,_,_,hy⟩ := hp
  obtain ⟨_,_,ha',hs',_⟩ := hn
  have h1 := le_antisymm (neg_nonneg.mp ha') ha
  have h2 := le_antisymm (neg_nonneg.mp hs') hs
  rw [h2,zero_smul] at hy
  exact Prod.ext h1 (Prod.ext h2 hy)

theorem lifted_scale {k : Fin n} {p : Space n} {c : ℝ}
    (hc : 0 ≤ c) (hp : p ∈ lifted k) : c • p ∈ lifted k := by
  obtain ⟨b,hb,ha,hs,hd,hu,hy⟩ := hp
  refine ⟨b,hb,mul_nonneg hc ha,mul_nonneg hc hs,hd,?_,?_⟩
  · change c * p.2.1 ≤ c * p.1 * defect b
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hu hc
  change c • p.2.2 = (c * p.2.1) • position b
  rw [hy,mul_smul]

end TangentChains.Marked
