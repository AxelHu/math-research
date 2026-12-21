import CutOverlaps.SignalPacking

/-! Short lists for the good branch and the charge for spelling
out every other word. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CutOverlaps.Signal.Packing
open Cells Decision

variable {Ω M : Type*} [MeasurableSpace Ω] [MetricSpace M] {μ : Measure Ω}
    {X R : Cells Ω} {F : Ω → M} {r ε : ℝ}
    (q : Packing μ R F r ε) (h : X.refines R) (known : Knows X F)

theorem short (x : Ω) :
    ∃ t : Finset (Set Ω), t.card ≤ ⌊1/ε⌋₊ ∧
      ∀ y ∈ R.atPoint x, y ∉ light μ R F r ε → (q.report h known).atPoint y ∈ t := by
  let row := fun z : M => R.atPoint x ∩ {w | q.tag X w = Sum.inr z}
  refine ⟨(q.sites (R.atPoint x)).image row,Finset.card_image_le.trans (q.size _),?_⟩
  intro y same good
  have mem : q.key y ∈ q.sites (R.atPoint x) := by
    rw [←R.stable same]
    exact (center_spec (q.hit y good)).1
  refine Finset.mem_image.mpr ⟨q.key y,mem,?_⟩
  change row (q.key y) = R.atPoint y ∩ {w | q.tag X w = q.tag X y}
  rw [R.stable same,show q.tag X y = Sum.inr (q.key y) from if_neg good]

variable [IsProbabilityMeasure μ] [Nonempty Ω]

theorem price (positive : 0 < ⌊1/ε⌋₊) {m : ℕ} (pm : 0 < m)
    (full : Lists X R m) :
    entropy μ univ (q.report h known) R ≤ 1 + bits (1/⌊1/ε⌋₊) +
      μ.real (light μ R F r ε) * bits (1/m) := by
  let D := light μ R F r ε
  let Y := q.report h known
  have mD : MeasurableSet D := (light_stable h known).measurable
  have entire : Lists Y R m := by
    intro x
    obtain ⟨t,count,all⟩ := full x
    let f (U : Set Ω) := if h : U.Nonempty then Y.atPoint h.choose else ∅
    refine ⟨t.image f,Finset.card_image_le.trans count,?_⟩
    intro y hy
    refine Finset.mem_image.mpr ⟨_,all _ hy,?_⟩
    have live : (X.atPoint y).Nonempty := ⟨y,X.mem y⟩
    rw [show f (X.atPoint y) = Y.atPoint live.choose from dif_pos live]
    exact Y.stable ((q.between h known).1 y live.choose_spec)
  have bad := entire.price μ pm mD
  let B := flag D mD
  have good : entropy μ Dᶜ Y (R.pair B) ≤ μ.real Dᶜ * bits (1/⌊1/ε⌋₊) := by
    apply price_on μ mD.compl positive
    intro x hx
    obtain ⟨t,count,all⟩ := q.short h known x
    refine ⟨t,count,fun y hy => all y hy.1 ?_⟩
    have out : x ∉ D := hx
    simpa [B,flag,out] using hy.2
  have one := binary_bound μ B R (flag_size mD)
  rw [probReal_univ] at one
  have bound := Cells.gain μ MeasurableSet.univ Y R B (R.pair Y) (fst _ _) (snd _ _)
  have split := flag_on μ MeasurableSet.univ mD Y R
  rw [univ_inter,univ_inter] at split
  have same : entropy μ Dᶜ Y (R.pair B) = entropy μ Dᶜ Y R := by
    unfold entropy
    refine setIntegral_congr_fun mD.compl fun x hx => ?_
    have out : x ∉ D := hx
    have eq : Dᶜ ∩ (R.pair B).atPoint x = Dᶜ ∩ R.atPoint x := by
      change Dᶜ ∩ (R.atPoint x ∩ (flag D mD).atPoint x) = _
      rw [show (flag D mD).atPoint x = Dᶜ from if_neg out]
      tauto_set
    change bits (μ.real (Dᶜ ∩ ((R.pair B).atPoint x ∩ Y.atPoint x))) -
        bits (μ.real (Dᶜ ∩ (R.pair B).atPoint x)) =
      bits (μ.real (Dᶜ ∩ (R.atPoint x ∩ Y.atPoint x))) - bits (μ.real (Dᶜ ∩ R.atPoint x))
    rw [←inter_assoc,eq,inter_assoc]
  have free := entropy_nonneg μ MeasurableSet.univ B (R.pair Y)
  have mass := mul_le_of_le_one_left (Grid.list_price_nonneg positive)
    ((measureReal_mono (μ := μ) (subset_univ Dᶜ)).trans_eq probReal_univ)
  linarith only [bad,good,same,mass,split,one,bound,free]

end CutOverlaps.Signal.Packing
