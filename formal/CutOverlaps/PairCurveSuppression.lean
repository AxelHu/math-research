import CutOverlaps.PairCurveRoom
import CutOverlaps.HistoryComplexCrowding
import CutOverlaps.GrowthLetters

/-! Product crowding yields the complex history estimate unless
the generators already have rational descriptions on the core. -/

noncomputable section
open Set Metric Filter Topology Function HolomorphicOverlaps AnalyticOverlaps.Field
namespace CutOverlaps.Curve.Model

variable {A : Type*} {Ω U V W K : Set ℂ} {f : A → ℂ → ℂ} (m : Model Ω f)

theorem fast (near : Neighborhood W U f) (sub : K ⊆ U)
    {p q : ℕ → List A} {D : ℝ} {e : ℕ → ℝ} (h : FastOn f p q K D e) :
    FastOn (reindex U id f) p q K D e := by
  refine ⟨h.length,h.constant,?_,?_,h.logarithm⟩
  · filter_upwards [h.distinct] with j hj same
    apply hj
    intro z hz
    rw [←id_word near _ (sub hz),←id_word near _ (sub hz)]
    exact same hz
  filter_upwards [h.bound] with j hj z hz
  rw [id_word near _ (sub hz),id_word near _ (sub hz)]
  exact hj z hz

open Polynomial in
theorem quotients (op : IsOpen U) (sub : K ⊆ U)
    (proj : ∀ i, ProjectiveOn U (reindex U id f i)) : Growth.Quotients f K := by
  intro i
  obtain ⟨a,b,c,d,_,eq⟩ := proj i
  refine ⟨C (a:ℂ)*X+C (b:ℂ),C (c:ℂ)*X+C (d:ℂ),?_⟩
  intro z hz
  have result := eq z (sub hz)
  rw [id_letter op _ (sub hz)] at result
  simpa only [eval_add,eval_mul,eval_C,eval_X] using result

include m in
theorem suppression [Finite A] [Nonempty A]
    (near : Neighborhood W U f) (conn : IsPreconnected W)
    (compact : IsCompact V) (sub : U ⊆ V) (inside : V ⊆ Ω)
    (zero : 0 ∈ interior K) (eye : K ⊆ W)
    (inv : ∀ i, MapsTo (f i) K K) (crowd : Products.Crowding f K)
    (nonrational : ¬ Growth.Quotients f K) : HolomorphicOverlaps.History.Suppression W U f := by
  have zeroW := eye (interior_subset zero)
  have small := eye.trans near.sub
  have bounded := compact.isBounded.subset (small.trans sub)
  obtain ⟨p,q,quick⟩ := fast_of_no_lower bounded inv
    (History.no_lower_complex ⟨_,interior_subset zero⟩ crowd)
  obtain ⟨t⟩ := m.padding near (near.sub zeroW) compact sub inside
  have stay (i : A) : MapsTo (reindex U id f i) K K := by
    intro z hz
    rw [id_letter near.outer _ (small hz)]
    exact inv i hz
  have all := (t.alternative (fast near small quick) (stay _) zero small).resolve_left
    (fun proj => nonrational (quotients near.outer small proj))
  refine History.polynomial_suppression m.ref near conn (identity_chart near.outer)
    ⟨_,zeroW,rfl⟩ ?_
  rw [image_id]
  exact all

end CutOverlaps.Curve.Model