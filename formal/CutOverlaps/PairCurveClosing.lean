import CutOverlaps.PairCurveSuppression
import CutOverlaps.HistoryComplexPad
import CutOverlaps.GrowthFormula

/-! The first-return criterion for the curve case. Observe
product crowding on the whole compact complex core. This
is compatible with reading a one-dimensional derivative
and with the possibly disconnected real support. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Curve.Model
open Components Geometric Angles

variable {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    {Ω K : Set ℂ} {f : A → ℂ → ℂ} (m : Model Ω f)
    (r : Realized f K Unit) (core : r.core = K) (outer : r.outer ⊆ Ω)
    (conn : IsPreconnected K) (zero : (0:ℂ) ∈ interior K)

include m core outer conn zero

theorem closing (nonrational : ¬ Growth.Quotients f K) : r.Closing := by
  intro crowd
  have inter : (interior r.core).Nonempty := by rw [core]; exact ⟨_,zero⟩
  have compact := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace r.core)
  obtain ⟨W,J,U,T,eye,_,dom,near,embed,hT,observe,inside,big,connected,q⟩ :=
    History.complex_pad r.system compact (inter.mono interior_subset)
      (by rw [core]; exact conn) m.family.op (r.system.sub.trans outer)
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT
  obtain ⟨C,link⟩ := History.complex_bridge r.system q inter (eye.trans subset_closure)
    dom.ambient connected observe inside big
  have inv (i : A) : MapsTo (f i) K K := by
    intro z hz
    rw [←core]
    exact r.system.forward i (r.system.sub (r.contains hz))
  have supp := m.suppression near dom.connected r.system.compact
    (embed.trans (inside.trans big)) outer zero (r.contains.trans eye) inv crowd nonrational
  exact History.sections r.system.extension near
    ⟨_,eye (r.contains (interior_subset zero))⟩ embed link supp

theorem formula [MeasurableSingletonClass A] (p : Process A) (hp : p.Positive)
    (angles : FiniteAngles p r.observation (modulus ℂ)) : r.Formula p 1 := by
  have moves : ¬ ∃ x ∈ K, ∀ i, f i x = x := by
    rintro ⟨x,hx,fix⟩
    obtain ⟨i,hi⟩ := m.family.moves x (outer (r.system.sub (r.contains hx)))
    exact hi (fix i)
  have connected : IsPreconnected r.core := by rw [core]; exact conn
  have dim : (Fintype.card Unit:ℝ) = 1 := by simp
  rw [←dim]
  by_cases h : Growth.Quotients f K
  · exact r.rational_dimension (modulus ℂ) (Distortion.standard_line _) p hp connected moves
      (by rw [core]; exact h) (fun _ => angles)
  exact r.angular_dimension (modulus ℂ) (Distortion.standard_line _) p hp connected moves
    (fun _ => ⟨angles,m.closing r core outer conn zero h⟩)

end CutOverlaps.Curve.Model