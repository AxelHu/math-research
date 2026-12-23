import CutOverlaps.PlaceSelectShieldFuture

/-! A finite alphabet of independent slot spellings, kept at
universe zero. The original generators can belong to any universe. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

variable {A : Type*} [Fintype A] [Nonempty A] {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

open MobiusOverlaps.Cuts MeasureTheory ProbabilityTheory
open Line History.Cylinder

structure Deck (α : Type*) where
  A : Type
  [space : MeasurableSpace A]
  [atoms : MeasurableSingletonClass A]
  [finite : Fintype A]
  [live : Nonempty A]
  ν : Measure A
  [prob : IsProbabilityMeasure ν]
  length : ℕ
  positive : 0 < length
  spell : Word α length ≃ A
  fair : ∀ u, ν.real {u} = (Fintype.card A:ℝ)⁻¹

attribute [instance] Deck.space Deck.atoms Deck.finite Deck.live Deck.prob

def Deck.letter (S : Deck A) (x : S.A) : List A := List.ofFn (S.spell.symm x)

omit [Fintype A] [Nonempty A] in
@[simp] theorem Deck.len (S : Deck A) (x : S.A) : (S.letter x).length = S.length :=
  List.length_ofFn

namespace Context

variable (r : Context φ I)
structure Reserve where
  S : Deck A
  δ : ℝ
  M : ℕ
  c : ℝ
  hp : 0 < M
  pay : 0 < c
  fees : r.Fees δ
  prices : ∀ [DecidableEq S.A], Charge r.Ω I (fun x => RealMultipliers.word φ (S.letter x)) δ M c

theorem reserve : Nonempty r.Reserve := by
  obtain ⟨ℓ,rates,hℓ⟩ := (r.charges.and (eventually_gt_atTop 0)).exists
  let i := Classical.arbitrary A
  let n := Fintype.card (Word A ℓ)
  letI : NeZero n := ⟨Fintype.card_pos.ne'⟩
  let e : Word A ℓ ≃ Fin n := Fintype.equivFin _
  have fair (u : Fin n) : (coin n).real {u} = (Fintype.card (Fin n):ℝ)⁻¹ := by
    rw [measureReal_def,coin,uniformOn_univ]
    simp
  let S : Deck A := { A := Fin n, ν := coin n, length := ℓ, positive := hℓ, spell := e, fair := fair }
  obtain ⟨δ,hδ,M,hM,c,hc,price⟩ := rates (Fin n) (History.codec i e)
  obtain ⟨fees⟩ := r.fees hδ
  refine ⟨S,δ,M,c,hM,hc,fees,?_⟩
  intro inst
  rw [Subsingleton.elim inst (instDecidableEqFin n)]
  have eq : (History.codec i e).map φ = fun u : S.A => RealMultipliers.word φ (S.letter u) := by
    funext u
    have h : (History.codec i e).map φ u = composeMaps φ ℓ (extend (e.symm u)) := by
      rw [←History.word_at]
      simp only [Coding.map,History.codec,History.letters,read_extend]
    rw [h,composed_word,read_extend]
    rfl
  rwa [←eq]

end Context

end CutOverlaps.History.Sets.Shield
