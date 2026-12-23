import CutOverlaps.PlaceSelectGuardAxis

/-! Both multiplier cases supply the same calibration on a connected
observation domain. In the real case the real neighborhood used in
the construction of the translations need not be connected. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

open Components

variable {A : Type*} {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

variable {ψ : A → ℂ → ℂ}

theorem change_letters (same : ∀ j, EqOn (ψ j) (φ j) U)
    (maps : ∀ j, MapsTo (φ j) U U) (hs : K ⊆ U)
    {ε : ℝ} {P : ℂ → ℂ} (tr : AnalyticOverlaps.Field.Trace U φ K ε P) :
    AnalyticOverlaps.Field.Trace U ψ K ε P := by
  have law (w : List A) : EqOn (AnalyticOverlaps.Field.word ψ w)
      (AnalyticOverlaps.Field.word φ w) U := by
    induction w with
    | nil => exact fun _ _ => rfl
    | cons j w ih =>
      intro z hz
      rw [AnalyticOverlaps.Field.word,AnalyticOverlaps.Field.word,Function.comp_apply,
        Function.comp_apply,same j hz,ih (maps j hz)]
  obtain ⟨s,rfl,letter,rest⟩ := tr
  refine ⟨s,rfl,?_,rest⟩
  intro a ha
  obtain ⟨v,w,b,len,an,an',av,bv,ab,ba,ae,be,small,small'⟩ := (letter a ha).data
  refine ⟨v,w,b,len,an,an',av,bv,ab,ba,?_,?_,small,small'⟩
  · intro z hz
    rw [law _ (av hz),law _ (hs hz),ae z hz]
  intro z hz
  rw [law _ (bv hz),law _ (hs hz),be z hz]

theorem change_traces (same : ∀ j, EqOn (ψ j) (φ j) U)
    (maps : ∀ j, MapsTo (φ j) U U) (all : AllTraces U φ) : AllTraces U ψ := by
  intro P K hc hs ε pos
  obtain ⟨t,a,b,ht,trial⟩ := all P K hc hs ε pos
  exact ⟨t,a,b,ht,trial.positive,
    ⟨trial.up.analytic,change_letters same maps hs trial.up.trace,trial.up.estimate⟩,
    ⟨trial.down.analytic,change_letters same maps hs trial.down.trace,trial.down.estimate⟩,
    trial.left,trial.right⟩

variable [Fintype A] [Nonempty A] {F : RealMultipliers.OpenFamily Ω φ}
    {D : ℝ} {i : A} {q : ℂ} (p : Normal F K D I V i q)

include p

theorem returns (sub : I ⊆ U) (dom : DomainSystem U W φ)
    (near : Neighborhood U Δ φ) (inside : Δ ⊆ Ω) (fail : ¬ ExponentialLower φ I) :
    Charges U I φ := by
  rcases p.shape with ⟨one,_⟩ | ⟨_,nr⟩
  · have all := axis_family_exists p one fail near.outer inside
    have chart : ConformalMap Δ id :=
      ⟨near.outer,analyticOnNhd_id,by intro z hz; simp,injOn_id _⟩
    have same (j) : EqOn (reindex Δ id φ j) (φ j) Δ := by
      intro z hz
      change φ j (Function.invFunOn id Δ (id z)) = _
      rw [(injOn_id Δ).leftInvOn_invFunOn hz]
    have origin : (0:ℂ) ∈ id '' U := ⟨0,sub (interior_subset p.room),rfl⟩
    have h := change_traces same (fun j => (near.letters j).maps) all
    apply polynomial_charges i near dom.connected chart origin _ p.compact sub
    rwa [image_id]
  exact nonreal F nr p.nonlinear p.compact p.conn.nonempty sub
    (fun j => (p.sys.forward j).mono_left p.sys.sub) dom (near.sub.trans inside) fail

end CutOverlaps.History.Sets.Shield
