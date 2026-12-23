import CutOverlaps.PlaceSelectShieldRate

/-! A connected compact region for inverse branches and a smaller
connected observation domain sharing the same comparison set. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

variable {A : Type*} [Fintype A] [Nonempty A] {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

structure Context (φ : A → ℂ → ℂ) (I : Set ℂ) where
  Ω : Set ℂ
  Δ : Set ℂ
  U : Set ℂ
  V : Set ℂ
  origin : 0 ∈ interior I
  eye : I ⊆ Ω
  stable : ∀ j, MapsTo (φ j) I I
  domain : Neighborhood Ω Δ φ
  conn : IsPreconnected Ω
  embed : Δ ⊆ U
  compact : IsCompact U
  linked : IsPreconnected U
  system : RegularSystem φ U V
  charges : Charges Ω I φ

instance (r : Context φ I) : CompactSpace r.U := isCompact_iff_compactSpace.mp r.compact

theorem context {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {q : ℂ}
    (p : Normal F K D I V i q) (fail : ¬ ExponentialLower φ I) :
    Nonempty (Context φ I) := by
  obtain ⟨O,W,Δ,U,sub,_,dom,near,embed,hU,_,inside,wv,_,sys⟩ :=
    complex_pad p.sys p.compact p.conn.nonempty p.conn.isPreconnected F.op p.base
  have inΔ := sub.trans near.sub
  have hull := closure_minimal embed hU.isClosed
  have q' : RegularSystem φ (closure Δ) V :=
    ⟨p.sys.compact,hull.trans sys.inside,
      fun j => (p.sys.forward j).mono_right (inΔ.trans subset_closure),
      p.sys.strict,p.sys.injective,p.sys.regular⟩
  have charges := returns p sub dom near
    (embed.trans (inside.trans (wv.trans p.inside))) fail
  exact ⟨O,Δ,closure Δ,V,p.room,sub,fun j => (p.sys.forward j).mono_left p.sys.sub,
    near,dom.connected,subset_closure,hU.of_isClosed_subset isClosed_closure hull,
    near.connected.closure,q',charges⟩

open MobiusOverlaps.Cuts

omit [Fintype A] in
theorem path_word (w : List A) :
    composeMaps φ w.length (extend w.get) = RealMultipliers.word φ w := by
  rw [composed_word,read_extend,List.ofFn_get]

namespace Context

variable (r : Context φ I)
omit [Fintype A] [Nonempty A]
include r

theorem inner : r.Δ ⊆ interior r.U :=
  interior_maximal r.embed r.domain.outer

theorem zero : (0:ℂ) ∈ I := interior_subset r.origin

theorem local_in : I ⊆ r.V :=
  r.eye.trans (r.domain.sub.trans (r.embed.trans r.system.sub))

theorem keep (w : List A) : MapsTo (RealMultipliers.word φ w) I I :=
  invariant_word r.stable w

theorem small (w : List A) : MapsTo (RealMultipliers.word φ w) r.Ω r.Ω :=
  invariant_word r.domain.maps w

theorem large (w : List A) : MapsTo (RealMultipliers.word φ w) r.Δ r.Δ :=
  invariant_word (fun j => (r.domain.letters j).maps) w

end Context

end CutOverlaps.History.Sets.Shield
