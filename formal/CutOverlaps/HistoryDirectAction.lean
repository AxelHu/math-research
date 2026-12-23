import CutOverlaps.HistoryNormalReduction
import CutOverlaps.HistoryDirectSup
import CutOverlaps.HistoryMarkerPad

/-! Pullbacks on the connected coordinate domain. The local
openness of a single regular letter suffices for injectivity. -/

noncomputable section
open Set Filter Topology RealMultipliers
open scoped Classical
namespace CutOverlaps.History.Direct
open AnalyticField Sets

variable {A : Type*} {f : A → ℂ → ℂ} {Ω K I V : Set ℂ} {q x : ℂ}
    {w : List A} {n s d : ℕ} {F : OpenFamily Ω f} {D : ℝ} {i : A}


def action (F : OpenFamily Ω f) (i : A) : AnalyticField Ω →ₗ[ℂ] AnalyticField Ω :=
  pullback (f i) (F.letter i).hol (F.letter i).maps (F.regular i)

theorem pull (F : OpenFamily Ω f) : PullsBack (fields Ω) (action F) f :=
  pullsBack f (fun i => (F.letter i).hol) (fun i => (F.letter i).maps) F.regular

theorem faithful (F : OpenFamily Ω f) (i : A) : Function.Injective (action F i) := by
  intro v w he
  obtain ⟨t,ht⟩ := F.conn.nonempty
  have near : f i '' Ω ∈ 𝓝 (f i t) := by
    rw [← ((F.letter i).hol t ht).hasStrictDerivAt.map_nhds_eq (F.regular i t ht)]
    exact image_mem_map (F.op.mem_nhds ht)
  have hf : (fields Ω).f v =ᶠ[𝓝 (f i t)] (fields Ω).f w := by
    filter_upwards [near] with z hz
    obtain ⟨y,hy,rfl⟩ := hz
    apply (div_left_inj' (F.regular i y hy)).mp
    rw [← pull F i v y hy,← pull F i w y hy,he]
  have same := ((fields Ω).analytic v).eqOn_of_preconnected_of_eventuallyEq
    ((fields Ω).analytic w) F.conn.isPreconnected ((F.letter i).maps ht) hf
  apply (fields Ω).faithful
  ext x
  rw [(fields Ω).agree,(fields Ω).agree]
  exact same x.property

theorem no_finite [Fintype A] [Nonempty A] (p : Normal F K D I V i q) :
    DistinctPressure.NoFiniteInvariant (K := ℂ) (V := AnalyticField Ω) (action F) := by
  have zero := p.core.sub p.zero
  have model : DilationModel Ω f :=
    ⟨p.core.infinite.mono p.core.sub,F.op,F.conn.isPreconnected,F.op.uniqueDiffOn,zero,
      fun j => (F.letter j).maps,F.regular,⟨i,q,norm_pos_iff.mp p.pos,p.small,p.rule⟩,
      F.moves 0 zero⟩
  apply model.noFiniteInvariant (pull F)
  intro all
  exact p.nonprojective ⟨id,fun _ _ => analyticAt_id,injOn_id _,all⟩


end CutOverlaps.History.Direct
