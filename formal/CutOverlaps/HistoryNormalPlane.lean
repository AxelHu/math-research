import CutOverlaps.HistoryNormalAxis

/-! Choose an actual word with nonreal multiplier and linearize
on the whole original domain, which need not be bounded. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

open TestGeometry (product)
variable {D : ℝ} {I U V : Set ℂ} {q : ℂ}


theorem Core.center_plane (c : Core F K) (nr : ¬ AllReal Ω f) (bad : Gap F K 2) :
    ∃ U : Set ℂ, ∃ g : A → ℂ → ℂ, ∃ G : OpenFamily U g, ∃ L, Centered G L 2 := by
  have geo : Shape Ω f 2 := Or.inr ⟨rfl,nr⟩
  unfold AllReal at nr
  push Not at nr
  obtain ⟨w,ne,o,ho,fix,nonreal⟩ := nr
  let P := RealMultipliers.word f w
  let q := deriv P o
  obtain ⟨pos,small⟩ := (F.fixed_point w ne).2 o ho fix
  obtain ⟨emb,compact⟩ := original_word F ne
  have reg : HolomorphicOverlaps.Regular Ω P :=
    ⟨emb.hol,emb.maps,fun _ hz => no_critical F.op emb.hol emb.inj hz⟩
  have inner : MapsTo P Ω (closure (P '' Ω)) :=
    fun _ hz => subset_closure (mem_image_of_mem _ hz)
  obtain ⟨H,lin,_⟩ := reg.linearize F.op F.conn.isPreconnected compact emb.inner inner
    ho fix rfl small emb.inj
  let k := Function.invFunOn H Ω
  have chart : Chart Ω (H '' Ω) H k := OpenFamily.chart F.op lin.analytic lin.injective
  have eq : ∀ i, ∀ z ∈ Ω, conjugate H k f i (H z) = H (f i z) :=
    fun i _ hz => F.words chart [i] hz
  let G := Sim.transported F chart eq
  have C : Change F G H k := ⟨chart,eq⟩
  refine ⟨_,_,G,_,C.image c,C.shape geo,(C.gap c).mpr bad,⟨o,ho,lin.origin⟩,
    lin.bounded (norm_pos_iff.mp pos) compact emb.inner inner,by norm_num,w,ne,q,pos,small,by norm_num,
    fun _ => nonreal,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (F.words chart w hz).trans (lin.equation z hz)

theorem Core.centered (c : Core F K) (geo : Shape Ω f D) (bad : Gap F K D) :
    ∃ U : Set ℂ, ∃ g : A → ℂ → ℂ, ∃ G : OpenFamily U g, ∃ L, Centered G L D := by
  rcases geo with ⟨rfl,curve⟩|⟨rfl,nr⟩
  · exact c.center_axis curve bad
  exact c.center_plane nr bad


end CutOverlaps.History.Sets
