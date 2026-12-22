import CutOverlaps.HistoryPlaneAddress

/-! A nonreal derivative produces an arbitrarily small transverse
triangle at its fixed point. All vertices have exact continuations
of every length, independently of the requested accuracy. -/
noncomputable section
open Set Filter Topology Metric MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Plane
open Components TestGeometry

variable {A : Type*} {f : A → ℂ → ℂ} {Δ K : Set ℂ}
    {F G H : ℂ → ℂ} {o z μ x y : ℂ} {m n l k : ℕ}

open HolomorphicOverlaps Function

variable [Nonempty A]

structure Direction (f : A → ℂ → ℂ) (K : Set ℂ) (o μ : ℂ) : Prop where
  center : o ∈ K
  reachable : Address f K o
  nonreal : μ.im ≠ 0
  triangle : ∀ ε : ℝ, 0 < ε → ∀ r : ℝ, 0 < r →
    ∃ x ∈ K, ∃ y ∈ K, Address f K x ∧ Address f K y ∧
      0 < dist x o ∧ dist x o < r ∧ dist y o ≤ dist x o ∧
      ‖y-o - (x-o)*μ‖ ≤ ε * dist x o

theorem orbit (family : RealMultipliers.OpenFamily Δ f) (d : Distortion.Data f K)
    (sub : K ⊆ Δ) (live : K.Nonempty) (nr : ¬ RealMultipliers.AllReal Δ f) :
    ∃ o μ, Direction f K o μ := by
  unfold RealMultipliers.AllReal at nr
  push Not at nr
  obtain ⟨w,ne,o,ho,fix,test⟩ := nr
  let G := RealMultipliers.word f w
  obtain ⟨emb,compact⟩ := original_word family ne
  have reg : Regular Δ G := ⟨emb.hol,emb.maps,fun _ hx =>
    RealMultipliers.no_critical family.op emb.hol emb.inj hx⟩
  have trap : MapsTo G Δ (closure (G '' Δ)) := fun _ hz =>
    subset_closure (mem_image_of_mem _ hz)
  have inv := word_stays d w
  have capture : Trapped Δ G := ⟨_,compact,emb.inner,trap⟩
  have mem := capture.fixed family.op family.conn.isPreconnected reg ho fix d.compact.isClosed
    live sub inv
  have here := address_fixed d ne mem fix
  refine ⟨o,deriv G o,mem,here,test,?_⟩
  intro ε he r hr
  obtain ⟨j,move⟩ := family.moves o ho
  have near := reg.approaches family.op family.conn.isPreconnected compact emb.inner trap
    ho fix ((family.letter j).maps ho)
  obtain ⟨U,hU,_,linear⟩ := linear_window (family.hol w o ho) he
  obtain ⟨n,hit,close⟩ := (near.eventually (inter_mem hU (ball_mem_nhds _ hr))).exists
  let x := G^[n] (f j o)
  have hx : x ∈ K := inv.iterate n (d.forward j mem)
  have move' : x ≠ o := fun eq => move ((emb.inj.iterate emb.maps n)
    ((family.letter j).maps ho) ho (eq.trans (iterate_fixed fix n).symm))
  have addr : Address f K x := (here.word d [j]).iteration d w n
  refine ⟨x,hx,G x,inv hx,addr,addr.word d w,dist_pos.mpr move',close,?_,?_⟩
  · obtain ⟨v,eq⟩ := one_block (w := w) f rfl
    have le := Curve.contracts d v hx mem
    rw [eq,fix] at le
    exact le.trans (mul_le_of_le_one_left dist_nonneg
      (pow_le_one₀ d.small.1.le d.small.2.le))
  have h := linear x hit o (mem_of_mem_nhds hU)
  rw [fix] at h
  exact h

end CutOverlaps.History.Plane
