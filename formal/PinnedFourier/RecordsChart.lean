import PinnedFourier.RecordsSphere
import PinnedFourier.RecordsWidth
import PinnedFourier.RecordsCost

/-! Geometric interface to the finite fold estimate. The inputs are the
unit chart direction at each contributing tuple, its transverse component
against the rounded normal, and the centre spread in next-level units.
The projection weights and the bin counts are conclusions. -/

open Finset
noncomputable section
namespace PinnedFourier.Records

variable {α V : Type*} [DecidableEq α] [DecidableEq V]

theorem Tree.rounded_exists {β : Type*} [DecidableEq β] (T : Tree α V β)
    {N : Finset Vec} {D : Net V} {δ U : ℝ} {vec : V → Vec} {k : ℕ} {a x : α}
    (hn : SphereCover δ N) (hx : x ∈ T.survivors D k a U) :
    ∃ e, NormalTo vec (T.record D k a x U) e ∧
      ∃ E ∈ N, IsUnitVec E ∧ ∀ i, |E i - e i| ≤ δ := by
  obtain ⟨e,he⟩ := T.choose_normal (vec := vec) hx
  obtain ⟨E,hE,hd⟩ := hn.approx e he.1
  exact ⟨e,he,E,hE,hn.unit _ hE,fun i => by rw [abs_sub_comm]; exact hd i⟩

namespace Step
variable (G : Step α V ℤ)

/-- The record and its rounding depend only on the first child. The
transverse direction and tag are permitted to use all eight children. -/
structure Chart (S : Finset (Octet α)) where
  vec : V → Vec
  grid : Grid G.tree vec
  separated : G.tree.Separated
  unit : ∀ v ∈ G.net.tags, IsUnitVec (vec v)
  ρ : ℝ
  δ : ℝ
  η : ℝ
  L : ℝ
  rules : G.net = normalNet G.net.tags vec ρ
  width : G.cap = widthBound L
  scale_pos : 0 < G.scale
  normal : α → Vec
  rounded : α → Vec
  dir : Octet α → Vec
  first : ∀ z ∈ S, z.1 ∈ G.tree.survivors G.net G.depth G.root G.scale
  rest : ∀ z ∈ S, ∀ i, z.2 i ∈ G.free i
  tag_mem : ∀ z ∈ S, G.tag z ∈ G.net.tags
  orth : ∀ z ∈ S, NormalTo vec
    (G.tree.record G.net G.depth G.root z.1 G.scale) (normal z.1)
  round : ∀ z ∈ S, ∀ i, |rounded z.1 i - normal z.1 i| ≤ δ
  direction : ∀ z ∈ S, IsUnitVec (dir z)
  close : ∀ z ∈ S, ∀ i, |dir z i - vec (G.tag z) i| ≤ η
  transverse : ∀ z ∈ S, ρ + 4*δ + 4*η ≤ |dotProduct (dir z) (rounded z.1)|
  spread : ∀ y ∈ Fintype.piFinset G.free, ∀ v ∈ G.net.tags,
    grid.Spread v L (G.fibre S y v) G.depth G.root

variable {G}

theorem Chart.located {S : Finset (Octet α)} (H : G.Chart S) : G.Located S where
  sep := H.separated
  cap_nonneg := by rw [H.width]; exact widthBound_nonneg _
  scale_nonneg := H.scale_pos.le
  first := H.first
  rest := H.rest
  tag_mem := H.tag_mem
  eligible z hz := by
    rw [congrArg Net.eligible H.rules]
    exact rounded_eligible (H.orth z hz) (H.direction z hz) (H.round z hz)
      (H.close z hz) (H.transverse z hz)
  bins y hy v hv := by
    rw [H.width]
    exact H.grid.narrow (H.spread y hy v hv)

theorem Chart.discard {S : Finset (Octet α)} (H : G.Chart S) {ε P : ℝ}
    (hr : 0 < H.ρ) (he : 0 ≤ ε) (hp : 0 ≤ P) {w : α → ℝ}
    (hw : ∀ x ∈ G.tree.leaves G.depth G.root, P / 2 ≤ w x ∧ w x ≤ P)
    (hscale : (G.net.tags.card : ℝ)^4 * latticeBound (H.ρ^3 / 24)^G.depth ≤ ε * G.scale) :
    ∑ x ∈ G.tree.leaves G.depth G.root \ G.tree.survivors G.net G.depth G.root G.scale,
      w x ≤ 2 * ε * ∑ x ∈ G.tree.leaves G.depth G.root, w x := by
  rw [H.rules]
  exact H.grid.prune H.separated hr H.unit H.scale_pos he hp hw hscale

theorem Chart.next_four {S : Finset (Octet α)} (H : G.Chart S)
    {w : α → ℝ} {P Q : ℝ} (hf : G.Families w P Q) (hq : 0 < Q) :
    (S.card : ℝ)^4 * Q^31 ≤ P^31 * G.loss :=
  G.next_four H.located hf hq

end Step

namespace Chain
variable (L : Chain α V ℤ)

/-- The fold-cost bound from concrete geometric data, with D often
taken to be (d u)^t and B the terminal ball loss. -/
theorem geometric_cost {n : ℕ} {F : Start α} {p C D B : ℝ}
    (h₀ : F.Covers (L.active 0) p C) (h₁ : L.Terminal n (B * D))
    (hp : 0 < p) (hs : L.mass 0 ≤ p) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hm : ∀ j ≤ n, 0 < L.mass j) (hf : ∀ j < n, 0 ≤ L.factor j)
    (hcov : ∀ j < n, L.active (j+1) ⊆ (L.active j).biUnion (L.next j))
    (hcharts : ∀ j < n, ∀ z ∈ L.active j, Nonempty ((L.step j z).Chart (L.next j z)))
    (hw : ∀ j < n, ∀ z ∈ L.active j,
      (L.step j z).Families (L.weight (j+1)) (L.mass j) (L.mass (j+1)))
    (hl : ∀ j < n, ∀ z ∈ L.active j, (L.step j z).loss ≤ L.factor j) :
    L.finalMass n ≤ (L.overhead n C * B) ^ (1 / 4 : ℝ) *
      p^4 * (D / p) ^ (1 / 4 : ℝ) := by
  have h : L.Legal n := by
    refine ⟨hm,hf,hcov,?_,hw,hl⟩
    intro j hj z hz
    obtain ⟨H⟩ := hcharts j hj z hz
    exact H.located
  exact L.fold_cost h h₀ h₁ hp hs hb hd

end Chain
end PinnedFourier.Records
