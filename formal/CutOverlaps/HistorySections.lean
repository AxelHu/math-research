import CutOverlaps.HistoryMake

/-! The history estimate of the holomorphic package implies the full
section law of the cut package, including arbitrary guard subsets and
all ambient precision levels N ≥ n. -/
noncomputable section
open Set MobiusOverlaps.Cuts HolomorphicOverlaps HolomorphicOverlaps.History
  AnalyticOverlaps.Guard
open scoped Classical
namespace CutOverlaps.History
open Components Slots


open Filter Topology
variable {A X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X]
  {f : A → Action X} {g : Extension f Y} {φ : A → ℂ → ℂ}
  {Ω O U V : Set ℂ} [CompactSpace U] {q : RegularSystem φ U V}
  {K D D' J P N n s l d b ℓ : ℕ} {η B δ : ℝ} {x y : Path A}
  {R : ℕ → ℂ → ℂ}

theorem small_tolerance (hδ : 0 < δ) : ∃ J : ℕ, 0 < J ∧ tolerance J ≤ δ := by
  have h : Tendsto (fun J : ℕ => (1/2 : ℝ)^J) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨J,hJ,small⟩ := ((eventually_gt_atTop 0).and (h.eventually (gt_mem_nhds hδ))).exists
  exact ⟨J,hJ,by rw [tolerance_nat]; exact small.le⟩

theorem sections [Fintype A] [Nonempty A] (g : Extension f Y)
    (dom : Neighborhood Ω O φ) (live : Ω.Nonempty) (sub : O ⊆ U)
    (link : Bridge f q Ω K) (supp : Suppression Ω O φ) :
    ∃ B c₀ : ℝ, ∃ ℓ : ℕ, 1 ≤ B ∧ 0 < c₀ ∧ 0 < ℓ ∧ SectionLaw g B c₀ ℓ := by
  have int : (_root_.interior (closure Ω)).Nonempty :=
    live.mono ((subset_interior_iff_isOpen.mpr dom.domain).trans (interior_mono subset_closure))
  obtain ⟨P,hP,prop⟩ := Propagation.letters dom.outer dom.connected dom.letters
    dom.compact dom.contains int
  obtain ⟨ℓ,hℓ,law⟩ := ((eventually_gt_atTop 0).and supp).exists
  let a₀ : A := Classical.arbitrary A
  let W := Fin (Fintype.card (Word A ℓ))
  let e : Word A ℓ ≃ W := Fintype.equivFin _
  letI : Nonempty W := ⟨e (fun _ => a₀)⟩
  obtain ⟨B₀,_,T₀,_,δ,hδ,η,hη,c₀,hc,est⟩ :=
    law W (codec a₀ e) (Fintype.card W : ℝ)⁻¹ (by positivity)
  obtain ⟨B,hB,base⟩ := choose_base K P hη B₀
  obtain ⟨J,hJ,limit⟩ := small_tolerance hδ
  obtain ⟨D,room⟩ := g.room
  obtain ⟨D',outer⟩ := q.extension.room
  obtain ⟨L,ready⟩ := eventually_atTop.1
    ((ample K D J).and ((ample K D' J).and (budget_growth link.pos T₀)))
  refine ⟨B,c₀,ℓ,base.one,hc,hℓ,L,?_⟩
  intro N n hn hN r a k hr ha _ size
  obtain ⟨a₁,a₂,hT⟩ := ready N (hn.trans hN)
  apply from_probes a₀ e est hB hT hℓ hr ha size
  intro l length x y h
  have hn' : 0 < n := by rw [size,rawLength]; positivity
  exact h.make dom sub link room a₁ hJ outer a₂ limit prop hP base hℓ hn'
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)) length

end CutOverlaps.History
