import CutOverlaps.QuotientTicket

/-! Choose the invariant block before choosing the terminal
radius. This gives a fixed neighbourhood of admissible linear
readings. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)
    {Q B : Endo K}
open Finset Topology
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    (p : Process A)

theorem ticket_mean (Q : Endo K) (a d : ℕ) (t : ℝ) :
    averagePrice (ticket (a := a) r norm p Q d t) p =
      averagePrice (a := a) (basePrice p 2) p -
        p.law.real (prefixEvent (bright (a := a) r norm p Q d t)) * t := by
  let E := prefixEvent (bright (a := a) r norm p Q d t)
  have m : MeasurableSet E := prefix_measurable _
  have e : (fun x => ticket r norm p Q d t (block 0 a x)) =
      fun x => basePrice p 2 (block 0 a x) - E.indicator (fun _ => t) x := by
    funext x
    simp only [E,ticket,basePrice,prefixEvent,Set.indicator,Set.mem_setOf_eq]
  have it : Integrable (fun x => basePrice p 2 (block 0 a x)) p.law :=
    ((information_depends p a).integrable p.law).add (integrable_const 2)
  rw [averagePrice,averagePrice,←word_mean,←word_mean,e,
    integral_sub it ((integrable_const _).indicator m),integral_indicator m,
    setIntegral_const,smul_eq_mul]

theorem ticket_rate {D β τ : ℝ} (pos : 0 < τ) (low : τ < Natural.chi p s)
    (exactDim : Ball.Exact (p.law.map (shadow r norm Q)) D) (margin : β < D) :
    Tendsto (fun a : ℕ =>
      averagePrice (ticket (a := a) r norm p Q (depthAt τ a) (β*depthAt τ a)) p / a)
      atTop (𝓝 (Information.sourceRate p - β*τ)) := by
  have h := (base_rate p 2).sub ((bright_limit r norm p pos low exactDim margin).mul
    ((depth_rate pos).const_mul β))
  rw [one_mul] at h
  apply h.congr
  intro j
  rw [ticket_mean]
  ring

theorem choose_block {w D : ℝ} (pos : 0 < w) (less : w < D)
    (exactDim : Ball.Exact (p.law.map (shadow r norm Q)) D) :
    ∃ a d L : ℕ, 0 < a ∧ 0 < L ∧ a * Natural.chi p s < L ∧
    ∃ t : ℝ, w*L + averagePrice (ticket (a := a) r norm p Q d t) p <
      a * Information.sourceRate p := by
  obtain ⟨b,wb,bD⟩ := exists_between less
  have bpos := pos.trans wb
  have chi := positive_clock p r
  have e : Natural.chi p s < b * Natural.chi p s / w := by
    rw [lt_div_iff₀ pos,mul_comm]
    exact mul_lt_mul_of_pos_right wb chi
  obtain ⟨l,fast,room⟩ := exists_between e
  have pl := chi.trans fast
  have e' : w*l/b < Natural.chi p s := by
    rw [div_lt_iff₀ bpos,mul_comm w,mul_comm (Natural.chi _ _)]
    exact (lt_div_iff₀ pos).mp room
  obtain ⟨τ,slack,slow⟩ := exists_between e'
  have pt : 0 < τ := lt_trans (by positivity) slack
  have gap : w*l < b*τ := by
    rw [mul_comm b]
    exact (div_lt_iff₀ bpos).mp slack
  have H := ticket_rate r norm p pt slow exactDim bD
  have L := depth_rate pl
  have F := (L.const_mul w).add H
  have h := F.eventually_lt_const (show w*l + (Information.sourceRate p - b*τ) <
    Information.sourceRate p by linarith only [gap])
  obtain ⟨j,hl,hc,hj⟩ := ((L.eventually_const_lt fast).and (h.and (eventually_gt_atTop 0))).exists
  have pj : 0 < (j:ℝ) := by exact_mod_cast hj
  have gt : (j:ℝ)*Natural.chi p s < depthAt l j := by
    rw [mul_comm]
    exact (lt_div_iff₀ pj).mp hl
  have pc : 0 < depthAt l j := Nat.cast_pos.mp ((mul_pos pj chi).trans gt)
  refine ⟨j,depthAt τ j,depthAt l j,hj,pc,gt,b * depthAt τ j,?_⟩
  change w * ((depthAt l j:ℝ) / j) +
    averagePrice (ticket (a := j) r norm p Q (depthAt τ j) (b*depthAt τ j)) p / j < _ at hc
  rw [←mul_div_assoc,←add_div,div_lt_iff₀ pj,mul_comm (Information.sourceRate p)] at hc
  exact hc

end CutOverlaps.Dictionary.Past.Quotient
