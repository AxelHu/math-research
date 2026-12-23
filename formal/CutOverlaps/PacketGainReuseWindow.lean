import CutOverlaps.PacketGainReuseSize
import CutOverlaps.PacketGainReuseCost
import CutOverlaps.PacketGainProbePacket

/-! Applying actual middle and row probes to one assembled packet.
The common-label posterior is measured at the first precision only.
The marker entropy is supplied on its own finite probability space. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

namespace ThreeSegment
variable {o : Source K} {w : LipEnd unitInterval → ℝ}
    (s : ThreeSegment G) (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Target n w)
    (hn : 0 < n) (hm : 0 < m)
local notation "Q" => s.draw r analytic h law hn hm
local notation "U" => s.target r analytic h law hn hm
local notation "E" => s.extras r analytic h law hn hm
local notation "V" => s.copies r analytic h law hn hm
local notation "T" => (fun a : (Q).A => (E a,V a))

def packetLabel (c : ℕ) := threeLabel G analytic o Q s.d U V E c

def observed (c : ℕ) := Clock.FromLeft Q (s.packetLabel r analytic h law hn hm c)
    (precision (Defect.resolution n 0/2))

def middleChecks (c J : ℕ) (θ : ℝ) : Prop :=
  letI := targetMetric G analytic s.d n
  ∀ j < J, Middle Q U (symbol (front G analytic s.d n c ∘ U)) (symbol E)
    (symbol (oldTag o s.d.val n c ∘ V)) θ j

def rowChecks (θ ζ : ℝ) : Prop :=
  letI := targetMetric G analytic s.d n
  ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ b ≤ (((G.family.system.letters.card : ℝ)^2*8)^n)⁻¹ ∧
    ∀ x : ℝ, n ≤ x → (Q).ProbedLayer U T
      ((G.family.system.letters.card:ℝ)^n) b θ ζ 6 x

variable {θ width C τ ζ η : ℝ} {J : ℕ}

theorem window
    (old : a*m ≤ c*n) (early : c ≤ n) (read : 6 ≤ τ*n)
    (short : ∀ (e : s.E) (v : Word o.A m) (x : Scale.Support G.family.system n),
        ((s.render r e v x).length:ℝ) * symbolCost G ≤ ((n^2:ℕ):ℝ))
    (cost : s.Priced n θ width C)
    (D : Distortion.Data G.map Line.segment) (D₀ : Distortion.Data o.f Line.segment)
    (small : (Real.sqrt n+4*C)*symbolCost G +
      (C + 2*Pressure.bits D.maximum + Pressure.bits D₀.maximum) ≤ τ*n)
    (wide : η*width ≤ θ*n) (new : ((dimH K).toReal-η)*width ≤ Dictionary.price s.ν id)
    (posterior : s.observed r analytic h law hn hm c ≤ 3*θ*n+τ*n)
    (middle : s.middleChecks r analytic h law hn hm c J θ)
    (guards : s.rowChecks r analytic h law hn hm θ ζ) :
    letI := targetMetric G analytic s.d n
    RowWindow G.family.system w o Q n m J a θ ζ 6 τ := by
  letI := targetMetric G analytic s.d n
  let R := symbol (front G analytic s.d n c ∘ U)
  let tag := oldTag o s.d.val (m := m) n c
  have coarse : (classes Q U (Defect.resolution n 0/8)).refines R :=
    first_classes early Q U
  have extra : (symbol T).refines ((symbol E).pair (symbol (tag ∘ V))) := by
    intro x y eq
    have pair : (E (y 0),V (y 0)) = (E (x 0),V (x 0)) := eq
    exact ⟨(Prod.mk.inj pair).1,congrArg tag (Prod.mk.inj pair).2⟩
  refine ⟨U,s.E × Word o.A m,inferInstance,T,n^2,R,symbol E,V,_,tag,width,η,
    s.factors r analytic h law hn hm,(s.frame r analytic h law hn hm).sensitive analytic,
    s.inverse r analytic h law hn hm short,le_rfl,s.prior_row r analytic h law hn hm,
    old_reports o s.d.val old,extra,coarse,s.free_old r analytic h law hn hm tag,
    wide,?_,?_,?_,?_,?_⟩
  · rw [s.extra_price]
    exact new
  · unfold observed Clock.FromLeft packetLabel threeLabel at posterior
    rw [symbol_triple] at posterior
    exact posterior
  · intro j less
    exact (middle_test Q U coarse (middle j less)).trans (add_le_add le_rfl read)
  · intro i x hx y hy
    exact s.total_price r analytic h law hn hm cost D D₀ small i ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨b,low,high,tiny,probes⟩ := guards
  exact ⟨b,low,high,tiny,fun x large => (Q).probed_layer U T (probes x large)⟩

end ThreeSegment
end DistinctPressure.PacketGain
