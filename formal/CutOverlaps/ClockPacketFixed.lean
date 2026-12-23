import CutOverlaps.ClockPacketChart

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Components Phase Pressure Pressure.Interval History.Cylinder
open scoped Classical

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {r : Original G q}
    {f g : σ} {s h m d : ℕ} {x y : ℝ}

variable {R U A C N J H a b c : ℕ} {B η θ ρ τ : ℝ}

variable {D : Distortion.Data G.map Line.segment} {n s₀ h₀ : ℕ → ℕ}
    {Q : ℕ → Source K}
open Topology
open History.Tail (toll)

theorem nat_large (x : ℝ) : ∀ᶠ i : ℕ in atTop, x ≤ (i:ℝ) := by
  obtain ⟨r,h⟩ := exists_nat_gt x
  exact (eventually_ge_atTop r).mono (fun i hi => h.le.trans (Nat.cast_le.mpr hi))

theorem mark_small (G : Generators σ) (d : ℕ) (B : ℝ) {u : ℝ} (pu : 0 < u) :
    ∀ᶠ s : ℕ in atTop, d ≤ s ∧ B*G.hi^(s-d) ≤ u/4 := by
  have p := tendsto_pow_atTop_nhds_zero_of_lt_one G.family.hi_nonneg G.hi_lt
  have l : Tendsto (fun n : ℕ => B*G.hi^n) atTop (𝓝 0) := by
    simpa using p.const_mul B
  obtain ⟨k,g⟩ := eventually_atTop.mp (l.eventually_lt_const (by positivity : 0 < u/4))
  filter_upwards [eventually_ge_atTop (k+d)] with s hs
  exact ⟨by omega,(g (s-d) (by omega)).le⟩

theorem fixed (hx : x ∈ Line.segment) (gx : G.map g x = x) (reg : Smooth D B)
    (d : ℕ) (rule : Settings B (period c) η (period b) c)
    (pn : Tendsto n atTop atTop) (ps : Tendsto s₀ atTop atTop)
    (low : ∀ᶠ i in atTop, n i ≤ J*h₀ i) (short : ∀ᶠ i in atTop, h₀ i ≤ N*n i)
    (made : ∀ᶠ i in atTop, Prepared G (Q i) f g N (n i) (s₀ i) (h₀ i))
    (freq : ∀ᶠ i in atTop, Frequent (Q i) R (n i) η) :
    ∃ (m L : ℕ) (β : ℝ), 0 < β ∧ β ≤ 1 ∧
    ∀ᶠ i in atTop, ∃ r : Original G (Q i),
      (∀ a, n i ≤ (r.piece a).length) ∧
      Focus r (nodes G f x d) B (period c) β m b (L*n i) := by
  obtain ⟨m,hm,v⟩ := travel G R J
  let β := min 1 (volume D d m N η * margin D B η (period b) c m)
  let L := lead G N m R c + 1
  have p := period_pos c
  refine ⟨m,L,β,lt_min one_pos (mul_pos (volume_pos D _ _ _ rule.signal)
    (margin_pos D rule (period_pos b) m)),min_le_left _ _,?_⟩
  filter_upwards [low,short,made,freq,pn.eventually (eventually_ge_atTop 1),
    pn.eventually (nat_large (tollBound D m)),pn.eventually (nat_large (2*toll D+1)),
    pn.eventually (period_small (by positivity : 0 < period c / 8)),
    ps.eventually (mark_small G d B p)] with i lo hi prep fr nn budget fee fine marker
  obtain ⟨r,⟨draw⟩,len,_⟩ := prep
  have enough : period (L*n i) ≤ period c/8 :=
    (show period (L*n i) ≤ period (n i) from tolerance_anti
      (by exact_mod_cast Nat.le_mul_of_pos_left (n i) (show 0 < L by unfold L; omega))).trans fine
  exact ⟨r,fun a => (len a).1,Draw.focus D draw (J := J) ⟨v,lo,budget⟩ fr nn hm hi
    (fun a => (len a).2) fee rule reg hx gx marker.1 marker.2 (min_le_right _ _)
    (Nat.mul_le_mul_right _ (Nat.le_succ _)) enough⟩

end DistinctPressure.PacketGain.Clock
