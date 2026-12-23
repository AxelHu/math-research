import CutOverlaps.HistorySetsBand

/-! One constant controls all sufficiently long original words.
It is independent of the exponent, the level, and the subsystem. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open Components TestGeometry
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] {F : OpenFamily Ω f}

structure Control (F : OpenFamily Ω f) (K : Set ℂ) where
  N : ℕ
  C : ℝ
  big : 1 ≤ C
  ratio : ∀ n ≥ N, ∀ a ∈ level F n, ∀ x ∈ K, scale K a ≤ C * slope a x
  upper : ∀ n ≥ N, ∀ a ∈ level F n, ∀ x ∈ K, ∀ y ∈ K,
    dist (act a x) (act a y) ≤ C * slope a x * dist x y
  lower : ∀ n ≥ N, ∀ a ∈ level F n, ∀ x ∈ K, ∀ y ∈ K,
    slope a x * dist x y ≤ C * dist (act a x) (act a y)

theorem Core.control [Nonempty A] (c : Core F K) : Nonempty (Control F K) := by
  obtain ⟨N,pos,⟨d⟩⟩ := c.band
  have eq {a : Function.End Ω} {x : ℂ} {g : ℂ → ℂ} (h : EqOn (act a) g Ω) (hx : x ∈ K) :
      deriv (act a) x = deriv g x := by
    have e : act a =ᶠ[𝓝 x] g :=
      mem_of_superset (F.op.mem_nhds (c.sub hx)) fun _ hz => h hz
    exact e.deriv_eq
  refine ⟨N,d.maximum,d.large,?_,?_,?_⟩
  · intro n hn a ha x hx
    obtain ⟨m,w,same⟩ := representation F pos hn ha
    apply c.scale_le ha
    intro y hy
    rw [slope,slope,eq same hx,eq same hy]
    exact (d.derivatives m w hx hy).upper
  · intro n hn a ha x hx y hy
    obtain ⟨m,w,same⟩ := representation F pos hn ha
    rw [slope,eq same hx,same (c.sub hx),same (c.sub hy),dist_comm,dist_comm x y]
    exact (d.bilipschitz m w hx hy).1
  intro n hn a ha x hx y hy
  obtain ⟨m,w,same⟩ := representation F pos hn ha
  rw [slope,eq same hx,same (c.sub hx),same (c.sub hy),dist_comm x y,
    dist_comm (composeMaps _ _ _ x)]
  exact (d.bilipschitz m w hx hy).2

namespace Control
variable (q : Control F K)

theorem pos : 0 < q.C := one_pos.trans_le q.big

theorem quasi (c : Core F K) (hm : q.N ≤ m) (ha : a ∈ level F m) (hb : b ∈ level F n) :
    scale K a * scale K b ≤ q.C * scale K (a*b) := by
  rw [←div_le_iff₀' q.pos,mul_div_right_comm]
  apply c.prepend ha hb
  intro z hz
  exact (div_le_iff₀' q.pos).mpr (q.ratio m hm a ha z hz)

def radius := q.C * (1 + Metric.diam K)

theorem wide : 1 ≤ q.radius :=
  one_le_mul_of_one_le_of_one_le q.big (le_add_of_nonneg_right Metric.diam_nonneg)

theorem diameter (c : Core F K) (hn : q.N ≤ n) (ha : a ∈ level F n)
    (hx : x ∈ K) (hy : y ∈ K) :
    dist (act a x) (act a y) ≤ q.radius * scale K a := by
  have span : dist x y ≤ 1 + Metric.diam K :=
    (Metric.dist_le_diam_of_mem c.compact.isBounded hx hy).trans (le_add_of_nonneg_left one_pos.le)
  have slope := mul_le_mul_of_nonneg_left (c.slope_le ha hx) q.pos.le
  exact (q.upper n hn a ha x hx y hy).trans
    ((mul_le_mul slope span dist_nonneg (mul_pos q.pos (c.pos ha)).le).trans_eq
      (by unfold radius; ring))

end Control

end CutOverlaps.History.Sets
