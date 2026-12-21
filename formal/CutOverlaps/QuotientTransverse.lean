import CutOverlaps.QuotientStable

/-! Read the transverse coordinates of any linear observation.
Colouring and the entropy inequalities convert common small-set
bounds into uniform projected-ball tails. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

open Cells Finset

def transverse (B : Endo K) : Raster (Path A) K where
  value x i := shadow r norm B x i
  meas i := (by fun_prop : Measurable (fun z : Space K => z i)).comp (shadow_meas _ _ _)
  bound := ⟨‖B‖,fun x i => (PiLp.norm_apply_le (shadow r norm B x) i).trans
    ((B.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (code_bound r norm _)))⟩

theorem transverse_near {M : ℝ} (mp : 0 < M) {B : Endo K} {k : ℕ} {x y : Path A}
    (e : y ∈ ((transverse r norm B).cells k M univ).atPoint x) :
    dist (shadow r norm B y) (shadow r norm B x) ≤ extent K * (M*period k) :=
  extent_bound (mul_nonneg mp.le (period_pos k).le) fun i =>
    (transverse r norm B).close mp e i (mem_univ _)

theorem transverse_cost {M : ℝ} (mp : 0 < M) {B : Endo K} {k : ℕ} {t : ℝ}
    {G : Set (Path A)} (mg : MeasurableSet G)
    (thinSet : thin p.law (shadow r norm B) G k ((extent K+1)*M) t) :
    p.law.real G * (t*k) ≤ cost p.law G ((transverse r norm B).cells k M univ) := by
  apply thin_cost p.law _ mg thinSet
  intro x y e
  refine (transverse_near r norm mp e).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (lt_add_one _).le (mul_nonneg mp.le (period_pos k).le)

def crowded (B : Endo K) (k : ℕ) (H t : ℝ) :=
  {x | tolerance (t*k) < localMass p.law (shadow r norm B) (H*period k) x}

theorem crowded_cost {H : ℝ} (pos : 0 < H) {B : Endo K} {k : ℕ} {t : ℝ}
    {G : Set (Path A)} (mg : MeasurableSet G) (inside : G ⊆ crowded p r norm B k H t) :
    cost p.law G ((transverse r norm B).cells k (2*H) univ) ≤
      p.law.real G * (t*k) + Fintype.card (K → Fin 7) / Real.log 2 := by
  let W (x : Path A) := {z | dist (shadow r norm B z) (shadow r norm B x) < H*period k}
  have meas (x) : MeasurableSet (W x) :=
    measurableSet_lt ((shadow_meas r norm B).dist measurable_const) measurable_const
  refine heavy_cost p.law mg _ ((transverse r norm B).tag k (2*H))
    W (t*k) meas (fun _ hx => le_of_lt (inside hx)) ?_
  rintro x y col ⟨z,hx,hy⟩
  apply (transverse r norm B).packed (by positivity) col
  intro i _
  have h := PiLp.dist_apply_le (shadow r norm B y) (shadow r norm B x) i
  rw [Real.dist_eq] at h
  refine h.trans ((dist_triangle _ (shadow r norm B z) _).trans ?_)
  rw [dist_comm _ (shadow r norm B z)]
  unfold W at hx hy
  rw [Set.mem_setOf_eq] at hx hy
  linarith only [hx,hy]

end CutOverlaps.Dictionary.Past.Quotient
