import CutOverlaps.HistoryBridgeAnchor

/-! Every actual outer product, in the inverse linearizer
coordinate and before applying the marker, is an admissible shape. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Scaled
open Jet

variable {n d D : ℕ} {x y z R r K B M a b c h t η : ℝ} {F G H : ℝ → ℝ}
local notation "seg" => Icc (0:ℝ) 1
variable {q δ σ L : ℝ} {u v : ℝ → ℝ}
open DistinctPressure Metric
variable {C : MarkerChart seg} {X Y : ℝ → ℝ}
open MobiusOverlaps.Cuts Components Distortion
variable {A : Type*} {f : A → ℝ → ℝ}

theorem shapes [Finite A] (d : Data f (halo a)) (pa : 0 < a)
    (hol : ∀ i, AnalyticOnNhd ℝ (f i) (halo a))
    (c : MarkerChart seg) (hz : z ∈ seg) (at0 : c.C z = 0) (n : ℕ) :
    ∃ R K : ℝ, 0 < R ∧ 1 ≤ K ∧ ∀ m (w : Path A),
      Shape (composeMaps f m w ∘ c.L) R K n := by
  obtain ⟨R,B,pr,big,inv,into,lo⟩ := anchor c hz at0 pa
  obtain ⟨M,hm,hi⟩ := Jet.compact (I := disk R) isCompact_Icc inv (n+1)
  obtain ⟨P,hp,cmp⟩ := Jet.compose hm (n+1)
  obtain ⟨W,hw,all⟩ := normalized_words d hol (n+1)
  let K := max (P*W*B) (d.maximum*M*B)
  have k : 1 ≤ K := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hp hw) big) (le_max_left _ _)
  have b0 := zero_le_one.trans big
  have p0 := zero_le_one.trans hp
  have w0 := zero_le_one.trans hw
  have m0 := zero_le_one.trans hm
  refine ⟨R,K,pr,k,?_⟩
  intro m w
  let T := composeMaps f m w
  have an : AnalyticOnNhd ℝ T (halo a) := Jet.words d hol m w
  have x0 := center pr
  have y0 := into x0
  have eq (t : ℝ) (ht : t ∈ disk R) :
      |deriv (T ∘ c.L) t| = |deriv T (c.L t)| * |deriv c.L t| := by
    rw [deriv_comp t (an _ (into ht)).differentiableAt (inv _ ht).differentiableAt,
      abs_mul]
  have sz : size (T ∘ c.L) = |deriv T (c.L 0)| * |deriv c.L 0| := eq _ x0
  have step : |deriv T (c.L 0)| ≤ B * size (T ∘ c.L) := by
    rw [sz,mul_left_comm]
    exact le_mul_of_one_le_right (abs_nonneg _) (lo 0 x0)
  have live : 0 < |deriv T (c.L 0)| := by
    rw [←Real.norm_eq_abs]
    exact pos_of_mul_pos_right (zero_lt_one.trans_le (d.derivative_lower m w y0))
      (pow_nonneg (zero_le_one.trans d.big) _)
  have s0 := pos_of_mul_pos_right (live.trans_le step) b0
  refine ⟨pr,k,s0,an.comp inv into,?_,?_⟩
  · intro t ht
    have bound : Bound (T ∘ c.L) t (n+1) (P * (W * |deriv T (c.L 0)|)) :=
      cmp _ _ _ _ (mul_nonneg w0 live.le) (an _ (into ht)) (inv _ ht)
        (all m w _ (into ht) _ y0) (hi t ht)
    refine bound.mono le_rfl ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left step w0) p0).trans
      ((show P * (W * (B * size (T ∘ c.L))) = P*W*B * size (T ∘ c.L) by ring).trans_le
        (mul_le_mul_of_nonneg_right (le_max_left _ _) s0.le))
  intro t ht
  have comp : |deriv T (c.L 0)| ≤ d.maximum * |deriv T (c.L t)| := by
    rw [←Real.norm_eq_abs,←Real.norm_eq_abs]
    exact (d.derivatives m w (into ht) y0).upper
  have at0' : |deriv c.L 0| ≤ M := by
    simpa only [iteratedDeriv_one] using hi 0 x0 1 zero_lt_one (Nat.succ_pos _)
  have lead := mul_le_mul comp at0' (abs_nonneg _) (live.le.trans comp)
  have prod := le_mul_of_one_le_right
    (mul_nonneg (live.le.trans comp) m0) (lo _ ht)
  change size (T ∘ c.L) ≤ K * |deriv (T ∘ c.L) t|
  rw [sz,eq t ht]
  refine (lead.trans prod).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  exact le_of_eq (by ring)

end CutOverlaps.History.Scaled
