import CutOverlaps.PlaceSelectGuardGenerate
import CutOverlaps.HistoryNormalReduction

/-! Compressing each letter by a common linear word cannot turn a
nonprojective family into a projective one, even if the latter is
tested only on a single small disk. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

open Components

variable {A : Type*} {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

theorem extend_fraction (conn : IsPreconnected Ω)
    (zero : (0:ℂ) ∈ Ω) {g : ℂ → ℂ} (hol : AnalyticOnNhd ℂ g Ω)
    {a b c d : ℂ} (det : a*d-b*c ≠ 0)
    (germ : ∀ᶠ z in 𝓝 (0:ℂ), g z * (c*z+d) = a*z+b) :
    ∀ z ∈ Ω, c*z+d ≠ 0 ∧ g z = (a*z+b)/(c*z+d) := by
  have h : AnalyticOnNhd ℂ (fun z => c*z+d) Ω :=
    (analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const
  have k : AnalyticOnNhd ℂ (fun z => a*z+b) Ω :=
    (analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const
  have globalEq := (hol.mul h).eqOn_of_preconnected_of_eventuallyEq k conn zero germ
  intro z hz
  have eq : g z * (c*z+d) = a*z+b := globalEq hz
  have den : c*z+d ≠ 0 := by
    intro fail
    rw [fail,mul_zero] at eq
    apply det
    linear_combination a * fail + c * eq
  exact ⟨den,(eq_div_iff den).mpr eq⟩

def compress (φ : A → ℂ → ℂ) (f : List A) (j : A) :=
  AnalyticOverlaps.Field.word φ (j :: f)

theorem compressed (w : List A) :
    AnalyticOverlaps.Field.word (compress φ f) w =
      AnalyticOverlaps.Field.word φ (w.flatMap (fun j => j :: f)) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [List.flatMap_cons,AnalyticOverlaps.Field.word_append,
      AnalyticOverlaps.Field.word,ih]
    rfl

theorem projective (F : RealMultipliers.OpenFamily Ω φ)
    {b : ℝ} (nz : b ≠ 0) (eq : ∀ z ∈ Ω, AnalyticOverlaps.Field.word φ f z = (b:ℂ)*z)
    (zero : (0:ℂ) ∈ Ω) (room : I ∈ 𝓝 (0:ℂ))
    (proj : ∀ j, ProjectiveOn I (compress φ f j)) : Fractional Ω φ := by
  refine ⟨id,analyticOnNhd_id,injOn_id _,?_⟩
  intro j
  obtain ⟨a,e,c,d,det,rule⟩ := proj j
  have hn : (b:ℂ) ≠ 0 := by exact_mod_cast nz
  have hd : (a:ℂ)*d-e*c ≠ 0 := by exact_mod_cast det
  have det' : (a:ℂ)*(b*d)-e*(b*c) ≠ 0 := by
    convert mul_ne_zero hn hd using 1
    ring
  refine ⟨a,e,b*c,b*d,det',?_⟩
  apply extend_fraction F.conn.isPreconnected zero (F.letter j).hol det'
  filter_upwards [room,F.op.mem_nhds zero] with z hz hΩ
  have val := (eq_div_iff (rule z hz).1).mp (rule z hz).2
  rw [compress,AnalyticOverlaps.Field.word,Function.comp_apply,eq _ ((F.letter j).maps hΩ)] at val
  linear_combination val

end CutOverlaps.History.Sets.Shield
