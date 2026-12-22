import EntropySlopes.Gaussian.Scalar

/-!
# Scalar comparison of noise levels from the two-channel inequality

Both summands are kept. In particular the two channel entropies need
not be identified by a reflection argument. Times are measured in bits.
-/

open Real Finset Filter EntropyIncrements
open scoped Topology
noncomputable section

namespace EntropySlopes.Gaussian

def binaryTime (t : ℝ) := log 2 * t
def combinedTime (t : ℝ) := binaryTime t - log 2 / 2

namespace Pair

variable {H : ℝ} {L : Bool → ℝ} (P : RealData (fun _ => 1) H L)

def x (t : ℝ) := P.full.M (combinedTime t)
def m (t : ℝ) :=
  ((P.part true).M (binaryTime t) + (P.part false).M (binaryTime t))/2

theorem m_unit (t : ℝ) : m P t ∈ Set.Icc (0:ℝ) 1 := by
  have ha := (P.part true).unit (binaryTime t)
  have hb := (P.part false).unit (binaryTime t)
  unfold m
  constructor <;> linarith only [ha.1,hb.1,ha.2,hb.2]

theorem budget (t : ℝ) :
    P.Q true (combinedTime t) + P.Q false (combinedTime t) ≤
      x P t*(1-x P t)-P.η (combinedTime t) := by
  simpa only [Fintype.sum_bool,one_mul] using P.budget (combinedTime t)

def corr (h : ℝ) := (2:ℝ)^(2*h)/2

theorem corr_range {h : ℝ} (hp : 0 ≤ h) (hu : h ≤ 1/2) :
    corr h ∈ Set.Icc (1/2:ℝ) 1 := by
  have ha : 1 ≤ (2:ℝ)^(2*h) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hb : (2:ℝ)^(2*h) ≤ (2:ℝ)^((1:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hu])
  rw [Real.rpow_one] at hb
  unfold corr
  constructor <;> linarith only [ha,hb]

theorem test (t u : ℝ) (hu : u ≤ t) (hd : t-u ≤ 1/2) (j : Bool) :
    corr (t-u)*(x P t)^2*(1-(P.part j).M (binaryTime u)) ≤
      (P.part j).M (binaryTime u)*
        (P.Q j (combinedTime t)+corr (t-u)^2*P.η (combinedTime t)) := by
  have hq := corr_range (sub_nonneg.mpr hu) hd
  have ht := P.test (combinedTime t) j (corr (t-u)) ⟨by linarith only [hq.1],hq.2⟩
  have he : combinedTime t - log (corr (t-u))/2 = binaryTime u := by
    unfold combinedTime binaryTime corr
    rw [log_div (by positivity) (by norm_num),log_rpow (by norm_num : (0:ℝ) < 2)]
    ring
  rw [he] at ht
  exact ht

theorem gain (t : ℝ) : x P t + P.η (combinedTime t)/2 ≤ m P t := by
  have h₀ (j : Bool) := test P t t le_rfl (by linarith) j
  simp only [sub_self,corr,mul_zero,Real.rpow_zero] at h₀
  exact half_test ((P.part true).unit _).1 ((P.part false).unit _).1
    (budget P t) (h₀ true) (h₀ false)

theorem monotone_score (t : ℝ) : x P t ≤ m P t :=
  (le_add_of_nonneg_right (div_nonneg (P.eta_nonneg _) (by norm_num : (0:ℝ)≤2))).trans (gain P t)

theorem compare (t u : ℝ) (hu : u ≤ t) (hd : t-u ≤ 1/2) :
    noisier (t-u) (m P t) ≤ m P u + 6*(m P t-x P t) := by
  have hq := corr_range (sub_nonneg.mpr hu) hd
  have hx : 0 ≤ x P t := (P.full.unit _).1.le
  have h₁ : transport (corr (t-u)) (x P t) ≤ m P u+2*P.η (combinedTime t) :=
    recover hx hq (P.eta_nonneg _)
      ((P.part true).unit _).1 ((P.part false).unit _).1 (budget P t)
      (test P t u hu hd true) (test P t u hu hd false)
  have h₂ := transport_step hq hx (monotone_score P t)
  have he : noisier (t-u) (m P t) = transport (corr (t-u)) (m P t) := by
    rw [noisier,transport,corr,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [he]
  linarith only [h₁,h₂,gain P t]

end Pair
end EntropySlopes.Gaussian
