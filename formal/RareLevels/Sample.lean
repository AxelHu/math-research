import RareLevels.Binary
import Mathlib.Tactic.NormNum

/-!
Six rows at rare mass 1/65536, with each test using one positive root
height. The eight undominated assignments have binary parameters x,y,z.
The first two decide which mixed rows go to a rare column. The third
decides the owner of the rare pair. Singletons are assigned to the only
positive column.
-/

noncomputable section
namespace RareLevels.Sample

def ε : ℝ := 1/65536

def score (x y z : Bool) :=
  (1 - ((if x then 1 else 0)+(if y then 1 else 0)) * (1/16:ℝ) * (30/257))^2 +
  ((if x then 30/257 else 0) + (1/640:ℝ) + (if z then 3/1280 else 0))^2 +
  ((if y then 30/257 else 0) + (1/640:ℝ) + (if z then 0 else 3/1280))^2

def cost : ℝ := 1638429/1638400

theorem exact_cost : (∀ x y z, score x y z ≤ cost) ∧ score false false true = cost := by
  constructor
  · intro x y z
    cases x <;> cases y <;> cases z <;> norm_num [score,cost]
  · norm_num [score,cost]

def rootValue : ℝ :=
  (4052/257)*Real.sqrt ((1-ε)*(1/16)^2) +
  2*(30/257)*Real.sqrt ((1-ε)*(1/16)^2+ε/2) +
  2*(1/640)*Real.sqrt (ε/2) + (3/1280)*Real.sqrt ε

def floorValue : ℝ :=
  (4052/257)*(624995231/10000000000) + 2*(30/257)*(62560529/1000000000) +
  2*(1/640)*(13810679/5000000000) + (3/1280)*(1/256)

theorem root_bound : floorValue ≤ rootValue := by
  have h₁ : (624995231/10000000000:ℝ) ≤ Real.sqrt ((1-ε)*(1/16)^2) := by
    apply (Real.le_sqrt (by norm_num) (by norm_num [ε])).mpr
    norm_num [ε]
  have h₂ : (62560529/1000000000:ℝ) ≤ Real.sqrt ((1-ε)*(1/16)^2+ε/2) := by
    apply (Real.le_sqrt (by norm_num) (by norm_num [ε])).mpr
    norm_num [ε]
  have h₃ : (13810679/5000000000:ℝ) ≤ Real.sqrt (ε/2) := by
    apply (Real.le_sqrt (by norm_num) (by norm_num [ε])).mpr
    norm_num [ε]
  have h₄ : (1/256:ℝ) ≤ Real.sqrt ε := by
    apply (Real.le_sqrt (by norm_num) (by norm_num [ε])).mpr
    norm_num [ε]
  unfold floorValue rootValue
  linarith only [h₁,h₂,h₃,h₄]

theorem gain_lower : 1+(203/100)*ε < rootValue^2/cost := by
  apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num [floorValue]) root_bound 2) (by norm_num [cost]))
  norm_num [floorValue,ε,cost]

def pairCap : ℝ := 1/(1-ε/2)+ε/2

theorem pair_upper {A B U V D : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hu : 0 ≤ U) (hv : 0 ≤ V) (hD : 0 < D)
    (h₁ : (A+U)^2+B^2 ≤ D) (h₂ : A^2+(B+V)^2 ≤ D) :
    (Real.sqrt (1-ε/2)*A + Real.sqrt (ε/2)*B +
      Real.sqrt ((Real.sqrt (1-ε/2)*U)^2+(Real.sqrt (ε/2)*V)^2))^2 / D ≤ pairCap := by
  have hc : 0 < 1-ε/2 := by norm_num [ε]
  have hd : 0 < ε/2 := by norm_num [ε]
  have hw : (Real.sqrt (1-ε/2))^2+(Real.sqrt (ε/2))^2=1 := by
    rw [Real.sq_sqrt hc.le,Real.sq_sqrt hd.le]
    ring
  have h := binary_bound (Real.sqrt_pos_of_pos hc) (Real.sqrt_nonneg _) hw ha hb hu hv h₁ h₂
  rw [Real.sq_sqrt hc.le,Real.sq_sqrt hd.le] at h
  exact (div_le_iff₀ hD).mpr h

theorem separation :
    2*(pairCap-1) < (201/100)*ε ∧ (203/100)*ε < rootValue^2/cost-1 := by
  constructor
  · norm_num [pairCap,ε]
  · linarith only [gain_lower]

end RareLevels.Sample
