import CornerLaw
import MultiplicativeConvolutions.TrueCylinderGeometry

/-! Explicit difference digits, their realization by pairs, and the exact
collision test in the finite chart (x,y) ↦ x+t y. -/

noncomputable section
namespace CornerProjection.Ratio
open Set Filter MeasureTheory Metric Topology
open scoped ENNReal NNReal MeasureTheory
open MultiplicativeConvolutions CompactSubsystemCoding CompactSubsystemDimension
open PrefixFrostmanMass

variable (p : Ratio)

def binary : CodingData (Icc (0 : ℝ) 1) 2 where
  S j := {
    map := fun x => p.bit j + p.d * x
    ratio := p.d
    stays := by
      rintro x ⟨hx,hx'⟩
      have lo := mul_nonneg p.pos.le hx
      have hi := mul_le_mul_of_nonneg_left hx' p.pos.le
      fin_cases j <;> constructor <;> norm_num [bit] <;> linarith [p.small]
    dist_mul := by
      intro x y
      rw [Real.dist_eq, Real.dist_eq,
          show p.bit j + p.d*x - (p.bit j + p.d*y) = p.d * (x-y) by ring,
          abs_mul, abs_of_pos p.pos] }
  center := 0
  center_mem := by norm_num
  compact := isCompact_Icc
  β := p.d
  β_nonneg := p.pos.le
  β_lt_one := p.lt_one
  ratio_bounds := fun _ => ⟨p.pos.le,le_rfl⟩
  D := 1
  diameter_bound := by
    rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith

def K : Set ℝ := range p.binary.code
def F : Set ℝ := range p.model.code
def dust : Set (ℝ × ℝ) := p.K ×ˢ p.K

def proj (t : ℝ) (z : ℝ × ℝ) := z.1 + t*z.2
def collisions : Set ℝ := {t | ¬ InjOn (proj t) p.dust}
def critical (t : ℝ) := μH[p.exponent 4] (proj t '' p.dust)

theorem binary_step (w : ℕ → Fin 2) :
    p.binary.code w = p.bit (w 0) + p.d * p.binary.code (tail w) :=
  p.binary.code_shift w

theorem diff_step (w : ℕ → Fin 3) :
    p.model.code w = p.digit (w 0) + p.d * p.model.code (tail w) :=
  p.model.code_shift w

theorem prefix_difference (u v : ℕ → Fin 2) (w : ℕ → Fin 3)
    (h : ∀ j, p.digit (w j) = p.bit (u j) - p.bit (v j)) (n : ℕ) :
    wordMap p.model.S n w 0 =
      wordMap p.binary.S n u 0 - wordMap p.binary.S n v 0 := by
  induction n generalizing u v w with
  | zero => simp [wordMap]
  | succ n ih =>
    simp only [wordMap]
    change p.digit (w 0) + p.d * wordMap p.model.S n (tail w) 0 =
      p.bit (u 0) + p.d * wordMap p.binary.S n (tail u) 0 -
      (p.bit (v 0) + p.d * wordMap p.binary.S n (tail v) 0)
    rw [h 0, ih (tail u) (tail v) (tail w) (fun j => h (j+1))]
    ring

theorem difference_of_streams (u v : ℕ → Fin 2) (w : ℕ → Fin 3)
    (h : ∀ j, p.digit (w j) = p.bit (u j) - p.bit (v j)) :
    p.model.code w = p.binary.code u - p.binary.code v := by
  have ht : Tendsto (fun n => wordMap p.model.S n w 0) atTop (𝓝 (p.model.code w)) :=
    p.model.prefix_tendsto w
  simp_rw [p.prefix_difference u v w h] at ht
  exact tendsto_nhds_unique ht ((p.binary.prefix_tendsto u).sub (p.binary.prefix_tendsto v))

def high (j : Fin 3) : Fin 2 := if j.val = 2 then 1 else 0
def low (j : Fin 3) : Fin 2 := if j = 0 then 1 else 0
def subtractDigit (j k : Fin 2) : Fin 3 := if j = k then 1 else if j = 1 then 2 else 0

theorem split_digit (j : Fin 3) :
    p.digit j = p.bit (high j) - p.bit (low j) := by
  fin_cases j <;> norm_num [digit,bit,high,low]

theorem join_digit (j k : Fin 2) :
    p.digit (subtractDigit j k) = p.bit j - p.bit k := by
  fin_cases j <;> fin_cases k <;> norm_num [digit,bit,subtractDigit]

/-- Both directions matter. No coding of a difference is lost when the two
copies of the middle digit are merged. -/
theorem mem_difference (z : ℝ) : z ∈ p.F ↔ ∃ x ∈ p.K, ∃ y ∈ p.K, z = x - y := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_, ⟨high ∘ w,rfl⟩, _, ⟨low ∘ w,rfl⟩,
      p.difference_of_streams _ _ w (fun j => p.split_digit (w j))⟩
  · rintro ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩
    exact ⟨fun j => subtractDigit (u j) (v j),
      p.difference_of_streams u v _ (fun j => p.join_digit (u j) (v j))⟩

theorem collision_iff (t : ℝ) :
    t ∈ p.collisions ↔ ∃ x ∈ p.F, x ≠ 0 ∧ t*x ∈ p.F := by
  constructor
  · intro h
    change ¬ InjOn (proj t) p.dust at h
    unfold InjOn at h
    push Not at h
    obtain ⟨⟨a,b⟩,hab,⟨c,d⟩,hcd,he,hne⟩ := h
    change a + t*b = c + t*d at he
    refine ⟨b-d, (p.mem_difference _).mpr ⟨b,hab.2,d,hcd.2,rfl⟩, ?_, ?_⟩
    · intro h0
      have hbd := sub_eq_zero.mp h0
      rw [hbd] at he
      exact hne (Prod.ext (add_right_cancel he) hbd)
    · exact (p.mem_difference _).mpr ⟨c,hcd.1,a,hab.1,by linarith⟩
  · rintro ⟨x,hx,hne,ht⟩ hinj
    obtain ⟨b,hb,d,hd,he⟩ := (p.mem_difference _).mp hx
    obtain ⟨c,hc,a,ha,he'⟩ := (p.mem_difference _).mp ht
    rw [he] at he'
    have h : proj t (a,b) = proj t (c,d) := by simp only [proj]; linarith
    have hh : (a,b) = (c,d) := hinj ⟨ha,hb⟩ ⟨hc,hd⟩ h
    exact hne (by rw [he, show b = d from congrArg Prod.snd hh, sub_self])

theorem compactK : IsCompact p.K :=
  isCompact_range (TrueCylinderGeometry.code_continuous p.binary)

theorem compactF : IsCompact p.F :=
  isCompact_range (TrueCylinderGeometry.code_continuous p.model)

theorem carries : ∀ᵐ z ∂p.raw, z ∈ p.F := by
  rw [p.raw_eq, codedLaw]
  exact (ae_map_iff p.model.code_measurable.aemeasurable
    (show MeasurableSet {z : ℝ | z ∈ p.F} from p.compactF.measurableSet)).mpr
      (ae_of_all _ fun w => ⟨w,rfl⟩)

end CornerProjection.Ratio
