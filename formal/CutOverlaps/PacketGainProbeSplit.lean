import CutOverlaps.PacketGainProbeBits

/-! Near-unit information from a single test. The missed detections
are charged only against the mass of the proposed child. -/

noncomputable section
open MeasureTheory Set CutOverlaps
namespace DistinctPressure.PacketGain.Probe
open Cells Decision

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {P V O F : Cells Ω} {A D E : Set Ω} {β δ ε : ℝ}


private theorem binary_code (d : MeasurableSet D) (a : MeasurableSet A)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (total : p+q=1) :
    entropy μ D (flag A a) (blank Ω) ≤
      μ.real (D ∩ A) * bits p + μ.real (D ∩ Aᶜ) * bits q := by
  have yes := gibbs_atom (show 0 ≤ μ.real (D ∩ A) from measureReal_nonneg)
    (measureReal_mono inter_subset_left) hp.le (fun _ => hp)
  have no := gibbs_atom (show 0 ≤ μ.real (D ∩ Aᶜ) from measureReal_nonneg)
    (measureReal_mono inter_subset_left) hq.le (fun _ => hq)
  have cancel : (μ.real D * p - μ.real (D ∩ A)) / Real.log 2 +
      (μ.real D * q - μ.real (D ∩ Aᶜ)) / Real.log 2 = 0 := by
    rw [←add_div,show μ.real D*p-μ.real (D∩A)+(μ.real D*q-μ.real (D∩Aᶜ)) =
      μ.real D*(p+q)-(μ.real (D∩A)+μ.real (D∩Aᶜ)) by ring,
      total,mul_one,cut_mass μ d a,sub_self,zero_div]
  rw [entropy,flag_row μ d a]
  linarith only [yes,no,cancel]

private theorem error_code (d : MeasurableSet D) (a : MeasurableSet A)
    (m : MeasurableSet E) (read : O.refines (flag E m))
    {p : ℝ} (hp : 0 < p) (small : p ≤ 1/2) :
    entropy μ D (flag A a) O ≤
      (μ.real ((D ∩ Eᶜ) ∩ A) + μ.real ((D ∩ E) ∩ Aᶜ)) * bits p + μ.real D * (4*p) := by
  have h : 0 < 1-p := by linarith only [small]
  have yes := binary_code (μ := μ) (d.inter m) a h hp (by ring)
  have no := binary_code (μ := μ) (d.inter m.compl) a hp h (by ring)
  have u := usual hp.le small
  have y := (mul_le_mul_of_nonneg_left u
    (show 0 ≤ μ.real ((D ∩ E) ∩ A) from measureReal_nonneg)).trans
      (mul_le_mul_of_nonneg_right (measureReal_mono inter_subset_left) (by positivity))
  have n := (mul_le_mul_of_nonneg_left u
    (show 0 ≤ μ.real ((D ∩ Eᶜ) ∩ Aᶜ) from measureReal_nonneg)).trans
      (mul_le_mul_of_nonneg_right (measureReal_mono inter_subset_left) (by positivity))
  have val := entropy_mono μ d (flag A a) read
  rw [←pair_unit (flag E m),flag_on μ d m] at val
  linarith only [val,yes,no,y,n,congrArg (fun x : ℝ => x*(4*p)) (cut_mass μ d m)]

structure Small (β δ ε : ℝ) : Prop where
  pos : 0 < β
  tiny : β ≤ 1/2
  floor : 0 < δ
  little : δ ≤ 1/4
  rate : overhead β ≤ ε
  bound : ε ≤ 1

structure Test (μ : Measure Ω) (O : Cells Ω) (β δ : ℝ) (D A : Set Ω) where
  E : Set Ω
  measurable : MeasurableSet E
  read : O.refines (flag E measurable)
  rare : 2 * μ.real (D ∩ A) ≤ μ.real D
  hit : (1-β) * μ.real (D ∩ A) ≤ μ.real ((D ∩ E) ∩ A)
  false : μ.real ((D ∩ E) ∩ Aᶜ) ≤ δ * μ.real (D ∩ Aᶜ)

theorem Test.split (t : Test μ O β δ D A) (s : Small β δ ε) (d : MeasurableSet D)
    (a : MeasurableSet A) :
    (1-ε) * entropy μ D (flag A a) (blank Ω) ≤
      entropy μ D O (blank Ω) - entropy μ D O (flag A a) + overhead δ * μ.real D := by
  have h := balance μ D (flag A a) (blank Ω) O
  rw [pair_unit,pair_unit] at h
  have dec := entropy_mono μ d O
    (show (flag A a).refines (blank Ω) from fun x => by rw [blank_at]; exact subset_univ _)
  have sum := cut_mass μ d a
  rcases (show 0 ≤ μ.real (D ∩ A) from measureReal_nonneg).eq_or_lt with z | z
  · have zero : entropy μ D (flag A a) (blank Ω) = 0 := by
      have eq : μ.real (D ∩ Aᶜ) = μ.real D := by linarith only [z,sum]
      rw [entropy,flag_row μ d a,←z,eq,zero_mul,sub_self,mul_zero,add_zero]
    rw [zero,mul_zero]
    exact add_nonneg (sub_nonneg.mpr dec)
      (mul_nonneg (overhead_nonneg s.floor.le (by linarith only [s.little])) measureReal_nonneg)
  obtain ⟨p,hp,small,bill⟩ := prediction z t.rare sum s.pos s.floor s.tiny s.little
  have err := error_code (μ := μ) d a t.measurable t.read hp small
  have tot := cut_mass μ (d.inter a) t.measurable
  rw [inter_right_comm D A t.E,inter_right_comm D A t.Eᶜ] at tot
  have miss : μ.real ((D ∩ t.Eᶜ) ∩ A) ≤ β * μ.real (D ∩ A) := by
    linarith only [tot,t.hit]
  have cost := mul_le_mul_of_nonneg_right (add_le_add miss t.false)
    (bits_nonneg hp.le (by linarith only [small]))
  have lower := mul_le_mul_of_nonneg_right s.rate (entropy_nonneg μ d (flag A a) (blank Ω))
  rw [←flag_row μ d a D] at bill
  change _ ≤ overhead β * entropy μ D (flag A a) (blank Ω) + _ at bill
  linarith only [h,err,cost,bill,lower]

end DistinctPressure.PacketGain.Probe
