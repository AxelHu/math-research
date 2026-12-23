import CutOverlaps.ClockPacketPoint
import CutOverlaps.IndexedSignal
import CutOverlaps.Flags

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open scoped Classical
open Decision

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : Set Ω} (mT : MeasurableSet T) (Y : Cells Ω) {m : ℕ}

/-- Recording Y only off the event T. No measurability structure
on the original set of labels is needed. -/
def erase (T : Set Ω) (Y : Cells Ω) (x : Ω) := if x ∈ T then none else some (Y.atPoint x)

theorem flag_eq (x y : Ω) : y ∈ (flag T mT).atPoint x ↔ (y ∈ T ↔ x ∈ T) := by
  by_cases h : x ∈ T <;> simp [flag,h]

theorem index_erase : Indexing ((flag T mT).pair Y) (erase T Y) := by
  intro x y h
  unfold erase
  rw [(flag_eq mT x y).mp h.1, Y.stable h.2]

def backup := Signal.recording (index_erase mT Y)

theorem backup_good {x y : Ω} (hx : x ∈ T) :
    y ∈ (backup mT Y).atPoint x ↔ y ∈ T := by
  change erase T Y y = erase T Y x ↔ _
  simp [erase,hx]

theorem backup_bad {x y : Ω} (hx : x ∉ T) (h : y ∈ (backup mT Y).atPoint x) :
    y ∈ Y.atPoint x := by
  change erase T Y y = erase T Y x at h
  by_cases hy : y ∈ T
  · simp [erase,hx,hy] at h
  have e : Y.atPoint y = Y.atPoint x := by simpa [erase,hx,hy] using h
  rw [←e]
  exact Y.mem _

theorem backup_relative (R : Cells Ω) (pos : 0 < m) (all : Lists Y R m) :
    entropy μ univ (backup mT Y) R ≤ 1 + μ.real Tᶜ * bits (1/m) := by
  let F := flag T mT
  have one : entropy μ univ F R ≤ 1 := by
    simpa only [probReal_univ] using binary_bound μ F R (flag_size mT)
  have few : Lists (backup mT Y) (R.pair F) m := by
    intro x
    by_cases hx : x ∈ T
    · refine ⟨{T},by simpa using pos,?_⟩
      intro y hy
      have yt := ((flag_eq mT x y).mp hy.2).mpr hx
      exact Finset.mem_singleton.mpr (Set.ext fun _ => backup_good mT Y yt)
    obtain ⟨t,h,cov⟩ := all x
    refine ⟨t.image (fun a => a ∩ Tᶜ),Finset.card_image_le.trans h,?_⟩
    intro y hy
    have yt : y ∉ T := fun g => hx (((flag_eq mT x y).mp hy.2).mp g)
    refine Finset.mem_image.mpr ⟨_,cov y hy.1,?_⟩
    ext z
    change z ∈ Y.atPoint y ∩ Tᶜ ↔ erase T Y z = erase T Y y
    constructor
    · rintro ⟨hit,nt⟩
      simp only [erase,if_neg (show z ∉ T from nt),if_neg yt,Y.stable hit]
    intro hit
    refine ⟨backup_bad mT Y yt hit,?_⟩
    change z ∉ T
    intro tin
    simp [erase,yt,tin] at hit
  have free : ∀ x ∉ Tᶜ, (R.pair F).atPoint x ⊆ (backup mT Y).atPoint x := by
    intro x hx y h
    have ht := notMem_compl_iff.mp hx
    exact (backup_good mT Y ht).mpr (((flag_eq mT x y).mp h.2).mpr ht)
  exact (Shared.signal μ _ R F).trans ((add_le_add (few.rare μ pos free) one).trans_eq (add_comm _ _))

theorem except_relative (R : Cells Ω) (pos : 0 < m) (all : Lists Y R m)
    (t : ℝ)
    (h : entropy μ univ Y (R.pair (backup mT Y)) ≤ t) :
    entropy μ univ Y R ≤ t + (1 + μ.real Tᶜ * bits (1/m)) := by
  exact (Shared.signal μ _ _ (backup mT Y)).trans (add_le_add h
    (backup_relative μ mT Y R pos all))

open Phase Components

theorem range_digit (v : ℕ) {x : ℝ} (hx : x ∈ Line.segment) :
    0 ≤ digit v 0 x ∧ digit v 0 x < ((2^(v+1):ℕ):ℤ) := by
  have h : x / period v ≤ (2:ℝ)^v := by
    rw [period,tolerance_nat,one_div,inv_pow,div_inv_eq_mul]
    exact mul_le_of_le_one_left (by positivity) hx.2
  have fine := (Int.floor_le (x / period v)).trans h
  have b : ⌊x / period v⌋ ≤ ((2^v:ℕ):ℤ) := by exact_mod_cast fine
  rw [digit,add_zero]
  refine ⟨Int.floor_nonneg.mpr (div_nonneg hx.1 (period_pos v).le),?_⟩
  have d : 0 < ((2^v:ℕ):ℤ) := by positivity
  rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat]
  omega

theorem grid_list {v : ℕ} {g : Ω → ℝ} (inI : ∀ x, g x ∈ Line.segment)
    (read : ∀ x y, y ∈ Y.atPoint x ↔ digit v 0 (g y) = digit v 0 (g x)) :
    Lists Y (blank Ω) (2^(v+1)) := by
  intro _
  let S := fun i : Fin (2^(v+1)) => {u | digit v 0 (g u) = i.val}
  refine ⟨Finset.univ.image S,Finset.card_image_le.trans (by simp),?_⟩
  intro x _
  obtain ⟨lo,hi⟩ := range_digit v (inI x)
  let i : Fin (2^(v+1)) := ⟨(digit v 0 (g x)).toNat,by omega⟩
  refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
  ext y
  change digit v 0 (g y) = ↑(digit v 0 (g x)).toNat ↔ _
  rw [Int.toNat_of_nonneg lo]
  exact (read x y).symm

include mT in
theorem grid_cost {v : ℕ} {g : Ω → ℝ} (inI : ∀ x, g x ∈ Line.segment)
    (read : ∀ x y, y ∈ Y.atPoint x ↔ digit v 0 (g y) = digit v 0 (g x))
    (R : Cells Ω) (near : ∀ x ∈ T, ∀ y ∈ T, y ∈ R.atPoint x → |g x - g y| ≤ period v) :
    entropy μ univ Y R ≤ three + (1 + μ.real Tᶜ * (v+1)) := by
  have b : bits (1/((2^(v+1):ℕ):ℝ)) = v+1 := by
    rw [bits,one_div,Real.log_inv,neg_neg,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,
      mul_div_cancel_right₀ _ log_two_pos.ne',Nat.cast_add,Nat.cast_one]
  rw [← b]
  have all : Lists Y R (2^(v+1)) :=
    (grid_list Y inI read).weaken (fun x => by rw [blank_at]; exact subset_univ _)
  apply except_relative μ mT Y R (by positivity) all
  refine fixed_bill μ read ?_
  intro x y hit
  by_cases hx : x ∈ T
  · exact near x hx y ((backup_good mT Y hx).mp hit.2) hit.1
  exact Phase.close ((read x y).mp (backup_bad mT Y hx hit.2)).symm

end DistinctPressure.PacketGain.Clock
