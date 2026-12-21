import CutOverlaps.FrameInvoice

/-! A finite Kraft inequality with an unbounded alphabet. A coarse
exponential code insures any proposed code, so only its capped part
has to pass through the change of law. -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Tariff
open Packet

variable {I K : Type*} [Fintype K]

def Valid (w : I → ℝ) := (∀ a, 0 ≤ w a) ∧ ∀ S : Finset I, ∑ a ∈ S, w a ≤ 1

theorem Valid.le_one {w : I → ℝ} (h : Valid w) (a : I) : w a ≤ 1 := by
  simpa using h.2 {a}

theorem valid_atom (p : Law I) : Valid p.atom := by
  constructor
  · intro a
    exact sum_nonneg fun j _ => by split <;> [exact (p.positive j).le;exact le_rfl]
  intro S
  unfold Law.atom
  rw [sum_comm]
  have one := p.integrate (fun _ => (1:ℝ))
  simp only [integral_const,probReal_univ,one_smul,mul_one] at one
  refine le_trans ?_ one.ge
  exact sum_le_sum fun i _ => by
    simp only [sum_ite_eq]
    split <;> [exact le_rfl;exact (p.positive i).le]

def capped (L p : ℝ) := if 0 < p then min (bits p) L else L

theorem clipped {L p : ℝ} (hn : 0 ≤ L) (hp : 0 ≤ p) (h : p ≤ 1) :
    0 ≤ capped L p ∧ capped L p ≤ L := by
  unfold capped
  split
  · exact ⟨le_min (bits_nonneg hp h) hn,min_le_right _ _⟩
  exact ⟨hn,le_rfl⟩

def code (D : ℕ) (z : K → ℤ) := ∏ i, lengthCode (2^D) (z i)

theorem code_pos (D : ℕ) (z : K → ℤ) : 0 < code D z :=
  prod_pos fun _ _ => length_positive (by positivity) _

theorem valid_code (D : ℕ) : Valid (code D : (K → ℤ) → ℝ) := by
  refine ⟨fun z => (code_pos D z).le,fun S => ?_⟩
  let box := fun i : K => S.image (fun f => f i)
  have h : S ⊆ Fintype.piFinset box :=
    fun _ hx => Fintype.mem_piFinset.mpr fun _ => mem_image_of_mem _ hx
  refine (sum_le_sum_of_subset_of_nonneg h (fun z _ _ => (code_pos D z).le)).trans ?_
  rw [show (∑ z ∈ Fintype.piFinset box, code D z) =
      ∏ i, ∑ n ∈ box i, lengthCode (2^D) n from
      (prod_univ_sum box (fun _ => lengthCode (2^D))).symm]
  apply prod_le_one
  · exact fun _ _ => sum_nonneg fun n _ => (length_positive (by positivity) n).le
  exact fun _ _ => length_sum (one_le_pow₀ (by norm_num)) _

def width (K : Type*) [Fintype K] (D : ℕ) := (Fintype.card K:ℝ)*(D+2:ℝ)
def limit (K : Type*) [Fintype K] (D : ℕ) := width K D + 1
def size (z : K → ℤ) := ∑ i, |(z i:ℝ)|/Real.log 2

theorem size_nn (z : K → ℤ) : 0 ≤ size z :=
  sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) log_two_pos.le

theorem one_le (D : ℕ) : 1 ≤ limit K D := by
  rw [limit]
  exact le_add_of_nonneg_left (by unfold width; positivity)

theorem code_length (D : ℕ) (z : K → ℤ) :
    bits (code D z) = width K D + size z/2^D := by
  have e : bits (code D z) = ∑ i, bits (lengthCode (2^D) (z i)) := by
    simp only [bits,code,Real.log_prod (fun i _ => (length_positive (show 0 < (2:ℝ)^D by positivity) (z i)).ne'),
      ←sum_neg_distrib,sum_div]
  rw [e]
  have log : Real.log ((2:ℝ)^D)/Real.log 2 = D := by
    rw [Real.log_pow,mul_div_cancel_right₀ _ log_two_pos.ne']
  simp only [length_bits (show 0 < (2:ℝ)^D by positivity),log,sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul,width,size,sum_div]
  congr 1
  · ring
  exact sum_congr rfl fun _ _ => by ring

theorem coarse_free (D : ℕ) (z : K → ℤ) :
    capped (limit K D) (code 0 z) ≤ width K 0 + size z := by
  rw [capped,if_pos (code_pos 0 z),code_length,pow_zero,div_one]
  exact min_le_left _ _

theorem mixed {w : (K → ℤ) → ℝ} (ok : Valid w) (z : K → ℤ) (D : ℕ) :
    bits ((w z + code D z)/2) ≤
      1 + capped (limit K D) (w z) + size z/2^D := by
  have pos := code_pos D z
  have a := ok.1 z
  have b : 0 < w z + code D z := add_pos_of_nonneg_of_pos a pos
  have e : bits ((w z + code D z)/2) = 1 + bits (w z + code D z) := by
    rw [bits,bits,Real.log_div b.ne' (by norm_num)]
    have := log_two_pos
    field_simp
    ring
  have cheap : bits (w z + code D z) ≤ limit K D + size z/2^D := by
    refine (Angles.bits_mono pos (le_add_of_nonneg_left a)).trans ?_
    rw [code_length,limit]
    linarith only
  rw [e,add_assoc,add_le_add_iff_left,capped]
  split
  · rename_i p
    rw [←min_add_add_right]
    exact le_min ((Angles.bits_mono p (le_add_of_nonneg_right pos.le)).trans
      (le_add_of_nonneg_right (div_nonneg (size_nn z) (by positivity)))) cheap
  exact cheap

variable {F : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype F] (P : Measure F) [IsProbabilityMeasure P] (Z : F → K → ℤ)

theorem estimate {w : (K → ℤ) → ℝ} (ok : Valid w) (D : ℕ) :
    price P Z ≤ 1 + (∫ x, capped (limit K D) (w (Z x)) ∂P) +
      (∫ x, size (Z x) ∂P)/2^D := by
  let q := fun z => (w z + code D z)/2
  have p (z) : 0 < q z := half_pos (add_pos_of_nonneg_of_pos (ok.1 z) (code_pos D z))
  have k (S : Finset (K → ℤ)) : ∑ z ∈ S, q z ≤ 1 := by
    unfold q
    rw [←sum_div,sum_add_distrib]
    linarith only [ok.2 S,(valid_code (K := K) D).2 S]
  refine (subcode P Z q p (k _)).trans ?_
  have e := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite
    (fun x => mixed ok (Z x) D)
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,integral_div,
    integral_const,probReal_univ,one_smul] at e
  exact e

theorem direct :
    price P Z ≤ width K 0 + ∫ x, size (Z x) ∂P := by
  have h := subcode P Z (code 0) (code_pos 0) ((valid_code 0).2 _)
  simp_rw [code_length,pow_zero,div_one] at h
  rwa [integral_add Integrable.of_finite Integrable.of_finite,
    integral_const,probReal_univ,one_smul] at h

end CutOverlaps.Dictionary.Tariff
