import CutOverlaps.ProjectionMode

/-! A law-dependent but bounded score, constant on each ambient
fine cell. It is inexpensive under its model and detects the lower
information of every competing law on the unit cell. -/
noncomputable section
open Finset MeasureTheory
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet
open Transfer Cells

variable {K : Type*} [Fintype K]
variable {F : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype F] (P : Measure F) [IsProbabilityMeasure P]
    (X : F → Space K) (k : ℕ) (δ : ℝ)

theorem density_ok {I : Type*} (f : F → I) : Tariff.Valid (density P f) := by
  constructor
  · exact fun _ => measureReal_nonneg
  intro S
  have e : ∑ i ∈ univ.image f, density P f i = 1 := by
    simpa only [integral_const,probReal_univ,one_smul,mul_one] using
      (pool P f (fun _ => 1)).symm
  have z : ∑ i ∈ S, density P f i = ∑ i ∈ S ∩ univ.image f, density P f i := by
    symm
    apply sum_subset inter_subset_left
    intro i hi bad
    have h : {x | f x = i} = ∅ := by
      ext x
      have ne : f x ≠ i := fun eq => bad (mem_inter.mpr ⟨hi,mem_image.mpr
        ⟨x,mem_univ _,eq⟩⟩)
      simp [ne]
    rw [density,h,measureReal_empty]
  rw [z]
  exact (sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun _ _ _ => measureReal_nonneg)).trans_eq e

theorem own_score {I : Type*} (f : F → I) (L : ℝ) :
    (∫ i, Tariff.capped L (density P f (f i)) ∂P) ≤ price P f := by
  rw [priced]
  apply integral_mono_ae Integrable.of_finite Integrable.of_finite
  have h : ∀ᵐ i ∂P, 0 < density P f (f i) := Kernel.live (label f) P
  filter_upwards [h] with i hi
  rw [Tariff.capped,if_pos hi]
  exact min_le_left _ _

def symbol (k : ℕ) (u : Mode K) (x : Space K) :=
  (Natural.grid K).cell k (view u (snap k x))

def capScore (K : Type*) [Fintype K] (k : ℕ) (δ : ℝ) :=
  Tariff.limit K k + 2*δ*k + k

def quote (z : Space K) :=
  let u := chosen P X k δ
  Tariff.capped (Tariff.limit K k)
    (density P (fun i => symbol k u (X i)) (symbol k u z)) + bonus k δ u

theorem quote_same {x y : Space K} (h : mesh (2^k) x = mesh (2^k) y) :
    quote P X k δ x = quote P X k δ y := by
  have eq : (Natural.grid K).cell k x = (Natural.grid K).cell k y := by
    funext j
    simpa only [Natural.label,mesh,Nat.cast_pow,Nat.cast_ofNat] using congrFun h j
  simp only [quote,symbol,snap,eq]

theorem score_one (hd : 0 ≤ δ) : 1 ≤ capScore K k δ :=
  (Tariff.one_le k).trans (le_trans
    (le_add_of_nonneg_right (show 0 ≤ 2*δ*k by positivity))
    (le_add_of_nonneg_right (Nat.cast_nonneg k)))

theorem score_range (hd : 0 ≤ δ) (z : Space K) :
    0 ≤ quote P X k δ z ∧ quote P X k δ z ≤ capScore K k δ := by
  let u := chosen P X k δ
  have h := density_ok P (fun i => symbol k u (X i))
  have b := Tariff.clipped (zero_le_one.trans (Tariff.one_le (K := K) k))
    (h.1 (symbol k u z)) (h.le_one _)
  have ds : 0 ≤ 2*δ*k := by positivity
  have nk : (0:ℝ) ≤ k := by positivity
  change 0 ≤ _ + bonus k δ u ∧ _ + bonus k δ u ≤ _
  rw [bonus,capScore]
  split <;> constructor <;> linarith only [b.1,b.2,ds,nk]

theorem quote_upper :
    (∫ i, quote P X k δ (X i) ∂P) + directionLoss P X k δ ≤
      H P k X + 2*δ*k + (1+blur K) := by
  let u := chosen P X k δ
  have cheap := own_score P (fun i => symbol k u (X i)) (Tariff.limit K k)
  have near := H_close P k (fun i => view u (snap k (X i))) (fun i => view u (X i))
    (fun i => by rw [dist_comm]; exact view_near _ _ _)
  have e : H P k (fun i => view u (X i)) + bonus k δ u ≤
      H P k X - directionLoss P X k δ + 2*δ*k + 1 := chosen_price P X k δ
  let f i := symbol k u (X i)
  change (∫ i, Tariff.capped (Tariff.limit K k) (density P f (f i)) + bonus k δ u ∂P) + _ ≤ _
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const,probReal_univ,one_smul]
  change (∫ i, Tariff.capped (Tariff.limit K k) (density P f (f i)) ∂P) ≤
    H P k (fun i => view u (snap k (X i))) at cheap
  linarith only [cheap,near,e]

end CutOverlaps.Dictionary.Packet
