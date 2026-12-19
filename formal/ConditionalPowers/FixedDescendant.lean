import ConditionalPowers.FirstGoodCylinders
import ConditionalPowers.RawCylinderBand
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace ConditionalPowers.FixedDescendant
open TransferStops FirstGoodCylinders OrdinaryStop RawCylinderBand BandDeletion
variable {I : Type*} {A : I→Type*}

theorem elapsed_upper {E : Type*} (d : E→ℝ) (z : ℕ→E) (B : ℝ) (h : ∀ e,d e≤B) (n : ℕ) :
    elapsed d z n ≤ n*B := by
  unfold elapsed
  exact (Finset.sum_le_sum fun i _ => h (z i)).trans_eq (by simp)

theorem recognizes (v : Rect A) (d : ∀ i,A i→ℝ) (t : I→ℝ) (N : I→ℕ)
    (hN : ∀ i x,t i≤elapsed (d i) x (N i)) (pad : ∀ i,A i) (B : ℝ) (hB : 0<B)
    (hd : ∀ i e,d i e≤B) (ht : ∀ i,((v i).length:ℝ)*B≤t i) :
    ∀ x y : Addr A, read d t N hN pad x = read d t N hN pad y →
      (x ∈ rectangle v ↔ y ∈ rectangle v) := by
  have hlen (i) (x : Addr A) : (v i).length ≤ cutIndex (d i) (t i) (N i) (hN i) (x i) := by
    have h := (ht i).trans ((cutIndex_hits (d i) (t i) (N i) (hN i) (x i)).trans
      (elapsed_upper (d i) (x i) B (hd i) _))
    exact_mod_cast le_of_mul_le_mul_right h hB
  intro x y h
  have H (i) (j : Fin (v i).length) : x i j=y i j := by
    have he := congrArg ((x i) ∈ ·) (stop_fiber (d i) (t i) (N i) (hN i) (pad i) (y i))
    exact (Iff.of_eq he).mp (congrFun h i) ⟨j,j.isLt.trans_le (hlen i y)⟩
  exact ⟨fun hx i j => (H i j).symm.trans (hx i j),fun hy i j => (H i j).trans (hy i j)⟩

theorem late [Fintype I] (v : Rect A) (B : ℝ) (hB : 0≤B) :
    ∀ᶠ j : ℕ in atTop, ∀ u : ℝ, u≤1/2 → ∀ i,((v i).length:ℝ)*B ≤
      (1-u)*((j:ℝ)*Real.log 2) := by
  classical
  let n := Finset.univ.sup fun i => (v i).length
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨N,hN⟩ := exists_nat_ge (2*(n:ℝ)*B/Real.log 2)
  filter_upwards [eventually_ge_atTop N] with j hj
  intro u hu i
  have hi : (v i).length≤n := Finset.le_sup (f:=fun i => (v i).length) (Finset.mem_univ _)
  have h₁ := (div_le_iff₀ hl).mp (hN.trans (show (N:ℝ)≤j by exact_mod_cast hj))
  have h₂ : 0≤(j:ℝ)*Real.log 2 := mul_nonneg (Nat.cast_nonneg _) hl.le
  exact (mul_le_mul_of_nonneg_right (show ((v i).length:ℝ)≤n by exact_mod_cast hi) hB).trans
    ((show (n:ℝ)*B ≤ (1/2)*((j:ℝ)*Real.log 2) by linarith).trans (mul_le_mul_of_nonneg_right (by linarith) h₂))

/-- A whole selected descendant is a union of actually observed fine fibres.
The bound is by the total original fine bands, not by a cardinality factor. -/
theorem selected_le {X V J : Type*} [MeasurableSpace X] [MeasurableSpace J]
    [MeasurableSingletonClass J] [Fintype J]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure X) [IsFiniteMeasure μ]
    (F : X→V) (hF : Measurable F) (f : X→J) (hf : Measurable f)
    (S : Set X) (h : ∀ x y, f x=f y → (x∈S ↔ y∈S))
    (K : V→ℂ) (hK : Measurable K) (B : ℝ) (hB : ∀ x, ‖K x‖≤B) :
    bandNorm K ((μ.restrict S).map F) ≤ ∑ j, bandNorm K (restrictedObs μ F f j) := by
  classical
  let p := fun j : J => decide (∃ x ∈ S, f x=j)
  let a := fun x : X => p (f x)
  have he : a ⁻¹' {true} = S := by
    ext x
    constructor
    · intro hx
      change decide (∃ y ∈ S, f y=f x) = true at hx
      obtain ⟨y,hy,he⟩ := of_decide_eq_true hx
      exact (h y x he).mp hy
    · intro hx; exact decide_eq_true ⟨x,hx,rfl⟩
  have hh := coarse_le_fine μ F hF a f hf p (fun _ => rfl) K hK B hB {true}
  rw [Finset.sum_singleton] at hh
  change bandNorm K ((μ.restrict (a ⁻¹' {true})).map F) ≤ _ at hh
  rw [he] at hh
  exact hh.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => zero_le _)
end ConditionalPowers.FixedDescendant
