import CutOverlaps.SevenFree
import CutOverlaps.HistorySetsSemigroup

noncomputable section
open Set Filter Topology MeasureTheory RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.Seven
open History.Sets

variable {A : Type*} [Fintype A] [Nonempty A] {g : A → ℂ → ℂ}

omit [Nonempty A] in
theorem all_words (F : OpenFamily disc g) (n : ℕ) :
    level F n = Finset.univ.image (fun w : Fin n → A => History.Sets.read F (List.ofFn w)) := by
  ext a
  rw [mem_level,Finset.mem_image]
  constructor
  · rintro ⟨w,rfl,rfl⟩
    exact ⟨w.get,Finset.mem_univ _,congrArg _ (List.ofFn_get w)⟩
  rintro ⟨w,_,rfl⟩
  exact ⟨_,List.length_ofFn,rfl⟩

theorem count (F : OpenFamily disc g) (free : Free disc g) (n : ℕ) :
    (level F n).card = (Fintype.card A)^n := by
  have h : Function.Injective (fun w : Fin n → A => History.Sets.read F (List.ofFn w)) :=
    (free.semigroup F).comp List.ofFn_injective
  rw [all_words,Finset.card_image_of_injective _ h,
    Finset.card_univ,Fintype.card_fun,Fintype.card_fin]

omit [Fintype A] in
theorem derivative (ι : A → Letters) (F : OpenFamily disc (fun i => f (ι i)))
    (n : ℕ) (w : Fin n → A) (z : ℂ) (hz : z ∈ disc) :
    deriv (act (History.Sets.read F (List.ofFn w))) z = 1 / (3:ℂ)^n := by
  let v : Path A := MobiusOverlaps.Cuts.extend w
  have eq : act (History.Sets.read F (List.ofFn w)) =ᶠ[𝓝 z]
      fun u => (u + offset n (ι ∘ v)) / (3:ℂ)^n := by
    filter_upwards [F.op.mem_nhds hz] with u hu
    rw [read_word F _ hu]
    apply (eq_div_iff (pow_ne_zero n (by norm_num) : (3:ℂ)^n ≠ 0)).mpr
    have h := expansion ι n v u
    rw [History.composed_word,show block 0 n v = w from read_extend w,mul_comm] at h
    exact h
  rw [eq.deriv_eq]
  exact (((hasDerivAt_id' z).add_const _).div_const _).deriv

theorem weight (ι : A → Letters) {F : OpenFamily disc (fun i => f (ι i))}
    (c : Core F carpet) (n : ℕ) (a : Function.End disc) (ha : a ∈ level F n) :
    scale carpet a = ((3:ℝ)^n)⁻¹ := by
  obtain ⟨z,hz,e,_⟩ := c.realizes ha
  rw [all_words] at ha
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp ha
  rw [e,History.Sets.slope,derivative ι F n w z (c.sub hz),norm_div,norm_one,norm_pow]
  norm_num

theorem partition (ι : A → Letters) {F : OpenFamily disc (fun i => f (ι i))}
    (c : Core F carpet) (free : Free disc (fun i => f (ι i))) (s : ℝ) (n : ℕ) :
    Z carpet F s n = (Fintype.card A:ℝ)^n * (((3:ℝ)^n)⁻¹)^s := by
  unfold Z DistinctPressure.Pressure.part
  rw [Finset.sum_congr rfl (fun a ha => congrArg (fun u : ℝ => u^s) (weight ι c n a ha)),
    Finset.sum_const,nsmul_eq_mul,count F free,Nat.cast_pow]

end CutOverlaps.Seven
