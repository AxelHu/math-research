import PriorityChains.Rigidity

/-!
The equal-height specialization. The recursion assigns a prescribed
mass to every label of the same remaining set size. Thus the terminal
budget and the value of the upper bound can both be evaluated by size.
-/

noncomputable section
namespace PriorityChains
open Finset MeasureTheory ThreeIndicators.Priority

def load (k : ℕ) (f : ℝ → ℝ) (s : ℝ) := k*f k/s

def squareSum : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, _, _ => 0
  | k+1, f, s => (load (k+1) f s)^2 +
      squareSum k (step f (k+1)) (s/(k+1))

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

def prescribed (μ : Measure Ω) (T : ι → Set Ω) :
    ℕ → Finset ι → (ℝ → ℝ) → ℝ → Prop
  | 0, _, _, _ => True
  | k+1, S, f, s => ∀ i ∈ S,
    μ.real (available T (i,S)) = load (k+1) f s ∧
      prescribed μ T k (S.erase i) (step f (k+1)) (s/(k+1))

omit [Fintype ι] [DecidableEq ι] in
theorem total_ones (S : Finset ι) : total (fun _ => (1:ℝ)) S = S.card := by
  simp [total]

omit [Fintype ι] in
theorem bound_uniform (k : ℕ) {S : Finset ι} (hk : S.card = k) (f : ℝ → ℝ)
    {s : ℝ} (hs : s ≠ 0) :
    bound (fun _ => 1) (fun _ => 1) k S f = s^2*squareSum k f s := by
  induction k generalizing S f s with
  | zero => simp [bound,squareSum]
  | succ k ih =>
    have hn : (k:ℝ)+1 ≠ 0 := by positivity
    have he (i : ι) (hi : i ∈ S) : (S.erase i).card = k := by
      rw [card_erase_of_mem hi,hk,Nat.succ_sub_one]
    have hi (i : ι) (hi : i ∈ S) := ih (he i hi) (step f (k+1)) (div_ne_zero hs hn)
    rw [bound,total_ones,hk,Nat.cast_succ,squareSum]
    simp only [one_mul,one_pow]
    let a := (s/((k:ℝ)+1))^2*squareSum k (step f (k+1)) (s/(k+1))
    refine Eq.trans (sum_congr rfl (g := fun _ => ((f (k+1))^2+a)/(1/((k:ℝ)+1))) ?_) ?_
    · intro i hi'
      unfold a
      rw [hi i hi']
    unfold a
    rw [sum_const,hk,nsmul_eq_mul,Nat.cast_succ,load,Nat.cast_succ]
    field_simp

theorem exact_uniform (μ : Measure Ω) (T : ι → Set Ω) (k : ℕ)
    {S : Finset ι} (hk : S.card = k) (f : ℝ → ℝ) {s : ℝ} (hs : s ≠ 0) (D : ℝ) :
    exactTree μ T (fun _ => 1) (fun _ => 1) k S f s D ↔
      prescribed μ T k S f s ∧ D = squareSum k f s := by
  induction k generalizing S f s D with
  | zero => simp [exactTree,prescribed,squareSum]
  | succ k ih =>
    have hn : (k:ℝ)+1 ≠ 0 := by positivity
    have he (i : ι) (hi : i ∈ S) : (S.erase i).card = k := by
      rw [card_erase_of_mem hi,hk,Nat.succ_sub_one]
    have hi (i : ι) (hi : i ∈ S) := ih (he i hi) (step f (k+1))
      (div_ne_zero hs hn) (D-(μ.real (available T (i,S)))^2)
    have hm (b : ℝ) : f (k+1) = (s/((k:ℝ)+1))*b ↔ b = load (k+1) f s := by
      rw [load,Nat.cast_succ]
      field_simp
      constructor <;> intro h <;> linarith only [h]
    rw [exactTree,prescribed,squareSum]
    simp only [total_ones,hk,Nat.cast_succ,← mul_div_assoc,mul_one,div_one,one_mul,hm]
    constructor
    · intro h
      constructor
      · exact fun i ht => ⟨(h i ht).1,((hi i ht).mp (h i ht).2).1⟩
      · obtain ⟨i,ht⟩ := card_pos.mp (show 0 < S.card by rw [hk]; exact Nat.succ_pos k)
        have hb := ((hi i ht).mp (h i ht).2).2
        rw [(h i ht).1] at hb
        linarith only [hb]
    · rintro ⟨ha,hb⟩ i ht
      refine ⟨(ha i ht).1,(hi i ht).mpr ⟨(ha i ht).2,?_⟩⟩
      rw [(ha i ht).1]
      linarith only [hb]

theorem uniform_iff [Nonempty ι] {μ : Measure Ω} [IsFiniteMeasure μ] {T : ι → Set Ω}
    (hT : ∀ i, MeasurableSet (T i)) (hd : 0 < sSup (costs μ 2 (fun _ => 1) T)) :
    (numeratorRoot μ T (fun _ => 1))^2 / sSup (costs μ 2 (fun _ => 1) T) =
      squareSum (Fintype.card ι) kernel 1 ↔
    ∃ s ≠ 0, prescribed μ T (Fintype.card ι) univ kernel s := by
  have hb := bound_uniform _ (card_univ (α := ι)) kernel one_ne_zero
  rw [one_pow,one_mul] at hb
  rw [← hb,ratio_eq_iff (fun _ => zero_lt_one) (fun _ => zero_lt_one) hT hd]
  constructor
  · rintro ⟨s,D,hs,he⟩
    exact ⟨s,hs,((exact_uniform μ T _ card_univ kernel hs D).mp he).1⟩
  · rintro ⟨s,hs,hp⟩
    exact ⟨s,_,hs,(exact_uniform μ T _ card_univ kernel hs _).mpr ⟨hp,rfl⟩⟩

end PriorityChains
