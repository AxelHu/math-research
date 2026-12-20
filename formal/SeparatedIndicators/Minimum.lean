import SeparatedIndicators.Arc
import SeparatedIndicators.FlatValue

/-!
The two values of the discrete obstacle minimum. Both statements
contain a feasible vector and the universal lower bound.
-/

noncomputable section
namespace SeparatedIndicators.Obstacle

def allowed (n : ℕ) (h : ℝ) (r : ℕ → ℝ) :=
  r 0 = 0 ∧ r n = 0 ∧ ∀ i ≤ n, 0 ≤ r i ∧ r i ≤ h

theorem arc_allowed {n : ℕ} {δ h : ℝ} (hd : 0 ≤ δ)
    (hc : δ*(↑(n^2/4 : ℕ) : ℝ) ≤ 2*h) : allowed n h (arc n δ) := by
  refine ⟨by simp [arc],by simp [arc],?_⟩
  intro i hi
  have he : i*(n-i)*4 ≤ n^2 := by
    have hh : (i:ℝ)*↑(n-i : ℕ)*4 ≤ (n:ℝ)^2 := by
      rw [Nat.cast_sub hi]
      nlinarith only [sq_nonneg ((n:ℝ)-2*i)]
    exact_mod_cast hh
  have hl : i*(n-i) ≤ n^2/4 := (Nat.le_div_iff_mul_le (by norm_num)).mpr he
  have hf : (i:ℝ)*↑(n-i : ℕ) ≤ ↑(n^2/4 : ℕ) := by exact_mod_cast hl
  rw [Nat.cast_sub hi] at hf
  unfold arc
  have hu : (i:ℝ) ≤ (n:ℝ) := by exact_mod_cast hi
  constructor
  · exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hu)) (by norm_num)
  · linarith only [hc,mul_le_mul_of_nonneg_left hf hd]

theorem drop_monotone {δ p : ℝ} (hd : 0 ≤ δ) (hp : 0 ≤ p) :
    Monotone (dropAt δ p) := by
  refine monotone_nat_of_le_succ ?_
  intro i
  unfold dropAt
  push_cast
  linarith only [mul_nonneg hd (Nat.cast_nonneg (α := ℝ) i),hp]

theorem flat_allowed {n m : ℕ} {δ h p : ℝ}
    (hw : 2*m ≤ n) (hd : 0 ≤ δ) (hp : 0 ≤ p) (he : dropAt δ p m = h) :
    allowed n h (flat n m δ h p) := by
  have hz : flat n m δ h p 0 = 0 := by
    rw [flat,Nat.sub_zero,edge_zero δ p (show m ≤ n by omega),edge,Nat.sub_zero,he]
    ring
  have hn : flat n m δ h p n = 0 := by
    rw [flat,Nat.sub_self,edge_zero δ p (show m ≤ n by omega),edge,Nat.sub_zero,he]
    ring
  refine ⟨hz,hn,?_⟩
  intro i _
  have hb (j : ℕ) : edge δ p m j ≤ h :=
    (drop_monotone hd hp (Nat.sub_le m j)).trans_eq he
  unfold flat
  constructor
  · by_cases hi : m ≤ i
    · rw [edge_zero δ p hi]
      linarith only [hb (n-i)]
    · rw [edge_zero δ p (show m ≤ n-i by omega)]
      linarith only [hb i]
  · linarith only [edge_pos hd hp m i,edge_pos hd hp m (n-i)]

def exactMinimum (n : ℕ) (δ h q : ℝ) :=
  (∃ r, allowed n h r ∧ action n δ h r = q) ∧
  ∀ v, allowed n h v → q ≤ action n δ h v

theorem short_minimum {n : ℕ} {δ h : ℝ} (hd : 0 ≤ δ)
    (hc : δ*(↑(n^2/4 : ℕ) : ℝ) ≤ 2*h) :
    exactMinimum n δ h (2*δ*n*h-δ^2*n*((n:ℝ)^2-1)/12) := by
  refine ⟨⟨arc n δ,arc_allowed hd hc,arc_value n δ h⟩,?_⟩
  rintro v ⟨h0,hn,hv⟩
  rw [← arc_value n δ h]
  exact arc_minimum h0 hn (fun i hi => (hv i hi).2)

theorem long_minimum {n m : ℕ} {δ h : ℝ}
    (hd : 0 ≤ δ) (hm : 0 < m) (hw : 2*m ≤ n)
    (hl : δ*m*((m:ℝ)-1) ≤ 2*h) (hu : 2*h ≤ δ*m*((m:ℝ)+1))
    (hj : 2*m = n → 2*h ≤ δ*(m:ℝ)^2) :
    exactMinimum n δ h (2*δ*m*h+2*h^2/m-δ^2*m*((m:ℝ)^2-1)/6) := by
  let p : ℝ := h/m-δ*((m:ℝ)-1)/2
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have he : dropAt δ p m = h := by
    unfold p dropAt
    field_simp
    ring
  have hp : 0 ≤ p := by
    unfold p
    rw [sub_nonneg,le_div_iff₀ hm']
    linarith only [hl]
  have hc : p ≤ δ := by
    unfold p
    rw [sub_le_iff_le_add,div_le_iff₀ hm']
    linarith only [hu]
  have hb : 2*m = n → 2*p ≤ δ := by
    intro hh
    change 2*(h/m-δ*((m:ℝ)-1)/2) ≤ δ
    field_simp
    linarith only [hj hh]
  refine ⟨⟨flat n m δ h p,flat_allowed hw hd hp he,flat_value hm hw he⟩,?_⟩
  rintro v ⟨h0,hn,hv⟩
  rw [← flat_value hm hw he]
  exact flat_minimum hw hd hc hb he h0 hn (fun i hi => (hv i hi).2)

end SeparatedIndicators.Obstacle
