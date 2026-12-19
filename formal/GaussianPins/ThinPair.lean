import GaussianPins.ThinBanks

/-! The paired systems have M=4(2m+1)(2h+1) digits and inverse
contraction N=25m. Choosing m=5^(bk), h=5^(ak) gives limit 1+a/b. -/
noncomputable section
open Complex Set Metric MeasureTheory Measure
open scoped NNReal ENNReal
namespace GaussianPins.Thin

abbrev Scales := {y : (ℕ × ℕ) × ℕ // 0 < y.1.1 ∧ y.1.1 < y.1.2 ∧ 30 ≤ y.2}
variable (y : Scales)
abbrev a := y.val.1.1
abbrev b := y.val.1.2
abbrev k := y.val.2
def m := 5^(b y*k y)
def h := 5^(a y*k y)
def n := b y*k y + 2
def base := (⟨3,4⟩:ℂ)^(n y)
def N : ℝ := 25*(m y:ℝ)
private lemma basic : 0 < a y ∧ a y < b y ∧ 30 ≤ k y := y.property
lemma large_h : H ≤ h y := by
  have hb := basic y
  have e : 30 ≤ a y*k y := by nlinarith [Nat.mul_le_mul_right (k y) hb.1]
  exact (by decide : H ≤ 5^30).trans (Nat.pow_le_pow_right (by decide) e)
lemma long_m : 4*(H+1) ≤ m y := by
  have hb := basic y
  have e : 30 ≤ b y*k y := by nlinarith [Nat.mul_le_mul_right (k y) (hb.1.trans hb.2.1)]
  exact (by decide : 4*(H+1) ≤ 5^30).trans (Nat.pow_le_pow_right (by decide) e)
lemma half_h : 2*h y ≤ m y := by
  have hb := basic y
  have e : a y*k y + 1 ≤ b y*k y :=
    Nat.mul_lt_mul_of_pos_right hb.2.1 (by omega)
  have hh := Nat.pow_le_pow_right (n:=5) (by decide) e
  rw [pow_succ] at hh; dsimp [h,m]; omega
lemma m_pos : 0 < m y := by unfold m; positivity
lemma h_pos : 0 < h y := by unfold h; positivity
lemma N_gt : 1 < N y := by
  have he : 1 ≤ m y := m_pos y; unfold N; exact_mod_cast (by omega : 1 < 25*m y)
lemma N_power : N y = (5:ℝ)^(n y) := by simp [N,n,m,pow_add]; ring
lemma base_norm : ‖base y‖ = 25*(m y:ℝ) := by
  have hz : ‖(⟨3,4⟩:ℂ)‖ = 5 := by
    have he : ‖(⟨3,4⟩:ℂ)‖^2 = (5:ℝ)^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; norm_num
    nlinarith [norm_nonneg (⟨3,4⟩:ℂ)]
  rw [base,norm_pow,hz]; exact (N_power y).symm
lemma base_res : residue (base y) := (show residue (⟨3,4⟩:ℂ) from
  ⟨0,0,by norm_num,by norm_num⟩).pow _ (by dsimp [n]; omega)
lemma base_lat : lattice (base y) := (show lattice (⟨3,4⟩:ℂ) from ⟨3,4,rfl,rfl⟩).pow _

abbrev M := count (m y) (h y)
def S (B : Bool) := system B (show h y ≤ m y by have := half_h y; omega) (base_norm y) (N_gt y)
lemma counts : N y < (M y:ℝ) ∧ (M y:ℝ) < N y ^ 2 := by
  rw [M,count_eq]; push_cast
  have hh : (5:ℝ) ≤ h y := by exact_mod_cast (show 5 ≤ h y by have := large_h y; dsimp [H] at *; omega)
  have hm : (1:ℝ) ≤ m y := by exact_mod_cast m_pos y
  have eh : 2*(h y:ℝ) ≤ m y := by exact_mod_cast half_h y
  dsimp [N]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ (m y:ℝ) by positivity),
    mul_nonneg (sub_nonneg.mpr eh) (zero_le_one.trans hm), sq_nonneg ((m y:ℝ)-1)]
lemma count_mod : ¬ 5 ∣ M y := by
  have e₁ : 0 < a y*k y := Nat.mul_pos (basic y).1 (by have := basic y; omega)
  have e₂ : 0 < b y*k y := Nat.mul_pos ((basic y).1.trans (basic y).2.1) (by have := basic y; omega)
  have d₁ : 5 ∣ h y := dvd_pow_self _ e₁.ne'
  have d₂ : 5 ∣ m y := dvd_pow_self _ e₂.ne'
  rw [M,count_eq,Nat.dvd_iff_mod_eq_zero]
  simp [Nat.mul_mod,Nat.add_mod,Nat.mod_eq_zero_of_dvd d₁,Nat.mod_eq_zero_of_dvd d₂]
def sigma : ℝ≥0 := ⟨Real.log (M y) / Real.log (N y),
  div_nonneg (Real.log_nonneg (by have := counts y; linarith [N_gt y])) (Real.log_pos (N_gt y)).le⟩
lemma sigma_range : 1 < sigma y ∧ sigma y < 2 := by
  have HN := N_gt y; have hn : 0 < N y := by linarith
  have hm := counts y
  have hc : 0 < (M y:ℝ) := hn.trans hm.1
  change 1 < Real.log (M y)/Real.log (N y) ∧ Real.log (M y)/Real.log (N y) < 2
  constructor
  · exact (one_lt_div (Real.log_pos HN)).mpr (Real.log_lt_log hn hm.1)
  · apply (div_lt_iff₀ (Real.log_pos HN)).mpr
    simpa [Real.log_pow] using Real.log_lt_log hc hm.2
lemma sigma_pow : N y ^ (sigma y:ℝ) = M y := by
  have hh := counts y; have hn := N_gt y
  have hn' : 0 < N y := by linarith
  have hm : 0 < (M y:ℝ) := hn'.trans hh.1
  rw [Real.rpow_def_of_pos hn']
  change Real.exp (Real.log (N y) * (Real.log (M y) / Real.log (N y))) = _
  rw [mul_div_cancel₀ _ (Real.log_pos hn).ne', Real.exp_log hm]

/-- The geometric and measure-theoretic conclusions at a single dimension. -/
def PairAt (G : Set Circle) (s : ℝ≥0) : Prop :=
  ∃ (c : ℕ) (r : ℝ) (u : Circle) (d e : Fin c → ℂ) (A B : Set ℂ)
    (μ ν : Measure ℂ) (z : ℂ),
    0 < r ∧ r < 1 ∧ DenseRange (fun k : ℕ => u^k) ∧
    (∀ i, lattice (d i)) ∧ (∀ i, lattice (e i)) ∧ lattice z ∧
    z⁻¹ = (r:ℂ)*(u:ℂ) ∧ Regular r u s d A μ ∧ Regular r u s e B ν ∧
    (∀ v ∈ G, volume (project v '' A) = 0 ∧ ν.map (project v) ⟂ₘ volume) ∧
    (∀ v : Circle, ∃ x z : ℝ, x < z ∧ Icc x z ⊆ project v '' B ∧ Icc x z ⊆ (ν.map (project v)).support)

lemma pairs_uniform : ∃ G : Set Circle, IsGδ G ∧ Dense G ∧ ∀ i : Scales, PairAt G (sigma i) := by
  let G := ⋂ i : Scales, recurrent (S i false).unit (N i)
  refine ⟨G,IsGδ.iInter (fun _ => recurrent_Gdelta _ _),
    dense_iInter_of_Gδ (fun _ => recurrent_Gdelta _ _) (fun i =>
      recurrent_dense (recurrent_rotation (base_res i) (S i false).base_as_product) ((S i false).pos)),
    ?_⟩
  intro i
  let D := S i false
  let L := S i true
  have hc : 1 < M i := by exact_mod_cast (N_gt i).trans (counts i).1
  letI : NeZero (M i) := ⟨by omega⟩
  have hm : 2 ≤ m i := by have := long_m i; dsimp [H] at *; omega
  have hS := fun B => separated (m:=m i) (h:=h i) B (half_h i) hm (base_norm i) (N_gt i)
  have hd := (zero_lt_one.trans (sigma_range i).1)
  have hN := N_gt i
  have hsmall : D.C/(D.N-1) < 1/4 := by
    change 1*(6*(m i:ℝ))/(N i-1) < 1/4
    apply (div_lt_iff₀ (sub_pos.mpr hN)).mpr
    dsimp [N]; have hm' : (2:ℝ) ≤ m i := by exact_mod_cast hm
    linarith
  refine ⟨M i,D.N⁻¹,D.unit⁻¹,D.digit,L.digit,D.attractor,L.attractor,D.natural,L.natural,
    base i,inv_pos.mpr D.pos,D.small,D.rotation_dense (base_res i),digit_lat _ _ _,
    digit_lat _ _ _,base_lat i,D.linear_part,D.regular hd (sigma_pow i) (hS false) hc,
    L.regular hd (sigma_pow i) (hS true) hc,?_,?_⟩
  · intro v hv
    have hi := mem_iInter.mp hv i
    exact ⟨D.null_projection D.base_as_product (base_lat i) (digit_lat _ _ _) hsmall hi,
      L.singular_projection (base_lat i) (digit_lat _ _ _) (N_power i) (count_mod i) hi⟩
  · intro v
    obtain ⟨c,hc'⟩ := L.intervals (bright_net (large_h i) (long_m i)
      (by have := half_h i; omega) (base_norm i) (N_gt i)) v
    refine ⟨_,_,?_,hc',hc'.trans (L.subset_support v)⟩
    have hmpos : (0:ℝ) < m i := by exact_mod_cast m_pos i
    linarith [mul_pos denom_pos (half_pos hmpos)]

end GaussianPins.Thin
