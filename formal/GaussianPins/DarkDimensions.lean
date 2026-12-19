import GaussianPins.Examples

/-!
# Rational dimensions with residually null projections

The first half of Theorem 1.1 of paper 153 does not require rotating digit
banks. A square of side `5^p` in Gaussian integers and a base of modulus
`5^(2*q)` give dimension exactly `p/q`. For all these examples we use one
residual set of directions. The interval/singularity side is separate.
-/
noncomputable section
open Complex Set Metric MeasureTheory Measure
open scoped NNReal ENNReal
namespace GaussianPins.DarkDimensions

abbrev Params := {x : ℕ × ℕ // x.2 < x.1 ∧ x.1 < 2*x.2}

variable (x : Params)

private abbrev p := x.1.1
private abbrev q := x.1.2
private def rad := 5^(p x) / 2
private def size := (2*rad x+1)*(2*rad x+1)
private lemma hq : 0 < q x := by have := x.2; dsimp [q] at *; omega
private lemma side : 2*rad x+1 = 5^(p x) := by
  have hodd : Odd (5^(p x) : ℕ) := (by decide : Odd (5 : ℕ)).pow
  obtain ⟨k,hk⟩ := hodd
  unfold rad
  omega
private def z : ℂ := ⟨3,4⟩
private lemma z_norm : ‖z‖ = 5 := by
  have h : ‖z‖ ^ 2 = (5 : ℝ)^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; norm_num [z]
  nlinarith [norm_nonneg z]
private lemma z_res : residue z := ⟨0,0,by norm_num [z],by norm_num [z]⟩
private lemma z_lat : lattice z := ⟨3,4,rfl,rfl⟩

private def sys : System (size x) where
  b := z ^ (2*q x)
  N := 5 ^ (2*q x)
  digit := grid (rad x)
  C := 2*(rad x:ℝ)
  hN := one_lt_pow₀ (by norm_num) (by have := hq x; omega)
  hb := by rw [norm_pow, z_norm]
  hC := by positivity
  bd := grid_bound (rad x)

private lemma budget : (sys x).C / ((sys x).N-1) < 1/4 := by
  have h : (5:ℝ)^(p x + 1) ≤ 5^(2*q x) :=
    pow_le_pow_right₀ (by norm_num) (by exact x.2.2)
  have hside : 2*(rad x:ℝ)+1 = (5:ℝ)^(p x) := by exact_mod_cast side x
  have hpos := sub_pos.mpr (sys x).hN
  apply (div_lt_iff₀ hpos).mpr
  change 2*(rad x:ℝ) < 1/4 * ((5:ℝ)^(2*q x)-1)
  rw [pow_succ] at h
  linarith [show 0 ≤ (rad x:ℝ) by positivity]
private lemma spaced : (sys x).Spaced (1/2) := by
  refine ⟨by norm_num,fun a b hab => ?_⟩
  exact le_trans (by linarith [budget x]) (grid_gap _ _ _ hab)

private def dim : ℝ≥0 := ⟨(p x:ℝ) / (q x:ℝ),by positivity⟩
private lemma dimension_eq : (sys x).N ^ ((dim x : ℝ≥0):ℝ) = size x := by
  have hq' : (q x:ℝ) ≠ 0 := by exact_mod_cast (hq x).ne'
  change ((5:ℝ)^(2*q x)) ^ ((p x:ℝ)/(q x:ℝ)) = (size x:ℝ)
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 5)]
  have he : ((2*q x:ℕ):ℝ)*((p x:ℝ)/(q x:ℝ)) = (p x:ℝ)+(p x:ℝ) := by
    push_cast; field_simp; ring
  rw [he, Real.rpow_add (by norm_num : (0:ℝ) < 5), Real.rpow_natCast]
  dsimp [size]; norm_cast; rw [side]

private lemma dimension_one : 1 < dim x := by
  change 1 < (p x:ℝ)/(q x:ℝ)
  apply (one_lt_div (by exact_mod_cast hq x)).mpr
  exact_mod_cast x.2.1
private lemma dimension_two : dim x < 2 := by
  change (p x:ℝ)/(q x:ℝ) < 2
  apply (div_lt_iff₀ (by exact_mod_cast hq x)).mpr
  exact_mod_cast x.2.2

private lemma base_res : residue (sys x).b :=
  z_res.pow _ (by have := hq x; omega)
private def directions := recurrent (sys x).unit (sys x).N

/-- One residual set works simultaneously for every rational dimension
strictly between one and two. The examples have Gaussian-integer digits
and inverse Gaussian-integer complex linear parts. -/
theorem rational_dimensions :
    ∃ G : Set Circle, IsGδ G ∧ Dense G ∧
      ∀ p q : ℕ, q < p → p < 2*q →
      ∃ (m : ℕ) (r : ℝ) (u : Circle) (s : ℝ≥0) (d : Fin m → ℂ)
        (A : Set ℂ) (μ : Measure ℂ) (b : ℂ),
        (s:ℝ) = p/q ∧ 1 < s ∧ s < 2 ∧
        0 < r ∧ r < 1 ∧ DenseRange (fun k : ℕ => u^k) ∧
        (∀ i, lattice (d i)) ∧ lattice b ∧ b⁻¹ = (r:ℂ) * (u:ℂ) ∧
        Regular r u s d A μ ∧ ∀ v ∈ G, volume (project v '' A) = 0 := by
  let G := ⋂ i : Params, directions i
  refine ⟨G, IsGδ.iInter (fun i => recurrent_Gdelta _ _),
    dense_iInter_of_Gδ (fun i => recurrent_Gdelta _ _) (fun i =>
      recurrent_dense (recurrent_rotation (base_res i) (sys i).base_as_product) (sys i).pos),
    ?_⟩
  intro p q h₁ h₂
  let i : Params := ⟨(p,q),h₁,h₂⟩
  let S := sys i
  have hp : (0:ℝ) < (dim i:ℝ) := by exact_mod_cast (zero_lt_one.trans (dimension_one i))
  have hsize : 1 < size i := by
    exact_mod_cast (Real.one_lt_rpow S.hN hp).trans_eq (dimension_eq i)
  letI : NeZero (size i) := ⟨by omega⟩
  exact ⟨_,_,_,_,_,_,_,_,rfl,dimension_one i,dimension_two i,inv_pos.mpr S.pos,S.small,
    S.rotation_dense (base_res i),grid_lattice _,z_lat.pow _,S.linear_part,
    S.regular (zero_lt_one.trans (dimension_one i)) (dimension_eq i) (spaced i) hsize,
    fun v hv => S.null_projection S.base_as_product (z_lat.pow _) (grid_lattice _)
      (budget i) (mem_iInter.mp hv i)⟩

/-- The closed-interval density assertion for the null-projection half of
Theorem 1.1, including both endpoints and the uniform exceptional set. -/
theorem dense_null_dimensions :
    ∃ G : Set Circle, IsGδ G ∧ Dense G ∧
      ∀ (t : ℝ), t ∈ Icc 1 2 → ∀ ε : ℝ, 0 < ε →
      ∃ (m : ℕ) (r : ℝ) (u : Circle) (s : ℝ≥0) (d : Fin m → ℂ)
        (A : Set ℂ) (μ : Measure ℂ) (b : ℂ),
        |(s:ℝ)-t| < ε ∧ 1 < s ∧ s < 2 ∧
        0 < r ∧ r < 1 ∧ DenseRange (fun k : ℕ => u^k) ∧
        (∀ i, lattice (d i)) ∧ lattice b ∧ b⁻¹ = (r:ℂ) * (u:ℂ) ∧
        Regular r u s d A μ ∧ ∀ v ∈ G, volume (project v '' A) = 0 := by
  obtain ⟨G,hG,hd,hex⟩ := rational_dimensions
  refine ⟨G,hG,hd,?_⟩
  intro t ht ε hε
  obtain ⟨ht₁,ht₂⟩ := ht
  have h : max 1 (t-ε) < min 2 (t+ε) := by
    apply max_lt <;> apply lt_min <;> linarith
  obtain ⟨v,hv,hv'⟩ := exists_rat_btwn h
  obtain ⟨hu,hl⟩ := max_lt_iff.mp hv
  obtain ⟨hv₂,hr⟩ := lt_min_iff.mp hv'
  have hden : 0 < (v.den : ℝ) := by exact_mod_cast v.den_pos
  have hnum : 0 ≤ v.num := by
    have hv₀ : (0:ℝ) < v := by linarith
    exact (Rat.num_pos.mpr (Rat.cast_pos.mp hv₀)).le
  let p := v.num.toNat
  have he : (v:ℝ) = (p:ℝ)/(v.den:ℝ) := by
    have he' : (p : ℤ) = v.num := Int.toNat_of_nonneg hnum
    have he'' : (p : ℝ) = (v.num : ℝ) := by exact_mod_cast he'
    rw [Rat.cast_def, he'']
  have h₁ : v.den < p := by
    have h₁' := (one_lt_div hden).mp (he ▸ hu)
    exact_mod_cast h₁'
  have h₂ : p < 2*v.den := by
    have h₂' := (div_lt_iff₀ hden).mp (he ▸ hv₂)
    exact_mod_cast h₂'
  obtain ⟨m,r,u,s,d,A,μ,b,hs,hrest⟩ := hex p v.den h₁ h₂
  exact ⟨m,r,u,s,d,A,μ,b,by rw [hs, ← he, abs_lt]; constructor <;> linarith,hrest⟩

end GaussianPins.DarkDimensions
