import LatticeDefects.Packing
import LatticeDefects.Scale

/-!
A uniform near-quadratic bound conditional on two pinpointed inputs.
The first is the prescribed-scale packing and the second is the orbit
inequality. The last theorem also gives the upstream polygon interface.
-/

noncomputable section

namespace LatticeDefects

open Finset Real

variable {p q B P : ℕ} {u σ γ C : ℝ}

abbrev FarLaw (p q : ℕ) (σ : ℝ) : Prop :=
  ∀ γ : ℝ, σ ≤ γ → γ < 1 →
    ∃ C : ℝ, 0 < C ∧ ReturnEntropy.squareLaw p q σ γ C

def PolygonData (p q : ℕ) (σ : ℝ) : Prop :=
  ∀ γ : ℝ, σ ≤ γ → γ < 1 →
    ∃ T : ReturnEntropy.Parameters σ γ, T.polygonEstimates p q

theorem PolygonData.farLaw (h : PolygonData p q σ) (hs : 0 ≤ σ) :
    FarLaw p q σ := by
  intro γ hsg hg
  obtain ⟨T, estimates⟩ := h γ hsg hg
  have ht := T.constant_nonneg hg
  refine ⟨T.constant + 1, by positivity, ?_⟩
  intro x N hn n large
  refine (T.square_of_bands hs hsg hg estimates x N hn n large).trans ?_
  have he : 0 ≤ ReturnEntropy.orbitMean p q N (fun y => ‖y‖^2) x := by
    unfold ReturnEntropy.orbitMean
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have hn' : 0 < n := zero_lt_one.trans_le large
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (by positivity)) he) (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

def DenseAt (p q : ℕ) (u : ℝ) (B P : ℕ) (σ : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ z : ArrayLaw, Orbit p q z → Packing z u B P →
    ∀ c : Site, u ≤ ‖z c‖ → ∀ N : ℕ, 0 < N →
      a * (N : ℝ)^(2-σ) ≤ ((marks z u c N).card : ℝ)

theorem square_at_generation {z : ArrayLaw}
    (hz : Orbit p q z) (hp : 2 ≤ p) (hq : 1 ≤ q)
    (hu : u ≤ 1) (hu₀ : 0 < u) (hB : 0 < B) (pack : Packing z u B P)
    (law : ReturnEntropy.squareLaw p q σ γ C)
    (j K : ℕ) (hK : 0 < K) (c : Site) (hc : u ≤ ‖z c‖) :
    let A := depthRate p q u
    let r := B^j*K
    let S := ((2*r+1 : ℕ) : ℝ)
    let E := ∑ a ∈ box c r, ‖z a‖^2
    2 * ((P : ℝ)^j / (18*((B^j : ℕ) : ℝ)^2)) ≤
      C * (A*K)^σ * (E/S^2) + C * (A*K/S)^γ := by
  let r := B^j*K
  let A := depthRate p q u
  have hp₁ : 1 ≤ p := by omega
  have hA : 1 ≤ A := depthRate_ge_one hp₁ hq hu hu₀
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hS : (0 : ℝ) < ((2*r+1 : ℕ) : ℝ) := by positivity
  have size : ((2*r+1 : ℕ) : ℝ) ≤ 3 * ((B^j : ℕ) : ℝ) * K := by
    have hr : 1 ≤ B^j * K := Nat.mul_pos (pow_pos hB _) hK
    have hr' : (1 : ℝ) ≤ ((B^j : ℕ) : ℝ) * K := by exact_mod_cast hr
    unfold r
    push_cast at hr' ⊢
    linarith
  have lower := packed_fraction (M := ((B^j : ℕ) : ℝ)) (X := (P : ℝ)^j)
    (by positivity) (by positivity) hS size
  have first := lower.trans
    (div_le_div_of_nonneg_right (packing_count hz hp₁ hq hu hu₀ hB hK pack j c hc)
      (sq_nonneg _))
  have second := law (z (c.1-r,c.2-r)) (2*r+1) (by omega) (A*K)
    (one_le_mul_of_one_le_of_one_le hA hK')
  rw [hz.orbitMean c r, hz.orbitMean c r] at second
  exact first.trans second

theorem near_quadratic (hp : 2 ≤ p) (hq : 1 ≤ q)
    (hu : 0 < u) (small : (p : ℝ)*u ≤ 1/2) (hB : 0 < B) (gain : B < P)
    (hs : 0 < σ) (hs' : σ < 1) (laws : FarLaw p q σ) :
    DenseAt p q u B P σ := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hu' : u ≤ 1 := by nlinarith
  let A := depthRate p q u
  have hA : 0 < A := zero_lt_one.trans_le (depthRate_ge_one (by omega : 1 ≤ p) hq hu' hu)
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have gain' : (B : ℝ) < P := by exact_mod_cast gain
  obtain ⟨γ,hsg,hg,gap⟩ := choose_exponent hB' gain' hs'
  obtain ⟨C,hC,law⟩ := laws γ hsg hg
  obtain ⟨j,small'⟩ := fixed_generation (C := C) hB' (hB'.trans gain') hA gap
  let M := B^j
  let d := (P : ℝ)^j / (18 * (M : ℝ)^2)
  have hM : 0 < M := pow_pos hB _
  have hP := hB.trans gain
  have hd : 0 < d := by unfold d; positivity
  have hsmall : C * (A / M)^γ ≤ d := by
    unfold d M
    push_cast
    exact small'
  obtain ⟨b,hb,bound⟩ := drop_edge (a := d/(C*A^σ)) (by positivity) hs' M
  refine ⟨b,hb,?_⟩
  intro z hz pack c hc N hN
  have marked : c ∈ marks z u c N := mem_filter.mpr ⟨mem_box.mpr (by omega), hc⟩
  have count : (1 : ℝ) ≤ ((marks z u c N).card : ℝ) := by
    exact_mod_cast (card_pos.mpr ⟨c,marked⟩ : 1 ≤ (marks z u c N).card)
  refine bound N _ (by positivity) count ?_
  intro large
  have hMN : M ≤ N := by exact_mod_cast large
  let K := N / M
  have hK : 0 < K := Nat.div_pos hMN hM
  let r := M*K
  have hr : r ≤ N := Nat.mul_div_le N M
  have hKn : K ≤ N := Nat.div_le_self N M
  have hNr : N ≤ 2*r+1 := by
    have h := Nat.lt_mul_div_succ N hM
    rw [Nat.mul_add, Nat.mul_one] at h
    have hm : M ≤ r := Nat.le_mul_of_pos_right M hK
    change N < r + M at h
    omega
  let S := ((2*r+1 : ℕ) : ℝ)
  have hNS : (N : ℝ) ≤ S := by unfold S; exact_mod_cast hNr
  have hMS : (M : ℝ)*K ≤ S := by
    unfold S
    exact_mod_cast (show M*K ≤ 2*r+1 from by change r ≤ _; omega)
  have hSN : S ≤ 3*(N : ℝ) := by
    unfold S
    exact_mod_cast (show 2*r+1 ≤ 3*N from by omega)
  have row := energy_le_marks hz hp small c r
  have mono : ((marks z u c r).card : ℝ) ≤ (marks z u c N).card := by
    exact_mod_cast card_le_card (marks_mono z u c hr)
  exact absorb_square hA hC hs.le (hs.le.trans hsg) (by positivity : (0 : ℝ) < M)
    (by positivity : (0 : ℝ) < K) hd (sum_nonneg fun _ _ => sq_nonneg _)
    (Nat.cast_le.mpr hKn) hNS hMS hSN hsmall
    (square_at_generation hz hp hq hu' hu hB pack law j K hK c hc)
    (row.trans (add_le_add_left mono _))

theorem near_quadratic_of_polygons (hp : 2 ≤ p) (hq : 1 ≤ q)
    (hu : 0 < u) (small : (p : ℝ)*u ≤ 1/2) (hB : 0 < B) (gain : B < P)
    (hs : 0 < σ) (hs' : σ < 1) (data : PolygonData p q σ) :
    DenseAt p q u B P σ :=
  near_quadratic hp hq hu small hB gain hs hs' (data.farLaw hs.le)

end LatticeDefects
