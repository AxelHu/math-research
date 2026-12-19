import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic
noncomputable section
open Filter Set Finset Topology
namespace SidonTransfer.Density
def initial (X : Set ℤ) (n : ℕ) : Finset ℤ := by
  classical
  exact (Finset.Icc 1 (n:ℤ)).filter (·∈X)
@[simp] theorem mem_prefix {X : Set ℤ} {n : ℕ} {a : ℤ} :
    a ∈ initial X n ↔ 1 ≤ a ∧ a ≤ n ∧ a ∈ X := by
  classical
  simp [initial,and_assoc]
def ratio (X : Set ℤ) (n : ℕ) : ℝ := (initial X n).card/(n:ℝ)

/-- Distinct non-diagonal ordered pairs have distinct differences. -/
lemma diff_bound {X : Set ℤ}
    (hs : ∀ a∈X, ∀ b∈X, ∀ c∈X, ∀ d∈X, a+b=c+d →
      (a=c ∧ b=d) ∨ (a=d ∧ b=c)) (n : ℕ) :
    (initial X n).card*(initial X n).card-(initial X n).card ≤ 2*n+1 := by
  let A := initial X n
  have h := Finset.card_le_card_of_injOn (s:=A.offDiag) (t:=Finset.Icc (-(n:ℤ)) n)
    (fun v : ℤ × ℤ => v.1-v.2) (by
      intro v hv
      obtain ⟨ha,hb,_⟩ := Finset.mem_offDiag.mp hv
      have ma := mem_prefix.mp ha; have mb := mem_prefix.mp hb
      exact Finset.mem_Icc.mpr ⟨by dsimp; omega,by dsimp; omega⟩) (by
      intro v hv u hu he
      obtain ⟨va,vb,vne⟩ := Finset.mem_offDiag.mp hv
      obtain ⟨ua,ub,_⟩ := Finset.mem_offDiag.mp hu
      change v.1-v.2=u.1-u.2 at he
      rcases hs _ (mem_prefix.mp va).2.2 _ (mem_prefix.mp ub).2.2 _
        (mem_prefix.mp ua).2.2 _ (mem_prefix.mp vb).2.2 (by omega) with e|e
      · exact Prod.ext e.1 e.2.symm
      · exact (vne e.1).elim)
  rw [Finset.offDiag_card,Int.card_Icc] at h
  have hn : ((n:ℤ)+1- -(n:ℤ)).toNat = 2*n+1 := by omega
  rw [hn] at h
  exact h

theorem ratio_limit {X : Set ℤ}
    (hs : ∀ a∈X, ∀ b∈X, ∀ c∈X, ∀ d∈X, a+b=c+d →
      (a=c ∧ b=d) ∨ (a=d ∧ b=c)) : Tendsto (ratio X) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hi := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop (max 1 (4/ε^2))
  filter_upwards [hi] with n hn
  have hpos : (0:ℝ) < n := by linarith [(lt_of_le_of_lt (le_max_left _ _) hn)]
  have h1 : 1 < (n:ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have h4 : 4 < (n:ℝ)*ε^2 := (div_lt_iff₀ (by positivity)).mp
    (lt_of_le_of_lt (le_max_right _ _) hn)
  have d := diff_bound hs n
  let a := (initial X n).card
  have all : a ≤ n := by
    have ce := Finset.card_le_card (s:=initial X n) (t:=Finset.Icc (1:ℤ) n)
      (fun i hi => Finset.mem_Icc.mpr ⟨(mem_prefix.mp hi).1,(mem_prefix.mp hi).2.1⟩)
    simpa [a] using ce
  have ca : a*a ≤ 3*n+1 := by change a*a-a ≤ 2*n+1 at d; omega
  have ca' : (a:ℝ)*a ≤ 3*(n:ℝ)+1 := by exact_mod_cast ca
  have hbig : (a:ℝ)^2 < ((n:ℝ)*ε)^2 := by
    nlinarith [mul_lt_mul_of_pos_left h4 hpos]
  have ha : (a:ℝ)<(n:ℝ)*ε := (sq_lt_sq₀ (by positivity) (mul_pos hpos he).le).1 hbig
  simp only [Real.dist_eq,sub_zero]
  change |(a:ℝ)/(n:ℝ)| < ε
  rw [abs_of_nonneg (by positivity),div_lt_iff₀ hpos,mul_comm]; exact ha


/-- A nonnegative sequence tending to zero attains its maximum on every tail,
even if the whole tail vanishes. -/
theorem tail_has_peak {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hl : Tendsto f atTop (𝓝 0))
    (x : ℕ) : ∃ n, x ≤ n ∧ ∀ y, x ≤ y → f y ≤ f n := by
  classical
  by_cases h : ∃ t, x ≤ t ∧ 0 < f t
  · obtain ⟨t,hxt,ht⟩ := h
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.eventually_lt_const ht)
    let V := Finset.Icc x (max N t)
    have mt : t ∈ V := Finset.mem_Icc.mpr ⟨hxt,le_max_right _ _⟩
    obtain ⟨n,hn,hm⟩ := V.exists_max_image f ⟨t,mt⟩
    refine ⟨n,(Finset.mem_Icc.mp hn).1,fun y hy => ?_⟩
    by_cases hsmall : y ≤ max N t
    · exact hm _ (Finset.mem_Icc.mpr ⟨hy,hsmall⟩)
    · exact (hN y (by omega)).le.trans (hm t mt)
  · exact ⟨x,le_rfl,fun y hy => le_trans (le_of_not_gt (fun hpos => h ⟨y,hy,hpos⟩)) (hf x)⟩

open Classical in
def peak {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hl : Tendsto f atTop (𝓝 0)) (x : ℕ) :=
  Nat.find (tail_has_peak hf hl x)

theorem peak_spec {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hl : Tendsto f atTop (𝓝 0))
    (x : ℕ) : x ≤ peak hf hl x ∧ ∀ y, x ≤ y → f y ≤ f (peak hf hl x) := by
  classical
  exact Nat.find_spec (tail_has_peak hf hl x)

theorem peak_mono {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hl : Tendsto f atTop (𝓝 0)) :
    Monotone (peak hf hl) := by
  classical
  intro x y hxy
  have X := peak_spec hf hl x; have Y := peak_spec hf hl y
  by_cases h : peak hf hl x ≤ y
  · exact h.trans Y.1
  · have e := Y.2 _ (le_of_not_ge h)
    apply Nat.find_min' (tail_has_peak hf hl x)
    exact ⟨hxy.trans Y.1,fun t ht => (X.2 t ht).trans e⟩


def shell (S : Set ℤ) (j : ℕ) : Finset ℤ := by
  classical
  exact (Finset.Ico ((2:ℤ)^j) ((2:ℤ)^(j+1))).filter (·∈S)
@[simp] theorem mem_shell {S : Set ℤ} {j : ℕ} {u : ℤ} :
    u ∈ shell S j ↔ 2^j ≤ u ∧ u < 2^(j+1) ∧ u ∈ S := by
  classical
  simp [shell,and_assoc]
lemma shell_card_le (S : Set ℤ) (j : ℕ) : (shell S j).card ≤ 2^j := by
  classical
  unfold shell
  apply (Finset.card_filter_le _ _).trans
  rw [Int.card_Ico,pow_succ]
  have h : (2:ℤ)^j * 2-2^j = 2^j := by ring
  simp [h]

lemma initial_mono (X : Set ℤ) {n m : ℕ} (h : n ≤ m) : initial X n ⊆ initial X m := by
  intro x hx; obtain ⟨a,b,c⟩ := mem_prefix.mp hx
  exact mem_prefix.mpr ⟨a,le_trans b (by exact_mod_cast h),c⟩

lemma ratio_nonneg (X : Set ℤ) (n : ℕ) : 0 ≤ ratio X n := by unfold ratio; positivity

/-- The density of a later maximising prefix cannot fall by more than four
when the cutoff moves by a factor at most four. -/
theorem peak_comparison (X : Set ℤ) (hl : Tendsto (ratio X) atTop (𝓝 0))
    {x j : ℕ} (hx : 0 < x) (hj : 0 < j) (hjx : j ≤ 4*x) :
    ratio X (peak (ratio_nonneg X) hl x) ≤ 4*ratio X (peak (ratio_nonneg X) hl j) := by
  let f := ratio X
  let Y := peak (ratio_nonneg X) hl
  have jmax := peak_spec (ratio_nonneg X) hl j
  have xmax := peak_spec (ratio_nonneg X) hl x
  by_cases h : j ≤ Y x
  · have h1 := jmax.2 _ h
    linarith [ratio_nonneg X (Y j)]
  · have h2 : Y x ≤ j := by omega
    have h3 : 0 < Y x := hx.trans_le xmax.1
    have h4 : j ≤ 4*Y x := hjx.trans (Nat.mul_le_mul_left 4 xmax.1)
    have hc := Finset.card_le_card (initial_mono X h2)
    have bound : ratio X (Y x) ≤ 4 * ratio X j := by
      have hh : (j:ℝ) ≤ 4*(Y x:ℕ) := by exact_mod_cast h4
      have hh' : ((initial X (Y x)).card:ℝ) ≤ (initial X j).card := by exact_mod_cast hc
      unfold ratio
      rw [← mul_div_assoc,div_le_div_iff₀ (by exact_mod_cast h3) (by exact_mod_cast hj)]
      calc _ ≤ ((initial X j).card:ℝ)*(4*(Y x:ℕ)) := by gcongr
           _ = _ := by ring
    exact bound.trans (mul_le_mul_of_nonneg_left (jmax.2 _ le_rfl) (by norm_num))

end SidonTransfer.Density
