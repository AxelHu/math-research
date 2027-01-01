import RMExit

/-! # The decaying homogeneous part at a rare odd step is a single mode -/

noncomputable section
open Filter Real
open scoped Classical BigOperators Topology
namespace RareSteps


variable {ε z : ℝ}

/-- Centered difference of the original walk, starting at the second site
so that all indices are natural numbers. -/
def defect (ε : ℝ) (x : ℕ → ℝ) (n : ℕ) :=
  (1-ε)/2 * (x n+x (n+4)) + ε/2 * (x (n+1)+x (n+3)) - x (n+2)

def quadratic (ε : ℝ) (x : ℕ → ℝ) (n : ℕ) :=
  (1-ε)/2 * (x n + x (n+2)) + (1-ε/2)*x (n+1)

theorem factor (ε : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    defect ε x n = quadratic ε x (n+2) - 2*quadratic ε x (n+1) +
      quadratic ε x n := by
  unfold defect quadratic
  ring_nf

lemma shifted {v : ℕ → ℝ} (h : Tendsto v atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n ↦ v (n+k)) atTop (𝓝 0) :=
  h.comp (tendsto_add_atTop_nat k)

lemma remove_double {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hh : ∀ n, u (n+2)-2*u (n+1)+u n=0) :
    ∀ n, u n = 0 := by
  have he (n : ℕ) : u (n+1)-u n = u 1-u 0 := by
    induction n with
    | zero => rfl
    | succ k ih => linarith only [hh k,ih]
  have ht := (shifted hu 1).sub hu
  rw [sub_self] at ht
  have hv : Tendsto (fun n ↦ u (n+1)-u n) atTop (𝓝 (u 1-u 0)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (he n).symm)
  have h0 := tendsto_nhds_unique ht hv
  have hc (n : ℕ) : u n = u 0 := by
    induction n with
    | zero => rfl
    | succ k ih => linarith only [he k,h0,ih]
  have hz : Tendsto u atTop (𝓝 (u 0)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hc n).symm)
  exact fun n ↦ (hc n).trans (tendsto_nhds_unique hz hu)

lemma remove_large (r : Root ε z) {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 0))
    (he : ∀ n, v n=z*v (n+1)) (n : ℕ) : v n = 0 := by
  have hz : |z| ≤ 1 := abs_le.mpr ⟨r.inside.le,by linarith only [r.neg]⟩
  have hm : Antitone (fun j : ℕ ↦ -|v j|) := by
    apply antitone_nat_of_succ_le
    intro j
    rw [neg_le_neg_iff,he j,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hz
  have hh : |v n| ≤ 0 := by
    apply ge_of_tendsto (by simpa using hv.abs : Tendsto (fun j ↦ |v j|) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop n] with j hj
    exact neg_le_neg_iff.mp (hm hj)
  exact abs_nonpos_iff.mp hh

theorem single_mode (r : Root ε z) {v : ℕ → ℝ}
    (hv : Tendsto v atTop (𝓝 0)) (hd : ∀ n, defect ε v n = 0) :
    ∀ n, v n = v 0*z^n := by
  have hu : Tendsto (quadratic ε v) atTop (𝓝 0) := by
    simpa only [quadratic,add_zero,mul_zero] using
      (((hv.add (shifted hv 2)).const_mul ((1-ε)/2)).add
        ((shifted hv 1).const_mul (1-ε/2)))
  have hq := remove_double hu (fun n ↦ (factor ε v n).symm.trans (hd n))
  let w := fun n ↦ v (n+1)-z*v n
  have hw : Tendsto w atTop (𝓝 0) := by
    simpa only [w,mul_zero,sub_zero] using (shifted hv 1).sub (hv.const_mul z)
  have he (n : ℕ) : w n = z*w (n+1) := by
    have hy := hq n
    unfold quadratic at hy
    have ht : (1-ε)*(w n-z*w (n+1))=0 := by
      unfold w
      linarith only [congrArg (fun x : ℝ ↦ x*v (n+1)) r.quadratic,
        congrArg (fun x : ℝ ↦ 2*z*x) hy]
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left
      (by linarith only [r.upper]))
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    have h0 := sub_eq_zero.mp (remove_large r hw he k)
    rw [h0,ih,pow_succ]
    ring

/-- Any decaying particular solution produces the same one-dimensional
homogeneous remainder. -/
theorem remainder (r : Root ε z) {x b : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hd : ∀ n, defect ε x n = defect ε b n) (n : ℕ) :
    x n = (x 0-b 0)*z^n + b n := by
  have hl := hx.sub hb
  rw [sub_self] at hl
  have he (i) : defect ε (fun j ↦ x j-b j) i = 0 := by
    have hv := hd i
    unfold defect at hv ⊢
    linarith only [hv]
  exact sub_eq_iff_eq_add.mp (single_mode r hl he n)

end RareSteps
end
