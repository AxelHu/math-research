import ConditionalPowers.OriginalReturnNarrow

/-! Every finite alphabet of synchronized words has its canonical attractor
inside the original product. Neither a support inclusion nor a choice of
expansion of a new infinite word into an old one is assumed. -/

noncomputable section
open Set Real Filter Topology
namespace ConditionalPowers.OriginalReturnClass
open OriginalSourceFamilies OriginalCanonicalCodes

theorem code_inside {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [TopologicalSpace A] [DiscreteTopology A] [Fintype A]
    {K : Set X} (closed : IsClosed K) (nonempty : K.Nonempty)
    (L : A → X →L[ℝ] X) (b : A → X) (keep : ∀ a, MapsTo (fun x => b a + L a x) K K)
    {q : ℝ} (hq : 0 ≤ q) (small : q < 1) (bound : ∀ a x, ‖L a x‖ ≤ q * ‖x‖) :
    range (code L b) ⊆ K := by
  obtain ⟨hc,he⟩ := system L b hq small bound
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨R,hR⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hc.sub (continuous_const (y := x))).continuousOn
  have step (n : ℕ) (z : ℕ → A) :
      ∃ y ∈ K, ‖code L b z - y‖ ≤ q^n * R := by
    induction n generalizing z with
    | zero => exact ⟨x,hx,by simpa using hR z (mem_univ _)⟩
    | succ n ih =>
      obtain ⟨y,hy,h⟩ := ih (tail z)
      refine ⟨b (z 0) + L (z 0) y,keep (z 0) hy,?_⟩
      rw [he z,add_sub_add_left_eq_sub,←map_sub,pow_succ',mul_assoc]
      exact (bound _ _).trans (mul_le_mul_of_nonneg_left h hq)
  rintro _ ⟨z,rfl⟩
  rw [←closed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => q^n * R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq small).mul_const R
  obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  obtain ⟨y,hy,hd⟩ := step n z
  exact ⟨y,hy,by rw [dist_eq_norm]; exact hd.trans_lt hn⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Base F}
variable {A : Type}

def blockLinear (w : A → Block S) (a : A) := linear S (w a).letters
def blockShift (w : A → Block S) (a : A) := translation S (w a).letters
def blockRatio (w : A → Block S) (a : A) := exp (-(w a).time)

theorem blockScale (w : A → Block S) (a : A) (x : Space S) :
    ‖blockLinear w a x‖ = blockRatio w a * ‖x‖ := scaled S (w a).sync x

variable [Fintype A] [Nonempty A]

theorem uniform (w : A → Block S) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ a x, ‖blockLinear w a x‖ ≤ q * ‖x‖ := by
  obtain ⟨a,_,ha⟩ := Finset.univ.exists_max_image
    (blockRatio w) Finset.univ_nonempty
  exact ⟨blockRatio w a,(exp_pos _).le,exp_lt_one_iff.mpr (neg_neg_of_pos (w a).pos),
    fun i x => (blockScale w i x).trans_le
      (mul_le_mul_of_nonneg_right (ha i (Finset.mem_univ _)) (norm_nonneg _))⟩

variable [TopologicalSpace A] [DiscreteTopology A]

theorem block_inside (w : A → Block S) :
    range (code (blockLinear w) (blockShift w)) ⊆ carrier S := by
  letI : ∀ i, CompleteSpace (S.T i) := fun _ => FiniteDimensional.complete ℝ _
  obtain ⟨q,hq,hq',h⟩ := uniform w
  exact code_inside (compact S).isClosed (point S) _ _
    (fun a => stable S (w a).letters) hq hq' h

theorem fixed_code (w : A → Block S) (a : A) :
    let x := code (blockLinear w) (blockShift w) (fun _ => a)
    applyWord S (w a).letters x = x := by
  letI : ∀ i, CompleteSpace (S.T i) := fun _ => FiniteDimensional.complete ℝ _
  obtain ⟨q,hq,hq',h⟩ := uniform w
  exact ((system _ (blockShift w) hq hq' h).2 (fun _ => a)).symm

def fixed (w : Block S) : Space S :=
  code (blockLinear (fun _ : Unit => w)) (blockShift (fun _ : Unit => w)) (fun _ => ())

theorem fixed_mem (w : Block S) : fixed w ∈ carrier S :=
  block_inside (fun _ : Unit => w) (mem_range_self (fun _ => ()))

theorem fixed_eq (w : Block S) : applyWord S w.letters (fixed w) = fixed w :=
  fixed_code (fun _ : Unit => w) ()

theorem fixed_unique (w : Block S) {x : Space S} (hx : applyWord S w.letters x = x) :
    fixed w = x := by
  by_contra h
  have upper := shrink S (fun i => (w.sync i).ge) (fixed w) x
  rw [fixed_eq,hx] at upper
  exact (mul_lt_of_lt_one_left (dist_pos.mpr h)
    (exp_lt_one_iff.mpr (neg_neg_of_pos w.pos))).not_ge upper

theorem fixed_in_range (w : A → Block S) (a : A) :
    fixed (w a) ∈ range (code (blockLinear w) (blockShift w)) :=
  ⟨fun _ => a,(fixed_unique (w a) (fixed_code w a)).symm⟩

end ConditionalPowers.OriginalReturnClass
