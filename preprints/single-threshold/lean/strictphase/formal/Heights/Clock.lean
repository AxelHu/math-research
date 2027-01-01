import Heights.Energy
import Heights.Comparison
import Heights.Cover

/-! # Quantitative inputs to the reconstruction argument -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Heights
open FlagRecovery.Barrier

section Clock

open RowWalk Address Projection
variable {S I : Type*} [Fintype I] {P : Chain S I}
    {H : S → ℝ} {s : S}

/-- A bounded martingale correction and a nondegenerate block. -/
structure Clock (P : Chain S I) (H : S → ℝ) where
  M : S → ℝ
  D : ℝ
  J : ℝ
  b : ℕ
  v : ℝ
  walk : Walk P H M D J
  variance : ∀ s, v ≤ P.atTime (fun t ↦ (M t - M s)^2) b s
  pos : 0 < v

theorem clock_of_decay (P : Chain S I) (g : S → I → ℝ)
    {G a : ℝ} (hG : 0 ≤ G) (bg : ∀ s i, |g s i| ≤ G)
    (h₁ : P.Decays (P.drift g)) (ha : 0 < a)
    (h₂ : P.Decays (fun s ↦ P.second g s - a)) :
    Nonempty (Clock (P.lift g) Prod.snd) := by
  obtain ⟨D,hD,hψ⟩ := h₁.bound
  obtain ⟨q,L,bq,qeq⟩ := P.second_clock g ha h₂
  have jump := P.corrected_bound g bg hψ
  let ψ := P.poisson (P.drift g)
  have w := P.lift_walk g ψ hD (show 0 ≤ G + D + D by positivity) hψ (P.mean_zero g h₁) jump
  obtain ⟨b,hb⟩ := P.lift_variance _ ψ w qeq ha bq
  exact ⟨⟨_,_,_,b,a,w,hb,ha⟩⟩

variable [MeasurableSpace I] [MeasurableSingletonClass I]

def depthCost (J : {n : ℕ} → Word I n → ℝ) (B : Measure (ℕ → I)) (n : ℕ) :=
  ∑ v : Word I n, B.real (box v) ^ 2 / J v

structure Budget (J : {n : ℕ} → Word I n → ℝ) (B : ℕ → Measure (ℕ → I)) (c : ℝ) : Prop where
  positive : 0 < c
  finite : ∀ m, IsFiniteMeasure (B m)
  summable : ∀ m, Summable (depthCost J (B m))
  bound : ∀ m, ∑' n, depthCost J (B m) n ≤ c * exp (m:ℝ)

variable (d : Clock P H) {B : ℕ → S → Measure (ℕ → I)}
    (R : ∀ m : ℕ, Law P H d.M d.D (m:ℝ) (B m))

def limitCost (d : Clock P H) := 1 + |fund d.b d.D d.J d.v|

include R in
theorem budget (hs : H s = 0) (J : {n : ℕ} → Word I n → ℝ)
    (hj : ∀ {n : ℕ} (v : Word I n), jac P H s v = J v) :
    Budget J (fun m ↦ B m s) (limitCost d) := by
  have h0 : 0 < limitCost d := by unfold limitCost; positivity
  have eq (m : ℕ) : depthCost J (B m s) = fun n ↦ squares P H (B m) n s := by
    funext n
    simp only [depthCost,squares,hj]
  have aux (m : ℕ) : Summable (depthCost J (B m s)) ∧
      ∑' n, depthCost J (B m s) n ≤ limitCost d * exp (m:ℝ) := by
    rcases m.eq_zero_or_pos with rfl|hm
    · have h := null (R 0) d.walk (s := s) (by simp [lift,hs])
      have he : depthCost J (B 0 s) = fun _ ↦ 0 := by
        funext n
        simp [h,depthCost,Measure.real]
      simp [he,h0.le]
    have ht := energy d.walk (R m) d.variance d.pos (s := s) (by simpa [lift,hs] using hm)
    rw [eq]
    rw [lift,hs,zero_add,mul_comm] at ht
    refine ⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)⟩
    unfold limitCost
    exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  exact ⟨h0,fun m ↦ (R m).finite s,fun m ↦ (aux m).1,fun m ↦ (aux m).2⟩

end Clock

section Spread

open RowWalk Address Projection
variable {S I : Type*} [Fintype I] {P : Chain S I}
    {H : S → ℝ} {s : S}
variable (d : Clock P H)

include d in
theorem multiple [Nonempty I] (s : S) : Nontrivial I := by
  by_contra! he
  haveI : Subsingleton I := he
  letI : Unique I := uniqueOfSubsingleton (Classical.arbitrary I)
  have h (x : S) : P.p x default = 1 := by
    simpa only [Fintype.sum_unique] using P.total x
  have hm (x : S) : d.M (P.move x default) = d.M x := by
    simpa only [Chain.step,Fintype.sum_unique,h,one_mul] using d.walk.centred x
  have aux (n : ℕ) (x : S) : P.atTime (fun y ↦ (d.M y - d.M s)^2) n x =
      (d.M x - d.M s)^2 := by
    induction n generalizing x with
    | zero => rfl
    | succ m ih => simp only [Chain.atTime,Chain.step,Fintype.sum_unique,h,one_mul,ih,hm]
  have ht := d.variance s
  rw [aux,sub_self,zero_pow (by decide : 2 ≠ 0)] at ht
  exact d.pos.not_ge ht

variable [MeasurableSpace I] [MeasurableSingletonClass I] {p : Measure I} [IsProbabilityMeasure p]

theorem atom_gap [Nontrivial I] (hp : ∀ i, 0 < p.real {i}) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ i, p.real {i} ≤ q := by
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ (fun i ↦ p.real {i})
    Finset.univ_nonempty
  obtain ⟨j,hj⟩ := exists_ne i
  refine ⟨p.real {i},(hp i).le,?_,fun k ↦ h k (Finset.mem_univ _)⟩
  have hh : p.real {i} + p.real {j} ≤ ∑ k, p.real {k} := by
    rw [← Finset.sum_pair hj.symm (f := fun k ↦ p.real {k})]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ ↦ (hp k).le)
  rw [sum_weights] at hh
  linarith only [hh,hp j]

end Spread

section Trace

open scoped BoundedContinuousFunction
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Quantitative deterministic data used after the averaging in the parameters. -/
structure Trace (ν μ : Measure X) (K : Set X) (B : ℕ → Measure X) : Prop where
  compact : IsCompact K
  prob : IsProbabilityMeasure μ
  finite : ∀ n, IsFiniteMeasure (B n)
  stays : ∀ n, ∀ᵐ x ∂B n, x ∈ K
  ordered : Monotone B
  confined : ∀ n : ℕ, ∃ E, MeasurableSet E ∧
    ν E ≤ ENNReal.ofReal (exp (-(n:ℝ)) * ν.real K) ∧
    ∀ m ≥ n, ∀ F, MeasurableSet F → F ⊆ Eᶜ → B m F = B n F
  test : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
    ∀ f : X →ᵇ ℝ, ‖f‖ ≤ 1 → Osc K 1 f →
    |(∫ x, f x ∂B n) - (n:ℝ) * ∫ x, f x ∂μ| ≤ C

variable {S I : Type*} [Fintype I] {P : Chain S I}
    {H : S → ℝ} {s : S} {K : Set X} {ρ : ℝ}
    {μ : S → Measure X} {ν : Measure X} [IsFiniteMeasureOnCompacts ν]
    (Z : Images P H μ ν) (T : Trap Z.act K ρ) (d : Clock P H)
    {B : ℕ → S → Measure X} (R : ∀ m : ℕ, Family P H d.M d.D (m:ℝ) Z.act K (B m))
    [∀ s, IsProbabilityMeasure (μ s)] (hm : ∀ s, ∀ᵐ x ∂μ s, x ∈ K)

include T R hm in
theorem trace_at (hs : H s = 0) :
    Trace ν (μ s) K (fun n ↦ B n s) := by
  refine ⟨T.compact,inferInstance,fun n ↦ (R n).finite _,fun n ↦ (R n).stays _,
    fun i j hij ↦ order T d.walk (R i) (R j) (by exact_mod_cast hij) s,?_,?_⟩
  · intro n
    refine ⟨shade Z K n s,visible Z T.compact _ _,?_,fun m h F hf ht ↦ ?_⟩
    · simpa only [lift,hs,zero_add] using small Z T.compact n s
    exact outside Z T d.walk (R n) (R m) (fades d.walk d.variance d.pos)
      (by exact_mod_cast h) s hf ht
  let c := 1 * Metric.diam K * charge d.D d.J ρ + (2*d.D+d.J)
  refine ⟨|c|,abs_nonneg _,fun n hn f hf hl ↦ ?_⟩
  have hw : |read μ s f| ≤ 1 := by
    have ha := read_small (B := μ) (s := s) (f := f) (k := 1)
      (ae_of_all _ (fun x ↦ (Real.norm_eq_abs _).symm.trans_le ((f.norm_coe_le_norm x).trans hf)))
    simpa only [probReal_univ,mul_one] using ha
  have hh := comparison Z T d.walk (R n) hm s hl
  have hp : 0 < lift H n s := by rw [lift,hs,zero_add]; exact_mod_cast hn
  have hv := near d.walk hp
  rw [lift,hs,zero_add] at hv
  have he := mul_le_mul hv hw (abs_nonneg _) (by linarith only [d.walk.D0,d.walk.J0])
  rw [← abs_mul,mul_one,sub_mul] at he
  exact (abs_sub_le _ _ _).trans ((add_le_add hh he).trans (le_abs_self c))

end Trace

end Heights
end
