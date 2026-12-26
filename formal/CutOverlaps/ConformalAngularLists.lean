import CutOverlaps.AngleFlag
import CutOverlaps.ConformalCoordinates
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Cover all possible reports using finitely many orthogonal patches. Only chart coordinates not already constrained by the observation have to be paid for. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory CutOverlaps.Angles CutOverlaps.Phase CutOverlaps.Components
namespace Motion
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]

variable [FiniteDimensional ℝ E]

def centers (E ι : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] :=
  Classical.choose (net E (patch_pos ι))

def center (ι : Type*) [Fintype ι] (U : Rotor E) : ↥(centers E ι) :=
  ⟨Classical.choose (Classical.choose_spec (net E (patch_pos ι)) U),
    (Classical.choose_spec (Classical.choose_spec (net E (patch_pos ι)) U)).1⟩

theorem center_near (ι : Type*) [Fintype ι] (U : Rotor E) : dist U (center ι U).val ≤ patch ι :=
  (Classical.choose_spec (Classical.choose_spec (net E (patch_pos ι)) U)).2

def overhead (E ι : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (D : ℕ) :=
  (centers E ι).card * boxes (Entries ι) ⌈2 * factor ι * D⌉₊

theorem pack (e : OrthonormalBasis ι ℝ E) (n : ℕ) (g : X → Motion E) (s : Set X)
    (b : Rotor E → OrthonormalBasis ι ℝ E) (J : Set (Axes ι)) [Fintype J]
    {L D : ℕ} (d : 1 ≤ D)
    (small : ∀ x ∈ s, ∀ R, ∀ i ∈ J, |chart (b R) R (g x) i| ≤ L * period n)
    (close : ∀ x ∈ s, ∀ y ∈ s, ∀ R, ∀ i ∉ J,
      |chart (b R) R (g x) i - chart (b R) R (g y) i| ≤ D * period n) :
    ∃ U : Finset (Set X), U.card ≤ overhead E ι D * (2*L+1)^Fintype.card J ∧
      ∀ x ∈ s, (record e n g).atPoint x ∈ U := by
  let W := ⌈2*factor ι*D⌉₊
  let tag : X → ↥(centers E ι) × (J → Fin (2*L+1)) := fun x =>
    let c := center ι (g x).2
    (c,fun i => clip n L (chart (b c) c (g x) i))
  have p := period_pos n
  have h : ∀ x ∈ s, ∀ y ∈ s, tag x = tag y → ∀ i,
      |data e (g x) i - data e (g y) i| ≤ W * period n := by
    intro x hx y hy eq i
    have same : center ι (g x).2 = center ι (g y).2 := congrArg Prod.fst eq
    let R := (center ι (g x).2).val
    have rx := center_near ι (g x).2
    have ry : dist (g y).2 R ≤ patch ι := by
      dsimp only [R]
      rw [same]
      exact center_near _ _
    have a : ‖chart (b R) R (g x) - chart (b R) R (g y)‖ ≤ D * period n := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro j
      rw [Pi.sub_apply,Real.norm_eq_abs]
      by_cases hj : j ∈ J
      · apply le_trans _ (le_mul_of_one_le_left p.le (by exact_mod_cast d : (1:ℝ) ≤ D))
        apply clip_close (small x hx R j hj) (small y hy R j hj)
        have r := congrFun (congrArg Prod.snd eq) (⟨j,hj⟩ : J)
        dsimp only [tag] at r
        rw [←same] at r
        exact r
      exact close x hx y hy R j hj
    apply (data_lip e _ _ _).trans
    apply (chart_inverse (b R) _ _ _ rx ry a).trans
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) p.le
  obtain ⟨U,k,c⟩ := chart_cover (fun x => data e (g x)) tag n W s h
  refine ⟨U,k.trans_eq ?_,c⟩
  simp [overhead,W]
  ring

end Motion

end CutOverlaps.Lorentz
end

/-! Use an adapted orthonormal basis at each fixed angular label. The scalar and first row then read the entire vector observation. This avoids local choices of a smooth frame on the output sphere. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory CutOverlaps.Angles CutOverlaps.Phase CutOverlaps.Components
namespace Motion
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Submodule
variable [Nonempty ι]

def initial (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] : ι :=
  Finset.univ.min' Finset.univ_nonempty

theorem initial_le (j : ι) : initial ι ≤ j := Finset.min'_le _ _ (Finset.mem_univ j)

def slot (j : ι) : Axes ι :=
  if h : initial ι < j then some ⟨(initial ι,j),h⟩ else none

theorem slot_injective : Function.Injective (slot (ι := ι)) := by
  let r : Axes ι → ι := fun p => p.elim (initial ι) (fun t => t.val.2)
  apply Function.LeftInverse.injective (g := r)
  intro i
  rw [slot]
  split
  · rfl
  next h => exact le_antisymm (initial_le i) (le_of_not_gt h)

def residual (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] : Set (Axes ι) :=
  (Set.range (slot (ι := ι)))ᶜ

theorem residual_size (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] :
    Fintype.card (residual ι) = Fintype.card (Axes ι) - Fintype.card ι := by
  have e : Fintype.card (Set.range (slot (ι := ι))) = Fintype.card ι :=
    Fintype.card_congr (Equiv.ofInjective _ slot_injective).symm
  have eq : Fintype.card (residual ι) = Fintype.card {j : Axes ι // j ∉ Set.range (slot (ι := ι))} :=
    Fintype.card_congr (Equiv.refl _)
  rw [eq]
  exact (Fintype.card_subtype_compl (fun j => j ∈ Set.range (slot (ι := ι)))).trans
    (congrArg (fun n => Fintype.card (Axes ι) - n) e)

theorem slots_le (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] :
    Fintype.card ι ≤ Fintype.card (Axes ι) :=
  Fintype.card_le_of_injective _ slot_injective

theorem residual_entry {p : Axes ι} (hp : p ∈ residual ι) : p ≠ none := by
  rintro rfl
  exact hp ⟨initial ι,by rw [slot,dif_neg (lt_irrefl _)]⟩

theorem target_basis (e : OrthonormalBasis ι ℝ E) {z : E} (hz : ‖z‖ = 1) (R : Rotor E) :
    ∃ b : OrthonormalBasis ι ℝ E, R (b (initial ι)) = z := by
  let v := e (initial ι)
  let w := R.symm z
  have eq : ‖v‖ = ‖w‖ := by rw [e.norm_eq_one,R.symm.norm_map,hz]
  refine ⟨e.map (Submodule.reflection (ℝ ∙ (v-w))ᗮ),?_⟩
  rw [OrthonormalBasis.map_apply,Submodule.reflection_sub eq]
  exact R.apply_symm_apply _

theorem slot_bound (e : OrthonormalBasis ι ℝ E) (R : Rotor E) {z : E}
    (target : R (e (initial ι)) = z) (S T : Motion E) {a : ℝ}
    (h : |S.1.toAdd - T.1.toAdd| ≤ a) (k : dist (S.2.symm z) (T.2.symm z) ≤ a)
    {i : Axes ι} (hi : i ∉ residual ι) : |chart e R S i - chart e R T i| ≤ a := by
  obtain ⟨j,rfl⟩ := (not_not.mp hi : i ∈ Set.range (slot (ι := ι)))
  rw [slot]
  split
  · rw [chart,chart]
    dsimp only
    rw [target,S.2.inner_map_eq_flip,T.2.inner_map_eq_flip,←inner_sub_right,real_inner_comm]
    exact (estimate_inner _ _ (e.norm_eq_one _)).trans ((dist_eq_norm _ _).symm.trans_le k)
  exact h

end Motion

end CutOverlaps.Lorentz
end

/-! Converting polynomial overheads to an arbitrarily small linear entropy loss. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open Filter Topology CutOverlaps.Angles CutOverlaps.Phase CutOverlaps.Components
namespace Motion

theorem cancellation (d : ℕ) (x : ℝ) : (2:ℝ)^d * tolerance (d+x) = tolerance x := by
  rw [Grid.tolerance_add,←mul_assoc,tolerance_nat,←mul_pow]
  norm_num

theorem overhead_limit (C q : ℕ) {a : ℝ} (p : 0 < a) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^q * tolerance (n*a) ≤ 1 := by
  have small : tolerance a < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos p)
  have lim := tendsto_pow_const_mul_const_pow_of_lt_one q (tolerance_pos a).le small
  have h := (lim.const_mul (C:ℝ))
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n hn
  rw [mul_assoc,tolerance_power]
  exact hn.le

theorem polynomial_count (C M q : ℕ) {a : ℝ} (p : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ((C * (M*n)^q * 2^(q*n) : ℕ):ℝ) * tolerance ((q+a)*n) ≤ 1 := by
  filter_upwards [overhead_limit (C*M^q) q p] with n hn
  rw [show (q+a)*(n:ℝ) = ((q*n:ℕ) : ℝ) + n*a by push_cast; ring]
  push_cast
  rw [mul_assoc _ ((2:ℝ)^_),←Nat.cast_mul q n,cancellation]
  push_cast at hn
  rw [mul_pow,←mul_assoc]
  exact hn

theorem fibre_count (C q d n : ℕ) (hd : d ≤ q) (a : ℝ) :
    ((C * 2^((q-d)*n) : ℕ):ℝ) * tolerance ((q-a)*n) =
      C * tolerance ((d-a)*n) := by
  rw [show (q-a)*(n:ℝ) = (((q-d)*n:ℕ) : ℝ) + (d-a)*n by
    rw [Nat.cast_mul,Nat.cast_sub hd]; ring]
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,cancellation]

theorem entropy_slack (q : ℕ) {a b : ℝ} (pa : 0 < a) (pb : 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      ((q:ℝ)-a)*n < ((q:ℝ)+ε)*n ∧
      ((q:ℝ)+ε)*n+1-b*(((q:ℝ)+ε)*n-((q:ℝ)-a)*n) ≤ ((q:ℝ)-ε)*n := by
  let e := b*a/4
  have pe : 0 < e := by unfold e; positivity
  refine ⟨e,pe,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1/e))]
    with n hn
  have k := (div_lt_iff₀ pe).mp hn
  have m := (div_pos one_pos pe).trans hn
  refine ⟨mul_lt_mul_of_pos_right (by linarith only [pa,pe]) m,?_⟩
  unfold e at *
  linarith only [mul_pos (mul_pos pb pe) m,k]
end Motion

end CutOverlaps.Lorentz
end

/-! Uniform record counts in an entire strip and in every fiber over a vector cell. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory CutOverlaps.Angles CutOverlaps.Phase CutOverlaps.Components
namespace Motion
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]

variable [FiniteDimensional ℝ E]

theorem scalar_mesh (n M : ℕ) :
    ((M * 2^n : ℕ) : ℝ) * period n = M := by
  push_cast
  rw [mul_assoc,TestGeometry.cancel_period,mul_one]

theorem ceiling_pow (n L d C : ℕ) (p : 1 ≤ L) :
    C * (2*(L * 2^n)+1)^d ≤ C * 3^d * L^d * 2^(d*n) := by
  have b : 1 ≤ L*2^n := by have : 0 < L := p; exact Nat.succ_le_of_lt (by positivity)
  have t : 2*(L*2^n)+1 ≤ 3*(L*2^n) := by omega
  refine (Nat.mul_le_mul_left C (Nat.pow_le_pow_left t d)).trans_eq ?_
  rw [mul_pow,mul_pow,←pow_mul,mul_comm n d]
  ring

def quota (E ι : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] [LinearOrder ι] (D : ℕ) :=
  overhead E ι D * 3^(Fintype.card (Axes ι))

theorem strip (e : OrthonormalBasis ι ℝ E) (n : ℕ) (g : X → Motion E) {L : ℕ}
    (p : 1 ≤ L) (h : ∀ x, |(g x).1.toAdd| ≤ L) :
    (record e n g).parts.card ≤ quota E ι 1 * L^Fintype.card (Axes ι) *
      2^(Fintype.card (Axes ι)*n) := by
  have a : ∀ x ∈ (Set.univ : Set X), ∀ R, ∀ j ∈ (Set.univ : Set (Axes ι)),
      |chart e R (g x) j| ≤ ((L*2^n : ℕ):ℝ)*period n := by
    intro x _ R j _
    rw [scalar_mesh]
    cases j with
    | none => exact h x
    | some j => exact (read_bound e R (g x) j).trans (by exact_mod_cast p)
  obtain ⟨U,c,hit⟩ := pack e n g Set.univ (fun _ => e) Set.univ (L := L*2^n) (D := 1)
    le_rfl a (by simp)
  refine (Finset.card_le_card ?_).trans (c.trans (le_trans ?_ (ceiling_pow n L _ _ p)))
  · intro V hv
    obtain ⟨x,rfl⟩ := (record e n g).finite.mem_toFinset.mp hv
    exact hit x (mem_univ _)
  exact le_of_eq (congrArg (fun d => overhead E ι 1 * (2 * (L * 2^n)+1)^d)
    (@Fintype.card_congr _ _ _ _ (Equiv.Set.univ _)))

variable [Nonempty ι]

theorem fibre (e : OrthonormalBasis ι ℝ E) (n : ℕ) (g : X → Motion E)
    {z : E} (hz : ‖z‖ = 1) (s : Set X) {D : ℕ} (d : 1 ≤ D)
    (h : ∀ x ∈ s, ∀ y ∈ s,
      |(g x).1.toAdd - (g y).1.toAdd| ≤ D * period n ∧
      dist ((g x).2.symm z) ((g y).2.symm z) ≤ D * period n) :
    ∃ U : Finset (Set X), U.card ≤ quota E ι D *
      2^((Fintype.card (Axes ι)-Fintype.card ι)*n) ∧
      ∀ x ∈ s, (record e n g).atPoint x ∈ U := by
  choose b hb using target_basis e hz
  have a : ∀ x ∈ s, ∀ R, ∀ j ∈ residual ι,
      |chart (b R) R (g x) j| ≤ ((1*2^n : ℕ):ℝ)*period n := by
    intro x _ R j hj
    rw [scalar_mesh,Nat.cast_one]
    cases j with
    | none => exact (residual_entry hj rfl).elim
    | some j => exact read_bound _ _ _ _
  obtain ⟨U,c,hit⟩ := pack e n g s b (residual ι) (L := 1*2^n) d a
    (fun x hx y hy R _ hi =>
      slot_bound _ _ (hb R) _ _ (h x hx y hy).1 (h x hx y hy).2 hi)
  have l := c.trans (ceiling_pow n 1 _ _ le_rfl)
  rw [one_pow,mul_one,residual_size] at l
  refine ⟨U,l.trans ?_,hit⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.sub_le ..)))
end Motion

end CutOverlaps.Lorentz
end

/-! A single entropy flag works for all orthogonal directions. The angular test may vary between labels. Any fixed-dimensional vector cell then has mass bounded by the stated power of two, uniformly in its location. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory CutOverlaps.Angles CutOverlaps.Phase CutOverlaps.Components
namespace Motion
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]

open Filter Topology

def Ready (q C M n : ℕ) (ε α β : ℝ) : Prop :=
  1 ≤ M*n ∧ ((C * (M*n)^q * 2^(q*n) : ℕ):ℝ) * tolerance ((q+ε)*n) ≤ 1 ∧
    ((q:ℝ)-α)*n < ((q:ℝ)+ε)*n ∧
    ((q:ℝ)+ε)*n+1-β*(((q:ℝ)+ε)*n-((q:ℝ)-α)*n) ≤ ((q:ℝ)-ε)*n

theorem prepared (q : ℕ) {α β : ℝ} (a : 0 < α) (b : 0 < β) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C M : ℕ, 0 < M → ∀ᶠ n : ℕ in atTop, Ready q C M n ε α β := by
  obtain ⟨ε,p,h⟩ := entropy_slack q a b
  refine ⟨ε,p,?_⟩
  intro C M m
  filter_upwards [h,polynomial_count C M q p,eventually_gt_atTop 0] with n hn k l
  exact ⟨Nat.mul_pos m l,k,hn⟩

variable [FiniteDimensional ℝ E] {n M : ℕ} {ε α β : ℝ}

theorem screen (e : OrthonormalBasis ι ℝ E) (μ : Measure X) (Y : Cells X)
    {Ω : Type*} (g : Ω → X → Motion E)
    (r : Ready (Fintype.card (Axes ι)) (quota E ι 1) M n ε α β)
    (bound : ∀ y x, |(g y x).1.toAdd| ≤ ((M*n:ℕ):ℝ))
    (rich : ∀ y, ((Fintype.card (Axes ι):ℝ)-ε)*n ≤ Cells.entropy μ univ (record e n (g y)) Y) :
    ∃ s : Angles.Screen μ Ω β, s.label = Y ∧ (∀ y, s.angle y = record e n (g y)) ∧
      s.t = ((Fintype.card (Axes ι):ℝ)-α)*n := by
  let q : ℝ := Fintype.card (Axes ι)
  have count (y : Ω) : (record e n (g y)).parts.card * tolerance ((q+ε)*n) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (strip e n (g y) r.1 (bound y)))
      (tolerance_pos _).le).trans r.2.1
  exact ⟨⟨Y,fun y => record e n (g y),(q-α)*n,(q+ε)*n,r.2.2.1,count,
    fun y => r.2.2.2.trans (rich y)⟩,rfl,fun _ => rfl,rfl⟩

variable [Nonempty ι]

theorem listed (e : OrthonormalBasis ι ℝ E) (g : X → Motion E) (Y : Cells X)
    (n : ℕ) (α : ℝ) (s : Set X) {D : ℕ} (d : 1 ≤ D)
    (sets : ∀ x, ∃ z : E, ‖z‖ = 1 ∧ ∀ u ∈ Y.atPoint x ∩ s, ∀ v ∈ Y.atPoint x ∩ s,
      |(g u).1.toAdd - (g v).1.toAdd| ≤ D * period n ∧
      dist ((g u).2.symm z) ((g v).2.symm z) ≤ D * period n) :
    Listed (record e n g) Y s (((Fintype.card (Axes ι):ℝ)-α)*n)
      (quota E ι D * tolerance (((Fintype.card ι:ℝ)-α)*n)) := by
  intro x
  obtain ⟨z,hz,l⟩ := sets x
  obtain ⟨U,hU,cover⟩ := fibre e n g hz _ d l
  refine ⟨U,?_,fun y hy sy => cover y ⟨hy,sy⟩⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hU) (tolerance_pos _).le).trans_eq
    (fibre_count _ _ _ _ (slots_le ι) α)

end Motion

end CutOverlaps.Lorentz
end
