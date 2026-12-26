import CutOverlaps.ConformalPrefixSource

/-! The reference is charged on the entire concatenated spelling.
The uncovered part of an incomplete code contributes no mass to Q
and is never used to renormalize the reference. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

universe u
variable {A I J : Type u} {m n j : ℕ}

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable (ρ : Measure (ℕ → A)) [IsProbabilityMeasure ρ] (h : LS ρ)

namespace Trial
variable (Q : Trial A)

def bill := Q.C.induced (surprise ρ)

def information := charge (per (Q.bill ρ)) (iid Q.q) - H Q.q

def comparison (n : ℕ) :=
  mean (Spectrum.window (iid Q.q) n) fun w =>
    Real.log ((∏ i, Q.q (w i)) / ρ.real (hit (Q.C.pack w))) / Real.log 2

omit [Nonempty A] in
theorem bill_eq (w : Word Q.I n) : Q.bill ρ n w = bits (ρ.real (hit (Q.C.pack w))) := by
  rw [bill,Code.induced,read,surprise,prefix_eq]
  rfl

omit [Nonempty A] in
include h in
theorem hit_pos (w : Word Q.I n) : 0 < ρ.real (hit (Q.C.pack w)) := by
  have z := h.1 _ (Q.C.pack w).get
  rw [prefix_eq] at z
  exact z

omit [Nonempty A] [Fintype A] in
theorem total (n : ℕ) : (∑ w : Word Q.I n, ρ.real (hit (Q.C.pack w))) ≤ 1 := by
  have disjoint : (↑(Finset.univ : Finset (Word Q.I n)) : Set (Word Q.I n)).PairwiseDisjoint
      (fun w => hit (Q.C.pack w)) := by
    intro w _ v _ ne
    exact disjoint_left.mpr fun _ x y => ne (Q.C.disjoint x y)
  rw [←measureReal_biUnion_finset disjoint (fun _ _ => known _) (fun _ _ => measure_ne_top _ _)]
  exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ

include h

omit [Nonempty A] in
theorem comparison_eq (n : ℕ) :
    Q.comparison ρ n =
      mean (Spectrum.window (iid Q.q) n) (Q.bill ρ n) - n * H Q.q := by
  rw [←iid_entropy Q.q Q.positive n,H,←mean_sub,comparison]
  apply mean_eq
  intro w _
  rw [Q.bill_eq ρ,iid_weight,bits,bits,
    Real.log_div (Finset.prod_pos (fun i _ => Q.positive (w i))).ne' (Q.hit_pos ρ h w).ne']
  ring

omit [Nonempty A] in
theorem comparison_nn (n : ℕ) : 0 ≤ Q.comparison ρ n := by
  rw [Q.comparison_eq ρ h,←iid_entropy Q.q Q.positive n]
  apply sub_nonneg.mpr
  rw [show Q.bill ρ n = fun i => bits (ρ.real (hit (Q.C.pack i))) from funext (Q.bill_eq ρ)]
  exact predict _ _ (fun _ => measureReal_nonneg) (Q.total ρ n)
    (fun i _ => Q.hit_pos ρ h i)

theorem rate :
    Tendsto (fun n : ℕ => Q.comparison ρ n / n) atTop (𝓝 (Q.information ρ)) := by
  have reg := Q.C.regular (surprise ρ) (reference ρ h).regular
  apply ((reg.tends (iid Q.q)).sub_const (H Q.q)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Q.comparison_eq ρ h,sub_div,mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn : (0:ℝ)<n).ne',
    value]
  exact congrArg (· - H Q.q) (mean_div _ _ _)

theorem information_nn : 0 ≤ Q.information ρ :=
  ge_of_tendsto (Q.rate ρ h) (Eventually.of_forall fun n =>
    div_nonneg (Q.comparison_nn ρ h n) (Nat.cast_nonneg _))

end Trial
end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! From zero-order entropy in a single real grid to the uniform
internal covering exponent. Choosing a sufficiently large fixed
coordinate constant also covers the coarse radii. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

variable {A I J : Type*} {m n j : ℕ}

open Metric DistinctPressure.Pressure.Covers
open scoped ENNReal NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Set E} {d : ℕ} {s t : ℝ}
variable (e : Axes E d) (hK : IsCompact K)

theorem centres {r : ℝ≥0}
    (size : (‖e.symm.toContinuousLinearMap‖ + 1) * mesh t ≤ (r:ℝ)) :
    coveringNumber r K ≤ ↑(labels e hK t).card := by
  let U := labels e hK t
  have live (j : U) : ∃ x ∈ K, tag e t x = j.val :=
    (Set.Finite.mem_toFinset (tags_finite e hK t)).mp j.property
  choose x hx eq using live
  let V := Finset.univ.image x
  have sub : (V : Set E) ⊆ K := by
    intro y hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact hx j
  have cov : IsCover r K (V : Set E) := by
    intro y hy
    let j : U := ⟨tag e t y,labelled e hK hy t⟩
    refine ⟨x j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,?_⟩
    change edist y (x j) ≤ (r : ℝ≥0∞)
    rw [edist_dist,←ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((same_tag e (eq j).symm).trans size)
  have h := cov.coveringNumber_le_encard sub
  rw [Set.encard_coe_eq_coe_finsetCard] at h
  apply h.trans
  refine ENat.coe_le_coe.mpr (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ,Fintype.card_coe]

theorem internal
    (estimate : ∀ᶠ t in atTop, ((labels e hK t).card : ℝ) * mesh t ^ s ≤ 1) :
    Uniform K s := by
  obtain ⟨t₀,h⟩ := eventually_atTop.mp estimate
  let C := max (‖e.symm.toContinuousLinearMap‖+1) (1/mesh t₀)
  have pc : 0 < C := (div_pos one_pos (mesh_pos _)).trans_le (le_max_right _ _)
  refine ⟨C^s,?_⟩
  intro r hr small
  let t := bits ((r:ℝ)/C)
  have eq : C*mesh t = (r:ℝ) := by rw [show mesh t = _ from System.mesh_cost (div_pos hr pc),
    mul_div_cancel₀ _ pc.ne']
  have ok : t₀ ≤ t := by
    have l := (div_le_iff₀ (mesh_pos t₀)).mp (show 1/mesh t₀ ≤ C from le_max_right _ _)
    have v := bits_le (div_pos hr pc)
      ((div_le_iff₀ pc).mpr (small.le.trans (l.trans_eq (mul_comm C _))))
    rw [mesh_bits] at v
    exact v
  refine ⟨_,centres e hK (t := t)
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) (mesh_pos _).le).trans_eq eq),?_⟩
  rw [←eq,mul_comm C,Real.mul_rpow (mesh_pos t).le pc.le,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right (h t ok) (Real.rpow_nonneg pc.le _)).trans_eq (one_mul _)

theorem from_grid {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Z : X → E) (live : K.Nonempty)
    (up : ∀ᶠ t in atTop, spectrum e hK μ Z 0 t < s) :
    Uniform K s := by
  apply internal e hK
  filter_upwards [up,eventually_gt_atTop 0] with t lt ht
  have eq : energyGrid e hK μ Z 0 t = (labels e hK t).card := by
    simp [energyGrid]
  obtain ⟨x,hx⟩ := live
  have pos : 0 < ((labels e hK t).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,labelled e hK hx _⟩)
  rw [spectrum,renyi,eq,sub_zero,div_one,div_lt_iff₀ ht] at lt
  rw [unit_cost (mul_pos pos (Real.rpow_pos_of_pos (mesh_pos _) _)) one_pos,
    bits_mul pos (Real.rpow_pos_of_pos (mesh_pos _) _),bits_pow (mesh_pos _),mesh_bits,
    show bits 1 = 0 by simp [bits]]
  linarith only [lt]

end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! Prefix images contain the actual point for all continuations,
both for the reference code and for the trial. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

universe u v
variable {A I J : Type u} {E : Type v} [NormedAddCommGroup E]
variable {K : Set E} {g : A → E → E} {r : A → ℝ} {Y : (ℕ → A) → E} {m n j : ℕ}

namespace System
variable (S : System K g r Y)

omit [NormedAddCommGroup E] in
theorem trial_point (g : A → E → E) (C : Code A I) (Z : Path I → E)
    (step : ∀ x, Z x = apply g (C.spell (x 0)) (Z (shift 1 x)))
    (n : ℕ) (x : Path I) :
    Z x = apply g (C.pack (block 0 n x)) (Z (shift n x)) := by
  induction n with
  | zero => simp [Code.pack,apply]
  | succ n ih =>
    have eq : shift 1 (shift n x) = shift (↑(n+1:ℕ)) x := by
      funext i
      simp only [shift]
      congr 1
      omega
    rw [C.merge,apply_append]
    have u : C.pack (block n 1 x) = C.spell (x n) := by
      rw [Code.pack,List.ofFn_succ]
      simp [block]
    have a := step (shift n x)
    rw [eq,show shift n x 0 = x n by simp [shift]] at a
    rw [u,←a,←ih]

include S

theorem chi_positive (Q : Trial A) : 0 < Q.chi r :=
  Finset.sum_pos (fun i _ => mul_pos (Q.positive _) (S.positive_word _ (Q.C.long i)))
    Finset.univ_nonempty

theorem letter_point (x : ℕ → A) (n : ℕ) :
    Y x = apply g (List.ofFn (firstWord n x)) (Y (fun j => x (j+n))) := by
  induction n generalizing x with
  | zero => simp [apply]
  | succ n ih =>
    rw [List.ofFn_succ]
    apply (S.step x).trans
    change g (x 0) _ = g (x 0) _
    rw [ih (fun i => x (i+1))]
    rfl

theorem hit_point (v : List A) (x : ℕ → A) (h : x ∈ hit v) :
    ∃ z ∈ K, Y x = apply g v z := by
  have e := S.letter_point x v.length
  rw [show firstWord v.length x = v.get from h,List.ofFn_get] at e
  exact ⟨_,S.inK _,e⟩

theorem follows (C : Code A I) (Z : Path I → E) (inside : ∀ x, Z x ∈ K)
    (step : ∀ x, Z x = apply g (C.spell (x 0)) (Z (shift 1 x)))
    {R : ℝ} (bound : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ R)
    (j : ℕ) (x : Path I) (y : ℕ → A)
    (e : C.decoder j y = flag (block 0 j x)) :
    dist (Z x) (Y y) ≤ R * mesh (loss r (C.pack (block 0 j x))) := by
  obtain ⟨z,hz,u⟩ := S.hit_point _ _ (C.decoder_eq.mp e)
  rw [u,trial_point g C Z step j x,S.scale _ (inside _) hz,mul_comm R]
  exact mul_le_mul_of_nonneg_left (bound _ (inside _) _ hz) (mesh_pos _).le

end System
end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! Typical spellings for a positive code law. The likelihood-ratio
estimate holds pointwise on a set whose probability tends to one. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

universe u
variable {A I J : Type u} {m n j : ℕ}

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable (ρ : Measure (ℕ → A)) [IsProbabilityMeasure ρ] (h : LS ρ)

namespace Trial
variable (Q : Trial A)

variable {b : ℝ}

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem bits_word (w : Word Q.I n) :
    bits (Spectrum.window (iid Q.q) n w) = ∑ i, bits (Q.q (w i)) := by
  rw [iid_weight,bits,Real.log_prod (fun i _ => (Q.positive _).ne'),
    ←Finset.sum_neg_distrib,Finset.sum_div]
  rfl

include h

theorem typical (high : Q.information ρ < b) :
    ∀ᵐ x ∂(iid Q.q).μ, ∀ᶠ n in atTop,
      Q.bill ρ n (block 0 n x) ≤
        bits (Spectrum.window (iid Q.q) n (block 0 n x)) + n*b := by
  let ε := (b-Q.information ρ)/2
  have pe : 0 < ε := half_pos (sub_pos.mpr high)
  let p := iid Q.q
  have erg : Ergodic (shift 1) p.μ := (Line.bernoulli (realize Q.q)).ergodic one_ne_zero
  have reg : Regular (per (Q.bill ρ)) := Q.C.regular (surprise ρ) (reference ρ h).regular
  have a : H Q.q-ε < H Q.q := sub_lt_self _ pe
  filter_upwards [pointwise p erg _ reg (lt_add_of_pos_right _ pe),
    iid_lower Q.q (fun i => bits (Q.q i)) a] with x upper lower
  filter_upwards [upper,lower] with n u l
  rw [Q.bits_word]
  unfold ε information at u l
  unfold p at u
  linarith only [u,l]

omit [Nonempty A] in
theorem matched (x : Path Q.I) (cheap : Q.bill ρ n (block 0 n x) ≤
    bits (Spectrum.window (iid Q.q) n (block 0 n x)) + n*b) :
    mesh (n*b) * (iid Q.q).μ.real {x' | block 0 n x' = block 0 n x} ≤
      ρ.real {y | Q.C.decoder n y = flag (block 0 n x)} := by
  let w := block 0 n x
  have pos : 0 < Spectrum.window (iid Q.q) n w := by
    rw [iid_weight]
    exact Finset.prod_pos fun _ _ => Q.positive _
  have e : {y | Q.C.decoder n y = flag w} = hit (Q.C.pack w) := Set.ext fun _ => Q.C.decoder_eq
  change mesh (n*b) * (iid Q.q).μ.real (cylinder 0 w) ≤ ρ.real {y | Q.C.decoder n y = flag w}
  rw [e,←Spectrum.window_eq,unit_cost (mul_pos (mesh_pos _) pos) (Q.hit_pos ρ h w),
    bits_mul (mesh_pos _) pos,mesh_bits,add_comm ((n:ℝ)*b),←Q.bill_eq ρ]
  exact cheap

end Trial
end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! Use every word of loss in [t,t+b], grouped by length. A first
crossing argument is used only for coverage. Events at distinct
lengths need not be disjoint. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

variable {A I J : Type*} {m n j : ℕ}

variable {a b t : ℝ} {r : A → ℝ}

abbrev Slice (r : A → ℝ) (t b : ℝ) (n : ℕ) :=
  {w : Word A n // t ≤ loss r (List.ofFn w) ∧ loss r (List.ofFn w) ≤ t+b}

def levels (a t : ℝ) := steps a t + 1

theorem many_levels (a t : ℝ) : 0 < levels a t := Nat.succ_pos _

theorem bounds (lo : ∀ i, a ≤ bits (r i)) (hi : ∀ i, bits (r i) ≤ b)
    (v : List A) : v.length*a ≤ loss r v ∧ loss r v ≤ v.length*b := by
  induction v with
  | nil => simp [loss]
  | cons i v ih =>
    change (v.length+1 : ℕ)*a ≤ bits (r i) + loss r v ∧
      bits (r i) + loss r v ≤ (v.length+1:ℕ)*b
    push_cast
    constructor
    · linarith only [lo i,ih.1]
    · linarith only [hi i,ih.2]

theorem late (pb : 0 < b) (lo : ∀ i, a ≤ bits (r i)) (hi : ∀ i, bits (r i) ≤ b) {N : ℕ}
    (ht : N*b < t) (w : Slice r t b n) : N < n := by
  have h := (bounds lo hi (List.ofFn w.val)).2
  rw [List.length_ofFn] at h
  exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right (ht.trans_le (w.property.1.trans h)) pb.le)

theorem crossing (pa : 0 < a) (lo : ∀ i, a ≤ bits (r i)) (hi : ∀ i, bits (r i) ≤ b)
    (ht : 0 < t) (x : ℕ → A) :
    ∃ l : Fin (levels a t), ∃ w : Slice r t b l.val, firstWord l.val x = w.val := by
  let f n := loss r (List.ofFn (firstWord n x))
  have endpt : t ≤ f (steps a t) := by
    apply (enough_steps pa t).trans
    simpa only [List.length_ofFn] using (bounds lo hi (List.ofFn (firstWord (steps a t) x))).1
  have crossed : ∃ n, t ≤ f n := ⟨_,endpt⟩
  have first := Nat.find_spec crossed
  have last := Nat.find_min' crossed endpt
  refine ⟨⟨_,Nat.lt_succ_of_le last⟩,⟨_,first,?_⟩,rfl⟩
  change f (Nat.find crossed) ≤ t+b
  generalize e : Nat.find crossed = k at first ⊢
  cases k with
  | zero => exact False.elim (ht.not_ge (by simpa [f,loss] using first))
  | succ i =>
    have prev : f i < t := lt_of_not_ge (Nat.find_min crossed (by omega))
    have eq : List.ofFn (firstWord (i+1) x) = List.ofFn (firstWord i x) ++ [x i] := by
      rw [List.ofFn_succ',List.concat_eq_append]
      rfl
    unfold f
    rw [eq,System.loss_append]
    exact add_le_add prev.le (by simpa [loss] using hi (x i))

end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! The trial is a positive law on an arbitrary finite prefix code.
The reference continuation is unconstrained once the selected word
has been read, including when some spellings cannot be decoded. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

universe u v
variable {A I J : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {g : A → E → E} {r : A → ℝ} {Y : (ℕ → A) → E} {m n j : ℕ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {d : ℕ} {a b c q T t : ℝ}

namespace System
variable (S : System K g r Y)
variable (ρ : Measure (ℕ → A)) [IsProbabilityMeasure ρ] (h : LS ρ)
variable (e : Axes E d)

include h

theorem lower_at (hc : 0 < c) (Q : Trial A) {D : ℝ}
    (image : Q.projects g K D) (ha : 0 < a) (fast : a < Q.chi r)
    (cheap : Q.information ρ < b) (tgt : T < D-c*(b/a)) :
    ∀ᶠ t : ℝ in atTop, T < spectrum e S.compact ρ Y (order c) t := by
  obtain ⟨Z,mZ,inside,step,ex⟩ := image
  obtain ⟨R,pR,bound⟩ := S.radius
  have pos := (Q.information_nn ρ h).trans cheap.le
  let good (j : ℕ) (w : Word Q.I j) :=
    j*a ≤ loss r (Q.C.pack w) ∧
    Q.bill ρ j w ≤ bits (Spectrum.window (iid Q.q) j w) + j*b
  have typ : ∀ᵐ x ∂(iid Q.q).μ, ∀ᶠ j in atTop, good j (block 0 j x) := by
    filter_upwards [Q.typical ρ h cheap,
      iid_lower Q.q (fun i => loss r (Q.C.spell i)) fast] with x hx hy
    filter_upwards [hx,hy] with j lj kj
    exact ⟨by rw [loss_block]; exact kj,lj⟩
  apply lower_from_trial e S.compact (iid Q.q).μ ρ Z Y inside S.inK mZ ex.pointwise
    (fun j => block 0 j) Q.C.decoder (fun _ => measurable_block _ _) Q.C.decoder_meas
    (fun _ => flag) (fun _ => flag_inj) ha pos hc pR.le tgt good typ
    (fun _ x h' => Q.matched ρ h x h'.2)
  intro j x hx y hy
  apply (S.follows Q.C Z inside step bound j x y hy).trans
  apply mul_le_mul_of_nonneg_left _ pR.le
  rw [unit_cost (mesh_pos _) (mesh_pos _),mesh_bits,mesh_bits]
  exact hx.1

theorem lower (hc : 0 < c) (Q : Trial A) {D : ℝ}
    (image : Q.projects g K D) (tgt : T < D-c*(Q.information ρ / Q.chi r)) :
    ∀ᶠ t : ℝ in atTop, T < spectrum e S.compact ρ Y (order c) t := by
  have p := S.chi_positive Q
  have lim : Tendsto (fun z : ℝ => D-c*((Q.information ρ+z)/(Q.chi r-z)))
      (𝓝[>] 0) (𝓝 (D-c*(Q.information ρ / Q.chi r))) := by
    have z : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [sub_zero,add_zero] using
      (((z.const_add (Q.information ρ)).div (z.const_sub (Q.chi r)) (by simpa using p.ne')).const_mul c).const_sub D
  obtain ⟨δ,l,small,pd⟩ := ((lim.eventually_const_lt tgt).and
    ((eventually_lt_nhds p).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin)).exists
  exact S.lower_at ρ h e hc Q image (sub_pos.mpr small) (sub_lt_self _ pd)
    (lt_add_of_pos_right _ pd) l

end System
end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! Constant-composition codes. The finer partition by letter counts
still has polynomial size, and every trial in it has a single length
and a single similarity ratio. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

variable {A I J : Type*} {m n j : ℕ}

variable {a b t : ℝ} {r : A → ℝ}

def Trial.Balanced (Q : Trial A) (N : ℕ) : Prop :=
  (∀ i, N ≤ (Q.C.spell i).length) ∧
  ∀ i j, (Q.C.spell i).Perm (Q.C.spell j)

theorem Trial.Balanced.equal {Q : Trial A} (h : Q.Balanced n) (r : A → ℝ) (i j : Q.I) :
    (Q.C.spell i).length = (Q.C.spell j).length ∧
    loss r (Q.C.spell i) = loss r (Q.C.spell j) :=
  ⟨(h.2 i j).length_eq,((h.2 i j).map (fun a => bits (r a))).sum_eq⟩

abbrev TypeIndex (A : Type*) (a t : ℝ) :=
  Fin (levels a t) × (A → Fin (levels a t))

theorem type_count [Fintype A] (a t : ℝ) :
    Fintype.card (TypeIndex A a t) = (levels a t)^(Fintype.card A + 1) := by
  unfold TypeIndex
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.pow_succ']

def realizesCounts (w : List A) (c : A → Fin n) := ∀ i, w.count i = (c i).val

abbrev ClassWords (r : A → ℝ) (b : ℝ) (l : TypeIndex A a t) :=
  {w : Word A l.1.val // (t ≤ loss r (List.ofFn w) ∧ loss r (List.ofFn w) ≤ t+b) ∧
    realizesCounts (List.ofFn w) l.2}

theorem letters {l : TypeIndex A a t} (i j : ClassWords r b l) :
    (List.ofFn i.val).Perm (List.ofFn j.val) :=
  List.perm_iff_count.mpr fun x => (i.property.2 x).trans (j.property.2 x).symm

theorem captured (pa : 0 < a) (lo : ∀ i, a ≤ bits (r i)) (hi : ∀ i, bits (r i) ≤ b)
    (ht : 0 < t) (x : ℕ → A) :
    ∃ l : TypeIndex A a t, ∃ w : ClassWords r b l, firstWord l.1.val x = w.val := by
  obtain ⟨j,w,hw⟩ := crossing pa lo hi ht x
  have len : (List.ofFn w.val).length < levels a t := by rw [List.length_ofFn]; exact j.isLt
  let c := fun i => (⟨(List.ofFn w.val).count i,List.count_le_length.trans_lt len⟩ :
    Fin (levels a t))
  exact ⟨⟨j,c⟩,⟨w.val,w.property,fun _ => rfl⟩,hw⟩

end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! Change a subprobability law by prescribing a new label law,
retaining the original conditional weights within each label.
There is no normalization of the selected reference cylinders. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

variable {A I J : Type*} {m n j : ℕ}

variable [Fintype I] [Fintype J]
variable (p : I → ℝ) (L : I → J)

def mass (j : J) := ∑ i ∈ Finset.univ.filter (fun i => L i = j), p i

omit [Fintype J] in
theorem live (hp : ∀ i, 0 < p i) (onto : Function.Surjective L) (j : J) :
    0 < mass p L j := by
  obtain ⟨i,rfl⟩ := onto j
  exact Finset.sum_pos (fun _ _ => hp _) ⟨i,by simp⟩

def relative (q : Law I) := mean q (fun i => bits (p i)) - H q

theorem prescribe (hp : ∀ i, 0 < p i) (onto : Function.Surjective L)
    (q : Law J) (hq : ∀ j, 0 < q j) :
    ∃ l : Law I, (∀ i, 0 < l i) ∧ stdSimplex.map L l = q ∧
      relative p l = relative (mass p L) q := by
  let w i := p i * (q (L i) / mass p L (L i))
  have pm := live p L hp onto
  have pos i : 0 < w i := mul_pos (hp i) (div_pos (hq _) (pm _))
  have sum j : (∑ i ∈ Finset.univ.filter (fun i => L i = j), w i) = q j := by
    calc
      _ = ∑ i ∈ Finset.univ.filter (fun i => L i = j), p i * (q j / mass p L j) :=
        Finset.sum_congr rfl fun i hi => by unfold w; rw [(Finset.mem_filter.mp hi).2]
      _ = _ := by
        rw [←Finset.sum_mul]
        exact mul_div_cancel₀ _ (pm _).ne'
  let l : Law I := ⟨w,fun i => (pos i).le,by
    rw [←Finset.sum_fiberwise Finset.univ L]
    simp only [sum,stdSimplex.sum_eq_one]⟩
  have e : stdSimplex.map L l = q := by
    ext j
    rw [marginal]
    exact sum _
  refine ⟨l,pos,e,?_⟩
  rw [←e,relative,relative,H,H,mean_map,mean_map,←mean_sub,←mean_sub]
  apply mean_eq
  intro i _
  change bits (p i) - bits (p i * (q (L i) / mass p L (L i))) =
    bits (mass p L (L i)) - bits (stdSimplex.map L l (L i))
  rw [e,bits_mul (hp _) (div_pos (hq _) (pm _)),bits_div (hq _) (pm _)]
  ring

def partition (c : ℝ) := ∑ j, (mass p L j)^(order c)

theorem partition_pos [Nonempty J] (hp : ∀ i, 0 < p i) (onto : Function.Surjective L)
    (c : ℝ) : 0 < partition p L c :=
  Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (live p L hp onto _) _) Finset.univ_nonempty

theorem optimal [Nonempty J] (hp : ∀ i, 0 < p i) (onto : Function.Surjective L)
    {c : ℝ} (hc : 0 ≤ c) :
    ∃ l : Law I, (∀ i, 0 < l i) ∧
      obs l L - c*relative p l = (1+c)* -bits (partition p L c) := by
  let w j := (mass p L j)^(order c)
  have pw j : 0 < w j := Real.rpow_pos_of_pos (live p L hp onto _) _
  have Z := partition_pos p L hp onto c
  let q : Law J := ⟨fun j => w j / partition p L c,fun j => (div_pos (pw j) Z).le,by
    rw [←Finset.sum_div]
    exact div_self Z.ne'⟩
  have hq (j) : 0 < q j := div_pos (pw j) Z
  obtain ⟨l,pl,e,u⟩ := prescribe p L hp onto q hq
  refine ⟨l,pl,?_⟩
  have h : H q = order c * mean q (fun j => bits (mass p L j)) - bits (partition p L c) := by
    rw [H,←mean_mul]
    calc
      _ = mean q (fun j => order c * bits (mass p L j) - bits (partition p L c)) := by
        apply mean_eq
        intro j _
        rw [←bits_pow (live p L hp onto _)]
        exact bits_div (pw j) Z
      _ = _ := by rw [mean_sub,mean_const]
  rw [obs,e,u,relative,h,order]
  have nz : 1+c ≠ 0 := by positivity
  field_simp
  ring

end CutOverlaps.Lorentz.Spectrum.Prefix
end
