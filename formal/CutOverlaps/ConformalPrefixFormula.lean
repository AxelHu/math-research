import CutOverlaps.ConformalPrefixCover

/-! All selected layers in one grid. The loss sandwich gives a
uniform bound on displacement from the representative, while the
labels within a layer are optimized at the original cylinder masses. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

universe u v
variable {A I J : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {g : A → E → E} {r : A → ℝ} {Y : (ℕ → A) → E} {m n j : ℕ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open Module

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {d : ℕ} {a R c t b β ε : ℝ} {z : E}
variable {D : Trial A → ℝ}

namespace System
variable (S : System K g r Y) (valid : ∀ Q : Trial A, Q.projects g K (D Q))
variable (ρ : Measure (ℕ → A)) [IsProbabilityMeasure ρ] (h : LS ρ)
variable (e : Axes E d)

theorem filter_le {X : Type*} (U V : Finset X) (P : X → Prop)
    (sub : ∀ i, P i → i ∈ V) :
    (U.filter P).card ≤ V.card :=
  Finset.card_le_card (fun i h => sub i (Finset.mem_filter.mp h).2)

include S valid h

theorem layers (hc : 0 ≤ c) (high : ∀ Q : Trial A, Q.Balanced m → objective ρ r D c Q ≤ β)
    (pa : 0 < a) (pb : 0 < b) (lo : ∀ i, a ≤ bits (r i)) (hi : ∀ i, bits (r i) ≤ b)
    (bound : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ R) (hz : z ∈ K)
    (ht : 0 < t) {N : ℕ} (late_t : (max N m)*b < t) (he : 0 < ε)
    (good : ∀ n, N ≤ n → accurate ρ n ε) :
    energyGrid e S.compact ρ Y (order c) t *
      mesh ((t*β + overhead e R b + c*(levels a t*ε))/(1+c))
      ≤ (neighbours e R).card * (levels a t : ℝ)^(Fintype.card A + 1) := by
  let B := fun l : TypeIndex A a t => ClassWords r b l
  let V := fun l (w : B l) => {x | firstWord l.1.val x = w.val}
  let F := fun l (w : B l) => tag e t (apply g (List.ofFn w.val) z)
  let p := fun l (w : B l) => prefixLaw ρ l.1.val w.val
  let L := fun x => tag e t (Y x)
  let U := labels e S.compact t
  have onto (j) (hj : j ∈ U) : ∃ x, L x = j := by
    obtain ⟨y,hy,rfl⟩ := (Set.Finite.mem_toFinset (tags_finite e S.compact t)).mp hj
    obtain ⟨x,rfl⟩ := S.cover.subset hy
    exact ⟨x,rfl⟩
  let adj := fun j k => j ∈ neighbourhood e R k
  have price (l) (i : B l) : ρ.real (V l i) ≤ p l i := (prefix_eq ρ _).symm.le
  have cover (x) : ∃ l i, x ∈ V l i ∧ adj (L x) (F l i) := by
    obtain ⟨l,w,hw⟩ := captured pa lo hi ht x
    refine ⟨l,w,hw,?_⟩
    apply nearby
    change dist (Y x) (apply g (List.ofFn w.val) z) ≤ _
    rw [S.letter_point x l.1.val,hw]
    exact S.small_image bound (S.inK _) hz w.property.1.1
  rw [←Nat.cast_pow,←type_count]
  apply by_layer U ρ L onto B V F p adj _ (fun k =>
    (filter_le U _ (fun j => adj j k) (fun _ h => h)).trans (near_size e R k))
    price cover hc _ (mesh_pos _).le
  intro l
  apply payment hc (p l) (fun _ => h.1 _ _) (F l)
  intro live
  obtain ⟨w⟩ := live
  letI : Nonempty (B l) := ⟨w⟩
  have sz : max N m < l.1.val := late pb lo hi late_t ⟨w.val,w.property.1⟩
  have pn := Nat.zero_lt_of_lt sz
  let L' := label (F l)
  have a := S.price valid ρ h e hc high bound hz ht pb.le pn ((le_max_right _ _).trans sz.le)
    (good _ ((le_max_left _ _).trans sz.le))
    (fun i : B l => i.val) Subtype.val_injective (letters (l := l))
    (fun i => i.property.1.1) (fun i => i.property.1.2)
    L' (label_onto (F l)) Subtype.val Subtype.val_injective (fun _ => rfl)
  exact a.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l.1.isLt.le) he.le) hc) _)

end System
end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! Polynomially many types cost logarithmically many bits. The
analytic estimate includes zero order without a limiting argument
in the order parameter. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

variable {A I J : Type*} {m n j : ℕ}

variable {a b c t ε C M L β T : ℝ}

theorem count_levels (pa : 0 < a) (ht : 1 ≤ t) :
    (levels a t : ℝ) ≤ (1/a+2)*t := by
  rw [levels,steps,Nat.cast_add,Nat.cast_one]
  have u := Nat.ceil_lt_add_one (div_nonneg (zero_le_one.trans ht) pa.le)
  rw [add_mul,one_div,inv_mul_eq_div]
  linarith only [u,ht]

theorem negligible (C c M k : ℝ) :
    Tendsto (fun t : ℝ => (C - (1+c)*(bits M + k*bits t))/t) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have g := ((tendsto_const_nhds (x := C-(1+c)*bits M)).div_atTop
    (tendsto_id (α := ℝ))).add ((h.div_const (Real.log 2)).const_mul ((1+c)*k))
  rw [zero_div,mul_zero,add_zero] at g
  exact g.congr fun t => by simp only [id,bits]; ring

theorem normalize (hc : 0 ≤ c) (x : ℝ) : x / (1-order c) = (1+c)*x := by
  have nz : 1+c ≠ 0 := by positivity
  rw [div_eq_iff (sub_pos.mpr (order_lt hc)).ne',order]
  field_simp
  ring

theorem many (k : ℕ) (F : ℝ → ℝ) (pos : ∀ t, 0 < F t)
    (hc : 0 ≤ c) (pa : 0 < a) (pM : 0 < M) (he : 0 < ε)
    (small : β + c*((1/a+2)*ε) < T)
    (est : ∀ᶠ t in atTop, F t * mesh ((t*β + C + c*(levels a t*ε))/(1+c))
      ≤ M * (levels a t : ℝ)^k) :
    ∀ᶠ t in atTop, -bits (F t)/(1-order c)/t < T := by
  let L := 1/a+2
  have p := mul_pos pM (pow_pos (show 0 < L by unfold L; positivity) k)
  have v := (negligible C c (M*L^k) k).eventually_lt_const (sub_pos.mpr small)
  filter_upwards [est,eventually_ge_atTop 1,v] with t charge large low
  have ht := one_pos.trans_le large
  have n : (levels a t : ℝ) ≤ L*t := count_levels pa large
  have d := pow_le_pow_left₀ (Nat.cast_nonneg _) n k
  rw [mul_pow] at d
  have u := charge.trans ((mul_le_mul_of_nonneg_left d pM.le).trans_eq (mul_assoc M (L^k) (t^k)).symm)
  have h := bits_le (mul_pos (pos _) (mesh_pos _)) u
  rw [bits_mul p (pow_pos ht k),←Real.rpow_natCast t k,bits_pow ht,bits_mul (pos _) (mesh_pos _),mesh_bits] at h
  have z := (le_div_iff₀' (show 0 < 1+c by positivity)).mp (sub_le_iff_le_add'.mpr h)
  rw [div_lt_iff₀ ht,normalize hc]
  have e := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right n he.le) hc
  change (C-(1+c)*(bits (M*L^k)+k*bits t))/t < T-(β+c*(L*ε)) at low
  linarith only [z,e,(div_lt_iff₀ ht).mp low]

end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! The upper bound in every linear coordinate grid, at all real
resolutions, with the full trial supremum or any larger bound. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

universe u v
variable {A I J : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {g : A → E → E} {r : A → ℝ} {Y : (ℕ → A) → E} {m n j : ℕ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open Module

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {d : ℕ} {a R c t b β ε : ℝ} {z : E}
variable {D : Trial A → ℝ}

namespace System
variable (S : System K g r Y) (valid : ∀ Q : Trial A, Q.projects g K (D Q))
variable (ρ : Measure (ℕ → A)) [IsProbabilityMeasure ρ] (h : LS ρ)
variable (e : Axes E d)

variable {T : ℝ}

include S

omit [InnerProductSpace ℝ E] [MeasurableSpace A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
theorem letter_costs :
    ∃ a b, 0 < a ∧ 0 < b ∧ (∀ i, a ≤ bits (r i)) ∧ (∀ i, bits (r i) ≤ b) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun i => bits (r i)) Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => bits (r i)) Finset.univ_nonempty
  exact ⟨_,_,S.positive i,S.positive j,fun k => hi k (Finset.mem_univ _),
    fun k => hj k (Finset.mem_univ _)⟩

omit [Nonempty A] [Fintype A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
theorem energy_live (hc : 0 ≤ c) (t : ℝ) :
    0 < energyGrid e S.compact ρ Y (order c) t := by
  rcases hc.eq_or_lt with h|p
  · subst c
    obtain ⟨z,hz⟩ := S.live
    have x := labelled e S.compact hz t
    have card : 0 < (labels e S.compact t).card := Finset.card_pos.mpr ⟨_,x⟩
    simpa [energyGrid,order] using card
  exact one_pos.trans_le (energy_ge e S.compact ρ Y S.inK (order_pos p) (order_lt p.le).le t)

include valid h

theorem balanced_upper (hc : 0 ≤ c) (high : ∀ Q : Trial A, Q.Balanced m → objective ρ r D c Q ≤ β) (lt : β < T) :
    ∀ᶠ t : ℝ in atTop, spectrum e S.compact ρ Y (order c) t < T := by
  obtain ⟨a,b,pa,pb,lo,hi⟩ := S.letter_costs
  obtain ⟨R,_,bound⟩ := S.radius
  obtain ⟨z,hz⟩ := S.live
  let ε := (T-β)/(c*(1/a+2)+1)
  have p : 0 < c*(1/a+2)+1 := by positivity
  have pe : 0 < ε := div_pos (sub_pos.mpr lt) p
  have small : β + c*((1/a+2)*ε) < T := by
    have e : ε * (c*(1/a+2)+1) = T-β := div_mul_cancel₀ _ p.ne'
    linarith only [e,pe]
  obtain ⟨N,good⟩ := eventually_atTop.mp (accurate_large ρ h pe)
  have pm : 0 < ((neighbours e R).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (offsets_live _))
  apply many (C := overhead e R b) (Fintype.card A + 1) _ (S.energy_live ρ e hc) hc pa pm pe small
  filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop ((max N m)*b)] with t ht late_t
  exact S.layers valid ρ h e hc high pa pb lo hi bound hz ht late_t pe good

theorem upper (hc : 0 ≤ c) (high : ∀ Q, objective ρ r D c Q ≤ β) (lt : β < T) :
    ∀ᶠ t : ℝ in atTop, spectrum e S.compact ρ Y (order c) t < T :=
  S.balanced_upper valid ρ h e (m := 0) hc (fun Q _ => high Q) lt

end System
end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! For the variational objective there is no loss in using only
arbitrarily long constant-composition codes. A small increase of
the penalty brings the comparison into the positive-order case,
even when starting at order zero. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

universe u v
variable {A I J : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {g : A → E → E} {r : A → ℝ} {Y : (ℕ → A) → E} {m n j : ℕ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open Module

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {d : ℕ} {a R c t b β ε : ℝ} {z : E}
variable {D : Trial A → ℝ}

namespace System
variable (S : System K g r Y) (valid : ∀ Q : Trial A, Q.projects g K (D Q))
variable (ρ : Measure (ℕ → A)) [IsProbabilityMeasure ρ] (h : LS ρ)
variable (e : Axes E d)

include S valid h

theorem balanced_trial (N : ℕ) (hc : 0 ≤ c) (Q : Trial A)
    (lt : β < objective ρ r D c Q) :
    ∃ P : Trial A, P.Balanced N ∧ β < objective ρ r D c P := by
  let d := Q.information ρ / Q.chi r
  have nd : 0 ≤ d := div_nonneg (Q.information_nn ρ h) (S.chi_positive Q).le
  let δ := (objective ρ r D c Q - β)/(d+1)
  have p : 0 < d+1 := by positivity
  have pd := div_pos (sub_pos.mpr lt) p
  have pc : 0 < c+δ := by change 0 < δ at pd; positivity
  have v : β < objective ρ r D (c+δ) Q := by
    have x : δ*(d+1) = D Q-c*d-β := div_mul_cancel₀ _ p.ne'
    change β < D Q - (c+δ)*d
    change 0 < δ at pd
    linarith only [x,pd]
  by_contra! bad
  have upper (P : Trial A) (bal : P.Balanced N) : objective ρ r D (c+δ) P ≤ β := by
    apply le_trans _ (bad P bal)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right pd.le)
      (div_nonneg (P.information_nn ρ h) (S.chi_positive P).le)) _
  obtain ⟨s,lo,hi⟩ := exists_between v
  let e : Axes E (finrank ℝ E) := (finBasis ℝ E).equivFun.toContinuousLinearEquiv
  obtain ⟨t,x,y⟩ := ((S.balanced_upper valid ρ h e pc.le upper lo).and
    (S.lower ρ h e pc Q (valid Q) hi)).exists
  exact x.not_ge y.le

theorem balanced_lub (N : ℕ) (hc : 0 ≤ c)
    (lub : IsLUB (range (objective ρ r D c)) β) :
    IsLUB (objective ρ r D c '' {Q : Trial A | Q.Balanced N}) β := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨Q,_,rfl⟩
    exact lub.1 (mem_range_self _)
  intro T upper
  apply lub.2
  rintro _ ⟨Q,rfl⟩
  by_contra! bad
  obtain ⟨P,bal,lt⟩ := S.balanced_trial valid ρ h N hc Q bad
  exact lt.not_ge (upper (mem_image_of_mem _ bal))

end System
end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! At order zero the same trials give all four set dimensions.
A full-support product law is used solely to invoke the common
grid bound. The resulting supremum is intrinsic to the system. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

universe u v
variable {A I J : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {g : A → E → E} {r : A → ℝ} {Y : (ℕ → A) → E} {m n j : ℕ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open Module

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {d : ℕ} {a R c t b β ε : ℝ} {z : E}
variable {D : Trial A → ℝ}

namespace System
variable (S : System K g r Y) (valid : ∀ Q : Trial A, Q.projects g K (D Q))

open DistinctPressure.Pressure.Covers

include S valid

theorem dimensions : ∃ β : ℝ, IsLUB (range D) β ∧ Distinct.Dimensions K β := by
  haveI := available (A := A)
  have cap : BddAbove (range D) := by
    refine ⟨(finrank ℝ E : ℝ),?_⟩
    rintro _ ⟨Q,rfl⟩
    exact (Trial.support (valid Q) S.compact).2.2
  let β := sSup (range D)
  have lub : IsLUB (range D) β := isLUB_csSup (range_nonempty D) cap
  have nn := (Trial.support (valid (Classical.arbitrary _)) S.compact).1.trans
    (lub.1 (mem_range_self _))
  have low : ENNReal.ofReal β ≤ dimH K := by
    have finite : dimH K ≠ ⊤ := by
      have v := dimH_mono (subset_univ K)
      rw [Real.dimH_univ_eq_finrank] at v
      exact (v.trans_lt (ENNReal.natCast_lt_top _)).ne
    apply (ENNReal.ofReal_le_iff_le_toReal finite).mpr
    apply lub.2
    rintro _ ⟨Q,rfl⟩
    exact (ENNReal.ofReal_le_iff_le_toReal finite).mp (Trial.support (valid Q) S.compact).2.1
  have up : upperBox K ≤ ENNReal.ofReal β := by
    obtain ⟨p,hp⟩ := votes (A := A)
    let e : Axes E (finrank ℝ E) := (finBasis ℝ E).equivFun.toContinuousLinearEquiv
    have gt : ∀ Q, objective (independent p) r D 0 Q ≤ β := fun Q => by
      simpa [objective] using lub.1 (mem_range_self Q)
    have tend := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add β
    rw [add_zero] at tend
    apply ge_of_tendsto (ENNReal.tendsto_ofReal tend)
    filter_upwards with n
    have lt : β < β + 1 / ((n:ℝ)+1) := lt_add_of_pos_right _ (by positivity)
    have v := S.upper valid (independent p) (independent_ls p hp) e le_rfl gt lt
    rw [show order 0 = 0 by simp [order]] at v
    exact upper_le K (nn.trans lt.le) (from_grid e S.compact _ _ S.live v)
  have l := low.trans (dimH_le_lower K)
  refine ⟨β,lub,⟨⟨le_antisymm ((dimH_le_lower K).trans ((lower_le_upper K).trans up)) low,
    le_antisymm ((packing_le_upper K).trans up) (low.trans (dimH_le_packing K)),
    le_antisymm ((lower_le_upper K).trans up) l,
    le_antisymm up (l.trans (lower_le_upper K))⟩,?_⟩⟩
  exact quotient_limit S.live nn l up

end System
end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! The positive-order variational formula. The same value is
obtained in every coordinate system. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

universe u v
variable {A I J : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {g : A → E → E} {r : A → ℝ} {Y : (ℕ → A) → E} {m n j : ℕ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open Module

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {d : ℕ} {a R c t b β ε : ℝ} {z : E}
variable {D : Trial A → ℝ}

namespace System
variable (S : System K g r Y) (valid : ∀ Q : Trial A, Q.projects g K (D Q))
variable (ρ : Measure (ℕ → A)) [IsProbabilityMeasure ρ] (h : LS ρ)
variable (e : Axes E d)

include S valid h

theorem variational {q : ℝ} (hq : 0 < q) (sq : q < 1) :
    ∃ β : ℝ, IsLUB (range (fun Q : Trial A =>
      D Q - q/(1-q)*(Q.information ρ / Q.chi r))) β ∧
      ∀ {d : ℕ} (e : Axes E d),
        Tendsto (spectrum e S.compact ρ Y q) atTop (𝓝 β) := by
  haveI := available (A := A)
  let c := q/(1-q)
  have hc := div_pos hq (sub_pos.mpr sq)
  have back : order c = q := by
    rw [order,div_eq_iff (by unfold c; positivity)]
    have nz := (sub_pos.mpr sq).ne'
    unfold c
    field_simp
    ring
  let F := objective ρ r D c
  have high : BddAbove (range F) := by
    refine ⟨(finrank ℝ E : ℝ),?_⟩
    rintro _ ⟨Q,rfl⟩
    exact S.ceiling ρ valid h hc.le Q
  have lub := isLUB_csSup (range_nonempty F) high
  refine ⟨_,lub,?_⟩
  intro d e
  rw [←back]
  apply tendsto_order.mpr
  constructor
  · intro T lt
    obtain ⟨_,⟨Q,rfl⟩,hQ,_⟩ := lub.exists_between lt
    exact S.lower ρ h e hc Q (valid Q) hQ
  intro T lt
  exact S.upper valid ρ h e hc.le (fun Q => lub.1 (mem_range_self Q)) lt

end System
end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! Common exterior fixed point, after conjugating to similarities.
Each full trial supremum is already obtained as a supremum over
constant-composition codes of arbitrarily large minimum length.
No assertion of attainment by a single code is made. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

universe u v
variable {A I J : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {g : A → E → E} {r : A → ℝ} {Y : (ℕ → A) → E} {m n j : ℕ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open Module

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {d : ℕ} {a R c t b β ε : ℝ} {z : E}
variable {D : Trial A → ℝ}

namespace System
variable (S : System K g r Y) (valid : ∀ Q : Trial A, Q.projects g K (D Q))
variable (ρ : Measure (ℕ → A)) [IsProbabilityMeasure ρ] (h : LS ρ)
variable (e : Axes E d)

include S valid

theorem balanced_dimensions :
    ∃ β : ℝ, IsLUB (range D) β ∧
      (∀ N, IsLUB (D '' {Q : Trial A | Q.Balanced N}) β) ∧
      Distinct.Dimensions K β := by
  obtain ⟨β,lub,dims⟩ := S.dimensions valid
  refine ⟨β,lub,?_,dims⟩
  obtain ⟨p,hp⟩ := votes (A := A)
  have e : objective (independent p) r D 0 = D := by
    funext Q
    simp [objective]
  intro N
  rw [←e]
  exact S.balanced_lub valid (independent p) (independent_ls p hp) N le_rfl (by rw [e]; exact lub)

include h

theorem balanced_variational {q : ℝ} (hq : 0 < q) (sq : q < 1) :
    ∃ β : ℝ, IsLUB (range (fun Q : Trial A =>
      D Q - q/(1-q)*(Q.information ρ / Q.chi r))) β ∧
      (∀ N, IsLUB ((fun Q : Trial A => D Q - q/(1-q)*(Q.information ρ / Q.chi r)) ''
        {Q : Trial A | Q.Balanced N}) β) ∧
      ∀ {d : ℕ} (e : Axes E d),
        Tendsto (spectrum e S.compact ρ Y q) atTop (𝓝 β) := by
  obtain ⟨β,lub,lim⟩ := S.variational valid ρ h hq sq
  exact ⟨β,lub,fun N => S.balanced_lub valid ρ h N
    (div_pos hq (sub_pos.mpr sq)).le lub,lim⟩

end System
end CutOverlaps.Lorentz.Spectrum.Prefix
end
