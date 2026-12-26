import CutOverlaps.ConformalPrefixEntropy

/-! Group a finite cover by occupied labels. At order zero every
actual cell of the image is counted, including boundary cells that
may receive zero probability. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

variable {A I J : Type*} {m n j : ℕ}

variable {X Y Z : Type*} [MeasurableSpace X]
variable [Fintype I] [Fintype J]

abbrev Occupied (F : I → Z) := ↥(Finset.univ.image F)

def label (F : I → Z) (i : I) : Occupied F :=
  ⟨F i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩

theorem label_onto (F : I → Z) : Function.Surjective (label F) := by
  rintro ⟨z,hz⟩
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp hz
  exact ⟨i,Subtype.ext e⟩

theorem charge_all {q : ℝ} (s : Finset Z) (μ : Measure X)
    [IsProbabilityMeasure μ] (L : X → Z) (onto : ∀ z ∈ s, ∃ x, L x = z)
    (V : I → Set X) (R : Z → I → Prop)
    (M : ℕ) (bound : ∀ i, (s.filter (fun z => R z i)).card ≤ M)
    (cover : ∀ x, ∃ i, x ∈ V i ∧ R (L x) i)
    (hq : 0 ≤ q) (sq : q ≤ 1) (a : ℝ) (ha : 0 ≤ a)
    (W : I → ℝ) (nn : ∀ i, 0 ≤ W i)
    (pay : ∀ i, (μ.real (V i))^q * a ≤ W i) :
    (∑ z ∈ s, (μ.real {x | L x = z})^q) * a ≤ M * ∑ i, W i := by
  rcases hq.eq_or_lt with eq|p
  · subst q
    apply le_trans _ (overlap_sum s Finset.univ R M bound W nn)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro z hz
    obtain ⟨x,rfl⟩ := onto _ hz
    obtain ⟨i,_,rel⟩ := cover x
    rw [Real.rpow_zero,←Real.rpow_zero (μ.real (V i))]
    exact (pay i).trans (Finset.single_le_sum (fun j _ => nn j)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rel⟩))
  exact charge_cover s μ L V R M bound cover p sq a ha W nn (fun _ i _ => pay i)

def bucket (V : I → Set X) (F : I → Y) (j : Y) :=
  ⋃ i ∈ Finset.univ.filter (fun i => F i = j), V i

omit [MeasurableSpace X] in
theorem in_bucket (V : I → Set X) (F : I → Y) {x : X} {i : I} (h : x ∈ V i) :
    x ∈ bucket V F (F i) :=
  mem_iUnion₂.mpr ⟨i,by simp,h⟩

theorem bucket_cost (μ : Measure X) [IsProbabilityMeasure μ] (V : I → Set X)
    (p : I → ℝ) (pay : ∀ i, μ.real (V i) ≤ p i) (F : I → Y) (j : Y) :
    μ.real (bucket V F j) ≤ mass p F j := by
  unfold bucket mass
  exact (measureReal_biUnion_finset_le _ V).trans (Finset.sum_le_sum fun i _ => pay i)

end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! Fixed-length tests among variable-length trials. One long
reference block already gives the correct per-codeword price,
up to the LS error, uniformly in the selected subfamily. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

universe u
variable {A I J : Type u} {m n j : ℕ}

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable (ρ : Measure (ℕ → A)) [IsProbabilityMeasure ρ] (h : LS ρ)

variable [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]
variable (hn : 0 < n) (W : I → Word A n) (inj : Function.Injective W)
variable (q : Law I) (hq : ∀ i, 0 < q i)

def fixed : Trial A where
  I := I
  C := {
    spell := fun i => List.ofFn (W i)
    long := fun i => by simpa using hn
    unique := by
      intro i j r
      rw [List.prefix_iff_eq_take] at r
      apply inj
      apply List.ofFn_injective
      rw [r,List.take_of_length_le (by simp)] }
  q := q
  positive := hq

def accurate (n : ℕ) (ε : ℝ) :=
  ∀ᶠ j in atTop, ∀ x : Path A, |discrepancy (surprise ρ) n j x| ≤ ε * (j*n:ℕ)

omit [Nonempty A] in
include h in
theorem accurate_large {ε : ℝ} (he : 0 < ε) : ∀ᶠ n in atTop, accurate ρ n ε :=
  of_delta h.2 ε he

omit [Nonempty A] in
theorem fixed_bill (w : Word I j) :
    (fixed hn W inj q hq).bill ρ j w = surprise ρ (j*n) (stack hn W w) := by
  rw [Trial.bill,Code.induced,Code.pack,←read_ofFn (surprise ρ) (stack hn W w),stack_list]
  rfl

include h in
theorem fixed_price {ε : ℝ} (good : accurate ρ n ε) :
    (fixed hn W inj q hq).information ρ ≤
      relative (fun i => prefixLaw ρ n (W i)) q + n*ε := by
  let Q := fixed hn W inj q hq
  let C i := surprise ρ n (W i)
  apply le_of_tendsto (Q.rate ρ h)
  filter_upwards [good,eventually_gt_atTop 0] with j hj pj
  have one (w : Word I j) : Q.bill ρ j w ≤ (∑ i, C (w i)) + ε*(j*n:ℕ) := by
    let y := stack hn W w
    have u := hj (MobiusOverlaps.Cuts.extend y)
    rw [discrepancy,←Fin.sum_univ_eq_sum_range] at u
    have e (i : Fin j) : block (i.val*n) n (MobiusOverlaps.Cuts.extend y) = W (w i) := by
      rw [←chunk_block,read_extend]
      exact stack_chunk hn W w i
    simp only [read_extend,e] at u
    rw [show Q.bill ρ j w = _ from fixed_bill ρ hn W inj q hq w,add_comm]
    exact sub_le_iff_le_add.mp (le_trans (le_abs_self _) u)
  have a := mean_le (Spectrum.window (iid q) j) (fun w _ => one w)
  rw [mean_add,mean_const,iid_sum q C] at a
  rw [Q.comparison_eq ρ h,div_le_iff₀ (Nat.cast_pos.mpr pj)]
  change mean (Spectrum.window (iid q) j) (Q.bill ρ j) - j*H q ≤
    (mean q C - H q + n*ε)*j
  rw [Nat.cast_mul] at a
  linarith only [a]

end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! A single mesh charge simultaneously covers every contributing
type. Empty layers have no occupied labels, even at order zero. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

variable {A I J : Type*} {m n j : ℕ}

variable {X Y Z : Type*}
variable [Fintype I] [Fintype J]

theorem payment {c f : ℝ} (hc : 0 ≤ c) (p : I → ℝ) (hp : ∀ i, 0 < p i)
    (F : I → Y)
    (price : Nonempty I → (1+c)* -bits (partition p (label F) c) ≤ f) :
    partition p (label F) c * mesh (f/(1+c)) ≤ 1 := by
  cases isEmpty_or_nonempty I with
  | inl empty =>
    haveI : IsEmpty (Occupied F) := ⟨fun j => by
      obtain ⟨i,_⟩ := label_onto F j
      exact isEmptyElim i⟩
    simp [partition]
  | inr live =>
    letI : Nonempty (Occupied F) := ⟨label F (Classical.arbitrary _)⟩
    have pos := partition_pos p _ hp (label_onto F) c
    rw [unit_cost (mul_pos pos (mesh_pos _)) one_pos,bits_mul pos (mesh_pos _),
      mesh_bits,show bits 1 = 0 by simp [bits]]
    have l := (le_div_iff₀' (show 0 < 1+c by positivity)).mpr (price live)
    linarith only [l]

end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! Combine the estimates at a finite family of letter histograms.
No normalization or disjointness between classes is introduced. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

variable {A I J : Type*} {m n j : ℕ}

variable {X Y Z : Type*} [MeasurableSpace X]
variable [Fintype I] [Fintype J]

theorem by_layer {c : ℝ} (s : Finset Z) (μ : Measure X)
    [IsProbabilityMeasure μ] (L : X → Z) (onto : ∀ z ∈ s, ∃ x, L x = z)
    (B : J → Type*) [∀ l, Fintype (B l)] (V : ∀ l, B l → Set X)
    (F : ∀ l, B l → Y) (p : ∀ l, B l → ℝ) (R : Z → Y → Prop)
    (M : ℕ) (bound : ∀ j, (s.filter (fun z => R z j)).card ≤ M)
    (pay : ∀ l i, μ.real (V l i) ≤ p l i)
    (cover : ∀ x, ∃ l i, x ∈ V l i ∧ R (L x) (F l i))
    (hc : 0 ≤ c) (a : ℝ) (ha : 0 ≤ a)
    (layers : ∀ l, partition (p l) (label (F l)) c * a ≤ 1) :
    (∑ z ∈ s, (μ.real {x | L x = z})^(order c)) * a ≤ M * (Fintype.card J:ℝ) := by
  let U := (l : J) × Occupied (F l)
  let G := fun j : U => bucket (V j.1) (label (F j.1)) j.2
  let C := fun j : U => mass (p j.1) (label (F j.1)) j.2
  let W := fun j : U => C j ^ (order c) * a
  have dom (j : U) : μ.real (G j) ≤ C j :=
    bucket_cost μ _ _ (pay j.1) _ _
  have nn (j : U) : 0 ≤ W j :=
    mul_nonneg (Real.rpow_nonneg (measureReal_nonneg.trans (dom j)) _) ha
  have total : (∑ j : U, W j) ≤ (Fintype.card J:ℝ) := by
    rw [Fintype.sum_sigma]
    calc
      _ ≤ ∑ _ : J, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro l _
        have h := layers l
        rw [partition,Finset.sum_mul] at h
        exact h
      _ = (Fintype.card J:ℝ) := by simp
  apply le_trans _ (mul_le_mul_of_nonneg_left total (Nat.cast_nonneg M))
  apply charge_all s μ L onto G (fun z j => R z j.2.val) M (fun j => bound _)
    _ (order_nonneg hc) (order_lt hc).le a ha W nn
  · exact fun j => mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow measureReal_nonneg (dom j) (order_nonneg hc)) ha
  intro x
  obtain ⟨l,i,h,rel⟩ := cover x
  exact ⟨⟨l,label (F l) i⟩,in_bucket _ (label (F l)) h,rel⟩

end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! Every trial is supported on the original set, including trials
whose own affine span has dimension zero. -/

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

theorem votes [Fintype A] [Nonempty A] : ∃ p : Law A, ∀ i, 0 < p i := by
  have card : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let p : Law A := ⟨fun _ => (Fintype.card A : ℝ)⁻¹,fun _ => by positivity,by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀ card.ne']⟩
  exact ⟨p,fun _ => inv_pos.mpr card⟩

theorem available [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] :
    Nonempty (Trial A) := by
  obtain ⟨p,hp⟩ := votes (A := A)
  exact ⟨fixed one_pos (fun i _ => i) (fun i j e => congrFun e 0) p hp⟩

theorem Trial.support {Q : Trial A} {D : ℝ} (image : Q.projects g K D) (hK : IsCompact K) :
    0 ≤ D ∧ ENNReal.ofReal D ≤ dimH K ∧ D ≤ (finrank ℝ E : ℝ) := by
  obtain ⟨Z,mZ,inside,_,ex⟩ := image
  haveI := Measure.isProbabilityMeasure_map (μ := (iid Q.q).μ) mZ.aemeasurable
  have pos := exact_nonneg ex.pointwise
  have live : ((iid Q.q).μ.map Z) K ≠ 0 := by
    rw [Measure.map_apply mZ hK.measurableSet,
      show Z ⁻¹' K = univ from eq_univ_of_forall inside,measure_univ]
    exact one_ne_zero
  have sub := ex.positive K live
  refine ⟨pos,sub,?_⟩
  have high := sub.trans (dimH_mono (subset_univ K))
  rw [Real.dimH_univ_eq_finrank,←ENNReal.ofReal_natCast] at high
  exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp high

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {D : Trial A → ℝ}
variable (ρ : Measure (ℕ → A)) [IsProbabilityMeasure ρ] {c : ℝ}

def objective (r : A → ℝ) (D : Trial A → ℝ) (c : ℝ) (Q : Trial A) :=
  D Q - c*(Q.information ρ / Q.chi r)

namespace System
variable (S : System K g r Y) (valid : ∀ Q : Trial A, Q.projects g K (D Q))

include S valid

theorem ceiling (h : LS ρ) (hc : 0 ≤ c) (Q : Trial A) :
    objective ρ r D c Q ≤ (finrank ℝ E : ℝ) :=
  (sub_le_self _ (mul_nonneg hc (div_nonneg (Q.information_nn ρ h)
    (S.chi_positive Q).le))).trans (Trial.support (valid Q) S.compact).2.2

end System
end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! In each type, all selected words have losses in [t,t+b].
The one-step error is uniform over the tilted law, so the bound
depends only on the ambient dimension and the LS accuracy. -/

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
variable [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]
variable {d : ℕ} {R c t b β ε : ℝ} {z : E}
variable {D : Trial A → ℝ}

namespace System
variable (S : System K g r Y) (valid : ∀ Q : Trial A, Q.projects g K (D Q))
variable (ρ : Measure (ℕ → A)) [IsProbabilityMeasure ρ] (h : LS ρ)
variable (e : Axes E d)

def overhead (R b : ℝ) := (b+1)*(finrank ℝ E : ℝ) - bits (listSize e R)

include S valid h

theorem price (hc : 0 ≤ c)
    (high : ∀ Q : Trial A, Q.Balanced m → objective ρ r D c Q ≤ β)
    (bound : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ R)
    (hz : z ∈ K) (ht : 0 < t) (pb : 0 ≤ b)
    (hn : 0 < n) (large : m ≤ n) (good : accurate ρ n ε)
    (W : I → Word A n) (inj : Function.Injective W)
    (perm : ∀ i j, (List.ofFn (W i)).Perm (List.ofFn (W j)))
    (lo : ∀ i, t ≤ loss r (List.ofFn (W i)))
    (hi : ∀ i, loss r (List.ofFn (W i)) ≤ t+b)
    {B : Type*} [Fintype B] (L : I → B) (onto : Function.Surjective L)
    (addr : B → Tag d) (one : Function.Injective addr)
    (same : ∀ i, addr (L i) = tag e t (apply g (List.ofFn (W i)) z)) :
    (1+c)* -bits (partition (fun i => prefixLaw ρ n (W i)) L c) ≤
      t*β + overhead e R b + c*(n*ε) := by
  letI : Nonempty B := ⟨L (Classical.arbitrary _)⟩
  let p := fun i => prefixLaw ρ n (W i)
  obtain ⟨q,hq,eq⟩ := optimal p L (fun _ => h.1 _ _) onto hc
  let Q := fixed hn W inj q hq
  have bal : Q.Balanced m := ⟨fun i => by
    change m ≤ (List.ofFn (W i)).length
    simpa using large,perm⟩
  have entropy : obs q L + bits (listSize e R) ≤ (t+b+1)*D Q :=
    S.label_entropy Q L (by positivity) (list_pos e R) hi
      (S.few e bound hz Q L addr one same lo pb) (valid Q)
  have bottom : t ≤ Q.chi r :=
    (mean_const q t).symm.trans_le (mean_le q fun i _ => lo i)
  have use : t*(Q.information ρ / Q.chi r) ≤ Q.information ρ := by
    have step := mul_le_mul_of_nonneg_right bottom
      (div_nonneg (Q.information_nn ρ h) (S.chi_positive Q).le)
    rw [mul_div_cancel₀ _ (S.chi_positive Q).ne'] at step
    exact step
  have beta : t*(D Q - c*(Q.information ρ / Q.chi r)) ≤ t*β :=
    mul_le_mul_of_nonneg_left (high Q bal) ht.le
  have pay : Q.information ρ ≤ relative p q + n*ε :=
    fixed_price ρ h hn W inj q hq good
  have cap := mul_le_mul_of_nonneg_left (Trial.support (valid Q) S.compact).2.2
    (show 0 ≤ b+1 by positivity)
  rw [←eq,overhead]
  linarith only [entropy,beta,cap,mul_le_mul_of_nonneg_left (use.trans pay) hc]

end System
end CutOverlaps.Lorentz.Spectrum.Prefix
end
