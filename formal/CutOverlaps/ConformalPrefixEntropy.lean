import CutOverlaps.ConformalPrefixLower

/-! Condition on a coarse label. The conditional weights of the
letters visible from any one ball sum to at most the number of
visible labels. This allows overlaps of arbitrary multiplicity. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

variable {A I J : Type*} {m n j : ℕ}

variable [Fintype I] [Fintype J]
variable (p : Law I) (hp : ∀ i, 0 < p i) (L : I → J)

def withinLabel (i : I) := p i / stdSimplex.map L p (L i)

def chance (w : Word I n) := ∏ i, stdSimplex.map L p (L (w i))

include hp

theorem label_pos (i : I) : 0 < stdSimplex.map L p (L i) :=
  (hp i).trans_le (marginal_le _ _ _)

theorem conditional_pos (i : I) : 0 < withinLabel p L i :=
  div_pos (hp _) (label_pos p hp L _)

theorem product_weight (w : Word I n) :
    (∏ i, p (w i)) = chance p L w * ∏ i, withinLabel p L (w i) := by
  rw [chance,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ =>
    (mul_div_cancel₀ _ (label_pos p hp L (w i)).ne').symm

theorem visible {P : I → Prop} (T : Finset J) (inside : ∀ i, P i → L i ∈ T) :
    (∑ i, if P i then withinLabel p L i else 0) ≤ (T.card : ℝ) := by
  rw [←Finset.sum_fiberwise Finset.univ L]
  have aux (j : J) : (∑ i ∈ Finset.univ.filter fun i => L i = j,
      if P i then withinLabel p L i else 0) ≤ if j ∈ T then 1 else 0 := by
    split_ifs with hj
    · calc
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i => L i = j), p i / stdSimplex.map L p j := by
          apply Finset.sum_le_sum
          intro i hi
          rw [←(Finset.mem_filter.mp hi).2]
          split
          · exact le_rfl
          · exact (conditional_pos p hp L i).le
        _ ≤ 1 := by
          rw [←Finset.sum_div,←marginal]
          exact div_self_le_one _
    · apply Finset.sum_nonpos
      intro i hi
      have f : ¬P i := fun h => hj ((Finset.mem_filter.mp hi).2 ▸ inside i h)
      simp [f]
  apply (Finset.sum_le_sum fun j _ => aux j).trans
  rw [Finset.sum_boole]
  simp

theorem surprise_label (w : Word I n) :
    bits (chance p L w) = ∑ i, bits (stdSimplex.map L p (L (w i))) := by
  rw [chance,bits,Real.log_prod (fun i _ => (label_pos p hp L _).ne'),
    ←Finset.sum_neg_distrib,Finset.sum_div]
  rfl

theorem chances [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {s : ℝ} (low : s < obs p L) :
    ∀ᵐ x ∂(iid p).μ, ∀ᶠ n in atTop, chance p L (block 0 n x) ≤ mesh (n*s) := by
  rw [obs_eq] at low
  filter_upwards [iid_lower p _ low] with x hx
  filter_upwards [hx] with n hn
  have pos : 0 < chance p L (block 0 n x) :=
    Finset.prod_pos fun _ _ => label_pos p hp L _
  rw [unit_cost pos (mesh_pos _),mesh_bits,surprise_label p hp L]
  exact hn

end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! Removing the first letter from a spelling that intersects a ball.
With one extra bit per level the diameter of the possible suffixes
fits into a ball of the next radius, even without an inverse on E. -/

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

variable (Q : Trial A) {u v M : ℝ}

def canHit (K : Set E) (g : A → E → E) (v : ℝ) (y : E) (w : Word Q.I n) :=
  ∃ z ∈ K, dist (apply g (Q.C.pack w) z) y ≤ mesh (n*v)

def canStart (K : Set E) (g : A → E → E) (u : ℝ) (y : E) (i : Q.I) :=
  ∃ z ∈ K, dist (apply g (Q.C.spell i) z) y ≤ mesh u

theorem extend (i : Q.I) (w : Word Q.I n) :
    Q.C.pack (Fin.cons i w) = Q.C.spell i ++ Q.C.pack w := by
  simp [Code.pack,List.ofFn_succ]

theorem smaller {a b : ℝ} (h : a ≤ b) : mesh b ≤ mesh a := by
  rw [unit_cost (mesh_pos _) (mesh_pos _),mesh_bits,mesh_bits]
  exact h

theorem twice_mesh (u : ℝ) (n : ℕ) :
    mesh ((↑(n+1:ℕ))*(u+1)) + mesh ((↑(n+1:ℕ))*(u+1)) = mesh u * mesh (n*(u+1)) := by
  have e : mesh 1 = 1/2 := by norm_num [mesh,Real.rpow_neg]
  rw [show (↑(n+1:ℕ))*(u+1) = u + n*(u+1) + 1 by push_cast; ring,
    mesh_add,mesh_add,e]
  ring

include S

theorem start {y : E} {i : Q.I} {w : Word Q.I n} (hu : 0 < u)
    (hit : canHit Q K g (u+1) y (Fin.cons i w)) : canStart Q K g u y i := by
  obtain ⟨z,hz,close⟩ := hit
  rw [extend,apply_append] at close
  refine ⟨_,S.maps _ hz,close.trans (smaller ?_)⟩
  push_cast
  nlinarith [show 0 ≤ (n:ℝ) by positivity]

theorem suffix {y : E} {i : Q.I} {w : Word Q.I n}
    (short : loss r (Q.C.spell i) ≤ u)
    (hit : canHit Q K g (u+1) y (Fin.cons i w)) :
    ∃ x : E, ∀ z : Word Q.I n, canHit Q K g (u+1) y (Fin.cons i z) →
      canHit Q K g (u+1) x z := by
  obtain ⟨a,ha,ca⟩ := hit
  rw [extend,apply_append] at ca
  refine ⟨apply g (Q.C.pack w) a,?_⟩
  intro z hz
  obtain ⟨b,hb,cb⟩ := hz
  rw [extend,apply_append] at cb
  refine ⟨b,hb,le_of_mul_le_mul_left ?_ (mesh_pos (loss r (Q.C.spell i)))⟩
  rw [←S.scale _ (S.maps _ hb) (S.maps _ ha)]
  exact (dist_triangle_right _ _ y).trans ((add_le_add cb ca).trans
    ((twice_mesh u n).le.trans (mul_le_mul_of_nonneg_right (smaller short) (mesh_pos _).le)))

end System
end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! A weighted packing estimate at every depth. At each node sum
conditional weights only over letters that could occur, then move
to a ball at the previous scale. The labels need not be disjoint. -/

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

variable (Q : Trial A) {u v M : ℝ}

variable {B : Type*} [Fintype B] (L : Q.I → B)

def weight (w : Word Q.I n) := ∏ k, withinLabel Q.q L (w k)

theorem weight_ge (w : Word Q.I n) : 0 ≤ weight Q L w :=
  (Finset.prod_pos (fun _ _ => conditional_pos Q.q Q.positive L _)).le

theorem weight_cons (i : Q.I) (w : Word Q.I n) :
    weight Q L (Fin.cons i w) = withinLabel Q.q L i * weight Q L w := by
  rw [weight,Fin.prod_univ_succ]
  simp [weight]

def bounded (K : Set E) (g : A → E → E) (u M : ℝ) :=
  ∀ y : E, ∃ T : Finset B, (T.card : ℝ) ≤ M ∧ ∀ i, canStart Q K g u y i → L i ∈ T

include S

theorem tree (hu : 0 < u) (pM : 0 < M)
    (short : ∀ i, loss r (Q.C.spell i) ≤ u) (few : bounded Q L K g u M)
    (n : ℕ) (y : E) :
    (∑ w : Word Q.I n, if canHit Q K g (u+1) y w then weight Q L w else 0) ≤ M^n := by
  induction n generalizing y with
  | zero =>
    simp [weight,Word]
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_singleton _)
  | succ n ih =>
    obtain ⟨T,sz,inside⟩ := few y
    rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Q.I)),Fintype.sum_prod_type,
      pow_succ']
    have top := (visible Q.q Q.positive L T inside).trans sz
    apply le_trans _ (mul_le_mul_of_nonneg_right top (pow_nonneg pM.le n))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    change (∑ w : Word Q.I n, if canHit Q K g (u+1) y (Fin.cons i w)
      then weight Q L (Fin.cons i w) else 0) ≤ _
    by_cases has : ∃ w : Word Q.I n, canHit Q K g (u+1) y (Fin.cons i w)
    · obtain ⟨w,hit⟩ := has
      rw [if_pos (S.start Q hu hit)]
      obtain ⟨x,sub⟩ := S.suffix Q (short i) hit
      have pi := (conditional_pos Q.q Q.positive L i).le
      apply le_trans _ (mul_le_mul_of_nonneg_left (ih x) pi)
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro z _
      by_cases h : canHit Q K g (u+1) y (Fin.cons i z)
      · rw [if_pos h,if_pos (sub z h),weight_cons]
      rw [if_neg h]
      split
      · exact mul_nonneg pi (weight_ge Q L _)
      · simp
    · rw [Finset.sum_ite_of_false (fun w _ => fun h => has ⟨w,h⟩),Finset.sum_const_zero]
      apply mul_nonneg _ (pow_nonneg pM.le n)
      split
      · exact (conditional_pos Q.q Q.positive L i).le
      · exact le_rfl

end System
end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! On the set where the typical label probability is small, the
weighted packing bound becomes a uniform ball mass estimate. -/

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

variable (Q : Trial A) {u v M : ℝ}

variable {B : Type*} [Fintype B] (L : Q.I → B)

include S

theorem budget (hu : 0 < u) (pM : 0 < M)
    (short : ∀ i, loss r (Q.C.spell i) ≤ u) (few : bounded Q L K g u M)
    {Z : Path Q.I → E} (inside : ∀ x, Z x ∈ K)
    (step : ∀ x, Z x = apply g (Q.C.spell (x 0)) (Z (shift 1 x)))
    {s : ℝ} (n : ℕ) (y : E) :
    (iid Q.q).μ.real {x | chance Q.q L (block 0 n x) ≤ mesh (n*s) ∧
      dist (Z x) y < mesh (n*(u+1))} ≤ mesh (n*s)*M^n := by
  let T := Finset.univ.filter fun w : Word Q.I n =>
    chance Q.q L w ≤ mesh (n*s) ∧ canHit Q K g (u+1) y w
  let U := fun w : Word Q.I n => cylinder 0 w
  have sub : {x | chance Q.q L (block 0 n x) ≤ mesh (n*s) ∧ dist (Z x) y < mesh (n*(u+1))}
      ⊆ ⋃ w ∈ T, U w := by
    intro x hx
    refine mem_iUnion₂.mpr ⟨block 0 n x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx.1,?_⟩,rfl⟩
    refine ⟨Z (shift n x),inside _,?_⟩
    rw [←trial_point g Q.C Z step]
    exact hx.2.le
  let μ := (iid Q.q).μ
  apply (measureReal_mono (μ := μ) sub (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le T U).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (S.tree Q L hu pM short few n y) (mesh_pos _).le)
  rw [Finset.mul_sum]
  apply le_trans (b := ∑ w ∈ T, mesh (n*s) *
      (if canHit Q K g (u+1) y w then weight Q L w else 0))
  · apply Finset.sum_le_sum
    intro w hw
    obtain ⟨lt,c⟩ := (Finset.mem_filter.mp hw).2
    change (iid Q.q).μ.real (cylinder 0 w) ≤ _
    rw [if_pos c,←Spectrum.window_eq,iid_weight,product_weight Q.q Q.positive L]
    exact mul_le_mul_of_nonneg_right lt (weight_ge Q L _)
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  intro w _ _
  apply mul_nonneg (mesh_pos _).le
  split
  · exact weight_ge Q L _
  exact le_rfl

end System
end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! The label entropy bounds dimension from below up to a fixed
number of bits per codeword. No coloring or independent table of
conditional choices is necessary. -/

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

variable (Q : Trial A) {u v M : ℝ}

variable {B : Type*} [Fintype B] (L : Q.I → B)

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

include S

theorem label_entropy (hu : 0 < u) (pM : 0 < M)
    (short : ∀ i, loss r (Q.C.spell i) ≤ u) (few : bounded Q L K g u M)
    {D : ℝ} (image : Q.projects g K D) :
    obs Q.q L + bits M ≤ (u+1)*D := by
  obtain ⟨Z,mZ,inside,step,ex⟩ := image
  have pv : 0 < u+1 := by positivity
  by_contra! h
  have high := (lt_div_iff₀' pv).mpr h
  obtain ⟨d,ld,dh⟩ := exists_between high
  obtain ⟨s,ls,sh⟩ := exists_between (sub_lt_iff_lt_add.mpr ((lt_div_iff₀' pv).mp dh))
  let G n := {x | chance Q.q L (block 0 n x) ≤ mesh (n*s)}
  have known (n : ℕ) : MeasurableSet (G n) :=
    measurable_block _ _ (Set.toFinite {w : Word Q.I n | chance Q.q L w ≤ mesh (n*s)}).measurableSet
  have b := cost pv ex.pointwise mZ G known (chances Q.q Q.positive L sh)
    (fun n y => S.budget Q L hu pM short few inside step n (Z y)) ld
  have p : 0 < s+bits M-(u+1)*d := by linarith only [ls]
  obtain ⟨n,hn,en⟩ := (b.and ((tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually
    (eventually_gt_atTop (bits (1/2))))).exists
  have half : (0:ℝ) < 1/2 := by norm_num
  rw [unit_cost (mul_pos half (mesh_pos _)) (mul_pos (mesh_pos _) (pow_pos pM _)),
    bits_mul half (mesh_pos _),bits_mul (mesh_pos _) (pow_pos pM _),
    ←Real.rpow_natCast,bits_pow pM,mesh_bits,mesh_bits] at hn
  linarith only [hn,en]

end System
end CutOverlaps.Lorentz.Spectrum.Prefix
end

/-! Geometry of the label list. Its size is independent of the
number of words, the selected length and the scale. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum.Prefix

universe u v
variable {A I J : Type u} {E : Type v} [NormedAddCommGroup E]
variable {K : Set E} {g : A → E → E} {r : A → ℝ} {Y : (ℕ → A) → E} {m n j : ℕ}

variable [NormedSpace ℝ E]
variable {d : ℕ} {b R t : ℝ} {x y z : E}

namespace System
variable (S : System K g r Y)

variable (e : Axes E d)

def listSize (R : ℝ) := ((neighbours e (R+1)).card : ℝ)

theorem list_pos (R : ℝ) : 0 < listSize e R :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr (offsets_live _))

include S

omit [NormedSpace ℝ E] in
theorem small_image {v : List A}
    (bound : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ R)
    (hx : x ∈ K) (hy : y ∈ K) (cost : t ≤ loss r v) :
    dist (apply g v x) (apply g v y) ≤ R*mesh t := by
  rw [S.scale _ hx hy,mul_comm R]
  exact mul_le_mul (smaller cost) (bound _ hx _ hy) dist_nonneg (mesh_pos _).le

theorem few (bound : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ R)
    (hz : z ∈ K) (Q : Trial A) {B : Type*} [Fintype B] (L : Q.I → B)
    (addr : B → Tag d) (inj : Function.Injective addr)
    (same : ∀ i, addr (L i) = tag e t (apply g (Q.C.spell i) z))
    (lo : ∀ i, t ≤ loss r (Q.C.spell i)) (pb : 0 ≤ b) :
    bounded Q L K g (t+b) (listSize e R) := by
  intro y
  let U := neighbourhood e (R+1) (tag e t y)
  let T := Finset.univ.filter fun j => addr j ∈ U
  refine ⟨T,Nat.cast_le.mpr (le_trans ?_ (near_size e _ (tag e t y))),?_⟩
  · exact Finset.card_le_card_of_injOn addr (fun _ h => (Finset.mem_filter.mp h).2) inj.injOn
  intro i hi
  obtain ⟨x,hx,c⟩ := hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rw [same]
  apply nearby
  rw [add_mul,one_mul]
  exact (dist_triangle _ (apply g (Q.C.spell i) x) _).trans (add_le_add
    (S.small_image bound hz hx (lo i)) (c.trans (smaller (le_add_of_nonneg_right pb))))

end System
end CutOverlaps.Lorentz.Spectrum.Prefix
end
