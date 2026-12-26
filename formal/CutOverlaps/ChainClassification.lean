import CutOverlaps.CoastGaps
import CutOverlaps.PacketGainSplitWitness
import DistinctPressure.CollisionSum.Condition
import DistinctPressure.Components

/-! Construct the alphabet and the guard calibration for every sufficiently large slot length. The auxiliary uniform law in the calibration is independent of the actual prescribed slot law. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Guard
open DistinctPressure DistinctPressure.CollisionSum
open DistinctPressure.PacketGain DistinctPressure.PacketGain.Guarding
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.Rows
open Components Phase Tandem

variable {A : Type*} [Fintype A] [Nonempty A] {G : Generators A}
    {ℓ d n k m L M : ℕ} {r : Atlas G} {z : r.Reserve}
    {X Y T : Type*} {u t c : ℝ}

open MeasureTheory ProbabilityTheory History.Cylinder

def Spells (S : SlotLaw G) (e : Word A ℓ ≃ S.A) :=
  S.length = ℓ ∧ ∀ u, ∀ x : unitInterval,
    ((S.letter u).act x:ℝ) = composeMaps G.map ℓ (extend (e.symm u)) x

theorem spellings (r : Atlas G) :
    ∀ᶠ ℓ : ℕ in atTop, ∃ (z : r.Reserve) (e : Word A ℓ ≃ z.S.A), Spells z.S e := by
  filter_upwards [r.charges,eventually_gt_atTop 0] with ℓ rates hℓ
  let i := Classical.arbitrary A
  let n := Fintype.card (Word A ℓ)
  letI : NeZero n := ⟨Fintype.card_pos.ne'⟩
  let e : Word A ℓ ≃ Fin n := Fintype.equivFin _
  choose f hf using fun u => r.spelling_at i e u
  let S : SlotLaw G := { A := Fin n, ν := coin n, length := ℓ, positive := hℓ, spell := f }
  obtain ⟨δ,hδ,M,hM,c,hc,price⟩ := rates (Fin n) (History.codec i e)
  obtain ⟨fees⟩ := r.fees hδ
  let z : r.Reserve := ⟨S,δ,M,c,hM,hc,fees,(History.codec i e).map r.φ,hf,by
    intro inst
    rw [Subsingleton.elim inst (instDecidableEqFin n)]
    exact price,by
    intro u
    change (coin n).real {u} = (Fintype.card (Fin n):ℝ)⁻¹
    rw [measureReal_def,coin,uniformOn_univ]
    simp⟩
  refine ⟨z,e,rfl,?_⟩
  intro u x
  apply Complex.ofReal_injective
  have hx : (x.val:ℂ) ∈ r.Δ := r.domain.sub (r.eye ⟨_,x.property,rfl⟩)
  have h := z.spells u hx
  have map : z.B u = composeMaps r.φ ℓ (extend (e.symm u)) := by
    change (History.codec i e).map r.φ u = _
    rw [← History.word_at]
    simp only [Coding.map,History.codec,History.letters,read_extend]
  rw [map,r.trace_at,r.trace.words G.mapsTo _ _ x.property] at h
  exact h.symm

end CutOverlaps.Rows
end

/-! A target alphabet in a slot is the range of the actual continuous functions on the interval. Labels are connected components at the specified real precision. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Guard
open DistinctPressure DistinctPressure.CollisionSum
open DistinctPressure.PacketGain DistinctPressure.PacketGain.Guarding
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.Rows
open Components Phase Tandem

variable {A : Type*} [Fintype A] [Nonempty A] {G : Generators A}
    {ℓ d n k m L M : ℕ} {r : Atlas G} {z : r.Reserve}
    {X Y T : Type*} {u t c : ℝ}

variable [Fintype X]

def mapAt (p : Piece G) : C(unitInterval,ℝ) := ⟨evaluate p.value.val,continuous_evaluate _⟩

abbrev Alphabet (a : X → Fin d → Piece G) (i : Fin d) :=
  Set.range (fun x => mapAt (a x i))

structure Targets (G : Generators A) (n M d : ℕ) (X : Type*) [Fintype X] where
  a : X → Fin d → Piece G
  positive : ∀ x i, 0 < (a x i).length
  same : ∀ x y i, (a x i).length = (a y i).length
  card : ∀ i, Fintype.card (Alphabet a i) ≤ M^n

def radius (M n : ℕ) (t : ℝ) := tolerance t / (M:ℝ)^n

namespace Targets

variable (D : Targets G n M d X)

def value (i : Fin d) (x : X) : Alphabet D.a i := ⟨_,x,rfl⟩

def encode (i : Fin d) : Alphabet D.a i ↪ Fin (M^n) :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (D.card i))

def label (t : ℝ) (x : X) (i : Fin d) : Fin (M^n) :=
  D.encode i (Scale.label (radius M n t) (D.value i x))

theorem evaluated (i : Fin d) (x y : X) (p : 0 ≤ c) :
    dist (D.value i x) (D.value i y) ≤ c ↔
      ∀ w, dist ((D.a x i).act w) ((D.a y i).act w) ≤ c :=
  ContinuousMap.dist_le (f:=mapAt (D.a x i)) (g:=mapAt (D.a y i)) p

theorem near (hm : 0 < M) {x y : X} (eq : D.label t y = D.label t x)
    (i : Fin d) : ∀ w, dist ((D.a x i).act w) ((D.a y i).act w) ≤ tolerance t := by
  have pos := tolerance_pos t
  apply (D.evaluated i x y pos.le).mp
  have h := (D.encode i).injective ((congrFun eq i).symm)
  have pp : 0 < (M:ℝ)^n := by positivity
  have nn : 0 ≤ radius M n t := div_nonneg pos.le pp.le
  refine (Scale.label_diameter nn h).trans ?_
  have card : (Fintype.card (Alphabet D.a i):ℝ) ≤ (M:ℝ)^n := by exact_mod_cast D.card i
  refine (mul_le_mul_of_nonneg_right card nn).trans_eq ?_
  rw [radius, mul_comm, div_mul_cancel₀ _ pp.ne']

theorem apart {x y : X} (hk : 2 * period k ≤ radius M n u) (i : Fin d)
    (different : D.label u x i ≠ D.label u y i) :
    ∃ w, 2 * period k < dist ((D.a x i).act w) ((D.a y i).act w) := by
  by_contra! same
  apply different
  exact congrArg (D.encode i) (Scale.close_label
    (((D.evaluated i x y (mul_nonneg (by norm_num) (period_pos _).le)).mpr same).trans hk))

end Targets

end CutOverlaps.Rows
end

/-! Strictly positive i.i.d. law on a finite product read in any prescribed order. Coordinates are never quotiented by the equality of the maps they spell. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Guard
open DistinctPressure DistinctPressure.CollisionSum
open DistinctPressure.PacketGain DistinctPressure.PacketGain.Guarding
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.Rows
open Components Phase Tandem

variable {A : Type*} [Fintype A] [Nonempty A] {G : Generators A}
    {ℓ d n k m L M : ℕ} {r : Atlas G} {z : r.Reserve}
    {X Y T : Type*} {u t c : ℝ}

variable {I J U : Type} [Fintype I] [LinearOrder J] [Fintype J]
    [Fintype U] [Nonempty U] [DecidableEq U] {B : U → ℂ → ℂ}
    {Ω K : Set ℂ} {σ : ℝ} {q : U → ℝ} {E : I → Prop}

theorem paid (e : I ≃ (J → U)) (fee : Charge Ω K B σ M c)
    (a : Mix q) (S : Finset J)
    (h : ∀ j ∈ S, ∃ P Q k, Marked e Ω K B σ M E j P Q k) :
    prob (fun x => law q (e x)) E ≤ (2:ℝ)^(-(a.rate c * S.card)) := by
  have eq : prob (fun x => law q (e x)) E = probability (law q) (E ∘ e.symm) := by
    simp only [prob,probability,Finset.sum_filter]
    rw [← e.sum_comp]
    simp only [Function.comp_apply,Equiv.symm_apply_apply,
      mul_ite,mul_one,mul_zero]
  rw [eq]
  apply independent_markers fee a S
  intro j hj
  obtain ⟨P,Q,k,l⟩ := h j hj
  refine ⟨P ∘ e.symm,Q ∘ e.symm,k,l.pos,fun _ hi => l.pre _ hi,fun _ hi => l.post _ hi,
    ?_,?_,?_,fun _ hi => l.move _ hi⟩
  · intro i hi b hb past
    apply l.know _ hi _ hb
    simpa only [Equiv.apply_symm_apply] using past
  · intro i hi b hb future
    apply l.identify _ hi _ hb
    simpa only [Equiv.apply_symm_apply] using future
  intro i hi
  simpa only [Function.comp_apply,Equiv.apply_symm_apply,Equiv.refl_apply] using l.step _ hi

omit [Nonempty U] [DecidableEq U] in
theorem reindexed (e : I ≃ (J → U)) (h : Full q) :
    Full (fun x => law q (e x)) := by
  constructor
  · exact fun x => Finset.prod_pos (fun j _ => h.positive _)
  change ∑ x, law q (e x) = 1
  rw [Equiv.sum_comp e (law q)]
  unfold law
  rw [← Fintype.prod_sum (κ:=fun _ : J => U) (fun (_ : J) y => q y)]
  simp only [h.mass,Finset.prod_const_one]

end CutOverlaps.Rows
end

/-! Two propagations cost (m+1)², not a further factor of the total word length. The input levels t and u are arbitrary real numbers. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Guard
open DistinctPressure DistinctPressure.CollisionSum
open DistinctPressure.PacketGain DistinctPressure.PacketGain.Guarding
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.Rows
open Components Phase Tandem

variable {A : Type*} [Fintype A] [Nonempty A] {G : Generators A}
    {ℓ d n k m L M : ℕ} {r : Atlas G} {z : r.Reserve}
    {X Y T : Type*} {u t c : ℝ}

def index (M n : ℕ) (u : ℝ) := ⌈u⌉₊ + M*n + 1

def constant (z : r.Reserve) (M : ℕ) : ℕ :=
  z.fees.C*(z.fees.D + z.fees.J) + 1 + (z.fees.D + 1) +
    z.fees.C*(z.fees.D+1)*z.M*z.fees.C*(z.fees.D+1)*(z.fees.D+M+2)

theorem constant_pos (z : r.Reserve) (M : ℕ) : 0 < constant z M := by
  unfold constant
  omega

theorem coarse (z : r.Reserve) (M : ℕ) (size : d ≤ m)
    (early : (constant z M:ℝ)*m ≤ t) : d * tolerance t ≤ period (z.fees.need m) := by
  by_cases pos : 0 < m
  · have low : (d:ℝ) ≤ 2^m := by exact_mod_cast size.trans (Nat.lt_two_pow_self).le
    refine (mul_le_mul_of_nonneg_right low (tolerance_pos _).le).trans ?_
    rw [tolerance_cost,period]
    apply tolerance_anti
    rw [le_sub_iff_add_le]
    refine le_trans ?_ early
    norm_cast
    have bound : z.fees.D*m + z.fees.J ≤ (z.fees.D + z.fees.J)*m := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pos) _
    rw [Atlas.Fees.need]
    refine (Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) m).trans ?_
    rw [← Nat.mul_assoc,← Nat.succ_mul]
    exact Nat.mul_le_mul_right m (by unfold constant; omega)
  have eq : d = 0 := by omega
  rw [eq,Nat.cast_zero,zero_mul]
  exact (period_pos _).le

theorem fine (hm : 0 < M) (n : ℕ) (u : ℝ) :
    2*period (index M n u) ≤ radius M n u := by
  have p : 0 < (M:ℝ)^n := by positivity
  have q : (M:ℝ)^n ≤ 2^(M*n) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Nat.lt_two_pow_self (n:=M)).le) _
  rw [radius,le_div_iff₀ p,mul_comm]
  refine (mul_le_mul_of_nonneg_right q (mul_nonneg (by norm_num) (period_pos _).le)).trans ?_
  rw [← mul_assoc,← pow_succ,period,tolerance_cost]
  apply tolerance_anti
  unfold index
  push_cast
  linarith only [Nat.le_ceil u]

def requested (C m n : ℕ) (u : ℝ) : ℝ :=
  tolerance (C * ((m:ℝ)+1)^2 * (u+n+1))

theorem terminal (z : r.Reserve) (M n : ℕ) (hu : (m:ℝ) ≤ u) :
    requested (constant z M) m n u ≤
      period (z.fees.terminal m (z.M*(z.fees.amplify m (z.fees.D*m+index M n u)))) := by
  let D : ℝ := z.fees.D
  let C : ℝ := z.fees.C
  let P : ℝ := z.M
  have dp : 0 ≤ D := Nat.cast_nonneg _
  have cp : 0 ≤ C := Nat.cast_nonneg _
  have pp : 0 ≤ P := Nat.cast_nonneg _
  have pu := (Nat.cast_nonneg _).trans hu
  have room : D*m+1 ≤ (D+1) * (m+1:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have scale : D*m + index M n u ≤ (D+M+2)*(u+n+1) := by
    unfold index
    push_cast
    nlinarith only [Nat.ceil_lt_add_one pu,mul_le_mul_of_nonneg_left hu dp,dp,
      Nat.cast_nonneg (α:=ℝ) M, Nat.cast_nonneg (α:=ℝ) n, pu,
      mul_nonneg dp (Nat.cast_nonneg (α:=ℝ) n),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) pu]
  have unit : D*m+1 ≤ (D+1) * ((m:ℝ)+1)^2 * (u+n+1) := by
    refine room.trans ?_
    calc
      _ ≤ (D+1) * ((m:ℝ)+1)^2 := by
        gcongr
        exact le_self_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) m]) (by decide)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  rw [requested,period]
  apply tolerance_anti
  rw [Atlas.Fees.terminal,Atlas.Fees.amplify,Atlas.Fees.amplify]
  push_cast
  change D*m + (C*(D*m+1)*(P*(C*(D*m+1)*(D*m+index M n u))) + 1) ≤ _
  rw [← add_assoc,add_right_comm]
  calc
    _ ≤ (D+1)*((m:ℝ)+1)^2*(u+n+1) +
        C*((D+1)*(m+1))*(P*(C*((D+1)*(m+1))*((D+M+2)*(u+n+1)))) := by
          gcongr
    _ = (D + 1 + C*(D+1)*P*C*(D+1)*(D+M+2)) * ((m:ℝ)+1)^2 * (u+n+1) := by ring
    _ ≤ _ := by
      gcongr
      unfold constant
      push_cast
      dsimp only [C,D,P]
      linarith [Nat.cast_nonneg (α:=ℝ) z.fees.C,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) z.fees.C)
          (add_nonneg (Nat.cast_nonneg (α:=ℝ) z.fees.D) (Nat.cast_nonneg (α:=ℝ) z.fees.J))]

end CutOverlaps.Rows
end

/-! Remove the finitely many exceptional lengths in an eventual separation estimate. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Guard
open DistinctPressure DistinctPressure.CollisionSum
open DistinctPressure.PacketGain DistinctPressure.PacketGain.Guarding
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.Rows
open Components Phase Tandem

variable {A : Type*} [Fintype A] [Nonempty A] {G : Generators A}
    {ℓ d n k m L M : ℕ} {r : Atlas G} {z : r.Reserve}
    {X Y T : Type*} {u t c : ℝ}

def Strong (G : Generators A) (C : ℕ) :=
  ∀ n : ℕ, 0 < n → ∀ u v : Scale.Support G.family.system n,
    (∀ x : unitInterval, dist (u.val • x) (v.val • x) ≤ period (C*n)) → u = v

theorem strong {E : ℕ} (h : History.Cylinder.Separated G E) :
    ∃ C : ℕ, 0 < C ∧ Strong G C := by
  obtain ⟨N,large⟩ := eventually_atTop.mp h
  have early : ∀ᶠ C : ℕ in atTop, ∀ n : Fin N, ∀ u v : Scale.Support G.family.system n.val,
      (∀ x : unitInterval, dist (u.val • x) (v.val • x) ≤ period C) → u = v := by
    refine eventually_all.mpr fun n => eventually_all.mpr fun u => eventually_all.mpr fun v => ?_
    by_cases eq : u = v
    · exact Eventually.of_forall fun _ _ => eq
    obtain ⟨x,hx⟩ : ∃ x : unitInterval, u.val • x ≠ v.val • x := by
      by_contra! no
      exact eq (Subtype.ext (LipEnd.extensional.mpr no))
    filter_upwards [Ball.periods_zero.eventually (gt_mem_nhds (dist_pos.mpr hx))] with C hc close
    exact False.elim (hc.not_ge (close x))
  obtain ⟨C,hC,pos,high⟩ := (early.and
    ((eventually_gt_atTop 0).and (eventually_ge_atTop E))).exists
  refine ⟨C,pos,?_⟩
  intro n pn u v he
  by_cases big : N ≤ n
  · exact large n big u v fun x => (he x).trans (History.Jet.anti (Nat.mul_le_mul_right _ high))
  exact hC ⟨n,lt_of_not_ge big⟩ u v fun x =>
    (he x).trans (History.Jet.anti (Nat.le_mul_of_pos_right _ pn))

theorem Strong.equal {C : ℕ} (h : Strong G C) (a b : Piece G)
    (pos : 0 < a.length) (len : a.length = b.length)
    (near : ∀ x, dist (a.act x) (b.act x) ≤ period (C*a.length)) : a = b := by
  obtain ⟨m,u⟩ := a
  obtain ⟨n,v⟩ := b
  change m = n at len
  subst n
  exact congrArg (fun w => (⟨m,w⟩ : Piece G)) (h m pos u v near)

end CutOverlaps.Rows
end

/-! In every selected guard use all L prescribed free positions in lexicographic order. The common positive letter law is arbitrary. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Guard
open DistinctPressure DistinctPressure.CollisionSum
open DistinctPressure.PacketGain DistinctPressure.PacketGain.Guarding
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.Rows
open Components Phase Tandem

variable {A : Type*} [Fintype A] [Nonempty A] {G : Generators A}
    {ℓ d n k m L M : ℕ} {r : Atlas G} {z : r.Reserve}
    {X Y T : Type*} {u t c : ℝ}

open Finset
abbrev Fill (z : r.Reserve) (d L : ℕ) := Row (Word z.S.A L) d

def filling (q : z.S.A → ℝ) (w : Fill z d L) : ℝ := law q (z.positions d L w)

def discount (c : ℝ) (L : ℕ) : ℝ := (2:ℝ)^(-(c * L / 2))

theorem discount_nonneg (c : ℝ) (L : ℕ) : 0 ≤ discount c L := by
  unfold discount
  positivity

theorem discount_le (pos : 0 < c) (L : ℕ) : discount c L ≤ 1 := by
  unfold discount
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))

theorem halve (L s : ℕ) (c : ℝ) :
    (2:ℝ)^(-(c * ((s*L:ℕ):ℝ))) = discount c L ^ (2*s) := by
  unfold discount
  rw [← Real.rpow_mul_natCast (by norm_num)]
  push_cast
  congr 1
  ring

variable {q : z.S.A → ℝ} (a : Mix q) (E : Fill z d L → Prop)
local notation "slots" => z.positions d L

theorem numbered (S : Finset ℕ)
    (active : ∀ x, E x → ∀ w ∈ S, ∃ i : Fin d, i.val+1 = w)
    (ok : ∀ i : Fin d, i.val+1 ∈ S → ∀ j : Fin L,
      ∃ p q' u v, z.Hit slots E (toLex (i,j)) m k p q' u v) :
    prob (filling (z:=z) q) E ≤ discount (a.rate z.c) L ^ (2*S.card) := by
  by_cases live : ∃ x, E x
  · obtain ⟨x,hx⟩ := live
    let s := univ.filter fun i : Fin d => i.val+1 ∈ S
    have eq : s.image (fun i => i.val+1) = S := by
      ext w
      constructor
      · intro hw
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
        exact (mem_filter.mp hi).2
      intro hw
      obtain ⟨i,rfl⟩ := active x hx w hw
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,hw⟩,rfl⟩
    have card : s.card = S.card := by
      rw [← eq,card_image_of_injective _ (fun i j h => Fin.ext (Nat.add_right_cancel h))]
    let g := (s ×ˢ (univ : Finset (Fin L))).map
      (toLex : Fin d × Fin L ≃ (Fin d ×ₗ Fin L)).toEmbedding
    have size : g.card = S.card * L := by simp [g,card]
    rw [← halve,← size]
    apply paid slots z.prices a g
    intro j hj
    obtain ⟨⟨i,t⟩,ht,rfl⟩ := mem_map.mp hj
    obtain ⟨p,q',u,v,h⟩ := ok i (mem_filter.mp (mem_product.mp ht).1).2 t
    obtain ⟨P,Q,mark⟩ := z.marked _ h
    exact ⟨P,Q,k,mark⟩
  push Not at live
  simp only [prob,live,if_false,mul_zero,sum_const_zero]
  exact pow_nonneg (discount_nonneg _ _) _

end CutOverlaps.Rows
end

/-! Compare any pair of rows on one coarse fiber, with no hypothesis on the distribution of the targets. A difference forces at least one adjacent guard. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Guard
open DistinctPressure DistinctPressure.CollisionSum
open DistinctPressure.PacketGain DistinctPressure.PacketGain.Guarding
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.Rows
open Components Phase Tandem

variable {A : Type*} [Fintype A] [Nonempty A] {G : Generators A}
    {ℓ d n k m L M : ℕ} {r : Atlas G} {z : r.Reserve}
    {X Y T : Type*} {u t c : ℝ}

def bill (c : ℝ) (L : ℕ) : ℝ := (2:ℝ)^((1:ℝ) - c * L / 2)

theorem collisions {q : z.S.A → ℝ} (a : Mix q) (probability : Full q)
    (b : Pattern z.S d L) (p p' : Fin d → Piece G)
    (report : Fill z d L → X → Y) (x y : X)
    {V : Type*} (u v : Fin d → V)
    {ε : ℝ} (nn : 0 ≤ ε) (hk : 0 < k)
    (cap : ∀ w, (b.product p w).length ≤ m)
    (cap' : ∀ w, (b.product p' w).length ≤ m)
    (same : ∀ i, (p i).length = (p' i).length)
    (near : ∀ i t, dist ((p i).act t) ((p' i).act t) ≤ ε)
    (room : d*ε ≤ period (z.fees.need m))
    (apart : ∀ i, u i ≠ v i → ∃ t, 2*period k < dist ((p i).act t) ((p' i).act t))
    (last : ∀ w, report w y = report w x → ∀ t : unitInterval,
      dist ((b.product p w).act t) ((b.product p' w).act t) ≤
        period (z.fees.terminal m (z.M*(z.fees.amplify m (z.fees.D*m+k))))) :
    collision (filling (z:=z) q) report x y ≤ (bill (a.rate z.c) L) ^ hamming u v := by
  have eq : bill (a.rate z.c) L = 2 * discount (a.rate z.c) L := by
    rw [bill,sub_eq_add_neg,Real.rpow_add (by norm_num),Real.rpow_one,discount]
  rw [eq]
  let h := z.fees.D*m+k
  refine collision_of_neighbors (fun w => ((reindexed (z.positions d L) probability).positive w).le)
    report x y u v adjacent adjacent_injective (fun j w => b.active p p' w h j)
    (fun w _ i diff => b.fight p p' w z (cap w) i (apart i diff))
    (discount_nonneg _ _) (discount_le (a.rate_pos z.pay) _) ?_
  intro s
  let hit (w : Fill z d L) := report w y = report w x ∧ ∀ j ∈ s, b.active p p' w h j
  apply numbered (m:=m) (k:=z.fees.amplify m h) a hit s
  · intro w hw j hj
    obtain ⟨i,i_eq,_⟩ := hw.2 j hj
    exact ⟨i,i_eq⟩
  intro i hi
  exact b.insertions z p p' nn (Nat.add_pos_right _ hk) cap cap' same near room hit
    (fun w hw => last w hw.1) i (fun _ hw => hw.2 _ hi)

end CutOverlaps.Rows
end

/-! A coarse fiber collision is exponentially unlikely in the number of differing target labels. No independence is imposed between the target coordinates. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Guard
open DistinctPressure DistinctPressure.CollisionSum
open DistinctPressure.PacketGain DistinctPressure.PacketGain.Guarding
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.Rows
open Components Phase Tandem

variable {A : Type*} [Fintype A] [Nonempty A] {G : Generators A}
    {ℓ d n k m L M : ℕ} {r : Atlas G} {z : r.Reserve}
    {X Y T : Type*} {u t c : ℝ}

variable [Fintype X] (D : Targets G n M d X) (b : Pattern z.S d L)
    (report : Fill z d L → X → Y)

theorem length (x : X) (w : Fill z d L) :
    d ≤ (b.product (D.a x) w).length := by
  let f := b.step (D.a x) w
  have step (i) : 0 < (f i).length := by
    unfold f
    rw [Pattern.step,joined_length,joined_length]
    have pos := D.positive x i
    omega
  have size (j : ℕ) (hj : j ≤ d) : j ≤ (start f j).length := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      let i : Fin d := ⟨j,hj⟩
      rw [start_next f i,joined_length]
      exact Nat.add_le_add (ih (by omega)) (step i)
  have le := size d le_rfl
  rw [start,List.take_of_length_le (by simp)] at le
  exact le

structure Resolves (C m : ℕ) (t u : ℝ) : Prop where
  cap : ∀ x w, (b.product (D.a x) w).length ≤ m
  final : ∀ w x y, D.label t y = D.label t x → report w y = report w x →
    ∀ s : unitInterval,
      dist ((b.product (D.a x) w).act s) ((b.product (D.a y) w).act s) ≤ requested C m n u

theorem pair {q : z.S.A → ℝ} (a : Mix q) (h : Full q) (hm : 0 < M)
    (early : (constant z M:ℝ)*m ≤ t) (late : t ≤ u)
    (ok : Resolves D b report (constant z M) m t u)
    (x y : X) (same : D.label t y = D.label t x) :
    collision (filling (z:=z) q) report x y ≤
      (bill (a.rate z.c) L)^hamming (D.label u x) (D.label u y) := by
  have le : d ≤ m := (length D b x (Classical.arbitrary _)).trans (ok.cap _ _)
  have large : (m:ℝ) ≤ u :=
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast constant_pos z M)).trans
      (early.trans late)
  apply collisions a h b (D.a x) (D.a y) report x y _ _ (tolerance_pos t).le
    (Nat.succ_pos (⌈u⌉₊ + M*n)) (ok.cap x) (ok.cap y) (D.same x y) (D.near hm same)
    (coarse z M le early) (D.apart (fine hm n u))
  exact fun w eq s => (ok.final w x y same eq s).trans (terminal z M n large)

end CutOverlaps.Rows
end

/-! Average the pair bound across arbitrary finite template data, retaining the same conditioning on both sides. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Guard
open DistinctPressure DistinctPressure.CollisionSum
open DistinctPressure.PacketGain DistinctPressure.PacketGain.Guarding
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.Rows
open Components Phase Tandem

variable {A : Type*} [Fintype A] [Nonempty A] {G : Generators A}
    {ℓ d n k m L M : ℕ} {r : Atlas G} {z : r.Reserve}
    {X Y T : Type*} {u t c : ℝ}

variable [Fintype X] [Fintype T] {q : z.S.A → ℝ} {ρ : T → ℝ}

structure Law {J : Type*} [Fintype J] (q : J → ℝ) : Prop where
  nn : ∀ j, 0 ≤ q j
  mass : ∑ j, q j = 1

def joint (q : z.S.A → ℝ) (ρ : T → ℝ) (g : T × Fill z d L) : ℝ :=
  ρ g.1 * filling (z:=z) q g.2

theorem full (h : Full q) (p : Law ρ) : Law (joint (z:=z) (d:=d) (L:=L) q ρ) := by
  have f : Full (filling (z:=z) (d:=d) (L:=L) q) := reindexed (z.positions d L) h
  refine ⟨fun g => mul_nonneg (p.nn g.1) (f.positive g.2).le,?_⟩
  rw [Fintype.sum_prod_type]
  simp only [joint,← Finset.mul_sum,f.mass,mul_one,p.mass]

theorem entropy (a : Mix q) (h : Full q)
    (hm : 0 < M) (D : Targets G n M d X) (pattern : T → Pattern z.S d L)
    (report : T × Fill z d L → X → Y) {p : X → ℝ} (hp : ∀ x, 0 < p x) (total : ∑ x, p x = 1)
    (hr : Law ρ)
    (early : (constant z M:ℝ)*m ≤ t) (late : t ≤ u)
    (ok : ∀ b, Resolves D (pattern b) (fun w => report (b,w)) (constant z M) m t u) :
    conditional p (D.label t) (D.label u) ≤
      reported p (joint (z:=z) q ρ) (D.label t) report +
      d * (Real.log (1 + ((M:ℝ)^n - 1) * bill (a.rate z.c) L) / Real.log 2) := by
  letI : NeZero (M^n) := ⟨(pow_pos hm _).ne'⟩
  have f := full (d:=d) (L:=L) h hr
  have cost : 0 ≤ bill (a.rate z.c) L := by unfold bill; positivity
  have claim (x y : X) (eq : D.label t y = D.label t x) :
      collision (joint (z:=z) q ρ) report x y ≤
        (bill (a.rate z.c) L) ^ hamming (D.label u x) (D.label u y) := by
    have avg := Finset.sum_le_sum (s:=Finset.univ)
      (fun b _ => mul_le_mul_of_nonneg_left
        (pair D (pattern b) (fun w => report (b,w)) a h hm early late (ok b) x y eq)
        (hr.nn b))
    rw [← Finset.sum_mul,hr.mass,one_mul] at avg
    rw [collision,Fintype.sum_prod_type]
    simp only [joint,mul_assoc]
    simpa only [collision,Finset.mul_sum] using avg
  simpa only [Fintype.card_fin,Nat.cast_pow] using conditional_le_of_hamming
    hp total f.nn f.mass
    (D.label t) (D.label u) report cost claim

end CutOverlaps.Rows
end
