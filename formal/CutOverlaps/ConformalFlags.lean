import CutOverlaps.ConformalMinors

noncomputable section
open Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags

variable {ι : Type*} {k n m : ℕ}

variable [Fintype ι] {v : Place} {U V : ℝ} {x y : Col ι} {s : ℕ → ℝ}
    {B C : Op ι} {u : Cloud ι (k+1)}

def ratio (s : ℕ → ℝ) (k : ℕ) := s (k+1) / s k

def Common (v : Place) (B C : Op ι) (k : ℕ) (J : ℝ) : Prop :=
  ∃ (I : Row ι k) (u w : Cloud ι k), image B u I = 1 ∧
    image B u = image C w ∧ Bound v u J ∧ Bound v w J

structure Comparison (v : Place) (B C : Op ι) (s : ℕ → ℝ) (J : ℝ) : Prop where
  positive : 0 ≤ J
  start : s 0 = 1
  stop : s (Fintype.card ι + 1) = 0
  pos : ∀ i ≤ Fintype.card ι, 0 < s i
  first : Sizes v B s
  second : Sizes v C s
  cuts : ∀ i < Fintype.card ι, ratio s i ≤ J*ratio s (i+1) ∨
    Common v B C (i+1) (J/s (i+1))

def factor (d k : ℕ) (J : ℝ) := 1 + J + pulls d k*J + remains d k*J

def cost (d : ℕ) (J : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => cost d J k * factor d k J

variable {J : ℝ} {d : ℕ}

theorem factor_bounds (d k : ℕ) (pos : 0 ≤ J) :
    1 ≤ factor d k J ∧ J ≤ factor d k J ∧ 1 + pulls d k * J ≤ factor d k J ∧
      remains d k * J ≤ factor d k J := by
  have hp : 0 ≤ pulls d k * J := by unfold pulls; positivity
  have hr : 0 ≤ remains d k * J := by unfold remains; positivity
  unfold factor
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem cost_positive (d k : ℕ) (pos : 0 ≤ J) : 0 < cost d J k := by
  induction k with
  | zero => exact one_pos
  | succ k ih => exact mul_pos ih (lt_of_lt_of_le one_pos (factor_bounds d k pos).1)

theorem cap (d k : ℕ) (pos : 0 ≤ J) (a : 0 < s k) (b : 0 < s (k+1)) :
    cost d J k + pulls d k * (cost d J k * ratio s k * (J/s (k+1))*s k) ≤
      cost d J (k+1) := by
  rw [cost,ratio]
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left (factor_bounds d k pos).2.2.1
    (cost_positive d k pos).le)
  field_simp

theorem rest (d k : ℕ) (pos : 0 ≤ J) (b : 0 < s (k+1)) (c : 0 ≤ s (k+2)) :
    remains d k * (cost d J k * (J/s (k+1))*s (k+2)) ≤ cost d J (k+1)*ratio s (k+1) := by
  rw [cost,ratio]
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (factor_bounds d k pos).2.2.2
      (cost_positive d k pos).le) (div_nonneg c b.le))
  ring

end CutOverlaps.PlaceSelect.Flags
end

noncomputable section
open Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags

variable {ι : Type*} {k n m : ℕ}

variable (B : Op ι) (I J : Row ι (k+1))

def rows : Matrix ι (Fin (k+1)) ℂ :=
  Matrix.of fun a i => ((-1:ℂ)^i.val * minor B (move I a i) J) / minor B I J

theorem remainder (a b : ι) (ne : minor B I J ≠ 0) :
    B a b - ∑ i, rows B I J a i * B (I i) b =
      minor B (front a I) (front b J) / minor B I J := by
  rw [augment,sub_div,mul_div_cancel_right₀ _ ne]
  simp only [rows,Matrix.of_apply,div_eq_mul_inv,Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

variable [Fintype ι] [Nonempty ι] (v : Place)

theorem rank_one (pos : 0 < width v B (k+1)) :
    ∃ L R : Cloud ι (k+1), ∀ U V,
      v (table B (k+1) U V - L U * R V) ≤
        errors k (k+1) * ((width v B (k+2)/width v B (k+1))*width v B k) := by
  obtain ⟨I,J,h⟩ := largest v B (k+1)
  have hpos : 0 < v (minor B I J) := h ▸ pos
  have ne := v.pos_iff.mp hpos
  let W := rows B I J
  have near (a b) : v (B a b - ∑ i, W a i * B (I i) b) ≤
      width v B (k+2)/width v B (k+1) := by
    rw [remainder B I J a b ne,map_div₀,←h]
    exact div_le_div_of_nonneg_right (size v B _ _ _) pos.le
  have bound (a i) : v (W a i) ≤ 1 := by
    simp only [W,rows,Matrix.of_apply,map_div₀,map_mul,map_pow,v.map_neg,map_one,
      one_pow,one_mul,←h]
    exact (div_le_one pos).mpr (size v B _ _ _)
  refine ⟨fun U => (W.submatrix U id).det,minor B I,fun U V => ?_⟩
  have e := mixed (size v B) near bound Finset.univ U V
  rw [complete,Finset.card_univ,Fintype.card_fin] at e
  exact e

end CutOverlaps.PlaceSelect.Flags
end

noncomputable section
open Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags

variable {ι : Type*} {k n m : ℕ}

variable [Fintype ι] {v : Place} {U V : ℝ} {x y : Col ι} {s : ℕ → ℝ}
    {B C : Op ι} {u : Cloud ι (k+1)}

variable {J : ℝ} {j : ι}

def State (v : Place) (B C : Op ι) (s : ℕ → ℝ) (J : ℝ) (j : ι) (k : ℕ) : Prop :=
  ∃ x z : Col ι, B.col j = C *ᵥ z + B *ᵥ x ∧
    Bound v x (cost (Fintype.card ι) J k) ∧ Bound v z (cost (Fintype.card ι) J k) ∧
    Bound v (B *ᵥ x) (cost (Fintype.card ι) J k * ratio s k)

namespace Comparison
variable (p : Comparison v B C s J)
include p

theorem init (j : ι) : State v B C s J j 0 := by
  refine ⟨Pi.single j 1,0,by simp,single_bound v j,?_,?_⟩
  · intro i
    simp [cost]
  intro i
  rw [Matrix.mulVec_single_one,cost,ratio,p.start,div_one,one_mul]
  have h := p.first 1 (fun _ => i) (fun _ => j)
  rw [minor,Matrix.det_fin_one] at h
  exact h

theorem next (h : k < Fintype.card ι)
    (a : State v B C s J j k) : State v B C s J j (k+1) := by
  obtain ⟨x,z,ex,hx,hz,he⟩ := a
  have positive := p.positive
  have low := p.pos k h.le
  have high := p.pos (k+1) h
  have last : 0 ≤ s (k+2) := by
    rcases eq_or_ne (k+1) (Fintype.card ι) with eq|ne
    · rw [show k+2 = Fintype.card ι+1 by omega,p.stop]
    exact (p.pos (k+2) (by omega)).le
  rcases p.cuts k h with small|large
  · have pos := (cost_positive (Fintype.card ι) k positive).le
    have bigger : cost (Fintype.card ι) J k ≤ cost (Fintype.card ι) J (k+1) :=
      le_mul_of_one_le_right pos (factor_bounds _ _ positive).1
    refine ⟨x,z,ex,hx.weaken bigger,hz.weaken bigger,he.weaken ?_⟩
    rw [cost]
    refine (mul_le_mul_of_nonneg_left small pos).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (factor_bounds _ _ positive).2.1 pos) (div_nonneg last high.le)
  obtain ⟨I,u,w,eq,agree,hu,hw⟩ := large
  let y := B *ᵥ x
  refine ⟨x - pull B I u y,z + pull C I w y,?_,?_,?_,?_⟩
  · rw [Matrix.mulVec_add,Matrix.mulVec_sub,pull_eq,pull_eq,agree,ex]
    abel
  · exact (hx.sub (pull_limit I p.first hu he)).weaken (cap _ _ positive low high)
  · exact (hz.add (pull_limit I p.second hw he)).weaken (cap _ _ positive low high)
  rw [Matrix.mulVec_sub,pull_eq]
  exact (residual_limit I p.first hu eq hx).weaken (rest _ _ positive high last)

theorem stage (j : ι) (h : k ≤ Fintype.card ι) : State v B C s J j k := by
  induction k with
  | zero => exact p.init j
  | succ k ih => exact p.next h (ih (by omega))

end Comparison

end CutOverlaps.PlaceSelect.Flags
end

noncomputable section
open Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags

variable {ι : Type*} {k n m : ℕ}

variable [Fintype ι] [Nonempty ι] {B C D : Op ι} {v : Place} {δ H : ℝ}

def Thin (v : Place) (δ : ℝ) (B : Op ι) : Prop :=
  ∃ L R : Col ι, peak v (B - vecMulVec L R) ≤ δ * peak v B

theorem Thin.mono (h : Thin v δ B) (le : δ ≤ H) : Thin v H B := by
  obtain ⟨L,R,e⟩ := h
  exact ⟨L,R,e.trans (mul_le_mul_of_nonneg_right le (peak_nonneg _ _))⟩

theorem Thin.smul (h : Thin v δ B) (z : ℂ) : Thin v δ (z • B) := by
  obtain ⟨L,R,e⟩ := h
  refine ⟨z • L,R,?_⟩
  rw [Matrix.smul_vecMulVec,←smul_sub,peak_smul,peak_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left e (v.nonneg z)

theorem Thin.left (h : Thin v δ B) (C : Op ι) (hδ : 0 ≤ δ)
    (limit : peak v B ≤ H * peak v (C*B)) :
    Thin v (Fintype.card ι * peak v C * δ * H) (C*B) := by
  obtain ⟨L,R,e⟩ := h
  refine ⟨C *ᵥ L,R,?_⟩
  rw [←Matrix.mul_vecMulVec,←Matrix.mul_sub]
  have pc := peak_nonneg v C
  refine (peak_mul _ _ _).trans ?_
  have b := e.trans (mul_le_mul_of_nonneg_left limit hδ)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b pc)
    (Nat.cast_nonneg _)).trans_eq (by ring)

theorem Thin.right (h : Thin v δ B) (C : Op ι) (hδ : 0 ≤ δ)
    (limit : peak v B ≤ H * peak v (B*C)) :
    Thin v (Fintype.card ι * peak v C * δ * H) (B*C) := by
  obtain ⟨L,R,e⟩ := h
  refine ⟨L,R ᵥ* C,?_⟩
  rw [←Matrix.vecMulVec_mul,←Matrix.sub_mul]
  have pc := peak_nonneg v C
  refine (peak_mul _ _ _).trans ?_
  have b := e.trans (mul_le_mul_of_nonneg_left limit hδ)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b pc)
    (Nat.cast_nonneg _)).trans_eq (by ring)

theorem thin_of_gap (pos : 0 < width v B (k+1))
    (big : errors k (k+1) * width v B (k+2) * width v B k ≤
      δ*width v B (k+1)*width v B (k+1)) :
    Thin v δ (wedge B (k+1)) := by
  have h : Thin v δ (table B (k+1)) := by
    obtain ⟨L,R,e⟩ := rank_one B v pos
    refine ⟨L,R,peak_le.mpr fun U V => (e U V).trans ?_⟩
    change _ ≤ δ*width v B (k+1)
    rw [div_mul_eq_mul_div,←mul_div_assoc,div_le_iff₀ pos,←mul_assoc]
    exact big
  exact h.smul _

end CutOverlaps.PlaceSelect.Flags
end

noncomputable section
open Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags

variable {ι : Type*} {k n m : ℕ}

variable [Fintype ι] {v : Place} {U V : ℝ} {x y : Col ι} {s : ℕ → ℝ}
    {B C : Op ι} {u : Cloud ι (k+1)}

variable {J : ℝ}
namespace Comparison
variable (p : Comparison v B C s J)
include p

theorem solve (j : ι) : ∃ x : Col ι, B.col j = C *ᵥ x ∧
    Bound v x (cost (Fintype.card ι) J (Fintype.card ι)) := by
  obtain ⟨x,z,eq,_,hz,he⟩ := p.stage j le_rfl
  have zero : B *ᵥ x = 0 := by
    funext i
    have h := he i
    rw [ratio,p.stop,zero_div,mul_zero] at h
    exact v.eq_zero.mp (le_antisymm h (v.nonneg _))
  rw [zero,add_zero] at eq
  exact ⟨z,eq,hz⟩

theorem quotient {D : Op ι} (h : D*C = 1) (i j : ι) :
    v ((D*B) i j) ≤ cost (Fintype.card ι) J (Fintype.card ι) := by
  obtain ⟨x,hx,hb⟩ := p.solve j
  have same : (D*B).col j = x := by
    rw [←Matrix.mulVec_single_one,←Matrix.mulVec_mulVec,Matrix.mulVec_single_one,
      hx,Matrix.mulVec_mulVec,h,Matrix.one_mulVec]
  exact (congrArg v (congrFun same i)).le.trans (hb i)

end Comparison

theorem common_of_scalar {c : ℂ} (ne : c ≠ 0) {I : Row ι k} {u w : Cloud ι k}
    (first : image B u I = c) (same : image B u = image C w)
    (low : Bound v u (J * v c)) (high : Bound v w (J * v c)) :
    Common v B C k J := by
  have normal (M : Op ι) (z : Cloud ι k) (i : Row ι k) :
      image M (fun r => z r / c) i = image M z i / c := by
    simp only [image,div_eq_mul_inv,Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by ring
  refine ⟨I,fun r => u r / c,fun r => w r / c,?_,?_,?_,?_⟩
  · rw [normal,first,div_self ne]
  · funext i
    rw [normal,normal,same]
  · intro r
    rw [map_div₀,div_le_iff₀ (v.pos ne)]
    exact low r
  intro r
  rw [map_div₀,div_le_iff₀ (v.pos ne)]
  exact high r

end CutOverlaps.PlaceSelect.Flags
end

noncomputable section
open Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags

variable {ι : Type*} {k n m : ℕ}

variable [Fintype ι] [Nonempty ι] {B C : Op ι} {v : Place}

variable {x y z : Col ι} {J H : ℝ}

def Expands (v : Place) (B : Op ι) (U : ℝ) (z : Col ι) : Prop :=
  ∃ x, B *ᵥ x = z ∧ height v x * peak v B ≤ U * height v z

def Aligned (v : Place) (B C : Op ι) (k : ℕ) (J : ℝ) : Prop :=
  ∃ z : Cloud ι k, z ≠ 0 ∧ Expands v (wedge B k) J z ∧ Expands v (wedge C k) J z

theorem Expands.weaken (h : Expands v B J z) (le : J ≤ H) :
    Expands v B H z :=
  ⟨_,h.choose_spec.1,h.choose_spec.2.trans (mul_le_mul_of_nonneg_right le (height_nn _ _))⟩

theorem Aligned.weaken (h : Aligned v B C k J) (le : J ≤ H) :
    Aligned v B C k H := by
  obtain ⟨z,ne,hx,hy⟩ := h
  exact ⟨z,ne,hx.weaken le,hy.weaken le⟩

omit [Nonempty ι] in
theorem image_eq (B : Op ι) (u : Cloud ι k) :
    image B u = (k.factorial:ℂ) • (wedge B k *ᵥ u) := by
  have p : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [wedge,Matrix.smul_mulVec,smul_inv_smul₀ p]
  funext I
  rw [image,Matrix.mulVec,dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem expanded {z : Cloud ι k} {a : ℝ} (h : Expands v (wedge B k) J z)
    (p : 0 < a) (hl : 0 ≤ H) (comp : a ≤ H * width v B k)
    {I : Row ι k} (peak_at : height v z = v (z I)) :
    ∃ u, image B u = (k.factorial:ℂ) • z ∧
      Bound v u ((H*J/a) * v ((k.factorial:ℂ) * z I)) := by
  obtain ⟨u,eq,low⟩ := h
  refine ⟨u,by rw [image_eq,eq],height_le.mp ?_⟩
  have pF : 0 < v (k.factorial:ℂ) := v.pos (by exact_mod_cast k.factorial_ne_zero)
  rw [wedge_size,peak_at,mul_comm (v _)⁻¹,←mul_assoc,←div_eq_mul_inv,div_le_iff₀ pF] at low
  rw [map_mul,div_mul_eq_mul_div,le_div_iff₀ p]
  refine (mul_le_mul_of_nonneg_left comp (height_nn v u)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left low hl).trans_eq (by ring)

theorem Aligned.common {a : ℝ} (h : Aligned v B C k J)
    (p : 0 < a) (hl : 0 ≤ H)
    (left : a ≤ H * width v B k) (right : a ≤ H * width v C k) :
    Common v B C k (H*J/a) := by
  obtain ⟨z,ne,l,r⟩ := h
  obtain ⟨I,peak_at⟩ := height_eq v z
  obtain ⟨u,eu,bu⟩ := expanded l p hl left peak_at
  obtain ⟨w,ew,bw⟩ := expanded r p hl right peak_at
  have nz : z I ≠ 0 := v.pos_iff.mp ((height_pos.mpr ne).trans_eq peak_at)
  exact common_of_scalar (mul_ne_zero (by exact_mod_cast k.factorial_ne_zero) nz)
    (congrFun eu I) (eu.trans ew.symm) bu bw

end CutOverlaps.PlaceSelect.Flags
end

noncomputable section
open Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags

variable {ι : Type*} {k n m : ℕ}

variable [Fintype ι] [Nonempty ι] {B C : Op ι} {v : Place}

variable {J H : ℝ}

def Strong (v : Place) (B : Op ι) (k : ℕ) (J : ℝ) :=
  J * width v B k * width v B (k+2) < (width v B (k+1))^2

theorem Strong.more (h : Strong v B k J) (small : H ≤ J) : Strong v B k H := by
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right small (width_nonneg v B k))
      (width_nonneg v B (k+2))) h

theorem Strong.thin {ε : ℝ} (h : Strong v B k J)
    (pos : 0 < width v B (k+1)) (pe : 0 < ε) (large : errors k (k+1) ≤ ε*J) :
    Thin v ε (wedge B (k+1)) := by
  apply thin_of_gap pos
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right large
    (width_nonneg v B _)) (width_nonneg v B _)).trans ?_
  unfold Strong at h
  linarith only [mul_le_mul_of_nonneg_left h.le pe.le]

def Tests (v : Place) (B C : Op ι) (J : ℝ) : Prop :=
  ∀ k < Fintype.card ι, Strong v B k J → Aligned v B C (k+1) J

def SameSize (v : Place) (B C : Op ι) (H : ℝ) : Prop :=
  ∀ k ≤ Fintype.card ι, width v B k ≤ H * width v C k

def scale (v : Place) (B C : Op ι) (k : ℕ) := max (width v B k) (width v C k)

theorem low_scale (v : Place) (B C : Op ι) (k : ℕ) :
    width v B k ≤ scale v B C k := le_max_left _ _

theorem high_scale (v : Place) (B C : Op ι) (k : ℕ) :
    width v C k ≤ scale v B C k := le_max_right _ _

theorem lower (v : Place) (B C : Op ι) (k : ℕ) : 0 ≤ scale v B C k :=
  (width_nonneg v B k).trans (low_scale v B C k)

theorem SameSize.left (h : SameSize v C B H) (hp : 1 ≤ H)
    (l : k ≤ Fintype.card ι) : scale v B C k ≤ H * width v B k :=
  max_le (le_mul_of_one_le_left (width_nonneg _ _ _) hp) (h k l)

theorem SameSize.right (h : SameSize v B C H) (hp : 1 ≤ H)
    (l : k ≤ Fintype.card ι) : scale v B C k ≤ H * width v C k :=
  max_le (h k l) (le_mul_of_one_le_left (width_nonneg _ _ _) hp)

theorem Tests.weaken (h : Tests v B C J) (le : J ≤ H) : Tests v B C H :=
  fun k l cut => (h k l (cut.more le)).weaken le

theorem SameSize.weaken (h : SameSize v B C J) (le : J ≤ H) : SameSize v B C H :=
  fun k l => (h k l).trans (mul_le_mul_of_nonneg_right le (width_nonneg v C k))

end CutOverlaps.PlaceSelect.Flags
end

/-! The quotient bound uses the actual maximal minors. On a large gap it needs only a common expanding output, with no nesting constraint on the different degrees. -/

noncomputable section
open Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags

variable {ι : Type*} {k n m : ℕ}

variable [Fintype ι] [Nonempty ι] {B C : Op ι} {v : Place}

variable {J H : ℝ} {D E : Op ι}

theorem weak_gap (weak : ¬ Strong v B k J) (hn : 0 ≤ J)
    (p : 0 < width v B k) (q : 0 < width v B (k+1))
    (h : scale v B C (k+1) ≤ H * width v B (k+1)) :
    ratio (scale v B C) k ≤ H^2*J * ratio (scale v B C) (k+1) := by
  have p' := p.trans_le (low_scale v B C k)
  have q' := q.trans_le (low_scale v B C (k+1))
  have mid := (pow_le_pow_left₀ q'.le h 2)
  rw [mul_pow] at mid
  have weak' := mul_le_mul_of_nonneg_left (not_lt.mp weak) (sq_nonneg H)
  have endp := mul_le_mul
    (mul_le_mul_of_nonneg_left (low_scale v B C k) hn) (low_scale v B C (k+2))
    (width_nonneg _ _ _) (mul_nonneg hn p'.le)
  rw [ratio,ratio,←mul_div_assoc,div_le_div_iff₀ p' q']
  linarith only [mid,weak',mul_le_mul_of_nonneg_left endp (sq_nonneg H)]

theorem comparison (left : SameSize v C B H) (right : SameSize v B C H)
    (hb : B*E = 1) (test : Tests v B C J) (hp : 1 ≤ H) (hn : 0 ≤ J) :
    Comparison v B C (scale v B C) (H^2*J) := by
  refine ⟨mul_nonneg (sq_nonneg _) hn,?_,?_,?_,?_,?_,?_⟩
  · simp [scale,width_zero]
  · simp [scale,width_last _ _ (Nat.lt_succ_self _)]
  · exact fun i l => (width_pos v hb l).trans_le (low_scale v B C i)
  · exact fun i I K => (size v B _ I K).trans (low_scale v B C i)
  · exact fun i I K => (size v C _ I K).trans (high_scale v B C i)
  intro i l
  have low := width_pos v hb l.le
  have high := width_pos v hb (show i+1 ≤ _ from l)
  by_cases strong : Strong v B i J
  · have p := high.trans_le (low_scale v B C _)
    have le : J ≤ H*J := le_mul_of_one_le_left hn hp
    have hit := ((test i l strong).weaken le).common p (zero_le_one.trans hp)
      (left.left hp l) (right.right hp l)
    rw [←mul_assoc,←pow_two] at hit
    exact Or.inr hit
  exact Or.inl (weak_gap strong hn low high (left.left hp l))

theorem quotient_bound (left : SameSize v C B H) (right : SameSize v B C H)
    (hb : B*E = 1) (hc : D*C = 1) (test : Tests v B C J) (hp : 1 ≤ H) (hn : 0 ≤ J) :
    peak v (D*B) ≤ cost (Fintype.card ι) (H^2*J) (Fintype.card ι) :=
  peak_le.mpr ((comparison left right hb test hp hn).quotient hc)

end CutOverlaps.PlaceSelect.Flags
end
