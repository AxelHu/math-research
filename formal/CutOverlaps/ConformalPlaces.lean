import CutOverlaps.ConformalSelection

/-! A single pin followed by two bridges suffices for every product.
The bridges and cone width are fixed before the pin is chosen. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

variable [Nonempty ι] {v : Place} {P M Z : Op ι} {J L K Q : ℝ} {u r y : Col ι}

def precision (ι : Type*) [Fintype ι] (K L : ℝ) : ℝ :=
  (aperture ι K L + 2) * (2*K) * (Fintype.card ι : ℝ)^2 * L

theorem precision_pos (ι : Type*) [Fintype ι] [Nonempty ι]
    {K L : ℝ} (pk : 0 < K) (pl : 0 < L) : 0 < precision ι K L := by
  have card : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold precision aperture
  positivity

theorem approx (v : Place) (Z M : Op ι) (u r y : Col ι) :
    height v (Z *ᵥ M *ᵥ y - (r ⬝ᵥ M *ᵥ y) • u) ≤
      (Fintype.card ι : ℝ)^2 * peak v (Z - vecMulVec u r) * peak v M * height v y := by
  have e : vecMulVec u r *ᵥ M *ᵥ y = (r ⬝ᵥ M *ᵥ y) • u := by
    rw [vecMulVec_mulVec]
    funext i
    exact mul_comm _ _
  rw [←e,← sub_mulVec]
  refine (height_mul v _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (height_mul v M y) (peak_nonneg _ _))
    (Nat.cast_nonneg _)).trans_eq (by ring)

theorem expanded_cone (pk : 0 < K) (pl : 0 < L) (pq : 0 < Q)
    (pz : P * Z = Z) (up : peak v M ≤ L * Q)
    (hit : height v r * Q * height v u ≤ K * v (r ⬝ᵥ M *ᵥ u))
    (pin : precision ι K L * peak v (Z - vecMulVec u r) < height v u * height v r)
    (hy : y ∈ Cone v P u (aperture ι K L)) :
    Z *ᵥ M *ᵥ y ∈ Cone v P u (aperture ι K L) ∧
    Q * height v y ≤ 4*K / (height v u * height v r) * height v (Z *ᵥ M *ᵥ y) := by
  let J := aperture ι K L
  let z := Z *ᵥ M *ᵥ y
  let c := r ⬝ᵥ M *ᵥ y
  let e := z - c • u
  have hj : 0 ≤ J := by unfold J aperture; positivity
  have pp : 0 < height v u * height v r :=
    (mul_nonneg (precision_pos ι pk pl).le (peak_nonneg _ _)).trans_lt pin
  have py := height_pos (v := v) |>.mpr hy.2.1
  have p2 : 0 < 2*K := by positivity
  have scale : height v u * height v r * (Q * height v y) ≤
      2*K * height v (c • u) := by
    rw [height_smul]
    exact le_trans (le_of_eq (by ring))
      ((mul_le_mul_of_nonneg_left (cone_pairing pk pq.le up hit hy) (height_nn v u)).trans_eq
        (by unfold c; ring))
  have low : 0 < height v (c • u) :=
    pos_of_mul_pos_right ((mul_pos pp (mul_pos pq py)).trans_le scale) p2.le
  have small : (J+2) * height v e ≤ height v (c • u) := by
    apply le_of_mul_le_mul_left _ p2
    refine le_trans ?_ scale
    let d : ℝ := Fintype.card ι
    let b := peak v (Z - vecMulVec u r)
    have pb : 0 ≤ b := peak_nonneg _ _
    have q : height v e ≤ d^2 * b * (L * Q) * height v y :=
      (approx v Z M u r y).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left up (mul_nonneg (sq_nonneg d) pb)) py.le)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q
      (by positivity : 0 ≤ J+2)) p2.le).trans ?_
    have bnd := mul_le_mul_of_nonneg_right pin.le (mul_pos pq py).le
    change (J+2) * (2*K) * d^2 * L * b * (Q * height v y) ≤ _ at bnd
    exact le_trans (le_of_eq (by ring)) bnd
  have tri : height v (c • u) ≤ height v z + height v e := by
    have h := height_sub v z e
    rw [show z-e = c • u by unfold e; abel] at h
    exact h
  have nz : 0 < height v z := by
    linarith only [tri,small,low,mul_nonneg hj (height_nn v e)]
  refine ⟨⟨by rw [mulVec_mulVec,pz],height_pos.mp nz,c,?_⟩,?_⟩
  · change J * height v e ≤ height v z
    linarith only [tri,small,height_nn v e]
  have big : height v (c • u) ≤ 2 * height v z := by
    linarith only [tri,small,mul_nonneg hj (height_nn v e)]
  rw [div_mul_eq_mul_div,le_div_iff₀ pp,mul_comm (Q * _)]
  exact scale.trans ((mul_le_mul_of_nonneg_left big p2.le).trans_eq (by unfold z; ring))

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! Supremum operator bounds and removal of fixed bridges. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

variable [Nonempty ι] {v : Place} {B C X : Op ι} {H K : ℝ}

def normBound (v : Place) (B : Op ι) : ℝ :=
  Fintype.card ι * peak v B

theorem nn (v : Place) (B : Op ι) : 0 ≤ normBound v B :=
  mul_nonneg (Nat.cast_nonneg _) (peak_nonneg _ _)

theorem bleft (v : Place) (B C : Op ι) :
    peak v (B*C) ≤ normBound v B * peak v C :=
  (peak_mul v B C).trans_eq (mul_assoc _ _ _).symm

theorem bright (v : Place) (B C : Op ι) :
    peak v (B*C) ≤ normBound v C * peak v B :=
  (peak_mul v B C).trans_eq (by unfold normBound; ring)

theorem act (v : Place) (B : Op ι) (x : Col ι) :
    height v (B *ᵥ x) ≤ normBound v B * height v x :=
  (height_mul v B x).trans_eq (mul_assoc _ _ _).symm

theorem bracket (b : normBound v B ≤ H) (c : normBound v C ≤ H) (X : Op ι) :
    peak v (B*X*C) ≤ H^2 * peak v X := by
  have l := (bleft v B X).trans (mul_le_mul_of_nonneg_right b (peak_nonneg _ _))
  refine (bright v _ C).trans ?_
  rw [pow_two,mul_assoc]
  exact mul_le_mul c l (peak_nonneg _ _) ((nn v C).trans c)

theorem remove {y : Col ι} (pos : 0 ≤ K)
    (q : peak v X * height v y ≤ K * height v (B *ᵥ (X *ᵥ C *ᵥ y))) :
    height v (C *ᵥ y) * peak v X ≤ normBound v C * K * normBound v B *
      height v (X *ᵥ C *ᵥ y) := by
  have sub := q.trans (mul_le_mul_of_nonneg_left (act v B _) pos)
  refine (mul_le_mul_of_nonneg_right (act v C y) (peak_nonneg v X)).trans ?_
  rw [mul_assoc,mul_comm (height v y)]
  exact (mul_le_mul_of_nonneg_left sub (nn _ _)).trans_eq (by ring)

theorem table_bound {I : Type*} [Finite I] (F : I → ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ i, F i ≤ d := by
  letI := Fintype.ofFinite I
  let t := ∑ i, |F i|
  have nn' : 0 ≤ t := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨t+1,add_pos_of_nonneg_of_pos nn' one_pos,fun i => ?_⟩
  exact (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun j => |F j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right zero_le_one))

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! The finite table is chosen before the pin. Every nonzero corner
element can then be wrapped into a cone-preserving map and exposes its
expansion on the whole right-hand cone. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

variable [Nonempty ι] {v : Place} {P Z X : Op ι} {S : Finset (Op ι)} {H K : ℝ}

def Preserves (W : Set (Col ι)) (X : Op ι) : Prop :=
  ∀ y ∈ W, X *ᵥ y ∈ W

def Gain (v : Place) (W : Set (Col ι)) (X a : Op ι) (K : ℝ) : Prop :=
  ∀ y ∈ W, height v (a *ᵥ y) * peak v X ≤ K * height v (X *ᵥ a *ᵥ y)

def Based (W : Set (Col ι)) (P : Op ι) : Prop :=
  W.Nonempty ∧ ∀ y ∈ W, P *ᵥ y = y ∧ y ≠ 0

theorem force (v : Place) (ne : P ≠ 0) (sq : P * P = P)
    (yes : S.Nonempty) (full : Spans P (↑S : Set _)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Z : Op ι, Z ≠ 0 → P * Z = Z → Z * P = Z → Thin v δ Z →
      ∃ (W : Set (Col ι)) (J : ℝ), Based W P ∧ 0 < J ∧
      ∀ X : Op ι, X ≠ 0 → P * X = X → X * P = X →
        ∃ b ∈ S, ∃ a ∈ S, Preserves W (Z * b * X * a) ∧ Gain v W X a J := by
  obtain ⟨K,pk,bridge⟩ := bridges v yes full
  obtain ⟨H,ph,hb⟩ := table_bound (fun b : S => normBound v b.val)
  have ps := precision_pos ι (pow_pos pk 2) (pow_pos ph 2)
  obtain ⟨δ,pd,usable⟩ := pin_scale v P ne ps
  refine ⟨δ,pd,?_⟩
  intro B nb pb bp thin
  obtain ⟨u,r,pu,rp,pin⟩ := usable B nb sq pb bp thin
  have pp : 0 < height v u * height v r :=
    (mul_nonneg ps.le (peak_nonneg _ _)).trans_lt pin
  let W := Cone v P u (aperture ι (K^2) (H^2))
  let J := 4*K^2 / (height v u * height v r)
  have pj : 0 < J := div_pos (by positivity) pp
  have centre : u ∈ W := cone_centre pu
    (height_pos.mp (pos_of_mul_pos_left pp (height_nn v r))) _ _
  obtain ⟨C,pc,limit⟩ := table_bound
    (fun pair : S × S => normBound v pair.2.val * J * normBound v (B * pair.1.val))
  refine ⟨W,C,⟨⟨u,centre⟩,fun _ hy => ⟨hy.1,hy.2.1⟩⟩,pc,?_⟩
  intro M nm pm mp
  obtain ⟨b,bs,a,as',hit⟩ := bridge.pair pk.le pm mp rp pu
  have up := bracket (hb ⟨b,bs⟩) (hb ⟨a,as'⟩) M
  have step := fun y (hy : y ∈ W) =>
    expanded_cone (pow_pos pk 2) (pow_pos ph 2) (peak_pos.mpr nm) pb up hit pin hy
  refine ⟨b,bs,a,as',?_,?_⟩
  · intro y hy
    rw [Matrix.mul_assoc B,Matrix.mul_assoc B,← Matrix.mulVec_mulVec]
    exact (step y hy).1
  intro y hy
  have big := (step y hy).2
  rw [Matrix.mulVec_mulVec,← Matrix.mul_assoc B,← Matrix.mul_assoc B,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec] at big
  exact (remove pj.le big).trans (mul_le_mul_of_nonneg_right
    (limit (⟨b,bs⟩,⟨a,as'⟩)) (height_nn _ _))

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! Exponential upper and lower bounds on exterior norms, directly
from a word and its transpose. The individual letters need not lie
in the special orthogonal group. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

variable [Nonempty ι] [Finite A]

def weight (v : Place) (k : ℕ) (B : Op ι) := peak v (wedge B k)

theorem mass (v : Place) (hk : k ≤ Fintype.card ι) : 0 < weight v k (1 : Op ι) := by
  have p : 0 < v (k.factorial : ℂ) := v.pos (by exact_mod_cast k.factorial_ne_zero)
  rw [weight,wedge_size]
  exact mul_pos (inv_pos.mpr p) (width_pos v (one_mul _) hk)

theorem growth (f : A → Op ι) (v : Place) (k : ℕ) :
    ∃ K : ℝ, 1 < K ∧ ∀ w : List A,
      weight v k (read f w) ≤ K^w.length * weight v k (1 : Op ι) ∧
      ∀ B : Op ι, weight v k ((read f w)ᵀ * B) ≤ K^w.length * weight v k B := by
  obtain ⟨L,pl,h⟩ := table_bound (fun a : A =>
    max (normBound v (wedge (f a) k)) (normBound v (wedge (f a)ᵀ k)))
  let K := L + 1
  have pk : 1 < K := by unfold K; linarith
  have nn' := zero_le_one.trans pk.le
  have ub (B C : Op ι) (b : normBound v (wedge B k) ≤ L) :
      weight v k (B*C) ≤ K * weight v k C := by
    rw [weight,wedge_mul]
    exact (bleft _ _ _).trans (mul_le_mul_of_nonneg_right
      (b.trans (le_add_of_nonneg_right zero_le_one)) (peak_nonneg _ _))
  refine ⟨K,pk,?_⟩
  intro w
  induction w with
  | nil => simp [read_nil]
  | cons a w ih =>
    rw [List.length_cons,read_cons,pow_succ]
    obtain ⟨b,c⟩ := max_le_iff.mp (h a)
    refine ⟨(ub (f a) _ b).trans ?_,fun B => ?_⟩
    · exact (mul_le_mul_of_nonneg_left ih.1 nn').trans_eq (by ring)
    rw [transpose_mul,Matrix.mul_assoc,mul_assoc]
    exact (ih.2 _).trans (mul_le_mul_of_nonneg_left (ub _ _ c)
      (pow_nonneg nn' _))

theorem scaled (f : A → Op ι) (v : Place) (k : ℕ) :
    ∃ K : ℝ, 1 < K ∧ ∀ x : Input f,
      weight v k (body f x) ≤ K^sizeOfWord x * weight v k (1 : Op ι) ∧
      weight v k (1 : Op ι) ≤ K^sizeOfWord x * weight v k (body f x) := by
  obtain ⟨K,pk,b⟩ := growth f v k
  refine ⟨K,pk,fun x => ⟨(b _).1,?_⟩⟩
  have inv := (b x.val).2 (read f x.val)
  rw [x.property.1.1] at inv
  exact inv

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! A cone and one allowed pin give a subsequent track on which every
old compressed pair with matching tails has a common expanding output. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

open Blocks

variable [Nonempty ι] {v : Place} {P : Op (Row ι k)} {J : ℝ}

def Shared {I : Type*} [Fintype I] [Nonempty I] (v : Place) (B C : Op I) (J : ℝ) : Prop :=
  ∃ z, z ≠ 0 ∧ Expands v B J z ∧ Expands v C J z

omit [Nonempty ι] in
theorem Preserves.product {W : Set (Col ι)} {B C : Op ι}
    (h : Preserves W B) (g : Preserves W C) : Preserves W (B * C) := by
  intro y hy
  rw [← Matrix.mulVec_mulVec]
  exact h _ (g y hy)

theorem Gain.share {W : Set (Col ι)} {B C D E X Y : Op ι}
    (base : Based W Y) (cd : Preserves W C) (ce : Preserves W E)
    (g : Gain v W B D J) (g' : Gain v W X D J)
    (nz : B ≠ 0) (eq : B * (D * C) = X * (D * E))
    (nd : ∀ y ∈ W, D *ᵥ y ≠ 0) : Shared v B X J := by
  obtain ⟨y,hy⟩ := base.1
  have u := cd y hy
  have w := ce y hy
  let z := B *ᵥ D *ᵥ C *ᵥ y
  have ez : X *ᵥ D *ᵥ E *ᵥ y = z := by
    unfold z
    rw [Matrix.mulVec_mulVec _ D,Matrix.mulVec_mulVec,← eq,
      Matrix.mulVec_mulVec _ D,Matrix.mulVec_mulVec]
  refine ⟨z,?_,⟨_,rfl,g _ u⟩,_,ez,?_⟩
  · have q := (mul_pos (height_pos.mpr (nd _ u)) (peak_pos.mpr nz)).trans_le (g _ u)
    exact fun h => by rw [show B *ᵥ D *ᵥ C *ᵥ y = 0 from h,height_zero.mpr rfl,mul_zero] at q; exact lt_irrefl _ q
  exact (g' _ w).trans_eq (by rw [ez])

omit [Nonempty ι] in
theorem rep_read (piece : Piece P) {d w e : List A}
    (hw : SO (read f w)) (he : SO (read f e)) :
    rep P (read f (d ++ w ++ e)) =
      rep P (read f d) * rep P (read f w) * rep P (read f e) := by
  rw [read_append,read_append,piece.product he,piece.product hw]

omit [Nonempty ι] in
theorem injects {P : Op (Row ι k)} (piece : Piece P) {W : Set (Cloud ι k)}
    (base : Based W P) {B : Op ι} (so : SO B) :
    ∀ y ∈ W, rep P B *ᵥ y ≠ 0 := by
  intro y hy eq
  have a := congrArg (fun x => rep P Bᵀ *ᵥ x) eq
  change rep P Bᵀ *ᵥ rep P B *ᵥ y = rep P Bᵀ *ᵥ 0 at a
  rw [mulVec_mulVec,piece.left so,(base.2 y hy).1,mulVec_zero] at a
  exact (base.2 y hy).2 a

theorem Track.window [Finite A] (s : Track f) (piece : Piece P)
    {W : Set (Cloud ι k)} (base : Based W P) {l r : ℕ}
    (wrap : ∀ w ∈ s.U, ∃ d ∈ s.U, ∃ e ∈ s.U, d.length = l ∧ e.length = r ∧
      Preserves W (rep P (read f (d ++ w ++ e))) ∧
      Gain v W (rep P (read f w)) (rep P (read f e)) J) :
    ∃ t : Track f, t.Refines s ∧ ∀ x y, t.Meet x y →
      Shared v (rep P (s.mat x)) (rep P (s.mat y)) J := by
  let V := {w ∈ s.U | Preserves W (rep P (read f w))}
  have sub : V ⊆ s.U := fun _ hw => hw.1
  have all (w) (hw : w ∈ s.U) : ∃ d ∈ s.U, ∃ e ∈ s.U, d.length = l ∧ e.length = r ∧
      d ++ w ++ e ∈ V ∧ Gain v W (rep P (read f w)) (rep P (read f e)) J := by
    obtain ⟨d,hd,e,he,ld,le,h,g⟩ := wrap w hw
    exact ⟨d,hd,e,he,ld,le,⟨s.lane.mul (s.lane.mul hd hw) he,h⟩,g⟩
  have lane : Lane f V := by
    refine s.lane.extend (l := l) (r := r) sub ⟨s.lane.one,?_⟩ ?_ ?_
    · intro y hy
      rw [read_nil,piece.fix,(base.2 y hy).1]
      exact hy
    · rintro a b ⟨ha,pa⟩ ⟨hb,pb⟩
      refine ⟨s.lane.mul ha hb,?_⟩
      rw [read_append,piece.product (s.lane.so hb)]
      exact pa.product pb
    intro w hw
    obtain ⟨d,hd,e,he,ld,le,ok,_⟩ := all w hw
    exact ⟨d,hd,e,he,ld,le,ok⟩
  let F (x : Input f) (e : List A) := e ∈ s.U ∧
    Gain v W (rep P (s.mat x)) (rep P (read f e)) J
  have go (x : Input f) : ∃ d ∈ s.U, ∃ e ∈ s.U, d.length = l ∧ e.length = r ∧
      d ++ s.word x ++ e ∈ V ∧ F x e := by
    obtain ⟨d,hd,e,he,ld,le,ok,g⟩ := all _ (s.good x)
    exact ⟨d,hd,e,he,ld,le,ok,he,g⟩
  obtain ⟨t,refines,peel⟩ := s.next sub lane F go
  refine ⟨t,refines,fun x y h => ?_⟩
  obtain ⟨e,⟨he,g⟩,⟨_,g'⟩,w,hw,u,hu,eq⟩ := peel x y h
  have so := s.lane.so he
  have h1 := lane.so hw
  have h2 := lane.so hu
  have eg := congrArg (rep P) eq
  rw [piece.product (so.mul h1),piece.product (so.mul h2),piece.product h1,piece.product h2] at eg
  exact Gain.share base hw.2 hu.2 g g' (piece.nontrivial (s.so x)) eg
    (injects piece base so)

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! Quantization by powers of a fixed constant requires only linearly
many bins per degree. The absolute value is allowed to be non-Archimedean. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

variable [Nonempty ι] [Finite A]

theorem bins {K c x : ℝ} (pk : 1 < K) (pc : 0 < c) (n : ℕ)
    (lo : c ≤ x) (hi : x ≤ K^n * c) :
    ∃ j ≤ n, K^j * c ≤ x ∧ x ≤ K * (K^j * c) := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul] at hi
    exact ⟨0,le_rfl,by simpa only [pow_zero,one_mul] using lo,
      by rw [pow_zero,one_mul]; exact hi.trans (le_mul_of_one_le_left pc.le pk.le)⟩
  | succ m ih =>
    by_cases h : x ≤ K^m * c
    · obtain ⟨j,le,yes⟩ := ih h
      exact ⟨j,le.trans (Nat.le_succ _),yes⟩
    exact ⟨m,Nat.le_succ _,(not_le.mp h).le,by rw [pow_succ',mul_assoc] at hi; exact hi⟩

theorem group_bins {T : Type*} {len : T → ℕ} {w : T → ℝ}
    {K a : ℝ} (pk : 1 < K) (pa : 0 < a)
    (bound : ∀ x, w x ≤ K^len x * a ∧ a ≤ K^len x * w x) :
    ∃ d : T → ℕ, Cheap len d ∧ ∀ x y, d x = d y → w x ≤ K * w y := by
  have p : 0 < K := zero_lt_one.trans pk
  have aux (x : T) : ∃ j ≤ 2 * len x,
      K^j * a ≤ K^len x * w x ∧ K^len x * w x ≤ K * (K^j * a) := by
    refine bins pk pa _ (bound x).2 ?_
    rw [two_mul,pow_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (bound x).1 (pow_nonneg p.le _)
  choose j le lo hi using aux
  have c : Cheap len j := ⟨2,fun x => (le x).trans_lt (by nlinarith)⟩
  have d : Cheap len len := ⟨1,fun x => by rw [pow_one]; omega⟩
  refine ⟨_,d.pair c,fun x y eq => ?_⟩
  obtain ⟨same,e⟩ := Nat.pair_eq_pair.mp eq
  apply le_of_mul_le_mul_left _ (pow_pos p (len y))
  have h := hi x
  rw [same,e] at h
  rw [mul_left_comm]
  exact h.trans (mul_le_mul_of_nonneg_left (lo y) p.le)

theorem width_tag (f : A → Op ι) (v : Place) (hk : k ≤ Fintype.card ι) :
    ∃ (c : Input f → ℕ) (K : ℝ), Cheap sizeOfWord c ∧ 0 < K ∧
      ∀ x y, c x = c y → width v (body f x) k ≤ K * width v (body f y) k := by
  obtain ⟨K,pk,limit⟩ := scaled f v k
  obtain ⟨c,cc,run⟩ := group_bins pk (mass v hk) limit
  refine ⟨c,K,cc,zero_lt_one.trans pk,fun x y eq => ?_⟩
  have pos : 0 < v (k.factorial : ℂ) := v.pos (by exact_mod_cast k.factorial_ne_zero)
  have r := run x y eq
  rw [weight,weight,wedge_size,wedge_size,mul_left_comm K] at r
  exact le_of_mul_le_mul_left r (inv_pos.mpr pos)

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! All norms below are taken after compression. No comparison between
different irreducible summands is needed when the padding changes. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

open Blocks

variable [Nonempty ι] {P : Op (Row ι k)} {D E B C : Op ι} {v : Place}
    {H J δ : ℝ}

def Small (v : Place) (P : Op (Row ι k)) (D : Op ι) (H : ℝ) : Prop :=
  normBound v (rep P D) ≤ H ∧ normBound v (rep P Dᵀ) ≤ H

theorem Track.constants [Finite A] (s : Track f) (v : Place) (P : Op (Row ι k)) :
    ∃ H : ℝ, 0 < H ∧ ∀ x, Small v P (read f (s.D x)) H ∧ Small v P (read f (s.E x)) H := by
  let S := {w : List A | w.length ≤ s.l + s.r}
  letI := (List.finite_length_le A (s.l + s.r)).fintype
  obtain ⟨H,ph,bound⟩ := table_bound (fun w : S =>
    max (normBound v (rep P (read f w.val))) (normBound v (rep P (read f w.val)ᵀ)))
  refine ⟨H,ph,fun x => ?_⟩
  exact ⟨max_le_iff.mp (bound ⟨s.D x,by change (s.D x).length ≤ _; rw [s.ld]; omega⟩),
    max_le_iff.mp (bound ⟨s.E x,by change (s.E x).length ≤ _; rw [s.le]; omega⟩)⟩

theorem low_left (piece : Piece P) (d : SO D) (b : SO B) (lim : Small v P D H) :
    peak v (rep P B) ≤ H * peak v (rep P (D * B)) := by
  have eq : rep P B = rep P Dᵀ * rep P (D * B) := by
    rw [← piece.product (d.mul b),← Matrix.mul_assoc,d.1,one_mul]
  exact eq ▸ (bleft v (rep P Dᵀ) (rep P (D * B))).trans
    (mul_le_mul_of_nonneg_right lim.2 (peak_nonneg _ _))

theorem low_right (piece : Piece P) (e : SO E) (lim : Small v P E H) :
    peak v (rep P B) ≤ H * peak v (rep P (B * E)) := by
  have eq : rep P B = rep P (B * E) * rep P Eᵀ := by
    rw [← piece.product e.tr,Matrix.mul_assoc,e.right,mul_one]
  exact eq ▸ (bright v (rep P (B * E)) (rep P Eᵀ)).trans
    (mul_le_mul_of_nonneg_right lim.2 (peak_nonneg _ _))

theorem pad_thin (piece : Piece P) (d : SO D) (b : SO B) (e : SO E)
    (hd : Small v P D H) (he : Small v P E H) (ph : 0 < H)
    (pd : 0 < δ) (h : Thin v (δ / H^4) (rep P B)) :
    Thin v δ (rep P (D * B * E)) := by
  have p : 0 < δ / H^4 := by positivity
  have l := low_left piece d b hd
  rw [piece.product b] at l
  have a := h.left _ p.le l
  have scale : normBound v (rep P D) * (δ / H^4) * H ≤ H * (δ / H^4) * H :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd.1 p.le) ph.le
  have a' := a.mono scale
  rw [← piece.product b] at a'
  have r := low_right (B := D * B) piece e he
  rw [piece.product e] at r ⊢
  have nn' : 0 ≤ H * (δ / H^4) * H := by positivity
  refine (a'.right _ nn' r).mono ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he.1 nn') ph.le).trans_eq
    (by field_simp)

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! Removing common padding carries a common output of the compressed
products back to a common output for the original products. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

open Blocks

variable [Nonempty ι] {P : Op (Row ι k)} {D E B C : Op ι} {v : Place}
    {H J L : ℝ} {z : Cloud ι k}

theorem unpad (piece : Piece P) (d : SO D) (b : SO B) (e : SO E)
    (hd : Small v P D H) (he : Small v P E H) (ph : 0 < H)
    (pj : 0 ≤ J) (nz : z ≠ 0)
    (q : Expands v (rep P (D * B * E)) J z) :
    rep P Dᵀ *ᵥ z ≠ 0 ∧
    Expands v (rep P B) (H^4 * J) (rep P Dᵀ *ᵥ z) := by
  obtain ⟨x,rfl,ok⟩ := q
  let z := rep P (D * B * E) *ᵥ x
  let y := rep P Dᵀ *ᵥ z
  have ey : y = rep P B *ᵥ rep P E *ᵥ x := by
    unfold y z
    rw [mulVec_mulVec,←piece.product ((d.mul b).mul e),← Matrix.mul_assoc,
      ← Matrix.mul_assoc,d.1,one_mul,piece.product e,mulVec_mulVec]
  have ez : rep P D *ᵥ y = z := by
    rw [ey,mulVec_mulVec _ (rep P B),mulVec_mulVec,←piece.product e,←piece.product (b.mul e),
      ← Matrix.mul_assoc]
  have low : peak v (rep P B) ≤ H * (H * peak v (rep P (D*B*E))) :=
    (low_left piece d b hd).trans
      (mul_le_mul_of_nonneg_left (low_right piece e he) ph.le)
  have small : height v (rep P E *ᵥ x) ≤ H * height v x :=
    (act v _ _).trans (mul_le_mul_of_nonneg_right he.1 (height_nn _ _))
  have control : height v z ≤ H * height v y := by
    rw [← ez]
    exact (act v _ _).trans (mul_le_mul_of_nonneg_right hd.1 (height_nn _ _))
  refine ⟨fun zero => nz ?_,_,ey.symm,?_⟩
  · exact ez.symm.trans (by rw [show y = 0 from zero,mulVec_zero])
  refine (mul_le_mul small low (peak_nonneg _ _) (mul_nonneg ph.le (height_nn _ _))).trans ?_
  have sub := ok.trans (mul_le_mul_of_nonneg_left control pj)
  change H * height v x * (H * (H * peak v (rep P (D * B * E)))) ≤ H ^ 4 * J * height v y
  calc
    _ = H^3 * (height v x * peak v (rep P (D * B * E))) := by ring
    _ ≤ H^3 * (J * (H * height v y)) := mul_le_mul_of_nonneg_left sub (by positivity)
    _ = _ := by ring

theorem uncompress (win : Wins v P B L)
    (pl : 0 ≤ L) (h : Expands v (rep P B) J z) :
    Expands v (wedge B k) (normBound v P * L * J) z := by
  obtain ⟨x,eq,ok⟩ := h
  refine ⟨P *ᵥ x,by rw [mulVec_mulVec]; exact eq,?_⟩
  refine (mul_le_mul (act v P x) win (peak_nonneg _ _)
    (mul_nonneg (nn _ _) (height_nn _ _))).trans ?_
  calc
    _ = normBound v P * L * (height v x * peak v (rep P B)) := by ring
    _ ≤ normBound v P * L * (J * height v z) :=
      mul_le_mul_of_nonneg_left ok (mul_nonneg (nn _ _) pl)
    _ = _ := by ring

theorem Track.pull (s : Track f) (piece : Piece P)
    {x y : Input f} (same : s.Meet x y) (ph : 0 < H)
    (hd : Small v P (read f (s.D x)) H) (he : Small v P (read f (s.E x)) H)
    (pj : 0 ≤ J) (ok : Shared v (rep P (s.mat x)) (rep P (s.mat y)) J) :
    Shared v (rep P (body f x)) (rep P (body f y)) (H^4 * J) := by
  obtain ⟨z,nz,q,r⟩ := ok
  rw [s.factor] at q
  rw [s.factor,←same.1,←same.2.1] at r
  have h := unpad piece (s.left x).1 (body_so x) (s.right x).1 hd he ph pj nz q
  exact ⟨_,h.1,h.2,(unpad piece (s.left x).1 (body_so y) (s.right x).1 hd he ph pj nz r).2⟩

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! A round for a single potentially dominant block. If there is no
usable pin in the current language then bounded padding rules out
the large-gap hypothesis in the original language. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

open Blocks

variable [Nonempty ι] [Finite A] {v : Place} {P : Op (Row ι k)}
    {H J L : ℝ}

theorem Track.block (s : Track f) (piece : Piece P) (v : Place) :
    ∃ δ : ℝ, 0 < δ ∧ ((∀ x, ¬ Thin v δ (rep P (s.mat x))) ∨
      ∃ (t : Track f) (J : ℝ), t.Refines s ∧ 0 < J ∧
        ∀ x y, t.Meet x y → Shared v (rep P (s.mat x)) (rep P (s.mat y)) J) := by
  obtain ⟨n,S,yes,full,rows⟩ := s.lane.finite_span piece
  obtain ⟨δ,pd,ready⟩ := force v piece.nonzero piece.square yes full
  refine ⟨δ,pd,?_⟩
  by_cases h : ∃ x, Thin v δ (rep P (s.mat x))
  · obtain ⟨z,hz⟩ := h
    obtain ⟨W,J,base,pj,next⟩ := ready _ (piece.nontrivial (s.so z))
      (piece.before (s.so z)) (piece.after _) hz
    have wrap (w) (hw : w ∈ s.U) : ∃ d ∈ s.U, ∃ e ∈ s.U,
        d.length = (s.word z).length+n ∧ e.length = n ∧
        Preserves W (rep P (read f (d ++ w ++ e))) ∧
        Gain v W (rep P (read f w)) (rep P (read f e)) J := by
      have so := s.lane.so hw
      obtain ⟨b,hb,a,ha,keep,gain⟩ := next _ (piece.nontrivial so)
        (piece.before so) (piece.after _)
      obtain ⟨u,hu,lu,rfl⟩ := rows b hb
      obtain ⟨q,hq,lq,rfl⟩ := rows a ha
      refine ⟨_,s.lane.mul (s.good z) hu,q,hq,by rw [List.length_append,lu],lq,?_,gain⟩
      rw [rep_read piece so (s.lane.so hq),read_append,piece.product (s.lane.so hu)]
      exact keep
    obtain ⟨t,refines,hit⟩ := s.window piece base wrap
    exact Or.inr ⟨t,J,refines,pj,hit⟩
  exact Or.inl (not_exists.mp h)

def Check (s : Track f) (v : Place) (P : Op (Row ι (k+1))) (L J : ℝ) :=
  ∀ x y, s.Meet x y → Wins v P (body f x) L → Wins v P (body f y) L →
    Strong v (body f x) k J → Aligned v (body f x) (body f y) (k+1) J

theorem Track.one_test (s : Track f) (v : Place) (hk : k < Fintype.card ι)
    {P : Op (Row ι (k+1))} (piece : Piece P) (pl : 0 < L) :
    ∃ (t : Track f) (J : ℝ), t.Refines s ∧ 0 < J ∧ Check t v P L J := by
  obtain ⟨H,ph,limits⟩ := s.constants v P
  obtain ⟨δ,pd,no | ⟨t,J,refines,pj,ok⟩⟩ := s.block piece v
  · have mpos : 0 < δ/H^4 := by positivity
    obtain ⟨J,tight⟩ := piece.pivots v hk pl mpos
    refine ⟨s,max 1 J,s.refl,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
    intro x _ _ win _ gap
    have q := tight _ (body_so x) win (gap.more (le_max_right _ _))
    apply (no x).elim
    rw [s.factor]
    exact pad_thin piece (s.left x).1 (body_so x) (s.right x).1
      (limits x).1 (limits x).2 ph pd q
  let K := normBound v P * L * (H^4 * J)
  refine ⟨t,max 1 K,refines,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro x y h wx wy _
  obtain ⟨z,nz,ex,ey⟩ := s.pull piece (refines x y h) ph (limits x).1 (limits x).2
    pj.le (ok x y h)
  exact ⟨z,nz,(uncompress wx pl.le ex).weaken (le_max_right _ _),
    (uncompress wy pl.le ey).weaken (le_max_right _ _)⟩

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! The simultaneous large-gap tests. Use all compressed summands,
and label the dominant one at each degree. No compatibility or
nesting of the common expanding outputs is required. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

open Blocks

variable [Nonempty ι] [Finite A]

def Angle (v : Place) (k : ℕ) (B C : Op ι) (J : ℝ) :=
  Strong v B k J → Aligned v B C (k+1) J

theorem rise_angle (v : Place) (k : ℕ) : Increasing (Angle (ι := ι) v k) :=
  fun _ _ _ _ le ok h => (ok (h.more le)).weaken le

theorem one_angle (f : A → Op ι) (v : Place) (hk : k < Fintype.card ι) :
    Secures f (Angle v k) := by
  obtain ⟨L,H,ph,pieces,best⟩ := contest v (show k+1 ≤ Fintype.card ι from hk)
  let Q (P : Op (Row ι (k+1))) (B C : Op ι) (J : ℝ) :=
    Wins v P B H → Wins v P C H → Angle v k B C J
  have rise (P) (_ : P ∈ L) : Increasing (Q P) :=
    fun B C j l le h a b => rise_angle v k B C j l le (h a b)
  have go (P) (hp : P ∈ L) : Secures f (Q P) := by
    intro s
    obtain ⟨t,J,ts,pj,test⟩ := s.one_test v hk (pieces P hp) ph
    exact ⟨t,_,J,ts,Cheap.none _,pj,fun x y _ => test x y⟩
  intro s
  obtain ⟨t,c,J,ts,cc,pj,run⟩ := combine L Q rise go s
  choose winner member hit using fun x : Input f => best (body f x) (body_so x)
  obtain ⟨d,dd,eq⟩ := Cheap.finite sizeOfWord
    (fun x : Input f => (⟨winner x,member x⟩ : L))
  refine ⟨t,_,J,ts,cc.pair dd,pj,?_⟩
  intro x y same meet
  obtain ⟨a,b⟩ := Nat.pair_eq_pair.mp same
  have pair : winner x = winner y := congrArg Subtype.val (eq x y b)
  exact run x y a meet _ (member x) (hit x) (pair.symm ▸ hit y)

theorem angles (f : A → Op ι) (v : Place) : Secures f (Tests v) := by
  have q := combine (Finset.range (Fintype.card ι)) (Angle v)
    (fun k _ => rise_angle v k) (fun _ h => one_angle f v (Finset.mem_range.mp h))
  intro s
  obtain ⟨t,c,J,ts,cc,pj,run⟩ := q s
  exact ⟨t,c,J,ts,cc,pj,fun x y eq meet k hk => run x y eq meet k (Finset.mem_range.mpr hk)⟩

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! Bounded quotients for one absolute value. The new threshold does
not depend on which places or suffixes will be chosen later. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

variable [Nonempty ι] [Finite A]

theorem widths (f : A → Op ι) (v : Place) : Secures f (SameSize v) := by
  let Q (j : ℕ) (B C : Op ι) (K : ℝ) := width v B j ≤ K * width v C j
  have rise (j) : Increasing (Q j) :=
    fun _ _ _ _ le h => h.trans (mul_le_mul_of_nonneg_right le (width_nonneg _ _ _))
  have go (j) (le : j ≤ Fintype.card ι) : Secures f (Q j) := by
    obtain ⟨c,K,cc,pk,h⟩ := width_tag f v le
    exact fun s => ⟨s,c,K,s.refl,cc,pk,fun x y e _ => h x y e⟩
  have steps := combine (Finset.range (Fintype.card ι + 1)) Q (fun i _ => rise i)
    (fun i hi => go i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  intro s
  obtain ⟨t,c,J,ts,cc,pj,run⟩ := steps s
  exact ⟨t,c,J,ts,cc,pj,fun x y e m j le =>
    run x y e m j (Finset.mem_range.mpr (Nat.lt_succ_of_le le))⟩

omit [Nonempty ι] [Finite A] in
theorem Track.Meet.symm {s : Track f} {x y : Input f} (h : s.Meet x y) :
    s.Meet y x := by
  obtain ⟨l,r,u,hu,v,hv,eq⟩ := h
  exact ⟨l.symm,r.symm,v,hv,u,hu,eq.symm⟩

def quotient (x y : Input f) : Op ι := (body f y)ᵀ * body f x

theorem one_place (v : Place) (s : Track f) :
    ∃ (u : Track f) (c : Input f → ℕ) (R : ℝ), u.Refines s ∧ Cheap sizeOfWord c ∧
      ∀ x y, c x = c y → u.Meet x y → peak v (quotient x y) ≤ R := by
  obtain ⟨t,c,J,ts,cc,pj,tests⟩ := angles f v s
  obtain ⟨u,d,H,ut,dd,_,sizes⟩ := widths f v t
  let K := max 1 H
  refine ⟨u,_,cost (Fintype.card ι) (K^2*J) (Fintype.card ι),ut.trans ts,cc.pair dd,?_⟩
  intro x y eq meet
  obtain ⟨a,b⟩ := Nat.pair_eq_pair.mp eq
  have left := (sizes y x b.symm meet.symm).weaken (le_max_right 1 H)
  have right := (sizes x y b meet).weaken (le_max_right 1 H)
  exact quotient_bound left right (body_so x).right (body_so y).1
    (tests x y a (ut x y meet)) (le_max_left 1 H) pj.le

end CutOverlaps.PlaceSelect.Flags.Code
end
