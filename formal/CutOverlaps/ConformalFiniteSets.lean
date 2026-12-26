import CutOverlaps.ConformalPlaces
import CutOverlaps.PlaceSelectFieldFinal
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Recursion through finitely generated subrings. The next absolute
value may depend on all preceding bounds. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

variable [Nonempty ι] [Finite A]

def Entries (S : Set ℂ) (X : Op ι) : Prop := ∀ i j, X i j ∈ S

omit [Nonempty ι] in
theorem finite_entries {S : Set ℂ} (h : S.Finite) :
    {X : Op ι | Entries S X}.Finite := by
  letI := h.fintype
  let fill (w : ι → ι → S) : Op ι := Matrix.of fun i j => (w i j).val
  exact (finite_range fill).subset fun X hx => ⟨fun i j => ⟨X i j,hx i j⟩,rfl⟩

theorem restrict {S : Set ℂ} (h : Places.Narrow S) (s : Track f) :
    ∃ (t : Track f) (c : Input f → ℕ) (L : Set (Op ι)),
      L.Finite ∧ t.Refines s ∧ Cheap sizeOfWord c ∧ ∀ x y, c x = c y → t.Meet x y →
      Entries S (quotient x y) → quotient x y ∈ L := by
  induction h generalizing s with
  | @finite S fin =>
    exact ⟨s,_,_,finite_entries fin,s.refl,Cheap.none _,fun _ _ _ _ h => h⟩
  | @cut S v _ _ ih =>
    obtain ⟨a,d,R,as',cd,hit⟩ := one_place v s
    obtain ⟨t,c,L,fin,ta,cc,go⟩ := ih R a
    refine ⟨t,_,L,fin,ta.trans as',cd.pair cc,?_⟩
    intro x y eq meet mem
    obtain ⟨e1,e2⟩ := Nat.pair_eq_pair.mp eq
    have b := hit x y e1 (ta x y meet)
    exact go x y e2 meet (fun i j => ⟨mem i j,(entry _ _ i j).trans b⟩)

omit [Nonempty ι] in
theorem Entries.mul {S : Subring ℂ} {X Y : Op ι}
    (h : Entries (S : Set ℂ) X) (g : Entries (S : Set ℂ) Y) :
    Entries (S : Set ℂ) (X * Y) := by
  intro i j
  rw [Matrix.mul_apply]
  exact S.sum_mem (fun a _ => S.mul_mem (h i a) (g a j))

omit [Nonempty ι] [Finite A] in
theorem read_entries {S : Subring ℂ} (h : ∀ a, Entries (S : Set ℂ) (f a))
    (w : List A) : Entries (S : Set ℂ) (read f w) := by
  induction w with
  | nil =>
    intro i j
    rw [read_nil,Matrix.one_apply]
    split
    · exact S.one_mem
    exact S.zero_mem
  | cons a w ih =>
    rw [read_cons]
    exact (h a).mul ih

theorem ratios (h : Dense f 2) :
    ∃ (t : Track f) (c : Input f → ℕ) (L : Set (Op ι)),
      L.Finite ∧ Cheap sizeOfWord c ∧ ∀ x y, c x = c y → t.Meet x y → quotient x y ∈ L := by
  let F (j : A × ι × ι) := f j.1 j.2.1 j.2.2
  let S := Subring.closure (Set.range F)
  obtain ⟨t,c,L,fin,_,cc,go⟩ := restrict (Places.closure _ (finite_range F)) (Track.first h)
  have hs (a) : Entries (S : Set ℂ) (f a) :=
    fun i j => Subring.subset_closure ⟨(a,i,j),rfl⟩
  have all (x : Input f) : Entries (S : Set ℂ) (body f x) := read_entries hs _
  refine ⟨t,c,L,fin,cc,fun x y eq m => go x y eq m ?_⟩
  have tr : Entries (S : Set ℂ) (body f y)ᵀ := fun i j => all y j i
  exact tr.mul (all x)

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! Colour actual matrices at each length. A matrix has at most
one possible neighbour for each member of the finite quotient set.
Both directions of the quotient bound are available. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

variable {L : Set (Op ι)}

def Near (L : Set (Op ι)) (X Y : Op ι) : Prop :=
  SO X ∧ SO Y ∧ Xᵀ*Y ∈ L ∧ Yᵀ*X ∈ L

theorem Near.symm {X Y : Op ι} (h : Near L X Y) : Near L Y X :=
  ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

theorem colour [Fintype L] (S : Set (Op ι)) (h : S.Finite) :
    ∃ g : Op ι → Fin (Fintype.card L + 1),
      ∀ X ∈ S, ∀ Y ∈ S, Near L X Y → g X = g Y → X = Y := by
  induction S,h using Set.Finite.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert X S _ _ ih =>
    obtain ⟨g,good⟩ := ih
    let edges (z : L) := g (X * z.val)
    have miss : ¬ Function.Surjective edges := by
      intro onto
      have t := Fintype.card_le_of_surjective edges onto
      rw [Fintype.card_fin] at t
      omega
    unfold Function.Surjective at miss
    push Not at miss
    obtain ⟨c,hc⟩ := miss
    have no (Y) (hy : Near L X Y) : g Y ≠ c := by
      have e := hc ⟨Xᵀ * Y,hy.2.2.1⟩
      change g (X * (Xᵀ * Y)) ≠ c at e
      rwa [← Matrix.mul_assoc,hy.1.right,one_mul] at e
    refine ⟨fun Y => if Y = X then c else g Y,?_⟩
    intro Y hy Z hz adj eq
    dsimp only at eq
    split at eq <;> split at eq
    · exact Eq.trans (by assumption : Y = X) (Eq.symm (by assumption))
    · subst Y
      exact (no _ adj eq.symm).elim
    · subst Z
      exact (no _ adj.symm eq).elim
    exact good Y ((mem_insert_iff.mp hy).resolve_left (by assumption))
      Z ((mem_insert_iff.mp hz).resolve_left (by assumption)) adj eq

theorem Track.id_tag [Finite A] (s : Track f) :
    ∃ c : Input f → ℕ, Cheap sizeOfWord c ∧
      ∀ x y, c x = c y → s.D x = s.D y ∧ s.E x = s.E y := by
  let L := {w : List A | w.length = s.l}
  let R := {w : List A | w.length = s.r}
  letI := (List.finite_length_eq A s.l).fintype
  letI := (List.finite_length_eq A s.r).fintype
  let labels (x : Input f) : L × R := (⟨s.D x,s.ld x⟩,⟨s.E x,s.le x⟩)
  obtain ⟨c,cc,eq⟩ := Cheap.finite sizeOfWord labels
  exact ⟨c,cc,fun x y h => ⟨congrArg (fun z => z.1.val) (eq x y h),
    congrArg (fun z => z.2.val) (eq x y h)⟩⟩

variable [Finite A] [Nonempty ι]

theorem separated (h : Dense f 2) :
    ∃ (s : Track f) (c : Input f → ℕ), Cheap sizeOfWord c ∧
      ∀ x y, sizeOfWord x = sizeOfWord y → c x = c y →
        ∀ u ∈ s.U, ∀ w ∈ s.U,
          s.mat x * read f u = s.mat y * read f w → body f x = body f y := by
  obtain ⟨s,c,L,fin,cc,hit⟩ := ratios h
  letI := fin.fintype
  obtain ⟨d,cd,match'⟩ := s.id_tag
  let M (n : ℕ) := read f '' {w : List A | w.length = n}
  have mf (n) : (M n).Finite := (List.finite_length_eq A n).image _
  choose g good using fun n => colour (L := L) (M n) (mf n)
  obtain ⟨a,ca,agree⟩ := Cheap.finite sizeOfWord (fun x : Input f => g (sizeOfWord x) (body f x))
  refine ⟨s,_,(cc.pair cd).pair ca,?_⟩
  intro x y len eq u hu w hw z
  obtain ⟨pair,third⟩ := Nat.pair_eq_pair.mp eq
  obtain ⟨one,two⟩ := Nat.pair_eq_pair.mp pair
  have aligned := match' x y two
  have same : s.Meet x y := ⟨aligned.1,aligned.2,u,hu,w,hw,z⟩
  have near : Near L (body f x) (body f y) :=
    ⟨body_so x,body_so y,hit y x one.symm same.symm,hit x y one same⟩
  have e := agree x y third
  rw [←len] at e
  exact good _ _ ⟨x.val,rfl,rfl⟩ _ ⟨y.val,len.symm,rfl⟩ near e

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! A correction of length one or two gives an even orientation-preserving
word. Its length depends only on the original length. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

def Orthogonal (B : Op ι) : Prop := Bᵀ * B = 1

theorem Orthogonal.right {B : Op ι} (h : Orthogonal B) : B * Bᵀ = 1 :=
  mul_eq_one_comm.mp h

theorem Orthogonal.square {B : Op ι} (h : Orthogonal B) : B.det * B.det = 1 := by
  have eq := congrArg Matrix.det (show Bᵀ * B = 1 from h)
  rwa [det_mul,det_transpose,det_one] at eq

theorem Orthogonal.sign {B : Op ι} (h : Orthogonal B) : B.det = 1 ∨ B.det = -1 := by
  apply eq_or_eq_neg_of_sq_eq_sq
  rw [pow_two,h.square,one_pow]

theorem orth_word (o : ∀ a, Orthogonal (f a)) (w : List A) : Orthogonal (read f w) := by
  induction w with
  | nil => exact SO.one.1
  | cons a w ih =>
    unfold Orthogonal
    rw [read_cons,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (f a)ᵀ,
      show (f a)ᵀ * f a = 1 from o a,one_mul]
    exact ih

theorem odd_sign (o : ∀ a, Orthogonal (f a)) (w : List A) (odd : w.length % 2 = 1) :
    ∃ a, (read f w).det = (f a).det := by
  induction w using List.twoStepInduction with
  | nil => simp at odd
  | singleton a => exact ⟨a,by rw [read_cons,read_nil,mul_one]⟩
  | cons_cons a b w ih =>
    rw [List.length_cons,List.length_cons] at odd
    obtain ⟨c,hc⟩ := ih (by omega)
    rw [read_cons,read_cons,det_mul,det_mul,hc]
    by_cases h : (f b).det = (f c).det
    · exact ⟨a,by rw [h,(o c).square,mul_one]⟩
    by_cases t : (f a).det = (f b).det
    · exact ⟨c,by rw [t,← mul_assoc,(o b).square,one_mul]⟩
    have e : (f a).det = (f c).det := by
      rcases (o a).sign with ha|ha <;> rcases (o b).sign with hb|hb <;>
        rcases (o c).sign with hc'|hc' <;> grind
    exact ⟨b,by rw [e,mul_left_comm,(o c).square,mul_one]⟩

theorem odd_pad (o : ∀ a, Orthogonal (f a)) (w : List A) (odd : w.length % 2 = 1) :
    ∃ a, w ++ [a] ∈ initial f := by
  obtain ⟨a,ha⟩ := odd_sign o w odd
  refine ⟨a,⟨orth_word o _,?_⟩,?_⟩
  · rw [read_append,read_cons,read_nil,mul_one,det_mul,ha,(o a).square]
  rw [List.length_append,List.length_singleton]
  omega

def correction (n : ℕ) := if n % 2 = 1 then 1 else 2

theorem correction_le (n : ℕ) : correction n ≤ 2 := by unfold correction; split <;> omega

theorem orient [Nonempty A] (o : ∀ a, Orthogonal (f a)) (w : List A) :
    ∃ e : List A, e.length = correction w.length ∧ w ++ e ∈ initial f := by
  unfold correction
  split
  · obtain ⟨a,h⟩ := odd_pad o w (by assumption)
    exact ⟨[a],rfl,h⟩
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b,h⟩ := odd_pad o (w ++ [a]) (by rw [List.length_append,List.length_singleton]; omega)
  exact ⟨[a,b],rfl,by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h⟩

theorem cancel_right {B X Y : Op ι} (o : Orthogonal B) (h : X*B = Y*B) : X = Y := by
  have eq := congrArg (fun T => T * Bᵀ) h
  simpa only [Matrix.mul_assoc,o.right,mul_one] using eq

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! Uniform finite padding for all input words. The label cost is
polynomial. Equal labels distinguish products even with arbitrary
allowed tails. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

structure Core (f : A → Op ι) where
  U : Set (List A)
  lane : Lane f U
  left : List A → List A
  right : List A → List A
  good : ∀ w, left w ++ w ++ right w ∈ U
  extra : ℕ → ℕ
  bound : ∃ C, ∀ n, extra n ≤ C
  length : ∀ w, (left w ++ w ++ right w).length = w.length + extra w.length
  tag : List A → ℕ
  cost : Cheap List.length tag
  separate : ∀ x y, tag x = tag y → ∀ u ∈ U, ∀ w ∈ U,
      read f (left x ++ x ++ right x) * read f u =
      read f (left y ++ y ++ right y) * read f w →
      x.length = y.length ∧ read f x = read f y

variable [Finite A] [Nonempty A] [Nonempty ι]

theorem core (o : ∀ a, Orthogonal (f a)) (h : Dense f 2) : Nonempty (Core f) := by
  obtain ⟨s,c,cc,hit⟩ := separated h
  choose e len good using orient o
  let α (w : List A) : Input f := ⟨w ++ e w,good w⟩
  let D (w) := s.D (α w)
  let E (w) := e w ++ s.E (α w)
  have total (w) : D w ++ w ++ E w = s.word (α w) := by
    simp only [D,E,Track.word,α,List.append_assoc]
  have length (w) : sizeOfWord (α w) = w.length + correction w.length := by
    change (w ++ e w).length = _
    rw [List.length_append,len]
  let S := {u : List A | u.length ≤ 2}
  letI := (List.finite_length_le A 2).fintype
  obtain ⟨d,cd,same⟩ := Cheap.finite List.length
    (fun w : List A => (⟨e w,(len w).trans_le (correction_le _)⟩ : S))
  have cheap : Cheap List.length (fun w => c (α w)) := by
    obtain ⟨j,hj⟩ := cc
    refine ⟨2*j,fun w => (hj _).trans_le ?_⟩
    rw [length,pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith [correction_le w.length]) j
  have cl : Cheap (List.length (α := A)) List.length := ⟨1,fun w => by rw [pow_one]; omega⟩
  refine ⟨⟨s.U,s.lane,D,E,?_,fun n => s.l + correction n + s.r,
    ⟨s.l+2+s.r,fun n => by dsimp only; have := correction_le n; omega⟩,?_,_,
    (cl.pair cd).pair cheap,?_⟩⟩
  · intro w
    rw [total]
    exact s.good _
  · intro w
    rw [total,s.length]
    change s.l + sizeOfWord (α w) + s.r = _
    rw [length]
    dsimp only
    omega
  intro x y labels u hu w hw eq
  obtain ⟨pair,three⟩ := Nat.pair_eq_pair.mp labels
  obtain ⟨one,two⟩ := Nat.pair_eq_pair.mp pair
  have common : e x = e y := congrArg Subtype.val (same x y two)
  have lens : sizeOfWord (α x) = sizeOfWord (α y) := by rw [length,length,one]
  rw [total,total] at eq
  have p := hit _ _ lens three u hu w hw eq
  change read f (x ++ e x) = read f (y ++ e y) at p
  rw [read_append,read_append,common] at p
  exact ⟨one,cancel_right (orth_word o _) p⟩

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! A signed cyclic shift and two sign changes give a polynomial
witness in the defining representation of the special orthogonal group. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

open Equiv

def sparse (X : Op ι) (σ : Perm ι) : Prop :=
  ∀ i j, X i j ≠ 0 ↔ σ i = j

variable {X T : Op ι} {σ : Perm ι}

theorem sparse.mul (s : sparse X σ) (T : Op ι) (i j : ι) :
    (X * T) i j = X i (σ i) * T (σ i) j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (σ i)]
  · intro t _ ht
    rw [not_not.mp (fun h => ht ((s i t).mp h).symm),zero_mul]
  simp

theorem sparse.pow (s : sparse X σ) (n : ℕ) : sparse (X^n) (σ^n) := by
  induction n with
  | zero =>
    intro i j
    simp [Matrix.one_apply]
  | succ n ih =>
    intro i j
    rw [pow_succ',s.mul,mul_ne_zero_iff,s i (σ i),ih]
    simp [pow_succ,Perm.mul_apply]

def oneSign (a : ι) (z : ℂ) (i : ι) : ℂ := if i = a then z else 1

theorem sign_det (a : ι) (z : ℂ) : (diagonal (oneSign a z)).det = z := by
  rw [det_diagonal]
  simp [oneSign]

theorem sign_orth (a : ι) (z : ℂ) (h : z*z = 1) :
    Orthogonal (diagonal (oneSign a z)) := by
  unfold Orthogonal
  rw [diagonal_transpose,diagonal_mul_diagonal,←diagonal_one]
  congr 1
  funext i
  by_cases e : i = a <;> simp [oneSign,h,e]

theorem signed (a : ι) (σ : Perm ι) : ∃ X : Op ι, SO X ∧ sparse X σ := by
  let R := σ.permMatrix ℂ
  have inv : Orthogonal R := by
    unfold Orthogonal R
    rw [transpose_permMatrix,← permMatrix_mul,mul_inv_cancel,permMatrix_one]
  let A := diagonal (oneSign a R.det)
  have hA : Orthogonal A := sign_orth _ _ inv.square
  refine ⟨A*R,⟨?_,?_⟩,?_⟩
  · rw [transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Aᵀ,
      show Aᵀ*A = 1 from hA,one_mul]
    exact inv
  · rw [det_mul,show A.det = R.det from sign_det _ _,inv.square]
  intro i j
  unfold A R
  rw [diagonal_mul,mul_ne_zero_iff]
  have nz : R.det ≠ 0 := (mul_ne_zero_iff.mp (show R.det * R.det ≠ 0 from inv.square.trans_ne one_ne_zero)).1
  have z : oneSign a R.det i ≠ 0 := by unfold oneSign; split <;> simp [nz]
  refine (and_iff_right z).trans ?_
  change σ.toPEquiv.toMatrix i j ≠ (0 : ℂ) ↔ _
  rw [PEquiv.toMatrix_toPEquiv_apply,Pi.single_apply]
  simp [eq_comm]

def twoSigns (a b : ι) (i : ι) := oneSign a (-1) i * oneSign b (-1) i

theorem twoSigns_so (a b : ι) : SO (diagonal (twoSigns a b)) := by
  change SO (diagonal (fun i => oneSign a (-1) i * oneSign b (-1) i))
  rw [← diagonal_mul_diagonal]
  let A := diagonal (oneSign a (-1))
  have first : Aᵀ*A = 1 := sign_orth a _ (by ring)
  refine ⟨?_,by rw [det_mul,sign_det,sign_det]; ring⟩
  rw [transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Aᵀ,first,one_mul]
  exact sign_orth b _ (by ring)

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! Use a fixed number of tag bits at each level. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

def scale (e n : ℕ) := ((Nat.log 2 (n+2))+1)*e

theorem space (e n : ℕ) : (n+2)^e ≤ 2^scale e n := by
  rw [scale,pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le _

theorem fixed_bits :
    ∃ g : ℕ → ℕ → List Bool, (∀ n i, (g n i).length = n) ∧
    ∀ n i j, i < 2^n → j < 2^n → g n i = g n j → i = j := by
  have inject (n : ℕ) : Nonempty (Fin (2^n) ↪ (Fin n → Bool)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_bool]
  let g (n : ℕ) := Classical.choice (inject n)
  let index (n i : ℕ) : Fin (2^n) := ⟨i % 2^n,Nat.mod_lt _ (by positivity)⟩
  refine ⟨fun n i => List.ofFn (g n (index n i)),fun _ _ => List.length_ofFn,?_⟩
  intro n i j hi hj eq
  have h := congrArg Fin.val ((g n).injective (List.ofFn_injective eq))
  simpa only [index,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using h

theorem binary {c : List A → ℕ} (hc : Cheap List.length c) :
    ∃ (b : List A → List Bool) (e : ℕ), (∀ w, (b w).length = scale e w.length) ∧
    ∀ x y, b x = b y → x.length = y.length ∧ c x = c y := by
  have cl : Cheap (List.length (α := A)) List.length := ⟨1,fun w => by rw [pow_one]; omega⟩
  obtain ⟨e,h⟩ := cl.pair hc
  obtain ⟨g,len,inj⟩ := fixed_bits
  let η (x : List A) := Nat.pair x.length (c x)
  refine ⟨fun w => g (scale e w.length) (η w),e,fun w => len _ _,?_⟩
  intro x y eq
  have same := congrArg List.length eq
  dsimp only at same eq
  rw [len,len] at same
  have bound (w : List A) : η w < 2^scale e w.length := (h w).trans_le (space e _)
  rw [same] at eq
  have b := bound x
  rw [same] at b
  exact Nat.pair_eq_pair.mp (inj _ _ _ b (bound y) eq)

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! Two adjacent positions on a transitive cycle of length at least three. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

open Equiv

theorem cycle (ι : Type*) [Fintype ι] (dim : 3 ≤ Fintype.card ι) :
    ∃ (σ : Perm ι) (a b : ι), a ≠ b ∧ σ a = b ∧ σ b ≠ a ∧
      ∀ i j, ∃ n : ℕ, (σ^n) i = j := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le dim
  let e : ι ≃ Fin (m+3) := Fintype.equivFinOfCardEq (by omega)
  let σ : Perm ι := e.trans ((finRotate (m+3)).trans e.symm)
  have act (i : ι) : e (σ i) = finRotate (m+3) (e i) := by simp [σ]
  let a := e.symm 0
  let b := e.symm 1
  refine ⟨σ,a,b,?_,?_,?_,?_⟩
  · exact e.symm.injective.ne (by exact zero_ne_one)
  · apply e.injective
    rw [act]
    simp [a,b]
  · intro h
    have bad := congrArg e h
    rw [act] at bad
    have h1 : (1 : Fin (m+3)) ≠ Fin.last (m+2) := by
      rw [Ne,Fin.ext_iff,Fin.val_one,Fin.val_last]
      omega
    have eq : finRotate (m+3) (1 : Fin (m+3)) = 0 := by
      simpa only [a,b,Equiv.apply_symm_apply] using bad
    have v := congrArg Fin.val eq
    rw [coe_finRotate_of_ne_last h1,Fin.val_zero] at v
    omega
  intro i j
  have orbit (n : ℕ) : e ((σ^n) i) = (finRotate (m+3))^[n] (e i) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',Perm.mul_apply,act,ih,Function.iterate_succ_apply']
  let t := e j - e i
  refine ⟨t.val,e.injective ?_⟩
  rw [orbit,← finCycle_eq_finRotate_iterate]
  change e i + (e j - e i) = e j
  abel

variable {X : Op ι} {a b : ι} {σ : Perm ι}

omit [Fintype ι] in
theorem mask (a b : ι) (ne : a ≠ b) (i : ι) :
    1 - twoSigns a b i ≠ 0 ↔ i = a ∨ i = b := by
  by_cases ha : i = a
  · subst i
    simp [twoSigns,oneSign,ne]
  by_cases hb : i = b
  · subst i
    simp [twoSigns,oneSign,ne.symm]
  simp [twoSigns,oneSign,ha,hb]

theorem isolate (s : sparse X σ) (ne : a ≠ b) (step : σ a = b) (skip : σ b ≠ a)
    (i j : ι) :
    let Y := diagonal (twoSigns a b)
    ((1-Y)*X*(1-Y)) i j ≠ 0 ↔ i = a ∧ j = b := by
  let Y := diagonal (twoSigns a b)
  have diag : 1-Y = diagonal (fun i => 1 - twoSigns a b i) := by
    rw [←diagonal_one,←diagonal_sub]
  change ((1-Y)*X*(1-Y)) i j ≠ 0 ↔ _
  rw [diag,mul_diagonal,diagonal_mul,mul_ne_zero_iff,mul_ne_zero_iff,
    mask _ _ ne,mask _ _ ne,s i j]
  have diff : σ b ≠ b := by intro h; exact ne (σ.injective (step.trans h.symm))
  grind

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! Stop with true, or send false and the next bit. Two allowed
digits with separating images suffice to read the tag in front of
an arbitrary tail of original letters. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

structure Digits (f : A → Op ι) (U : Set (List A)) where
  bit : Bool → List A
  len : ℕ
  size : ∀ b, (bit b).length = len
  good : ∀ b, bit b ∈ U
  apart : ∀ x y : List A, read f (bit false ++ x) ≠ read f (bit true ++ y)

variable {U : Set (List A)}

namespace Digits
variable (d : Digits f U)

theorem first (h : Lane f U) {i j : Bool} {x y : List A}
    (eq : read f (d.bit i ++ x) = read f (d.bit j ++ y)) :
    i = j ∧ read f x = read f y := by
  have one : i = j := by
    cases i <;> cases j
    · rfl
    · exact (d.apart _ _ eq).elim
    · exact (d.apart _ _ eq.symm).elim
    · rfl
  subst j
  rw [read_append,read_append] at eq
  exact ⟨rfl,Track.cancel (h.so (d.good i)) eq⟩

def encode : List Bool → List A
  | [] => d.bit true
  | b :: u => d.bit false ++ (d.bit b ++ encode u)

theorem length (w : List Bool) :
    (d.encode w).length = (2*w.length+1) * d.len := by
  induction w with
  | nil => simp [encode,d.size]
  | cons b w ih =>
    rw [encode,List.length_append,List.length_append,List.length_cons,ih,d.size,d.size]
    ring

theorem mem (h : Lane f U) (w : List Bool) : d.encode w ∈ U := by
  induction w with
  | nil => exact d.good _
  | cons b w ih => exact h.mul (d.good _) (h.mul (d.good _) ih)

theorem decode (h : Lane f U) {u v : List Bool} {x y : List A}
    (eq : read f (d.encode u ++ x) = read f (d.encode v ++ y)) :
    u = v ∧ read f x = read f y := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact ⟨rfl,(d.first h (i := true) (j := true) eq).2⟩
    | cons b w =>
      rw [encode,encode,List.append_assoc] at eq
      exact Bool.noConfusion (d.first h eq).1
  | cons a u ih =>
    cases v with
    | nil =>
      rw [encode,encode,List.append_assoc] at eq
      exact Bool.noConfusion (d.first h eq).1
    | cons b w =>
      simp only [encode,List.append_assoc] at eq
      obtain ⟨rfl,z⟩ := d.first h (d.first h eq).2
      obtain ⟨rfl,e⟩ := ih z
      exact ⟨rfl,e⟩

end Digits

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! At the signed cycle X and adjacent sign pair Y, the matrices
X^p (1-Y) X (1-Y) X^q run through nonzero multiples of all matrix
units. Their determinant gives one polynomial open condition. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

variable {R : Type*} [CommRing R]

def element (p q : ι → ℕ) (X Y : Matrix ι ι R) (i : ι × ι) :=
  X ^ p i.1 * (((1-Y) * X * (1-Y)) * X ^ q i.2)

def square (p q : ι → ℕ) (X Y : Matrix ι ι R) : Matrix (ι × ι) (ι × ι) R :=
  Matrix.of fun i j => element p q X Y i j.1 j.2

theorem unit_entry {X Y : Op ι} {σ : Equiv.Perm ι} {a b : ι}
    (s : sparse X σ)
    (hit : ∀ i j, ((1-Y)*X*(1-Y)) i j ≠ 0 ↔ i = a ∧ j = b)
    {p q : ι → ℕ} (left : ∀ i, (σ^p i) i = a) (right : ∀ j, (σ^q j) b = j)
    (i j : ι × ι) :
    square p q X Y i j ≠ 0 ↔ i = j := by
  let T := (1-Y)*X*(1-Y)
  have r (x y) : (T * X^q i.2) x y = T x b * (X^q i.2) b y := by
    rw [mul_apply,Finset.sum_eq_single b]
    · intro z _ ne
      have eq : T x z = 0 := by
        by_contra nz
        exact ne ((hit x z).mp nz).2
      rw [eq,zero_mul]
    simp
  change (X^p i.1 * (T * X^q i.2)) j.1 j.2 ≠ 0 ↔ _
  let τ := σ^p i.1
  rw [(s.pow _).mul,r,mul_ne_zero_iff,mul_ne_zero_iff,
    s.pow _ j.1 _,s.pow _ b j.2,right]
  have e : τ j.1 = a ↔ i.1 = j.1 := by
    rw [←left i.1]
    exact τ.injective.eq_iff.trans eq_comm
  rw [show T (τ j.1) b ≠ 0 ↔ τ j.1 = a ∧ b = b from hit _ _, e]
  simp [Prod.ext_iff]

theorem witness (ι : Type*) [Fintype ι] (dim : 3 ≤ Fintype.card ι) :
    ∃ (p q : ι → ℕ) (X Y : Op ι), SO X ∧ SO Y ∧ (square p q X Y).det ≠ 0 := by
  obtain ⟨σ,a,b,ne,ab,ba,onto⟩ := cycle ι dim
  obtain ⟨X,sx,hx⟩ := signed a σ
  let Y := diagonal (twoSigns a b)
  choose p hp using fun i => onto i a
  choose q hq using fun j => onto b j
  have entry' (i j) : square p q X Y i j ≠ 0 ↔ i = j :=
    unit_entry hx (isolate hx ne ab ba) hp hq i j
  refine ⟨p,q,X,Y,sx,twoSigns_so a b,?_⟩
  have diag : square p q X Y = diagonal (fun i => square p q X Y i i) := by
    ext i j
    by_cases eq : i = j
    · subst i; rw [diagonal_apply_eq]
    rw [diagonal_apply_ne _ eq]
    exact not_not.mp (fun h => eq ((entry' i j).mp h))
  rw [diag,det_diagonal,Finset.prod_ne_zero_iff]
  exact fun i _ => (entry' _ _).mpr rfl

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! The leading digit is free to choose for each target. The label
and level are encoded after it, allowing a designated pair to be
separated before any subsequent choice of suffix. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

variable {U : Set (List A)}

def LogCost (e : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, ∀ n, e n ≤ (Nat.log 2 (n+2)+1)*C

theorem LogCost.add {e : ℕ → ℕ} (h : LogCost e) (k : ℕ) :
    LogCost (fun n => e n + k) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C+k,fun n => ?_⟩
  rw [Nat.mul_add]
  exact Nat.add_le_add (hC n) (Nat.le_mul_of_pos_left _ (by omega))

structure Message (f : A → Op ι) {U : Set (List A)} (d : Digits f U)
    (mark : List A → Bool) where
  pre : List A → List A
  post : List A → List A
  extra : ℕ → ℕ
  bound : LogCost extra
  size : ∀ x, (d.bit (mark x) ++ (pre x ++ x ++ post x)).length = x.length + extra x.length
  inner : ∀ x, pre x ++ x ++ post x ∈ U
  separate : ∀ x y, ∀ u ∈ U, ∀ w ∈ U,
      read f (pre x ++ x ++ post x) * read f u =
      read f (pre y ++ y ++ post y) * read f w →
      x.length = y.length ∧ read f x = read f y

theorem Core.message (s : Core f) (d : Digits f s.U) (mark : List A → Bool) :
    Nonempty (Message f d mark) := by
  obtain ⟨b,e,len,agree⟩ := binary s.cost
  let pre (x : List A) := d.encode (b x) ++ s.left x
  let extra (n : ℕ) := d.len + (2*scale e n+1) * d.len + s.extra n
  have eq (x : List A) : pre x ++ x ++ s.right x =
      d.encode (b x) ++ (s.left x ++ x ++ s.right x) := by
    simp only [pre,List.append_assoc]
  refine ⟨⟨pre,s.right,extra,?_,?_,?_,?_⟩⟩
  · obtain ⟨C,hC⟩ := s.bound
    refine ⟨2*e*d.len+2*d.len+C,?_⟩
    intro n
    let m := Nat.log 2 (n+2)+1
    have p : 0 < m := Nat.succ_pos _
    change d.len+(2*(m*e)+1)*d.len+s.extra n ≤ m * _
    have c := Nat.le_mul_of_pos_left (2*d.len+C) p
    nlinarith only [hC n,c]
  · intro x
    rw [eq,List.length_append,List.length_append,d.size,d.length,len,s.length]
    unfold extra
    omega
  · intro x
    rw [eq]
    exact s.lane.mul (d.mem s.lane _) (s.good x)
  intro x y u hu w hw match'
  rw [eq,eq,←read_append,←read_append,List.append_assoc (d.encode (b x)),
    List.append_assoc (d.encode (b y))] at match'
  obtain ⟨same,tail⟩ := d.decode s.lane match'
  rw [read_append f _ u,read_append f _ w] at tail
  exact s.separate x y (agree x y same).2 u hu w hw tail

namespace Message
variable {d : Digits f U} {mark : List A → Bool} (m : Message f d mark)

def code (x : List A) : List A := d.bit (mark x) ++ (m.pre x ++ x ++ m.post x)

theorem good (lane : Lane f U) (x) : m.code x ∈ U :=
  lane.mul (d.good _) (m.inner x)

theorem unique (lane : Lane f U) {x y u w : List A} (hu : u ∈ U) (hw : w ∈ U)
    (match' : read f (m.code x ++ u) = read f (m.code y ++ w)) :
    x.length = y.length ∧ read f x = read f y := by
  rw [code,code,List.append_assoc _ _ u,List.append_assoc _ _ w] at match'
  have eq := (d.first lane match').2
  rw [read_append f _ u,read_append f _ w] at eq
  exact m.separate x y _ hu _ hw eq
end Message

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! The finite polynomial test forces every nonzero vector to be
cyclic for the two positive matrices, including the vacuum product. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

def pair (X Y : Op ι) (b : Bool) := if b then Y else X

def orbitAlgebra (X Y : Op ι) := Submodule.span ℂ (Set.range (read (pair X Y)))

def Full (X Y : Op ι) := ∀ T : Op ι, T ∈ orbitAlgebra X Y

variable {X Y B C : Op ι}

theorem algebra_mul (h : B ∈ orbitAlgebra X Y) (g : C ∈ orbitAlgebra X Y) :
    B*C ∈ orbitAlgebra X Y := by
  unfold orbitAlgebra at h g ⊢
  have yes := Submodule.mul_mem_mul h g
  rw [Submodule.span_mul_span] at yes
  refine Submodule.span_mono ?_ yes
  rintro _ ⟨_,⟨v,rfl⟩,_,⟨w,rfl⟩,rfl⟩
  exact ⟨v++w,read_append _ _ _⟩

theorem in_algebra (p q : ι → ℕ) (X Y : Op ι) (i : ι × ι) :
    element p q X Y i ∈ orbitAlgebra X Y := by
  have one : (1 : Op ι) ∈ orbitAlgebra X Y := Submodule.subset_span ⟨[],rfl⟩
  have x : X ∈ orbitAlgebra X Y := by
    apply Submodule.subset_span
    exact ⟨[false],by rw [read_cons,read_nil,mul_one]; rfl⟩
  have y : Y ∈ orbitAlgebra X Y := by
    apply Submodule.subset_span
    exact ⟨[true],by rw [read_cons,read_nil,mul_one]; rfl⟩
  have l := (orbitAlgebra X Y).sub_mem one y
  have xp (n : ℕ) : X^n ∈ orbitAlgebra X Y := by
    induction n with
    | zero => rw [pow_zero]; exact one
    | succ n ih => rw [pow_succ]; exact algebra_mul ih x
  exact algebra_mul (xp _) (algebra_mul (algebra_mul (algebra_mul l x) l) (xp _))

theorem full {p q : ι → ℕ} (h : (square p q X Y).det ≠ 0) : Full X Y := by
  let flatten : Op ι →ₗ[ℂ] (ι × ι → ℂ) :=
    { toFun := fun M j => M j.1 j.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have lin : LinearIndependent ℂ (element p q X Y) :=
    LinearIndependent.of_comp flatten (Matrix.linearIndependent_rows_of_det_ne_zero h)
  have top := lin.span_eq_top_of_card_eq_finrank'
    (by simp [Module.finrank_matrix])
  have sub : Submodule.span ℂ (Set.range (element p q X Y)) ≤ orbitAlgebra X Y := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact in_algebra _ _ _ _ _
  rw [top] at sub
  exact fun T => sub Submodule.mem_top

theorem Full.orbit (h : Full X Y) {u : Col ι} (hu : u ≠ 0) (x : Col ι) :
    x ∈ Submodule.span ℂ (Set.range (fun w => read (pair X Y) w *ᵥ u)) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  change u i ≠ 0 at hi
  let T := Matrix.of fun j k => if k = i then x j / u i else 0
  have eq : T *ᵥ u = x := by
    funext j
    simp [T,mulVec,dotProduct,ite_mul,hi]
  have span (M : Op ι) (hm : M ∈ orbitAlgebra X Y) :
      M *ᵥ u ∈ Submodule.span ℂ (Set.range (fun w => read (pair X Y) w *ᵥ u)) := by
    unfold orbitAlgebra at hm
    induction hm using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨w,rfl⟩ := ha
      exact Submodule.subset_span ⟨w,rfl⟩
    | zero => rw [zero_mulVec]; exact Submodule.zero_mem _
    | add a b _ _ s t => rw [add_mulVec]; exact Submodule.add_mem _ s t
    | smul c a _ s => rw [smul_mulVec]; exact Submodule.smul_mem _ c s
  exact eq ▸ span T (h T)

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! A symbol is indexed by its length and matrix, with any one
spelling chosen once. Equal matrices at distinct lengths remain
distinct symbols. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

@[ext]
structure Symbol (f : A → Op ι) where
  level : ℕ
  value : Op ι
  positive : 0 < level
  present : ∃ w, w.length = level ∧ read f w = value

namespace Symbol
variable (i : Symbol f)

def spell := i.present.choose

theorem size : i.spell.length = i.level := i.present.choose_spec.1

theorem reads : read f i.spell = i.value := i.present.choose_spec.2

theorem distinguish {x y : Symbol f} (h : x.spell.length = y.spell.length)
    (e : read f x.spell = read f y.spell) : x = y :=
  Symbol.ext (x.size.symm.trans (h.trans y.size)) (x.reads.symm.trans (e.trans y.reads))

def canonical (f : A → Op ι) (a : A) (n : ℕ) (hn : 0 < n) : Symbol f :=
  ⟨n,read f (List.replicate n a),hn,_,List.length_replicate,rfl⟩

def mark (f : A → Op ι) (a : A) (w : List A) : Bool :=
  if read f w = read f (List.replicate w.length a) then false else true

theorem mark_false (a : A) : mark f a i.spell = false ↔ i = canonical f a i.level i.positive := by
  rw [mark,i.reads,i.size]
  constructor
  · intro eq
    split at eq
    · exact Symbol.ext rfl (by assumption)
    contradiction
  intro eq
  exact if_pos (congrArg Symbol.value eq)

theorem designated (f : A → Op ι) (a : A) (n : ℕ)
    (two : ∃ i j : Symbol f, i.level = n ∧ j.level = n ∧ i ≠ j) :
    ∃ i j : Symbol f, i.level = n ∧ j.level = n ∧
      mark f a i.spell = false ∧ mark f a j.spell = true := by
  obtain ⟨i,j,hi,hj,ne⟩ := two
  have hn : 0 < n := hi ▸ i.positive
  let r := canonical f a n hn
  have choose : ∃ x : Symbol f, x.level = n ∧ x ≠ r := by
    by_cases e : i = r
    · exact ⟨j,hj,fun h => ne (e.trans h.symm)⟩
    exact ⟨i,hi,e⟩
  obtain ⟨x,hx,diff⟩ := choose
  refine ⟨r,x,rfl,hx,(r.mark_false a).2 rfl,?_⟩
  apply Bool.eq_true_of_not_eq_false
  intro e
  apply diff
  have ex := (x.mark_false a).mp e
  exact ex.trans (by unfold r; congr)

end Symbol

variable {U : Set (List A)} {d : Digits f U} {mark : List A → Bool}

theorem Digits.no_identity (d : Digits f U) (i : Bool) (w : List A) :
    read f (d.bit i ++ w) ≠ 1 := by
  intro e
  have h : read f (d.bit i ++ (w ++ d.bit (!i))) = read f (d.bit (!i) ++ []) := by
    rw [←List.append_assoc,read_append _ _ (d.bit (!i)),e,one_mul,List.append_nil]
  cases i
  · exact d.apart _ _ h
  exact d.apart _ _ h.symm

namespace Message

variable (m : Message f d mark) (tail : Symbol f → List A)

def send (x : Symbol f) := m.code x.spell ++ tail x

def stream : List (Symbol f) → List A
  | [] => []
  | i :: w => m.send tail i ++ stream w

theorem stream_mem (lane : Lane f U) (h : ∀ i, tail i ∈ U) (w : List (Symbol f)) :
    m.stream tail w ∈ U := by
  induction w with
  | nil => exact lane.one
  | cons i w ih => exact lane.mul (lane.mul (m.good lane _) (h i)) ih

theorem nonempty (i : Symbol f) (w : List (Symbol f)) :
    read f (m.stream tail (i::w)) ≠ 1 := by
  rw [stream,send,code,List.append_assoc,List.append_assoc]
  exact d.no_identity _ _

theorem free (lane : Lane f U) (h : ∀ i, tail i ∈ U) :
    Function.Injective (fun w => read f (m.stream tail w)) := by
  intro u v
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact fun _ => rfl
    | cons j v => exact fun eq => (m.nonempty tail j v eq.symm).elim
  | cons i u ih =>
    cases v with
    | nil => exact fun eq => (m.nonempty tail i u eq).elim
    | cons j v =>
      intro eq
      change read f (m.send tail i ++ _) = read f (m.send tail j ++ _) at eq
      have q := eq
      rw [send,send,List.append_assoc (m.code i.spell),
        List.append_assoc (m.code j.spell)] at q
      obtain ⟨len,hit⟩ := m.unique lane
        (lane.mul (h i) (m.stream_mem tail lane h u))
        (lane.mul (h j) (m.stream_mem tail lane h v)) q
      have same := Symbol.distinguish len hit
      subst j
      rw [read_append,read_append] at eq
      exact congrArg (List.cons i) (ih (Track.cancel
        (lane.so (lane.mul (m.good lane _) (h i))) eq))

end Message

end CutOverlaps.PlaceSelect.Flags.Code
end
