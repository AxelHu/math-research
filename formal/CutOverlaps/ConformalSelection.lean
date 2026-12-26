import CutOverlaps.ConformalBlocks
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.List

/-! Pulling polynomial tests back through two fixed words preserves the degree bound. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

open MvPolynomial

abbrev Test (ι : Type*) := MvPolynomial (ι × ι) ℂ

theorem subst_degree {σ : Type*} (p : MvPolynomial σ ℂ)
    (g : σ → MvPolynomial σ ℂ) (h : ∀ i, (g i).totalDegree ≤ 1) :
    (eval₂ C g p).totalDegree ≤ p.totalDegree := by
  change ((eval₂Hom C g) p).totalDegree ≤ _
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun i hi => ?_
  rw [coe_eval₂Hom, eval₂_monomial]
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add]
  refine le_trans ?_ (le_totalDegree hi)
  refine (totalDegree_finset_prod i.support _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (i j) (h j))

def sandwich (D E : Op ι) (ij : ι × ι) : Test ι :=
  ∑ a, ∑ b, C (D ij.1 a) * X (a,b) * C (E b ij.2)

theorem sandwich_degree (D E : Op ι) (ij : ι × ι) :
    (sandwich D E ij).totalDegree ≤ 1 := by
  refine totalDegree_finsetSum_le fun a _ => totalDegree_finsetSum_le fun b _ => ?_
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, add_zero]
  exact (totalDegree_mul ..).trans (by simp)

theorem sandwich_eval (D E B : Op ι) (p : Test ι) :
    evalP (eval₂ C (sandwich D E) p) B = evalP p (D * B * E) := by
  unfold evalP
  rw [← eval_assoc]
  congr 2
  funext ij
  simp only [Function.comp_apply, sandwich, map_sum, map_mul, eval_C, eval_X,
    Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem pullback (D E : Op ι) (hd : SO D) (he : SO E) (p : Test ι)
    (h : ∃ M : Op ι, SO M ∧ evalP p M ≠ 0) :
    ∃ M : Op ι, SO M ∧ evalP (eval₂ C (sandwich D E) p) M ≠ 0 := by
  obtain ⟨M,hm,hp⟩ := h
  refine ⟨Dᵀ * M * Eᵀ, (hd.tr.mul hm).mul he.tr, ?_⟩
  rw [sandwich_eval, ← Matrix.mul_assoc D, ← Matrix.mul_assoc D,
    hd.right, one_mul, Matrix.mul_assoc, he.1, mul_one]
  exact hp

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! Allowed words are closed under concatenation. A finite, equal-overhead
cover preserves polynomial escape at every sufficiently large even length. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

def Rich (f : A → Op ι) (U : Set (List A)) : Prop :=
  ∀ t r : ℕ, ∃ N : ℕ, ∀ n ≥ N, 2 ∣ n →
    ∀ p : Fin r → Test ι,
      (∀ j, (p j).totalDegree ≤ t) →
      (∀ j, ∃ M : Op ι, SO M ∧ evalP (p j) M ≠ 0) →
      ∃ w ∈ U, w.length = n ∧ ∀ j, evalP (p j) (read f w) ≠ 0

structure Lane (f : A → Op ι) (U : Set (List A)) : Prop where
  one : [] ∈ U
  mul : ∀ {x y}, x ∈ U → y ∈ U → x ++ y ∈ U
  so : ∀ {x}, x ∈ U → SO (read f x)
  even : ∀ {x}, x ∈ U → 2 ∣ x.length
  rich : Rich f U

def initial (f : A → Op ι) : Set (List A) := {x | SO (read f x) ∧ 2 ∣ x.length}

theorem start (h : Dense f 2) : Lane f (initial f) := by
  refine ⟨⟨SO.one,dvd_zero _⟩,?_,fun e => e.1,fun e => e.2,?_⟩
  · rintro u w ⟨hu,eu⟩ ⟨hw,ew⟩
    exact ⟨by rw [read_append]; exact hu.mul hw, by rw [List.length_append]; exact dvd_add eu ew⟩
  intro t r
  obtain ⟨N,hN⟩ := h t r
  refine ⟨N, fun n hn en p hp ne => ?_⟩
  obtain ⟨w,len,so,ok⟩ := hN n hn en p hp ne
  exact ⟨w,⟨so,len.symm ▸ en⟩,len,ok⟩

variable {U V : Set (List A)}

theorem Lane.lengths (h : Lane f U) :
    ∃ N : ℕ, ∀ n ≥ N, 2 ∣ n → ∃ w ∈ U, w.length = n := by
  obtain ⟨N,hN⟩ := h.rich 0 0
  refine ⟨N,fun n hn even => ?_⟩
  obtain ⟨w,hw,hl,_⟩ := hN n hn even (fun _ => 0) (by rintro ⟨_,_⟩; omega)
    (by rintro ⟨_,_⟩; omega)
  exact ⟨w,hw,hl⟩

theorem Lane.cover (h : Lane f U) {J : Type*} [Finite J] {d : ℕ}
    (hd : 2 ∣ d) (D E : J → List A)
    (ld : ∀ i, (D i).length + (E i).length = d)
    (left : ∀ i, D i ∈ U) (right : ∀ i, E i ∈ U)
    (all : ∀ w ∈ U, ∃ i, D i ++ w ++ E i ∈ V) :
    Rich f V := by
  letI := Fintype.ofFinite J
  intro t r
  let e := Fintype.equivFin (Fin r × J)
  obtain ⟨N,hN⟩ := h.rich t (Fintype.card (Fin r × J))
  refine ⟨N+d,?_⟩
  intro n hn en p hp ne
  let g (i : J) := sandwich (read f (D i)) (read f (E i))
  let q (j : Fin r × J) := MvPolynomial.eval₂ MvPolynomial.C (g j.2) (p j.1)
  have bd (j : Fin r × J) : (q j).totalDegree ≤ t :=
    (subst_degree _ _ (sandwich_degree _ _)).trans (hp j.1)
  have nz (j : Fin r × J) : ∃ M : Op ι, SO M ∧ evalP (q j) M ≠ 0 :=
    pullback _ _ (h.so (left j.2)) (h.so (right j.2)) _ (ne j.1)
  obtain ⟨w,hw,len,ok⟩ := hN (n-d) (by omega) (Nat.dvd_sub en hd)
    (q ∘ e.symm) (fun j => bd _) (fun j => nz _)
  obtain ⟨i,hit⟩ := all w hw
  refine ⟨_,hit,?_,fun j => ?_⟩
  · rw [List.length_append,List.length_append]
    have := ld i
    omega
  have m := ok (e (j,i))
  rw [Function.comp_apply,Equiv.symm_apply_apply] at m
  unfold q g at m
  rw [read_append,read_append]
  rw [sandwich_eval] at m
  exact m

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! Linear tests on compressed alternating powers have bounded polynomial
degree uniformly over all choices of the functional and projection. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

open MvPolynomial Blocks

def wedgePoly (I J : Row ι k) : Test ι :=
  C ((k.factorial : ℂ)⁻¹) *
    (Matrix.of fun i j => X (I i,J j) : Matrix (Fin k) (Fin k) (Test ι)).det

omit [Fintype ι] in
theorem wedgePoly_eval (I J : Row ι k) (B : Op ι) :
    evalP (wedgePoly I J) B = wedge B k I J := by
  unfold wedgePoly evalP
  rw [map_mul,eval_C,RingHom.map_det]
  rw [wedge,Matrix.smul_apply,smul_eq_mul,table_apply,minor]
  congr 2
  ext i j
  exact eval_X _

def budget (ι : Type*) [Fintype ι] (k : ℕ) : ℕ :=
  Finset.univ.sup fun I : Row ι k =>
    Finset.univ.sup fun J : Row ι k => (wedgePoly I J).totalDegree

def probe (P : Op (Row ι k)) (L : Op (Row ι k) →ₗ[ℂ] ℂ) : Test ι :=
  ∑ I, ∑ J, C (L (Matrix.single I J 1 * P)) * wedgePoly I J

theorem probe_degree (P : Op (Row ι k)) (L : Op (Row ι k) →ₗ[ℂ] ℂ) :
    (probe P L).totalDegree ≤ budget ι k := by
  refine totalDegree_finsetSum_le fun I _ => totalDegree_finsetSum_le fun J _ => ?_
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,zero_add]
  exact (Finset.le_sup (f := fun j => (wedgePoly I j).totalDegree)
    (Finset.mem_univ J)).trans (Finset.le_sup (f := fun i : Row ι k =>
      Finset.univ.sup fun j : Row ι k => (wedgePoly i j).totalDegree) (Finset.mem_univ I))

theorem probe_eval (P : Op (Row ι k)) (L : Op (Row ι k) →ₗ[ℂ] ℂ) (B : Op ι) :
    evalP (probe P L) B = L (rep P B) := by
  have expand : rep P B =
      ∑ I, ∑ J, (wedge B k I J) • (Matrix.single I J (1 : ℂ) * P) := by
    unfold rep
    conv_lhs => rw [matrix_eq_sum_single (wedge B k)]
    simp only [Finset.sum_mul,← Matrix.smul_mul,Matrix.smul_single,smul_eq_mul,mul_one]
  rw [expand]
  unfold probe evalP
  simp only [map_sum, map_mul, eval_C, map_smul,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  exact congrArg (fun t => t * L (Matrix.single i j 1 * P)) (wedgePoly_eval i j B)

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! At each round write all accumulated left and right bridges explicitly.
Their lengths are fixed, so equality of the two final bridges recovers
every previous cut, without storing a list of intermediate labels. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

abbrev Input (f : A → Op ι) := ↥(initial f)

def body (f : A → Op ι) (x : Input f) : Op ι := read f x.val

theorem body_so (x : Input f) : SO (body f x) := x.property.1

structure Track (f : A → Op ι) where
  U : Set (List A)
  lane : Lane f U
  l : ℕ
  r : ℕ
  D : Input f → List A
  E : Input f → List A
  ld : ∀ x, (D x).length = l
  le : ∀ x, (E x).length = r
  left : ∀ x, D x ∈ initial f
  right : ∀ x, E x ∈ initial f
  member : ∀ x, D x ++ x.val ++ E x ∈ U

namespace Track

def first (h : Dense f 2) : Track f where
  U := initial f
  lane := start h
  l := 0
  r := 0
  D := fun _ => []
  E := fun _ => []
  ld := fun _ => rfl
  le := fun _ => rfl
  left := fun _ => (start h).one
  right := fun _ => (start h).one
  member := fun x => by simp [x.property]

variable (s : Track f)

def word (x : Input f) : List A := s.D x ++ x.val ++ s.E x

def mat (x : Input f) : Op ι := read f (s.word x)

theorem good (x : Input f) : s.word x ∈ s.U := s.member x

theorem so (x : Input f) : SO (s.mat x) := s.lane.so (s.good x)

theorem factor (x : Input f) :
    s.mat x = read f (s.D x) * body f x * read f (s.E x) := by
  rw [mat,word,read_append,read_append,body]

theorem length (x : Input f) : (s.word x).length = s.l + x.val.length + s.r := by
  rw [word,List.length_append,List.length_append,s.ld,s.le]

def Meet (x y : Input f) : Prop :=
  s.D x = s.D y ∧ s.E x = s.E y ∧
    ∃ w ∈ s.U, ∃ w' ∈ s.U, s.mat x * read f w = s.mat y * read f w'

def Refines (t : Track f) : Prop :=
  ∀ x y : Input f, s.Meet x y → t.Meet x y

theorem refl : s.Refines s := fun _ _ h => h

theorem Refines.trans {a b c : Track f} (h : a.Refines b) (g : b.Refines c) :
    a.Refines c := fun x y e => g x y (h x y e)

theorem cancel {D X Y : Op ι} (sd : SO D) (eq : D * X = D * Y) : X = Y := by
  have h := congrArg (fun Z => Dᵀ * Z) eq
  simpa only [← Matrix.mul_assoc,sd.1,one_mul] using h

theorem strips {x y : Input f} (h : s.Meet x y) :
    ∃ w ∈ s.U, ∃ w' ∈ s.U,
      body f x * (read f (s.E x) * read f w) =
      body f y * (read f (s.E y) * read f w') := by
  obtain ⟨same,_,u,hu,v,hv,e⟩ := h
  refine ⟨u,hu,v,hv,cancel (s.left x).1 ?_⟩
  rw [s.factor,s.factor,← same] at e
  simpa only [Matrix.mul_assoc] using e
end Track

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! Irreducibility supplies a full matrix corner already among allowed
words of any sufficiently large even length. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

open Blocks

variable {U : Set (List A)} {P : Op (Row ι k)}

def Family (f : A → Op ι) (U : Set (List A)) (P : Op (Row ι k)) (n : ℕ) :
    Set (Op (Row ι k)) :=
  {M | ∃ w ∈ U, w.length = n ∧ rep P (read f w) = M}

def Spans {I : Type*} [Fintype I] (P : Op I) (S : Set (Op I)) : Prop :=
  ∀ T : Op I, P * T * P ∈ Submodule.span ℂ S

theorem detects (piece : Piece P) {L : Op (Row ι k) →ₗ[ℂ] ℂ}
    {T : Op (Row ι k)} (ne : L (P * T * P) ≠ 0) :
    ∃ M, SO M ∧ evalP (probe P L) M ≠ 0 := by
  by_contra! h
  obtain ⟨a,ha,e⟩ := piece.basis T
  apply ne
  rw [e]
  clear e
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨M,ok,rfl⟩ := hx
    exact (probe_eval P L M).symm.trans (h M ok)
  | zero => rw [zero_mul,map_zero]
  | add x y _ _ hx hy => rw [add_mul,map_add,hx,hy,zero_add]
  | smul c x _ hx => rw [Matrix.smul_mul,map_smul,hx,smul_zero]

theorem Lane.spans (h : Lane f U) (piece : Piece P) :
    ∃ N : ℕ, ∀ n ≥ N, 2 ∣ n → Spans P (Family f U P n) := by
  obtain ⟨N,hN⟩ := h.rich (budget ι k) 1
  refine ⟨N,fun n hn en T => ?_⟩
  by_contra miss
  obtain ⟨L,ne,vanish⟩ := Submodule.exists_le_ker_of_notMem miss
  obtain ⟨w,hw,len,ok⟩ := hN n hn en (fun _ => probe P L)
    (fun _ => probe_degree _ _) (fun _ => detects piece ne)
  apply ok 0
  rw [probe_eval]
  exact vanish (Submodule.subset_span (show rep P (read f w) ∈ Family f U P n from
    ⟨w,hw,len,rfl⟩))

theorem Lane.finite_span [Finite A] (h : Lane f U) (piece : Piece P) :
    ∃ (n : ℕ) (S : Finset (Op (Row ι k))), S.Nonempty ∧
      Spans P (↑S : Set _) ∧ ∀ M ∈ S, ∃ w ∈ U, w.length = n ∧ rep P (read f w) = M := by
  obtain ⟨N,hN⟩ := h.spans piece
  obtain ⟨M,hM⟩ := h.lengths
  let n := 2 * (N+M)
  obtain ⟨u,hu,len⟩ := hM n (by unfold n; omega) (dvd_mul_right _ _)
  have fin : (Family f U P n).Finite := by
    refine ((List.finite_length_eq A n).image (fun w => rep P (read f w))).subset ?_
    rintro _ ⟨w,_,eq,rfl⟩
    exact ⟨w,eq,rfl⟩
  refine ⟨n,fin.toFinset,⟨_,fin.mem_toFinset.mpr ⟨u,hu,len,rfl⟩⟩,?_,
    fun X hx => fin.mem_toFinset.mp hx⟩
  rw [fin.coe_toFinset]
  exact hN n (by unfold n; omega) (dvd_mul_right _ _)

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! Extending a track preserves all older tests. The new right bridge
is absorbed into the old suffix. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

theorem Lane.in_initial {U : Set (List A)} (h : Lane f U) : U ⊆ initial f :=
  fun _ hx => ⟨h.so hx,h.even hx⟩

theorem Lane.extend [Finite A] {U V : Set (List A)} (h : Lane f U)
    {l r : ℕ} (sub : V ⊆ U) (one : [] ∈ V)
    (mul : ∀ {x y}, x ∈ V → y ∈ V → x ++ y ∈ V)
    (all : ∀ w ∈ U, ∃ d ∈ U, ∃ e ∈ U, d.length = l ∧ e.length = r ∧ d ++ w ++ e ∈ V) :
    Lane f V := by
  refine ⟨one,mul,fun hx => h.so (sub hx),fun hx => h.even (sub hx),?_⟩
  let L := {d ∈ U | d.length = l}
  let R := {e ∈ U | e.length = r}
  have fl : L.Finite := (List.finite_length_eq A l).subset (fun _ hx => hx.2)
  have fr : R.Finite := (List.finite_length_eq A r).subset (fun _ hx => hx.2)
  letI := fl.fintype
  letI := fr.fintype
  obtain ⟨x,hx,y,hy,lx,ly,_⟩ := all [] h.one
  have even : 2 ∣ l+r := by rw [← lx,← ly]; exact dvd_add (h.even hx) (h.even hy)
  refine h.cover even (fun j : L × R => j.1.val) (fun j => j.2.val)
    (fun j => congrArg₂ (· + ·) j.1.property.2 j.2.property.2)
    (fun j => j.1.property.1) (fun j => j.2.property.1) ?_
  intro w hw
  obtain ⟨d,hd,e,he,len,eq,ok⟩ := all w hw
  exact ⟨(⟨d,hd,len⟩,⟨e,he,eq⟩),ok⟩

namespace Track

variable (s : Track f)

theorem next {V : Set (List A)} (sub : V ⊆ s.U) (lane : Lane f V)
    (F : Input f → List A → Prop) {l r : ℕ}
    (all : ∀ x, ∃ d ∈ s.U, ∃ e ∈ s.U, d.length = l ∧ e.length = r ∧
      d ++ s.word x ++ e ∈ V ∧ F x e) :
    ∃ t : Track f, t.Refines s ∧ ∀ x y, t.Meet x y →
      ∃ e, F x e ∧ F y e ∧ ∃ w ∈ V, ∃ w' ∈ V,
      s.mat x * (read f e * read f w) = s.mat y * (read f e * read f w') := by
  choose d hd e he len eq ok hit using all
  have ds (x) : d x ++ s.D x ∈ initial f := by
    refine ⟨?_,?_⟩
    · rw [read_append]; exact (s.lane.so (hd x)).mul (s.left x).1
    rw [List.length_append]
    exact dvd_add (s.lane.even (hd x)) (s.left x).2
  have es (x) : s.E x ++ e x ∈ initial f := by
    refine ⟨?_,?_⟩
    · rw [read_append]; exact (s.right x).1.mul (s.lane.so (he x))
    rw [List.length_append]
    exact dvd_add (s.right x).2 (s.lane.even (he x))
  let t : Track f :=
    { U := V
      lane := lane
      l := l+s.l
      r := s.r+r
      D := fun x => d x ++ s.D x
      E := fun x => s.E x ++ e x
      ld := fun x => by rw [List.length_append,len,s.ld]
      le := fun x => by rw [List.length_append,s.le,eq]
      left := ds
      right := es
      member := fun x => by simpa only [word,List.append_assoc] using ok x }
  have factor (x) : t.mat x = read f (d x) * s.mat x * read f (e x) := by
    rw [t.factor,s.factor]
    change read f (d x ++ s.D x) * _ * read f (s.E x ++ e x) = _
    rw [read_append,read_append]
    simp only [Matrix.mul_assoc]
  have peel (x y) (h : t.Meet x y) :
      s.D x = s.D y ∧ s.E x = s.E y ∧ e x = e y ∧
      ∃ w ∈ V, ∃ w' ∈ V, s.mat x * (read f (e x) * read f w) =
        s.mat y * (read f (e y) * read f w') := by
    obtain ⟨left,right,u,hu,v,hv,p⟩ := h
    obtain ⟨dl,ol⟩ := List.append_inj left ((len x).trans (len y).symm)
    obtain ⟨or',er⟩ := List.append_inj right ((s.le x).trans (s.le y).symm)
    refine ⟨ol,or',er,u,hu,v,hv,cancel (s.lane.so (hd x)) ?_⟩
    rw [factor,factor,←dl] at p
    simpa only [Matrix.mul_assoc] using p
  refine ⟨t,?_,?_⟩
  · intro x y h
    obtain ⟨ol,or',_,u,hu,v,hv,p⟩ := peel x y h
    refine ⟨ol,or',_,s.lane.mul (he x) (sub hu),_,s.lane.mul (he y) (sub hv),?_⟩
    rw [read_append,read_append]
    exact p
  intro x y h
  obtain ⟨_,_,er,u,hu,v,hv,p⟩ := peel x y h
  rw [←er] at p
  exact ⟨e x,hit x,er.symm ▸ hit y,u,hu,v,hv,p⟩

end Track

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! A label has polynomial cost as a function of the input length.
Pairing retains that growth, even when a later test depends on earlier bounds. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

variable {T B : Type*} {len c d : T → ℕ}

def Cheap (len c : T → ℕ) : Prop := ∃ e : ℕ, ∀ x, c x < (len x + 2)^e

theorem Cheap.none (len : T → ℕ) : Cheap len (fun _ => 0) :=
  ⟨0,fun x => by simp⟩

theorem Cheap.finite [Finite B] (len : T → ℕ) (g : T → B) :
    ∃ c : T → ℕ, Cheap len c ∧ ∀ x y, c x = c y → g x = g y := by
  letI := Fintype.ofFinite B
  let e := Fintype.equivFin B
  refine ⟨fun x => (e (g x)).val,⟨Fintype.card B,fun x => ?_⟩,?_⟩
  · exact (e (g x)).isLt.trans ((Nat.lt_two_pow_self (n := Fintype.card B)).trans_le
      (Nat.pow_le_pow_left (by omega) _))
  exact fun x y h => e.injective (Fin.ext h)

theorem Cheap.pair (h : Cheap len c) (g : Cheap len d) :
    Cheap len (fun x => Nat.pair (c x) (d x)) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  refine ⟨max a b * 2,fun x => ?_⟩
  rw [pow_mul]
  refine (Nat.pair_lt_max_add_one_sq _ _).trans_le (Nat.pow_le_pow_left ?_ 2)
  have p : len x + 2 > 0 := by omega
  exact Nat.succ_le_of_lt (max_lt ((ha x).trans_le
    (Nat.pow_le_pow_right p (le_max_left a b))) ((hb x).trans_le
    (Nat.pow_le_pow_right p (le_max_right a b))))

def sizeOfWord (x : Input f) : ℕ := x.val.length

def Secures (f : A → Op ι) (Q : Op ι → Op ι → ℝ → Prop) : Prop :=
  ∀ s : Track f, ∃ (t : Track f) (c : Input f → ℕ) (J : ℝ),
    t.Refines s ∧ Cheap sizeOfWord c ∧ 0 < J ∧
      ∀ x y, c x = c y → t.Meet x y → Q (body f x) (body f y) J

def Increasing (Q : Op ι → Op ι → ℝ → Prop) : Prop :=
  ∀ B C J K, J ≤ K → Q B C J → Q B C K

theorem combine {I : Type*} (L : Finset I) (Q : I → Op ι → Op ι → ℝ → Prop)
    (rise : ∀ i ∈ L, Increasing (Q i)) (go : ∀ i ∈ L, Secures f (Q i)) :
    Secures f (fun B C J => ∀ i ∈ L, Q i B C J) := by
  induction L using Finset.induction_on with
  | empty =>
    exact fun s => ⟨s,fun _ => 0,1,s.refl,Cheap.none _,zero_lt_one,by simp⟩
  | @insert i L ih h =>
    have ri := rise i (Finset.mem_insert_self ..)
    have rl := fun j hj => rise j (Finset.mem_insert_of_mem hj)
    have gi := go i (Finset.mem_insert_self ..)
    have gl := fun j hj => go j (Finset.mem_insert_of_mem hj)
    intro s
    obtain ⟨t,c,K,ts,cc,pk,run⟩ := gi s
    obtain ⟨u,d,J,ut,dd,pj,rest⟩ := h rl gl t
    refine ⟨u,_,max K J,ut.trans ts,cc.pair dd,pk.trans_le (le_max_left _ _),?_⟩
    intro x y eq meet
    obtain ⟨a,b⟩ := Nat.pair_eq_pair.mp eq
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ri _ _ _ _ (le_max_left _ _) (run x y a (ut x y meet))
    exact rl j hj _ _ _ _ (le_max_right _ _) (rest x y b meet j hj)

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! Quantitative bridges over arbitrary absolute values. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

variable {P X : Op ι} {S : Finset (Op ι)} {v : Place} {K : ℝ}

theorem span_estimate (v : Place) {X : Op ι} (h : X ∈ Submodule.span ℂ (↑S : Set _)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ r u : Col ι, ∀ t : ℝ, 0 ≤ t →
      (∀ B ∈ S, v (r ⬝ᵥ B *ᵥ u) ≤ t) → v (r ⬝ᵥ X *ᵥ u) ≤ c*t := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    exact ⟨1,zero_le_one,fun r u t _ hit => by rw [one_mul]; exact hit x hx⟩
  | zero =>
    exact ⟨0,le_rfl,fun r u t _ _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c,hc,left⟩ := hx
    obtain ⟨d,hd,right⟩ := hy
    refine ⟨c+d,add_nonneg hc hd,fun r u t ht hit => ?_⟩
    rw [add_mul,Matrix.add_mulVec,dotProduct_add]
    exact (v.add_le _ _).trans (add_le_add (left r u t ht hit) (right r u t ht hit))
  | smul a x _ hx =>
    obtain ⟨c,hc,he⟩ := hx
    refine ⟨v a*c,mul_nonneg (v.nonneg a) hc,fun r u t ht hit => ?_⟩
    rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,map_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (he r u t ht hit) (v.nonneg a)

variable [Nonempty ι]

def Bridges (v : Place) (P : Op ι) (S : Finset (Op ι)) (K : ℝ) : Prop :=
  ∀ r u : Col ι, r ᵥ* P = r → P *ᵥ u = u →
    ∃ B ∈ S, height v r * height v u ≤ K * v (r ⬝ᵥ B *ᵥ u)

theorem bridges (v : Place) (yes : S.Nonempty) (full : Spans P (↑S : Set _)) :
    ∃ K : ℝ, 0 < K ∧ Bridges v P S K := by
  choose c pos use using fun j : ι × ι =>
    span_estimate v (S := S) (full (Matrix.single j.1 j.2 1))
  obtain ⟨l,_,best⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
  refine ⟨c l + 1,add_pos_of_nonneg_of_pos (pos _) one_pos,fun r u hr hu => ?_⟩
  obtain ⟨B,hb,hit⟩ := Finset.exists_max_image S (fun T => v (r ⬝ᵥ T *ᵥ u)) yes
  refine ⟨B,hb,?_⟩
  obtain ⟨i,hi⟩ := height_eq v r
  obtain ⟨j,hj⟩ := height_eq v u
  have h := use (i,j) r u _ (v.nonneg _) hit
  have eq : (Matrix.single i j 1 : Op ι) *ᵥ u = Pi.single i (u j) := by
    rw [Matrix.single_mulVec,one_mul]
    rfl
  change v (r ⬝ᵥ (P * Matrix.single i j 1 * P) *ᵥ u) ≤ _ at h
  rw [← Matrix.mulVec_mulVec,hu,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec _ P,
    hr,eq,dotProduct_single,map_mul] at h
  rw [hi,hj]
  exact h.trans (mul_le_mul_of_nonneg_right
    ((best _ (Finset.mem_univ _)).trans (le_add_of_nonneg_right zero_le_one)) (v.nonneg _))

theorem Bridges.pair (h : Bridges v P S K) (hk : 0 ≤ K)
    (left : P * X = X) (right : X * P = X)
    {r u : Col ι} (hr : r ᵥ* P = r) (hu : P *ᵥ u = u) :
    ∃ b ∈ S, ∃ a ∈ S, height v r * peak v X * height v u ≤
      K^2 * v (r ⬝ᵥ (b * X * a) *ᵥ u) := by
  obtain ⟨i,j,e⟩ := peak_eq v X
  let w := X *ᵥ (Pi.single j 1 : Col ι)
  have pw : P *ᵥ w = w := by unfold w; rw [mulVec_mulVec,left]
  obtain ⟨b,hb,h1⟩ := h r w hr pw
  let q := r ᵥ* (b * X)
  have qp : q ᵥ* P = q := by unfold q; rw [vecMul_vecMul,Matrix.mul_assoc,right]
  obtain ⟨a,ha,h2⟩ := h q u qp hu
  refine ⟨b,hb,a,ha,?_⟩
  have l : peak v X ≤ height v w := by
    rw [e]
    have t := coordinate v w i
    unfold w at t ⊢
    rw [Matrix.mulVec_single_one] at t ⊢
    exact t
  have p : height v r * peak v X ≤ K * height v q := by
    refine (mul_le_mul_of_nonneg_left l (height_nn _ _)).trans (h1.trans ?_)
    unfold w
    rw [mulVec_mulVec,Matrix.dotProduct_mulVec,dotProduct_single_one]
    exact mul_le_mul_of_nonneg_left (coordinate v q j) hk
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec _ (b * X),pow_two,mul_assoc K K]
  refine (mul_le_mul_of_nonneg_right p (height_nn v u)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 hk

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! A rank-one approximation can be taken inside the corner. Both
factors are nonzero and the prescribed error is relative to their product. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

variable [Nonempty ι] {v : Place} {P Z : Op ι} {H : ℝ}

def Pin (v : Place) (P Z : Op ι) (H : ℝ) : Prop :=
  ∃ u r : Col ι, P *ᵥ u = u ∧ r ᵥ* P = r ∧
    H * peak v (Z - vecMulVec u r) < height v u * height v r

theorem pin_scale (v : Place) (P : Op ι) (ne : P ≠ 0) (pos : 0 < H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Z : Op ι, Z ≠ 0 → P * P = P → P * Z = Z → Z * P = Z →
      Thin v δ Z → Pin v P Z H := by
  let d : ℝ := Fintype.card ι
  have dp : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have pp : 0 < peak v P := peak_pos.mpr ne
  let L := d^2 * peak v P^2
  have lp : 0 < L := by unfold L; positivity
  let δ := 1 / ((H+2) * L)
  have den : 0 < (H+2)*L := by positivity
  refine ⟨δ,one_div_pos.mpr den,?_⟩
  intro B nb sq pb bp thin
  obtain ⟨x,y,err⟩ := thin
  let u := P *ᵥ x
  let r := y ᵥ* P
  refine ⟨u,r,by unfold u; rw [mulVec_mulVec,sq],by unfold r; rw [vecMul_vecMul,sq],?_⟩
  let W := vecMulVec u r
  have e : B - W = P * (B - vecMulVec x y) * P := by
    rw [Matrix.mul_sub,Matrix.sub_mul,pb,bp,mul_vecMulVec,vecMulVec_mul]
  have le : peak v (B - W) ≤ L * (δ * peak v B) := by
    rw [e]
    refine (peak_mul _ _ _).trans ?_
    have m := (peak_mul v P _).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left err pp.le) dp.le)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right m pp.le) dp.le).trans_eq
      (by unfold L; ring)
  have sm : (H+1) * peak v (B-W) < peak v B := by
    refine (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ H+1)).trans_lt ?_
    calc
      _ < (H+2) * (L * (δ * peak v B)) :=
        mul_lt_mul_of_pos_right (by linarith)
          (mul_pos lp (mul_pos (one_div_pos.mpr den) (peak_pos.mpr nb)))
      _ = peak v B := by
        rw [← mul_assoc,← mul_assoc]
        unfold δ
        rw [mul_one_div_cancel den.ne',one_mul]
  have up := peak_add v (B-W) W
  rw [sub_add_cancel] at up
  rw [← height_peak]
  change H * peak v (B-W) < peak v W
  linarith only [up,sm]

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! A projective neighbourhood of the left factor of a pin. The
bridge estimate at its centre extends across the whole neighbourhood. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

variable [Nonempty ι] {v : Place} {P M Z : Op ι} {J L K Q : ℝ} {u r y : Col ι}

def Cone (v : Place) (P : Op ι) (u : Col ι) (J : ℝ) : Set (Col ι) :=
  {y | P *ᵥ y = y ∧ y ≠ 0 ∧ ∃ c : ℂ, J * height v (y - c • u) ≤ height v y}

theorem cone_centre (pu : P *ᵥ u = u) (ne : u ≠ 0) (J : ℝ) (v : Place) :
    u ∈ Cone v P u J := by
  refine ⟨pu,ne,1,?_⟩
  rw [one_smul,sub_self,height_zero.mpr rfl,mul_zero]
  exact height_nn v u

theorem pairing (v : Place) (r u : Col ι) (M : Op ι) :
    v (r ⬝ᵥ M *ᵥ u) ≤ (Fintype.card ι : ℝ)^2 *
      (height v r * peak v M * height v u) := by
  refine (height_dot v r _).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (height_mul v M u) (height_nn v r))
    (Nat.cast_nonneg _)).trans_eq (by ring)

def aperture (ι : Type*) [Fintype ι] (K L : ℝ) : ℝ :=
  2 * (1 + K * (Fintype.card ι : ℝ)^2 * L)

theorem cone_pairing (pk : 0 < K) (pq : 0 ≤ Q)
    (up : peak v M ≤ L * Q)
    (hit : height v r * Q * height v u ≤ K * v (r ⬝ᵥ M *ᵥ u))
    (hy : y ∈ Cone v P u (aperture ι K L)) :
    height v r * Q * height v y ≤ 2*K * v (r ⬝ᵥ M *ᵥ y) := by
  obtain ⟨_,_,c,near⟩ := hy
  let d : ℝ := Fintype.card ι
  let e := y - c • u
  let a := height v r * Q
  have pa : 0 ≤ a := mul_nonneg (height_nn v r) pq
  have norm := height_add v e (c • u)
  rw [show e + c • u = y from sub_add_cancel _ _,height_smul] at norm
  have bound : v (r ⬝ᵥ M *ᵥ e) ≤ d^2 * L * a * height v e := by
    refine (pairing v r e M).trans ?_
    have sub := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left up (height_nn v r)) (height_nn v e)
    exact (mul_le_mul_of_nonneg_left sub (sq_nonneg d)).trans_eq (by unfold a; ring)
  have tri : v c * v (r ⬝ᵥ M *ᵥ u) ≤ v (r ⬝ᵥ M *ᵥ y) + v (r ⬝ᵥ M *ᵥ e) := by
    rw [← map_mul]
    have eq : c * (r ⬝ᵥ M *ᵥ u) = (r ⬝ᵥ M *ᵥ y) + -(r ⬝ᵥ M *ᵥ e) := by
      unfold e
      rw [mulVec_sub,dotProduct_sub,mulVec_smul,dotProduct_smul,smul_eq_mul]
      ring
    rw [eq]
    exact (v.add_le _ _).trans_eq (by rw [v.map_neg])
  have a1 : a * height v y ≤ a * height v e + a * (v c * height v u) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left norm pa
  have a2 := mul_le_mul_of_nonneg_left hit (v.nonneg c)
  have a3 := mul_le_mul_of_nonneg_left tri pk.le
  have a4 := mul_le_mul_of_nonneg_left bound pk.le
  have a5 := mul_le_mul_of_nonneg_left near pa
  change v c * (a * height v u) ≤ _ at a2
  change a * (2 * (1+K*d^2*L) * height v e) ≤ _ at a5
  change a * height v y ≤ _
  linarith only [a1,a2,a3,a4,a5]

end CutOverlaps.PlaceSelect.Flags.Code
end
