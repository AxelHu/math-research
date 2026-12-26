import CutOverlaps.ConformalFiniteSets
import CutOverlaps.ConformalRepresentation

/-! A full pair cannot fix any projective null ray. Both hypotheses
on the orbit used by the density criterion follow from the same test. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

variable {X Y : Op ι} {u : Col ι}

theorem Full.span (h : Full X Y) (hu : u ≠ 0) :
    Submodule.span ℂ {x | ∃ M ∈ Set.range (read (pair X Y)), M *ᵥ u = x} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine Submodule.span_mono ?_ (h.orbit hu x)
  rintro _ ⟨w,rfl⟩
  exact ⟨_,⟨w,rfl⟩,rfl⟩

theorem Full.moving (h : Full X Y) (hu : u ≠ 0) :
    ∃ M ∈ Set.range (read (pair X Y)), (M *ᵥ u) ⬝ᵥ u ≠ 0 := by
  by_contra! bad
  have all (x : Col ι) : x ⬝ᵥ u = 0 := by
    have hx := h.orbit hu x
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w,rfl⟩ := hx
      exact bad _ ⟨w,rfl⟩
    | zero => rw [zero_dotProduct]
    | add _ _ _ _ a b => rw [add_dotProduct,a,b,zero_add]
    | smul _ _ _ a => rw [smul_dotProduct,a,smul_zero]
  apply hu
  funext i
  simpa using all (Pi.single i 1)

theorem Full.not_fixed (h : Full X Y) (hu : u ≠ 0) (null : u ⬝ᵥ u = 0)
    (a : ∃ t : ℂ, X *ᵥ u = t • u) (b : ∃ t : ℂ, Y *ᵥ u = t • u) : False := by
  have line (w : List Bool) : ∃ t : ℂ, read (pair X Y) w *ᵥ u = t • u := by
    induction w with
    | nil => exact ⟨1,by rw [read_nil,one_mulVec,one_smul]⟩
    | cons i w ih =>
      obtain ⟨s,hs⟩ := ih
      obtain ⟨t,ht⟩ : ∃ t : ℂ, pair X Y i *ᵥ u = t • u := by
        cases i
        · exact a
        exact b
      exact ⟨s*t,by rw [read_cons,←mulVec_mulVec,hs,mulVec_smul,ht,smul_smul]⟩
  obtain ⟨_,⟨w,rfl⟩,move⟩ := h.moving hu
  obtain ⟨s,eq⟩ := line w
  exact move (by rw [eq,smul_dotProduct,null,smul_zero])

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! A single polynomial nonvanishing condition for full generation. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

open MvPolynomial

abbrev Double (ι : Type*) := MvPolynomial ((ι × ι) ⊕ (ι × ι)) ℂ

def test (p q : ι → ℕ) : Double ι :=
  (square p q (Matrix.of fun i j => X (.inl (i,j)))
    (Matrix.of fun i j => X (.inr (i,j)))).det

theorem test_eval (p q : ι → ℕ) (B D : Op ι) :
    Escape.evalPair (test p q) B D = (square p q B D).det := by
  let l : Matrix ι ι (Double ι) := Matrix.of fun i j => X (.inl (i,j))
  let r : Matrix ι ι (Double ι) := Matrix.of fun i j => X (.inr (i,j))
  let v : Double ι →+* ℂ :=
    eval (Sum.elim (fun ij => B ij.1 ij.2) (fun ij => D ij.1 ij.2))
  have hl : v.mapMatrix l = B := by
    ext i j
    exact eval_X _
  have hr : v.mapMatrix r = D := by
    ext i j
    exact eval_X _
  change v (square p q l r).det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change (v.mapMatrix (element p q l r i)) j.1 j.2 = element p q B D i j.1 j.2
  rw [element,map_mul,map_pow,map_mul,map_mul,map_mul,map_sub,map_one,hl,hr,map_pow,hl,element]

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! The fixed-point obstruction applies on the entire intrinsic
generalized sphere, hence also to every point of the attractor. -/

noncomputable section
open Set Matrix CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz.Transmit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Type*} {K Ω : Set E} {f : A → Lift E}

variable (d : Coordinates K) (h : ∀ i, (f i).forward K)

theorem fixed_ray (w : List A) {x : Option E} (hx : x ∈ sphere (hull K))
    (eq : (product f w).act x = x) :
    ∃ t : ℂ, read (d.letters f h) w *ᵥ d.coord ⟨ray x,hx⟩ = t • d.coord ⟨ray x,hx⟩ := by
  let s := (product f w).weight x
  refine ⟨s,?_⟩
  rw [d.read_coord,←Frame.real_scale,←map_smul]
  apply congrArg d.coord
  apply Subtype.ext
  change (product f w).linear (ray x) = s • ray x
  rw [Lift.action,eq]

theorem no_fixed {u v : List A}
    (full : Code.Full (read (d.letters f h) u) (read (d.letters f h) v))
    {x : Option E} (hx : x ∈ sphere (hull K)) :
    ¬ ((product f u).act x = x ∧ (product f v).act x = x) := by
  rintro ⟨a,b⟩
  refine full.not_fixed ?_ ?_ (fixed_ray d h u hx a) (fixed_ray d h v hx b)
  · intro eq
    have zero : ray x = 0 := congrArg Subtype.val
      (d.coord_inj (eq.trans (map_zero d.coord).symm))
    cases x <;> simp [ray] at zero
  rw [d.coord_pair]
  change (pair (ray x) (ray x) : ℂ) = 0
  rw [null,Complex.ofReal_zero]

def action (f : A → Lift E) (w : List A) := evaluate (product f w).act

theorem maps (h : ∀ i, (f i).forward K) (w : List A) : MapsTo (action f w) K K :=
  fun _ hx => Lift.eval_mem _ (product_forward f h w) hx

theorem append (h : ∀ i, (f i).forward K) (w v : List A) {x : E} (hx : x ∈ K) :
    action f (w ++ v) x = action f w (action f v x) := by
  rw [action,product_append,Lift.eval_mul _ _ (product_forward f h v) hx]
  rfl

def Apart (f : A → Lift E) (K : Set E) (u v : List A) :=
  Disjoint (action f u '' K) (action f v '' K)

theorem Apart.suffix {u v : List A} (e : Apart f K u v) (h : ∀ i, (f i).forward K)
    (x y : List A) : Apart f K (u ++ x) (v ++ y) := by
  apply Disjoint.mono _ _ e
  · rintro _ ⟨a,ha,rfl⟩
    exact ⟨_,maps h x ha,(append h u x ha).symm⟩
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨_,maps h y ha,(append h v y ha).symm⟩

end CutOverlaps.Lorentz.Transmit
end

/-! A fixed suffix length works simultaneously for every pair of
oriented allowed prefixes, independently of their lengths. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

open MvPolynomial

variable {U : Set (List A)}

theorem Lane.uniform (h : Lane f U) (t : ℕ) :
    ∃ n, ∀ B : Op ι, SO B → ∀ p : Test ι, p.totalDegree ≤ t →
      (∃ X : Op ι, SO X ∧ evalP p X ≠ 0) →
      ∃ w ∈ U, w.length = n ∧ evalP p (B * read f w) ≠ 0 := by
  obtain ⟨N,hN⟩ := h.rich t 1
  refine ⟨2*N,?_⟩
  intro B hb p tp hp
  let g := sandwich B 1
  obtain ⟨w,hw,len,hit⟩ := hN (2*N) (by omega) (dvd_mul_right _ _)
    (fun _ => eval₂ C g p) (fun _ => (subst_degree _ _ (sandwich_degree _ _)).trans tp)
    (fun _ => pullback B 1 hb SO.one _ hp)
  have nz := hit 0
  rw [sandwich_eval,mul_one] at nz
  exact ⟨w,hw,len,nz⟩

theorem Lane.pair_test (h : Lane f U) (dim : 3 ≤ Fintype.card ι) :
    ∃ n, ∀ B D : Op ι, SO B → SO D →
      ∃ u ∈ U, ∃ v ∈ U, u.length = n ∧ v.length = n ∧
        Full (B * read f u) (D * read f v) := by
  obtain ⟨p,q,P,Q,hp,hq,nz⟩ := witness ι dim
  let r := test p q
  obtain ⟨n,find⟩ := h.uniform r.totalDegree
  refine ⟨n,?_⟩
  intro B D b d
  let l := Sum.elim (fun ij : ι × ι => (X ij : Test ι)) (fun ij : ι × ι => C (Q ij.1 ij.2))
  have el (M : Op ι) : evalP (aeval l r) M = Escape.evalPair r M Q := by
    rw [evalP,Escape.substitute_eval,Escape.evalPair]
    congr 2
    funext i
    cases i <;> simp [l]
  obtain ⟨u,hu,lu,nu⟩ := find B b (aeval l r) (Escape.substitute _ _ (by
      intro i; cases i <;> simp [l])) ⟨P,hp,by rw [el,test_eval]; exact nz⟩
  let z := B * read f u
  let a := Sum.elim (fun ij : ι × ι => (C (z ij.1 ij.2) : Test ι)) X
  have ea (M : Op ι) : evalP (aeval a r) M = Escape.evalPair r z M := by
    rw [evalP,Escape.substitute_eval,Escape.evalPair]
    congr 2
    funext i
    cases i <;> simp [a]
  obtain ⟨v,hv,lv,nv⟩ := find D d (aeval a r) (Escape.substitute _ _ (by
      intro i; cases i <;> simp [a])) ⟨Q,hq,by rw [ea,←el]; exact nu⟩
  rw [ea,test_eval] at nv
  exact ⟨u,hu,v,hv,lu,lv,full nv⟩

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! Blocking preserves the geometric core exactly. On the original
compact set a fixed point of the first block therefore supplies a
split axis for the two-generator subsemigroup. -/

noncomputable section
open Set Matrix CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz.Transmit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Type*} {K Ω : Set E} {f : A → Lift E}

variable {B : Type*}

def blocks (f : A → Lift E) (w : B → List A) (b : B) := product f (w b)

variable (q : Core Ω f) (w : B → List A)

def blocked (pos : ∀ b, 0 < (w b).length) : Core Ω (blocks f w) := by
  refine ⟨q.I,q.U,q.compact,q.live,q.outer,q.c,?_⟩
  intro b x hx
  have hb := pos b
  unfold blocks
  cases e : w b with
  | nil => simp [e] at hb
  | cons i v =>
    obtain ⟨y,hy,eq⟩ := product_forward f q.global v _ hx
    obtain ⟨z,hz,ez⟩ := q.lands i _ hy
    exact ⟨z,hz,by rw [product,Lift.act_mul,eq,ez]⟩

variable (h : ∀ i, (f i).forward K) (d : Coordinates K)

include h in
theorem blocks_forward (b : B) : (blocks f w b).forward K := product_forward f h _

theorem blocks_letters :
    d.letters (blocks f w) (blocks_forward w h) = fun b => read (d.letters f h) (w b) := by
  funext b
  exact (d.letters_read f h (w b)).symm

include q h in
theorem first_axis [FiniteDimensional ℝ E] (pos : ∀ b, 0 < (w b).length)
    (inside : K ⊆ q.I) (compact : IsCompact K) (rich : Rich K) (b : B) :
    ∃ x ∈ K, (blocks f w b).act (some x) = some x ∧
      ∀ y ∈ K, (blocks f w b).act (some y) = some y →
        1 < (blocks f w b).weight (some y) := by
  let r := blocked q w pos
  obtain ⟨o,ho⟩ := rich.1
  obtain ⟨x,hx,fix⟩ := r.fixed (q.inside (inside ho)) b
  have sub : Set.range (Core.point (blocks f w) o) ⊆ K :=
    r.minimal (q.inside (inside ho)) compact.isClosed rich.1
      (inside.trans q.inside) (blocks_forward w h)
  exact ⟨x,sub hx,fix,fun _ hy e => r.growth (inside hy) e⟩

end CutOverlaps.Lorentz.Transmit
end

/-! On a compact set with no common fixed point the three distances
d(x,y), d(x,ux), d(y,vy) cannot all be small. This uniform variant
avoids choosing fixed points or coding any infinite addresses. -/

noncomputable section
open Set Matrix CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz.Transmit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Type*} {K Ω : Set E} {f : A → Lift E}

variable (h : ∀ i, (f i).forward K)

include h in
theorem gap [FiniteDimensional ℝ E] (live : K.Nonempty) (compact : IsCompact K)
    {u v : List A} (moves : ∀ x ∈ K, ¬ ((product f u).act (some x) = some x ∧
      (product f v).act (some x) = some x)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∈ K,
      δ ≤ dist x y + dist x (action f u x) + dist y (action f v y) := by
  let g (z : E × E) := dist z.1 z.2 +
      dist z.1 (action f u z.1) + dist z.2 (action f v z.2)
  have c (w : List A) {x : E} (hx : x ∈ K) :
      ContinuousAt (action f w) x := Lift.eval_cont _ (product_forward f h w) hx
  have cont : ContinuousOn g (K ×ˢ K) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    exact ((continuousAt_fst.dist continuousAt_snd).add
      (continuousAt_fst.dist ((c u hz.1).comp continuousAt_fst))).add
      (continuousAt_snd.dist ((c v hz.2).comp continuousAt_snd))
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,low⟩ := (compact.prod compact).exists_isMinOn
    (live.prod live) cont
  refine ⟨g (x,y),?_,fun _ ha _ hb => low (show (_,_) ∈ K ×ˢ K from ⟨ha,hb⟩)⟩
  by_contra! small
  change dist x y + dist x (action f u x) + dist y (action f v y) ≤ 0 at small
  have t := dist_nonneg (x := x) (y := y)
  have a := dist_nonneg (x := x) (y := action f u x)
  have b := dist_nonneg (x := y) (y := action f v y)
  have e : x = y := dist_eq_zero.mp (by linarith)
  subst y
  exact moves x hx ⟨(Lift.eval_eq _ (product_forward f h u) hx).trans
      (congrArg some (show action f u x = x from (dist_eq_zero.mp (by linarith)).symm)),
    (Lift.eval_eq _ (product_forward f h v) hx).trans
      (congrArg some (show action f v x = x from (dist_eq_zero.mp (by linarith)).symm))⟩

include h in
theorem hit {w u : List A} (touch : ¬ Apart f K (u ++ w) (w ++ u)) :
    ∃ x ∈ action f w '' K, action f u x ∈ action f w '' K := by
  obtain ⟨_,⟨x,hx,rfl⟩,⟨y,hy,eq⟩⟩ := Set.not_disjoint_iff.mp touch
  rw [append h _ _ hy,append h _ _ hx] at eq
  exact ⟨_,⟨x,hx,rfl⟩,_,maps h u hy,eq⟩

end CutOverlaps.Lorentz.Transmit
end

/-! The indexing set is the same set of distinct restricted maps
that occurs in the pressure sums. The correspondence works across
all lengths and does not depend on separation of the original words. -/

noncomputable section
open Set Matrix CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz.Transmit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Type*} {K Ω : Set E} {f : A → Lift E}

structure Token (f : A → Lift E) (K : Set E) where
  level : ℕ
  value : Maps f K level
  positive : 0 < level

def restrict (K : Set E) (f : A → Lift E) (w : List A) : sphere (hull K) → Option E :=
  cut K (product f w).act

variable (d : Coordinates K) (h : ∀ i, (f i).forward K)

theorem same (rich : Rich K) (v w : List A) :
    read (d.letters f h) v = read (d.letters f h) w ↔
      restrict K f v = restrict K f w := by
  rw [d.letters_eq f h rich]
  exact ⟨fun e => funext fun x => e x.property,
    fun e x hx => congrFun e ⟨x,hx⟩⟩

namespace Token

def raw (i : Token f K) := List.ofFn i.value.property.choose

theorem size (i : Token f K) : i.raw.length = i.level := List.length_ofFn

theorem reads (i : Token f K) : restrict K f i.raw = i.value.val := i.value.property.choose_spec

def glyph (i : Token f K) : Code.Symbol (d.letters f h) :=
  ⟨i.level,read (d.letters f h) i.raw,i.positive,i.raw,i.size,rfl⟩

theorem injective (rich : Rich K) : Function.Injective (glyph d h) := by
  rintro ⟨n,x,hn⟩ ⟨m,y,hm⟩ eq
  have e : n = m := congrArg Code.Symbol.level eq
  subst m
  let i : Token f K := ⟨n,x,hn⟩
  let j : Token f K := ⟨n,y,hm⟩
  have r : read (d.letters f h) i.raw = read (d.letters f h) j.raw :=
    congrArg Code.Symbol.value eq
  have k : x = y := Subtype.ext (i.reads.symm.trans
    (((same d h rich _ _).mp r).trans j.reads))
  subst y
  rfl

theorem surjective (rich : Rich K) : Function.Surjective (glyph d h) := by
  intro j
  let x : Maps f K j.spell.length :=
    ⟨restrict K f j.spell,j.spell.get,by
      change restrict K f (List.ofFn j.spell.get) = restrict K f j.spell
      rw [List.ofFn_get]⟩
  let i : Token f K := ⟨_,x,j.size.symm ▸ j.positive⟩
  refine ⟨i, Code.Symbol.ext j.size ?_⟩
  exact ((same d h rich i.raw j.spell).mpr i.reads).trans j.reads

def spell (i : Token f K) := (i.glyph d h).spell

theorem spell_size (i : Token f K) : (i.spell d h).length = i.level :=
  (i.glyph d h).size

theorem spell_eq (rich : Rich K) (i : Token f K) : restrict K f (i.spell d h) = i.value.val :=
  ((same d h rich _ _).mp (i.glyph d h).reads).trans i.reads

end Token

end CutOverlaps.Lorentz.Transmit
end

/-! Choose the suffix of the designated, oppositely marked pair at
each level. A uniform length leaves the logarithmic budget unchanged. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

variable {U : Set (List A)} {d : Digits f U} {a : A}

def Two (f : A → Op ι) (n : ℕ) :=
  ∃ i j : Symbol f, i.level = n ∧ j.level = n ∧ i ≠ j

def Meeting (f : A → Op ι) (a : A) (w : Symbol f → List A) (n : ℕ) :=
  ∃ i j : Symbol f, i.level = n ∧ j.level = n ∧
    Symbol.mark f a i.spell = false ∧ Symbol.mark f a j.spell = true ∧
    Full (read f (w i)) (read f (w j))

theorem Message.mark (m : Message f d (Symbol.mark f a))
    (h : Lane f U) (dim : 3 ≤ Fintype.card ι) :
    ∃ (k : ℕ) (tail : Symbol f → List A),
      (∀ i, tail i ∈ U ∧ (tail i).length = k) ∧
      ∀ n, Two f n → Meeting f a (m.send tail) n := by
  obtain ⟨k,find⟩ := h.pair_test dim
  have per (n : ℕ) : ∃ tail : Symbol f → List A,
      (∀ i, tail i ∈ U ∧ (tail i).length = k) ∧
      (Two f n → Meeting f a (m.send tail) n) := by
    by_cases many : Two f n
    · obtain ⟨i,j,hi,hj,mi,mj⟩ := Symbol.designated f a n many
      have ne : j ≠ i := by
        rintro rfl
        rw [mi] at mj
        contradiction
      obtain ⟨u,hu,v,hv,lu,lv,hit⟩ := find _ _
        (h.so (m.good h i.spell)) (h.so (m.good h j.spell))
      let tail (x : Symbol f) := if x = i then u else v
      refine ⟨tail,?_,fun _ => ⟨i,j,hi,hj,mi,mj,?_⟩⟩
      · intro x
        unfold tail
        split
        · exact ⟨hu,lu⟩
        exact ⟨hv,lv⟩
      simpa only [Message.send,read_append,tail,if_pos rfl,if_neg ne] using hit
    obtain ⟨u,hu,_,_,lu,_⟩ := find 1 1 SO.one SO.one
    exact ⟨fun _ => u,fun _ => ⟨hu,lu⟩,fun e => (many e).elim⟩
  choose row ok meet using per
  refine ⟨k,fun i => row i.level i,fun i => ok _ i,?_⟩
  intro n many
  obtain ⟨i,j,hi,hj,mi,mj,hit⟩ := meet n many
  refine ⟨i,j,hi,hj,mi,mj,?_⟩
  simp only [Message.send,hi,hj]
  exact hit

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! State density on nonempty products explicitly. The empty
product can be deleted because the positive semigroup already
contains the identity in its polynomial closure. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

def Generates (X Y : Op ι) : Prop :=
  (∀ w, SO (read (pair X Y) w)) ∧
  ∀ p : Test ι, (∀ w : List Bool, w ≠ [] → evalP p (read (pair X Y) w) = 0) →
    ∀ B, SO B → evalP p B = 0

theorem positive {X Y : Op ι} (x : SO X) (y : SO Y)
    (z : ∀ B, SO B → B ∈ Axis.closed (Set.range (read (pair X Y)))) : Generates X Y := by
  have letter (b : Bool) : SO (pair X Y b) := by
    cases b
    · exact x
    exact y
  constructor
  · intro w
    induction w with
    | nil => exact SO.one
    | cons b w ih => rw [read_cons]; exact (letter b).mul ih
  intro p hp B hb
  let S := {T | ∃ w : List Bool, w ≠ [] ∧ read (pair X Y) w = T}
  have mul : ∀ {L R}, L ∈ S → R ∈ S → L * R ∈ S := by
    rintro _ _ ⟨l,hl,rfl⟩ ⟨r,_,rfl⟩
    exact ⟨l ++ r,by simp [hl],read_append ..⟩
  have a : X ∈ S := ⟨[false],by simp,by rw [read_cons,read_nil,mul_one]; rfl⟩
  apply z B hb p
  rintro _ ⟨w,rfl⟩
  by_cases e : w = []
  · rw [e,read_nil]
    apply Axis.closed_one mul a x.1 p
    rintro _ ⟨v,nv,rfl⟩
    exact hp v nv
  exact hp w e

end CutOverlaps.PlaceSelect.Flags.Code
end

/-! Equal-length separating digits in every terminal lane. For a
long w, one of the pairs (uw,wu) and (vw,wv) separates. Otherwise
there are x,ux,y,vy in wK, contradicting the compactness gap. -/

noncomputable section
open Set Matrix CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz.Transmit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Type*} {K Ω : Set E} {f : A → Lift E}

open Filter Topology

variable (d : Coordinates K) (h : ∀ i, (f i).forward K)
variable (q : Core Ω f) (inside : K ⊆ q.I)

include inside in
theorem diameter (w : List A) {x y : E} (hx : x ∈ action f w '' K)
    (hy : y ∈ action f w '' K) : dist x y ≤ q.error w.length := by
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨y,hy,rfl⟩ := hy
  have fi := product_forward f q.acts w
  refine (q.c.shrink f q.inner w (inside hx) (inside hy)
    (Lift.eval_eq _ fi (inside hx)) (Lift.eval_eq _ fi (inside hy))).trans ?_
  exact mul_le_mul_of_nonneg_left (q.c.length _ (inside hx) _ (inside hy))
    (mul_nonneg q.c.constant_pos.le (pow_nonneg q.c.ratio_pos.le _))

variable [FiniteDimensional ℝ E] (live : K.Nonempty) (compact : IsCompact K)
variable {U : Set (List A)}

include inside live compact in
theorem words (rich : Rich K) (lane : Code.Lane (d.letters f h) U) :
    ∃ a ∈ U, ∃ b ∈ U, a.length = b.length ∧ Apart f K a b := by
  obtain ⟨n,find⟩ := lane.pair_test (axes_card rich)
  obtain ⟨u,hu,v,hv,_,_,full⟩ := find (identityOp _) (identityOp _) SO.one SO.one
  rw [identityOp_eq,one_mul,one_mul] at full
  obtain ⟨δ,pos,low⟩ := gap h live compact (u := u) (v := v)
    (fun _ hx => no_fixed d h full (in_hull hx))
  obtain ⟨N,small⟩ := eventually_atTop.1 (q.small.eventually
    (gt_mem_nhds (show 0 < δ/3 by positivity)))
  obtain ⟨M,lengths⟩ := lane.lengths
  obtain ⟨w,hw,len⟩ := lengths (2*(N+M)) (by omega) (dvd_mul_right _ _)
  by_cases e : Apart f K (u ++ w) (w ++ u)
  · exact ⟨_,lane.mul hu hw,_,lane.mul hw hu,by simp [Nat.add_comm],e⟩
  by_cases g : Apart f K (v ++ w) (w ++ v)
  · exact ⟨_,lane.mul hv hw,_,lane.mul hw hv,by simp [Nat.add_comm],g⟩
  obtain ⟨x,hx,ax⟩ := hit h e
  obtain ⟨y,hy,ay⟩ := hit h g
  have le : action f w '' K ⊆ K := (maps h w).image_subset
  have gap' := low x (le hx) y (le hy)
  have short : q.error w.length < δ/3 := small _ (by omega)
  have t := diameter q inside w hx hy
  have a := diameter q inside w hx ax
  have b := diameter q inside w hy ay
  exfalso
  linarith

include inside live compact in
theorem digits (rich : Rich K) (lane : Code.Lane (d.letters f h) U) :
    ∃ b : Code.Digits (d.letters f h) U, Apart f K (b.bit false) (b.bit true) := by
  obtain ⟨u,hu,v,hv,len,e⟩ := words d h q inside live compact rich lane
  let bit (b : Bool) := if b then v else u
  have sep (x y : List A) :
      read (d.letters f h) (bit false ++ x) ≠ read (d.letters f h) (bit true ++ y) := by
    intro eq
    obtain ⟨z,hz⟩ := live
    have same := ((d.letters_eq f h rich _ _).mp eq) (in_hull hz)
    have val : action f (u ++ x) z = action f (v ++ y) z := by
      exact congrArg (fun p : Option E => p.getD 0) same
    exact Set.disjoint_left.mp (e.suffix h x y) ⟨z,hz,rfl⟩ ⟨z,hz,val.symm⟩
  refine ⟨⟨bit,u.length,?_,?_,sep⟩,e⟩
  · rintro (_|_)
    · rfl
    exact len.symm
  rintro (_|_)
  · exact hu
  exact hv
end CutOverlaps.Lorentz.Transmit
end

/-! A positive block has no fixed points off the intrinsic sphere.
The attracting and reciprocal rays exhaust its ambient fixed points:
a third one would force both weights to be equal. -/

noncomputable section
open Set Matrix CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz.Transmit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Type*} {K Ω : Set E} {f : A → Lift E}

theorem intrinsic_fixed [FiniteDimensional ℝ E] {F : Lift E} (h : F.forward K)
    (rich : Rich K) {x : E} (hx : x ∈ K) (fix : F.act (some x) = some x)
    (grow : ∀ y ∈ K, F.act (some y) = some y → 1 < F.weight (some y))
    {z : Option E} (hz : F.act z = z) : z ∈ sphere (hull K) := by
  obtain ⟨v,p,rep,_,split⟩ := Lift.poles h rich hx fix grow
  obtain ⟨hp,val⟩ := rep.eigen F h split.second
  by_cases ez : some x = z
  · subst z
    exact in_hull hx
  by_cases ep : p = z
  · subst z
    obtain ⟨s,hs,e⟩ := rep
    exact ((hull K).smul_mem_iff hs).mp (e ▸ v.property)
  have one (a : Option E) (ea : F.act a = a) (ne : a ≠ z) : F.weight a * F.weight z = 1 := by
    have ray' := F.rays a z
    rw [ea,hz] at ray'
    exact mul_right_cancel₀ (negative ne).ne (ray'.trans (one_mul _).symm)
  have equal : F.weight (some x) = F.weight p :=
    mul_right_cancel₀ (F.pos z).ne' ((one _ fix ez).trans (one _ hp ep).symm)
  exact (split.grow.not_ge ((equal.trans val).le.trans (inv_lt_one_of_one_lt₀ split.grow).le)).elim

def duo (u v : List A) (b : Bool) := if b then v else u

variable (d : Coordinates K) (h : ∀ i, (f i).forward K)
variable {u v : List A}

theorem duo_letters :
    d.letters (blocks f (duo u v)) (blocks_forward (duo u v) h) =
      Code.pair (read (d.letters f h) u) (read (d.letters f h) v) := by
  rw [blocks_letters]
  funext b
  cases b <;> rfl

theorem duo_pos (pu : 0 < u.length) (pv : 0 < v.length) (b : Bool) :
    0 < (duo u v b).length := by
  cases b
  · exact pu
  exact pv

theorem duo_moves [FiniteDimensional ℝ E] (q : Core Ω f) (inside : K ⊆ q.I)
    (compact : IsCompact K) (rich : Rich K) (pu : 0 < u.length) (pv : 0 < v.length)
    (full : Code.Full (read (d.letters f h) u) (read (d.letters f h) v)) :
    ¬ ∃ z : Option E, ∀ b, (blocks f (duo u v) b).act z = z := by
  obtain ⟨x,hx,fix,grow⟩ := first_axis q (duo u v) h (duo_pos pu pv)
    inside compact rich false
  rintro ⟨z,hz⟩
  have sub := intrinsic_fixed (blocks_forward (duo u v) h false) rich hx fix grow (hz false)
  exact no_fixed d h full sub ⟨hz false,hz true⟩

theorem duo_span (full : Code.Full (read (d.letters f h) u) (read (d.letters f h) v))
    {x : E} (hx : x ∈ K) :
    Submodule.span ℂ {w | ∃ M ∈ range (read
      (d.letters (blocks f (duo u v)) (blocks_forward (duo u v) h))),
      M *ᵥ d.coord (pointRay hx) = w} = ⊤ := by
  rw [duo_letters]
  exact full.span (d.pt_ne ⟨x,hx⟩)

end CutOverlaps.Lorentz.Transmit
end

/-! Transfer the prefix code back to the alphabet of level-tagged
restricted maps, including multiplicities arising at different levels. -/

noncomputable section
open Set Matrix CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz.Transmit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Type*} {K Ω : Set E} {f : A → Lift E}

variable (d : Coordinates K) (h : ∀ i, (f i).forward K)
variable (rich : Rich K) {U : Set (List A)} {a : A}

include rich in
theorem two {n : ℕ} (hn : 0 < n) (many : Nontrivial (Maps f K n)) :
    Code.Two (d.letters f h) n := by
  obtain ⟨x,y,ne⟩ := many.exists_pair_ne
  let i : Token f K := ⟨n,x,hn⟩
  let j : Token f K := ⟨n,y,hn⟩
  refine ⟨i.glyph d h,j.glyph d h,rfl,rfl,fun eq => ne ?_⟩
  exact Subtype.ext (congrArg (fun i : Token f K => i.value.val)
    (Token.injective d h rich eq))

variable {b : Code.Digits (d.letters f h) U}
variable (m : Code.Message (d.letters f h) b (Code.Symbol.mark (d.letters f h) a))
variable (tail : Code.Symbol (d.letters f h) → List A)

def out (i : Token f K) := m.send tail (i.glyph d h)

include rich in
theorem transfer (lane : Code.Lane (d.letters f h) U) (ok : ∀ i, tail i ∈ U) :
    Function.Injective (fun w : List (Token f K) => restrict K f (w.flatMap (out d h m tail))) := by
  have stream (w : List (Token f K)) :
      m.stream tail (w.map (Token.glyph d h)) = w.flatMap (out d h m tail) := by
    induction w with
    | nil => rfl
    | cons i w ih => rw [List.map_cons,List.flatMap_cons,Code.Message.stream,ih]; rfl
  intro w v eq
  apply List.map_injective_iff.2 (Token.injective d h rich)
  apply m.free tail lane ok
  dsimp only
  rw [stream,stream]
  exact (same d h rich _ _).mpr eq

include rich in
theorem meet (apart : Apart f K (b.bit false) (b.bit true)) {n : ℕ}
    (meet : Code.Meeting (d.letters f h) a (m.send tail) n) :
    ∃ i j : Token f K, i.level = n ∧ j.level = n ∧ i ≠ j ∧
      Apart f K (out d h m tail i) (out d h m tail j) ∧
      Code.Full (read (d.letters f h) (out d h m tail i))
        (read (d.letters f h) (out d h m tail j)) := by
  obtain ⟨i,j,hi,hj,mi,mj,hit⟩ := meet
  obtain ⟨x,rfl⟩ := Token.surjective d h rich i
  obtain ⟨y,rfl⟩ := Token.surjective d h rich j
  refine ⟨x,y,hi,hj,?_,?_,hit⟩
  · rintro rfl
    rw [mi] at mj
    contradiction
  rw [out,out,Code.Message.send,Code.Message.send,Code.Message.code,Code.Message.code,
    mi,mj,List.append_assoc (b.bit false),List.append_assoc (b.bit true)]
  exact apart.suffix h _ _

end CutOverlaps.Lorentz.Transmit
end

/-! A single free code simultaneously for every level. The meeting
pair is chosen after padding, and its full matrix algebra will
supply the orbit span for Zariski density. -/

noncomputable section
open Set Matrix CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz.Transmit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Type*} {K Ω : Set E} {f : A → Lift E}

structure Prepared (d : Coordinates K) (h : ∀ i, (f i).forward K) where
  left : Token f K → List A
  right : Token f K → List A
  word : Token f K → List A
  spelling : ∀ i : Token f K, restrict K f (i.spell d h) = i.value.val
  padded : ∀ i, word i = left i ++ i.spell d h ++ right i
  extra : ℕ → ℕ
  cost : Code.LogCost extra
  length : ∀ i, (word i).length = i.level + extra i.level
  oriented : ∀ i, SO (read (d.letters f h) (word i))
  even : ∀ i, 2 ∣ (word i).length
  free : Function.Injective (fun w : List (Token f K) => restrict K f (w.flatMap word))
  pair : ∀ n, 0 < n → Nontrivial (Maps f K n) →
    ∃ i j : Token f K, i.level = n ∧ j.level = n ∧ i ≠ j ∧ Apart f K (word i) (word j) ∧
      Code.Full (read (d.letters f h) (word i)) (read (d.letters f h) (word j))

variable (d : Coordinates K) (h : ∀ i, (f i).forward K)

theorem prepare [FiniteDimensional ℝ E] [Finite A] [Nonempty A]
    (q : Core Ω f) (inside : K ⊆ q.I) (live : K.Nonempty)
    (compact : IsCompact K) (rich : Rich K) (dense : Dense (d.letters f h) 2) :
    Nonempty (Prepared d h) := by
  have dim := axes_card rich
  letI : Nonempty (Axes K) := Fintype.card_pos_iff.mp (by omega)
  have orth (i : A) : Code.Orthogonal (d.letters f h i) :=
    (d.letters_orth f h i).trans (identityOp_eq _).symm
  obtain ⟨s⟩ := Code.core orth dense
  obtain ⟨b,apart⟩ := digits d h q inside live compact rich s.lane
  let a : A := Classical.arbitrary A
  let tag := Code.Symbol.mark (d.letters f h) a
  obtain ⟨m⟩ := s.message b tag
  obtain ⟨k,tail,ok,paired⟩ := m.mark s.lane dim
  let l (i : Token f K) := b.bit (tag (i.spell d h)) ++ m.pre (i.spell d h)
  let r (i : Token f K) := m.post (i.spell d h) ++ tail (i.glyph d h)
  let w := out d h m tail
  have allowed (i : Token f K) : w i ∈ s.U :=
    s.lane.mul (m.good s.lane _) (ok _).1
  refine ⟨⟨l,r,w,Token.spell_eq d h rich,?_,_,m.bound.add k,?_,
    fun i => s.lane.so (allowed i),fun i => s.lane.even (allowed i),
    transfer d h rich m tail s.lane (fun i => (ok i).1),?_⟩⟩
  · intro i
    simp only [w,out,Code.Message.send,Code.Message.code,l,r,tag,Token.spell,List.append_assoc]
  · intro i
    change (m.code (i.spell d h) ++ tail (i.glyph d h)).length = _
    rw [List.length_append,Code.Message.code,m.size,i.spell_size,(ok _).2,Nat.add_assoc]
  intro n hn many
  exact meet d h rich m tail apart (paired n (two d h rich hn many))

end CutOverlaps.Lorentz.Transmit
end
