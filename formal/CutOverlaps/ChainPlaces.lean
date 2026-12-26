import CutOverlaps.ChainLines
import CutOverlaps.PlaceSelectFieldComplete
import CutOverlaps.PlaceSelectScale
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.SetTheory.Cardinal.Subfield

/-! A bound on positive words gives a bound on the whole generated group and hence on the common original alphabet. -/

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Pencil
variable {G : Type*} [Group G] {S D E : Finset G} {x y z : G}

variable (π : G →* Mat) {v : Place}

theorem stable_group (ok : ∀ d ∈ D, Signed (π d)) (kind : Kind v)
    (bound : Limited v (D.image π)) (hx : x ∈ grp D) :
    Stable v (D.image π) (π x) := by
  have gen (a : G) (ha : a ∈ D) : π a ∈ words (D.image π) :=
    Submonoid.subset_closure (Finset.mem_image_of_mem _ ha)
  induction hx using Subgroup.closure_induction_left with
  | one => rw [map_one]; exact Stable.word (one_mem _)
  | mul_left d hd y _ ih =>
    rw [map_mul]
    exact (Stable.word (gen d hd)).mul ih
  | inv_mul_cancel d hd y _ ih =>
    rw [map_mul,mat_inv]
    exact (Stable.inverse kind (signed_image π ok) (gen d hd) bound).mul ih

theorem Carries.bounded (h : Carries S D) (ok : ∀ d ∈ S, Signed (π d)) (kind : Kind v)
    (bound : Limited v (D.image π)) : Limited v (S.image π) := by
  obtain ⟨z,hz,keep⟩ := h.conjugator
  have valid : ∀ d ∈ D, Signed (π d) :=
    fun _ hd => signed_word π ok (mon_of_pos (h.sub _ hd))
  have nz := (signed_word π ok hz).ne
  obtain ⟨C,cap⟩ := bound
  refine ⟨2*(2*mag v (π z)⁻¹*C)*mag v (π z),?_⟩
  intro M hm
  obtain ⟨x,hx,rfl⟩ := lift_mon π hm
  have hold := stable_group π valid kind ⟨C,cap⟩ (keep _ (grp_of_mon hx))
  rw [map_mul,map_mul,mat_inv] at hold
  have test := hold (π z)⁻¹ (π z) (2*(2*mag v (π z)⁻¹*C)*mag v (π z))
    (fun Z hZ => mag_prod (mag_prod (le_refl _) (cap Z hZ)) (le_refl _))
  simpa only [mul_assoc,adj_assoc nz,adj nz,mul_one] using test

theorem Carries.extend (h : Carries S D) (sub : D ⊆ E) (inside : ∀ e ∈ E, e ∈ pos D) :
    Carries S E := by
  obtain ⟨z,hz,keep⟩ := h.conjugator
  exact ⟨fun e he => pos_mono h.sub (inside e he),z,hz,
    fun x hx => Subgroup.closure_mono (Finset.coe_subset.mpr sub) (keep x hx)⟩

theorem Carries.frame (h : Carries S D) (ok : ∀ d ∈ S, Signed (π d))
    (full : Escapes (positive (S.image π))) :
    ∃ E : Finset G, D ⊆ E ∧ (∀ e ∈ E, e ∈ pos D) ∧ Frame (E.image π) := by
  obtain ⟨F,sub,frame⟩ := finite_frame (h.escapes π ok full)
  choose pick inc same using fun f : F => lift_pos π (sub f.property)
  let E := D ∪ Finset.univ.image pick
  refine ⟨E,Finset.subset_union_left,?_,frame.mono ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with hd | hp
    · exact Subsemigroup.subset_closure hd
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hp
    exact inc f
  intro M hm
  exact Finset.mem_image.mpr ⟨pick ⟨M,hm⟩,Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ _)),same ⟨M,hm⟩⟩

end CutOverlaps.PlaceSelect.Pencil
end

/-! Record both factors of the sandwich used in the cone argument. They are lifted to the original words before changing the common alphabet. -/

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Pencil
variable {G : Type*} [Group G] {S D E : Finset G} {x y z : G}

theorem aperture {D : Finset Mat} {v : Place} {g : Prox v D}
    (r : g.Mount) (ok : ∀ Y ∈ D, Signed Y) (d : Frame D)
    (ij : Fin 2 × Fin 2) :
    ∃ A ∈ positive D, ∃ B ∈ words D,
      ∀ W ∈ positive ((insert 1 D).image (fun Y => A*Y*B)), (r.chart ok ij).transmits W := by
  let q := r.chart ok ij
  obtain ⟨Z,z,hz⟩ := g.pad d ok
  have goods : ∀ᶠ n : ℕ in atTop, ∀ Y ∈ insert (1:Mat) D,
      Focus v q.C (g.coords (g.G^n * (Y*Z) * g.G^n)) := by
    rw [eventually_all_finset]
    exact fun Y hy => g.shrinking _ (hz Y hy) q.C
  obtain ⟨n,hn,t⟩ := ((eventually_ge_atTop 1).and goods).exists
  let A := r.post ij.2 * g.G^n
  let B := Z * g.G^n * r.pre ij.1
  have gg : g.G^n ∈ positive D := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add,pow_one]
    exact move_right g.g (pow_mem (pos_word g.g) _)
  have a : A ∈ positive D := move_left (r.post_word _) gg
  have b : B ∈ words D := mul_mem (mul_mem z (pos_word gg)) (r.pre_word _)
  refine ⟨A,a,B,b,fun W hw => q.all ?_ hw⟩
  intro V hv
  obtain ⟨Y,hy,rfl⟩ := Finset.mem_image.mp hv
  apply q.transmits_focus
  change Focus v q.C ((r.post ij.2*g.P)⁻¹*(A*Y*B)*(g.P⁻¹*r.pre ij.1)⁻¹)
  have pn := (Signed.word ok (r.post_word ij.2)).ne
  have un := (Signed.word ok (r.pre_word ij.1)).ne
  simpa only [A,B,Prox.coords,Matrix.mul_inv_rev,adj_adj g.p,mul_assoc,coadj_assoc un,
    adj_assoc pn] using t Y hy

theorem Carries.charts (π : G →* Mat) (h : Carries S D)
    (ok : ∀ d ∈ S, Signed (π d)) (full : Escapes (positive (S.image π)))
    {v : Place} (unbounded : ¬ Limited v (D.image π)) :
    ∃ q : Fin 2 × Fin 2 → Chart v,
      (∀ X : Mat, Signed X → ∃ t, Controlled v (q t).C ((q t).reading X)) ∧
      ∀ t, ∃ E : Finset G, Carries S E ∧ (∀ d ∈ E, d ∈ pos D) ∧
        ∀ z ∈ pos E, (q t).transmits (π z) := by
  obtain ⟨F,sub,inc,fr⟩ := h.frame π ok full
  have packed₀ := h.extend sub inc
  have good := signed_image π (D := F)
    (fun d hd => signed_word π ok (mon_of_pos (packed₀.sub d hd)))
  have bad : ¬ Limited v (F.image π) := by
    rintro ⟨C,bound⟩
    exact unbounded ⟨C,fun _ hm => bound _ (Submonoid.closure_mono
      (Finset.coe_subset.mpr (Finset.image_subset_image sub)) hm)⟩
  obtain ⟨g⟩ := fr.prox good bad
  obtain ⟨r⟩ := g.mount good fr
  refine ⟨r.chart good,r.choose good,?_⟩
  intro t
  obtain ⟨A,ha,B,hb,send⟩ := aperture r good fr t
  obtain ⟨a,left,rfl⟩ := lift_pos π ha
  obtain ⟨b,right,rfl⟩ := lift_mon π hb
  refine ⟨Pencil.packed F a b,packed₀.packed left right,
    fun _ he => pos_mono inc (packed_sub left right _ he),?_⟩
  intro z hz
  have w := pos_image π hz
  rw [packed_image] at w
  exact send _ w

end CutOverlaps.PlaceSelect.Pencil
end

/-! A finite menu of admissible subsemigroups and polynomial-size covers. The validity test is hereditary in the subset and in the upper bound. -/

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Pencil
variable {G : Type} [Group G] {S D E : Finset G} {x y z : G}

def layer (S : Finset G) (n : ℕ) : Set G :=
  {x | ∃ l : List G, (∀ d ∈ l, d ∈ S) ∧ l.length ≤ n ∧ l.prod = x}

theorem layer_mon {n : ℕ} (hx : x ∈ layer S n) : x ∈ mon S := by
  obtain ⟨l,hl,_,rfl⟩ := hx
  exact list_prod_mem (fun d hd => Submonoid.subset_closure (hl d hd))

theorem layer_short (π : G →* Mat) {n : ℕ} (hx : x ∈ layer S n) :
    Short (S.image π) n (π x) := by
  obtain ⟨l,hl,hn,rfl⟩ := hx
  refine ⟨l.map π,?_,by simpa using hn,(map_list_prod π l).symm⟩
  intro M hm
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
  exact Finset.mem_image_of_mem _ (hl d hd)

abbrev Task (G : Type) := Finset G → G → ℝ → Prop
abbrev Cell (G : Type) := Set G × Finset G

def Safe (P : Task G) (C : ℝ) (B : Cell G) : Prop :=
  ∀ U : Finset G, (↑U : Set G) ⊆ B.1 → ∀ h ∈ pos B.2, ∀ b ≥ C, P U h b

structure Plan (S D : Finset G) (P : Task G) where
  k : ℕ
  M : ℕ
  C : ℝ
  L : Finset (Finset G)
  legal : ∀ E ∈ L, Carries S E ∧ ∀ d ∈ E, d ∈ pos D
  A : ℕ → Finset (Cell G)
  size : ∀ n, (A n).card ≤ M*(n+1)^k
  cover : ∀ n, ∀ x ∈ layer S n, ∃ B ∈ A n, x ∈ B.1
  valid : ∀ n, ∀ B ∈ A n, B.2 ∈ L ∧ Safe P C B

def Uniform (S : Finset G) (P : Task G) : Prop :=
  ∀ D, Carries S D → Nonempty (Plan S D P)

variable {P Q : Task G}

theorem single_plan (d : Carries S D) (C : ℝ)
    (ok : ∀ n, ∀ U : Finset G, (↑U : Set G) ⊆ layer S n → ∀ h ∈ pos D, ∀ b ≥ C, P U h b) :
    Nonempty (Plan S D P) := by
  refine ⟨⟨0,1,C,{D},?_,fun n => {(layer S n,D)},?_,?_,?_⟩⟩
  · intro E he
    obtain rfl := Finset.mem_singleton.mp he
    exact ⟨d,fun _ ha => Subsemigroup.subset_closure ha⟩
  · simp
  · exact fun n x hx => ⟨_,Finset.mem_singleton_self _,hx⟩
  intro n B hb
  obtain rfl := Finset.mem_singleton.mp hb
  exact ⟨Finset.mem_singleton_self _,ok n⟩

theorem Uniform.mono (p : Uniform S P) (f : ∀ U h c, P U h c → Q U h c) :
    Uniform S Q := by
  intro D d
  obtain ⟨w⟩ := p D d
  refine ⟨⟨w.k,w.M,w.C,w.L,w.legal,w.A,w.size,w.cover,?_⟩⟩
  intro n B hb
  obtain ⟨mem,s⟩ := w.valid n B hb
  exact ⟨mem,fun U hu h hh c hc => f _ _ _ (s U hu h hh c hc)⟩

theorem cap {I L : Type*} [Finite I] [LinearOrder L] [Nonempty L] (f : I → L) :
    ∃ b, ∀ i, f i ≤ b := by
  obtain ⟨b,hb⟩ := (Set.finite_range f).bddAbove
  exact ⟨b,fun i => hb (Set.mem_range_self i)⟩

end CutOverlaps.PlaceSelect.Pencil
end

/-! The generated group and hence the coefficient subfield needed by each representation are countable. -/

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Pencil
variable {G : Type} [Group G] {S D E : Finset G} {x y z : G}

theorem countable_group (S : Finset G) : Countable (grp S) := by
  let read : S × Bool → G := fun i => if i.2 then (i.1.val)⁻¹ else i.1.val
  let spell : List (S × Bool) → G := fun l => (l.map read).prod
  have inc : (↑(grp S) : Set G) ⊆ Set.range spell := by
    intro x hx
    change x ∈ grp S at hx
    induction hx using Subgroup.closure_induction_left with
    | one => exact ⟨[],rfl⟩
    | mul_left d hd y _ ih =>
      obtain ⟨l,rfl⟩ := ih
      exact ⟨(⟨d,hd⟩,false)::l,rfl⟩
    | inv_mul_cancel d hd y _ ih =>
      obtain ⟨l,rfl⟩ := ih
      exact ⟨(⟨d,hd⟩,true)::l,rfl⟩
  exact (Set.countable_range spell).mono inc

variable {K : Type} [Field K] (ρ : G →* Square K)

def coefficients : Subfield K :=
  Subfield.closure (Set.range fun p : G × Pair => point (ρ p.1) p.2)

theorem countable_coefficients [Countable G] : Countable (coefficients ρ) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (Subfield.cardinalMk_closure_le_max _).trans (max_le ?_ le_rfl)
  exact Cardinal.mk_le_aleph0_iff.mpr (Set.countable_range _)

theorem map_injective {L : Type} [Field L] (u : K →+* L) :
    Function.Injective (u.mapMatrix : Square K → Square L) := by
  intro A B h
  ext i j
  exact u.injective (congrArg (fun X => X i j) h)

def liftMatrix (x : G) : Square (coefficients ρ) :=
  Matrix.of fun i j => ⟨ρ x i j,Subfield.subset_closure (Set.mem_range.mpr ⟨(x,i,j),rfl⟩)⟩

theorem lift_back (x : G) :
    (coefficients ρ).subtype.mapMatrix (liftMatrix ρ x) = ρ x := rfl

def core : G →* Square (coefficients ρ) where
  toFun := liftMatrix ρ
  map_one' := by
    apply map_injective (coefficients ρ).subtype
    rw [lift_back,map_one,map_one]
  map_mul' x y := by
    apply map_injective (coefficients ρ).subtype
    rw [lift_back,map_mul,map_mul,lift_back,lift_back]

end CutOverlaps.PlaceSelect.Pencil
end

/-! The joint word group can be restricted to the finitely generated subgroup without changing the positive words or admissibility. -/

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Pencil
variable {G : Type} [Group G] {S D E : Finset G} {x y z : G}

variable {H : Type} [Group H] (F : G →* H) {w : H}

theorem positive_lift :
    w ∈ pos (S.image F) ↔ ∃ x ∈ pos S, F x = w := by
  unfold pos
  rw [Finset.coe_image]
  change w ∈ Subsemigroup.closure (F.toMulHom '' (↑S : Set G)) ↔ _
  rw [← MulHom.map_mclosure]
  rfl

theorem mon_lift :
    w ∈ mon (S.image F) ↔ ∃ x ∈ mon S, F x = w := by
  unfold mon
  rw [Finset.coe_image,← MonoidHom.map_mclosure]
  rfl

theorem grp_lift :
    w ∈ grp (S.image F) ↔ ∃ x ∈ grp S, F x = w := by
  unfold grp
  rw [Finset.coe_image,← MonoidHom.map_closure]
  rfl

theorem Carries.push (h : Carries S D) : Carries (S.image F) (D.image F) := by
  obtain ⟨z,hz,keep⟩ := h.conjugator
  refine ⟨?_,F z,(mon_lift F).mpr ⟨z,hz,rfl⟩,?_⟩
  · intro d hd
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hd
    exact (positive_lift F).mpr ⟨a,h.sub _ ha,rfl⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (grp_lift F).mp hy
  exact (grp_lift F).mpr ⟨_, keep x hx,by rw [map_mul,map_mul,map_inv]⟩

theorem Carries.pull (inj : Function.Injective F)
    (h : Carries (S.image F) (D.image F)) : Carries S D := by
  obtain ⟨z,hz,keep⟩ := h.conjugator
  obtain ⟨a,ha,rfl⟩ := (mon_lift F).mp hz
  refine ⟨?_,a,ha,?_⟩
  · intro d hd
    obtain ⟨x,hx,eq⟩ := (positive_lift F).mp (h.sub _ (Finset.mem_image_of_mem _ hd))
    exact (inj eq) ▸ hx
  intro x hx
  have held := keep (F x) ((grp_lift F).mpr ⟨x,hx,rfl⟩)
  rw [← map_mul,← map_inv,← map_mul] at held
  obtain ⟨y,hy,eq⟩ := (grp_lift F).mp held
  exact (inj eq) ▸ hy

theorem finite_lift {T : Finset H} {U : Set G} (inc : (↑T : Set H) ⊆ F '' U) :
    ∃ V : Finset G, (↑V : Set G) ⊆ U ∧ V.image F = T := by
  choose a ha eq using fun y : T => inc y.property
  refine ⟨Finset.univ.image a,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact ha i
  rw [Finset.image_image]
  ext y
  constructor
  · intro hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    rw [Function.comp_apply,eq]
    exact i.property
  exact fun hy => Finset.mem_image.mpr ⟨⟨y,hy⟩,Finset.mem_univ _,eq ⟨y,hy⟩⟩

theorem layer_lift {n : ℕ} (hw : w ∈ layer (S.image F) n) :
    ∃ x ∈ layer S n, F x = w := by
  obtain ⟨l,hl,len,rfl⟩ := hw
  have spell : ∃ r : List G, (∀ d ∈ r, d ∈ S) ∧ r.map F = l := by
    clear len
    induction l with
    | nil => exact ⟨[],by simp⟩
    | cons a l ih =>
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp (hl a List.mem_cons_self)
      obtain ⟨r,hr,rfl⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
      exact ⟨d::r,by simp [hd];exact hr⟩
  obtain ⟨r,hr,rfl⟩ := spell
  exact ⟨r.prod,⟨r,hr,by simpa using len,rfl⟩,map_list_prod F r⟩

end CutOverlaps.PlaceSelect.Pencil
end

/-! Resolve all overlaps in a cover by one choice per element. Unused labels are deleted so the resulting classes are nonempty. -/

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Pencil
variable {G : Type} [Group G] {S D E : Finset G} {x y z : G}

variable {P : Task G}

theorem Plan.partition (p : Plan S D P) (n : ℕ) :
    ∃ m : ℕ, m ≤ p.M*(n+1)^p.k ∧ ∃ part : Fin m → Set G, ∃ branch : Fin m → Finset G,
      (∀ x ∈ layer S n, ∃! j, x ∈ part j) ∧
      ∀ j, (part j).Nonempty ∧ part j ⊆ layer S n ∧ branch j ∈ p.L ∧
        Safe P p.C (part j,branch j) := by
  choose code hc mem using fun x : layer S n => p.cover n x x.property
  let T := (p.A n).filter fun B => B ∈ Set.range code
  let m := Fintype.card T
  let e : Fin m ≃ T := (Fintype.equivFin T).symm
  let part (j : Fin m) := {x | ∃ hx : x ∈ layer S n, code ⟨x,hx⟩ = (e j).val}
  let branch (j : Fin m) := (e j).val.2
  have cap : m ≤ p.M*(n+1)^p.k := by
    rw [show m = T.card from Fintype.card_coe _]
    exact (Finset.card_filter_le _ _).trans (p.size n)
  refine ⟨m,cap,part,branch,?_,?_⟩
  · intro x hx
    let y : layer S n := ⟨x,hx⟩
    let label : T := ⟨code y,Finset.mem_filter.mpr ⟨hc y,Set.mem_range_self y⟩⟩
    refine ⟨e.symm label,⟨hx,?_⟩,?_⟩
    · rw [e.apply_symm_apply]
    intro k hk
    obtain ⟨_,eq⟩ := hk
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext eq.symm
  intro j
  obtain ⟨hb,⟨x,eq⟩⟩ := Finset.mem_filter.mp (e j).property
  obtain ⟨hl,safe⟩ := p.valid n _ hb
  refine ⟨⟨x,x.property,eq⟩,fun _ h => h.choose,hl,?_⟩
  intro U hu
  apply safe U
  intro z hz
  obtain ⟨h,eq⟩ := hu hz
  rw [← eq]
  exact mem ⟨z,h⟩

end CutOverlaps.PlaceSelect.Pencil
end

/-! Refine the first cover with a separate second plan for each entry on the first fixed menu. Intersections can only strengthen previously obtained separation tests. -/

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Pencil
variable {G : Type} [Group G] {S D E : Finset G} {x y z : G}

variable {P Q : Task G}

theorem Uniform.and (p : Uniform S P) (q : Uniform S Q) :
    Uniform S (fun U h c => P U h c ∧ Q U h c) := by
  intro D d
  obtain ⟨w⟩ := p D d
  let r : ∀ i : w.L, Plan S i Q :=
    fun i => Classical.choice (q i (w.legal i i.property).1)
  obtain ⟨K,hk⟩ := cap fun i => (r i).k
  obtain ⟨M,hm⟩ := cap fun i => (r i).M
  obtain ⟨C,hc⟩ := cap fun i => (r i).C
  let key (n : ℕ) (B : w.A n) : w.L := ⟨B.val.2,(w.valid n B B.property).1⟩
  let split (n : ℕ) (B : w.A n) :=
    ((r (key n B)).A n).image fun Z => (B.val.1 ∩ Z.1,Z.2)
  let L := Finset.univ.biUnion fun i => (r i).L
  let A (n : ℕ) := Finset.univ.biUnion (split n)
  refine ⟨⟨w.k+K,w.M*M,max w.C C,L,?_,A,?_,?_,?_⟩⟩
  · intro E he
    obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp he
    obtain ⟨car,inside⟩ := (r i).legal E h
    exact ⟨car,fun e hx => pos_mono (w.legal i i.property).2 (inside e hx)⟩
  · intro n
    have size (B : w.A n) : (split n B).card ≤ M*(n+1)^K := by
      refine Finset.card_image_le.trans (((r (key n B)).size n).trans ?_)
      exact Nat.mul_le_mul (hm _) (Nat.pow_le_pow_right (by omega) (hk _))
    calc
      (A n).card ≤ ∑ B, (split n B).card := Finset.card_biUnion_le
      _ ≤ ∑ _B : w.A n, M*(n+1)^K := Finset.sum_le_sum fun B _ => size B
      _ = (w.A n).card * (M*(n+1)^K) := by simp
      _ ≤ w.M*(n+1)^w.k * (M*(n+1)^K) := Nat.mul_le_mul_right _ (w.size n)
      _ = w.M*M*(n+1)^(w.k+K) := by rw [pow_add]; ring
  · intro n x hx
    obtain ⟨B,hb,xb⟩ := w.cover n x hx
    obtain ⟨Z,hz,xz⟩ := (r (key n ⟨B,hb⟩)).cover n x hx
    exact ⟨_,Finset.mem_biUnion.mpr ⟨⟨B,hb⟩,Finset.mem_univ _,
      Finset.mem_image_of_mem _ hz⟩,xb,xz⟩
  intro n T ht
  obtain ⟨B,_,tb⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨Z,hz,rfl⟩ := Finset.mem_image.mp tb
  let i := key n B
  obtain ⟨mem,good⟩ := (r i).valid n Z hz
  refine ⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,mem⟩,?_⟩
  intro U hu h hh c hcc
  have inside := (r i).legal Z.2 mem
  exact ⟨(w.valid n B B.property).2 U (fun a ha => (hu ha).1)
      h (pos_mono inside.2 hh) c ((le_max_left _ _).trans hcc),
    good U (fun a ha => (hu ha).2) h hh c ((hc i).trans ((le_max_right _ _).trans hcc))⟩

theorem Uniform.all {I : Type*} [Fintype I] {T : I → Task G}
    (h : ∀ i, Uniform S (T i)) : Uniform S (fun U x c => ∀ i, T i U x c) := by
  have aux (F : Finset I) : Uniform S (fun U x c => ∀ i ∈ F, T i U x c) := by
    induction F using Finset.induction_on with
    | empty =>
      exact fun _ d => single_plan d 0 (by simp)
    | @insert i F _ ih =>
      refine ((h i).and ih).mono ?_
      intro U x c pair j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact pair.1
      exact pair.2 j hj
  exact (aux Finset.univ).mono fun _ _ _ test i => test i (Finset.mem_univ i)

end CutOverlaps.PlaceSelect.Pencil
end

/-! Transport a selected place on a countable coefficient field to complex coordinates. In the non-Archimedean case only the coefficient field is embedded. -/

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Pencil

open Cardinal

theorem to_complex (R : Type) [Field R] [CharZero R] [Countable R] :
    Nonempty (R →+* ℂ) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis ℚ R
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have cardC := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ ht mk_le_aleph0 (aleph0_lt_continuum.trans_eq mk_complex.symm)
  have le : #s ≤ #t := mk_le_aleph0.trans
    ((aleph0_lt_continuum.le.trans_eq mk_complex.symm).trans_eq cardC)
  obtain ⟨e⟩ := (le_def _ _).mp le
  let X := Algebra.adjoin ℚ (Set.range (Subtype.val : s → R))
  let f := (ht.1.comp e e.injective).aevalEquiv
  let Y := Algebra.adjoin ℚ (Set.range ((Subtype.val : t → ℂ) ∘ e))
  let g : X →ₐ[ℚ] ℂ := Y.val.comp (f.toAlgHom.comp hs.1.aevalEquiv.symm.toAlgHom)
  have inj : Function.Injective g :=
    Subtype.val_injective.comp (f.injective.comp hs.1.aevalEquiv.symm.injective)
  letI := g.toRingHom.toAlgebra
  letI : Algebra.IsAlgebraic X R := hs.isAlgebraic
  letI : Module.IsTorsionFree X ℂ := (Module.isTorsionFree_iff_algebraMap_injective
    (R := X) (A := ℂ)).mpr inj
  let h : R →ₐ[X] ℂ := IsAlgClosed.lift
  exact ⟨h.toRingHom⟩

variable {K : Type} [Field K] [CharZero K]

def admissible (v : AbsoluteValue K ℝ) : Prop :=
  IsNonarchimedean v ∨ ∃ u : K →+* ℂ, ∀ x, v x = ‖u x‖

theorem represented (R : Subfield K) [Countable R]
    (v : AbsoluteValue K ℝ) (kind : admissible v) (big : ∃ x, 1 < v x) :
    ∃ u : R →+* ℂ, ∃ b : Place, Kind b ∧ ∀ x, b (u x) = v (x:K) := by
  rcases kind with nv|⟨ι,h⟩
  · obtain ⟨u⟩ := to_complex R
    obtain ⟨b,nz,hb⟩ := FieldTools.transport_value v nv big u R.subtype
      u.injective Subtype.val_injective
    exact ⟨u,b,Or.inl nz,hb⟩
  exact ⟨ι.comp R.subtype,NormedField.toAbsoluteValue ℂ,Or.inr ⟨RingHom.id ℂ,fun _ => rfl⟩,
    fun x => (h x).symm⟩

end CutOverlaps.PlaceSelect.Pencil
end

/-! Descend any nonzero complex linear test to one nonzero linear test over the original field. This is enough to transport the open conditions used by a chart. -/

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Pencil
variable {G : Type} [Group G] {S D E : Finset G} {x y z : G}

variable {K : Type} [Field K]

def weighted (a : Pair → K) : Test K where
  toFun X := ∑ t, X t.1 t.2 * a t
  map_add' X Y := by simp only [Matrix.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c X := by simp only [Matrix.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum,
    RingHom.id_apply]

theorem weighted_one (a : Pair → K) (t : Pair) :
    weighted a (single t.1 t.2 (1:K)) = a t := by
  change ∑ j : Pair, single t.1 t.2 (1:K) j.1 j.2 * a j = _
  rw [Finset.sum_eq_single t]
  · simp
  · intro j _ ne
    have diff : ¬ (t.1 = j.1 ∧ t.2 = j.2) := fun h => ne (Prod.ext h.1 h.2).symm
    simp [Matrix.single,diff]
  simp

theorem descend {R : Subfield K} (u : R →+* ℂ) (f : Form) (hf : f ≠ 0) :
    ∃ g : Test K, g ≠ 0 ∧ ∀ X : Square R, f (u.mapMatrix X) = 0 →
      g (R.subtype.mapMatrix X) = 0 := by
  have nonzero : ∃ t : Pair, f (single t.1 t.2 1) ≠ 0 := by
    by_contra! bad
    apply hf
    ext M
    have eq := congrArg f (coordinates M)
    simpa only [map_sum,map_smul,bad,smul_zero,Finset.sum_const_zero,
      LinearMap.zero_apply] using eq.symm
  letI := u.toAlgebra
  obtain ⟨i,hi⟩ := nonzero
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero R hi
  let a : Pair → K := fun t => R.subtype (l (f (single t.1 t.2 1)))
  refine ⟨weighted a,?_,?_⟩
  · intro e
    have eq := weighted_one a i
    rw [e,LinearMap.zero_apply] at eq
    exact hl (R.subtype.injective ((map_zero R.subtype).trans eq)).symm
  intro X hx
  have eq : f (u.mapMatrix X) =
      ∑ j : Pair, X j.1 j.2 • f (single j.1 j.2 1) := by
    have test := congrArg f (coordinates (u.mapMatrix X))
    rw [map_sum] at test
    simp only [map_smul,smul_eq_mul] at test
    exact test.symm
  rw [eq] at hx
  have zero := congrArg R.subtype (congrArg l hx)
  simp only [map_sum,map_smul,smul_eq_mul,map_mul,map_zero] at zero
  exact zero

variable (ρ : G →* Square K) (u : coefficients ρ →+* ℂ)

def translate : G →* Mat :=
  u.mapMatrix.toMonoidHom.comp (core ρ)

theorem translate_signed (ok : ∀ d ∈ S, (ρ d).det = 1 ∨ (ρ d).det = -1) :
    ∀ d ∈ S, Signed (translate ρ u d) := by
  intro d hd
  let R := coefficients ρ
  have eq : R.subtype ((core ρ d).det) = (ρ d).det := by
    rw [RingHom.map_det]
    rfl
  change (u.mapMatrix (core ρ d)).det = 1 ∨ (u.mapMatrix (core ρ d)).det = -1
  rw [← RingHom.map_det]
  rcases ok d hd with p|p
  · have e := R.subtype.injective ((eq.trans p).trans (map_one _).symm)
    left
    rw [e,map_one]
  have m : R.subtype (-1) = -1 := by rw [map_neg,map_one]
  have e := R.subtype.injective ((eq.trans p).trans m.symm)
  right
  rw [e,map_neg,map_one]

theorem translate_escapes [Infinite K] (h : Dense (ρ '' (pos S : Set G))) :
    Escapes (positive (S.image (translate ρ u))) := by
  intro f hf
  choose g ne test using fun i => descend u (f i) (hf i)
  obtain ⟨_,⟨x,hx,rfl⟩,good⟩ := h.tests g ne
  exact ⟨_,pos_image (translate ρ u) hx,fun i e => good i (test i (core ρ x) e)⟩

end CutOverlaps.PlaceSelect.Pencil
end

/-! One complex-coordinate representation with its chosen absolute value. A chart and a dyadic bin determine a class and a fixed sandwich alphabet. -/

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Pencil
variable {G : Type} [Group G] {S D E : Finset G} {x y z : G}

variable (π : G →* Mat) {v : Place}

def localTest (v : Place) : Task G :=
  fun U h C => ∀ x ∈ U, ∀ y ∈ U, Hit π U (π h) x y → mag v (π (y⁻¹*x)) ≤ C

theorem complex_uniform (ok : ∀ d ∈ S, Signed (π d))
    (full : Escapes (positive (S.image π))) (kind : Kind v) :
    Uniform S (localTest π v) := by
  intro D d
  by_cases bound : Limited v (D.image π)
  · obtain ⟨B,hb⟩ := d.bounded π ok kind bound
    refine single_plan d (2*B*B) ?_
    intro n U hu h hh c hc x hx y hy _
    rw [map_mul,mat_inv]
    refine le_trans (mag_prod ?_ (hb _ (mon_image π (layer_mon (hu hx))))) hc
    rw [(signed_word π ok (layer_mon (hu hy))).inverse_size]
    exact hb _ (mon_image π (layer_mon (hu hy)))
  obtain ⟨q,cover,menu⟩ := d.charts π ok full bound
  choose E carr inc send using menu
  choose b _ high using fun t => (q t).high (S.image π)
  obtain ⟨M,hm⟩ := cap b
  obtain ⟨C,hc⟩ := cap fun t => (q t).limit
  let cell (n : ℕ) (r : Pair × ℕ) : Cell G := ({x | x ∈ layer S n ∧
    Controlled v (q r.1).C ((q r.1).reading (π x)) ∧ (q r.1).Bin r.2 (π x)}, E r.1)
  let A (n : ℕ) := (Finset.univ ×ˢ Finset.range (M*(n+1))).image (cell n)
  refine ⟨⟨1,Fintype.card Pair*M,C,Finset.univ.image E,?_,A,?_,?_,?_⟩⟩
  · intro F hf
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hf
    exact ⟨carr t,inc t⟩
  · intro n
    exact Finset.card_image_le.trans (by simp [mul_assoc])
  · intro n x hx
    have sx := signed_word π ok (layer_mon hx)
    obtain ⟨t,ht⟩ := cover _ sx
    obtain ⟨k,a,e⟩ := exists_nat_pow_near ((q t).low sx ht) (by norm_num : (1:ℝ) < 2)
    have lt := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
      (a.trans_lt (high t n _ (layer_short π hx)))
    have mem : k ∈ Finset.range (M*(n+1)) :=
      Finset.mem_range.mpr (lt.trans_le (Nat.mul_le_mul_right _ (hm t)))
    exact ⟨cell n (t,k),Finset.mem_image_of_mem _
      (Finset.mem_product.mpr ⟨Finset.mem_univ _,mem⟩),hx,ht,a,e⟩
  intro n B hb
  obtain ⟨⟨t,k⟩,_,rfl⟩ := Finset.mem_image.mp hb
  refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ t),?_⟩
  intro U hu h hh C' c x hx y hy hit
  have bx : (q t).Bin k (π x) := (hu hx).2.2
  have by' : (q t).Bin k (π y) := (hu hy).2.2
  rw [map_mul,mat_inv]
  refine le_trans ((q t).hit (send t h hh) ?_ ?_ (bx.compare by') (by'.compare bx) hx hy hit)
    ((hc t).trans c)
  · exact fun i hi => (hu hi).2.1
  exact fun i hi => signed_word π ok (layer_mon (hu hi).1)

end CutOverlaps.PlaceSelect.Pencil
end

/-! The relation is checked on the actual finite ordered products, with a sign allowed separately at each place. -/

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Pencil
variable {G : Type} [Group G] {S D E : Finset G} {x y z : G}

variable {K : Type} [Field K] (ρ : G →* Square K)
    (u : coefficients ρ →+* ℂ) (v : AbsoluteValue K ℝ)

def linked {k : ℕ} (X : Fin k → G) (h : G) : G :=
  (List.ofFn fun i => X i * h).prod

def signEq (A B : Square K) : Prop := A = B ∨ A = -B

def checks : Task G :=
  fun U h C => ∀ (n : ℕ) (X Y : Fin (n+1) → G), (∀ i, X i ∈ U) → (∀ i, Y i ∈ U) →
    signEq (ρ (linked X h)) (ρ (linked Y h)) →
    ∀ i j, v (ρ ((Y 0)⁻¹ * X 0) i j) ≤ C

theorem translate_sign (h : signEq (ρ x) (ρ y)) :
    Same (translate ρ u x) (translate ρ u y) := by
  let R := coefficients ρ
  change signEq (R.subtype.mapMatrix (core ρ x)) (R.subtype.mapMatrix (core ρ y)) at h
  change Same (u.mapMatrix (core ρ x)) (u.mapMatrix (core ρ y))
  rcases h with eq | eq
  · exact Or.inl (congrArg _ (map_injective R.subtype eq))
  rw [← map_neg] at eq
  exact Or.inr ((congrArg _ (map_injective R.subtype eq)).trans (map_neg _ _))

theorem linked_head {n : ℕ} (X : Fin (n+1) → G) (h : G) :
    linked X h = X 0*h*linked (fun i : Fin n => X i.succ) h := by
  rw [linked,List.ofFn_succ,List.prod_cons]
  rfl

theorem linked_map {H : Type*} [Monoid H] (π : G →* H) {n : ℕ} (X : Fin n → G) (h : G) :
    π (linked X h) = (List.ofFn fun i => π (X i)*π h).prod := by
  simp only [linked,map_list_prod,List.map_ofFn,Function.comp_def,map_mul]

theorem linked_tail (π : G →* Mat) {n : ℕ} {X : Fin n → G} {U : Finset G}
    (h : G) (hx : ∀ i, X i ∈ U) : π (linked X h) ∈ tails π U (π h) := by
  rw [linked_map]
  apply list_prod_mem
  intro M hm
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
  exact Submonoid.subset_closure ⟨X i,hx i,rfl⟩

theorem linked_hit (π : G →* Mat) {n : ℕ} {X Y : Fin (n+1) → G}
    {U : Finset G} {h : G} (hx : ∀ i, X i ∈ U) (hy : ∀ i, Y i ∈ U)
    (e : Same (π (linked X h)) (π (linked Y h))) : Hit π U (π h) (X 0) (Y 0) := by
  refine ⟨_,linked_tail π (X := fun i : Fin n => X i.succ) h (fun i => hx i.succ),
    _,linked_tail π (X := fun i : Fin n => Y i.succ) h (fun i => hy i.succ),?_⟩
  rwa [linked_head X,linked_head Y,map_mul,map_mul,map_mul,map_mul] at e

theorem field_uniform [Countable G] [CharZero K]
    (ok : ∀ d ∈ S, (ρ d).det = 1 ∨ (ρ d).det = -1)
    (full : Dense (ρ '' (pos S : Set G))) (kind : admissible v) :
    Uniform S (checks ρ v) := by
  by_cases big : ∃ a, 1 < v a
  · letI := countable_coefficients ρ
    obtain ⟨u,b,kv,agree⟩ := represented (coefficients ρ) v kind big
    refine (complex_uniform (translate ρ u) (translate_signed ρ u ok)
      (translate_escapes ρ u full) kv).mono ?_
    intro U h c test n X Y hx hy eq i j
    have hit := linked_hit _ hx hy (translate_sign ρ u eq)
    have bound := mag_le.mp (test _ (hx 0) _ (hy 0) hit) i j
    exact (agree (core ρ ((Y 0)⁻¹ * X 0) i j)).symm.le.trans bound
  push Not at big
  intro D d
  refine single_plan d 1 ?_
  intro _ _ _ _ _ c hc _ _ _ _ _ _ _ _
  exact (big _).trans hc

end CutOverlaps.PlaceSelect.Pencil
end

/-! Transport the complete finite menus and the polynomial-size covers along the inclusion of the generated subgroup into the ambient group. -/

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Pencil
variable {G : Type} [Group G] {S D E : Finset G} {x y z : G}

variable {H : Type} [Group H] (F : G →* H) {P : Task G} {Q : Task H}

def pushCell (B : Cell G) : Cell H := (F '' B.1,B.2.image F)

theorem Uniform.push (inj : Function.Injective F) (u : Uniform S P)
    (step : ∀ U x c, P U x c → Q (U.image F) (F x) c) : Uniform (S.image F) Q := by
  intro T t
  have sub : (↑T : Set H) ⊆ F '' (pos S : Set G) :=
    fun y hy => (positive_lift F).mp (t.sub _ hy)
  obtain ⟨D,_,rfl⟩ := finite_lift F sub
  obtain ⟨p⟩ := u D (t.pull F inj)
  refine ⟨⟨p.k,p.M,p.C,p.L.image (fun E => E.image F),?_,
    fun n => (p.A n).image (pushCell F),?_,?_,?_⟩⟩
  · intro E he
    obtain ⟨Z,hz,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨car,inc⟩ := p.legal Z hz
    refine ⟨car.push F,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact (positive_lift F).mpr ⟨_,inc _ hx,rfl⟩
  · exact fun n => Finset.card_image_le.trans (p.size n)
  · intro n y hy
    obtain ⟨x,hx,rfl⟩ := layer_lift F hy
    obtain ⟨B,hb,mem⟩ := p.cover n x hx
    exact ⟨pushCell F B,Finset.mem_image_of_mem _ hb,x,mem,rfl⟩
  intro n B hb
  obtain ⟨Z,hz,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨keep,ok⟩ := p.valid n Z hz
  refine ⟨Finset.mem_image_of_mem _ keep,?_⟩
  intro V hv h hh c hc
  obtain ⟨U,hu,rfl⟩ := finite_lift F hv
  obtain ⟨x,hx,rfl⟩ := (positive_lift F).mp hh
  exact step U x c (ok U hu x hx c hc)

variable {K : Type} [Field K] (ρ : H →* Square K) (v : AbsoluteValue K ℝ)

theorem checks_push (U : Finset G) (x : G) (c : ℝ) (h : checks (ρ.comp F) v U x c) :
    checks ρ v (U.image F) (F x) c := by
  intro n X Y hx hy eq i j
  choose X' hx' fx using fun i => Finset.mem_image.mp (hx i)
  choose Y' hy' fy using fun i => Finset.mem_image.mp (hy i)
  have orig : signEq ((ρ.comp F) (linked X' x)) ((ρ.comp F) (linked Y' x)) := by
    simpa only [MonoidHom.comp_apply,linked_map,fx,fy] using eq
  simpa only [MonoidHom.comp_apply,map_mul,map_inv,fx,fy] using h n X' Y' hx' hy' orig i j

end CutOverlaps.PlaceSelect.Pencil
end

/-! No countability of the ambient group or size restriction on the original field. Restrict the representations to the common generated subgroup, then return the result to the original ambient group. -/

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Pencil
variable {G : Type} [Group G] {S D E : Finset G} {x y z : G}

variable {K : Type} [Field K] [CharZero K] (ρ : G →* Square K)
    (v : AbsoluteValue K ℝ)

theorem place_uniform
    (ok : ∀ d ∈ S, (ρ d).det = 1 ∨ (ρ d).det = -1)
    (full : Dense (ρ '' (pos S : Set G))) (kind : admissible v) :
    Uniform S (checks ρ v) := by
  let F := (grp S).subtype
  have sub : (↑S : Set G) ⊆ F '' (Set.univ : Set (grp S)) :=
    fun x hx => ⟨⟨x,Subgroup.subset_closure hx⟩,Set.mem_univ _,rfl⟩
  obtain ⟨T,_,eq⟩ := finite_lift F sub
  have ok' : ∀ d ∈ T, ((ρ.comp F) d).det = 1 ∨ ((ρ.comp F) d).det = -1 := by
    intro d hd
    exact ok (F d) (Finset.le_iff_subset.mp eq.le (Finset.mem_image_of_mem _ hd))
  have src : (pos S : Set G) = F '' (pos T : Set (grp S)) := by
    calc
      _ = (↑(pos (T.image F)) : Set G) := by rw [eq]
      _ = _ := Set.ext (fun _ => positive_lift F)
  rw [src,Set.image_image] at full
  letI := countable_group S
  have out := field_uniform (ρ.comp F) v ok' full kind
  have top := out.push F (grp S).subtype_injective (checks_push F ρ v)
  rwa [eq] at top

end CutOverlaps.PlaceSelect.Pencil
end

/-! Lemma 4.13.2. A single finite list of subsemigroups and a polynomial-size partition valid at every place. Joint words are elements of one group. Each place can use its own field, absolute value and determinant sign. -/

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Pencil
variable {G : Type} [Group G] {S D E : Finset G} {x y z : G}

/-- The common group can be the group generated by the joint image. The sets
`pos S` and `pos D` are the two positive semigroups, and `layer S n` also
allows the empty word. A single sign at each place suffices, and the final
bound is on every matrix entry, hence on their maximum. -/
theorem simultaneous {I : Type*} [Fintype I] {K : I → Type}
    [∀ i, Field (K i)] [∀ i, CharZero (K i)]
    (ρ : ∀ i, G →* Square (K i)) (v : ∀ i, AbsoluteValue (K i) ℝ)
    (ok : ∀ i, ∀ d ∈ S, (ρ i d).det = 1 ∨ (ρ i d).det = -1)
    (full : ∀ i, Dense (ρ i '' (pos S : Set G))) (kind : ∀ i, admissible (v i))
    (d : Carries S D) :
    ∃ C : ℝ, 0 < C ∧ ∃ a : ℕ, ∃ L : Finset (Finset G),
      (∀ E ∈ L, Carries S E ∧ pos E ≤ pos D) ∧
      ∀ n : ℕ, ∃ m : ℕ, (m:ℝ) ≤ C*(n+1:ℝ)^a ∧
      ∃ part : Fin m → Set G, ∃ branch : Fin m → Finset G,
        (∀ x ∈ layer S n, ∃! j, x ∈ part j) ∧
        ∀ j, (part j).Nonempty ∧ part j ⊆ layer S n ∧ branch j ∈ L ∧
        ∀ h ∈ pos (branch j), ∀ (k : ℕ) (X Y : Fin (k+1) → G),
          (∀ t, X t ∈ part j) → (∀ t, Y t ∈ part j) →
          (∀ i, signEq (ρ i (linked X h)) (ρ i (linked Y h))) →
          ∀ i r c, v i (ρ i ((Y 0)⁻¹ * X 0) r c) ≤ C := by
  have run : Uniform S (fun U h b => ∀ i, checks (ρ i) (v i) U h b) :=
    Uniform.all (T := fun i => checks (ρ i) (v i))
      (fun i => place_uniform _ _ (ok i) (full i) (kind i))
  obtain ⟨p⟩ := run D d
  let C := max 1 (max p.C (p.M:ℝ))
  have cm : (p.M:ℝ) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have cc : p.C ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),p.k,p.L,?_,?_⟩
  · intro E he
    exact ⟨(p.legal E he).1,pos_mono (p.legal E he).2⟩
  intro n
  obtain ⟨m,size,part,branch,disjoint,valid⟩ := p.partition n
  refine ⟨m,?_,part,branch,disjoint,?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right cm (by positivity))
    exact_mod_cast size
  intro j
  obtain ⟨live,small,inL,safe⟩ := valid j
  refine ⟨live,small,inL,?_⟩
  intro h hh k X Y hx hy eq i
  let U := Finset.univ.image X ∪ Finset.univ.image Y
  have sub : (↑U : Set G) ⊆ part j := by
    intro x mem
    rcases Finset.mem_union.mp mem with a|a
    · obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp a
      exact hx t
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp a
    exact hy t
  exact safe U sub h hh C cc i k X Y
    (fun t => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
    (fun t => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
    (eq i)

end CutOverlaps.PlaceSelect.Pencil
end
