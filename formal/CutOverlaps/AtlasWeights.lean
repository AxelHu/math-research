import CutOverlaps.HistorySetsChartPressure
import CutOverlaps.HistorySetsSemigroup
import CutOverlaps.HistorySimTransport
import CutOverlaps.PairOpenChart
import CutOverlaps.PlaceSelectActionPlane
import CutOverlaps.PlaceSelectComplexFinal
import CutOverlaps.PlaceSelectFieldFinal
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.FrobeniusNumber

/-! A positive sandwich alphabet supplies both a subsemigroup and specified consecutive lengths. -/

noncomputable section
open Set Filter Matrix
open scoped Classical Pointwise
namespace CutOverlaps.PlaceSelect
open Twist
namespace Corridor

variable {G D E : Finset Mat}

/-- The left anchor is positive, the right anchor may be empty. -/
structure Slot (G : Finset Mat) where
  left : Mat
  right : Mat
  start : left ∈ positive G
  finish : right ∈ words G

namespace Slot

variable (a : Slot G)

def alphabet : Finset Mat := (insert 1 G).image (fun X => a.left*X*a.right)

theorem anchor : a.left*a.right ∈ a.alphabet :=
  Finset.mem_image.mpr ⟨1,Finset.mem_insert_self _ _,by rw [mul_one]⟩

theorem wrapped {X : Mat} (h : X ∈ G) : a.left*X*a.right ∈ a.alphabet :=
  Finset.mem_image.mpr ⟨X,Finset.mem_insert_of_mem h,rfl⟩

theorem live : (positive a.alphabet : Set Mat).Nonempty :=
  ⟨_,Subsemigroup.subset_closure a.anchor⟩

theorem sub : positive a.alphabet ≤ positive G := by
  apply Subsemigroup.closure_le.mpr
  intro X hX
  obtain ⟨M,hM,rfl⟩ := Finset.mem_image.mp hX
  refine move_right (move_right a.start ?_) a.finish
  rcases Finset.mem_insert.mp hM with rfl|h
  · exact one_mem _
  exact Submonoid.subset_closure h

theorem positive_layer {X : Mat} (h : X ∈ positive G) :
    ∃ k : ℕ, 0 < k ∧ X ∈ Layer G k := by
  induction h using Subsemigroup.closure_induction with
  | mem Y hy => exact ⟨1,by decide,by simpa [Layer] using hy⟩
  | mul _ _ _ _ u v =>
    obtain ⟨i,hi,u⟩ := u
    obtain ⟨j,_,v⟩ := v
    exact ⟨i+j,by omega,plus u v⟩

theorem consecutive (live : G.Nonempty) :
    ∃ k : ℕ, 0 < k ∧ Nat.setGcd {k,k+1} = 1 ∧
      a.left*a.right ∈ Layer G k ∧
      (∀ X ∈ G, a.left*X*a.right ∈ Layer G (k+1)) ∧
      (∀ n ∈ ({k,k+1} : Set ℕ), ∃ Y ∈ a.alphabet, Y ∈ Layer G n) := by
  obtain ⟨i,hi,u⟩ := positive_layer a.start
  obtain ⟨j,v⟩ := find_layer a.finish
  have next (X : Mat) (x : X ∈ G) : a.left*X*a.right ∈ Layer G (i+j+1) := by
    rw [show i+j+1 = i+1+j by omega]
    exact plus (plus u (by simpa [Layer] using x)) v
  refine ⟨i+j,by omega,?_,plus u v,next,?_⟩
  · let s : Set ℕ := {i+j,i+j+1}
    have m : Nat.setGcd s ∣ i+j := Nat.setGcd_dvd_of_mem (by simp [s])
    exact Nat.dvd_one.mp ((Nat.dvd_add_right m).mp (Nat.setGcd_dvd_of_mem (by simp [s])))
  intro n hn
  rcases hn with rfl|h
  · exact ⟨_,a.anchor,plus u v⟩
  obtain ⟨X,hX⟩ := live
  rw [Set.mem_singleton_iff.mp h]
  exact ⟨_,a.wrapped hX,next X hX⟩

end Slot

end Corridor
end CutOverlaps.PlaceSelect
end

/-! Keep the two generators certifying absence of a common fixed point on the whole sphere, together with the actual nonreal attracting multiplier. -/

noncomputable section
open Set Filter Matrix Topology
open scoped Classical Pointwise
namespace CutOverlaps.PlaceSelect.Projective
open History History.Sets RealMultipliers DistinctPressure.Pressure

variable {A : Type*} [Fintype A] {Ω K : Set ℂ} {f : A → ℂ → ℂ} {F : OpenFamily Ω f}
    {M N : Mat} {a b : Function.End Ω} {G : Finset Mat} {n : ℕ}
    {E : Finset (Function.End Ω)}

structure Spherical (E : Finset (Function.End Ω)) : Prop where
  chosen : Chosen E 2
  free : Function.Injective (fun w : List ↥E => (w.map Subtype.val).prod)
  no_common : ∃ J : Finset Mat, Match J E ∧ Irreducible J
  multiplier : ∃ u ∈ E, ∃ z ∈ Ω, act u z = z ∧ ‖deriv (act u) z‖ < 1 ∧
    (deriv (act u) z).im ≠ 0

theorem Lift.attracting (m : Lift M a) (ha : a ∈ level F n)
    (hn : 0 < n) (bad : (M.trace^2).im ≠ 0) :
    ∃ z ∈ Ω, act a z = z ∧ ‖deriv (act a) z‖ < 1 ∧ (deriv (act a) z).im ≠ 0 := by
  obtain ⟨w,h,rfl⟩ := (mem_level F).mp ha
  have ne : w ≠ [] := by intro e; simp [e] at h; omega
  obtain ⟨x,hx,fixed⟩ := (F.fixed_point w ne).1.exists
  have eq := (read_word F w hx).trans fixed
  refine ⟨x,hx,eq,?_,?_⟩
  · have same : act (Sets.read F w) =ᶠ[𝓝 x] RealMultipliers.word f w :=
      mem_of_superset (F.op.mem_nhds hx) fun _ hz => read_word F w hz
    rw [same.deriv_eq]
    exact ((F.fixed_point w ne).2 _ hx fixed).2
  rw [m.derivative F.op hx]
  exact factor_im m.one (m.fixed hx eq) bad

theorem spherical (q : Match G (letters F)) (hn : 0 < n) (sub : E ⊆ level F n)
    (chosen : Chosen E 2) (ha : a ∈ E) (hb : b ∈ E)
    (p : Lift M a) (r : Lift N b) (sep : Independent M N)
    (bad : (M.trace^2).im ≠ 0) : Spherical E := by
  refine ⟨chosen,chosen.semigroup sub hn,?_,a,ha,p.attracting (sub ha) hn bad⟩
  let J := (Twist.Layer G n).filter fun X => ∃ u ∈ E, Lift X u
  let T := insert M (insert N J)
  have hM : M ∈ T := Finset.mem_insert_self _ _
  have hN : N ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  refine ⟨T,⟨?_,?_⟩,?_⟩
  · intro X hx
    rcases Finset.mem_insert.mp hx with rfl|t
    · exact ⟨a,ha,p⟩
    rcases Finset.mem_insert.mp t with rfl|s
    · exact ⟨b,hb,r⟩
    exact (Finset.mem_filter.mp s).2
  · intro u hu
    obtain ⟨X,x,t⟩ := (q.layers n).2 u (sub hu)
    exact ⟨X,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨x,u,hu,t⟩)),t⟩
  rintro ⟨v,hv,fix⟩
  obtain ⟨α,H⟩ := fix _ hM
  obtain ⟨β,L⟩ := fix _ hN
  exact sep v hv α β H L

end CutOverlaps.PlaceSelect.Projective
end

/-! Right division by the zeroth generator supplies the conjugated group in SL(2,ℂ), not just a projective quotient. -/

noncomputable section
open Set Filter Matrix
open scoped Classical Pointwise
namespace CutOverlaps.PlaceSelect
open Twist
namespace Corridor

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℂ
def generated (D : Finset Mat) : Subgroup SL := Subgroup.closure {X : SL | (X:Mat) ∈ D}

variable {G : Finset Mat}

theorem det_word (unit : ∀ M ∈ G, M.det = 1) {A : Mat} (h : A ∈ words G) : A.det = 1 := by
  induction h using Submonoid.closure_induction with
  | mem M m => exact unit M m
  | one => exact det_one
  | mul _ _ _ _ u v => rw [det_mul,u,v,one_mul]

theorem Slot.conjugate (a : Slot G) (unit : ∀ M ∈ G, M.det = 1) :
    ∃ L : SL, (L:Mat) = a.left ∧ ∀ X ∈ generated G, L*X*L⁻¹ ∈ generated a.alphabet := by
  let L : SL := ⟨a.left,det_word unit (pos_word a.start)⟩
  let R : SL := ⟨a.right,det_word unit a.finish⟩
  have zero : L*R ∈ generated a.alphabet := by
    apply Subgroup.subset_closure
    exact a.anchor
  have inc : generated G ≤ (generated a.alphabet).comap (MulAut.conj L).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    intro X hx
    have step : L*X*R ∈ generated a.alphabet := by
      apply Subgroup.subset_closure
      exact a.wrapped hx
    change L*X*L⁻¹ ∈ generated a.alphabet
    have eq : L*X*L⁻¹ = L*X*R*(L*R)⁻¹ := by
      rw [_root_.mul_inv_rev,←mul_assoc,mul_inv_cancel_right]
    rw [eq]
    exact mul_mem step (inv_mem zero)
  exact ⟨L,rfl,fun _ h => inc h⟩

end Corridor
end CutOverlaps.PlaceSelect
end

/-! Record both outside factors through every place test. At a leaf a further positive prefix removes the possible empty spelling. -/

noncomputable section
open Set Filter Matrix
open scoped Classical Pointwise
namespace CutOverlaps.PlaceSelect
open Twist
namespace Corridor

variable {G D E : Finset Mat}

structure Rooted (G D : Finset Mat) : Prop where
  valid : ∀ Y ∈ D, Y ∈ words G
  block : ∃ L ∈ words G, ∃ R ∈ words G, ∀ X ∈ insert 1 G, L*X*R ∈ D

namespace Rooted

theorem word (h : Rooted G D) {X : Mat} (hx : X ∈ words D) : X ∈ words G :=
  Submonoid.closure_le.mpr (fun _ y => h.valid _ y) hx

theorem moved (h : Rooted G D) {A B : Mat} (x : A ∈ words D) (y : B ∈ words D) :
    Rooted G ((insert 1 D).image (fun X => A*X*B)) := by
  constructor
  · intro W hw
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hw
    refine mul_mem (mul_mem (h.word x) ?_) (h.word y)
    rcases Finset.mem_insert.mp hX with rfl|s
    · exact one_mem _
    exact h.valid X s
  obtain ⟨L,l,R,r,all⟩ := h.block
  refine ⟨A*L,mul_mem (h.word x) l,R*B,mul_mem r (h.word y),fun X hX => ?_⟩
  exact Finset.mem_image.mpr ⟨L*X*R,Finset.mem_insert_of_mem (all X hX),by simp only [mul_assoc]⟩

theorem restrict (h : Rooted G D) (live : G.Nonempty) :
    ∃ a : Slot G, positive a.alphabet ≤ positive D := by
  obtain ⟨Z,hZ⟩ := live
  obtain ⟨L,l,R,r,all⟩ := h.block
  have p := move_right (move_left l (Subsemigroup.subset_closure hZ : Z ∈ positive G)) r
  let a : Slot G := ⟨L*Z*R*L,R,move_right p l,r⟩
  refine ⟨a,Subsemigroup.closure_le.mpr ?_⟩
  intro W hW
  obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hW
  have start : L*Z*R ∈ positive D :=
    Subsemigroup.subset_closure (all Z (Finset.mem_insert_of_mem hZ))
  have tail : L*X*R ∈ positive D := Subsemigroup.subset_closure (all X hX)
  simpa only [a,mul_assoc] using mul_mem start tail

end Rooted

variable {v : Place} {g : Prox v D}

/-- The block construction in the place argument, retaining the actual
conjugating factors as well as the chart estimates. -/
theorem pass (r : g.Mount) (ok : ∀ Y ∈ D, Signed Y) (d : Frame D)
    (h : Rooted G D) (ij : Fin 2 × Fin 2) :
    ∃ E : Finset Mat, Step D E ∧ Rooted G E ∧
      ∀ W ∈ positive E, (r.chart ok ij).transmits W := by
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
  refine ⟨_,Step.moved d ok a b,h.moved (pos_word a) b,fun W hw => q.all ?_ hw⟩
  intro V hv
  obtain ⟨Y,hy,rfl⟩ := Finset.mem_image.mp hv
  apply q.transmits_focus
  change Focus v q.C ((r.post ij.2*g.P)⁻¹*(A*Y*B)*(g.P⁻¹*r.pre ij.1)⁻¹)
  have pn := (Signed.word ok (r.post_word ij.2)).ne
  have un := (Signed.word ok (r.pre_word ij.1)).ne
  simpa only [A,B,Prox.coords,Matrix.mul_inv_rev,adj_adj g.p,mul_assoc,coadj_assoc un,
    adj_assoc pn] using t Y hy

end Corridor
end CutOverlaps.PlaceSelect
end

/-! One retained class works for every positive word of its assigned connector alphabet. -/

noncomputable section
open Set Filter Matrix
open scoped Classical Pointwise
namespace CutOverlaps.PlaceSelect
open Twist
namespace Corridor

variable {G D : Finset Mat} {S : Set ℂ} {k l : ℕ} {U V : Finset (Slot G)}

def Arrival (r : Sample G) (k : ℕ) (B : Finset (Slot G)) : Prop :=
  ∃ E ⊆ r.U, ∃ a ∈ B, r.area ≤ loss r.n k * (∑ i ∈ E, r.w i) ∧
    ∀ h ∈ positive a.alphabet, Free r.X E h

def Route (G D : Finset Mat) (S : Set ℂ) : Prop :=
  ∃ k : ℕ, ∃ B : Finset (Slot G), ∀ r : Sample G, r.Allowed D S → Arrival r k B

theorem Arrival.mono {r : Sample G} (h : Arrival r k U) (kl : k ≤ l) (sub : U ⊆ V) :
    Arrival r l V := by
  obtain ⟨E,e,a,m,w,good⟩ := h
  exact ⟨E,e,a,sub m,w.trans (mul_le_mul_of_nonneg_right (loss_mono _ kl)
    (Finset.sum_nonneg fun _ i => r.nonneg _ (e i))),good⟩

theorem Arrival.lift {r : Sample G} {E : Finset r.I} {e : E ⊆ r.U}
    (h : Arrival (r.part e) k U) (a : r.area ≤ loss r.n l * (r.part e).area) :
    Arrival r (l+k) U := by
  obtain ⟨V,s,z,i,b,f⟩ := h
  refine ⟨V,Finset.Subset.trans s e,z,i,?_,f⟩
  rw [loss_add,mul_assoc]
  exact a.trans (mul_le_mul_of_nonneg_left b (loss_nonneg _ _))

theorem leaf (p : ∀ X ∈ G, Signed X) (live : G.Nonempty) (u : ∀ X ∈ D, Signed X)
    (d : Frame D) (l : Rooted G D) (hS : S.Finite) : Route G D S := by
  let k := (supported_ratios hS).toFinset.card
  obtain ⟨H,h⟩ := d.nonempty
  obtain ⟨a,ha⟩ := l.restrict live
  refine ⟨k,{a},fun r allow => ?_⟩
  have refl (i) (_ : i ∈ r.U) : r.Meets D i i :=
    ⟨H,Subsemigroup.subset_closure h,Hit.refl _ _ _ _⟩
  have sym (i j) (e : r.Meets D i j) : r.Meets D j i := by
    obtain ⟨z,hz,x⟩ := e
    exact ⟨z,hz,x.symm⟩
  obtain ⟨V,sub,w,clean⟩ := greedy (r.Meets D) r.w k r.U r.nonneg refl sym (r.degree p allow hS)
  refine ⟨V,sub,a,Finset.mem_singleton_self _,w.trans (mul_le_mul_of_nonneg_right (loss_const _ k)
    (Finset.sum_nonneg fun _ hu => r.nonneg _ (sub hu))),fun z hz => ?_⟩
  apply First.free _ (fun _ m => r.signed p _ (sub m)) (Signed.word u (pos_word (ha hz)))
  intro i hi j hj hit
  exact (clean j hj i hi ⟨z,ha hz,hit.mono sub⟩).symm

end Corridor
end CutOverlaps.PlaceSelect
end

/-! Choose a finite set of connector alphabets before seeing the sample, by union over the four branches at each place test. -/

noncomputable section
open Set Filter Matrix
open scoped Classical Pointwise
namespace CutOverlaps.PlaceSelect
open Twist
namespace Corridor

variable {G D : Finset Mat} {S : Set ℂ} {v : Place}

theorem branch (p : ∀ X ∈ G, Signed X)
    (q : Fin 2 × Fin 2 → Chart v)
    (cover : ∀ X : Mat, Signed X → ∃ t, Controlled v (q t).C ((q t).reading X))
    (cuts : ∀ t, ∃ E : Finset Mat, Step D E ∧ (∀ h ∈ positive E, (q t).transmits h) ∧
      Route G E (S ∩ {z | v z ≤ (q t).limit})) :
    Route G D S := by
  choose E step sends plan using cuts
  choose d B run using fun t => show ∃ k : ℕ, ∃ B : Finset (Slot G),
      ∀ r : Sample G, r.Allowed (E t) (S ∩ {z | v z ≤ (q t).limit}) → Arrival r k B
      from plan t
  choose M pick using fun t => (q t).bins p
  let T := (Finset.univ : Finset (Fin 2 × Fin 2))
  refine ⟨T.card + T.sup (fun t => M t + d t),T.biUnion B,fun r allowed => ?_⟩
  obtain ⟨t,ht,V,sub,g,c⟩ := weight_class r.U T r.w
    (fun i t => Controlled v (q t).C ((q t).reading (r.X i))) Finset.univ_nonempty
    (fun i hi => by
      obtain ⟨t,h⟩ := cover _ (r.signed p i hi)
      exact ⟨t,Finset.mem_univ _,h⟩)
  have a : (r.part sub).Allowed D S :=
    fun _ h _ x _ y hit => allowed _ h _ (sub x) _ (sub y) (hit.mono sub)
  refine Arrival.lift (e:=sub) ?_ (c.trans
    (mul_le_mul_of_nonneg_right (loss_const r.n T.card) (r.part sub).pos))
  obtain ⟨k,W,w,bins,cost⟩ := pick t (r.part sub) g
  apply Arrival.mono (k:=M t+d t) (U:=B t) _
    (Finset.le_sup (f:=fun i => M i + d i) ht)
    (fun _ m => Finset.mem_biUnion.mpr ⟨t,ht,m⟩)
  refine Arrival.lift (run t ((r.part sub).part w) ?_) cost
  intro h hh i hi j hj hit x y
  refine ⟨a.part w (step t) _ hh i hi j hj hit x y, ?_⟩
  exact mag_le.mp ((q t).hit (sends t h hh) (fun i z => g i (w z))
    (fun i z => r.signed p i (sub (w z))) ((bins i hi).compare (bins j hj))
    ((bins j hj).compare (bins i hi)) hi hj hit) x y

theorem solve (p : ∀ X ∈ G, Signed X) (live : G.Nonempty) (s : Places.Narrow S)
    (u : ∀ X ∈ D, Signed X) (d : Frame D) (c : Retains G D) (l : Rooted G D) :
    Route G D S := by
  induction s generalizing D with
  | finite h => exact leaf p live u d l h
  | @cut S v kind _ ih =>
    by_cases h : Limited v D
    · obtain ⟨K,k⟩ := c v kind h
      obtain ⟨n,B,run⟩ := ih (2*K*K) u d c l
      refine ⟨n,B,fun r a => run r ?_⟩
      intro W hw i hi j hj e x y
      exact ⟨a W hw i hi j hj e x y,mag_le.mp (mag_prod
        (((r.signed p j hj).inverse_size v).trans_le (k _ (r.short j hj).word))
        (k _ (r.short i hi).word)) x y⟩
    obtain ⟨g⟩ := d.prox u h
    obtain ⟨r⟩ := g.mount u d
    refine branch p (r.chart u) (r.choose u) ?_
    intro t
    obtain ⟨E,e,k,y⟩ := pass r u d l t
    exact ⟨E,e,y,ih _ e.signed e.frame (c.trans e.retain) k⟩

end Corridor
end CutOverlaps.PlaceSelect
end

/-! Section 5.2.2. A fixed finite family of positive semigroups. Within each retained weighted class every single connector in its chosen semigroup works. -/

noncomputable section
open Set Filter Matrix
open scoped Classical Pointwise
namespace CutOverlaps.PlaceSelect
open Twist
namespace Corridor

variable {G : Finset Mat}

def Admissible (a : Slot G) : Prop :=
  (positive a.alphabet : Set Mat).Nonempty ∧ positive a.alphabet ≤ positive G ∧
  (∃ k : ℕ, 0 < k ∧ Nat.setGcd {k,k+1} = 1 ∧
    a.left*a.right ∈ Layer G k ∧
    (∀ X ∈ G, a.left*X*a.right ∈ Layer G (k+1)) ∧
    (∀ n ∈ ({k,k+1} : Set ℕ), ∃ Y ∈ a.alphabet, Y ∈ Layer G n)) ∧
  (∃ L : SL, (L:Mat) = a.left ∧ ∀ X ∈ generated G, L*X*L⁻¹ ∈ generated a.alphabet)

def Selection (G : Finset Mat) : Prop :=
  ∃ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ B : Finset (Slot G), (∀ a ∈ B, Admissible a) ∧
    ∀ {ι : Type} (n : ℕ) (X : ι → Mat) (U : Finset ι) (w : ι → ℝ),
      (∀ i ∈ U, Short G n (X i)) → Set.InjOn X ↑U → (∀ i ∈ U, 0 ≤ w i) →
      ∃ E ⊆ U, ∃ a ∈ B,
        c * (∑ i ∈ U, w i) ≤ ((n:ℝ)+1)^k * (∑ i ∈ E, w i) ∧
        ∀ h ∈ positive a.alphabet, Free X E h

theorem selection (live : G.Nonempty) (unit : ∀ M ∈ G, M.det = 1) (dense : DensePair G) :
    Selection G := by
  have p : ∀ Y ∈ G, Signed Y := fun _ h => Or.inl (unit _ h)
  obtain ⟨E,sub,inc,frame⟩ := dense.frame p
  let D := insert 1 E
  have s : G ⊆ D := sub.trans (Finset.subset_insert _ _)
  have h : Rooted G D := by
    constructor
    · intro X hx
      rcases Finset.mem_insert.mp hx with rfl|h
      · exact one_mem _
      exact inc _ h
    refine ⟨1,one_mem _,1,one_mem _,fun X hx => ?_⟩
    rw [one_mul,mul_one]
    rcases Finset.mem_insert.mp hx with rfl|x
    · exact Finset.mem_insert_self _ _
    exact s x
  obtain ⟨S,narrow,all⟩ := Projective.arithmetic G Places.closure
  have valid : ∀ X ∈ D, Signed X := fun _ x => Signed.word p (h.valid _ x)
  obtain ⟨k,B,run⟩ := solve p live narrow valid (frame.mono (Finset.subset_insert _ _))
    (Retains.of_subset s) h
  refine ⟨k,((2:ℝ)^k)⁻¹,by positivity,B,fun a _ =>
    ⟨a.live,a.sub,a.consecutive live,a.conjugate unit⟩,?_⟩
  intro ι n X U w len inj pos
  let r : Sample G := ⟨ι,n,X,U,w,len,inj,pos⟩
  have allowed : r.Allowed D ↑S := by
    intro a _ i hi j hj _
    exact ((Contains.word all (r.short j hj).word).inv (r.signed p j hj)).mul
      (Contains.word all (r.short i hi).word)
  obtain ⟨V,v,a,ha,cost,free⟩ := run r allowed
  refine ⟨V,v,a,ha,?_,free⟩
  rw [inv_mul_le_iff₀ (by positivity),←mul_assoc,←mul_pow]
  exact cost

open History.Sets RealMultipliers Projective

theorem allowed {A : Type*} [Fintype A] [Nonempty A] {Ω : Set ℂ}
    {f : A → ℂ → ℂ} {F : OpenFamily Ω f} (q : Match G (letters F))
    (ir : Projective.Irreducible G) : Selection G := by
  have one (X : Mat) (hX : X ∈ G) : X.det = 1 := by
    obtain ⟨u,_,hu⟩ := q.1 X hX
    exact hu.one
  have live : (letters F).Nonempty := Finset.univ_nonempty.image _
  obtain ⟨u,hu⟩ := live
  obtain ⟨X,hX,_⟩ := q.2 u hu
  exact selection ⟨X,hX⟩ one (q.dense ir)

end Corridor
end CutOverlaps.PlaceSelect
end

/-! Section 5.2.5. The polynomial exponent is fixed before the pressure parameter. There is full semigroup freeness, no common line even at infinity, and an actual nonreal attracting multiplier. -/

noncomputable section
open Set Filter Matrix Topology
open scoped Classical Pointwise
namespace CutOverlaps.PlaceSelect.Projective
open History History.Sets RealMultipliers DistinctPressure.Pressure

variable {A : Type*} [Fintype A] {Ω K : Set ℂ} {f : A → ℂ → ℂ} {F : OpenFamily Ω f}
    {M N : Mat} {a b : Function.End Ω} {G : Finset Mat} {n : ℕ}
    {E : Finset (Function.End Ω)}

variable [Nonempty A]

theorem full_length (q : Match G (letters F)) (ir : Irreducible G)
    (nr : ¬ AllReal Ω f) (c : Core F K) :
    ∃ k : ℕ, ∀ s : ℝ, 0 ≤ s → ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      ∃ E ⊆ level F n, Spherical E ∧
        B * Z K F s n ≤ ((n:ℝ)+1)^k * part E (scale K) s := by
  obtain ⟨S,na,inc⟩ := arithmetic G Places.closure
  obtain ⟨L,k,C,p,select⟩ := Twist.select G q.valid (q.bright ir nr) S na inc
  refine ⟨k,fun s hs => ?_⟩
  obtain ⟨B,hB,run⟩ := c.append_cost hs L p k
  refine ⟨B,hB,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp run
  filter_upwards [eventually_ge_atTop (N+L+1)] with m hm
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, m = n+L := ⟨m-L,by omega⟩
  obtain ⟨X,rep,len,inj⟩ := q.readings n
  obtain ⟨E,sub,w,go⟩ := select n X (level F n) (fun i => scale K i ^ s) len inj
    (fun i _ => Real.rpow_nonneg (scale_nonneg K i) s)
  obtain ⟨count,hcost⟩ := hN n (by omega) E sub w
  obtain ⟨M,hM,free,good⟩ := go L le_rfl
  obtain ⟨u,hu,l⟩ := (q.layers L).1 _ hM
  obtain ⟨new,keep⟩ := hcost u hu
  obtain ⟨i,j,a,b⟩ := good count
  have pos : 0 < n+L := by omega
  have pick := chosen l (fun _ hi => rep _ (sub hi)) free pos new i j b (D := 2) (fun _ => a)
  refine ⟨_,new,spherical q pos new pick ?_ ?_ ((rep i (sub i.property)).mul l)
    ((rep j (sub j.property)).mul l) b a,keep⟩
  · exact Finset.mem_image_of_mem _ i.property
  · exact Finset.mem_image_of_mem _ j.property

theorem original {o : ℂ} (q : Match G (letters F)) (ir : Irreducible G)
    (nr : ¬ AllReal Ω f) (ho : o ∈ Ω) :
    ∃ k : ℕ, ∀ s : ℝ, 0 ≤ s → ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      ∃ E ⊆ level F n, Spherical E ∧
        B * Z (attractor f o) F s n ≤ ((n:ℝ)+1)^k * part E (scale (attractor f o)) s :=
  full_length q ir nr (core F ho)

end CutOverlaps.PlaceSelect.Projective
end

/-! Lift the original domain maps in any one common holomorphic chart. Retain the actual sphere condition after returning to the original coordinates. -/

noncomputable section
open Set Filter Matrix Topology
open scoped Classical Pointwise
namespace CutOverlaps.PlaceSelect.Projective
open History History.Sets RealMultipliers DistinctPressure.Pressure

variable {A : Type*} {Ω K U : Set ℂ} {f g : A → ℂ → ℂ} {h k : ℂ → ℂ}
    {F : OpenFamily Ω f} {H : OpenFamily U g} {M : Mat} {a : Function.End Ω}
    {G : Finset Mat} {n : ℕ} {E : Finset (Function.End Ω)}

def ChartLift (h : ℂ → ℂ) (M : Mat) (a : Function.End Ω) : Prop :=
  M.det = 1 ∧ ∀ z : Ω, Sends M (h z) (h (a z))

def Represents (h : ℂ → ℂ) (G : Finset Mat) (E : Finset (Function.End Ω)) : Prop :=
  (∀ M ∈ G, ∃ a ∈ E, ChartLift h M a) ∧ (∀ a ∈ E, ∃ M ∈ G, ChartLift h M a)

structure OnDomain (h : ℂ → ℂ) (E : Finset (Function.End Ω)) : Prop where
  free : Function.Injective (fun w : List ↥E => (w.map Subtype.val).prod)
  no_common : ∃ J : Finset Mat, Represents h J E ∧ Irreducible J
  multiplier : ∃ u ∈ E, ∃ z ∈ Ω, act u z = z ∧ ‖deriv (act u) z‖ < 1 ∧
    (deriv (act u) z).im ≠ 0

variable (C : Change F H h k)

theorem chart_lift_iff :
    ChartLift h M a ↔ Lift M (C.move a) := by
  constructor
  · rintro ⟨one,read⟩
    refine ⟨one,fun y => ?_⟩
    have m := read ⟨k y,C.backward y.property⟩
    change Sends M (h (k y)) (h (a ⟨k y,C.backward y.property⟩)) at m
    rw [C.right y.property] at m
    change Sends M y (h (act a (k y)))
    rwa [at_point a (C.backward y.property)]
  intro l
  refine ⟨l.one,fun z => ?_⟩
  have m := l.sends ⟨h z,C.forward z.property⟩
  rw [←at_point _ (C.forward z.property),C.action _ z.property,at_point _ z.property] at m
  exact m

theorem represents_iff : Represents h G E ↔ Match G (E.image C.move) := by
  constructor
  · rintro ⟨x,y⟩
    constructor
    · intro L hL
      obtain ⟨a,t,w⟩ := x L hL
      exact ⟨_,Finset.mem_image_of_mem _ t,(chart_lift_iff C).mp w⟩
    intro u hu
    obtain ⟨a,t,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨L,m,w⟩ := y a t
    exact ⟨L,m,(chart_lift_iff C).mp w⟩
  rintro ⟨x,y⟩
  constructor
  · intro L hL
    obtain ⟨u,hu,w⟩ := x L hL
    obtain ⟨a,t,rfl⟩ := Finset.mem_image.mp hu
    exact ⟨a,t,(chart_lift_iff C).mpr w⟩
  intro a ha
  obtain ⟨L,m,w⟩ := y _ (Finset.mem_image_of_mem _ ha)
  exact ⟨L,m,(chart_lift_iff C).mpr w⟩

theorem chart_product (l : List (Function.End Ω)) :
    C.move l.prod = (l.map C.move).prod := by
  induction l with
  | nil => simpa only [Sets.read,List.map_nil,List.prod_nil] using C.move_read []
  | cons a l ih =>
    rw [List.prod_cons,List.map_cons,List.prod_cons,←ih]
    apply act_ext.mp
    intro y hy
    have id (x : ℂ) (hx : x ∈ Ω) :
        act (C.move (a*l.prod)) (h x) = act (C.move a*C.move l.prod) (h x) := by
      rw [C.action _ hx,act_mul _ _ hx,act_mul _ _ (C.forward hx),
        Function.comp_apply,Function.comp_apply,C.action _ hx,C.action _ (into _ hx)]
    simpa only [C.right hy] using id (k y) (C.backward hy)

end CutOverlaps.PlaceSelect.Projective
end

/-! Conjugacy transports distinct words and the multiplier itself. The polynomial weight loss is measured in the original domain. -/

noncomputable section
open Set Filter Matrix Topology
open scoped Classical Pointwise
namespace CutOverlaps.PlaceSelect.Projective
open History History.Sets RealMultipliers DistinctPressure.Pressure

variable {A : Type*} {Ω K U : Set ℂ} {f g : A → ℂ → ℂ} {h k : ℂ → ℂ}
    {F : OpenFamily Ω f} {H : OpenFamily U g} {M : Mat} {a : Function.End Ω}
    {G : Finset Mat} {n : ℕ} {E : Finset (Function.End Ω)}

variable [Fintype A] (C : Change F H h k)

theorem pull_selection (sub : E ⊆ level F n) (s : Spherical (E.image C.move)) :
    OnDomain h E := by
  constructor
  · let t : ↥E → ↥(E.image C.move) := fun a =>
      ⟨C.move a.val,Finset.mem_image_of_mem C.move a.property⟩
    have inj : Function.Injective t :=
      fun _ _ eq => Subtype.ext (C.injective (congrArg Subtype.val eq))
    intro u v eq
    apply (List.map_injective_iff.mpr inj)
    apply s.free
    have e := congrArg C.move eq
    rw [chart_product C,chart_product C,List.map_map,List.map_map] at e
    simpa only [List.map_map] using e
  · obtain ⟨J,hJ,ir⟩ := s.no_common
    exact ⟨J,(represents_iff C).mpr hJ,ir⟩
  obtain ⟨u,hu,y,hy,fixed,small,bad⟩ := s.multiplier
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
  let x := k y
  have hx : x ∈ Ω := C.backward hy
  have eq : h x = y := C.right hy
  have fix : act a x = x := by
    apply C.left.injOn (into a hx) hx
    rw [←C.action _ hx,eq,fixed]
  have diff := C.toChart.transport_deriv (hol F (sub ha)) (into a)
    (fun _ hz => C.action a hz) hx
  rw [fix,mul_comm (deriv h x),eq] at diff
  have same := mul_right_cancel₀ (C.toChart.nonzero hx) diff
  exact ⟨a,ha,x,hx,fix,same ▸ small,same ▸ bad⟩

theorem compare_part (c : Core F K) {s : ℝ} (hs : 0 ≤ s) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, ∀ V ⊆ level F n,
      part (V.image C.move) (scale (h '' K)) s ≤ B * part V (scale K) s := by
  obtain ⟨B,hB,le⟩ := C.scales c
  refine ⟨B^s,Real.rpow_pos_of_pos hB s,fun n V sub => ?_⟩
  unfold part
  rw [Finset.sum_image C.injective.injOn,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  exact (Real.rpow_le_rpow (scale_nonneg _ _) (le n a (sub ha)) hs).trans_eq
    (Real.mul_rpow hB.le (c.pos (sub ha)).le)

theorem preimage_level {T : Finset (Function.End U)} (sub : T ⊆ level H n) :
    ∃ E ⊆ level F n, E.image C.move = T := by
  let E := (level F n).filter (fun x => C.move x ∈ T)
  refine ⟨E,Finset.filter_subset _ _,?_⟩
  ext u
  constructor
  · intro hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    exact (Finset.mem_filter.mp hx).2
  intro hu
  have m := sub hu
  rw [C.level_eq n] at m
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp m
  exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hu⟩,rfl⟩

end CutOverlaps.PlaceSelect.Projective
end

/-! The selection and the full-length conclusions apply to the original unblocked system before the common change of coordinates. -/

noncomputable section
open Set Filter Matrix Topology
open scoped Classical Pointwise
namespace CutOverlaps.PlaceSelect.Projective
open History History.Sets RealMultipliers DistinctPressure.Pressure

variable {A : Type*} {Ω K U : Set ℂ} {f g : A → ℂ → ℂ} {h k : ℂ → ℂ}
    {F : OpenFamily Ω f} {H : OpenFamily U g} {M : Mat} {a : Function.End Ω}
    {G : Finset Mat} {n : ℕ} {E : Finset (Function.End Ω)}

variable [Fintype A] [Nonempty A]

omit [Nonempty A] in
theorem match_chart (C : Change F H h k) (m : Represents h G (letters F)) :
    Match G (letters H) := by
  have eq : (letters F).image C.move = letters H := by
    simpa only [level,pow_one] using (C.level_eq 1).symm
  rw [←eq]
  exact (represents_iff C).mp m

def Retained (F : OpenFamily Ω f) (K : Set ℂ) (h : ℂ → ℂ) : Prop :=
  ∃ r : ℕ, ∀ s : ℝ, 0 ≤ s → ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
    ∃ E ⊆ level F n, OnDomain h E ∧
      B * Z K F s n ≤ ((n:ℝ)+1)^r * part E (scale K) s

theorem retained (C : Change F H h k) (c : Core F K)
    (q : Match G (letters H)) (ir : Irreducible G) (nr : ¬ AllReal Ω f) :
    Retained F K h := by
  obtain ⟨r,main⟩ := full_length q ir (fun y => nr (C.pull_real y)) (C.image c)
  refine ⟨r,fun s hs => ?_⟩
  obtain ⟨B,pB,ev⟩ := main s hs
  obtain ⟨T,pT,bound⟩ := compare_part C c hs
  obtain ⟨D,pD,total⟩ := C.reverse.sums (C.image c) hs
  rw [C.undo c] at total
  refine ⟨B/D/T,by positivity,?_⟩
  filter_upwards [ev] with n good
  obtain ⟨V,sub,sph,keep⟩ := good
  obtain ⟨E,e,rfl⟩ := preimage_level C sub
  refine ⟨E,e,pull_selection C e sph,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ pT]
  calc
    _ ≤ B/D * (D*Z (h '' K) H s n) :=
      mul_le_mul_of_nonneg_left (total n) (by positivity)
    _ = B * Z (h '' K) H s n := by rw [←mul_assoc,div_mul_cancel₀ _ pD.ne']
    _ ≤ _ := keep
    _ ≤ ((n:ℝ)+1)^r * (T * part E (scale K) s) :=
      mul_le_mul_of_nonneg_left (bound n E e) (by positivity)
    _ = _ := by ring

/-- The only coordinate input is a single holomorphic injection and the
determinant-one lifts of the original alphabet in that coordinate. -/
theorem original_chart {o : ℂ} (ho : o ∈ Ω) (hol : AnalyticOnNhd ℂ h Ω) (inj : InjOn h Ω)
    (m : Represents h G (letters F)) (ir : Irreducible G) (nr : ¬ AllReal Ω f) :
    Corridor.Selection G ∧ Retained F (attractor f o) h := by
  let k := Function.invFunOn h Ω
  have chart : RealMultipliers.Chart Ω (h '' Ω) h k := OpenFamily.chart F.op hol inj
  have eq : ∀ i, ∀ z ∈ Ω, conjugate h k f i (h z) = h (f i z) :=
    fun i _ hz => F.words chart [i] hz
  let H := Sim.transported F chart eq
  have C : Change F H h k := ⟨chart,eq⟩
  have q := match_chart C m
  exact ⟨Corridor.allowed q ir,retained C (core F ho) q ir nr⟩

end CutOverlaps.PlaceSelect.Projective
end
