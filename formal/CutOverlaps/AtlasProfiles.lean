import CutOverlaps.AtlasMarkers

/-! Uniform lower bound for detection probability with uniformly random markers. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {q : Pack A} {b : A} {s h N : ℕ}

namespace Dial
variable (p : Dial q i h)

open Draw (shifts)

open Shield (toll)
open Frame (depth)
variable {U₀ : List A} {J₀ : ℕ} {u t : Fin (h+1)}
    {w : Word p.Wheel (m+1)}

open Draw (tick tolls error lead share visit)
variable [Fintype A] (g : Ground F K D I V i r)
variable {R J c H v L : ℕ} {η : ℝ}
variable {ε e S α B δ : ℝ} {M U : ℕ}

def mass (δ : ℝ) (m H N : ℕ) (η : ℝ) :=
  (δ/4)^(m+1) * share H N η / 2

theorem mass_pos (m H N : ℕ) (pos : 0 < η) (cost : 0 < δ) : 0 < mass δ m H N η := by
  unfold mass share
  positivity

variable (tune : Frame.Recipe g α B η (tick g m) c J M ε e S)
include p tune

theorem mass_lower (o : ℂ) (P Q : List A) (cost : 0 < δ)
    (mark : δ ≤ p.μ.real (p.markSet U₀))
    (gap : ∀ T, Frame.Gap φ I (P ++ (U₀ ++ T)) (Q ++ (U₀ ++ T)) α B (period v))
    (enough : 2*((R:ℝ)+1)*L ≤ ((m:ℝ)+1)*bits ‖r‖) (live : n ≤ L*h)
    (small : tolls g m ≤ n) (early : error g m ≤ n) (pad : 4*J ≤ h)
    (freq : Frequent q φ D R n η) (hn : 1 ≤ n) (short : ∀ a, (q.word a).length ≤ N*n)
    (delay : h ≤ N*n) (high : Frame.charge φ P + lead g N m R c J*n ≤ v)
    (fine : period U ≤ e*period v) :
    mass δ m (tick g m) N η ≤ (Scan.law q (m+1)).real
      (successful q φ o (m+1) U (e*period v) (η/8/Walk.scale M) P Q) := by
  let T := successful q φ o (m+1) U (e*period v) (η/8/Walk.scale M) P Q
  have pos : 0 ≤ share (tick g m) N η := by
    have := tune.cost
    unfold share
    positivity
  have stable : ∀ u v, q.row u = q.row v → (u ∈ T ↔ v ∈ T) := by
    intro u v eq
    simp only [T,successful,mem_setOf_eq,eq]
  refine p.pay cost.le mark pad T stable pos ?_
  intro w hw
  have hgap : Frame.Gap φ I (p.head P w) (p.head Q w) α B (period v) := by
    obtain ⟨rest,eq⟩ := (p.ready_at hw 0).1
    rw [head,head,eq]
    exact gap rest
  have keep (t : Fin (h+1)) (k : ℕ) (early : t.val < h/2) (large : J ≤ k)
      (good : Good q φ D η k) (hit : Clock.crossing c (tick g m) v k (p.level φ r P w t)) :
      t ∈ p.success T w := by
    have late : J ≤ p.power w t := by
      have := (p.ready_at hw 0).2.1
      unfold power
      omega
    change _ ∈ T ∨ _ ∈ T
    simp only [T,successful,mem_setOf_eq,p.straight P hw early.le,p.straight Q hw early.le,
      p.next P hw early,p.next Q hw early]
    exact tune.pair g q o hgap hit late large good fine
  have visit_all := visit freq (p.level φ r P w) (p.one_tick g P hw)
    (p.reaches g P hw enough live small) (p.room g P hw hn short early high)
    (p.success T w) keep
  have big : (h:ℝ)+1 ≤ ((N:ℝ)+1)*n := by
    linarith only [show (h:ℝ) ≤ N*n by exact_mod_cast delay,show (1:ℝ) ≤ n by exact_mod_cast hn]
  apply (mul_le_mul_of_nonneg_left big pos).trans
  rw [share,←mul_assoc,←div_div,div_mul_cancel₀ _ (by positivity),
    div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity)).mpr visit_all

end Dial

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! A positive detection probability for each node, independent of the growing marker length. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled

variable {A : Type} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {q : Pack A} {b : A} {s h N : ℕ}
variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

def Prepared (q : Pack A) (i : A) (N n s h : ℕ) : Prop :=
  Nonempty (Uniform q i s h) ∧
    (∀ a, n ≤ (q.word a).length ∧ (q.word a).length ≤ N*n) ∧
    Dictionary.price q.ν id ≤ N*n

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem Dial.bounded (p : Dial q i h) (short : ∀ a, (q.word a).length ≤ N*n) :
    h ≤ N*n := by
  obtain ⟨x⟩ := p.live
  have bound := short (p.read (x, Fin.last h))
  rw [p.word] at bound
  simp only [List.length_append,List.length_replicate,Fin.val_last] at bound
  omega

variable (g : Ground F K D I V i r)
variable {R J v L d : ℕ} {η e β B : ℝ}

variable {Q : ℕ → Pack A} {n₀ s₀ h₀ : ℕ → ℕ} {z : ℂ}
include g

theorem fixed (marker : Frame.Marker φ K b z) (d : ℕ) (pb : 0 < B) (pos : 0 < η)
    (pn : Tendsto n₀ atTop atTop) (ps : Tendsto s₀ atTop atTop)
    (low : ∀ᶠ j in atTop, n₀ j ≤ L*h₀ j)
    (made : ∀ᶠ j in atTop, Prepared (Q j) i N (n₀ j) (s₀ j) (h₀ j))
    (freq : ∀ᶠ j in atTop, Frequent (Q j) φ D R (n₀ j) η) :
    ∃ m H : ℕ, ∃ e β : ℝ, 0 < e ∧ 0 < β ∧ β ≤ 1 ∧
    ∀ᶠ j in atTop, Focus (Q j) φ I (Frame.node r z d) B e β (m+1) (H*n₀ j) := by
  obtain ⟨m,enough⟩ := Draw.travel g R L
  obtain ⟨c,J,M,ε,e,S,tune⟩ :=
    Frame.recipe g (by norm_num : (0:ℝ) < 1/4) pb pos (Draw.tick g m)
  obtain ⟨a,ready⟩ := (marks_all g marker d pb).exists
  let δ := ((Fintype.card A:ℝ)^a)⁻¹
  have price : 0 < δ := by unfold δ; positivity
  let H := Draw.lead g N m R c J + 1
  let γ := η/8/Walk.scale M
  let β := min 1 (Dial.mass δ m (Draw.tick g m) N η * γ)
  have pg : 0 < γ := div_pos (by positivity) (Walk.scale_pos M)
  refine ⟨m,H,e,β,tune.fine,lt_min one_pos (mul_pos (Dial.mass_pos _ _ _ pos price) pg),
    min_le_left _ _,?_⟩
  filter_upwards [low,made,freq,pn.eventually (eventually_ge_atTop 1),
    pn.eventually (Clock.nat_large (Draw.tolls g m)),
    pn.eventually (Clock.nat_large (Draw.error g m)),
    pn.eventually (Clock.period_small tune.fine),
    ps.eventually (eventually_ge_atTop a),
    pn.eventually (eventually_ge_atTop (L*(4*J)))] with j lo prep fr nn budget fee fine wide large
  obtain ⟨⟨p⟩,length,_⟩ := prep
  intro o v U reach P Q' high close k gap
  have pl : 0 < L := Nat.pos_of_ne_zero (by intro eq; rw [eq,zero_mul] at lo; omega)
  have pad : 4*J ≤ h₀ j := Nat.le_of_mul_le_mul_left (large.trans lo) pl
  let u := mark i b a k.val
  have len : u.length = a := by
    have small := ready.1
    simp [u,mark]
    omega
  have cost : δ ≤ p.draw.μ.real (p.draw.markSet u) := by
    have c := p.prefixes u (len.le.trans wide)
    rw [len] at c
    exact c
  have hi := p.draw.bounded (fun a => (length a).2)
  have pay : Frame.charge φ P + Draw.lead g N m R c J*n₀ j ≤ v := by
    rw [← Nat.cast_mul]
    exact (add_le_add le_rfl (Nat.cast_le.mpr
      (Nat.mul_le_mul_right (n₀ j) (Nat.le_succ _)))).trans high
  have end' : period U ≤ e*period v := by
    have sm := Jet.anti (show v+n₀ j ≤ U by
      exact (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (show 0 < H by unfold H; omega)) v).trans reach)
    rw [Clock.split_period,mul_comm] at sm
    exact sm.trans (mul_le_mul_of_nonneg_right fine (period_pos _).le)
  have marked := ready.2 P Q' _ (period_pos _) close k gap
  exact ⟨γ,(min_le_right _ _).trans (mul_le_mul_of_nonneg_right
    (p.draw.mass_lower g tune o P Q' price cost marked enough lo budget fee pad fr nn
      (fun a => (length a).2) hi pay end') pg.le)⟩

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! The clock posterior estimate for independent uniform markers and arbitrary residual words. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled

variable {A : Type} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {q : Pack A} {b : A} {N : ℕ}
variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

open Clock (totalDepth)
variable (p : Normal F K D I V i r)
    {L C : ℕ} {τ : ℝ} {s h : ℕ → ℕ}
    {Z₀ : ℕ → Type} (Q : ℕ → Pack A) (n₀ : ℕ → ℕ)

theorem rows (pn : Tendsto n₀ atTop atTop) (ps : Tendsto s atTop atTop)
    (low : ∀ᶠ j in atTop, n₀ j ≤ L*h j)
    (prep : ∀ᶠ j in atTop, Prepared (Q j) i N (n₀ j) (s j) (h j))
    (C : ℕ) (pt : 0 < τ) :
    Rows p Q n₀ (fun j => width (Q j) φ) C τ := by
  obtain ⟨b,z,chosen⟩ := Scan.marker p
  obtain ⟨g⟩ := Disks.ground p
  obtain ⟨J,cap⟩ := width_bound p
  let P := g.P*N
  let ρ := speed g/2
  have pr := half_pos (speed_pos g)
  have system : ∀ᶠ j in atTop, Costs (Q j) φ I (distortion g) (2*ρ*n₀ j) (P*n₀ j) := by
    filter_upwards [prep] with j q
    rw [show 2*ρ = speed g by unfold ρ;ring]
    exact costs (Q j) g (fun x => (q.2.1 x).1) (fun x => (q.2.1 x).2)
  obtain ⟨R,η,pη,good⟩ := at_all_scales p (distortion g) P pr
  have freq : ∀ᶠ j in atTop, Frequent (Q j) φ D R (n₀ j) η := by
    filter_upwards [system,pn.eventually good] with j costs sure
    exact sure _ costs
  obtain ⟨M,pm,deep⟩ := Clock.large_multiplier (totalDepth P C) pr
  obtain ⟨U,pu,cheap⟩ := Clock.large_multiplier N (by positivity : 0 < τ/4)
  have slack : (N:ℝ) ≤ τ/4*U := by rw [mul_comm]; linarith only [cheap]
  obtain ⟨d,_,use⟩ := accuracy g (totalDepth P C*(2*U))
  let w := Frame.node r z d
  have loc (j) : w j ∈ I := chosen.location g j
  obtain ⟨B,pB,acc⟩ := use w (Frame.distinct g chosen.2.1 d) loc
  obtain ⟨m,H,e,β,pe,pb,ub,ready⟩ := fixed g chosen d pB pη pn ps low prep freq
  obtain ⟨a,b₀,width,precise,layers⟩ := tune pB pe pt C (2*d)
  refine rows_all p cap pn pr pt C N P (prep.mono fun _ h => h.2.2) system
    loc pB precise slack pu deep pm width layers pb ub ?_
    (prep.mono fun _ h a => (h.2.1 a).1) ready
  obtain ⟨u,hu⟩ := eventually_atTop.mp acc
  filter_upwards [eventually_ge_atTop u] with y hy
  intro l t ht h
  apply (hu (t*y) (hy.trans (Nat.le_mul_of_pos_left _ ht))).mono
  rw [←Nat.mul_assoc _ t, Nat.mul_assoc (totalDepth P C) (2*U) t]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)

theorem complete (label : ∀ j, (Q j).R → Z₀ j) {δf δr : ℝ}
    (pn : Tendsto n₀ atTop atTop) (ps : Tendsto s atTop atTop)
    (low : ∀ᶠ j in atTop, n₀ j ≤ L*h j)
    (prep : ∀ᶠ j in atTop, Prepared (Q j) i N (n₀ j) (s j) (h j))
    (pt : 0 < τ)
    (ft : ∀ c : ℕ, ∀ᶠ i in atTop,
      LowCost (Q i) φ I (label i) (c*n₀ i) ((δf+τ)*n₀ i))
    (rt : ∀ l : ℕ, 0 < l → ∀ᶠ i in atTop, Reverse (Q i) φ I (label i) l (C*l*n₀ i) ((δr+τ)*l*n₀ i)) :
    ∃ r : ℕ, ∀ᶠ i in atTop, ∀ v : ℕ, r*n₀ i ≤ v →
      FromLeft (Q i) p (label i) v ≤ (δf + δr + 5*τ)*n₀ i :=
  single p Q n₀ label pt pn ft rt (rows p Q n₀ pn ps low prep C pt)

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! Rescale by the given positive lower length bound. The square-root marker and the linear clock are exactly as in the paper. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled

def markerSize (n : ℕ) := ⌈Real.sqrt n⌉₊
def clockSize (ε : ℝ) (n : ℕ) := ⌊ε*n⌋₊
def unit (B n : ℕ) := ⌈(n:ℝ)/B⌉₊

theorem marker_large : Tendsto markerSize atTop atTop :=
  tendsto_nat_ceil_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem clock_large {ε : ℝ} (pos : 0 < ε) :
    ∃ L : ℕ, ∀ᶠ n in atTop, n ≤ L * clockSize ε n := by
  obtain ⟨L,l⟩ := exists_nat_gt (2/ε)
  refine ⟨L,?_⟩
  filter_upwards [eventually_ge_atTop L] with n large
  have h₁ := mul_le_mul_of_nonneg_right ((div_lt_iff₀ pos).mp l).le (Nat.cast_nonneg n)
  have h₂ := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (ε*n)).le (Nat.cast_nonneg L)
  unfold clockSize
  have z : (n:ℝ) ≤ L*(⌊ε*n⌋₊:ℝ) := by
    linarith only [h₁,h₂,show (L:ℝ) ≤ n by exact_mod_cast large]
  exact_mod_cast z

theorem unit_spec {B : ℕ} (pb : 0 < B) (n : ℕ) :
    n ≤ B * unit B n ∧ B * unit B n ≤ n+B ∧ unit B n ≤ n := by
  have b : 0 < (B:ℝ) := by exact_mod_cast pb
  have h₁ := (div_le_iff₀ b).mp (Nat.le_ceil ((n:ℝ)/B))
  have h₂ := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)/B)).le b.le
  rw [add_mul,div_mul_cancel₀ _ b.ne',one_mul] at h₂
  unfold unit
  refine ⟨?_,?_,Nat.ceil_le.mpr ?_⟩
  · rw [Nat.mul_comm]
    exact_mod_cast h₁
  · rw [Nat.mul_comm]
    exact_mod_cast h₂
  exact div_le_self (by positivity) (by exact_mod_cast pb)

theorem unit_large {B : ℕ} (pb : 0 < B) : Tendsto (unit B) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (B*k)] with n large
  exact Nat.le_of_mul_le_mul_left (large.trans (unit_spec pb n).1) pb

theorem choose_unit {c : ℝ} (pos : 0 < c) :
    ∃ B : ℕ, 0 < B ∧ ∀ᶠ n in atTop, (unit B n : ℝ) ≤ c*n := by
  obtain ⟨B,high⟩ := exists_nat_gt (2/c)
  have pb : 0 < B := by exact_mod_cast (show (0:ℝ) < B by exact (by positivity : 0 < 2/c).trans high)
  refine ⟨B,pb,?_⟩
  filter_upwards [eventually_ge_atTop B] with n large
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < B by positivity)
  have bound : (B:ℝ)*unit B n ≤ (n:ℝ)+B := by exact_mod_cast (unit_spec pb n).2.1
  have high' := mul_le_mul_of_nonneg_right ((div_lt_iff₀ pos).mp high).le (Nat.cast_nonneg n)
  linarith only [bound,high',show (B:ℝ) ≤ n by exact_mod_cast large]

theorem absorb {τ : ℝ} (pos : 0 < τ) (c : ℝ) : ∀ᶠ n : ℕ in atTop, c ≤ τ*n := by
  filter_upwards [Clock.nat_large (c/τ)] with n high
  rw [mul_comm]
  exact (div_le_iff₀ pos).mp high

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! Arbitrary translated grids and their cost relative to the good grid. Both coordinates can be translated independently. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {q : Pack A} {b : A} {s h N : ℕ}

variable [Fintype A] (q : Pack A) (p : Normal F K D I V i r)

/-- The two real coordinates of the coded point after translation by o. -/
def coordinates (o : ℂ) : Coding q.R Bool where
  value x j := (q.code p).value x j + cond j o.im o.re
  measurable j := ((q.code p).measurable j).add_const _
  bound := (q.code p).bound + ‖o‖
  bounded x j := (abs_add_le _ _).trans (add_le_add ((q.code p).bounded x j) (by
    cases j
    · exact Complex.abs_re_le_norm o
    exact Complex.abs_im_le_norm o))
  future x y h := by rw [(q.code p).future x y h]

def translated (v : ℕ) (o : ℂ) := (coordinates q p o).cell 0 v

theorem translated_iff (v : ℕ) (o : ℂ) (x y : Path q.R) :
    y ∈ (translated q p v o).atPoint x ↔
      pairDigit v (q.point φ y + o) = pairDigit v (q.point φ x + o) := by
  rw [translated,Coding.cell_iff]
  simp only [coordinates,q.coords p,Bool.forall_bool,cond_true,cond_false,pairDigit,
    Complex.add_re,Complex.add_im,Prod.mk.injEq]

def posterior {X : Type} (L : q.R → X) (v : ℕ) (o : ℂ) :=
  entropy q.paths univ (symbol L) (translated q p v o)

theorem posterior_nonneg {X : Type} (L : q.R → X) (v : ℕ) (o : ℂ) :
    0 ≤ posterior q p L v o :=
  entropy_nonneg q.paths MeasurableSet.univ _ _

theorem posterior_le {X : Type} (L : q.R → X) (v : ℕ) (o : ℂ) :
    posterior q p L v o ≤ FromLeft q p L v + 8 := by
  refine (Shared.signal q.paths _ _ (q.location p v)).trans (add_le_add
    (entropy_mono q.paths MeasurableSet.univ _ (snd _ _)) ?_)
  refine (Scan.read q p (k:=2) ?_).trans (by norm_num)
  intro x y eq
  rw [translated_iff] at eq
  rw [show (2:ℝ)^2=4 by norm_num]
  exact Walk.grid_close v o eq.symm

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! Jointly arbitrary middle and end words, with the paper's marker, clock and positive linear lower length bound. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled

variable {A : Type} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {q : Pack A} {b : A} {s h N : ℕ}
variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

variable {ε c C E δf δr τ : ℝ} {Z₀ : ℕ → Type}
    {Q : ℕ → Pack A} {label : ∀ n, (Q n).R → Z₀ n}

/-- Packet assumptions in §5.5, with the fixed constants supplied before n. -/
structure Packets (Q : ℕ → Pack A) (i : A) (ε c C E : ℝ) : Prop where
  positive : 0 < ε
  slope : 0 < c
  packets : ∀ᶠ n in atTop, Nonempty (Uniform (Q n) i (markerSize n) (clockSize ε n))
  lengths : ∀ᶠ n in atTop, ∀ a,
    c*n ≤ (((Q n).word a).length:ℝ) ∧ (((Q n).word a).length:ℝ) ≤ C*n
  entropy : ∀ᶠ n in atTop, Dictionary.price (Q n).ν id ≤ E*n

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem Packets.ready (data : Packets Q i ε c C E) :
    ∃ B L N : ℕ, 0 < B ∧
      (∀ᶠ n in atTop, unit B n ≤ L * clockSize ε n) ∧
      (∀ᶠ n in atTop, Prepared (Q n) i N (unit B n) (markerSize n) (clockSize ε n)) := by
  obtain ⟨B,pb,b⟩ := choose_unit data.slope
  obtain ⟨L,l⟩ := clock_large data.positive
  obtain ⟨N,upper⟩ := exists_nat_gt (max C E)
  refine ⟨B,L,N*B,pb,?_,?_⟩
  · filter_upwards [l] with n hn
    exact (unit_spec pb n).2.2.trans hn
  filter_upwards [b,data.packets,data.lengths,data.entropy] with n lower packet limits cost
  have cap : (N:ℝ)*n ≤ ((N*B:ℕ):ℝ)*unit B n := by
    rw [Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (unit_spec pb n).1) (Nat.cast_nonneg N)
  have expense := (mul_le_mul_of_nonneg_right ((le_max_right C E).trans upper.le)
    (Nat.cast_nonneg n)).trans cap
  refine ⟨packet,?_,cost.trans expense⟩
  intro a
  have size := (limits a).2.trans ((mul_le_mul_of_nonneg_right
    ((le_max_left C E).trans upper.le) (Nat.cast_nonneg n)).trans cap)
  exact ⟨Nat.cast_le.mp (lower.trans (limits a).1),by exact_mod_cast size⟩

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! Conditional entropy when the independently sampled translation is also read. Measurability and integrability hold for every Borel probability translation law. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {q : Pack A} {b : A} {s h N : ℕ}

variable [Fintype A] (q : Pack A) (p : Normal F K D I V i r)

theorem relation_measurable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableEq Z] (f : ℂ × Y → Z) (m : Measurable f) :
    MeasurableSet {w : (ℂ × Y) × Y | f (w.1.1,w.2) = f w.1} :=
  measurableSet_eq_fun (m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    (m.comp measurable_fst)

include p in
theorem grid_measurable (v : ℕ) : Measurable (fun w : ℂ × Path q.R =>
    pairDigit v (q.point φ w.2 + w.1)) := by
  have re : Measurable (fun x => (q.point φ x).re) := by
    simpa only [q.coords p,cond_false] using (q.code p).measurable false
  have im : Measurable (fun x => (q.point φ x).im) := by
    simpa only [q.coords p,cond_true] using (q.code p).measurable true
  have x := (re.comp measurable_snd).add (Complex.measurable_re.comp (measurable_fst (β:=Path q.R)))
  have y := (im.comp measurable_snd).add (Complex.measurable_im.comp (measurable_fst (β:=Path q.R)))
  exact (((x.add_const 0).div_const (period v)).floor).prodMk
    (((y.add_const 0).div_const (period v)).floor)

variable {X : Type} (L : q.R → X) (v : ℕ)

theorem posterior_measurable : Measurable (posterior q p L v) := by
  let T := {w : (ℂ × Path q.R) × Path q.R | w.2 ∈ (translated q p v w.1.1).atPoint w.1.2}
  let U := {w : (ℂ × Path q.R) × Path q.R | w.2 ∈ (symbol L).atPoint w.1.2}
  have mt : MeasurableSet T := by
    simp only [T,translated_iff]
    exact relation_measurable _ (grid_measurable q p v)
  have mu : MeasurableSet U := by
    let B := {s : q.R × q.R | L s.1 = L s.2}
    have obs : Measurable (fun w : (ℂ × Path q.R) × Path q.R => (w.2 0,w.1.2 0)) :=
      ((measurable_pi_apply _).comp measurable_snd).prodMk
        ((measurable_pi_apply _).comp (measurable_snd.comp measurable_fst))
    exact obs (B.toFinite.measurableSet)
  have one (P : ℂ → Cells (Path q.R)) (m : MeasurableSet
        {w : (ℂ × Path q.R) × Path q.R | w.2 ∈ (P w.1.1).atPoint w.1.2}) :
      Measurable (fun w : ℂ × Path q.R => pointCost q.paths univ (P w.1) w.2) := by
    simp only [pointCost,univ_inter]
    exact (Real.measurable_log.comp
      (measurable_measure_prodMk_left (ν := q.paths) m).ennreal_toReal).neg.div_const _
  have all : Measurable (fun w : ℂ × Path q.R =>
      score q.paths univ (symbol L) (translated q p v w.1) w.2) := by
    exact (one (fun o => (translated q p v o).pair (symbol L)) (mt.inter mu)).sub
      (one (translated q p v) mt)
  unfold posterior entropy
  simp only [setIntegral_univ]
  exact (all.stronglyMeasurable.integral_prod_right' (ν := q.paths)).measurable

theorem posterior_integrable (ν : Measure ℂ) [IsProbabilityMeasure ν] :
    Integrable (posterior q p L v) ν := by
  refine (integrable_const (FromLeft q p L v+8)).mono'
    (posterior_measurable q p L v).aestronglyMeasurable ?_
  filter_upwards with o
  rw [Real.norm_eq_abs,abs_of_nonneg (posterior_nonneg q p L v o)]
  exact posterior_le q p L v o

def revealed (ν : Measure ℂ) := ∫ o, posterior q p L v o ∂ν

theorem revealed_le (ν : Measure ℂ) [IsProbabilityMeasure ν] :
    revealed q p L v ν ≤ FromLeft q p L v + 8 := by
  have h := integral_mono (posterior_integrable q p L v ν)
    (integrable_const _) (posterior_le q p L v)
  simpa only [revealed,integral_const,probReal_univ,one_smul] using h

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! Real exponential report accuracies and sublinear errors, with rescaling to the chosen unit. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled

variable {A : Type} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {q : Pack A} {b : A} {s h N : ℕ}

variable {ε c C E δf δr τ : ℝ} {Z₀ : ℕ → Type}
    {Q : ℕ → Pack A} {label : ∀ n, (Q n).R → Z₀ n}

/-- The report may depend on the accuracy, on n and on the permitted slack. -/
def Supplies (Q : ℕ → Pack A) (label : ∀ n, (Q n).R → Z₀ n)
    (φ : A → ℂ → ℂ) (I : Set ℂ) (δf : ℝ) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ τ > 0, ∀ᶠ n in atTop,
    ∃ P : (Q n).R → ℕ,
      (∀ a b, P a = P b → ∀ z ∈ I,
        dist ((Q n).map φ a z) ((Q n).map φ b z) ≤ tolerance (C*n)) ∧
      entropy (Q n).paths univ (symbol P) (symbol (label n)) ≤ (δf+τ)*n

/-- Reverse accuracy has a single multiplier, independent of the row length. -/
def Requires (Q : ℕ → Pack A) (label : ∀ n, (Q n).R → Z₀ n)
    (φ : A → ℂ → ℂ) (I : Set ℂ) (δr : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 0 < l → ∀ τ > 0, ∀ᶠ n in atTop,
    ∀ R : Word (Q n).R l → ℕ,
      (∀ a b, R a = R b → ∀ z ∈ I, dist (RealMultipliers.word φ ((Q n).row a) z)
        (RealMultipliers.word φ ((Q n).row b) z) ≤ tolerance (C*l*n)) →
      l * Dictionary.price (Q n).ν (label n) - (δr+τ)*l*n ≤ Dictionary.price (law (Q n) l) R

theorem Supplies.scaled (f : Supplies Q label φ I δf) (df : 0 ≤ δf)
    {B : ℕ} (pb : 0 < B) (pos : 0 < τ) (d : ℕ) :
    ∀ᶠ n in atTop, LowCost (Q n) φ I (label n) (d*unit B n)
      ((B*δf+B*τ)*unit B n) := by
  filter_upwards [f (d+1) (by positivity) τ pos] with n fn
  obtain ⟨P,acc,bill⟩ := fn
  refine ⟨P,?_,bill.trans ?_⟩
  · intro a b h z hz
    refine (acc a b h z hz).trans (tolerance_anti ?_)
    rw [Nat.cast_mul]
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (Nat.cast_le.mpr (unit_spec pb n).2.2)
      (Nat.cast_nonneg _) (by positivity)
  have sm : (n:ℝ) ≤ B*(unit B n:ℝ) := by exact_mod_cast (unit_spec pb n).1
  exact (mul_le_mul_of_nonneg_left sm (by positivity : 0 ≤ δf+τ)).trans_eq (by ring)

theorem Requires.scaled (rev : Requires Q label φ I δr) (dr : 0 ≤ δr)
    {B : ℕ} (pb : 0 < B) (pos : 0 < τ) :
    ∃ C : ℕ, ∀ l : ℕ, 0 < l → ∀ᶠ n in atTop, Reverse (Q n) φ I (label n) l
      (C*l*unit B n) ((B*δr+B*τ)*l*unit B n) := by
  obtain ⟨c,pc,req⟩ := rev
  obtain ⟨C,hc⟩ := exists_nat_gt c
  refine ⟨C*B,?_⟩
  intro l pl
  filter_upwards [req l pl τ pos] with n hn
  intro R acc
  have sm : (n:ℝ) ≤ B*(unit B n:ℝ) := by exact_mod_cast (unit_spec pb n).1
  refine le_trans (sub_le_sub_left ?_ _) (hn R ?_)
  · exact (mul_le_mul_of_nonneg_left sm
      (by positivity : 0 ≤ (δr+τ)*l)).trans_eq (by ring)
  intro a b h z hz
  refine (acc a b h z hz).trans (tolerance_anti ?_)
  push_cast
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg l)) sm
    (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! Uniform quantitative form of §5.5.1 at all fine levels simultaneously. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled

variable {A : Type} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {q : Pack A} {b : A} {s h N : ℕ}
variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

variable {ε c C E δf δr τ : ℝ} {Z₀ : ℕ → Type}
    {Q : ℕ → Pack A} {label : ∀ n, (Q n).R → Z₀ n}

variable (p : Normal F K D I V i r) (data : Packets Q i ε c C E)
    (df : 0 ≤ δf) (dr : 0 ≤ δr)
    (f : Supplies Q label φ I δf) (rev : Requires Q label φ I δr)

include data df dr f rev

theorem clock_bound (pt : 0 < τ) :
    ∃ R : ℕ, ∀ᶠ n in atTop, ∀ v : ℕ, R*n ≤ v →
      FromLeft (Q n) p (label n) v + 8 ≤ (δf+δr+τ)*n := by
  obtain ⟨B,L,N,pb,clock,steps⟩ := data.ready
  let η := τ/10
  have pe : 0 < η := by unfold η; positivity
  obtain ⟨C',back⟩ := rev.scaled dr pb pe
  obtain ⟨R,rows⟩ := complete p Q (unit B) label (unit_large pb) marker_large clock steps
    (by positivity : 0 < (B:ℝ)*η) (f.scaled df pb pe) back
  refine ⟨R,?_⟩
  filter_upwards [rows,absorb (by positivity : 0 < τ/2)
    ((δf+δr+5*η)*B + 8)] with n hn small
  intro v large
  have high := (Nat.mul_le_mul_left R (unit_spec pb n).2.2).trans large
  have rhs : (B:ℝ)*unit B n ≤ (n:ℝ)+B := by exact_mod_cast (unit_spec pb n).2.1
  have h := mul_le_mul_of_nonneg_left rhs (by positivity : 0 ≤ δf+δr+5*η)
  have eq : 5*η = τ/2 := by unfold η; ring
  linarith only [hn v high,small,h,congrArg (fun x : ℝ => x*n) eq]

theorem clock_all (pt : 0 < τ) :
    ∃ R : ℕ, ∀ᶠ n in atTop, ∀ v : ℕ, R*n ≤ v → ∀ o : ℂ,
      posterior (Q n) p (label n) v o ≤ (δf+δr+τ)*n := by
  obtain ⟨R,all⟩ := clock_bound p data df dr f rev pt
  refine ⟨R,?_⟩
  filter_upwards [all] with n hn
  exact fun v hv o => (posterior_le _ p _ v o).trans (hn v hv)

end Sampled
end CutOverlaps.History.Sets.Scan
end
