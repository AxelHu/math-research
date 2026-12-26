import CutOverlaps.HistoryDiskReverse
import CutOverlaps.HistorySetsSpelling

/-! Recover actual products with their spelling multiplicities forgotten. Both the label cost and the revealed suffix refer to the maps on the domain. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Disks.Reading
open Cells Dictionary Phase Components RealMultipliers Ground
open Sets

variable {A : Type} {φ : A → ℂ → ℂ} {Ω I K V : Set ℂ} {D : ℝ} {r : ℂ}
    {F : OpenFamily Ω φ} {i : A} {s n m : ℕ}
    {O L : Type} {Y : Type*} [Fintype O] [MeasurableSpace O] [MeasurableSingletonClass O]

def observed (F : OpenFamily Ω φ) (a : List A) (W : O → List A) (x : O) :=
  Sets.read F (W x ++ a)

def suffixMap (F : OpenFamily Ω φ) (S : O → List A) (x : O) :=
  Sets.read F (S x)

theorem congruent (F : OpenFamily Ω φ) (b u a w w' t t' : List A)
    (same : Sets.read F (w ++ a) = Sets.read F (w' ++ a))
    (sameT : Sets.read F t = Sets.read F t') (z : ℂ) (hz : z ∈ Ω) :
    RealMultipliers.word φ (encoded b a u w t) z =
      RealMultipliers.word φ (encoded b a u w' t') z := by
  have rep (x y : List A) : Sets.read F (encoded b a u x y) =
      Sets.read F b * (Sets.read F a * (Sets.read F u *
        (Sets.read F (x ++ a) * Sets.read F y))) := by
    simp only [encoded,Sets.read_append,mul_assoc]
  rw [←Sets.read_word F _ hz,←Sets.read_word F (encoded b a u w' t') hz,
    rep,rep,same,sameT]

variable [Fintype A]

theorem quotient (p : Normal F K D I V i r) (a : List A) (B : Fin s → List A)
    (b E H T : ℕ)
    (one : ∀ (X L : Type) [Finite X] (μ : Measure O) [IsProbabilityMeasure μ]
      (j : O → Fin s) (x : O → X) (U S : O → List A)
      (W : X → List A) (R : X → L) (P : O → Y),
      Route.Uniform μ j (fun u => (S u,x u)) →
      (∀ z, (W z).length ≤ b) → Stable φ I a W R E →
      (∀ u, (U u).length ≤ H) → (∀ u, (S u).length ≤ H) →
      (∀ v u, P v = P u →
        Close φ I (encoded (U v) a (B (j v)) (W (x v)) (S v))
          (encoded (U u) a (B (j u)) (W (x u)) (S u)) (period T)) →
      entropy μ univ (label (R ∘ x)) (label (fun u => (P u,S u,j u))) ≤
        Dictionary.price μ x / s + feeStamp n)
    (μ : Measure O) [IsProbabilityMeasure μ] (j : O → Fin s)
    (U S W : O → List A) (R : O → L) (P : O → Y)
    (fair : Route.Uniform μ j (fun u => (suffixMap F S u,observed F a W u)))
    (short : ∀ z, (W z).length ≤ b) (stable : Stable φ I a W R E)
    (outer : ∀ u, (U u).length ≤ H) (inner : ∀ u, (S u).length ≤ H)
    (acc : ∀ v u, P v = P u →
        Close φ I (encoded (U v) a (B (j v)) (W v) (S v))
          (encoded (U u) a (B (j u)) (W u) (S u)) (period T)) :
    entropy μ univ (label R) (label (fun u => (P u,suffixMap F S u,j u))) ≤
      Dictionary.price μ (observed F a W) / s + feeStamp n := by
  letI : Nonempty O := nonempty_of_isProbabilityMeasure μ
  let X := observed F a W
  let Z := suffixMap F S
  let x := Function.invFun X ∘ X
  let tail := S ∘ Function.invFun Z ∘ Z
  have hx (o) : X (x o) = X o := Function.invFun_eq (Set.mem_range_self o)
  have hz (o) : Sets.read F (tail o) = Z o :=
    Function.invFun_eq (show Z o ∈ range Z from Set.mem_range_self o)
  have fair' : Route.Uniform μ j (fun u => (tail u,x u)) :=
    fair.map (fun z => (S (Function.invFun Z z.1),Function.invFun X z.2))
  have price : Dictionary.price μ x = Dictionary.price μ X := by
    have e : label x = label X := by
      refine Cells.ext fun u => ?_
      ext v
      change x v = x u ↔ X v = X u
      exact ⟨fun h => (hx v).symm.trans ((congrArg X h).trans (hx u)),
        fun h => congrArg (Function.invFun X) h⟩
    rw [Dictionary.price,Dictionary.price,e]
  have lab : R ∘ x = R := by
    funext u
    apply stable
    intro z h
    rw [←Sets.read_word F _ (p.base h),←Sets.read_word F (W u ++ a) (p.base h),
      show Sets.read F (W (x u) ++ a) = Sets.read F (W u ++ a) from hx u,dist_self]
    exact (period_pos E).le
  have read (o z) (h : z ∈ I) :=
    congruent F (U o) (B (j o)) a (W (x o)) (W o) (tail o) (S o) (hx o) (hz o)
      z (p.base h)
  have cost := one O L μ j x U tail W R P fair' short stable outer (fun _ => inner _)
    (fun v u h z hz => by rw [read _ z hz,read _ z hz]; exact acc v u h z hz)
  rw [lab,price] at cost
  refine (entropy_mono μ MeasurableSet.univ _ ?_).trans cost
  intro u v hv
  change (P v,Z v,j v) = (P u,Z u,j u) at hv
  change (P v,tail v,j v) = (P u,tail u,j u)
  simp only [Prod.mk.injEq] at hv ⊢
  exact ⟨hv.1,congrArg (S ∘ Function.invFun Z) hv.2.1,hv.2.2⟩

end CutOverlaps.History.Disks.Reading
end

/-! Real length multipliers and real exterior scale for map-valued recovery. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Disks.Reading
open Cells Dictionary Phase Components RealMultipliers Ground
open Sets

variable {A : Type} {φ : A → ℂ → ℂ} {Ω I K V : Set ℂ} {D : ℝ} {r : ℂ}
    {F : OpenFamily Ω φ} {i : A} {s n m : ℕ}
    {O L : Type} {Y : Type*} [Fintype O] [MeasurableSpace O] [MeasurableSingletonClass O]

variable [Fintype A]

/-- Proposition 5.4.1. Here W, S and U are arbitrary finite spellings,
X = W Dₙ. Only the maps X and S are used in the information terms.
The uniformity of j conditional on (S,X) suffices. -/
theorem reverse (p : Normal F K D I V i r) {θ : ℝ} (pos : 0 < θ)
    (hs : 0 < s) (C₀ C₁ : ℝ) :
    ∃ J : ℕ, 0 < J ∧ ∃ B : Fin s → List A, (∀ j, (B j).length = J) ∧
    Function.Injective B ∧ ∀ C₂ : ℝ, ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ᶠ n : ℕ in atTop,
      let a := anchor i θ n
      ∀ u : ℝ, 1 ≤ u → ∀ (O L Y : Type) [Fintype O] [MeasurableSpace O]
        [MeasurableSingletonClass O] (μ : Measure O) [IsProbabilityMeasure μ]
        (j : O → Fin s) (U S W : O → List A) (R : O → L) (P : O → Y),
      Route.Uniform μ j (fun z => (suffixMap F S z,observed F a W z)) →
      (∀ z, ((W z).length:ℝ) ≤ C₀*n) →
      (∀ x y, Close φ I (W x ++ a) (W y ++ a) (tolerance (C₁*n)) → R x = R y) →
      (∀ z, ((U z).length:ℝ) ≤ C₂*u*n) → (∀ z, ((S z).length:ℝ) ≤ C₂*u*n) →
      (∀ x y, P x = P y →
        Close φ I (encoded (U x) a (B (j x)) (W x) (S x))
          (encoded (U y) a (B (j y)) (W y) (S y)) (tolerance (C₃*u*n))) →
      entropy μ univ (label R) (label (fun z => (P z,suffixMap F S z,j z))) ≤
        Dictionary.price μ (observed F a W) / s + feeStamp n := by
  let b := ⌈C₀⌉₊
  let E := ⌈C₁⌉₊
  obtain ⟨J,⟨B,len,inj,trial⟩,large⟩ := ((Disks.reverse p pos hs b E).and
    (eventually_ge_atTop 1)).exists
  refine ⟨J,large,B,len,inj,?_⟩
  intro C₂
  let H := ⌈C₂⌉₊
  obtain ⟨T,recv⟩ := trial H
  refine ⟨2*((T:ℝ)+1),by positivity,?_⟩
  filter_upwards [recv,eventually_ge_atTop 1] with n applyN big
  intro a u hu O L Y _ _ _ μ _ j U S W R P fair lenW lab lenU lenS acc
  let N := ⌈u*n⌉₊
  have pu : 0 < u := zero_lt_one.trans_le hu
  have un : (n:ℝ) ≤ u*n := le_mul_of_one_le_left (by positivity) hu
  have hn : n ≤ N := Nat.cast_le.mp (un.trans (Nat.le_ceil _))
  have hi : (N:ℝ) ≤ 2*(u*n) := by
    have dc : (N:ℝ) < u*n+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [dc,un,show (1:ℝ) ≤ n by exact_mod_cast big]
  have exterior {d : ℕ} (ht : (d:ℝ) ≤ C₂*u*n) : d ≤ H*N := by
    rw [mul_assoc] at ht
    have bound := ht.trans (mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity)
      (Nat.cast_nonneg _))
    exact_mod_cast bound
  have outer : 2*((T:ℝ)+1)*u*n ≥ ((T*N:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) T),
      mul_nonneg pu.le (Nat.cast_nonneg (α:=ℝ) n)]
  refine quotient (n:=n) p a B (b*n) (E*n) (H*N) (T*N) ?_
    μ j U S W R P fair ?_ ?_ (fun z => exterior (lenU z))
    (fun z => exterior (lenS z)) ?_
  · intro X L _
    exact applyN N hn X L O Y
  · intro z
    exact_mod_cast (lenW z).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg n))
  · intro x y h
    apply lab
    intro z hz
    refine (h z hz).trans (tolerance_anti ?_)
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg n)
  exact fun x y eq z hz => (acc x y eq z hz).trans (tolerance_anti outer)

end CutOverlaps.History.Disks.Reading
end
