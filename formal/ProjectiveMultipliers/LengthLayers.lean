import ProjectiveMultipliers.FiniteTable

/-! Uniform detection at each sufficiently large prescribed word length.
A map can occur in several layers and a negative letter can decrease
the running length. Two natural numbers record the total lengths of
positive and negative letters without choosing length representatives. -/

noncomputable section

namespace ProjectiveMultipliers

variable {𝕜 G : Type*} [Field 𝕜] [Group G]

/-- Layers of positive words with an eventually full length spectrum. -/
structure Layers (G : Type*) [Group G] where
  level : ℕ → Set G
  concat : ∀ {n d} {x y : G}, x ∈ level n → y ∈ level d → x*y ∈ level (n+d)
  full : ∃ N : ℕ, ∀ n ≥ N, (level n).Nonempty

/-- The last two arguments give the lengths of the positive and negative
parts, without imposing any order on the letters. -/
inductive Signed (L : Layers G) : G → ℕ → ℕ → Prop
  | one : Signed L 1 0 0
  | step {g : G} {d : ℕ} (hg : g ∈ L.level d) : Signed L g d 0
  | inv {g : G} {d e : ℕ} (hg : Signed L g d e) : Signed L g⁻¹ e d
  | mul {g h : G} {d e i j : ℕ} (hg : Signed L g d e) (hh : Signed L h i j) :
      Signed L (g*h) (d+i) (e+j)

/-- The projection of the length-zero part of the group of pairs. -/
def balanced (L : Layers G) : Subgroup G where
  carrier := {g | ∃ d, Signed L g d d}
  one_mem' := ⟨0, Signed.one⟩
  mul_mem' := by
    rintro _ _ ⟨d,hd⟩ ⟨e,he⟩
    exact ⟨d+e,Signed.mul hd he⟩
  inv_mem' := by
    rintro _ ⟨d,hd⟩
    exact ⟨d,Signed.inv hd⟩

private def move (a b : G) : (G → 𝕜) →ₗ[𝕜] (G → 𝕜) where
  toFun f := fun t => f (a*t*b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem move_injective (a b : G) : Function.Injective (move (𝕜 := 𝕜) a b) := by
  intro f g h
  funext t
  have he : f (a*(a⁻¹*t*b⁻¹)*b) = g (a*(a⁻¹*t*b⁻¹)*b) := congrFun h (a⁻¹*t*b⁻¹)
  simpa only [← mul_assoc, mul_inv_cancel, one_mul, inv_mul_cancel_right] using he

variable (L : Layers G) (V : Submodule 𝕜 (G → 𝕜))

/-- The vanishing spaces dual to the spans of the layer evaluations. -/
private def invisible (n : ℕ) : Submodule 𝕜 (G → 𝕜) where
  carrier := {f | (∀ a b, move a b f ∈ V) ∧ ∀ t ∈ L.level n, f t = 0}
  zero_mem' := ⟨fun _ _ => V.zero_mem, fun _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨fun a b => V.add_mem (hf.1 a b) (hg.1 a b), fun x hx => by
      rw [Pi.add_apply, hf.2 x hx, hg.2 x hx, add_zero]⟩
  smul_mem' := by
    intro t f hf
    exact ⟨fun a b => V.smul_mem t (hf.1 a b), fun x hx => by
      rw [Pi.smul_apply, hf.2 x hx, smul_zero]⟩

private instance invisible_finite [FiniteDimensional 𝕜 V] (n : ℕ) : FiniteDimensional 𝕜 (invisible L V n) := by
  apply Submodule.finiteDimensional_of_le (S₂ := V)
  intro f hf
  have h : (fun t => f (1*t*1)) ∈ V := hf.1 1 1
  simpa only [one_mul, mul_one] using h

private theorem move_mem {n m : ℕ} {a b : G}
    (h : ∀ t ∈ L.level n, a*t*b ∈ L.level m) :
    ∀ f ∈ invisible L V m, move a b f ∈ invisible L V n := by
  intro f hf
  constructor
  · intro x y
    change (fun t => f (a*(x*t*y)*b)) ∈ V
    have he : (fun t => f (a*x*t*(y*b))) ∈ V := hf.1 (a*x) (y*b)
    simpa only [mul_assoc] using he
  · exact fun t ht => hf.2 _ (h t ht)

private theorem restrict_injective {n m : ℕ} {a b : G}
    (h : ∀ t ∈ L.level n, a*t*b ∈ L.level m) :
    Function.Injective ((move a b).restrict (move_mem L V h)) := by
  intro f g he
  exact Subtype.ext (move_injective a b (congrArg Subtype.val he))

variable [FiniteDimensional 𝕜 V]

private theorem stable_dimension :
    ∃ N, ∀ m n, N ≤ m → N ≤ n →
      Module.finrank 𝕜 (invisible L V m) = Module.finrank 𝕜 (invisible L V n) := by
  let r (n) := Module.finrank 𝕜 (invisible L V n)
  obtain ⟨d,hd⟩ := Nat.sInf_mem (show (Set.range r).Nonempty from ⟨r 0,0,rfl⟩)
  obtain ⟨k,hk⟩ := L.full
  have hr (n : ℕ) (hn : d+k ≤ n) : r n = r d := by
    apply le_antisymm
    · obtain ⟨x,hx⟩ := hk (n-d) (by omega)
      have h : ∀ t ∈ L.level d, 1*t*x ∈ L.level n := by
        intro t ht
        simpa only [one_mul, Nat.add_sub_of_le (show d ≤ n by omega)] using L.concat ht hx
      exact LinearMap.finrank_le_finrank_of_injective (restrict_injective L V h)
    · rw [hd]
      exact Nat.sInf_le ⟨n,rfl⟩
  exact ⟨d+k, fun m n hm hn => (hr m hm).trans (hr n hn).symm⟩

private theorem stable_move :
    ∃ N, ∀ m n, N ≤ m → N ≤ n → ∀ a b : G,
      (∀ t ∈ L.level n, a*t*b ∈ L.level m) → ∀ f : G → 𝕜,
      f ∈ invisible L V m ↔ move a b f ∈ invisible L V n := by
  obtain ⟨N,hN⟩ := stable_dimension L V
  refine ⟨N,?_⟩
  intro m n hm hn a b h f
  refine ⟨move_mem L V h f, ?_⟩
  intro hf
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hN m n hm hn)).mp (restrict_injective L V h)
  obtain ⟨g,hg⟩ := hs ⟨move a b f,hf⟩
  have hgf : g.val = f := move_injective a b (congrArg Subtype.val hg)
  exact hgf ▸ g.property

/-- Translate by a signed word while compensating for every downward
step in advance. The base index n is kept above the stable threshold. -/
private theorem right_transfer :
    ∃ N, ∀ g d e, Signed L g d e → ∀ n ≥ N, ∀ f : G → 𝕜,
      f ∈ invisible L V (n+d) ↔ (fun t => f (t*g)) ∈ invisible L V (n+e) := by
  obtain ⟨N,hN⟩ := stable_move L V
  refine ⟨N,?_⟩
  intro g d e hg
  induction hg with
  | one =>
    intro n _ f
    simp only [mul_one]
  | @step g d hg =>
    intro n hn f
    have ht : ∀ t ∈ L.level n, 1*t*g ∈ L.level (n+d) :=
      fun t ht => by simpa only [one_mul] using L.concat ht hg
    have h : f ∈ invisible L V (n+d) ↔ (fun t => f (1*t*g)) ∈ invisible L V n :=
      hN (n+d) n (by omega) hn 1 g ht f
    simpa only [one_mul, add_zero] using h
  | @inv g d e _ ih =>
    intro n hn f
    simpa only [mul_inv_cancel_right] using (ih n hn (fun t => f (t*g⁻¹))).symm
  | @mul g h d e i j _ _ ihg ihh =>
    intro n hn f
    have ht := ihh (n+d) (by omega) f
    have hu := ihg (n+j) (by omega) (fun t => f (t*h))
    rw [show n+j+d=n+d+j by omega, show n+j+e=n+(e+j) by omega] at hu
    simpa only [Nat.add_assoc, mul_assoc] using ht.trans hu

/-- Left padding commutes with every right translation. This places
the signed word above the threshold without changing the requested layer. -/
theorem layer_detection :
    ∃ N, ∀ n ≥ N, ∀ f : G → 𝕜, (∀ a b, (fun t => f (a*t*b)) ∈ V) →
      (∀ t ∈ L.level n, f t = 0) → ∀ x ∈ L.level n, ∀ g ∈ balanced L, f (x*g) = 0 := by
  obtain ⟨N,hN⟩ := stable_move L V
  obtain ⟨M,hM⟩ := right_transfer L V
  obtain ⟨k,hk⟩ := L.full
  refine ⟨N+M,?_⟩
  intro n hn f hf hz x hx g hg
  obtain ⟨d,hd⟩ := hg
  obtain ⟨a,ha⟩ := hk (k+d) (by omega)
  have ht : ∀ t ∈ L.level n, a*t*1 ∈ L.level (n+k+d) := by
    intro t ht
    simpa only [mul_one, show k+d+n=n+k+d by omega] using L.concat ha ht
  have hp (u : G → 𝕜) : u ∈ invisible L V (n+k+d) ↔ (fun t => u (a*t)) ∈ invisible L V n := by
    have hp' : u ∈ invisible L V (n+k+d) ↔ (fun t => u (a*t*1)) ∈ invisible L V n :=
      hN (n+k+d) n (by omega) (by omega) a 1 ht u
    simpa only [mul_one] using hp'
  let u (t : G) := f (a⁻¹*t)
  have hu : u ∈ invisible L V (n+k+d) := by
    rw [hp]
    simp only [u, inv_mul_cancel_left]
    exact ⟨hf,hz⟩
  have hv := (hp (fun t => u (t*g))).mp ((hM g d d hd (n+k) (by omega) u).mp hu)
  have hx' : u (a*x*g) = 0 := hv.2 x hx
  simpa only [u, mul_assoc, inv_mul_cancel_left] using hx'

/-- A table selected inside each single length detects the values on
every right coset x H₀ based at a word of that length. -/
theorem layer_table :
    ∃ N, ∀ n ≥ N, ∃ T : Set G, T ⊆ L.level n ∧ T.Finite ∧
      T.ncard ≤ Module.finrank 𝕜 V ∧
      ∀ f : G → 𝕜, (∀ a b, (fun t => f (a*t*b)) ∈ V) →
        (∃ x ∈ L.level n, ∃ g ∈ balanced L, f (x*g) ≠ 0) → ∃ t ∈ T, f t ≠ 0 := by
  obtain ⟨N,hN⟩ := layer_detection L V
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨T,hT,hfin,hsize,h⟩ := sample_table (L.level n) V
  refine ⟨T,hT,hfin,hsize,?_⟩
  rintro f hf ⟨x,hx,g,hg,hg'⟩
  apply h f (by simpa only [one_mul, mul_one] using hf 1 1)
  by_contra! hz
  exact hg' (hN n hn f hf hz x hx g hg)

end ProjectiveMultipliers
