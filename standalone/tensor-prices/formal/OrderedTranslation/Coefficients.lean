module

public import OrderedTranslation.Weight
public import OrderedPhases.Newton

@[expose] public section

/-!
# Newton coefficients in a filtered group

Only translations by one of the natural-number parameter are needed.
An ambient homomorphism is allowed so the same argument handles the
normalized alphabet in its free subgroup and powers in the full group.
-/

namespace OrderedPhases.Calculus

open Newton

def next : Unit → ℕ → ℕ := fun _ n => n+1

variable {G H : Type*} [Group G] [Group H] {b i : ℕ}

theorem weight_choose (g : G) (h : g ∈ level G (b+i)) :
    Weight next b (fun n => g ^ n.choose i) := by
  induction i generalizing b with
  | zero =>
    simpa using weight_const next (show g ∈ level G b from h)
  | succ i ih =>
    refine weight_iff.mpr ⟨fun _ => Subgroup.pow_mem _ (level_mono (by omega : b ≤ b+(i+1)) h) _,
      fun j => ?_⟩
    rw [show diff next j (fun n => g ^ n.choose (i+1)) = (fun n => g ^ n.choose i) by
      funext n
      change g ^ (n+1).choose (i+1) * (g ^ n.choose (i+1))⁻¹ = _
      rw [Nat.choose_succ_succ,pow_add,mul_inv_cancel_right]]
    exact ih (level_mono (by omega : b+1+i ≤ b+(i+1)) h)

theorem weight_power {g : G} (h : g ∈ level G (b+1)) :
    Weight next b (fun n => g ^ n) := by
  simpa using weight_choose (b := b) (i := 1) g h

theorem prefix_level {f : ℕ → G} (hf : Weight next b f) {n : ℕ}
    (hz : ∀ t < n, f t = 1) : f n ∈ level G (b+n) := by
  induction n generalizing b f with
  | zero => exact hf.point 0
  | succ n ih =>
    have h := ih (hf.step ()) (by
      intro t ht
      change f (t+1) * (f t)⁻¹ = 1
      rw [hz _ (by omega),hz _ (by omega),inv_one,mul_one])
    change f (n+1) * (f n)⁻¹ ∈ _ at h
    rw [hz n (by omega),inv_one,mul_one,Nat.add_right_comm b 1] at h
    exact h

theorem weight_evaluate (φ : G →* H) (ds : List (ℕ × G))
    (h : ∀ d ∈ ds, φ d.2 ∈ level H (b+d.1)) :
    Weight next b (fun n => φ (evaluate ds n)) := by
  induction ds with
  | nil =>
    have he : (fun n => φ (evaluate [] n)) = 1 := by funext; simp [evaluate]
    rw [he]
    exact weight_one _ _
  | cons d ds ih =>
    have he : (fun n => φ (evaluate (d::ds) n)) =
        (fun n => φ d.2 ^ n.choose d.1) * (fun n => φ (evaluate ds n)) := by
      funext n
      simp [evaluate]
    rw [he]
    exact (weight_choose _ (h d (List.mem_cons_self))).mul
      (ih (fun c hc => h c (List.mem_cons_of_mem _ hc)))

theorem coefficient (φ : G →* H) (f : ℕ → G) (hf : Weight next b (φ ∘ f)) (n : ℕ) :
    ∀ d ∈ coeffs f n, φ d.2 ∈ level H (b+d.1) := by
  induction n with
  | zero => simp [coeffs]
  | succ n ih =>
    intro d hd
    rw [coeffs,List.mem_append,List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact ih _ hd
    have hr := (weight_evaluate φ _ ih).inv.mul hf
    simpa only [Pi.mul_apply,Pi.inv_apply,Function.comp_apply,map_mul,map_inv] using
      prefix_level hr (n := n) (fun t ht => by
        simp only [Pi.mul_apply,Pi.inv_apply,Function.comp_apply,expansion _ n t ht,
          inv_mul_cancel])

theorem index_lt (f : ℕ → G) (n : ℕ) (d : ℕ × G) (h : d ∈ coeffs f n) : d.1 < n := by
  induction n with
  | zero => simp [coeffs] at h
  | succ n ih =>
    rw [coeffs,List.mem_append,List.mem_singleton] at h
    rcases h with hm | rfl
    · exact Nat.lt_succ_of_lt (ih hm)
    exact Nat.lt_succ_self _

theorem first_terms {f : ℕ → G} (h₀ : f 0 = 1) (n : ℕ) (d : ℕ × G)
    (h : d ∈ coeffs f n) (l : d.1 ≤ 1) : d.2 = f d.1 := by
  induction n with
  | zero => simp [coeffs] at h
  | succ n ih =>
    rw [coeffs,List.mem_append,List.mem_singleton] at h
    rcases h with hm | rfl
    · exact ih hm
    change n ≤ 1 at l
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · simp [coeffs,evaluate]
    simp [coeffs,evaluate,h₀]

end OrderedPhases.Calculus
