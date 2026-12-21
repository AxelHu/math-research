import KleinCorrelations.Qubits

/-!
# Joint measurement and the GHZ state

The computational basis is indexed by Boolean strings on the player set.
We evaluate the product of local matrices on the two constant strings,
and prove equality of the resulting game loss and the scalar cosine cost.
-/

noncomputable section

open Real
open scoped RealInnerProductSpace

namespace KleinCorrelations.GHZ

variable {J : Type*} [DecidableEq J]

def toggle (js : List J) (x : J → Bool) : J → Bool :=
  fun i => if i ∈ js then !x i else x i

lemma toggle_cons (i : J) (js : List J) (hi : i ∉ js) (x : J → Bool) :
    toggle js (flip i x) = toggle (i :: js) x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [toggle, hi]
  · simp [toggle, h]

lemma product_action (t : J → ℝ) (js : List J) (h : js.Nodup) (v : Space J)
    (b : Bool) (x : J → Bool) (hx : ∀ i ∈ js, x i = b) :
    (js.map (fun j => op j (t j))).prod v x =
      wave (dir b (js.map t).sum) * v (toggle js x) := by
  induction js generalizing x with
  | nil =>
    have hd : dir b 0 = 0 := by cases b <;> simp [dir]
    have ht : toggle [] x = x := by funext j; simp [toggle]
    simp [hd, ht]
  | cons i js ih =>
    obtain ⟨hi, hj⟩ := List.nodup_cons.mp h
    have hx' : ∀ j ∈ js, flip i x j = b := by
      intro j hm
      rw [flip_other (show j ≠ i from fun he => hi (he ▸ hm))]
      exact hx j (List.mem_cons_of_mem _ hm)
    have hd (a c : ℝ) : dir b (a+c) = dir b a + dir b c := by
      cases b <;> simp [dir, add_comm]
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, op_apply,
      hx i List.mem_cons_self, ih hj _ hx', toggle_cons i js hi,
      List.map_cons, List.sum_cons, hd, wave_add, mul_assoc]

def bits (J : Type*) (b : Bool) : J → Bool := fun _ => b

variable [Fintype J]

lemma full_action (t : J → ℝ) (v : Space J) (b : Bool) :
    (Finset.univ.toList.map (fun j => op j (t j))).prod v (bits J b) =
      wave (dir b (∑ j, t j)) * v (bits J (!b)) := by
  have he : toggle Finset.univ.toList (bits J b) = bits J (!b) := by
    funext i
    simp [toggle, bits]
  rw [product_action t _ (Finset.nodup_toList _) v b (bits J b) (fun _ _ => rfl), he,
    ← List.sum_toFinset t (Finset.nodup_toList _), Finset.toList_toFinset]

/-- A real amplitude with squared modulus one half. -/
def amp : ℂ := ((√2 : ℝ) : ℂ) / 2

lemma amp_norm : amp * (starRingEnd ℂ) amp = 1/2 := by
  have h : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  unfold amp
  rw [map_div₀, Complex.conj_ofReal, map_ofNat]
  linear_combination h / 4

def state (J : Type*) [DecidableEq J] [Fintype J] : Space J :=
  WithLp.toLp 2 fun x =>
    (if x = bits J false then amp else 0) + (if x = bits J true then amp else 0)

lemma state_dot (v : Space J) :
    ⟪state J, v⟫ =
      (v (bits J false) * (starRingEnd ℂ) amp + v (bits J true) * (starRingEnd ℂ) amp).re := by
  rw [PiLp.inner_apply]
  have he (x : J → Bool) :
      inner ℝ (state J x) (v x) =
        (if x = bits J false then (v x * (starRingEnd ℂ) amp).re else 0) +
        (if x = bits J true then (v x * (starRingEnd ℂ) amp).re else 0) := by
    rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
    change (v x * (starRingEnd ℂ) ((if x = bits J false then amp else 0) +
      (if x = bits J true then amp else 0))).re = _
    split_ifs <;> simp
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp

variable [Nonempty J]

lemma state_bits (b : Bool) : state J (bits J b) = amp := by
  obtain ⟨j⟩ := ‹Nonempty J›
  have h : bits J false ≠ bits J true := fun he => Bool.false_ne_true (congrFun he j)
  cases b <;> simp [state, h, h.symm]

lemma unit : ‖state J‖ = 1 := by
  have h : ‖state J‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, state_dot, state_bits, state_bits, amp_norm]
    norm_num
  nlinarith [norm_nonneg (state J)]

lemma expectation (t : J → ℝ) :
    ⟪state J, (Finset.univ.toList.map (fun j => op j (t j))).prod (state J)⟫ =
      cos (∑ j, t j) := by
  rw [state_dot, full_action, full_action, state_bits, state_bits,
    mul_assoc, amp_norm, mul_assoc, amp_norm]
  have hw (t : ℝ) : (wave t).re = cos t := Complex.exp_ofReal_mul_I_re _
  simp [dir, hw]
  ring

variable {X Q : Type*}

def strategy (θ : J → Q → ℝ) : Strategy J Q (Space J) where
  A j s := op j (θ j s)
  invol j s := op_sq j (θ j s)
  symm j s := op_symmetric j (θ j s)
  cross i j h s t := op_cross i j h (θ i s) (θ j t)
  state := state J
  unit := unit

theorem loss_eq [Fintype X] (L : J → X → Q) (b : X → ℤ) (μ : X → ℝ) (θ : J → Q → ℝ) :
    gameLoss L b μ (strategy θ) = phaseLoss L b μ θ := by
  unfold gameLoss opLoss phaseLoss
  apply Finset.sum_congr rfl
  intro x _
  rw [signed, LinearMap.smul_apply, real_inner_smul_right]
  have hx : ⟪(strategy θ).state, joint L (strategy θ).A Finset.univ.toList x
      (strategy θ).state⟫ = cos (∑ j, θ j (L j x)) :=
    expectation (fun j => θ j (L j x))
  rw [hx]

end KleinCorrelations.GHZ
