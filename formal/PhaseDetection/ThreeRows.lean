import PhaseDetection.RigidWords
import PhaseDetection.GlueParallel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# A three-row probe from an exposed pair

The first two rows split one word into two disjoint minimal words.
One identity row ties their multipliers to one another. Free variation
of the identity row has no effect on the exponent.
-/

namespace PhaseDetection.Glue

open Refinement

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {L : J → V →ₗ[F] F} {Q : QuadraticForm F V}

private theorem column_parameter {x u : V} {g : J → F → F}
    (hz : ∀ j, g j 0 = 0) (h : ∀ i, L i u = g i (L i x)) (rx : Rigid L x)
    (j : J) (hj : L j x ≠ 0) (s : F) (hs : g j (L j x) = s * L j x) :
    u = s • x := by
  obtain ⟨t, rfl⟩ := rx u (fun i hi => by rw [h, hi, hz])
  have he := (h j).trans hs
  rw [map_smul, smul_eq_mul] at he
  rw [mul_right_cancel₀ hj he]

private theorem linked_response (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    {x y z : V} (rx : Rigid L x) (ry : Rigid L y)
    {j k : J} (hj : L j x = 1) (hy : L j y = 0) (hk : L k y ≠ 0)
    (link : ∀ g, Respects L {z} g → g k (L k y) = L k y * g j 1)
    {π : J → Equiv.Perm (Fin 3)}
    (hm : Match L π π ![0,x+y,z] ![x,y,z]) (U W : Fin 3 → V) (hu : Match L π π U W)
    (he : ∀ i a b, L i (![0,x+y,z] a) = L i (![0,x+y,z] b) → L i (U a) = L i (U b)) :
    defect Q U W = Q.polarBilin x y * signal L j 0 1 U ^ 2 := by
  let X : Fin 3 → V := ![0,x+y,z]
  let Y : Fin 3 → V := ![x,y,z]
  obtain ⟨g, hz, hg⟩ := column_map X U he 0 rfl
  have hw (i : J) (l : Fin 3) : L i (W l - U 0) = g i (L i (Y l)) := by
    rw [map_sub, (hu i l).1, (hm i l).1, hg]
  have hu' (i : J) (l : Fin 3) : L i (U l - U 0) = g i (L i (X l)) := by
    rw [map_sub, hg]
  have respect : Respects L {z} g := by
    refine ⟨hz, fun v hv => ?_⟩
    obtain rfl := Finset.mem_singleton.mp hv
    exact ⟨_, fun i => hu' i 2⟩
  let s := g j 1
  have s_eq : signal L j 0 1 U = s := by
    have ht := hg j 1
    change g j (L j (x + y)) = _ at ht
    rw [map_add, hj, hy, add_zero] at ht
    exact ht.symm
  have hx' : W 0 - U 0 = s • x :=
    column_parameter (x := x) hz (fun i => hw i 0) rx j (hj ▸ one_ne_zero) s (by rw [hj, mul_one])
  have hy' : W 1 - U 0 = s • y :=
    column_parameter (x := y) hz (fun i => hw i 1) ry k hk s ((link g respect).trans (mul_comm _ _))
  have hz' : U 2 - U 0 = W 2 - U 0 :=
    hinj _ _ (fun i => (hu' i 2).trans (hw i 2).symm)
  have heq : U 1 - U 0 = s • x + s • y := by
    have h := hu.sum_eq hinj
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
    rw [sub_left_inj.mp hz'] at h
    rw [← hx', ← hy']
    rw [show U 1 = W 0 + W 1 - U 0 by
      rw [eq_sub_iff_add_eq, add_comm, add_right_cancel h]]
    abel
  rw [← hu.defect_translate hinj Q (-U 0), s_eq]
  have ht (v : V) : -U 0 + v = v - U 0 := by abel
  simp only [defect, Fin.sum_univ_three, translate, ht, sub_self, map_zero, zero_add,
    heq, hz', hx', hy']
  rw [← smul_add, Q.map_smul, Q.map_smul, Q.map_smul,
    QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
  simp only [smul_eq_mul]
  ring

/-- Every nonhidden phase admits a three-row probe with nonzero response. -/
theorem exposed_probe [Fintype J]
    (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y) (h : Wiring L) (hq : ¬Hidden L Q) :
    ∃ a, Available L 3 a ∧ a Q ≠ 0 := by
  classical
  obtain ⟨u, v, hd, ru, rv, hn⟩ := rigid_pair hinj hq
  have hx : ∃ j, L j u ≠ 0 := by
    by_contra! he
    have hz : u = 0 := hinj _ _ (fun j => (he j).trans (map_zero _).symm)
    exact hn (by simp [hz])
  have hy : ∃ k, L k v ≠ 0 := by
    by_contra! he
    have hz : v = 0 := hinj _ _ (fun j => (he j).trans (map_zero _).symm)
    exact hn (by simp [hz])
  obtain ⟨j, hj⟩ := hx
  obtain ⟨k, hk⟩ := hy
  have hjk : j ≠ k := fun e => mul_ne_zero hj (e.symm ▸ hk) (hd j)
  obtain ⟨r, hr, transfer⟩ := (h.2 j k hjk).transfer
  obtain ⟨x, y, dis, rx, ry, xj, yk, n⟩ := rigid_normalize hd ru rv hn hj hk hr
  have yj : L j y = 0 := by simpa [xj] using dis j
  obtain ⟨z, link⟩ := transfer 1
  simp only [mul_one, ← yk] at link
  let π : J → Equiv.Perm (Fin 3) :=
    fun i => if L i x = 0 then Equiv.refl _ else Equiv.swap 0 1
  let X : Fin 3 → V := ![0,x+y,z]
  let Y : Fin 3 → V := ![x,y,z]
  have hm : Match L π π X Y := by
    intro i l
    by_cases hi : L i x = 0
    · fin_cases l <;> simp [π, hi, X, Y]
    · have hv := (mul_eq_zero.mp (dis i)).resolve_left hi
      fin_cases l <;> simp [π, hi, hv, X, Y, Equiv.swap_apply_def]
  obtain ⟨ρ, eqs⟩ := refine_columns hm
  let a := fun T : QuadraticForm F V => T.polarBilin x y
  let P : Probe L (Fin 3) a :=
    { first := π, second := ρ, col := j, lo := 0, hi := 1
      X := X, Y := Y, valid := (eqs X Y).mpr ⟨hm, fun _ _ _ e => e⟩
      zero := rfl
      one := by simp [X, xj, yj]
      response := by
        intro T U W hw
        obtain ⟨old, he⟩ := (eqs U W).mp hw
        exact linked_response hinj rx ry xj yj (yk.trans_ne hr) link hm U W old he }
  exact ⟨a, ⟨3, le_rfl, ⟨P⟩⟩, n⟩

/-- If the order is at least three, the common-kernel argument works on
all forms. Below three it still works for individual hidden differences. -/
theorem invisible_of_scale [Fintype J] {R : QuadraticForm F V} {n : ℕ} {u : F}
    (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (w : Wiring L) (domain : (Hidden L Q ∧ Hidden L R) ∨ 3 ≤ n) (hn : Complete L n)
    (hs : ∀ a, Available L n a → a R = u * a Q) :
    Invisible L (R - u • Q) := by
  have test : ∀ a, Available L n a → a (R - u • Q) = 0 := by
    intro a ha
    have eq := hs a ha
    obtain ⟨_, _, ⟨P⟩⟩ := ha
    obtain ⟨f, hf⟩ := P.linear
    rw [← hf, map_sub, map_smul, smul_eq_mul, hf, hf, eq, sub_self]
  have hidden : Hidden L (R - u • Q) := by
    rcases domain with ⟨hq, hr⟩ | h3
    · exact hr.sub_smul hq _
    by_contra hne
    obtain ⟨a, ⟨k, hk, p⟩, ne⟩ := exposed_probe hinj w hne
    exact ne (test a ⟨k, hk.trans h3, p⟩)
  exact hn _ hidden ((vanishes_iff_available hinj hidden).mpr test)

end PhaseDetection.Glue
