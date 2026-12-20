import WeightedSpectrum.FourWords

/-! Read the outer letters first. The two counters record the
current height and the number of binary places, respectively. -/

namespace WeightedSpectrum.Four.System
open Letter

inductive Walk (S : System) : Word → ℕ → ℕ → Prop
  | nil : Walk S [] 0 0
  | rise {w : Word} {e u : ℕ} (h : Walk S w e u) :
      Walk S (w ++ [high]) (e+1) (u+S.k)
  | fall {w : Word} {e u : ℕ} (h : Walk S w (e+1) u) :
      Walk S (w ++ [low]) e u
  | neutral {w : Word} {e u : ℕ} (h : Walk S w e u) (j : Fin 2) :
      Walk S (w ++ [bit j]) e (u+1)

inductive Record (S : System) : Word → ℕ → ℕ → Prop
  | nil : Record S [] 0 0
  | next {v w : Word} {u d l : ℕ} (h : Record S v u d) (p : Walk S w 0 l) :
      Record S (v ++ w ++ [low]) (u+l) (d+1)

variable {S : System} {w : Word} {e u d : ℕ}

theorem Walk.bound (h : S.Walk w e u) : u ≤ w.length * S.k := by
  induction h with
  | nil => simp
  | rise _ ih | fall _ ih | neutral _ _ ih =>
    simp only [List.length_append, List.length_cons, List.length_nil, zero_add, Nat.succ_mul]
    have := S.k_pos
    omega

theorem Record.bound (h : S.Record w u d) : u ≤ w.length * S.k ∧ d ≤ w.length := by
  induction h with
  | nil => simp
  | next _ p ih =>
    have := p.bound
    simp only [List.length_append, List.length_cons, List.length_nil, zero_add, Nat.succ_mul,
      Nat.add_mul]
    omega

theorem split (S : System) (w : Word) :
    ∃ v z : Word, ∃ i j e u : ℕ, w = v ++ z ∧ S.Record v i j ∧ S.Walk z e u := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], [], 0, 0, 0, 0, rfl, .nil, .nil⟩
  | append_singleton w x ih =>
    obtain ⟨v,z,i,j,e,u,rfl,h,p⟩ := ih
    cases x with
    | high => exact ⟨_, _, _, _, _, _, List.append_assoc _ _ _, h, p.rise⟩
    | bit b => exact ⟨_, _, _, _, _, _, List.append_assoc _ _ _, h, p.neutral b⟩
    | low =>
      cases e with
      | zero => exact ⟨_, [], _, _, _, _, (List.append_nil _).symm, h.next p, .nil⟩
      | succ e => exact ⟨_, _, _, _, _, _, List.append_assoc _ _ _, h, p.fall⟩

end WeightedSpectrum.Four.System
