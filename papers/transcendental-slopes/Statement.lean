import TranscendentalSlopes

/-! The finite decoding statements in Section 7.3. -/

open TranscendentalSlopes
open scoped ComplexConjugate

#check TranscendentalSlopes.alpha_norm
#check TranscendentalSlopes.alpha_two
#check TranscendentalSlopes.p_two
#check TranscendentalSlopes.q_alpha
#check TranscendentalSlopes.digit_mod_two
#check TranscendentalSlopes.digit_mod_q
#check TranscendentalSlopes.pure_residue
#check TranscendentalSlopes.clear_pure
#check TranscendentalSlopes.pure_recovery
#check TranscendentalSlopes.mixed_residue
#check TranscendentalSlopes.clear_mixed
#check TranscendentalSlopes.mixed_recovery

variable {k : ℕ}

/-- A direct check of the order of composition. -/
example (d : Digit k) (w : List (Letter k)) (z : ℂ) :
    applyWord (some d :: none :: w) z =
      ((alpha k : ℂ) * (conj (applyWord w z) / 2) + (digit d : ℂ)) / (q k : ℂ) := rfl

/-- Unconditional decoding on the preserving alphabet at a fixed length. -/
example {w v : List (Digit k)} (hlen : w.length = v.length)
    (h : applyWord (w.map some) = applyWord (v.map some)) : w = v :=
  pure_recovery hlen (congrFun h 0)

/-- Decoding on the full alphabet given only the reversal pattern and c labels. -/
example {w v : List (Letter k)}
    (hlabels : w.map (Option.map fun d => d.2.2) = v.map (Option.map fun d => d.2.2))
    (h : applyWord w = applyWord v) : w = v :=
  mixed_recovery hlabels (congrFun h 0)
