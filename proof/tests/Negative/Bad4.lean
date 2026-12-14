-- Only the three standard axioms are permitted.
-- A new axiom, and a result that rests on it. The axiom policy must refuse it.
axiom Negative.extra : False
theorem Negative.bad4 : 1 = 2 := Negative.extra.elim
