/-
  MonoDiff.Check — the statements and the axioms they use.
  Run with `lake env lean MonoDiff/Check.lean`.
-/
import MonoDiff

open MonoDiff

#check @Mmin_eq
#check @Mmin_eq_b1
#check @monoTriples_colMul
#check @lower_bound
#check @fejer
#print axioms Mmin_eq
#print axioms Mmin_eq_b1
#print axioms monoTriples_colMul
