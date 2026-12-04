module

public import Vizing

/-!
# The solution of the comparator challenge

`Comparator/Challenge.lean` states four theorems without proof, over copies of the definitions
they use. The library proves them over its own definitions, under the same names:

* `Vizing.theorem_1_1` (Theorem 1.1) in `Vizing/Final11/Assembly.lean`;
* `Vizing.theorem_3_1` (Theorem 3.1) in `Vizing/Final31/Assembly.lean`;
* `Vizing.corollary_C_1_1` and `Vizing.corollary_C_1_2` (Corollary C.1, both parts) in
  `Vizing/FinalC1/CorollaryC1.lean`.

This file imports the library, so its environment holds the four theorems.
Comparator checks that they have the types of the challenge and that every definition they use
is the same as in the challenge. `Checks/Axioms.lean` checks that they use
only the axioms `propext`, `Classical.choice` and `Quot.sound`.
-/
