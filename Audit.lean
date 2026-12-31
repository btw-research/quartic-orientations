import Quartic

open Quartic

-- Keep the file comparison separate from the mathematical proof.
private def listedEdges : String := include_str "examples/counterexample.edges"
private def proofEdges : String :=
  String.join (Witness.graph.map fun e => s!"{e.1} {e.2}\n")

#guard proofEdges == listedEdges

example : Witness.vertices.card = 16 := Witness.size
example : SimpleSeparableQuartic Witness.vertices Witness.graph := Witness.valid
example : eo Witness.graph = 9216 := Witness.exact_count
example : 48 ^ 19 < (4 * eo Witness.graph) ^ 7 := Witness.exceeds

example : ¬ (∀ (V : Finset ℕ) (es : List Edge), SimpleSeparableQuartic V es →
    (4 * eo es) ^ 7 ≤ 48 ^ (V.card + 3)) := Witness.counterexample

#print axioms Quartic.Witness.size
#print axioms Quartic.Witness.valid
#print axioms Quartic.Witness.exact_count
#print axioms Quartic.Witness.exceeds
#print axioms Quartic.Witness.counterexample
