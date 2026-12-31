import Quartic.Evaluate

/-! The three blocks, numbered as in examples/counterexample.edges. -/
namespace Quartic.Witness

def left : List Edge :=
  [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(3,4)]

def center : List Edge :=
  [(5,6),(5,7),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]

def right : List Edge :=
  [(10,11),(10,12),(11,13),(11,14),(11,15),(12,13),(12,14),(12,15),
    (13,14),(13,15),(14,15)]

def graph : List Edge := left ++ (center ++ right)

set_option maxRecDepth 6000
set_option maxHeartbeats 8000000

theorem middle_count : eo center = 16 := by
  rw [tally_eo [5,6,7,8,9,10] center (by unfold Inside; decide +kernel)]
  decide +kernel

theorem left_count : eo left = 24 := by
  rw [tally_eo [0,1,2,3,4,5] left (by unfold Inside; decide +kernel)]
  decide +kernel

theorem right_count : eo right = 24 := by
  rw [tally_eo [10,11,12,13,14,15] right (by unfold Inside; decide +kernel)]
  decide +kernel

theorem exact_count : eo graph = 9216 := by
  have h₁ := eo_glue left (center ++ right) ({0,1,2,3,4,5} : Finset ℕ) 5
    (by unfold Inside; decide +kernel) (by decide)
    (by unfold Away; decide +kernel)
  have h₂ := eo_glue center right ({5,6,7,8,9,10} : Finset ℕ) 10
    (by unfold Inside; decide +kernel) (by decide)
    (by unfold Away; decide +kernel)
  rw [graph, h₁, h₂, middle_count, left_count, right_count]

theorem exceeds : 48 ^ (16+3) < (4 * eo graph) ^ 7 := by
  rw [exact_count]
  decide +kernel

end Quartic.Witness
