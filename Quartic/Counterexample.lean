import Quartic.Graph
import Quartic.Count16

namespace Quartic.Witness

def vertices : Finset ℕ := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem size : vertices.card = 16 := by decide +kernel

theorem connected : Connected vertices graph := by
  refine ⟨⟨0, by decide⟩, ?_⟩
  intro c h
  have all : ∀ i ∈ vertices, c i = c 0 := by
    simp [Mono, graph, left, center, right] at h
    simp [vertices]
    obtain ⟨h02,h03,h04,h05,h12,_,_,_,_,_,_,h56,h57,_,h68,h69,_,_,_,h810,_,
      h1011,h1012,h1113,h1114,h1115,_⟩ := h
    have h6 := h05.trans h56
    have h8 := h6.trans h68
    have h10 := h8.trans h810
    have h11 := h10.trans h1011
    exact ⟨h12.trans h02.symm,h02.symm,h03.symm,h04.symm,h05.symm,h6.symm,
      (h05.trans h57).symm,h8.symm,(h6.trans h69).symm,h10.symm,h11.symm,
      (h10.trans h1012).symm,(h11.trans h1113).symm,(h11.trans h1114).symm,
      (h11.trans h1115).symm⟩
  exact fun i hi j hj => (all i hi).trans (all j hj).symm

theorem separable : Separable vertices graph := by
  refine ⟨5, by decide, ?_⟩
  intro hc
  let c : ℕ → Bool := fun i => decide (i < 5)
  have h : Mono (eraseVertex graph 5) c := by
    unfold Mono
    decide +kernel
  have bad := hc.2 c h 0 (by decide) 6 (by decide)
  exact (by decide : true ≠ false) bad

theorem valid : SimpleSeparableQuartic vertices graph where
  inside := by unfold Inside; decide +kernel
  simple := by unfold Simple; decide +kernel
  regular := by unfold Regular; decide +kernel
  connected := connected
  separable := separable

theorem counterexample : ¬ Proposed := by
  intro h
  have le := h vertices graph valid
  rw [size] at le
  exact (Nat.not_le.mpr exceeds) le

end Quartic.Witness
