import Quartic.Flow
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Quartic

def Inside (V : Finset ℕ) (es : List Edge) : Prop :=
  ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V

def Away (es : List Edge) (i : ℕ) : Prop :=
  ∀ e ∈ es, e.1 ≠ i ∧ e.2 ≠ i

@[simp] theorem inside_cons (V : Finset ℕ) (e : Edge) (es : List Edge) :
    Inside V (e :: es) ↔ (e.1 ∈ V ∧ e.2 ∈ V) ∧ Inside V es := by
  simp [Inside]

@[simp] theorem away_cons (i : ℕ) (e : Edge) (es : List Edge) :
    Away (e :: es) i ↔ (e.1 ≠ i ∧ e.2 ≠ i) ∧ Away es i := by
  simp [Away]

theorem step_away {i : ℕ} {e : Edge} (h : e.1 ≠ i ∧ e.2 ≠ i) : step e i = 0 := by
  simp [step, unitAt, Ne.symm h.1, Ne.symm h.2]

theorem away_of_outside {es : List Edge} {V : Finset ℕ}
    (h : Inside V es) {i : ℕ} (hi : i ∉ V) : Away es i := by
  intro e he
  exact ⟨fun eq => hi (eq ▸ (h e he).1), fun eq => hi (eq ▸ (h e he).2)⟩

theorem flow_away {es : List Edge} {i : ℕ} (h : Away es i) (f : Flow)
    (hf : f ∈ flows es) : f i = 0 := by
  induction es generalizing f with
  | nil => simp [flows] at hf; simp [hf]
  | cons e es ih =>
    obtain ⟨he, hs⟩ := (away_cons i e es).mp h
    simp only [flows, List.mem_append, List.mem_map] at hf
    rcases hf with ⟨g,hg,rfl⟩ | ⟨g,hg,rfl⟩ <;>
      simp [step_away he, ih hs g hg]

theorem flow_total {es : List Edge} {V : Finset ℕ} (h : Inside V es)
    (f : Flow) (hf : f ∈ flows es) : ∑ i ∈ V, f i = 0 := by
  induction es generalizing f with
  | nil => simp [flows] at hf; simp [hf]
  | cons e es ih =>
    obtain ⟨he, hs⟩ := (inside_cons V e es).mp h
    have zero : ∑ i ∈ V, step e i = 0 := by
      simp [step, unitAt, Finset.sum_sub_distrib, he.1, he.2]
    simp only [flows, List.mem_append, List.mem_map] at hf
    rcases hf with ⟨g,hg,rfl⟩ | ⟨g,hg,rfl⟩ <;>
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ih hs g hg, zero]

theorem copies_absent {L : List Flow} {f : Flow} (h : f ∉ L) : copies L f = 0 := by
  classical
  induction L with
  | nil => rfl
  | cons g L ih =>
    rw [List.mem_cons, not_or] at h
    rw [copies_cons, if_neg (Ne.symm h.1), ih h.2, zero_add]

theorem ways_away {es : List Edge} {i : ℕ} (h : Away es i)
    {f : Flow} (hf : f i ≠ 0) : ways es f = 0 :=
  copies_absent fun hmem => hf (flow_away h f hmem)

theorem ways_append (es fs : List Edge) (x : Flow) :
    ways (es ++ fs) x =
      ((flows es).map fun y => ways fs (x - y)).sum := by
  induction es generalizing x with
  | nil => simp [flows]
  | cons e es ih =>
    simp only [List.cons_append, ways_cons, ih, flows, List.map_append, List.sum_append,
      List.map_map, Function.comp_def]
    congr 2 <;> apply List.map_congr_left <;> intro y _ <;> congr 1 <;> abel

/-- Joining components at at most one vertex multiplies their counts. -/
theorem eo_glue (es fs : List Edge) (V : Finset ℕ) (a : ℕ)
    (hin : Inside V es) (ha : a ∈ V)
    (hout : ∀ i ∈ V, i ≠ a → Away fs i) :
    eo (es ++ fs) = eo es * eo fs := by
  classical
  have key : ∀ y ∈ flows es, ways fs (0 - y) = (if y = 0 then 1 else 0) * eo fs := by
    intro y hy
    by_cases yz : y = 0
    · simp [yz, eo]
    rw [if_neg yz, zero_mul]
    apply copies_absent
    intro hen
    have vanish : ∀ i ∈ V, i ≠ a → y i = 0 := by
      intro i hi hne
      have u := flow_away (hout i hi hne) _ hen
      simpa using u
    apply yz
    funext i
    by_cases hi : i ∈ V
    · by_cases hia : i = a
      · subst i
        have hsum := flow_total hin y hy
        rw [Finset.sum_eq_single a (fun j hj hne => vanish j hj hne) (by simp [ha])] at hsum
        exact hsum
      · exact vanish i hi hia
    · exact flow_away (away_of_outside hin hi) y hy
  rw [eo, ways_append]
  change _ = copies (flows es) 0 * eo fs
  unfold copies
  generalize flows es = ys at key ⊢
  induction ys with
  | nil => simp
  | cons y ys ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.add_mul,
      key y (by simp), ih (fun z hz => key z (by simp [hz]))]

end Quartic
