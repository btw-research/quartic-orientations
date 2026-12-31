import Quartic.Factor

/-! A finite evaluator for small blocks. No native code is trusted. -/
namespace Quartic

def within (vs : List ℕ) (f : Flow) : Prop :=
  ∀ i : ℕ, i ∉ vs → f i = 0

def tally (vs : List ℕ) : List Edge → Flow → ℕ
  | [], x => if vs.all (fun i => x i == 0) then 1 else 0
  | (a,b) :: es, x =>
    let last := es.all (fun e => e.1 != a && e.2 != a)
    let contribute := fun y : Flow =>
      if last && (y a != 0) then 0 else tally vs es y
    contribute (x - step (a,b)) + contribute (x + step (a,b))

theorem tally_correct (vs : List ℕ) (es : List Edge) (x : Flow)
    (he : Inside vs.toFinset es) (hx : within vs x) :
    tally vs es x = ways es x := by
  classical
  induction es generalizing x with
  | nil =>
    rw [tally, ways_nil]
    have hz : vs.all (fun i => x i == 0) = true ↔ x = 0 := by
      simp only [List.all_eq_true, beq_iff_eq]
      exact ⟨fun h => funext fun i => if hi : i ∈ vs then h i hi else hx i hi,
        fun h i _ => by simp [h]⟩
    simp only [hz]
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    obtain ⟨hab,hs⟩ := (inside_cons _ _ _).mp he
    have step_out (i : ℕ) (hi : i ∉ vs) : step (a,b) i = 0 := by
      have ho : i ∉ vs.toFinset := by simpa using hi
      exact step_away (away_of_outside he ho _ (by simp))
    have c (y : Flow) (hy : within vs y) :
        (if es.all (fun e => e.1 != a && e.2 != a) && y a != 0 then 0 else tally vs es y) =
          ways es y := by
      split
      · rename_i h
        simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
        exact (ways_away (i := a) h.1 h.2).symm
      · exact ih y hs hy
    rw [tally, ways_cons]
    exact congrArg₂ Nat.add
      (c _ (fun i hi => by simp [step_out i hi, hx i hi]))
      (c _ (fun i hi => by simp [step_out i hi, hx i hi]))

theorem tally_eo (vs : List ℕ) (es : List Edge)
    (he : Inside vs.toFinset es) : eo es = tally vs es 0 :=
  (tally_correct _ _ _ he (fun _ _ => rfl)).symm

end Quartic
