import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Tactic.Abel

/-!
An edge list indexes edge *copies*. Each copy has two orientations even if
it is a loop. A flow is indegree minus outdegree on the vertex labels.
The list of flows deliberately retains repetitions. In particular two
different choices with the same imbalance each contribute to the count.
-/
namespace Quartic

abbrev Edge := ℕ × ℕ
abbrev Flow := ℕ → ℤ

def unitAt (v : ℕ) : Flow := fun i => if i = v then 1 else 0

def step (e : Edge) : Flow := unitAt e.1 - unitAt e.2

theorem step_flip (a b : ℕ) : step (a,b) = -step (b,a) := by
  simp only [step, neg_sub]

def flows : List Edge → List Flow
  | [] => [0]
  | e :: es => (flows es).map (fun f => f + step e) ++
      (flows es).map (fun f => f - step e)

@[simp] theorem flows_length (es : List Edge) :
    (flows es).length = 2 ^ es.length := by
  induction es with
  | nil => simp [flows]
  | cons e es ih => simp [flows, ih, pow_succ, Nat.mul_two]

open Classical in
noncomputable def copies (L : List Flow) (x : Flow) : ℕ :=
  (L.map (fun y => if y = x then 1 else 0)).sum

@[simp] theorem copies_nil (x : Flow) : copies [] x = 0 := rfl
open Classical in
@[simp] theorem copies_cons (f : Flow) (L : List Flow) (x : Flow) :
    copies (f :: L) x = (if f = x then 1 else 0) + copies L x := by
  simp [copies]

theorem copies_add (A B : List Flow) (x : Flow) :
    copies (A ++ B) x = copies A x + copies B x := by
  simp [copies]

theorem copies_shift (L : List Flow) (g x : Flow) :
    copies (L.map fun f => f + g) x = copies L (x - g) := by
  induction L with
  | nil => simp
  | cons f L ih =>
    rw [List.map_cons, copies_cons, ih, copies_cons]
    by_cases h : f + g = x
    · rw [if_pos h, if_pos (eq_sub_iff_add_eq.mpr h)]
    · rw [if_neg h, if_neg (mt eq_sub_iff_add_eq.mp h)]

noncomputable def ways (es : List Edge) (x : Flow) : ℕ := copies (flows es) x

noncomputable def eo (es : List Edge) : ℕ := ways es 0

open Classical in
@[simp] theorem ways_nil (x : Flow) : ways [] x = if x = 0 then 1 else 0 := by
  simp [ways, flows, eq_comm]

theorem ways_cons (e : Edge) (es : List Edge) (x : Flow) :
    ways (e::es) x = ways es (x - step e) + ways es (x + step e) := by
  simp only [ways, flows, copies_add, sub_eq_add_neg]
  rw [copies_shift, copies_shift]
  simp [sub_eq_add_neg]

theorem ways_flip (a b : ℕ) (es : List Edge) (x : Flow) :
    ways ((a,b)::es) x = ways ((b,a)::es) x := by
  rw [ways_cons, ways_cons, step_flip a b, sub_neg_eq_add, ← sub_eq_add_neg, Nat.add_comm]

theorem ways_neg (es : List Edge) (x : Flow) : ways es (-x) = ways es x := by
  induction es generalizing x with
  | nil =>
    rw [ways_nil, ways_nil]
    by_cases h : x = 0
    · simp [h]
    · rw [if_neg h, if_neg (neg_ne_zero.mpr h)]
  | cons e es ih =>
    rw [ways_cons, ways_cons, show -x - step e = -(x + step e) by abel,
        show -x + step e = -(x - step e) by abel, ih, ih, Nat.add_comm]

theorem ways_perm {es fs : List Edge} (h : es.Perm fs) (x : Flow) :
    ways es x = ways fs x := by
  induction h generalizing x with
  | nil => rfl
  | cons a _ ih => simp only [ways_cons, ih]
  | swap a b l =>
    simp only [ways_cons]
    rw [show x - step b - step a = x - step a - step b by abel,
        show x - step b + step a = x + step a - step b by abel,
        show x + step b - step a = x - step a + step b by abel,
        show x + step b + step a = x + step a + step b by abel]
    omega
  | trans _ _ ih jh => exact (ih x).trans (jh x)

theorem eo_perm {es fs : List Edge} (h : es.Perm fs) :
    eo es = eo fs := ways_perm h 0

theorem eo_cons (e : Edge) (es : List Edge) :
    eo (e :: es) = 2 * ways es (step e) := by
  rw [eo, ways_cons, zero_sub, zero_add, ways_neg, two_mul]

end Quartic
