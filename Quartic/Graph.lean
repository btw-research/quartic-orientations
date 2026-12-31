import Quartic.Factor

namespace Quartic

/-- Edges need not be sorted. Two copies with opposite endpoint order
represent distinct copies of the same unordered pair. -/
def key (e : Edge) : Edge := (min e.1 e.2, max e.1 e.2)

/-- Count incidences, so a loop has degree two at its endpoint. -/
def degree (es : List Edge) (i : ℕ) : ℕ :=
  ((es.flatMap fun e => [e.1, e.2]).count i)

def Regular (V : Finset ℕ) (es : List Edge) : Prop :=
  ∀ i ∈ V, degree es i = 4

def Simple (es : List Edge) : Prop :=
  (∀ e ∈ es, e.1 ≠ e.2) ∧ (es.map key).Nodup

def Mono (es : List Edge) (c : ℕ → Bool) : Prop :=
  ∀ e ∈ es, c e.1 = c e.2

/-- A two-coloring constant along every edge is constant on the vertices.
Equivalently, no nontrivial cut has zero crossing edges. -/
def Connected (V : Finset ℕ) (es : List Edge) : Prop :=
  V.Nonempty ∧ ∀ c : ℕ → Bool, Mono es c → ∀ u ∈ V, ∀ v ∈ V, c u = c v

def eraseVertex (es : List Edge) (v : ℕ) : List Edge :=
  es.filter fun e => e.1 != v && e.2 != v

def Separable (V : Finset ℕ) (es : List Edge) : Prop :=
  ∃ v ∈ V, ¬Connected (V.erase v) (eraseVertex es v)

structure SimpleSeparableQuartic (V : Finset ℕ) (es : List Edge) : Prop where
  inside : Inside V es
  simple : Simple es
  regular : Regular V es
  connected : Connected V es
  separable : Separable V es

/-- The proposed upper bound, raised to the seventh power after
multiplication by four. All orientation counts are nonnegative. -/
def Proposed : Prop :=
  ∀ (V : Finset ℕ) (es : List Edge), SimpleSeparableQuartic V es →
    (4 * eo es) ^ 7 ≤ 48 ^ (V.card + 3)

end Quartic
