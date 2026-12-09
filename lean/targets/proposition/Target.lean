import Mathlib

open scoped BigOperators Matrix Classical

/-- An occupation word is admissible when no consecutive sites are both occupied. -/
def M1Endpoint.admissible : (N : ℕ) → (Fin N → Bool) → Prop
  | 0, _ => True
  | 1, _ => True
  | N + 2, s => (¬ (s 0 ∧ s 1)) ∧ M1Endpoint.admissible (N + 1) (Fin.tail s)

instance M1Endpoint.decAdmissible : (N : ℕ) → (s : Fin N → Bool) →
    Decidable (M1Endpoint.admissible N s)
  | 0, _ => .isTrue trivial
  | 1, _ => .isTrue trivial
  | N + 2, s =>
    have : Decidable (M1Endpoint.admissible (N + 1) (Fin.tail s)) :=
      M1Endpoint.decAdmissible (N + 1) (Fin.tail s)
    inferInstanceAs (Decidable ((¬ (s 0 ∧ s 1)) ∧ M1Endpoint.admissible (N + 1) (Fin.tail s)))

abbrev M1Endpoint.Config (N : ℕ) := {s : Fin N → Bool // M1Endpoint.admissible N s}

abbrev M1Endpoint.Space (N : ℕ) := EuclideanSpace ℂ (M1Endpoint.Config N)

abbrev M1Endpoint.Operator (N : ℕ) := Matrix (M1Endpoint.Config N) (M1Endpoint.Config N) ℂ

/-- Sites are numbered from one, with empty sites outside the open chain. -/
def M1Endpoint.occupied {N : ℕ} (s : Fin N → Bool) (j : ℕ) : Bool :=
  if h : 0 < j ∧ j ≤ N then s ⟨j - 1, by omega⟩ else false

def M1Endpoint.prefixCount {N : ℕ} (s : Fin N → Bool) (i : Fin N) : ℕ :=
  (Finset.univ.filter fun k : Fin N => k < i ∧ s k = true).card

/-- Annihilation in the occupation basis, with the Jordan–Wigner sign. -/
noncomputable def M1Endpoint.annihilationAt {N : ℕ} (i : Fin N) : M1Endpoint.Operator N :=
  fun s t =>
    if t.val i = true ∧ s.val = Function.update t.val i false
    then (-1 : ℂ) ^ M1Endpoint.prefixCount t.val i else 0

noncomputable def M1Endpoint.c {N : ℕ} (j : ℕ) : M1Endpoint.Operator N :=
  if h : 0 < j ∧ j ≤ N then M1Endpoint.annihilationAt ⟨j - 1, by omega⟩ else 0

noncomputable def M1Endpoint.number {N : ℕ} (j : ℕ) : M1Endpoint.Operator N :=
  Matrix.diagonal fun s => if M1Endpoint.occupied s.val j then 1 else 0

noncomputable def M1Endpoint.P {N : ℕ} (j : ℕ) : M1Endpoint.Operator N :=
  1 - M1Endpoint.number j

noncomputable def M1Endpoint.d {N : ℕ} (j : ℕ) : M1Endpoint.Operator N :=
  M1Endpoint.P (j - 1) * M1Endpoint.c j * M1Endpoint.P (j + 1)

def M1Endpoint.periodThree (a b c : ℝ) (j : ℕ) : ℝ :=
  if j % 3 = 1 then a else if j % 3 = 2 then b else c

def M1Endpoint.stagII (y : ℝ) : ℕ → ℝ := M1Endpoint.periodThree y y 1

noncomputable def M1Endpoint.Qmat (N : ℕ) (coupling : ℕ → ℝ) : M1Endpoint.Operator N :=
  ∑ j ∈ Finset.range N, (coupling (j + 1) : ℂ) • M1Endpoint.d (j + 1)

noncomputable def M1Endpoint.Q (N : ℕ) (coupling : ℕ → ℝ) :=
  Matrix.toEuclideanLin (M1Endpoint.Qmat N coupling)

noncomputable def M1Endpoint.H (N : ℕ) (coupling : ℕ → ℝ) :
    M1Endpoint.Space N →ₗ[ℂ] M1Endpoint.Space N :=
  M1Endpoint.Q N coupling * (M1Endpoint.Q N coupling).adjoint +
    (M1Endpoint.Q N coupling).adjoint * M1Endpoint.Q N coupling

noncomputable def M1Endpoint.density {N : ℕ} (j : ℕ) (ψ : M1Endpoint.Space N) : ℂ :=
  inner ℂ ψ (Matrix.toEuclideanLin (M1Endpoint.number j) ψ) / inner ℂ ψ ψ

/-- Beccaria–Hagendorf's endpoint-density conjecture for staggering II. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ y : ℝ, y ≠ 0 →
    ∀ ψ : M1Endpoint.Space (3 * n), ψ ≠ 0 →
      M1Endpoint.H (3 * n) (M1Endpoint.stagII y) ψ = 0 →
        M1Endpoint.density (3 * n) ψ = (y⁻¹ ^ 2 : ℝ) • M1Endpoint.density 1 ψ
