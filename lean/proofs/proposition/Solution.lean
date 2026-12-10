-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.SpinChains.StaggeredM1EndpointDensity

open scoped BigOperators Matrix Classical
open D5.S1.Words.AdmissibleWords.AdmissibleCount (Adm decAdm)

theorem wishpool_solution : wishpool_target_prop := by
  have admissible_eq (N : ℕ) : M1Endpoint.admissible N = Adm N := by
    induction N using Nat.twoStepInduction with
    | zero => rfl
    | one => rfl
    | more k _ ih =>
      funext s
      rw [M1Endpoint.admissible, Adm, congrFun ih (Fin.tail s)]
  unfold wishpool_target_prop
  intro n hn y hy
  let N := 3 * n
  -- Abstract the subtype predicate and its decision procedure together.
  let endpoint (p : (Fin N → Bool) → Prop) [DecidablePred p] : Prop :=
    let Config := {s : Fin N → Bool // p s}
    let Space := EuclideanSpace ℂ Config
    let Operator := Matrix Config Config ℂ
    let annihilation (i : Fin N) : Operator := fun s t =>
      if t.val i = true ∧ s.val = Function.update t.val i false
      then (-1 : ℂ) ^ M1Endpoint.prefixCount t.val i else 0
    let c (j : ℕ) : Operator :=
      if h : 0 < j ∧ j ≤ N then annihilation ⟨j - 1, by omega⟩ else 0
    let number (j : ℕ) : Operator :=
      Matrix.diagonal fun s => if M1Endpoint.occupied s.val j then 1 else 0
    let P (j : ℕ) : Operator := 1 - number j
    let d (j : ℕ) : Operator := P (j - 1) * c j * P (j + 1)
    let Q : Space →ₗ[ℂ] Space := Matrix.toEuclideanLin
      (∑ j ∈ Finset.range N, (M1Endpoint.stagII y (j + 1) : ℂ) • d (j + 1))
    let H : Space →ₗ[ℂ] Space := Q * Q.adjoint + Q.adjoint * Q
    let density (j : ℕ) (ψ : Space) : ℂ :=
      inner ℂ ψ (Matrix.toEuclideanLin (number j) ψ) / inner ℂ ψ ψ
    ∀ ψ : Space, ψ ≠ 0 → H ψ = 0 → density N ψ = (y⁻¹ ^ 2 : ℝ) • density 1 ψ
  have transport (p q : (Fin N → Bool) → Prop) (hpq : p = q)
      (dp : DecidablePred p) (dq : DecidablePred q) :
      @endpoint p dp = @endpoint q dq := by
    subst q
    have hdec : dp = dq := funext fun s => Subsingleton.elim (dp s) (dq s)
    exact congrArg (fun dec : DecidablePred p => @endpoint p dec) hdec
  have upstream : @endpoint (Adm N) (decAdm N) := by
    with_unfolding_all
      exact D5.S3.Quantum.SpinChains.StaggeredM1EndpointDensity.result n hn y hy
  have adapted : @endpoint (M1Endpoint.admissible N) (M1Endpoint.decAdmissible N) :=
    Eq.mp (transport (Adm N) (M1Endpoint.admissible N) (admissible_eq N).symm
      (decAdm N) (M1Endpoint.decAdmissible N)) upstream
  with_unfolding_all
    exact adapted
