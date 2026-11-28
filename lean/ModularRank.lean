import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.Analysis.InnerProductSpace.Orientation

/-! A bound on rank loss when a nonzero integral minor is reduced modulo a prime. -/
namespace Astra71524.ModularRank

open Module

/-- Reduction modulo a prime gives a quotient of the integral cokernel. Its order
is exactly the prime raised to the nullity of the reduced square matrix. -/
theorem prime_pow_nullity_dvd {k p : ℕ} [Fact p.Prime] (A : Matrix (Fin k) (Fin k) ℤ) :
    p ^ (k - (A.map (Int.castRingHom (ZMod p))).rank) ∣ A.det.natAbs := by
  classical
  by_cases zero : A.det = 0
  · simp [zero]
  let F := ZMod p
  let castMap := Int.castRingHom F
  let B := A.map castMap
  let red : (Fin k → ℤ) →+ (Fin k → F) :=
    { toFun := fun v i => castMap (v i)
      map_zero' := by ext i; exact map_zero castMap
      map_add' := by intro v w; ext i; exact map_add castMap _ _ }
  have onto : Function.Surjective red := by
    intro y
    choose x hx using fun i => ZMod.intCast_surjective (y i)
    exact ⟨x, funext hx⟩
  let N := A.mulVecLin.range
  let P := B.mulVecLin.range
  have inc : N.toAddSubgroup ≤ P.toAddSubgroup.comap red := by
    rintro _ ⟨v, rfl⟩
    refine ⟨red v, funext fun i => ?_⟩
    exact (castMap.map_mulVec A v i).symm
  have divides : P.toAddSubgroup.index ∣ N.toAddSubgroup.index := by
    simpa only [AddSubgroup.index_comap_of_surjective _ onto] using
      AddSubgroup.index_dvd_of_le inc
  have inj : Function.Injective A.mulVecLin :=
    Matrix.mulVec_injective_of_det_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero zero)
  let e := LinearEquiv.ofInjective A.mulVecLin inj
  have intIndex : A.det.natAbs = N.toAddSubgroup.index := by
    rw [← LinearMap.det_toLin' A]
    exact N.natAbs_det_equiv e
  have dim := P.finrank_quotient_add_finrank
  rw [Module.finrank_pi, Fintype.card_fin] at dim
  have expn : finrank F ((Fin k → F) ⧸ P) = k - B.rank := by
    change _ = k - finrank F P
    omega
  have modIndex : P.toAddSubgroup.index = p ^ (k - B.rank) := by
    change Nat.card ((Fin k → F) ⧸ P) = _
    rw [Module.natCard_eq_pow_finrank (K := F), expn, Nat.card_eq_fintype_card]
    exact congrArg (fun a : ℕ => a ^ (k - B.rank)) (ZMod.card p)
  exact intIndex ▸ modIndex ▸ divides

/-- Hadamard's inequality in integral form for a square zero–one minor. -/
theorem binary_det_sq_le {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ)
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1) : A.det.natAbs ^ 2 ≤ k ^ k := by
  classical
  let B := EuclideanSpace.basisFun (Fin k) ℝ
  let cols (j : Fin k) : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun i => (A i j : ℝ))
  letI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin k)) = k) :=
    ⟨by simpa using Module.finrank_eq_card_basis B.toBasis⟩
  have matrix_eq : B.toBasis.toMatrix cols = (Int.castRingHom ℝ).mapMatrix A := by
    ext i j
    rw [Module.Basis.toMatrix_apply, B.coe_toBasis_repr_apply]
    exact EuclideanSpace.basisFun_repr (Fin k) ℝ (cols j) i
  have det_eq : B.toBasis.det cols = (A.det : ℝ) := by
    rw [Module.Basis.det_apply, matrix_eq, ← RingHom.map_det]
    rfl
  have volume := B.toBasis.orientation.abs_volumeForm_apply_le cols
  rw [B.toBasis.orientation.volumeForm_robust' B, det_eq] at volume
  have norm_sq (j : Fin k) : ‖cols j‖^2 ≤ (k : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin k, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        change (A i j : ℝ)^2 ≤ 1
        rcases binary i j with h | h <;> simp [h]
      _ = _ := by simp
  have upper := pow_le_pow_left₀ (abs_nonneg _) volume 2
  rw [← Finset.prod_pow] at upper
  have bounded : (∏ j, ‖cols j‖ ^ 2) ≤ (k : ℝ)^k := by
    simpa using (Finset.prod_le_prod (fun (j : Fin k) _ => sq_nonneg ‖cols j‖)
      (fun (j : Fin k) _ => norm_sq j) : (∏ j, ‖cols j‖^2) ≤ ∏ _j : Fin k, (k : ℝ))
  have result := upper.trans bounded
  apply (Nat.cast_le (α := ℤ)).mp
  rw [Nat.cast_pow, Int.natCast_natAbs]
  exact_mod_cast result

/-- A nonzero binary minor keeps a quantitative part of its rank in every
prime characteristic, including primes that divide its determinant. -/
theorem binary_rank_loss {k p : ℕ} [Fact p.Prime] (A : Matrix (Fin k) (Fin k) ℤ)
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1) (nonsingular : A.det ≠ 0) :
    (p ^ (k - (A.map (Int.castRingHom (ZMod p))).rank))^2 ≤ k^k := by
  have le := Nat.le_of_dvd (Int.natAbs_pos.mpr nonsingular) (prime_pow_nullity_dvd A (p:=p))
  exact (Nat.pow_le_pow_left le 2).trans (binary_det_sq_le A binary)

end Astra71524.ModularRank

#print axioms Astra71524.ModularRank.prime_pow_nullity_dvd
#print axioms Astra71524.ModularRank.binary_det_sq_le
#print axioms Astra71524.ModularRank.binary_rank_loss
