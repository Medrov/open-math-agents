import CommonCofactors
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.NormDet

/-! Modular witnesses for successive prime-indicator blocks, with the signed integer sequence as target.
The adjugate argument below generalizes the integer bordering lemma in the R2 reduction. -/
namespace Astra71524.ModularBorder

open Matrix CommonCofactors
open scoped Matrix

def primeMatrix (p m s : ℕ) : Matrix (Fin m) (Fin m) (ZMod p) :=
  (block m s).map fun z : ℤ => (z : ZMod p)

def D (p m s : ℕ) : ZMod p := (primeMatrix p m s).det

theorem D_eq_cast (p m s : ℕ) : D p m s = ((block m s).det : ZMod p) :=
  (Int.cast_det (block m s)).symm

def rowSum (p m r : ℕ) (v : Fin (m+1) → ZMod p) : ZMod p :=
  ∑ j, (entry r (2*j.val+2) : ZMod p) * v j

def Witness (p m : ℕ) : Prop :=
  ∃ v : Fin (m+1) → ZMod p, (∀ i : Fin m, rowSum p m (2*i.val+3) v = 0) ∧
    rowSum p m 1 v ≠ 0 ∧ rowSum p m (2*m+3) v ≠ 0

private theorem border {K : Type*} [CommRing K] [IsDomain K] {m : ℕ}
    (A : Matrix (Fin (m+1)) (Fin (m+1)) K) (i : Fin (m+1)) (v : Fin (m+1) → K)
    (minor : (A.submatrix i.succAbove (Fin.last m).succAbove).det ≠ 0)
    (zeros : ∀ k, k ≠ i → (A *ᵥ v) k = 0) (edge : (A *ᵥ v) i ≠ 0) : A.det ≠ 0 := by
  have image : A *ᵥ v = Pi.single i ((A *ᵥ v) i) := by
    funext k
    by_cases eq : k = i
    · subst k
      rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne eq, zeros k eq]
  have corner : A.adjugate (Fin.last m) i ≠ 0 := by
    rw [adjugate_fin_succ_eq_det_submatrix]
    exact mul_ne_zero (by simp) minor
  intro z
  have h := congrArg (fun y => (A.adjugate *ᵥ y) (Fin.last m)) image
  simp only [mulVec_mulVec, adjugate_mul, z, zero_smul, zero_mulVec, Pi.zero_apply, mulVec_single] at h
  exact mul_ne_zero corner edge h.symm

/-- One modular vector certifies both next determinants in the same field. -/
theorem step (p m : ℕ) [Fact p.Prime] (previous : D p m 3 ≠ 0) (v : Fin (m+1) → ZMod p)
    (zero : ∀ i : Fin m, rowSum p m (2*i.val+3) v = 0)
    (upper : rowSum p m 1 v ≠ 0) (lower : rowSum p m (2*m+3) v ≠ 0) :
    D p (m+1) 1 ≠ 0 ∧ D p (m+1) 3 ≠ 0 := by
  constructor
  · apply border (primeMatrix p (m+1) 1) 0 v ?_ ?_ upper
    · have heq : (primeMatrix p (m+1) 1).submatrix (0 : Fin (m+1)).succAbove
          (Fin.last m).succAbove = primeMatrix p m 3 := by
        ext i j
        simp only [submatrix_apply, Fin.zero_succAbove, Fin.succAbove_last]
        change (entry (2*(i.val+1)+1) _ : ZMod p) = (entry (2*i.val+3) _ : ZMod p)
        rw [show 2*(i.val+1)+1 = 2*i.val+3 by omega]
        rfl
      rwa [heq]
    · intro k
      refine Fin.cases (fun h => (h rfl).elim) (fun i _ => ?_) k
      change rowSum p m (2*(i.val+1)+1) v = 0
      rw [show 2*(i.val+1)+1 = 2*i.val+3 by omega]
      exact zero i
  · apply border (primeMatrix p (m+1) 3) (Fin.last m) v ?_ ?_ lower
    · rw [Fin.succAbove_last]
      exact previous
    · intro k
      exact Fin.lastCases (fun h => (h rfl).elim) (fun i _ => zero i) k

theorem step_of_witness (p m : ℕ) [Fact p.Prime] (previous : D p m 3 ≠ 0) (w : Witness p m) :
    D p (m+1) 1 ≠ 0 ∧ D p (m+1) 3 ≠ 0 := by
  obtain ⟨v, zero, upper, lower⟩ := w
  exact step p m previous v zero upper lower

/-- Reduction of the common integer cofactor vector supplies a witness whenever both new determinants survive. -/
theorem witness_iff (p m : ℕ) [Fact p.Prime] (previous : D p m 3 ≠ 0) :
    Witness p m ↔ D p (m+1) 1 ≠ 0 ∧ D p (m+1) 3 ≠ 0 := by
  refine ⟨step_of_witness p m previous, ?_⟩
  rintro ⟨he, ho⟩
  let v (j : Fin (m+1)) : ZMod p := (cofactor m j : ZMod p)
  have eval (r : ℕ) : rowSum p m r v = (score m r : ZMod p) := by
    simp only [rowSum, score, v, Int.cast_sum, Int.cast_mul]
  refine ⟨v, fun i => ?_, ?_, ?_⟩
  · rw [eval, common_zero, Int.cast_zero]
  · rwa [eval, ← even_det, ← D_eq_cast]
  · intro h
    rw [eval] at h
    exact ho (by simp [D_eq_cast, odd_det, Int.cast_mul, h])

theorem even_order (p m : ℕ) (h : D p m 1 ≠ 0) : OeisA71524.a (2*m) ≠ 0 := by
  have e := (Signed.signed_blocks m).1
  change OeisA71524.a (2*m) = (-1)^m * (block m 1).det^2 at e
  have hd : (block m 1).det ≠ 0 := fun z => h (by simp [D_eq_cast, z])
  rw [e]
  exact mul_ne_zero (by simp) (pow_ne_zero _ hd)

theorem odd_order (p m : ℕ) (h : D p m 3 ≠ 0) : OeisA71524.a (2*m+1) ≠ 0 := by
  have e := (Signed.signed_blocks m).2
  change OeisA71524.a (2*m+1) = (-1)^m * (block m 3).det^2 at e
  have hd : (block m 3).det ≠ 0 := fun z => h (by simp [D_eq_cast, z])
  rw [e]
  exact mul_ne_zero (by simp) (pow_ne_zero _ hd)

theorem orders (p m : ℕ) (he : D p m 1 ≠ 0) (ho : D p m 3 ≠ 0) :
    OeisA71524.a (2*m) ≠ 0 ∧ OeisA71524.a (2*m+1) ≠ 0 :=
  ⟨even_order p m he, odd_order p m ho⟩

/-- The odd starting block and witnesses for M ≤ m < N certify both runs up to block size N. -/
theorem «prefix» (p M N : ℕ) [Fact p.Prime] (initial : D p M 3 ≠ 0)
    (w : ∀ m, M ≤ m → m < N → Witness p m) :
    (∀ m, M ≤ m → m ≤ N → D p m 3 ≠ 0) ∧ (∀ m, M < m → m ≤ N → D p m 1 ≠ 0) := by
  have odd (m : ℕ) (hm : M ≤ m) : m ≤ N → D p m 3 ≠ 0 := by
    induction m, hm using Nat.le_induction with
    | base => exact fun _ => initial
    | succ k hk ih => exact fun hN => (step_of_witness p k (ih (by omega)) (w k hk (by omega))).2
  refine ⟨odd, ?_⟩
  rintro (_ | m) hm hN
  · omega
  · exact (step_of_witness p m (odd m (by omega) (by omega)) (w m (by omega) (by omega))).1

theorem prefix_orders (p M N : ℕ) [Fact p.Prime] (initial : D p M 3 ≠ 0)
    (w : ∀ m, M ≤ m → m < N → Witness p m)
    (n : ℕ) (lo : 2*M+1 ≤ n) (hi : n ≤ 2*N+1) : OeisA71524.a n ≠ 0 := by
  obtain ⟨odd, even⟩ := «prefix» p M N initial w
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have eq : n = 2*(n/2) := by omega
    have h' := even_order p (n/2) (even _ (by omega) (by omega))
    rwa [← eq] at h'
  · have eq : n = 2*(n/2)+1 := by omega
    have h' := odd_order p (n/2) (odd _ (by omega) (by omega))
    rwa [← eq] at h'

/-- Entries in natural row and column order for the first odd block. -/
private def seedMatrix : Matrix (Fin 14) (Fin 14) ℤ :=
  !![1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1;
     1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0;
     0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0;
     0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0;
     1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1;
     1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1;
     1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0;
     0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0;
     0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0;
     0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1;
     1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0;
     0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
/-- Entrywise primality checks and Bird's determinant algorithm certify the signed value. -/
theorem seed_determinant : (block 14 3).det = 42 := by
  have entries : ∀ i j : Fin 14, block 14 3 i j = seedMatrix i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  rw [show block 14 3 = seedMatrix from Matrix.ext entries, seedMatrix]
  eval_det

theorem seed_value (p : ℕ) : D p 14 3 = 42 := by
  rw [D_eq_cast, seed_determinant]
  norm_num

theorem seed_iff (p : ℕ) : D p 14 3 ≠ 0 ↔ ¬ p ∣ 42 := by
  rw [seed_value]
  exact not_congr (ZMod.natCast_eq_zero_iff 42 p)

theorem seed (p : ℕ) (hp : ¬ p ∣ 42) : D p 14 3 ≠ 0 := (seed_iff p).mpr hp

/-- Exactly the three prime divisors of 42 are excluded at block size 14. -/
theorem seed_prime_iff (p : ℕ) [Fact p.Prime] : D p 14 3 ≠ 0 ↔ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 7 := by
  have factors : (42 : ℕ).primeFactors = {2, 3, 7} := by decide +kernel
  have eq : p ∈ (42 : ℕ).primeFactors ↔ p ∣ 42 :=
    (Nat.mem_primeFactors_of_ne_zero (by decide)).trans ⟨And.right, fun h => ⟨Fact.out, h⟩⟩
  rw [seed_iff, ← eq, factors]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

end Astra71524.ModularBorder

#print axioms Astra71524.ModularBorder.D_eq_cast
#print axioms Astra71524.ModularBorder.step
#print axioms Astra71524.ModularBorder.witness_iff
#print axioms Astra71524.ModularBorder.orders
#print axioms Astra71524.ModularBorder.prefix
#print axioms Astra71524.ModularBorder.prefix_orders
#print axioms Astra71524.ModularBorder.seed_determinant
#print axioms Astra71524.ModularBorder.seed
#print axioms Astra71524.ModularBorder.seed_prime_iff
