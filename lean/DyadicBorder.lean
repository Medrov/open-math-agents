import ModularBorder
import Mathlib.Data.Nat.Log

/-! Certificates for the two prime-indicator borders over a residue ring.
The products involving the old determinant remain explicit in the ring. -/
namespace Astra71524.DyadicBorder

open Matrix CommonCofactors ModularBorder

/-- The adjugate identity at the last column, with no regularity assumptions. -/
theorem border_identity {K : Type*} [CommRing K] {m : ℕ}
    (A : Matrix (Fin (m+1)) (Fin (m+1)) K) (i : Fin (m+1)) (v : Fin (m+1) → K)
    (zero : ∀ j, j ≠ i → (A *ᵥ v) j = 0) :
    A.det * v (Fin.last m) = (-1 : K)^(i.val+m) *
      (A.submatrix i.succAbove (Fin.last m).succAbove).det * (A *ᵥ v) i := by
  have image : A *ᵥ v = Pi.single i ((A *ᵥ v) i) := by
    funext j
    by_cases eq : j = i
    · subst j
      rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne eq, zero j eq]
  have h := congrArg (fun y => (A.adjugate *ᵥ y) (Fin.last m)) image
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply,
    smul_eq_mul, mulVec_single] at h
  change A.det * v (Fin.last m) = A.adjugate (Fin.last m) i * (A *ᵥ v) i at h
  rwa [adjugate_fin_succ_eq_det_submatrix, Fin.val_last] at h

/-- The top and bottom borders have different row signs in natural order. -/
theorem boundary_products (q m : ℕ) (v : Fin (m+1) → ZMod q)
    (zero : ∀ i : Fin m, rowSum q m (2*i.val+3) v = 0) :
    D q (m+1) 1 * v (Fin.last m) = (-1 : ZMod q)^m * (D q m 3 * rowSum q m 1 v) ∧
    D q (m+1) 3 * v (Fin.last m) = D q m 3 * rowSum q m (2*m+3) v := by
  constructor
  · let A := primeMatrix q (m+1) 1
    have zeros (j : Fin (m+1)) : j ≠ 0 → (A *ᵥ v) j = 0 := by
      refine Fin.cases (fun h => (h rfl).elim) (fun i _ => ?_) j
      change rowSum q m (2*(i.val+1)+1) v = 0
      rw [show 2*(i.val+1)+1 = 2*i.val+3 by omega]
      exact zero i
    have old : A.submatrix (0 : Fin (m+1)).succAbove (Fin.last m).succAbove =
        primeMatrix q m 3 := by
      ext i j
      simp only [submatrix_apply, Fin.zero_succAbove, Fin.succAbove_last]
      change (entry (2*(i.val+1)+1) _ : ZMod q) = (entry (2*i.val+3) _ : ZMod q)
      rw [show 2*(i.val+1)+1 = 2*i.val+3 by omega]
      rfl
    have h := border_identity A 0 v zeros
    rw [old, Fin.val_zero, zero_add, mul_assoc] at h
    exact h
  · let A := primeMatrix q (m+1) 3
    have zeros (j : Fin (m+1)) : j ≠ Fin.last m → (A *ᵥ v) j = 0 :=
      Fin.lastCases (fun h => (h rfl).elim) (fun i _ => zero i) j
    have sign : (-1 : ZMod q)^(m+m) = 1 := (show Even (m+m) from ⟨m,rfl⟩).neg_one_pow
    have h := border_identity A (Fin.last m) v zeros
    rw [Fin.val_last, sign, one_mul, Fin.succAbove_last] at h
    exact h

private theorem sign_mul_eq_zero {K : Type*} [CommRing K] (m : ℕ) (x : K) :
    (-1 : K)^m * x = 0 ↔ x = 0 := by
  rcases Nat.even_or_odd m with h | h <;> simp [h.neg_one_pow]

/-- A witness at a specified modulus. A nonzero product is meaningful even when
the old determinant is a zero divisor. -/
def Certifies (q m : ℕ) (v : Fin (m+1) → ZMod q) : Prop :=
  (∀ i : Fin m, rowSum q m (2*i.val+3) v = 0) ∧
    D q m 3 * rowSum q m 1 v ≠ 0 ∧ D q m 3 * rowSum q m (2*m+3) v ≠ 0

theorem step_mod (q m : ℕ) (v : Fin (m+1) → ZMod q) (cert : Certifies q m v) :
    D q (m+1) 1 ≠ 0 ∧ D q (m+1) 3 ≠ 0 := by
  obtain ⟨zero, top, bottom⟩ := cert
  obtain ⟨he, ho⟩ := boundary_products q m v zero
  constructor
  · intro eq
    rw [eq, zero_mul] at he
    exact top ((sign_mul_eq_zero m _).mp he.symm)
  · intro eq
    rw [eq, zero_mul] at ho
    exact bottom ho.symm

/-- A single dyadic certificate establishes both integer determinants and both
original sequence values. -/
theorem dyadic_step (k m : ℕ) (v : Fin (m+1) → ZMod (2^k)) (cert : Certifies (2^k) m v) :
    (block (m+1) 1).det ≠ 0 ∧ (block (m+1) 3).det ≠ 0 ∧
    OeisA71524.a (2*m+2) ≠ 0 ∧ OeisA71524.a (2*m+3) ≠ 0 := by
  obtain ⟨he, ho⟩ := step_mod (2^k) m v cert
  have integral (s : ℕ) (h : D (2^k) (m+1) s ≠ 0) : (block (m+1) s).det ≠ 0 :=
    fun eq => h (by rw [D_eq_cast, eq, Int.cast_zero])
  refine ⟨integral 1 he, integral 3 ho, ?_⟩
  simpa only [show 2*(m+1) = 2*m+2 by omega, show 2*m+2+1 = 2*m+3 by omega] using
    ModularBorder.orders (2^k) (m+1) he ho

def canonical (q m : ℕ) (j : Fin (m+1)) : ZMod q := (cofactor m j : ZMod q)

theorem canonical_eval (q m r : ℕ) : rowSum q m r (canonical q m) = (score m r : ZMod q) := by
  simp only [rowSum, canonical, score, Int.cast_sum, Int.cast_mul]

private theorem product_ne_iff (q m s : ℕ) :
    D q m 3 * D q (m+1) s ≠ 0 ↔ ¬ q ∣ (block m 3).det.natAbs * (block (m+1) s).det.natAbs := by
  simp only [D_eq_cast, ← Int.cast_mul, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.natCast_dvd, Int.natAbs_mul]

/-- Exact precision test for the integer cofactor vector reduced modulo q. -/
theorem canonical_iff (q m : ℕ) :
    Certifies q m (canonical q m) ↔
      (¬ q ∣ (block m 3).det.natAbs * (block (m+1) 1).det.natAbs) ∧
      (¬ q ∣ (block m 3).det.natAbs * (block (m+1) 3).det.natAbs) := by
  rw [← product_ne_iff q m 1, ← product_ne_iff q m 3]
  have upper : rowSum q m 1 (canonical q m) = D q (m+1) 1 := by
    rw [canonical_eval, D_eq_cast, even_det]
  have lower : D q (m+1) 3 = (-1 : ZMod q)^m * rowSum q m (2*m+3) (canonical q m) := by
    rw [D_eq_cast, odd_det, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, canonical_eval]
  have sign : (D q m 3 * D q (m+1) 3 ≠ 0) ↔
      D q m 3 * rowSum q m (2*m+3) (canonical q m) ≠ 0 := by
    rw [lower, mul_left_comm]
    exact not_congr (sign_mul_eq_zero m _)
  rw [Certifies, upper, sign]
  exact ⟨fun h => h.2, fun h => ⟨fun i => by rw [canonical_eval, common_zero, Int.cast_zero], h⟩⟩

def sizeBound (m : ℕ) : ℕ :=
  (block m 3).det.natAbs * max (block (m+1) 1).det.natAbs (block (m+1) 3).det.natAbs

/-- Each precision above the larger absolute determinant product works. -/
theorem canonical_of_lt (k m : ℕ) (old : (block m 3).det ≠ 0)
    (upper : (block (m+1) 1).det ≠ 0) (lower : (block (m+1) 3).det ≠ 0)
    (large : sizeBound m < 2^k) : Certifies (2^k) m (canonical (2^k) m) := by
  apply (canonical_iff _ _).mpr
  have survives (s : ℕ) (nz : (block (m+1) s).det ≠ 0)
      (le : (block (m+1) s).det.natAbs ≤ max (block (m+1) 1).det.natAbs (block (m+1) 3).det.natAbs) :
      ¬ 2^k ∣ (block m 3).det.natAbs * (block (m+1) s).det.natAbs := by
    intro dv
    have bound := Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr old) (Int.natAbs_pos.mpr nz)) dv
    exact (not_le_of_gt ((Nat.mul_le_mul_left _ le).trans_lt large)) bound
  exact ⟨survives 1 upper (le_max_left ..), survives 3 lower (le_max_right ..)⟩

/-- Only finitely many binary digits are needed for each nonsingular triple. -/
theorem exists_dyadic_iff (m : ℕ) :
    (∃ k : ℕ, ∃ v : Fin (m+1) → ZMod (2^k), Certifies (2^k) m v) ↔
      (block m 3).det ≠ 0 ∧ (block (m+1) 1).det ≠ 0 ∧ (block (m+1) 3).det ≠ 0 := by
  constructor
  · rintro ⟨k, v, h⟩
    have old : (block m 3).det ≠ 0 := fun eq => h.2.1 (by simp [D_eq_cast, eq])
    have step := dyadic_step k m v h
    exact ⟨old, step.1, step.2.1⟩
  · rintro ⟨old, upper, lower⟩
    let k := Nat.log 2 (sizeBound m) + 1
    exact ⟨k, canonical (2^k) m, canonical_of_lt k m old upper lower
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)⟩

end Astra71524.DyadicBorder

#print axioms Astra71524.DyadicBorder.border_identity
#print axioms Astra71524.DyadicBorder.boundary_products
#print axioms Astra71524.DyadicBorder.step_mod
#print axioms Astra71524.DyadicBorder.dyadic_step
#print axioms Astra71524.DyadicBorder.canonical_eval
#print axioms Astra71524.DyadicBorder.canonical_iff
#print axioms Astra71524.DyadicBorder.canonical_of_lt
#print axioms Astra71524.DyadicBorder.exists_dyadic_iff
