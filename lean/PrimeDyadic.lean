import SaturatedBorder
import TwoSaturation
import ModularRank
import TailCriterion
import Mathlib.Data.Nat.Log

/-! The two original orders from finite binary data, with a precision bound depending only
on the size of the prime rectangle. -/
namespace Astra71524.PrimeDyadic

open Matrix PrimitiveBorder SaturatedBorder CommonCofactors

def row (m r : ℕ) (j : Fin (m+1)) : ℤ := entry r (2*j.val+2)

/-- The absolute determinant of a binary square of order n is strictly below 2^capacity n. -/
def capacity (n : ℕ) : ℕ := Nat.log 2 (n^n) / 2 + 1

def bits (m : ℕ) : ℕ := capacity (m+1)

def precision (m h : ℕ) : ℕ := max 1 (bits m - h)

theorem binary_bound (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1) : A.det.natAbs < 2^(capacity n) := by
  have had := ModularRank.binary_det_sq_le A binary
  have logbound := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n^n)
  have exp_le : Nat.log 2 (n^n) + 1 ≤ capacity n * 2 := by unfold capacity; omega
  have bound := (had.trans_lt logbound).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) exp_le)
  rw [pow_mul] at bound
  exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp bound

theorem boundary_bound (m r h : ℕ) :
    (attach (inside m) (row m r)).det.natAbs < 2^(h+precision m h) := by
  have binary (i j : Fin (m+1)) : attach (inside m) (row m r) i j = 0 ∨
      attach (inside m) (row m r) i j = 1 := by
    have cell (a b : ℕ) : entry a b = 0 ∨ entry a b = 1 := by unfold entry; split <;> simp
    exact Fin.cases (cell r _) (fun l => cell (2*l.val+3) _) i
  apply (binary_bound (m+1) _ binary).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) ?_)
  change bits m ≤ h+precision m h
  unfold precision
  omega

theorem boundary_score (m r : ℕ) : (attach (inside m) (row m r)).det = score m r :=
  det_attach _ _

/-- Saturation can be stopped after a prescribed number of halvings even if the rectangle
does not have full rank: by this point every maximal minor is exactly zero. -/
theorem exhausted {m h : ℕ} (T : Matrix (Fin m) (Fin (m+1)) ℤ) (L : Matrix (Fin m) (Fin m) ℤ)
    (fac : inside m = L*T) (power : L.det = (2:ℤ)^h) (large : capacity m ≤ h) :
    (∀ j, TwoSaturation.minor (inside m) j = 0) ∧ ∀ r, score m r = 0 := by
  have all (j : Fin (m+1)) : TwoSaturation.minor (inside m) j = 0 := by
    have factor : TwoSaturation.minor (inside m) j = (2:ℤ)^h * TwoSaturation.minor T j := by
      rw [fac, TwoSaturation.minor_left_mul, power]
    have d : 2^h ∣ (TwoSaturation.minor (inside m) j).natAbs :=
      Int.natCast_dvd.mp (by simpa using (show (2:ℤ)^h ∣ TwoSaturation.minor (inside m) j from ⟨_,factor⟩))
    have bound : (TwoSaturation.minor (inside m) j).natAbs < 2^(capacity m) := by
      apply binary_bound
      intro i l
      change entry _ _ = 0 ∨ entry _ _ = 1
      unfold entry; split <;> simp
    by_contra nz
    exact (not_le_of_gt (bound.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) large)))
      (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) d)
  refine ⟨all, fun r => ?_⟩
  unfold TwoSaturation.minor at all
  simp [score, cofactor, all]

/-- All finite entries can be checked without knowing any determinant value of a preceding
prime block. The pivot condition involves only the parity of a single transformed minor. -/
def Certificate (m : ℕ) : Prop :=
  ∃ (h : ℕ) (L : Matrix (Fin m) (Fin m) ℤ) (T : Matrix (Fin m) (Fin (m+1)) ℤ)
    (j : Fin (m+1)) (v : Fin (m+1) → ZMod (2^(precision m h))),
    inside m = L*T ∧ L.det = (2:ℤ)^h ∧ Odd (cof T j) ∧
    reduce (precision m h) T *ᵥ v = 0 ∧ v j = 1 ∧
    evaluation (precision m h) (row m 1) v ≠ 0 ∧
    evaluation (precision m h) (row m (2*m+3)) v ≠ 0

/-- Either of the two original orders can be tested by its own boundary evaluation. -/
theorem individual (m h : ℕ) (L : Matrix (Fin m) (Fin m) ℤ) (T : Matrix (Fin m) (Fin (m+1)) ℤ)
    (j : Fin (m+1)) (fac : inside m = L*T) (power : L.det = (2:ℤ)^h) (odd : Odd (cof T j))
    (v : Fin (m+1) → ZMod (2^(precision m h))) (zero : reduce (precision m h) T *ᵥ v = 0)
    (norm : v j = 1) (r : ℕ) :
    evaluation (precision m h) (row m r) v = 0 ↔ score m r = 0 := by
  rw [← boundary_score]
  exact decides_zero h _ (by unfold precision; omega) _ _ _ fac power j odd v zero norm _
    (boundary_bound m r h)

theorem pair_iff (m : ℕ) : (OeisA71524.a (2*(m+1)) ≠ 0 ∧ OeisA71524.a (2*(m+1)+1) ≠ 0)
    ↔ Certificate m := by
  rw [two_orders]
  constructor
  · rintro ⟨top,bottom⟩
    have full : ∃ j, TwoSaturation.minor (inside m) j ≠ 0 := by
      by_contra! all
      apply top
      unfold TwoSaturation.minor at all
      simp [score, cofactor, all]
    obtain ⟨h,L,T,fac,power,j,hj⟩ := TwoSaturation.exists_factor _ full
    have odd : Odd (cof T j) := by
      change Odd ((-1:ℤ)^j.val * TwoSaturation.minor T j)
      exact (Odd.pow (by decide : Odd (-1:ℤ))).mul hj
    obtain ⟨v, ⟨zero,norm⟩, _unique⟩ := normalized_exists (precision m h)
      (by unfold precision; omega) T j odd
    exact ⟨h,L,T,j,v,fac,power,odd,zero,norm,
      fun e => top ((individual m h L T j fac power odd v zero norm 1).mp e),
      fun e => bottom ((individual m h L T j fac power odd v zero norm _).mp e)⟩
  · rintro ⟨h,L,T,j,v,fac,power,odd,zero,norm,top,bottom⟩
    exact ⟨fun e => top ((individual m h L T j fac power odd v zero norm 1).mpr e),
      fun e => bottom ((individual m h L T j fac power odd v zero norm _).mpr e)⟩

/-- A single characteristic and a prescribed finite precision suffice at every size. -/
theorem tail_iff (M : ℕ) (large : 14 ≤ M)
    (initial : ∀ n : ℕ, 28 < n → n ≤ 2*M+1 → OeisA71524.a n ≠ 0) :
    (∀ n : ℕ, 28 < n → OeisA71524.a n ≠ 0) ↔ ∀ m ≥ M, Certificate m := by
  constructor
  · intro h m hm
    exact (pair_iff m).mp ⟨h _ (by omega), h _ (by omega)⟩
  · intro cert n hn
    by_cases small : n ≤ 2*M+1
    · exact initial n hn small
    let m := n/2 - 1
    obtain ⟨top, bottom⟩ := (pair_iff m).mpr (cert m (by dsimp [m]; omega))
    rcases Nat.mod_two_eq_zero_or_one n with hp | hp
    · rwa [show n = 2*(m+1) by dsimp [m]; omega]
    · rwa [show n = 2*(m+1)+1 by dsimp [m]; omega]

end Astra71524.PrimeDyadic

#print axioms Astra71524.PrimeDyadic.binary_bound
#print axioms Astra71524.PrimeDyadic.boundary_bound
#print axioms Astra71524.PrimeDyadic.boundary_score
#print axioms Astra71524.PrimeDyadic.exhausted
#print axioms Astra71524.PrimeDyadic.individual
#print axioms Astra71524.PrimeDyadic.pair_iff
#print axioms Astra71524.PrimeDyadic.tail_iff
