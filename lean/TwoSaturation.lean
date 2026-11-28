import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! Removing the common power of two from the maximal minors of an integer
matrix with one more column than rows. -/
namespace Astra71524.TwoSaturation
open Matrix Finset

def minor {K : Type*} [CommRing K] {m : ℕ} (H : Matrix (Fin m) (Fin (m+1)) K)
    (j : Fin (m+1)) : K :=
  (H.submatrix id j.succAbove).det

def modTwo {m : ℕ} (H : Matrix (Fin m) (Fin (m+1)) ℤ) : Matrix (Fin m) (Fin (m+1)) (ZMod 2) :=
  H.map (Int.castRingHom (ZMod 2))

theorem minor_left_mul {m : ℕ} (L : Matrix (Fin m) (Fin m) ℤ)
    (T : Matrix (Fin m) (Fin (m+1)) ℤ) (j : Fin (m+1)) :
    minor (L*T) j = L.det * minor T j :=
  Matrix.det_mul L (T.submatrix id j.succAbove)

theorem minor_modTwo {m : ℕ} (H : Matrix (Fin m) (Fin (m+1)) ℤ) (j : Fin (m+1)) :
    minor (modTwo H) j = ((minor H j : ℤ) : ZMod 2) :=
  (Int.cast_det (H.submatrix id j.succAbove)).symm

/-- A common right-kernel vector determines one deleted column on which a left
relation of the complementary square already forces a left relation of all H. -/
theorem left_relation_of_minors_zero {K : Type*} [Field K] {m : ℕ}
    (H : Matrix (Fin m) (Fin (m+1)) K) (zero : ∀ j, minor H j = 0) :
    ∃ u : Fin m → K, u ≠ 0 ∧ u ᵥ* H = 0 := by
  let A : Matrix (Fin (m+1)) (Fin (m+1)) K := Fin.cases 0 H
  have singular : A.det = 0 := det_eq_zero_of_row_eq_zero 0 (fun _ => rfl)
  obtain ⟨w, wn, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr singular
  have right : H *ᵥ w = 0 := funext fun i => congrFun hw i.succ
  obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! hall
    exact wn (funext hall)
  obtain ⟨u, un, hu⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr (zero j)
  have off (l : Fin m) : (u ᵥ* H) (j.succAbove l) = 0 := congrFun hu l
  have scalar : (u ᵥ* H) ⬝ᵥ w = 0 := by rw [← dotProduct_mulVec, right, dotProduct_zero]
  rw [dotProduct, Fin.sum_univ_succAbove _ j] at scalar
  have pivot : (u ᵥ* H) j * w j = 0 := by simpa [off] using scalar
  exact ⟨u, un, funext (Fin.succAboveCases j ((mul_eq_zero.mp pivot).resolve_right hj) off)⟩

/-- A nonzero left relation modulo two gives one integral enlargement of the row
lattice. The changed row is the componentwise half of the selected row sum. -/
theorem factor_two_of_relation {m : ℕ} (H : Matrix (Fin m) (Fin (m+1)) ℤ)
    (u : Fin m → ZMod 2) (un : u ≠ 0) (kernel : u ᵥ* modTwo H = 0) :
    ∃ (L : Matrix (Fin m) (Fin m) ℤ) (T : Matrix (Fin m) (Fin (m+1)) ℤ),
      H = L*T ∧ L.det = 2 := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! hall
    exact un (funext hall)
  have binary : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
  let a (l : Fin m) : ℤ := (u l).val
  have ai : a i = 1 := by
    change ((u i).val : ℤ) = 1
    rw [binary _ hi]
    decide
  let t (j : Fin (m+1)) := (a ᵥ* H) j / 2
  have half (j : Fin (m+1)) : (a ᵥ* H) j = 2*t j := by
    have red : ((a ᵥ* H) j : ZMod 2) = 0 := by
      simpa [vecMul, dotProduct, a, modTwo] using congrFun kernel j
    have even := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp red
    dsimp only [t]
    omega
  let T := H.updateRow i t
  let d := Function.update (-a) i (2 : ℤ)
  let L := (1 : Matrix (Fin m) (Fin m) ℤ).updateRow i d
  have diag : d i = 2 := Function.update_self ..
  have detL : L.det = 2 := by
    have h := det_updateRow_sum (1 : Matrix (Fin m) (Fin m) ℤ) i d
    simpa only [← vecMul_eq_sum, vecMul_one, det_one, smul_eq_mul, mul_one, diag] using h
  have undo : d ᵥ* T = H i := by
    funext j
    have hh := half j
    change ∑ l, a l * H l j = 2*t j at hh
    rw [← univ.add_sum_erase _ (mem_univ i), ai, one_mul] at hh
    have rest : ∑ l ∈ univ.erase i, d l * T l j = -∑ l ∈ univ.erase i, a l * H l j := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro l hl
      have ne := Finset.ne_of_mem_erase hl
      simp [d, T, ne, updateRow_ne]
    change ∑ l, d l * T l j = H i j
    rw [← univ.add_sum_erase _ (mem_univ i), diag, rest]
    rw [show T i j = t j by simp [T]]
    omega
  refine ⟨L, T, ?_, detL⟩
  change H = ((1 : Matrix (Fin m) (Fin m) ℤ).updateRow i d) * T
  rw [updateRow_mul, Matrix.one_mul, undo]
  change H = (H.updateRow i t).updateRow i (H i)
  rw [updateRow_idem, updateRow_eq_self]

/-- Every nonzero maximal minor witnesses termination. The product of row
operations has positive determinant, and the final maximal minors include an odd one. -/
theorem exists_factor {m : ℕ} (H : Matrix (Fin m) (Fin (m+1)) ℤ)
    (full : ∃ j, minor H j ≠ 0) :
    ∃ (h : ℕ) (L : Matrix (Fin m) (Fin m) ℤ) (T : Matrix (Fin m) (Fin (m+1)) ℤ),
      H = L*T ∧ L.det = (2 : ℤ)^h ∧ ∃ j, Odd (minor T j) := by
  obtain ⟨j, nonzero⟩ := full
  generalize hz : (minor H j).natAbs = n
  induction n using Nat.strong_induction_on generalizing H with
  | h n ih =>
    by_cases odd : ∃ l, Odd (minor H l)
    · exact ⟨0, 1, H, (Matrix.one_mul H).symm, by simp, odd⟩
    · have zero (l : Fin (m+1)) : minor (modTwo H) l = 0 := by
        rw [minor_modTwo, ZMod.intCast_eq_zero_iff_even]
        exact Int.not_odd_iff_even.mp (fun h => odd ⟨l,h⟩)
      obtain ⟨u, un, hu⟩ := left_relation_of_minors_zero (modTwo H) zero
      obtain ⟨L, T, fac, detL⟩ := factor_two_of_relation H u un hu
      have scales : minor H j = 2 * minor T j := by rw [fac, minor_left_mul, detL]
      have reduced : minor T j ≠ 0 := fun eq => nonzero (by rw [scales, eq, mul_zero])
      have small : (minor T j).natAbs < n := by
        have e := congrArg Int.natAbs scales
        rw [Int.natAbs_mul, hz] at e
        have pos := Int.natAbs_pos.mpr reduced
        norm_num at e
        omega
      obtain ⟨h, P, S, dec, detP, res⟩ := ih _ small T reduced rfl
      refine ⟨h+1, L*P, S, ?_, ?_, res⟩
      · rw [fac, dec, Matrix.mul_assoc]
      · rw [Matrix.det_mul, detL, detP, pow_succ, mul_comm]

/-- A column whose complement in T has odd determinant realizes the exact
common power of two in the original family of maximal minors. -/
theorem exact_common_power {m h : ℕ} {H T : Matrix (Fin m) (Fin (m+1)) ℤ}
    {L : Matrix (Fin m) (Fin m) ℤ} (fac : H = L*T) (detL : L.det = (2 : ℤ)^h)
    (odd : ∃ j, Odd (minor T j)) :
    (∀ j, (2 : ℤ)^h ∣ minor H j) ∧
      ∃ j, Odd (minor T j) ∧ ¬ (2 : ℤ)^(h+1) ∣ minor H j := by
  have scales (j) : minor H j = (2 : ℤ)^h * minor T j := by rw [fac, minor_left_mul, detL]
  obtain ⟨j, hj⟩ := odd
  refine ⟨fun l => ⟨minor T l, scales l⟩, j, hj, ?_⟩
  rw [scales, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero h (by norm_num : (2 : ℤ) ≠ 0))]
  exact fun dvd => Int.not_even_iff_odd.mpr hj (even_iff_two_dvd.mpr dvd)

end Astra71524.TwoSaturation

#print axioms Astra71524.TwoSaturation.minor_left_mul
#print axioms Astra71524.TwoSaturation.minor_modTwo
#print axioms Astra71524.TwoSaturation.left_relation_of_minors_zero
#print axioms Astra71524.TwoSaturation.factor_two_of_relation
#print axioms Astra71524.TwoSaturation.exists_factor
#print axioms Astra71524.TwoSaturation.exact_common_power
