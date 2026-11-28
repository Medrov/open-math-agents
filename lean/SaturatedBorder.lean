import PrimitiveBorder
import Mathlib.Data.ZMod.Basic

/-! Exact binary divisibility tests from a rectangle with an odd maximal minor. -/
namespace Astra71524.SaturatedBorder

open Matrix PrimitiveBorder

variable {m : ℕ} {K : Type*} [CommRing K]

/-- A unit maximal minor makes the normalized solution exist and be unique over any residue ring. -/
theorem unique_normalized (T : Matrix (Fin m) (Fin (m+1)) K) (j : Fin (m+1))
    (u : IsUnit (cof T j)) : ∃! v : Fin (m+1) → K, T *ᵥ v = 0 ∧ v j = 1 := by
  obtain ⟨a, ha⟩ := u
  let w := (↑(a⁻¹) : K) • cof T
  have hw : T *ᵥ w = 0 ∧ w j = 1 := by
    constructor
    · rw [show w = (↑(a⁻¹) : K) • cof T by rfl, mulVec_smul, kills_cof, smul_zero]
    · change (↑(a⁻¹) : K) * cof T j = 1
      rw [← ha, Units.inv_mul]
  refine ⟨w, hw, ?_⟩
  rintro v ⟨hv, vj⟩
  funext i
  apply a.mul_right_inj.mp
  have vs := pivot_identity T (Pi.single i 1) v hv j
  have ws := pivot_identity T (Pi.single i 1) w hw.1 j
  simp only [single_dotProduct, one_mul, vj, hw.2, mul_one] at vs ws
  rw [ha, ← vs, ← ws]

theorem odd_unit (k : ℕ) (hk : 0 < k) (x : ℤ) (odd : Odd x) :
    IsUnit (x : ZMod (2^k)) := by
  have h : IsUnit (x.natAbs : ZMod (2^k)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two hk).mpr
      (fun d => (Nat.not_even_iff_odd.mpr odd.natAbs) (even_iff_two_dvd.mpr d))
  rcases x.natAbs_eq with eq | eq
  · rw [eq]
    simpa using h
  · rw [eq]
    simpa using h.neg

def reduce (k : ℕ) (T : Matrix (Fin m) (Fin (m+1)) ℤ) :
    Matrix (Fin m) (Fin (m+1)) (ZMod (2^k)) := T.map (Int.castRingHom _)

def evaluation (k : ℕ) (r : Fin (m+1) → ℤ) (v : Fin (m+1) → ZMod (2^k)) :
    ZMod (2^k) := (fun i => (r i : ZMod (2^k))) ⬝ᵥ v

theorem reduced_unit (k : ℕ) (hk : 0 < k) (T : Matrix (Fin m) (Fin (m+1)) ℤ)
    (j : Fin (m+1)) (odd : Odd (cof T j)) : IsUnit (cof (reduce k T) j) := by
  unfold reduce
  rw [cof_map]
  exact odd_unit k hk _ odd

theorem normalized_exists (k : ℕ) (hk : 0 < k) (T : Matrix (Fin m) (Fin (m+1)) ℤ)
    (j : Fin (m+1)) (odd : Odd (cof T j)) :
    ∃! v : Fin (m+1) → ZMod (2^k), reduce k T *ᵥ v = 0 ∧ v j = 1 :=
  unique_normalized _ j (reduced_unit k hk T j odd)

theorem evaluation_zero_iff (k : ℕ) (hk : 0 < k) (T : Matrix (Fin m) (Fin (m+1)) ℤ)
    (j : Fin (m+1)) (odd : Odd (cof T j)) (v : Fin (m+1) → ZMod (2^k))
    (zero : reduce k T *ᵥ v = 0) (norm : v j = 1) (r : Fin (m+1) → ℤ) :
    evaluation k r v = 0 ↔ (2 : ℤ)^k ∣ r ⬝ᵥ cof T := by
  have castscore : evaluation k r (cof (reduce k T)) = ((r ⬝ᵥ cof T : ℤ) : ZMod (2^k)) := by
    simp only [evaluation, dotProduct, reduce, cof_map (Int.castRingHom (ZMod (2^k))), Int.cast_sum, Int.cast_mul]
    rfl
  have eq := pivot_identity (reduce k T) (fun i => (r i : ZMod (2^k))) v zero j
  change evaluation k r (cof (reduce k T)) * v j = cof (reduce k T) j * evaluation k r v at eq
  rw [norm, mul_one, castscore] at eq
  rw [← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, eq]
  exact ((reduced_unit k hk T j odd).mul_right_inj (b := evaluation k r v) (c := 0)).symm.trans
    (by rw [mul_zero])

theorem score_factor (L : Matrix (Fin m) (Fin m) ℤ) (T : Matrix (Fin m) (Fin (m+1)) ℤ)
    (r : Fin (m+1) → ℤ) : r ⬝ᵥ cof (L*T) = L.det * (r ⬝ᵥ cof T) := by
  simp only [dotProduct, cof_product, Finset.mul_sum, mul_left_comm (r _) L.det]

/-- These two finite data determine divisibility of the actual bordered determinant, including
when the preceding leading square has zero determinant. -/
theorem detects_power (h k : ℕ) (hk : 0 < k) (H T : Matrix (Fin m) (Fin (m+1)) ℤ)
    (L : Matrix (Fin m) (Fin m) ℤ) (fac : H = L*T) (power : L.det = 2^h)
    (j : Fin (m+1)) (odd : Odd (cof T j)) (v : Fin (m+1) → ZMod (2^k))
    (zero : reduce k T *ᵥ v = 0) (norm : v j = 1) (r : Fin (m+1) → ℤ) :
    evaluation k r v = 0 ↔ (2 : ℤ)^(h+k) ∣ (attach H r).det := by
  rw [evaluation_zero_iff k hk T j odd v zero norm, det_attach, fac, score_factor, power, pow_add]
  exact (mul_dvd_mul_iff_left (by positivity : (2:ℤ)^h ≠ 0)).symm

/-- Once the tested power exceeds the absolute determinant, a zero residue is conclusive. -/
theorem decides_zero (h k : ℕ) (hk : 0 < k) (H T : Matrix (Fin m) (Fin (m+1)) ℤ)
    (L : Matrix (Fin m) (Fin m) ℤ) (fac : H = L*T) (power : L.det = 2^h)
    (j : Fin (m+1)) (odd : Odd (cof T j)) (v : Fin (m+1) → ZMod (2^k))
    (zero : reduce k T *ᵥ v = 0) (norm : v j = 1) (r : Fin (m+1) → ℤ)
    (bound : (attach H r).det.natAbs < 2^(h+k)) :
    evaluation k r v = 0 ↔ (attach H r).det = 0 := by
  rw [detects_power h k hk H T L fac power j odd v zero norm r]
  constructor
  · intro dv
    by_contra nz
    have d : 2^(h+k) ∣ (attach H r).det.natAbs := Int.natCast_dvd.mp (by simpa using dv)
    exact (not_le_of_gt bound) (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) d)
  · rintro eq
    rw [eq]
    exact dvd_zero _

/-- The number of row halvings is intrinsic. No larger dyadic factor divides every maximal minor. -/
theorem intrinsic_exponent (h : ℕ) (H T : Matrix (Fin m) (Fin (m+1)) ℤ)
    (L : Matrix (Fin m) (Fin m) ℤ) (fac : H = L*T) (power : L.det = 2^h)
    (j : Fin (m+1)) (odd : Odd (cof T j)) :
    2^h ∣ content (cof H) ∧ ¬ 2^(h+1) ∣ content (cof H) := by
  have e : cof H = fun i => L.det * cof T i := by funext i; rw [fac, cof_product]
  rw [e, content_scale, power, Int.natAbs_pow]
  change 2^h ∣ 2^h * content (cof T) ∧ ¬ 2^(h+1) ∣ 2^h * content (cof T)
  refine ⟨dvd_mul_right .., ?_⟩
  rw [pow_succ, Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2^h)]
  intro even
  have d := even.trans (Finset.gcd_dvd (s := Finset.univ) (f := fun i => (cof T i).natAbs)
    (Finset.mem_univ j))
  exact (Nat.not_even_iff_odd.mpr odd.natAbs) (even_iff_two_dvd.mpr d)

end Astra71524.SaturatedBorder

#print axioms Astra71524.SaturatedBorder.unique_normalized
#print axioms Astra71524.SaturatedBorder.odd_unit
#print axioms Astra71524.SaturatedBorder.reduced_unit
#print axioms Astra71524.SaturatedBorder.normalized_exists
#print axioms Astra71524.SaturatedBorder.evaluation_zero_iff
#print axioms Astra71524.SaturatedBorder.score_factor
#print axioms Astra71524.SaturatedBorder.detects_power
#print axioms Astra71524.SaturatedBorder.decides_zero
#print axioms Astra71524.SaturatedBorder.intrinsic_exponent
