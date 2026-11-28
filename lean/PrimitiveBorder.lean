import BorderVector
import Mathlib.Algebra.GCDMonoid.Finset

/-! The primitive integral kernel and its boundary values for a rectangle of width one
more than its height. All signs refer to the original order of the columns. -/
namespace Astra71524.PrimitiveBorder

open Matrix Finset

variable {m : ℕ} {K : Type*} [CommRing K]

def cof (H : Matrix (Fin m) (Fin (m+1)) K) (j : Fin (m+1)) : K :=
  (-1)^j.val * (H.submatrix id j.succAbove).det

def attach (H : Matrix (Fin m) (Fin (m+1)) K) (r : Fin (m+1) → K) :
    Matrix (Fin (m+1)) (Fin (m+1)) K := Fin.cases r H

theorem det_attach (H : Matrix (Fin m) (Fin (m+1)) K) (r : Fin (m+1) → K) :
    (attach H r).det = r ⬝ᵥ cof H := by
  rw [det_succ_row_zero, dotProduct]
  apply sum_congr rfl
  intro j _
  change (-1 : K)^j.val * r j * (H.submatrix id j.succAbove).det =
    r j * ((-1)^j.val * (H.submatrix id j.succAbove).det)
  ring

theorem kills_cof (H : Matrix (Fin m) (Fin (m+1)) K) : H *ᵥ cof H = 0 := by
  funext i
  change H i ⬝ᵥ cof H = 0
  rw [← det_attach]
  exact det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm rfl

theorem pivot_identity (H : Matrix (Fin m) (Fin (m+1)) K) (r v : Fin (m+1) → K)
    (hv : H *ᵥ v = 0) (j : Fin (m+1)) :
    (r ⬝ᵥ cof H) * v j = cof H j * (r ⬝ᵥ v) := by
  let A := attach H r
  have image : A *ᵥ v = Pi.single 0 (r ⬝ᵥ v) := by
    funext i
    refine Fin.cases ?_ (fun l => ?_) i
    · rw [Pi.single_eq_same]; rfl
    · rw [Pi.single_eq_of_ne (Fin.succ_ne_zero l)]
      exact congrFun hv l
  have corner : A.adjugate j 0 = cof H j := by
    rw [adjugate_fin_succ_eq_det_submatrix]
    simp only [Fin.val_zero, zero_add, cof]
    rfl
  have h := congrArg (fun w => (A.adjugate *ᵥ w) j) image
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply,
    smul_eq_mul, mulVec_single] at h
  change A.det * v j = A.adjugate j 0 * (r ⬝ᵥ v) at h
  simpa only [A, det_attach, corner] using h

theorem cof_product (L : Matrix (Fin m) (Fin m) K) (T : Matrix (Fin m) (Fin (m+1)) K)
    (j : Fin (m+1)) : cof (L*T) j = L.det * cof T j := by
  have sub : (L*T).submatrix id j.succAbove = L * (T.submatrix id j.succAbove) := rfl
  simp only [cof, sub, det_mul]
  ring

theorem cof_map {F : Type*} [CommRing F] (f : K →+* F)
    (H : Matrix (Fin m) (Fin (m+1)) K) (j : Fin (m+1)) :
    cof (H.map f) j = f (cof H j) := by
  simp only [cof, map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  rfl

variable {n : ℕ}

def content (u : Fin n → ℤ) : ℕ := univ.gcd fun i => (u i).natAbs

def primitive (u : Fin n → ℤ) (i : Fin n) : ℤ := u i / (content u : ℤ)

theorem scale_primitive (u : Fin n → ℤ) (i : Fin n) :
    (content u : ℤ) * primitive u i = u i := by
  apply Int.mul_ediv_cancel'
  exact Int.natCast_dvd.mpr (Finset.gcd_dvd (mem_univ i))

theorem content_ne_zero (u : Fin n → ℤ) (h : ∃ i, u i ≠ 0) : content u ≠ 0 := by
  obtain ⟨i, hi⟩ := h
  intro z
  exact hi (by simpa [z] using (scale_primitive u i).symm)

theorem content_scale (z : ℤ) (u : Fin n → ℤ) :
    content (fun i => z * u i) = z.natAbs * content u := by
  simp only [content, Int.natAbs_mul, Finset.gcd_mul_left, normalize_eq]

theorem primitive_content (u : Fin n → ℤ) (h : ∃ i, u i ≠ 0) :
    content (primitive u) = 1 := by
  have eq := content_scale (content u : ℤ) (primitive u)
  simp only [scale_primitive, Int.natAbs_natCast] at eq
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (content_ne_zero u h)) (by simpa using eq.symm)

theorem exists_odd (u : Fin n → ℤ) (h : ∃ i, u i ≠ 0) : ∃ i, Odd (primitive u i) := by
  by_contra! hall
  have d : 2 ∣ content (primitive u) := Finset.dvd_gcd fun i _ =>
    Int.natCast_dvd.mp (even_iff_two_dvd.mp (Int.not_odd_iff_even.mp (hall i)))
  rw [primitive_content u h] at d
  omega

theorem kills_primitive (H : Matrix (Fin m) (Fin (m+1)) ℤ)
    (h : ∃ i, cof H i ≠ 0) : H *ᵥ primitive (cof H) = 0 := by
  have nz : (content (cof H) : ℤ) ≠ 0 := by exact_mod_cast content_ne_zero _ h
  funext i
  apply mul_left_cancel₀ nz
  change (content (cof H) : ℤ) * ((H i) ⬝ᵥ primitive (cof H)) = _ * 0
  simp only [dotProduct, mul_zero, Finset.mul_sum, mul_left_comm _ (H i _), scale_primitive]
  exact congrFun (kills_cof H) i

/-- All integral solutions have an integral coefficient in the primitive kernel basis. -/
theorem integral_kernel (H : Matrix (Fin m) (Fin (m+1)) ℤ)
    (h : ∃ i, cof H i ≠ 0) (v : Fin (m+1) → ℤ) :
    H *ᵥ v = 0 ↔ ∃ z : ℤ, ∀ i, v i = z * primitive (cof H) i := by
  let w := primitive (cof H)
  have scale (i) : (content (cof H) : ℤ) * w i = cof H i := scale_primitive ..
  obtain ⟨j, hj⟩ := h
  have nz : (content (cof H) : ℤ) ≠ 0 := by exact_mod_cast content_ne_zero _ ⟨j,hj⟩
  have wj : w j ≠ 0 := by intro z; exact hj (by rw [← scale j, z, mul_zero])
  constructor
  · intro hv
    have cross (i) : w i * v j = w j * v i := by
      apply mul_left_cancel₀ nz
      rw [← mul_assoc, ← mul_assoc, scale, scale]
      simpa only [single_dotProduct, one_mul] using pivot_identity H (Pi.single i 1) v hv j
    have divides (i) : (w j).natAbs ∣ (v j).natAbs * (w i).natAbs := by
      rw [← Int.natAbs_mul, Int.natAbs_dvd_natAbs, mul_comm, cross]
      exact dvd_mul_right ..
    have common := Finset.dvd_gcd (s := univ) (f := fun i => (v j).natAbs * (w i).natAbs)
      (fun i _ => divides i)
    change _ ∣ _ at common
    rw [Finset.gcd_mul_left, normalize_eq] at common
    change (w j).natAbs ∣ (v j).natAbs * content w at common
    rw [primitive_content _ ⟨j,hj⟩, mul_one, Int.natAbs_dvd_natAbs] at common
    obtain ⟨z, hz⟩ := common
    refine ⟨z, fun i => ?_⟩
    apply mul_left_cancel₀ wj
    rw [← cross, hz]
    ring
  · rintro ⟨z,hz⟩
    have eq : v = z • w := funext hz
    rw [eq, mulVec_smul, kills_primitive H ⟨j,hj⟩, smul_zero]

end Astra71524.PrimitiveBorder

#print axioms Astra71524.PrimitiveBorder.det_attach
#print axioms Astra71524.PrimitiveBorder.kills_cof
#print axioms Astra71524.PrimitiveBorder.pivot_identity
#print axioms Astra71524.PrimitiveBorder.cof_product
#print axioms Astra71524.PrimitiveBorder.cof_map
#print axioms Astra71524.PrimitiveBorder.scale_primitive
#print axioms Astra71524.PrimitiveBorder.content_ne_zero
#print axioms Astra71524.PrimitiveBorder.content_scale
#print axioms Astra71524.PrimitiveBorder.primitive_content
#print axioms Astra71524.PrimitiveBorder.exists_odd
#print axioms Astra71524.PrimitiveBorder.kills_primitive
#print axioms Astra71524.PrimitiveBorder.integral_kernel
