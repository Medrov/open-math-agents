import PrimeDyadic
import DyadicTransport
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-! Two determinant-free congruence tests at an explicit modulus depending on the size alone. -/
namespace Astra71524.FixedPrecision

open Matrix PrimitiveBorder CommonCofactors

def cutoff (m : ℕ) := Nat.log 2 ((m+1).factorial) + 1

def Test (m r : ℕ) : Prop :=
  ∃ v : Fin (m+1) → ℤ,
    (∀ i : Fin m, (2:ℤ)^(cutoff m + cutoff m) ∣ BorderVector.rowSum m (2*i.val+3) v) ∧
    ¬ (2:ℤ)^(cutoff m) ∣ BorderVector.rowSum m r v

theorem factorial_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1) : A.det.natAbs ≤ n.factorial := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (x := (1:ℤ)) (A := A)
    (fun i j => by rcases binary i j with e | e <;> simp [e])
  have z : |A.det| ≤ (n.factorial : ℤ) := by simpa using h
  exact_mod_cast (show (A.det.natAbs:ℤ) ≤ (n.factorial:ℤ) by rwa [Int.natCast_natAbs])

theorem short_not_dvd {x : ℤ} {k : ℕ} (nz : x ≠ 0) (short : x.natAbs < 2^k) :
    ¬ (2:ℤ)^k ∣ x := by
  intro d
  have n : 2^k ∣ x.natAbs := Int.natCast_dvd.mp (by simpa using d)
  exact (not_le_of_gt short) (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) n)

theorem product_survives {x y : ℤ} {k : ℕ} (hx : ¬ (2:ℤ)^k ∣ x) (hy : ¬ (2:ℤ)^k ∣ y) :
    ¬ (2:ℤ)^(k+k) ∣ x*y := by
  have xn : x ≠ 0 := fun eq => hx (eq ▸ dvd_zero _)
  have yn : y ≠ 0 := fun eq => hy (eq ▸ dvd_zero _)
  have val (n : ℕ) (z : ℤ) : (2:ℤ)^n ∣ z ↔ z = 0 ∨ n ≤ padicValInt 2 z :=
    padicValInt_dvd_iff (p := 2) n z
  rw [val] at hx hy ⊢
  rw [padicValInt.mul xn yn]
  have prod := mul_ne_zero xn yn
  omega

theorem kernel_obstruction {m q : ℕ} (H : Matrix (Fin m) (Fin (m+1)) ℤ)
    (r v : Fin (m+1) → ℤ) (j : Fin (m+1))
    (common : ∀ i, (q:ℤ) ∣ H i ⬝ᵥ v) (zero : r ⬝ᵥ cof H = 0) :
    (q:ℤ) ∣ cof H j * (r ⬝ᵥ v) := by
  let f := Int.castRingHom (ZMod q)
  let V := fun i => f (v i)
  let R := fun i => f (r i)
  have image : H.map f *ᵥ V = 0 := by
    funext i
    change (fun l => f (H i l)) ⬝ᵥ V = 0
    calc
      _ = f (H i ⬝ᵥ v) := (f.map_dotProduct (H i) v).symm
      _ = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (common i)
  have cd : R ⬝ᵥ cof (H.map f) = f (r ⬝ᵥ cof H) := by
    rw [f.map_dotProduct]
    apply Finset.sum_congr rfl
    intro l _
    rw [cof_map f]
    rfl
  have h := pivot_identity _ R V image j
  rw [cd, zero, map_zero, zero_mul, cof_map] at h
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  change f (cof H j * (r ⬝ᵥ v)) = 0
  rw [map_mul, f.map_dotProduct]
  exact h.symm

private theorem cell (a b : ℕ) : entry a b = 0 ∨ entry a b = 1 := by unfold entry; split <;> simp

/-- At an old regular block, the explicit congruences test each row separately. -/
theorem test_iff (m r : ℕ) (old : (block m 3).det ≠ 0) : Test m r ↔ score m r ≠ 0 := by
  have limit := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((m+1).factorial)
  have oldsmall : (cofactor m (Fin.last m)).natAbs < 2^(cutoff m) := by
    have h := factorial_bound (block m 3) (fun _ _ => cell _ _)
    have sign : ((-1:ℤ)^m).natAbs = 1 := by simp
    rw [last_cofactor, Int.natAbs_mul, sign, one_mul]
    exact (h.trans (Nat.factorial_le (Nat.le_succ m))).trans_lt limit
  constructor
  · rintro ⟨v,hv,edge⟩ zero
    have nz : cofactor m (Fin.last m) ≠ 0 := by rw [last_cofactor]; exact mul_ne_zero (by simp) old
    apply product_survives (short_not_dvd nz oldsmall) edge
    simpa only [Nat.cast_pow, Nat.cast_ofNat, cof, cofactor, PrimeDyadic.row, dotProduct, BorderVector.rowSum] using kernel_obstruction
      (q := 2^(cutoff m+cutoff m)) (inside m) (PrimeDyadic.row m r) v (Fin.last m)
      (fun i => by simpa only [Nat.cast_pow, Nat.cast_ofNat, inside, dotProduct, BorderVector.rowSum] using hv i) zero
  · intro nz
    have h : (attach (inside m) (PrimeDyadic.row m r)).det.natAbs ≤ (m+1).factorial :=
      factorial_bound _ (fun i j => Fin.cases (cell r _) (fun l => cell (2*l.val+3) _) i)
    rw [PrimeDyadic.boundary_score] at h
    refine ⟨cofactor m, fun i => ?_, short_not_dvd nz (h.trans_lt limit)⟩
    change (2:ℤ)^_ ∣ score m (2*i.val+3)
    rw [common_zero]
    exact dvd_zero _

/-- The first test uses the top boundary, the second the bottom boundary. Their vectors may differ. -/
theorem original_iff (M : ℕ) (large : 14 ≤ M)
    (initial : ∀ n : ℕ, 28 < n → n ≤ 2*M+1 → OeisA71524.a n ≠ 0) :
    (∀ n : ℕ, 28 < n → OeisA71524.a n ≠ 0) ↔
      (∀ m ≥ M, Test m 1) ∧ (∀ m ≥ M, Test m (2*m+3)) := by
  have old_of_order (m : ℕ) (h : OeisA71524.a (2*m+1) ≠ 0) : (block m 3).det ≠ 0 := by
    have e := (Signed.signed_blocks m).2
    change OeisA71524.a (2*m+1) = (-1)^m*(block m 3).det^2 at e
    intro z; exact h (by simp [e,z])
  constructor
  · intro h
    have tests (m : ℕ) (hm : M ≤ m) : Test m 1 ∧ Test m (2*m+3) := by
      have old := old_of_order m (h _ (by omega))
      rw [test_iff m 1 old, test_iff m _ old, ← two_orders]
      exact ⟨h _ (by omega), h _ (by omega)⟩
    exact ⟨fun m hm => (tests m hm).1, fun m hm => (tests m hm).2⟩
  · rintro ⟨top,bottom⟩
    have tail := from_boundary_scores M (old_of_order M (initial _ (by omega) le_rfl))
      (fun m hm old => ⟨(test_iff _ _ old).mp (top m hm), (test_iff _ _ old).mp (bottom m hm)⟩)
    intro n hn
    by_cases small : n ≤ 2*M+1
    · exact initial n hn small
    let m := n/2-1
    obtain ⟨ev,od⟩ := tail m (by dsimp [m]; omega)
    rcases Nat.mod_two_eq_zero_or_one n with par | par
    · rwa [show n=2*(m+1) by dsimp [m]; omega]
    · rwa [show n=2*(m+1)+1 by dsimp [m]; omega]

end Astra71524.FixedPrecision

#print axioms Astra71524.FixedPrecision.factorial_bound
#print axioms Astra71524.FixedPrecision.short_not_dvd
#print axioms Astra71524.FixedPrecision.product_survives
#print axioms Astra71524.FixedPrecision.kernel_obstruction
#print axioms Astra71524.FixedPrecision.test_iff
#print axioms Astra71524.FixedPrecision.original_iff
