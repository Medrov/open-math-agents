import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! The coefficients of the square root of the geometric series and finite bounds
for their weighted squares. -/

namespace Astra.Erdos28.RootKernel

open Finset

noncomputable def coeff (k : ℕ) : ℝ := (k.centralBinom : ℝ) / 4 ^ k

theorem coeff_nonneg (k : ℕ) : 0 ≤ coeff k := by
  unfold coeff
  positivity

@[simp] theorem coeff_zero : coeff 0 = 1 := by simp [coeff]

private theorem step (k : ℕ) :
    ((k : ℝ)+1) * coeff (k+1) = ((k : ℝ)+1/2) * coeff k := by
  have recurrence : ((k : ℝ)+1) * ((k+1).centralBinom : ℝ) =
      2 * (2 * (k : ℝ)+1) * (k.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  unfold coeff
  rw [pow_succ]
  field_simp
  linarith

theorem convolution_antidiagonal (n : ℕ) :
    ∑ p ∈ antidiagonal n, coeff p.1 * coeff p.2 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let w (p : ℕ × ℕ) := coeff p.1 * coeff p.2
    let first (p : ℕ × ℕ) := ((p.1 : ℝ) * coeff p.1) * coeff p.2
    let second (p : ℕ × ℕ) := coeff p.1 * ((p.2 : ℝ) * coeff p.2)
    have identity :
        ((n : ℝ)+1) * (∑ p ∈ antidiagonal (n+1), w p) =
          ((n : ℝ)+1) * (∑ p ∈ antidiagonal n, w p) := by
      calc
        _ = ∑ p ∈ antidiagonal (n+1), (first p + second p) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro p hp
          have h : (p.1 : ℝ) + (p.2 : ℝ) = n+1 := by
            exact_mod_cast HasAntidiagonal.mem_antidiagonal.mp hp
          dsimp [w,first,second]
          rw [← h]
          ring
        _ = (∑ p ∈ antidiagonal n, first (p.1+1,p.2)) +
            (∑ p ∈ antidiagonal n, second (p.1,p.2+1)) := by
          rw [sum_add_distrib, Nat.sum_antidiagonal_succ (f := first),
            Nat.sum_antidiagonal_succ' (f := second)]
          simp [first,second]
        _ = _ := by
          rw [← sum_add_distrib,mul_sum]
          apply sum_congr rfl
          intro p hp
          have h : (p.1 : ℝ) + (p.2 : ℝ) = n := by
            exact_mod_cast HasAntidiagonal.mem_antidiagonal.mp hp
          dsimp [w,first,second]
          push_cast
          rw [step,step,← h]
          ring
    change ∑ p ∈ antidiagonal n, w p = 1 at ih
    rw [ih,mul_one] at identity
    change ∑ p ∈ antidiagonal (n+1), w p = 1
    apply (mul_left_cancel₀ (show (n : ℝ)+1 ≠ 0 by positivity))
    simpa only [mul_one] using identity

theorem convolution_one (n : ℕ) :
    ∑ i ∈ range (n+1), coeff i * coeff (n-i) = 1 := by
  simpa only [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i * coeff j)]
    using convolution_antidiagonal n

theorem square_le (k : ℕ) : coeff k ^ 2 ≤ 1 / ((k : ℝ)+1) := by
  have weighted (k : ℕ) : coeff k ^ 2 * ((k : ℝ)+1) ≤ 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := congrArg (fun x : ℝ => x ^ 2) (step k)
      push_cast
      apply (mul_le_mul_iff_right₀ (show 0 < ((k : ℝ)+1)^2 by positivity)).mp
      calc
        _ = (coeff k)^2 * (((k : ℝ)+1/2)^2*((k : ℝ)+1+1)) := by
          linear_combination ((k : ℝ)+1+1) * h
        _ ≤ coeff k ^ 2 * (((k : ℝ)+1)*((k : ℝ)+1)^2) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          nlinarith only [Nat.cast_nonneg (α := ℝ) k]
        _ ≤ _ := by
          have m := mul_le_mul_of_nonneg_right ih (sq_nonneg ((k : ℝ)+1))
          nlinarith only [m]
  exact (le_div_iff₀ (show 0 < (k : ℝ)+1 by positivity)).mpr (weighted k)

private noncomputable def harmonicPart (m : ℕ) : ℝ :=
  ∑ k ∈ range m, 1/((k : ℝ)+1)

private theorem harmonic_doubling (m : ℕ) (hm : 0 < m) :
    harmonicPart (m+m) ≤ harmonicPart m + 1 := by
  unfold harmonicPart
  rw [sum_range_add]
  refine add_le_add le_rfl ?_
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  calc
    _ ≤ ∑ _k ∈ range m, 1/(m : ℝ) := by
      apply sum_le_sum
      intro k _
      apply one_div_le_one_div_of_le hm'
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    _ = 1 := by simp [one_div,hm'.ne']

private theorem harmonic_block : harmonicPart 1024 ≤ 11 := by
  have bound (j : ℕ) : harmonicPart (2^j) ≤ (j : ℝ)+1 := by
    induction j with
    | zero => simp [harmonicPart]
    | succ j ih =>
      rw [pow_succ,Nat.mul_two]
      have h := harmonic_doubling (2^j) (by positivity)
      push_cast
      linarith
  convert bound 10 using 1 <;> norm_num

private theorem reciprocal_square (x : ℝ) (hx : 0 < x) :
    (1/(x+1))^2 ≤ 1/x - 1/(x+1) := by
  have hp : 0 < x+1 := by linarith
  field_simp
  linarith

theorem mass_with_head {q : ℝ} (hq : 0 < q) (hsmall : q ≤ 1/(648 : ℝ)^2) (M : ℕ) :
    Real.sqrt q * (∑ k ∈ range M, coeff k ^ 2 * (1-q)^k) ≤ 11*Real.sqrt q+1/32 := by
  let t := 1-q
  let u := Real.sqrt q
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u^2 = q := Real.sq_sqrt hq.le
  have pow_bounds (k : ℕ) : 0 ≤ t^k ∧ t^k ≤ 1 :=
    ⟨pow_nonneg ht _,pow_le_one₀ ht ht1⟩
  let f (k : ℕ) := coeff k ^ 2 * t^k
  have nonneg (k : ℕ) : 0 ≤ f k := mul_nonneg (sq_nonneg _) (pow_bounds k).1
  have head : ∑ k ∈ range 1024, f k ≤ 11 := by
    apply le_trans _ harmonic_block
    apply sum_le_sum
    intro k _
    exact (mul_le_of_le_one_right (sq_nonneg _) (pow_bounds k).2).trans (square_le k)
  let d (k : ℕ) := 1/((k : ℝ)+1024)
  have tailTerm (k : ℕ) : u*f (1024+k) ≤ 16*(d k-d (k+1))+(q/64)*t^k := by
    let x := (k : ℝ)+1024
    let b := 1/(x+1)
    have hx : 0 < x := by dsimp [x]; positivity
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have xb : coeff (1024+k)^2 ≤ b := by
      convert square_le (1024+k) using 1
      dsimp [b,x]
      push_cast
      ring
    have wp : t^(1024+k) ≤ t^k := by
      rw [pow_add]
      exact mul_le_of_le_one_left (pow_bounds k).1 (pow_bounds 1024).2
    have young : u*(b*t^k) ≤ 16*b^2 + (q/64)*t^k := by
      have s := sq_nonneg (4*b-u*t^k/8)
      have sq : (t^k)^2 ≤ t^k := by
        rw [sq]; exact mul_le_of_le_one_right (pow_bounds k).1 (pow_bounds k).2
      have ys := mul_le_mul_of_nonneg_left sq hq.le
      calc _ ≤ 16*b^2+(u*t^k)^2/64 := by nlinarith only [s]
           _ ≤ _ := by rw [mul_pow,hu2]; linarith
    have drep : d k-d (k+1) = 1/x-1/(x+1) := by
      dsimp [d,x]
      push_cast
      ring
    calc
      _ ≤ u*(b*t^k) := mul_le_mul_of_nonneg_left
        (mul_le_mul xb wp (pow_bounds _).1 hb) hu
      _ ≤ _ := young.trans (by rw [drep]; gcongr; exact reciprocal_square x hx)
  have telescopes (n : ℕ) : ∑ k ∈ range n, (d k-d (k+1)) = d 0-d n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; ring
  have totalTail : u * (∑ k ∈ range M, f (1024+k)) ≤ 1/32 := by
    rw [mul_sum]
    apply (sum_le_sum (fun k _ => tailTerm k)).trans
    rw [sum_add_distrib,← mul_sum,← mul_sum,telescopes]
    have geom := geom_sum_mul_neg t M
    have oneSub : 1-t=q := by dsimp [t]; ring
    rw [oneSub] at geom
    have dn : 0 ≤ d M := by dsimp [d]; positivity
    have start : d 0 = 1/1024 := by norm_num [d]
    rw [start]
    nlinarith only [geom,dn,(pow_bounds M).1]
  have longer : (∑ k ∈ range M, f k) ≤ ∑ k ∈ range (1024+M), f k := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    exact fun i _ _ => nonneg i
  change u * (∑ k ∈ range M, f k) ≤ 11*u+1/32
  apply (mul_le_mul_of_nonneg_left longer hu).trans
  rw [sum_range_add,mul_add]
  have first := mul_le_mul_of_nonneg_left head hu
  linarith

theorem small_mass {q : ℝ} (hq : 0 < q) (hsmall : q ≤ 1/(648 : ℝ)^2) (M : ℕ) :
    Real.sqrt q * (∑ k ∈ range M, coeff k ^ 2 * (1-q)^k) ≤ 1/16 := by
  have hu := Real.sq_sqrt hq.le
  have bound : Real.sqrt q ≤ 1/648 := by nlinarith
  linarith only [mass_with_head hq hsmall M, bound]

end Astra.Erdos28.RootKernel
