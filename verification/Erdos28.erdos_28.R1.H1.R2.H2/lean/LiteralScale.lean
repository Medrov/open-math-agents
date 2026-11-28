import Equivalence
import Mathlib.Analysis.Real.Sqrt

/-! Numerical bounds for the finite three-baseline argument at the factor
1024(g+3)^4 in the H2 statement. -/

namespace Astra.Erdos28.LiteralScale

/-- Elementary geometric tail bound with q=16/N, using eight finite blocks. -/
theorem tail {N : ℕ} (big : 1024 ≤ N) {q t : ℝ} (hq : 0<q) (ht : 0≤t)
    (total : q+t=1) (scale : (N:ℝ)*q=16) : t^((N+1)/2) ≤ 1/150 := by
  let k := N/16
  have nk : 7*N≤128*k := by dsimp [k]; omega
  have nr : 7*(N:ℝ)≤128*(k:ℝ) := by exact_mod_cast nk
  have kq := mul_le_mul_of_nonneg_right nr hq.le
  have hkq : 7/8 ≤ (k:ℝ)*q := by linarith
  have t1 : t≤1 := by linarith
  have prod0 : 0≤(1+q)*t := mul_nonneg (by linarith) ht
  have prod1 : (1+q)*t ≤ 1 := by rw [show t=1-q by linarith]; nlinarith only [sq_nonneg q]
  have bern := one_add_mul_le_pow (show -2≤q by linarith) k
  have bound : (1+(k:ℝ)*q)*t^k ≤ 1 := calc
    _ ≤ (1+q)^k*t^k := mul_le_mul_of_nonneg_right bern (pow_nonneg ht _)
    _ = ((1+q)*t)^k := (mul_pow ..).symm
    _ ≤ 1 := pow_le_one₀ prod0 prod1
  have short : t^k ≤ 8/15 := by
    nlinarith only [bound,mul_le_mul_of_nonneg_right hkq (pow_nonneg ht k)]
  calc
    _ ≤ t^(k*8) := pow_le_pow_of_le_one ht t1 (by dsimp [k]; omega)
    _ = (t^k)^8 := pow_mul t k 8
    _ ≤ (8/15:ℝ)^8 := pow_le_pow_left₀ (pow_nonneg ht _) short _
    _ ≤ 1/150 := by norm_num

theorem scale_bounds {N : ℕ} (big : 6718464≤N)
    {q : ℝ} (hq : 0<q) (scale : (N:ℝ)*q=16) : q ≤ 1/(648:ℝ)^2 := by
  have lower : (6718464:ℝ) ≤ N := by exact_mod_cast big
  nlinarith only [mul_le_mul_of_nonneg_right lower hq.le,scale]

/-- The geometric, Fourier and pointwise moment inequalities rule out fewer
than N/(128g²) six-fold targets. -/
theorem count_bound {g N H : ℕ} (hg : 6≤g) (large : 6718464≤N)
    {q X μ E J δ : ℝ} (hq : 0<q) (sized : (N:ℝ)*q=16)
    (mean : μ=q*X^2)
    (low : 2-2*δ-q*X≤μ) (high : μ≤4+q*X+(g:ℝ)*(q*(H:ℝ)))
    (upper : E-6*μ+9≤1+8*δ+3*(q*X)+(g:ℝ)^2*(q*(H:ℝ)))
    (fourier : μ≤E-6*μ+9+6*q*X*J)
    (tailBound : δ≤1/150) (j0 : 0≤J) (small : Real.sqrt q*J≤1/16) :
    N ≤ 128*g^2*H := by
  by_contra! sparse
  have sp : (128:ℝ)*(g:ℝ)^2*(H:ℝ)<(N:ℝ) := by exact_mod_cast sparse
  have gr : (6:ℝ) ≤ g := by exact_mod_cast hg
  have g0 : 0≤(g:ℝ) := Nat.cast_nonneg _
  have h0 : 0≤(H:ℝ) := Nat.cast_nonneg _
  have weight : (g:ℝ)^2*(q*(H:ℝ))<1/8 := by
    nlinarith only [mul_lt_mul_of_pos_right sp hq,sized]
  have cmpg : (g:ℝ)≤(g:ℝ)^2 := by nlinarith only [mul_nonneg g0 (show 0≤(g:ℝ)-1 by linarith)]
  have w1 := mul_le_mul_of_nonneg_right cmpg (mul_nonneg hq.le h0)
  have scale := scale_bounds large hq sized
  have young : q*X ≤ q+μ/4 := by nlinarith only [mean,mul_nonneg hq.le (sq_nonneg (X-2))]
  have mu6 : μ≤6 := by linarith
  have o2 : (q*X)^2 ≤ (1/200:ℝ)^2 := by
    nlinarith only [scale,mul_le_mul_of_nonneg_left mu6 hq.le,congrArg (q*·) mean]
  have odd : q*X ≤ 1/200 := by
    by_contra! c
    nlinarith only [o2,mul_pos (sub_pos.mpr c) (show 0<q*X+1/200 by linarith)]
  have muBound : μ≤83/20 := by linarith
  have sqx : (Real.sqrt q*X)^2 = μ := by rw [mul_pow,Real.sq_sqrt hq.le,mean]
  have root : Real.sqrt q*X≤41/20 := by
    by_contra! c
    nlinarith only [sqx,muBound,mul_pos (sub_pos.mpr c)
      (show 0<Real.sqrt q*X+41/20 by linarith)]
  have s0 := mul_nonneg (Real.sqrt_nonneg q) j0
  have norm := mul_le_mul root small s0 (by norm_num : (0:ℝ)≤41/20)
  have product : (Real.sqrt q*X)*(Real.sqrt q*J) = q*X*J := by
    nlinarith only [congrArg (·*(X*J)) (Real.sq_sqrt hq.le)]
  rw [product] at norm
  linarith

end Astra.Erdos28.LiteralScale

