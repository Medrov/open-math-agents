import OMAReductions.R_Erdos28_erdos_28_R1_H1_R2
import RootKernel

/-!
# A finite spectral estimate with a square-root generating polynomial

The circle average is Mathlib's `Polynomial.sum_sq_norm_coeff_eq_circleAverage`.
The use of that finite Parseval identity and the calculation of representation
coefficients follow Anmol Sahu and OpenAI Codex, proof of Left to Solve's
`Erdos28.erdos_28.R1.H1.R2.H1` at revision `4c2860a6`. Here the
comparison polynomial is itself a square with nonnegative coefficients.
-/

namespace Astra.Erdos28.RootSpectrum

open Finset Polynomial AdditiveCombinatorics
open scoped Classical

private noncomputable def energy (P : ℂ[X]) : ℝ :=
  ∑ n∈P.support, ‖P.coeff n‖^2

private theorem circle_estimate (F H : ℂ[X]) (x b : ℝ) (hx : 0≤x) (hb : 0≤b) :
    2*x*energy F ≤ x^2 + energy (F^2-C (b : ℂ)*H^2) + (2*b)*x*energy H := by
  let size (P : ℂ[X]) (z : ℂ) := ‖P.eval z‖^2
  let avg (f : ℂ → ℝ) := Real.circleAverage f 0 1
  have cont (P : ℂ[X]) : Continuous (size P) := P.continuous.norm.pow 2
  have parseval (P : ℂ[X]) : avg (size P) = energy P :=
    P.sum_sq_norm_coeff_eq_circleAverage.symm
  have ci (f : ℂ→ℝ) (hf : Continuous f) : CircleIntegrable f 0 1 :=
    ContinuousOn.circleIntegrable' hf.continuousOn
  have add (f g : ℂ→ℝ) (hf : Continuous f) (hg : Continuous g) :
      avg (fun z => f z+g z)=avg f+avg g :=
    Real.circleAverage_fun_add (ci _ hf) (ci _ hg)
  have scale (a : ℝ) (f : ℂ→ℝ) : avg (fun z => a*f z)=a*avg f :=
    by simpa only [avg,smul_eq_mul] using
      (Real.circleAverage_fun_smul (a:=a) (f:=f) (c:=(0:ℂ)) (R:=(1:ℝ)))
  let P := F^2-C (b : ℂ)*H^2
  let a := fun (_:ℂ) => x^2
  let remainder := fun z => (2*b)*x*size H z
  have ca : Continuous a := continuous_const
  have cb : Continuous remainder := continuous_const.mul (cont H)
  have point (z : ℂ) : 2*x*size F z ≤ a z+size P z+remainder z := by
    have tri := norm_add_le ((F.eval z)^2-(b:ℂ)*(H.eval z)^2) ((b:ℂ)*(H.eval z)^2)
    rw [sub_add_cancel,norm_pow,norm_mul,norm_pow,show ‖(b:ℂ)‖=b by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb]] at tri
    have e : P.eval z = (F.eval z)^2-(b:ℂ)*(H.eval z)^2 := by simp [P]
    dsimp only [a,remainder,size]
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left tri hx, sq_nonneg (x-‖(F.eval z)^2-(b:ℂ)*(H.eval z)^2‖)]
  have h : avg (fun z => (2*x)*size F z) ≤ avg (fun z => a z+size P z+remainder z) :=
    Real.circleAverage_mono (ci _ (continuous_const.mul (cont _)))
      (ci _ ((ca.add (cont _)).add cb)) (fun z _ => point z)
  rw [scale,add (fun z => a z+size P z) remainder (ca.add (cont _)) cb,add a (size P) ca (cont _)] at h
  dsimp only [remainder] at h
  rw [scale,show avg a=x^2 from Real.circleAverage_const _ _ _,parseval,parseval,parseval] at h
  exact h

private noncomputable def gen (T : Finset ℕ) (c : ℕ→ℝ) (r : ℝ) : ℂ[X] :=
  ∑ a∈T, monomial a ((c a : ℂ)*(r:ℂ)^a)

private theorem coeff_gen (T : Finset ℕ) (c : ℕ→ℝ) (r : ℝ) (n : ℕ) :
    (gen T c r).coeff n = if n∈T then (c n:ℂ)*(r:ℂ)^n else 0 := by
  simp [gen,finsetSum_coeff,coeff_monomial]

private def weight (T : Finset ℕ) (c : ℕ→ℝ) (n : ℕ) : ℝ :=
  ∑ p∈antidiagonal n, if p.1∈T ∧ p.2∈T then c p.1*c p.2 else 0

private theorem coeff_square (T : Finset ℕ) (c : ℕ→ℝ) (r : ℝ) (n : ℕ) :
    ((gen T c r)^2).coeff n = (weight T c n:ℂ)*(r:ℂ)^n := by
  rw [sq,coeff_mul]
  simp only [weight,Complex.ofReal_sum,sum_mul]
  apply sum_congr rfl
  intro p hp
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases ha : p.1∈T <;> by_cases hb : p.2∈T <;>
    simp [coeff_gen,ha,hb,mul_mul_mul_comm,←pow_add,he]

private theorem weight_one (T : Finset ℕ) (n : ℕ) :
    weight T (fun _ => 1) n = (sumRep (T : Set ℕ) n : ℝ) := by
  rw [sumRep_def]
  simp [weight]

private theorem weight_bound (c : ℕ→ℝ) (nonneg : ∀ n, 0≤c n)
    (conv : ∀ n, ∑ p∈antidiagonal n, c p.1*c p.2=1) (N n : ℕ) :
    0 ≤ weight (range N) c n ∧ weight (range N) c n ≤ 1 ∧
      (n<N → weight (range N) c n=1) := by
  unfold weight
  refine ⟨sum_nonneg (fun p _ => by
    split
    · exact mul_nonneg (nonneg p.1) (nonneg p.2)
    · exact le_rfl),?_,?_⟩
  · rw [←conv n]
    apply sum_le_sum
    intro p _
    split
    · rfl
    · exact mul_nonneg (nonneg _) (nonneg _)
  · intro small
    rw [←conv n]
    apply sum_congr rfl
    intro p hp
    have eq := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    simp only [mem_range,if_pos (show p.1<N ∧ p.2<N by omega)]

private theorem norm_real_power (c r : ℝ) (n : ℕ) :
    ‖(c:ℂ)*(r:ℂ)^n‖^2 = c^2*(r^2)^n := by
  rw [norm_mul,norm_pow,mul_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,sq_abs,←pow_mul,Nat.mul_comm,pow_mul,sq_abs]

private theorem energy_over (P : ℂ[X]) (S : Finset ℕ) (outside : ∀ n∉S,P.coeff n=0) :
    energy P = ∑ n∈S, ‖P.coeff n‖^2 := by
  unfold energy
  have sub : P.support ⊆ S := by
    intro i hi
    by_contra h
    exact (mem_support_iff.mp hi) (outside i h)
  exact sum_subset sub (fun i _ hi => by simp [notMem_support_iff.mp hi])

private theorem energy_gen (T : Finset ℕ) (c : ℕ→ℝ) (r : ℝ) :
    energy (gen T c r) = ∑ n∈T,(c n)^2*(r^2)^n := by
  rw [energy_over _ T (by intro i hi; simp [coeff_gen,hi])]
  apply sum_congr rfl
  intro n hn
  rw [coeff_gen,if_pos hn,norm_real_power]

private theorem rep_fiber (T : Finset ℕ) (n : ℕ) :
    sumRep (T : Set ℕ) n = ((T ×ˢ T).filter (fun p => p.1+p.2=n)).card := by
  rw [sumRep_def]
  congr 1
  ext p
  simp [and_comm]

private theorem rep_outside {T : Finset ℕ} {N : ℕ} (sub : ∀ a∈T, 2*a<N) {n : ℕ}
    (hn : N≤n) : sumRep (T : Set ℕ) n=0 := by
  rw [rep_fiber,card_eq_zero,eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨mem,eq⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp mem
  have := sub _ ha
  have := sub _ hb
  omega

/-- The first moment of the truncated ordered sum counts is the square of
the corresponding exponential sum over the summands. -/
theorem mass_sq (T : Finset ℕ) (N : ℕ) (sub : ∀ a∈T, 2*a<N) (t : ℝ) :
    ∑ n∈range N, (sumRep (T : Set ℕ) n:ℝ)*t^n = (∑ a∈T,t^a)^2 := by
  let pairs := T×ˢT
  let f := fun p : ℕ×ℕ => p.1+p.2
  have rng : ∀ p∈pairs,f p∈range N := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    have := sub _ ha
    have := sub _ hb
    apply mem_range.mpr
    change p.1+p.2<N
    omega
  calc
    _ = ∑ n∈range N, ∑ p∈pairs with f p=n, t^(f p) := by
      apply sum_congr rfl
      intro n _
      rw [rep_fiber]
      calc
        _ = ∑ _p∈pairs.filter (fun p=>f p=n), t^n := by simp [pairs,f,nsmul_eq_mul]
        _ = _ := sum_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2])
    _ = ∑ p∈pairs,t^(f p) := sum_fiberwise_of_maps_to rng _
    _ = _ := by simp [pairs,f,sum_product,pow_add,sq,sum_mul,mul_sum,mul_comm]

/-- A nonnegative sequence whose square has all coefficients equal to one
supplies a finite comparison polynomial for the ordered representation counts. -/
theorem baseline_of_kernel (c : ℕ→ℝ) (nonneg : ∀ n, 0≤c n)
    (conv : ∀ n, ∑ p∈antidiagonal n, c p.1*c p.2=1)
    (T : Finset ℕ) (N : ℕ) (sub : ∀ a∈T, 2*a<N)
    (b : ℝ) (hb : 0≤b) (q t : ℝ) (hq : 0<q) (ht : 0≤t) (sumqt : q+t=1) :
    let X := ∑ a∈T, t^a
    let μ := q*X^2
    let E := q*∑ n∈range N, (sumRep (T : Set ℕ) n:ℝ)^2*t^n
    let J := ∑ k∈range N, c k^2*t^k
    μ ≤ E-2*b*μ+b^2+2*b*q*X*J := by
  let x := ∑ a∈T,t^a
  let R (n : ℕ) := (sumRep (T : Set ℕ) n : ℝ)
  let j := ∑ k∈range N, c k^2*t^k
  let r := Real.sqrt t
  have rad : r^2=t := Real.sq_sqrt ht
  let F := gen T (fun _ => 1) r
  let H := gen (range N) c r
  let P := F^2-C (b:ℂ)*H^2
  let U := N+P.natDegree+1
  let d := weight (range N) c
  have coeffP (n : ℕ) : P.coeff n = ((R n-b*d n:ℝ):ℂ)*(r:ℂ)^n := by
    dsimp only [P,F,H,d,R]
    rw [coeff_sub,coeff_square,coeff_C_mul,coeff_square,weight_one]
    push_cast
    ring
  have zero_after (n : ℕ) (hn : N≤n) : R n=0 := by
    simp only [R,rep_outside sub hn,Nat.cast_zero]
  have term (n : ℕ) : ‖P.coeff n‖^2 ≤ ((R n)^2-2*b*R n+b^2)*t^n := by
    rw [coeffP,norm_real_power,rad]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht n)
    obtain ⟨dlo,dhi,one⟩ := weight_bound c nonneg conv N n
    change 0≤d n at dlo
    change d n≤1 at dhi
    change n<N → d n=1 at one
    by_cases inn : n<N
    · rw [one inn]
      nlinarith only
    · rw [zero_after n (by omega)]
      nlinarith only [mul_nonneg (sq_nonneg b) (mul_nonneg (sub_nonneg.mpr dhi) (show 0≤1+d n by linarith))]
  have trim (f : ℕ→ℝ) (zero : ∀ n, N≤n → f n=0) :
      ∑ n∈range U,f n = ∑ n∈range N,f n := by
    symm
    apply sum_subset (range_mono (show N≤U from by dsimp [U]; omega))
    intro n _ hn
    exact zero n (by simpa [not_lt] using hn)
  have trim2 : ∑ n∈range U,(R n)^2*t^n=∑ n∈range N,(R n)^2*t^n :=
    trim _ (fun n hn => by rw [zero_after n hn]; simp)
  have mass : ∑ n∈range U,R n*t^n=x^2 := by
    rw [trim (fun n => R n*t^n) (fun n hn => by rw [zero_after n hn,zero_mul])]
    exact mass_sq T N sub t
  have upper : energy P ≤ (∑ n∈range N,(R n)^2*t^n)-2*b*x^2+b^2*(∑ n∈range U,t^n) := by
    calc
      _ = ∑ n∈range U,‖P.coeff n‖^2 := energy_over _ _ (by
        intro n hn
        apply coeff_eq_zero_of_natDegree_lt
        have h : U≤n := by simpa [not_lt] using hn
        dsimp only [U] at h
        omega)
      _ ≤ ∑ n∈range U,((R n)^2-2*b*R n+b^2)*t^n := sum_le_sum (fun n _ => term n)
      _ = _ := by
        simp only [add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,←mul_sum,trim2,mass]
  have geometric : q*(∑ n∈range U,t^n) ≤ 1 := by
    rw [show q=1-t by linarith only [sumqt],mul_comm,geom_sum_mul_neg]
    linarith only [pow_nonneg ht U]
  have fmass : energy F=x := by simp [F,energy_gen,rad,x]
  have hmass : energy H=j := by simp [H,energy_gen,rad,j]
  have hx : 0≤x := sum_nonneg (fun n _ => pow_nonneg ht n)
  have lower := circle_estimate F H x b hx hb
  change 2*x*energy F ≤ x^2+energy P+2*b*x*energy H at lower
  rw [fmass,hmass] at lower
  have lower' : x^2≤energy P+2*b*x*j := by nlinarith only [lower]
  change q*x^2 ≤ q*(∑ n∈range N,(R n)^2*t^n)-2*b*(q*x^2)+b^2+2*b*q*x*j
  nlinarith only [mul_le_mul_of_nonneg_left lower' hq.le,
    mul_le_mul_of_nonneg_left upper hq.le,mul_le_mul_of_nonneg_left geometric (sq_nonneg b)]

theorem three_baseline_of_kernel (c : ℕ→ℝ) (nonneg : ∀ n, 0≤c n)
    (conv : ∀ n, ∑ p∈antidiagonal n, c p.1*c p.2=1)
    (T : Finset ℕ) (N : ℕ) (sub : ∀ a∈T, 2*a<N)
    (q t : ℝ) (hq : 0<q) (ht : 0≤t) (sumqt : q+t=1) :
    let X := ∑ a∈T, t^a
    let μ := q*X^2
    let E := q*∑ n∈range N, (sumRep (T : Set ℕ) n:ℝ)^2*t^n
    let J := ∑ k∈range N, c k^2*t^k
    μ ≤ E-6*μ+9+6*q*X*J := by
  simpa only [show (2:ℝ)*3=6 by norm_num,show (3:ℝ)^2=9 by norm_num] using
    baseline_of_kernel c nonneg conv T N sub 3 (by norm_num) q t hq ht sumqt

/-- The finite spectral inequality for the square-root geometric coefficients. -/
theorem three_baseline (T : Finset ℕ) (N : ℕ) (sub : ∀ a∈T, 2*a<N)
    (q t : ℝ) (hq : 0<q) (ht : 0≤t) (sumqt : q+t=1) :
    let X := ∑ a∈T, t^a
    let μ := q*X^2
    let E := q*∑ n∈range N, (sumRep (T : Set ℕ) n:ℝ)^2*t^n
    let J := ∑ k∈range N, RootKernel.coeff k^2*t^k
    μ ≤ E-6*μ+9+6*q*X*J :=
  three_baseline_of_kernel RootKernel.coeff RootKernel.coeff_nonneg
    RootKernel.convolution_antidiagonal T N sub q t hq ht sumqt

end Astra.Erdos28.RootSpectrum
