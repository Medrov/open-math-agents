import FormalConjectures.OEIS.«71524»
import FactorialPrime


/- A single triangular factorization modulo a prime certifies every leading
minor past the initial row exchanges. Row selections need only stay in the minor. -/
namespace Astra71524.Order1025Packed.LeadingMinors

def dot (l u : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => dot l u i j n + l i n * u n j

theorem dot_sum (l u : ℕ → ℕ → ℕ) (i j n : ℕ) :
    dot l u i j n = ∑ k : Fin n, l i k.val * u k.val j := by
  induction n with
  | zero => simp [dot]
  | succ n ih => rw [Fin.sum_univ_castSucc, dot, ih]; rfl

theorem dot_stable {l u : ℕ → ℕ → ℕ} (lower : ∀ i j, i < j → l i j = 0)
    {i j n : ℕ} (h : i < n) : dot l u i j n = dot l u i j (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases equal : n=i
    · subst n; rfl
    · rw [dot, lower i n (by omega), zero_mul, add_zero, ih (by omega)]

/-- Checking one scalar factorization on size M proves nonsingularity for
every enclosed leading minor on which the given row selections are internal. -/
theorem minors {M m p : ℕ} [Fact p.Prime] (hm : m ≤ M)
    (b : ℕ → ℕ → ℤ) (r : ℕ → ℕ) (closed : ∀ i < m, r i < m)
    (l u : ℕ → ℕ → ℕ)
    (lower : ∀ i j, i < j → l i j = 0) (upper : ∀ i j, j < i → u i j = 0)
    (ld : ∀ i < M, (l i i : ZMod p) ≠ 0) (ud : ∀ i < M, (u i i : ZMod p) ≠ 0)
    (entry : ∀ i < M, ∀ j < M, (dot l u i j (i+1) : ZMod p) = (b (r i) j : ZMod p)) :
    Matrix.det (fun i j : Fin m => b i.val j.val) ≠ 0 := by
  let B : Matrix (Fin m) (Fin m) ℤ := fun i j => b i.val j.val
  let L : Matrix (Fin m) (Fin m) (ZMod p) := fun i j => l i.val j.val
  let U : Matrix (Fin m) (Fin m) (ZMod p) := fun i j => u i.val j.val
  let s (i : Fin m) : Fin m := ⟨r i.val, closed _ i.isLt⟩
  let P : Matrix (Fin m) (Fin m) (ZMod p) := fun i j => if s i=j then 1 else 0
  have mul_eq : L * U = P * B.map (fun x => (x : ZMod p)) := by
    ext i j
    have q := entry i (lt_of_lt_of_le i.isLt hm) j (lt_of_lt_of_le j.isLt hm)
    rw [← dot_stable lower i.isLt, dot_sum, Nat.cast_sum] at q
    simp only [Nat.cast_mul] at q
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [P, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact q
  have left : L.IsLowerTriangular := fun i j h => by
    change (l i.val j.val : ZMod p) = 0
    rw [lower i.val j.val h, Nat.cast_zero]
  have right : U.IsUpperTriangular := fun i j h => by
    change (u i.val j.val : ZMod p) = 0
    rw [upper i.val j.val h, Nat.cast_zero]
  have ldet : L.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular _ left]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => ld i (lt_of_lt_of_le i.isLt hm)
  have udet : U.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular right]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => ud i (lt_of_lt_of_le i.isLt hm)
  intro zero
  change B.det = 0 at zero
  have contra := congrArg Matrix.det mul_eq
  rw [Matrix.det_mul, Matrix.det_mul, ← Int.cast_det, zero, Int.cast_zero, mul_zero] at contra
  exact mul_ne_zero ldet udet contra

end Astra71524.Order1025Packed.LeadingMinors

/- Verification of a triangular factorization and the prime indicators in its rows. -/
namespace Astra71524.Order1025Packed.LeadingMinors

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => every f n && f n

theorem at_of_every {f : ℕ → Bool} {n : ℕ} (h : every f n = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    by_cases eq : i=n
    · simpa [eq] using b
    · exact ih a (by omega)

def leastOdd (n : ℕ) : ℕ → ℕ → ℕ
  | 0, j => Nat.minFacAux n j
  | t+1,j => if n < j*j then n else if j ∣ n then j else leastOdd n t (j+2)

theorem leastOdd_eq (n t j : ℕ) : leastOdd n t j = Nat.minFacAux n j := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [leastOdd,Nat.minFacAux]
    split <;> try rfl
    split <;> try rfl
    exact ih _

def trialPrime (n : ℕ) := decide (2 ≤ n) && ((if 2∣n then 2 else leastOdd n 512 3)==n)

theorem trialPrime_eq (n : ℕ) : trialPrime n = decide n.Prime := by
  apply Bool.eq_iff_iff.mpr
  simp only [trialPrime, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq, leastOdd_eq,
    Nat.prime_def_minFac, Nat.minFac]



private def factorialValue : ℕ := 0xe3b470ff17c0fe54803dad1393e3c74036523fb91db872f324eef4bb204e31158fb5f57fe191ae44274184d517100c1fb96f97fa0130a92bfbf8f7abb17fcee20f47f86de9b3b73a7574048010ea1e82871b15942460e6a82c6c86ff1be89e1ad9d21731b084d2d434dcb1581252cb7f4be52d1b1cbe9b4ea9c9e2cf50f6a75c06ac60b7a9106bc06996b6b10291bd1afce79cd446c1381dd6ee1442189740e21de8e6e00f8ed4f7e783e95197f5290d5526176c3229d2398783269adcc1d5098a68f4d50348390f96d30dfe512e92262b36744029c7480ba55cd4939875828a9105ea086e9a4ea0488d5ba3445b3fbd3bfac88748f84f9599eb37c5d4d2d90fcba639dcecb94189106f10723ee7a1caf9c2912609d10a21248cd531f7ac588cae09d04fafa216e582598ef256e5c327570e5deec4a44b8a94644ea79c6ef1a98d0e8cb13550954a9244cbcf2f248fb2485ec73d5c4c04916839eb0907e82cf6a0149a7aefac4d6ebc70c3ad18dde7b87a43cda17157ff067278cf566516eb0074c2cc68c6f4ee55e0e7acd1a2e2c37641e91c9214299f3db2f63522d73fab5ab6b094b9bef0032ac4bc8be3d77802f3efa4f95c841fb145f0a628454c539e6aa326f3ed30389cb0aeeefac3ceb479a2f4ef3405554adcfc6a4128f1f6173731a5342e65dfad23cc20127e82becbd300e8bbc6c6e93c318401899418810e8d4b58f09924f263bc3f144341e00852cfdb62b91367bbb2da639e6e67644c41034ac53e54d8df7551fc018d2fe971186d259cf6223a8c0b267909da07211026d6b3d8aa38d938fd1d64d282360d2f70b62662e435699d08955050fb50bdf3ab59de005360d2ee72eb8462f541287e98a930161a421f7c2436e68fd353f246541328825ed120a8b139533d7a6bdf42504aa750a30b3a75a56f50fc40bcb837f21e95d74efec0f99e62e71d0c9aa6e939b6ab828d909b80ce6244b21f85820ad384231fc94d903f3d5885d6b54325ea50aa0ccf31f340f117f47f517b514834e330faa40a08eaef8986f68ba6ba316ecba0c9e9e31013ae2b0d5d9da416682127e856d14fe72d15d1938b82066b1a347ac1271fb1651740cac4dbd4ae742824ba5e6e1ac235adafa08b3b275af19385ba5002f63a54c167f5a1609f0f55756b9093582e7b391a8f9aaf32df46f122fa62d5af7309531a9224817ba0c23e167450e1ff39455663680be1a1fa64cd644908752943beeb4a4af886f04c17d441bec9d8313b3f077fe42134a3e16af74424d3242966759f69c62f887d800046a0260353b9a641ee74cf0c8cf8e70c4e40044949df2e3bc0114530598984478441fb740ffcb2b4ac90c56ffd854332c7198c7520c86dd65b8ce860fbb02198a262e5eec99ae7cadeeb639834e3cadab30c0d3786efd346d7d64931e8fc452f2afe05c58e9b05dd1fccc818475b0b5c31d52c660ce92afdf63e32111262fdf50ecf2cfbfea3902449425d9b8c13187b262fb2927fd461a1bca793f30af8cf7ca22a2c98babd852e3bf7ad320eda456127149dedb7973b1e0d3a9a0852b018e847f623bd52037bceac4ae11cb18eebaba96298f759992e13b12766af9b2e881df375ab0b2758a0bb36bb1af4e0e26531d0693e876041ab654a4245cdb588757902da3528568c2f8746cc3c1fc18c861bd1ba4b253412807f4aa6592cafddfe7f60a0ccb31aee9e148c0985d3591fb914675a76eb498ae1f57746a9b3370e63000667e7ea397336d488917f42ef4c156831208c863c2861b670dae37084a1f80830e4830f0a885fbbaf8098668b3e74445864c3d66ff0b9a01c55cda129eb7488cb3b9f57d124ee79a227a7595efe4be57aa4c6932fc74d17e7b7c29b3b74b7287fd88c1ee6f61630603232f3cec98c7bfe0a6805d0c20bae452240d45150abadb766b3a374716af8216fd80d852fafdc8913752ac6ce0ff9402e4364ef47f897c1ca835bbed6ca0503e8085775421a4acc4b63114e27ee469cbdcbb9d1c4a11f7ca33c3b9ec32cbc668d394d17832ed650871f270efa75962d3b208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 16000 in
private theorem factorial_checked : factorialValue = Nat.factorial 1449 := by decide +kernel
def isPrime := Astra71524.FactorialPrime.test 1449 factorialValue trialPrime
theorem isPrime_eq (n : ℕ) : isPrime n = decide n.Prime :=
  Astra71524.FactorialPrime.test_eq (by decide) factorial_checked trialPrime trialPrime_eq n

def arg (shift i j : ℕ) := (2*i+shift)^2 + (2*j+2)^2
def cell (shift i j : ℕ) : ℤ := if (arg shift i j).Prime then 1 else 0

def select (base : ℕ) (perm : ℕ → ℕ) (i : ℕ) :=
  if i < base then perm i % base else i

def lower (w : ℕ) (rows : ℕ → ℕ) (i j : ℕ) :=
  if j < i then (rows i >>> (w*j)) % (2^w) else if i=j then 1 else 0

def upper (w : ℕ) (cols : ℕ → ℕ) (i j : ℕ) :=
  if j < i then 0 else (cols i >>> (w*(j-i))) % (2^w)

def testRow (shift base M p w : ℕ) (perm rows cols : ℕ → ℕ) (i : ℕ) :=
  decide (upper w cols i i % p ≠ 0) &&
    every (fun j => dot (lower w rows) (upper w cols) i j (min i j+1) % p ==
      (if isPrime (arg shift (select base perm i) j) then 1 else 0)) M

theorem dot_upper_cut {l u : ℕ → ℕ → ℕ} (up : ∀ i j, j < i → u i j=0)
    (i j n : ℕ) : dot l u i j (min n (j+1)) = dot l u i j n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases e : n ≤ j
    · rw [min_eq_left (by omega)]
    · rw [min_eq_right (by omega : j+1 ≤ n)] at ih
      rw [min_eq_right (by omega : j+1 ≤ n+1)]
      calc
        _ = dot l u i j n := ih
        _ = dot l u i j (n+1) := by simp only [dot,up n j (by omega),mul_zero,add_zero]

theorem certified {shift base M p w : ℕ} [Fact p.Prime] (perm rows cols : ℕ → ℕ)
    (verified : ∀ i < M, testRow shift base M p w perm rows cols i=true)
    (m : ℕ) (lo : base ≤ m) (hi : m ≤ M) :
    Matrix.det (fun i j : Fin m => cell shift i.val j.val) ≠ 0 := by
  have lower_tri (i j : ℕ) (h : i < j) : lower w rows i j=0 := by simp [lower,h.ne,not_lt.mpr h.le]
  have upper_tri (i j : ℕ) (h : j < i) : upper w cols i j=0 := by simp [upper,h]
  refine minors (p:=p) hi (cell shift) (select base perm) ?_ (lower w rows) (upper w cols) lower_tri upper_tri ?_ ?_ ?_
  · intro i hi'
    unfold select
    split <;> rename_i eq
    · exact lt_of_lt_of_le (Nat.mod_lt _ (by omega)) lo
    · exact hi'
  · intro i _
    simp [lower]
  · intro i h
    have u := of_decide_eq_true (Bool.and_eq_true_iff.mp (verified i h)).1
    simpa only [Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] using u
  · intro i h j hj
    have raw := beq_iff_eq.mp (at_of_every (Bool.and_eq_true_iff.mp (verified i h)).2 hj)
    have e := congrArg (fun z : ℕ => (z : ZMod p)) raw
    rw [ZMod.natCast_mod] at e
    rw [← dot_upper_cut upper_tri i j (i+1), show min (i+1) (j+1)=min i j+1 by omega]
    by_cases prime : (arg shift (select base perm i) j).Prime <;>
      simpa [cell, isPrime_eq, prime] using e

end Astra71524.Order1025Packed.LeadingMinors

/- Packed row products with a certified bound excluding carries between coefficients. -/
namespace Astra71524.Order1025Packed.Packed

/-- Base-b expansion of a finite row of natural coefficients. -/
def word (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => word b f n + f n * b^n

theorem word_zero (b n : ℕ) : word b (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [word, ih]

theorem word_add (b n : ℕ) (f g : ℕ → ℕ) :
    word b (fun j => f j + g j) n = word b f n + word b g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [word, ih, add_mul]; omega

theorem word_smul (b n c : ℕ) (f : ℕ → ℕ) :
    word b (fun j => c * f j) n = c * word b f n := by
  induction n with
  | zero => simp [word]
  | succ n ih => simp [word, ih, Nat.mul_add, Nat.mul_assoc]

theorem word_lt {b n : ℕ} (_hb : 0 < b) (f : ℕ → ℕ) (h : ∀ j < n, f j < b) :
    word b f n < b^n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have low := ih (fun j hj => h j (by omega))
    calc
      word b f (n+1) < b^n + f n * b^n := Nat.add_lt_add_right low _
      _ = (f n + 1) * b^n := by ring
      _ ≤ b^(n+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (h n (by omega))

theorem digit_word {b n j : ℕ} (hb : 0 < b) (hj : j < n) (f : ℕ → ℕ)
    (bound : ∀ k < n, f k < b) : word b f n / b^j % b = f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : j = n
    · subst j
      rw [word, Nat.add_mul_div_right _ _ (pow_pos hb _),
        Nat.div_eq_of_lt (word_lt hb f (fun k hk => bound k (by omega))), Nat.zero_add,
        Nat.mod_eq_of_lt (bound _ (by omega))]
    · have small : j < n := by omega
      have exponent : n = j + (n-j-1) + 1 := by omega
      have powers : b^n = (b^(n-j-1)*b)*b^j := by
        conv_lhs => rw [exponent, pow_succ, pow_add]
        ring
      rw [word, powers, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (pow_pos hb _)]
      rw [← Nat.mul_assoc, Nat.add_mul_mod_self_right]
      exact ih small (fun k hk => bound k (by omega))

def dot (l r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => dot l r n + l n * r n

/-- One packed matrix row product computes all of its scalar products. -/
theorem dot_word (b m n : ℕ) (l : ℕ → ℕ) (u : ℕ → ℕ → ℕ) :
    dot l (fun k => word b (u k) m) n = word b (fun j => dot l (fun k => u k j) n) m := by
  induction n with
  | zero => exact (word_zero b m).symm
  | succ n ih => simp only [dot, ih, word_add, word_smul]

theorem dot_le {c n : ℕ} (l r : ℕ → ℕ) (lh : ∀ k < n, l k ≤ c) (rh : ∀ k < n, r k ≤ c) :
    dot l r n ≤ n*(c*c) := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot, Nat.succ_mul]
    exact Nat.add_le_add (ih (fun k hk => lh k (by omega)) (fun k hk => rh k (by omega)))
      (Nat.mul_le_mul (lh n (by omega)) (rh n (by omega)))

end Astra71524.Order1025Packed.Packed

/- Verification of every entry of a triangular factorization using packed rows. -/
namespace Astra71524.Order1025Packed.LeadingMinors
namespace Fast

open Astra71524.Order1025Packed.Packed (word digit_word dot_word dot_le)

private def withWord (x : ℕ) (f : ℕ → Bool) : Bool :=
  match x with
  | 0 => f 0
  | n+1 => f (n+1)

private theorem withWord_eq (x : ℕ) (f : ℕ → Bool) : withWord x f = f x := by
  cases x <;> rfl

/-- Each saved upper row is compared to its base encoding. Each saved product
is compared to its scalar matrix row applied to the encoded upper rows. -/
def test (shift base M p w d : ℕ) (perm rows cols packedU products : ℕ → ℕ) (i : ℕ) :=
  (packedU i == word (2^d) (upper w cols i) M) &&
  (products i == Packed.dot (lower w rows i) packedU (i+1)) &&
  decide (upper w cols i i % p ≠ 0) &&
  withWord (products i) (fun v => every (fun j => ((v >>> (d*j)) % (2^d)) % p ==
    (if isPrime (arg shift (select base perm i) j) then 1 else 0)) M)

theorem every_of {f : ℕ → Bool} {n : ℕ} (h : ∀ i < n, f i = true) : every f n = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact Bool.and_eq_true_iff.mpr ⟨ih (fun i hi => h i (by omega)), h n (by omega)⟩

theorem dot_congr {n : ℕ} {l r s : ℕ → ℕ} (h : ∀ k < n, r k = s k) :
    Packed.dot l r n = Packed.dot l s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Packed.dot, Packed.dot, ih (fun k hk => h k (by omega)), h n (by omega)]

theorem dot_eq (l u : ℕ → ℕ → ℕ) (i j n : ℕ) :
    dot l u i j n = Packed.dot (l i) (fun k => u k j) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dot, Packed.dot, ih]

theorem sound {shift base M p w d : ℕ} (perm rows cols packedU products : ℕ → ℕ)
    (room : M * (2^w * 2^w) < 2^d)
    (cert : ∀ i < M, test shift base M p w d perm rows cols packedU products i = true)
    (i : ℕ) (hi : i < M) : testRow shift base M p w perm rows cols i = true := by
  have checks (k : ℕ) (hk : k < M) := cert k hk
  simp only [test, withWord_eq, Bool.and_eq_true_iff, beq_iff_eq] at checks
  obtain ⟨⟨⟨_, hp⟩, diag⟩, cells⟩ := checks i hi
  apply Bool.and_eq_true_iff.mpr
  refine ⟨diag, every_of (fun j hj => ?_)⟩
  have hu (k : ℕ) (hk : k < i+1) : packedU k = word (2^d) (upper w cols k) M :=
    (checks k (by omega)).1.1.1
  rw [dot_congr hu, dot_word] at hp
  have low (k : ℕ) : lower w rows i k ≤ 2^w := by
    unfold lower
    split
    · exact (Nat.mod_lt _ (by positivity)).le
    · split
      · exact Nat.succ_le_of_lt (pow_pos (by decide : 0 < 2) w)
      · exact Nat.zero_le _
  have up (k t : ℕ) : upper w cols k t ≤ 2^w := by
    unfold upper
    split
    · exact Nat.zero_le _
    · exact (Nat.mod_lt _ (by positivity)).le
  have bound (t : ℕ) (_ : t < M) :
      Packed.dot (lower w rows i) (fun k => upper w cols k t) (i+1) < 2^d :=
    (dot_le _ _ (fun k _ => low k) (fun k _ => up k t)).trans_lt
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ hi) room)
  have hc := at_of_every cells hj
  rw [hp, Nat.shiftRight_eq_div_pow, Nat.pow_mul, digit_word (by positivity) hj _ bound] at hc
  have tri (s t : ℕ) (h : t < s) : upper w cols s t = 0 := by simp [upper, h]
  rw [← show min (i+1) (j+1) = min i j + 1 by omega, dot_upper_cut tri, dot_eq]
  exact hc

end Fast
end Astra71524.Order1025Packed.LeadingMinors

