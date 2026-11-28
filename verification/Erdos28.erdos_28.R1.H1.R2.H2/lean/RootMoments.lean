import RootSpectrum

/-!
# Real weighted moments of a finite additive representation function

The lower half of a finite cover contains every summand of a representation
of a target below the midpoint. An odd coefficient must contain a diagonal
pair. Finite geometric sums account for the complete tail weight.
-/

namespace Astra.Erdos28.RootMoments

open Finset AdditiveCombinatorics
open scoped Classical

private def pairs (T : Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (T ×ˢ T).filter (fun z => z.1+z.2=n)

private theorem mem_pairs {T : Finset ℕ} {a b n : ℕ} :
    (a,b) ∈ pairs T n ↔ a∈T ∧ b∈T ∧ a+b=n := by
  simp [pairs,and_assoc]

private theorem card_pairs (T : Finset ℕ) (n : ℕ) :
    (pairs T n).card = sumRep (T : Set ℕ) n := by
  classical
  rw [sumRep_def,pairs]
  congr 1
  ext z
  simp only [mem_filter,mem_product,mem_coe,HasAntidiagonal.mem_antidiagonal]
  tauto

private theorem rep_mono {T S : Finset ℕ} (sub : T ⊆ S) (n : ℕ) :
    sumRep (T : Set ℕ) n ≤ sumRep (S : Set ℕ) n := by
  rw [← card_pairs,← card_pairs]
  apply card_le_card
  rintro ⟨a,b⟩ h
  obtain ⟨ha,hb,e⟩ := mem_pairs.mp h
  exact mem_pairs.mpr ⟨sub ha,sub hb,e⟩

private theorem even_off_diagonal (T : Finset ℕ) (n : ℕ)
    (absent : n ∉ T.image (fun a => 2*a)) : sumRep (T : Set ℕ) n % 2 = 0 := by
  let F := pairs T n
  let U := F.filter (fun z => z.1 < z.2)
  have swapped {a b : ℕ} (h : (a,b) ∈ U.image Prod.swap) : b < a := by
    obtain ⟨⟨i,j⟩,hij,eq⟩ := mem_image.mp h
    change (j,i)=(a,b) at eq
    cases eq
    exact (mem_filter.mp hij).2
  have split : F = U ∪ U.image Prod.swap := by
    ext ⟨a,b⟩
    constructor
    · intro h
      obtain ⟨ha,hb,e⟩ := mem_pairs.mp h
      rcases lt_trichotomy a b with ab | same | ba
      · exact mem_union_left _ (mem_filter.mpr ⟨h,ab⟩)
      · exact (absent (mem_image.mpr ⟨a,ha,by omega⟩)).elim
      · exact mem_union_right _ (mem_image.mpr
          ⟨(b,a),mem_filter.mpr ⟨mem_pairs.mpr ⟨hb,ha,by omega⟩,ba⟩,rfl⟩)
    · intro h
      rcases mem_union.mp h with hu | hv
      · exact (mem_filter.mp hu).1
      · obtain ⟨⟨i,j⟩,hij,eq⟩ := mem_image.mp hv
        change (j,i)=(a,b) at eq
        cases eq
        obtain ⟨hi,hj,sum⟩ := mem_pairs.mp (mem_filter.mp hij).1
        exact mem_pairs.mpr ⟨hj,hi,by omega⟩
  have disjointParts : Disjoint U (U.image Prod.swap) := by
    apply disjoint_left.mpr
    rintro ⟨a,b⟩ ha hb
    exact (swapped hb).not_ge (mem_filter.mp ha).2.le
  rw [← card_pairs]
  change F.card % 2 = 0
  rw [split,card_union_of_disjoint disjointParts,card_image_of_injective _ Prod.swap_injective]
  omega


private theorem pointwise {x g k d h : ℕ}
    (k1 : k ≤ 1) (d1 : d ≤ 1) (h1 : h ≤ 1) (cap : x ≤ g)
    (covered : k=1 → 0 < x) (parity : d=0 → x%2=0) (light : h=0 → x ≤ 5) :
    2*k ≤ x+d ∧ x ≤ 4+d+g*h ∧ x^2+8*k ≤ 6*x+3*d+g^2*h := by
  by_cases little : x ≤ 5
  · interval_cases x <;> norm_num at * <;> omega
  · have he : h=1 := by omega
    have sqle : x^2 ≤ g^2 := Nat.pow_le_pow_left cap 2
    simp only [he,mul_one]
    omega

private def av (N : ℕ) (q t : ℝ) (f : ℕ → ℝ) : ℝ :=
  q*(∑ n ∈ range N,f n*t^n)

private theorem av_mono (N : ℕ) {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t)
    {f h : ℕ → ℝ} (order : ∀ n < N, f n ≤ h n) :
    av N q t f ≤ av N q t h := by
  apply mul_le_mul_of_nonneg_left _ hq
  exact sum_le_sum (fun n hn => mul_le_mul_of_nonneg_right (order n (mem_range.mp hn)) (pow_nonneg ht _))

private theorem av_add (N : ℕ) (q t : ℝ) (f h : ℕ → ℝ) :
    av N q t (fun n => f n+h n) = av N q t f+av N q t h := by
  simp only [av,add_mul,sum_add_distrib,mul_add]

private theorem av_scale (N : ℕ) (q t c : ℝ) (f : ℕ → ℝ) :
    av N q t (fun n => c*f n) = c*av N q t f := by
  simp only [av,mul_assoc,← mul_sum]
  ring

private theorem geom_mass (q t : ℝ) (partition : q+t=1) (N : ℕ) :
    q*(∑ n ∈ range N,t^n) = 1-t^N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,pow_succ,show q=1-t by linarith]
    ring

private def flag (B : Finset ℕ) (i : ℕ) : ℕ := if i∈B then 1 else 0

private theorem av_flag (N : ℕ) (q t : ℝ) (B : Finset ℕ) (sub : B ⊆ range N) :
    av N q t (fun i => (flag B i : ℝ)) = q*(∑ n ∈ B,t^n) := by
  have same : (range N).filter (·∈B) = B := by
    ext n
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨sub h,h⟩⟩
  unfold av
  congr 1
  calc
    _ = ∑ n ∈ (range N).filter (·∈B), t^n := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases hn : n∈B <;> simp [flag,hn]
    _ = _ := by rw [same]

/-- Four weighted estimates at the positive radius t. The odd-coefficient
contribution is bounded by the weight of the diagonal summands. -/
theorem estimates (S : Finset ℕ) (N g : ℕ) (t q : ℝ) (hq : 0 < q) (ht : 0 ≤ t)
    (partition : q+t=1) (hg : 6 ≤ g)
    (bounds : ∀ n < N, 1 ≤ sumRep (S : Set ℕ) n ∧ sumRep (S : Set ℕ) n ≤ g) :
    let T := S.filter (fun a => 2*a < N)
    let X := ∑ a ∈ T, t^a
    let μ := q*X^2
    let E := q*∑ n ∈ range N,(sumRep (T : Set ℕ) n : ℝ)^2*t^n
    let H := ((range N).filter (fun n => 6 ≤ sumRep (S : Set ℕ) n)).card
    let δ := t^((N+1)/2)
    let o := q*X
    let w := q*(H : ℝ)
    μ ≤ (g : ℝ) ∧ 2-2*δ-o ≤ μ ∧ μ ≤ 4+o+(g : ℝ)*w ∧
      E-6*μ+9 ≤ 1+8*δ+3*o+(g : ℝ)^2*w := by
  let T := S.filter (fun a => 2*a < N)
  let X := ∑ a ∈ T,t^a
  let B := (range N).filter (fun n => 6 ≤ sumRep (S : Set ℕ) n)
  let D := T.image (fun a => 2*a)
  let m := (N+1)/2
  let μ := q*X^2
  let E := q*∑ n ∈ range N,(sumRep (T : Set ℕ) n : ℝ)^2*t^n
  let δ := t^m
  let o := q*X
  let w := q*(B.card : ℝ)
  change μ ≤ (g : ℝ) ∧ 2-2*δ-o ≤ μ ∧ μ ≤ 4+o+(g : ℝ)*w ∧ E-6*μ+9 ≤ 1+8*δ+3*o+(g : ℝ)^2*w
  let r (n : ℕ) : ℝ := sumRep (T : Set ℕ) n
  let k (n : ℕ) : ℝ := flag (range m) n
  let d (n : ℕ) : ℝ := flag D n
  let h (n : ℕ) : ℝ := flag B n
  have short (a : ℕ) (ha : a∈T) : 2*a < N := (mem_filter.mp ha).2
  have sub : T ⊆ S := filter_subset ..
  have mN : m ≤ N := by dsimp [m]; omega
  have t1 : t ≤ 1 := by linarith
  have power (n : ℕ) : t^n ≤ 1 := pow_le_one₀ ht t1
  have one (C : Finset ℕ) (n : ℕ) : flag C n ≤ 1 := by
    unfold flag
    split <;> decide
  have cap (n : ℕ) (hn : n < N) : sumRep (T : Set ℕ) n ≤ g :=
    (rep_mono sub n).trans (bounds n hn).2
  have rows (n : ℕ) (hn : n < N) : 2*k n ≤ r n + d n ∧
      r n ≤ 4 + d n + (g : ℝ)*h n ∧
      (r n)^2+8*k n ≤ 6*r n+3*d n+(g : ℝ)^2*h n := by
    have covered (mark : flag (range m) n=1) : 0 < sumRep (T : Set ℕ) n := by
      have nm : n < m := by by_contra bad; simp [flag,bad] at mark
      have eq := OMA.Erdos28DensityTransfer.count_prefix (T : Set ℕ) (S : Set ℕ) n
        (fun x hx => by
          have low : 2*x < N := by dsimp [m] at nm; omega
          simp only [T,mem_coe,mem_filter,low,and_true])
      rw [eq]
      exact (bounds n hn).1
    have parity (mark : flag D n=0) : sumRep (T : Set ℕ) n % 2 = 0 := by
      apply even_off_diagonal
      intro inc
      simp [flag,show n∈D from inc] at mark
    have light (mark : flag B n=0) : sumRep (T : Set ℕ) n ≤ 5 := by
      by_contra! six
      have high : 6 ≤ sumRep (T : Set ℕ) n := by omega
      have inc : n∈B := mem_filter.mpr ⟨mem_range.mpr hn,high.trans (rep_mono sub n)⟩
      simp [flag,inc] at mark
    obtain ⟨lo,up,energy⟩ := pointwise (one (range m) n) (one D n) (one B n)
      (cap n hn) covered parity light
    dsimp only [k,r,d,h]
    exact ⟨by exact_mod_cast lo,by exact_mod_cast up,by exact_mod_cast energy⟩
  have ar : av N q t r = μ := by
    change q*(∑ n ∈ range N,(sumRep (T : Set ℕ) n : ℝ)*t^n) = q*(∑ a ∈ T,t^a)^2
    rw [RootSpectrum.mass_sq T N short t]
  have ae : av N q t (fun n => (r n)^2) = E := rfl
  have ak : av N q t k = 1-δ := (av_flag N q t (range m) (range_mono mN)).trans (geom_mass q t partition m)
  have ad : av N q t d ≤ o := by
    have incl : D ⊆ range N := by
      intro n hn
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
      exact mem_range.mpr (short a ha)
    calc
      _ = q*(∑ n ∈ D,t^n) := av_flag N q t D incl
      _ = q*(∑ a ∈ T,t^(2*a)) := by
        unfold D
        rw [sum_image (by intro a _ b _ eq; dsimp at eq; omega)]
      _ ≤ o := by
        apply mul_le_mul_of_nonneg_left _ hq.le
        apply sum_le_sum
        intro a _
        rw [show 2*a=a+a by omega,pow_add]
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (power a) (pow_nonneg ht a)
  have ah : av N q t h ≤ w := by
    calc
      _ = q*(∑ n ∈ B,t^n) := av_flag N q t B (filter_subset ..)
      _ ≤ q*(∑ _ ∈ B,(1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum (fun n _ => power n)) hq.le
      _ = w := by simp [w]
  have a1 : av N q t (fun _ => 1) ≤ 1 := by
    simpa only [av,one_mul,geom_mass q t partition] using
      (sub_le_self 1 (pow_nonneg ht N))
  have ac (c : ℝ) : av N q t (fun _ => c) = c*av N q t (fun _ => 1) := by
    simpa only [mul_one] using av_scale N q t c (fun _ => 1)
  have supremum := av_mono N hq.le ht (f := r) (h := fun _ => (g : ℝ))
    (fun n hn => by dsimp [r]; exact_mod_cast cap n hn)
  have low := av_mono N hq.le ht (fun n hn => (rows n hn).1)
  have up := av_mono N hq.le ht (fun n hn => (rows n hn).2.1)
  have energy := av_mono N hq.le ht (fun n hn => (rows n hn).2.2)
  rw [ar,ac] at supremum
  simp only [av_add,av_scale,ar,ak] at low
  simp only [av_add,av_scale,ar,ac 4] at up
  simp only [av_add,av_scale,ar,ak,ae] at energy
  have gpos : 0 ≤ (g : ℝ) := by exact_mod_cast (Nat.zero_le 6).trans hg
  have gw := mul_le_mul_of_nonneg_left ah gpos
  have g2w := mul_le_mul_of_nonneg_left ah (sq_nonneg (g : ℝ))
  exact ⟨supremum.trans (by simpa using mul_le_mul_of_nonneg_left a1 gpos),
    by linarith only [low,ad],by linarith only [up,a1,ad,gw],
    by linarith only [energy,ad,g2w]⟩

private theorem two_row {x k u d : ℕ} (maximal : x ≤ 9) (k1 : k ≤ 1)
    (positive : k=1 → 0<x) (twice : k=1 → x=2 → u=1) (parity : d=0 → x%2=0) :
    x^2+32*k ≤ 12*x+12*u+21*d := by
  interval_cases x <;> norm_num at * <;> omega

/-- The centered second moment must pay for a positive number of targets
with exactly two ordered representations. Late targets may use trimmed elements. -/
theorem two_moment (S : Finset ℕ) (N : ℕ) (t q : ℝ) (hq : 0 < q) (ht : 0 ≤ t)
    (total : q+t=1)
    (bounds : ∀ n < N, 1 ≤ sumRep (S : Set ℕ) n ∧ sumRep (S : Set ℕ) n ≤ 9) :
    let T := S.filter (fun a => 2*a<N)
    let X := ∑ a ∈ T, t^a
    let μ := q*X^2
    let E := q*∑ n ∈ range N,(sumRep (T : Set ℕ) n : ℝ)^2*t^n
    let U := ((range N).filter (fun n => sumRep (S : Set ℕ) n=2)).card
    E+32*(1-t^((N+1)/2)) ≤ 12*μ+12*(q*(U:ℝ))+21*(q*X) := by
  let T := S.filter (fun a => 2*a<N)
  let m := (N+1)/2
  let U := (range N).filter (fun n => sumRep (S : Set ℕ) n=2)
  let D := T.image (fun a => 2*a)
  let r (n : ℕ) : ℝ := sumRep (T : Set ℕ) n
  let k (n : ℕ) : ℝ := flag (range m) n
  let u (n : ℕ) : ℝ := flag U n
  let d (n : ℕ) : ℝ := flag D n
  have short (a : ℕ) (ha : a∈T) : 2*a<N := (mem_filter.mp ha).2
  have mN : m≤N := by dsimp [m]; omega
  have t1 : t≤1 := by linarith
  have row (n : ℕ) (hn : n<N) :
      (r n)^2+32*k n ≤ 12*r n+12*u n+21*d n := by
    have same (inside : n < m) : sumRep (T:Set ℕ) n = sumRep (S:Set ℕ) n := by
      apply OMA.Erdos28DensityTransfer.count_prefix
      intro a ha
      have low : 2*a<N := by dsimp [m] at inside; omega
      simp only [T,mem_coe,mem_filter,low,and_true]
    have early (hk : flag (range m) n=1) : n < m := by
      by_contra! h
      simp [flag,not_lt.mpr h] at hk
    have limit : sumRep (T:Set ℕ) n ≤ 9 :=
      (rep_mono (filter_subset ..) n).trans (bounds n hn).2
    have count := two_row (x := sumRep (T:Set ℕ) n)
      (k := flag (range m) n) (u := flag U n) (d := flag D n) limit
      (by unfold flag; split <;> decide)
      (fun h => by rw [same (early h)]; exact (bounds n hn).1)
      (fun h hx => by
        have mem : n∈U := mem_filter.mpr ⟨mem_range.mpr hn,(same (early h)).symm.trans hx⟩
        simp [flag,mem])
      (fun h => even_off_diagonal T n (by intro inc; simp [flag,show n∈D from inc] at h))
    dsimp only [r,k,u,d]
    exact_mod_cast count
  have ar : av N q t r = q*(∑ a∈T,t^a)^2 := by
    unfold av r
    rw [RootSpectrum.mass_sq T N short t]
  have ak : av N q t k = 1-t^m :=
    (av_flag N q t (range m) (range_mono mN)).trans (geom_mass q t total m)
  have au : av N q t u ≤ q*(U.card:ℝ) := by
    rw [show av N q t u = q*(∑ n∈U,t^n) from av_flag N q t U (filter_subset ..)]
    apply mul_le_mul_of_nonneg_left _ hq.le
    calc ∑ n∈U,t^n ≤ ∑ _∈U,(1:ℝ) := sum_le_sum (fun n _ => pow_le_one₀ ht t1)
         _ = _ := by simp
  have ad : av N q t d ≤ q*(∑ a∈T,t^a) := by
    have incl : D ⊆ range N := by
      intro n hn
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
      exact mem_range.mpr (short a ha)
    rw [show av N q t d = q*(∑ n∈D,t^n) from av_flag N q t D incl]
    apply mul_le_mul_of_nonneg_left _ hq.le
    unfold D
    rw [sum_image (by intro a _ b _ eq; dsimp at eq; omega)]
    apply sum_le_sum
    intro a _
    exact pow_le_pow_of_le_one ht t1 (by omega)
  have summed := av_mono N hq.le ht row
  simp only [av_add,av_scale,ar,ak] at summed
  change av N q t (fun n => (r n)^2) +32*(1-t^m) ≤
    12*(q*(∑ a∈T,t^a)^2)+12*(q*(U.card:ℝ))+21*(q*(∑ a∈T,t^a))
  linarith only [summed,au,ad]

end Astra.Erdos28.RootMoments
