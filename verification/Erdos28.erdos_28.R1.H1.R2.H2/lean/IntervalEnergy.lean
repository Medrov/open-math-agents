import OMAReductions.R_Erdos28_erdos_28_R1_H1_R2

/-! A multiscale obstruction for leading, rather than trailing, digit prefixes.
The sum/difference energy permutation and the fiberwise Cauchy argument also
occur in this task's ModularLifts. The nested intervals here are ordinary
integer distance intervals. They require no congruence compatibility.

At terminal mixed-radix size M, a leading prefix with Q possibilities has
width h=M/Q. If consecutive radices are at least two, these widths decrease
by a factor of at least two at every level. The budget bounds the sum of
Q divided by the square of the number of occupied prefixes. In particular,
if every earlier prefix set itself satisfies the fixed representation cap,
there are at most 48*g² levels at any terminal size having at least sqrt(M)
accepted elements. The individual sets of allowed digits can depend on the
entire preceding word. -/

namespace Astra.Erdos28.IntervalEnergy

open Finset AdditiveCombinatorics

/-- The occupied intervals [jh,(j+1)h). All bounds using this definition
assume h positive. -/
def occupied (A : Finset ℕ) (h : ℕ) : ℕ := (A.image (fun a => a/h)).card

private def fiber {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (b : β) :=
  (s.filter (fun a => f a = b)).card

private theorem mem_fiber {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → β) (b : β) (x : α) :
    x ∈ s.filter (fun a => f a=b) ↔ x∈s ∧ f x=b := mem_filter

private theorem mem_equal {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → β) (p : α × α) : p ∈ (s ×ˢ s).filter (fun t => f t.1=f t.2) ↔
      p.1∈s ∧ p.2∈s ∧ f p.1=f p.2 := by
  simp only [mem_filter,mem_product]
  tauto

private theorem squared_fibers {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → β) (t : Finset β) (ht : ∀ a ∈ s, f a ∈ t) :
    ∑ b ∈ t, fiber s f b ^ 2 = ((s ×ˢ s).filter (fun p => f p.1 = f p.2)).card := by
  classical
  let P := (s ×ˢ s).filter (fun p => f p.1 = f p.2)
  have maps : Set.MapsTo (fun p : α × α => f p.1) (↑P) (↑t) :=
    fun p hp => ht _ (mem_product.mp (mem_filter.mp hp).1).1
  calc
    _ = ∑ b ∈ t, (P.filter (fun p => f p.1 = b)).card := by
      apply sum_congr rfl
      intro b _
      rw [fiber, sq, ← card_product]
      congr 1
      ext ⟨x,y⟩
      simp only [P, mem_product, mem_filter]
      grind
    _ = _ := (card_eq_sum_card_fiberwise maps).symm

private def dif (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2
private def plus (p : ℕ × ℕ) := p.1 + p.2
private def support (A : Finset ℕ) := (A ×ˢ A).image dif
private def counts (A : Finset ℕ) := fiber (A ×ˢ A) dif
private def band (A : Finset ℕ) (h : ℕ) :=
  (support A).filter (fun d => -(h : ℤ) ≤ d ∧ d < (h : ℤ))
private def mass (A : Finset ℕ) (h : ℕ) := ∑ d ∈ band A h, counts A d
private def energy (A : Finset ℕ) (h : ℕ) := ∑ d ∈ band A h, counts A d ^ 2
private def weight (A : Finset ℕ) (h : ℕ) : ℚ := (mass A h : ℚ)^2 / h

private theorem fiber_sum (A : Finset ℕ) (n : ℕ) :
    fiber (A ×ˢ A) plus n = sumRep (A : Set ℕ) n := by
  classical
  unfold fiber
  rw [sumRep_def]
  congr 1
  ext p
  rw [mem_fiber (A ×ˢ A) plus n p]
  simp only [mem_filter, mem_product, HasAntidiagonal.mem_antidiagonal, mem_coe, plus]
  tauto

private theorem total_energy {A : Finset ℕ} {M g : ℕ} (small : A ⊆ range M)
    (cap : ∀ n ≤ 2*(M-1), sumRep (A : Set ℕ) n ≤ g) :
    ∑ d ∈ support A, counts A d^2 ≤ g*A.card^2 := by
  classical
  let sums := (A ×ˢ A).image plus
  have swap_energy : ∑ d ∈ support A, counts A d^2 = ∑ n ∈ sums, fiber (A ×ˢ A) plus n ^ 2 := by
    unfold counts support
    rw [squared_fibers (A ×ˢ A) dif ((A ×ˢ A).image dif) (fun _ h => mem_image_of_mem dif h),
      squared_fibers (A ×ˢ A) plus sums (fun _ h => mem_image_of_mem plus h)]
    let swap : ((ℕ×ℕ)×(ℕ×ℕ)) ≃ ((ℕ×ℕ)×(ℕ×ℕ)) :=
      ⟨fun p => ((p.1.1,p.2.2),(p.2.1,p.1.2)),
       fun p => ((p.1.1,p.2.2),(p.2.1,p.1.2)), fun _ => rfl, fun _ => rfl⟩
    apply card_equiv swap
    intro p
    rw [mem_equal (A ×ˢ A) dif p,mem_equal (A ×ˢ A) plus (swap p)]
    obtain ⟨⟨a,b⟩,c,d⟩ := p
    have eq : (a : ℤ)-b = (c : ℤ)-d ↔ a+d=c+b := by omega
    simp only [swap, Equiv.coe_fn_mk, mem_product, dif, plus, eq]
    tauto
  have total : ∑ n ∈ sums, fiber (A ×ˢ A) plus n = A.card^2 := by
    unfold fiber
    rw [← card_eq_sum_card_fiberwise (f := plus) (s := A ×ˢ A)
      (t := sums) (fun _ h => mem_image_of_mem plus h)]
    simp [sq]
  rw [swap_energy, ← total, mul_sum]
  apply sum_le_sum
  intro n hn
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  have la := mem_range.mp (small ha)
  have lb := mem_range.mp (small hb)
  rw [sq]
  apply Nat.mul_le_mul_right
  rw [fiber_sum]
  apply cap
  dsimp [plus]
  omega

private theorem cauchy {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x)^2 ≤ s.card * ∑ x ∈ s, f x^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) s 1 f

private theorem bin_mass (A : Finset ℕ) {h : ℕ} (hp : 0 < h) :
    A.card^2 ≤ occupied A h * mass A h := by
  let f := fun a : ℕ => a/h
  let I := A.image f
  have all : A.card = ∑ z ∈ I, fiber A f z :=
    card_eq_sum_card_fiberwise (fun x hx => mem_image_of_mem f hx)
  have eq := squared_fibers A f I (fun x hx => mem_image_of_mem f hx)
  have coll_le : ((A ×ˢ A).filter (fun p => f p.1 = f p.2)).card ≤ mass A h := by
    unfold mass counts fiber
    rw [sum_card_fiberwise_eq_card_filter]
    apply card_le_card
    intro p hp'
    obtain ⟨inA,same⟩ := mem_filter.mp hp'
    have rem₁ := Nat.mod_lt p.1 hp
    have rem₂ := Nat.mod_lt p.2 hp
    have e₁ := Nat.mod_add_div p.1 h
    have e₂ := Nat.mod_add_div p.2 h
    change p.1 / h = p.2 / h at same
    rw [same] at e₁
    apply mem_filter.mpr
    exact ⟨inA,mem_filter.mpr ⟨mem_image_of_mem dif inA, by dsimp [dif]; omega⟩⟩
  calc
    A.card^2 = (∑ z ∈ I, fiber A f z)^2 := congrArg (·^2) all
    _ ≤ I.card * ∑ z ∈ I, fiber A f z^2 := cauchy _ _
    _ ≤ _ := Nat.mul_le_mul_left I.card (eq.le.trans coll_le)

private theorem band_card (A : Finset ℕ) (h : ℕ) : (band A h).card ≤ 2*h := by
  have sub : band A h ⊆ Ico (-(h : ℤ)) (h : ℤ) :=
    fun _ hd => mem_Ico.mpr (mem_filter.mp hd).2
  have count := card_le_card sub
  rw [Int.card_Ico] at count
  omega

/-- The squared mass of ordinary distances strictly below h is at most
2*h times the additive energy bound. This includes h=0. -/
theorem close_pairs_bound {A : Finset ℕ} {M g : ℕ} (small : A ⊆ range M)
    (cap : ∀ n ≤ 2*(M-1), sumRep (A : Set ℕ) n ≤ g) (h : ℕ) :
    ((A ×ˢ A).filter (fun p => -(h : ℤ)<(p.1 : ℤ)-p.2 ∧ (p.1 : ℤ)-p.2<h)).card^2 ≤
      2*h*(g*A.card^2) := by
  have mass_bound : ((A ×ˢ A).filter (fun p => -(h : ℤ)<(p.1 : ℤ)-p.2 ∧ (p.1 : ℤ)-p.2<h)).card ≤
      mass A h := by
    unfold mass counts fiber
    rw [sum_card_fiberwise_eq_card_filter]
    apply card_le_card
    intro p hp
    obtain ⟨inA,lo,hi⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨inA,mem_filter.mpr ⟨mem_image_of_mem dif inA,lo.le,hi⟩⟩
  have e : energy A h ≤ g*A.card^2 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)).trans
      (total_energy small cap)
  exact (Nat.pow_le_pow_left mass_bound 2).trans
    ((cauchy (band A h) (counts A)).trans (Nat.mul_le_mul (band_card A h) e))

private theorem band_mono (A : Finset ℕ) {j h : ℕ} (le : j ≤ h) : band A j ⊆ band A h := by
  intro d hd
  obtain ⟨supp,low,high⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨supp,by omega⟩

private theorem band_zero (A : Finset ℕ) : band A 0 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨_,low,high⟩ := mem_filter.mp hd
  omega

private theorem weight_nonneg (A : Finset ℕ) (h : ℕ) : 0 ≤ weight A h := by
  unfold weight
  positivity

private theorem scale_weight (A : Finset ℕ) (h : ℕ) :
    (h : ℚ)*weight A h = (mass A h : ℚ)^2 := by
  by_cases hz : h=0
  · subst h
    simp [mass,band_zero]
  · unfold weight
    field_simp

private theorem step (A : Finset ℕ) {j h : ℕ} (hp : 0<h) (gap : 2*j≤h) :
    4*weight A h + 24*(energy A j : ℚ) ≤ 24*(energy A h : ℚ) + 3*weight A j := by
  let S := band A h \ band A j
  let s := ∑ d ∈ S, counts A d
  let e := ∑ d ∈ S, counts A d^2
  have inc := band_mono A (show j≤h by omega)
  have mNat : s + mass A j = mass A h := sum_sdiff (f := counts A) inc
  have eNat : e + energy A j = energy A h := sum_sdiff (f := fun d => counts A d^2) inc
  have cNat : s^2 ≤ 2*h*e := (cauchy S (counts A)).trans
    (Nat.mul_le_mul_right e ((card_le_card sdiff_subset).trans (band_card A h)))
  have mRat : (s : ℚ) + mass A j = mass A h := by exact_mod_cast mNat
  have eRat : (e : ℚ) + energy A j = energy A h := by exact_mod_cast eNat
  have cRat : (s : ℚ)^2 ≤ 2*h*e := by exact_mod_cast cNat
  have gapRat : (2 : ℚ)*j ≤ h := by exact_mod_cast gap
  have old : 2*(mass A j : ℚ)^2 ≤ (h : ℚ)*weight A j := by
    rw [← scale_weight]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right gapRat (weight_nonneg A j)
  have localBound : 4*(mass A h : ℚ)^2 ≤ 24*(h : ℚ)*e + 3*h*weight A j := by
    rw [← mRat]
    nlinarith [sq_nonneg (2*(s : ℚ) - mass A j)]
  apply (mul_le_mul_iff_of_pos_left (show (0 : ℚ)<h by exact_mod_cast hp)).mp
  rw [← eRat]
  nlinarith [scale_weight A h]

private theorem nested (A : Finset ℕ) (widths : List ℕ)
    (pos : ∀ h ∈ widths, 0<h) (spaced : widths.Pairwise (fun h j => 2*j≤h)) :
    (widths.map (weight A)).sum + 3*weight A (widths.headD 0) ≤
      24*(energy A (widths.headD 0) : ℚ) := by
  induction widths with
  | nil => simp [weight,energy,band_zero]
  | cons h tail ih =>
    obtain ⟨next,remain⟩ := List.pairwise_cons.mp spaced
    have gap : 2*tail.headD 0 ≤ h := by
      cases tail with
      | nil => simp
      | cons j js => exact next j List.mem_cons_self
    have here := step A (pos h List.mem_cons_self) gap
    have rest := ih (fun j hj => pos j (List.mem_cons_of_mem _ hj)) remain
    simp only [List.map_cons,List.sum_cons,List.headD_cons]
    linarith

private theorem occupied_pos {A : Finset ℕ} (nonempty : A.Nonempty) (h : ℕ) :
    0 < occupied A h := card_pos.mpr (nonempty.image _)

private def ratio (A : Finset ℕ) (M h : ℕ) : ℚ :=
  (M : ℚ) / (h * (occupied A h : ℚ)^2)

private theorem ratio_bound {A : Finset ℕ} {M h : ℕ} (hp : 0<h) (nonempty : A.Nonempty)
    (size : M ≤ A.card^2) : ratio A M h * (A.card : ℚ)^2 ≤ weight A h := by
  have p := Nat.pow_le_pow_left (bin_mass A hp) 2
  have prod : M*A.card^2 ≤ (occupied A h)^2 * (mass A h)^2 :=
    calc M*A.card^2 ≤ A.card^2*A.card^2 := Nat.mul_le_mul_right _ size
         _ = (A.card^2)^2 := by ring
         _ ≤ _ := by simpa only [mul_pow] using p
  have br : (M : ℚ)*(A.card : ℚ)^2 ≤ (occupied A h : ℚ)^2*(mass A h : ℚ)^2 := by
    exact_mod_cast prod
  have bp : (0 : ℚ)<occupied A h := by exact_mod_cast occupied_pos nonempty h
  have ph : (0 : ℚ)<h := by exact_mod_cast hp
  unfold ratio weight
  calc
    _ = ((M : ℚ)*(A.card : ℚ)^2/(occupied A h : ℚ)^2)/h := by
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      ((div_le_iff₀ (sq_pos_of_pos bp)).mpr (by nlinarith)) ph.le

/-- A prefix covering [0,M) has enough distinct summands for the
cardinality assumption in the energy budget. -/
theorem size_of_cover {A : Finset ℕ} {M : ℕ}
    (cover : ∀ n < M, ∃ a ∈ A, ∃ b ∈ A, a+b=n) : M ≤ A.card^2 := by
  have inc : range M ⊆ (A ×ˢ A).image plus := by
    intro n hn
    obtain ⟨a,ha,b,hb,e⟩ := cover n (mem_range.mp hn)
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,e⟩
  simpa only [card_range,card_product,sq] using (card_le_card inc).trans card_image_le

/-- The normalized deficits of the occupied intervals have a summable
budget over all factor-two separated widths, including the finest one.
No compatibility or regularity is imposed on the elements of A. -/
theorem prefix_energy_budget {A : Finset ℕ} {M g : ℕ} (positive : 0<M)
    (small : A ⊆ range M) (size : M≤A.card^2)
    (cap : ∀ n ≤ 2*(M-1), sumRep (A : Set ℕ) n ≤ g) (widths : List ℕ)
    (pos : ∀ h ∈ widths, 0<h) (spaced : widths.Pairwise (fun h j => 2*j≤h)) :
    (widths.map (fun h => (M : ℚ)/(h*(occupied A h : ℚ)^2))).sum ≤ 24*g := by
  have card_pos' : 0<A.card := by
    by_contra! bad
    have z : A.card=0 := by omega
    simp [z] at size
    omega
  have nonempty := card_pos.mp card_pos'
  have compare (hs : List ℕ) (all : ∀ h ∈ hs, 0<h) :
      (hs.map (ratio A M)).sum*(A.card : ℚ)^2 ≤ (hs.map (weight A)).sum := by
    induction hs with
    | nil => simp
    | cons h l ih =>
      simp only [List.map_cons,List.sum_cons,add_mul]
      exact add_le_add (ratio_bound (all h List.mem_cons_self) nonempty size)
        (ih (fun j hj => all j (List.mem_cons_of_mem _ hj)))
  have eNat : energy A (widths.headD 0) ≤ g*A.card^2 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)).trans
      (total_energy small cap)
  have eRat : (energy A (widths.headD 0) : ℚ) ≤ g*(A.card : ℚ)^2 := by exact_mod_cast eNat
  have w := weight_nonneg A (widths.headD 0)
  have n := nested A widths pos spaced
  have comp := compare widths pos
  change (widths.map (ratio A M)).sum ≤ _
  apply (mul_le_mul_iff_of_pos_right
    (sq_pos_of_pos (show (0 : ℚ)<A.card by exact_mod_cast card_pos'))).mp
  linarith

/-- At most 24*C*g tested widths can have squared interval occupancy
at most C times the number of available interval positions. -/
theorem critical_level_count {A : Finset ℕ} {M g C : ℕ} (positive : 0<M)
    (small : A ⊆ range M) (size : M≤A.card^2)
    (cap : ∀ n ≤ 2*(M-1), sumRep (A : Set ℕ) n ≤ g) (widths : List ℕ)
    (pos : ∀ h ∈ widths, 0<h) (spaced : widths.Pairwise (fun h j => 2*j≤h))
    (thin : ∀ h ∈ widths, h*(occupied A h)^2 ≤ C*M) : widths.length ≤ 24*C*g := by
  have nonempty : A.Nonempty := by
    by_contra! e
    simp [e] at size
    omega
  have compare (hs : List ℕ) (all : ∀ h ∈ hs, 0<h ∧ h*(occupied A h)^2 ≤ C*M) :
      (hs.length : ℚ) ≤ (C : ℚ)*(hs.map (ratio A M)).sum := by
    induction hs with
    | nil => simp
    | cons h l ih =>
      obtain ⟨hp,thin'⟩ := all h List.mem_cons_self
      have pp : (0 : ℚ)<h := by exact_mod_cast hp
      have bp : (0 : ℚ)<occupied A h := by exact_mod_cast occupied_pos nonempty h
      have point : (1 : ℚ) ≤ (C : ℚ)*ratio A M h := by
        unfold ratio
        rw [← mul_div_assoc]
        apply (le_div_iff₀ (mul_pos pp (sq_pos_of_pos bp))).mpr
        simpa only [one_mul] using
          (show (h : ℚ)*(occupied A h : ℚ)^2 ≤ (C : ℚ)*M by exact_mod_cast thin')
      have rest := ih (fun j hj => all j (List.mem_cons_of_mem _ hj))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,mul_add]
      linarith
  have lhs := compare widths (fun h hx => ⟨pos h hx,thin h hx⟩)
  have rhs := mul_le_mul_of_nonneg_left (prefix_energy_budget positive small size cap widths pos spaced)
    (show (0 : ℚ) ≤ C by positivity)
  change _ ≤ (C : ℚ)*(24*g) at rhs
  have ans : (widths.length : ℚ) ≤ 24*(C:ℚ)*g := by
    calc _ ≤ _ := lhs.trans rhs
         _ = _ := by ring
  exact_mod_cast ans

private theorem upper_card {T : Finset ℕ} {q g : ℕ} (positive : 0<q)
    (sub : T ⊆ range q) (cap : ∀ n ≤ 2*(q-1), sumRep (T : Set ℕ) n ≤ g) :
    T.card^2 ≤ 2*q*g := by
  let I := range (2*(q-1)+1)
  have maps : ∀ p ∈ T ×ˢ T, plus p ∈ I := by
    intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    have ea := mem_range.mp (sub a)
    have eb := mem_range.mp (sub b)
    apply mem_range.mpr
    dsimp [plus]
    omega
  have count : (T ×ˢ T).card = ∑ n ∈ I, fiber (T ×ˢ T) plus n := card_eq_sum_card_fiberwise maps
  calc
    T.card^2 = (T ×ˢ T).card := by simp [sq]
    _ = _ := count
    _ ≤ ∑ _ ∈ I, g := sum_le_sum (fun n hn => (fiber_sum T n).le.trans
      (cap n (by have z := mem_range.mp hn; omega)))
    _ ≤ _ := by
      simp only [I,sum_const,card_range,nsmul_eq_mul]
      change (2*(q-1)+1)*g ≤ (2*q)*g
      exact Nat.mul_le_mul_right g (by omega)

/-- A finite tree whose accepted leading prefixes are all drawn from
sets having the same representation cap has at most 48*g² separated
levels. The prefix sets and their individual digits may depend on the
level and the whole preceding word. -/
theorem leading_prefix_depth {A : Finset ℕ} {M g : ℕ} (positive : 0<M)
    (small : A ⊆ range M) (size : M≤A.card^2)
    (cap : ∀ n ≤ 2*(M-1), sumRep (A : Set ℕ) n ≤ g) (widths : List ℕ)
    (pos : ∀ h ∈ widths, 0<h) (spaced : widths.Pairwise (fun h j => 2*j≤h))
    (parents : ℕ → Finset ℕ)
    (compatible : ∀ h ∈ widths, ∀ a ∈ A, a/h ∈ parents h)
    (coarse : ∀ h ∈ widths, ∃ q, h*q=M ∧ parents h ⊆ range q ∧
      ∀ n ≤ 2*(q-1), sumRep (parents h : Set ℕ) n ≤ g) :
    widths.length ≤ 48*g^2 := by
  have thin (h : ℕ) (hh : h ∈ widths) : h*(occupied A h)^2 ≤ (2*g)*M := by
    obtain ⟨q,eq,sub,bounded⟩ := coarse h hh
    have qp : 0<q := by
      by_contra! z
      have ez : q=0 := by omega
      rw [ez,mul_zero] at eq
      omega
    have inc : A.image (fun a => a/h) ⊆ parents h := by
      intro y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      exact compatible h hh a ha
    have c : occupied A h ≤ (parents h).card := card_le_card inc
    calc
      _ ≤ h*(2*q*g) := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left c 2).trans (upper_card qp sub bounded))
      _ = _ := by rw [← eq]; ring
  exact (critical_level_count positive small size cap widths pos spaced thin).trans_eq (by ring)

end Astra.Erdos28.IntervalEnergy
