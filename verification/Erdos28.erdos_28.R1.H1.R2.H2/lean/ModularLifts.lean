import OMAReductions.R_Erdos28_erdos_28_R1_H1_R2

/-!
# Sparse projections of cyclic additive bases

Differences vanishing in a divisor give a lower bound for the additive
energy. Assign each difference to the largest selected divisor in which
it vanishes. The resulting sets of differences are disjoint and the
divisors themselves need not be nested.

The finite-edit argument and the passage from unbounded representation
counts to the Erdős 28 limsup follow the counting arguments in OMA
reductions #4711 (@TheWaler) and #5250 (@anmolspace).
-/

namespace Astra.Erdos28.ModularLifts
open Finset

private def fiber {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (b : β) :=
  (s.filter (fun a => f a = b)).card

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
      simp only [P, mem_product,mem_filter]
      grind
    _ = _ := (card_eq_sum_card_fiberwise maps).symm

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- Ordered cyclic representations, counted before any choice of integer lifts. -/
def sumCount (A : Finset G) (r : G) : ℕ :=
  fiber (A ×ˢ A) (fun p => p.1+p.2) r

private def diffCount (A : Finset G) (r : G) : ℕ :=
  fiber (A ×ˢ A) (fun p => p.1-p.2) r

theorem sum_counts (A : Finset G) : ∑ r, sumCount A r = A.card^2 := by
  calc
    _ = (A ×ˢ A).card :=
      (card_eq_sum_card_fiberwise (f := fun p : G × G => p.1+p.2)
        (s := A ×ˢ A) (t := univ) (fun _ _ => mem_univ _)).symm
    _ = _ := by simp [sq]

private theorem energy_swap (A : Finset G) :
    ∑ r, diffCount A r ^ 2 = ∑ r, sumCount A r ^ 2 := by
  classical
  unfold diffCount sumCount
  rw [squared_fibers _ _ _ (fun _ _ => mem_univ _),
      squared_fibers _ _ _ (fun _ _ => mem_univ _)]
  let swap : ((G×G)×(G×G)) ≃ ((G×G)×(G×G)) :=
    ⟨fun p => ((p.1.1,p.2.2),(p.2.1,p.1.2)),
     fun p => ((p.1.1,p.2.2),(p.2.1,p.1.2)), fun _ => rfl, fun _ => rfl⟩
  apply card_equiv swap
  rintro ⟨⟨a,b⟩,c,d⟩
  simp only [swap, Equiv.coe_fn_mk, mem_filter, mem_product, sub_eq_sub_iff_add_eq_add]
  tauto

private theorem energy_upper (A : Finset G) {g : ℕ} (h : ∀ r, sumCount A r ≤ g) :
    ∑ r, diffCount A r^2 ≤ g*A.card^2 := by
  rw [energy_swap, ← sum_counts, mul_sum]
  exact sum_le_sum (fun r _ => by rw [sq]; exact Nat.mul_le_mul_right _ (h r))

private theorem size_upper (A : Finset G) {g : ℕ} (h : ∀ r, sumCount A r ≤ g) :
    A.card^2 ≤ g * Fintype.card G := by
  rw [← sum_counts]
  simpa [Nat.mul_comm] using sum_le_sum (s := (univ : Finset G)) (fun r _ => h r)

private theorem size_lower (A : Finset G) (h : ∀ r, 1 ≤ sumCount A r) :
    Fintype.card G ≤ A.card^2 := by
  rw [← sum_counts]
  simpa using sum_le_sum (s := (univ : Finset G)) (fun r _ => h r)

private theorem cauchy {α : Type*} (s : Finset α) (v : α → ℕ) :
    (∑ x ∈ s, v x)^2 ≤ s.card * ∑ x ∈ s, v x^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) s 1 v

private def zeros {H : Type*} [AddCommGroup H] [DecidableEq H] (f : G →+ H) : Finset G :=
  univ.filter (fun x => f x = 0)

omit [DecidableEq G] in
private theorem zeros_card {H : Type*} [AddCommGroup H] [DecidableEq H] [Fintype H]
    (f : G →+ H) (surj : Function.Surjective f) :
    (zeros f).card * Fintype.card H = Fintype.card G := by
  classical
  have hk : (zeros f).card = Nat.card f.ker := by
    calc _ = Fintype.card {x : G // f x=0} :=
           (Fintype.card_subtype (fun x : G => f x=0)).symm
         _ = Nat.card {x : G // f x=0} := Nat.card_eq_fintype_card.symm
         _ = _ := rfl
  rw [hk]
  have h := f.ker.card_mul_index
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr surj] at h
  simpa [Nat.card_eq_fintype_card] using h

private theorem projection_mass {H : Type*} [AddCommGroup H] [DecidableEq H]
    (A : Finset G) (f : G →+ H) :
    A.card^2 ≤ (A.image f).card * ∑ d ∈ zeros f, diffCount A d := by
  classical
  let I := A.image f
  have total : A.card = ∑ z ∈ I, fiber A f z :=
    card_eq_sum_card_fiberwise (fun x hx => mem_image_of_mem f hx)
  have eq := squared_fibers A f I (fun x hx => mem_image_of_mem f hx)
  have mass : ∑ z ∈ zeros f, diffCount A z =
      ((A ×ˢ A).filter (fun p => f p.1 = f p.2)).card := by
    unfold diffCount fiber
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    ext p
    simp [zeros, map_sub, sub_eq_zero]
  rw [← mass] at eq
  calc
    _ = (∑ z ∈ I, fiber A f z)^2 := congrArg (·^2) total
    _ ≤ _ := (cauchy I (fiber A f)).trans_eq (by rw [eq])

private theorem shell_arithmetic {g M N q Q lo hi s e : ℕ}
    (hg : 0 < g) (hq : 0 < q) (cover : M ≤ N^2)
    (gap : 4*g^2*q ≤ Q) (lower : N^4 ≤ g*q*lo^2)
    (upper : Q*hi^2 ≤ M*(g*N^2)) (add : s+hi=lo)
    (shell : q*s^2 ≤ M*e) : N^4 ≤ 4*g*M*e := by
  have lowerHi : 4*g*q*hi^2 ≤ N^4 := by
    apply Nat.le_of_mul_le_mul_left (c := g) _ hg
    calc
      g*(4*g*q*hi^2) = (4*g^2*q)*hi^2 := by ring
      _ ≤ Q*hi^2 := Nat.mul_le_mul_right _ gap
      _ ≤ M*(g*N^2) := upper
      _ ≤ N^2*(g*N^2) := Nat.mul_le_mul_right _ cover
      _ = g*N^4 := by ring
  have twice : 2*hi ≤ lo := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_left (c := g*q) _ (Nat.mul_pos hg hq)
    calc
      g*q*(2*hi)^2 = 4*g*q*hi^2 := by ring
      _ ≤ N^4 := lowerHi
      _ ≤ g*q*lo^2 := lower
  calc
    N^4 ≤ g*q*lo^2 := lower
    _ ≤ g*q*(2*s)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (4*g)*(q*s^2) := by ring
    _ ≤ (4*g)*(M*e) := Nat.mul_le_mul_left _ shell
    _ = _ := by ring

/-- The natural additive projection associated to a divisor of the modulus. -/
def reductionMap {q M : ℕ} (h : q ∣ M) : ZMod M →+ ZMod q :=
  (ZMod.castHom h (ZMod q)).toAddMonoidHom

private theorem reduction_zeros {q M : ℕ} [NeZero q] [NeZero M] (h : q ∣ M) :
    (zeros (reductionMap h)).card * q = M := by
  simpa only [ZMod.card] using
    zeros_card (reductionMap h) (ZMod.castHom_surjective h)

private theorem restricted_cauchy {M : ℕ} [NeZero M] (v : ZMod M → ℕ)
    (S : Finset (ZMod M)) (q : ℕ) (hs : S.card*q ≤ M) :
    q*(∑ x ∈ S, v x)^2 ≤ M*∑ x ∈ S, v x^2 :=
  calc q*(∑ x ∈ S, v x)^2 ≤ q*(S.card*∑ x ∈ S, v x^2) :=
         Nat.mul_le_mul_left _ (cauchy _ _)
       _ = (S.card*q)*(∑ x ∈ S, v x^2) := by ring
       _ ≤ _ := Nat.mul_le_mul_right _ hs

private theorem layer_lower {g M q : ℕ} [NeZero M] (divides : q ∣ M)
    (A : Finset (ZMod M)) (sparse : (A.image (reductionMap divides)).card^2 ≤ g*q) :
    A.card^4 ≤ g*q*(∑ d ∈ zeros (reductionMap divides), diffCount A d)^2 := by
  classical
  let I := A.image (reductionMap divides)
  let X := zeros (reductionMap divides)
  have h := projection_mass A (reductionMap divides)
  calc A.card^4 = (A.card^2)^2 := by ring
       _ ≤ (I.card*(∑ d ∈ X, diffCount A d))^2 := Nat.pow_le_pow_left h 2
       _ = I.card^2*(∑ d ∈ X, diffCount A d)^2 := by ring
       _ ≤ _ := Nat.mul_le_mul_right _ sparse

private theorem charge {g M q N : ℕ} [NeZero M] (hg : 0 < g) (hq : 0 < q)
    (cover : M ≤ N^2) (v : ZMod M → ℕ) (top : ∑ d, v d^2 ≤ g*N^2)
    (X Y : Finset (ZMod M)) (size : X.card*q = M)
    (low : N^4 ≤ g*q*(∑ d ∈ X, v d)^2) (room : Y.card*(4*g^2*q) ≤ M) :
    N^4+(4*g*M)*(∑ d ∈ Y, v d^2) ≤ (4*g*M)*(∑ d ∈ X∪Y, v d^2) := by
  classical
  have high : (4*g^2*q)*(∑ d ∈ X∩Y, v d)^2 ≤ M*(g*N^2) := by
    apply (restricted_cauchy v (X∩Y) _ ((Nat.mul_le_mul_right _
      (card_le_card inter_subset_right)).trans room)).trans
    apply Nat.mul_le_mul_left
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans top
  have subsize : (X \ Y).card*q ≤ M :=
    (Nat.mul_le_mul_right _ (card_le_card sdiff_subset)).trans_eq size
  have compl : X \ (X∩Y) = X \ Y := by ext x; simp
  have mass := sum_sdiff (f := v) (inter_subset_left (s₁ := X) (s₂ := Y))
  rw [compl] at mass
  have result := shell_arithmetic hg hq cover le_rfl low high mass
    (restricted_cauchy v (X \ Y) q subsize)
  have unionEq : (X \ Y)∪Y = X∪Y := by ext x; simp
  have disj : Disjoint (X \ Y) Y :=
    disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hx).2 hy)
  rw [← unionEq, sum_union disj, Nat.mul_add]
  exact Nat.add_le_add_right result _

private theorem budget {g M N : ℕ} [NeZero M] (hg : 0 < g) (cover : M ≤ N^2)
    (v : ZMod M → ℕ) (top : ∑ d, v d^2 ≤ g*N^2) (kern : ℕ → Finset (ZMod M))
    (qs : List ℕ) (spaced : qs.Pairwise (fun a b => 8*g^2*a ≤ b))
    (data : ∀ q ∈ qs, 0<q ∧ (kern q).card*q=M ∧ N^4 ≤ g*q*(∑ d ∈ kern q, v d)^2) :
    ∃ Y : Finset (ZMod M), qs.length*N^4 ≤ (4*g*M)*(∑ d ∈ Y, v d^2) ∧
      ∀ b, (∀ q ∈ qs, 8*g^2*b ≤ q) → Y.card*(4*g^2*b) ≤ M := by
  classical
  induction qs with
  | nil => exact ⟨∅, by simp, by simp⟩
  | cons q qs ih =>
    obtain ⟨gaps, rest⟩ := List.pairwise_cons.mp spaced
    obtain ⟨Y, paid, room⟩ := ih rest (fun t ht => data t (List.mem_cons_of_mem _ ht))
    obtain ⟨hq, hsize, hlo⟩ := data q List.mem_cons_self
    have ry := room q gaps
    have grow := charge hg hq cover v top (kern q) Y hsize hlo ry
    have cardY : Y.card*q ≤ M :=
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left q (by positivity : 0<4*g^2))).trans ry
    have size : ((kern q)∪Y).card*q ≤ 2*M := by
      calc _ ≤ ((kern q).card+Y.card)*q := Nat.mul_le_mul_right _ (card_union_le _ _)
           _ = (kern q).card*q + Y.card*q := Nat.add_mul ..
           _ ≤ 2*M := by omega
    refine ⟨(kern q)∪Y, ?_, ?_⟩
    · calc (q::qs).length*N^4 = N^4+qs.length*N^4 := by simp [Nat.succ_mul, Nat.add_comm]
           _ ≤ _ := (Nat.add_le_add_left paid _).trans grow
    · intro b hb
      have next := hb q List.mem_cons_self
      apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
      calc 2*(((kern q)∪Y).card*(4*g^2*b)) = ((kern q)∪Y).card*(8*g^2*b) := by ring
           _ ≤ ((kern q)∪Y).card*q := Nat.mul_le_mul_left _ next
           _ ≤ _ := size

/-- Among divisors of a fixed modulus, at most `4*g²` sufficiently separated
divisors can have projections of size squared at most `g*q`, when the set is
a cyclic additive basis with representation counts bounded by `g`. -/
theorem sparse_projection_bound {g M : ℕ} [NeZero M] (A : Finset (ZMod M))
    (cover : ∀ r, 1 ≤ sumCount A r) (cap : ∀ r, sumCount A r ≤ g)
    (qs : List ℕ) (spaced : qs.Pairwise (fun a b => 8*g^2*a ≤ b))
    (divides : ∀ q ∈ qs, q ∣ M)
    (sparse : ∀ q (hq : q ∈ qs), (A.image (reductionMap (divides q hq))).card^2 ≤ g*q) :
    qs.length ≤ 4*g^2 := by
  classical
  let kern (q : ℕ) : Finset (ZMod M) := if h : q∣M then zeros (reductionMap h) else ∅
  let v := diffCount A
  have hg : 0 < g := (cover 0).trans (cap 0)
  have nn : M ≤ A.card^2 := by simpa only [ZMod.card] using size_lower A cover
  have top := energy_upper A cap
  have hd (q) (hq : q∈qs) : 0<q ∧ (kern q).card*q=M ∧
        A.card^4 ≤ g*q*(∑ d ∈ kern q, v d)^2 := by
    have hm := divides q hq
    have pos := Nat.pos_of_dvd_of_pos hm (NeZero.pos M)
    let _ : NeZero q := ⟨pos.ne'⟩
    simpa only [kern, dif_pos hm] using
      And.intro pos (And.intro (reduction_zeros hm) (layer_lower hm A (sparse q hq)))
  obtain ⟨Y, paid, _⟩ := budget hg nn v top kern qs spaced hd
  have within : (∑d∈Y, v d^2) ≤ g*A.card^2 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans top
  apply Nat.le_of_mul_le_mul_right (c := A.card^4) _ (by
    have hpos := (NeZero.pos M).trans_le nn
    exact pow_pos (Nat.pos_of_ne_zero (fun az => by simp [az] at hpos)) _)
  calc qs.length*A.card^4 ≤ (4*g*M)*(∑ d ∈ Y, v d^2) := paid
       _ ≤ (4*g*M)*(g*A.card^2) := Nat.mul_le_mul_left _ within
       _ ≤ (4*g*A.card^2)*(g*A.card^2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ nn)
       _ = (4*g^2)*A.card^4 := by ring

private theorem separated_list {P : ℕ → Prop} (many : ∀ b, ∃ q ≥ b, P q)
    (factor len start : ℕ) : ∃ l : List ℕ, l.length=len ∧
    l.Pairwise (fun a b => factor*a ≤ b) ∧ ∀ q ∈ l, start ≤ q ∧ P q := by
  induction len generalizing start with
  | zero => exact ⟨[], rfl, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq, good⟩ := many start
    obtain ⟨l, length, spaced, all⟩ := ih (max start (factor*q))
    refine ⟨q::l, by simp [length], List.pairwise_cons.mpr ⟨?_,spaced⟩, ?_⟩
    · exact fun b hb => (le_max_right ..).trans (all b hb).1
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨hq,good⟩
      · exact ⟨(le_max_left ..).trans (all b hb).1,(all b hb).2⟩

/-- Number of residue classes occupied by a set of naturals. At positive
moduli it is the cardinality of a finite set. -/
noncomputable def occupied (A : Set ℕ) (q : ℕ) : ℕ :=
  ((fun x : ℕ => (x : ZMod q)) '' A).ncard

/-- Residues whose least nonnegative representative belongs to the original set. -/
noncomputable def prefixResidues (A : Set ℕ) (M : ℕ) [NeZero M] : Finset (ZMod M) :=
  open scoped Classical in univ.filter (fun z => z.val ∈ A)

private theorem prefix_cover_at (A : Set ℕ) (M : ℕ) [NeZero M] (r : ZMod M)
    (cover : ∃ a ∈ A, ∃ b ∈ A, a+b=r.val) :
    1 ≤ sumCount (prefixResidues A M) r := by
  classical
  obtain ⟨x,hx,y,hy,he⟩ := cover
  have hr := r.val_lt
  have incl (a : ℕ) (ha : a < M) (ma : a ∈ A) : (a : ZMod M) ∈ prefixResidues A M := by
    simpa [prefixResidues, ZMod.val_natCast, Nat.mod_eq_of_lt ha] using ma
  apply card_pos.mpr
  refine ⟨(x,y), mem_filter.mpr ⟨mem_product.mpr ⟨incl _ (by omega) hx, incl _ (by omega) hy⟩,?_⟩⟩
  change (x : ZMod M)+(y : ZMod M)=r
  rw [← Nat.cast_add, he, ZMod.natCast_zmod_val]

private theorem prefix_cover (A : Set ℕ) (M : ℕ) [NeZero M]
    (cover : ∀ n, ∃ a ∈ A, ∃ b ∈ A, a+b=n) (r : ZMod M) :
    1 ≤ sumCount (prefixResidues A M) r := prefix_cover_at A M r (cover r.val)

private noncomputable def natPairs (A : Set ℕ) (n : ℕ) : Finset (ℕ×ℕ) :=
  open scoped Classical in (antidiagonal n).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A)

theorem prefix_cap (A : Set ℕ) (M : ℕ) [NeZero M] (g : ℕ)
    (cap : ∀ n, AdditiveCombinatorics.sumRep A n ≤ g) (r : ZMod M) :
    sumCount (prefixResidues A M) r ≤ 2*g := by
  classical
  have size (n : ℕ) : (natPairs A n).card ≤ g := by
    simpa [natPairs, AdditiveCombinatorics.sumRep_def] using cap n
  let T := natPairs A r.val ∪ natPairs A (r.val+M)
  have h := card_union_le (natPairs A r.val) (natPairs A (r.val+M))
  have ht : T.card ≤ 2*g := by dsimp [T]; have := size r.val; have := size (r.val+M); omega
  apply le_trans ?_ ht
  apply card_le_card_of_injOn (fun p : ZMod M × ZMod M => (p.1.val,p.2.val))
  · rintro ⟨a,b⟩ hp
    obtain ⟨hab, he⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have ma : a.val ∈ A := (mem_filter.mp ha).2
    have mb : b.val ∈ A := (mem_filter.mp hb).2
    by_cases small : a.val+b.val < M
    · apply mem_union_left
      exact mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr
        (by rw [← he]; exact (ZMod.val_add_of_lt small).symm),ma,mb⟩
    · apply mem_union_right
      exact mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr
        (by rw [← he]; exact ZMod.val_add_val_of_le (a := a) (b := b) (Nat.le_of_not_gt small)),ma,mb⟩
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
    exact Prod.ext (ZMod.val_injective _ (congrArg Prod.fst he))
      (ZMod.val_injective _ (congrArg Prod.snd he))

/-- Truncation supplies the actual residues of the prefix, a lower size bound and a cyclic cap. -/
theorem bounded_prefix (A : Set ℕ) (M g : ℕ) [NeZero M]
    (cover : ∀ n, ∃ a ∈ A, ∃ b ∈ A, a+b=n)
    (cap : ∀ n, AdditiveCombinatorics.sumRep A n ≤ g) :
    ∃ T : Finset (ZMod M), (∀ r, r ∈ T ↔ r.val ∈ A) ∧
      M ≤ T.card^2 ∧ ∀ r, sumCount T r ≤ 2*g := by
  classical
  exact ⟨prefixResidues A M, fun r => by simp [prefixResidues],
    by simpa using size_lower _ (prefix_cover A M cover), prefix_cap A M g cap⟩

private theorem prefix_image (A : Set ℕ) {q M : ℕ} [NeZero M] [NeZero q] (h : q ∣ M) :
    ((prefixResidues A M).image (reductionMap h)).card ≤ occupied A q := by
  classical
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  intro r hr
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
  refine ⟨a.val, (mem_filter.mp ha).2, ?_⟩
  change (a.val : ZMod q) = ZMod.castHom h (ZMod q) a
  conv_rhs => rw [← ZMod.natCast_zmod_val a, map_natCast]

/-- A bounded exact additive basis must occupy more than any fixed multiple
of the square root of the modulus, for every sufficiently large modulus. -/
theorem occupied_eventually_large (A : Set ℕ)
    (cover : ∀ n, ∃ a ∈ A, ∃ b ∈ A, a+b=n)
    (g : ℕ) (cap : ∀ n, AdditiveCombinatorics.sumRep A n ≤ g) (C : ℕ) :
    ∃ b, ∀ q ≥ b, C*q < (occupied A q)^2 := by
  classical
  by_contra! fail
  let G := max (2*g) C
  obtain ⟨qs, length, spaced, hs⟩ := separated_list fail (8*G^2) (4*G^2+1) 1
  let M := qs.prod
  have mpos : 0<M := List.prod_pos (fun q hq => (hs q hq).1)
  let _ : NeZero M := ⟨mpos.ne'⟩
  have divides (q) (hq : q∈qs) : q ∣ M := List.dvd_prod hq
  have caps (r : ZMod M) : sumCount (prefixResidues A M) r ≤ G :=
    (prefix_cap A M g cap r).trans (le_max_left ..)
  have small (q) (hq : q∈qs) :
      ((prefixResidues A M).image (reductionMap (divides q hq))).card^2 ≤ G*q := by
    let _ : NeZero q := ⟨(show 0<q from (hs q hq).1).ne'⟩
    exact (Nat.pow_le_pow_left (prefix_image A (divides q hq)) 2).trans
      ((hs q hq).2.trans (Nat.mul_le_mul_right _ (le_max_right ..)))
  have bound := sparse_projection_bound _ (prefix_cover A M cover) caps qs spaced divides small
  omega

/-- Inclusion under reduction already precludes a common cap for a sequence
of cyclic additive bases of strictly increasing, divisible orders. -/
theorem no_compatible_tower (m : ℕ → ℕ) (positive : ∀ i, 0 < m i) (grow : StrictMono m)
    (chain : ∀ i j, i ≤ j → m i ∣ m j) (A : (i : ℕ) → Finset (ZMod (m i)))
    (project : ∀ i j (h : i ≤ j), (A j).image (reductionMap (chain i j h)) ⊆ A i)
    (cover : ∀ i r, 1 ≤ sumCount (A i) r) (g : ℕ) (cap : ∀ i r, sumCount (A i) r ≤ g) :
    False := by
  classical
  have many (b : ℕ) : ∃ q ≥ b, ∃ i, m i=q := ⟨m b, grow.id_le b, b, rfl⟩
  obtain ⟨qs,len,spaced,member⟩ := separated_list many (8*g^2) (4*g^2+1) 1
  let j := qs.prod
  have jpos : 0<j := List.prod_pos (fun q hq => (member q hq).1)
  let _ : NeZero (m j) := ⟨(positive j).ne'⟩
  have before (i : ℕ) (hi : m i ∈ qs) : i ≤ j :=
    (grow.id_le i).trans (Nat.le_of_dvd jpos (List.dvd_prod hi))
  have div (q : ℕ) (hq : q ∈ qs) : q ∣ m j := by
    obtain ⟨i,rfl⟩ := (member q hq).2
    exact chain i j (before i hq)
  have small (q : ℕ) (hq : q ∈ qs) :
      ((A j).image (reductionMap (div q hq))).card^2 ≤ g*q := by
    obtain ⟨i,rfl⟩ := (member q hq).2
    let _ : NeZero (m i) := ⟨(positive i).ne'⟩
    apply (Nat.pow_le_pow_left (card_le_card (project i j (before i hq))) 2).trans
    simpa only [ZMod.card] using size_upper (A i) (cap i)
  have bound := sparse_projection_bound (A j) (cover j) (cap j) qs spaced div small
  omega

theorem finite_edit_bound (A : Set ℕ) (F : Finset ℕ) (n : ℕ) :
    AdditiveCombinatorics.sumRep ((F : Set ℕ) ∪ A) n ≤
      AdditiveCombinatorics.sumRep A n + 2*F.card := by
  classical
  let left := F.image (fun a => (a,n-a))
  let right := F.image (fun a => (n-a,a))
  have memPairs (U : Set ℕ) {a b : ℕ} (h : (a,b) ∈ natPairs U n) :
      (a,b) ∈ antidiagonal n ∧ a ∈ U ∧ b ∈ U := mem_filter.mp h
  have incl : natPairs ((F : Set ℕ) ∪ A) n ⊆ (natPairs A n ∪ left) ∪ right := by
    rintro ⟨a,b⟩ hp
    obtain ⟨diag, ha, hb⟩ := memPairs _ hp
    have hab : a+b=n := HasAntidiagonal.mem_antidiagonal.mp diag
    rcases ha with ha | ha
    · refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨a,ha,?_⟩))
      exact Prod.ext rfl (by change n-a=b; omega)
    · rcases hb with hb | hb
      · refine mem_union_right _ (mem_image.mpr ⟨b,hb,?_⟩)
        exact Prod.ext (by change n-b=a; omega) rfl
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨diag,ha,hb⟩))
  have count := (card_le_card incl).trans (card_union_le _ _)
  have count' := card_union_le (natPairs A n) left
  have l : left.card ≤ F.card := card_image_le
  have r : right.card ≤ F.card := card_image_le
  have final : (natPairs ((F : Set ℕ) ∪ A) n).card ≤ (natPairs A n).card+2*F.card := by omega
  simpa [natPairs, AdditiveCombinatorics.sumRep_def] using final

private theorem occupied_union (A : Set ℕ) (F : Finset ℕ) (q : ℕ) :
    occupied ((F : Set ℕ) ∪ A) q ≤ F.card+occupied A q := by
  unfold occupied
  rw [Set.image_union]
  refine (Set.ncard_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  simpa only [Set.ncard_coe_finset] using
    (Set.ncard_image_le (f := fun x : ℕ => (x : ZMod q)) F.finite_toSet)

private theorem square_sum_bound {a b t : ℕ} (ha : a^2 ≤ t) (hb : b^2 ≤ t) :
    (a+b)^2 ≤ 4*t := by
  have one {x y : ℕ} (hxy : x ≤ y) (h : y^2 ≤ t) : (x+y)^2 ≤ 4*t := by
    calc _ ≤ (y+y)^2 := Nat.pow_le_pow_left (Nat.add_le_add_right hxy _) _
         _ = 4*y^2 := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ h
  rcases le_total a b with ab | ba
  · exact one ab hb
  · simpa [Nat.add_comm] using one ba ha

open AdditiveCombinatorics Filter
open scoped Pointwise

/-- Each uncovered residue of a truncated basis costs a different hole of the
original sumset. The estimate uses the original prefix without editing its elements. -/
theorem cofinite_prefix_size (A : Set ℕ) (basis : (A+A)ᶜ.Finite) (M : ℕ) [NeZero M] :
    M ≤ (prefixResidues A M).card^2 + basis.toFinset.card := by
  classical
  let missing := (univ : Finset (ZMod M)).filter (fun r => r.val ∈ basis.toFinset)
  have holes : missing.card ≤ basis.toFinset.card := by
    apply card_le_card_of_injOn (fun r : ZMod M => r.val)
    · exact fun r hr => (mem_filter.mp hr).2
    · exact fun _ _ _ _ eq => ZMod.val_injective M eq
  have point (r : ZMod M) :
      1 ≤ sumCount (prefixResidues A M) r + if r.val ∈ basis.toFinset then 1 else 0 := by
    split_ifs with h
    · omega
    · rw [add_zero]
      have hr : r.val ∈ A+A := by simpa using h
      obtain ⟨x,hx,y,hy,eq⟩ := hr
      exact prefix_cover_at A M r ⟨x,hx,y,hy,eq⟩
  have total := sum_le_sum (s := univ) (fun r _ => point r)
  rw [sum_add_distrib, sum_counts] at total
  have count : (∑ r : ZMod M, if r.val ∈ basis.toFinset then 1 else 0) = missing.card := by
    exact (card_filter _ _).symm
  rw [count] at total
  exact (by simpa using total : M ≤ (prefixResidues A M).card^2+missing.card).trans
    (Nat.add_le_add_left holes _)

/-- For counts on the naturals global unboundedness implies the official limsup. -/
theorem limsup_of_unbounded (A : Set ℕ) (unbounded : ∀ g, ∃ n, g < sumRep A n) :
    limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop = ⊤ := by
  apply ENat.eq_top_iff_forall_ge.mpr
  intro m
  refine le_limsup_of_frequently_le ?_ ⟨⊤, Eventually.of_forall (fun _ => le_top)⟩
  rw [frequently_atTop]
  intro k
  obtain ⟨n, hn⟩ := unbounded (m+∑ i ∈ range k, sumRep A i)
  refine ⟨n, ?_, ?_⟩
  · by_contra! small
    have l := single_le_sum (f := sumRep A) (fun i _ => Nat.zero_le _) (mem_range.mpr small)
    omega
  · exact_mod_cast (show m ≤ sumRep A n by omega)

/-- Erdős 28 holds for every asymptotic basis that occupies at most a fixed
multiple of the square root of the modulus for arbitrarily large moduli. -/
theorem erdos28_of_sparse_moduli (A : Set ℕ) (basis : (A+A)ᶜ.Finite)
    (C : ℕ) (sparse : ∀ b, ∃ q ≥ b, (occupied A q)^2 ≤ C*q) :
    limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop = ⊤ := by
  classical
  let F := insert 0 basis.toFinset
  let B : Set ℕ := (F : Set ℕ) ∪ A
  have cover (n : ℕ) : ∃ a ∈ B, ∃ b ∈ B, a+b=n := by
    by_cases hn : n ∈ A+A
    · obtain ⟨a,ha,b,hb,e⟩ := hn
      exact ⟨a,Or.inr ha,b,Or.inr hb,e⟩
    · exact ⟨0,Or.inl (by simp [F]),n,Or.inl (by simp [F,hn]),Nat.zero_add n⟩
  have unbounded (g : ℕ) : ∃ n, g < sumRep A n := by
    by_contra! cap
    have capB (n : ℕ) : sumRep B n ≤ g+2*F.card :=
      (finite_edit_bound A F n).trans (Nat.add_le_add_right (cap n) _)
    obtain ⟨b, many⟩ := occupied_eventually_large B cover _ capB (4*(C+1))
    obtain ⟨q, hq, rare⟩ := sparse (max b (F.card^2))
    have low : b ≤ q := (le_max_left ..).trans hq
    have fsq : F.card^2 ≤ (C+1)*q :=
      ((le_max_right ..).trans hq).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos C))
    have asq := rare.trans (Nat.mul_le_mul_right q (show C ≤ C+1 by omega))
    have bsq := (Nat.pow_le_pow_left (occupied_union A F q) 2).trans (square_sum_bound fsq asq)
    have big := many q low
    change 4*(C+1)*q < (occupied ((F : Set ℕ)∪A) q)^2 at big
    rw [Nat.mul_assoc] at big
    exact big.not_ge bsq
  exact limsup_of_unbounded A unbounded

end Astra.Erdos28.ModularLifts
