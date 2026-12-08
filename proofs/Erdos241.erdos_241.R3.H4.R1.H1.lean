import OMAReductions.R_Erdos241_erdos_241_R3_H4_R1

/-!
The four-tuple energy of a B₃ set, partitioned by difference stratum.
The triple-multiset cancellation is the same as the off-set signed
triple bound in our earlier proof of R3.H3 (PR #216219).
The three energy strata are those of @jsk1004ha’s merged reduction.
-/

namespace Erdos241Energy
open Finset
open scoped BigOperators

abbrev Q := ℕ × ℕ × ℕ × ℕ

def BThree (B : Finset ℕ) : Prop :=
  ∀ a b c x y z : ℕ, a ∈ B → b ∈ B → c ∈ B → x ∈ B → y ∈ B → z ∈ B →
    a ≤ b → b ≤ c → x ≤ y → y ≤ z → a+b+c=x+y+z → a=x ∧ b=y ∧ c=z

theorem multiset_three {B : Finset ℕ} (hB : BThree B)
    {s t : Multiset ℕ} (hs : s.card = 3) (ht : t.card = 3)
    (hsm : ∀ x ∈ s, x ∈ B) (htm : ∀ x ∈ t, x ∈ B) (h : s.sum = t.sum) : s=t := by
  obtain ⟨a,b,c,es⟩ := List.length_eq_three.mp ((Multiset.length_sort (s := s) (· ≤ ·)).trans hs)
  obtain ⟨x,y,z,et⟩ := List.length_eq_three.mp ((Multiset.length_sort (s := t) (· ≤ ·)).trans ht)
  have ss : ([a,b,c] : Multiset ℕ) = s := by rw [← es, Multiset.sort_eq]
  have tt : ([x,y,z] : Multiset ℕ) = t := by rw [← et, Multiset.sort_eq]
  have ha : a ∈ B := hsm _ (ss ▸ by simp)
  have hb : b ∈ B := hsm _ (ss ▸ by simp)
  have hc : c ∈ B := hsm _ (ss ▸ by simp)
  have hx : x ∈ B := htm _ (tt ▸ by simp)
  have hy : y ∈ B := htm _ (tt ▸ by simp)
  have hz : z ∈ B := htm _ (tt ▸ by simp)
  have ps := Multiset.pairwise_sort s (· ≤ ·)
  have pt := Multiset.pairwise_sort t (· ≤ ·)
  rw [es] at ps
  rw [et] at pt
  have hab : a ≤ b := (List.pairwise_cons.mp ps).1 b (by simp)
  have hbc : b ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp ps).2).1 c (by simp)
  have hxy : x ≤ y := (List.pairwise_cons.mp pt).1 y (by simp)
  have hyz : y ≤ z := (List.pairwise_cons.mp (List.pairwise_cons.mp pt).2).1 z (by simp)
  have he : a+b+c = x+y+z := by
    simpa [←ss, ←tt, Multiset.sum_coe, Nat.add_assoc] using h
  obtain ⟨rfl,rfl,rfl⟩ := hB _ _ _ _ _ _ ha hb hc hx hy hz hab hbc hxy hyz he
  exact ss.symm.trans tt

theorem triple {B : Finset ℕ} (hB : BThree B)
    {a b c x y z : ℕ} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) (he : a+b+c=x+y+z) :
    a ::ₘ b ::ₘ c ::ₘ 0 = x ::ₘ y ::ₘ z ::ₘ 0 := by
  apply multiset_three hB (by simp) (by simp)
  · intro j hj
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hj
    rcases hj with rfl | rfl | rfl <;> assumption
  · intro j hj
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hj
    rcases hj with rfl | rfl | rfl <;> assumption
  · simpa [Nat.add_assoc] using he

theorem pair {B : Finset ℕ} (hB : BThree B)
    {a b x y : ℕ} (ha : a ∈ B) (hb : b ∈ B) (hx : x ∈ B) (hy : y ∈ B)
    (h : a+b=x+y) : (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
  have h3 := triple hB ha ha hb ha hx hy (by omega)
  have h2 := (Multiset.cons_inj_right a).mp h3
  have m : x ∈ a ::ₘ b ::ₘ (0 : Multiset ℕ) := h2.symm ▸ Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at m
  omega

def value (q : Q) : ℤ := (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2

def tuples (B : Finset ℕ) (t : ℤ) : Finset Q :=
  (B ×ˢ B ×ˢ B ×ˢ B).filter (fun q => value q = t)

def row (B : Finset ℕ) (t : ℤ) (a : ℕ) : Finset Q :=
  (tuples B t).filter fun q => q.1 = a

def diffs (B : Finset ℕ) : Finset ℤ :=
  (B.image Nat.cast ×ˢ B.image Nat.cast).image fun p => p.1-p.2

theorem mem_tuples {B : Finset ℕ} {t : ℤ} {a b c d : ℕ} :
    (a,b,c,d) ∈ tuples B t ↔ a ∈ B ∧ b ∈ B ∧ c ∈ B ∧ d ∈ B ∧
      (a:ℤ)+b-c-d=t := by
  rw [tuples,Finset.mem_filter]
  simp only [mem_product, value, and_assoc]

theorem mem_row {B : Finset ℕ} {t : ℤ} {a b c d x : ℕ} :
    (a,b,c,d) ∈ row B t x ↔ a ∈ B ∧ b ∈ B ∧ c ∈ B ∧ d ∈ B ∧
      (a:ℤ)+b-c-d=t ∧ a=x := by
  rw [row, mem_filter, mem_tuples]
  simp only [and_assoc]

theorem mem_diffs {B : Finset ℕ} {t : ℤ} :
    t ∈ diffs B ↔ ∃ a ∈ B, ∃ b ∈ B, (a:ℤ)-b=t := by
  simp only [diffs, mem_image, Prod.exists, mem_product]
  constructor
  · rintro ⟨_,_,⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩,rfl⟩
    exact ⟨a,ha,b,hb,rfl⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨a,b,⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩,rfl⟩

theorem flip_diff {B : Finset ℕ} {t : ℤ} (h : t ∉ diffs B) : -t ∉ diffs B := by
  intro e
  obtain ⟨a,ha,b,hb,h'⟩ := mem_diffs.mp e
  exact h (mem_diffs.mpr ⟨b,hb,a,ha,by omega⟩)

theorem swap_tail {B : Finset ℕ} {t : ℤ} {a b c d : ℕ}
    (h : (a,b,c,d) ∈ row B t a) : (a,b,d,c) ∈ row B t a := by
  obtain ⟨ha,hb,hc,hd,he,_⟩ := mem_row.mp h
  exact mem_row.mpr ⟨ha,hb,hd,hc,by omega,rfl⟩

theorem row_small_shape {B : Finset ℕ} (hB : BThree B) {t : ℤ}
    (ht : t ∉ diffs B) {a b c d : ℕ} (h : (a,b,c,d) ∈ row B t a) :
    row B t a ⊆ {(a,b,c,d),(a,b,d,c)} := by
  obtain ⟨ha,hb,hc,hd,he,_⟩ := mem_row.mp h
  rintro ⟨a',b',c',d'⟩ hx
  obtain ⟨ha',hb',hc',hd',he',ea⟩ := mem_row.mp hx
  subst a'
  have tr := triple hB hb' hc hd hb hc' hd' (by omega)
  have m : b' ∈ b ::ₘ c' ::ₘ d' ::ₘ (0 : Multiset ℕ) :=
    tr ▸ Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at m
  have ee : b'=b := by
    rcases m with e | e | e
    · exact e
    · exact (ht (mem_diffs.mpr ⟨a,ha,d',hd',by omega⟩)).elim
    · exact (ht (mem_diffs.mpr ⟨a,ha,c',hc',by omega⟩)).elim
  subst b'
  rcases pair hB hc hd hc' hd' (by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

theorem row_small {B : Finset ℕ} (hB : BThree B) {t : ℤ} (ht : t ∉ diffs B) (a : ℕ) :
    (row B t a).card ≤ 2 := by
  by_cases hn : (row B t a).Nonempty
  · obtain ⟨⟨x,b,c,d⟩,hm⟩ := hn
    have e : x=a := (mem_row.mp hm).2.2.2.2.2
    subst x
    exact (card_le_card (row_small_shape hB ht hm)).trans ((card_insert_le _ _).trans (by simp))
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

theorem row_eq_one_iff {B : Finset ℕ} (hB : BThree B) {t : ℤ} (ht : t ∉ diffs B)
    {a b c d : ℕ} (h : (a,b,c,d) ∈ row B t a) : (row B t a).card=1 ↔ c=d := by
  constructor
  · intro hh
    obtain ⟨q,hq⟩ := Finset.card_eq_one.mp hh
    have h1 : (a,b,c,d)=q := by simpa [hq] using h
    have h2 : (a,b,d,c)=q := by simpa [hq] using swap_tail h
    exact congrArg (fun w : Q => w.2.2.1) (h1.trans h2.symm)
  · rintro rfl
    have e : row B t a = {(a,b,c,c)} := by
      apply le_antisymm
      · simpa using row_small_shape hB ht h
      · simpa using h
    simp [e]

def leftSwap : Q ↪ Q where
  toFun := fun q => (q.2.1,q.1,q.2.2.1,q.2.2.2)
  inj' := by
    rintro ⟨a,b,c,d⟩ ⟨x,y,z,w⟩ h
    simp at h ⊢
    tauto

def sideSwap : Q ↪ Q where
  toFun := fun q => (q.2.2.1,q.2.2.2,q.1,q.2.1)
  inj' := by
    rintro ⟨a,b,c,d⟩ ⟨x,y,z,w⟩ h
    simp at h ⊢
    tauto

theorem map_left (B : Finset ℕ) (t : ℤ) : (tuples B t).map leftSwap = tuples B t := by
  ext ⟨a,b,c,d⟩
  constructor
  · rintro hm
    obtain ⟨⟨x,y,z,w⟩,h,e⟩ := mem_map.mp hm
    change (y,x,z,w)=(a,b,c,d) at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl,rfl⟩ := e
    obtain ⟨ha,hb,hc,hd,he⟩ := mem_tuples.mp h
    exact mem_tuples.mpr ⟨hb,ha,hc,hd,by omega⟩
  · rintro hm
    obtain ⟨ha,hb,hc,hd,he⟩ := mem_tuples.mp hm
    exact mem_map.mpr ⟨(b,a,c,d),mem_tuples.mpr ⟨hb,ha,hc,hd,by omega⟩,rfl⟩

theorem map_side (B : Finset ℕ) (t : ℤ) : (tuples B t).map sideSwap = tuples B (-t) := by
  ext ⟨a,b,c,d⟩
  constructor
  · rintro hm
    obtain ⟨⟨x,y,z,w⟩,h,e⟩ := mem_map.mp hm
    change (z,w,x,y)=(a,b,c,d) at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl,rfl⟩ := e
    obtain ⟨ha,hb,hc,hd,he⟩ := mem_tuples.mp h
    exact mem_tuples.mpr ⟨hc,hd,ha,hb,by omega⟩
  · rintro hm
    obtain ⟨ha,hb,hc,hd,he⟩ := mem_tuples.mp hm
    exact mem_map.mpr ⟨(c,d,a,b),mem_tuples.mpr ⟨hc,hd,ha,hb,by omega⟩,rfl⟩

theorem row_count (B : Finset ℕ) (t : ℤ) :
    (tuples B t).card = ∑ a ∈ B, (row B t a).card := by
  apply Finset.card_eq_sum_card_fiberwise
  rintro ⟨a,b,c,d⟩ h
  exact (mem_tuples.mp h).1

def moment (B : Finset ℕ) (t : ℤ) : ℤ := ∑ q ∈ tuples B t, (q.1 : ℤ)

theorem moment_rows (B : Finset ℕ) (t : ℤ) :
    moment B t = ∑ a ∈ B, ((row B t a).card : ℤ) * a := by
  unfold moment
  rw [← Finset.sum_fiberwise_of_maps_to (s := tuples B t) (t := B) (g := fun q : Q => q.1)
    (by rintro ⟨a,b,c,d⟩ h; exact (mem_tuples.mp h).1) (fun q => (q.1 : ℤ))]
  apply Finset.sum_congr rfl
  intro a ha
  change (∑ q ∈ row B t a, (q.1 : ℤ)) = _
  rw [Finset.sum_congr rfl (fun q h => show (q.1 : ℤ) = a from by
    exact_mod_cast (Finset.mem_filter.mp h).2)]
  simp

theorem moment_identity (B : Finset ℕ) (t : ℤ) :
    t * ((tuples B t).card : ℤ) = 2*(moment B t - moment B (-t)) := by
  have s1 : (∑ q ∈ tuples B t,(q.2.1 : ℤ)) = moment B t := by
    calc
      _ = ∑ q ∈ (tuples B t).map leftSwap, (q.1 : ℤ) := by
        rw [sum_map]
        rfl
      _ = _ := by rw [map_left B t]; rfl
  have s2 : (∑ q ∈ tuples B t,(q.2.2.1 : ℤ)) = moment B (-t) := by
    rw [moment, ← map_side B t, sum_map]
    rfl
  have s3 : (∑ q ∈ tuples B t,(q.2.2.2 : ℤ)) = moment B (-t) := by
    rw [moment, ← map_left B (-t), sum_map, ← map_side B t, sum_map]
    rfl
  have he : (∑ q ∈ tuples B t, value q) = t*((tuples B t).card : ℤ) := by
    calc
      _ = ∑ q ∈ tuples B t, t := Finset.sum_congr rfl (fun q h => (Finset.mem_filter.mp h).2)
      _ = _ := by simp [mul_comm]
  unfold value at he
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,s1,s2,s3] at he
  change moment B t + moment B t - moment B (-t) - moment B (-t) = _ at he
  linarith

end Erdos241Energy

namespace Erdos241Energy
open Finset
open scoped BigOperators

def defect (B : Finset ℕ) (t : ℤ) (a : ℕ) : ℕ := 2 - (row B t a).card

theorem mass_defect {B : Finset ℕ} (hB : BThree B) {t : ℤ} (ht : t ∉ diffs B) :
    (tuples B t).card + (∑ a ∈ B, defect B t a) = 2*B.card := by
  rw [row_count, ← sum_add_distrib]
  calc
    _ = ∑ a ∈ B, (2:ℕ) := Finset.sum_congr rfl fun a _ => by
      have ha := row_small hB ht a
      unfold defect
      omega
    _ = _ := by simp [mul_comm]

def weightedDefect (B : Finset ℕ) (t : ℤ) : ℤ := ∑ a ∈ B, (defect B t a : ℤ)*a

theorem moment_defect {B : Finset ℕ} (hB : BThree B) {t : ℤ} (ht : t ∉ diffs B) :
    moment B t + weightedDefect B t = 2 * ∑ a ∈ B, (a : ℤ) := by
  rw [moment_rows,weightedDefect, ← sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have x : (row B t a).card + defect B t a = 2 := by
    have := row_small hB ht a
    unfold defect
    omega
  have y : ((row B t a).card : ℤ) + (defect B t a : ℤ) = 2 := by exact_mod_cast x
  rw [← add_mul, y]

theorem term_le_sum {B : Finset ℕ} {a : ℕ} (ha : a ∈ B) (f : ℕ → ℕ) :
    f a ≤ ∑ x ∈ B, f x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha

theorem one_defect {B : Finset ℕ} {t : ℤ} (h : ∑ a ∈ B, defect B t a = 1) :
    ∃ a ∈ B, defect B t a = 1 ∧ ∀ x ∈ B, x ≠ a → defect B t x = 0 := by
  have e : ∃ a ∈ B, 0 < defect B t a := by
    by_contra! h0
    have z : ∑ a ∈ B, defect B t a = 0 :=
      Finset.sum_eq_zero fun a ha => Nat.eq_zero_of_le_zero (h0 a ha)
    omega
  obtain ⟨a,ha,da⟩ := e
  have hsplit := sum_erase_add (s := B) (f := defect B t) ha
  have d1 : defect B t a = 1 := by have := term_le_sum ha (defect B t); omega
  refine ⟨a,ha,d1,fun x hx n => ?_⟩
  have le := term_le_sum (mem_erase.mpr ⟨n,hx⟩) (defect B t)
  omega

theorem weighted_zero {B : Finset ℕ} {t : ℤ} (h : ∑ a ∈ B, defect B t a = 0) :
    weightedDefect B t = 0 := by
  apply Finset.sum_eq_zero
  intro a ha
  have d : defect B t a = 0 := by have := term_le_sum ha (defect B t); omega
  simp [d]

theorem weighted_one {B : Finset ℕ} {t : ℤ} {a : ℕ} (ha : a ∈ B)
    (h1 : defect B t a = 1) (hz : ∀ x ∈ B, x ≠ a → defect B t x = 0) :
    weightedDefect B t = a := by
  unfold weightedDefect
  rw [← sum_erase_add (s := B) (f := fun x => (defect B t x : ℤ)*x) ha]
  have z : ∑ x ∈ B.erase a, (defect B t x : ℤ)*x = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    obtain ⟨hne,hm⟩ := mem_erase.mp hx
    simp [hz x hm hne]
  simp [z,h1]

theorem small_energy {B : Finset ℕ} (hB : BThree B) {t : ℤ} (ht0 : t ≠ 0)
    (ht : t ∉ diffs B) : (tuples B t).card ≤ 2*B.card-2 := by
  by_contra! hlarge
  have hpos : 0 < (tuples B t).card := by omega
  have hposZ : (0:ℤ) < (tuples B t).card := by exact_mod_cast hpos
  have htc := flip_diff ht
  have cards : (tuples B (-t)).card = (tuples B t).card := by
    rw [← map_side B t,card_map]
  have m1 := mass_defect hB ht
  have m2 := mass_defect hB htc
  have μ1 := moment_defect hB ht
  have μ2 := moment_defect hB htc
  have moment := moment_identity B t
  have eqd : ∑ a ∈ B, defect B t a = ∑ a ∈ B, defect B (-t) a := by omega
  -- Complete rows on both sides force zero total difference. With one
  -- missing slot on each side, the two repeated coordinates force the
  -- moment deficit to have the opposite sign from the actual difference.
  rcases (show (∑ a ∈ B, defect B t a) = 0 ∨ (∑ a ∈ B, defect B t a) = 1 by omega) with z | z
  · have zz1 := weighted_zero z
    have zz2 := weighted_zero (eqd.symm.trans z)
    have hzero : t * ((tuples B t).card : ℤ) = 0 := by linarith
    exact (mul_eq_zero.mp hzero).elim ht0 (ne_of_gt hposZ)
  · obtain ⟨a,ha,df,other⟩ := one_defect z
    obtain ⟨u,hu,du,ou⟩ := one_defect (eqd.symm.trans z)
    have one : (row B t a).card=1 := by unfold defect at df; omega
    obtain ⟨⟨x,b,c,d⟩,hm⟩ := card_pos.mp (by omega : 0 < (row B t a).card)
    obtain ⟨_,hb,hc,hd,he,ex⟩ := mem_row.mp hm
    subst x
    have cd : c=d := (row_eq_one_iff hB ht hm).mp one
    subst d
    have hm' : (b,a,c,c) ∈ row B t b := mem_row.mpr ⟨hb,ha,hc,hc,by omega,rfl⟩
    have db : defect B t b = 1 := by
      have h := (row_eq_one_iff hB ht hm').mpr rfl
      simp [defect,h]
    have eqb : b=a := by
      by_contra n
      have zz := other b hb n
      omega
    subst b
    have hflip : (c,c,a,a) ∈ row B (-t) c := mem_row.mpr ⟨hc,hc,ha,ha,by omega,rfl⟩
    have db' : defect B (-t) c = 1 := by
      have h := (row_eq_one_iff hB htc hflip).mpr rfl
      simp [defect,h]
    have equ : c=u := by
      by_contra n
      have zz := ou c hc n
      omega
    subst u
    have m1 := weighted_one ha df other
    have m2 := weighted_one hc du ou
    have e : t = 2*((a:ℤ)-c) := by omega
    have zero : t*(((tuples B t).card : ℤ)+1)=0 := by rw [mul_add,mul_one]; linarith
    exact (mul_eq_zero.mp zero).elim ht0 (by omega)

theorem row_diff_other {B : Finset ℕ} (hB : BThree B) {x y : ℕ} (hx : x ∈ B) (hy : y ∈ B)
    (hne : x ≠ y) {a : ℕ} (hax : a ≠ x) :
    row B ((x:ℤ)-y) a ⊆ {(a,x,a,y),(a,x,y,a)} := by
  rintro ⟨a',b,c,d⟩ hm
  obtain ⟨ha,hb,hc,hd,e,ea'⟩ := mem_row.mp hm
  subst a'
  have tr := triple hB hx hc hd ha hb hy (by omega)
  have xmem : x ∈ a ::ₘ b ::ₘ y ::ₘ (0 : Multiset ℕ) :=
    tr ▸ Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false] at xmem
  have eb : b=x := by omega
  subst b
  rcases pair hB ha hy hc hd (by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

theorem row_diff_main {B : Finset ℕ} (hB : BThree B) {x y : ℕ} (hy : y ∈ B) :
    (row B ((x:ℤ)-y) x).card ≤ 2*B.card-1 := by
  let A := B.image (fun b => ((x,b,b,y) : Q))
  let C := (B.erase y).image (fun b => ((x,b,y,b) : Q))
  have sub : row B ((x:ℤ)-y) x ⊆ A ∪ C := by
    rintro ⟨a,b,c,d⟩ h
    obtain ⟨_,hb,hc,hd,he,ea⟩ := mem_row.mp h
    subst a
    rcases pair hB hb hy hc hd (by omega) with ⟨ec,ed⟩ | ⟨ec,ed⟩
    · subst c; subst d
      exact mem_union.mpr (Or.inl (mem_image.mpr ⟨_,hb,rfl⟩))
    · subst c; subst d
      by_cases eq : b=y
      · subst b
        exact mem_union.mpr (Or.inl (mem_image.mpr ⟨_,hb,rfl⟩))
      · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨b,mem_erase.mpr ⟨eq,hb⟩,rfl⟩))
  have hs := card_le_card sub
  have hu := card_union_le A C
  have hA : A.card ≤ B.card := card_image_le
  have hC : C.card ≤ (B.erase y).card := card_image_le
  rw [card_erase_of_mem hy] at hC
  have hpos := card_pos.mpr ⟨y,hy⟩
  omega

theorem diff_energy {B : Finset ℕ} (hB : BThree B) {t : ℤ} (ht0 : t ≠ 0)
    (ht : t ∈ diffs B) : (tuples B t).card ≤ 4*B.card-4 := by
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_diffs.mp ht
  have nxy : x ≠ y := by
    intro e
    subst x
    exact ht0 (sub_self _)
  -- The exceptional rows at x and y contribute at most (2 |B| - 1) and 1.
  let R := row B ((x:ℤ)-y)
  have hxcap : (R x).card ≤ 2*B.card-1 := row_diff_main (x := x) hB hy
  have hycap : (R y).card ≤ 1 := by
    have s := card_le_card (row_diff_other hB hx hy nxy nxy.symm)
    simpa [R] using s
  have hy' : y ∈ B.erase x := mem_erase.mpr ⟨nxy.symm,hy⟩
  let C := (B.erase x).erase y
  have bound : ∑ a ∈ C, (R a).card ≤ 2*C.card := by
    rw [mul_comm,← Nat.nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro a ha
    have ne : a ≠ x := (mem_erase.mp (mem_erase.mp ha).2).1
    exact (card_le_card (row_diff_other hB hx hy nxy ne)).trans
      ((card_insert_le _ _).trans (by simp))
  have r1 := sum_erase_add (s := B) (f := fun a => (R a).card) hx
  have r2 := sum_erase_add (s := B.erase x) (f := fun a => (R a).card) hy'
  change (∑ a ∈ C, (R a).card) + (R y).card = _ at r2
  have hc : C.card = B.card-1-1 := by
    change ((B.erase x).erase y).card = _
    rw [card_erase_of_mem hy',card_erase_of_mem hx]
  have nn : 2 ≤ B.card := by
    have pos := card_pos.mpr ⟨y,hy'⟩
    rw [card_erase_of_mem hx] at pos
    omega
  rw [row_count]
  change ∑ a ∈ B, (R a).card ≤ _
  omega

def parallel : (ℕ×ℕ) ↪ Q where
  toFun := fun (a,b) => (a,b,a,b)
  inj' := by rintro ⟨a,b⟩ ⟨c,d⟩ h; simp only [Prod.mk.injEq] at h ⊢; tauto

def crossed : (ℕ×ℕ) ↪ Q where
  toFun := fun (a,b) => (a,b,b,a)
  inj' := by rintro ⟨a,b⟩ ⟨c,d⟩ h; simp only [Prod.mk.injEq] at h ⊢; tauto

theorem zero_energy {B : Finset ℕ} (hB : BThree B) :
    (tuples B 0).card = 2*B.card^2-B.card := by
  let A := (B ×ˢ B).map parallel
  let C := B.offDiag.map crossed
  have parts : tuples B 0 = A ∪ C := by
    ext ⟨a,b,c,d⟩
    constructor
    · intro h
      obtain ⟨ha,hb,hc,hd,he⟩ := mem_tuples.mp h
      rcases pair hB ha hb hc hd (by omega) with ⟨ec,ed⟩ | ⟨ec,ed⟩
      · subst c; subst d
        exact mem_union.mpr (Or.inl (mem_map.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩))
      · subst c; subst d
        by_cases e : a=b
        · subst b
          exact mem_union.mpr (Or.inl (mem_map.mpr ⟨(a,a),mem_product.mpr ⟨ha,ha⟩,rfl⟩))
        · exact mem_union.mpr (Or.inr (mem_map.mpr ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,e⟩,rfl⟩))
    · intro h
      rcases mem_union.mp h with h | h
      · obtain ⟨⟨x,y⟩,hm,e⟩ := mem_map.mp h
        obtain ⟨hx,hy⟩ := mem_product.mp hm
        rw [← e]
        exact mem_tuples.mpr ⟨hx,hy,hx,hy,by omega⟩
      · obtain ⟨⟨x,y⟩,hm,e⟩ := mem_map.mp h
        obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hm
        rw [← e]
        exact mem_tuples.mpr ⟨hx,hy,hy,hx,by omega⟩
  have dj : Disjoint A C := by
    apply Finset.disjoint_left.mpr
    intro q hA hC
    obtain ⟨⟨a,b⟩,_,e⟩ := mem_map.mp hA
    obtain ⟨⟨x,y⟩,hm,f⟩ := mem_map.mp hC
    have z : (a,b,a,b) = (x,y,y,x) := e.trans f.symm
    simp only [Prod.mk.injEq] at z
    exact (mem_offDiag.mp hm).2.2 (by omega)
  rw [parts, card_union_of_disjoint dj]
  change ((B ×ˢ B).map parallel).card + (B.offDiag.map crossed).card = _
  rw [card_map,card_map,card_product,Finset.offDiag_card]
  have le : B.card ≤ B.card * B.card := by
    by_cases h : B.card = 0
    · simp [h]
    · exact Nat.le_mul_of_pos_right _ (by omega)
  rw [pow_two]
  omega

theorem result : OMA.R_Erdos241_erdos_241_R3_H4_R1.H1 := by
  intro B hB
  have strong : BThree B := hB
  refine ⟨zero_energy strong,?_⟩
  intro S hs
  change (∑ t ∈ S, (tuples B t).card) ≤
    (4*B.card-4)*(S ∩ diffs B).card + (2*B.card-2)*(S \ diffs B).card
  have cut := Finset.sum_filter_add_sum_filter_not S (fun t => t ∈ diffs B)
    (fun t => (tuples B t).card)
  have hi : S.filter (fun t => t ∈ diffs B) = S ∩ diffs B := by ext t; simp
  have hd : S.filter (fun t => t ∉ diffs B) = S \ diffs B := by ext t; simp
  rw [hi,hd] at cut
  rw [← cut]
  refine add_le_add ?_ ?_
  · rw [mul_comm,← Nat.nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro t ht
    obtain ⟨hm,h⟩ := mem_inter.mp ht
    exact diff_energy strong (fun eq => hs (eq ▸ hm)) h
  · rw [mul_comm,← Nat.nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro t ht
    obtain ⟨hm,h⟩ := mem_sdiff.mp ht
    exact small_energy strong (fun eq => hs (eq ▸ hm)) h

end Erdos241Energy

theorem OMA.solution : OMA.R_Erdos241_erdos_241_R3_H4_R1.H1 := Erdos241Energy.result
