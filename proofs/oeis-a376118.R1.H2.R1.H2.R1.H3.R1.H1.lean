import OMAReductions.R_oeis_a376118_R1_H2_R1_H2_R1_H3_R1

/-! Each finite row is certified by modular arithmetic, not just a probable-prime test.
The packet machinery is adapted from the length-17 certificates merged in #180803.
-/

namespace CryptPrime

/-- Repeated squaring with a fixed recursion depth. The separate exponent bound is verified. -/
def powerMod (n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % n
  | t+1, a, e =>
    if e = 0 then 1 % n else
    let b := powerMod n t (a*a % n) (e/2)
    if e % 2 = 0 then b else (a*b)%n

theorem powerMod_spec (n t a e : Nat) (h : e < 2^t) :
    ((powerMod n t a e : Nat) : ZMod n) = (a : ZMod n)^e := by
  induction t generalizing a e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [powerMod, he, ZMod.natCast_mod]
  | succ t ih =>
    by_cases he : e = 0
    · simp [powerMod, he, ZMod.natCast_mod]
    rw [powerMod, if_neg he]
    have hd : e/2 < 2^t := by rw [pow_succ] at h; omega
    have ih' := ih (a*a%n) (e/2) hd
    rw [ZMod.natCast_mod, Nat.cast_mul, ← sq (a : ZMod n), ← pow_mul] at ih'
    split
    next even =>
      rw [ih', show 2*(e/2)=e by omega]
    next odd =>
      rw [ZMod.natCast_mod, Nat.cast_mul, ih', ← pow_succ',
        show 2*(e/2)+1=e by omega]

def residue (n a e : Nat) := powerMod n 80 a e % n

theorem residue_spec {n a e : Nat} (he : e < 2^80) :
    residue n a e = ((a : ZMod n)^e).val := by
  rw [← powerMod_spec n 80 a e he, ZMod.val_natCast]
  rfl

end CryptPrime

namespace CryptPrime
open OMA.S_oeis_a376118

def assignments : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (assignments k).flatMap fun t => (List.range 10).map fun a => a :: t

theorem in_assignments (ds : List Nat) (h : ∀ d ∈ ds, d < 10) : ds ∈ assignments ds.length := by
  induction ds with
  | nil => simp [assignments]
  | cons a t ih =>
    exact List.mem_flatMap.mpr ⟨t, ih (fun v hv => h v (by simp [hv])),
      List.mem_map.mpr ⟨a, List.mem_range.mpr (h a (by simp)), rfl⟩⟩

def value (key ds : List Nat) := Nat.ofDigits 10 (key.map (fun j => ds.getD j 0))

def choices (key : List Nat) (k : Nat) := ((assignments k).filter
    (fun ds => decide ds.Nodup)).map (value key)

def digit (p i : Nat) := (Nat.digits 10 p).getD i 0

theorem getD_is_get (xs : List Nat) (i : Nat) (h : i < xs.length) :
    xs.getD i 0 = xs[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem digit_lt (p i : Nat) (h : i < (Nat.digits 10 p).length) : digit p i < 10 := by
  rw [digit, getD_is_get _ _ h]
  exact Nat.digits_lt_base (by decide) (List.getElem_mem h)

structure Models (p : Nat) (key reps : List Nat) : Prop where
  len : key.length = (Nat.digits 10 p).length
  reps_ok : ∀ j : Fin reps.length, reps[j.val] < key.length
  keys_ok : ∀ i : Fin key.length, key[i.val] < reps.length
  labels : ∀ i : Fin key.length, digit p i.val = digit p (reps.getD (key[i.val]) 0)
  distinct : (reps.map (digit p)).Nodup

instance (p : Nat) (key reps : List Nat) : Decidable (Models p key reps) :=
  decidable_of_iff' (key.length = (Nat.digits 10 p).length ∧
    (∀ j : Fin reps.length, reps[j.val] < key.length) ∧
    (∀ i : Fin key.length, key[i.val] < reps.length) ∧
    (∀ i : Fin key.length, digit p i.val = digit p (reps.getD (key[i.val]) 0)) ∧
    (reps.map (digit p)).Nodup) ⟨fun h => ⟨h.len, h.reps_ok, h.keys_ok, h.labels, h.distinct⟩,
    fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩⟩

theorem covers {p q : Nat} {key reps : List Nat} (m : Models p key reps) (same : SamePattern p q) :
    q ∈ choices key reps.length := by
  let ds := reps.map (digit q)
  have lq := m.len.trans same.1
  have digit_eq (i j : Nat) (hi : i < key.length) (hj : j < key.length) :
      digit p i = digit p j ↔ digit q i = digit q j :=
    same.2 i j (m.len ▸ hi) (m.len ▸ hj)
  have distinct : ds.Nodup := by
    apply List.nodup_iff_injective_getElem.mpr
    intro i j eq
    have hi : i.val < reps.length := by simpa [ds] using i.isLt
    have hj : j.val < reps.length := by simpa [ds] using j.isLt
    have eq' : digit q (reps[i.val]) = digit q (reps[j.val]) := by simpa [ds] using eq
    have eqp := (digit_eq _ _ (m.reps_ok ⟨_,hi⟩) (m.reps_ok ⟨_,hj⟩)).mpr eq'
    have c := m.distinct.getElem_inj_iff (i := i.val) (j := j.val)
        (hi := by simpa using hi) (hj := by simpa using hj)
    exact Fin.ext (c.mp (by simpa using eqp))
  have all_digits : ∀ d ∈ ds, d < 10 := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hj
    exact digit_lt _ _ (lq ▸ m.reps_ok ⟨i,hi⟩)
  have belongs : ds ∈ assignments reps.length := by simpa [ds] using in_assignments ds all_digits
  apply List.mem_map.mpr
  refine ⟨ds, List.mem_filter.mpr ⟨belongs, by simpa using distinct⟩, ?_⟩
  rw [value, ← Nat.ofDigits_digits 10 q]
  congr 1
  apply List.ext_getElem (by simpa using lq)
  intro i hi hq
  have hx : i < key.length := by simpa using hi
  have hk : key[i] < reps.length := m.keys_ok ⟨i,hx⟩
  have hr : reps[key[i]] < key.length := m.reps_ok ⟨_,hk⟩
  have z := m.labels ⟨i,hx⟩
  rw [getD_is_get reps _ hk] at z
  have w := (digit_eq _ _ hx hr).mp z
  rw [digit, getD_is_get _ _ hq] at w
  simp only [List.getElem_map]
  rw [getD_is_get ds _ (by simpa [ds] using hk)]
  simpa only [ds, List.getElem_map] using w.symm

/-- The threshold discards only numbers shorter than the original digit pattern. -/
def boundedChoices (key : List Nat) (k : Nat) :=
  (choices key k).filter (fun q => decide (10^key.length ≤ 10*q))

def exclusions (p : Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | x::xs, d::ds => (x == p || (1 < d && d < x && x%d == 0)) && exclusions p xs ds
  | _, _ => false

theorem exclusion_sound {p q : Nat} (xs factors : List Nat) (ok : exclusions p xs factors = true)
    (mem : q ∈ xs) (prime : q.Prime) : q = p := by
  induction xs generalizing factors with
  | nil => simp at mem
  | cons x xs ih =>
    cases factors with
    | nil => simp [exclusions] at ok
    | cons d ds =>
      simp only [exclusions, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        decide_eq_true_eq] at ok
      rcases List.mem_cons.mp mem with rfl | ht
      · rcases ok.1 with h | ⟨⟨h1,h2⟩,h3⟩
        · exact h
        · rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega
      · exact ih ds ok.2 ht

theorem term_of_cert {p : Nat} (key reps factors : List Nat) (hp : p.Prime)
    (pal : (Nat.digits 10 p).reverse = Nat.digits 10 p) (m : Models p key reps)
    (check : exclusions p (boundedChoices key reps.length) factors = true) : IsTerm p := by
  refine ⟨hp, pal, fun q hq same => ?_⟩
  apply exclusion_sound _ _ check _ hq
  apply List.mem_filter.mpr
  refine ⟨covers m same, ?_⟩
  simp only [decide_eq_true_eq]
  rw [m.len, same.1]
  exact Nat.base_pow_length_digits_le _ _ (by decide) hq.ne_zero

end CryptPrime

namespace CryptPrime
open OMA.S_oeis_a376118

def signature (w : List Nat) := w.map w.idxOf

def mirror (w : List Nat) := w ++ w.dropLast.reverse

theorem signature_append (w v : List Nat) (h : ∀ d ∈ v, d ∈ w) :
    signature (w++v) = signature w ++ v.map w.idxOf := by
  simp only [signature, List.map_append]
  congr 1
  · apply List.map_congr_left
    exact fun x hx => List.idxOf_append_of_mem hx
  · apply List.map_congr_left
    exact fun x hx => List.idxOf_append_of_mem (h x hx)

theorem sig_snoc (w : List Nat) (d : Nat) :
    signature (w++[d]) = signature w ++ [w.idxOf d] := by
  simp only [signature, List.map_append, List.map_singleton]
  congr 1
  · apply List.map_congr_left
    exact fun x hx => List.idxOf_append_of_mem hx
  · by_cases h : d ∈ w
    · simp [List.idxOf_append,h]
    · simp [List.idxOf_append,h]

theorem sig_mirror (w : List Nat) : signature (mirror w) = mirror (signature w) := by
  unfold mirror
  rw [signature_append _ _ (fun _ h => List.dropLast_subset _ (List.mem_reverse.mp h))]
  simp [signature, List.map_reverse, List.dropLast_eq_take, List.map_take]

/-- The first position of a new symbol is the current length. A reused symbol
has the same first position as one of the preceding symbols. -/
def keysOf : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (keysOf k).flatMap fun t => (t.eraseDups ++ [k]).map fun j => t ++ [j]

theorem sig_covered (w : List Nat) : signature w ∈ keysOf w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [keysOf,signature]
  | append_singleton w d ih =>
    simp only [List.length_append, List.length_singleton, sig_snoc]
    apply List.mem_flatMap.mpr
    refine ⟨signature w,ih,List.mem_map.mpr ⟨w.idxOf d,?_,rfl⟩⟩
    by_cases h : d ∈ w
    · have m : w.idxOf d ∈ signature w := List.mem_map.mpr ⟨d,h,rfl⟩
      simp [m]
    · simp [List.idxOf_eq_length h]

/-- Palindromes are determined by the half-word through the middle digit.
The take/drop argument also appears in @mariebks's PR 172373. -/
theorem rebuild {w : List Nat} {h : Nat} (pal : w.reverse = w) (len : w.length = 2*h+1) :
    mirror (w.take (h+1)) = w := by
  have cut : (w.take (h+1)).dropLast = w.take h := by
    rw [List.dropLast_eq_take, List.length_take, Nat.min_eq_left (by omega), List.take_take]
    simp
  have rev : (w.take h).reverse = w.drop (h+1) := by
    rw [List.reverse_take,pal,len,show 2*h+1-h=h+1 by omega]
  rw [mirror,cut,rev,List.take_append_drop]

theorem odd_key {p h : Nat} (term : IsTerm p) (len : (Nat.digits 10 p).length = 2*h+1) :
    ∃ t ∈ keysOf (h+1), signature (Nat.digits 10 p) = mirror t := by
  let half := (Nat.digits 10 p).take (h+1)
  have size : half.length=h+1 := by simp [half,List.length_take,len]; omega
  refine ⟨signature half,size ▸ sig_covered half,?_⟩
  rw [← sig_mirror,rebuild term.2.1 len]

theorem same_of_sig {p q : Nat} (eq : signature (Nat.digits 10 p) = signature (Nat.digits 10 q)) :
    SamePattern p q := by
  let u := Nat.digits 10 p
  let v := Nat.digits 10 q
  have e : signature u = signature v := eq
  have l : u.length=v.length := by simpa [signature] using congrArg List.length e
  refine ⟨l,?_⟩
  intro i j hi hj
  have labels (k : Nat) (h : k < u.length) :
      u.idxOf (u.getD k 0) = v.idxOf (v.getD k 0) := by
    have vlt : k<v.length := l ▸ h
    have x := congrArg (fun xs : List Nat => xs.getD k 0) e
    change (signature u).getD k 0 = (signature v).getD k 0 at x
    rw [getD_is_get _ _ (show k < (signature u).length by simpa [signature] using h),
        getD_is_get _ _ (show k < (signature v).length by simpa [signature] using vlt)] at x
    simpa only [signature, List.getElem_map, getD_is_get _ _ h, getD_is_get _ _ vlt] using x
  have hu : u.getD i 0 ∈ u := by rw [getD_is_get _ _ hi]; exact List.getElem_mem hi
  have hv : v.getD i 0 ∈ v := by rw [getD_is_get _ _ (l ▸ hi)]; exact List.getElem_mem _
  change u.getD i 0 = u.getD j 0 ↔ v.getD i 0 = v.getD j 0
  rw [← List.idxOf_inj hu,← List.idxOf_inj hv,labels i hi,labels j hj]

end CryptPrime

namespace CryptPrime
open OMA.S_oeis_a376118

def children (k : Nat) (t : List Nat) := (t.eraseDups ++ [k]).map fun j => t++[j]

def extensions : Nat → Nat → List Nat → List (List Nat)
  | _, 0, t => [t]
  | k, d+1, t => (children k t).flatMap (extensions (k+1) d)

theorem extensions_end (k d : Nat) (t : List Nat) :
    (extensions k d t).flatMap (children (k+d)) = extensions k (d+1) t := by
  induction d generalizing k t with
  | zero => simp [extensions]
  | succ d ih =>
    change ((children k t).flatMap (extensions (k+1) d)).flatMap (children (k+(d+1))) =
      (children k t).flatMap (extensions (k+1) (d+1))
    rw [List.flatMap_assoc]
    apply List.flatMap_congr
    intro s _
    rw [show k+(d+1) = (k+1)+d by omega]
    exact ih (k+1) s

theorem decomposeKeys (k r : Nat) : keysOf (k+r) = (keysOf k).flatMap (extensions k r) := by
  induction r with
  | zero => simp [extensions]
  | succ r ih =>
    change (keysOf (k+r)).flatMap (children (k+r)) = _
    rw [ih,List.flatMap_assoc]
    apply List.flatMap_congr
    intro t _
    exact extensions_end k r t

def Captures (keys : List (List Nat)) (hits : List Nat) :=
  ∀ t ∈ keys, ∀ p : Nat, IsTerm p → signature (Nat.digits 10 p) = mirror t → p ∈ hits

theorem fullFromPrefixes {k r h : Nat} {hits : List Nat} (hcount : h+1 = k+r)
    (allKeys : ∀ pre ∈ keysOf k, Captures (extensions k r pre) hits)
    {p : Nat} (hp : IsTerm p) (hl : (Nat.digits 10 p).length=2*h+1) : p ∈ hits := by
  obtain ⟨t,ht,hs⟩ := odd_key hp hl
  rw [hcount,decomposeKeys] at ht
  obtain ⟨pre,hm,he⟩ := List.mem_flatMap.mp ht
  exact allKeys pre hm t he p hp hs

end CryptPrime

namespace CryptPrime

/-- Check the orders for all omitted prime factors, reusing the powers shared by successive checks. -/
def orderChain (n : Nat) : List Nat → Nat → Bool
  | [],b => b%n == 1
  | q::qs,b => residue n b qs.prod != 1 && orderChain n qs (residue n b q)

theorem residue_cast {n a e : Nat} (h : e<2^80) :
    ((residue n a e : Nat) : ZMod n) = (a : ZMod n)^e := by
  rw [residue,ZMod.natCast_mod,powerMod_spec _ _ _ _ h]

theorem orderChain_sound {n : Nat} (pos : 1<n) (qs : List Nat) (b : Nat)
    (factors : ∀ q ∈ qs, 0<q ∧ q<2^80) (size : qs.prod < 2^80) (ok : orderChain n qs b = true) :
    (b : ZMod n)^qs.prod = 1 ∧ ∀ q ∈ qs, (b : ZMod n)^(qs.prod / q) ≠ 1 := by
  let : NeZero n := ⟨by omega⟩
  induction qs generalizing b with
  | nil =>
    have h : b%n=1 := by simpa [orderChain] using ok
    constructor
    · simp only [List.prod_nil,pow_one]
      apply ZMod.val_injective
      rw [ZMod.val_natCast,h,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt pos]
    · simp
  | cons q qs ih =>
    have qok := factors q (by simp)
    have small : qs.prod<2^80 := by
      rw [List.prod_cons] at size
      exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ qok.1) size
    simp only [orderChain,Bool.and_eq_true,bne_iff_ne] at ok
    obtain ⟨full,except⟩ := ih (residue n b q) (fun r hr => factors r (by simp [hr])) small ok.2
    rw [residue_cast qok.2,← pow_mul] at full
    constructor
    · simpa [List.prod_cons] using full
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | htail
      · simp only [List.prod_cons,Nat.mul_div_cancel_left _ qok.1]
        intro bad
        have ev := congrArg ZMod.val bad
        rw [← residue_spec small,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt pos] at ev
        exact ok.1 ev
      · have no := except k htail
        rw [residue_cast qok.2,← pow_mul] at no
        simpa only [List.prod_cons,Nat.mul_div_assoc q (List.dvd_prod htail)] using no

def fusedTest (n a : Nat) (fs : List Nat) :=
  let ds := fs.eraseDups.reverse
  let exp := (n-1)/ds.prod
  decide (1<n ∧ n<2^80) && fs.prod == n-1 &&
  decide (0<ds.prod ∧ ds.prod<2^80 ∧ exp<2^80) && exp*ds.prod == n-1 &&
  ds.all (fun q => decide (0<q ∧ q<2^80)) && orderChain n ds (residue n a exp)

theorem fusedPrime (n a : Nat) (fs : List Nat) (pr : ∀ q ∈ fs, Nat.Prime q)
    (ok : fusedTest n a fs = true) : n.Prime := by
  let ds := fs.eraseDups.reverse
  let e := (n-1)/ds.prod
  change (decide (1<n ∧ n<2^80) && fs.prod == n-1 &&
    decide (0<ds.prod ∧ ds.prod<2^80 ∧ e<2^80) && e*ds.prod == n-1 &&
    ds.all (fun q => decide (0<q ∧ q<2^80)) && orderChain n ds (residue n a e)) = true at ok
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨pos,_⟩,prod⟩,⟨_,sb,eb⟩⟩,product⟩,dsb⟩,chain⟩ := ok
  obtain ⟨all,proper⟩ := orderChain_sound pos ds (residue n a e)
    (fun q h => of_decide_eq_true (List.all_eq_true.mp dsb q h)) sb chain
  rw [residue_cast eb,← pow_mul,product] at all
  apply lucas_primality n (a : ZMod n) all
  intro q hq dv
  have mem := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
    (fun v hv => Nat.prime_iff.mp (pr v hv)) (prod.symm ▸ dv)
  have md : q ∈ ds := by simpa [ds] using mem
  have bad := proper q md
  rw [residue_cast eb,← pow_mul] at bad
  rw [← product,Nat.mul_div_assoc e (List.dvd_prod md)]
  exact bad

end CryptPrime

namespace CryptPrime.Stream

/-- A generator is encoded as its predecessor with an Elias gamma code. -/
def gamma (bits : Nat) : Nat → Nat → Nat × Nat
  | 0, _ => (1,bits)
  | fuel+1, z => if (bits / 2^z) % 2 = 1 then
      (2^z + (bits / 2^(z+1)) % 2^z, bits / 2^(2*z+1))
    else gamma bits fuel (z+1)

/-- Return multiplicity and remaining cofactor. A fixed fuel also handles malformed input. -/
def strip (p : Nat) : Nat → Nat → Nat × Nat
  | 0,n => (0,n)
  | fuel+1,n => if n > 0 && p > 1 && n%p == 0 then
      let (e,r) := strip p fuel (n/p)
      (e+1,r)
    else (0,n)

def peelSmallAux : List Nat → Nat → List Nat → List Nat × Nat
  | [],n,acc => (acc.reverse,n)
  | p::ps,n,acc => if n=1 then (acc.reverse,1) else
    let (e,q) := strip p 80 n
    peelSmallAux ps q (List.replicate e p ++ acc)



def peelBig : Nat → Nat → Nat → List Nat × Nat
  | 0,n,b => (if n=1 then [] else [n],b)
  | fuel+1,n,b =>
    if n ≤ 1 then ([],b) else
    if b%2=0 then ([n],b/2) else
      let radix := 2^((n.log2+2)/2)
      let p := (b/2) % radix
      let (e,r) := strip p 80 n
      let (fs,bits) := peelBig fuel r (b/(2*radix))
      (List.replicate e p ++ fs,bits)

structure Verified (n : Nat) where
  rest : Nat
  prime : n.Prime

structure VerifiedFactors (fs : List Nat) where
  rest : Nat
  primes : ∀ q ∈ fs, Nat.Prime q

def collect (check : (n : Nat) → Nat → Option (Verified n)) :
    (fs : List Nat) → Nat → Option (VerifiedFactors fs)
  | [],b => some ⟨b,by simp⟩
  | x::xs,b => do
    let v ← check x b
    let vs ← collect check xs v.rest
    return ⟨vs.rest, fun q h => (List.mem_cons.mp h).elim (fun he => he ▸ v.prime) (vs.primes q)⟩

/-- Try exactly the potential divisors 2 through the integer square root. -/
def noDivisors (n : Nat) : Nat → Nat → Bool
  | 0,_ => true
  | count+1,d => n%d != 0 && noDivisors n count (d+1)

theorem noDivisors_sound {n d k count : Nat} (ok : noDivisors n count d = true)
    (lo : d ≤ k) (hi : k < d+count) : ¬ k ∣ n := by
  induction count generalizing d with
  | zero => omega
  | succ count ih =>
    simp only [noDivisors,Bool.and_eq_true,bne_iff_ne] at ok
    by_cases eq : k=d
    · subst k
      exact fun h => ok.1 (Nat.mod_eq_zero_of_dvd h)
    · exact ih ok.2 (by omega) (by omega)

def smallPrime (n : Nat) := decide (2 ≤ n) && noDivisors n (n.sqrt-1) 2

theorem smallPrime_sound {n : Nat} (ok : smallPrime n = true) : n.Prime := by
  simp only [smallPrime,Bool.and_eq_true,decide_eq_true_eq] at ok
  apply Nat.prime_def_le_sqrt.mpr
  exact ⟨ok.1,fun k lower upper => noDivisors_sound ok.2 lower (by omega)⟩


abbrev Trial := List (Nat × List Nat)

def groupedPeel : Trial → Nat → List Nat → List Nat × Nat
  | [],n,acc => (acc.reverse,n)
  | (product,ps)::more,n,acc =>
    if n=1 then (acc.reverse,1) else
    if n.gcd product = 1 then groupedPeel more n acc else
    let pair := peelSmallAux ps n []
    groupedPeel more pair.2 (pair.1.reverse ++ acc)

def firstPrimesProduct : Nat := 0x168e8fa52c7b0274ddc9a7b6bb14fb2437b91638cb25161bd004ef43565b5231faf88e13ab885ae0e7c20fc96ba3be15436f03d1602

set_option maxRecDepth 10000 in
private theorem firstDivisors : ∀ i : Fin 317, Nat.Prime i.val → i.val ∣ firstPrimesProduct := by
  decide +kernel

def quickSmall (n : Nat) := if n≤316 then smallPrime n else decide (2≤n ∧ n≤100000 ∧ n.gcd firstPrimesProduct=1)

theorem quickSmall_sound {n : Nat} (ok : quickSmall n = true) : n.Prime := by
  unfold quickSmall at ok
  split at ok
  next => exact smallPrime_sound ok
  next =>
    obtain ⟨low,high,unit⟩ := of_decide_eq_true ok
    by_contra bad
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have sqbound := Nat.minFac_sq_le_self (by omega : 0<n) bad
    have small : n.minFac < 317 := by
      by_contra! big
      have both := Nat.mul_le_mul big big
      rw [sq] at sqbound
      omega
    have divides := firstDivisors ⟨n.minFac,small⟩ hp
    have d := Nat.dvd_gcd (Nat.minFac_dvd n) divides
    rw [unit] at d
    have e := Nat.dvd_one.mp d
    have h := hp.one_lt
    omega
/-! Fast Pocklington certificates when a single prime factor suffices. -/
theorem residue_nat (n a e : Nat) (he : e < 2^80) : residue n a e = a^e % n := by
  rw [residue_spec he, ← Nat.cast_pow, ZMod.val_natCast]

def pockTest (n q b : Nat) := decide (1 < n ∧ n < q*q ∧ q < 2^80 ∧ 1 ≤ b) &&
  residue n b q == 1 && (b-1).gcd n == 1

theorem pock_sound {n q b : Nat} (hq : q.Prime) (ok : pockTest n q b = true) : n.Prime := by
  simp only [pockTest,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hn,big,qlim,hb⟩,one⟩,cop⟩ := ok
  have hn0 : 0 < n := by omega
  by_contra bad
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpn : p ∣ n := Nat.minFac_dvd n
  let : Fact p.Prime := ⟨hp⟩
  have hm : b^q ≡ 1 [MOD n] := by
    change b^q % n = 1 % n
    rw [← residue_nat n b q qlim, one, Nat.mod_eq_of_lt hn]
  have hz : (b : ZMod p)^q = 1 := by
    simpa only [Nat.cast_pow,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hm.of_dvd hpn)
  have hnz : (b : ZMod p) ≠ 0 := by
    intro e
    rw [e, zero_pow hq.ne_zero] at hz
    exact zero_ne_one hz
  have hn1 : (b : ZMod p) ≠ 1 := by
    intro e
    have hmod : b ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
      (by simpa only [Nat.cast_one] using e)
    have hd : p ∣ b-1 := (Nat.modEq_iff_dvd' hb).mp hmod.symm
    have both := Nat.dvd_gcd hd hpn
    rw [cop] at both
    exact hp.not_dvd_one both
  have horder : orderOf (b : ZMod p) = q := by
    obtain h | h := (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hz)
    · exact (hn1 (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have qdvd : q ∣ p-1 := horder ▸ ZMod.orderOf_dvd_card_sub_one hnz
  have qle := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p-1) qdvd
  have pq : q ≤ p := by omega
  have sq : p*p ≤ n := by simpa [p,pow_two] using (Nat.minFac_sq_le_self hn0 bad)
  exact (not_le_of_gt big) ((Nat.mul_le_mul pq pq).trans sq)

def verify (trial : Trial) (base : Nat) : Nat → (n : Nat) → Nat → Option (Verified n)
  | 0,_,_ => none
  | fuel+1,n,bits =>
    if n ≤ base then
      if h : quickSmall n = true then some ⟨bits,quickSmall_sound h⟩ else none
    else if bits%2=1 then do
      let (a,args) := gamma (bits/2) 16 0
      let (small,r) := groupedPeel trial (n-1) []
      let (large,rest) := peelBig 32 r args
      let q := (small++large).foldl max 0
      let m := (n-1)/q
      let qb ← verify trial base fuel q rest
      let b := residue n (a+1) m
      if ok : pockTest n q b = true then
        pure ⟨qb.rest,pock_sound qb.prime ok⟩
      else none
    else Id.run do
      let (v,b) := gamma (bits/2) 16 0
      let a := v+1
      let (small,r) := groupedPeel trial (n-1) []
      let (large,tail) := peelBig 32 r b
      let fs := small++large
      match collect (verify trial base fuel) fs.eraseDups tail with
      | none => return none
      | some vs =>
        if ok : fusedTest n a fs = true then
          return some ⟨vs.rest, fusedPrime n a fs (fun q hq =>
            vs.primes q (by simpa using hq)) ok⟩
        else return none

/-- Any successful witness is a proof of actual primality. -/
theorem witnessed {trial : Trial} {base fuel n bits : Nat}
    (ok : (verify trial base fuel n bits).isSome = true) : n.Prime :=
  ((verify trial base fuel n bits).get ok).prime

end CryptPrime.Stream


namespace CompactPainting

def profile (w : List Nat) := w.map w.idxOf

theorem index_map (x : Nat) (w : List Nat) (f : Nat → Nat)
    (inject : ∀ y ∈ w, f y = f x → y = x) : (w.map f).idxOf (f x) = w.idxOf x := by
  induction w with
  | nil => simp
  | cons a w ih =>
    by_cases h : a=x
    · subst a; simp
    · have ne : f a ≠ f x := fun e => h (inject a (by simp) e)
      have rest := ih (fun y hy => inject y (by simp [hy]))
      simp [List.idxOf_cons,ne,h,rest]

theorem profile_map (w : List Nat) (f : Nat → Nat)
    (inj : ∀ x ∈ w, ∀ y ∈ w, f x=f y → x=y) : profile (w.map f) = profile w := by
  simp only [profile,List.map_map]
  apply List.map_congr_left
  intro x hx
  exact index_map x w f (fun y hy => inj y hy x hx)

theorem renumber (w : List Nat) : profile (w.map w.eraseDups.idxOf) = profile w :=
  profile_map w _ fun x hx y _ h => (List.idxOf_inj (by simpa using hx : x ∈ w.eraseDups)).mp h

def painted (key ds : List Nat) := key.map (fun j => ds.getD j 0)

def check (key ds : List Nat) :=
  let w := painted key ds
  decide ds.Nodup && key.all (fun i => i < ds.length) && w.all (fun d => d < 10) && w.getLastD 0 != 0

theorem correct (key ds : List Nat) (ok : check key ds = true) :
    profile (Nat.digits 10 (Nat.ofDigits 10 (painted key ds))) = profile key := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
  obtain ⟨⟨⟨nd,indices⟩,bounds⟩,last⟩ := ok
  have digits := Nat.digits_ofDigits 10 (by decide) (painted key ds)
    (fun v hv => of_decide_eq_true (List.all_eq_true.mp bounds v hv)) (fun hn => by
      simpa only [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hn, Option.getD_some] using last)
  rw [digits]
  apply profile_map
  intro x hx y hy e
  have ix : x < ds.length := of_decide_eq_true (List.all_eq_true.mp indices x hx)
  have iy : y < ds.length := of_decide_eq_true (List.all_eq_true.mp indices y hy)
  change ds.getD x 0 = ds.getD y 0 at e
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ix,List.getElem?_eq_getElem iy, Option.getD_some] at e
  exact nd.getElem_inj_iff.mp e

end CompactPainting

namespace CryptPrime.Stream
open OMA.S_oeis_a376118

def rice (b : Nat) : Nat → Nat → Nat × Nat
  | 0,q => let (v,tail) := gamma b 32 0; (q*16+v-1,tail)
  | fuel+1,q => if b%2=0 then (q*16+(b/2)%16,b/32) else rice (b/2) fuel (q+1)

def symbols (t : List Nat) := t.map t.eraseDups.idxOf
def scanKey (t : List Nat) := mirror (symbols t)
def positions (t : List Nat) := t.eraseDups.map t.idxOf

def assignment (k rank : Nat) := ((List.range k).foldl (fun state j =>
  let ds := state.1
  let r := state.2
  let b := (9-j).factorial / (10-k).factorial
  let pool := if j=0 then [1,3,7,9] else (List.range 10).filter (fun a => !(ds.contains a))
  (ds++[pool.getD (r/b) 0],r%b)) (([] : List Nat),rank)).1

def fromRank (t : List Nat) (r : Nat) := value (scanKey t) (assignment t.eraseDups.length r)
def seed (t : List Nat) := value (scanKey t) ((List.range t.eraseDups.length).map (·+1))

def forward : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (List.range 10).flatMap (fun a => (forward k).map fun ds => a::ds)

theorem forward_mem {k : Nat} {ds : List Nat} (h : ds ∈ assignments k) : ds ∈ forward k := by
  induction k generalizing ds with
  | zero => exact h
  | succ k ih =>
    obtain ⟨t,ht,hh⟩ := List.mem_flatMap.mp h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hh
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨t,ih ht,rfl⟩⟩

def forwardChoices (key : List Nat) (k : Nat) :=
  (((forward k).filter (fun ds => decide ds.Nodup)).map (value key)).filter
    (fun n => decide (10^key.length ≤ 10*n))

theorem forward_covers {p q : Nat} {key reps : List Nat} (m : Models p key reps)
    (same : SamePattern p q) (hp : q.Prime) : q ∈ forwardChoices key reps.length := by
  obtain ⟨ds,hd,eval⟩ := List.mem_map.mp (covers m same)
  obtain ⟨hd,distinct⟩ := List.mem_filter.mp hd
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨ds,List.mem_filter.mpr ⟨forward_mem hd,distinct⟩,eval⟩,?_⟩
  simp only [decide_eq_true_eq]
  rw [m.len,same.1]
  exact Nat.base_pow_length_digits_le _ _ (by decide) hp.ne_zero

def divisorOK (n d : Nat) := decide (1<d ∧ d<n ∧ n%d=0)

theorem divisor_composite {n d : Nat} (ok : divisorOK n d = true) : ¬n.Prime := by
  intro hp
  obtain ⟨a,b,c⟩ := of_decide_eq_true (p := 1<d ∧ d<n ∧ n%d=0) ok
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero c) with e | e <;> omega

def smallFactors : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]

def scan (exception : Nat) : List Nat → Nat → Option Nat
  | [],b => some b
  | x::xs,b =>
    if x==exception || smallFactors.any (divisorOK x) then scan exception xs b else
      let g := gamma b 80 0
      if divisorOK x g.1 then scan exception xs g.2 else none

theorem scan_sound {p q b rest : Nat} (xs : List Nat) (ok : scan p xs b = some rest)
    (mem : q ∈ xs) (hp : q.Prime) : q=p := by
  induction xs generalizing b with
  | nil => simp at mem
  | cons a as ih =>
    rw [scan] at ok
    split at ok
    next h =>
      rcases List.mem_cons.mp mem with rfl | ht
      · simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at h
        rcases h with he | ⟨d,_,hd⟩
        · exact he
        · exact (divisor_composite hd hp).elim
      · exact ih ok ht
    next =>
      dsimp only at ok
      split at ok
      next h =>
        rcases List.mem_cons.mp mem with rfl | ht
        · exact (divisor_composite h hp).elim
        · exact ih ok ht
      next => contradiction

def gcdOfWeights (t : List Nat) := (List.range t.eraseDups.length).foldl (fun g j =>
  Nat.gcd g (Nat.ofDigits 10 ((scanKey t).map fun v => if v=j then 1 else 0))) 0

structure RowProof (t : List Nat) where
  rest : Nat
  hits : List Nat
  upper : ∀ p, IsTerm p → signature (Nat.digits 10 p) = mirror t → p ∈ hits
  lower : ∀ p ∈ hits, IsTerm p

def absent {t : List Nat} (rest : Nat)
    (no : ∀ p, IsTerm p → signature (Nat.digits 10 p) = mirror t → False) : RowProof t :=
  ⟨rest,[],fun p h s => (no p h s).elim,by simp⟩

def one {t : List Nat} (n rest : Nat) (hn : IsTerm n) (sig : signature (Nat.digits 10 n) = mirror t) :
    RowProof t :=
  ⟨rest,[n],fun p hp hz => List.mem_singleton.mpr
    ((hp.2.2 n hn.1 (same_of_sig (hz.trans sig.symm))).symm),
    fun p h => List.mem_singleton.mp h ▸ hn⟩

def twice {t : List Nat} (a b rest : Nat) (ha : a.Prime) (hb : b.Prime)
    (sa : signature (Nat.digits 10 a)=mirror t) (sb : signature (Nat.digits 10 b)=mirror t)
    (ne : a ≠ b) : RowProof t :=
  absent rest (fun p hp h => ne ((hp.2.2 a ha (same_of_sig (h.trans sa.symm))).trans
    (hp.2.2 b hb (same_of_sig (h.trans sb.symm))).symm))

end CryptPrime.Stream

namespace CryptPrime.Stream
open OMA.S_oeis_a376118

def emptyRow (t : List Nat) (bits : Nat) : Option (RowProof t) :=
  let a := seed t
  let key := scanKey t
  let reps := positions t
  let xs := forwardChoices key reps.length
  if h : Models a key reps ∧ signature (Nat.digits 10 a) = mirror t then
    let d := gcdOfWeights t
    if 1<d && d<10^(key.length-1) then
      if hok : xs.all (fun n => divisorOK n d) = true then
        some (absent bits (fun n hn hs => divisor_composite
          (List.all_eq_true.mp hok n (forward_covers h.1 (same_of_sig (h.2.trans hs.symm)) hn.1)) hn.1))
      else none
    else match run : scan 0 xs bits with
      | none => none
      | some next => some (absent next (fun n hn hs => hn.1.ne_zero (scan_sound xs run
          (forward_covers h.1 (same_of_sig (h.2.trans hs.symm)) hn.1) hn.1)))
  else none

def singleRow (t : List Nat) (a : Nat) (pr : Verified a) : Option (RowProof t) :=
  let key := scanKey t
  let reps := positions t
  let xs := forwardChoices key reps.length
  if h : Models a key reps ∧ signature (Nat.digits 10 a) = mirror t ∧
      (Nat.digits 10 a).reverse = Nat.digits 10 a then
    match run : scan a xs pr.rest with
    | none => none
    | some next => some (one a next ⟨pr.prime,h.2.2,fun q hq same =>
        scan_sound xs run (forward_covers h.1 same hq) hq⟩ h.2.1)
  else none


def rankValid (t : List Nat) (r : Nat) := CompactPainting.check (scanKey t) (assignment t.eraseDups.length r)

theorem rankShape {t : List Nat} {r : Nat} (canonical : signature t=t) (valid : rankValid t r = true) :
    signature (Nat.digits 10 (fromRank t r)) = mirror t := by
  have z := CompactPainting.correct _ _ valid
  change signature (Nat.digits 10 (fromRank t r)) = signature (scanKey t) at z
  have renames := CompactPainting.renumber t
  change signature (symbols t) = signature t at renames
  rw [z,scanKey,sig_mirror,renames,canonical]

def row (trial : Trial) (t : List Nat) (bits : Nat) : Option (RowProof t) :=
  let tag := bits%4
  let tail := bits/4
  if tag=0 then emptyRow t tail else
  let r₁ := rice tail 7 0
  let a := fromRank t r₁.1
  match verify trial 100000 64 a r₁.2 with
  | none => none
  | some pr =>
    if tag=1 then singleRow t a pr else
    if tag=2 then
      let r₂ := rice pr.rest 7 0
      let b := fromRank t (r₁.1+1+r₂.1)
      match verify trial 100000 64 b r₂.2 with
      | none => none
      | some qr =>
        if h : a≠b ∧ signature t=t ∧ rankValid t r₁.1 = true ∧ rankValid t (r₁.1+1+r₂.1) = true
        then some (twice a b qr.rest pr.prime qr.prime (rankShape h.2.1 h.2.2.1)
          (rankShape h.2.1 h.2.2.2) h.1) else none
    else none

structure BlockProof (keys : List (List Nat)) where
  rest : Nat
  hits : List Nat
  upper : ∀ t ∈ keys, ∀ p, IsTerm p → signature (Nat.digits 10 p) = mirror t → p ∈ hits
  lower : ∀ p ∈ hits, IsTerm p

def addRow {t ts} (r : RowProof t) (tail : BlockProof ts) : BlockProof (t::ts) :=
  ⟨tail.rest,r.hits++tail.hits,
   fun s hs p hp sig => (List.mem_cons.mp hs).elim
     (fun e => List.mem_append_left _ (r.upper p hp (e ▸ sig)))
     (fun m => List.mem_append_right _ (tail.upper s m p hp sig)),
   fun p hm => (List.mem_append.mp hm).elim (r.lower p) (tail.lower p)⟩

def runRows (trial : Trial) : (ts : List (List Nat)) → Nat → Option (BlockProof ts)
  | [],b => some ⟨b,[],by simp,by simp⟩
  | t::ts,b => do
    let r ← row trial t b
    let rest ← runRows trial ts r.rest
    return addRow r rest

end CryptPrime.Stream


namespace CryptPrime.Stream
open OMA.S_oeis_a376118

def boundedFrame (trial : Trial) (ts : List (List Nat)) (answers : List Nat) (bits : Nat) :=
  match runRows trial ts bits with
  | none => false
  | some r => r.hits.all (fun n => answers.contains n) && r.rest==0

theorem boundedFrame_sound {trial : Trial} {keys : List (List Nat)} {ans : List Nat} {b : Nat}
    (h : boundedFrame trial keys ans b = true) : Captures keys ans := by
  unfold boundedFrame at h
  cases z : runRows trial keys b with
  | none => simp [z] at h
  | some r =>
    rw [z] at h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    intro t ht p hp eq
    simpa using List.all_eq_true.mp h.1 p (r.upper t ht p hp eq)

def checkGroup (trial : Trial) (answers : List Nat) (width : Nat) : List Nat → List (List Nat) → Bool
  | [],ts => ts.isEmpty
  | b::bs,ts => boundedFrame trial (ts.take width) answers b &&
      checkGroup trial answers width bs (ts.drop width)

theorem checkGroup_sound {trial : Trial} {answers : List Nat} {width : Nat} (bs : List Nat) (ts : List (List Nat))
    (ok : checkGroup trial answers width bs ts = true) : Captures ts answers := by
  induction bs generalizing ts with
  | nil =>
    have empty : ts=[] := by simpa [checkGroup] using ok
    subst ts
    intro t impossible
    simp at impossible
  | cons b bs ih =>
    simp only [checkGroup,Bool.and_eq_true] at ok
    intro t ht p hp he
    have hmem : t ∈ ts.take width ++ ts.drop width := by simpa only [List.take_append_drop] using ht
    rcases List.mem_append.mp hmem with m | m
    · exact boundedFrame_sound ok.1 t m p hp he
    · exact ih (ts.drop width) ok.2 t m p hp he

def readPrefix : Nat → Nat → List Nat
  | 0,_ => []
  | k+1,b => if b ≤ 1 then [] else b%8 :: readPrefix k (b/8)

abbrev Entry := Nat × List Nat

def goodEntry (trial : Trial) (answers : List Nat) (cut depth width : Nat) (e : Entry) :=
  checkGroup trial answers width e.2 (extensions cut depth (readPrefix 10 e.1))

theorem prefixCoverage {trial : Trial} {answers : List Nat} {cut depth width j : Nat}
    (eqLen : j+1=cut+depth) (rows : List Entry)
    (complete : rows.map (fun e => readPrefix 10 e.1) = keysOf cut)
    (all : ∀ e ∈ rows, goodEntry trial answers cut depth width e = true)
    {p : Nat} (hp : IsTerm p) (hl : (Nat.digits 10 p).length=2*j+1) : p ∈ answers := by
  apply fullFromPrefixes eqLen _ hp hl
  intro pre hpre
  rw [← complete] at hpre
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hpre
  exact checkGroup_sound _ _ (all e he)

theorem goodAppend {α : Type} {f : α → Bool} {xs ys : List α}
    (l : ∀ x ∈ xs, f x = true) (r : ∀ x ∈ ys, f x = true) :
    ∀ x ∈ xs++ys, f x = true := fun x h => (List.mem_append.mp h).elim (l x) (r x)

def lowerCheck (trial : Trial) (n bits : Nat) :=
  let ds := Nat.digits 10 n
  let key := signature (ds.take ((ds.length+1)/2))
  match row trial key bits with
  | none => false
  | some r => r.hits.contains n

theorem lowerCheck_sound {trial : Trial} {n bits : Nat} (ok : lowerCheck trial n bits = true) :
    IsTerm n := by
  let ds := Nat.digits 10 n
  let key := signature (ds.take ((ds.length+1)/2))
  change (match row trial key bits with | none => false | some r => r.hits.contains n) = true at ok
  cases z : row trial key bits with
  | none => simp [z] at ok
  | some r =>
    rw [z] at ok
    exact r.lower n (by simpa using ok)

end CryptPrime.Stream

namespace CryptPrime.Stream
open OMA.S_oeis_a376118

theorem signature_card (w : List Nat) : (signature w).toFinset.card = w.toFinset.card := by
  classical
  have setEq : (signature w).toFinset = w.toFinset.image w.idxOf := by
    ext v
    simp [signature]
  rw [setEq]
  apply Finset.card_image_of_injOn
  intro x hx y _ eq
  exact (List.idxOf_inj (by simpa using hx : x ∈ w)).mp eq

theorem mirror_set (w : List Nat) : (mirror w).toFinset = w.toFinset := by
  ext x
  simp only [mirror,List.mem_toFinset,List.mem_append,List.mem_reverse]
  exact ⟨fun h => h.elim id (fun m => List.dropLast_subset w m),Or.inl⟩

theorem symbolsCount {p : Nat} {t : List Nat} (h : signature (Nat.digits 10 p) = mirror t) :
    (Nat.digits 10 p).toFinset.card = t.toFinset.card := by
  rw [← signature_card,h,mirror_set]

def selectGroup (trial : Trial) (answers : List Nat) (mode : Nat → Bool)
    (cut depth width : Nat) (e : Entry) :=
  checkGroup trial answers width e.2
    ((extensions cut depth (readPrefix 10 e.1)).filter (fun t => mode t.toFinset.card))

theorem selectedPrefixCoverage {trial : Trial} {answers : List Nat} {cut depth width j : Nat} {mode : Nat → Bool}
    (eqLen : j+1=cut+depth) (rows : List Entry)
    (complete : rows.map (fun e => readPrefix 10 e.1) = keysOf cut)
    (all : ∀ e ∈ rows, selectGroup trial answers mode cut depth width e = true)
    {p : Nat} (hp : IsTerm p) (hl : (Nat.digits 10 p).length=2*j+1)
    (selected : mode (Nat.digits 10 p).toFinset.card = true) : p ∈ answers := by
  obtain ⟨t,ht,sig⟩ := odd_key hp hl
  rw [eqLen,decomposeKeys] at ht
  obtain ⟨pre,hm,he⟩ := List.mem_flatMap.mp ht
  rw [← complete] at hm
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hm
  have ok := checkGroup_sound _ _ (all e mem)
  have belongs : t ∈ (extensions cut depth (readPrefix 10 e.1)).filter (fun w => mode w.toFinset.card) :=
    List.mem_filter.mpr ⟨he,symbolsCount sig ▸ selected⟩
  exact ok t belongs p hp sig

end CryptPrime.Stream


namespace CryptPrime
open OMA.S_oeis_a376118

theorem prefix_subset {k d : Nat} {pre t : List Nat} (h : t ∈ extensions k d pre) :
    pre ⊆ t := by
  induction d generalizing k pre with
  | zero =>
    simp only [extensions, List.mem_singleton] at h
    exact h.symm ▸ (fun _ hx => hx)
  | succ d ih =>
    obtain ⟨f, hf, he⟩ := List.mem_flatMap.mp h
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
    exact fun _ hx => ih he (List.mem_append_left _ hx)

theorem keys_length {k : Nat} {pre : List Nat} (hp : pre ∈ keysOf k) : pre.length = k := by
  induction k generalizing pre with
  | zero => simpa [keysOf] using hp
  | succ k ih =>
    obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hp
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
    simp [ih ht]

theorem take_extension {k d : ℕ} {pre t : List ℕ} (h : t ∈ extensions k d pre)
    (hk : pre.length = k) : t.take k = pre := by
  induction d generalizing k pre with
  | zero =>
    simp only [extensions, List.mem_singleton] at h
    subst t
    simp [← hk]
  | succ d ih =>
    obtain ⟨f, hf, he⟩ := List.mem_flatMap.mp h
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
    have hlen : (pre++[a]).length = k+1 := by simp [hk]
    have z := congrArg (List.take k) (ih he hlen)
    simpa [List.take_take, Nat.min_eq_left (Nat.le_succ k), ← hk] using z

theorem sig_take (w : List Nat) (k : ℕ) : signature (w.take k) = (signature w).take k := by
  change (w.take k).map (w.take k).idxOf = (w.map w.idxOf).take k
  rw [← List.map_take]
  apply List.map_congr_left
  intro a ha
  have he : w.idxOf a = (w.take k).idxOf a := by
    conv_lhs => rw [← List.take_append_drop k w]
    exact List.idxOf_append_of_mem ha
  exact he.symm

theorem half_prefix {p j k : ℕ} {pre t : List ℕ} (hkey : signature (Nat.digits 10 p) = mirror t)
    (ht : t ∈ extensions k j pre) (hk : pre.length = k) (hkt : k ≤ t.length) :
    signature ((Nat.digits 10 p).take k) = pre := by
  rw [sig_take, hkey, mirror, List.take_append_of_le_length hkt, take_extension ht hk]

end CryptPrime

namespace CryptPrime.Stream
open OMA.S_oeis_a376118

theorem prefixCoverageOn {trial : Trial} {answers : List Nat} {cut depth width j : Nat}
    {mode : Nat → Bool} {prefMode : List Nat → Bool} (eqLen : j+1=cut+depth)
    (rows : List Entry)
    (complete : rows.map (fun e => readPrefix 10 e.1) = (keysOf cut).filter prefMode)
    (all : ∀ e ∈ rows, selectGroup trial answers mode cut depth width e = true)
    {p : Nat} (hp : IsTerm p) (hl : (Nat.digits 10 p).length=2*j+1)
    (selected : mode (Nat.digits 10 p).toFinset.card = true)
    (usePrefix : ∀ pre ∈ keysOf cut, ∀ t ∈ extensions cut depth pre,
      signature (Nat.digits 10 p) = mirror t → prefMode pre = true) : p ∈ answers := by
  obtain ⟨t,ht,sig⟩ := odd_key hp hl
  rw [eqLen,decomposeKeys] at ht
  obtain ⟨pre,hm,he⟩ := List.mem_flatMap.mp ht
  have hmem : pre ∈ (keysOf cut).filter prefMode :=
    List.mem_filter.mpr ⟨hm,usePrefix pre hm t he sig⟩
  rw [← complete] at hmem
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hmem
  have ok := checkGroup_sound _ _ (all e mem)
  have belongs : t ∈ (extensions cut depth (readPrefix 10 e.1)).filter (fun w => mode w.toFinset.card) :=
    List.mem_filter.mpr ⟨he,symbolsCount sig ▸ selected⟩
  exact ok t belongs p hp sig

theorem eleven : IsTerm 11 := by
  refine ⟨by decide, by decide, fun q hq same => ?_⟩
  have len : (Nat.digits 10 q).length = 2 := same.1.symm.trans (by decide)
  have eq := (same.2 0 1 (by decide) (by decide)).mp (by decide)
  have pal : (Nat.digits 10 q).reverse = Nat.digits 10 q := by
    obtain ⟨a,b,ab⟩ := List.length_eq_two.mp len
    rw [ab] at eq ⊢
    have hab : a = b := by simpa using eq
    subst b
    rfl
  obtain h | h := hq.eq_one_or_self_of_dvd _
    (Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq pal) (by rw [len]; decide))
  · omega
  · exact h.symm

end CryptPrime.Stream
namespace CryptPrime.Stream
open OMA.S_oeis_a376118

abbrev ExplicitFrame := Nat × Nat × Nat
abbrev ExplicitEntry := Nat × List ExplicitFrame

/-- Each suffix letter uses four bits, starting with the first letter. -/
def tailLetters (d b : Nat) : List Nat := (List.range d).map (fun j => (b/16^j)%16)

def frameKeys (pre : List Nat) (d : Nat) (row : ExplicitFrame) : List (List Nat) :=
  (List.range row.1).map (fun j => pre ++ tailLetters d (row.2.1 / 16^(d*j)))

/-- Compare the coverage once per prefix, rather than regenerate the list of
extensions at each primality subcheck. -/
def explicitValid (trial : Trial) (answers : List Nat) (mode : Nat → Bool)
    (cut depth : Nat) (e : ExplicitEntry) : Bool :=
  let pre := readPrefix 10 e.1
  decide (e.2.flatMap (frameKeys pre depth) = (extensions cut depth pre).filter
      (fun t => mode t.toFinset.card)) &&
    e.2.all (fun f => boundedFrame trial (frameKeys pre depth f) answers f.2.2)

theorem explicitValid_sound {trial : Trial} {answers : List Nat} {mode : Nat → Bool}
    {cut depth : Nat} {e : ExplicitEntry} (valid : explicitValid trial answers mode cut depth e = true) :
    Captures ((extensions cut depth (readPrefix 10 e.1)).filter (fun t => mode t.toFinset.card)) answers := by
  simp only [explicitValid,Bool.and_eq_true,decide_eq_true_eq] at valid
  intro t ht p hp sig
  rw [← valid.1] at ht
  obtain ⟨f,hf,ht⟩ := List.mem_flatMap.mp ht
  have ok := List.all_eq_true.mp valid.2 f hf
  exact boundedFrame_sound ok t ht p hp sig

theorem explicitCoverage {trial : Trial} {answers : List Nat} {cut depth j : Nat}
    {mode : Nat → Bool} {prefMode : List Nat → Bool} (eqLen : j+1=cut+depth)
    (rows : List ExplicitEntry)
    (complete : rows.map (fun e => readPrefix 10 e.1) = (keysOf cut).filter prefMode)
    (all : ∀ e ∈ rows, explicitValid trial answers mode cut depth e = true)
    {p : Nat} (hp : IsTerm p) (hl : (Nat.digits 10 p).length=2*j+1)
    (selected : mode (Nat.digits 10 p).toFinset.card = true)
    (usePrefix : ∀ pre ∈ keysOf cut, ∀ t ∈ extensions cut depth pre,
      signature (Nat.digits 10 p) = mirror t → prefMode pre = true) : p ∈ answers := by
  obtain ⟨t,ht,sig⟩ := odd_key hp hl
  rw [eqLen,decomposeKeys] at ht
  obtain ⟨pre,hm,he⟩ := List.mem_flatMap.mp ht
  have hmem : pre ∈ (keysOf cut).filter prefMode :=
    List.mem_filter.mpr ⟨hm,usePrefix pre hm t he sig⟩
  rw [← complete] at hmem
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hmem
  exact explicitValid_sound (all e mem) t
    (List.mem_filter.mpr ⟨he,symbolsCount sig ▸ selected⟩) p hp sig

end CryptPrime.Stream

namespace CryptPrime.PacketNew
open CryptPrime.Stream OMA.S_oeis_a376118
def trial : Trial := [(0x1c443f2f861d29c3a,[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]),(0xcbadfa429cce372785e4e53da7,[59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131]),(0x8667de4dc3a6791d5260ea82afd883,[137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223]),(0x18fff02e26261079121f13b5d127efec9,[227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311]),(0xfb3a2e2b7a912ba638bcd1ad63e3cf6ad1,[313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409]),(0x2b36d26a9127100a6890fc77c9925f85d953,[419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503]),(0x50b7f3ca2087c69c20ac11fbf32ef6e4e1153,[509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613]),(0x3efcd084e667c855f19eb5c6c8ea119a7b2189,[617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719]),(0x307f14315d45758412383e07ae6cf15b045d01d,[727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827]),(0x18d9c0f87c89b6c258071aa0760b134a7883db05,[829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941]),(0xaa45e363633ab2c42083,[947,953,967,971,977,983,991,997])]

def c1mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c1pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ ((Nat.ofDigits 10 t) < 1003010))
def c1valid := explicitValid trial [] c1mode 1 0
theorem c1good (xs : List ExplicitEntry) (h : xs.all c1valid = true := by
  simp only [List.all_cons,List.all_nil,c1valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c1valid e = true := List.all_eq_true.mp h
abbrev c1empty : List ExplicitEntry := []
theorem c1emptyok : ∀ e ∈ c1empty, c1valid e = true := by simp
set_option maxRecDepth 50000 in
def c1rows : List ExplicitEntry := c1empty
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c1cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 1)
    (selected : c1mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 1)).sum % 3 = 2)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 1003010) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=0) (cut:=1) (depth:=0)
    (prefMode:=c1pref) (by decide) c1rows (by decide +kernel) c1emptyok hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 1 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

def c2mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c2pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ ((Nat.ofDigits 10 t) < 1003010))
def c2valid := explicitValid trial [] c2mode 2 0
theorem c2good (xs : List ExplicitEntry) (h : xs.all c2valid = true := by
  simp only [List.all_cons,List.all_nil,c2valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c2valid e = true := List.all_eq_true.mp h
abbrev c2empty : List ExplicitEntry := []
theorem c2emptyok : ∀ e ∈ c2empty, c2valid e = true := by simp
set_option maxRecDepth 50000 in
def c2rows : List ExplicitEntry := c2empty
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c2cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 3)
    (selected : c2mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 2)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 1003010) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=1) (cut:=2) (depth:=0)
    (prefMode:=c2pref) (by decide) c2rows (by decide +kernel) c2emptyok hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 2 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

def c3mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c3pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ ((Nat.ofDigits 10 t) < 1003010))
def c3valid := explicitValid trial [] c3mode 3 0
theorem c3good (xs : List ExplicitEntry) (h : xs.all c3valid = true := by
  simp only [List.all_cons,List.all_nil,c3valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c3valid e = true := List.all_eq_true.mp h
abbrev c3g0 : List ExplicitEntry := [(640,[]),(584,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c3g0ok : ∀ e ∈ c3g0, c3valid e = true := c3good c3g0
set_option maxRecDepth 50000 in
def c3rows : List ExplicitEntry := c3g0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c3cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 5)
    (selected : c3mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 2)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 1003010) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=2) (cut:=3) (depth:=0)
    (prefMode:=c3pref) (by decide) c3rows (by decide +kernel) c3g0ok hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 3 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

def c4mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c4pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ ((Nat.ofDigits 10 t) < 1003010))
def c4valid := explicitValid trial [] c4mode 4 0
theorem c4good (xs : List ExplicitEntry) (h : xs.all c4valid = true := by
  simp only [List.all_cons,List.all_nil,c4valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c4valid e = true := List.all_eq_true.mp h
abbrev c4g0 : List ExplicitEntry := [(4224,[]),(5760,[(1,0x0,0x181c2)]),(4616,[]),(4168,[]),(5704,[(1,0x0,0x90420a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c4g0ok : ∀ e ∈ c4g0, c4valid e = true := c4good c4g0
abbrev c4g1 : List ExplicitEntry := [(5256,[(1,0x0,0x32202)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c4g1ok : ∀ e ∈ c4g1, c4valid e = true := c4good c4g1
set_option maxRecDepth 50000 in
def c4rows : List ExplicitEntry := (c4g0 ++ c4g1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c4cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 7)
    (selected : c4mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 2)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 1003010) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=3) (cut:=4) (depth:=0)
    (prefMode:=c4pref) (by decide) c4rows (by decide +kernel) (goodAppend c4g0ok c4g1ok) hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 4 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

def c5mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c5pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ ((Nat.ofDigits 10 t) < 1003010))
def c5valid := explicitValid trial [] c5mode 5 0
theorem c5good (xs : List ExplicitEntry) (h : xs.all c5valid = true := by
  simp only [List.all_cons,List.all_nil,c5valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c5valid e = true := List.all_eq_true.mp h
abbrev c5g0 : List ExplicitEntry := [(32896,[]),(50304,[(1,0x0,0xd81be6)]),(34432,[(1,0x0,0x872560e846)]),(46720,[(1,0x0,0x11f1ba)]),(36872,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g0ok : ∀ e ∈ c5g0, c5valid e = true := c5good c5g0
abbrev c5g1 : List ExplicitEntry := [(49160,[(1,0x0,0x141112)]),(33288,[]),(38408,[(1,0x0,0x24206)]),(50696,[(1,0x0,0x606daa)]),(32840,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g1ok : ∀ e ∈ c5g1, c5valid e = true := c5good c5g1
abbrev c5g2 : List ExplicitEntry := [(34376,[(1,0x0,0x143650dfa)]),(46664,[(1,0x0,0x1181b2)]),(41096,[(1,0x0,0x8562)]),(37512,[(1,0x0,0xb0018a)]),(49800,[(1,0x0,0x5808b00a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g2ok : ∀ e ∈ c5g2, c5valid e = true := c5good c5g2
abbrev c5g3 : List ExplicitEntry := [(33928,[(1,0x0,0x60162)]),(42632,[(1,0x0,0x231ea)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g3ok : ∀ e ∈ c5g3, c5valid e = true := c5good c5g3
set_option maxRecDepth 50000 in
def c5rows : List ExplicitEntry := ((c5g0 ++ c5g1) ++ (c5g2 ++ c5g3))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 9)
    (selected : c5mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 2)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 1003010) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=4) (cut:=5) (depth:=0)
    (prefMode:=c5pref) (by decide) c5rows (by decide +kernel) (goodAppend (goodAppend c5g0ok c5g1ok) (goodAppend c5g2ok c5g3ok)) hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 5 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

def c6mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c6pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ ((Nat.ofDigits 10 t) < 1003010))
def c6valid := explicitValid trial [] c6mode 6 0
theorem c6good (xs : List ExplicitEntry) (h : xs.all c6valid = true := by
  simp only [List.all_cons,List.all_nil,c6valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c6valid e = true := List.all_eq_true.mp h
abbrev c6g0 : List ExplicitEntry := [(425984,[]),(409600,[]),(427520,[(1,0x0,0x60815e02336)]),(439808,[(1,0x0,0x1b01192)]),(411136,[(1,0x0,0x608dd2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g0ok : ∀ e ∈ c6g0, c6valid e = true := c6good c6g0
abbrev c6g1 : List ExplicitEntry := [(262272,[]),(344192,[(1,0x0,0x971d819b56)]),(442496,[(1,0x0,0xa00dda)]),(337024,[]),(435328,[(1,0x0,0x86c21c2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g1ok : ∀ e ∈ c6g1, c6valid e = true := c6good c6g1
abbrev c6g2 : List ExplicitEntry := [(279680,[(1,0x0,0x1ab7092a)]),(263808,[(1,0x0,0x1b17c80920a)]),(362112,[(1,0x0,0xc00dda)]),(276096,[(1,0x0,0x119902)]),(374400,[(1,0x0,0x1b6c0d9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g2ok : ∀ e ∈ c6g2, c6valid e = true := c6good c6g2
abbrev c6g3 : List ExplicitEntry := [(345728,[(1,0x0,0xdb450a)]),(444032,[]),(294920,[]),(266248,[]),(278536,[(1,0x0,0x50c6d8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g3ok : ∀ e ∈ c6g3, c6valid e = true := c6good c6g3
abbrev c6g4 : List ExplicitEntry := [(262664,[]),(430600,[(1,0x0,0xa07522)]),(442888,[(1,0x0,0xc11b26)]),(296456,[(1,0x0,0x46212)]),(267784,[(1,0x0,0xa1984bda5a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g4ok : ∀ e ∈ c6g4, c6valid e = true := c6good c6g4
abbrev c6g5 : List ExplicitEntry := [(366088,[(1,0x0,0x50e48db2)]),(308744,[(1,0x0,0x128daa)]),(280072,[(1,0x0,0x6c415776a)]),(378376,[(1,0x0,0x8cc188f12)]),(262216,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g5ok : ∀ e ∈ c6g5, c6valid e = true := c6good c6g5
abbrev c6g6 : List ExplicitEntry := [(430152,[(1,0x0,0x6d4dca)]),(442440,[(1,0x0,0x9079b26)]),(426568,[(1,0x0,0x1805422)]),(299592,[]),(311880,[(1,0x0,0x4e4c42)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g6ok : ∀ e ∈ c6g6, c6valid e = true := c6good c6g6
abbrev c6g7 : List ExplicitEntry := [(410184,[(1,0x0,0x36e8d82)]),(263752,[(1,0x0,0x30e0dca)]),(362056,[(1,0x0,0x21b432)]),(431688,[(1,0x0,0x6c0c362e)]),(276040,[(1,0x0,0x1862619a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g7ok : ∀ e ∈ c6g7, c6valid e = true := c6good c6g7
abbrev c6g8 : List ExplicitEntry := [(374344,[(1,0x0,0x239b56)]),(443976,[]),(327816,[(1,0x0,0x6d8342)]),(426120,[(1,0x0,0x36027a)]),(299144,[(1,0x0,0xc013fec02)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g8ok : ∀ e ∈ c6g8, c6valid e = true := c6good c6g8
abbrev c6g9 : List ExplicitEntry := [(270472,[(1,0x0,0xd981002)]),(311432,[(1,0x0,0xdc2dea)]),(409736,[(1,0x0,0x3602182)]),(295560,[(1,0x0,0x506c16dd2)]),(266888,[(1,0x0,0xd9145a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g9ok : ∀ e ∈ c6g9, c6valid e = true := c6good c6g9
abbrev c6g10 : List ExplicitEntry := [(336520,[(1,0x0,0x13521a2)]),(434824,[(1,0x0,0x36c88d82)]),(279176,[(1,0x0,0xc015a)]),(263304,[(1,0x0,0x10cd82)]),(332936,[(1,0x0,0x6eae26da2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g10ok : ∀ e ∈ c6g10, c6valid e = true := c6good c6g10
abbrev c6g11 : List ExplicitEntry := [(431240,[(1,0x0,0x6db14a)]),(304264,[(1,0x0,0x9a20a)]),(345224,[(1,0x0,0xdd11aa)]),(443528,[]),(329352,[(1,0x0,0xa06992)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g11ok : ∀ e ∈ c6g11, c6valid e = true := c6good c6g11
abbrev c6g12 : List ExplicitEntry := [(427656,[]),(300680,[(1,0x0,0xc2ada2)]),(272008,[(1,0x0,0xb076202)]),(370312,[(1,0x0,0x110d032)]),(341640,[(1,0x0,0x37221a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g12ok : ∀ e ∈ c6g12, c6valid e = true := c6good c6g12
abbrev c6g13 : List ExplicitEntry := [(439944,[]),(312968,[]),(411272,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g13ok : ∀ e ∈ c6g13, c6valid e = true := c6good c6g13
set_option maxRecDepth 50000 in
def c6rows : List ExplicitEntry := (((c6g0 ++ (c6g1 ++ c6g2)) ++ ((c6g3 ++ c6g4) ++ (c6g5 ++ c6g6))) ++ ((c6g7 ++ (c6g8 ++ c6g9)) ++ ((c6g10 ++ c6g11) ++ (c6g12 ++ c6g13))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 11)
    (selected : c6mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 2)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 1003010) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=5) (cut:=6) (depth:=0)
    (prefMode:=c6pref) (by decide) c6rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c6g0ok (goodAppend c6g1ok c6g2ok)) (goodAppend (goodAppend c6g3ok c6g4ok) (goodAppend c6g5ok c6g6ok))) (goodAppend (goodAppend c6g7ok (goodAppend c6g8ok c6g9ok)) (goodAppend (goodAppend c6g10ok c6g11ok) (goodAppend c6g12ok c6g13ok)))) hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 6 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

def c7mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c7pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ ((Nat.ofDigits 10 t) < 1003010))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(2260992,[]),(2244608,[]),(2262528,[(1,0x0,0x87a2802)]),(2274816,[(1,0x0,0x1837c310e)]),(2246144,[(1,0x0,0x9b44da2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(2097280,[]),(2179200,[(1,0x0,0x1037e30dba6)]),(2277504,[(1,0x0,0x36db24c9dbdf02)]),(2172032,[]),(2270336,[(1,0x0,0x4859826)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(2114688,[(1,0x0,0x501d3df4c320a)]),(2098816,[(1,0x0,0x6c8a1ca)]),(2197120,[(1,0x0,0x30212f6c21da)]),(2111104,[(1,0x0,0x237ae25a)]),(2209408,[(1,0x0,0x1cc9c86cf829f0a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(2180736,[(1,0x0,0x980df7f525a)]),(2279040,[]),(2359304,[]),(2129928,[]),(2101256,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(2113544,[(1,0x0,0x3634b5d316daa)]),(2097672,[]),(2265608,[(1,0x0,0x1ba286)]),(2277896,[(1,0x0,0x120cc98a)]),(2131464,[(1,0x0,0x9ab7210a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(2102792,[(1,0x0,0x32818c0299f02)]),(2201096,[(1,0x0,0x1c1b40c1c2)]),(2143752,[(1,0x0,0x5013252)]),(2115080,[(1,0x0,0x1157288dbd80a)]),(2213384,[(1,0x0,0x6614d2a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(2097224,[]),(2265160,[(1,0x0,0x13bba7141ca)]),(2277448,[(1,0x0,0x101ec3d1a7ba812)]),(2261576,[(1,0x0,0x9c8c52)]),(2134600,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(2146888,[(1,0x0,0x5069b36)]),(2245192,[(1,0x0,0x9c5012)]),(2098760,[(1,0x0,0x293d116dd2)]),(2197064,[(1,0x0,0x4cc9a2)]),(2266696,[(1,0x0,0x4487141a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(2111048,[(1,0x0,0x6d884316)]),(2209352,[(1,0x0,0x1b6a6dca)]),(2278984,[]),(2162824,[(1,0x0,0x6c2c73a07e39e2)]),(2261128,[(1,0x0,0x1199452)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List ExplicitEntry := [(2134152,[(1,0x0,0xd80808adfba)]),(2105480,[(1,0x0,0x2444812)]),(2146440,[(1,0x0,0xa316d8a)]),(2244744,[(1,0x0,0x6a0898a)]),(2359944,[(1,0x0,0xa67c05aa1a12)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
abbrev c7g10 : List ExplicitEntry := [(2130568,[(1,0x0,0xf0dc42812)]),(2101896,[(1,0x0,0x160cd02719fb46)]),(2171528,[(1,0x0,0xc8342324a)]),(2269832,[(1,0x0,0x1b6246d1e)]),(2114184,[(1,0x0,0x603e1f23023d78a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g10ok : ∀ e ∈ c7g10, c7valid e = true := c7good c7g10
abbrev c7g11 : List ExplicitEntry := [(2098312,[(1,0x0,0x23236dc2)]),(2167944,[(1,0x0,0x1b6fcdc2)]),(2266248,[(1,0x0,0x15adba)]),(2139272,[(1,0x0,0x4e2c9eb6)]),(2180232,[(1,0x0,0x2818a8daa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g11ok : ∀ e ∈ c7g11, c7valid e = true := c7good c7g11
abbrev c7g12 : List ExplicitEntry := [(2278536,[]),(2164360,[(1,0x0,0x13135832)]),(2262664,[]),(2135688,[(1,0x0,0xc1a7fa04daa)]),(2107016,[(1,0x0,0xc21432)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g12ok : ∀ e ∈ c7g12, c7valid e = true := c7good c7g12
abbrev c7g13 : List ExplicitEntry := [(2205320,[(1,0x0,0x26f962)]),(2176648,[(1,0x0,0x6e461ba)]),(2274952,[]),(2147976,[]),(2246280,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g13ok : ∀ e ∈ c7g13, c7valid e = true := c7good c7g13
set_option maxRecDepth 50000 in
def c7rows : List ExplicitEntry := (((c7g0 ++ (c7g1 ++ c7g2)) ++ ((c7g3 ++ c7g4) ++ (c7g5 ++ c7g6))) ++ ((c7g7 ++ (c7g8 ++ c7g9)) ++ ((c7g10 ++ c7g11) ++ (c7g12 ++ c7g13))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 13)
    (selected : c7mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1003010) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=6) (cut:=7) (depth:=0)
    (prefMode:=c7pref) (by decide) c7rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c7g0ok (goodAppend c7g1ok c7g2ok)) (goodAppend (goodAppend c7g3ok c7g4ok) (goodAppend c7g5ok c7g6ok))) (goodAppend (goodAppend c7g7ok (goodAppend c7g8ok c7g9ok)) (goodAppend (goodAppend c7g10ok c7g11ok) (goodAppend c7g12ok c7g13ok)))) hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 7 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

def c8mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c8pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ ((Nat.ofDigits 10 t) < 1003010))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(2260992,[(1,0x7,0x18260c20153c6)]),(2244608,[(1,0x7,0x1b6c8d803c1f92)]),(2262528,[(4,0x7530,0x3601ff3f9995ccdb04cc2000f505726ad8018ae888917c0303f42769830827e0a18a)]),(2274816,[(4,0x7530,0x47fb0e940e0e7d1a3360188cf60a4ff6070880e7ce742182b5c3c9221c206140d92)]),(2246144,[(4,0x7430,0x181813ec8d8045c3d936c89ab6a1a860013f9ead0c17af5f149803edbec6c02107d2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(2097280,[(1,0x7,0x1f4f4001907b9d04d95e68806e)]),(2179200,[(4,0x7420,0x287041511d1889c21905f521c83b20517b71ab57a1b6f1e6da36db2)]),(2277504,[(4,0x5420,0x26cc46e1180026af34aaf8005bfeae60feee0661b62d20d98a3df12)]),(2172032,[(1,0x7,0x17d2e870b183a71a)]),(2270336,[(4,0x7520,0x34e94d10cd2f42502683a52a1b0e3fe00c0f5016)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(2114688,[(4,0x7420,0x4c102ba1cb5cb21ba240c00594f12037f8d84583aae112c780d8e7c9360267f626c3e9bb3086)]),(2098816,[(4,0x7320,0x6d034d588fd217e0214f2a40c98f784c536f42192)]),(2197120,[(4,0x7320,0x181c97db9b6e930b57a033011fdfd136c0867ff310c13076ce0024ee168034657442)]),(2111104,[(4,0x7320,0x236c087cf008d3e349b25f647942800a5a5f1505c9e00577a8295aa1b0138fff0c0ff76a)]),(2209408,[(4,0x7320,0x6c0e9e7b3617cfb5520cd81e9b4242800eb37818cd6b456)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(2180736,[(4,0x4320,0x11b39afee25b60a86ccd841d49e891918682ca381308b96c31b107cf02)]),(2279040,[]),(2359304,[(1,0x7,0x11b64b0263f6c9e)]),(2129928,[(1,0x7,0x1836c5001107446)]),(2101256,[(1,0x7,0x8ecdb6d92)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(2113544,[(4,0x7410,0xc36f4daa102433fb0968daa21b682006657fd1836d0810f3a85a)]),(2097672,[(1,0x7,0x89056527f12)]),(2265608,[(4,0x7510,0x655e0099bc1d41806347e21b64a36f53028dd2530439f0a)]),(2277896,[(4,0x5410,0x97ee026adc0cd0980c5ffab3604a3c06db261032ed317abf72)]),(2131464,[(4,0x7310,0x4ccb58880a3fdcd9302537800443f23141d293638b8f4b0c1aa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(2102792,[(4,0x7310,0xa0160711400833d924077d7198336b89141b176db24d8080dbcc401eb39c2)]),(2201096,[(4,0x7310,0x26db7734c0488cce0087f608478a0bff8fda86dea985ddf0280819a729f446)]),(2143752,[(4,0x7310,0x9b36dbb684cc76f551801fdfc1cc0c047ec6d9a9c0497ec192)]),(2115080,[(4,0x4310,0x1326ed3622426c029910db7010d926d801f0fe184a4c014272a)]),(2213384,[(4,0x4310,0x281c8d2b80cb9d6cc05a7ed4c06cdd6c8c0843fe948397cc6041f4f992)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(2097224,[(1,0x7,0x10013f7b37162f7422)]),(2265160,[(4,0x7510,0x30d925a2ac27bf206894f818008936383d4fd01a60569bf4218a)]),(2277448,[(4,0x5410,0x5008a630e834400b27a1c827774265001387998509f6ab0bcdf70280a)]),(2261576,[(4,0x7510,0x36fc60e10db5360a31b41cf317d1bb4182)]),(2134600,[(1,0x7,0x6dc88ae)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(2146888,[(4,0x7410,0x64553566e800619a6730ad41c803256d04336026a7206900aa2f5a)]),(2245192,[(4,0x7410,0x200d21d2f304920ccdb04804a3801096d051b60cb4f2006c31e0cdca)]),(2098760,[(4,0x7310,0x1900da26d9074580aef61136e9a36f950ac623c81a)]),(2197064,[(4,0x7310,0x36e02f3768213140461f6fb561a51cf8800d8be9995743358146f40a)]),(2266696,[(4,0x5310,0x372615c6ca0d4dbf306ffd43d36c03f5b18869da3e0cb7436)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(2111048,[(4,0x7310,0x48703a2c2054b000cabdaade26a00c185e501b88ec6192)]),(2209352,[(4,0x7310,0x36dd3c803fe1690a64c8bb9c398434e02307dfba5260906d102086c0a)]),(2278984,[]),(2162824,[(4,0x7210,0x621f10320e6047a6e54014474032c0605d0083be8e8332e84504c38752)]),(2261128,[(4,0x5210,0x6c3f2ad3c8f7e62d36422849575a18c36c9d372212)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List ExplicitEntry := [(2134152,[(4,0x7210,0x6db2d06e10db60613df21aa5a7cd0d9022)]),(2105480,[(4,0x7210,0x1b6f8409ce98366f0016ff19083e33fcecbc80ce27486db9301836d012)]),(2146440,[(4,0x4210,0x141b00f29cc58e9b840cc89ffb08a0758d881043a0114182609c9e66)]),(2244744,[(4,0x4210,0x6db36db7e8436646d126e8d80511e89b6e876da32)]),(2359944,[(4,0x7210,0x18f0d82e86450c061c7905098081f4244c2b50201018a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
abbrev c8g10 : List ExplicitEntry := [(2130568,[(4,0x7210,0x1039fbb0060511d0686218d8af19ccc5eae9e88dc8d82)]),(2101896,[(4,0x7210,0x308b869c6c10db6ecd20ae67ad8e03609106c32)]),(2171528,[(4,0x7210,0x1394831963dd1e9a8140a46e7646808da2233332bb6c02)]),(2269832,[(4,0x5210,0x60c588dba44c4462a6f51b1dcc25100429f9122f3002)]),(2114184,[(4,0x4210,0x1b023df61519e3d8a144590c1f6037be9560a0cd40b7a111cd422)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g10ok : ∀ e ∈ c8g10, c8valid e = true := c8good c8g10
abbrev c8g11 : List ExplicitEntry := [(2098312,[(4,0x7210,0x6dc9603d37f432630050c456bcc299360344eb03a28324c00c3bf26)]),(2167944,[(4,0x7210,0x8dcd61e960db2362983b6fe6430ff4b450e500815a02)]),(2266248,[(4,0x5210,0x3fe7a0c25273a611ced80d73a1cc1c203d1b0d55cec52790c4db2)]),(2139272,[(4,0x7210,0x140a131ff21a9b606c50493edba02008fea93950d82)]),(2180232,[(4,0x4210,0x36dd9b61424da0242c024b6c6651c2024c16707f14ede6d99a96)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g11ok : ∀ e ∈ c8g11, c8valid e = true := c8good c8g11
abbrev c8g12 : List ExplicitEntry := [(2278536,[]),(2164360,[(4,0x3210,0x1841cbefcc0e2fb18f209929c2ac3361c248356c0ae7d09b6d1d0096ba812)]),(2262664,[]),(2135688,[(4,0x3210,0x8c9ec31324c1b9df01b56d8da3ad0847fa020c1b62033cd1aa)]),(2107016,[(4,0x3210,0x182666d007dbec6d922b1cd10d888c1d0d89cb482a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g12ok : ∀ e ∈ c8g12, c8valid e = true := c8good c8g12
abbrev c8g13 : List ExplicitEntry := [(2205320,[(4,0x3210,0x11a1b5dd491600ff3f44213a0568430109de6a88cc000ae7f6f4d9642eae96)]),(2176648,[(4,0x3210,0x400c23db674db448c99b24ddd3240c486d540da0ed31d72e86)]),(2274952,[]),(2147976,[]),(2246280,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g13ok : ∀ e ∈ c8g13, c8valid e = true := c8good c8g13
set_option maxRecDepth 50000 in
def c8rows : List ExplicitEntry := (((c8g0 ++ (c8g1 ++ c8g2)) ++ ((c8g3 ++ c8g4) ++ (c8g5 ++ c8g6))) ++ ((c8g7 ++ (c8g8 ++ c8g9)) ++ ((c8g10 ++ c8g11) ++ (c8g12 ++ c8g13))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 15)
    (selected : c8mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1003010) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=7) (cut:=7) (depth:=1)
    (prefMode:=c8pref) (by decide) c8rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c8g0ok (goodAppend c8g1ok c8g2ok)) (goodAppend (goodAppend c8g3ok c8g4ok) (goodAppend c8g5ok c8g6ok))) (goodAppend (goodAppend c8g7ok (goodAppend c8g8ok c8g9ok)) (goodAppend (goodAppend c8g10ok c8g11ok) (goodAppend c8g12ok c8g13ok)))) hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 7 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

def c9mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c9pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ ((Nat.ofDigits 10 t) < 1003010))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(2260992,[(4,0x57078580,0x1816577fa304ddf4b488c6080ce9002483e51b0060d79b36da1b232),(2,0x8777,0x148dc002d3fb1836dbb4836d90b18fa1bc6)]),(2244608,[(4,0x47078480,0x6c01942f99001bc53c130b80b00209ae42936e9846103033656ff3605d471f54db45316),(2,0x8777,0x6c0227e89720d939866d5c3c08d8a)]),(2262528,[(4,0x80503000,0xd9113b48c0ae49ed13005141d43d98410f6e563786f431c4cde8030a7be00316f9a),(4,0x83533303,0x129fc0d95350f105cab7be09b00ae127cac586fc84b26d923f3dce911045d074436da2),(4,0x85553505,0x369e009eff70cc130b5e8b446c16db1661b6fcdb6dc260249f7e4dba),(4,0x77573707,0x11b6e4837216004e4fd009b6c00a373c0d92e0c350e4d8725d7b6ec05237b6f5e6cd5fbfa839b6daa)]),(2274816,[(4,0x80503000,0xc2737ec940494e8a9b06887afb34d1e41e9870032c7d4289b93804ca9e66e6db737409e58bf40a),(4,0x83533303,0x36dd1b00dcde86220008bbc4a00049df8a61434b0004fee97494ec367304277e78aa00e8326f16),(4,0x85553505,0x188a1e00509a28a06c19b00d2de00076afe0eb9d0c536d834dbb502c5600503a40c6de2),(4,0x77573707,0x100767e000b57c81b37cf9b5006c01576d00b30d151f6c90604de43c1863bd1b236cac229ec62)]),(2246144,[(4,0x80403000,0x20cdae9c4007d9ff091ba26e136dabb0db64c8369f37f26c0077e7a2),(4,0x83433303,0x1b7c40b0bbdea2000aebfb646015dc7f911b136df241b268d0d81a860067fa802),(4,0x84443404,0x6dc9b6000bb1f3630c498006ebbfd9c18001107ed436c9735f360a830d343fa52),(4,0x77473707,0x123c9915fa00c0246ff90b49345a469a4986b1f0050b7a05286d08d801c260004bde09b0016b7a0275e00014279a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(2097280,[(4,0x27078280,0x2173600a19e6491b003c4bd936d8ac95840020994f953600059ffc3600c60f248d46014bfa14d366),(2,0x8777,0x3f41ce1218058f78261802a185ecdb2fbb9772)]),(2179200,[(4,0x80402000,0x30d804a6e25370c8c01c7e000581e26d8022d57c1a60124f128001c77e92300477fdd300bf9a78a),(4,0x82422202,0x3b6d18326cfc6608d3db56980a7b60003cfca0a5b013457fe210003d0f9186f59c77a796a0c7131d66ee6),(4,0x84442404,0x11b2e7fa66c481036685bfc8005903fb9c00c15b9120cb47b7e80f8721b3301206c11b7ae),(4,0x77472707,0x4d5d0dbd311f7cc1832601db64f43605802f68e6dc2028ff6c3b2321c02c41c2b6dbaa353e832)]),(2277504,[(4,0x50402000,0x13f3600696f748d8d866cd7b18c9c0631cba80818a6dbbe6d8a),(4,0x52422202,0x4da11b6e9b03cb1c78280de7dda85f2f800c83e220087960006a1c6ca0c2b7b01e2db00e7bffa),(4,0x54442404,0x309c7b002084e02f3d1b26c0092ef89808c3984260d3ed845400551ee18adb011bb8046df2),(4,0x55452505,0x36dd1a13c58c006a3b9130091ddc6db002255fe2306c000709ea222c86da27309333bb8d844ceda802)]),(2172032,[(4,0x27078280,0x6db950011be1e4cd65958007eb90f4d8683dbb06994c81a8517f79b769b090dd9d2046dd2),(2,0x8777,0x20031e2f936c0194bf8a6db6c9801ce09ff6)]),(2270336,[(4,0x80502000,0x24180041efd14fee8d13b03bf11a38302e3e71a4da182717800849ec119241cdabe906bd182),(4,0x82522202,0x236dda2182d803ade00068fd8b2733e000cf7fe987787001e7f439b7691800b93e46d9a),(4,0x85552505,0x6d8008b7f0269b940c5a86008911ee6c1e2ff324d80edbd89b016165f0cc208e8f568187407992),(4,0x77572707,0x1001337fd7a6a8861033275b0bfbc6d36fd90c0348b3ede6c0a65f6c90e90cc1ca)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(2114688,[(4,0x80402000,0x20005fd7c88c00c013fc9b002395e0417300acf840e19b6d8db000b50f8290236646db56),(4,0x82422202,0x10d880fe7899816a4d1bb368bd18e626d194e8d4f73cc30a264320cf3c01087f6c42020001e77aa),(4,0x84442404,0x4ddb98042d7fe26a9d8f29e00a6ad192a00abbdb014d1ec332a766c208d9a),(4,0x77472707,0x92bd01473f6fa5b001945fc9b000a2bc0d80b978d11b11161781a1b766db02ee317d28db66)]),(2098816,[(4,0x80302000,0xd811dfc0127dfe040104479a6dbb086dea4fc46830fbf986b6db6f9295be60bf0d18a),(4,0x82322202,0x13211c93c00249e5364e6ec795661be4a0cd88f141606e5d4374a30079177ba),(4,0x83332303,0x86d8402177a92fef3646da328dd1b09ebb00e608149452),(4,0x77372707,0x36101396d6f3026a1d2603723b90f1f7001855c489a4c0284f46ac959ac00278f5260167fbd6d99f280ec0a)]),(2197120,[(4,0x80302000,0xc183d762093c39130341c867a6c32aa1ce8c5761b32000d79e2a08d4e9890d9ae8005d02e),(4,0x82322202,0xd9ab1ec68cd1b749cc63afa7e70869a3178288d82100bcdd203681a1f002d7643b080066247ca),(4,0x83332303,0x236c5e800042ff9441415e9b9a408e99b877649e1302c3700329e0536810dca),(4,0x77372707,0x1836f90c9b462980db7ec46bba001f2c3e1040fa288e124005d5eda08de2)]),(2111104,[(4,0x80302000,0x6020df64506dd9808379c212f581bcd800eb1ec4db866dbe4c15d25d822),(4,0x82322202,0x6db2a0db0022fff8a21b43602b7ff93382f773741187637a0588068cacc05e63cd6c02),(4,0x83332303,0x188ad1d0600a1760110009337f09e568c198509e001dcfa0437084302d09dd2407eb9fa),(4,0x77372707,0xd81c64c000de3302304050848c00e9f9c1b6c542821ba8d8200f5c4a870e160012d1deb6db00058cf82)]),(2209408,[(4,0x80302000,0x1b6e0f69823bf41d36a0cd336236da9b04dc47639b0432f000aa348307f2bec6),(4,0x82322202,0x1b00163ffc26de2db68250209ee3b908ef80737b1a4dfa331f3758ba8f336),(4,0x83332303,0x30007133c4e475553cea96256e646075bf0003995e0fc96a78055b79851980693071a600594c001e36a12ec02df8f96),(4,0x77372707,0x306354e5360130af07c46d4c1913db22302a8dc7a12000ea9f7591905a00046a7d05abe80049c4fba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(2180736,[(4,0x40302000,0x6c0c56cd866cf7fb001f86604cdb2800d32743346038257327449838d7a4006db56),(4,0x42322202,0x6db6e9362505bd0cd06dcd8016bdbe136dbc31a0390c001169f09b0961b001aabc06d82),(4,0x43332303,0x3dff80247ffecf4da3609811929bf44cfdc691074a407c420004ebf9a48371ab782207f3a),(4,0x44342404,0x6d80541df434000a6aff540210fe82180720f9fc6db4034fe3505341f7620f024a3c041778002297108d82)]),(2279040,[]),(2359304,[(4,0x17078180,0x6db5163740011bbc5b60500fdb9b6da261a6bccb6c5362438fee1b6df2),(2,0x8777,0x7e321b1305597b04c400016bdfedb6da2)]),(2129928,[(4,0x17078180,0x98061bf3054d8043b53e6cd40cffa9cc6c04d51e4c46c121b629b679fb5a02d80d64ed6),(2,0x8777,0x28001427dba86008c5deccc0a61f0980def00172740a)]),(2101256,[(4,0x17078180,0x60542ad8a3607ede000203f062040678546d926c0106fb448300041ffa4c54bfe8137835911a4a),(2,0x8777,0x50033043fa9fb6060790c92c1b6647bb619a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(2113544,[(4,0x80401000,0x9b17ec01e9f8dcc0b6f34861196bc8426818077b3facb8cf026c0981f0001e76c49003880fba),(4,0x81411101,0x1b40ca77b80dbd641b12de3c4c0859e008f6cff7e9810bbde1b60da008433625a002e26b07a),(4,0x84441404,0x2418fd1ad18d819f5361da1631fd0c28e602d6e9646d88802bafdab20983c018f73b36dba6),(4,0x77471707,0xdb66218edb0e56612f6c3a802267ee918304437db36c24fbec374d64adb0d59801dd2f8a)]),(2097672,[(4,0x17078180,0x85c898017130838db00094de2cc3019b629888e6c29b6c9f4c266d34f4862e44f3de2),(2,0x8777,0x2e5fc02f7da208cd3680c09dde3002)]),(2265608,[(4,0x80501000,0x6c002a2fc9c3d3637526161b68ad74967528c4088c5fac4027bfdb6373002394ce66),(4,0x81511101,0x12b303749d834db1c2fef02d8012bff1200879f734d2071a23003991ea6c154bf72e),(4,0x85551505,0x9b3c206033db47ae60c06fd9186dbb62180b4effb31194c0099f462cdab1cf801569b4f10d80016afb3e),(4,0x77571707,0x14003a2f12bc4f7aa08c94364c800156bc121b94a0dd06118c1ee)]),(2277896,[(4,0x50401000,0x6094fc681328f4379b00217fb043a56082126679cd8076157ea201607d8a8db2),(4,0x51411101,0x10050fd8136c00d79f343eb6011b7a29b5065fc2974264436c16249de9b600923e86101f008e36),(4,0x54441404,0xc167fb04c018eebc536005245ee6d13300dfc661447293f36de2),(4,0x55451505,0x396be80006c2f74e0db260439f19b652bda6b8a0e8801838f6c9b07b1e8cd3005cba32)]),(2131464,[(4,0x80301000,0x2740df7e06605ab7e802360641b7c934dd081a13e4d41fa4f4f014e7d8a1cc427fae06),(4,0x81311101,0x8017d3a146d19447436c979ce8000c31e691bb4dbb4c2130cc11360117b466),(4,0x83331303,0x200887c009bbfabed524f7300b93e8664001bfbd10c1a9b60048bed19848bb18485a),(4,0x77371707,0x1b6dbad80da52ff53789253805f4e34c5041a6fdf900f40e104b62250ec6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(2102792,[(4,0x80301000,0x6d803ef7d471fcc14db7861b000565e69b6c0c8000311f744b7f36ea1f6c022dba0a),(4,0x81311101,0x6c019ff7860e516fec37110a6d9b0277b2f83983897491913219a),(4,0x83331303,0x6df2c407270288dc65ba374db74b604645c8339b004a1ff086dc2),(4,0x77371707,0xc9b949ca4353de6286ee2fc3983ae300649dc8a374006b87c9600c47446)]),(2201096,[(4,0x80301000,0x24bf4726043b6600a88f05b62a6004547d8db6e19b0026af6e16dca),(4,0x81311101,0x1a30279140192bbf29b6630600b2b0004a3c4ca1b20c19ad0024e361da00490712),(4,0x83331303,0x4db6dda82c7b75811f3a022823f902a4309fb0022d7d8c584fbc00e9f70a3080ce4386201fdf3682246),(4,0x77371707,0xc6e47091816cee0610e56c5cdad26c540777f606db46)]),(2143752,[(4,0x80301000,0x6c00549fd4d89672b61d36c117f2eb26e10c24ec0002e79ecb1381a364d805bbd1fc60098fd92),(4,0x81311101,0x241b43604726f826db768ab306d9c503c00c2ff81014c3c82d36c41f63540a5807eb8004ffa6a),(4,0x83331303,0x11b008433c90693763084e9594bc28861b7c71d212318d4dca033005b67e923666cc12),(4,0x77371707,0xa1b7c6034ecc119b030d3cfb1eb600a5d7ab8c1b6c4c0603e674dfb100ec0fd826)]),(2115080,[(4,0x40301000,0x69060d9214680181a7c1b07b1e00345f95362b5ddea06361f368f9b0b09d8041242c006f4772),(4,0x41311101,0xc577b0029bf43330103fa7b27034fb800dfbc52836eca0c59b000497f66a61d0d9a),(4,0x43331303,0x2250c866d403ca720c9db6016cf21b02170af3730081b7c080e357ba4d84d5e61a6d8a),(4,0x44341404,0x9969ed1d26024ffbfd401a70e34836d93192bf9a88f1509a260eb19ec6)]),(2213384,[(4,0x40301000,0x86d836dab086f530dab2a59c86c5c860410a3c1278b6c01b242),(4,0x41311101,0x600430bf499a62e7078c2b2f0818b0b1cf015b90fa20245d6076b42863e186f13a0c7bdb8e16),(4,0x43331303,0x8c143f505301c847f1e55ec0bcfa3029c7007ecd43124056b2e86aa1b15302405f78f31a832),(4,0x44341404,0x807ebdb646c20545c88e0db64a031d79dbc80b91e536d9a6db686dfa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(2097224,[(4,0x17078180,0x50d8da857135de01729fc1b6c335bf7f06706dd4059dfa21a05f0fa035b600085bdda),(2,0x8777,0x102a936809b7acdb786db2)]),(2265160,[(4,0x80501000,0xf5e2ab4036da230161c3000cc7c2a86288fcdb68cc5873980000d73f9e2152),(4,0x81511101,0x616a350218300886f9b31571d309ba631ee6ccc10f38009abb936dd1b61c06be06),(4,0x85551505,0x591d1f1b0019ff9264e08d1b6ae8001a64f26203146c20a36dfa40763dec2844822),(4,0x77571707,0x9ecd004366ea1801be7fc081e26082790c1d077d897c7ab6c1260118a9a4a)]),(2277448,[(4,0x50401000,0x36da21cd0d350bf721939b6af984fe760cc986ca0f53008e9bdc55960130b5026),(4,0x51411101,0x6dbd8d6085a50fe09ac089b1d8aef21a60676f364943232a37f7bc79b606c0c93486),(4,0x54441404,0x8d160485360510d0067a46826c0a9cf20099084b4c36c00227fe4db6c4c81fa),(4,0x55451505,0x1200b0db28189fa46d800dfff09a014cb03f50dbf4cc191b26)]),(2261576,[(4,0x80501000,0x26218241d900971c66c088bdaa6c000362f559053600db7e2982),(4,0x81511101,0x21218281a4004887d0da10feb7f4b640502be405643142e0b41645928600221e6304955a7a),(4,0x85551505,0x1b0a2325a5343202241bee2ba18100c19a20173350646e86cbe7c2dc4ca06084212),(4,0x77571707,0x1f43e70cd92607d45801369d0976f462f437dfa42c0c5f45542873232)]),(2134600,[(4,0x17078180,0x305411ce4a0d9609660172e96b3fd052d5e8004d6f07820222300481bff20fe43000b1cf16),(2,0x8777,0x1100a046d926005cdf5762905c837ee)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(2146888,[(4,0x80401000,0x6c581c63e5c69e886cce78f0190a842f6c4a557d04463cd9a2abbc64ffc822),(4,0x81411101,0x4058a056186a80fd7c047aa7f5798299ebb0c230338e00234e362005a3bf695bba812),(4,0x84441404,0xdb6a23d736c56d739b6ca629808c7600d402),(4,0x77471707,0x1960b33009b6dca01a40102680608ca680140c6a)]),(2245192,[(4,0x80401000,0x2d46100b60d06fa4a9b649206940162ba0439d6a0cd50db031e41f903a),(4,0x81411101,0x48325b280a287982cff0004b1e8cc07d46001eddd08a1aa915e10af730fef432),(4,0x84441404,0x2edea12b0989a3d446c5556dfa11b1314fd41d36c0432bff961437660227df6a69f2),(4,0x77471707,0x80f3c6809939238b9a36db62991d6c007ebc5480b4e5a088d82)]),(2098760,[(4,0x80301000,0x1b646c2c93ee936df9a85518c5808c9fb87265f0a57a2046d1e),(4,0x81311101,0x686e301d0008111001bb7c0f3cedb9822001fef436d9246dbc79d2),(4,0x83331303,0x36c8db6d5e6c050bfd019c1b14db759405d6005ece9621816),(4,0x77371707,0x8c5029a76b20605fcf6046367b266d8a054d3529f21e881f98b6dba)]),(2197064,[(4,0x80301000,0x63223e98a6d8222ae0f495defc4013eb62536c0092be099278df1b348129fa),(4,0x81311101,0x1b27c012bfa2cc0da3b069b0051f83cde620fa9d405cc8461047db3442822280a),(4,0x83331303,0x68390dcdb6ed1001087edfa509b81b1c3d29a8568e8ee6124f6002d7b4331c23600612b4b6),(4,0x77371707,0x26f52800aeefd1db6dda906c95008cbbd826dd10011225f4d820d6)]),(2266696,[(4,0x50301000,0x6196e10386db6c51eff01306b032d803a47e10427c4e530cc193e240655808ff4c6),(4,0x51311101,0x9041cde90203ea0dfb9a8232034d8005e1f426d5f082811b4842),(4,0x53331303,0x264f0081fa04dba5ba002d87434f416df464502fdef23e616042842),(4,0x55351505,0x4c67318a23e37e9e54558026268f0db0cc41d4218b57d190c0002987f3f020432822)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(2111048,[(4,0x80301000,0xaa3d84c307a336c020e5f148033adfa30c5b6c344404cfe00690f058b7160063da80b9066c33612c3fdda),(4,0x81311101,0x506dcb01c9f40388085cda51a0fe13eb48db5286ccdb7062835e),(4,0x83331303,0x11b4536dca6c7a95f4108031c11f4730db6c14001e25f68400683a80b1181d802),(4,0x77371707,0x1b60b6c52c00055d7e1e822a4d4db6dca6db734812)]),(2209352,[(4,0x80301000,0x2012d8e076dab310fc30000ebafc246da1b78cf190cfd0230da2),(4,0x81311101,0x61fa7e8205e7b0e59b6c50f50860244f7ba95fda034db6464094ed1f5a),(4,0x83331303,0x87c6d800923ec9b604836deb9b0332fdf2d06441bcc8cc4a),(4,0x77371707,0x10586b003abe8536902768d536e4463279d8404a431a39a0a5dbe50d4c0227d0960d1fa52)]),(2278984,[]),(2162824,[(4,0x80201000,0x300d1aec26e91535e07e605c7c1f4981073e000109789b6c191800cb7f99087b12e),(4,0x81211101,0x1a862bb0da03536d816060050b7f09b1ebb79049b4341f8d3026b600362cc2c6d73cd92),(4,0x82221202,0xc0bfb8009ff28304346216ece8ca809abf6d8db34c4c98c00465d0ca000923e48206c01f4f206300631afca),(4,0x77271707,0x1900dbc698028e3c59060e09b1c86e9ca0f286014af8e439b684da64791a32)]),(2261128,[(4,0x50201000,0x36ecdbf64d14374c1060805724d19101a5b0071f84006cc22),(4,0x51211101,0x36c028c4f011c5cf127046dc2704f3bb2825257e020ce66cd89134f19b0b54ad846),(4,0x52221202,0x401185f011b54db00f0a7d203c5e9c8c331c5be92b6cd36e94406),(4,0x55251505,0x1b6d0da8e7d36004771eaa3287b10d4064a967a0dac91ff50442000251f323281a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List ExplicitEntry := [(2134152,[(4,0x80201000,0x36d8138bfd071112d32ed4e033043c0699246c9eb68f9a1001837abe21831b6005b3c4b660b09a12),(4,0x81211101,0x4bd821fd862191f36ccc017bffc681bb48c3eabefe0c80062380010979b413068cc8da2),(4,0x82221202,0x36db1b03f4bf4866d9ac0631da12200dcb7d86185245f2a10db72211f4b803426ea6),(4,0x77271707,0x310c3e00326d8d50c1357b8078be82b6cd9b09c7c7a1230003abfb538548b2e136298ec1983a)]),(2105480,[(4,0x80201000,0x6d8026a7eadb6e136c003237e461b04401a4adec962d3b800fef039941d6d82),(4,0x81211101,0x10179537a880035df44db442376900be4e1580c7563c5886c039c34e321a),(4,0x82221202,0x117b022ee404404c004fff29860c8934444031df411b60219b5fe9981380bffcd1e2),(4,0x77271707,0x26d818080fc2024d80b50ea12431693dcd1f1003693ff79b6f1d491e86)]),(2146440,[(4,0x40201000,0x1b00515ed58d01ca0067a038ad85260a6e0ca587b054c0420c201167e80057179a),(4,0x41211101,0x8db026d923024960db8446d118035ab611959ae009475004c01a3879a),(4,0x42221202,0x6db4269f015e35066e3209cde336e9180e4befd30c879afc822436b01493493014aefd2),(4,0x44241404,0x6db436cd308d9f9563697680c826d4739815c1ec53669192)]),(2244744,[(4,0x40201000,0xc307ebde7323552339931e986811dcc10ba3b06c8c05727f2460db82c35cd9e),(4,0x41211101,0x33c68db986de26db036dab985e139cc02717e2a2418cdaa),(4,0x42221202,0x1375372840c11b6d8b3506900879f404432582c37d8a),(4,0x44241404,0x1b6e0d5a6c21e9800dabdc71fa376f0c1b06db4460cf800128fa2dbe6)]),(2359944,[(4,0x80201000,0x1b0036cfb300a81a2a61c5be0af19800f60f142cff36f16d801253e4c60db40da3212),(4,0x81211101,0x2626c09f16180c9b6fcd6246c019d0fa4860480ba192008ff9042360115ffc2),(4,0x82221202,0x18266f706da3943628eebe94708ec3b46649dc04ecccf23cbca7743f66d43986a94793446),(4,0x77271707,0x3008119a8129d3186ab1b37cdd91f24086ad4031967409ab6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
abbrev c9g10 : List ExplicitEntry := [(2130568,[(4,0x80201000,0x61dd03608db058707ec045045d4e336d920865001b00b0cf14c0f3b47ed81b785fda),(4,0x81211101,0x230a834f11b6d140121dce6c009e5bf1980853eda3d81acc3467981acfa188031b762),(4,0x82221202,0x204c80090dfeca00035df7420003daf423000ca7f9360174bf822ee6d53604517b736dbc6),(4,0x77271707,0x601e44f25b6ecc04a057aa9b6e151d5bc36c28a072f2a0c7b618a)]),(2101896,[(4,0x80201000,0x56cf6e4d800110fea6c20ee3721c10cd9b001ddbf074c9390b2ea730b4800595eae),(4,0x81211101,0xa0c504bec798511d6920d83b607e147c9c0818005c07cc2476a0c9b00907ed9a03e9d806),(4,0x82221202,0x483005e7fc981f4e60ee284e6daa27ee66990c191399214c7981918a),(4,0x77271707,0x36dc219314ff46c96029cfa396db6ddb0cc3e869cc61831253b802)]),(2171528,[(4,0x80201000,0x278f052668d59b003901ed8c3447a09c980020f7ecdbe4c3a70d420c5f81b62f5036),(4,0x81211101,0x8dd1b0044ff68936c9394c329d1c08016af43336054ebce6c103ec32),(4,0x82221202,0xa5d9981a60c1b8cbd8124600893b0d4da0a4985ef60e2fd821a72cd81cc49c850ec3e020e7b04e),(4,0x77271707,0x1b08016596751824097e0936dcc24bf8003b0f963006710f606dfbd82bbd8c1002bb65022)]),(2269832,[(4,0x50201000,0x280efac00f9fc824c00a53d13606e4c201760539f42336079f60ee62f9b060adb0e6220df6a),(4,0x51211101,0x286c8c0d87941adb141290d235711be9022600c9af53c583d03a57472),(4,0x52221202,0x102b56c20430dd22366b6dca6cc5fee000a85d6d001a17ee5e67a45d825095bda32),(4,0x55251505,0xd800e5df26dbb186c48064ebad6d03a76cd30c0fccf64f9667c05af77ae0db2)]),(2114184,[(4,0x40201000,0xc46957ed9980fb23ba9304aed8002d3e77a013af204d8a40f3711b566d88eeda366),(4,0x41211101,0x21899004347c9403077004abf218b6c191bd23d6c5b1df9a0069fef136009f8fa2),(4,0x42221202,0x181006e8a4dd391b6a40bb9a126036afd860afa350c44357b600b15fca),(4,0x44241404,0xc28d7db23146f80424743103004800e66fa28159e3e82160d8005b67ba6648bd0000a5fe0c315933b9037e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g10ok : ∀ e ∈ c9g10, c9valid e = true := c9good c9g10
abbrev c9g11 : List ExplicitEntry := [(2098312,[(4,0x80201000,0x320646c4c4f00179f2384322362900fa53ff5b6004097924db14af0255752),(4,0x81211101,0x88da866db983cff002c77f89ac057af8e0176f61b24003a1fa049c6c4a),(4,0x82221202,0x740403c7d8398133fbb6618099968650dd02066236893c268e),(4,0x77271707,0xd3208c7906e92811f28c00c24fa69b68d00451fbd6131f0129b0808c23cfe900a)]),(2167944,[(4,0x80201000,0x50c027ed3edb035dd150800e39fe26db26a16024bf52204dc006f11ee6db26),(4,0x81211101,0x6daad80030bfc260588cd40d208d14dd3204e40920253e00515b006d8a),(4,0x82221202,0x140cd8014327b38317f00fe09e6d1841a6d87503f23ee70f98e9022a0046b39065821d2c0011773a),(4,0x77271707,0x4c4d1b0303f546c3ac801c673da1b6db746188cee68cd100781b85f24aae004e7742)]),(2266248,[(4,0x50201000,0x28c7bb30040fe69b005f4fe2c000427e2cc36db0c1b60cb99a005647ba234f446),(4,0x51211101,0x4507646ef1180061f781b60f501b47a0843266c002c4bd16c39f8fc2006),(4,0x52221202,0x47c45ec864901c71e16c900bd856399eca0230c849f76e264f00c83437a36c001fb782),(4,0x55251505,0x4800fa74427d18065ba6328002befcc805cc4f25305526c1051bc007dcfe958361fd0759400db003bb9e2e)]),(2139272,[(4,0x80201000,0xc1bf282135ba726036cd421d81ac994169858ac025668ad80ee0e7a3f1923a35b3539f1a),(4,0x81211101,0x6c6971e7ad36ed118006bbe4413968bfa43078201c53e7acc3cd0686202),(4,0x82221202,0x1419430a000f17c1982021d0910c00b50f8a6c0472e3ecca06f270cfa8c0758f0a),(4,0x77271707,0x3b9d1aa609807c3bec6818a62a7ec00653a491b2770974be63557422c0d82)]),(2180232,[(4,0x40201000,0x1b00393fa36c899d1b12f3a0135029b6da24c7bcc140f1cc8c6008adf82),(4,0x41211101,0xd83249c204283e4da40843601a572809302d3f7423d7325430016afe2080017cfb96),(4,0x42221202,0x46896668028dfecd3600322bd4d8309ef3a6dc1460ccbfd0150c8e898041eec42),(4,0x44241404,0xd60c4d81a75fc3a19a8438f8440257fa09c800683fc460085be130337fc2601257446)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g11ok : ∀ e ∈ c9g11, c9valid e = true := c9good c9g11
abbrev c9g12 : List ExplicitEntry := [(2278536,[]),(2164360,[(4,0x30201000,0xa061846d002608afc878340e58727e0096afb1500427d0cd800b27dcd81d7ba32),(4,0x31211101,0x391a64f33b0216e86c9b6cbefd23c0f5fcf002f52f464c0e539f42c30565a7250c0c10fda0a),(4,0x32221202,0x11877073da08bd808bb90f7880886e0023a7473360c7c47476dbe4a3d80ca74610fdedaa),(4,0x33231303,0x6db746db44d4426db76603e374230bbbe80504f37b0136d92)]),(2262664,[]),(2135688,[(4,0x30201000,0x8d888dd989469800407a40437646a9800c5cf94db446cfe151b36),(4,0x31211101,0x303dad1a98a0c1d19207f13ba0491802edf6dd11b1120dcd1236f0db36),(4,0x32221202,0x10c002e4f03380321b237604c0636e814d6a77cd9983573081536c9163f9404200abef3002),(4,0x33231303,0x280004e1e62001145e69b7ad0092bf6a3fbe6d4c015976a83607c820378b002a8d6046)]),(2107016,[(4,0x30201000,0x1808df39461802b2f2536d080060df693d7409a1f631e4d8dd00a),(4,0x31211101,0x1b6d1db6698965f459844b7b04db00d7627d1b0bef6e682f937109026),(4,0x32221202,0x32d9bea109b1eabbccfcdb06608e2adf09942d6c016cbffe1fe9b6a2e6643b6),(4,0x33231303,0x8609f38f90f18013d7b110441bd1b93600c3f47434b738304f3bdba79b5ca1b56)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g12ok : ∀ e ∈ c9g12, c9valid e = true := c9good c9g12
abbrev c9g13 : List ExplicitEntry := [(2205320,[(4,0x30201000,0x36b0d0604253b129b6010dd36004eb3e8901f4003e57e3e601567b0cd813f740a),(4,0x31211101,0x14182239ee0db943f6b9042609b586d8c1544eb7a0169e6004027bec4a),(4,0x32221202,0xd9011f616c2981ed85ee88dbd307236848206009a7f6e9180045ffa7c67bfa055b6db2),(4,0x33231303,0x90169dd824e975036401418f35b0288ff4146fb9e6e1807f8917bd798c7de8c6da2)]),(2176648,[(4,0x30201000,0x43dcfed47bb8179f4230f09b36450664ffae74c0afa7846113b3807a1e),(4,0x31211101,0x1b2276eb4e5b6c9340db620f174366d8005dbe450daa506119b602875a0a),(4,0x32221202,0xc360844e0016068c43e3fe003ddd1e281f5b9078604584d21501b4fb50318769180d61f280858192),(4,0x33231303,0x208b868c1457be4d8046d7e0db6f150db0102d52ec133037273943615b377a6a)]),(2274952,[]),(2147976,[]),(2246280,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g13ok : ∀ e ∈ c9g13, c9valid e = true := c9good c9g13
set_option maxRecDepth 50000 in
def c9rows : List ExplicitEntry := (((c9g0 ++ (c9g1 ++ c9g2)) ++ ((c9g3 ++ c9g4) ++ (c9g5 ++ c9g6))) ++ ((c9g7 ++ (c9g8 ++ c9g9)) ++ ((c9g10 ++ c9g11) ++ (c9g12 ++ c9g13))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 17)
    (selected : c9mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1003010) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=8) (cut:=7) (depth:=2)
    (prefMode:=c9pref) (by decide) c9rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c9g0ok (goodAppend c9g1ok c9g2ok)) (goodAppend (goodAppend c9g3ok c9g4ok) (goodAppend c9g5ok c9g6ok))) (goodAppend (goodAppend c9g7ok (goodAppend c9g8ok c9g9ok)) (goodAppend (goodAppend c9g10ok c9g11ok) (goodAppend c9g12ok c9g13ok)))) hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 7 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

def c10mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c10pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ ((Nat.ofDigits 10 t) < 1003010))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(2260992,[(4,0x580080950900,0x2612edbf20e21b24c94730068b74628687a5793b10981ddf46c6c03ab89fb6283000e0a079332260ff47a),(4,0x955905980880,0x1b6001015bed10dd2458a60031ed844db6e9bc0efd5e000089ba842d813dc58000cadd814430ee93e00056d740900ae09f00006ac79a),(4,0x985885585085,0x11b7e2ede908487ded216a00003341e0506c000c24fd4db25f9c6b5055300051e0fb56db0185fd80059ba3edd40083ef800042efa6),(4,0x907707507007,0x4104504fa5ab65a00a60fb5541003ee83504518bea48ffdd9b0074bedc32bb68adf37008c76f0000e75a19005a797daa),(4,0x957757557057,0x40fb580222d60940ee07c0022e31ee91b4080340f4423002841f6c6c1c82fa153600ffbe000751ff2c7f178000acbd82),(4,0x977777577077,0x6180a3739412cc2c4bc002af6107b36001d4bfc160511e06ba0a1fe50271fb6e61a347ba48173fb786db46),(4,0x887787587087,0x261f883d68e8d84672f344c842fa87a0ed232f2dacb425b0118dfffc21e26c007667aad800f2d478a)]),(2244608,[(4,0x480080940900,0x10dd6e0dbdfb404c013ff7fad90c7f442e9c9810ca003ac70000511e4fe21cc86f2f99d1a236029f2f8000109746a),(4,0x944904980880,0x36002767bf55b6d800031ebf1308bd80212d862b6c00018d7e2e6e86cf6c6d42c549601b0b00044dd804c1073a377c83600777afca),(4,0x984884484084,0x86cc46c00240f6494000506df13600d43f609b07e3a28fb640001976f06456e60070f77fd200491fa12),(4,0x907707407007,0x307e5e00227d4049800525037ba208393fcfb0550bb21f26db145ba1f216917bc028eb5054c0c0f61d2c1d2d3000871fa22),(4,0x947747447047,0x18bec3600036e1f8440028b17ea8f3b8001886fdcd8088b00106610030de3a0015f96bcd21c743001588fb04cc00da28dc1b9b60093617f46),(4,0x977777477077,0xd83be5680d060003ee99f0a8637a6f4000004d5ea451f421e55787a183f11078fe9f43843682310d800f7c4d054d81c145d8f44a),(4,0x887787487087,0x6cb3e8b46491905bea380065d7f4224005be7b2646c5f36c002522fc31db8d8066037f8dc245a29a00091ffaa)]),(2262528,[(4,0x900500300000,0x1363b1bb7a68c181bcf692ea4843c7460236a9183c01274ea0e30dfa187fedb6690267ee00389e505a),(4,0x930530330030,0x2382e001a89fc6cbadc3da02c2ccc206010c3456bc00042fb508443d66d800821eed360008bdfb1116fc0000671f66),(4,0x950550350050,0x5000ccc5fb18af5bd401283601c2be0001359f7346ce2262e0000aa3464db2080020a60001db7f2db000425e29b000c8a5f92),(4,0x880580380080,0x9b726c81699b78000106747a409452c0030736c1186f5fa04880338e8c880407f6f18607cc000203f71b7bc1d26d7da2),(4,0x903503303003,0x6d93de6c05247000212d41d90052f600061fd0660babc00229fef9980f5b800cb9800019361003b5159e01941bffda402b99a1920c14f87e0000c934d6),(4,0x933533333033,0x2330660654db5800685c0250d4f6a980ce5ed99b6dbd4d85bf39800106fea18501096f60c9b6c350aa1a106d664300016afd2),(4,0x953553353053,0x143b30456e419221818bc16000062bc80b46d80006453e91d91e7ecdb0000d4cfc2141b90018216ff23001537e4e),(4,0x883583383083,0x794f008fbbd814001c37fed2016c93bd8c3056706000bfa1c8121e63c00f43a6180595ec51b7f82d1de001602b49361d1d4ec5a),(4,0x905505305005,0x41db981127c00058f7c210273536065cc0059fc000119790248a1646d5cd8012a5c0000f17cd4360005237b56),(4,0x935535335035,0x18221f600f6eb8000167fc36009ab62927eb62759c0083fd81a6005cffd8bdb003dac000b3fa054db60002a5fdadb000e87edea),(4,0x955555355055,0x3466787c0f409180034ef6ca60ff7a4b4044ec083f1a0000c83f2b4251763a3a6c00a2ec7ddcd8007487aa21b1a226afc80a),(4,0x885585385085,0x30a4f008bb5070423a21e1025fc0003e4e769800ebf7a05360034fbed652640019bdde291b6c000d8df0c3f1c83b6),(4,0x707507307007,0x1a1bb518010b4ee0fcdb00810fd8a706db4581a51e00016a4f444610487c00069dd851b601eb7c000b23d1ea0fc87dba4c000a3afeae),(4,0x737537337037,0xdb6c480770361d36db6d9b503eb830055c66e02cdb01067a388c6ade1a639b0008ee3da0810981fcfd2),(4,0x757557357057,0x1b83a14d8002ec26102ac036470053ad8a4a0c04baa0f161676ec5225a346dea6014f79fba805707472356cc19a),(4,0x777577377077,0x4da2460aaffec0a4607ebd800159afb0c005fdf6e108bb4463248849d400c56e8600440b7eb3810000d8deeb606d906ffa)]),(2274816,[(4,0x900500300000,0x206cd3001a35f0980641840d988196c57ef2730260d1b3363d042e7a7a62a4fce9a8417000e12fd2),(4,0x930530330030,0x200122be0000737fc401675d06cd800655f27a0166ef3d153650b5ba066c5acbd0017889a78040fb0000b579e2fe),(4,0x950550350050,0x988ac3f0003fc3444c00c30f5084db786dba6d801ca6c0002d53ec8c602efcabceda6ad82717f402),(4,0x880580380080,0x886105159d40d240807916100a6dc03f5c006e76000172742a98341b8005c6ca0710d01201b300017cee02ba06d83101b4d835b00048ef06),(4,0x903503303003,0xc51efc0028df45b410b56eea0c840001257e4196fb0007e179a60687d418880303c87c9b048e5dd1c6c017870002d4744a),(4,0x933533333033,0xdb000ba97ea08ab9b1661801d0f4a686c000871f0cc0419e000491fc98600920dc1536c00160799b600003edfc6),(4,0x953553353053,0x732336278000389f46286c002383e4e6d8408d966a1410db6ab231ef43510c00126a7e298b0e60088e73f28bd085d0667a2a),(4,0x883583383083,0x1180000f87d54680cb1e9d1d1cc9929ee7a11b07ab1e8649aec860054d0f9280859e00d85cf24db00032d783901e52746ee),(4,0x905505305005,0xd8b18773840e983087c0034b8ffa61b6e943587c70017c9f410c80655cdaac3601512cf72cc80c89a60002c0d41d20de2),(4,0x935535335035,0xd801e583e28c138c86293030dc1e841000293f24c236000beaf341642b4048db30f50d9744250000647e6e),(4,0x955555355055,0x12c7460ca4f3a2d6100f7ce63a194d072d64398100112affd66d802a81cfb2002255fa24028df61f2204b50f7086),(4,0x885585385085,0x5e79836c960078e3d5314d169a646c5141850c0f0003986e8362003c6f6ca801257dbc236db96),(4,0x707507307007,0x500041702f76c0368fa324d908d80001b0bdd301a7bc000acdfe180003366fe53608090e2fc2830032a780005c3fd2),(4,0x737537337037,0x22fe4006a698000da2ed05b08bbc005dbb00cd800927edb2c6e601240750a4e0d800fcfbe88010a28f24db60001591f6b6d82),(4,0x757557357057,0x30ec3c01a17a3110007a7fd11808f001072fc0103769b602a570d8e79337a32427d6c0004ff5ff34802),(4,0x777577377077,0x14180001667e307bbb4000083ef8a34060345934c5901a700d192e5176380079c720aa86c58c3332105bc00e876)]),(2246144,[(4,0x900400300000,0x301f22fb34db748049af0008bfec85f3c0643bdbdde63358e0057aedc052ee3c027d7e834db163e7dfa28d83ed95e806),(4,0x930430330030,0x1b6daadb60062cfbbe10d8bb6427314ddd148f3f46de2446a45d6c9a0a21b4ec1d6361d60042efc2),(4,0x940440340040,0x44000768f6646d5304b5d84630002c37daad80761f6ed11b0000a39f4a301098745aa048ebb4242058137fdc002e661032),(4,0x880480380080,0x6104721b96002363edd4310bc0020df67901b5580184380002ccd39509e3fd1b442560578000145faa4c618056460003c6d875e71a4ec366),(4,0x903403303003,0x360217e7ec2365c0ded39360372affbbb60b393f6e986c00fc29ec20114ddea01230046cf8002eef5064509a336),(4,0x933433333033,0x1194f6df180f3fc000bc43cd31d41cdba1000f4bfe9200266f800030bf548d0f60f59edd013601b4fc3eeb1942e0066aec2a),(4,0x943443343043,0x1b02256e82500e8487b166c0017dcfccc3eff802875c8229b6c8d31536ab600093cfb6),(4,0x883483383083,0x779900084e4f026dd809b4d05040ce39b60019c7a00800953a01a86c002bcfbd2836000bf0fa660b54d8644011ec6ff2),(4,0x904404304004,0x1b6d80000a13c4c2d71cd936041739daa18015ba3c936c00251f05b0d67bcd11293013ae60c0c10180fbe0002ee7422),(4,0x934434334034,0x1b6c00037df36c172643e536003eb6000106f89b60959eb0000b99ec1d6dc0f3e557461812f7800d5257d91fff90c0211fffb1302a7f8005a8fa6),(4,0x944444344044,0xc80099d78001337d04c22e4fb6a988e9de6c4436c51b9d8065bb0c961b600008abc558366460267f00039697aa),(4,0x884484384084,0xd19095ac64360861383035f5446e9e8600759bed89fb400906b77a1b62411bf7452601979a40c18012b53fe2),(4,0x707407307007,0x50130bdb14c0048c7c23fe4e6cb6da8c0c4d1bb368c0e7157459b6daa6d9180d0fedc2),(4,0x737437337037,0x206db95b60005597e08c1810d938000687d40998ae0469b0c19886fd36c0032e6df48fa07a3000074df030e611800311d1b2),(4,0x747447347047,0x4009b42f6a9a06e8577cde3312dbed192c7d41b3367da8273766013869e6db62e),(4,0x777477377077,0x43092b3e000633f63cd8285bb00b50c446e9b6d8a820ca681cd8a30c00025bff5661b2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(2097280,[(4,0x280080920900,0xc36da3300142fe4e62926e001b93425308c65dfbf4d0e34563956c1dd4c7e9646db566025dfbd6),(4,0x922902980880,0x1b000841f0b421a4bcc930a26b800275e636da3286da3444c5256432420055078000b3fe18c3c6),(4,0x982882282082,0x4d88e21febc8d801d57b668f341800b87e010c028e7be5a46f26c8e8060e8bc0066fa7aa1feb90db936d8a),(4,0x907707207007,0xa1b04eabcdf86c02c0e000c3f30d74c2b73b8002755b16cdb6ccd80a2bdba26e5100b627c000436b509020db1f2ed95f5a),(4,0x927727227027,0x3642aa99c24085668c536c946181e7b000042ce84db00b866bd0db05a51b980250c02fb55ea9a038004688fa2),(4,0x977777277077,0x1a3519f9e1804c4d874c076f1ede2824f580227e000207ed722d38001a3ffde0889780b1104fed98293e0001241fe55fe01f0e4306),(4,0x887787287087,0x60293f6e4e0890ded8e4b3f460a6005acb0000a10f84db01d02c1f9986c0656160006dee8749b07b6e136348da2)]),(2179200,[(4,0x900400200000,0x89bc0000c3fdc80160a9ff5416fff90dcadb66e60bb0682236c90534742147b00001a879a),(4,0x920420220020,0x3a1328000d8b3c9200031cf9a6d9b5432f29b06634e000461d1130d8003fdeec80054257d910c2e56009eb8001aef3a),(4,0x940440240040,0x4db70986c002ed6fd4d80bbfb000133e5010860797db0000517b00ca000e9af64900d01ed1a6c0076577e664000284f82),(4,0x880480280080,0x3153d7001f02e45b600153eff24c0fef80097b30365cbedd26db1010000e278000b039d1d89b0f8a1d2),(4,0x902402202002,0x600b5868ed180154e3c9100445c8f03038b360004b578d086f0da4cbeb000159fa19b0041bafb72feb18000882f0000234f46),(4,0x922422222022,0x10017eba962273c0f7129de48a00043a5ffa218b8d15d18b2f93d1b75a84db2033ee7e78b1dcc3ed9a),(4,0x942442242042,0xc44ade0011f7d10b4fa1802111f44c128139cd80464ff266c000d07f463f601c7747e9ceb802f1e95f0cd800113fea),(4,0x882482282082,0x30852fac50000d9afb679001b81f62b6c00a6f37829b6d83e86d818c35ed79a8010131fb6c000573792),(4,0x904404204004,0x101fee66db02e5d41a2c48a7b6c6c1325d1a24603f8b2c2031d4730105a5f074c008efe083f679802),(4,0x924424224024,0x6c000263fd6c360c32e6a00576714f620461c00837a1360105cc000537e41db6c007dbef120438a0cfb9a2e267f43e6),(4,0x944444244044,0x1931c5800f2bb89005e7edb047a3e6dc867bd1bb902607fb60008d09ff7b0f8cf4354c82532f0000647ee9001cc9edf2),(4,0x884484284084,0x6d9012a2fd8000109f43255650000193bf84dc295bd1d8a6019edcda3234d8744d5930002affc8c2abfd80005c27ca),(4,0x707407207007,0x260048b3fa650001957838a0640cd38009f32e6240266bda7ea6c6e42c004a63a5612c736c5306bcf80016493fd6109377dc2),(4,0x727427227027,0xa0424d780c0326f7cb6de08d172260a8b5edb5175680003727a26c19b3d8003b9e8530dca),(4,0x747447247047,0x44685e516e121202f8d4db00329ffa486dfa1000c9b000503ee8d8003a03e69860193159e6c0234bd82),(4,0x777477277077,0x1b6c16db27303d8001c4fd0d801e89ea9b00093dfa103e602036c0007b7688e4afee000055d7f76748ae0001c61fe2)]),(2277504,[(4,0x500400200000,0x1010dac00131f48f6790db2683b6b1cd8742eaf6dc26c000b65e26ec0b04db0027e93e54955d800c7b95c28fae0008987fb2),(4,0x520420220020,0xdb786d826db0002ed87d260989160006c5b0d18801fdf000173fb02feda360980601f72019f6bd92),(4,0x540440240040,0x43309672ff0000420e5234161933000088ba5186dd2013ff02661b95b6ac2fde6d9930393f5f12),(4,0x550450250050,0x21b6f198be427279be0470b6c0000285ff3662b230004acd82661b07c8f391081809d7c0000fbbe6b098fa3436c000306f46),(4,0x502402202002,0x28df8010bb00032dd04c00b37f74e10e51e834be746003a15e49b6001352be89a48d0015c1fbb38cf97b00026ae35e842c3000c85f72),(4,0x522422222022,0xa196bab60011db7b064e07c477039b60099b15f44db0a2c967522329806347435365a81f3025400e52bdd8a0dfa),(4,0x542442242042,0x3031dfe8d9604fcf801aaec3e53676af1c000c43b8921013226e14c277bf9e9b60d28e00006effeaa1b2394d2d1442819cbbe8b6),(4,0x552452252052,0x58302567ec1ad803e607fd317c430006dfa513205ed67fe35b608cffdcfb0e26c936d89360000420f96),(4,0x504404204004,0x60790bdf1c2b1145c207c9b6c4db146020c3c0001d1789002f6ddfa9b6c8c5fece002e28ed6),(4,0x524424224024,0xeed90d800719fc45062920c05b14cc09b6d8336c005b3d7d90510d1b34e85a7a850cc00d81607000aef982),(4,0x544444244044,0xedb80006cc7f9b20ff0f3269b666d924db005447fcc9000577b000137ae878cb79b76a30962173a),(4,0x554454254054,0xdb642f3e25a9c2638193a0a7d6d001b23ec2a1645e00353fb536c065d9f000bf22e879b6162e1b3dc4301559f02),(4,0x505405205005,0xc6ffd80326b8404206e78c1bd1e2c78d0002da9e2db000d4ef8b1004cf7000509c230c00e40bf2f2822ef68555f3f1a5f9f400001ab7ea),(4,0x525425225025,0x1b6101098e43629a27d40059dfd8a10df9b008dbcc9b626800042d3e2fa604498417300189dc2e),(4,0x545445245045,0x1b686d80001a07d5e9807a3f0001e0f30936c02cfd7e4c4001f11f131145ed8ff3f1001163b0490dc2),(4,0x555455255055,0x6d0647c0078039be4db066d9e60a9b000680f2310da88ef15e3461b6d8c0441f74f3206015225be26c00a28e78a)]),(2172032,[(4,0x280080920900,0x109f0021ff6e64a448003eb9b14100e77b500400b9700049db1462bdbb80003093d936d8c1f947ab9bb6),(4,0x922902980880,0x9b62d1b6ed086c0000acfe66c09ec004f573260e5dfa191b6c1241b9c493076f33d2a6001dcb79a),(4,0x982882282082,0x182b83a8a0d80004c1ec9600407d6a0dd19070009e3e2e4e9cc92001925cfa186c1ee17bd31e),(4,0x907707207007,0x10001a57d51000de95f1467d79ba804842bf54d80018b3fa4420410b3722602b6660d49b24ea03475a),(4,0x927727227027,0x1000bfaf6e146d9ac734bf9d36c0c40bd80167f21f221b00040e3f6248324d9a00f020439562405c00bdfc80000131fb2),(4,0x977777277077,0xdb699299c0001566f6301981edaaa181f373800065ba19a2460012e07fdc264f800cf9ff573602acf47c9b0044bfeee),(4,0x887787287087,0x10d83d80438f6d591b3360c9baf7723f3bd00099013f8af32b99d10936a6db00001b7fba)]),(2270336,[(4,0x900500200000,0x300b7f081a13669c39092e4094c0bd67a03cd80553efbd11f2b0160747c91a016d8007f872ac3469bbc297412),(4,0x920520220020,0x6d800d24bc0000a2b9ca13980bf1f60010421c49b01e59e000208ec21822ee70e2830002829f03292b7800fdbfc5201c45c811b6000a6fff2e),(4,0x950550250050,0x9b007b456fd360099e3dd966ce00e19d196c01d6207e29b6c502267d0ddcdd8150f49b34686db0011a47df3e),(4,0x880580280080,0xdb6d42982f325b6f9a0bb7ed80002c7f41800247d3fd306bd0c00087f9c800949eed099bd811af9c0000ff73100d434000163c792),(4,0x902502202002,0x306010a7c000fc8f3730000cd1ff49b06176b7a801e2545ae8c59b0027afc120da26d801bdf80005ac3dc8d80797e07b2),(4,0x922522222022,0x2050eca7fc56dba23866000c54be530326e510d80274df24d20f910db7ee),(4,0x952552252052,0x36004f5d8e236de220378974fc90263e004a9de9b62517cf70273600307af6488c012a4fe14a035fc466a08e),(4,0x882582282082,0x98007a7f26d9929b802efe65804b1f5b300252be46c3600fc0b00004c2ff736405adb02981d9fac006043702460002861e0d919bb9de),(4,0x905505205005,0xd85d9543b88d34408fb9be8c485f98001b19781b602b2afb4708406cc2ce8c10d82647ae874c222f6001ab9fbf20271960005579812),(4,0x925525225025,0x307a3c0080f608c111270003e9f02832675060b67b51f000a65ed698307d8008ebd89086d819824d984b9180eaa0bad45afcdf2),(4,0x955555255055,0x479e03277691b28374e84a30746e8c005fbe0000267fe6610c1cd0c0597ed8078800257fb1502dd1c0137b702),(4,0x885585285085,0x23138bb643b4400c69f00038d772706e16047fcc000c39b89483004fbb800020cf88e9bcc00018e7c52361c8aaf43606e9f60002107a2),(4,0x707507207007,0x3059fe2fde28b0000125ff59b56c18ba1105ad7800a85f8e6c0070e5ecbc4401300061f72b1386803af573366109e1e0002333dae),(4,0x727527227027,0x2187264306da056e43000438fa5865bec002f88f44d80019d7ed36c3262180027beec22c3b81cda3cc04ffeed40169bb0000747ec6),(4,0x757557257057,0x36c061b6fd3836d930b4be418210005eedbc99801c6bc59b617733aaf436e0f85558000212ea6),(4,0x777577277077,0xd8003fbf7113e8d82684a98040bdce604e05d088c014bffc98a5f7800e6cf2336016c63e6955346c061f1f0000222e66)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(2114688,[(4,0x900400200000,0x800067fea63796e002a838d118004920f95b088d3ee550c0d9bc168fb03e24001913cd401979a6915b98029270c0000b93a09e),(4,0x920420220020,0xc3601705c1f9460d88619a3b1c9b308a7d0d813004037dd2400e8c000c7af35b6db24c1f1bdf10a060f2fd752),(4,0x940440240040,0x286e56dba4c7a86c3606d8000ee37cd36dc0a0da388001747bc19fec0277721ca),(4,0x880480280080,0x3209000676fd26c0457da5053dc029bf4324d80030c60000463f246002177de26c00f566fda86cc0269637416),(4,0x902402202002,0x105355ea26debe982e26c001727303723803360279bd29804907a7a24e8d80d607b26),(4,0x922422222022,0xda089b1c49807ec2c0000def8936f8218002e67d52350a44c86cb03e8f6a6db97c25c6006cda02),(4,0x942442242042,0x1b64d41d0dcc002c2b50048db000f77cde69ae800c76f3ea9b6c01fb93d96008f5a0bea1b114b6c000db388a0e8182),(4,0x882482282082,0x280006defa410b3c0015d7e4c9807e2def5361f1d3d1d935b21802cfa03f5a18b1acd6fe93600f0c3c5b000001447fa),(4,0x904404204004,0x256fb70014327e6306d8a08043528600758d052f773600002e8f1305ef3e880c1c716f0074dc000579e3360010e2fb2),(4,0x924424224024,0x1b017def227d8b906891b689104eb639d31800000e27f088b4002c0f0000b89eccdb0007c73f27230209b8ef82),(4,0x944444244044,0x241f51a9c2602e4ee000187dc688601931ed8886dd305c9d86d16c3d63705e6c113fb6d5d86c000841e2e),(4,0x884484284084,0x3f77681b1270ce6f1982afefb6a842efb648a7b68dd0fdba0005bab9fac8005e7e0000d3fe4db1f9996000720385e),(4,0x707407207007,0x6db6c8db019c3ddf74f07edb70199c2b004149d86c981619f0001936c188c00ca7d93230002969f08409000001747f2),(4,0x727427227027,0xd8011f7f868db66d40c000082c7f2c1374dce1400a374f7536d530661dc86d5f8d8f32),(4,0x747447247047,0xdb17d2000211380005bfc8f32037f07cd4db466d95cbf21e335597400006a67cdf08afe000fd7fe48020dfe86),(4,0x777477277077,0x30d80008b87c3b00797ff1623050d97ec5b6dbe48157830004ebcca4c018f9cc0009ddd8d4a0c4052d38a0db000072378a)]),(2098816,[(4,0x900300200000,0xd80d79800761cc6db26266e8c68e506c4fbc29bc69b2201de73266609b2e37e86a8213060712),(4,0x920320220020,0xa0d800009c3e9581b0000dfbc50c18008657b32ad7000ee87793c816ebc80ad96806fdc013038ff60001655fc416300647a13e),(4,0x930330230030,0x10025ee70210af043de260098f60d0154700001207fa616cfac0e1a54e60004e05f487ed6430002f7fc4306000920f76),(4,0x880380280080,0x48368ade4ec790eff003333504455da36cd0118fb66fe47ae000bd37b160157da000980fc110dae6df9b001bef800043cfb2),(4,0x902302202002,0x6a7e003297f1680003c5f66d0000cd63e460066b1f274d8000893e4639c86df3936d8ac224fdb000097ef76),(4,0x922322222022,0x360dcb26af22836d82985c2f8008ddc26c81c7da36a90090d8d415c5585e0200ab5e284e1a043353e3d8f1b03780064c742),(4,0x932332232032,0xc30017ded1a32db0001e7fda2f3e43706d800a8bed136c411d1f919804293dab41559e8e4c00b180f8a),(4,0x882382282082,0x362177f0003c6e57ec04e91b0498a9bc0259b000238b467d70cc860a6599f9a798151b743366d8007439f8a07dcf002f3fa18a),(4,0x903303203003,0x36db1c3bc2f09cc2b70cf8d503000030d7e0cdb2adc2f6e944a3cdb200f9b000947a1da403119c069a5e000fac2fd6),(4,0x923323223023,0x12022c15f136cda28972a98000fc7b6541b6000042deecd3000001381e2b6c9f36c03a6bdc13eda800052c7b2),(4,0x933333233033,0x31421e009a5fc02edc8669886810c4e395bac04e1080d7b58d835b6d9a1c7fb02dc9bc0614cfa192),(4,0x883383283083,0x4c0014bfbc10d8c1d23600132f7e04d20d76e1fd888dfac007efbdd2682a76d80087bae82583d83406),(4,0x707307207007,0xbfd7436c17b70771ad83054af1310001c27e423648b29a0045884f458cf0bd853e1fdfb6c0804e19862),(4,0x727327227027,0xdb6c0ab6f385202476f2a61266c86e21b6c0008ddfe49860efb003ed49ee2f0ec0000813e1c21b440196807fa),(4,0x737337237037,0x2800d71c001cdf612505f526c0000c9ba5cd80833cbf24c0011a1bd1178761b600014bf93604c54f4a6dbc167e800acfa02),(4,0x777377277077,0x6c0062fede100031ef14400b051e8940013e8f629b0811b780002aee423600d382f844000e7df833ad8033cea6)]),(2197120,[(4,0x900300200000,0x136c0015617b22180028dfdd318f6d1b1b001bd7f6e4db78db0092147df26a1b52323b6),(4,0x920320220020,0xd806012600004cdb08713da2c002a3fbd36d005d35300002e4e05b60001bd1f6985ae3c003d97e16c00711fe150db000a6c3fc86a3a000ccbf16),(4,0x930330230030,0x36d80006dfec93001957f8a0406d59b0004c1eecd9402f90b9a10445ce120568c1776c1c2c424f73139066),(4,0x880380280080,0xd816ed800455a3236db1f4693f90f526dbf2814a53000e27b11180015b4f608600de5caf9b60001737f1799029409643b6),(4,0x902302202002,0x362276c30000465e0372e9ff3cc52000b658000294ff235d0ae60002c7e41d1002ba38000f9b9063836c075bebb5886057dbc0018826c0369435c007e670a),(4,0x922322222022,0x1360bc0778000146f0bcdb609b03af4fbeac4c0b0020ce24280019c55e6a36001690dfb6270e6e89422d8530000edb9066),(4,0x932332232032,0x300e59ed04304bf693dd323636c0006c6ffd4020a3c0000db7e4a1b0070393f8a6da9eb9cf63d9657b007142fc2),(4,0x882382282082,0x3e1e3118071e337d5e10c11ac0f00030cf9cdb605f72f000042fed49b00347e00023fe4500226fb054090ec01dab46321831ffad806),(4,0x903303203003,0x817afda093442000ccbd8080324e80000a6af44800b57307560dbb287b700001fdf36837316fbeff609e),(4,0x923323223023,0x10007ddff3697de7000f4b3918b279800c57dd323003cef7af6dbd12c640094b30fc194060b78000482fde9b0181ab80001f0f52),(4,0x933333233033,0x4dc924679c7a9186c8d801277dfd1a6db8c001ceec00016cbfd241b6e96de09cdfe0003c0d982a),(4,0x883383283083,0x4018de53d5614afdb769b00ad25f040355ac0fa4c004158f13283464160aed0334042c772),(4,0x707307207007,0x118001428f35906c00877fa03a6c06e039fc0c0468bde2410c4d0012811800050fc864f040d800fb7dcd80049df0e),(4,0x727327227027,0x6d0cece1da208fd99836cd9b1e61b1a04a4e3661b001c94fe23606eda69c988f7fc006977a93204556f9f2),(4,0x737337237037,0xdb004c0fec8d806d27ccc65e7800b34c00027f7a9ca2ec70003a7d0191506432513f30002a0db3d93610da5eb159fc183d9a3a),(4,0x777377277077,0x400943c4040c2c450da064a8c1918ac00030fe25001b6d7e1f3817c81e866506c0092bfbd69060727ed81d00d6b7f412)]),(2111104,[(4,0x900300200000,0x173ccc00007ecfd16c0d38c1fa336ed305223000745d29b6f1db00606b80005be740ba0ec4d00001a57fdb6005c4c0003a8ed6),(4,0x920320220020,0xa3da001f1a53f0867df26eef8cf0390003e7fd3504f36d83345cfa35db50a639d8f6b03250c0af0e9f66),(4,0x930330230030,0xd0600007caf310d9646ce8c14d8000d55f4c8008158000e3fa01c600cf6c00455a226d8006a5bfd9b1dafa6000ab376980671f000d1abfe6),(4,0x880380280080,0x136c04eb0d08a1f350d83502df6ed4178f18004f6791fc9b000497f6fdba084a87226d81024a7d92),(4,0x902302202002,0x2180002e67b8220001b57e936c2067f3c83061b0000a7bec98047cf000099beea85087681f6154c1571fe7d371dba306),(4,0x922322222022,0x624cd803e1b42260b124bee9f142294b23b0d8c0d01300065db625366a0368c8d8008aff68cdb0002b117aba1334f04c00425ab5066),(4,0x932332232032,0x2180f0ad8000b95e61a938bd0009ed47833604938d8030de5bfbf044058af00195600013069ca3302a23a1d9b12ff5ba21900005eebc5e),(4,0x882382282082,0xc2843e000a4f9046060839c09b01e6b87c4d800c3ef6acdb7e6d8054fdd80330a3980275e648dba),(4,0x903303203003,0x260002d6f1431cf368e603efce0004135d089b60c474602f0f314a0c00125ff9b0ca008d35fdee),(4,0x923323223023,0x80131fb6366818b40c61e0005a7f060c966001527a1d9f0c73000208f8a6c001f67f9a606d2bc8f0004697c2),(4,0x933333233033,0x280022aafc8cea89b0dd3604eb5da5b9c94d41db9003807eda3576c003a0c7e30c1800e5de0a03ce6d816),(4,0x883383283083,0xc1b200720c6be27b14eed5d874d69b2d4118fa9360002113e64e2f40008cd7a264c5cc0051180004c1ceb600e0cfbe6),(4,0x707307207007,0x1bd822c6e5d2b6cc152f9a6e94db1628b274b90c00222f26a00345bda210dd203e68b6018e5800379f42),(4,0x727327227027,0x20098fff88a0d80b2dfe60ac785f0010c43cc80492f6f528007083db9800db7e68fe990dc1028498009ffa1f2),(4,0x737337237037,0x8c6a860115374f34c027fe810023fd1ed59013d4fcfec8d1a015ce8b79b030005ecd220e186c0a),(4,0x777377277077,0x12c190d81a001808f2b4d800abef6c4805c66ed4c11dd7c001ddabe94074e600470e0000bb7d1cf3608e46d7633fa732)]),(2209408,[(4,0x900300200000,0x1300288be558100eefa3530a04f80033c2f734b91f36c5367a6d8d009832853d8266d9a72a207a9b6d9a),(4,0x920320220020,0xa1b0fe0613a0512f00bcfe54db1dcf6f468728bb1c002d3f6058800384f936049d93df361b55c0004771f26019abedf2),(4,0x930330230030,0x340cc8879cb10a1eec12aaf80015839bb3030c5f682820545e4ec53c6178164ec218287e0049da62),(4,0x880380280080,0x9b62b02c7300179f3024d8c010649ad862980ee1ef98176b9c46c000b97e5f60ed1e0004c1e028dfc00f5bfc2),(4,0x902302202002,0x6017ef800031ebf19f1f300260fb92360066b1f0103358f4a46c069c29e86dbc0bce9f43b360070ca1f420f36f400002987d2),(4,0x922322222022,0x90002c2dc0000a4fdcc5bbd6002caa72286afb0035dd41cb2836db66936d9a692690cddacd8076b13f4db001a0f12),(4,0x932332232032,0x21802d133ec40a59d800530e94c130bd800184dea2300549bffc2236c8d8004c1e6a005496a0081d32b406),(4,0x882382282082,0x1b01aefb6898049f4fb3e4b8c8000ab5800040afc7da8056f05fdc9b00dc9ed8a801c85e000452e245818903fbf41a),(4,0x903303203003,0x6db6223007452f54d8005afbf620029a2c00033579136d53b90f5035b677e4def4285d41b86d805b67b16),(4,0x923323223023,0x610787eb000217f6b3005c3fb64d8601810c8c00011876809436d1cdb00e35b0e60eb790df2831de400029c7cdb6002aef000086879a),(4,0x933333233033,0xdb62f6db03ea4b3c10801bfeff6e830003eded730905a7260155e01117326c00a4b9ee2180c3411f96),(4,0x883383283083,0x31f9dc0103fa6a320e43e502e4cf0000fc74ac43266db6e8761f01456f17fd360053ab000054ff0661ea),(4,0x707307207007,0x50006b90f72302075ea537adb600084ff54062b90c0c1d0bb7fe08a21a0023f0f8650360036cc78a),(4,0x727327227027,0x1b6004e2fb6a404b1d4f501b93db724c61967a4a7060565ee950821666c0002e7d81410300f7968f0311af5a0792),(4,0x737337237037,0x88b800011f3c4c0f6b40000350fb7307838c00084f99cc9f61ae70843646d044f9e049838c85ed5b6000a6fe4e),(4,0x777377277077,0x360032b7e16c06d9a3c750db06a919f4b6c00599eddc711f80179580005d5b16117b46ea64c50a7c029bf000043cfd2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(2180736,[(4,0x400300200000,0x100eebfa00000b7be0a1801675ed590007cfee42563e005cbdccdcdb6b7cf2ec220ba4e004b466089a0c367a7f0000275e45b6c0000f07f0e),(4,0x420320220020,0x8db00013bbf736d8006a3edd416183b0d1e6003995ec8cb79834e9447ecd855615800388712a007ebdb23009eba4a),(4,0x430330230030,0x236d949390c0021078260c3230010e4ec69a810428c00220b91b6c005813e0c2337dd3316b5f0005658000133778869ec000c757f2),(4,0x440340240040,0x1b6c0a52bb30d54608b31f281f2500b8a1d18c091da354d811e9741b60756fc3f110ce246c003bcec1d98083fed9a),(4,0x402302202002,0x8258d1c24300d9fafda6047518002bf3cc9b78e6e21a16e00064df4148d8741acfd12e6db540d8e1bdb66),(4,0x422322222022,0x4360003b4fc5506c18c226808c32da256fcd1a0003423e1308c9e004a5f3b4001877f6c940018e1fa34d9a),(4,0x432332232032,0x6db6af50005089fa22001aa8f1236fd843007bfdeda901758da4a6d0563c53d2b60042ff26),(4,0x442342242042,0x141b02829cc18336e5cc04a0fc00003fbec9024dda0000a21f0b1233d1a0a001e44cc19360339189fb73007b85f92),(4,0x403303203003,0x980051bec4db68881055d8726c0008a0be28549e801b5277fa4289b600095d87cdc61da4618b8e74336),(4,0x423323223023,0x1b6234b380016b73d36d81b1fac000129361908003c1ec3b06d3a374758d0034d65e2b6094945a36c880c5a007cb300287df56),(4,0x433333233033,0x36e0e3807214000443f8f300fc3dd8c1a2237b9b04403ba06c1bb6d9de67a530679d0000d207dbb703a732f6a),(4,0x443343243043,0x187470c86062a8fdfdf22486c008bb5017c429e7e941b000013f7d9b0005b18ffb285d90d9a980008317d2),(4,0x404304204004,0x1801c2dec8db6d9246db362ccf7000a73e3498001da5e6200392e4395430411ce4f166d8a),(4,0x424324224024,0x28d90d9eb360035f0fc4c049f709b68af3b000be239d36adc000332f76807ebc0028df149b6154e2cf893362b7c001645dae),(4,0x434334234034,0xd858a05763d000595ec142ec3a41b26d89d0fd36c001cec7eed87d93a1bc4c4d41b83030c0179b9872),(4,0x444344244044,0xc1831b229bc078bc0cc7983261656d864d803a4bb12f3600a01fb93602f38600016fe8c936c0d8134afdb76)]),(2279040,[]),(2359304,[(4,0x180080910900,0x36dba800f77d93350d05b9a5785609fbdb6c6db64c110f80c8539ec14cf4b6),(4,0x911901980880,0x130004acf8b21862d7fad86710d806cfd700021d7b10b6cd8804c17000605e808bb400ddd38d1182367cca0a3580011d62fa6),(4,0x981881181081,0x297e0886223ea6db86401a0fe80ca1818dafc088dc9a22e41565cfc20e4c615380049bbf9bb6dc2),(4,0x907707107007,0x92b016c001eff4d205fcf2069b017cfbbc4d800341dfd795768c00006a1e2b6cd3055f747500970046061072),(4,0x917717117017,0x600593edbb50c0944fc49b00ef3413c8ceaec13983067edb3441011b934606d28f6300136abd04e),(4,0x977777177077,0x286014ffd78941b614ff21d6936f5b6d8309bfe14db0001dcfe1903fe73000966d87443666c01a1ebf83e),(4,0x887787187087,0xa330fd8c003ae8d34d20928e79094d8928fec878b609e3fe94d801008fe362a37b7b3632478045a6a0ee46d8000b09f76)]),(2129928,[(4,0x180080910900,0xdba48361b353f283d092f8051bc44c004163c191a78085da83a28be60a440b3f9100c93c00249f5710c013d7dba),(4,0x911901980880,0x300773cc9400fbdf0001cdf924001003ec5e033cdb0293240d960d428a7f3a1e9f21b95e5c7058006217a4a),(4,0x981881181081,0x3600019cbe16da32ff64355071ff240d18000a71f14c02ec7d91a1c33fe0004b1cec401512d08c3901edaa),(4,0x907707107007,0x1b60004e6fe1959781637f384db6c56d9e60ccc6a0ee90061bf0015d4c86c16d89452e504a6c02ecad28db000303f62e),(4,0x917717117017,0x6c0032ecf9095fc0008bbdda9b648802d43d14e6847e7ba236df39b6d05abcd92),(4,0x977777177077,0x36443195d46c0019aff3652d346f13201ea39800137be86a6015b3c05b7333f440126ec0016ae9e8600b5a4c6fe2313847d8a),(4,0x887787187087,0x1273ce821826033fb9bd0800ffc712283624616addb1c867bf600157ff04012c379e6e)]),(2101256,[(4,0x180080910900,0x184b46d5980013eb0002fdd827236dea60c0aa958000aa39834088df88c8d9a60f4da36cc604014f227462),(4,0x911901980880,0x6c008e2f7061234d8002287a4aa0e347b5043601fa5feaa03d0f3b28011e5f5fecd8005183f446130064da8368e),(4,0x981881181081,0x98000bdde46c8065801337e249b62c0da244c8a180ff8dd29404645d2400d4760004d4d806),(4,0x907707107007,0x411e749c4fa8394dec09694fa59801faf43398366f02443a7f4c06a3a3d69800627a7dc980aabc7cde),(4,0x917717117017,0x9b630df29a0e0ac17a10c008bd800221ec620004e1ee821b68c980ac5f000472fc4d8334761ea),(4,0x977777177077,0x65945d41b63901fcacbd2c60a066b3fc83ad8001557f5242a79470001194ed30080038002bb73a22223006f1df46),(4,0x887787187087,0xa1800293f665000630e04db370aee0002f3f6886d40b36d6086c00ba527b26518fcdaad8147abd8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(2113544,[(4,0x900400100000,0xba330686db3fa081136468d1302f000bc478a6c0281f7de2c175780c7e6ffd4db0bbf0fc890045fdf02),(4,0x910410110010,0x10a076321c4207b008f5b069e630a3d0f15069bd79b15ca971781b00939f00027ffc58593a372742bf21b0ce),(4,0x940440140040,0x1b0003d83e9a8024d5600075774a506c08c7b9dada8dfdec0d46621c866db6002ae27aa6d9199b036cf3f7ee),(4,0x880480180080,0xc3005b7178104743d7dd31836e9b89a88e000b334b4c0369fdbd51b004448f566d8b4040fb001b7b9ea),(4,0x901401101001,0xdb0011365e41907012e3444d8052eecc090bc45a396415ab7206218050d0ffb4da6c52573200003aaf16),(4,0x911411111011,0x365011837fe05b0037e27f53005b3f3968f2037d273e34403096c000be9987840007b8fab980281ec20b000713e000439f0a),(4,0x941441141041,0x6d8014d5ff50db54db0002f3fe588dd9e0012c9f46811c7f6c1005ccf709b680f18af20667759eda2),(4,0x881481181081,0x1b6c95009f6ec002633e54400e9fd81b6ed8a001d17dfc5b650c7c5000fdf7949a2),(4,0x904404104004,0xc82a4d800009fde46d8000251f34d436d12024726000de784189b615c9d730200537c20a49cc5f1d21750c6c0183be00027f7f2),(4,0x914414114014,0x808f15c00040aed12bf60182d6d1516af800465f6610c002107b04000343f9bcc8822042),(4,0x944444144044,0x5a63600624fa10d87d3dd21e9807594bf76c001ca6f44871a00010b7c20d757606948d25cad301ed7300020dfd6),(4,0x884484184084,0x30385b6159b000103fc2a1b00057fbdc839e8001ae1f8a6d934cd58000581d26db149dc472a6c08b96107210f5e),(4,0x707407107007,0x6db0005f4f736ddb303b4fdb72b44143ae00048775a40ef21b62b44d2c1c498146a580006a1c6a36dba),(4,0x717417117017,0x4007797f419268df310bb8008bfe05001e9be24460005ea3dcc3dd0c874a6db6f879fd0c0da795a72),(4,0x747447147047,0x887ac8db466136c8c1b44a000659fd9130863034440006cdf6b0e17e00574b9b2),(4,0x777477177077,0x6830fe6ac1b0300620e5728301b7de0007fcf1886db04d80557fb5364bcd180019974328000234f64236d92)]),(2097672,[(4,0x180080910900,0x36d936c002a13eacc43f2e7986dba30d80001f0ff2980e1775ea404b00c7ba),(4,0x911901980880,0x880d6299d103030e9b1dc29b81d851cc7b54c001ed6000515c6230610f0e65bc3bba862),(4,0x981881181081,0x18f2fe007a1e130869d0d9186773f36162b791b0735c8606c0f8ffc0001fae34db0000172fcb40e2232af06),(4,0x907707107007,0x628b17b6660b74f0253b5c01aef7452800283deddcdb0003425f936002ca6f566936c3664db2),(4,0x917717117017,0x6e81eb80c3f5060cc13b3df36d9ea000a5a7c9a30d32b3e9aa4c150c026688f76),(4,0x977777177077,0x30a07c02a65d0180077e1eb4c81661d4b413632297cc14ed3623000e97dba4ebd0c0f2a73a3241b59e702),(4,0x887787187087,0x6d000089fc8db60020f7c550706f16db39b0004c1fa043000085dee88600eb6ba995936c42)]),(2265608,[(4,0x900500100000,0xdb04a763f644d8000608f34db6c05800178378a47165f287a29306dd208140fedd8e4686d8082866c42),(4,0x910510110010,0x8e45fdd41aa6c22f8af7dd4005738f54da39e2efb948d8029e8bf89b461bcae65b054456c1a),(4,0x950550150050,0x11c1c03dff498439260006fee34819b83a1e9401fee6e9301183ec09145d8e0011d6e046043633a40dba7a03b9efb96),(4,0x880580180080,0x69c186a3b000bd4bfe1234a9023b7d8609b007ab701b00a2cf3e5d43000cbbe8b4606e010ab7c802),(4,0x901501101001,0x213a8067fd0a8ce5cc0002ba9e6c860797cf7cea120d1605b7f60cd80118dbe4621524cf71a),(4,0x911511111011,0xaa4e868803447d9b202e85c265795e41800018f79bcd9f060780007edc281f14d834d05815900c003fb6dd03530b3f2acfa6),(4,0x951551151051,0x581a25030aca53b460001d8798888ca24b4548dbc3680038d37b29801c4c6f8ad8797d2e06),(4,0x881581181081,0x2617206a1e9d0d1c81fed741260099bd83f36de1b10e540776f363c076c973a),(4,0x905505105005,0x12263b5d661c6db64e60314bcd91b0313b89200f8407eb410e94128f0003327e04060adcdea),(4,0x915515115015,0x302830a0c060eebd2dc8086bf80050987a981ddcc002056969c0145e4324db0000527f4988c6c01b8f47520001de7f2),(4,0x955555155055,0xd807e18002d9e936038876029a860601b17c00029a7e2cd80146ccf898147ab00035bfd02e2f0e8db6c1cc026cd67ea),(4,0x885585185085,0x1a1561140973b0dbdc00d1aef431993762dc80afc267da6c43a7c100249c80001db7e2b03f5b0ae),(4,0x707507107007,0xfb761b33600bfecff2f36c56220be36db18aa56f2230006d1f4308691100296f80011bb94d9232182),(4,0x717517117017,0xc0659c0064ee34a06db2611ff80103ec21b0108cb7c5c742d805f33840ef283f4d80008ebfc6745cd8a),(4,0x757557157057,0x4065260027de98cc217806c47f8250c36abcf30436001faf926172f3732eb47002130d21d01a5e3080db6db46),(4,0x777577177077,0x2abc0297d316220d3000665c69882ddd580014ff614899b2c04b6580288b30436d0c8d1e662300049b3d12805b82c901da)]),(2277896,[(4,0x500400100000,0x4c01fc127dd2c57e202c29f1f7398537097bc5b729b5c40e4be8314d80172cdf958bb40c004c8d9842),(4,0x510410110010,0x3169dc008ef80005d5dcc80369e848c0d0c2bf05cc0201cb46c0ac439150b9ea6c14362e600d86c9ce66),(4,0x540440140040,0xd80aed4e348ddb109f825f1d892321f9b97f031d3e8005b2cf94d80610e0008afe66616ce8dc1b43b1d81f5a),(4,0x550450150050,0x36ca3431e400d81a17800be4ed610d82411f6f58a0dd360bb0cb9536c005fe97c182c733086),(4,0x501401101001,0x2500f690c0009f9e260858f0006adf2a6c47320b60d6c0b9fdb8621b04a195f71b01f5573056404bbb80093374a506d82),(4,0x511411111011,0x181bc7b1301033b00007fbb9348000146af44805d6dee52b3e0481a376861c24825f21f591b36),(4,0x541441141041,0x232003592b4024d7c6a010668d8db6c93729232c0052ade6100123fd8c48ddadbc6),(4,0x551451151051,0x46aafe8686c0d9d9c00a73dd298cde68c0db70941813bdb904abf1405c4dafe8e4db766c00d6a4fa6),(4,0x504404104004,0x1314016abdbf08802310de49b002f5bbe2cdb60c21f0842d0c63c3b0f37437bd1da),(4,0x514414114014,0x66f3081bd2836d99b6002303d911b6c9b6db836cd2018ba6986c06460fffa),(4,0x544444144044,0x1841b6bde1b6e5e306df9b6000c9dec901f4ce000a6fa32db72990d338184126452ef1a),(4,0x554454154054,0xdb015e0efbac0305bedbb4c007507914eaf4169bc2300a577bf4d89301660ab6dea),(4,0x505405105005,0x286d9281a4a68c93014f79b036e9a86072e33f92d92875f000159696fcd61b0051e0fba),(4,0x515415115015,0x262e601312f439800b5780007c3ea908c0ed40001a84f55b202e6f9f20860091378001800f77cd808f8eff0362e0036c2a),(4,0x545445145045,0x36d999876900678f606db63528b39b2990cbf6724da0434d83ea01db7b0001d1fd0dbe6),(4,0x555455155055,0x36c003805e26d80f447858581f026293bcc7bfe0069baf57c2a7e010e3e8352180644e8c794188801a8e00181f3a)]),(2131464,[(4,0x900300100000,0x5f4cc0003e7f55870f2e60a863065f52db0bee5f43360b8360023cfa188012ccbea901207b7a6c001655f82),(4,0x910310110010,0x6817420c000545e5200f9cd8a48c078ddb068c47e8000a17000087fc98840d792134273001913db0798692f0046a721d36dd2),(4,0x930330130030,0x40043607b1b601306a0e112cfe6d8c01751f9a1001ca6f6c90144749d2c43108a60056ef0000031ef1364217a88c0003a4dedfe),(4,0x880380180080,0xd0a5f46001a34d812353be4e437088c16e4edc26d8000d07c13600ea9e744001225fe310039e8af036c8d5ea3d35e),(4,0x901301101001,0xc36c0d224bceb660943358e009deda843866b1c00234e44a0db0009d9bd59ba6040004fcafc2db417060722),(4,0x911311111011,0x1b6da29e218000285bfe4db258196fd1e000230f92400593dad0573d19b40f9a170000655a72),(4,0x931331131031,0x185ce000b1cf510db06a1803422c000253f41b6f14db6e1b6d8b236d58996f03ff4c5f57e),(4,0x881381181081,0x140896b6a0660a01f2138003fbf42618010adbd5430136c9df0cd220456660d191b1309e5dc00210db16e),(4,0x903303103003,0x22d3008c7306c89b76a8404d1ff503301271e8522001f498000edbd928d40625567a822906c0d1aef5839d0486e7db2),(4,0x913313113013,0x129f21bb5b101f9cc5cdb000022b7ea645babe000d2bcf87d1c0009660deee400bca2d421308d8af8f968ca098d9d86ae),(4,0x933333133033,0x172e40001fa5ea2dc5a38734e13603167f444c0dfb5ec900492e868843001d179ad85c174d7c2),(4,0x883383183083,0x2cad802c4600055ac604084bd0a9ba20bd1746d51c77465f9b64ec50cbb820336236cb78361b79842),(4,0x707307107007,0x4c172239ee5b01b174609b20d943f99801b00b697f6536d6e463b6a06eb2b9b3699d52ae000893d42591801bf8f56),(4,0x717317117017,0x6600e360fe811bb4d8aa7287de36db260c06c72135dec7a2019caa47f5e8b2bb0050cf80d80389f0001f37ba),(4,0x737337137037,0x8011c3ac207f6c9c080043cfb231712e24a0142fec08cdf16e24412407000a07b48d800214f8a),(4,0x777377177077,0x68c9f9461e95b6000b7bfc9980d232d65048b00022befa7cd8fa91c86ab02c55e44c202aaabb0000285fa0c18002b3f8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(2102792,[(4,0x900300100000,0x15de60005d84f63669f47f3a684762bc000badf44b40456fa07091173431f22361dcdb6db2d95882e72e),(4,0x910310110010,0x36dba58935e004ffcc99b686d8e4c1700024e7a213044cae78f1e2590c5306dcfd00ef234178008ca7a7a),(4,0x930330130030,0x370634fc1d24db6a919a459a837313e8c011c7e349b78661b548c02a97760c614fe78000fc61042),(4,0x880380180080,0x80993bdea20a07c78d198c1b72e6c036b8b0001ff78d91b08fbfb85430044e70adcc31197ee222f772),(4,0x901301101001,0x60613e7b876c10a6d33026281b0051763f0230145d8fa26db6c5b6001ec5fab6c0007f7f546813d41ec2a),(4,0x911311111011,0x8008197b136db54c977f00408723078de00b4b5e4b6c0db4503423081a9008a5f800126fea6),(4,0x931331131031,0x1b463637788c00e2a7f866d910cfe053a296cc63683e54d80955ec4800135bdd1000c3efba014fff1a),(4,0x881381181081,0x1433f50c93a2821b78f26c5f20054a75a63431c0098d6e0e8405db5e00152fb59868db001c976154d82),(4,0x903303103003,0x644f7c004aaeb180013f980004c1e498887b6db628cade503966022cd6f6723009a9de2621b64e),(4,0x913313113013,0x20087ed862959180551b0d8336c0000403f8be60e3070006d3cdebf30c8380306c13600032e7c3306db62e),(4,0x933333133033,0x1b73a4be5304c35e17360139e68ca34f9b94856d2c00611a32c01f373167a026640c00172ffd00a30601bae7a7a),(4,0x883383183083,0x80d8cb000664f22db0062d973a1f37114000285fb4d3c21226e501a50090614f92955e80040caf8a),(4,0x707307107007,0x1b6000342f02600c7eefc911b60a20000d2bf29800ff6c125c6fc000ef9e088c94d81e842ec5a),(4,0x717317117017,0x26001937f2d81111a3c5cc0555d1836c00d3ff4a6c0157e5ea21801126c5a236696daf8ccc1a),(4,0x737337137037,0x6d36680413eb64e5368c21b2581863c866980550780004bdcc6d8a),(4,0x777377177077,0x1840fb00173f3536ed24082337093600dbf4d801fef744c001c27b164f0a1b36)]),(2201096,[(4,0x900300100000,0x46001a27e4c203f001e9bcdec2e678fa1c3cffa0f80e6f5f23686ac9805c0fce943004a90be66216b79ca),(4,0x910310110010,0x660d9d3f300499b0000a53a9332a4f800e07bebfb6036ebec126e3b7515d04d41b629b74506e),(4,0x930330130030,0xa05c2ad19136008c0f026d62014028fc18db39b85b0659d05740330ae005419a19403c570029c700005a7a42),(4,0x880380180080,0xdb00603ffd460000a67faf089347a30db00006fde0c83fb0dc7696018ebc68620d1b1b002bb78a),(4,0x901301101001,0x286c001b17e960641ecda6011b407f54a1fb930001a87e9b6da311b736e07168f12),(4,0x911311111011,0x36d80046df74901ef94679336c09f27fd3d6900001369e4902cdde37d1b6cd9b646dcc3cbcb70a),(4,0x931331131031,0x97b21b1884c9c00163f2a8222f0047f3c821b364c00c5179b603876001d2e8de26cc7572c00099969a69a6054aec12),(4,0x881381181081,0x286c54b6d90dbb3003b6f7eb040ac0089f9b3d027198007e8ec046fdcc278315d39e040c09efc778b66539c005abe41fa),(4,0x903303103003,0x10dba5b29a83b0e5086c1afcdd38db002cc2fe89b00f0b34136307b39aa080e9d7801e7ce8a6100e3ee1a42),(4,0x913313113013,0x17fcc00b979aa204e0148d0fb4c4cc43c0008ca7f84393a001115c0001fd3d1e1fb3c8069d81e84fb60527e00214b6259b668da2f46d4888f6860024f33046),(4,0x933333133033,0x10c41184e330d51fc092a5d1b6ad20c000256bf118600455a38b72c03f5e834c43143ddd18a),(4,0x883383183083,0xd814bff8000c4dd113060d4f8e8d83e605af721c61b4938403d08dc1d86c920c000a31e4a0ad94f72203103ed92),(4,0x707307107007,0x36db2f5d71bb0d800937fc2580002fb2f1266f9044984d1d0430002bf7f0420004d17b4700f24ee6),(4,0x717317117017,0x50020ce365cf300792cc0515118074ae649be77b01a63591e885b004a8f9e09b683002961e76),(4,0x737337137037,0x36067bd866550f0020f3f879c51763ca302889d52de02d1f324a97a36d4c5002f356),(4,0x777377177077,0x181967081c10009467bb118138bf4516afd2584d75e14d80a82bca98006d5f4173508040023bfa42)]),(2143752,[(4,0x900300100000,0x206dd98185e8c924af00e0178000130799400080c3c190472001db7b7a50079faeb00330c20611d978b50b2a30e60029b9fd2),(4,0x910310110010,0x8715fce0118e103f736c008aa97e1601a21800103f40a6c924b1b011d8e3474f9832086c00c792782),(4,0x930330130030,0x4366006b0004d9f44adb6c926e56b06dea500368f00110bb0cf6d805aab3f14bab9bf236db66e),(4,0x880380180080,0x14015a5f0001a89e821b649200006137b08800bf7b21bb301758d4088cc4260a733907668723d1ba),(4,0x901301101001,0x408d3f6c6044adc4c2a8d0019b0ebece007eb9ca6d9069aa30e972d5870012a73a6d8001cc37d2466e),(4,0x911311111011,0x36df1886a91d387cb487b68c142fb04d874b060003c5ef10000427fc9b002a89ee90d80cc03dca),(4,0x931331131031,0x165660003bf3da1b6c91040000181f91bd99fce005d78dd2f4d0782d1a32009d9ee7ac74cf21c1b6d82),(4,0x881381181081,0x46ca50ab3b4d8157d80030fe44c0409731b009345bf69b5443797df6f92357914b8e0293576a),(4,0x903303103003,0x13007bc29fb7a0e18f9b04c38d6e62917f04094c062b6001073b18b0fc2d4000063d78a9804acf7b47288af03a6a),(4,0x913313113013,0x3007ebdbbd801c779d3039efe030716faac374e00b3f9bb4e4b2ab000b67914302a109ed5e6c014b1a7e36006645f66),(4,0x933333133033,0x6db00e15d116db66e6d869056e4299b6e54c1a52c005a9346ed4068e6c0166d8001223a2919a8f2c0010ff02),(4,0x883383183083,0x3042590000871fe22044bf07fd3e6db721a591f6cc4606bc87c030dda6d830529d0df2),(4,0x707307107007,0x1b00134c3ccd8000b47e499156b0015e760c21da6142f4374c0016afe9c85da00363aef6200c0fda2),(4,0x717317117017,0x10d8000917d5433650003eb60001027e28c3b81d8c46d5720000d08ff51b669b002bc45e846c0086e7fa2),(4,0x737337137037,0x8ccc070ed800119ad887cdb0f70cda31b302d0189dc0b6096f7b689b06036d8c3615daff12),(4,0x777377177077,0x21df9d0f0db6e867dd8000043fe860207cf688fc70009d16fe23007bc8f347eeeb036c8635f804c17d92)]),(2115080,[(4,0x400300100000,0x136e0859a8e0079acd864db418a43b58af99840d536c02ca5af03283074c020f51f568601d19ef26),(4,0x410310110010,0x6db00593aa03176dba18d291778946c832f9702712bded8768c09d34d844e5dcc00498bc0a0c0008b978a),(4,0x430330130030,0x422673000793e88ea0d8023e78000469fecd81e06c002c9f84db75360aaf0bcecc5cf39c8860048c6000fdb465419a72d71a),(4,0x440340140040,0xd4ae19af30ba1a21b00481edc9a0e7707526de1b0003c5bf69013b3fde10008d5f26),(4,0x401301101001,0x1ac1d29b54401a2f800852e8436002777c5b41b16c4e5f80085b81434d9d823244bd41aa),(4,0x411311111011,0x1a17640cf300306c5e0089d2f931801021a3d286a1d2810f3800bcbc81b6f004cfce13618b830700021e7a5b0928de00052dfca),(4,0x431331131031,0x142643a4362c022ac00101f3048d23800c938cc87d328f7e9b419c0fb08a0c39834ed0000c8ff0dca),(4,0x441341141041,0xc1893221c01bcba94db744836e930457ee0cde6ec00719d713307426e0dd2003dd8fc2),(4,0x403303103003,0x6284350924001440f366db5506c0b9e3f0d4780062fec1200122e7ca48501caf29d22366),(4,0x413313113013,0x36db74db003761ec9b6c0d800e73fc5303b53d2b01a69f6cd28011ec600107e73186de2),(4,0x433333133033,0x28c555db98bdb0002d1ff698490b001047a30db6d937a7a6ae103b3029808c1d18a6d801aac5ecc758d18a),(4,0x443343143043,0x58fb1460b53b454a142a2bbd3277cdb7898109df47ad00342f689e4028554e660474fc000776f9a),(4,0x404304104004,0x19740fdb66cd00c4cd330d4da235de00084eeb5182849d4214c070398000defa3046c013cd6f5730debc006dfcf5604ba1e46),(4,0x414314114014,0x657e7c209440097878000623eaf3659106d00d801c99c813e6d9321b07b55076253606b33000a4ce831202ec02),(4,0x434334134034,0xdb16db002387ba66848d439d9302c6cfd288da2401194c001e25b068800366f68b6d82),(4,0x444344144044,0x360bb79c000947d05b6dfb2837801750789a064dd7b4709b6ab6a3866003a6ed15e6131fe77436432e5902f0a)]),(2213384,[(4,0x400300100000,0x3021d7f6af4406f5201189720509ef726db736d8000893fc4f51863d48b33d800124faa),(4,0x410310110010,0x1b6db2360049d98026192d14c00101ed06205ad780021d7e2c8a0000217fbbcf2dfc00316e8a8f63321db601d879dbe),(4,0x430330130030,0x36db349b3304d1e31a5b01d57367362f16f6df3004c2da1a30c72031de80f11aa),(4,0x440340140040,0x6df180adff000229660ccc10000527eca176a000b43ff536c7728ffa49cad8f409b836e701db3cf02),(4,0x401301101001,0x36c00013f792824cc0092fb0e518066b1c0014eb9c33ee0124ec4223e1006d9cf1e900857cc18c22e3f60e),(4,0x411311111011,0x6db436c5d1139dc8e4960084b4748274d93682c207e6db57c50098ee00554cc29069ae8000145fca),(4,0x431331131031,0xdb06e7665f3280129c1fc3e4e024ae5e16db01ff5e466c055beef999a067f50dd0c4f79f9a3160c003277bf6),(4,0x441341141041,0x18bbed800ef0f2001a87a8366995787dab645dbfec6829a96b79b75b12d31c001034d31f936f4d80bef5e46),(4,0x403303103003,0x465d90d0815cbf0000abbe12000b57e0d8023abf928906bd418241b70f1001c27c2509ca),(4,0x413313113013,0x45590c8d805e69ee5e5f7790dcc15a7e45842ef004b1be0c37ecd95503e6f4b89a300024ef16),(4,0x433333133033,0x6dbb3018dfc49b6dd1b6d583e860081f9c36c0591f70982003e000dabb4d6c0b4f3078e),(4,0x443343143043,0x12e1732621b72a608c9cd83084fc0179f44b9a0602e33b61900eba300012775a6463dce8c8058d182),(4,0x404304104004,0xc34e55810260e22dbd9080012fde2850618cbdfc804c0119fe000099bedea003c9fc00010ffe260293574a),(4,0x414314114014,0x46e8c0545c002f3d019115c017ee60c0c4bb30049e740246c000a23ed8053ff6d5232392c1801b26fda),(4,0x434334134034,0x26012570008e1d0660079af478a481a30cb4d1c644e998b15e011dfd826c8d9b36dc390c0176a7b2),(4,0x444344144044,0x2e6b68e56d803b323e8cdb000e09fb6c003cc7a26daf5f390006a1d0da00005f3fee436c0001e2ff2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(2097224,[(4,0x180080910900,0xd8022b7410d00210001112f99596c36441bd0db93090543d2591000004cfee46d800bfb0fc2),(4,0x911901980880,0x1186ecbac0001996906ba2ac00254eb4b075b4b0000fbae84c006b9ee92c473611bf4db60502af17b64e),(4,0x981881181081,0x61a8b9f61b566d800ae37cac300a833b0141036014c1c878db6c0037a6f8661a42847ae0072dec22),(4,0x907707107007,0x9866e7600044fd21f14b968d936d98a3df000be85d2cd08af900012e2ffcfdb6001b4ff8500914f000b3879b1800a534a66549fbf422),(4,0x917717117017,0xbb5b081bd4800d8d6909b1ca478012e0bd1a20fe43666a00a00394bd822301af96cc09b240dd2),(4,0x977777177077,0x400d3268c4be3a42db6003632f55b6d140b3fa83d307ab1e06683629370b10c550535046),(4,0x887787187087,0x284820c0014c3f44c4a3f80033afa280101e43365cfa352360293d6db0c94372a301aa11a6a)]),(2265160,[(4,0x900500100000,0x1b3cbed80026a6c79921cc81035dde9a6c071bf9bc98a0ed6c28b8f628f9b9801d3fe40608008dda0a),(4,0x910510110010,0xd81b701c20550d8b9fb7409ec0efbc0d8022bb63cd9c39ec8dcd0c5159ec29320b7e001db643558036d1a12),(4,0x950550150050,0x1b03a5c00c5f283c8dbc54283645992b1ca6804142c0027dde949c3e201684cf3918017b3ef9cdb058d7a1fb026dcbe),(4,0x880580180080,0x208b1d28d202c900045f7f6e80010a5e69831df800404fd0e0b67d6107a2873fa04c361002),(4,0x901501101001,0x260f48222124d8005b7f24206d926c0512093dcdb6a9830abdba5b60523f6c62),(4,0x911511111011,0x9ba4dbb63dff005b6698edb1714069b4c0075f7325809a0fb272004734fc68db6c6c1bb0000452e36),(4,0x951551151051,0x4c2269de9021b224f5748313628959762701b61ee84dbb586006a44f548d98503a),(4,0x881581181081,0x36081128324d805b9af0103b92600aa71a13361b3538007536ea76d8000d5bd5343535190ed4dba),(4,0x905505105005,0x60dbc20cd8669b6d80a1058000afbd6022836cba8875941acd85878d8400fa00cd1d874c14ff4e36d9a),(4,0x915515115015,0xdfba0073847faf6d82181cd3d9a641fdd0805cda8e8648022e6bfe1b0372a7412a405562c0ec322a),(4,0x955555155055,0x449c9660d8db0251f00059fa2a6c030c7800172798ad909f739800128e868461f3060a27d0fd04aa0c11d1800557d2a2976f4610028bb1fb6),(4,0x885585185085,0xa1b64630fba12608199061c076ce94c517c00eeda851b01f674e4db81617ee8a6101c231a0a),(4,0x707507107007,0x6d891b6e89f0f503364d5afa026d817cead19909f743282d36d856d826a006c6c3b7b1e),(4,0x717517117017,0x188e1c86fd67edbc00449ac0a8fb8f8023d5a3a8ff79be61bfb80030bf9586c84e8fa12a05f857602c80515b8376),(4,0x757557157057,0x62ad57fb5480cef39b3374066c21e9800bb7c81a263d0503329f40a99ad36d3c9a2),(4,0x777577177077,0x1b6e08c00e23fa39b006d9e79920d8a6d9296db1757b9e82c21b34d326)]),(2277448,[(4,0x500400100000,0x1b6df9901c9a8426c21acf60c860000b57c1981ffbda8d0336719689d0cdb6c59eb5fa52),(4,0x510410110010,0x36539cf80014c7c0db78db60025cfeab4ac2bc0012874042183a470d4094360011dff24c1d07b21ba4cde024965002),(4,0x540440140040,0x231263aa81a4028927999b629854a9cc56c1a3e9f43336d8154957bf11ca),(4,0x550450150050,0x6c00dc1d40cd96add68895de8e4c73df5066b612587000b22d30a0d8645dda2a2fe7c027baef6f309c8ea10e),(4,0x501401101001,0x28282103618d43930a956005aa698c3b3f21bb4cb0d9c002693083d43621a3fa228103513368dda),(4,0x511411111011,0x40cf34036c18c286620e3e01381da1bcdb6c846da390282fb0002a8d884c0021479a),(4,0x541441141041,0x600deafb1580409cc532dd181224fe83315346002bbd09362d4b741b04004d070007acd0194034e0c303cdb0003fbfd6),(4,0x551451151051,0x807e5ea0e104c7f90708c36c28dfb580199f69288d1600fb3d848324d1b326087d32d8d3021f5f70e),(4,0x504404104004,0x62189b6f19907dba00010a7dd6c0201adf0930062eb7fa409cd9c8da6c47fe82b6d15c1e000bb9a80a),(4,0x514414114014,0x805fbde408c043c6000649b41e9331001df67c94d800bcffe740cdf7e103a30da11b00024affa),(4,0x544444144044,0x6d803935ae336dd3d8a38f649013600193bf0d806fab28152280241800695fa6),(4,0x554454154054,0xa0dba76d9ae7fe000a7ba5a6581d360db6d9a0c13d03000245d60f4d91eb057f2e9012),(4,0x505405105005,0x40033979081448fb84d9c475e8ddd82c6f80012b3c59b0029d6a026157a8000ad63dd9b00b79d7b1b0adaf004876f8a),(4,0x515415115015,0xdb6e1edb34d80287fb31003d5b0004c1a5308001170fb200534c782081b68cccfd1a5a),(4,0x545445145045,0x46dd86f18093b9fa60663f60000e21e0ed8028374166da15b7a1c27ff604d039f349b6646d8a),(4,0x555455155055,0x1b2c82f9a2c0320f66cdb154dbe8f0d86bc1497f3cc0b2b99010003e2fa7a54015f9c8766c284dba02)]),(2261576,[(4,0x900500100000,0x2305fac0129344202206e8c8303e86d930000f59eccd81067801375ff910136004b0ff73617bca87b76),(4,0x910510110010,0x628112019e0f748c00375ee895344db00008bdfa6d926db06fdcfb006d8000268fda),(4,0x950550150050,0x43784c020c03f9301883c000b763d0bf5940d10cc0e0007fc2f1364dae9de8166cb762e000dbf8c1c5fc0125ac000140fea),(4,0x880580180080,0x80174fbe046de2500853cf540005e7e8c8d9310e9db6ecdb6daa),(4,0x901501101001,0xc8b774726cf84b43454db32400a0f553e6c40010a3e4621dc600209f4a6c0000a61e273468524ce36),(4,0x911511111011,0x3078da5ad80260c20b4c9401a11891bde007a1e6fd7e614d3dc1b8520cb01a6db95346),(4,0x951551151051,0xa190302562f41b271f3038007add2430007847fd63d2ce8666002905e6f20047b2f6c8c12c7b46),(4,0x881581181081,0x42165e60ec5c9fbf4db52800240bfec9b13e1e005e7f4326d8007cfeab084bd82),(4,0x905505105005,0xdb60000a53db3b6da272e4e2c000bf74851df882a8604c8bc000c839404db05ba7db7650c00052fe65abd0002c7cf26),(4,0x915515115015,0x23603268078bd334d8d6a93cc18b9a06c1059ec2034d8e135fc0d41b094fdec1b300e21edd1301cd53f62),(4,0x955555155055,0x6c009c3485b007bf6a109816cb000dbf9f936c910003fe2fc0404db7c005197deb1bd9e0021c7b4142fcdda),(4,0x885585185085,0x8d0d8048ed012e15600591ec096a0d1118943670003d91cc10d8dee77f1be6c26e99f439871a27ee43a6),(4,0x707507107007,0x3b03a191b74c02d6f68a36d8a67023067dd053124df31307b76005abeb04a),(4,0x717517117017,0x8cd601b5798199b6e8581ba4c0019979a841106dd1e328001043b047ee),(4,0x757557157057,0xd9775de8950d8305a7840eb055a9d832329e410d404601fd0e980320fb874000fde78a),(4,0x777577177077,0x1b6c961009cae0696981457be5b74906d5074d6b0430874a07300bb700055da42)]),(2134600,[(4,0x180080910900,0x30f26f6d45a3e80007079f69b60ca7d7c801b6f1a801befe000013ffa388c10e80c0003fa7b1cb49e606f1f7d18b07c818002d1e90e),(4,0x911901980880,0x36014d53a62605476e98a6c0073abe6b0c0124f4126db410c8199b60202613f52003c9797e5e),(4,0x981881181081,0x1696e8e6404d6186dba6807bb380020dbd0c8d2332822d190b9721aa),(4,0x907707107007,0x101fda9b20b3439334e0003e37201e906000c11f6c80b50e0027bf0000208e8ce8e040d95d1acdb34e016696600493800101f72),(4,0x917717117017,0x326a8148db4048a0db4086e9400ab53d828032cb9ed9c80b27470db6db60e),(4,0x977777177077,0x11bb36daa6dbc1d00537b6e22e8eea402593840298384d00d432),(4,0x887787187087,0x12854c8c930ba1e8864e599ae6c2a306ca6c027bd7da7070e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(2146888,[(4,0x900400100000,0x185efe0067dd2cc0e27a0536de2443a1246cdb23b737446b5853a133027fc007f788d8319d7000187f44a),(4,0x910410110010,0x30251f68601f49b1e9b002a06a149fb68002d5fc4dcc79ca5975013676d5606c23b6003347d5786515ec32),(4,0x940440140040,0x8002273e96c01231a8625042a0e398000331f30c0036ce8675183a5ff81b0c0123107dadb192cf9dc4b6d8a),(4,0x880480180080,0xa83bcc89c33480a6dd4d8192111b836d8a),(4,0x901401101001,0x6db75b6d9b301d8780068bf22e5f81ed7a31a600035df330ca23dc26c0372aef249b06),(4,0x911411111011,0x186b07614af4835d43016c39b0a6c0c25c81a6c008105ee86180002ef7d98639f003ae69e554f80120752),(4,0x941441141041,0x626bbc00510f68de6e466a1c9a320b8d06f16004a3cfdcc0d038014cf200000c23f884413aaffd07f7805bfcecc551dd800005faf16),(4,0x881481181081,0x26c8db669382003f0d42930c195ae83c8d80eaec001f6f43c80e51f00032777b9fd3992),(4,0x904404104004,0x1802ee6a026db64c588c86db98800860000d2deab602fb6e0003baf4b69b37611b466a60002c8fb46),(4,0x914414114014,0xd8078554fb11b60f986aa4f000373df110e1a194ad8e4581b000abd07f88081136d8001307a0b279b001dbc7d2),(4,0x944444144044,0x401d81ca0a300509a226c00959b1a9801ffe1f0e7145d8fa0a908a2ec700020fe507a605b21e000136dced0d8640666c366),(4,0x884484184084,0x46ccd81b3bd1ac812d43db23284b1d46c11000517f89b60176f47361df1da82a),(4,0x707407107007,0x8dba6e83cd190500a601b4fb61967e8788807486881c9801e9bf742c000a62b4130b19da006),(4,0x717417117017,0x36d9a42113d8d094042ef602f33ce0400f305cafa2536db2320d4000d3efa4dbe6),(4,0x747447147047,0x21ea84c18a000821f404b6008d3dfb24dce00659e532b16e00469723e6183b84166070cec12),(4,0x777477177077,0x5002c4ba3c1033e7fbd0d3140030698199b2290103dac0a9a1f9b430937fb56)]),(2245192,[(4,0x900400100000,0x81b8f4644a002401f4b8001ed74f301034d41523000302f9b401d7e17f2cdb00e2d30000a31a52c0d63ec02),(4,0x910410110010,0xc02b3fee5203fd8067b77e1e396970001e1df9a8c0cfd7b7dac6a2f002df3403a0e566f324d81fdb60008d5d42821b56),(4,0x940440140040,0x200d3fed82f02622bd21cc5edfa18002527a982b97d0ae4010631f8a344fb000455aff440002abf7118a),(4,0x880480180080,0x1b024f53a1ac19804c0ff7b207a7c202665063281fd212070434236da2),(4,0x901401101001,0x6d80a759b049811401a326c5a2eb000460742184d076c430df79b4113e43097e916c6a5821a6ffe18000043fd6f3008c89f0e),(4,0x911411111011,0x10dd30f91c9f3446bcfd00a46c019ac7cdc9606929b695e1e5e0a3d6b4658949f9ea),(4,0x941441141041,0x800477f26c164fd8e66d0e325eb68660bacb80245fcec302fa8146be5fa518350f0052ab7bb0c0d811aba011b0f3da3a32),(4,0x881481181081,0xdbe0b03a000529eae5403906c002cec7ddc428e4e0c1129937fb98108adefd8a003f186a0e20051780049da2a),(4,0x904404104004,0x14114db62984c58d00496ba092370ad5e6b4bce7521a1743b10c018326c000128ec52),(4,0x914414114014,0x6dbd8729784ea0c8c5790001bdf236ca0e1660a9d894004f16fe6d43b4a16f40003abc00007f7f08db2),(4,0x944444144044,0x9ba36c08cdd016087f46864231ea00928ec0175b741b01fdf523001c67c00115b949a2),(4,0x884484184084,0x6c0878d400a0da220000fd799b0f6c2e8558b8df9b848019dbec5f30b18fa156c013edc842),(4,0x707407107007,0xc0acafa801b62d20c02bbf628206022a1da42612b39b84015a26969900000a13cd320750843b5e),(4,0x717417117017,0x804db000ba3ed22b0d414735f9bd421f98099f605089347ad81a77402),(4,0x747447147047,0x1b6b805200837da240e6ef355caf3f68fd331e64fef6a068400a00ec03fa0d81fd8fa02),(4,0x777477177077,0x1b6d0a0c0517750d445fd1f08c04289b1cd30785f786171cf6886b4d20b6c120f9a2)]),(2098760,[(4,0x900300100000,0x80a2347e500023f7e1480a9d39f141b0c280c7ca07736c00ad13f940155067f110c01e9139fc8cc0c031eb9b86),(4,0x910310110010,0x3624036001527a24c0d4f8013ef21c330fe6c000722fe9a17306b7def62f360025e1f46023af434800b57b02d000031b7c2),(4,0x930330130030,0x1b6d5a605a3649000983c9c809dae003d4e0001287b5186dbe698000e6efa320191f448d0316),(4,0x880380180080,0x100030efc0d80099fd5350d0a1b74d422c004cdc0019e686986d904c24d6c72),(4,0x901301101001,0xcd011f6640285bd04e50001197e476dd0030946ff08103c20002fdf75018ad940c169ba),(4,0x911311111011,0x1021d0482546c74963ec3750019ac7c160cd63a3a6db130db749b6db1b6d92),(4,0x931331131031,0x8db00055dea555e0030fde69b00207d08de64786000c83414db06db6d9303bbd3edc99a),(4,0x881381181081,0x13663eb534231176f00199378bcc300217f8000c0dfd9b66f50c00517fa60a5a7b54db684609c83a),(4,0x903303103003,0x8d3a006c63a20a0c0425ed136c005c075e0b6c4bd916348687155d0000208fa9b6ed98391799980fae74a),(4,0x913313113013,0x39ded1f9419187af621c200064affe761e2fa0002258fca600351d8620be09d1acda4eefaea4c052138014dfe26),(4,0x933333133033,0x36a20db003ddd41d1a2c6009f5e600004cdf036db3562305ef450b90e940b26db0288c007accf3340c0878c00342c000130742),(4,0x883383183083,0x6db340d007b24e150c2d0c400020dfa4c0a2bdf9b0012a7aa233500cfc60024bfa1fa),(4,0x707307107007,0x2543ec0d7b1914f7f906a6c04687b93605e858402cc10bbdbc5e0dbd7d0136281833cf60e90e698e),(4,0x717317117017,0x186036f41840e20012c3783980207d200281194a3b0af2192c061fb4e30f6bc00d8bdc26db0027ecfe236d9a),(4,0x737337137037,0xda02a08dc69898007fdf04581cd96c0c8dec3d3c2fa63f20c424034c9c6c963ba87a),(4,0x777377177077,0x1b6037c4be2230740e17860710153e3eda320227be00020cf128005bff412e6c00e27a6960c81829634b416)]),(2197064,[(4,0x900300100000,0x611f80d078db6db60e6db009a23c0000649f646d800061afc1fcc0511b0de9e2159980041b2d258fefe01d39dc201115a22),(4,0x910310110010,0x2669caed2046c51180ca288fb187a6d00009fb3e1210c22249ad8b5b003ddf6c9b00bf07dd8086fecc182),(4,0x930330130030,0x279d806a1d008a39803f1d00cc36c280356fa4d85290bb00002a17c5f36db76d806ffc001846904b3600436ebe8c2369c0027ec000103f20ee),(4,0x880380180080,0x40e9fe86c6d8be0eae501ac9887d0c840bf00567d2907a7e82307dac00f93a012823c0169e901ceb9ba),(4,0x901301101001,0x36dc2a3d8b2746000813d14192ec0084b9930c1b060003ed7a32179ce00438f410436000fd37f9e),(4,0x911311111011,0x4127df506c603bafc20f4e51763c66067be6a936c6c8efa79b314180001787df9b6f5e),(4,0x931331131031,0x4609767b746db6dd3241bac04bdc1f2ca1b78d0c02681d4930000971e0631fe52742),(4,0x881381181081,0x8c0a73f4136db6098644518080ce8acdb6da2c180109fb7cf9886e4dca),(4,0x903303103003,0x80852c208270ca0cc0473da046401544fb00e2180983c000bab7c5ec326b8009ebd10c8429c7b7a60cee8fdf2),(4,0x913313113013,0x1b05556b422f9d1a260b6f840c0001445ea30605f5df43707e9f72ec006be247f13637f4d181a886),(4,0x933333133033,0x36dcadb601013df753007b51fc46c6d00079c7c30eafd8006adfe9581800359879b41ebb6002f37a2dc4361e18156c5a),(4,0x883383183083,0x400e3c3fe9a100cd0c000353e90f360397d800140e9210009857a2c80d2181bb29e82a86dd2d8085eef92),(4,0x707307107007,0xdcc00348799821180dc7ee1e495d00312dec534c0ac21b7e6dd26de8a0df2),(4,0x717317117017,0x6dbc108a8c03bb6a0da0a069b03e9ee8c30c01337d12cdb7e6028bba7a),(4,0x737337137037,0x26d92e57edd29b6004686fe7a60b19c004a7e42c466981069c841b78886e1b0642f992),(4,0x777377177077,0x64955c00481ac00202417ccd113282d1e8c83903a0136db6cd610a3802086809a8f0068be000a99a48953e43a6)]),(2266696,[(4,0x500300100000,0x286c3f6af6826c657270005eed8b4503651d10fda061850bc4fc7900a16ffc0f4e53a58425c812236a9001c2604032),(4,0x510310110010,0x6db6ea4192db686dda6dc3601269ff9504831ec56c03469a02),(4,0x530330130030,0x236e9285f900092c6f824000f227fed8fb5dfb4626096cf390223629b6db8bc6d864e),(4,0x550350150050,0x36157c09ee0a0005bfafe66db646c2b763425b008b01f2281e6004163fb42fa7801a434f50290579c2),(4,0x501301101001,0x8067fbdb26801db7a0936049eab581c85b460e6db52007fb609360818e3ec8d422),(4,0x511311111011,0x6115ec004a6d8a36f136d8001b57d0c80013e8f779b622ab4ec32c49bbf4812cd8910f7415b6c140419a0a),(4,0x531331131031,0x188fdc0224f4c5b38168f21691b21f4af30478959b0c10509a70b1bfa1536005fce846c00284f92),(4,0x551351151051,0x6a20da1cb9f40a9b041730016b5983b10c008f663e9e6c00ed6fc8d80c8f90a4a0db736d8a),(4,0x503303103003,0x62ef2b453049b3a3d1c97025dea12840e3e86484283631df00021e3e14d469b27a),(4,0x513313113013,0x18e79b55807f7581d30de7a3e0f9fa1d9b00e09f4b304531e41ac9800113f9a6d92),(4,0x533333133033,0x50a24c300ccb48256e820de40d116db44db70d8393c0169e43e731baa7d061876e),(4,0x553353153053,0xc0e8dc0027de8f8db6af090000511e0000a6fe4c864666d8846c14301b4562422fc3682604fb6001be7476),(4,0x505305105005,0x300599a2869e361ca400c83a71b62b603247200a1b6dd36056fcca071c4e8d92),(4,0x515315115015,0x747c0463a0001557e9b0471f001391c8394460992df5032315f6d79934c5d11f41378291dbd1910002b2f1301062d8a6),(4,0x535335135035,0x86010c1a32db09cbc7e854d91bc4fe41cc299790272868c296f4815e61303600085bf9e),(4,0x555355155055,0x1034c8709a429a728bb1ca0543827da0a50393f000c61f622ae000361f824baee600342c9c0ca016)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(2111048,[(4,0x900300100000,0xc324d08dad870cb48532024de408a18003b47a20c83c01dfd3e16db6aa6e05a3d800226ec3a),(4,0x910310110010,0x6c05cafdc26c01cb350048c321b63461042d846e047b74bf3e4002549fb9360015dfcb8918e62ed80ce2d35a5a),(4,0x930330130030,0xb06c001127bbb00b67db4650486342321a26337380101e8c421811508f404db0015fe0f27602a2f80006f7e2e),(4,0x880380180080,0x13000aa0fbad80c36b5054b036d5682b777e6042200509edbb30d0f80340e94c0800217db006dba),(4,0x901301101001,0x118023fdfa5858f7800cb9e8900b1660003ced8532344d80126eff040c13027a733600ea6afbb9b0049af0001044f36),(4,0x911311111011,0xb63f0069aec3a40d06600a0dd01361472f43a6c171bdb7894113372e000cab45230368f800101fc118409c46e219e8c483000823e4e),(4,0x931331131031,0x236da1e7a9db28110e3bec000dc1f87cd8a179ee56500192bb0d1517081d246db08cef8217c82a),(4,0x881381181081,0x3004229ec8cd4c590000481faf9b00551d04300138fdb94db6da9a8168e3fe80a0b6a5a3d6c0359ba0a),(4,0x903303103003,0x1307b9c3da8801093a02140c8a84e379136dc2600641b044c00f0479a6008bd80013ff461860063c17fa),(4,0x913313113013,0xde400dc6e350c51b037c2be8259b6000b7cfa60f0da334c0214e92d086d41f98399870a4b0f40280989a80a),(4,0x933333133033,0x1366ef4a1678002c8ec226c0084f88db60060fabde260298e0019973a36db336da9b0288a7402),(4,0x883383183083,0xd910f1e81abed000a1ea7f5ea1b72b0d8bd42330090a69062c889b001f77f836c9fc877a3a),(4,0x707307107007,0x236e488af37af30299e00393cc1d3430098c3a2160e13c00557d00a31bedec20a4db004eaafd23211c1503a1de),(4,0x717317117017,0x2bc780173e826098dda3323159b25d34db34c05267b606c00c3efb4306dd48149383a3a),(4,0x737337137037,0x9800170fea20001e77c3e6370390e9b00815ec059b4140a12d316253f43144301475d61069b6d9a),(4,0x777377177077,0x1b01885a3181e20f4222180a13ec4db003bce4118599d0410d54c1d8660c0e1a765e836)]),(2209352,[(4,0x900300100000,0x601102ec1a22ed80003abf25004adbc28001befba411b9750430b29e000ee7c536db750d9e55e3be886),(4,0x910310110010,0xa1bb361666686cc0acfe000adaf66b6f503f5cc0006da3c160e2af800146f317194f300023d5edc460003a8f16),(4,0x930330130030,0x1a418c09cec003b56c231591a800015dfb307d3802e5d1b84d8004a16bfcd43544642286baaf43a),(4,0x880380180080,0x26db97db900ba8507a1bf40105e3fc339660e5360033adeacc0fd06010279e0db001a35ee2aaf432),(4,0x901301101001,0x802c1f7b97ea043c7987239bec1d965d834a3f18013ef68156ca59477a2af68c481b37a80a),(4,0x911311111011,0x1b60c5def90120211eb6051414c03358ea02a86c003749e6e6c03254f626c2113edbe202519a12),(4,0x931331131031,0x1b3868be786668ae86d5360061c7b73030bfc8222301df8700008d3bd9b7ca2343606341ac04e),(4,0x881381181081,0x3601bc36500987cefd823f5dd1e936426befb08cc4dfcc00648ec1c46d1fc474c051ba811805bfc80a),(4,0x903303103003,0x6db2080017a2f44db70a1b6fd1008e8136c0284fa004d8d124e60d190426cceebf6a),(4,0x913313113013,0x3293330810804847a86b20104fdb63232460040fe00b3a2df13c3848b8002a6d9823260001b36f733e9ee00d4f5c803e),(4,0x933333133033,0x6c00100fe2b10f911ba286d950db6d8db70b703613c740362178df402),(4,0x883383183083,0x6db9b6dea60482f62b6d9a61400980029be94db2132d9e8d4d80299cfbadb6c0ff83ba0a),(4,0x707307107007,0x3413e7ac000a0790dbe7a6d81180e46d21a63d4def608bcba362931322a),(4,0x717317117017,0x11bc26e130db88de260531f43236a9ccb3cbfb1eb0103f422),(4,0x737337137037,0x612a7344c0270d8b736d53282bdc0015e749446f84883c8018713e01e653ff6d831ed80050bb18e),(4,0x777377177077,0x6c171274a236d81592ffa152c0da1b060d7b70b6da8a2fc1bdaf4b4d8097ed843600a99a862)]),(2278984,[]),(2162824,[(4,0x900200100000,0x400248ea0cb6c001a43e536dbe2836c975d1ec0130428c87e9b60007e8f9630000cfc7a3d941c2),(4,0x910210110010,0x36db28cd56fd8a4d80002a6790560e0004d93dd3360071fa09473b6043ecb800010b75ba0412a04c5bed07a),(4,0x920220120020,0x1c5cbced8d10000e21e8e647a30602e5f001a2f7da0d079d6df248d1ec3131475a02),(4,0x880280180080,0x2527801ceb896c018558000b57c6e5818010933ece8a0a637fa5b1db746015b78fa8b1f9e246c0d5aaef36c006a3a832),(4,0x901201101001,0x1b0005639ecb98a1dc003c9746a280020f57a9c94777436eca000bba7da1003b4460000a2f635982a6779908601b45c0005ada22),(4,0x911211111011,0x46dd9b60d3ee9d49b644c91b750e30170cc008a772a23125ece7a9b465322dda4ac1527426),(4,0x921221121021,0x1a041003a0cd8e04f60017d2d8c53036e5c86c3968cc2004c316cdf90de397d590d9886dd3e7884300119ad35e),(4,0x881281181081,0x1198802c6e000c0f082d88d9a43029b2809d2c32828db6ac841c093f36860bcfdf2),(4,0x902202102002,0x6d918552bd10c46001907abd803a5f7cd605cc980103e43f36e54ce098d800424374788d8a),(4,0x912212112012,0x1b6c5402f37a19adc5e757453602d98a783100010ffb1722ae668afb7b4250717e400006c2fc36df2),(4,0x922222122022,0x4c1a36ddb8a9d3005029da98092fa11812bf33c5307b2f619e079dcdd4a1f1b6db26),(4,0x882282182082,0x134292f003b1ef620dbf21d26c004a5ff11b7c98017cf1361f39a80a6d3144a0c7d0edb33cb5ec22),(4,0x707207107007,0x43000adf5fce60e9cf000c03694f10bb9b9351c930530babf420aaf804453840a9b6c8d808e1ef82),(4,0x717217117017,0x36cd20ca0c9b6d8d8637268288c85e5e6003f257eb2360019fef4119a1e3800709a72),(4,0x727227127027,0x7271c000883e2306daa30611f730004fdce6c0af675a122aed86cd79187cd1a2483601bf7a0a),(4,0x777277177077,0x21b6db0af34ba7aa1b16c1eda12201d3f8034b8e768c008d5ff4874ba37118093dffd3c4303edc8646c44694bc843e)]),(2261128,[(4,0x500200100000,0x6483d703cd8f96851c8e1833236d8a10c000f80f25436000b67f8640026b79192eff218a),(4,0x510210110010,0x8c590ff6d0408720014d41ee9360b6c880688dc36c03fada1a665dcc00c803500231ad4fa0a),(4,0x520220120020,0x50600338fb718332cdfa9241b00d06bde464c72000e453e89675a000455f422ffb623f4cae8883ede64605e1ea6),(4,0x550250150050,0x304ebcdd2cc9d0007807b366c7546e43930c83a315b00388be91b936180c7217526101492e6000a38e8a1007aee001bf740a),(4,0x501201101001,0x26001c8bfc6c00bac8f64c2436c003abd04dba1a4197d40d36c960458a762258f00c5fd90c1b618a),(4,0x511211111011,0x1cbb04046db729b6d9b600080ff0a6d9ba1b6885a872000048ef8086d9a),(4,0x521221121021,0x236015fc59852c0b7fd826c606506c0014eaf166c00ddabff14409a374f3600c5bbc4b29d04334baf3f422),(4,0x551251151051,0x4c00591bef0da15169e828ee060169fb12b2028cc9800083360136c323729e459153306c88fec0093b21ba),(4,0x502202102002,0x800eb34df208600086b3f8f1a768d8043669805c1bbcc0f09f6e910ce1ca600088c7da),(4,0x512212112012,0x6d8903a7a0446dcb30e94bd044c00f65be291a1381e68175a6c035c87bc31793c01401d41ba),(4,0x522222122022,0x4273ce8d824e7218adb60003dc7e5c850259530ea4931fbb3c003580f6b468760076bfa90bc3a3c31842),(4,0x552252152052,0x400369fd1800f87609887201974cf4408001ae6000281fd621b6e4db72cc04a3a300003aaf248c015a83fe5e),(4,0x505205105005,0xc73ab80183bcc99821106a089980003d4f88341c8000e2bffd32317b0085b48465ae0074f03c96dfa),(4,0x515215115015,0x2120006c487461b0cb8fb3444c01ea763161806d555f29b613fd61e2640dba4df88dba),(4,0x525225125025,0x1606f1ed334801472ed021b63d72ff6188800586bfcdb005fbcc0c98768c0198f08214d8005eef16),(4,0x555255155055,0x4363fc88fb02e3700893fbc4c4b7c47873536c2326dd20c00f86fe936de9804c7a80a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List ExplicitEntry := [(2134152,[(4,0x900200100000,0xdb7a4db551eece00809e501b0d8da35442ee0227e00088730930c03890e845b6eb00c2fdc2),(4,0x910210110010,0x13746c0254c0022ad824d800074be29001aff80014bdcaa800d207b6360088a9faa400a6fa5a069e35821e),(4,0x920220120020,0xd80527fd99882d5df6091129800c5f8000342e84540002b3fe4cc015c47d8393ae3b108436ec8a1b56),(4,0x880280180080,0x602021befcdb68cdb2330c51009df700023a761a409476054c005aef626001b9df92),(4,0x901201101001,0xda00fd78000833ce900194f2049b01669a354db6c5a6d9ad81028df000349dd09832fe65f5236dda),(4,0x911211111011,0x18281f001e35f76607bf2fffd2601ef1f7b6128ffd0f94dc8509ed802fae3d998041fee30a35745a),(4,0x921221121021,0x361f80db1a1bc6a00e280027b3d926db25302132efe4a61a5468785c280076df40dd30ae463980a),(4,0x881281181081,0x6d2f5fc008159c0c869988199d409f100a745cc0db769b0055307e09323239fa8624d18206db36),(4,0x902202102002,0x10470c36ccc1934c002d5f662b37218a6c0071cfc2dbf7360fc640000665f8b60058af62e),(4,0x912212112012,0x506c00164fa9d07934f61ca441f022ed80029c7a014936040ec5a236c9c0069ee34a072006c6d9eea1b001843e0000250fcbe),(4,0x922222122022,0x4c01089ec580299bec1cdc270224f1143e6615175ce546db63feaeb9a4a58001723ee4a18a),(4,0x882282182082,0x26c03655e86c1527d0536901f9997e04db64c316fb682043c0076decd3613fc6fb1e23250eb2ec22),(4,0x707207107007,0xa0513e572261b8740d133c0004d6f6680f071a0b28668a6fc0004a6fa480018a6f9136de2),(4,0x717217117017,0x4cb3d479d8681b9623809d843cad0656bbbe41536c15661c801b00e1f3dd34db6000c0be0f2a28b200008e2f86),(4,0x727227127027,0x431eeb1cc96db24d8007e6fedd00d0b600013c27c240b16bc004f80bfcdb78e6d808a93ffcd827fa980004fda62),(4,0x777277177077,0x26c10bc9bdcaa7f001233f6c88c7800403f81b0b5d84e40531525c021b004e1edd30093bc000124ff9b6002b18f9a)]),(2105480,[(4,0x900200100000,0x306f8db74d366471bc000d64e72db72e300539caef3100186db7eb820051a78003406a1060509f70e),(4,0x910210110010,0x4002b9fb4086c2cfe1e8e16c0c95700060e9b129b000012079b36c0062ade021833c53e70b206002fffd1140001fdd9f46),(4,0x920220120020,0x6c2814c004606c11837ed053042de00667bfc940685c0005c3fc26140fc00960e336c511802acadf4ba0d2e470a),(4,0x880280180080,0x50006567ddb34000768abddcd804e2e00048bc26013b8fa0b90001b17c9b600533f6486b2682b7028bb1fa006),(4,0x901201101001,0x6d802372f664c662c39006640db336d822300ddf30002a2ae83360008f5fc9b628d95f29b001411f8a),(4,0x911211111011,0x82da7e000f9b8cd8101936c8d8a9aae64f2001d9e7e1832cba394db70506d92),(4,0x921221121021,0x99af2df21803518faa680694c1c849b1a4c936949b6050274f0000341c20a118001117b77a1f32c00da7306cfa6dd2),(4,0x881281181081,0x1b601ceb4bcc593cc2b631e844a1b721089e4f46fd36405ae004a336293187d999fc79819b5800611b4004601bc7306),(4,0x902202102002,0xdb7cb000092be08c0c327002c0e9ac59e38015c4e105a9b00322bd082e68001f64f66c46d94c0d3ebc000654f9046),(4,0x912212112012,0x601f90f59007b5fa7a6d5ad8000222f14d9a930c00bcf6da0151b6c1e263e904c33b6a1ec259bc006b27c2),(4,0x922222122022,0x71c76085000bfd33e51a00013c2cfa4d800474fdd10db6c530016e1cad4302e5ed85746004fe7f2),(4,0x882282182082,0xd8280cbdba50d85972a5a126d8adb02107bb610c4c1967a1cb304f2bc0019dbf89b3d32774a),(4,0x707207107007,0xeb7cd5ed80672d50319b6ddb0c05e97f6351d8761b136d545749720cde800648c0008dba12),(4,0x717217117017,0xc030ff646dbd63396500004ebe8281bd688d9be32d7016f124f263bce86dd6d80241ec02),(4,0x727227127027,0x301716f9e086001514fa2d886c5a008dee7ec875d68d0c1ca6f4336db550a70a47da2),(4,0x777277177077,0x6d922d16a0630d92183766d800087fe523a00657bf1181037e889ecf9a05b630c30cf00220e43c6)]),(2146440,[(4,0x400200100000,0x1b00097bfd0c09c34f710c5b6db54d433346342a68691806b05ee4c800010ffda),(4,0x410210110010,0x800ae5fd11802374fbab06c0041e7a9846cfb0ecc002d47b56d818f6c00167fb536041f04bd540038aefda),(4,0x420220120020,0x1829c3e0008cdec51800b67e1a864be698000fc740b9e97f6a7419860e83603887b64cd8053ffc8d024016),(4,0x440240140040,0xc549bd1c243e555b692c9be20c3bf364709060ffccb90730c4839b3e27e70088b21ea60e051763c802),(4,0x401201101001,0x4eba0090fec14c00cc97ca609248d04406377ed839b00396b0811a49e6db24c3263400016afc0c4368e),(4,0x411211111011,0x6c01d7ded9a272c60d8407fc00222bb4d8007d1fa642eec36227b1e664d6d1b6a60ad3f52),(4,0x421221121021,0x706406b03e000503a6ad86c9012d5733f98723b001db7693a689b6c015e7d833d02c4f0d41b96c17d978414e),(4,0x441241141041,0x36025a1f721062d920d8000e9af07281f2c5fec536616c3ac0ea326ecdd0c93566d92),(4,0x402202102002,0x1b0012779b50c00029ffbac8e9b63f031e30429804e798c0e40b03e6f9c6002a5af6209ba),(4,0x412212112012,0x1b600017cfeadbc708002abd4084301f6784069b000f9becc084fc000d2bf89b6846db46),(4,0x422222122022,0x2337802f37d91b41ea33f4bc1000bf2b4b621a2c42ec207683573e8e4abe7004b1ccda30737b7406),(4,0x442242142042,0x51e10003bb9e2cc436862b11e864d8002011e890d600003a2fa70d8b90028d9d7b9b62cc9b800106f6a),(4,0x404204104004,0x2302fe1973096c3d32e7a91805f63c06229700006c5f29241d8608c011f9e67c401d57800644f3360004c37c2),(4,0x414214114014,0x2586c005bbd7d3960db436db944b1c00a9af439b1cc229d0c939e6da08600509a1a),(4,0x424224124024,0x18136a30000fd6c42acb5c86dbe49800f95f82801dabdb166224e17d8981280fb05436985f7c0004a3c0d0c1022),(4,0x444244144044,0x6db6246cdc059f414d1d79d1d446823e30e9ef93017436e46c06cdb980911823c62f298929d41a2)]),(2244744,[(4,0x400200100000,0x559780572fa10c477f00303d1ca234b9b19026b081a87a6c71c51d82717c980169f3d68002c35e64dca),(4,0x410210110010,0x9b5b26f000595b00c06be8d1136dfa6c31f193b13701e725f408d982560ca04a19036804e806),(4,0x420220120020,0x46007d9e67b6c039917f58400273b895116c130b679cac01591a81a980c72f6e4837b00709800133742a),(4,0x440240140040,0xdc1a20c5722db736208757a1328038063d7435180155ec2a907305b4a9721a5000070f7fa6d973cc0c202100b3e7d83e),(4,0x401201101001,0x1839c6a0df118016f7d141fa7002dfd0163c0346a98870731305d30c80004067c936db526a1d77219a),(4,0x411211111011,0x211928690648860905edb7081953fb130586f60c0007b3cfc4400236fbf5b4289135b436),(4,0x421221121021,0x236dd3605e059686891ded811402416b525bec6c000493f2f36000947d8298018fded5e),(4,0x441241141041,0x8da9b00b2bd9a9b1448be02921e00011e7f2f3099b99a6c000a97f8e6de2d9bfb5800407c812),(4,0x402202102002,0xf24a33d00e6ded4e0007343c90eaec01c2f9d9400a75e0007a9e565cb8414895ad051a0d320000a307f330625ff560000963a1e),(4,0x412212112012,0x235f1c1800b54b98230384fa05886d018f411402613f9da414d180003c5f831999ec0cd30cd63a323358fd022),(4,0x422222122022,0x36304a4f6dba208d805f56bd52307c05747d0440845fa094c00400fb840e21ee98c3000953d8d8dc8487a0a),(4,0x442242142042,0x1b0000e497b2db11fb487ce9b0a00a9f401b600069ff54d801359f6a91b6c531c380510cc0d6c1262e8d6),(4,0x404204104004,0x6db6000258f91804fcfe000342d15302867b0c10e128506747f7d045008d93c0004ebfda6d8021dbbc08002e8f06),(4,0x414214114014,0x10375dcc8803c03a399800807fa06c880049781e2fe4b1b9ea410001f47c561b05ec1309d5be4192),(4,0x424224124024,0x7fb4606db24da70101608780020cf5b302303464b604246e8ecc04db3d879b6007f96fe2),(4,0x444244144044,0x92af823d840aa8619c1fcf91c8de2a18b9b621836cc410000cf3f9edb075543b4c6)]),(2359944,[(4,0x900200100000,0x4db601d7180438ed520dba50bb9800049de0886c04602e47efd536da04bda9750a4c0344700120762),(4,0x910210110010,0x6c767eae886035178002923da91a736a619a268c5340002501f8807d27bd4e13d7f13c0f30212),(4,0x920220120020,0x18600266ff4918e2f2da6b1ecf46000917dd280262be74659e6ccc2bccf8001bf7e0c9b6060990dc812),(4,0x880280180080,0x6d83218829f406cc34ef000de3e4d315b603fa1e834c040bf417d008934148c00013af92),(4,0x901201101001,0xf0d807f761c98364746490a05468f80020acff93001f46ea10c60da320c0397e5ea9815a6ec52d07237e0038b36c62),(4,0x911211111011,0x31dab30009634b330dc2e81b66db30487ddc87888602e278016ea0bfda07257c006945e54db0000e9cf53612767c000ef8ec72),(4,0x921221121021,0x6c0035df7eedb6dd4275db0003cfca0958243f0018c39c230d8ab8c3e40d00cce5b04c4091bc87461112f376),(4,0x881281181081,0x23025ee6daac4c970027fe814500109ded9adb2c609e480aa860417c7b523026c0be9e9b039387fe16c04b23f6a),(4,0x902202102002,0x1b21831c81f19b7ecdb08a38e000224c8258167f80b1b037e9e6ca42fe0008bb30d11ea6cef0d5f022d3e6dd2),(4,0x912212112012,0xc182288e9d260094f79247b15c2c70000aef4c36dca24b4f6c480030ff04c3358e9a3d3fd80a),(4,0x922222122022,0x367efb076056c000b09f1449ae6002fdbee08c08babc7ea61fe6c0072cd007266437aa6c068dd5f23609f6fda2),(4,0x882282182082,0xa1f0428f800cffdd93003cbfeced9c5ddad20262a5e8c0a00e1f7b0000abde0b091be66c8c00b1a78a),(4,0x707207107007,0x8c0fd97d72290364179f59406d3004c6b4f5b234b4c0010d390a7cd8c7078019176966186f68d1009345cfd2f3c30144742),(4,0x717217117017,0xd806dfef16db0fc8c26c1b236d81b60063da0a23002958f75b6d96da63d984a4601feb8001ba70819d017311a62),(4,0x727227127027,0xd2069bf5304577ca6d8c635f4321ae6a0df241b0d997f501736a1b01000093dfa2),(4,0x777277177077,0xd036c4db6b6c0e2d3d236dab01b4f31421b01de87a3b1667d1e2740bc8a70002f8730a06db2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
abbrev c10g10 : List ExplicitEntry := [(2130568,[(4,0x900200100000,0x80c0052df893fe436661a48ecf438b7f80156ef46100434e5fd04367b9277b80b81001f01a000030c7d36c04855eede),(4,0x910210110010,0x188bdf801e997b7e133fb68cc2038659800b387a01a0643000ccb99a6706e6d0689300936bffa3062e),(4,0x920220120020,0x98c2560c24b90c54db144fbcf47a8e07a7cb9509178001af87811b34d911f36f61c9b6c5e),(4,0x880280180080,0x82befda91b749b6f0c50732682d0001387ea230065befd31413346a902387c00957d1b2),(4,0x901201101001,0x434052e93d60e30581a3d4100e60e00776d1e9b6002107b44436f9201025d89d00aca9f2162308e96741a),(4,0x911211111011,0x1b87b454b62d6d8025afb3481c99ec00c4847a2a0c00ecfffa7e60311e00003daf8280118e88e6081ef76a826000414f06),(4,0x921221121021,0x2b18f1b90047074266c02eebc28779c005da97f779b005da7282d4002fc3d59a34d039b9b07fc361022),(4,0x881281181081,0x4a9c3003c6138b505663d836001fd361d98a62b98096c044ad8c0480267ea79b6d8002a50fbb9b66),(4,0x902202102002,0xa04edb002cad825b3676fc00036379a30210287f682db1cd29c8126599a6a0a6db046191b72e),(4,0x912212112012,0x442c0122b800118f4a6400020e3ec21b015fd780004f5d29a056ce6c188bfc0018b6fa4665a361d5afbea0a400481ecde),(4,0x922222122022,0x119b8096340008e6bf95bc9a3e443000918fd6c16739ed5086c3418ef4b66180022c7fd3626d4bc0003fbc8091b60aeddbf62),(4,0x882282182082,0x181b7b460d9006b706c229b01698f4d5c3b801208279240aa98df62604d03da245f5801ed68edb6de2),(4,0x707207107007,0x40011cd7a260040fbdba46001b4fb5450300b7ccdf2029b600882ec31d813c7000d8b08154c04d7d6c5200983f4a),(4,0x717217117017,0x6dc2db64c8dc8d87cdca280046f57f1b0dde01d886661be41723800cf3426),(4,0x727227127027,0x18ae0b002b660000b5bd81dda168c0f7c1bb90166dbb32404cc69b5e600574dd108df26c00049cfa9a380e18013435a0a),(4,0x777277177077,0x51c600a49a301002ef43ed1b1e9fe41bc6d822fef4688a0005abc0a86d9a860006da3d88c057b3f7f1e)]),(2101896,[(4,0x900200100000,0x50c0469bc7e2c05ab80088730b494508668013786c846000a62badd86c000409ece60ce21a00003557a10463272a),(4,0x910210110010,0x6e40ceb8751b60fe177324db626db045004613cda36c047df0004a1d41eb0c1367cc2f3addd66c00ddff92),(4,0x920220120020,0xdb1f335f080998648c488e8d4582d80303b954ed7851027b6d4c8cdc580c19b1dc00245fd08da0202),(4,0x880280180080,0x18302654f800049aff5b6d93186d8bf6c0020417abcdb109ad47d186c0e6a50f07f1021bf364e12ee0001e7f5a),(4,0x901201101001,0xd811d8d09b6dba50dd408600005e5f36d06c023a6c000482e802061f600b34c0003a1e1013a019f7000aa361441ce600019bb9f26),(4,0x911211111011,0x36d907b5c0533d8b4c09a7e208010bc60002fd70b9b2622edc8746c15528ca0646016ff376387dc05501df7ee),(4,0x921221121021,0x16000aaf4348ed3602c9f40483c88e8000ea5f54419ac7001cfbb0f6b1165d19640166f80150b8000353f708d0f6de2),(4,0x881281181081,0x202a2e80d014034c0a146000a2f60cc02915eb072906c2d89678161db7999852868cccc07d6d3000306e96),(4,0x902202102002,0x1b49c2381a833bdb41a863140dba36db6d511e87ece6c536deb6034f7db56),(4,0x912212112012,0x80004c2fa0862de058002ad750b4517a00288b816080001837ca230007609fb3d1b000f9078244c990001d3f2a),(4,0x922222122022,0x3388b600a9a390d56c030cecc2d1ed7400016d4fb6d806cfc1eae61801c476d00d813f11c000142f426db64c0633fafda),(4,0x882282182082,0x3037a3850d259d0cd98d6b9fdb93661244fccd8166c001c99ff26218bcd8000aefc8c58ff80118da7a),(4,0x707207107007,0xd79d1d2475fa51b477984a7bc002f5bf910c35207000479e88029b5b74bd8011125c5e00179b8408c40d687cc6c0012fde0e),(4,0x717217117017,0x180009adee5985fa1936da1b005959408b6c0168478ac2511c004696e806fcf36c67d0d998fa1e00a5ee876),(4,0x727227127027,0x36001557c96c25ace86a9b5b3b024d9a1f501641fe87ec46016793e08801258dfe62300414fdfac60005bdfb76),(4,0x777277177077,0x236125e0731b6451fdb400f16e5809ecd088c0140d7926c4c56fb4d589612d815b6db236d92)]),(2171528,[(4,0x900200100000,0x30c02e4f3244008eb6000f05d825860078be00032dcf46db6df3b6c8c90033fe726d80b570011ff396),(4,0x910210110010,0x24c5d0036f741221a7af34979b0526febdf9b201d059cce103026c202da346),(4,0x920220120020,0x1b01615ed5b609387001f9cfbb800ea3000288d25280001257f46004087b47200ff2cf230c57d8a),(4,0x880280180080,0x36dd0a0024fbda3e6c01549ee88052dfe80536db6c46000b4fd5840033ba5e898355750d6),(4,0x901201101001,0x1802627370ed9c017d3a19336d800049df4408f590cde6da1119800cdeb88800977c2e4c13781dfd06c2a),(4,0x911211111011,0x612c68000257fc9e43601aec4f44b0680ca10c895180de4fd12f480028df66602d1bf6054d0fe7b00069934334182),(4,0x921221121021,0x40537f00256750c302ab87f6a90c2e000450bd0c776f804629fe4713c05a3c2016a1d214000084bcca0006f7078a),(4,0x881281181081,0x8173f800968fb3684d64308113600e80eb022b9746f53676385ce0c1c9f80051ef041033a5ec6eb7d804799e0002bb7c2),(4,0x902202102002,0x1b4a5bf0006bbc871b23125c0002c33c536c00c3eca013600e107b374c0ee47bda8a0879870f47a46c001ed791b00476fe6e),(4,0x912212112012,0x21b00ebef6c9b6cd1ddfa00050be0440617a5f0f6086dbc0301ec49b0066b1fa4a0db60631d8e001597a4a),(4,0x922222122022,0x23609451dc26c065587e6d380aad4ec30a076000b75f648db6e08c0961660000b3fd6d4902b60076b7ce542c60385f200002defd2),(4,0x882282182082,0xa000035afe9b6e0510d4398840d49fd41cac09abf66a06fec00eab000149f00fd74893c68dd0f90006bd8f05b6d92),(4,0x707207107007,0xd942b397321837813ead9ff7980776ff74fec0688fb72984dcfe476da23bf5a000b70f78613f6a7dea),(4,0x717217117017,0x130274bbda020a00068e2fc136e4c0c93c000340fbb989016506980d47db220049f686980117dfea),(4,0x727227127027,0xd940cc82774b69b0001d47a1b004187621982d6e607ad87fd398262010e87e403a7f7ae),(4,0x777277177077,0x11856d43f7461723cdd3600655ec536c00163e7da6db643a93c74b5b002a01e888173d5c0a360124fb86)]),(2269832,[(4,0x500200100000,0x463cd8136d99b600027dfea9da40776e8786047ac77ab98117bc002275f246d8a),(4,0x510210110010,0x6dc1b00cb3a2a80278b69685fba36786015864f6dcdb6f9337fce6005004fd80263d35e),(4,0x520220120020,0x20dc8005341a40f66f002d3eb788001b7ec31a74db72d010d7e7893710d92),(4,0x550250150050,0x1b6050d9a41ef000209faa306d995003e917c0672d1b26030fbc428376),(4,0x501201101001,0x11b604586dbf4db76bc5e01639d04cdb0003bbf9a300046868694013e8d857211b0fc441b446),(4,0x511211111011,0x8012eefa9400a38e84800d85ec9d18e8c268863e405302289c001a89a13360a993ed8a1bfb46c421b2),(4,0x521221121021,0x402307000611c801304436d8bb217c83a6400be1ed8db6085ccc0254fa0036d9a),(4,0x551251151051,0x18941f22e49a9736a0491370350e8436029f2a7c1304ece7a6db56460cdc7000aea6c18cfbc0019fe000118fd2),(4,0x502202102002,0x602bfda59b00612c000baba5e2337011978000118fa1b00afbf6c896ba36cda03724671bcdb6d88c009a67d9a),(4,0x512212112012,0x180029587b1300088e7ab084f9b730226c2f72a6c63dd3b0e66019b0000a5ff8db003486c02),(4,0x522222122022,0xc0b56eec249b6628372b040090060e5dfa640002befc11f868000e97c0a0c0010457ea),(4,0x552252152052,0x43002f5bf250034ffb649b003abe80360c193e9e9b02d2d7b72418252cbb10d3749804457b86),(4,0x505205105005,0x1142f206363e73a87900a46d88da94f421062d40d307c4d68f241dd3c0170fe87952ba0029cf94c007267a2),(4,0x515215115015,0x100042cf030647a0a4079002ca95f4fa005f257abe7028bb1ec180028bb1f9794124408095cae),(4,0x525225125025,0x1b6033bac7b8c004e67b1a902a8e56983362e27f1b0c60134fec5f5116e1c005e39a3b200017efba),(4,0x555255155055,0x724700550f09b214b5639a39b01240df7cb20a65339b337896b8e000ae0e4609a4e64fcc11a5cc4d40003e5792)]),(2114184,[(4,0x400200100000,0x182810d1a06c4a6db34c374061e3d7e57b6097769b08e61136ba80a6df3c389f8020f38965cdbf4316),(4,0x410210110010,0x2028bc0118f3a4362ccb0cdd87590000c3ef1440125cfb6a6d1994c00320f347cdb009a553e46a192),(4,0x420220120020,0x11303a1a29b6685d5d000066078adb7c98871da5c000830f3a8c01f70e807cd8019a3f66da54765a822),(4,0x440240140040,0x23002665782300014cbf0991c3219bb9a7a237c61744e003ac7605f4c6ae6bc8bc23f0ba0a),(4,0x401201101001,0x608c6700042ed88536dba400d55f6d0820813000751b0ca0fd9ed820077c74d4cb0121085f80035a7402),(4,0x411211111011,0x14184c157c2070fda80566a0360da6003bbf8188a8e8debc8d2046c02649f66a6cf293d438d472),(4,0x421221121021,0x1303d0823c8ca81d801108e101b202e5f002069ea6c059b1d1eca1819271f6670145d8ec3a237c91884606e56),(4,0x441241141041,0x4d8002a0bc1d1b64cda01d24df422354d9b424c6593001fee43d98a94be100260971c6d80c68d41b2),(4,0x402202102002,0x1b19e8e9b0d80004a3e08436ccdaceab8006d1ec2d086d4d8003cfbfa4d80d2ba5b60dbc6),(4,0x412212112012,0x100e51fb95378c00837508736c0041ff76253f000b64cf848d81b912d30c02d3e81640064973dd45de0275cc1a2),(4,0x422222122022,0x8dbf367e1e668f9e6081c5363505200b9fa591b000e33f99d040167447c66cf21b64b024cf741a),(4,0x442242142042,0x46c02a707f187f4c01b17608860c406508e7f536c07497c00087c78b90023e6a06b0926fb17a6c000497fd36d8a),(4,0x404204104004,0x18004035be0d85c745ea44626d8bf36c02c52db0aa1b23e8bc00135dd80b98c976002edc2013600118f8a),(4,0x414214114014,0x6c00340ff2810af80258e43d9b0036f0dec4283b0a8e9f6180b2e91ec2d9fc02bc9ec7b084c506c0061f279a),(4,0x424224124024,0x6c0008a2f43302b8f1a81b320cdeb09c46506d988e1d1f2c38c05826a0a9b4623d2bdf32c7fd300266e60ce),(4,0x444244144044,0xa18002573cc4611037b9eafc40024b5ee995680ee02cbfaf3d0d15c0028ad293075d7503536c1a55dad4316800022ffa2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g10ok : ∀ e ∈ c10g10, c10valid e = true := c10good c10g10
abbrev c10g11 : List ExplicitEntry := [(2098312,[(4,0x900200100000,0x6165b380045a3b00c800d151f044646d80084fc13616ca4f4776c001b4fb3e81b9b47ec836c0031baffa),(4,0x910210110010,0x2806f4bd18db689b6c1cc05449ec6a200c23400005bfead008a5edbb0c0009fa57cb6d82),(4,0x920220120020,0x50001047994369839c39c68d4219a4ab78000cf4f5b9b00815b416f6021e5a0b263d305f80304143e31a02),(4,0x880280180080,0x6c80f954c001a99e94689c0316e9c9b6048a87940a4011970005a7d1a9808aab916c43549b63879ef20cf4180849ea6),(4,0x901201101001,0xd827df761c6c0d0d2721c9b1555ac000963807d9e436c881cc0249ee2836acc2d5c8004fa09e06c88e),(4,0x911211111011,0x30201c22580007f7a932721747000c8cffcd81a8ec002b8b445b6001d3fb320670b173b36db6263b81a5a),(4,0x921221121021,0xdb39d7bfd026c00947fd4c01418d835b047d73ffe980983c0007faffcdb00083efb34c010f51bc4d7891c003cf67e8e),(4,0x881281181081,0x1b2c13bd0c0d800acf78a6db9b01784c0015ccd3530c1b00529c87319c0bbd854db68b40034060011a743a),(4,0x902202102002,0x9002d5ea0e7413817c000fb75074a864088f838846c93468f9727f40c618003573f136db6493131eebeb6),(4,0x912212112012,0x874146193dc00c31e82cdb60066b1f00c00cd63c832218005cb7cd6f60901ade34300028df0001343f2740cbc1cd0de),(4,0x922222122022,0x1f37160a22e190d1c2f3700704e16d82a14700041db9d4d08680fe9c4600aee7bf291b089978d20401dfe7b66),(4,0x882282182082,0x18236e43f60b3fa1ab195694a40d932c18011a2fa1b60005fbfa9b6007540fd1b0467fa0a),(4,0x707207107007,0x231359bc00404cec1a402f2b2805f90051cbc8484011fb7208903d03800defb0836db94c05b3072006dea),(4,0x717217117017,0xd4218c73d2e0020f7e804445f50790c19cb61c25001773c000b12e910c50387d9a6106e8c450635e0086c3a),(4,0x727227127027,0xe4ab460406b9ed8a40019c7ccd80010b7b29902f9e35d20db6d9323726aecc5a0a),(4,0x777277177077,0x9b95b506cc80ef2ef50462180203f218c311e7c61b0bc02d02cf764007eba0a6b7b906d82)]),(2167944,[(4,0x900200100000,0x36c000565f690007378000837d98b678000918f26db748092c3ee14c88b7373666c0285f00034b8f4360d95e330a6),(4,0x910210110010,0x20cfa0000233df776c4acc0f5045b60fa347d19b0174d1ede3d40347f00002b97e98509c868e8338fa0c33fc05ad90daa),(4,0x920220120020,0x200170e7e1b6d8008f3fe69b00eed93c831ec86f136db7ab6d814a02750654300fb7da3261f70a),(4,0x880280180080,0x878b800039a5bd9f43c56dc3421806077d01cdb000de5ed165390c05cc4721ca178da311137a1f2),(4,0x901201101001,0x3604c2377c9c41399c000773b00d3636c0e5a4079330400041be6b60399b80018e749460c0a9b467c1602403c00050bf52),(4,0x911211111011,0x2a07802787000115b600c00bf584009827af800142fd9b6001117b569b4688b879489eac813eca0558103e1a12),(4,0x921221121021,0x164e8c0006fbf8b6dda864a9c0028de24125fc811100d85ec018fc03c8501b80033cf76446799f8008ac346310c43dc2),(4,0x881281181081,0x1802745ff314e1ba354da806431ec863f62923b4049c1cfe060c052eb0003cfd09fec60000c873c5e818316),(4,0x902202102002,0x4d8008827bb36db70a86050d65fe0b4c9d141c1b18427b91d580074dd3c508113de74c6),(4,0x912212112012,0x105ed9c001f4ba3a0002c0f879001493901313e1ec3729b60005bdf66f13fe436c98244380065bcc16d800710ff6),(4,0x922222122022,0x21b530201f42440190ae503ada81041741736dbac03ed1e000a1fd089b601591edb7498bfc86de2),(4,0x882282182082,0x10033de000685940eb04bdded94c105417f26c81b7af36e179a49ccc1d21000e9efe2c8da2),(4,0x707207107007,0x236d4d800288f27cd23cb90e01036f99b6db16bccde75366980164fb06),(4,0x717217117017,0xd80f95fb74c001e90fc4b00f989e628360ee2fa742a9b6e08c000c6c7e2a1190d53bd216095fc00266da026),(4,0x727227127027,0x85cb79800055ef128300251f629b0002fdf6e6a998024eff823040298326f8002b2d0cdfa),(4,0x777277177077,0x48190d801c1af6890600774fdd3636374cd21b886c52600970fe05f4c07f747493606df2)]),(2266248,[(4,0x500200100000,0x137e9801c97e8866118dff7080b4c78000c936212826f5f20d30165399a61337dcb6ede),(4,0x510210110010,0x5000d2bed1236c0004b07a260ea330530db6c88f9a3f286f19b6c00539fe0b6c0002af7e2),(4,0x520220120020,0x612ab46f04f839ba793868032c5e0002d6bb82180076dfdbd4cbe89f3696b6d926c00363be6fb6054d75016),(4,0x550250150050,0x36017327f1400cccc003d0e8c9b851763c4e46da311d28eda6c002cebd88c055d7dd2),(4,0x501201101001,0x511a315b6c00dabdec14db6e190c008c0c00021ff47362eda7a3b236c04488f6e9b005c1d9821902fb446),(4,0x511211111011,0x95ce4311527c010bfb0b420a7372a3600baf0f95436da182955d8a4c5d4bc0285f0f336d92),(4,0x521221121021,0x286007e8e8320119137b04db742830001f87e2400263f6e2922e001139f64db68407697b46),(4,0x551251151051,0x40c8db3929d0fd3621ba2e8750db6f536051c7b650d9b10db011545d49182),(4,0x502202102002,0x130a12de000b91343236d80001a878be6d71394d82077d0450630058fa344c0e157080d10dba),(4,0x512212112012,0x205967000e4bd124dd24748c0089bcd59000f67d89980770084f1d0450c11101b624c7e007f4f40a),(4,0x522222122022,0xc08bfe0007027da20007717cb362c057b6c237ab621e16c3d4c04bdd0fd45000260af7e6d82cc4c00201f9aa),(4,0x552252152052,0x36c133d96ca0c213b01967281ab36c004e3f20860145d8fd2449cdb2600149f93986e9f8005bff2ca0503e4bb1f52),(4,0x505205105005,0x2300a7a71ad800dc7fe886c058dfb0cddb6d136e9fa003096d31e362e86246db16),(4,0x515215115015,0xd838c873f7301699780018c7a222d7ec03cf7a41b02d9bf204900da3ce5a0db629bc24e33d0a6ec072570e41a2),(4,0x525225125025,0x60c020d3fe8a043bbc027597f6446c0de84b340c24004187500660bfc7bd40281fe966d8007859eea80089fdf2),(4,0x555255155055,0x16ce436e9a6c58daef3d206127801607fdda61803fdbbe2a13f46f7980019b580005cff421b6d92)]),(2139272,[(4,0x900200100000,0x1b279d780056b1a2bf9b0092fefd322a874436c98509d0a6500000577e4b606cdccd095cd1d243624f6f7000004a6ff7e),(4,0x910210110010,0x4005f63c81000028df24c811601d80009d43417383000871ecc50060f590d5b6df27169805b2bb0aa3eae018fd6c3a),(4,0x920220120020,0x3e4f0180179604b60007f7d130203c8686d8b990d52569600006dfd890d9763b47b9360cf0720f9e24ec39070e),(4,0x880280180080,0x1400b69cc00033ee9a9b0002e5fa79000fef3f06d9ad80fb7c008b97f070b3fa0000665eecdb706c16cd3b75016),(4,0x901201101001,0x20015377d8d801021e6e4900348d26a10db6c928600043bbe560ca739ab8a0c5b4dbec5185c42c00124b406),(4,0x911211111011,0x292f6073d10c479fc20709b2dff9c208236c0022a4f25307c02f70edb176473ba35305d1c0009143fcc0601b00070671a),(4,0x921221121021,0x21800955f840822ba1b343358e007a65a1b866b1e804c02be660001b4fa8093143ec7208c103060a2e6d0280001b37aa),(4,0x881281181081,0x80299f1988f568dd4130cf2b6dab304cfe0079a3c14d1c4002927808d9a),(4,0x902202102002,0x32a30c00a7fa862c0022ecfa036432780583f36c9e618baef9c20a621b0436bc0002d1f98c19faf05d6059d1536fcdb0030c7a2),(4,0x912212112012,0x213e0007b07da80e2de001a76c7240c0b5800328b90a4752e8cd11b0006383f26980320e79bc8db709b02c7e3a22),(4,0x922222122022,0x8c00767f918dde7da982273c0036f7b50200004b180001fefc736d93a409d18000c25e29364d0136d80058dd816),(4,0x882282182082,0x3cc6d7e68c179fedd6c00e1c781b6d92548fa8213000380bf29b4542968e612284e8002130f96),(4,0x707207107007,0x50dd3cd80376affbf922e8db6280025dea18d3600264ff0d9417bc002922d0565f7be40d443299a1ed002),(4,0x717217117017,0x36002cb3f060d43a051546a0d56db14e0c2622061800600fd68c1f100603f0004a3fb912b9c00a9b7bd6),(4,0x727227127027,0x87040a3375032400083cf04dbe646098225630000b936153012d19a02429cc01f14637d02b2d192),(4,0x777277177077,0x30859d0ab002861ee88813848fec3098a46023c9b1c6c0232fecd50c3e78fc81005bf3c8e)]),(2180232,[(4,0x400200100000,0x2800c2f60043000ea9bc98a4cc04f5d2530c46d3ef4422183c11cd53009216a04c8dda65da1e56),(4,0x410210110010,0x1ae6800acebed0c224d00018dfee1e30d80d6cde8cac0d80324f6dd3007ebfb636805ffa1a0a61c14891e8336d92),(4,0x420220120020,0x1b03be28e950c115801032c868e4028dc008d346adb08609bce9b39f6074182627d6db6a244103bd182),(4,0x440240140040,0x430f0e1721c5fde6c990023647b27d9c0a3d90f9e721032e41ca4d93a0000451fe210c80900e7ee000fdb30b6),(4,0x401201101001,0x11b6c6d8000353fd3cd8002838f736dc339033b59800baf3083cc28b6f00075cb5057cdb60b01247cce),(4,0x411211111011,0xc1a2ac00268ec2180a07280d317c9e103e28748921b003c6ed0d47200148d80005fbccfd0b05b0012f76046c00124f8a),(4,0x421221121021,0x6c06dec002c4686e1d73b0006bbd2931321524015db684a6c00005dbecdb04e08c000e5dd2f9b6dc980595ee96),(4,0x441241141041,0x36c40a3fa3cc300278fb68f2050a0701b20a19460022b0ea49800020a7822368f9b00163f419b001eefe2),(4,0x402202102002,0x36df8362e01473a15200095fee9618b3ec1c410e0057aef6361892d7200986d90de37396),(4,0x412212112012,0x218009bc5ee4fbc099f307a983084f0013bbd066db2440a06e00545e8b6d1008e921b0c136010007c830d80ffaf412),(4,0x422222122022,0x8606d80009e3e2c46018479fb1b6004d33e6a86cd2034047db172134838006b9841aa861ab37a12),(4,0x442242142042,0x36061f7b14025fbd8000f03ff66d8001503e8d883b2e41908015a0fbb10028bca064e281800511efd36006f7ef1e),(4,0x404204104004,0xd801357b4765064a5166db26605d5e004b7b5f2e9b4be58174e4db7a24061442e00259da0a),(4,0x414214114014,0x200892fb43061f80179f374c1721b90cc234e6d1100c1ba0d84e6bc000fd661a9286cbbb90e8730c1f5af8000a3da1a),(4,0x424224124024,0xd80cb79080578d41136c033656f24833a304465bd1136c821bd499fa000240f2278f401a9337d8a),(4,0x444244144044,0xa4fd802784db086db6c30fddb742236db0594f001d3e000251d43d88da9b6d9221b6994fa5de21b6002caf56)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g11ok : ∀ e ∈ c10g11, c10valid e = true := c10good c10g11
abbrev c10g12 : List ExplicitEntry := [(2278536,[]),(2164360,[(4,0x300200100000,0x350de3b6000679f489d720000b9bf0b0a63cecc42cb80113fb5f9019dd1b78c9b550dc2),(4,0x310210110010,0xa01e8df1072e00a53478881ea180295f1930b6571d0d906c9e8fb686db0191e40139c73b1802fe43d9a),(4,0x320220120020,0x1b724d8014dff66c8016a3bd0ac73b0668000aa3d8c560d686a6db1b8c1c9b6902a),(4,0x330230130030,0xd897cd800ff9f918332f9801cdb6c8d986f9f42705f686c028bda72619c78017a5d00b60074dbd82),(4,0x301201101001,0x36d81a0d1342c0bbe8d4a9bc0285d4091aab88d848557426200ce1a7e1b3ec561a1a),(4,0x311211111011,0x260050c3cc4600141ef04c40004bbbe460457e001bff506490b300663e76118746e5cc5d32d883093cd1a2),(4,0x321221121021,0xc7271800cc7a81105ae0fb1207f9b6c3d29b9a1bb403bbb8ec4c0963080c408130a76746258f90db0500455bf62),(4,0x331231131031,0x36c1b895e43653788430017701e4cc30f4379a22460045ff76ca06dc2a1801bab000149f128013ffd04e),(4,0x302202102002,0x10a28f0095034f3000ca2bfb6922e64b5cadba00471c3a0136c087ac2fcc61bc7c2000125fc161beae6cde),(4,0x312212112012,0x4dbb1003101d7c3c4365d97b4c36001d4dbed284687b9f0d8e581e2b6000fcee829823d9b00114582058d8b46daa),(4,0x322222122022,0x185597288001b378b3036d70015e761b182c6fb000234fd5302f3f6c56c003a97cd50d8187f981b36d9a),(4,0x332232132032,0x4362460a9effd926050c8e60c408b4ca0d7286a4db072368a1c9c01927432),(4,0x303203103003,0x2119c70039ae08146c001977d5984f67698c1d129b5068986c23153ad110d97d8689f19e006f9e56),(4,0x313213113013,0x191db00278f40919c80eed07ad920d8dfb96c3386000a42bbed6f1720a8306f6f1805cde96),(4,0x323223123023,0x13651b0006c47f126df221b64b011b2401f49b0499868a8038c9cdfa),(4,0x333233133033,0x1b601ff2bf2b6d9300511e000366f04acf840000a13d1880230fb624c5321a00dc98002c6f52)]),(2262664,[]),(2135688,[(4,0x300200100000,0x2022b27da8c1801935f84dbd231d8b22ec1ac80002ad799b44e53d84736049a1e058599f00133e4346),(4,0x310210110010,0x100f4b3a08cf0bfc8026c0b04bc06c09d4330749b60cc4dc04bbe83440023b1fc6da2),(4,0x320220120020,0xc192600b97c8052006e07d8a1da361bb60aa4d1aa6c04ec2f8136dd101712e00348688981da2d846),(4,0x330230130030,0x1c330f9ddcdb808f277d024dbc0e04c01ecf46aa87be0f21420739b34c000b3fb81d822c1f52),(4,0x301201101001,0x4c03b468453fc860cdb66997340008d53f1360af5d90e8c01576c4a6c01a86c0a2c9f84e5bf0f3a),(4,0x311211111011,0xc3600b93896c000edbdd0709b0dc11b024128f471fe6d91880007fc9e694ccf84ffb026db040158752),(4,0x321221121021,0x241ec025bf21cbb649e80e9c8493d126c003e9ff86a1b6cd60a877a15236df9b6daa),(4,0x331231131031,0x660297afbe82325c36002eae3731ee6dd849390d8a6db6d1c890d730114af800257f8a8dbf6),(4,0x302202102002,0x1b000a57e4ec1049fd0936d8ad80165d7ab84a3e01105edb2e0d91e39b01c4168e889ee),(4,0x312212112012,0x21d7dc04900cd63d69180097bc9301337b5203a03f29b6d110d8a4de39406532e0288e6dd2),(4,0x322222122022,0x3887b03ac4fd0828029b6bb034d89ce91d8d36c531079e181630000869e6b71fb245800049ae8768d94d30b000150b446),(4,0x332232132032,0x2800b601d2446dd305deb8019139f2c84f3c86cd301f36f0357300768e7646e4db1e1a9ba22),(4,0x303203103003,0x133721b688800410e564406c0009d7c1480004acfda401a4513dc8d8a6d8000f197b3b6677439aa),(4,0x313213113013,0x20ada60044fe8303320f62a60027e27f38882c206290a0c5b6d826c3388b50546aaf00813cf96),(4,0x323223123023,0xc36069ac1d0a601cbb000599ec5f36c0c37c69049b001e2f000123be136c0021079b85737452297b9800a61f046003a79fa2),(4,0x333233133033,0x1b6c460db67303ac780047af7306f53db64101199b6c0041ff6cd241212603b03800220f52)]),(2107016,[(4,0x300200100000,0x1b08336e6c4c0009cefb492c7008c1e833282cf619328129943e8b763d10034dc4f91419a),(4,0x310210110010,0xdb00011a792e0dcb101a99f6fca89743966de72fe45b682c997d832602f0e00125fb14dba),(4,0x320220120020,0xa0d06a9e01247a02215fcc09ffa113bc495ea4d8278700210b47702576d19236000c57dc6727a396),(4,0x330230130030,0x19802e3f0e9251145d8e000747d8848255779f62c0b427d8bf9829dcd8330b516c000745a406a6dbc0c0030b8ff4e),(4,0x301201101001,0xa30d91ff2805501270198364c07ae8c000311d1cc0b867b5446c1403b6000cfbdf2425ae8d91b012475016),(4,0x311211111011,0xd81d53b08d802304f044003aac20328374bd98002c6f432830005ccf8582e26a10c40ae0159f4a46bcc3018a),(4,0x321221121021,0x1527601761c00020169edb0004293edea1b6cd924de8d1363ab7df62db16021d33a4270dce377b6432b14d1aa),(4,0x331231131031,0x86dbd34003c28f8a230dc847518394dc001daba58c1b7c90d8221812a35bd560fdf660d8a),(4,0x302202102002,0x2000fa7a0b391b400b713f89985e27bc1bdec0000c0fd536dd361f396c1aa1b06bf9ab610992),(4,0x312212112012,0x209b3c0096361936c000963f9ed8117bdbc4dbf620004b1ffa503eafee3736c460195e9240a92f0054c77b2),(4,0x322222122022,0x1b000f70ffeed8037dfd9a6d911a065c5d4eb44065d3001bff0805515c802403f4f43848300577a4a),(4,0x332232132032,0xc0a76d3dd28334fe4374c63ff004f7d0d602b2feb544c9c3215d10b0460f3366c00101fba660dfa),(4,0x303203103003,0x61b436db07841e616cdb6d4db72909e27ecf6dd4dbd4e7af37ae),(4,0x313213113013,0x1001d4ba11b68864a7a85b9b077b6b501740191fbf4c054893eed056ab90708b6ce0000d5bcc40853bdea),(4,0x323223123023,0xa0db158bb0e005d1800096361d14468db16c01967db74c0414f6c986c00050be4a6c1eda2),(4,0x333233133033,0x2f7680001f8fe53c4d8029efba28001137d5260c3140e8cc8000dffeac7771803463a2913980f53986a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g12ok : ∀ e ∈ c10g12, c10valid e = true := c10good c10g12
abbrev c10g13 : List ExplicitEntry := [(2205320,[(4,0x300200100000,0x4800bc94f68a11769cc00427745b99012e1072b6c0518d411a40f29f39093b46c99b51b7d8002477419a012c43f5a),(4,0x310210110010,0x1647012c73236c14c002e67836c0f6b9ba6d80117fc536dca10dbf0b34c0101f40a),(4,0x320220120020,0x9b4da0d2862743ef480da609967be5805f8600b5ac000231ec4c1766c0038d7411c24d6dc80a306d8c4a6ff40201356d002),(4,0x330230130030,0xcf3d80020ffa200a58f68e603a1e68054061b275e667a030959c2db01b16fb6ccd3686c014a762),(4,0x301201101001,0x24227b1cf140381cec05100039c3cc43059ff8406920be00736af14464cc87cf10c1227bc8708019f798a),(4,0x311211111011,0x801ea78d8559f35533b8c36a0fca0215ba334c20cf0028670000985e6c5b679b17f236db64d8004cb782),(4,0x321221121021,0x6e1a35d78d36c591a150136de0004fbf54f0d5b86000d0b3a48ebd000226febcc4bb5e8046d412),(4,0x331231131031,0x985348d684914256bc39b07e4f14003fc3d13003551f430c4b679a13e61e8ff0010b2e88ccd67885a5a),(4,0x302202102002,0x36dfa602940e742497000545fd5b6d9bd3001421f8a303d0260002f3e884f406b4c600135dcc4c8dda),(4,0x312212112012,0x34c4c0c4e60008bba013008c7453212a0110c3a8291b1d73874b4d81453750814003520f3a),(4,0x322222122022,0x60c910a67446c00294fb722003c9fc001f478c460390db44281bd0886e91aac20d7216d1b64280009fbd92),(4,0x332232132032,0x4d2fa1188d0db12e665ccc00f50cc058c3f416604ffb0e4db6d136d69deaf9a26c00038279a),(4,0x303203103003,0xc066b1e8e2609438b800a84fa382034b338c336c0f6afb47360071fa85b46db6ce),(4,0x313213113013,0x243b8ff6000260f99b6047ae371815edbe000284f1750606b0fee986c170024ffde242384db3096d982bb2822),(4,0x323223123023,0x36e0a1804e6f41440313b70232b0269e8c3606035dd1ea44053c806a00c376e00905a02),(4,0x333233133033,0x448ab6007508e84797339830002cebf1340c6de3ef5b010a773b065bd0d898e369800a35e749b5566afa3ad804f51fd2)]),(2176648,[(4,0x300200100000,0x400ac4f298e66fec99a0946b7f01c0603e3d2db3a487466db002512fe26d801ec07d0727a02),(4,0x310210110010,0x401549e107a00bd5f4226c0533f00061feccde22331188ea075cccd9842830004297c2),(4,0x320220120020,0x36002343d0db00853a222323660a55f304c05cd0e93569420edf23b09486dc2),(4,0x330230130030,0x58332c5079db60183eff34436810d8223002b37f8d9fb68ec3966c04f6742114b60063c1a72),(4,0x301201101001,0x6c00d4748183182de79d36c0f059ec226022a9e666c0542d42d1885300a08ba14dab6b7c742),(4,0x311211111011,0x6000eccc0005c4d3d3689191b6008047b84629e5000003a8fe3637d1669e9007e9dbf1b07bd3800479f301a),(4,0x321221121021,0x410db36c504ae8c93238072199bc0796c72b36db6e16d805977df69a03a403a0c1c133086),(4,0x331231131031,0x36d9a20cf200009ecf87301053505536d9236000101fd5281b8018f75bca0db23617c6bc832),(4,0x302202102002,0x9823f790721b47d06288dd01000078afab36e1906dd39b605e518d813153a7e000393f66),(4,0x312212112012,0x503450cb462ca16f4b9b0027b95f09800dba7929b6483407d2a3a16c03a1e86430b006d3a812),(4,0x322222122022,0x50002881fe1b60037bec393607400e258e16da32736de39b051013007c9ed8a),(4,0x332232132032,0x1807caf6ed43d4c64ac63916c5f1afbc6614e7e001863a08d851bcfed0026db6038d6c800048afba),(4,0x303203103003,0x350da8a0c00adc3f288e0c36f9188f0002defe9205dcae0016afb0c8400ceeb3f0293f600122fb26),(4,0x313213113013,0x140019fe8070d0315b408918015a5fb383629b014f58bdc218072bffca78657a60006c5ca4004c4d856),(4,0x323223123023,0xdb0008c6f77b00379ec22601665e05b6c5cc000893f9536d13502ab8fcdc9b56),(4,0x333233133033,0x10c3f001de9fb9a2c676fa9201527f6c0ca9c8d19286026db496509e6e4d011230f41a)]),(2274952,[]),(2147976,[]),(2246280,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g13ok : ∀ e ∈ c10g13, c10valid e = true := c10good c10g13
set_option maxRecDepth 50000 in
def c10rows : List ExplicitEntry := (((c10g0 ++ (c10g1 ++ c10g2)) ++ ((c10g3 ++ c10g4) ++ (c10g5 ++ c10g6))) ++ ((c10g7 ++ (c10g8 ++ c10g9)) ++ ((c10g10 ++ c10g11) ++ (c10g12 ++ c10g13))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 19)
    (selected : c10mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1003010) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=9) (cut:=7) (depth:=3)
    (prefMode:=c10pref) (by decide) c10rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c10g0ok (goodAppend c10g1ok c10g2ok)) (goodAppend (goodAppend c10g3ok c10g4ok) (goodAppend c10g5ok c10g6ok))) (goodAppend (goodAppend c10g7ok (goodAppend c10g8ok c10g9ok)) (goodAppend (goodAppend c10g10ok c10g11ok) (goodAppend c10g12ok c10g13ok)))) hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 7 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

set_option maxRecDepth 50000 in
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro p ht hb hlo hhi w t hmod hrange
  have bound : (Nat.digits 10 p).length ≤ 20 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) p).mpr (by simpa using hb)
  rcases Nat.even_or_odd (Nat.digits 10 p).length with ev | od
  · have dvd := Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq ht.2.1) ev
    obtain h | e := ht.1.eq_one_or_self_of_dvd 11 dvd
    · omega
    · have hp : p = 11 := e.symm
      subst p
      norm_num [show (Nat.digits 10 11).toFinset.card = 1 by decide] at hlo
  · obtain ⟨k,hk⟩ := od
    have klt : k < 10 := by omega
    interval_cases k
    · have len : (Nat.digits 10 p).length = 1 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 1)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 1003010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 1003010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 1003010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 1003010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 1003010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 1003010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1003010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1003010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1003010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1003010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H2_R1_H3_R1.H1 := CryptPrime.PacketNew.excluded
