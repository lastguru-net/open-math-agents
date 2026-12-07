import OMAReductions.R_oeis_a376118_R1_H2_R1_H3_R1_H3_R1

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

def c1mode (k : ℕ) : Bool := decide (k=5)
def c1pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ ((Nat.ofDigits 10 t) < 1443110))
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
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 1443110) : p ∈ ([] : List Nat) := by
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

def c2mode (k : ℕ) : Bool := decide (k=5)
def c2pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ ((Nat.ofDigits 10 t) < 1443110))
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
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 1443110) : p ∈ ([] : List Nat) := by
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

def c3mode (k : ℕ) : Bool := decide (k=5)
def c3pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ ((Nat.ofDigits 10 t) < 1443110))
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
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 1443110) : p ∈ ([] : List Nat) := by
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

def c4mode (k : ℕ) : Bool := decide (k=5)
def c4pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ ((Nat.ofDigits 10 t) < 1443110))
def c4valid := explicitValid trial [] c4mode 4 0
theorem c4good (xs : List ExplicitEntry) (h : xs.all c4valid = true := by
  simp only [List.all_cons,List.all_nil,c4valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c4valid e = true := List.all_eq_true.mp h
abbrev c4g0 : List ExplicitEntry := [(4224,[]),(5760,[]),(4616,[]),(4168,[]),(5704,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c4g0ok : ∀ e ∈ c4g0, c4valid e = true := c4good c4g0
abbrev c4g1 : List ExplicitEntry := [(5256,[])]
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
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 1443110) : p ∈ ([] : List Nat) := by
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

def c5mode (k : ℕ) : Bool := decide (k=5)
def c5pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ ((Nat.ofDigits 10 t) < 1443110))
def c5valid := explicitValid trial [] c5mode 5 0
theorem c5good (xs : List ExplicitEntry) (h : xs.all c5valid = true := by
  simp only [List.all_cons,List.all_nil,c5valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c5valid e = true := List.all_eq_true.mp h
abbrev c5g0 : List ExplicitEntry := [(32896,[]),(50304,[]),(34432,[]),(46720,[]),(36872,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g0ok : ∀ e ∈ c5g0, c5valid e = true := c5good c5g0
abbrev c5g1 : List ExplicitEntry := [(49160,[]),(33288,[]),(38408,[]),(50696,[]),(32840,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g1ok : ∀ e ∈ c5g1, c5valid e = true := c5good c5g1
abbrev c5g2 : List ExplicitEntry := [(34376,[]),(46664,[]),(41096,[]),(37512,[]),(49800,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g2ok : ∀ e ∈ c5g2, c5valid e = true := c5good c5g2
abbrev c5g3 : List ExplicitEntry := [(33928,[]),(42632,[])]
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
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 1443110) : p ∈ ([] : List Nat) := by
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

def c6mode (k : ℕ) : Bool := decide (k=5)
def c6pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ ((Nat.ofDigits 10 t) < 1443110))
def c6valid := explicitValid trial [] c6mode 6 0
theorem c6good (xs : List ExplicitEntry) (h : xs.all c6valid = true := by
  simp only [List.all_cons,List.all_nil,c6valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c6valid e = true := List.all_eq_true.mp h
abbrev c6g0 : List ExplicitEntry := [(425984,[]),(409600,[]),(427520,[]),(439808,[]),(411136,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g0ok : ∀ e ∈ c6g0, c6valid e = true := c6good c6g0
abbrev c6g1 : List ExplicitEntry := [(262272,[]),(344192,[]),(442496,[]),(337024,[]),(435328,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g1ok : ∀ e ∈ c6g1, c6valid e = true := c6good c6g1
abbrev c6g2 : List ExplicitEntry := [(279680,[]),(263808,[]),(362112,[]),(276096,[]),(374400,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g2ok : ∀ e ∈ c6g2, c6valid e = true := c6good c6g2
abbrev c6g3 : List ExplicitEntry := [(345728,[]),(444032,[(1,0x0,0x36898a)]),(294920,[]),(266248,[]),(278536,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g3ok : ∀ e ∈ c6g3, c6valid e = true := c6good c6g3
abbrev c6g4 : List ExplicitEntry := [(262664,[]),(430600,[]),(442888,[]),(296456,[]),(267784,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g4ok : ∀ e ∈ c6g4, c6valid e = true := c6good c6g4
abbrev c6g5 : List ExplicitEntry := [(366088,[]),(308744,[]),(280072,[]),(378376,[]),(262216,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g5ok : ∀ e ∈ c6g5, c6valid e = true := c6good c6g5
abbrev c6g6 : List ExplicitEntry := [(430152,[]),(442440,[]),(426568,[]),(299592,[]),(311880,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g6ok : ∀ e ∈ c6g6, c6valid e = true := c6good c6g6
abbrev c6g7 : List ExplicitEntry := [(410184,[]),(263752,[]),(362056,[]),(431688,[]),(276040,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g7ok : ∀ e ∈ c6g7, c6valid e = true := c6good c6g7
abbrev c6g8 : List ExplicitEntry := [(374344,[]),(443976,[(1,0x0,0x600d9a)]),(327816,[]),(426120,[]),(299144,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g8ok : ∀ e ∈ c6g8, c6valid e = true := c6good c6g8
abbrev c6g9 : List ExplicitEntry := [(270472,[]),(311432,[]),(409736,[]),(295560,[]),(266888,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g9ok : ∀ e ∈ c6g9, c6valid e = true := c6good c6g9
abbrev c6g10 : List ExplicitEntry := [(336520,[]),(434824,[]),(279176,[]),(263304,[]),(332936,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g10ok : ∀ e ∈ c6g10, c6valid e = true := c6good c6g10
abbrev c6g11 : List ExplicitEntry := [(431240,[]),(304264,[]),(345224,[]),(443528,[(1,0x0,0x4ec9ca)]),(329352,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g11ok : ∀ e ∈ c6g11, c6valid e = true := c6good c6g11
abbrev c6g12 : List ExplicitEntry := [(427656,[(1,0x0,0x26292046)]),(300680,[]),(272008,[]),(370312,[]),(341640,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g12ok : ∀ e ∈ c6g12, c6valid e = true := c6good c6g12
abbrev c6g13 : List ExplicitEntry := [(439944,[(1,0x0,0x30628182)]),(312968,[(1,0x0,0x12ba02)]),(411272,[(1,0x0,0x21f11e2)])]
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
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 1443110) : p ∈ ([] : List Nat) := by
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

def c7mode (k : ℕ) : Bool := decide (k=5)
def c7pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ ((Nat.ofDigits 10 t) < 1443110))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(2260992,[]),(2244608,[]),(2262528,[]),(2274816,[]),(2246144,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(2097280,[]),(2179200,[]),(2277504,[]),(2172032,[]),(2270336,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(2114688,[]),(2098816,[]),(2197120,[]),(2111104,[]),(2209408,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(2180736,[]),(2279040,[(1,0x0,0x183fdd2340d8a)]),(2359304,[]),(2129928,[]),(2101256,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(2113544,[]),(2097672,[]),(2396680,[]),(2265608,[]),(2408968,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(2507272,[]),(2277896,[]),(2360840,[]),(2131464,[]),(2459144,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(2102792,[]),(2201096,[]),(2373128,[]),(2143752,[]),(2471432,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(2115080,[]),(2213384,[]),(2097224,[]),(2396232,[]),(2265160,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(2408520,[]),(2506824,[]),(2277448,[]),(2392648,[]),(2261576,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List ExplicitEntry := [(2363976,[]),(2134600,[]),(2376264,[]),(2146888,[]),(2245192,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
abbrev c7g10 : List ExplicitEntry := [(2098760,[]),(2197064,[]),(2397768,[]),(2266696,[]),(2111048,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g10ok : ∀ e ∈ c7g10, c7valid e = true := c7good c7g10
abbrev c7g11 : List ExplicitEntry := [(2209352,[]),(2410056,[]),(2278984,[(1,0x0,0x60830daa)]),(2392200,[]),(2162824,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g11ok : ∀ e ∈ c7g11, c7valid e = true := c7good c7g11
abbrev c7g12 : List ExplicitEntry := [(2261128,[]),(2363528,[]),(2134152,[]),(2105480,[]),(2433160,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g12ok : ∀ e ∈ c7g12, c7valid e = true := c7good c7g12
abbrev c7g13 : List ExplicitEntry := [(2375816,[]),(2146440,[]),(2244744,[]),(2359944,[]),(2130568,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g13ok : ∀ e ∈ c7g13, c7valid e = true := c7good c7g13
abbrev c7g14 : List ExplicitEntry := [(2101896,[]),(2429576,[]),(2400904,[]),(2171528,[]),(2269832,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g14ok : ∀ e ∈ c7g14, c7valid e = true := c7good c7g14
abbrev c7g15 : List ExplicitEntry := [(2114184,[]),(2441864,[]),(2098312,[]),(2425992,[]),(2397320,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g15ok : ∀ e ∈ c7g15, c7valid e = true := c7good c7g15
abbrev c7g16 : List ExplicitEntry := [(2167944,[]),(2266248,[]),(2368648,[]),(2139272,[]),(2409608,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g16ok : ∀ e ∈ c7g16, c7valid e = true := c7good c7g16
abbrev c7g17 : List ExplicitEntry := [(2180232,[]),(2507912,[]),(2278536,[(1,0x0,0x118e8c22ff901a)]),(2393736,[]),(2164360,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g17ok : ∀ e ∈ c7g17, c7valid e = true := c7good c7g17
abbrev c7g18 : List ExplicitEntry := [(2262664,[(1,0x0,0x191146dda)]),(2365064,[]),(2135688,[]),(2463368,[]),(2107016,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g18ok : ∀ e ∈ c7g18, c7valid e = true := c7good c7g18
abbrev c7g19 : List ExplicitEntry := [(2434696,[]),(2205320,[]),(2406024,[]),(2176648,[]),(2274952,[(1,0x0,0x282b4fda0a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g19ok : ∀ e ∈ c7g19, c7valid e = true := c7good c7g19
abbrev c7g20 : List ExplicitEntry := [(2377352,[(1,0x0,0x2012ef4b1201a)]),(2147976,[(1,0x0,0x1331836efe)]),(2475656,[(1,0x0,0x9a27a1d1d2)]),(2246280,[(1,0x0,0x6e0081aa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g20ok : ∀ e ∈ c7g20, c7valid e = true := c7good c7g20
set_option maxRecDepth 50000 in
def c7rows : List ExplicitEntry := ((((c7g0 ++ c7g1) ++ (c7g2 ++ (c7g3 ++ c7g4))) ++ ((c7g5 ++ c7g6) ++ (c7g7 ++ (c7g8 ++ c7g9)))) ++ (((c7g10 ++ c7g11) ++ (c7g12 ++ (c7g13 ++ c7g14))) ++ ((c7g15 ++ (c7g16 ++ c7g17)) ++ (c7g18 ++ (c7g19 ++ c7g20)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 13)
    (selected : c7mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1443110) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=6) (cut:=7) (depth:=0)
    (prefMode:=c7pref) (by decide) c7rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c7g0ok c7g1ok) (goodAppend c7g2ok (goodAppend c7g3ok c7g4ok))) (goodAppend (goodAppend c7g5ok c7g6ok) (goodAppend c7g7ok (goodAppend c7g8ok c7g9ok)))) (goodAppend (goodAppend (goodAppend c7g10ok c7g11ok) (goodAppend c7g12ok (goodAppend c7g13ok c7g14ok))) (goodAppend (goodAppend c7g15ok (goodAppend c7g16ok c7g17ok)) (goodAppend c7g18ok (goodAppend c7g19ok c7g20ok))))) hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 7 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

def c8mode (k : ℕ) : Bool := decide (k=5)
def c8pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ ((Nat.ofDigits 10 t) < 1443110))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(2260992,[]),(2244608,[]),(2262528,[]),(2274816,[]),(2246144,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(2097280,[]),(2179200,[]),(2277504,[(1,0x7,0xc4853004fed28aa398a)]),(2172032,[]),(2270336,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(2114688,[]),(2098816,[]),(2197120,[]),(2111104,[]),(2209408,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(2180736,[(1,0x7,0x6b9edba140f3be)]),(2279040,[(4,0x4320,0x13c271960dd260c92794428e56307e3d9dc014d5dccd98258623f3a),(1,0x5,0x42eea283000ff79a)]),(2359304,[]),(2129928,[]),(2101256,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(2113544,[]),(2097672,[]),(2396680,[]),(2265608,[]),(2408968,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(2507272,[]),(2277896,[(1,0x7,0x1366fa026ada1a)]),(2360840,[]),(2131464,[]),(2459144,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(2102792,[]),(2201096,[]),(2373128,[]),(2143752,[]),(2471432,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(2115080,[(1,0x7,0xd517a)]),(2213384,[(1,0x7,0x1b00c5ff0bc3a8376)]),(2097224,[]),(2396232,[]),(2265160,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(2408520,[]),(2506824,[]),(2277448,[(1,0x7,0x30265b0b6102a)]),(2392648,[]),(2261576,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List ExplicitEntry := [(2363976,[]),(2134600,[]),(2376264,[]),(2146888,[]),(2245192,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
abbrev c8g10 : List ExplicitEntry := [(2098760,[]),(2197064,[]),(2397768,[]),(2266696,[(1,0x7,0x36df086d1e)]),(2111048,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g10ok : ∀ e ∈ c8g10, c8valid e = true := c8good c8g10
abbrev c8g11 : List ExplicitEntry := [(2209352,[]),(2410056,[(1,0x7,0x983f642872)]),(2278984,[(4,0x4310,0x8e16daa2c0a109ec0a30f04e4e8a91f0503b6),(1,0x5,0x6db66edb46)]),(2392200,[]),(2162824,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g11ok : ∀ e ∈ c8g11, c8valid e = true := c8good c8g11
abbrev c8g12 : List ExplicitEntry := [(2261128,[(1,0x7,0x300c085b106c7a7a)]),(2363528,[]),(2134152,[]),(2105480,[]),(2433160,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g12ok : ∀ e ∈ c8g12, c8valid e = true := c8good c8g12
abbrev c8g13 : List ExplicitEntry := [(2375816,[(1,0x7,0xa19084b5d182)]),(2146440,[(1,0x7,0x401405006)]),(2244744,[(1,0x7,0x6484d03a)]),(2359944,[]),(2130568,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g13ok : ∀ e ∈ c8g13, c8valid e = true := c8good c8g13
abbrev c8g14 : List ExplicitEntry := [(2101896,[]),(2429576,[]),(2400904,[]),(2171528,[]),(2269832,[(1,0x7,0x6c0aa360889c2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g14ok : ∀ e ∈ c8g14, c8valid e = true := c8good c8g14
abbrev c8g15 : List ExplicitEntry := [(2114184,[(1,0x7,0x36c8d44a)]),(2441864,[(1,0x7,0x554c862b00b27f56)]),(2098312,[]),(2425992,[]),(2397320,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g15ok : ∀ e ∈ c8g15, c8valid e = true := c8good c8g15
abbrev c8g16 : List ExplicitEntry := [(2167944,[]),(2266248,[(1,0x7,0x60babd926d9a)]),(2368648,[]),(2139272,[]),(2409608,[(1,0x7,0xc6a7ba418ef71a1a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g16ok : ∀ e ∈ c8g16, c8valid e = true := c8good c8g16
abbrev c8g17 : List ExplicitEntry := [(2180232,[(1,0x7,0x36dcdca)]),(2507912,[(1,0x7,0x6450c8321aa)]),(2278536,[(4,0x4210,0xd96fa8e9c21b06376ec5b376c5f0f00b5de0699a1f0e96ae4d1ba),(1,0x5,0x1b53242)]),(2393736,[(1,0x7,0x43514a68d92)]),(2164360,[(1,0x7,0x335fed5a001d47aa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g17ok : ∀ e ∈ c8g17, c8valid e = true := c8good c8g17
abbrev c8g18 : List ExplicitEntry := [(2262664,[(4,0x3210,0x101293991b6d1230e5a1d861a35a831419360140ea0a392fa2299223a),(1,0x5,0x32e2c0101f0bc049e65002)]),(2365064,[(1,0x7,0x6c8a977403c81700a)]),(2135688,[(1,0x7,0x500eb4d43940c1aa)]),(2463368,[(1,0x7,0x36de20c95a822)]),(2107016,[(1,0x7,0x25ef62212)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g18ok : ∀ e ∈ c8g18, c8valid e = true := c8good c8g18
abbrev c8g19 : List ExplicitEntry := [(2434696,[(1,0x7,0x10a07233488ba2a)]),(2205320,[(1,0x7,0x2da9c83045002)]),(2406024,[(1,0x7,0x3106104f50d6)]),(2176648,[(1,0x7,0x208300d8f66022b78a)]),(2274952,[(4,0x3210,0x209821fb6152810dc58669692768e8b9db7631ee),(1,0x5,0x6282c722fa02)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g19ok : ∀ e ∈ c8g19, c8valid e = true := c8good c8g19
abbrev c8g20 : List ExplicitEntry := [(2377352,[(4,0x3210,0x1b665063424d83fe9e8c483765800b32f44b9a0d68886dda),(1,0x4,0x36d5305449a02)]),(2147976,[(4,0x3210,0x1b007e1e442ee7e91b93072ed313646205e7e8066d8042cf22abf456),(1,0x4,0x81b2686d92)]),(2475656,[(4,0x3210,0x10b297d8769536c024ee77662550db711b78603fcd81aa1fa320d8a),(1,0x4,0x231586dba)]),(2246280,[(4,0x3210,0x18ebf720ccd2029b6e6e1cc25ed20db60c9b3222),(1,0x4,0x80a20f482b2d1b2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g20ok : ∀ e ∈ c8g20, c8valid e = true := c8good c8g20
set_option maxRecDepth 50000 in
def c8rows : List ExplicitEntry := ((((c8g0 ++ c8g1) ++ (c8g2 ++ (c8g3 ++ c8g4))) ++ ((c8g5 ++ c8g6) ++ (c8g7 ++ (c8g8 ++ c8g9)))) ++ (((c8g10 ++ c8g11) ++ (c8g12 ++ (c8g13 ++ c8g14))) ++ ((c8g15 ++ (c8g16 ++ c8g17)) ++ (c8g18 ++ (c8g19 ++ c8g20)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 15)
    (selected : c8mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1443110) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=7) (cut:=7) (depth:=1)
    (prefMode:=c8pref) (by decide) c8rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c8g0ok c8g1ok) (goodAppend c8g2ok (goodAppend c8g3ok c8g4ok))) (goodAppend (goodAppend c8g5ok c8g6ok) (goodAppend c8g7ok (goodAppend c8g8ok c8g9ok)))) (goodAppend (goodAppend (goodAppend c8g10ok c8g11ok) (goodAppend c8g12ok (goodAppend c8g13ok c8g14ok))) (goodAppend (goodAppend c8g15ok (goodAppend c8g16ok c8g17ok)) (goodAppend c8g18ok (goodAppend c8g19ok c8g20ok))))) hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 7 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

def c9mode (k : ℕ) : Bool := decide (k=5)
def c9pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ ((Nat.ofDigits 10 t) < 1443110))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(2260992,[]),(2244608,[]),(2262528,[(1,0x87,0x1905563b46cb69b2)]),(2274816,[(1,0x87,0x180179ce90b6c1aa3fd8a)]),(2246144,[(1,0x87,0xd80f2af7dac15a365062)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(2097280,[]),(2179200,[(1,0x87,0xd82302bfe08027fc00427a1a)]),(2277504,[(4,0x85848280,0x46000207f93609782f729b4055677300086c58a000fefd826000776f04436d0db46),(4,0x57472707,0x1b264c5d11da689b000da3f0582103e86533cbd7f60b6cf0a2000084be4404c8d9852),(1,0x77,0x400923cc6189a700119aea6)]),(2172032,[]),(2270336,[(1,0x87,0x2bbd1b726c3012)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(2114688,[(1,0x87,0x6074740d8a)]),(2098816,[(1,0x87,0x1b6e10158c3dfa)]),(2197120,[(1,0x87,0x683720df0991aa)]),(2111104,[(1,0x87,0x30db26d82)]),(2209408,[(1,0x87,0x683c8630009c9ed141b6dc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(2180736,[(4,0x84838280,0xd801c2789b6af9b60006aaf94f0a68daaa00a88c0045bf323fbe82461b6a98016cff2),(4,0x47372707,0x4056ef29b76920dc9362987e47809ac97fd60043d0ec21e6d86a8a73a982),(1,0x77,0x1866f2c001ed74c36daa)]),(2279040,[(4,0x40302000,0x1006fdce79c6f7a36e8d6990fd36dd10a746000576f74cf3081b6c9ed5008b3ceb0287ec0a),(4,0x32220250,0x46c560be09a2246d81349ed80028e7ca4859c83786d8081d1f066d03fd2dfd0a61562c007a5732),(4,0x23035242,0x36d39211cae86fd24342631f60d34c86d1373494abc8906d8000c0ffdcc1b738015b5d046c01838f16),(4,0x4534333,0xc00ae7e4d930b7800cbb7026c80c7f49b026c00983d924df18f8d3506c936c75632ec2300015978a),(4,0x54443424,0xc070afbf30097b8d2323681f81d3b736534e39c086c3567dcc9b6db95326),(4,0x45352505,0x36010b5fe2b0669810af800510e731fb2c00bc6d865403a1fb3486f32318392809470e47a00c75e66),(1,0x55,0x69b536dba)]),(2359304,[]),(2129928,[]),(2101256,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(2113544,[(1,0x87,0xdbd141b2)]),(2097672,[]),(2396680,[]),(2265608,[(1,0x87,0x30e1258bee3360129bd9a)]),(2408968,[(1,0x87,0x21b6f4329e878e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(2507272,[(1,0x87,0x1b00187fa1b603027db2)]),(2277896,[(4,0x85848180,0x40b3f7d870f86e2450ff015a27b8acb9c26c0711ef8319f678588601b02fc236da2),(4,0x57471707,0x6d89aa8e8a212246dbe6801b101e6a02c7f7cb081b468c00174762383908609016f02),(1,0x77,0x951b08894d836)]),(2360840,[(1,0x87,0xc000f8178bb1b6d41e2)]),(2131464,[(1,0x87,0x4601e1af314182)]),(2459144,[(1,0x87,0xc0a5bf6a240daa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(2102792,[(1,0x87,0x304085f42e8b91a)]),(2201096,[(1,0x87,0x46118ccfbdb2)]),(2373128,[(1,0x87,0x98ad800508792)]),(2143752,[(1,0x87,0xc1b72b6daa)]),(2471432,[(1,0x87,0xde0dadecc0c7c368db56)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(2115080,[(4,0x84838180,0x133b2a3610d8013f7f24493c00dfdb024c16a1e1e23036af360934542),(4,0x47371707,0x6db25182613df806218d6a7bd3610fc60013ef8d61f51eda24134f802e4cc0591a2),(1,0x77,0x301b286a040801583081ea)]),(2213384,[(4,0x84838180,0x80395ffe0a18a725f8511a590db360be31f60859f840c4081b60ed816bcf30332336),(4,0x47371707,0x1316c0869cc13075bc206a283689b000cd1f623001357e6cd85fffb410c01b17b86),(1,0x77,0x46fc103025c7346)]),(2097224,[]),(2396232,[]),(2265160,[(1,0x87,0x527a001053f91d2380559f44a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(2408520,[(1,0x87,0x6ddb7227e3ae022)]),(2506824,[(1,0x87,0x436033a2e8c1007283d8a)]),(2277448,[(4,0x85848180,0x2aadc8629b848ddf80289b442364cd90c8014afcd61eef20a4c00410f46),(4,0x57471707,0x306e8db166d81274e84a370b6060617b6682994306fef9b68e),(1,0x77,0xa19e986d9a)]),(2392648,[]),(2261576,[(1,0x87,0x46d060daa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List ExplicitEntry := [(2363976,[]),(2134600,[]),(2376264,[(1,0x87,0xc0b2790623005a7d822)]),(2146888,[(1,0x87,0x4061fe905280d04e505a)]),(2245192,[(1,0x87,0x646360b111a42)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
abbrev c9g10 : List ExplicitEntry := [(2098760,[(1,0x87,0x1c039d7be3232)]),(2197064,[(1,0x87,0xca7440c1da)]),(2397768,[(1,0x87,0x4d941422ad18a)]),(2266696,[(4,0x85838180,0x143b0b67424dbb350c514285068986c564dcdba),(4,0x57371707,0xc9ce9a0981727db2501ed5c00a93a11b0ac0bb509425df409b003c2fbcb01fe500419a1a),(1,0x77,0x990acdd884c1e59f44a)]),(2111048,[(1,0x87,0x1d019376)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g10ok : ∀ e ∈ c9g10, c9valid e = true := c9good c9g10
abbrev c9g11 : List ExplicitEntry := [(2209352,[(1,0x87,0x1812c680db062dba02)]),(2410056,[(4,0x84838180,0x28690366c5300fa1eed1f8580385ec621f77081c1a65e34148ddcd9b992),(4,0x47371707,0x4060784164048fb5044d60462815a0864e8a36db36db2822db2852),(1,0x77,0x31ec5e82502396)]),(2278984,[(4,0x40301000,0xdba4c1e0e9a0a22ed41b751202cdb7813af47a6b014a93f41a),(4,0x31110150,0x12f6a008c7b5000109f8a80e7cd896464cde24613e848868599e0042efc11879aa),(4,0x13035141,0xc003f5e0db68a0100bb017a36054cf66e40225ba09501cca4e4110ca74634626228ec5a),(4,0x4534333,0xc6977468a3005cdf1432af006d3e461b2fc5a5b40acc730a0f8407f9323600ce3f56),(4,0x54443414,0x18f09c01357a29b6dea21b21181956ba3b0557ed8db6f530c75e7422a),(4,0x45351505,0x618021ff64db689050d88040155e3e80b08038d37412d8016ff8a2c0d940214fa42),(1,0x55,0x610ff312836daa)]),(2392200,[(1,0x87,0xcc333252)]),(2162824,[(1,0x87,0x26dc2526742a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g11ok : ∀ e ∈ c9g11, c9valid e = true := c9good c9g11
abbrev c9g12 : List ExplicitEntry := [(2261128,[(4,0x85828180,0x11b0d1e6ea1260a88c00427a0b0e96ea02406798316068410d9a6c01ffb4411a2),(4,0x57271707,0x348304cda1a62871c87c405c67d83cc31b49cb84c12d7db5793335a10e106a),(1,0x77,0x19400d600e)]),(2363528,[(1,0x87,0x89aa008521f9a)]),(2134152,[(1,0x87,0x1fad3cd002a1d9a02a)]),(2105480,[(1,0x87,0x36d89011fb800a31a02)]),(2433160,[(1,0x87,0xc0b4f629a1b06)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g12ok : ∀ e ∈ c9g12, c9valid e = true := c9good c9g12
abbrev c9g13 : List ExplicitEntry := [(2375816,[(4,0x84828180,0x3602177b6c6062fd0d36d11c81e0042dc87a6db6c56c01077f16b0683c26a08cd82),(4,0x47271707,0x1360026b78920d90d1ad4190880e009fb43431375006099b414db786db76),(1,0x77,0x800cadfeadd00a)]),(2146440,[(4,0x84828180,0xa08261800b4f600080930a48732361a03512cc42bf404f46b9f61b2de2),(4,0x47271707,0xc079fb41cb3ea83b0789a33c5ce43c2c6e40005e7e0d436cc81fbaec0a400301fd940bcaba81a),(1,0x77,0x8efd10db0709ed82)]),(2244744,[(4,0x84828180,0x2c0843250aa57fb74d80690f6e9b629affd1a880049cfb936da2),(4,0x47271707,0x1b20a4a85c016ff315b368e730d5814c7083d3766d8a10d9086d82),(1,0x77,0x263d182b3d5e41c808ada3a)]),(2359944,[(1,0x87,0x683649e2)]),(2130568,[(1,0x87,0x4c037572b90376)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g13ok : ∀ e ∈ c9g13, c9valid e = true := c9good c9g13
abbrev c9g14 : List ExplicitEntry := [(2101896,[(1,0x87,0x186e9557cdba6)]),(2429576,[(1,0x87,0x9b9581747208e)]),(2400904,[(1,0x87,0x36d4d800342f16)]),(2171528,[(1,0x87,0xdb6fdb5026867a02)]),(2269832,[(4,0x85828180,0xc98b020570014cf414802297469394db7860e5dd00a0108c3c884c300527a2a),(4,0x57271707,0xc01579fb526dba236d8c1107a21cdb4a6c00260f7a203fc98fd044222),(1,0x77,0x30737a11482e6dc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g14ok : ∀ e ∈ c9g14, c9valid e = true := c9good c9g14
abbrev c9g15 : List ExplicitEntry := [(2114184,[(4,0x84828180,0x50002e1fe26dc2618a5060d8d2fd41936031bf442a0477c1d04b18334b57218a),(4,0x47271707,0x30ce68c74530c52fdc0023fd05169f680a9adaf7a4221b630615742a60c21e8960fa5d19a),(1,0x77,0x642edc00c35f62db66)]),(2441864,[(4,0x84828180,0x36da8a00146e8088de1a8b48022bdd026db34db2640da2),(4,0x47271707,0x8db21000debf250b96f439848bb41291b4100eaf0037bd20a48c01ae7929ea),(1,0x77,0x1b6c04a057db6d9a)]),(2098312,[(1,0x87,0x35ce004a4ff65400fb74c6)]),(2425992,[(1,0x87,0x6d20ab04cfa1a)]),(2397320,[(1,0x87,0xc018d7ec5c07f7d9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g15ok : ∀ e ∈ c9g15, c9valid e = true := c9good c9g15
abbrev c9g16 : List ExplicitEntry := [(2167944,[(1,0x87,0x1900fe00434e626dba6)]),(2266248,[(4,0x85828180,0x630c36db779bd30755a394c60c9d828c68c5887a8100a),(4,0x57271707,0x3604297b076024a74348c0413d84580c89ed924d6006db8498006fdec6d92),(1,0x77,0x36d3031a080201a42)]),(2368648,[(1,0x87,0x420587a7a51418117fef16)]),(2139272,[(1,0x87,0x11d260169e90e)]),(2409608,[(4,0x84828180,0x9b6c4a0d90737d83550db9446edd36c5f1f2b08345030066c7e2),(4,0x47271707,0x2843805c2afc9b1a05e00303ef730b3fc8104cde8002bcfca6d81001639f89b7e424f41a),(1,0x77,0x636c0369e4014c009d7daa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g16ok : ∀ e ∈ c9g16, c9valid e = true := c9good c9g16
abbrev c9g17 : List ExplicitEntry := [(2180232,[(4,0x84828180,0x6db7062008f4124007ccbcd6c0d0180085bc809ca003fa6181e1402421b0fef41d95f61072),(4,0x47271707,0x6c8cd6d8019d7c92482845ece8f3600250fc243f6800c6dbd0c017cfb94384e766c81d6741a),(1,0x77,0x10027ec2073262)]),(2507912,[(4,0x84828180,0x64324764355012afec0c40d3ca0949d2b4686d80169df84d802057dc98a),(4,0x47271707,0x11a1b24c29c57608607cdd80a2800032af15b6c5e9b39767ea0260118ed052),(1,0x77,0xf41850f72d0930dd2)]),(2278536,[(4,0x40201000,0x11bc236d932831b0e135054d819e0efc48c2963d0cc02e89f64a7ba8698074b8005c9a1a),(4,0x21110150,0x9901daf76db0a7e66c6ac8a5ba372cda1802583fd8c34247680080f9086),(4,0x12025141,0x67b603a5702a1939986660477d1db236e460c014627ba685ef63a832124f64306),(4,0x4524222,0x2012f9bd818195703c21b6d56c5405e606698091b2fe36d5283000837f4c80862b1a1a),(4,0x54442414,0x1fac20000e6fd48c12ab7ac12982479a851120d9048001c95684d80261792c226f800adaf04c6529e5032),(4,0x45251505,0x120ddbe8ab9ca4d1d0d34949b060c002caf14400801d8b5b16),(1,0x55,0x30c0260d410581b004d8deae)]),(2393736,[(4,0x83828180,0x1b6c168667fe0012f68a943a26d57001bab444dbf360b939860332078bc0142ec599856),(4,0x37271707,0x36f820908300005f3f860b819a4aa0124fb662017f7611e113f3276e1dfb4d6),(1,0x77,0x100ff5c2012c1b2)]),(2164360,[(4,0x83828180,0xd31330ecf0d079ca04304458a0722009136a048869f9014d91c36d190167f219a),(4,0x37271707,0xd899e1ba09356db114b4e76a83007e330c7991d044dc86c19b6c88b066),(1,0x77,0xd046b81d43985aeda0d6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g17ok : ∀ e ∈ c9g17, c9valid e = true := c9good c9g17
abbrev c9g18 : List ExplicitEntry := [(2262664,[(4,0x30201000,0x6db24a0287ece6ec8dba728600124ff88dca21a6153fb063847803cc7452),(4,0x21110150,0xb0602c67d8b681800971f6e3006e1cbd8d47a60b29d0f5b6e93600a97fb8f07b486),(4,0x12025131,0x8d85a1ef465b6334b900440213ecc35501163ced9200053fff5820466a3c8dda),(4,0x3523222,0xc189b6692833040ca6d49b262832da8cea20079fecde),(4,0x53332313,0x36c5469c031ffd008a06000a23ccc0776f42a88d4402463b9e617f69f6860adf5a22),(4,0x35251505,0x46e0413d37c18023312f1794398899ea12cc04b5cc05b3fb21ea),(1,0x55,0xdb6a30dba)]),(2365064,[(4,0x83828180,0x1304e47b748fd0d0bb5b1c6bf6dbf6600b674804a35f7b7424268f800fdbd969e2),(4,0x37271707,0x6862dd1089004db6c446d8bc9bd6c15d1799f6830b249a1162b21881adba1a),(1,0x77,0x6327afb464832)]),(2135688,[(4,0x83828180,0xc43c7800647f8b0c26db0113047ad429006eadc3d302247d19420a6606c031959d1bd51b76),(4,0x37271707,0x137ed370d05519830300fde5f29b6016c67f930008707da4ccd4073cc3ea062),(1,0x77,0xc423bd415600253792)]),(2463368,[(4,0x83828180,0x140483936afa41b016f1bf053dd86c94db057b93a0c46002b9fa210d92c06bffb000fefd2),(4,0x37271707,0x1b766c022ee894c00d77fc395f3379820ffb236acd8c2c4f423606e81f8a),(1,0x77,0x604c4c006f1d2b7ce)]),(2107016,[(4,0x83828180,0x18234f62458e61823db6846c98027ee8a6d8260bedab10d10c5fa3b33a012),(4,0x37271707,0x8cb9de32828b06c936db464180531e8542196acd2da096814741d8a03fc506894182),(1,0x77,0x30619fb037191ed3a832)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g18ok : ∀ e ∈ c9g18, c9valid e = true := c9good c9g18
abbrev c9g19 : List ExplicitEntry := [(2434696,[(4,0x83828180,0x286db16458f2029b7e2003a3fbf4e0194fb136e50dfb5818b0001a8fca),(4,0x37271707,0x301a8ed1428ac0455a1264930db9660517a821b6c9b6e98f9f9da),(1,0x77,0x500012aff86dbc6)]),(2205320,[(4,0x83828180,0xc03e9d0cdb04d800469e0a5270005eef6450ba311836d930c01d95ec45b43c00393ff6),(4,0x37271707,0x6d80b276828b84c070ed8653074ac20b4c02b06c4a1567cc0800528ff3407f9b00420f336d60ee),(1,0x77,0x6db55b00844fb2)]),(2406024,[(4,0x83828180,0x8403a23b81b6c1f36daad92340053e70829d82416003b6e47cd80456d82186dba),(4,0x37271707,0x20ac13c3a5a24040fa3bd18c02417e48831469eda9b602387a3d4dc18fcf7366),(1,0x77,0x1b626dbc6)]),(2176648,[(4,0x83828180,0x18ab168f046fd8c77cdc9bf62b2e904019b1d4e23600288f40e97d44a),(4,0x37271707,0x7506401783af23602f59bc14c03867d89b22ce7edb54db66b2344e6bb0d541416b0018f7d02a),(1,0x77,0x2a1700a234629e2)]),(2274952,[(4,0x30201000,0x3602d5c00515a491301261ba0c3180326e41150dbe200c70e106b8e21cc1941ba),(4,0x21110150,0x26c5c8010253098ef41192536064dad20c1bd4c8708751eda2c0773c822),(4,0x12025131,0x604fbc204586dea6db85816d9e90cd89038c1974f60a60b9ece5019b6dba),(4,0x3523222,0x201181ec84280a4d0684e470c0a2f890d774e6237223688c056da76a1fdc20c6),(4,0x53332313,0x1b00216f03232819ef6862182187b90c4d13c5e0ca0111b4446c08a939c2),(4,0x35251505,0x187868188a84d153601021ea384394f9d868b60ab6f28053022ffb030c0bf7741a),(1,0x55,0x370256bda69a0d92)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g19ok : ∀ e ∈ c9g19, c9valid e = true := c9good c9g19
abbrev c9g20 : List ExplicitEntry := [(2377352,[(4,0x30201000,0x1000ffde6506125f9ba374e8dd2d826db003f5eeab2fd1929001b47dd24181acf80064da3a),(4,0x21110140,0x265b01a9f50230c893444c80bfa3350050db6a886d8186b4d2d140c0049cf83402463d82),(4,0x12024131,0x600058df24d801ae7da1c2743160dd4c0323e60e36056d0e894a1be6d802c6faa),(4,0x3423222,0x801e484901589f78c301fb6c56014b27f260a99eed086e9b60205e22d876),(4,0x43332313,0x1016e1eeca183cdb07b6d8261e1c07bf5837f3d048b518120f4350db56),(4,0x34241404,0xdb0198f6212000813f936ecc0961bd832004e9bc0c298fb44f0feccd607302e67b46),(1,0x44,0xa1a0decd1a3e)]),(2147976,[(4,0x30201000,0xa0db7cfb11a9c0121da222215b5a334920e86423629842c3d24c0b03b056),(4,0x21110140,0x36d9043c421bf5180260fef1936c8d9606660e14fb230b22c0060da62),(4,0x12024131,0x1b6d060d140366f782807c31ac18cc122bb0dd44d5360eef800f3f415b6c0c911a84a),(4,0x3423222,0x8c516bca03320d36a08880f906d5300179fed36d998ae479833672a36502ac0087fdba),(4,0x43332313,0x3a113425a852468a72306db548018f5e44836db54d8c87fbd8903e1f9ba),(4,0x34241404,0x1b6003617a9b6d13603b9fc871b7494002eac90284302c9fbe4cc5cb7d9346ab17402),(1,0x44,0x503045e13624c59a600d81a6a)]),(2475656,[(4,0x30201000,0x6da1300ff93ed183600960fd26d15018b0c0062fd0da19b6db6e415c17402),(4,0x21110140,0x160d439b6001463e536c8194fc801864731d013607343486db1bc97f20499192c189d801021a0a),(4,0x12024131,0x300783df62836e10c002573e260821cdb410bbe021017be62372cd8a),(4,0x3423222,0x20002d5f43603c36a0a9b6d16d87778d4092834801b003d9f9b9426c0050a3c4c38c9a52),(4,0x43332313,0x21b0052adf120ae47a1fb931fb98206dd50422669b6210051e878a),(4,0x34241404,0x3607e4ad20623669120e614d86ada2a6c388a30810d818e1d39207c35fdb875060080f486),(1,0x44,0x1877380389d1560165747a)]),(2246280,[(4,0x30201000,0x1002e3720a28304c0216c20c361079269e98146fb7560d93e6c0192bc4db52022),(4,0x21110140,0x1006f2f626d80090ff57252f46ab6daa4db833c68cd382888ad8934812),(4,0x12024131,0x8b0e360e15f6898717e72040c136fc218228300878ff30120b5046),(4,0x3423222,0x213426003f1e2a60532f402d811963404db7c618a7ec1cdb2158f806add842),(4,0x43332313,0x9810bf6308db6d536c031ebc0c01533d5302c9d0cc0acbdba9b03323d833600eee7f2),(4,0x34241404,0x61aaba02db1081aec3b140d81b7aa15819377b9b6446c9e),(1,0x44,0xd804811f26c01937b06)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g20ok : ∀ e ∈ c9g20, c9valid e = true := c9good c9g20
set_option maxRecDepth 50000 in
def c9rows : List ExplicitEntry := ((((c9g0 ++ c9g1) ++ (c9g2 ++ (c9g3 ++ c9g4))) ++ ((c9g5 ++ c9g6) ++ (c9g7 ++ (c9g8 ++ c9g9)))) ++ (((c9g10 ++ c9g11) ++ (c9g12 ++ (c9g13 ++ c9g14))) ++ ((c9g15 ++ (c9g16 ++ c9g17)) ++ (c9g18 ++ (c9g19 ++ c9g20)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 17)
    (selected : c9mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1443110) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=8) (cut:=7) (depth:=2)
    (prefMode:=c9pref) (by decide) c9rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c9g0ok c9g1ok) (goodAppend c9g2ok (goodAppend c9g3ok c9g4ok))) (goodAppend (goodAppend c9g5ok c9g6ok) (goodAppend c9g7ok (goodAppend c9g8ok c9g9ok)))) (goodAppend (goodAppend (goodAppend c9g10ok c9g11ok) (goodAppend c9g12ok (goodAppend c9g13ok c9g14ok))) (goodAppend (goodAppend c9g15ok (goodAppend c9g16ok c9g17ok)) (goodAppend c9g18ok (goodAppend c9g19ok c9g20ok))))) hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 7 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

def c10mode (k : ℕ) : Bool := decide (k=5)
def c10pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ ((Nat.ofDigits 10 t) < 1443110))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(2260992,[(1,0x987,0x36d8d90535f43a)]),(2244608,[(1,0x987,0xc0a8257bd040c03c5fbd6)]),(2262528,[(4,0x907985983980,0x11fa16576003f66503a21821e33c0000b6ff4a419f049f800098a6a1a8c31e8de9b02d71ac000e99ec32218002f3cfbb6db000151b7ba),(4,0x87977957937,0x2297e8c8cdab3801e32ec01a0271f8002d75fc56c248a2d41511eb980dce1fb115e39b3710c5386f40a70600113fb46),(4,0x887787587387,0x187ebf001927401b0c979d08c81667b0001f0ff3db670574803278d20d800eab47728001247ec10605f037f2877ba)]),(2274816,[(4,0x907985983980,0x6db430947c00a0d9fe9b61883390d028e300517ec049b00f4bdec536d8a4c5790db24070df992),(4,0x87977957937,0x1b20864ef8003242d8a2006dbd1d86f2d1b644018b980057790d950db6ea0001f577cd9820823de26f633025800a8a97442),(4,0x887787587387,0x34002dfe874a00201527b28217780e583b3dcc5e0b6051fac86dc469e00d439fa75be8c2e01de8b36d821c803f6e)]),(2246144,[(4,0x907984983980,0xdb3dccfedc18d3a6d0005ac6f94433184781940ee40e6801f69bd8a6146be0014857bbe60971900001014f30b69e00016ffb46),(4,0x87977947937,0x60b3e70005b3a38200023d5eed360029b93f4c863fc29d41c2409749800491ec726c7274bdd42520cd8040f6fb318002c56a1ce),(4,0x887787487387,0x3fe7b000061ff9b6c0227fe82930004821fb58792680018d1fea9b0111f67f91b6cda86db2d206bc4714e6046)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(2097280,[(1,0x987,0xdb0ab7e9d400d98251d56f4316)]),(2179200,[(4,0x907984982980,0x100204b4f64000cfffdb6db6cdd00455dae50021d4f624006a1e0000c2fd13600ade2bfd740dae7212e),(4,0x87977947927,0x8051bfb0010000470fe48d87e3aad314281fc00d01c6886d8000fa7fc18396618af60529a346),(4,0x887787487287,0xba3280070bed7887d2e4000bd4f7f188b0637741dd8666c009c8fa7186de24000013ebe49515601127e6a6d800b693d9a)]),(2277504,[(4,0x950940920900,0x20073d787c8c8378d872226f790c8000031bff136dd362ba6c007ddc0000c9b81936c0023e7aadb00b72fdd2),(4,0x580480280080,0x406d9300538c3f09b31a1bc00146bce61e0f400085b7fccd8045f0f0000140fb360914c003fbc0001e2f1a10d910cda4e14c00c6c68d8a),(4,0x942922902880,0x402bfc877eb40888b081baa180be5f60000551e2b036ab5076c2800024d7b23079fe000b99e4b64686c18bef22),(4,0x482282082952,0x1fdf43650a0c0000a31e2f230adee40001abbff686c0135b6f779b863a0f7396e8e00a2fa99b6daa03445a32),(4,0x924904882582,0x6db9469db0c1405e2be4324dbb726c54dbd49b736c28df65980a),(4,0x284084954944,0x18604a0e7411b00328dfe2a18041a7218c76e0045ee066dbf51b0c3787a2a45e9503460038d7ea),(4,0x905884584484,0x1b6004ffe000298afd0c0058fedcb31224d940e49b6a9b00147bf754002dc307f2465d96b00052bed3501aac06c1a),(4,0x85955945925,0x1a00071af67403903d839b6db641000bf77bd4e18316e000d8f5c4b6c9207be79b132366e),(4,0x885585485285,0x914709c00418dd35b6c228b9bff898023d72181463990400015418000115783403dffb74980059ff8000350e04cac5a6c3c701fe),(4,0x507407207007,0x18601e01e0005683dc407cf0bc000048bf88c181849a355807a6fddbc99901dc001a1700a0c0d494c3e26702e01bd0fcdb69491346c1a),(4,0x427227027707,0x1908a312fe00d4f80510e64d36f16c002f81f2940af0020ce54a001512f689b000099fcc378b90002756f82),(4,0x247047727527,0x20021cae0000a07848b7c05cfa6a4c1d3c90e15b6db64db7e501dbf96c5a60a0de23027bf218a),(4,0x57747547447,0x1855dcf8a085000300113df406430c4db348c004b03000020df751b6d5e21b1103b1cecd863800086d1eae),(4,0x757557457257,0x4694dbc1b3dda425c8f43d100ee37000f4df33498000591fd2603326e544c0705830000222e526a0be9f22),(4,0x577477277077,0xd02e6d93f36cd314cfb80038d759b60000727e2991a1b6c23540e0000e3bcc9b0001c45f66d818deef02),(1,0x777,0x7cc730682180bfe60008a5d0e)]),(2172032,[(1,0x987,0xd94008b5db0000755da6c1b3eccf96)]),(2270336,[(4,0x907985982980,0x3000915f6ab0c1132bdb68a0b71f343601aa470a275c80163bb916db64a40230e8d890fea081917a6c32),(4,0x87977957927,0x43002f0be8b611abbf7b04c04876000b1f0000212eb4430049bd7f8385c3f300169ffa1b6db341fd3db008781fb09e16),(4,0x887787587287,0xdc05f3c3c0db6000b36dfc4e60fc6d1c36d80940ce00004e1c898ef4a7b6e4232e600007fbcdd360c1a8e7e8800569ffe6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(2114688,[(4,0x907984982980,0x6367801290600003fbeea30035ffc536da2d8194ce74da41fb64067ce61036480f21ba12400c11a0a),(4,0x87977947927,0x2305db495ee61b246400000c23f136ddb3eb6b033482409f000411f63218f39b94d80496bd811b0129c6c000c5b762),(4,0x887787487287,0x4091bb48c83d8e106a18a85819243c978d4db74b6893173705640827802d6d35621da)]),(2098816,[(4,0x907983982980,0x6cb1214e50316480000680f16581a34f96a73e130027be000b33b1360017c3e136a00fea91e61e8800445ed9c83062fbfde06),(4,0x87977937927,0xd9138a2f3a086d921831700465dd48009f8fd3b6db6f96c2cd3db166623c9e2a12ea64070c00607ac0ce),(4,0x887787387287,0x26d807a5afdd6c41581492f3034e0d346e60e6c04467e54c00104f000149fb0860091dee931215f001a70ec11b0d9601f2a)]),(2197120,[(4,0x907983982980,0x6c24766a0c4db769b000ea3fcdb00079bbc910014717f63400015dfaacdabd802fd369cb645a67b0fde),(4,0x87977937927,0x10012d180004b5f4760149875b981293989835c7dc33661b1b6c000685ec99b6d401db5f30000231e744302c4b8f4a),(4,0x887787387287,0x36c0d85c81eade128f6e0003f4b998c1b6dca775e5031536d00bbcace336e021ca3a33982045bf4363cdb16)]),(2111104,[(4,0x907983982980,0x21b63051034689b001e7df98840002ccf14d80185f000168f600755cc000fd7ebf36866c820be1302eeeeb6),(4,0x87977937927,0x9fd90db730e7968c1401347d41c9b67f92cc00184438da6db626c00abdbd99b0018238fb1b08f638ffba),(4,0x887787387287,0x10370460000779eee6db8487832c87a09360c37c61060c7b618b36ec2afa1a0cbbe07116e16)]),(2209408,[(4,0x907983982980,0x36db62cf3b300889722832778936d94fe0db13d0b795a6001773f75017eec3669b007fd7496c3959d2072e),(4,0x87977937927,0x9802a7357a2db7ea86db036db08e43ab918793f40001cf3f246e5260024243c840050d8f8a),(4,0x887787387287,0x1000f6efcb36aca1b8001c4f616e6026f1b88800101f939b6c00beb1e8623f0f001241e6c8c066d8f0009d85ea36c00f409e0e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(2180736,[(4,0x940930920900,0x1b6000704fd36dc29ac5400c6de00020ffbc646c0f717df05002448a7fbd73109788e001094f2bb66fc7721aa),(4,0x480380280080,0x3856a9bc6a6293930fb390c98c190c53f5bcef26d9a6c00284fba5804e1edca),(4,0x932922902880,0x186313bda3b14180b1479f0ac18024058000a88e26c159180147bb910db00348e7f230885f6db444300bf33acd8116d4762),(4,0x382282082942,0x36db6c5cc09ca31ff79835ce0002a0dfb3040002cd17ba300141ff786d80cf4dec9260b00220d84f36),(4,0x923903882482,0x140001329f85836d91e67b1e764c00067dfd6103609b42e52b3d08218001fb7b048db95b60e),(4,0x283083943933,0x46e1f20007d1dee9b00636e04836004b27d838f6ec86029bdbf9a411e6002c2ebfc736dba1800e90b67ea),(4,0x904883483383,0xdb6007f7dc9b60032f9f64cfb9798000a99eab52c822454fda101a9a7b70a6c2551ae958816f9aa),(4,0x84944934924,0x9802c7e84501f1cf0005bfce8c00fa5f6db9b0e412ee6421b24d9d605b33a94db604db26),(4,0x884484384284,0x28303e884bf241063780001e9fd1902190000207be590001ddfdcb941b7ed051763cc983f3b00306b00003dae647fb40c8ce2178a),(4,0x407307207007,0x2003a4dd87080024fbd8aa212ef776b081b1152fce34e0898360016471b126c6d222600008ab859b63ebef66ea4db66),(4,0x327227027707,0x8031a8733b43bef2802880f90d9141b0688e87ff5304ee551e246d82e103fa1a0ae8fdb6eb643a69800133f52),(4,0x237037727427,0x3400392df7e66c1a1b9cc8c3703089d795b0de263cf1a36c4192700006fbeae6c86a46b90006d07bd6),(4,0x47737437337,0x28068ff6dba340320b3ce9a626e26673c970a61eb74000906f6c5114b46d1e21b8192002f6193dbf803de770a),(4,0x747447347247,0x1427004d274d0c2002d454bc99b6625595a82190a468000a5e3eeca0db626c002b07d1889fc075ee1033231d5514fb26),(4,0x477377277077,0x1b6c0d811673ee4c02ccf64401977ddb1ae7b0763f75c21000b8b6000143fd508000680f70bc117be732),(1,0x777,0x36027f2f0f33622589a52)]),(2279040,[(4,0x400300200000,0x350deb280030be84d881d785e7134c000593e89809d9e00118a9edcdb024316000da1b81903e8db188d85800427a22),(4,0x320220020500,0x36cdf16f0005c2ffba2a874053002ec1ed132a78048bf99360063d7b86d8014eae00005b3e2c4d3f364b6e894c321a2),(4,0x230030520420,0x8002d6b000085df13008813dba6db63e6c6fe63c652798002169e87305cbcc6c02f5df7490013e1fc241b6dd2),(4,0x40530430330,0x46c000ae7e26180793407f536c009ecff886c89ca8f433203093733cdb6d11002ca69f744360009563c1e),(4,0x540440340240,0xdb62d79ae000258db0c6c03e18e8440037751e6128f0066b7bfacc0f00d400db1721d2ca00130ce000467bb0e2000d0a6fa2),(4,0x450350250050,0x8051372be1d09a36088600124fb02300515ed9cc36d827bc8f40c231180c5bea4c04d283f96d91ca),(4,0x302202002550,0x90006a37c4e86d5086d0d8072fb00010b73216068d8143789b68130fbc00071fd8d8102fd9822),(4,0x222022502402,0x30786e0001e68fa2404a18ebc51004b557692156007bba374c10104ac3401810c5ea186f4be6246006e0f8be),(4,0x32522422322,0x6993b6dbe4db02b1e72fc1b4260aff99a369e0291a7185bde70a6000045de86c000ca8f46),(4,0x532432332232,0x105c1d7ebc4d800df2ffd5d4300006c0f9236c00b7fb00002d6f54c4357e001019f04c0248f85d06131f51a8d6),(4,0x442342242042,0xdb0009282fa36006b57e29aa2f0f46c6dbb6283007eb89c5ada3008d256fb2183600037efa1914d00073507b16),(4,0x352252052542,0x120008fc30000920f110c05cdfc000040fe89b07cdcdfa0d18a9ee91830011665fcb500041ff64880f8ddccd6c001f8f26),(4,0x203003552452,0x36c0d131701b010bbdca8c000051d781401460507e923056d1f32200751ce93608d9f60002f83b02db6d9a),(4,0x23503403303,0x1800599e0007428f33733fe89f7e47b6c05573da1b01acb7026c0abbb600009d9d661316fcd1980e4e3fb64dcff0a),(4,0x523423323223,0x1802363f60600128795982fbde1301447b6c9b6c9436c06937791227d010af407fed309b0cf12),(4,0x433333233033,0x720cf3c19dd26dab3600172e000144790bb9808c754070c403df9e88ec0515eed36041711fba270e6dca),(4,0x343243043533,0x26000374feea409909cf0000163fc246dc20eabc00a37f04428e800fc1b9f14c47537bd4a0d800dc53c16cb61bec3b6),(4,0x253053543443,0xd84e470981ea70018ef446a1900502234c50c00ad75f8a18f7e0750160001e01c660827900015f2ff2620029d58000815ef51157011dd6e),(4,0x4553453353,0x6c03573e758d6f72bccb94f9a3b701c54af2b11804a41e0000212f0302fe49edd2363512213da419c00541792),(4,0x504404304204,0x17c39e9bb0016818ed7100eb098001159a59b00212f7acd8a38047a08c409b8016332be0c8c1e84ddc21ad5d80001307c2),(4,0x424324224024,0xd366ca00f53f000d7798b11b6e6d9001afbfdccd805ef1e850c649fcdd8864518b000893eb1b0b440839e0742a),(4,0x334234034524,0x13602d59baf44b572000011778a98214700125788c92a1800c8350c79181788be7fbb6000565f2e605697dd1b60337f742),(4,0x244044534434,0x21be350c536d8001c4fe02180e35800641e04c11578040e1de21fee0002231e0a6c5324f21bc4db21e193bf12),(4,0x54544444344,0x21b0000e22f130edc60022975b860c0149fbd36cb9261f454d60dbba04d2aea7360bbdc00713d248089ace6ce),(4,0x554454354254,0x1482e6eda044e600b6f90db4663eb1e8000257fc08c670de00084b3006c482f99b4002aae2f9621b536db26),(4,0x405305205005,0x26dc8955a000fa5c000209fca80fcec0023875100409d6e0c9b4003ca2afabb6dea46cadebbc4053d5d19a),(4,0x325225025505,0x6d800cbe9f44847d0c00078be8f040c04474ec71402fab003276c730aa9804f5d34c1ba7800f3f5084253e016560009c38c818e7c002e6782),(4,0x235035525425,0x250cf945ecf09d914c4e0025349c4c52fa8000350f6c60e04d0d1bf79806f92043e16420e71300095f1cc05cdb6c000b1ef121c6a0d8008323fda),(4,0x45535435335,0x24766c32305e1f0008c67f910d8018eedfc3600fb7db26db436981f60012b3474402f97c0012a27a1b6c9e),(4,0x545445345245,0x9b0002aef236c0002851fec400007a278282183c0a0cb93c99800c1bf96c03bf361e395b5a000e64f0301124fdba),(4,0x455355255055,0x1b0272fe438c300532e000420dc2136db0581a84e6dde6c0026ee7fe230001c6bc1307374e00000fef826000ccd782),(1,0x555,0xdb724d81fb8a5f92)]),(2359304,[(1,0x987,0x81865cc196db68e)]),(2129928,[(1,0x987,0x13001a2df6f715be9600104472a)]),(2101256,[(1,0x987,0x200b3f80013874941b8b7383cf2a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(2113544,[(4,0x907984981980,0x80f16f2022017dde000425cec789721061a3f860334c70dfc0068279859390c0022fbf15b6d8d0963a06c12),(4,0x87977947917,0xa00083780ba0d0001ba7c108bfed99017f9e602936003c92fc5b000136de28800b03db40f6468db26),(4,0x887787487187,0x30db2a09a336c007b17db4f910c1edc068f1d00036e6f6730578d8a36d82)]),(2097672,[(1,0x987,0xd06817f3a7b14730750adec5a)]),(2396680,[(1,0x987,0xc2e37d0de2db003814fca)]),(2265608,[(4,0x907985981980,0x589871788c0b1f478c460083df742015a5f0000a3deaf93000425f06c2d26c8788820c12bf3141b2),(4,0x87977957917,0x1b0001f6bd4d808153d0088c7c818011b4f8a825dcf00132dc698115760d846d9320a4b2192d803ecf4a),(4,0x887787587187,0x21809f07b05b60d3f27316374f0004b5f930f6bf50689a436c1db6f4a18a)]),(2408968,[(4,0x907984981980,0x60172f6101a1114e005ea3b9634d1e40007eb6fe300f9bdda468bb9bcdc8b87286bb0888d8000da7d94c0daa),(4,0x87977947917,0x3604969d862c0d2bedf230db44848e8000cfbea88003303fdf63e298030939107d3cc981216e0009ab8de),(4,0x887787487187,0x18042d9852c270fba0536e55088e03c81aa6db6e4b3dcb6dbe4d805eef7a3d1da)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(2507272,[(4,0x907984981980,0x2627304806e4722506074a7e0000887ecd800864fc14db236dd26db01400214b0f86),(4,0x87977947917,0x14366b6d5272b621029c698052de002986a0d9460008a5f29b2f3c7f9161800b74fb2),(4,0x887787487187,0xd8362f6e040620746443001057ff6b6cd5850377c8f20c926dd1004417c89006159d8e6)]),(2277896,[(4,0x950940910900,0x2007a69ce404c368c136ed23789b6e46db26c1266c0043f7318109fb0003ecfea),(4,0x580480180080,0xc22ebe60c4033de103343ecf88581b346a2f681b9b2107785c888deada0eb9e46),(4,0x941911901880,0x12969940b0f693f1310d882060441074393000c0d9f23a6e8c520a3a1b1234f862d41f2),(4,0x481181081951,0x21c72e0054f743b50d5c4300badf62e03b26cf225001ba270982abf00129f6212011b7f6a61f48f6c3a),(4,0x914904881581,0x302a66c7980c19b9920067dd2160d800044fea8bd9d1b870e91b911359c8001089fcd36c1e),(4,0x184084954944,0x36c96c403bc006dd381230009c3f073a3c01cc4363111b74a18253d3c80b2851524f126c141dc97c2),(4,0x905884584484,0x51861fb743a34cd3a0e20d3ec3136c9e9000c83ec12a364e6c06d0e8ff1864096e5b0000fef7a),(4,0x85955945915,0x263c6a7000493c660e5780106ea0daa641d1e00f8d1c427fe66b4000e6bf9a800abba290a06026e63fca4260e),(4,0x885585485185,0x3b0ea0d800118fa9b0050057d5100665cc0c8aaf400b6039f29b6d81b002baff99b6da941b20e301fe),(4,0x507407107007,0x6d87d8dc00399389b60b51e0005dbf6f1caf2181a7669f845bf98001f14f769888ac012c6c21801b0fa593d761800345ef95826c9f7a),(4,0x417117017707,0x367737dca6d80052d4f5710839b35b4ed07b9e6c08bdedc21b64943609a694dcf1e),(4,0x147047717517,0x1300cc4cf90803ff78003661e48807036e7bb6cbfb01d09871df6e9d836a9b6c00133df60b36f00b58fed6),(4,0x57747547447,0x26000cc7ed89401db7ecde3f0e001280f82c4ccb21b6e9001d3f19b003c5f454c3415db80030be06d81af65ec2a),(4,0x757557457157,0x65cf3e606db223278038fe328edf526d39686db788c30430d3609b02aed826),(4,0x577477177077,0x41842c1b04db05812dfb61eb983257800f99de630c1cbeac046ddc3d6c00d1b7fa),(1,0x777,0x350202afb0e8c2db30027d722)]),(2360840,[(4,0x907983981980,0x1b004a3cc61b6ed9b8932a2bda9181464e3dd982a0b0013aec033464001ecbad16016b41b00b6e6a2a3ee86),(4,0x87977937917,0x1b640ee1eafe6398434bcb304736c013587782db869b0006f67ca86c1cd809a3983410db00176e7fa),(4,0x887787387187,0x607e340001105e4f30000ee7fd9981a2beb9b1e38e798002ccf448d8049895f07360cd21b01341732)]),(2131464,[(4,0x907983981980,0x3065a9d19adb00235bdd16c61817936d815b6db5446e0c80002bbf85301d5f8001e7792588d10a),(4,0x87977937917,0x59df46d9d0dbc42f3fb60735c6d815854bc012bf99980ed3f78c1badbe0000d0bcd4db8242bb939e866),(4,0x887787387187,0x230014b0fe230001d47b6560deb10006a5be536001c5ffc8a0dbf501157b23d47b9f02)]),(2459144,[(4,0x907983981980,0xc158c1b0027b3e4f3004e2f000104f8592158d2e74a88c800251b782d80717e7fa7320006517ab2a95c00c572819a),(4,0x87977937917,0x183eacc001a03b5b600903ad31334c00b7be1260e6f52db721ab6d8025f4f9b36dbb780e35bdb06),(4,0x887787387187,0x460101fbd6c0102dfda7b5cc1eb00af1c0a809262f336c004285e4fc46cd6d9806)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(2102792,[(4,0x907983981980,0x1509e6d536db24600280d8002735d46c04638679b080f800093efe118d763f6a9b336c00161be0e),(4,0x87977937917,0x80fc033773da98855d80056d70a466e8dc36d8010f3ec19b004288bdc24ef0088af6ae6d999481ca58341f3983a),(4,0x887787387187,0x6c0051dbe493660271730065b7e6f1301837b36b1c505d2cdb3421408acd19a)]),(2201096,[(4,0x907983981980,0xc00eabd89204a2e7f1a60137ad189274e60b44662ef2ba18bb04f03e0076b3ad30e879a3f319f3b99a),(4,0x87977937917,0x6d806ee7af130db629b0048eec50245cd000078affb140011d3a4cac5b800aafe14c0581fd8986d831b3b0002b9f5a),(4,0x887787387187,0x188b8fe82160317f0002edf9b34a6d802c9d8049800420f04c3265000919bf01c000bff8faa)]),(2373128,[(4,0x907983981980,0xdb4e9633bd6d800ae5f8b9985340c0cae8f414c669ec0059d3a92011544f6a930ecae0ec1bb4de2),(4,0x87977937917,0x26df320d98f65d29b6c92444f08213000c613fa9000fb5f2461d8e621b62988e62c004aafe96),(4,0x887787387187,0x301da5fd82d80029abd9255f80089cf53013b3c000737e68c0015287d44600840bd19b0051bc26a1aa)]),(2143752,[(4,0x907983981980,0x506d9c66de730e441061f773e5584fe7bc73668409e00d9bb5b6d833005111e66dac6),(4,0x87977937917,0x60020ff8bb6001b45f14c475f80137e7d191ba68f51d845971ab2000058fee91023dbe74326c18e1cc01e),(4,0x887787387187,0x32d4ff80021ff120a8274000328de6c9b14860062cffa6d80170cf9980e9f61aa99adba6)]),(2471432,[(4,0x907983981980,0x646206000acb50932738e00c6bf9130557cda14344d0003d837f2c46d6c0032cf622c0ee30c244bcefb2),(4,0x87977937917,0x297f6004b49ed1ae35723e9b6e0436db2236c80800308d31c29ee60a183e6),(4,0x887787387187,0xc29d68001949fc615f4f22d711b005e1f6488600d887fc306187eddb36e3b1fd800fcab60936c129c17422)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(2115080,[(4,0x940930910900,0x9b61835a323001f0eea446db764009cfc004d26a1c98046ee836c2c2a5f129b706d8a327f2a),(4,0x480380180080,0x609a080fe48106a7858c00b93dd08c0004fff8cd8005fc9f978b66fedb3604082997c5dc6da2),(4,0x931911901880,0x60796b45640b167809b4e5e0c800edc37e108f99b044c5c1e6db6dbb982e3736c3060030357d9e),(4,0x381181081941,0x50016b720d8a007d8fd1af36db6d9320f6c23657c2014c3841801877a3646d224e3c101f000ee790c3501ba219a4a),(4,0x913903881481,0x6c0e727d9a10c5941997c5b1c4a37736485fd001667e076c01d2b30271c180bd2ff3a9b46),(4,0x183083943933,0x577b1b0670afe54e0c02363ed1986df9b006ca76014c02c6f47f9c1b609c79a2788db76e),(4,0x904883483383,0x8cdb629504737e8003827c11051a332014dfe41d348097bf002a2fa70c8aee6),(4,0x84944934914,0x20146fb7288c536006d078b50823de5d2e46889ce00131f69182a68f1284f4573b58085c79de),(4,0x884484384184,0x46c8f105fd8463109001019e81760b65e00752b7e14c4f6dfb4a00a39ed51001a074c4db66),(4,0x407307107007,0x3601b37bc50c2be257ca91b0007a5fe2405e5d1e246c27000ed8a6c4b3600599a6a32dd0006e5ff8326b3ec346),(4,0x317117017707,0x341c80509ff029cd9ce84300226dfe82003b3a71a7172e6c00165739b021eaba7320560e8d160b5ded9a),(4,0x137037717417,0xdb6023e263fd6d8b100029d5e050dd3a172c57c050c01f0c7bf66df325c47002bf3f6a),(4,0x47737437337,0x80111610360851c000107fe140009278880197700026ae26236075cf000d77dba506d0639f3120008cdf46),(4,0x747447347147,0x1280763f8ee124f20c191b002ae3fa1002050f1a4dc9b0bf023d4cc46f1e60c8200b9a1eda2),(4,0x477377177077,0x32e97f3120de0002231ee94708dbb31b36f6ccdba49801073ed89293a5800449d00e),(1,0x777,0x1b600432bc0db00135bd9a)]),(2213384,[(4,0x940930910900,0x506e180c927d9a6dd9b00770c3e10c0003b6ff88db04ad560113e432465b807f79ba),(4,0x480380180080,0x18b477c00103f03a0a2f53ddbc8000517f6b6dabcc40004bf7999a6d3004553c2a6144665d80c7b0819a),(4,0x931911901880,0x1b6000234bf0cc317dbf7982163da9a263571cc254d861944ee4bac7002015fc4c8945cd0500004d95e0e),(4,0x381181081941,0x1b6c01ea97f8619cdf0a6d9ce0e6e8cec4fffb78a03fc4d4e0091895e8a1b00b93c00102f7c3360427db086dba),(4,0x913903881481,0xdb093b68ba2065ae800a85dde29b2aa1e73051412a6d8098893e8e4029b3e001768f233006adb18b6c301f53712),(4,0x183083943933,0x11b86c861979a37626c008d5f6367bc718002ddb30f4d804f3abfea0002e47d936c584b5d419a),(4,0x904883483383,0xda73d3c4886c206b4fb188d89b6dba600f40ba1003e1c7e0c80131fb60236c0095ee7d2),(4,0x84944934914,0x130031a9ed1c6c73cc5c9cc62e126e84d8f633002851dc8bb1c0332c0014a6c62c34b2e70c8ed2000576f96),(4,0x884484384184,0x143002d47b048601595f8994023a9ddae9800d2b0f5460002b1fc9155f37e8802ea4f90610c0a8a7ffaa),(4,0x407307107007,0x8001f36fc1929afcc5980a71c002a07409b72a804c7cc021b44c0c32e82a805c8e8daa),(4,0x317117017707,0x2836db09b3c63a1141b62886051151bac600ff87000537e60c180c00599e0b6c000935e0cdb1b5f4e4310e9702),(4,0x137037717417,0x2863146a76184073f7f3c4db936042eefb74d0ac1ec6c1a86c8a0000a71fcd6c00ec0f9a),(4,0x47737437337,0x1b6c0da25507d7810c1b40027601a1a0d013800203f3a6d800f837e0d8037974b36c064dbc04dba),(4,0x747447347147,0x4c005722f99a3120baed8066de1b0745700120ba936daa98193902f15b6dc8e8b2192),(4,0x477377177077,0x78421a9c82249d3802a17b00a46dd88c0eebb894832177dc47e33670a2600299795501c3da83b36028d7a18a),(1,0x777,0x86801c871dc6c0376e0013b3d9a)]),(2097224,[(1,0x987,0x6db1583726745a)]),(2396232,[(1,0x987,0x11b6c63d0d800fb79a2)]),(2265160,[(4,0x907985981980,0x306e0ff74002a01d06b6db1486d92d802f04bf1b074a30011c1ec1524099402),(4,0x87977957917,0x595c0008a2f35021b24665eecec10100369f081ab0400581e01edcdfd601fd34244002c0ec24c4fafa83a6),(4,0x887787587187,0x4da7ad3fa18c01e35e8e66c53a3cd21618e801e68c8d09f1a97c4b5800b2b0285c003f5a1a608c6fd1412012)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(2408520,[(4,0x907984981980,0x11800fa8f45b600ba0ca024a0c00384fa128e80028e78a10db0585a3d18a6d81b00028df27e),(4,0x87977947917,0x10d802217486d80a9263ed2134a7b60f60813b017236c6c168f507421b7e594e00024d7fa),(4,0x887787487187,0xc07e1ed826c829b004887dc119ff46c0057f3484d8379f73011b0e548dd113501b16790d05004fbf0018dff82)]),(2506824,[(4,0x907984981980,0x650c0864980be40000a23e4302015ab3da026c0b17ba0cdb7ee2735cde896fd1da),(4,0x87977947917,0x32ae8211a28173cf6da9c1a020d8bf202f4c007c07fbd8a7c6fbd7900281b8418a6d061dd2016),(4,0x887787487187,0xc778600565d0864874c002e7d1d13e2f6003cd1f87b6dab9b6d0d817b7fa526c1664f08202182)]),(2277448,[(4,0x950940910900,0xceb80859a3b6006a1a4a61a5740022b5fa3db6cd4db6309f5300233fd3d0a230c0d6c106a),(4,0x580480180080,0x24180a3be7b056db0003c5f82200599ec199d2ed8006b9a3adb6da903e6af00010ffc34263ee986420d2b8006846503a),(4,0x941911901880,0x82185cf4a000839f65436edb00e5ad0d36d885010f4c14024dfa3b48db6a46dca),(4,0x481181081951,0x182784c0036834b5b502988644b68250056ec76149b00b3ebf36c0647ee136000231f33809e8fde),(4,0x914904881581,0x23a5d400d814e7b7d53500a70e220441dfa111bc488acd8013534143c2fe502a),(4,0x184084954944,0x86d869378b90d370a2fbeb4a48c035e31ee84aed8008efa4391b02a9e9a11b6dd29b6dcc92e),(4,0x905884584484,0x36d92ca0000258f966d917c0b5082013ae829b221896db9b34db601c3caf61192),(4,0x85955945915,0x4044a40fd800983abb001aee1041b6daa60a8bcde3e9e23eee60000288f2360ec67d82),(4,0x885585485185,0x9b1a3c7b61b9b6027bb7a0d2d772073b27a0c2086c3373050e3a81041431e294cc000751cc10b6dda),(4,0x507407107007,0x8de8aebf98001493fd9845cb618a1db3626bdfb06d809143484c0046ef111bf6),(4,0x417117017707,0x36c001319ee2058f6c59b68b600ee0df94d012247e96db02be6b580d32969e0092be8ace8fc000a1fecde),(4,0x147047717517,0x1b6c14374986e1bfda1b2418a6c5515cc03c30e824d802cebdd1b5832),(4,0x57747547447,0x188a44c006c9f4f36c0440700065cd094c1f02c001d5ea06db6dd3600dfc6c0a46d82998ff6d408c2527800745d812),(4,0x757557457157,0x3602a5f800185fe0a180188e96e60038fd40143000481f2936d930b579e22180dcdeda36c9012),(4,0x577477177077,0x26e1218000b9fedc4301e17403606b43e80108f5cf1306c00210dee8808fabcc10284028bb1e8d6),(1,0x777,0x9b6d98224d15e)]),(2392648,[(1,0x987,0x432944d9d35d832)]),(2261576,[(4,0x907985981980,0x436a65db8e8d8a48361386605044db6ed814bad0111c334ccb3618a),(4,0x87977957917,0x30611ec002defd11f4bcdba9b42360009c7e6a15cbc00a076830281a3a050c32801b6db66e),(4,0x887787587187,0x28360628119d0602eb31a591b6da2b338a0d0ce135f2bc84b0ed190d0205052)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List ExplicitEntry := [(2363976,[(1,0x987,0x1878cba2146d92)]),(2134600,[(1,0x987,0x74001b477036c0c6da2a)]),(2376264,[(4,0x907984981980,0xcc0b5a4841419f3236ca1ec6ff7dc50011027efee50511a354c194f800e4fd9b0c81399a),(4,0x87977947917,0x40b60321a136ed2001727e1e5c7f3454220310fad114619a3c0e9ee6136ef6e947a),(4,0x887787487187,0x1302d5d1198004f7f24c317fa2ba0095fa1336a00db0373b7a0a606d3a22d843aabdea)]),(2146888,[(4,0x907984981980,0x4d8a6c1a8600b37f66c901b673003333504110fc037300a6d8ac2f4b801051a02),(4,0x87977947917,0x4045407401b06401e86a69073600bc3e40293006439ec6c1dfbe829b6c9346),(4,0x887787487187,0xc37e9c60140e280e8419e03bd36a043e370098361936d811035296350076007e47b2)]),(2245192,[(4,0x907984981980,0x10e8a00b33fb2631ec8001427cc803cddec726db642d42d41d301391dc08da8d6),(4,0x87977947917,0x9826cefc8488a0993626d8ba684a4024af41260224f628a67e00672f6ce),(4,0x887787487187,0x218188729b6c74647a09a81536c8db6f1cdb4582a23c0011a7b2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
abbrev c10g10 : List ExplicitEntry := [(2098760,[(4,0x907983981980,0x3c2ce60e721b24406cb3a13909b04cc02d21ca0a63edb55805090f92),(4,0x87977937917,0xd83ef74c589467b7c88003b9d415428044067f68c80a7580047fa1a63e2fb1230dd2),(4,0x887787387187,0x4c006d97b55b6045c3474c12ece845b62b6080105539800b22d0948330420c1a)]),(2197064,[(4,0x907983981980,0xc36d8c320766c802dcd10a0ca66569052219894ca3e21ec3d48112b6c59b1cfd3d84a),(4,0x87977937917,0x180c3bf412527f3668c1b60dd06a49fa36730c7903036035daf4026c0d49750d36e0d256e6046),(4,0x887787387187,0x6c0110f42185c3f6053600089becd83935beed0858d415fe131f70c4db6a138f21aa)]),(2397768,[(4,0x907983981980,0x160c5b000481ec96d80135efe56c83467b1c9b007ab6c308ed8815d191b03f3dc832),(4,0x87977937917,0x13f73a360007b5fc460c162ffd9ade051617444d9d3ab801b8a6906c030f8da05560629db00113fba),(4,0x887787387187,0x5836fc9b16601159a73358a0bd0c13169f90e8d800d01e0a381eea0a6d94e390b406)]),(2266696,[(4,0x950930910900,0x36d836c00a26d192836660910fb45328ed1800203e8c302536d8a023f4331a7df43a),(4,0x580380180080,0x36c0133f7600a1b000fa3ea9000ae7e0edb7cd36042b29b400a985664ba33186dc987d0f002113a2a),(4,0x931911901880,0x6e4041bdf280cdac00af4d4db68e21e5e003805ece2836c60169f44a6a184faf003f1a7a),(4,0x381181081951,0x1ae0f2357ef0f3473483903f2804a182e689d1846f92014e1d15ba020c95c80a),(4,0x913903881581,0x118068f96081d3b8022ca46a0c6db6ca808e0f4310754fb6cc6001278760a60713e8f6),(4,0x183083953933,0x14302e259d80105070fdc39191f0027d6e800db74886de0dcee788c300575cfd1b00071cf9a),(4,0x905883583383,0x18c3f68c910c6dd9f90dd2049bf4136dca2005449a43019e34609b6e53dfb9b26),(4,0x85955935915,0x389e00889650233602f5fba353046c8d874db448d91b62b64469cc44281cba2072982016),(4,0x885585385185,0x1800defe880b03a0a506d932636dbe361067d7302a6059fedd18600466faa),(4,0x507307107007,0x1b0677fec2904c7fa33f301ad7f449831dbd0293dcc04d370c0b286fde62669b40a6dd2),(4,0x317117017707,0x31cdfe00362d04d806f4741723414be8cb00021800db3f18c33606f41304c33a32db7c218570ba802),(4,0x137037717517,0x31e42e000608ff200bdb3a326d809b77f91b00149fa26c1043b6012d0fb97301f2bc000903493a0f754b21b3e),(4,0x57737537337,0x60b9321a903b8b0076de809931b650d791805fdf0e8e650dba4c094de404dc1b05fa4da12),(4,0x757557357157,0x9886078ebe8250db17932034184af6498470fb530d38b0010f1ac0491806d41fc55081300ce503a),(4,0x577377177077,0x204488c0021474f11b7ae6db6dd8b5da374c3033fd1fb36db26072efa51b000d07dda),(1,0x777,0x183d77405b090035036)]),(2111048,[(4,0x907983981980,0x23005445d841830138ba526db71143a6d826ebc20431979ec212600294f66a30002f2f9a),(4,0x87977937917,0x3039c8fdb102348f304a2300167fe4db6e9027233e3237216db012ae7a8022052ffec49bd6),(4,0x887787387187,0x40d9dc1a1b15d887140043cb601b6c60ec268ef0b9bb0d5372a27f1f3e4dc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g10ok : ∀ e ∈ c10g10, c10valid e = true := c10good c10g10
abbrev c10g11 : List ExplicitEntry := [(2209352,[(4,0x907983981980,0x21be3370600ac2b4454053e7639db0698273b6081808aef44680c7b3daa6c0e2b3db18024d9d83a),(4,0x87977937917,0x9b68b6001f17f24506283157eb001a64d0110ddb9002fd760cd3000f9bc52cfd182),(4,0x887787387187,0x402b76e9a18368cd8d2fbc00336b425b629890092308d9dce8c980726600044fa7b6007eb416)]),(2410056,[(4,0x940930910900,0x1806c6f6d82c1923a2518000b33daac0231e8c4d8040fed08dc3236c505cfcc001197456),(4,0x480380180080,0x580fb49ec00dc0f825d8e4db0012fcf37db34049981de6f9d1e6da42130edbb0840046379a),(4,0x931911901880,0x23830551940ed306856ae88b6d8a48bc01a64de2980152f902714001537a1a980a67800943a1a),(4,0x381181081941,0x12024acdc82900080feecc30606a0e0c098d686986c1c55edea46c5390220ecc001a7f4c6cc22),(4,0x913903881481,0x27d7b068b104ce9c9b6d59b709b00044fe46ced7d761c246c18864925cf422),(4,0x183083943933,0x36db729022a4c006cda852600f87f649bd79924400303d2d9b68a07f9b26),(4,0x904883483383,0x1b1509bb046c0b11a3a306852ee107bd96f77d40907e3240006979ffb200a75a80b0a37a01441dd3160f87c00655a802),(4,0x84944934914,0x36dd04a506d1c8c051763f46dbb736192bbd086dc282dc3c002ec1e6edb56),(4,0x884484384184,0x36c830478a6e368c6f4531000983dda6c004853ec46af36dd11b682000fb7416),(4,0x407307107007,0x1060d1000783ff4618181ab7471f8e2729b7c39d7b6091a8a0d82),(4,0x317117017707,0x1b0b157f48290818f9679b1ecc010b1a0900085de6d609e0ae409903ad8e00577b5074d80278ec5a6dbd6),(4,0x137037717417,0x1829c57bd102e15688cc1a43c00c4a7c4c7051a6a2c6700d73c800d3d6987e97744a46d82),(4,0x47737437337,0x37af9b46dba7360b1f4f84105007f869c94180457fb83710065bb024c00df7f350030efdc2),(4,0x747447347147,0x44c00006eaf669bde6e88db11b1df71ea089b0206df62f36c1c801e78d04c601b4a6),(4,0x477377177077,0x221d1d3a1b609b00676f60214000b23d1a90150ef20292cbc013af206a86061d22fa203e05f40ee),(1,0x777,0x6243ce8330c52b4d6)]),(2278984,[(4,0x400300100000,0xc01003a5ba6cc9b236007355f4793ed8123b21b7cb6d8a4d8004b1fae8026efc82a),(4,0x310110010500,0xdb0036f7ed0c103bfdb336dd46d8a280047cd08d81f18269e888020c6516fa0d365ca65d1be6),(4,0x130030510410,0x60fefdb636c9124172c03644025771a2886d8210001faf0100857e000f3f9097220b081b28c5053e),(4,0x40530430330,0x400529800419b1030fbb072a6005ba7c16005ccf2109b4ccc92db005ffe4354d8001e37b142a),(4,0x540440340140,0x367d0bf42a8a02a2c1eb6ddb984031ed0a084b3093d2906a1a3a5844fedda),(4,0x450350150050,0x30bcffd0a4014f6e8c4c60d8b66fcde9acdb482873ecc0002d6f363637cd8c0c2fc00b4778a),(4,0x301101001550,0x61c6ac00c38ec382b2f21a32300203da0450e96db7ced4008a8e9a52195180342e41d6dba),(4,0x111011501401,0x1d09f4021401f466c79078410e10c00b577d4db66936e53b9cb6d8b0a37481e040990d8a),(4,0x31511411311,0x89f90c01a8dfb14304459bb0f4c12f6c3981d3ce749b248eada0126dea2273801ba87fcc8005e7ec4a),(4,0x531431331131,0x7b760084be82d98003487ba1d879b1b3011b8cc0008ab43635dc800065e7c9811e4f64e90001fafb1b0025ae504a),(4,0x441341141041,0x280002c9f648125aba350c0021e9940e600fb4dfe946f80e87cc422b720acc262add0006fee40086efa3a),(4,0x351151051541,0x32ad18265c4f4523ed74347d37a595b006f7a8220807fafb850d807cabeb02b9b602563e8e1a0e92e),(4,0x103003551451,0xa01657bc5b638907f4a536d19b06400745b0c6db847ae79f099b61ba),(4,0x13503403303,0x1428b7d805c9a0a61b0fe66e42130644da3d0499421fc0e2f8019e68c9b6e81da30ada1a822),(4,0x513413313113,0x1b005ea3417782061bd1920ce01025b400a0030c9f34906d0c1002460a13e00297f42836dca),(4,0x433333133033,0x51cca033090ab474c3326d6003600ef9f434800a73f6236db391b015287463281a),(4,0x343143043533,0x8000e59e2a30183784069b002fabccd60397b34a4281b7630c0084b507730214600187f20260474f9046),(4,0x153053543443,0x43109bde001be4ff4c0332f6cdb6061b4643e4436d827075853c832600b7bedb986dbe6),(4,0x4553453353,0x4600f86d7439b68bfad01d00f269a6183c574366dfa609007bb4d1cc088968ee),(4,0x504404304104,0xda8866c000fd7da641d2bbd20736c3af5ef4529b6001f4f88800edb605a2218790bdb7ee),(4,0x414314114014,0x40fb0c0d808b1d8549b836192dbf20071cbcd04db008d3e8e4d8f1975b082001befbe6),(4,0x334134034514,0x4c9e011974d405c6d0938097db692a300bfb8002af68e9b7e610f3ed99376d120d715107a23e),(4,0x144044534434,0x1a606d8c346696846dc016ae107981a5dec25c3020ac3000743fc5001b23a29b687f7f1a02),(4,0x54544444344,0xd9c00700259b4a2fa4f000281f64803aa70003f1a31b60d36dea08004b3bc82b0400d0fa81285b58da016),(4,0x554454354154,0x194ec182027c3c20c4c1578c002cfd424c8a91b03beb5d10db604f082d2d362c8ba1d0cd02afa87d14e),(4,0x405305105005,0x31231c001a8bfd11b7adb6024ce3da3200474f484db606237ba32db0890d9d0d3642a968c0db047dfdc2),(4,0x315115015505,0x1b01fdfdc08cd118513034750db6fd36d804c0b413742a92f74d4d8468c3dd330dd2),(4,0x135035515415,0x436c08dd0f41b658b9d199c1b3236c005b87eacd8063d2e8552874548049a9ea166da2),(4,0x45535435335,0x1b68b6c0301bd40d980893dd987d9e008cbd08f236e9418a4001d5de2d800781fb2),(4,0x545445345145,0xdb66f0eb8d8000338fca6db001992f12300c2ae8464f4c246300203e854a0000fef826c5ad1c0036f7900a),(4,0x455355155055,0x9b0001ab7a28d801656c5b367a7b30005c6d0987c3c000bb7c136424800bc3a1269a9b000ceb7d2),(1,0x555,0xa008d5ec21b212)]),(2392200,[(4,0x907982981980,0x50026ad0000841ec9b3b091c001b45e0730c70bd746c9bc7107362450022038404c906000acebed20009377f47e),(4,0x87977927917,0x2bf380a69e888099efb566db24040a989c0b001fdf423167d660db2a02023441ec3f68d92),(4,0x887787287187,0x188f000255fd860daa50407518fd0551beb03b36ba4cb4b301f5678001d2fa28041ba0a4812)]),(2162824,[(4,0x907982981980,0x4146a0c16f6c6cfbb790a66c0815dce819779ec1910c0509d146c10d4f4748c4804b607577472),(4,0x87977927917,0xdc07d9b684409c7b0021f0d091334c02703080d91e061f55b068c0554ac00294e05b7ac46004fbfd48300479cfe2),(4,0x887787287187,0xb11ae3c00400ad355b14d807236e0d845ebb502498004e77a31ead8016ff394474500d9b446)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g11ok : ∀ e ∈ c10g11, c10valid e = true := c10good c10g11
abbrev c10g12 : List ExplicitEntry := [(2261128,[(4,0x950920910900,0x1b00dab4f43681937a3a40b69e40c619d214ae8c9828093007dbed131d677b1301a7f00083fa3a),(4,0x580280180080,0x13726306487ecd1be0c07ed8002cdff53669457a2181c09a2a980a186304f9a9c822),(4,0x921911901880,0x100419f70886f19a0185e1c8318d667b342000178df23001d656bc1eb0603a5f64b6003d8d782),(4,0x281181081951,0x80003b0fe0c07d87db8641a8aed0298d597b168d2be0181bcd00140012b3494db6c8c6bd00090679a),(4,0x912902881581,0x28140cca0936f4c7d3ba42627b3801d461011b76936d48ccc3ee500a),(4,0x182082952922,0x36a10d80362f749180a307b909a3a205b117fa19a883f27b434c32529d74d32ca60151265022),(4,0x905882582282,0x23000acebc8601890f6e936d928db628b7f4004c21ec54c00234f0730193bf726dda),(4,0x85955925915,0x29865000206c00c83ed99400214b60122007afcc00456f50f4c004faf60b052c78000de3ddc8db7646dd002),(4,0x885585285185,0x6d4030a03ed00db7a98605f57fec31b7cc5030287001d71c26021e7cc2de6d0d3c9d411900203d7a2),(4,0x507207107007,0x20006b43d4c4757c87ce4c8882e6c061f0df15b0081a7210903339f00006fdf69020005003f6e),(4,0x217117017707,0x356d1ab620af6001e2fa5230f04dff3496db7c9b0028dd241b6761e9003e1b85b600410ff66),(4,0x127027717517,0x36c0041be6d0d94293600989a59436cd3602903e9ed87d59800a8be507aa363992e6929800c413f17e),(4,0x57727527227,0x400300ff0da895b000fd7c1601ff28ffa6200010affb538030bd6f4a4d800540f7040c097499402e),(4,0x757557257157,0x50366b6415f5bd149b6e4800a93a1b50f10788321a2d80eb4ffb24c37df6000923e64d9a),(4,0x577277177077,0x2eacc094b6db1520f62968736188e52ea580288c876f36da26d8a40224ba1a),(1,0x777,0x2d3c15dec385864d6)]),(2363528,[(4,0x907982981980,0x13f6a0c0013efc448000575fb22c2700c61b0298600fed7f6b91b00ea74fe4db944b1b0c006869e282c09a0a),(4,0x87977927917,0x7000f63f723004c97daa6c09d2bd8f10da5e28b9027086d9980414c000d0b4948d8002b07b11b6c9e),(4,0x887787287187,0x36db7c4c25f45b16f8b6ce40001a35f098026b37c52326241aa8cdefa393d00dfc8d207010df2)]),(2134152,[(4,0x907982981980,0x1b023df6fc5d9431ef60f9b2a815d12a1e79b662180b93d88b6580f9f43441019e0036cd6025809e6fa5a),(4,0x87977927917,0x3039c2d8623769816e18418e85399e903b18602f0f39da837a9206d8815bfe001957402),(4,0x887787287187,0x1a8e9200afe03407ac05da31708633f347419818e5e006adff120177300166790519834db6c6a11bb821b6004c99fa2)]),(2105480,[(4,0x907982981980,0x6164864394887da03f328e8ccd80792b94046dd00e44d4e886618002c6feb6c0b50ad4098c065dcca0211ba),(4,0x87977927917,0x20a978042ee7e7b44013007d4468e9087a22dbc05446b4b4c49416002069c831b6d904000bcde7541b0041e7f0e),(4,0x887787287187,0x2142f6c050bf200936c530201607c30878a016a9ee14db428300299fca)]),(2433160,[(4,0x907982981980,0x30cd1ae7b0c310d99b0276b5d6db6ddc8db17b608318e824436de8ab5c00047cfc6),(4,0x87977927917,0x11b766c00221ff490219754c0035c7b041400144300032dd429206e30d41a08070bfda0d5007f1eefd213de),(4,0x887787287187,0x6069034d10db148002777d442363a4773a80be61677e7ec02a13800285f43441c19a8030247bf6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g12ok : ∀ e ∈ c10g12, c10valid e = true := c10good c10g12
abbrev c10g13 : List ExplicitEntry := [(2375816,[(4,0x940920910900,0x36401aecafa1500449ec130b183a3d4c0988d740485b9803247793df7a19b9b6d8594b5a871b6dca),(4,0x480280180080,0x43000586ff88e536d89b000f8bfa3cc730d803947e7cd0668164abfb6790afcdb26dba),(4,0x921911901880,0x18483c0131f61a6a0508d346ed180875e50123e8e8c005bb7a9849cf40262f9cf8df40ccb15e816),(4,0x281181081941,0x18347fe177488ec19b6db788a99a009f267c5b500003347fba03fc46d9a836c9b6ed6c410f3406),(4,0x912902881481,0x1f2b90c2818057f0360936c4a8a97b574073909a7326c481b5cf41a20bcab8046c2d044da760ee),(4,0x182082942922,0xdb6da04324c07ecf62a0005d1f0c6def005c9d81ac4b69c87487ade6446df2),(4,0x904882482282,0x3627a957391301834ed501930879d1811b6e1c8002b97e8b6db61c4e75d0098be93d084aff3071ed26d03a),(4,0x84944924914,0x101d3f800d7c7f440135b000308e88736de1b62cc057f3628db0005dbf8a608f72cf826daa),(4,0x884484284184,0x1b51e62335a822424a6005447a2d9f0a38003f5d0e924ec000163f9a13dfd0ec1030a0529a32),(4,0x407207107007,0x10f4d91993d40550c23902ad815c11a26d854532f600018a5f96db6cd36da160dea),(4,0x217117017707,0x61b60007acf81860018e5f2e9805e45c81882901a7ba7add3e6e1a640728eb3402007beba3a),(4,0x127027717417,0x30f0dccd1b6ea81d25c0103fc846d800d73d1e98001cdfc1b6cd36dc13081a703446),(4,0x47727427227,0x10301cc9516f42536c15b2980010bb41580275fe6a14998031de0002b2d114327857c81a6c01846a1e8e8b0131f412),(4,0x747447247147,0x232c150e43c66000bcbee98116fec5a648c300804124d0d4da33642d6e5041890660066af44a),(4,0x477277177077,0x1800c0bf46d9171e2d419187c6c02b2d7de26db336735dd90e92360ed0d7e4026c1032),(1,0x777,0x18043feec42812)]),(2146440,[(4,0x940920910900,0x21b078d5fd1cc2a836311675804e06d80c60b6cea049b6db27b00accec4b98098fc00270f66d0005eef17e),(4,0x480280180080,0x3008e1e89366ac53ba7b1b7ba180daa9f4923c955db800179ba539bd950924d41cc36e11f8e72b06408e),(4,0x921911901880,0x24015d40d01a86dc3c87d68e4db6c93099f501155fb03782ec0aa18b06ee82b009fcc000c95a42),(4,0x281181081941,0x30c02e1ce4049b64fca002fee000e4fa315000907bdd2460062f2fa33001956f249b786dfa),(4,0x912902881481,0x8db151b70c2b9e432186c1943686dbc5339e35e905077c8316),(4,0x182082942922,0xd806ae2fd1b02436f6d53600258fe2361826245680ea185fd44d35b1131c00ec3d028eb1a36fc3406de2),(4,0x904882482282,0x4cbb181f6192180196bde246004ebfc0f19600ed5b0ce6d89e876f4711b6d826c70c859410dc0a18a),(4,0x84944924914,0x20a0b36d52c1800b76fe0f4ac870ca00a17c00c347f8500c9ef44a6359cc0052f735374e42331e3f6742a),(4,0x884484284184,0x1840198fcc00056ce15941b72cc001177409b6a8a0018577791b6090c29811963db26),(4,0x407207107007,0x1d015026fd34d803a0af149803a135fc402fa7800b42ff5323a6d9b1a78f356c021f2f608e),(4,0x217117017707,0x3649db6a0d4db768c02e83b052040e91f9b6ed2600eaf6804c348b800871c852),(4,0x127027717417,0xc1ea7218ad16d40108007eb80030be4282ee7803513a0530ee072b6189be1e9c94d3c02f76a0ab04e91e605a),(4,0x47727427227,0x6c019f37e8c3748436c0b06c130c00191f898270f001697e2cc8d984fda0a),(4,0x747447247147,0x8d8107baec11b60003827b29b6030c8ceecda7261fe7c00103e7a04364f2c0029fe986db26),(4,0x477277177077,0xd80ae9bb5918e40010c1f826c0a6f18000a174e53364334d8034d395c800903d9a6df0c19e99bc00010ffca),(1,0x777,0xc805ad3c9f2)]),(2244744,[(4,0x940920910900,0xd82d1977bb602acbd11183021a9e100a14bf7c0013b3ed24000d070001fdd154ddb480285f00164f52c43c6),(4,0x480280180080,0x3030cba3e309f5c008d3504611c3cc862390c04a9335004c5035141b6d5b603eb7e866e0df0eb5006),(4,0x921911901880,0x446724c7491073c03d9745441815e69e66601b08f6f1886da10089f414218ada2ee33e8a6),(4,0x281181081941,0x85b45200c1bc000a2ba21360ecf1600012a75ac163f000284f86706000ff5f74d316476a8f7a376),(4,0x912902881481,0x118b50400b364684889f8400037cfb8a126019b5d04d432b302c00080f50a485fa0014e7f4a6db1b001265fc6),(4,0x182082942922,0x60323b6789b60496198410e6c0120da4b10db6681032c00e88f0e530d5c7ccf480092fed061e80adbffa0a),(4,0x904882482282,0x13c60fdb004a3a3952098157f8083346ae1001f965f968000593f6892497d77411b02527b66),(4,0x84944924914,0x6b468e6460409b4842cab28000a1a5f05b7cc1667b76e46c5236d0c0068160005adc862),(4,0x884484284184,0x21b33601d88ff36611b5c00623ce9d300d9e87d1130408f70a300b28b30e71400d71f6c54043c7800758f442),(4,0x407207107007,0x3608139074b3f80f86ccf64306d8d80249beeac11fbbc0002d3d0588518055db02ca1f8800710c000425a42),(4,0x217117017707,0xc01cf9a11b6c12276a038c3af78e8528f50246013f49d009b6c039f308093600f17db2),(4,0x127027717417,0x2831c006817b235df00545e079805ae3db0a06dba46c00641edc40bfff7ce656f0010b9f7e6416),(4,0x47727427227,0x9a086db1bc74e690cd8339fa256014934453606e1c6cc05603edf000101fcde706c0088b432d1f306),(4,0x747447247147,0x36806a2a1b40221a01150c6a02906819e7227f330708ae0b002ccd20240e68a04043e1d1da),(4,0x477277177077,0x11b26df3231d85321d0cace00f298000c7ba1991b600150ef8a86c82458003857c6f3762c000a07d8a),(1,0x777,0xa001064af130d86d0e608c2026)]),(2359944,[(4,0x907982981980,0x8d8000630f653c61f4e8001956000146fe1286409a72ec43c60c0012f7c08a0b46f93015b560002b2d40d413f8047eec32),(4,0x87977927917,0x4c8d49d0006947c22372f8409e8c339419e8d50e9167ed52203278be503326199f9c6b6d5e),(4,0x887787287187,0x40d96ff9ed35a18006ca9ea9b6015cb45360342e4bc530172fb726c015f2bfb26c013130001f36a1614be0275d41f2)]),(2130568,[(4,0x907982981980,0x177ddcda9860050c3fd36c94a36c0052fd87a6c30acda7acabbb8034a7ca0962001349e26c200e331bec0a),(4,0x87977927917,0xd971877c86460cdff6ae616a5fa325b6000938f045001979abf8c136dcfdd4322e8596060810c2f21e2),(4,0x887787287187,0x600c1bdf9000a13dd980c5bed81a0d670c001e87a9c46461069edca87a578021f0d864a4cc027d692e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g13ok : ∀ e ∈ c10g13, c10valid e = true := c10good c10g13
abbrev c10g14 : List ExplicitEntry := [(2101896,[(4,0x907982981980,0x982d7593d1d051bedb349a45116f21a2830311967d936db610c0008c7e99b00323f66603c0f0028e6101a),(4,0x87977927917,0x1800169fe662ec3ccd267e02837f0ac30d1f43379a8688de5d0c536d0a4e4e8e322866c1a),(4,0x887787287187,0x1b6131b77e8f36163efd41109d78084c0bff983aeb0018ae88922bb0de184007ec11086a100086d686e)]),(2429576,[(4,0x907982981980,0x2634853a3240067837c24c01979c4b6d806803d6e25829f454f414c0b97e36291c01ad5e00120b9061800ccfbd82),(4,0x87977927917,0x1b6dfa06c5a367f1180003b9fd66c0315ebfe931236490014636f716a301427281ca),(4,0x887787287187,0xd978e64e481c6c04d48ca0344300de7800293e852bbc200000947f1205bdd1826d1930149fecddb60263b8001d95a4a)]),(2400904,[(4,0x907982981980,0x11b126e1a661cb6373f801c77501520d8a9c867d1c6822cffa1a6db82002aa6c22),(4,0x87977927917,0x647f7c0051ba1a60b835fa2d21c1c0037bfc2608509d8372f0fa1e40ca68264ac68260270be86e),(4,0x887787287187,0x1b6c59a2716e68c436e9155321c26179e43644d99b00344e58006416)]),(2171528,[(4,0x907982981980,0x140d840c23d0d4e8523004e06000188e8c9b7c2e7e0003fbe2b60013d5e2981e2b60009a0e869807661d42467990c0007f7d82),(4,0x87977927917,0x12f7411f19568bc85b106743d66006d5ef7450086e2bed0c0e6fddb36db78040002231fce),(4,0x887787287187,0xaa9ede0810cd1aabc00491f68ea103c9b0d319b0021061011aa9300176f4364c0484ed09440b25a4a)]),(2269832,[(4,0x950920910900,0x3052470008dbc8318720d648a2b42421b72618fde002b0782200d58c0037fea023068610e46105a10db94d02af13a02),(4,0x580280180080,0x991b204995300066b742611eb98002ee9f43603ab5d1136c0db7488c0aa89e608b168ddcd1e),(4,0x921911901880,0x36d88800122fba98009887e6115730718e7fb0cc802a4e47b1a649577303cb93a6141b60005e5f86),(4,0x281181081951,0xcc36c04403133be865409563001b2fa1ac8409b30018b9c86264193ce93783b49b60dc7576800087d7f1ba053ef9a0a),(4,0x912902881581,0x36d8ad80a67a3a9b33606d5b47a8551ec0cfe12e8426dd362e929d31b606eb6bdba),(4,0x182082952922,0x1801f8c60c6d8011a2f74c2cf9f0021ca3e628366ca04c097406d851dca3b605330530e4048db2),(4,0x905882582282,0x6db702c878032ee0002a5ec2a3b6fc00e9ba39ba0165257d089840cae8a438ca06ccc36c41031fd69c822),(4,0x85955925915,0xdb53200014a7bb320060db04c62e64fa3411800685ee19b938a0089ee600013fe84c12fd80146e901a),(4,0x885585285185,0x130331e8e6db64db6c0002e6fc3d418038bfb4448ed001d3fd790351d864b0e13d86c6c6d94ded501fe),(4,0x507207107007,0xa060018bf89001427dda82c1300393c0002d5d28506d8a6d99b6fd086db6261b36),(4,0x217117017707,0x6c0bff1af9ac030a9eed90829c8fdc88c003ad0f47c8df3b6c20169be8099180fc7b26328b800a2f3d5e),(4,0x127027717517,0x410e36944c1aecd2e9c886c012b9f76a0a0044038d580033db90536ace1068c9b6df086004cb7bf6),(4,0x57727527227,0x3059e99872378d000e58ff9c845346d8aa0007e18000611f8b6da136c0165edd3d89e3e40c99bc084ec7490a0600015778a),(4,0x757557257157,0x130012b9f2312143800ac37c0f36002bf4fd0db6ed4801011b909125200089fbfe460d574f5fa52),(4,0x577277177077,0x1b25e0071df6c9a18b92dcc31db6d800577ec20194e91f6a071ce846db8530018ade4db40250d9a3a),(1,0x777,0x36c00060df4d80596fdf2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g14ok : ∀ e ∈ c10g14, c10valid e = true := c10good c10g14
abbrev c10g15 : List ExplicitEntry := [(2114184,[(4,0x940920910900,0x20019643e4b63639bb80d40c6668f5d80416bd1cb2ae4d1d28938503a5186db0204b7792),(4,0x480280180080,0x61657b6d146e9317b85de10db72f11800087fc8c167e0099f479203fcc300a10adecc8daa),(4,0x921911901880,0x1b6239e81a80b60791dc000842d09326b6dbe49e994013643f6dc000267d420dba41ebd87a),(4,0x281181081941,0x460330c6d2c8db9461a22f63f6d07f412436e9a6c10c261a7d06a1a2c78002b9bc0c9023802298d8b6),(4,0x912902881481,0xdb01851adf230fba0002b97b64db00019cfee434e40002fc3c98c0001a69f4b1db0e003c93406601c0cea1c61445f0006bba3a),(4,0x182082942922,0x19f24e0091bed30713cc1acd84a323cc962d539c221817979d30d35c008bbb04503b3300353f42200866fde2),(4,0x904882482282,0x218032674a58183b7000169f60c9e09691684b0101e8098c6fb506861802a4ffab1c9ee0660a7451fe9e),(4,0x84944924914,0xc1bf11b749b03ede86d5b004a89a4a60084b4c10dea2376e98018b6fba),(4,0x884484284184,0xba8f800146fe86d83be48e8c88ff9802ff3fc1e2965fd0c5981807ef0c1025e0063cdbf9286c5a0306239ea),(4,0x407207107007,0x5447e7e7a0fd0c001bffc811234048d2f4c689fb90dfa6db6c0d80150efab9b6c94032ad41a2),(4,0x217117017707,0x4d82f4bc3a840c1b0661b002c8fb2b687902a6d8011535f1311c7c00cc9d1d38b0d6016b5c8088017f74b6),(4,0x127027717417,0x506c01d78ad04db0153b6f0499c4a19ce49432138df39014c0300fd81b000092fe0ed80953d9a8db06),(4,0x47727427227,0x17f58044fec10284330017bf7443980c7ef6c16196fb629b68e0d5b9ea6d85dc817a2220023e67a2),(4,0x747447247147,0x1a1b4a178000443e811b00f5cfa3a3d43cdb810241ca100226faf54ed1c03b477db2403b972fe4602585f0009f7a0a),(4,0x477277177077,0xc6557a83676c05efb00028bd4216db434a51e002af68c9b036ff001a05e46f6494f6cf61d230291053d4db4c8e56c4a),(1,0x777,0x9b186d8ce414d8001f878a)]),(2441864,[(4,0x940920910900,0x240002dfbfe1847fcf1180093bc002837fc9855c0e8096006fbee4c5fcf9074a0dc118002b07fa),(4,0x480280180080,0x360ac93be80514031bfba7b30567c872b6013bff64cdbe3311bf362cf03162b425b00963dabe),(4,0x921911901880,0x360cf12da12cd02251af02e54af6e4c5f79b5d6e90686d9a60069ee936c0035c87c3e),(4,0x281181081941,0x2a5f40002837d0a09c38834e001c8ef2480aa6bcc51f8e6d88436691a7b01712c2061000647a32),(4,0x912902881481,0x1d036890124dc0021c684a812ded35e0ef9fb02d0018be90287e4000b2bda24c0018dbf99803a7c001926b042),(4,0x182082942922,0x180456f0000a67f2db2c8bfbb3407f980332f00026cfc04c2e86001d87da61807b6b3d536d80054d1e2e46000b57e06db36),(4,0x904882482282,0x141927e91e809b847f9b46c96e800fa9bd05100da7c87a6c1696dfa0366db7246dd2),(4,0x84944924914,0x1a70e74c241b54d3f3a0b9e37a3b661ad300427ced6d1b171cacfa52460002177d098001c3ef36),(4,0x884484284184,0x683232364d8248568421b00032cf8b4440860052dfe33b0e0443e75e2a86c00062e7ea),(4,0x407207107007,0x360099fda30c3bf3b71430fd84e180a6c1ca237e8498181f7d00383344a33582008007266bf8a),(4,0x217117017707,0x30b330087f500004e1df0f4e3e60a6008379e143729b6d99e6878e0014b1d1e981d6ad3941095b1766c03e),(4,0x127027717417,0x9800187fee3cdb440048db223007b2ed00a41b90c12ab534e20020a3c510539e31030ebfa0a),(4,0x47727427227,0x36c01a66e7986001f000ff260b0627b54600048a3783cc01c10d1dcaefe8231d39a3b886e810dba6),(4,0x747447247147,0x28067dd82310acc01459a326d81597f20410a09426cbc6aa06c0268180004ebccf060300515840e6d8a),(4,0x477277177077,0x1b697ae003af7e800d8a004e8c58c9b218001aefb13681b344c0003b0d0528c6bdae966a253303ad11a3644dc2),(1,0x777,0x6d801a12ad82686d8a)]),(2098312,[(4,0x907982981980,0x6dbb200295ff29b0004f7f814e3cf5c43e300599cd4803c0bdfe9f309b3e872220f3e6),(4,0x87977927917,0x1b80e6c1d248c00839fd34cc2188669b0655fecd4c000187faa6d89b601701c2076),(4,0x887787287187,0x236e5602d47b546000a07dc08d9246037efdb19038a9fa113600953de18108c3416)]),(2425992,[(4,0x907982981980,0xca186851800d3d36deac03d76f210983e9e6d14d02df0c6d804a0d994000576f16),(4,0x87977927917,0xb09e000266f875006e69f709b609ef72825b6003443f5e489b00be1cad8040e78000409ec88cca0c000c5ffe2),(4,0x887787287187,0x18600996d206001b736502a4008e9ac08218e9eec206e8800107fda0400025c7e2414c1dcd89313460095147ba)]),(2397320,[(4,0x907982981980,0x204f601fa33da1021a0010fdec9401b83ca06063ff01842ea70a679000124e3f4306db37880059c7e933018a),(4,0x87977927917,0x183824021c000204d3cdb74802c7e77901409d21236db2f0268ebcaf21825063cf4d9ac7ee826),(4,0x887787287187,0x6c04a7e8110004bde29b6dc22008c7300025c7901246db451b62f360010cc7c81357801536f66)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g15ok : ∀ e ∈ c10g15, c10valid e = true := c10good c10g15
abbrev c10g16 : List ExplicitEntry := [(2167944,[(4,0x907982981980,0x30b9bc0002497bae33c5974443dae8c8c05feb0819cdb3a6b77d0a6d8e967e78843808600040ffd2),(4,0x87977927917,0x182a2300155e50618418ba1831836001cf279bd8117bdb841036c6a2e77431030407b84c14c3f6c4c00fd7416),(4,0x887787287187,0x13d5b19963d06a218f3000de5a861b0b05b40661199d1c32360321c0f34d8a765b0f0436de2)]),(2266248,[(4,0x950920910900,0x40d9b643636f52301a4dd8127a0fb0d59b6021832bc1236284007b37a71b0596d73012),(4,0x580280180080,0x20843721c605ee72009b6d0db7cf1ee3d0c8de1728bf374c2befdf1b000425e0e),(4,0x921911901880,0x503b19fec300004a3eea6db70c1e64375a0032c7f649a2882e8a88c059afde06c2218fa12),(4,0x281181081951,0x6c04d026826470986977c00080fc5708c6ae4b909460c03c85ede38868b206d80e79ee8c83fa36df2),(4,0x912902881581,0x18608088e9a1800e310610126d81b7ac98037bc20637203f99934c646ddad805e39a02),(4,0x182082952922,0x14028bf013eb8be96da26001cddfc4500011c7f04d67ad90ecdb7641b61834da4562e001487f336dea),(4,0x905882582282,0xc00a538dd8d6360054ae9490016536fc36cd58000687ff6d83c8518418982a04086db06),(4,0x85955925915,0x1a706d9419900084fd49bf7301a40c001c13d1c6ca16cd8c013b81c00b33506ce),(4,0x885585285185,0x379f009da11e0e8c53802b6b90c460dba804cb36818bc9b46db766e04ef35a31b0131fde2),(4,0x507207107007,0x1001f8f626094fed9a3042a1b78e6c1e861e8d58099bd0963f25600180f421f3e4000260f06),(4,0x217117017707,0x901021982100e65700025eec21c8c00567f78ec83eeab94129893cf7022d75650314d8092bf4fd368d9e8303ca086),(4,0x127027717517,0x6474b60049bffd36d8bdb6e136d99b6004177f4c8c03c69e8236d8a),(4,0x57727527227,0x1436e08004735e49b807118ea04859980515d049b6e6c4790ce94b6c16147985aa0db74e),(4,0x757557257157,0x36dc2d0000d2bf488c09c617a04db6000957fe7ce145d8f4724614a56f395354721b00092761b2),(4,0x577277177077,0x36f68000871e0980a81b000110f41a46412bccfb0e90dbf4880443a83601efa8fe4c0386d6000623d1450030d1a3a),(1,0x777,0x5000220fd94396)]),(2368648,[(4,0x907982981980,0x30234fc1e86d9a28001a0e79b200243f0001f4f47661843e003fada198c89362904190014c0037dad08822b0079261062),(4,0x87977927917,0x180121efc2600794d40d941b17402165e824c11f390836c1215ff426281b346b740ac13a2ec3a),(4,0x887787287187,0xcfb6f00511610328c0d19580008c75801241b858518f6c950cd74ce431361e9aef080510d818eb2fdb16)]),(2139272,[(4,0x907982981980,0x801c8ee822003c03fe454bec08f048b339204336da24304693fa189a00092c33c88dbf6),(4,0x87977927917,0x3674320761cd060037aa3d53080a03bfadb600205fbe136e6403e95f4369ea6db626db0903cdb0ae),(4,0x887787287187,0xc0234f6d1886c000a2fd190082d7dd1c871d1e76cd84b5bf206d0006737fcc2d5f30000d2de2306dfa)]),(2409608,[(4,0x940920910900,0x12ab9803ae8f7080abb6e834db5300ff5d299b4247858002e4e82840d97c0f674d44600d397fa9619f002fef47a),(4,0x480280180080,0x604cfedc181345d18c7f7c0341d41bb36c0003e4f0684360df7400dba53c5c5003210c005455a829a800472e7b16),(4,0x921911901880,0x1ba060b6ef204c4c4f470cdb00080fdbc58603b4ff200610deb9de736cd26cdd94ea0001bc7ba),(4,0x281181081941,0x46fcd82a2e00245c00020dd15ac02bef30002e834410dbc543606c3e3dae730a8ab5a526d80667affb79b606d50da32),(4,0x912902881481,0x80155f80013b9f576dbb4db6d5b0503fa152099c80006ab78b92c70010669e94362fcb10e827d09af41aa),(4,0x182082942922,0x6c06f9f1ee4c04c593f550db66a830022a3e29b010363940244fa30151fef62e200081f2824c0ce27d8a),(4,0x904882482282,0x62878e00155f6086c05df9b080d36d89b70c32d68ddc71dc02b3e88e4c1c69b0002b9f600b0d8003607f2),(4,0x84944924914,0x1b6db436dca9b000f5d7aa6611e60511edb063a1e80021defc49805a852d2861d2),(4,0x884484284184,0x184f08db728873c0323d21f604a1d41181fef0021d7eaa1b64462ba0a6111a22),(4,0x407207107007,0x433796003de9e84536e980a686000a3ae88080fc000080ffd365023608a9cc000449d1cbc978de003f79686b6c0019ff92),(4,0x217117017707,0x60792d044362d302383b6804cb7e4c00854fc8138440f4ebab47240001fdfba6d8b6ef8006d3a08432049fe1a3a),(4,0x127027717417,0x16b736d993348d434204d18a60227ea1af80214fb66581b000c005f4abf3cc1fe54ce8d6),(4,0x47727427227,0x6c0099fbe220642f80001577aa40089fde982fa64384c87f7800d01c68735e6d8b90c439aa80f18f47e2),(4,0x747447247147,0x62d4f56f666d800b4fd9310c04105de86daa9a31ed28fa04980b1dfb64d03053e69af46106fec32),(4,0x477277177077,0x6e4c9008c44a6c00941f45b11ad741bd49800103f888a5a3e4a003e09920330b27b8200a),(1,0x777,0x9b00092d3dd06d5fdb6ce)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g16ok : ∀ e ∈ c10g16, c10valid e = true := c10good c10g16
abbrev c10g17 : List ExplicitEntry := [(2180232,[(4,0x940920910900,0x184d3bec01825da3082d36dd22002481bfccc36c09247b08c400105efbd710d8000d77dcdb6160e89c80a),(4,0x480280180080,0x3610ef9fc2004b007434436c0010ebfa88fdd36439f4e86a0004eefd1302f8869cf36db76),(4,0x921911901880,0xa2c048c06d18d88a3b3a2d26da1b60056d3dba6cc8537356d80057dbfd4db2801a679ce84236dd2),(4,0x281181081941,0x1b05c67000fe9d860c180047fbf89b6c000b33da086c79f2b21f480ff3609abc70b483037ff56a10a0617c00a8ba6a864d1bddf452),(4,0x912902881481,0xa0d8a83f5d87a86154b674226d8142e09f345f2e009474873050efa337450a0fc2f580124c00882c3b84606334ed8c6),(4,0x182082942922,0x100f1c03e890db8640bd90d0d803d9f1fcc7b1d801096806a052320824a736f14c0024f3fe6),(4,0x904882482282,0xc7355c0030472900022dfdb3c404ad5f13b6dba4005737b60a300011a7b766db25001835a0a),(4,0x84944924914,0xcd0739b65b6db5500e09ed4db6ec6e9e43b28e6c0024fb00018634549b1b98ba6072ff742a),(4,0x884484284184,0x6dbf36e1160a00e49cf46263c11768c936c10bf84799857daec526db88000c6dfce),(4,0x407207107007,0x14458084f21fac03f5d14b0943ec11bb6fe60d20067fb454a0d8022e27d16db966db97615c8fa4a),(4,0x217117017707,0x100032afc4d807bbe7cd23000853e06062ddb02941811398003fd82012db23ba3e9a526c503980d18e000551a32),(4,0x127027717417,0x8d3ccce4302360083007d536d8adb41172eee8149f93536815264bbb4cd00d4da2),(4,0x47727427227,0x500143af6e0fa7db966cd029b60181ec026db6dc3506dfa61b417405b004b1c82a),(4,0x747447247147,0x4603e036838430381cc001139d19104205a0118958675bcd804c925eac8c006eaf84463789dee8036dc2),(4,0x477277177077,0x1b0b71a3a10c3ade0080f907ccda027be506b337f7f800a3bf90044004606a0a6db3a92fcda526c069a67d96d92),(1,0x777,0xa001e9f466c0cbd50fc6)]),(2507912,[(4,0x940920910900,0xd803fbf7c60164e829910d80427a5b3032f9800164e4380917080d3048198321041063e740a),(4,0x480280180080,0x36d89b6c0025f9e4f98340be6fc21ff600074fe494a6a0c0db97d363dca3c00042fd8a3603fba3446),(4,0x921911901880,0x5023a7985b6081cf101ba0fc398ad88822bd873cd800350f5360303b87f93677637e4181ac183e),(4,0x281181081941,0x80062ffa00c36c126cc9b7298dee3a3b220aeb26439536001855f8b2e4cf2182),(4,0x912902881481,0x233e6c80010c9bd08c06251ef1982b56c0010973236c00aef7aa827c8f7a2836cd20c2b760f7a60c5e),(4,0x182082942922,0x30bf0b80030fe840de5cc1a98afa46bd14db001717bd11002f518001ba7308360030083ede6d800aa4f46db001b378a),(4,0x904882482282,0x4fa9c00df9bdab88bfe0470ee101a6c0f121ccc9e26133cd9b0240d4214836cdb60ad8956a00e),(4,0x84944924914,0xc81b6698550f8015617f9301a70c0008334365cde6e910dc21c26c0536f7f61860021ee7ede),(4,0x884484284184,0xa000d8da81881f6a5ecd32183a0eed817306891e7c0004b8d1188c018b2bf4c30022ffb74cd8bacb3a009b0000a57e0e),(4,0x407207107007,0x4000d77f16603eb85800296fa426030933017b600edbed526df32d4dccd302c8b62080251fc0001f37da),(4,0x217117017707,0x40299ba8324d2464360991cff001af343220992f30809310db87730800150bcdcc46978073e63c0a1bb6),(4,0x127027717417,0x85bca1ab6005a7feab6d800f4cfe28db6c9b6c48db366c00419e46216e62e),(4,0x47727427227,0x483f6c1467b8000943a12703e786d40844e79e26d81b00150b00008abe9200936680f6c06dee876e),(4,0x747447247147,0x11813fbffff5947b7001e25c85a60d4b74010ebe87ce906c3053bb0e6a11fc306067ea9f40a6d80051efe6),(4,0x477277177077,0x6dbc020020ed1bf48549f6df3e6000833fdcdb0001847f9812649a8126d1848f077307982096),(1,0x777,0x419d0005c6e8220dc9ff0be)]),(2278536,[(4,0x400200100000,0x403267422282627a74374c3a63e001289ec08c66b1c0045168c9807c9ee08db000fc3d136dbd36dea),(4,0x210110010500,0x6de2c80bc671a0a0aefd8657f9017452db66f361d123f6423b1cdb349b223cb6006b980005adb00e),(4,0x120020510410,0xe87e02cb0ea0c10c01081fa228368f60f77c021658ff3400c23509302d17ff609133d000d1fec9e0d29f21fa),(4,0x40520420220,0xda06e9603b990ec1b120b567040f4c43a9801fb590e96c004b4783129f500002395e8b67005200506e9c6c062a8e886),(4,0x540440240140,0x1b1bd93cd4db00e13db37236c0c2193d800125af54db001094f81b027c25df09003bd83dd22888db992),(4,0x450250150050,0x8024827ec4000e3d1fc9864abed8983dc7dbf7361707346092000280df0b2829c009f7a426dda),(4,0x201101001550,0x11b236028a68fba6dd20042630d2504fef203460021f0f793b2418e814960675c78d43188004873782),(4,0x111011501401,0x1a01ba19a869418babe7a1a634b2e8851bc6420c8c4a1a83ac0fa3e0014aef346bcf231ed40fba12801287416),(4,0x21511411211,0x11800084be56db748acbc0329d42924831222566c32a0013c7000320f64b6dfa21b68ba10e9c3000361f442),(4,0x521421221121,0x31703e8000528fdc43000df3fa8860006fe7c4db0001c9f926c3358f44186471c0028a3d0d216ce67bf212d1a4d3745c87a),(4,0x441241141041,0x45bf43001b03f1760d5eeb02262e85e003325d02b4d8b3040ac00c8f46e1300565dcd8a4db3151fed92),(4,0x251151051541,0x265cf3fc876f6d99fd3c00270cd1d9430001463f8db6d114153680d0420f200ec7b93c009573f3710de2),(4,0x102002551451,0x1436a460032cf8311800542fdadc11fe05c90354c0c03cc7423001c7fb14c36000ad9f04c00039c78a),(4,0x12502402202,0x9b2493c30044e6a10b30fd236e9a601765b417bd82ed1d6809b48a1721ba8018b9c0011a1c802),(4,0x512412212112,0x34d0db7a990cd45df00033fd1146c5b71b4147d3a000207fb3a0ea3cc001eef4226c040bf50c5b82d54b77462),(4,0x422222122022,0x97b2020a03a783b258da0004a0fe69b6c20e85ea009b66640011567c99b0006cbfab2802ad78004cf7ecc1e42e8e6),(4,0x242142042522,0x4e4700271e96a6256b8fb1c902a977794005045edd39c9d2db0006cee280060413b8008e1a1350a0a03e60015db90111871587c832),(4,0x152052542442,0x4106285e0e8e4c03c29a3c4c16bbb1e6fbcd812db3f9064c13483a801b6cd234610dcd336050dfd5e001bfa792),(4,0x4552452252,0x1802af7bb30b249ac0ce601ab7b7359ee008fbba09901e52c7b36860005abfb4967f2108d513e9a64b6),(4,0x504404204104,0xc05f4d8368d8a4004107fcd91b263b0e0113f000f3b413002f67db260084f415b0011b97f2),(4,0x414214114014,0x26c8c07157f6cd36c1d6f9a0ad8000758f54c2b9ae0010c1a40c908dedf2b4758c1b06612d180142742a),(4,0x224124024514,0xd8034d32839612d1f00055ed2936e4039b29a29888a30c0076db12609180834def1b0655cdb2),(4,0x144044524424,0x440000683e26005c73000369d41d11b7044a6a18058373f626d9982b2f000f3ba56db66),(4,0x54544444244,0x100112f780452e6e984eef001d4bcd0db144a24730078c300157b7e286d9bf2400009217d08c0494e000c73a62),(4,0x554454254154,0x9b60120647a1860a2a974a49b16a3ac03cec0016af30026c00e7fbf8b6c0038ff969b6526780032cf420c06c7dc002c6f432),(4,0x405205105005,0x1302073390551808c0e500311b34d80d9c6af34306c65dcc0035566c03300b9afdf261b2),(4,0x215115015505,0x36d8011557b0c0a601ec5a85a315d0000142f9adb04c31ce8dcdba4401951d080cee6000a93b04e),(4,0x125025515415,0x4dbf58ef2f800b99a0298011a61028a0c0001127838c0098a7b659204f43979c8183785f7217274346),(4,0x45525425225,0x1b287d8739006e07e445a1a65cc1d892627001535f64981f98b90230317cd00934e8c00a93f9a),(4,0x545445245145,0x1b76251e00004e1ea9b68c43302f634d3c05ae5bfd236d150c010b3a3936db030dc2),(4,0x455255155055,0x84bc0188e96e42b6c00944ec13e0d43c06569fe6b485b2c00176e4f80e1f30089074a4c32207305b6da2),(1,0x555,0x31bf9c8646da2)]),(2393736,[(4,0x930920910900,0x240f0d8006b4f6c9b6d9b600959d10a6008817d4db0cb0a8e949b00581cfb341072),(4,0x380280180080,0xdb236c0580f6906b3233330008ada2295fc20cdcf8f434a4fa002dc48fb6d8017cbed51bf8c036cd80005c9d46088e),(4,0x921911901880,0x10c001387a20285fd9a6db26e1068ae00046370bc418d08780004d5fa602d5f0064c7e2e4800037f7b56db68e),(4,0x281181081931,0x99f9b6498002cafe443749b6a9b6195b5a2ae5486c037427f46236090d86097688e),(4,0x912902881381,0x4d2f940dc22557b66c80100b4f19f7a1ca60449edbad80552ef62a607eba743124ee00617f7ce),(4,0x182082932922,0x1b6000c3ff25200beaf6c91b02b6ac000b5dd046dfa21b62cc030ef445436f9901326600332f436),(4,0x903882382282,0x893a000069ff34c006c2f0002dc3eddb02176001d168e66e1fd4183100b61a3a8240104f47a026c397d800917b9b6d82),(4,0x83933923913,0x823176c0bc439da2eae6da8fb7de414890000dc7fc6c829b041e6db467aff26b022),(4,0x883383283183,0x13062fc0c0008e1d18d80069eff421a231956c4bc864180248e0001a17a1e6c0329346479fc0266e5012d802e51f82),(4,0x307207107007,0x22a6971a362c80605f6a6d8077195e69b05f22f4221058c36e8c0e09edd2),(4,0x217117017707,0x2aaf320c000146fba8692300270e959341da81b30456c868951ae8da3378ec4ee966d80496dd822),(4,0x127027717317,0xdfdec12db60002d6be136db241db798324901b63df49b0f9cc04fd9c86c000b97d5e),(4,0x37727327227,0x197a2f9016c5ba47c8326d80b5345f8fb605b94e7e936cc01a4c180019a3dcd85a35da074c7031703899c002d89a2a),(4,0x737337237137,0x4d81ff0da1a8db001566f24da6c353477e8c305726ec2130027afb5486db545037eac8028b0af43a),(4,0x377277177077,0x1b03363d89b6d18c000106fbf36001835ee9b6e9b0acb67a034d860e446901086d82),(1,0x777,0x300146ff1b02568b9e4e)]),(2164360,[(4,0x930920910900,0xfee80c0f1d7d9db023a89a5a7204a881a22da2860d825e374000a0f792602087395b000295f9a),(4,0x380280180080,0x6d8001951ea7021d06e9498dac3003d6fc822da4314d8304223a802d8ba794e9c91b726049da6a),(4,0x921911901880,0x481b7288f25f6db143d9f804be1d80447fa3648c113f7b78cc21c6433204820ed00a),(4,0x281181081931,0x18306bd81b013d9f66e61511b60103d9f801127fa9b046a3d91b600a097fe66c02307df255ae8dfa),(4,0x912902881381,0x6d800631f80a00193dd43934df9b000407fa9b004fa5fa1608f20008f57926c000d01fe46a1ea),(4,0x182082932922,0x27810c510001163f89b50a9b621f71f58e4f2009a83f7cec1a8f800e6578a86dbc6),(4,0x903882382282,0x1b6d80011d1f4201116102a50687ea600451ad424db0d4ce9b12c803d9dd00b6debc948b21ab814707b82a),(4,0x83933923913,0xcc1910818018635064daab75c00185fa253619e1ed41833792779e92a33812bda839590001337cc80289f68ee),(4,0x883383283183,0xc01fae876c6efcf0003d0e80840ad1a1b6c19fae3c8039b61ac72fd9a4300b29d0d134a41e4366b416ad1aa),(4,0x307207107007,0x60d98d8c5b002defd9cdb6db44768e72c9a118532e006d1e4292020536dd2),(4,0x217117017707,0x2606719a7220a0498640aef8fc8325085621334a4cadf6d8c24000f00f66d03c1de92c47f3d9a),(4,0x127027717317,0x62514b9076603e6000207f84db660864dedaa8c0e0761ce08db0000a13c93600256f78271fe05cd1840ae),(4,0x37727327227,0x20074df769b3bb43a3a981611d400c154be8c48091d7a7c3d90967a414c8db6c4800950f82),(4,0x737337237137,0x80005857a901e8c1991387c0027d7898401de3ed40185e6ea08400da977f69b3cdd3e8434ac8e0015df3072),(4,0x377277177077,0x87697c00493d166e634b17e74850362e874b6db62cd0b4593000203e644c01c62cb021364030084fd9a),(1,0x777,0x36e65a9b6e8c8595a6a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g17ok : ∀ e ∈ c10g17, c10valid e = true := c10good c10g17
abbrev c10g18 : List ExplicitEntry := [(2262664,[(4,0x300200100000,0x804cfce0d8a093dd21118019b83f0c04aad11236cdc850106e246c2a602af743211808686c5a),(4,0x210110010500,0x1b017c0d0589a994188860adcb84129b005ccc000f9344118155b7e8f462fa23360001a1782),(4,0x120020510310,0x1b6c21c03f33f00030c61013236d0c0833c00429fd920abbc00b1ffd4d82c2c720c9f980d3b21ea8c28ea65022),(4,0x30520320220,0x1007b2fd918fe8700268fd0f3004f7308084f7e018c3462cda01c201800a80ba2902b90d12045b0f36615e30818a),(4,0x530330230130,0x1187e4601967000443b4169940cc33b21c26dbd23f7460002193e520187c60001e76826cc00c9c07442),(4,0x350250150050,0x18696d404d817076000c6c68e896270075cd192004d81f093d3650924f414b00025ae9241f01803e861012),(4,0x201101001550,0x1a63333eb7446c1cd746d532a0034227ac2192d806ac7bf5021dae8c1804fcf462),(4,0x111011501301,0x40047fba233009f05f8980131fb036cb7d6e34f450266b6047e1ef130108344541cd90ed022),(4,0x21511311211,0x6c873b3000421684683202c8e4cdfc78024e56988a0080d36db144044cf50d3668cde72182),(4,0x521321221121,0x9b0011433c4c0085cfba4cde5169d11b0c0dea009b78a80013d9f488c50387463608797b36),(4,0x331231131031,0x3689d70cd6054d0031343d2536003443e1b6092f84088815a08ba4e60db317b9d089a1e4423da4a),(4,0x251151051531,0xd9b494e7eb6c5920c4d82b3ae0007a9d0d4a04ead746ee6008c8f8000fa3a18c101eda32),(4,0x102002551351,0x46d876007db8a008af60019f768096c009c3f158120733480024afbf4db14dec1838f4e03092657b27e),(4,0x12502302202,0x36db3723e4989700761d3898a460821a412fb6d9880038ddefd8c1b008b46fa2),(4,0x512312212112,0x4600b577d81b1dfa6002f1ba319b014df00099b4148366980646f80004acfb6cb0126d8094dc6f9306002),(4,0x322222122022,0x4006567da2db74fe70a5b77376d820d6a1b1060fb69030dbc4411014c042b33062e),(4,0x232132032522,0xdb6d8b41b6ed36d8d901a601332b2828d0b2dbf4360a02f758005447394040595d4e),(4,0x152052532332,0x2331a1f264000612f969a82c081d36096c005454f366c8a4d4ed10c0389e90f2c1b60016a4f868dd2),(4,0x3552352252,0xd82cedc003ef7900232c023800f35f6114d9a9b210073223de90436736e0ef6d2eb4503ed8cda3e7416),(4,0x503303203103,0x4a1d1b6010e1e6c588def1090d8d194db44207ce6e888001bd37461303040f27a02),(4,0x313213113013,0x1b052ace9260d0e3000689e431986726f439368a0602a149e4314d960661126503a),(4,0x223123023513,0x6433a087234d1120190aca016d802e4578b30d47600317ec118640f72d79a3a236cdb480a),(4,0x133033523323,0x1b6d96d8007d0f466c2387db9b0ba62350f668362db00109faa6d0247319863c08c748182),(4,0x53533333233,0x7b8e438536a988b52e40147c8800f787ee88c0008d0f9471ab00d0df298600d50733e),(4,0x553353253153,0xdb629b9180923b0c9b6d80573c00163e501b4004c55e694e7e02015d1969e29b536804d8539ba),(4,0x305205105005,0x2401d203d4600f50f6edc420c207610dda600849e81051be5016906400cfd6b46300edb9abe),(4,0x215115015505,0x1943c21800227fc4c0fefc00a2cbff2899301036e9c8def4600581e8d26c05e0afc84336c6cbfbf3ac1982ffb3700012c661ce),(4,0x125025515315,0x8001f87aad802f735015b482b33e813cd10805cdb9b0308487dd224ba3010c1042),(4,0x35525325225,0x100821ceec0ea3f0002ad6a0ccd91dd5ee84941b7ea888555d0e6d806f9e5e49b645db887599040b5fa05e),(4,0x535335235135,0x19400004eefe305e7b0d54d853786d194cd307001c864b6dabaa1194c68d89300010ffaa),(4,0x355255155055,0x46dc1001c5f68152012c50fa1b72990001364f45b6498610e5021419fc1917a0a),(1,0x555,0x54bc0949a69d01c0c99a02)]),(2365064,[(4,0x930920910900,0x4600061bfc0c0c25e00ba487ba6db6d93612bf008cbf416c60c41b01bb147c58a06c003183c0db36),(4,0x380280180080,0x30db76c800df0b5e881810460001df3ed36f4802f896c638861dd83f2fdd2),(4,0x921911901880,0x4d80ad2fb2740a147b6fd3006d1fba540238ebeed26da31fae015e7779b3005b127fa4fac03c5d1a2),(4,0x281181081931,0x1b6019307612492e6a91b600713a87943017d75bed200d9f4f34a000837a05286092547426802d5bfa2),(4,0x912902881381,0xd8007e29e2a32ea0d9e614ebf6010002372f14a1b6c962f24e8a6232f81bbd35071df3081aa),(4,0x182082932922,0x1d0ed0bbc6461b2f69c83388c650d48db8686cda15e00417a75b932a4552610688302469012),(4,0x903882382282,0xc417ab168ab6db8734d9f9040b2e27d1d3241b6d87ac3ffa19b6db66608cbedda),(4,0x83933923913,0x281d279ec447a858df20850d817a76d03aa1b786d800ed5f29b01637adcdea),(4,0x883383283183,0x9801713e4c0b9f434d80234bd0410a3a12658bc800153dfe6da04761a6888400bf2fbfe197af600029abfae),(4,0x307207107007,0x143726064eb6113600811fd94024fb24f848601f83f3c804db8121ddd435323622800917d82),(4,0x217117017707,0x1007c07b56cec03f00002d3f465cbf805cdfa5b01267770248c00929f023bae011b5735619e3e838db60d891a82a),(4,0x127027717317,0xd47a1b6176f900024957e536419b1a6240011731f2980ff780054d1e0cd9b10d821c9d404c2457d9a),(4,0x37727327227,0x67674c80003e6f651a64370a8656ee0682c2b3f453020000145fb22002273f833606f67691b00425e000254fc6),(4,0x737337237137,0x310d9488701bbfd873262701ca0f7060213ca064a014e7d82360396bb809305ba3cced82ca73062),(4,0x377277177077,0xfd7300313bd5b6c005a4faa6002caf6210034624fe244755e0008cdf76a00f25a3f68477d80095f9406326d00022d3dc2),(1,0x777,0x5805cfd821b6c384ef0003d6e5032)]),(2135688,[(4,0x930920910900,0x20158517de18aab7daa618033af3030953d805e27a408cd87a04e6a6c14077a1a20038aafa1306c3965042),(4,0x380280180080,0xdb12420af715ba52d0600b8efe4d8003b8df64f4cb009f168e94e52028e5e0015d1f02dbb6),(4,0x921911901880,0x61aab21b7500fb87386906c4c3fc8fda3040cd43413f7bfb0cdcc1832f472701ba9bb5046),(4,0x281181081931,0x240502298a26d3005d1d861b6d9a4db25b7d721b04695c8009fcec356dfa),(4,0x912902881381,0x5d1e003c5fa10c14410ec3326f49b25436c000128f82d80711746b3304cdb0746e7ba42),(4,0x182082932922,0x8c17d702e435718fd56809489b007a0fb400400230fe26c0ba33692b60155700051bd00edb298137444c00b5757ba),(4,0x903882382282,0x363056f366c276da2b30ea0d1994378886c000c47fdb02e7d1821fe180466e000293ec32d98300412661023e),(4,0x83933923913,0x10d83d157d00b6c007907eea6003404f64b6d13602b2ed4254836cd300fadcee86dd0033541a862),(4,0x883383283183,0x833b72191b616575b414c493dcc8c0923e8861f47a1042c0117156c224c011cbf81000ad85f06),(4,0x307207107007,0x6cca1b9c8126d923910dc85ac475e00b574f1860007bdf83249e033c0e8728d79858c987301336d1b6db2),(4,0x217117017707,0x8c038676004301a8ec3f736004e9bdcdb768b575004c1bf87434db230092bc802),(4,0x127027717317,0x1000411f020019a4bc1a1042b00115ee89761c6bec294c01ad3df88c0b2fce104b11b32830016c7fea),(4,0x37727327227,0x36d292ac343348429b06d6e0fcc25e1012ab2fb230e22c012bfa87b309f9d1ebb282a),(4,0x737337237137,0x440d014ec004360e9a41e31103b7d774248c034068a099b9cb30e455a8300c207335dcc9e),(4,0x377277177077,0xdb6d89b03f75d212300815ff32401562380007fb6394d80011a7b3600350f24db6d1cc30001353dde),(1,0x777,0x36dda023eb21fa)]),(2463368,[(4,0x930920910900,0x4db6305af60028de8a49c0e76b04700e829b00365fddb8e30721ba1576c326d802d6ca0a6),(4,0x380280180080,0x67023461d868ec400bdf60003c5f48806251cedcd82040fc68c11f2d5a03985657f622140a),(4,0x921911901880,0x6d80026f6fc5805dcd4352300345fdc9b000d863d136008039f562e7c86db1728609b000864f16),(4,0x281181081931,0x6903400fc3d9a6dbb20711fdb00005c9f9a03fc49ef00555e41f86060011957d930c31333b4548bd0f6ba52),(4,0x912902881381,0xa181ff0aea1c10c1687bd2d4440e1703e011b01f64c4653002cfe8c0c6c9600fbba80b9ad3a0001197dd1b011dfd82),(4,0x182082932922,0x130312ddc8b504f074e8966d800ae978936e936d0db67840091dedb281b35c00a61a2a),(4,0x903882382282,0xd9f1c7b624d80238720eb6c02357da197a1ba31e6005fa7b62f5dd1d3080199af62984270762de),(4,0x83933923913,0x601200850600409a2331511a000037bf6243ba000d70fea1000392fa1b0026ad2534076271a436448e6002887402),(4,0x883383283183,0x80079c7b5580c8af7ce6030b7f6a5836002007e136c565a30003a5d1df4cd9b0005e7f821bda3000b23a02),(4,0x307207107007,0x36cc886e747adb003adfb76617b390edb00964fb469b6ddce2736a4f6069b085a746e500bef79da),(4,0x217117017707,0x980c94c1fa2835536e60fc870008f9a0ba0308f002efdfa1b60054497ed350000131f8a20a),(4,0x127027717317,0x46dd22d3fbc81d987adf6d1c81b04b39b454db7e460aab763d361b587ec3346dda),(4,0x37727327227,0x100158e6000140f42db74c434066c15276d00a6c00ac67e4c0aac4eb748300761d40c8982),(4,0x737337237137,0xd0fa735709427b00056d07d3933cfaaf21a83141d69e610f23067dd0891cf2b3b0a9b6d9341fed602311767700a),(4,0x377277177077,0x137c607b07374c84823f907040c1b0fd8024ed5fcc811ca784089a28c70d4019b0172c9de6b6d803e7aff0e),(1,0x777,0x302ab3af60b0c03d9f46a)]),(2107016,[(4,0x930920910900,0x32a3073a7a1b00035cf266dcb6c6b77390e5e932364048c114dc5f9541b0625ffa862),(4,0x380280180080,0x1b6005cbed4c109df00025ec860e61914d8002ccf566c016357b7c16e180508682e9800b67dd35802),(4,0x921911901880,0x8269bc0026c9ff34024fba3866db6af6c01625fd39b6c0106c7fab0199742a681b00107fdf98614196def9e),(4,0x281181081931,0x183ca9f4588dbcc510007b77b3235610db1364c5ff390666c004faf811b16),(4,0x912902881381,0x10c00042ff030b6fede21d878000a2bf4c6f84c005223424d8232e8ccc8e5c7b77308affa09436d82),(4,0x182082932922,0x405d2bfef8c2d77b629b06908c0015fed052519a226d401cdabe849b369b7e46d9a),(4,0x903882382282,0xdb001097d904ad6869940885c17ac0818009aef000092bf299056c12239a6a621be86a6056460017eba1e),(4,0x83933923913,0x8044370800c20d347884001d66fa480034a3e5cc0594d881d3e436090008abf8805381d12e),(4,0x883383283183,0x4dbb5b13fc6dd11040c5463f5d420a53980022afa48de8c63e6d9230017b9ec56051b721ba),(4,0x307207107007,0x1003f5d1e46db76c802ccc0216d862340006241fc88163fe926c0196b444d8210fd14db6ae),(4,0x217117017707,0x8c062ff41713f6a0ddf30315d86e5db09541ec126025a8753601208750179a807ac8f480a306dfa),(4,0x127027717317,0xa009164d1d60db066c000494fd9b64c407aaa27b06d807fb7fa3941c22970e886db86),(4,0x37727327227,0x100572cd0d90db6c9029eae000768d2cb0000407fe9004d1f90e5b07f8da80a46e60bc105e815b6dda),(4,0x737337237137,0xa00a48f6126d8559ea0d1930043f53c4a88c801f3b6a1688d43293b815418f0600172e616ed92ebc37402),(4,0x377277177077,0xc09ca7f660801b164374db66cc36c1c8c0362c3e2b01d13c006d9d08c8057be379ac3acef00059d7f2),(1,0x777,0x80004a5fe88e9c0003fe7d5e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g18ok : ∀ e ∈ c10g18, c10valid e = true := c10good c10g18
abbrev c10g19 : List ExplicitEntry := [(2434696,[(4,0x930920910900,0x36e56c02faa7f353000859ee6c24ab6a10c805b246d02ad800d3ebfc9a408d800898ff2),(4,0x380280180080,0x1b6f5b43361be870a8005b4e8c200354f5016614fa660c8d405ad1f940ea0414466de6b0013e2e806),(4,0x921911901880,0x240013e24f009ced40d6d80044c7e4a0db97a4e0db6000106f82a1b09d615b1ab6d8a),(4,0x281181081931,0xdb6218f9e1021b6c16824bd86a9b6000101fdc440a5683424200032e7888d9483013368a621a2),(4,0x912902881381,0x306c001d87f36c1ef6ed8648b0b682314d9bdd6e866c0010a3e6d36db930f50ec2a),(4,0x182082932922,0x42d8400001d17ca98080cd81be3ea00580f8036de82880074dbc4506d9b3613c62346307eb7c000b67436),(4,0x903882382282,0x4125cb940d08d8007ecf84c128034248182a29ed936cb1ab281521a1cda2506db43001f36505a),(4,0x83933923913,0x6c2e8158050fbd0c9b001640f611ba6286c38ec7cad0299b8026cfa9d20c00243fe5e000cf3dba),(4,0x883383283183,0xa0da12ac2e4086e1e6c01287000160733d6570119ac0018aeb002347f993974db1b01db7daa),(4,0x307207107007,0x8433efdbf618b6dd2623d5801e0f60445c7a365436d12180366f50f44603217f7a34018159f06),(4,0x217117017707,0xc4b9f00203e76621b3800cb7040548db231b4832a1f30a3799e98188f8005f4d04c300455afe6),(4,0x127027717317,0x995717d044600903bf1589e5643440311f47ccd0000427ee609c3f629900004e47a95b6d1e2),(4,0x37727327227,0x1146b006606866c006d1ff4db6d899219b0013afa36c7178f5014618002c9f53653cc87452),(4,0x737337237137,0x1b6ddab6de61600516849b60b6c5e1b41cd1231c4b4172049b656d8980011ff79b612e4cf85e),(4,0x377277177077,0x86dbadb78b60b29cf110dbab36203000a31d18fa001b37b066c083e1e8536db2),(1,0x777,0x906f0e3295dd832)]),(2205320,[(4,0x930920910900,0xd800144791830816000849d8866db6d94f99b6e04181f28f9d298a08a181f65ba82a),(4,0x380280180080,0x949d0c0d8636ee6496d2e00c3f9c25897307e100f3ff5f60a600036ff07583000755e0202755a72),(4,0x921911901880,0x40428e0005f57a0edb9c26db6c7b6a2ee98b610d3e000c83b067c545f2814d8106750e49be481229cd82),(4,0x281181081931,0x8008fdd15e82443ec001675f0e61c19802e476108c001d6ff5407f8600224ca7fa200f4ded1a86db78f405f99e003d3ff8e),(4,0x912902881381,0x9b600341e886db1551e3ee76c0f1ba09cb03b680675f6e5d800fc6b032081ba3071af002dea7f2),(4,0x182082932922,0x802992f49001a11d85b8b7fd8107a5a82305be72008c1994343a1051bd0d91800b6cfb4db436eeb9412e),(4,0x903882382282,0x1362f86bb5025b6888fa86a02918056ee0003aae40410405370bc8333605d6d700039d6c12c320b9805be68cd6c05a227ba6),(4,0x83933923913,0x8c0001757a11a139dc00290af164700d1b282ee7edd61e0be781007787404285f6d563819c0059fe7ae),(4,0x883383283183,0x608e9f0986887614f8fffc02f9d8c4db9730375721468026646001771e909b606d809eb8ef36),(4,0x307207107007,0x481be3606c5fec10a06d800101f99b1ce69bd8e6846a3721c835ce6d5c8db00014e3eeca000959b16e),(4,0x217117017707,0x468fd41a5b31800595d0acdb336c00959fd683abb629019fe00427c8126db226dea),(4,0x127027717317,0x40001aabe0b01756a12c5030306fc000dffa123b21cc58c1b0061fef4db00785d059811bb001ae692612c1800ff740a),(4,0x37727327227,0x26ed6d8a3c5f00debd01a1b76b206d82f2b46fd0821b2ed235f507200ceba72),(4,0x737337237137,0x3605abe2170be8d1e47fa3620c5f234e2dcbe8648ce79cf000517b4a2c1bc44009f86f6cd1248f00195bd6e),(4,0x377277177077,0x426a6db26c002edf783dde000ce0faa4074b1e06c549f46736c4300127def82),(1,0x777,0x9b644003e4778a)]),(2406024,[(4,0x930920910900,0x180cd1d1489ccf32f63000a17425010dffb029369818a103b42b8000469b0e9b6db24dbd6),(4,0x380280180080,0x1b6d800e27e2604165d0ad41400757cfd3601ac9a2adb7c88638add3a08aaf46c002c579a),(4,0x921911901880,0x6004c1a22c006a1a3260164e9e679a3030bf3000080f4950652fcd0db94c32ae6e56c0299f46a),(4,0x281181081931,0x10b6440fb232c20b1046c998184b50b4db7e906eeb080120d800d855e2a00c9ee0002b071a6069e7bd10e),(4,0x912902881381,0x10d80e9cf6388d0d7e3bd8e44802800e9e57a208004abe000c25ccc4009226bf564ad6c012fa74420c61e00140f9a),(4,0x182082932922,0x6db036e11159ea010820eccfb6c134c0d8790d4db7e920479ebd815064eb40004c37d2),(4,0x903882382282,0x9424d383000156b490870993b4141a6041ff6ed9400dd6fc801ba0135762d8442fc300655cd930c10764e846),(4,0x83933923913,0x1000acb465b6d54d219019c3e68ce4651ffaf204140e821118003c5f835fe960079afa52),(4,0x883383283183,0x1b00784fb78627c8c00959a5b9b007463916c0203fd8b900019eff03647455404025fb6c6dca),(4,0x307207107007,0x10009fdefc479fb6000bc37e91800ba3000947909178b69e9b00678f0000943f6db6c191b000f47ec6c046bcd836),(4,0x217117017707,0x18db2761bc5826d349630c0a9c2f94c857cf389f6d83d81c76ac0ca4af60e9b00ce87b143c80c019537462),(4,0x127027717317,0x40db769b6003c0bfdb36db2cbe8fa79b6079f19a4a6601708ed86d443000ee7e12063d600465d8a486c1d4d5d836),(4,0x37727327227,0x3482ac01b37b000481fc918206fd1cc014939046602659d00268380474c864e8097d7ca0d31ea8740a),(4,0x737337237137,0x46a7673000641d1170849e7b1c4001302f2400dc9a029b0089bec00046df844024b5ed926d8031907c280470fa02),(4,0x377277177077,0x4cc0918124bdbc788de0800886fb1798169dd400400073afb4db601aed8fe1b03b4b9a1a),(1,0x777,0x86d4cb1dd801deb6c3a)]),(2176648,[(4,0x930920910900,0x2801ff3ef7498291470009d743726e886d5f36d801836c51b0d951a327e143b805e5ec00dbb6),(4,0x380280180080,0x6ca046cfc59f21aa54d1b736021cf90541b7f3620955bc207444cb743a841860060dfea),(4,0x921911901880,0x18110e8d8bb008e71fc10a0626c20ab3a733982dbe0f432802167bc49b7486295e000636f56),(4,0x281181081931,0x2603896e86601337b366a1b4358314c022f6106996cdf000f93466990518633f9d2),(4,0x912902881381,0xa1b600a23b074db64b1aa1f800ae13fc9b60e81f7e8f5836dc260793e000cffa56d80cd323dde),(4,0x182082932922,0x26d8000315fe6c535dd8f49a016360003fbb1c6099b600002b2fa4c09966824645e29800192721ac901201cb368ee),(4,0x903882382282,0x41027c455f33a36c45744ae908549e8d4813b143a5b2863f21fee587cede0008cbfc9b617c18d1d9b0087f4e6),(4,0x83933923913,0x40144713d9114a2c7f21b000c89e699408981066b43536c5da0d82),(4,0x883383283183,0x18a19d0001cbcfb3c6e53b9fbb6ddbdb60031b3c1301f9dec94360058adf566c1fbcd8536009a37dba),(4,0x307207107007,0x206b8790c12001813ed9282fdc3004555f72f377d1a5a9b02dc7a416a6db54d325b006ade78a),(4,0x217117017707,0xd800214fd3436a88c002337c8db6cd9aabbb46ca321b3c3605080402bc3e0b6c0878fa0a),(4,0x127027717317,0x270ec027e3941668003da7d11368c4599f9d41c9801c32be4a408c1327a30e8d18e6903a842),(4,0x37727327227,0x36009053e61d47306642f4009a5bf272300d32f49483ca5f6c6d93eb06c046f2fc16d82),(4,0x737337237137,0x10c00603f25b008ddccf9a822551e428080017625f34d800527ea880cf90c00229fb04918093cf2405580676fb06),(4,0x377277177077,0x26020b92f8312066003a7e83410369e0c8742080f1f7dcb36d431b0031ebdf334001744fc86d5d182),(1,0x777,0x101ce4e5011316)]),(2274952,[(4,0x300200100000,0x36000d0ff8903c36d1b04462a41a3e40246fa14d801b83fb42185a51ba593623c49f218a),(4,0x210110010500,0x83fff0027f69c4c01e1dfb32011f5a0b980ebf8f688cab478c8f9c803f6c007b5a494396),(4,0x120020510310,0xd812286949065d7bbb0c49b46c0fa7a1130c83500301faea029b7460857d1a2),(4,0x30520320220,0x5001ae1d10d818c362191dfe01beab60941115c007c9a026806fb26a0ae403a0668c99b00377efa98024af304a),(4,0x530330230130,0x2ff9840c90171ce8669809c36144314ffbc8126db64741f680c00196b0811360755a320cfb9004aaf9fd6),(4,0x350250150050,0x360149ffd99b6010729ec5cd06e591216c191e011269a6db54db00051abecdbe6),(4,0x201101001550,0xc00c89d002d5e0051993f95030ef61b3486c92318e60ec11340cb877d254d85f8e7f414441e431a396),(4,0x111011501301,0x201047a34a0a4074d80b15800869a19a42136c000923e410db1446c56032c6a7ba),(4,0x21511311211,0xc8e04602d7c1e82498003bcbee306dbb36cbd6551b80980a0d6e88446d443a015fbd61012),(4,0x521321221121,0x80bb9d6f60602c1fdb06120018595d0037b0c00e7da421231cc4db000062feef91800f9bdb8c9b9ea),(4,0x331231131031,0x181187dbc360092e6fd2606def7a6c4a95980005dba333603f7dce9a001b17cb36c0aa3bec49284d18a),(4,0x251151051531,0x6db036a2ba1cc104132829235126db6dd8a0483019afe4219b37023443606d39b802),(4,0x102002551351,0xc163fb6866db1800da76019918004037ecc77cc00f6efc460c31a6300124750048d8220006a7f14757e008dd8000b3f477e),(4,0x12502302202,0x40a9a0001aefbd49f9c20000751f8e283a300d678f9a6d885f67d1dd02199d86f1a12f66c34360063bc000713a0a),(4,0x512312212112,0x1b6007cff7b189053e00195c7ca1b26d40001cdffc38d3d6c00520708393600144f3d9b10ebe60ed3436dbc7e),(4,0x322222122022,0x1b001e17c527afedd26c08c01b286a0aed8bfd9fa3536e076bf005eee824d832cf77bd36d82),(4,0x232132032522,0x4cc3366db76001c99a0b24000e25f70880001cfbcd23600b97de07626008c7000207e8750045cbdb64031cbb066),(4,0x152052532332,0x263e6de130773168ed086ed433676fc0003b0f779b0022faf81a17000d069f4e6f621ebdec6247c7007d6c00069dd6e),(4,0x3552352252,0x8c0906c19ca9dd854d03baafa1adb6c9b004b5d609286d12304a9ad981aa0e476b5801e),(4,0x503303203103,0x326ca07286341d58408918385f800a10ee5200cc01043d998bb61b009cc39e57c8db6c3934dfa872),(4,0x313213113013,0x9b36a0080d840009c9f2411a7b0e14836c9617bec00303d313e802e914e424142f4306),(4,0x223123023513,0x6c02635679ac2a8d1b7640ac81400146f00725ad834dbb3609d379ee9205b3e03cb387ddb6dd2),(4,0x133033523323,0x603443906eb06e478011d9ffb78892e9c6db6c41ae6fb094db200e8b849002327ec739b600d67c0002e4d20db86),(4,0x53533333233,0x26e930db44813b958001bcfb0b798363c7486a12ce8662c739d1a36c0c47c0008317b26cf111e870946a),(4,0x553353253153,0x1e09c0ef507c40555d1c272032989800193b4030f617212db007d1c000d219821b62b07869ae14577041110b70d6),(4,0x305205105005,0xa0db561137b0179871c3cd9943852418d80cda1cf64c30ac0fee40cc05b71c002bbda2a),(4,0x215115015505,0x80327cd10d805125a5a6daa809179ca6db510c0c5b6a0c98283a4557edaa),(4,0x125025515315,0x1368b01c4e8800d2061aaa0483d10c122bda6518568d1d30098c3403006fda822),(4,0x35525325225,0xa3dcd550e98a5a643245bfb18981a8fba541b684a7535def360146ec3b60dc53dfa),(4,0x535335235135,0x26c5a9d565071b6dcb36c8d808b5def5d436dc186db64a1b94a1b2),(4,0x355255155055,0x800bb9a1a86d8a6c02ea7d400400c239005b0039d7b0586009c3d1526000227faa86dba),(1,0x555,0x1872ee6a98e5d837ce)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g19ok : ∀ e ∈ c10g19, c10valid e = true := c10good c10g19
abbrev c10g20 : List ExplicitEntry := [(2377352,[(4,0x300200100000,0xd6044c0475b0005fd69a88d3c02e374362ed801613ee936d4db7694190cd627bd1eb61b6ee),(4,0x210110010400,0xc2fe780166fd12b6a02cfd2fb095401b2868869074c03ae7b6c6e280315b406903b8ee473000169fe2),(4,0x120020410310,0x200c829be59940126006fbfc886d14c0030bf78a00aff741b4db7504aff0086d7442),(4,0x30420320220,0x1b603e10bfe36d8ca21c7b03537eb0e10fdb74d8501b6000089cf91c2474324407e49bdb94a00c3217b26),(4,0x430330230130,0xdb636c003dbbf266d8000768fe51b6d99b512cc0ebd700075ee869023a4600082e684b6dfa),(4,0x340240140040,0x360320fbe45fa7b70928f30c07184f811d6f60015e82fd788002b833c860d935830712cf21846dda),(4,0x201101001440,0xdb6c0002c47b98283747ce6d035192ec1f182024db85d00a74660d013dab8e09e8207ca88f4d5b44c7f00047fc82a),(4,0x111011401301,0x221fccf7460802aff2801900022ef74c8051961d02988ade8e136db5546242b6000160723731949c7446),(4,0x21411311211,0x3a06c009d74a56fdf9096306d81fe67b4110010391ecd88db6343b62fe9ac436ad00c91a22),(4,0x421321221121,0x16031e771a008c0d8b700067074947ae761b936d9a10c010f1d04a86d92608a5fd4d96057a336),(4,0x331231131031,0x36d81b6c084a2afbb368ff204f9ccbe7629d601f6f40398bf9ed2346f3015b3000c57a0140096b779a),(4,0x241141041431,0x50001b167c8c89cc12dbf013991a71b6db14da81a6c1e72b00910fb443a7e000441fdda30003d0fb46),(4,0x102002441341,0x8007af341300407d0091b1aaaac0007eba1740d8bd600052fccda601b6c7b6c91ab170cc0101ea0ccc2f6cf3022),(4,0x12402302202,0x6db740360b90f49036dc08e51656e00216abc8c68ab282536da1b76caf395e),(4,0x412312212112,0x1868d8b60025efee1854d183ea0562dc00201733461d72f800145ec1b36e815005d5edd260324d1a2c008bfc80a),(4,0x322222122022,0x2803c36f200200270f0000a99ee9b6062e660c48db6c5836cf00746be6167f3a4a0c0167fba32326),(4,0x232132032422,0x2806343cd5941b62e804eabd9332a3ab97b0443600025afe2ceb31cdd93000092ffc900015df9a),(4,0x142042432332,0xc4bf18007f760cd807e83621f9b07913000bcf4b31337a84a999a4da810c017c1cbe19b00c5fc829b6db6028e19a32),(4,0x3442342242,0x34002cb67621e1410e60821c00036afbd54726c20a1acc1921b073600dced1160549e8b6),(4,0x403303203103,0x184631f7b8ba4fb472360010cbf85c34eb79be49a060db6e981257d20e4378ba1a2),(4,0x313213113013,0xf174b236e1a86dba5b74f2608027e80db6d9a5063006472046d822a1bf40a),(4,0x223123023413,0xd8073e5b0e460034a7fc9e4133a000c293eaecc7a300099a7eb3080006dff91056c56001567a42a444e1692b0de2),(4,0x133033423323,0x11979c82d60b36d9a600cabe81040120623fd26de18ec8f3e5a0c5f8607a2141b06),(4,0x43433333233,0xc014f7da981b37b04641d800012c79a8007b3f345f0c87646d80102b90e5911be00ae5e1042232fb6dc2),(4,0x443343243143,0x5836c0b6f89940c427c811fa6f424c074630002d6d425db6c000c1af54a1b9b000821fecdb6e4445d06e),(4,0x304204104004,0x1a63e3020c56c0ad80c318603b8b3db9922edf27a3000b866a02b60117bd931198027b613e82160dc7a86a),(4,0x214114014404,0x100d58f70f70d2c83b18d02f5bb60889db9dfae0000529e02001a157dd4c07ba9af9ac04c53dd2),(4,0x124024414314,0x362b15fe8d564b6a036d2f0003ba5f2680c32f9a02693c2e860da060d7cc100d4a9c00bd393c4d820c6),(4,0x34424324224,0xdb6b006bb0850600797fe5e6db099cad74744009a5f40421b6e6c94c9b60016e1ec6188e436e1e),(4,0x434334234134,0x118046037d0248f454432f937d1d3402eb3d0191b6d8080049f79330192660a680b0827dce),(4,0x344244144044,0xc81aa407a59b60001117aa8002edff308a49d00883364e60c53669b8153fa1b06),(1,0x444,0x30c804c505a)]),(2147976,[(4,0x300200100000,0x3010d3db3700693600466f4338a003024b30c6c3847d00cc4817db036c7e883e80cdb06682e96339f992),(4,0x210110010400,0x6e078d407494c31ec1a16afb6c0c124b2fb1459fe80167dbde8b7e35068f140db64db0056fbfea),(4,0x120020410310,0x48ced5c35800815fc000bca792826c3a3985363a0323001053e8d8027d7b666c08b909ed14d874dc57446),(4,0x30420320220,0x3601d2bdba7436d58960ec01d9660ac003f6ba293679638d8626db171019ef00815b1ccc0ba59e5052),(4,0x430330230130,0x1437a6041df631a3538f00013b3c4da41d280018bfd96db010593bcd4c106f780004cfe8cd92),(4,0x340240140040,0x1ca2ec75003650761fdd1b7498ae43d420c0626d369cb6db9540055f7fd84ebc8000601f92),(4,0x201101001440,0x40203f3613ff900a67d8d90000dffbe921b0003d67e39b0917efa79a2684980068fd09236d04159f402c1e2fa72),(4,0x111011401301,0x4cdedb000ec3dc9b848027d0ea02a300607ed19b60d3fa274291b1a6bfad059b15d446c383602ee7b86),(4,0x21411311211,0x1b0c08f90f304208ac30032379b3886001eefb04a0608b16fb74e86dbda3ae8e604aff00084fbe52001e42f6c6114a4fdd2),(4,0x421321221121,0x1c5adcda8308c0e6e981c26e16600a19c00032ad25386277688b6016029f75360003fdec18316),(4,0x331231131031,0x1014bfb76d8542e435530212e4be488a0a471da692f36da1181bcb00159f45565ba47800133e966d037fc9a02),(4,0x241141041431,0x13602f1760001aef4a815df3e6902ed5b00113761821b7acc1157b7cb60e19f0007d1e40d39146ab000948b84d800aa9fcde),(4,0x102002441341,0x68379b8d2981c1380107ba3ac1b6f21a08c5183234c36000164e9c483581a6d809e0fdb736001117a2),(4,0x12402302202,0x9804a34c2026c01031f241fa7a1b636dda6067df6d927668daa6c17f4bed821802a3f5076),(4,0x412312212112,0x98057807d4db6e96db628058ae86dc3941b0553127a708055da84230c9b202),(4,0x322222122022,0x1903000e875ea6db14c22f868ed0db002cff8260384f6eb601ba7ec0b4c09483dc1309946afa52),(4,0x232132032422,0x1b6d805fbb4150c008beff9899f46c1d7da83221b6050c00054dfb35024bb7dd063dcd9a),(4,0x142042432332,0x10dc9b270a7f4009b000103fb6536edb47839c49b37cdb6c900653fa822),(4,0x3442342242,0x62228c20b30db749b536000117fe12008bb4310c000ef3cd0ff0f206c0a0c00dc6fa2),(4,0x403303203103,0xd79ce46002113a63280c209c0023dfb968835d39902fe7c0070c1fc11d022618002eafb6c39c73b6),(4,0x313213113013,0x50cd9a000f2af50353683026947a79ba0192f8f4d4db030b0cf008d5e82c9f0054be8518c40bcba3a),(4,0x223123023413,0x1b6c000ed67bb2fde000362f8b10005be7c9001e0ff86341e00d2d9400cd8cb7e86828917200138bfc928593081e2),(4,0x133033423323,0x21807297210979fb0f11fed2128eec00045db1a471eb991d3db23e7e8c9400232dfc1c4307ef6f000419c8526dda),(4,0x43433333233,0x18028f6c4b82c0fb6dca6c76e65a033257e0074f39d221b00113fd1b0130a390747c3cdbc2477306),(4,0x443343243143,0x980013afaa6d9a6d8bd88673dbd446c8d9ce3be9ac9c11804d5be8b66c00425f2e),(4,0x304204104004,0x38d0bb3a2a864020c56e869b6c6db6c9c42813eafbe737dfa31ca7bcc8db05fb97eb06a),(4,0x214114014404,0x5d9c600351d196d8002787f1684496d580017c9a09b00146fe0c9b6cc72ee669812c63b00361a3a419a0a),(4,0x124024414314,0x34087b87443886113b272149860a8be8c1bdf60dd4c04829d42c306026ce7d3d11b6dd066618007bba3b6),(4,0x34424324224,0x50c132ad84186d086b8b0d42d36c9a32026a096a01348345a15b987422),(4,0x434334234134,0x865ea1619e736db54d800689f7421ae1d5da04440179f8011cffe018001393f9220005a7f82326),(4,0x344244144044,0xa068230c2d1b635168f01ab6e0e5ed82e4da0466c0084fd89b8393a36c22636afcc94c0db1757da),(1,0x444,0xda63bcaf0396cb8c4a)]),(2475656,[(4,0x300200100000,0x120307c258720898b200af1cfa0b11edb77e67fcd80009adf46c3fac9a6a9a8e300595ed92),(4,0x210110010400,0x1d032e11a1a4b6c00809fabe403e032cec6a60c002195e490bba353004b374810cc4d0e8d91b6d9a),(4,0x120020410310,0x18810f000557e8302e43629418042ff7f4643312baf9922305972f446e2ee915d0544f4c005e7fba),(4,0x30420320220,0x58360441a1d34c2e09e4808cd8016cf6026d848dafe4253212aef300021a6a1478e349c0032f3a253038abdd9b0170be61ce),(4,0x430330230130,0x4c023cf43537098438bdbcfd8a9ec020fed0374813180160643709d87807d0e1791197457b991b05e21bbede),(4,0x340240140040,0x1d0157f2688b50c991827a5719b024cbf20d729be0428e8736c001c67fd74c06ca7f6460adee001ddb81e),(4,0x201101001440,0x90070bd18a6081bb4d303d30960342e878a03fcd8806729f39c7f42db497ecd988723f4f376e),(4,0x111011401301,0x36001d47e9b0000663fe901fe609a7f6fc296f61b72c50006d7afb646c59b6e19e602aeda006),(4,0x21411311211,0x1b6d14800ae0d11c61b750c1a00f209446004179bc8200011dff0621b60b017be8f92),(4,0x421321221121,0x260001447e9b9173475a324605905f604330ec00aa39d28c0f8f767957dac001f6e98d36074fb269c5d63983faf43d8cd01fe),(4,0x331231131031,0x320f3e8a36c0004fde8992e67001027383120f5cc0c1260113ffde184f1f40000227fd101fe6db20869a0003e9f8a),(4,0x241141041431,0x36db2618b0c20966d80013387e1b004befbcc07f9b00cd3b7aba340d928019c660006817326d5e),(4,0x102002441341,0x3600dfb4636cd36c0de5bc8b6de38c001faff649efa003e9f6291b4774bd5038d800a1d7a2),(4,0x12402302202,0xd8a5b724030fee60004aedf4845007dfa600017474a9ba66d80262e3c910fdcd80770d7918000f47f6e),(4,0x412312212112,0x200045f7f6b0c0ed8b4cd039b05323d1e91216d8001043c52b72f376d80530d886),(4,0x322222122022,0x18241e8d0c01347a19b200071af236deb30811d62f415b0004aede0fe6442619966fa3a),(4,0x232132032422,0x36c5480b0060d900000fc7d240400302f93db60cc489ee666c335007a0d98cb3e00abfd1a0449edfa),(4,0x142042432332,0xdb671468cd60b303c1e0032ee86989d6b0027f3a009be4e2e64b8007b3b50d200477deeb6d86ce33849e911801c25f64e),(4,0x3442342242,0x606d894027e9b9a1a460094c6986c193bd800f24d409341bc60879c86cd28362f55696c01b00014bf9a),(4,0x403303203103,0x302856bd91b044fe47c5180432b000db2e530db3ccaf6b00826b4b36e14a03d64721fb407d7bc000b33d82),(4,0x313213113013,0x11b51e4c025f37208a6db1420e462c000ae0d1932081e0095df620306db30b87c8000229fe8b06b8e00176ec0a),(4,0x223123023413,0xc3620e769d24c0498aeff44cde9033328132001f8d2921b0ee0fe5d109b000ac1edf8c18004cdfdde),(4,0x133033423323,0x2003c0dd084c5bb6c3468cd8ad78d8050155cc00893e106a506c3b07c0c20d580c5fec536d8000a2be07619000181cfea),(4,0x43433333233,0x80765ba149fa9009999c0007eb5070a14f300016ffb948c0001997c28c727bf43627de436a61d0382dc3a6a),(4,0x443343243143,0x8c049e7b50449539b75b087d6002d1f411b009b0fbd66c003f77ccc959fe4318de39f0800349878a),(4,0x304204104004,0x4360357d71845800e33ae27cd03a4f33014da3eb6bdca7d878a12731630c6077f000224d21300350e856),(4,0x214114014404,0x22c094029a4fb666d9fcb68f280936c1200745b0c840c0edb99bcd4303002955f26),(4,0x124024414314,0x836c8ec3426235458001b668c9b03d2cd248c0414684c8dfac1e4f800a6fce150d80007a9f736d9a),(4,0x34424324224,0x6c80f51ce411b2827596fd188be9cf4d9955de86f510dba6c3d5b00238694cdb0f326e9a46c07e91edc2),(4,0x434334234134,0x1b900ad927d02681c874cdb6dd2cc51b001c4e8d9170fc86cdb600080fc59b6da886c94820e8f6),(4,0x344244144044,0x6d0b97dc4646fde401869eff932eb313703e58008f6b1f66db789b1b53807b346e9c02f0f41a),(1,0x444,0x286d8a800fdbda2)]),(2246280,[(4,0x300200100000,0x36c001105f44dca6d80402f6cb6c01d28d019b00a67ec4202e64f62985abf8003b0fc5ba00e87c3e876),(4,0x210110010400,0x36097b34b3207007b14db2016733e8ccb36e432679cfb5800c42e4104329b19800155f40a3a7e6023c81f450287ee0011d6e846),(4,0x120020410310,0x6db74b508cbab9b016073a53890075c202301e7e002cad84536db230c25f8d745a),(4,0x30420320220,0xa2b21b6e6a0d378df50d711b9360234ee83699fcf89d8640347e9688d050303c9cb9096),(4,0x430330230130,0x1b281085dd86c901c97c00f383f02001503d9240b03d0d4c30ef99b261ab2ded60c22186a001e248fa6),(4,0x340240140040,0x2c0db37a01637b097287a130730009c3e9362566b402001a93f8b1f157080ce1e116d1a2),(4,0x201101001440,0x4c2e6ec15bcf46b360054abf0a07e36e6d5286f482727ff6491147344005dc07ca),(4,0x111011401301,0x1b6c064e474936dbd4ca0d16df23217a0900903dd264423e0024b5ec930239fe00267c2076),(4,0x21411311211,0x803cc73260286538df303dd27deb4c1d9eff45a6c8af364f36018eedf06db02523bd00e),(4,0x421321221121,0x1b6a6d403b8fed01101fd674465a7c0072978a28002c60fd8141a6216e000595d0294336b0002c27dc2),(4,0x331231131031,0xc044c58f24db649940030661b08cdb16d1aae8091b60004697bad839d8f003130b4266072d69408185387a85a),(4,0x241141041431,0x223ee7b68ae50364980b2bd9b62472d2074c0e5bd192602aed1c3373627ad896c2a622273dae),(4,0x102002441341,0x63427e0029d790d0c4443c00610fbb9e01c83e1d1ae8d822182ce9cd0d80421d7f536c002e7f73005437a0a),(4,0x12402302202,0x4602f4bd828db366e265b5800725f4748d929a1eb4b30000c23482543cdb64b14e0ea06c86d9a),(4,0x412312212112,0x6079afe866db1c005234f9a12a60212d800c0066b1e43d986a0304c0cff7a2a306c961005d86062),(4,0x322222122022,0x69aebe86dccc577d82398ac1c86020004fbfc5090d7001356846db266db397a51f20f9858d6e100a),(4,0x232132032422,0xdb647278085b474e24159856846c5a67ddd3914016a9a3130492b5ed52100017d5fa141df47a),(4,0x142042432332,0xd8213bc008c64fd11be4c86718eec0004a1d8b53001e0bea91b00a937b0c60021670be6d803a17bd08db66),(4,0x3442342242,0x18029c70000e3f610d80a956a0a9b1e4ab74d341b02255fe42920101f69e68c3c730733db0491a2),(4,0x403303203103,0xd8005137b11b18acd5b4d66db60c4360986571d86d97027d1fb9bd03e58fc00058fb12c61df3000bbbf06),(4,0x313213113013,0x281b068f0afa1ddc7bda1643066c0139bf7291b54f6bcd4c26158010fda6336001c45e46d9f02535a205a),(4,0x223123023413,0x63d5ae8d99980788d8001e4ffe91b210d8000443eecc00a703c1308da7800497e43f69ba6),(4,0x133033423323,0x1b605747d1cdb6f19b615d739d10c0002b67b3300481840a6df24600b0deb764615d7721e2),(4,0x43433333233,0x900036f79a60cb05b10d85e8e1f89b3015924d05d362d3458e27b014b4c0009f6d1d1836dd8b34e866e),(4,0x443343243143,0xd87a36f8d84cd4fa29c8db0003b9f6230412e0236829b62770961407b3600101fa258001b6fdb276b30071168ce),(4,0x304204104004,0x20189d72804e815f8fec0d1bed600a35c2051a2b3003ea39064e558ddd1e240f40cf5330809207d007dd6001e89a1a6d82),(4,0x214114014404,0x140d81b6f5286013dfc001f1279b5030000236fda6dbd36dd26dc982842e0004d6e876),(4,0x124024414314,0x26000abbc960101fb6e5361823d720ef60450b9b7888043fedbb64ec4780014f7c5360064c7c19b16),(4,0x34424324224,0x2400497d8d3058f6c7b4db62c8018af30029b151b006127538491e86022338bab1a12),(4,0x434334234134,0xd80aafe8720a7a7602e4217321040cbfc8744210c00127af75b600674cf24c0ccce8b086000260f66),(4,0x344244144044,0x1b48033623f017b484d80d6eba08d9ecf17e874db6f0b8278028f7d00918007d2fa186d39a862),(1,0x444,0xd89292e50038c4b79042)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g20ok : ∀ e ∈ c10g20, c10valid e = true := c10good c10g20
set_option maxRecDepth 50000 in
def c10rows : List ExplicitEntry := ((((c10g0 ++ c10g1) ++ (c10g2 ++ (c10g3 ++ c10g4))) ++ ((c10g5 ++ c10g6) ++ (c10g7 ++ (c10g8 ++ c10g9)))) ++ (((c10g10 ++ c10g11) ++ (c10g12 ++ (c10g13 ++ c10g14))) ++ ((c10g15 ++ (c10g16 ++ c10g17)) ++ (c10g18 ++ (c10g19 ++ c10g20)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 19)
    (selected : c10mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1443110) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=9) (cut:=7) (depth:=3)
    (prefMode:=c10pref) (by decide) c10rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c10g0ok c10g1ok) (goodAppend c10g2ok (goodAppend c10g3ok c10g4ok))) (goodAppend (goodAppend c10g5ok c10g6ok) (goodAppend c10g7ok (goodAppend c10g8ok c10g9ok)))) (goodAppend (goodAppend (goodAppend c10g10ok c10g11ok) (goodAppend c10g12ok (goodAppend c10g13ok c10g14ok))) (goodAppend (goodAppend c10g15ok (goodAppend c10g16ok c10g17ok)) (goodAppend c10g18ok (goodAppend c10g19ok c10g20ok))))) hp hl selected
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro p ht hb hcount w t hmod hrange
  have bound : (Nat.digits 10 p).length ≤ 20 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) p).mpr (by simpa using hb)
  rcases Nat.even_or_odd (Nat.digits 10 p).length with ev | od
  · have dvd := Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq ht.2.1) ev
    obtain h | e := ht.1.eq_one_or_self_of_dvd 11 dvd
    · omega
    · have hp : p = 11 := e.symm
      subst p
      norm_num [show (Nat.digits 10 11).toFinset.card = 1 by decide] at hcount
  · obtain ⟨k,hk⟩ := od
    have klt : k < 10 := by omega
    interval_cases k
    · have len : (Nat.digits 10 p).length = 1 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 1)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 1443110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 1443110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 1443110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 1443110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 1443110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 1443110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1443110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1443110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1443110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1443110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using hcount) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H3_R1_H3_R1.H1 := CryptPrime.PacketNew.excluded
