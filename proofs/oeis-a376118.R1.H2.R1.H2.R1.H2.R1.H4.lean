import OMAReductions.R_oeis_a376118_R1_H2_R1_H2_R1_H2_R1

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
def c1pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (4540000 ≤ (Nat.ofDigits 10 t)))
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
    (hmod : (signature ((Nat.digits 10 p).take 1)).sum % 3 = 1)
    (hrange : 4540000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1)))) : p ∈ ([] : List Nat) := by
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
def c2pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (4540000 ≤ (Nat.ofDigits 10 t)))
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
    (hmod : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 1)
    (hrange : 4540000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2)))) : p ∈ ([] : List Nat) := by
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
def c3pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (4540000 ≤ (Nat.ofDigits 10 t)))
def c3valid := explicitValid trial [] c3mode 3 0
theorem c3good (xs : List ExplicitEntry) (h : xs.all c3valid = true := by
  simp only [List.all_cons,List.all_nil,c3valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c3valid e = true := List.all_eq_true.mp h
abbrev c3empty : List ExplicitEntry := []
theorem c3emptyok : ∀ e ∈ c3empty, c3valid e = true := by simp
set_option maxRecDepth 50000 in
def c3rows : List ExplicitEntry := c3empty
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c3cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 5)
    (selected : c3mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 1)
    (hrange : 4540000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=2) (cut:=3) (depth:=0)
    (prefMode:=c3pref) (by decide) c3rows (by decide +kernel) c3emptyok hp hl selected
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
def c4pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (4540000 ≤ (Nat.ofDigits 10 t)))
def c4valid := explicitValid trial [] c4mode 4 0
theorem c4good (xs : List ExplicitEntry) (h : xs.all c4valid = true := by
  simp only [List.all_cons,List.all_nil,c4valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c4valid e = true := List.all_eq_true.mp h
abbrev c4empty : List ExplicitEntry := []
theorem c4emptyok : ∀ e ∈ c4empty, c4valid e = true := by simp
set_option maxRecDepth 50000 in
def c4rows : List ExplicitEntry := c4empty
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c4cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 7)
    (selected : c4mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 1)
    (hrange : 4540000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=3) (cut:=4) (depth:=0)
    (prefMode:=c4pref) (by decide) c4rows (by decide +kernel) c4emptyok hp hl selected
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
def c5pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (4540000 ≤ (Nat.ofDigits 10 t)))
def c5valid := explicitValid trial [] c5mode 5 0
theorem c5good (xs : List ExplicitEntry) (h : xs.all c5valid = true := by
  simp only [List.all_cons,List.all_nil,c5valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c5valid e = true := List.all_eq_true.mp h
abbrev c5empty : List ExplicitEntry := []
theorem c5emptyok : ∀ e ∈ c5empty, c5valid e = true := by simp
set_option maxRecDepth 50000 in
def c5rows : List ExplicitEntry := c5empty
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 9)
    (selected : c5mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 1)
    (hrange : 4540000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=4) (cut:=5) (depth:=0)
    (prefMode:=c5pref) (by decide) c5rows (by decide +kernel) c5emptyok hp hl selected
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
def c6pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (4540000 ≤ (Nat.ofDigits 10 t)))
def c6valid := explicitValid trial [] c6mode 6 0
theorem c6good (xs : List ExplicitEntry) (h : xs.all c6valid = true := by
  simp only [List.all_cons,List.all_nil,c6valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c6valid e = true := List.all_eq_true.mp h
abbrev c6empty : List ExplicitEntry := []
theorem c6emptyok : ∀ e ∈ c6empty, c6valid e = true := by simp
set_option maxRecDepth 50000 in
def c6rows : List ExplicitEntry := c6empty
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 11)
    (selected : c6mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 1)
    (hrange : 4540000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=5) (cut:=6) (depth:=0)
    (prefMode:=c6pref) (by decide) c6rows (by decide +kernel) c6emptyok hp hl selected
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
def c7pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (4540000 ≤ (Nat.ofDigits 10 t)))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(3571712,[]),(3686400,[(1,0x0,0xdaadba)]),(3325952,[(1,0x0,0xd8075cfd040db46)]),(3573248,[(1,0x0,0x8fd9b66)]),(3585536,[(1,0x0,0xc314dca)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(3687936,[(1,0x0,0xc396f9002a9cd816)]),(3786240,[(1,0x0,0x6db1b06)]),(3327488,[(1,0x0,0x2a2ec6a9aa)]),(3735680,[(1,0x0,0x1908ef23a1902)]),(3833984,[(1,0x0,0x64c5a26)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(3678336,[(1,0x0,0x480492e8250a)]),(3817600,[(1,0x0,0x11a0c02)]),(3588224,[(1,0x0,0xc2a4172)]),(3671168,[(1,0x0,0x11b6c6db2)]),(3581056,[(1,0x0,0xa0ca1a2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(3753088,[(1,0x0,0x30c70dea08182)]),(3851392,[]),(3737216,[(1,0x0,0x483611a2)]),(3835520,[]),(3679872,[(1,0x0,0x40d842806)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(3778176,[(1,0x0,0x8f5cdc2)]),(3749504,[(1,0x0,0x1b669da)]),(3847808,[]),(3819136,[]),(3589760,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(3670024,[(1,0x0,0x9ba51aa)]),(3837960,[(1,0x0,0x4297283c5eb002)]),(3850248,[]),(3834376,[(1,0x0,0xdb6aa19a)]),(3707400,[(1,0x0,0x11828de2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(3576328,[(1,0x0,0x2185132)]),(3719688,[(1,0x0,0x82d89c26db2)]),(3817992,[(1,0x0,0x241e25ecf6a)]),(3588616,[(1,0x0,0x210301b2)]),(3671560,[(1,0x0,0x21b631da172a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(3769864,[(1,0x0,0x46f27e6040d92)]),(3839496,[]),(3683848,[(1,0x0,0x426d82)]),(3782152,[(1,0x0,0x30c14d9a)]),(3851784,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(3833928,[(1,0x0,0x240969036)]),(3706952,[(1,0x0,0x184b30150dba)]),(3575880,[(1,0x0,0x36d87d3c80a)]),(3719240,[(1,0x0,0x4314dc2)]),(3817544,[(1,0x0,0x10ccdbe6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List ExplicitEntry := [(3588168,[(1,0x0,0xb0728456)]),(3703368,[(1,0x0,0x190c8dda)]),(3572296,[(1,0x0,0x902ea042832)]),(3674696,[(1,0x0,0x180f53ea22a)]),(3686984,[(1,0x0,0x2842a02a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
abbrev c7g10 : List ExplicitEntry := [(3326536,[(1,0x0,0xdb06876e)]),(3835464,[]),(3708488,[(1,0x0,0x28202d8a)]),(3577416,[(1,0x0,0x4751d2)]),(3847752,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g10ok : ∀ e ∈ c7g10, c7valid e = true := c7good c7g10
abbrev c7g11 : List ExplicitEntry := [(3720776,[]),(3819080,[]),(3589704,[]),(3702920,[(1,0x0,0x26c222)]),(3571848,[(1,0x0,0x3304b2832)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g11ok : ∀ e ∈ c7g11, c7valid e = true := c7good c7g11
abbrev c7g12 : List ExplicitEntry := [(3674248,[(1,0x0,0x2860506d9a)]),(3743880,[(1,0x0,0x36c4234e76)]),(3842184,[]),(3686536,[]),(3326088,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g12ok : ∀ e ∈ c7g12, c7valid e = true := c7good c7g12
abbrev c7g13 : List ExplicitEntry := [(3670664,[(1,0x0,0x51e219a)]),(3740296,[(1,0x0,0x2324da2)]),(3838600,[]),(3711624,[(1,0x0,0x22654018f5a22)]),(3580552,[(1,0x0,0x1b726de2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g13ok : ∀ e ∈ c7g13, c7valid e = true := c7good c7g13
abbrev c7g14 : List ExplicitEntry := [(3752584,[]),(3850888,[]),(3736712,[(1,0x0,0x1b6dcd9a)]),(3835016,[]),(3708040,[(1,0x0,0x2e673f6095ce76)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g14ok : ∀ e ∈ c7g14, c7valid e = true := c7good c7g14
abbrev c7g15 : List ExplicitEntry := [(3576968,[(1,0x0,0x60d9281a)]),(3679368,[(1,0x0,0x87cdd01a)]),(3720328,[]),(3818632,[]),(3589256,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g15ok : ∀ e ∈ c7g15, c7valid e = true := c7good c7g15
abbrev c7g16 : List ExplicitEntry := [(3704456,[]),(3573384,[]),(3675784,[]),(3774088,[]),(3745416,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g16ok : ∀ e ∈ c7g16, c7valid e = true := c7good c7g16
abbrev c7g17 : List ExplicitEntry := [(3843720,[]),(3716744,[]),(3585672,[]),(3688072,[]),(3786376,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g17ok : ∀ e ∈ c7g17, c7valid e = true := c7good c7g17
abbrev c7g18 : List ExplicitEntry := [(3327624,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g18ok : ∀ e ∈ c7g18, c7valid e = true := c7good c7g18
set_option maxRecDepth 50000 in
def c7rows : List ExplicitEntry := ((((c7g0 ++ c7g1) ++ (c7g2 ++ c7g3)) ++ ((c7g4 ++ c7g5) ++ (c7g6 ++ (c7g7 ++ c7g8)))) ++ (((c7g9 ++ c7g10) ++ (c7g11 ++ (c7g12 ++ c7g13))) ++ ((c7g14 ++ c7g15) ++ (c7g16 ++ (c7g17 ++ c7g18)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 13)
    (selected : c7mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1)
    (hrange : 4540000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=6) (cut:=7) (depth:=0)
    (prefMode:=c7pref) (by decide) c7rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c7g0ok c7g1ok) (goodAppend c7g2ok c7g3ok)) (goodAppend (goodAppend c7g4ok c7g5ok) (goodAppend c7g6ok (goodAppend c7g7ok c7g8ok)))) (goodAppend (goodAppend (goodAppend c7g9ok c7g10ok) (goodAppend c7g11ok (goodAppend c7g12ok c7g13ok))) (goodAppend (goodAppend c7g14ok c7g15ok) (goodAppend c7g16ok (goodAppend c7g17ok c7g18ok))))) hp hl selected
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
def c8pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (4540000 ≤ (Nat.ofDigits 10 t)))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(3571712,[(1,0x7,0x1b7030daa)]),(3686400,[(4,0x7640,0x4145e01157903adb072301517e6d1b654345a8173027ed11b24c1b9076)]),(3325952,[(4,0x7540,0x36e910c01f87e26d0787fa08b0248040ffb526ae4836c04367ca3416)]),(3573248,[(4,0x7530,0x3065e600245e8b36de31874c13e6db41487dbec123b4607cdd60668fd9a)]),(3585536,[(4,0x7530,0x23626d8e017d10cc0267f3360017579281499d1813f3edb25011c3ec9b6d92)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(3687936,[(4,0x6430,0xc8d9f4a36dba4dbc766ccb801aaba191cc1e6c3635d02a6d4992)]),(3786240,[(4,0x6430,0x6c0189de2b50420cf6153010ffb11a00d1ca46006c3fe480ada5a1a6c96f1750e36dca)]),(3327488,[(4,0x5430,0x76ae6de2c0015dfb232ae01eb63c961e13802007a0923003557b086cdcdf9a53c802e3fe06d8a)]),(3735680,[(4,0x7620,0x67990d143027b3c9931301577024127dfda50b780642ba01935100063bf56)]),(3833984,[(4,0x6520,0x36d8d800c2fe1310a9f906c810197d94dd188f33a940f0d771a26)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(3678336,[(4,0x7620,0x1325d45cc29d81db7d4b1759f314dbadb7cb61439a7833607f4ec52a0119059802)]),(3817600,[(4,0x6420,0x2987136db3420cf4a6db2690133af4644010bfbcd301775f07b0de5e0010b78a)]),(3588224,[(4,0x5420,0x36014c1fe236004b1e688c02c73cd02e7e86e8713d04b6003fde6a4183800fbf6d12)]),(3671168,[(4,0x7620,0xd9b1ec8c00d1fb0a960720c9b6db662001bb7f5b6d132d03660f0353e01c7f42)]),(3581056,[(4,0x7520,0x1b6e46017b67d33001f3fc26e98a7dfb93749b6a6d8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(3753088,[(4,0x6420,0xdb94800d43f04606f83c0e1b675336e043600145f826ecc02d9f76)]),(3851392,[]),(3737216,[(4,0x6320,0xdb766d924da9c04f40e144002ee7d1b6c13601e9fc8c1c4f3a)]),(3835520,[]),(3679872,[(4,0x6320,0x6db036307641536ef36a8469a1320114ba5207c801f869860f43a80a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(3778176,[(4,0x6320,0x110cf004d6e1086dc2218033cf624e936da2420422134250106f1a8d92)]),(3749504,[(4,0x6320,0x1a10b0016d29cea86a23001cdf9a9b009c3d4d85f189e28452d292182)]),(3847808,[]),(3819136,[]),(3589760,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(3670024,[(4,0x7610,0x410d088055ed854db34c054fe165fce020ce885b6dda6db671026617b02e)]),(3837960,[(4,0x6510,0x1d01bb0c5f9930a07de116159837451af7884945ea80e421ca)]),(3850248,[]),(3834376,[(4,0x6510,0x5836e8db44c34c9d047c9b6c4e818210f0d806effca)]),(3707400,[(4,0x7610,0x1506b833cec488e00c3fa130b7ce81486853640521dc6c506c840180bf8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(3576328,[(4,0x7510,0x36db72b64edc7477c65581836a106016bbc1241a9b6d536de9400538fda)]),(3719688,[(4,0x6410,0x1b6d54244db63020ce864db63600ac8f07cdb52e6)]),(3817992,[(4,0x6410,0xc011897d859fa33984ce6e32205e669049f2e8f2361369ee54051bc46dea)]),(3588616,[(4,0x5410,0x9b60a060940364f9819bb5300c3ef7370c35a73343fa572a)]),(3671560,[(4,0x6310,0x266a1bc48daac2ac5cccdb91013eb00683d2c4181241aa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(3769864,[(4,0x6310,0x1b7a6db72c1001337b7c2185805e1d3d319d2745436b0d429e6946002aaf0a)]),(3839496,[]),(3683848,[(4,0x6310,0x1800455fa21246c0203f17400ec3e16db5101362619d5caec52)]),(3782152,[(4,0x6310,0xa14320c1d20de34664678acfc2cd01a0436e5f4f1600cabd8a)]),(3851784,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(3833928,[(4,0x6510,0x208e82600e27d1c8040b6484988866ad106fd4059343f40a)]),(3706952,[(4,0x7610,0xdb6240c8f7b0326d39934362986d8918b1021b384d3f9ea)]),(3575880,[(4,0x7510,0x50231b286b3601773c546da246db136f910023bf9a6d82)]),(3719240,[(4,0x6410,0x1b6e8c1b050260ca06140f598b41dd09209933a3950c0222f411fa)]),(3817544,[(4,0x6410,0x11956dbd148296f4e45824dab8c3236d9262f23f44900212f66)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List ExplicitEntry := [(3588168,[(4,0x5410,0xa94e705091564e90c2453432d3f444411f674336c940755d02943a)]),(3703368,[(4,0x7610,0x8041468a6b0a4a0ce81ce5062e01512e3661a6ef20c62829b400a61f9a802acbf06)]),(3572296,[(4,0x7510,0x10332140198027eff1d16868eb9c819826a694cdbb55a)]),(3674696,[(4,0x7610,0x308bda821014d893a4c8085014d4324c1db3985a)]),(3686984,[(4,0x6410,0x13750db349e8260f7e99604105d4128d302a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
abbrev c8g10 : List ExplicitEntry := [(3326536,[(4,0x5410,0x6181b6d932335109b56d9326f8db86)]),(3835464,[]),(3708488,[(4,0x6310,0x6c0a3926c8dc2609ffa0c8d10202212002)]),(3577416,[(4,0x5310,0x121660549e4210cf36088b1c03e9d296a40c30e9341c05042)]),(3847752,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g10ok : ∀ e ∈ c8g10, c8valid e = true := c8good c8g10
abbrev c8g11 : List ExplicitEntry := [(3720776,[]),(3819080,[]),(3589704,[]),(3702920,[(4,0x6210,0x23d5181ec1930288ec316444db45b04410cdf2)]),(3571848,[(4,0x5210,0x9ba4a135060a143272382072b1f9ed87636639d3007c3ec10d9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g11ok : ∀ e ∈ c8g11, c8valid e = true := c8good c8g11
abbrev c8g12 : List ExplicitEntry := [(3674248,[(4,0x6210,0x18299e8446fd11b6dcdbe623c6db62fa6d99b131b3a32)]),(3743880,[(4,0x6210,0x8d8246cd3606d8b360b65accb58010c959861b86)]),(3842184,[]),(3686536,[]),(3326088,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g12ok : ∀ e ∈ c8g12, c8valid e = true := c8good c8g12
abbrev c8g13 : List ExplicitEntry := [(3670664,[(4,0x6210,0x31cfde81320b731b6c112c7810bba5195780906fd37082020982a8c01067452)]),(3740296,[(4,0x6210,0xdbc378981ed2fc1b6f99b608354db24c4b65ea325a)]),(3838600,[]),(3711624,[(4,0x6210,0xdb7475be6493646d5187ed08e38379d8e7b18a2e110dca)]),(3580552,[(4,0x5210,0xdb7061180e8498257e9e4464eb63a12ca121e25851ec98b3000e9f426)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g13ok : ∀ e ∈ c8g13, c8valid e = true := c8good c8g13
abbrev c8g14 : List ExplicitEntry := [(3752584,[]),(3850888,[]),(3736712,[(4,0x6210,0x36deb6c500a61b836055a9e288d4e839f164ec70aaf21c2)]),(3835016,[]),(3708040,[(4,0x6210,0x37291a2413ba6c1b1e2dc2054c868c1984d6e86a6df2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g14ok : ∀ e ∈ c8g14, c8valid e = true := c8good c8g14
abbrev c8g15 : List ExplicitEntry := [(3576968,[(4,0x5210,0x8de1b0405dd6c80dbf63523f3d1888c446f16a01b024a)]),(3679368,[(4,0x6210,0xa4d94014c5333085a82a4ed384f9eac2d468610dea)]),(3720328,[]),(3818632,[]),(3589256,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g15ok : ∀ e ∈ c8g15, c8valid e = true := c8good c8g15
abbrev c8g16 : List ExplicitEntry := [(3704456,[]),(3573384,[]),(3675784,[]),(3774088,[]),(3745416,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g16ok : ∀ e ∈ c8g16, c8valid e = true := c8good c8g16
abbrev c8g17 : List ExplicitEntry := [(3843720,[]),(3716744,[]),(3585672,[]),(3688072,[]),(3786376,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g17ok : ∀ e ∈ c8g17, c8valid e = true := c8good c8g17
abbrev c8g18 : List ExplicitEntry := [(3327624,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g18ok : ∀ e ∈ c8g18, c8valid e = true := c8good c8g18
set_option maxRecDepth 50000 in
def c8rows : List ExplicitEntry := ((((c8g0 ++ c8g1) ++ (c8g2 ++ c8g3)) ++ ((c8g4 ++ c8g5) ++ (c8g6 ++ (c8g7 ++ c8g8)))) ++ (((c8g9 ++ c8g10) ++ (c8g11 ++ (c8g12 ++ c8g13))) ++ ((c8g14 ++ c8g15) ++ (c8g16 ++ (c8g17 ++ c8g18)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 15)
    (selected : c8mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1)
    (hrange : 4540000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=7) (cut:=7) (depth:=1)
    (prefMode:=c8pref) (by decide) c8rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c8g0ok c8g1ok) (goodAppend c8g2ok c8g3ok)) (goodAppend (goodAppend c8g4ok c8g5ok) (goodAppend c8g6ok (goodAppend c8g7ok c8g8ok)))) (goodAppend (goodAppend (goodAppend c8g9ok c8g10ok) (goodAppend c8g11ok (goodAppend c8g12ok c8g13ok))) (goodAppend (goodAppend c8g14ok c8g15ok) (goodAppend c8g16ok (goodAppend c8g17ok c8g18ok))))) hp hl selected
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
def c9pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (4540000 ≤ (Nat.ofDigits 10 t)))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(3571712,[(4,0x57078580,0x50300da38001746943000249f0640495fc000e66ffba00b1cd88537edb6acc146f8002c13f9d3001e0d782),(2,0x8777,0x40135479043649b02d5d801192)]),(3686400,[(4,0x80604000,0x1144700831760a2001f3fca6c04e2d5e022ee872c83113c00555e82500bf6e50134c10b2fd04a800652782),(4,0x84644404,0x23078239034f1e1833301137db348d8ee6dfb006c01fd3d826d823d78ff485088d192),(4,0x86664606,0x9b7655d7800b8dfa24005afef6316d9f62984eb16f7cb2354c2cd16001105d0450d8a),(4,0x77674707,0x2364b35dee9698560fa3f10381ce854783d86a1b4e0306d40d360027b3d4d80169f92)]),(3325952,[(4,0x80504000,0x32388c936009fdea63853b0ccd80f728fd4907a9918c1541a2a),(4,0x84544404,0x200564789b6dd3078bfb626c28517000594d41510131fd18e70d2137090db36),(4,0x85554505,0x2836e73533e840404802d1e0684c8012521e2f61542b50c4d800a3de26dec823451a1b96c7e0226dc3014db0032e7ca),(4,0x77574707,0x11b74567e749400dd5ed89811b7dbb36cd6db66f9891f3a0a2182)]),(3573248,[(4,0x80503000,0x36db251bf73140179837308f4bd08a00503f000097bc9d870f6c433021e7c00136de4202),(4,0x83533303,0x2731cc5ff30606c76cd9a02236d040214b9044d8d798fa801802b1fc0004cdf4a02a5f30421da),(4,0x85553505,0x8fc947d008e8bfe260214b50c186625d22e41d1088e6ee7280c7a5f9000088af948c741aea0a6dbd6),(4,0x77573707,0x2832b148e8a91826c05d497e2980187ffa98daa8d428164e014a7327120bc032e7409346)]),(3585536,[(4,0x80503000,0x361ac99cc7082d04a9a83b236ec803fe70811236dd3651ccbd16984c0b000fc6b0005e1c02bc7472),(4,0x83533303,0xcc8939c1b00109fb310c00e3ff5436daa9874e5ba62a67cc9360076e2f408ab9c2),(4,0x85553505,0x101e7be408d83599ec907d3cda936c99b1d9f5b0ad0d0c142c74c446dfa4dba),(4,0x77573707,0x134826dc000c7b509086c598465f4e36c001927ba4006137f2c08aa4f823e0cc0087fa2514192)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(3687936,[(4,0x60403000,0xdb6c00685ee921801637f19819c7cc09b24db54436ae20a77321bc10db0001337c2),(4,0x63433303,0x3601651780b5de02573d86b32308c0b6827be678d54ce000e9bd022029a5a7088f35e873601577bf6),(4,0x64443404,0xa002f977a9b601b660fb7e4c04b8d40cc207dee59b6daad800130bc9311a1fedd260d82),(4,0x66463606,0x1b003485f64c015197f2cda8050d80084bf1e398573118664d487502583fdd0eca182)]),(3786240,[(4,0x60403000,0xd3558864e60e58fa20506e017973062886f0ceba314ca00011bbddd03c42d8b6),(4,0x63433303,0x20658f800776e814db6ae4a11127720c6c00a23c19b02331cf536dbc4db07ef63dc191ed39ea),(4,0x64443404,0x2360023ff92800a1f7d9318343002c9f3480a7b078a607393ed8a2800ea177f14360152f3f46),(4,0x66463606,0x801655a8218441ed1b64db0578ca097e205ff6e3eacdb64506007edf098e7800107fe0c04985f56)]),(3327488,[(4,0x50403000,0x46f92343a1da2f3e41b723006657e9cc10e700e8132372f3407221fa0880675c004d5a802),(4,0x53433303,0x199ac8724d12068275085b61d4f4750b4bfba8004f75f646dabe24bb802617459b00c47daa),(4,0x54443404,0x1b14a13a39b118e8bb0ef881f9a05e7cda268899e5fd052a6bcc1f1e4dd06e82491f472),(4,0x55453505,0x302c9d88500e17ccd303c801357d1250dfa63c28e9e98049dedb67d3041207507326a)]),(3735680,[(4,0x80602000,0x83897c00583fb8c3648c3706cc12ed1fb406d04e4b078b6db136c01c6a4f06),(4,0x82622202,0x90601f61afe30d817414f9262e31e00128f388d5820052980227d41c207bdb7ea60782ea0cc6c59812),(4,0x86662606,0x9b02360a05cb4946cee0134746487ebcdfa618014afc846e5cc385f800aeda4202b33a2a),(4,0x77672707,0x1ea1bc6904a08a3bf384980102ffa504b3671a1d3f000a35f04c05207da332019e65f0b10dda)]),(3833984,[(4,0x60502000,0x2600142f936c029b9fa261b75b76e60b21fec84607567f138800133cf8a05e0bdfa),(4,0x62522202,0x4366d001016fd44339801e1794c0a92f689b0a81ae8486c52c74e504260596ff402),(4,0x65552505,0x4609a23702a00098f3d11fbbed59b156aec00099f851d2f300a98bd87218d425e39c394241f5a),(4,0x66562606,0xa3b68e8a2b281b9791d1a000a17c8c26c58c31c83164362369a2cab893605a01c6b6002a17a2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(3678336,[(4,0x80602000,0x8c1133e8f36000a9bf54d804bbd8836dab202a6a3bd48f0f400007ebf59b1275b8002d3cc3cd95c22fa6be),(4,0x82622202,0x6d556edd18a73e5c034c07f544002c0f7a5b6e40028cc7ba6088040f62801e8cf629c83a63daca0e302708efb2),(4,0x86662606,0x191808ddb305cdf000d3df240086afc5260058ff86db6c52a4e69049b6c002c6fda),(4,0x77672707,0x2005ad3e231b6021fd60a48c003e23f6cd821eb1f7698395fb64b5c65600315b609d941c1f9cf02)]),(3817600,[(4,0x60402000,0x793f09140d32bf0002aee0711a246a982e4f6260527d06988c5d80112f70a403f7d80098f3046),(4,0x62422202,0xc0ae5c6a830310cec023fdcd4db53e390c136da03a7c86f136424d837801353631e),(4,0x64442404,0xc47df981b536d837793daf301606c3212cd90ed360056aff051b7cc60d8acbf0e04db2),(4,0x66462606,0xda60081bb086db4520c68db32033f002b2f88db0574de60e50800088bd4d02ffb3e86e)]),(3588224,[(4,0x50402000,0x36008348f56c07bfc00213e850875e8f4c0a5fdb971180103fe020e08cdb6fd300ae974a),(4,0x52422202,0x26df8c324d8451f321b7f806ffe55065dec1b314dff9ba980d27fec10d4bb7cf72),(4,0x54442404,0x64a4fe83833e4b9926c08020b9f0880ade58f96dbc4c06c96000fbbc4cc17077c6e),(4,0x55452505,0x50d832a0f8cc3600198fe1e23689884e6dc3cc8cd1cd70800074bec9b6d96c04c1f02)]),(3671168,[(4,0x80602000,0x144dc46133c6614a0492c00595a83364d52600694799727a0350d89523dca6d8a),(4,0x82622202,0x2264f217800252752c04ffcec400573c000d07d8d4334e805c0cf630d930c261800cc0751b879b58e),(4,0x86662606,0x21b000a38f56dc2e6abb42639add1e1b60003e4f74581e01b47455b99fd8fae9a9b47283682c579d1ca),(4,0x77672707,0x18340b579fa888203445c6980060efa086045bf421a7ba37828360e)]),(3581056,[(4,0x80502000,0xa01a2700438e55831ce43f531310f001114f4bb02ff9c69b007bbec1232440674417c846da2),(4,0x82522202,0x2343011e7b08cc08dcf7b9b6c658bbec480035cfa1004177f2936d165036),(4,0x85552505,0x6d801befa195b1d80108a732402983c8a1356a1800eafec2000bc33ec9928ffd1a6a1b2),(4,0x77572707,0x36de280afd1d1d4c135c93f94300275f26d81db7000acba08c00f4dee54089b7000366ec080169e2ff2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(3753088,[(4,0x60402000,0x58303255f606d2250db1b02dcd37a26c031eabda0c477893601e82df07612f0ec6),(4,0x62422202,0x36c4db84b10602c09cf8a988db09bdb388da0551c271b140493afee0c30024277a2),(4,0x64442404,0x10c00fa3e2603827000605ed7986003ca7b15e51800b4fa18b93c0594e9086f59a86010003366fd6),(4,0x66462606,0x6c007c1fdc4749d036c9b0014987bbe60421b611ac0db64c02333eccd903d6)]),(3851392,[]),(3737216,[(4,0x60302000,0x2225cc1db438da3a536f543215d38da83b486b8b8d2d43147a1e841d568e54daa),(4,0x62322202,0x14303257b6d536d9310000c9bc5d854a73572319b77005676e6439be00011ff9a3d4fed4754f366),(4,0x63332303,0x136a1000eb1e09020df6c4c022ac80001fb7b26d8d8086d1c0a0028f1f669820b3ae4241e2),(4,0x66362606,0x108e6b001bfb84809938df23002829f7446a9b6ed928f00f29edc2182)]),(3835520,[]),(3679872,[(4,0x60302000,0x3601faf3071dd8709b2add7ed040fa426c1df5b0002f9e76d80d000bc91d8786af6c7b94436daa),(4,0x62322202,0x136ddbc216f0075c7cb3030d27b7464ee6e8861f4773646db24de1d31c055e391e),(4,0x63332303,0x6d8191f93c130d309e606cd0300162f79282324c088247c04006beff9a81026430207e6d8a),(4,0x66362606,0x40ddab8008bdcc61b00387bc908028b4e7f2078dec54d82149b069b84d82753eed60098fdd2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(3778176,[(4,0x60302000,0x401eadef09b3536da1b08067206000c3f43589eac2068581b7c919a7e75d8a43d5b0032aec18a),(4,0x62322202,0xfa4e000b24f8b6217f0336008aff669d2c68cd06b98061fcc44274d79c9611721c2),(4,0x63332303,0x6c007117d2c9e3fcd8c413d866fd64056312fb5536db05b9b42937b62520080dbd8b606c9752),(4,0x66362606,0xab5d0039337b9b020a3de24d0f802fef2184476e78f9b300892c3c891804c2bfdc430b400013078a)]),(3749504,[(4,0x60302000,0x5a7c8320eedf314d8973bc000d3b50114be8004b07fec6196d3a428376c3daee0ae),(4,0x62322202,0x20152b5bc0ce01d4507f425fcd850915ff186c01127bd4c0491013d510013f34f14578d1b2500146f9a),(4,0x63332303,0x1b008ca7aa860030bf0447ad031d1e2600e2f9802d13f58abb191802617b7a20226dc0011171a),(4,0x66362606,0x6163dec924168004aedf49815463feb65000025afc310bb800d1af62b4c5f08008598001f8e52406adefa3a)]),(3847808,[]),(3819136,[]),(3589760,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(3670024,[(4,0x80601000,0x4091b12603bee1e2982335a7080008d3f13652a4ee815b000f0bf6c2004abe82d378e),(4,0x81611101,0x6deadb6d9b9b6bc5d3d085b0a957216e8b713c260ff7800e7cf148c00b18ff8237c355f3a),(4,0x86661606,0x2029ed800511cee8361d1e1ec1da60bc7efc02187aa1b494639d41b6c56c0062be49b6d0a1f2),(4,0x77671707,0xc271dfa8777c044fe04db6cc8db7490afc25000cd1fd237fad00070e3ecd0a)]),(3837960,[(4,0x60501000,0x236c0c417e5fbe166033e6e25106e9d370250c497b50b4c0d73a10d8017e7f66),(4,0x61511101,0x10d89b0590fa1933664cd8b90c1bbf983a609856001647443589a8706c6993bec6),(4,0x65551505,0x11b609b56dbe58193198626241af88db349062f8e8cd8fe959852),(4,0x66561606,0x26d1b0152fdb33640ca5a851b1f32bf3c46346c00047fee6d823062d62f9b10eafc02f87b06)]),(3850248,[]),(3834376,[(4,0x60501000,0x282021cd68c1d2b0ce380b999412c110e8ccda01f279131228da41b00424fda),(4,0x61511101,0x30c0040ffc20e7a314984b75f6084360a9bb362536d9cdf4bd8b4a1761a3128f3158754fb36),(4,0x65551505,0x385e1050c4b8a4798e32736e46236620013bbe49b61380ef6a4f19e8f798591ea1112),(4,0x66561606,0xc23bfd02001577b0480ba03f126db06460102bc66d801b4fa34db24d82)]),(3707400,[(4,0x80601000,0xdb025f9b1e6db709002e61f94801fefff96488d299d60436d94d800b5dff4d80016ffb2),(4,0x81611101,0x868c8004faf9388433df730685e20c86d94c2a4cfc2f3012bf808da2),(4,0x86661606,0x36d1a80118f2a6db6f09a21a2f026c000869f44025027123800fadb793749721ba),(4,0x77671707,0xdbe3631a4a7a5300b2b9cc0c983fcb9b00284fe86000668be09b4a6c3f304002665f0e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(3576328,[(4,0x80501000,0x1815838002dfe34b579060e41b3d700074b841460f87e6090c1c0004fde440158fa4b9b096dbe136d92),(4,0x81511101,0x6c318ec2037283d4477f00907de6da38eab906ec8cbe834484806e82737cc0d5e),(4,0x85551505,0x6d8ba00606fb536db6219cb21bd4db666c002cff6cc8c846daa),(4,0x77571707,0x8d88ce7bca316880093d7a181bbef6b36ccd3948c014ffd96a1f2)]),(3719688,[(4,0x60401000,0x576ca060c298ea0fd26c0006f1feb1840730969b0031b7b06467c8d0799b6c7a5fcc5222d418a),(4,0x61411101,0xdb848630b67833c00834d31902836e000d8bbda624307293648c048e5ce46daa),(4,0x64441404,0x186002eaf1300801e949b187c93ccd36c0402be8db668279d267bd18007a3fc36ce),(4,0x66461606,0x36c4db6d1300b8dfc2d800c47ed32781f609205fc590dd2d43444003f02f46)]),(3817992,[(4,0x60401000,0xdf1b6a904bb3c6b6c726b7bad207356e05b6cd080179dbf021b14ddfae16),(4,0x61411101,0x6d8241800cb7ed6b16d800356f363f468dfada44d83cee9f111bb6),(4,0x64441404,0x650236d996787cc9b7ac1c2600ccba584314802cab50f4db001773e4e8436791e16),(4,0x66461606,0x1000a7b800332e64dbd453dd86dcac0b2078d342dfe03ad50db14c3c451d5c8db6df2)]),(3588616,[(4,0x50401000,0x36d0db74c0750f50a36df26dba8015c5ef9183365150e74d02),(4,0x51411101,0x6db78ec7580d1d1fdb6003aad8353689b0898539121ab66d8c83daf2986dfa),(4,0x54441404,0xc00157762c1c73c494366610f90c9500280df20eab21e388d80a80fde),(4,0x55451505,0x1b318840fc09bd1ddbc03419da9b6cb06993600250fa26dba)]),(3671560,[(4,0x60301000,0x309ff21b710d9262394ec6db66b603173a088ad860943e4c001847d2),(4,0x61311101,0x194bffc0dc80445834d62304a50b916d8076de4629dcd8c36e9901ee7c0022eec3017c3000971a5a),(4,0x63331303,0x6db96dd263f5573b100a9a4f2443001a03d196caf1b9b600317fb1b64e8477d0e),(4,0x66361606,0x106bbe0125dfa6db6d8a5000517ede980c8f9d647fbd028ddbcd59b7a2142)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(3769864,[(4,0x60301000,0x2001ae7b930704fb66450ccc17f3f2b3023e6001faf686c001d87da0d77c13c4cfd0d8010ff8a),(4,0x61311101,0xc0593cdd98270cd846317c86d0a1920fd73a3318e293fb000395bf44dfa),(4,0x63331303,0x4330ae00293e42046dcbc418b9888209672740a3002f7fda0439454cd878403d97a3a),(4,0x66361606,0x20ad1f896d8a646c573259421e6a02a5c472336db566c346f7b151080cef6a)]),(3839496,[]),(3683848,[(4,0x60301000,0x1202d4da323027d97e21fe200fc780028af04c21cece44a9390d126b18000cb5fce134721c2),(4,0x61311101,0x450d96db7c84c19842a001e7ec1a6db60233630cd218006157ca),(4,0x63331303,0xb53b00311e8a120b98be6c01214f3504b3f9130458fc650d184fd113641e53c79bb606183f6ce),(4,0x66361606,0x50c066d1d280da2f7a6c00444be56000509ee9107466720ce6e98195720aa017e7d435e)]),(3782152,[(4,0x60301000,0x36c8db6001f6fdbcd4194e73f47b2e0272330b0a8fc01f77a5236f37210003be792),(4,0x61311101,0xdb3ebf97905360015cfd9a6f021bc4081cad127c66c0231089b18f11b00abef82),(4,0x63331303,0x436e6d8005737aa9b6ccc0f12f50a4c3017abe80723d53766c76c7ec12),(4,0x66361606,0x3b4fc86c8c9392e34c0d56c0018470182f76c2247e7506446ed880706b98a0d9a)]),(3851784,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(3833928,[(4,0x60501000,0xdefa1d08016bba0591b42823b1ba80ad0daf0d60630c2347a9001207aa04f67a2a),(4,0x61511101,0x60026cfda3f6c09ecca034d89b649366f0ed9c016a3a0136cddb04fc6740a),(4,0x65551505,0x1829d684db6cd183646db85403559698633ece968db9c02e7d18c43d6),(4,0x66561606,0x6d1963f28296020a743336040bf504641950ab6c030dbdec006b9ecb01b317d1303f5f74614eb406)]),(3706952,[(4,0x80601000,0x180d070824d84bd9d1c9b6d05c5efe26c296321ea4db0004a89e0d801f26c63990d9f98918a010ca0e6),(4,0x81611101,0xcfb813d74351b24db004b0de66c606c9807d9e3eab01d5600315d0106e9d199e2270ba0a),(4,0x86661606,0x8e49801697ea9b22086d8a1737c02c41b04b6001863fa4c0680fb536d8a),(4,0x77671707,0xd811924dda6f96c081361125564000985ee9b00fb3a800ff0d18a)]),(3575880,[(4,0x80501000,0x507e6dda60357da39e56319e6793005090fe9b60e1802558ec34d52),(4,0x81511101,0x808dadb086dbf4a1c9b669b60002edfb3001b65eed4360725ff79b003daf67e),(4,0x85551505,0x61b7a6c60809d0ee46c000245f4164580481cf523a3600c6834536005337d9b36ccd9a),(4,0x77571707,0x360138f4436ed17f7a1b510ddb36c9b6c00263f15a0047a1fb11b008437f2)]),(3719240,[(4,0x60401000,0x6c13025bf740a236c500481d1299976700124e9a59fd86c91b706d82),(4,0x61411101,0x36a6dcb36e14168e1018786e68cd83110d60a782715e66a0a7bccd43020a6c0a),(4,0x64441404,0x33647e036db70f086dd18362d41d879d80d3b4631197d800927d536c117f5015606db2),(4,0x66461606,0x11f7c02a2f50a360021ffe4db40d33736196b1f30156b44340039ae9c8a00033cfa36c0851da016)]),(3817544,[(4,0x60401000,0x200c757459b24cbaa1b0661b028fac206646f9430a72dd8239b6281b9b476),(4,0x61411101,0x180878fdd98002acff9361f5fdc828ee7f374c36da855198362c50686d9a),(4,0x64441404,0x1180395e5028b11e400944d74368983475743b10dc8c4b694c4bdc0255f475b6d82),(4,0x66461606,0x3712b6bb58016c0917cf1530011a788800aa3cd36df26db76f957b89261985eb73032)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List ExplicitEntry := [(3588168,[(4,0x50401000,0xc98c206cec226ec530af3cc080301f21684bdef0307c93868daa),(4,0x51411101,0x304f0ea006486a010a0e405628dfb40c88d8c566363932c0dd2006396a18e),(4,0x54441404,0xd81caaffa256e06e697474db76602374ff29d187022237a347f040dc04da6c0a),(4,0x55451505,0x4dc060d5628cc6103a86d836db05090e60d530c171fd41d4360e)]),(3703368,[(4,0x80601000,0x60c094af4336cd936ccde26d89a6034c4c1ff1e81964d1a2),(4,0x81611101,0x1808707814c346a93858481a9000a4e7d06401987a684b3d40cdb56),(4,0x86661606,0x6c5d2d6d8b36541ae746282383b06a0596f0009aef14880c7ab4ff610984effdd2db06f0ef52),(4,0x77671707,0x42b1e86543b443080e4d356440a4c92e74b320896101b27060665a812)]),(3572296,[(4,0x80501000,0x1b18c01bfbb9460414d15cdb536daa6c030bff66b054db17040000680f46),(4,0x81511101,0x1b14e9ad431b6078b9402a023bfbe3602b19f4710c19de6c39e2ce63d83a4005f5bfd7430954bb8336),(4,0x85551505,0x11b8736ee438335b15d03026f87dead1b3209b21a),(4,0x77571707,0x1b6c62297d02bcdb64603805d028c3218c4a00414ca07506ebdc842)]),(3674696,[(4,0x80601000,0xc1dd7a6246d19b4781955f5220027fca0471300cb6503610bbd9a),(4,0x81611101,0x6423005cba03912720d80695c0428e2790141e4f7e98508940308063dba401b7fb26),(4,0x86661606,0x4472e74028c936010e0f4646003aebf5a809e3cd8ac304ae000b57601cc89d0016af3096266d1b2),(4,0x77671707,0x18053dd0c420250d1200761a4a100093b3e4f4308ebf62e34cbd08db06)]),(3686984,[(4,0x60401000,0x8a064e9c83275b0c5323e8e4db68a004d1f54428ca06341ca),(4,0x61411101,0x18064da801b76c243f2199b6c930d918d3268e91b6a9b16),(4,0x64441404,0x4881fd68e61b67d03a46e4db2437400194f44134710037dd89541a),(4,0x66461606,0x10f023be104b36dcc0f65ea009a86edb64a86868069b04f60581c87a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
abbrev c9g10 : List ExplicitEntry := [(3326536,[(4,0x50401000,0x206f1901247e410905021b012c721c980b89a499a0d46191402),(4,0x51411101,0xe13db00a02480e187a5955f90e59b0250f902918050ba13869fc02a8e854c0ed4f7be),(4,0x54441404,0x9c3a09b6daa6dbb236aa0f774b5b484b0d77c1515cfe9a856),(4,0x55451505,0x1053c82899a407e900a2193287e92069001f37f88d92)]),(3835464,[]),(3708488,[(4,0x60301000,0x183706d82405d1a84981206103a690c3213c5cd0118364a52),(4,0x61311101,0x293c045dd04306f14047d69a6081b2609f7edc2c818450d05360216f7810daa),(4,0x63331303,0xcf3e7006c0ba1f3b29fdf61de9b706db399a05264a4004ebec49ba),(4,0x66361606,0x63dfd5ed818025bbf414da337c60810631d8f4621ecf468b0010cebc926c42802)]),(3577416,[(4,0x50301000,0x33ee028de86307fb4b730948348047bc7a2224574230481ce136c9b6ee),(4,0x51311101,0x610a3b02108055d35b416066de220009ffd8db54d83fea7602cdb96),(4,0x53331303,0x5076658e61d06c25af6124b5f4293004fee873600947c19888a74346a1c842),(4,0x55351505,0x3602dee8ad36ef9981d4f6d3cc16ebb008fc68048374db21866e)]),(3847752,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g10ok : ∀ e ∈ c9g10, c9valid e = true := c9good c9g10
abbrev c9g11 : List ExplicitEntry := [(3720776,[]),(3819080,[]),(3589704,[]),(3702920,[(4,0x60201000,0x5fde16458f202cd8002e4f6101f0109742b9180e70b88c3df4c007b3b60df313a6e84962),(4,0x61211101,0xcd00a6c131ebb80241ec508dab3741dcfa350f36fd35afc60030974ac1d370022b762),(4,0x62221202,0x10088bd81b669bc0f1dce636da34d80a733d033ee0284f40b3077af4936daa),(4,0x66261606,0xc37a3a80ad8c0f7f60c9c51e05dc6e21422c80076dac04d3000a31f69066437ce821a)]),(3571848,[(4,0x50201000,0x4010b3daad867505b0294196077e814a0083ffbd4e4531cf326c9360032cf9220008e9e6e),(4,0x51211101,0x6d800bdcf46d08ef79d404c2f6d4413e74c4701c26101a10cc1e87db2),(4,0x52221202,0x8bf80dfb6292670300120fb130139dbee9822bacbf368c9b91b9346c998671f609422),(4,0x55251505,0xfdb50218e1d8b537e41745e00224d1e3e110768156c020fbeac8db03c97b14c8de2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g11ok : ∀ e ∈ c9g11, c9valid e = true := c9good c9g11
abbrev c9g12 : List ExplicitEntry := [(3674248,[(4,0x60201000,0x1c2b18ee036c29027395e6a04b036ed3600dabe4b607716889a726d3a),(4,0x61211101,0x26db62cc3d9ded8a46dcc07daf6888465f65f629b300c00b93040d6),(4,0x62221202,0x735e86cdf606e3f68886d040226e0047fb08f23040f61051e3ed81c2017301ddabdcc70cb21ea),(4,0x66261606,0x6d8880125de439c8d82c76a7cb40683a0336c5886c234373a9b11722600449a02)]),(3743880,[(4,0x60201000,0x2000ad9feb0329d8879b023d746ac31402a82091832544d410c1d2bde2),(4,0x61211101,0xd20a6c055deed9b6ca300128fd220345bdca6a3cb034432c009557446),(4,0x62221202,0x6f1a000ade7d8cb919e00030c7cbcc4e2f50661445cd54dd2520b4648e1918a),(4,0x66261606,0x4f084f0391b096efdea6da980c1bdf3cc2b9f39b0417bd00880fdb00d3b013074a)]),(3842184,[]),(3686536,[]),(3326088,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g12ok : ∀ e ∈ c9g12, c9valid e = true := c9good c9g12
abbrev c9g13 : List ExplicitEntry := [(3670664,[(4,0x60201000,0x31511b029001927b3660046a7e8db6dda608999e410c2c3fc4708c12),(4,0x61211101,0x23737e9b64409ff28091189b01f6b58099b3146dba),(4,0x62221202,0xc0bcba0bdb643307a1280b9e6c304417802327e098c15b605fbe69c980236fc9a2509c73a),(4,0x66261606,0x1b04efe4f374c4c864cd87e067bcd8402fdbe001b7fc39b05300fd930410e6e52079ffc0981489f452)]),(3740296,[(4,0x60201000,0x618068597c2c04aae409f2c1b11418d847f3b661aaa3747888cc5bdc20e6),(4,0x61211101,0x2660b02e86db3475800441ec480875e94e6dd26c2f3b7b0ec41990d536d8189406007326c72),(4,0x62221202,0xc53874669800f0d3e298010bfc817ef80ccb0f2722860b6d9a6c5a2285453a8376),(4,0x66261606,0x6db6ae8374ea04dd1f51b6c5213de008f8e88db266ded8c83d278c933e)]),(3838600,[]),(3711624,[(4,0x60201000,0x1312c1fb06769bec47a560118f49a0fb73c6460774fa44800017cfea6df9a56),(4,0x61211101,0x6dbd5022aada045404a87db3983759f42750d0d206cd803ebbf131b56ca0f6),(4,0x62221202,0x202d3c342118a46c0d5bec213053005298402e602d86f5220005d5e2601894f92),(4,0x66261606,0x10051bb404b600553bed36ea1854c4df98010bb5808d800a75e0b6dfb61907b16)]),(3580552,[(4,0x50201000,0x36c002abf74cc6e6e824c36d2d09609aa3281530c01633ed91c6f217d06b361631fcee9b36),(4,0x51211101,0x2110c0fef200a01c4f944bf600a13a1d11b05183623e80cda2480b9fe009daf42),(4,0x52221202,0x9b41c78facd0300098cf9736ab6db66606d57b936e198250e002f3e1361874f91e),(4,0x55251505,0x602f8780022ef6356cce80821a076bdf5aa0055fdd2037684f3fa1896fe766d92)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g13ok : ∀ e ∈ c9g13, c9valid e = true := c9good c9g13
abbrev c9g14 : List ExplicitEntry := [(3752584,[]),(3850888,[]),(3736712,[(4,0x60201000,0x6db606dfbc8c801b99fe123d2e005ccd29886d59b6c4559fa4c47a2d182),(4,0x61211101,0x180685800445a811b6dc2614639d11809a1f202536dd6a05992b6e80ed82),(4,0x62221202,0xc7703d06b0d03986a9b44c3330b6cd298079fd02980b1b800751a388dba6),(4,0x66261606,0x36c9461beeae901a400c1dcc20db6d14346d8010fec308041acc1885b80ca0de2)]),(3835016,[]),(3708040,[(4,0x60201000,0x98020cf6d85eeba14ddad805876f64d8001db78908e94c1d7b800b1fa00e5017da2a),(4,0x61211101,0x36c009c7e6738fe6cf8a0015476ab3380298742a61b0b30136db26df958018ba1a32),(4,0x62221202,0xdb333d57a088c191942fa78121c0e6c1d0992796c2adb348da10227d73a),(4,0x66261606,0xc9f0f8169b569b7c4e9193bc045c350163be390f130821a3264306b3ef42)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g14ok : ∀ e ∈ c9g14, c9valid e = true := c9good c9g14
abbrev c9g15 : List ExplicitEntry := [(3576968,[(4,0x50201000,0x36052a5b14a009b35e8cd8080f90daa46001c2ffe10025ecf17e23520b62741a),(4,0x51211101,0xd8a64eec2b37ec864a50c1200761800b570805280136b0ff26c13c8be0b6253632925ea6),(4,0x52221202,0x30db00581f5587166d405280162bd8a9d9cdba557e40d99b6e50c0b018bcdc02bbea6),(4,0x55251505,0x3608317b01747304d8060dfb13a4c03fadf46601d5728028687d1836bd0d1aa)]),(3679368,[(4,0x60201000,0x2605d06e8132391cc18be86473e95a2791d37b633acdea04460bcdf6488e480735e836),(4,0x61211101,0x1015bb801c77c83cda2627f47a6db21257474c61f9b0e99e0060de61a9b6dcd91ae69f52),(4,0x62221202,0x10c097b7e62360983959f4a50609b6ed480d806209ee9869c30012b3b0c0d5b9b16),(4,0x66261606,0x6d85cc6ea007832599a2a61ecf9c2d021c17fd409cd418cff78005c9a226db0804601c82a)]),(3720328,[]),(3818632,[]),(3589256,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g15ok : ∀ e ∈ c9g15, c9valid e = true := c9good c9g15
abbrev c9g16 : List ExplicitEntry := [(3704456,[]),(3573384,[]),(3675784,[]),(3774088,[]),(3745416,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g16ok : ∀ e ∈ c9g16, c9valid e = true := c9good c9g16
abbrev c9g17 : List ExplicitEntry := [(3843720,[]),(3716744,[]),(3585672,[]),(3688072,[]),(3786376,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g17ok : ∀ e ∈ c9g17, c9valid e = true := c9good c9g17
abbrev c9g18 : List ExplicitEntry := [(3327624,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g18ok : ∀ e ∈ c9g18, c9valid e = true := c9good c9g18
set_option maxRecDepth 50000 in
def c9rows : List ExplicitEntry := ((((c9g0 ++ c9g1) ++ (c9g2 ++ c9g3)) ++ ((c9g4 ++ c9g5) ++ (c9g6 ++ (c9g7 ++ c9g8)))) ++ (((c9g9 ++ c9g10) ++ (c9g11 ++ (c9g12 ++ c9g13))) ++ ((c9g14 ++ c9g15) ++ (c9g16 ++ (c9g17 ++ c9g18)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 17)
    (selected : c9mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1)
    (hrange : 4540000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=8) (cut:=7) (depth:=2)
    (prefMode:=c9pref) (by decide) c9rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c9g0ok c9g1ok) (goodAppend c9g2ok c9g3ok)) (goodAppend (goodAppend c9g4ok c9g5ok) (goodAppend c9g6ok (goodAppend c9g7ok c9g8ok)))) (goodAppend (goodAppend (goodAppend c9g9ok c9g10ok) (goodAppend c9g11ok (goodAppend c9g12ok c9g13ok))) (goodAppend (goodAppend c9g14ok c9g15ok) (goodAppend c9g16ok (goodAppend c9g17ok c9g18ok))))) hp hl selected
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
def c10pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (4540000 ≤ (Nat.ofDigits 10 t)))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(3571712,[(4,0x580080950900,0x36017c90fa1b631df49e435cd806a2eabd536d53f218246d99b6093a49d3526d21f44ee874dfa),(4,0x955905980880,0xa06ebec00594e87736d80000c7bed9b6c96db4741c2c1ea721cc98000a67ec44024fb1800004903e89b6c13f8badc2d604607bb6),(4,0x985885585085,0x901f2f6d09a194091418000c1bd080207d846d813ae004d5a80a880d80bf6b80005add14cdb686db76),(4,0x907707507007,0x1b41332ed87e400bd9b8000181f8b9a0026a3bc9b25938024772bf186c8d80f47c00105360d9b6d8d8008f7f7a2),(4,0x957757557057,0xc129073169826eaef200986d73d814681ec86c536c001f8f63058af474db6d808600425e78a),(4,0x977777577077,0x12938017bbdbf36c02ffdffd111b001085f846c011f1d018ae6c01fde20ffbcc00003707e1f140c0c82b00083e7a1db6dba),(4,0x887787587087,0x2fde00131aff40c98c01fae4324a00f873f6c408003c0029feea0cc9e8ce5809f7e83048f401b018e8f5356)]),(3686400,[(4,0x900600400000,0x4a0020cffb046c01409f6d130049eba304015fbea0a9b601553c0000813d4dec5bb2b9746246dc188797402),(4,0x940640440040,0x11b60b062ed8f301acdf000139de0a60088a3dfbe8c00119b800014ffda1fe30c010ad25fe1ff38402cd80084057d88817210c86ae),(4,0x960660460060,0x8c0681d016c80431c3d3d36c002aa7fa6db63938f80021e3982625b770008c268220a1c029e596f973066d1b41c4246c364e),(4,0x880680480080,0x10503cf6c0d804220e40d207b46c00027ff3646000407e6cdb0005a9be0c030bfedbbe40001923d804002fa33c5e),(4,0x904604404004,0x6cfda4cca0d360747c43fc9019a3800b2b5005181d25f0000491fd261f64c00d8ee98b6006217e688c369a7d40cc30148fe1fce),(4,0x944644444044,0x545e015e74c110bc0b88cefeaaa11fe8c0028ad114da700a2ec7f10c474001814ff0245c8000a19f573067b0e85142f3000b5978a),(4,0x964664464064,0xdb60c0347e896830037f9b7dad868abd8002867f8f00ad7d7c50860061d77e04ddc800c52bc5e982),(4,0x884684484084,0x8ff804afe81234134c030001b80d4219b00ce3f00016a1e8651b11a89e000560d1e2906c00052fea6db6cd26ad000acfec8d8026af60e),(4,0x906606406006,0x4db3b6dfa612f768860056ab50d6213d180061f0ffb6c94758d15cdb00141d578184d6f6da2),(4,0x946646446046,0x419f07f9000071fe646dbb4d80c803eda8c1b00e017b666db62edb7ac8c8296663f4c2600a31a4a),(4,0x966666466066,0x26c1147b74114005a7700014c7a199b012d7c00580c1f46c0c39b506cf9b700c8ebd00d8016dbe0e601d4780005dbec951374300146cef8a),(4,0x886686486086,0x5ff3005e7c8606296f0032dc0004cfa81330004163c00007cde24002ad4f7ecc83caaf4836d800357df29b651f358002f935037c952ec000181f92),(4,0x707607407007,0xc2a06007bba36c6839e0ce6d18a0db3f8997d8b5b02524f74747d3a007c1b8000b5372063fb6d9a64becf3917f5cdf2),(4,0x747647447047,0x3002ed268f20800551b8000374f82621777060e480c369c59cd950db1c22a07a84b67fc00f17f76cdb6af37107a12c1d2c7d92),(4,0x767667467067,0x1b676f48d7e410db61c0007b8626d850a185fc88da26cc365a2a5b4550a06c6db2),(4,0x777677477077,0x6c1aacb9064088b21b34c6674c0084474226e9186c188c99b00042de62181213fa82a)]),(3325952,[(4,0x900500400000,0xc328d8fe000231e41844d9d5df43a6c0c2d3f7d9b60d1195d1c9303000e95ee5b4005dd67feb6c0120afff26d8043bbdba),(4,0x940540440040,0x3608dbe007eb60f7483005b3e507260015cbd1410363eaf2d11086c678f0bf7bca0001107db2482a6fba426c00dc27e4e),(4,0x950550450050,0x7098b6da22a0c07e6f9f84f07fcfb50136da1e9bf682901f0013fbd0621408ebc6001931a0326d905c47cc88c01befedca),(4,0x880580480080,0x3d368c000917d960274c740a6db158068ff0001b0fe93618b1da821b08459c7f14436024de63e1b209a58f0fa852),(4,0x904504404004,0x3093c346a28182fc0fec1d41022f99800163e8246c191801afffe50c00552cf14c36c00007f7c0e6b2b68002c676f46),(4,0x944544444044,0x11b08af80d874c65a6600124b611a86814907c000751a366db2fc75c006ed66c6b2380454d700002ccec3140008d3dd26d801bc7b076dc2),(4,0x954554454054,0x36c00089cf3303901e0001433f364dba2a8ef42246013395fa36db3635cf2190e47cc0000cab6815e6ca66b2da000002087f2),(4,0x884584484084,0x230135e3e8a76013530006bbe40e982864c00110f42a6c0bd0def99940000c93db2067fec00dfd69e4e6c1fbcc0024768ab20d3643cc7f5086),(4,0x905505405005,0x10d035361d90e8749b002fabe49344db000110ffd240236a3fe50606c6d80036dfca),(4,0x945545445045,0xdb6c00b7085e0b602bae6c1336f440eb77081a310c02dff001eadbf6cd80054dfca4c000789792d9a),(4,0x955555455055,0xc60cf004c2d2da18e327a0000612f34c096db000266f431b6ec40203f000c9b50730311f00054fdf4e6c00f3977f68a06c27fca1c852),(4,0x885585485085,0x281a18e00a2e3b0721293306c536c21aea68a30188fc00290ff6a9b640e8ab98a60011e4f17c8c2bc94e896c01247da2),(4,0x707507407007,0x581fe71e822833753c6000c491d0cd394c00ed7fd26d80033227f2db60c1e5ba63d0515a0007d09f0086db36),(4,0x747547447047,0x36cbc49433a8008658646e00023d5a205a61801e4983ed4d8a46098aefb6264d8ff8005b49f68401295e000d11d11d08baf800b4f629e),(4,0x757557457057,0x21b0000815e6d860aa527c3c810d19fbf10a81c000261bd594240d6250fc8328442a39ecd360007fbd461809973782),(4,0x777577477077,0x1a0141339b88601d09f7a8d4ee0085ba0998d1324ff7cf34dfac14a358001337414db6c092869940eb6c001337a2)]),(3573248,[(4,0x900500300000,0x18594f006db77d2c12c7ec1f278bd854d8109f341004ad736ad36c000aea7a3704cf7700050e2d4195206c871d85a440419e3a812),(4,0x930530330030,0x18374829fdf6cd91801424f78231da9cd2720c9b6c00006f7f460104fc01473e3e0e21b6daa3ce3281ea),(4,0x950550350050,0x8c16219e4303002abf6ed00792f606ca4c3fb028a0600695d08ba7f803ce6d86543600052ff6604a9a82a),(4,0x880580380080,0x18e6fe436861b66b9c5600021768af2028b3d0e10c0027ff14c315de0010d3908236c536017886c2b4001cc98000fef9aa),(4,0x903503303003,0x4201fb0c690e2d6bc053d0e7cda413936c000b51f4b68cb8fa2f3b4d801111aff9a611068e00028674a369a5198001d735076),(4,0x933533333033,0x9068268e1000136efe55069d6ea16b6c00303bcdd36dd0818077580bc510d5839d00003e1df0f30223180016af41a),(4,0x953553353053,0x200336ba841b000142dfc4c1931e4382006c0979a12b9d0da08c000055de0919801fe396c61b03587e9fea),(4,0x883583383083,0x865b0cf800cca3d006d80c26f76c8db182d6ed430c0ae78005cba8226db00c813426a0006dbd0d230002a2f911b0128c257b2),(4,0x905505305005,0x6c1591e0003f53fc086c9d00ed9e47c468a1dfc3405003b002ad087b26305bef746c012d98f46),(4,0x935535335035,0x4c067feb4b3604e4e8d92583071e4dd40c985c472db6c1de33ffecb6d8000100bc98503000086bf9182f4d60003e9d8f6),(4,0x955555355055,0x980004a4f848776007c3b12d20203f00470c00076dc8528000ede5e6cd812e3c0119cef99b0582da2f8328eb026cf2193426f53a812),(4,0x885585385085,0x402f21fd8100654bec136c0001dcf8ac963f9b8487f9b6ac8cf23b38000ac184069a0549166a126ca01658001214d806),(4,0x707507307007,0x450305f9ed0014363f7ede1003360454857c8869cdd246013af80023f7455b60c16f2d4313601176f6f49014851e1012),(4,0x737537337037,0x3092beb00002c7d788c00d42690c8d8005d1ea6c026fe7d307dba374a6c99198e1279e4300053dbd82),(4,0x757557357057,0x30423ae0008a19d026db0000457f9b360919b6000b33600db0ea0bd650526101aa918004a7d41db0531e82720166aa7d3609d149bcde),(4,0x777577377077,0xc1b80003f0f936f91fde000013ffba9b24c00e1d8408b6c004fff2d400c98e000779b1448757eb1d41de)]),(3585536,[(4,0x900500300000,0x100426bbe2a10fe9459a0a50600a57eed2f3e80013263d19b60c9ab79418b78662c300032d1a0314000027ff6828005c6f8000449a80a),(4,0x930530330030,0x1072f3003886e0a4a0ff7e61b400ccc0000133791e62f2e4324506001c19ed8db083fe8da34db736dea),(4,0x950550350050,0x103600071fea60251e68cd802dd1d1934174b0007dba6b11ff4000017c3c51d5f2000429fc9303fee8ccc21cfc0083f3f96),(4,0x880580380080,0x812f60d3bebbf8d893428e874d810acc8602004b65a73cc461cf000ce7fd4da1efdbe8266daadb6df2),(4,0x903503303003,0x314c8ea0d8a04767c00a16e94f118e4ef56a0895768c0051c7ba5060002777f86d394db666c012c7b56),(4,0x933533333033,0x3158f80204e6a8ebae43079b281254e9ce1985c4780159d64355879fa80003995fab26c88d8a),(4,0x953553353053,0x1b6dbc6820000cebf4cdb0c4f4e9e6d007f40300002d9c20b62f9e6cd7f855cddb6c0015e7de2378d18132b97c0db24a),(4,0x883583383083,0x184779fdaa2000dc9f402cc8246c1583fcd874d0551f3a1e286dd64142e68b62f6f801edd80004a3e107a),(4,0x905505305005,0x3640428d79a034daa79fa83003ebc07b9b6c5900008c7f04000dbded9400644c0007c9a712b3f006457606e),(4,0x935535335035,0x31257fd80007dbfca830e529dc1926d879a21d1a400d49f6dea4db6e5a9dc0fc4f5c0685a308dca),(4,0x955555355055,0x118d20dd086d8001d96fb446000295dfc6dbb44e7e800c21a78901042fba6183626c0626befd6),(4,0x885585385085,0x15054c02f00007d0e82300f37720d5f2e5d8600cb7a056db600107fdb2a1832e8474b361aa6b003391fa049b0013bbf7581758d182),(4,0x707507307007,0xc1b6f0a1801ad873ed363aafbd0fcc603121b21f2040d98d2be8c9267d199b6c1e),(4,0x737537337037,0xdb65fad1c000f73e82d1804e79a80a6db65c1f7cf373167b720f126d5b62d2e19000004fefe451bb001d46bb07307a1f011e118fe2),(4,0x757557357057,0x23001253e8202104ea12f340e0216ca06e1e4d82081ab4766dba20010e97ba6db78214b9f2),(4,0x777577377077,0x8391bb055b00256700009f5f2900185fc000cdc7d0378c86f9153f8000dabed16c00a85ff6201933b42127ae66e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(3687936,[(4,0x600400300000,0x110f300088bf5409a0e005fdd0936431fd987d2021b54d8b7bb70007eb6e8536dfaa1b706c02276fb26),(4,0x630430330030,0x188b5f0014a730361fa2e8fb44db6d90ed9e6d924800b15f9fb30dc16f8000ac1ff66c00f947db1bc32f639ea),(4,0x640440340040,0x79db32d400003ba5f8f6d035a32de8168129bdf666d93200092580001b67bbf9b00002d5fd4196f30001a77fe36c0a186de0e),(4,0x660460360060,0x13536d92002bb6be4db26a2f327980461e85100c1bdb600107bbe11180377b7b88da2),(4,0x603403303003,0x36d8db6d8a6d0740168ea016af800fd9d00d300aede0002e67b22360581703c140995dcde46c01607a42),(4,0x633433333033,0xc0f0be000cd13c08c00dd5ed9e60565800a5fa04d8039e5d1a9b6c000116ffc412337800269bef5a680a98ec01405abf0022cc4fb2),(4,0x643443343043,0x60c4e60019f7a0ccc3450b6cec000027b3f5b41e9e934f4c0c3fc02456d78b6c001bf9f34407218c207220845719ec62),(4,0x663463363063,0x1300e536000396686f3000751e498243fc00111cf3236d94802c0c80000cdffc348ed0014ab3f29b0a5dbc206e1273c00010b7ba),(4,0x604404304004,0x36001d5bf230c09ab906ed483009abc000637fda80e397001a70736086d3f344db266db000ec07dc8725c027fe60e),(4,0x634434334034,0x2360450475cbc003435d1130b215b18605281b00e10d9b400dc8f00002edf6646d0c1353d80027bfba),(4,0x644444344044,0x2008227b65b6d8340d3ed824588de001cb37004d8000893d16c0527a60001381c87a2800fb7db108886b51782012),(4,0x664464364064,0xc04bbf6828020c2cded934738ea0dc1a2a9f472c8db005325dfc6d83080275f035f7677f0704d19a),(4,0x606406306006,0x10c0e512e0000977a85869af3a4db1fdd7e4395801a9fc536c0c5be00411ffd34836a9b46094961e84420600b90fdba),(4,0x636436336036,0x24180000ee7d96c07babbf92601a7f00049ad09a16ba3e8c191b00856bdc940011cb3ec91868426ba000720d79a),(4,0x646446346046,0x10001003f86c1f78780027e3d1a88602261feeca0d8b400811fb83088ae868945e8c04f409a6937ae),(4,0x666466366066,0x6d801ebe1f2b2886b46a9b6d8000ce5ef087d64000c2fd59b6dea9967000b7f000124e50526cd24d3000ef1ba32d8c90dbf68e)]),(3786240,[(4,0x600400300000,0x183299a822c41e99bcf3049b6d08d07a55cf50c6500089ce9c208f60c0026437bf7e6c00915f830071afd92),(4,0x630430330030,0x36a1d918095399336c16c36adcdb26c16ffe2fedb6f5f1e8f80735d1f3b6d82),(4,0x640440340040,0xc0226be866200368a3c92004bbf0000a75e4a863c1a05800013fea04e20009e6fc1000138be8f8240e005e7d7f42302224d47b2),(4,0x660460360060,0x62345cc8c0cc9f00059b6ff26d8000cffc5822ef62d04f67ec186a1c001db0fdbe230007d3f646d8010b7b96),(4,0x603403303003,0x10015df80422513f5b00316ac00091e682c46000093ef476d800837e59821fbdb96d81553c00c831fb4c0c0cb2180cc0c023773e6),(4,0x633433333033,0x20340734640db83daa9b72b6a032ee86f4123f0e0021d7f066075cae4334db84fe72ba0c428d6),(4,0x643443343043,0x581e00038efd1b000addf54d80ddacff56db3a12eeec3a6dc9b0d80b00089fd0c98605675ee448bb0c1af74b456),(4,0x663463363063,0xbd1720dd4d80007f9fe2c3c5f2066c47b9dcc18a408d36000055af7a10c00011dfed4db064e5e),(4,0x604404304004,0x1886c380051cd159062287e02b781fe084370f9066a5ae003be3b1cca003b00fec44007ebce1d3011d31a8136c03bc6cf36),(4,0x634434334034,0xd814d570003749a0ac0039f6a0cc800aa27f29818208b0d817101351dd049b0012e41e0cd80bcaa3ec2000dd12f26),(4,0x644444344044,0x6c009665ee0e01b6cb8000227ed043c8d802e46f8a681b1bb95682cc82600fdb800021c1e4d1b00047c7e5f10041a4e966c02aee7aa),(4,0x664464364064,0x1b4cde2c0022bd68e60334bc00411d3116001e756e086c01f8957ed10804fe7e610690bb906dba21b000413f7032dd004816f45a),(4,0x606406306006,0x34010c909edc36cd5e7e8d4d828e1e80db25336f46a1f314db00050cfd34300088979a),(4,0x636436336036,0x1b4000308fe6a18ba1200d890e6c6d8a6d80037f3ec0d8c23ce0006cdb009853fd1b94d80082af82),(4,0x646446346046,0xa0a0da07803c790a621b00014f7cd36fd61270da026c5e07800a75cd0db04b8f0011c96ffb2f939b2360099bd8a),(4,0x666466366066,0x11902a8b983036008ab48012600b01fd89dbcd80101e9c9b00051eff710c0402d74121fecc19a)]),(3327488,[(4,0x500400300000,0xd8285fc005d51fcd6c81d1f89b86b302177dcb98780c78000407a344ca0001a1f2f43042de00176fde3f30c001a36fe11b001cd7f5e),(4,0x530430330030,0x3203680f436030cbec53023bf800afafff3d82c749dffa62703005a790cd21801637dabc8009da5fe526d807b839a2),(4,0x540440340040,0x4cf5bdb6000148d840a821b4c005577e8093600882c0005d5d086db8440027de866c1f119efe0980acdf000a5780003bcf96d801e397ba),(4,0x550450350050,0x236782c2390c9b3848c00b8da86b9b162335044dbd48c4d8447f736e98417c60003e6c20624d9a),(4,0x503403303003,0x6c004ace000089fe26db6d93cc0422799147ab00524348458086d606c006305ec993766000317f76),(4,0x533433333033,0x46006806ff236d9a9b0193bc000abdde8342e6012d477a39b001d37d9182203cf991b6d806c20cfc936dca),(4,0x543443343043,0x80327bc821b6000060de1c0ff36c0aa0f0f76601bcb4f485134014260419a00006acbed2860004fef4308cffc00148a9e6e),(4,0x553453353053,0x4c058260007b5a30f59d0c18a0081f20007b523e099574100e418c741a5d0008489e8ac02d54c000d97d059b6019e737b636c013878001ba7436),(4,0x504404304004,0x26dcb9b60919807dc8000087fdd16af801bb748640a606cbff36c539b21b70848c00943960318114ae0079a39026),(4,0x534434334034,0x4065bb0dc46db879300074df468d800304ef94d880ff580016f56d02b14ead878981433b1c2340750a61012),(4,0x544444344044,0x6c0808700048369afc8006937dff481026350266dda9b005b660002edf4688d9bcdb6c120d74b9cd9a),(4,0x554454354054,0x6d85151fbf830d804b7a5e2e4d1601a86b011000471fe5e50600b49de0d8954678000a86bc94d826af2e1053cb599c822),(4,0x505405305005,0x617ae3000b27f4094003e73d8221b024027e42c2bbf803eaaba05360620e7fc9006b87a3c4c02925c0002f3d044083fd0db2),(4,0x535435335035,0xdb68b4df26db058007991a83a50008a1bfec47ea6d8e4bfaf50e530009f3dfc2),(4,0x545445345045,0x6e60d423cea18edb6345de2ae8b48d9fa0000db3d4db604d58ee8649b936d41249ea9a8423ddd0002076bfacb0000438f96),(4,0x555455355055,0xc3334b470000b15a810a1d7a109300923d43d6d8002987f220070dfdb966e4d8600002d9f34db6001787db836004c9efc6)]),(3735680,[(4,0x900600200000,0x13061f4d8562164b21da6db1cf3dc0019edd126d80006a2ffd36dbb36000babcd1011f68dfb0a0c01817fba6),(4,0x920620220020,0xdb619c8ee103d7980351de0024d04f04e28bb1e1459cdc005e1e8948f9d0001307f5520d80013dfe0a67d5eb000bd2e43960025c78a),(4,0x960660260060,0x26c00032278143ee009538530421fb2661bb30629f3f0794c00ff74394c588cc00817e9aa011a959832),(4,0x880680280080,0x2205c03b118000f7bcc10c0421eafaa8492e6c4a02891e002b97da980a139b236280ef0003b0e0496320003e1fc36c07d3b8001ac3ec22),(4,0x902602202002,0x6c489713a96026db470917660c0a855bfb1e9be6cd4c043e5f7c3487b0060dd691ecee8d1e0000a21c8088d8ac80a4d856),(4,0x922622222022,0x3f4e8f82183d9585c4e61b0000f81781d0180000917c9209d717b4300d26ef84d80fd03fec46c037bd606ee),(4,0x962662262062,0x9b65358969ea6c007bff34c4fb3cf000054df8bd300004877bb38f422ced05b635d5e0026db0000281d8966c60bf801f73d3c620b61d70001843a12),(4,0x882682282082,0x1007790cf6818b38023fd41f22833272da571b6d800653fe094480baa7f503304ee98002e4d847c8d8186db248516f2a),(4,0x906606206006,0x10536001158fec46cdfd6f3eb5436081da238d26e185f0f6001f97f2f302d5d1e3306087fc005ddfb2),(4,0x926626226026,0x130000d08f230107fc0000dbfd9236dba2d97b01e92fd83b18001dad7b360558bdbf526008df3efb0f9f21b6daa),(4,0x966666266066,0x6db13b4af32a2b61aa208139e0f824360043f98026db636da07e67400134580004cfe4886042ce51805082217c2),(4,0x886686286086,0x1277368a0060dedc26c011d78001051c6219340010047f992000bf5ee8c0060937c24000c5b80001fef8307d3801d575a),(4,0x707607207007,0x11b01424e00020ce30860004685f04da24d8e43011b0000839faa12a6d0337b0a71f6f950dd8c69d08e20b1ed3000293e06),(4,0x727627227027,0xc007b5f80007ab6c336a0327ebe8f136427657300062a0cc20db14a85b9136c002e37f6adfc86e1d0b5ed8006cdceb6ade4dc000a70f32),(4,0x767667267067,0x1005f3ed4846742cf3982261034fa1ba18004623f24db649800270cf34761c1cfa7b3db274c086f947a2),(4,0x777677277077,0xc02cff207ddd87ac21801a157c813afb6086006e697c0000455ea205c75801dbdd11e6dba4c0034ef7efe)]),(3833984,[(4,0x600500200000,0x6c06c9dedf86daa6c57b43f140a360001293c5160aec0000abef9184a639fa46d82e41bca46db60002a7fe2),(4,0x620520220020,0x81804b52fe4a13cc0001d5f92a1b6d846000342f64449d0166700013e8f35176b7000eab8cc081361fa),(4,0x650550250050,0x307a57a8374bb360269f8000a2f417e69f3bd800007e67b1b601a7e36f04c0b7cf72db000394bdd87027d00002557d11803895f9a),(4,0x660560260060,0x14d3d0004ebed040b56980147c3414db01e257b136c16aeebd6a60b2cf9afd2003047b24da01c2c31a30a0dd2),(4,0x602502202002,0x30ec670017fce25a54b700149f2a6c2fd368d53600043f7fa6c0005edffc7583e94300b47a287c1b056c1b00017a0e06),(4,0x622522222022,0x6db8675ce8c04761f4370607ec2aa1293ecc8368c4300e6be0005183eda1b006c470001acce3698da1df8000ae5f7246c0005a7fda),(4,0x652552252052,0x906ecc0c57db6e523004d5e000165749b000186bff4c191f800d64fd0d6069b30ed7dbbd019b284bcdf2),(4,0x662562262062,0x61f336dea479fa236d8153e40be963fc77436211b04487f800052372a46c0076dce6c00b2bd82),(4,0x605505205005,0x346a39c6006529f40a47cf6003f6ff2711837ef5e430038ff6ccdb0006c5e228e61037af3610bd7ea1aa13de400406c07c2),(4,0x625525225025,0x3010e3d893629b00c56fbe86a02039133077300fc8d8b286d8a9b94723e200f50f000189be2a1857313c84a),(4,0x655555255055,0x1b104f3f0002ab7d870c1b6d518d7799360084f4a1e41ec000107fff5260000245fe581807ed1f8c370e8002a07b96),(4,0x665565265065,0x60b9ffb6f421b679351458af9510db2b2556ba3136c15bbf688ca0f5e430e4d8f9c2e4000033fde2e),(4,0x606506206006,0x3097b0000b677c88d93360163637914101c8de72bcc8dab4005c2c0fe9b6f50fa7c001d0af6ab6018392f46),(4,0x626526226026,0xa000a13a0c340f90c9217cce013d8e0000827c404000045dee1c5c4b011a8e7363265380019071336d80009abe8ba2b8017271a),(4,0x656556256056,0x4d01c201c8a0fcf99a10001dcffb3093a746294b7e60057006f1760001683f87986006d1d8558af2bcd82),(4,0x666566266066,0x1833f29edcbf6c076d927e5c8db1126b00fc73b6200248ff6c605d63643c4d418dca3f49b6db16)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(3678336,[(4,0x900600200000,0x5a4e43626db64d8035ce2f130cf0b000c3fbd90018477a6db78b6691174d3623154fdb6ae),(4,0x920620220020,0x460643244100cc2fe0720028bb1f243ea66003dbb303458205b9dba0a8d92e72e001a30fad1a7684c816ba9800d98712),(4,0x960660260060,0x13f26d1368a65f60d800146a3c52001ae17da24f4340750007967b7933838076bfb94db00e23b6c0a),(4,0x880680280080,0x27fe800016bbd0db2274a970a2308881273b5030af3a3f4d878894e920040e8e00005fbfef10c0bc213420400016ff92),(4,0x902602202002,0x405604f64306c03fbea4c05a63dc25d000885f744e3e870940035df00006bcf9a081c831e29cf8f2128333dbd80002296c22),(4,0x922622222022,0x1b1f69e30001a2ad8076dca9871d3b4658015156000040fe29b6de28d890f0f7b6e9820cc8000480df8a792d1fa),(4,0x962662262062,0x64167ef5d296000c41d00941899164b59fe254068a0e8223002edf000047fe2c8a18000663fa58880fe67426),(4,0x882682282082,0x6edeb36c15719cdd0837db7c10d800062fe0a20896b99a094317945c86cd9b6c00087d7c26c11c345a62),(4,0x906606206006,0x26c0c048d7e046db37cdb03648cb3d9db60002b1ff1860c00092fe294278058b160000bddd04c4310c18e13acef5046),(4,0x926626226026,0x1f8d800bf57df010c009c4dec9b4714145a364b6c54d8009ba1ec6cbc467bd8b690600006ac7b3625fbc0016b780000feff1e),(4,0x966666266066,0xc1817c0022f7988dd26da8802dd593e936c00c6c7a1b6055f36f4136d801773de9b22f949f62),(4,0x886686286086,0x84265c78004cda29980000434f048621be85b6c0007343edf186db66c508600fbb800087f81f086c000b807b2359fa182),(4,0x707607207007,0xdb0000afe799845418009677126216038d6929800509e2c43f737e4db274da01e22b7a19b042a40f0a),(4,0x727627227027,0x1b603134bd4d852f6c362cc49dfcf96db6f9cc01a07e53013ede000605d11c46823039ba),(4,0x767667267067,0x184631e00153df21b600b1fb5cc86c3cdcd800e3b80005c4f54db91836c21731f333007dbec8d814d31f43c6),(4,0x777677277077,0xda7c1367ed92d3538f9136cf55dc0067fb4a1002888fb779b6f8c7281d023433068f4c46a7580039d4f6b21e801f381800098f981a)]),(3817600,[(4,0x600400200000,0x1001aefb374180bcf5b818801045772860562de35b6c006f19801a43b700176fa5941825b9b61ba436dd2),(4,0x620420220020,0x8ec601565c6ca01cbee7aa6168d190db0c1815053f749b68cdcfe873888d31ad1d6cd0ceda60053d372adb0008567b2),(4,0x640440240040,0x1b60032df646d8001c09e09b05ffbc26d85ddd3000366da72e81803bf53fa880000953d9228689400e0e7eb7e),(4,0x660460260060,0xb1fa00057d7dfbea08f803ac81e6d436d8c60c03fdc0000878f24c316ad3cc056c6009a6c9d80d5b4a6),(4,0x602402202002,0x9b0100388c7f04531d8034a5ac0fcd800c83d8a11ffb6d9b63f98c01923752201ff8c000c93624f3596fb062e),(4,0x622422222022,0x23723341d0c0111713f6cc226a34011a1e6d2c00010538934ee2034053000b9adc66d902f71d098871e001357b011822ffe3fc6),(4,0x642442242042,0x1208e4c41d1ab6d800557cff5f369b12600078bf8a42f8960095ce280c500681ee25360647ddc618360009d7c1e),(4,0x662462262062,0x4c35b27d46dca6c0f3d35df46c50eedfdc9280eca180002f2fbf46c06dcadb72d4d1f2),(4,0x604404204004,0x101f75800672d8036c004c79fa98125fc002ca53c8db6e1c479ee06c9959ee7bba5f200071df6365692f396),(4,0x624424224024,0x6012d6751a6f5e6065bede2abee6e536d0d80b0045f27d0cbce000822bd58661dc0001d3faa),(4,0x644444244044,0x61801d99ff446c001067aa602333cc6d99fb63dd4e4c2500bcd974be6c9243f6d1a1fe000464ff9a),(4,0x664464264064,0x3032df003c148791b600010a5eaa6db0000342f44e6053bebe04980107c0fc046f1ec50d5e00a50d7f118000149f8be),(4,0x606406206006,0x1b001757b236c00b9f1f76e1de68db2690010a2dd2fc6da300635e4355b6004e85fcf8e7cd1b100ba3002a8c2056),(4,0x626426226026,0xa0d8900d8bcdb748119760023dd9859986f9cc0e39cc31cc2ff3e00092bb0e19360000517fe90d82cfdae00004459842),(4,0x646446246046,0x402d9e66e935c020a697926d8006cc93c168002193fb48d83a133f8c46002c57e282921e001da7ed84afc037bd1c2),(4,0x666466266066,0xdb600029aef85826147123b9b983b4d6e0085367f934d8000e27eeb6000d44f14db0039afbe6802147dc2)]),(3588224,[(4,0x500400200000,0x4302bbdec8d9ca7d8005fbccd18360000531f068c01846c5a618f9f30e584d27edda46db07a335730636db000169fa3e),(4,0x520420220020,0xc05d89f3842c476c0318d1d0b600bf07fcd301ebdf664c330658000c2f41791b76802bb7306),(4,0x540440240040,0x36000153de8613cde8669b60b7918001577a08db6e930b70f0008db80003f5f4308fe60042ce14706d8b02bdd71a),(4,0x550450250050,0x8e06653d70bb052dfa1d918017d6fd4c14a7b64c80f367cde0cc7107ec00030fb89e62cff900019bcf536c931943e16),(4,0x502402202002,0x618003653f49813c15a124cd90c0003b9f34da0eee3800091f7527224bdcc4dc989e746c9900088e7a90a0ae1cd279832),(4,0x522422222022,0x4d831f923a4db60215adecf886004fec00046dec589e9f3943abb81b6d9a620ceb00048ee236dc2),(4,0x542442242042,0x1a077c0780692980354f9926dd09ddf688315e6c9a0003a20c0001cfbb9cd82e4cfa18398003ece90e),(4,0x552452252052,0x6d8003993ddb6a00e3791c69a338273800d2e9d4b6009a46f37cd84b7427118b9afdbf4c1030369b2),(4,0x504404204004,0xc10b6f000442f0981d878000882f3480944fed4a1b9686e9fc00c6f1e4b600284fe798322360005d5c8b6026058001ae6c3a),(4,0x524424224024,0x150f2acc00a57730a441cd01370c4d800039f7b1301b655cd16d8007a9f706db66a8600e9b773261a6ef8001afbd4e),(4,0x544444244044,0x11b36618014a53c90a0007f4df42182ef47a9b000445f230601c818001043b191802011de6cb3f400c0de00049c6c42),(4,0x554454254054,0x11bf31b24b9fa6db3a605ed116da25f778b8dda0ce97770002f00fd59b6daa62ebc39124072f49762),(4,0x505405205005,0x300124bdc2462889fe50296087f58a0c00213f34c0623e001f77ff36c002b1cf17f370d5016f79a0039d4fb76),(4,0x525425225025,0x2083fe0057de0000a39c4a00098bfe893789804862f6ef91d1b0db53263c303e8001851f24d8607ea4e07e),(4,0x545445245045,0x260013c7000042cfd7449b09bb880537e536da39b6d818184b081df26d8a8c4306),(4,0x555455255055,0xc00a8fe222648850001600bfe4905ec0025a878311b6a81b59a8337c40f46f0000251f233754e0027d71a)]),(3671168,[(4,0x900600200000,0x782e10000154ef243d837064c30ae62e000d811a83a4344c183906c5a3069060b6008d0dbc94db70b003383f2e),(4,0x920620220020,0x98086db24d80f030ef9183cef0138407cd10c01e17d1ca6c002ba6f826db6c900e8fcdea),(4,0x960660260060,0xdd01a3f9fd1cb4014307e44c5213800e70c817cdbd805c9cdda3564c01885c646018f095ece6c0868dd83601890f9006),(4,0x880680280080,0x6d80184e2f15878a06eae1205c2ac001c27a4b8c11ecab477004d80039bf04d814a5361046002c07f46),(4,0x902602202002,0x6d80001083c960c7e55de82ab060270f009fdd3da1408c9f801ce1d29821cf0015cf60140188fe000b5eff36405fdf0005ac3f86301f5b4c005217752),(4,0x922622222022,0x190001e5390469bb98037f1c0008e1d16b06c0f6d8261b71ec24a107c023a6bf5320d5f0c003ca72a600482fd92),(4,0x962662262062,0x41a877db01030b9d9b0000f17404da2afcc003b53a8739e2f200692041e2918024ef78a8006ec3db84db7cd8270ec0028c712),(4,0x882682282082,0x4c00801c0003a7f430faedd83d4460056f3feb1783b9cb1836c0c24b4e62960e8c1300004f5e26c176f2192),(4,0x906606206006,0x13000ffbecd100d373ef438ab460014f7fe88e2ec18004097fc7401937b65b630d4cfc88800215fc087275070e),(4,0x926626226026,0x6c1043ff9e6326d004277b000092be0a70292de743340db6fd9b600253c7e4db46bf5e000891f4f48c00378bdead43e6),(4,0x966666266066,0xe81e32fc004812ea3604de37efd271ec047df306a6a1ba60202360005ffbde9800e09fccc430200041b1fea),(4,0x886686286086,0x303251d3cdb6d9222e0017d5ec89b24db102ee7d293023d73b4e3b8eafaf7a4007a5f8000539ec5a),(4,0x707607207007,0x501484700116fb0a920cd870f9b0002eafa6033c74324805e68d3d303f5cc990051c176ac2821b0003f4722),(4,0x727627227027,0x180a186001ab7375b6dd3fcd8c23cf7919c7c627344d8035a0c0000eaff4436da336c0332fe7ea506008b86000409b486),(4,0x767667267067,0x8021f8e336d956ebf7454da2dd6c001e4b300360329fe000568fc6e5f0d1819dbcec3042790dbbe6c000d77dc400918c00113ec1a),(4,0x777677277077,0x6d882bf5e00005d1c49060759d9df684336c04d5fb54d089c8f9850400177dde8d074268d8136d82)]),(3581056,[(4,0x900500200000,0x1e0aa98ba0528307be3bee04c8db4201e6dcc19b6000bcfcc48b9801f4f20cda87401412469039b680374335036),(4,0x920520220020,0x740b0869d0b6d9336db233edf9928c0df7d9b361cf26003cd1cab60f63afb666c9552c70286015debd8a),(4,0x950550250050,0x118004aac0000d77c181b83f6c0009887e49b6e5a092db00222e866936290e3500016b7ea4696436cc0201fd92),(4,0x880580280080,0x8234f081b630e04d3cd660ae4735c0088e7f1b0024ef669001937b350d801ae33fe2407f6c000ccbc1600123bd8a),(4,0x902502202002,0x2403c3774808081b6c58860dbee63e4edb0121a580005d8f2a6ccbb4f000341ec34c196bc0056843e6ce8000690dec731f4c19682e),(4,0x922522222022,0x8244a33be64029aa7dfb4628669c71b3b08d8927077ec5360009fde4b2c9eb60000a07f936d5ec03fbfb76),(4,0x952552252052,0x103320da06eb60470799321d2e41b9ba0b55504c201791240a34fc00044ff494181ee4c001835a2821fe7ae),(4,0x882582282082,0x61b520058af7ab0f5390000daf3fe5b40274343631308a47324d80000c93c510002af3fa18031b7702),(4,0x905505205005,0x180e4fc0001b05e84c000e6bee9b6dc1b6daa63271fedfb9471a300038ddf6d20c001ab1ec6d92),(4,0x925525225025,0x21b47713c000101f90860164a3f74a600b84e78086019c7db14d8092ea87f3edb6c51e33ba3bc800f6bfb9b0e98e00221e7ee),(4,0x955555255055,0x5202f1e3e6c30007b0b00004cdf348d827e69f66236c53167400f6e200041cf8336c105ee0012d5d1ca6f9000593efaa),(4,0x885585285085,0x30c0ef3836d9a10c00085bc1200231e86291b2a5d9e436e800f4ddea4e32f72c00190864372027e7a1e),(4,0x707507207007,0x980020ce00005fbeea000e4b5e29916af80003a7fc54002b07ba791802765fdcc8893e0d000244f1f210c1c91f9812),(4,0x727527227027,0x805093000b29c260b1bac001b4c661a9b6e9cdb36d06db6e7412efcf000374fef4c0425e00122be099004aee30000993e56),(4,0x757557257057,0x800050bf8edbd4194fb000e5dec93600ac2fcf44c0860f7e621183f72a281af02d3c6bc5db00a85ec000135bcde),(4,0x777577277077,0xca67fe836c004b8f00003e9fa2306e411bd66c04b08bfe6c94ac77b833e50008912fc50d82)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(3753088,[(4,0x600400200000,0x503020358dd0c4c1127f7ecdb000388bdcc5033446f8c178ef00095ab95f10c0da78c000513fb88228c3c000584faa),(4,0x620420220020,0x8000aedef9048b3c00145f3556273efc460a2b3064941b351095d871b74f98800031e2f668319b254f32),(4,0x640440240040,0x6d874cf3a3666c003723cdca001f2b5072db390cfbe34c580db0db9b6dbb7cc83cda91c815a04a395e),(4,0x660460260060,0x3f5ed800586fb636c00b202fa66e62cba21f6014053aefb24c3246d866b6d89489b3840cff3013af1185e130018839ea),(4,0x602402202002,0x6c19507a4b46cd100105d97d1b6e136db6610db76cd80785c00168f61d48366e),(4,0x622422222022,0x36c32ccad19ac1c147000058679399f721ba360002fffd56db0002043d8d81cdd0f60c8cbfe3ac000209e829b70e),(4,0x642442242042,0x62cf1d189401be700288ec5624be2cc34d8e170a3a526da08f5ebd8a002e67a20d82b93e00088ad29e),(4,0x662462262062,0x9b166001083c5308c7d89190fd4e0001fdb7a2db666c01a0fb6480dba69e27a),(4,0x604404204004,0xc293f45061b1ee835811c02da70001e4b853418013ef27dcdb6c0453ffbe5088390db980dff800560d0536170cd4fe0da8001110078a),(4,0x624424224024,0x195bcc0fcdb009e6f9034662c35060000317f011b6ecc033c6000f17a30a012a43db279b0002a7ef5360e7ee21e0e),(4,0x644444244044,0x4370235980284e6e9806467c4236000074df47252605adcd56322ba1aa200041be0001403fe30be1e000d3d800010b782),(4,0x664464264064,0xc58ef00226e60f046d924600527efcf55ed700097eeb70802ba477fa2d8072d98000b6d6c2b360051763e44051cf0004b73fa2),(4,0x606406206006,0x31617e0003f23cdcd800247bf866db01000f7df8ff40033df60e1cc2968e002702d08da018b7a6e109b6000d6af9513368d8f800038771a),(4,0x626426226026,0x13001727bc60673237f8f9b01a77436db866016fe8c4c0e3bc000022af05b6007d2f7f3e80460600115fa3a),(4,0x646446246046,0x3036fd1d3680c6f86d74324c36c4d8026dd800041bcca6d9306d861dcf1eb4c1553db754f78b0336),(4,0x666466266066,0x5069064315e35d8714102b0000630f7045a68e980fb79f1b0020f24f74db6fc7f6db0013567ea)]),(3851392,[]),(3737216,[(4,0x600300200000,0x86d80006773c09b76649bd1b3350235b46610cc11efc2602b2fde2230f53e7d8d6607cc0028e9f36),(4,0x620320220020,0x18463e01ab83da28db6f59b0133bc7f8e600040fec988d56743590d14860c00923d1e9007ef3de9b1e267eee026),(4,0x630330230030,0xdb0001fb7a87a7f00c76e0001999ce8c005ebd9fe6200007a5793cd81459e00361e9f6582d270026d3a199a0db2d8001127c2),(4,0x660360260060,0xdb6cd7f1e3e136a3de200a8617c0c37a82e5e80010e4fd1b60019652f24081824666c00c0809330bf5a),(4,0x602302202002,0x2319d76fe53066feec66db65486ca0ef368b158600023df4b482c386001b0f85db61c66bc000f8d395e600fa7de9360001172f16),(4,0x622322222022,0x10538b7b75b6db14a0c01027b04d80069ffdd341db82cc00d802dbfb76881bfa700072bffe0443ec612972732),(4,0x632332232032,0x220001f8780005dcf0201eb7609280021737e9b00b5e78000248f039b6126f9d1a88c00099be136c01afa3d0c2ea9361ea),(4,0x662362262062,0x22496b001ba2eb16a3b00008a3f772800c3f7436c509502ec4db0001872f73042da830734dc80cc314fda),(4,0x603303203003,0x927460116fc83b2c0f02205e24600f45b464cca7dc6000d0bd844db6c0003b47eb08ab50600a879f83cc81a417c004fedf691800dc0f8a),(4,0x623323223023,0x36000961fe270bbe1cf03237068724e075064c000b4bf564004d8bfe36d930b5e000b03eb7b406845ec0000ba3d9b6d89e2279c2e),(4,0x633333233033,0x8016afc26db47cdb021e47af8236002a612fb706a3edb19418a6c0013f9e210c0019007f2),(4,0x663363263063,0x33027759d8750c7316f3373600afabfeb1ec8600493d02899f46d81a4449c49ad7c0050ff68e6c55fdfc0004113600d814b7bd0e),(4,0x606306206006,0x4c0f96bbd66c1773a1d398429f6002147bb38491185cce6d8000384fa528172923bd487462f8000f6bb9b601fb3000737c842),(4,0x626326226026,0x1815b6d418a6df330174ed8076d00c7f478906644e05002eb6f766db60caa0f6c9e),(4,0x636336236036,0xa04293002617438a61ec0049d5afca6cc1adb0110e21f0886dd4092c7a12a8e600cdc0bc8868dc47b6ee),(4,0x666366266066,0x6c206db0001faf413000a9abfba46010b753e16dbc7cd80f0e9a7b8c578003247f263c29c00b99e036d80aa974fba)]),(3835520,[]),(3679872,[(4,0x600300200000,0x36c001d9578a1105f60c136d4c327d02c0010bba5307bcf7b3326b36c0e16f3a09844ac600095395e),(4,0x620320220020,0x44e8515cc98c00044d7e6d1801133c000114bc5b7141eaec305e7f0077084fea21b9b12110cfc85000382792),(4,0x630330230030,0x6c00018a7f2b0ab718001e7f3a0b57dbc5862b900038c65fe9b001517fb261489e002e6fd1cc92079800b1e3d4c30a9965dfda),(4,0x660360260060,0x21800289fe26c01cce37bb5836d4db60556390dd4d8004d97c946c00028afa4db6dbb661b08c179a02),(4,0x602302202002,0x2608a4e8d88300b91bd08cde05997f0000a46e96d9d003a226c06d5ef62b65053190e130aa57000e970000356d805b01a27000e1399a),(4,0x622322222022,0x9137800301fd98449a3963000bd5ec4b21fde0026ae6ae6058c1800106f7b0002573f69b6d4d9840b73a),(4,0x632332232032,0x4c07b3b9f99b60001087e4c80de778000dfdc4b09c0c008dbcd9250696f0d8006c2bcc6c086c1b7f1240e600590ff5621ba),(4,0x662362262062,0xe405df930e536ed2aed18014a4fb988df3003263a22981c38a09c000445cc1b600e5e7bb43eefb00003ecfb9e5e74f00085f75a),(4,0x603303203003,0x2860569b4fdd6db4793286c00167fc1cd93c8d8fe5dfa1b65b6c9cb24fcc46dca),(4,0x623323223023,0x11b0028f7800038ef8336c000a4f0000251f54d80575fbc6d8017ccf824c000254f5260000fe9e2a1048b5000004ebee1b7e400185fdaa),(4,0x633333233033,0x20027bdc00037ef84c37df0013f703f31d70b90702370a6012e1bf818020de14db00026c6fc318356),(4,0x663363263063,0x36db6262197e00853df4726023747afa4d031241c0000681f14db079b60000810f64c046df60000329f15b44fe),(4,0x606306206006,0x2800173a5fa30a757800207e5660527ed8a0d802813800097ee254041bf800717d8c76d80428d1198e7768db9b01eef800254c86ce),(4,0x626326226026,0x400d86bfdda81034dc0013573ad06f4c03fbe000911f66e6c372f79d0a02f4dde93ad601271c6d1b252),(4,0x636336236036,0x100601e1e26c98984fde04a2fe5f330e963002291a1b36c026af83e5258da0012780fc5c4e1a37246c014d3c00068ff52),(4,0x666366266066,0x136d48bb60247743b454960234f9b1850478006d5e879b6c1000c57db47cd802f8d1f70f939b56)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(3778176,[(4,0x600300200000,0x409c628de20192efc0006b26100221b6db4620360007377d54639c37b709181086468ef9180c38580004b190e12886),(4,0x620320220020,0x1ec9d073a081036ae6c26c28b5e290603565bdb608c00041cfd0db607648ddcf9b6d8881976c016e9e76),(4,0x630330230030,0x1a5177cec385b601c6e4be1f34c8c364b462ce18b2bfdc04aad1b17c4303c23becc2d3032a76000487752),(4,0x660360260060,0x61b450c388f80134fd0e9b00389f0000fd9f408c7a1c250c00e95ff6a04d5b5070f300deae8e6db61211bb77a),(4,0x602302202002,0xd806317c846c8210f8003655f02351e802a13c8357a063f83f81306d9e000a2fe5201fa10cf6c8c10c0a83ef281f28603237d92),(4,0x622322222022,0x98033ef84c7f527808c01645fb94c287f3a4ee798006017fc136de390002047efd10d805b307bb6c576d6f72a),(4,0x632332232032,0x4d8d0cbdad00dc0da656000168f434db00e087fea881436a7af8a6d9b4733330f11832fafc86c880071df00002f0f90227f6d82),(4,0x662362262062,0x361184f6f48c1ec06000e84e14daed66d18394073001f3e9a8a000fae70b140000e8bdf0989a578004fee3686209ddd81a),(4,0x603303203003,0x6db786c0034a1f07f26d86bfa75ee36c001e43bd1982f08fb83abe860028c7f366db22d0366f008600352e5e4e),(4,0x623323223023,0x500727ec0001db7c861b0698000655e26db6d5e10db184c7f00fa07d1ce6d8029ed8fb24f5730010ccf82),(4,0x633333233033,0x36de341caf9e000492be2e40509a3624ac8c9103d8365800b8dfac9bb3698a),(4,0x663363263063,0x6db0000c1c789b26ee79000006cde0859fe60000413f63029be00203e841f8ca06c00abfa3ee23001117ba4404dcfa0000129bed9b35cc8493f2b476a),(4,0x606306206006,0x5689900003001ee640d1c46df0860fe7e30000332e7500af1cf846d58d72700350c000445d0f621988454db30a6),(4,0x626326226026,0x13140538003adec21374a6db27321186c347e460051cf6e88008799f54db60244be3fe490000307dece),(4,0x636336236036,0x883e014744360001043d536c803c0d9d0c061b628400339379bec7623a1fa6db678fbdf6846da2caa1874a),(4,0x666366266066,0x36db1419846eb771d052330db5800326789ed810aa300024fb953006668f87681b0033335f8837ed198b6798000128faa)]),(3749504,[(4,0x600300200000,0xdab383ba00bf2b8d161ad1bb36d8000501bd9cc4352f686c00d283f69b2016fa0f608d80cbe60002f3eb6),(4,0x620320220020,0x4c02a6600062fd04626f5adc2cdb60d1821717d9336db911bf4648c0456e80000341fc64101f9800461e56),(4,0x630330230030,0x8c015680fb36003d37b979b006bd97b361b671bd66ea08c40545e24a5ed18023aef448d8002939fd020c0878526ea6),(4,0x660360260060,0x462276eb00005f3d0d0dbb66db21e9f400fd7f2318506d8cc5d884b49e600a5cafe4a6c000098fc9a01fed1a2),(4,0x602302202002,0xc00f6ec000452d825b6db76a1941b9d0b499bd3110d876d0ac000204b8d9889e9e0012a7ec1136e8c3224f0003bd8f8a),(4,0x622322222022,0x595ec5ef937a04e8071baf00014bdd2a41b804b31b42191e4001855edd5022946e20b67db62e6c23aaf4324c2b18b68192),(4,0x632332232032,0x1004fc9600017ebb14600104fe5cc4a90c003daf3c58ca66e0ddcd810d41ec11b0607712a62deb63d0c124b9da),(4,0x662362262062,0x1b743254be7cc2dfe861806f472a4c00626e00009abc4c419fe709b6000a2bd08db6ed044fedd9433416aaf32),(4,0x603303203003,0x4014c1ba04cbdb3ef79a1a49fc005eb7d08b48173f41ce9b68618c7eba1ca2832e028c7719059cdf0005d20f16),(4,0x623323223023,0x6c00107fd89b6da5d26fad2536c14fffc0006e0e6046dba4805df7e000167fac2e4ca068e602abfda2d83331e6c1a),(4,0x633333233033,0x1b81c60c76056d846d4780007bdf2267425ec0169926e480b27981d2430001ce3cdf306cf8f6c92f3e0008f96fa6),(4,0x663363263063,0x91da6c5c430c151deb74a609baf000939d256c1f3be86e5d360bbc21d4db6e932de56829615ec01ce71fb6),(4,0x606306206006,0xc7a075070b260df7e88db6301df1d4018801b8380063f709b0013b3d826db68f6407d0ddec12),(4,0x626326226026,0x60dbff01e2279fd1410810a70a6c109566026db66ccc30000240f460918fd86e9f3601483be111837e5300047fba02),(4,0x636336236036,0x5b3ba0002377832360fcbcf6ad803eee000b93d0909e4000f8b3e2cdb07b85e000368ea0cfa6e19846ec01ae74bb0038be0002e67f2),(4,0x666366266066,0x5e7cdfb60efab474c46c5b6089fd82b00495f000de5ec4d82b5c3b57997b18008c1e3486dc2)]),(3847808,[]),(3819136,[]),(3589760,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(3670024,[(4,0x900600100000,0x483493ed9da870a00efb4c3c5f2527a0000c57cccd6457d80016acfc19b0010a7f73419c407b68b91501233780010ff9b6d858469f12),(4,0x910610110010,0xc138f464d801907b1661b02997c000e5af82c0012a643e608002d3c5f95b0066b1f0480a821e6024c022aabdda),(4,0x960660160060,0x4d0225439bc36094d7c000807e9443690af0f385b001b6abd59b601c7a1f99b6c257755904fcdba68602338b7da),(4,0x880680180080,0x30d6bc00c09cc0c218ac5413802383d49c051763caca00b2af6189b6f9836ce00ffc65e4469096),(4,0x901601101001,0x236e8c1f0f74c501c3bb0a141be44008a75f3183601037f0b11a9809ead0de),(4,0x911611111011,0x32360fdb200277c7f579403998f42050ff00324f749319534b72a0407e0046219eccda800be7a68e6db228ff7a22),(4,0x961661161061,0x14819f6ec1b3f600f98e8c5363523c190c1900673fc0b64646e3f9add2017099f980004607b160db46),(4,0x881681181081,0x26d8a438e0000aeff598210fdb830409ba01236dc91801777a5bed06c257010ef10d81b33bd846),(4,0x906606106006,0x1b6c10f1cdd3236027cb77bbb03caec000b6795941b606c044fef5321752ecd24c15b7e4192),(4,0x916616116016,0x18152fdb53661a3200edb98226c803bb67a85a6db020101e43d64debb61c3b4f02),(4,0x966666166066,0x20611d0c9a8d9276af3b1027b6026bedfd260db000fd7b24c34ef746365d834e4031d58e6dcd8278ee4336),(4,0x886686186086,0x180653d0010dda73557d65d8236c5207321b336c002d5f54c3b136926db002),(4,0x707607107007,0x1cbee0360c3f9b2460804deda744aa5dda8626c00647c0a1804679e466db0040230000927c8d806b5722),(4,0x717617117017,0x3e4d1a0843d22300089f950860001fdfd323e86000ec3f6a88c01ae5792c2321e0000d21f0f87f7a35231842),(4,0x767667167067,0x4360a37a9843f7b000173fc29800c85fb26d800d0b3f16089fec6a960250b1800e48f18fa79801207792),(4,0x777677177077,0x1b007dde44565d0d1309e5bd812e399a430daac0cb26c304c89cdaa500001727a2)]),(3837960,[(4,0x600500100000,0x4254b6001ed660221b00038e3eacdd0ab11f0015e8790d020d46f121547802edf112e7c03606c3948007907eaae5e86d8a),(4,0x610510110010,0x3600153fd54600047d7ca427983297b8672131090c6c0a612e6c00356e44db00018f7eb36db236dca),(4,0x650550150050,0x9b2366005e189d2886d936dba5418f4401bb0e150d27a63e136c001b4fe2),(4,0x660560160060,0xd36eb6d5981255bac500051a6bc13601f2b00078da09b6db77d307cf6cb77a6189aa4139802),(4,0x601501101001,0x1b6d1360051bff536804a876e536c000ef3c136d08c0549ce84402145ba056c00016ff92),(4,0x611511111011,0x8da241bd0da26d83a4616c7348356213c36dca33ef4461453c8508950f2d86ede),(4,0x651551151051,0xc0b5b99b21b582b219246ec60c5c306db736003c89ee982619e42960c123d8d6),(4,0x661561161061,0xdb646412d9d7a1b37cc7df9cc2cd9f39eb9bb4db606607fe8eb994c011d3db1b006dfa72),(4,0x605505105005,0xa0d8111295ea040c23450e8048c4c01f480db97d5ae6d1ce08008897fcbb600c993580d9a071b9be248dda),(4,0x615515115015,0x64566db05205306cc108015c0002a5f8b4db236da3302573edb236d8a),(4,0x655555155055,0x260ec4c00463a60c20e022d3de603fefb436003e9fc4c0eafdf2c0b4fdb78e6d8870f68d21b6c0004d9ff2),(4,0x665565165065,0x361bed5f6086db401bfec23c2264ae2cb7b4c800a919eb480151070adbf4230c85cf20f9281404d064742),(4,0x606506106006,0x80c0002e4f91b81fbd573063bb73d34d5fe00d013cef28d9e1bb8db0021e5eae61b000c8fde22124b8c00326385e),(4,0x616516116016,0xd37868b6aa73248d97b16f02425a3000f07be126b001eea6390d8174ee44420005071e410d82),(4,0x656556156056,0x459da6c6a985a0004d1f9494930007cd5f8880b23c001424f1543be8f11c1b7838182419800581ec22),(4,0x666566166066,0xdb7c6c0356fd7fa2c67600028df630c3b5a5bcdb6023023915d814898a7133803e65cdb2)]),(3850248,[]),(3834376,[(4,0x600500100000,0x105897e000a1df036e8149b268d9a6db6d046daa602345800133684b1dacc007e330b6219f3e96000801d826668340010b78a),(4,0x610510110010,0x260059fffcc3f2f0027df2b8594d1bc6c0031facc050773c2c0497cc0598103f80014a7f1807f7c0006f5f92),(4,0x650550150050,0x13d06326ecf790ec0104a63a1d900e5da3b76c004fdd2c8c23c979502d96849b63e10ca74928dd1b16),(4,0x660560160060,0x359cc02a2feb36388bdcecc2ce7f9aa6657219b148db00001d37d4db03df4e763379c000e09e84c00f86878a),(4,0x601501101001,0xc804eae343141bc79906142b34b7704cbfb00036cb434993c05cbb1e600419c28665a00428fb5102b9b26),(4,0x611511111011,0x1b00020ffe0713f3348059df0007d3dc900316f41210bfd84a102bd66c01d2b4f4db6e5400040ff0e),(4,0x651551151051,0x136da0846984e785364ffc5c000b7bd831b6c9f9b6a6ca09e37c038d3007c830000c479044168007111792),(4,0x661561161061,0xc0163fb834836622825f6839b32bb6028be873605c8ce000122f52d3336102c5e0274e),(4,0x605505105005,0x609922056d1f60c92c11856b589a1b306c0008d3c9f300853bda1b60391eb2c097e50db05b6dba),(4,0x615515115015,0xd800593ecd80170ebc99868d1f9b0dc21e29b6c18965f366fcd03009274f481d8a3002be8ed6),(4,0x655555155055,0xcd1c3003c93a18ada1745bf680f88c000438f850006c9fd9236ec4601ddcb3e1e10c8db000204f86),(4,0x665565165065,0x2602ef4bff2403c6ee72600042bfb82e4eb5e825cd9a83636a21e6d800b57dd61193f800159742),(4,0x606506106006,0x67751e7828180410cc0936dbac00c26e54cc31b19fdb8684e306db836d9a),(4,0x616516116016,0x24ef6c8db41e1f3801c69dcac43d0db5e60081a3f69016afc0016edee916fa300da567926e5c40968c09e3a67b2d8001723f2fe),(4,0x656556156056,0x36c00191be24db68cdb10d55c024c74fdd36db28ce58f72a63b13306e12a68e5e),(4,0x666566166066,0xc0001457b55b1803f3601900344fb7260815e8b79b6c45707cc9360000911f9680020a7bd7e)]),(3707400,[(4,0x900600100000,0x506db1b6c990fa9da00040613f9300188fec98434e00ae491f95892be003fbd81260e27d183b0527e0023d4f82),(4,0x910610110010,0x62f4279abf4ccd84d93a10200cd6380007f7a09c801610be26032ef3d61000e92e9ae460099c47ba),(4,0x960660160060,0x80315b0007b3d882360005903ddea01fff800b3361da41800543bd55117d16779108fe6a00000786f165dde4300012bfe082bf7d1b26),(4,0x880680180080,0xdb6c166f7a03400d738d323630384f4b4d8103fb74b08411b10cd823b733f22002f9e79a),(4,0x901601101001,0xa040006c5f54b206019b1c0d05fa68c16d27d8b0008021d06e210ec5019d1a0ff6430736039d7b0000594f4260000dd3f16),(4,0x911611111011,0x36dd9b00839ec398c0002513ec8d4b36c906f53495b7c8a5378f186db980379722),(4,0x961661161061,0x8c014b6f409400481d3d1cc6d9736eda06310ceb05a6c8f9af00048a6a066c00bb0fb07411c1c005cbbc088006e0f8a),(4,0x881681181081,0x36c846898ec8f36c8d3953609b6c9f40079c6000106fd082bbefd92),(4,0x906606106006,0x1b6db1022398126c01387bb30b91c00b97959a314f84ded152028a3c86ccd8604df0007f5bc88c4104b9ca),(4,0x916616116016,0x99cfcf60017e6772403721bb586b57441b0259b21fb100205373f310d9efb5f21ca6c7b65f3f236dca),(4,0x966666166066,0x3600db31e6300455fe80e6c0882c86e60263cc00078bc2984cde010fb7d0092c2f00328e7d228336c079e3da2),(4,0x886686186086,0x1b43556e7edb00016f7c9f8c3766032f3dd24425723fb144103e0004173e9cdb6e5980938aff1e),(4,0x707607107007,0x9bbf00268bda2180001dcf8a805e347d88a0c00314fede6072966063903919a3f50000afcfba436dca),(4,0x717617117017,0x10c0b500b793387be005abf126c36649b02c867b289ce9b601ae4f3d0184700091de6cd80521fc66185bf396),(4,0x767667167067,0xdb6db72db6dc2668e0208e000cffad3418158d18311b25844fe44db6dbb40bdfd1d2),(4,0x777677177077,0x3b176003dae424c31b775b36002237ff28001cf07db26e64b350236c04b25b049804fd90d1a000e64f64e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(3576328,[(4,0x900500100000,0xc0947c0016079a600f621fc4db230034c9ed839b060d61034240f300358dc29b0ffe2b0000b67a14906ede),(4,0x910510110010,0x30035056000213d1998000709fec713cc9209ca6d8b471ba36c08d8b07e3c00617d046c93d5f98a),(4,0x950550150050,0x6dbd74c2991b8001871ded870ce80000957f376d805a9ebe488016ff439829e7357eb36c000786f16db36),(4,0x880580180080,0x30db2cf1bb81360013ebedc90004707a2d93746c5912a3404d808e75d8400abcbfa6),(4,0x901501101001,0x6cc5abc00b31381428278aa9ca87ede00837467ac00886d0fe99093f8f8002a8df22501c000ac9fd29b810cf3b452a073000582792),(4,0x911511111011,0x581b6df19270008141fb53353ab219bb6008dc55eae640000dfbf2274045513d06a98171478002e0efe5db6c85127d1a2),(4,0x951551151051,0x60ccce64460b81af6693002012fbc58005f0f94850a0a53993860cc4309ce5f1a),(4,0x881581181081,0xd9eeee682643026087d059b6c003557b1760e42fa183c4644db7298474470b1318702),(4,0x905505105005,0x1b601dbaf60136c8e6763ce90045558001050e60f43a00047cb793261a3a8f20c7358334e6c4b140a0d1d2e8daa),(4,0x915515115015,0x69dc8375853ae60a60002bbf35a05989f3ca9b8ecb28e60062193301633800240c810d58c0193600062b900fe),(4,0x955555155055,0x31eece00ee839cb89983a42000b9bec6db221801353bdc263e0131e8e1c61919247e00ae5f22),(4,0x885585185085,0x603c1e001b57a00c149f80088791981d0f91280018f5ee8a06a8e1b001ebf75815c723660c002418f72f34ce4737aa1a2),(4,0x707507107007,0x4d8886013a460001fb7021313a0002e9de0402638b892035ff46db0437ee4c3a2ebaf11b0018b9f16),(4,0x717517117017,0x1b6c4db6dcbcc9be40003fbfa040c51289274a6db70203024cb3cef0581cc000f0a7b310ff4336),(4,0x757557157057,0x53f5c8a1b70e600e98fbe5a0d80638df2443011dcd7a0d00155ff4fe58427ce0917e01bb7a1fa),(4,0x777577177077,0x3032d760f1078ad90dba6dbf0830a84001b28788c1b6ce6027d2dec4800300bfba)]),(3719688,[(4,0x600400100000,0xde59802a1dc89b000342fc4c0c9321e140005e27f69b600966ff159bd97801582f929856a0dcab0dc2),(4,0x610410110010,0x81381c80001051f4b60a366c024600e8b6fc4300984391e4c026273ed0875f907295a3643436dca),(4,0x640440140040,0x3603c8ffec12c7e86aa6de18130db0ea019653db9b00adbfb873617a95fa599a4b21ba),(4,0x660460160060,0x474e34c0001447c26c80218578404f460855f47f9205736000947d9318eb80586682c805a006127ba36db06),(4,0x601401101001,0x20050447c4d84f2460007fed8144a279b76b08d39b24d051f9471bc8c0047797ebcd81302ba4982),(4,0x611411111011,0xd3022000755ee1141e36db001f3e5e6cc0fddd60309474000425ec9f8bdd601e4dcf56c3d5b40000fd7da),(4,0x641441141041,0x7861cdb618000858fd4e16183b90344380043afe888613e7efa01d1b00e68a9eafd00533f6cc40036af52),(4,0x661461161061,0xb4fc800e18ccf82c31282668e92836f8d80005abf67ad028dfbe8c8c36f1e11878089bd9f1581a27f30326),(4,0x604404104004,0x1e0ba4b3804362605139055011ff4305b4f1a23f60ce5e001b02f14200003f1ec4dd2),(4,0x614414114014,0x22bde77f70c010220fbd4c81d581cd56d9a600a0379a980e0dff6153626e3d80010ff1336d82),(4,0x644444144044,0x605a3f7e60b1f89306207c002f347b9a0000443fe9213998f000149f204983c565dae6755dc00e99f09abeb21c2),(4,0x664464164064,0x202d8414f6031068e510c004fef236ec02d031cac60d83089f64180002047f6a6c846dca),(4,0x606406106006,0x1a3f47e6db166c088618000d9b88c0ad56c0a4607e830004c7a12db6c53602b07d8b840061798366),(4,0x616416116016,0x6dba0a3d8079fa0b9b6005a5e101072ce609601eaa3c001eebf90d4b700032af044b3b40078fb7cd50daa),(4,0x646446146046,0xb9fa000011ffe88c01a5f7c50206f4cc384d8071ce0004cdc6db007c0c7f69b255f2f00008ab3091361cc18000e25f36),(4,0x666466166066,0xdb6c12800c16fb649181320b7f0b1836e19bc6506db6a236dd2)]),(3817992,[(4,0x600400100000,0x783d61f4d444fa3007365f560400735017d0c3dfee6e13071338002d3fa4a0c9b3c36212c1b13c6657b0006456c3a),(4,0x610410110010,0x26c011b97db31cde7800275ef4815e258046ae000709a126db001f2bf836ae4314dbb0101ea),(4,0x640440140040,0x4013236c398003407b879a34c040ef000251f84d8085146fe520c03592df06d99f14e7ef307a7e68379872a),(4,0x660460160060,0x1b001b1bf74605a4dcc920d56032ae67c5cdb6ccd800db5f6e983d2b306c6c001db8f06),(4,0x601401101001,0x60b0ef9ec8842e00180dfab3834b6f976988eb6c3a6d801ee0f430da04f59e361da60005c6c6020db46005aba3f6),(4,0x611411111011,0x551a000129be0db68c4000b9ff54c02627579a625c83a8c3011c89f8a58000da7dab625c7321ea),(4,0x641441141041,0x36d81028b7b83680f09be6690086ebffddb60000e9fe536d8522736825818e61e54dbd584387e000dd7702),(4,0x661461161061,0xecdf00970b2800c01127b449b62a4017556a0c000164f9a6c401ce0036a7f124601aa370a621b16003077483aae80239c5ed5e),(4,0x604404104004,0x410dd36300861f60012557621f88db6362373dc2a6c00c25bd4704ea18f880307deecdb6dbd6),(4,0x614414114014,0x4360014afd48061664f05303600653b3e2f6dea68002527ed89b03a4dbf74f297e6c0a6a33a38c3aa7dd2),(4,0x644444144044,0x4c002ccf42836e1099b61d91b7c9847d7801c04fc8401b2f800293e8979b60024813fcd21a000439fea),(4,0x664464164064,0x30a3dee4271700a618000de399c4fec6064a36c944b77d420d89fdafec9f3019c7001293a4a22c86dba),(4,0x606406106006,0x36d80a409ef2b70e003e6e86098c3cba40d9a400038879a6c006a9f80cf4e8002f2fd334262546000680f29c06e20f7a),(4,0x616416116016,0x130095a77c4773cdb2468ab46e53060826134b4a50c8008d0f6c9b01b91ec1ca000986f154a),(4,0x646446146046,0x102c6577df1b06f1175078c4360278cf6cb6cd9b60f60453bb508adcd8880f0bcd9a),(4,0x666466166066,0x118e50ebcede8c0003ac7926d842c20d81726b71a2f8740035ff7dd6d80183bf69b03bc3433074df60008e579a)]),(3588616,[(4,0x500400100000,0x6500000dd3e2f21b10302afc4f26cdfee9d80369090e3eed4db746c00b7f61130ab1600438c2074b60015bcfb2),(4,0x510410110010,0x36dbe240ee4364db6ed364c583f18800d11c000751c6908d8c2cc46001087cce),(4,0x540440140040,0x46c48124b00393c8628c31d00001b4f9bb608ffdb2722f49ba03cdb64a190757f028c94f0a),(4,0x550450150050,0x260046df606ade8000072cf164db62a360011eedf4f1237cc000b37f0241ab36008b6fb07b002b4bc83a6),(4,0x501401101001,0x180ca8d8d304ffe003677e1301696fb813139b373369de8c830345cbf13ac00c601378741ad810a5f72),(4,0x511411111011,0x1b6e0d84dcf936db6eb6013437d9a2002275bcd3600f73f33316b8c0096bcd0d80a148fd8be),(4,0x541441141041,0xdb04d593d28804f90b77a2e479803457bd0c406de04a040afe002a13a61b6c9297d18081d7db032126c93d886),(4,0x551451151051,0x1021ff74e6da5e56b398126024af4336db60c8000511e846b301471ce14047bb98db6dd2),(4,0x504404104004,0x6c031465d01000a3ae6534e50750027ea01e30fbc0d4f5dcdb74d804d696f94d8a),(4,0x514414114014,0x8001427d4db6000410fc4493b003fe4f6ea800837db85302e0780059674c7d02616c35450015e860002cb700c25d84a),(4,0x544444144044,0x36dd103a01f4336cb5819b3004761c0227f41ea10d8004729ed93606ce09f662a09c0080f218b30daa),(4,0x554454154054,0x140002cc47c88c01fedfea901128b4330203f80088dfc9236c01a09f706d3a5000344fbc3021d7f7ce),(4,0x505405105005,0x12d8c01be79cdc0dc7d70a63c11e001fa7dd3602180cf27f4d848ac8ba22460d0cfa3ede6d93ce89d8310a2ccb0192),(4,0x515415115015,0x1fae62237c9b6f8d800299ffa0d074836064d53e4804fcc68af3066b60128ce16),(4,0x545445145045,0x2072cd800b2bb62cc14075f33581929b53273900c7d3db9157b03cf29fe8fe82e259812d0000983d9a),(4,0x555455155055,0x236ccdb607a01fa19b010c9800240e43600027ffc94c0aa0fc0001fee8c7b6db6ddf36dd9b6dc3e)]),(3671560,[(4,0x600300100000,0xc4814a15fa3000306f5736c3a67b760e60595bc000906e14883587ce3186e136d99b9779c427b80031af000140f22),(4,0x610310110010,0x510c09eba80000216f747a7c870c21b1b000727ee910003f1ee08db266145ef6cd61377b6818a),(4,0x630330130030,0x286000e90f7ca66f01d639a38adae6047b03f19cf1a1583c0df2ffdb9b6d126155720d30c323bec02),(4,0x660360160060,0x104f7773a674084c8fcf1940006533d96407648700046b391236db86db0850abb8950c0028af236c14fda6c3a),(4,0x601301101001,0xe97a99003daf12200fe9800f9b4836db30301f9b6cd1fdec30c925fbbc98177cbe76),(4,0x611311111011,0xd80b63556c0dc2d76332150762191a73000196fbd4db6c5980007d6f14d4031bf1cadb620795ef62),(4,0x631331131031,0x46ec927b9b33005fe7c46dda23a6c000649eacd8040649fa54001c27bd73156d19a),(4,0x661361161061,0x1a42800acbded536d8b73ec3990a07e8dba91ad3bc17b404db017e8f60f9847f300253f02c2c27a1ba),(4,0x603303103003,0x3a0569b1f039b08b78ae16646cd2003fee610e71c16c9d857b084d74f62ca17d18b0190ec001306c32),(4,0x613313113013,0x36d001398000971a5286401e64918a140b36b1f030c0015d40f1260185567f308600195bee2e5e0007897c2),(4,0x633333133033,0x1180554fd26db25461109fa30004c7f9536000210fd89b8421b6e5601f6df72),(4,0x663363163063,0x1836c0008daf9b3720139ce67729b6000877bcdb6d8a4800077380006fbf06c0838e0009474a446c000f43ee60eabc00131fe2),(4,0x606306106006,0x571b801ccafed600883e000edbc1186ccc0c013c82333045aaa60004aff628c00c49fb23447462219a43fba12),(4,0x616316116016,0x2500ba723a9370980238bd2598026327eae8241ad49e5c05b3a00424f618c8c27e936196d80109f7a2),(4,0x636336136036,0x38872031a2fd8a58d1b66db6e07182db14988c25b791cc1325c0201db04b0cf7e0016dfde221830f1aa0b801ae68003ae7da),(4,0x666366166066,0x6c1ddfc00419b7d1b007a860005c8f1235a1cd89b2809a95c74a60248f42ac0e2a30007017a5340c083fecc8cc48ae772)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(3769864,[(4,0x600300100000,0x183edf000bdde0080042c7b7cc8026f5b7cb6db044947bf536dc880015e7dd9b0002c8f8241d2),(4,0x610310110010,0x2007e8f7c4db6ed6d97427c00104fac58002ebbdbb1836069bfec7a4d9302acb608d8005ee7a2),(4,0x630330130030,0x20001fafe26a9325c4f9b42421072257a01ba06fcc0d547d9bc43f90c001072fa360caef7e001583a84a),(4,0x660360160060,0x3606e0be905ae6868604f730463e00905da4001a17bf4c3303449ef5982aaf80042ddf8c8db609b46),(4,0x601301101001,0x11b031c15f314dbf218001d2be14206db6ccc1c847000356d25e605bfe007a525f8d820dff00006c5f47e),(4,0x611311111011,0xc1a3dd5d1d182e97e0001f43d52836002c447d9809e3d0d588d9b059fc0131e9cf61cf3cc9498819044ec6),(4,0x631331131031,0x23be8dd91b6f5e682682763c0a03ec9e001f6bf344600b657ccd8703e14ca007e4472c947801fcae7ba),(4,0x661361161061,0x6c05dca1f236001937f2a106262fc890703904d8000745d2dd030e40f21c84376f4836d48db72e),(4,0x603303103003,0x1b6001837cae22398dd0cdb01dd67721cdb476bced864d3001f43cc8d8005287a336c19c3dfac0080f07ed8a),(4,0x613313113013,0x36c05f0dcf7c6d8176b980008b7d21e6cc184ea3d3cac848066586000a48f5a21b6ddc717c022b6437c9b000c93d8e0a0c3d652fd852),(4,0x633333133033,0x8db7846df39b666d8010823e2e6191f36db6ee08004befa56d8a),(4,0x663363163063,0x30618e76611a2f7ef3406049ae45b13bbe4e34db00043edfa68285aff33736c0018c1ee7130e02e86),(4,0x606306106006,0x203f6da180dbf9b34b0be98f8484d6ce000fef3a4c6b7f98ad3b7d3007bbd82d87d0000360792),(4,0x616316116016,0x985ec000d79e89b66886de9b22127c001091c2880173ceb41303f800062ff659b8cf36245cd1a2),(4,0x636336136036,0x36104235ff5186e51356400169e000515de1836ed09719861360c29f3f212c5064089441fec330032260004bdec9e),(4,0x666366166066,0xb060b2fa5783db02c20ba150c011e627d1b6db17072cf913c28ccbc0001f877bd0072ec0010fec4b930360007b17f9b00287f62)]),(3839496,[]),(3683848,[(4,0x600300100000,0x6089fdb72c3074430dc1e328d8a70d3fa36cd361c45b001ad676a39d1e007367911180971e3f06d801484cf26),(4,0x610310110010,0xd8bdb78b600cab7ea9821d2fe336d938410c20723612c83dcc394830224f9fd4c0c68c0035e742),(4,0x630330130030,0x923e02b65389198fdb653781665be430253f8003293f5503a42e001e07a8529801a359833d30015d7ed4e85210f005a77f12),(4,0x660360160060,0x308c3ed81a0449b600095fe4db2f9ecf4812f080047df0000c3fac2c8fb001747ba281b000d9bd88266d1ba),(4,0x601301101001,0x181851c002bbdceb0546d64304400685e0002b0781b00a19d293046e5e0005647b330000761ee9949f81387b0e0c0c8f800037ffb2),(4,0x611311111011,0x50c7718fa1b2c3662da197999b6c01869fdc680073d06fc4751a40de184636002f9d1a22013b870001a8f220fa076a),(4,0x631331131031,0x6dbb5b6e1f3028e7b6a900006b4f6660312660001ce348363e9e3d00fcdb0006b9ec4d8146399a),(4,0x661361161061,0xdb6e936c093bf6f9b1005a4ec02c131fb6e9b01bde7bd36c01f86000cab474c816c6e3000081f84c117bdea),(4,0x603303103003,0x18085bd836004bbd0536da0a9f301c0b6c000817fea600dc2b95b6021c78f344451ed1ce61a680d4698f12),(4,0x613313113013,0x436d998781bd5f698f980eaebee59b007e8f628c00007c3f2d901ea39960325b008789ffe6c0a191e66),(4,0x633333133033,0x46dc05cfb0dabb0c1b90686d801aa1fda340680052fa3d56081a3360a0a700186bec0cd80b2d9802),(4,0x663363163063,0x201f40d8711b76637bec00c57771846aeec374db06df1798776f3094db6c898c504770a),(4,0x606306106006,0x6c168bea0294c79831ca3cc0042479a4000e5dfa98087ee000d10e35bcb200839e000509c8a6db6c42ccff000163f82),(4,0x616316116016,0x6e006041bec29b00f9963e53609ab377b547bdf00039eff09a12485a3f6200a2f88c300cfa1aa),(4,0x636336136036,0x171fe069a26462319cdff00017f3a4bd9144600b38e84de302578002e1fa2a306db766d8a),(4,0x666366166066,0x3304b00188f9250678f5e0016cf44a984f4d5e9736d801f6b7893249839783d4052000294f60e)]),(3782152,[(4,0x600300100000,0x28742c851800d22f959526321b069800465f9086df32a2e5031720000857f343b6ee001da5cf315968db56),(4,0x610310110010,0x3066b1d0cd81d6efba7cd801008efa360000c1bed9b01b43fbc66c0cd63d08aa1c054a732c1817db2),(4,0x630330130030,0x26c00b0fbf0407dba0328702002edcec21e4db6230142597eaa6003dff9320605397178a),(4,0x660360160060,0xd55900098c3f4db70e201503081dc836d5f241bb4c36c000a31edd2203cdf1b0817fbd6),(4,0x601301101001,0x46c4a3c63a87929ae8c9f36430d97e730f240001411fc330ab5e41b023003d0de6fc403dde684dba),(4,0x611311111011,0x36c01089f6ec21b14218004f1f75b05c4d987a98038e3b00e84de3c436ed9b0227c7dea),(4,0x631331131031,0x46d4db004e7f1a30601140abd83a1e01247a1b6a9b6026a7b9758378f36000d43d4c70439aa),(4,0x661361161061,0x1304176fd81308c63c0029c3b0cd386c05c6f6e92001cfe3d0db0220c47e9ed03109803bfacf86),(4,0x603303103003,0x9b014676ed280029c3e49b6e5d800c5f98344e0f131c0039ade9bff40db02555f7a6cb648c0027f7298456771a),(4,0x613313113013,0x220427000ee761921d2fb6484000887dbd36000268fdb36df9b61194027dd3219cc0107fe0086d8a),(4,0x633333133033,0x1fae8c2b77ecc299820ce41e33015768f4db66cc171ddbbe8a5034000793ff3cd800049de4f6d80039aff2),(4,0x663363163063,0x1436dba38018ef475601136ec4152f980ec07d8a6d8090b5eff2801092efe0cdb6d888daa),(4,0x606306106006,0x80351873c5300898e0035273054e81be1ccc096078be000549f46659cc0007e9c00042cf45b6050d63b96f032327c4ec0022f7d2),(4,0x616316116016,0x1fb6032de6dd1b3bf25d4192300737ed16c71c6f0398288821f3549f3037a433ed88c0002dff44836c1496ff02),(4,0x636336136036,0x21e8e35a836736196aacc18db6ca061f68dd306d1260c24f6c7418da245cae),(4,0x666366166066,0x1804f87985a605e6d57ea4d1e6962e336436060013368e530639ce72bc68da2d800389f888d8001fdf76)]),(3851784,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(3833928,[(4,0x600500100000,0x30c00e40fe1f425e64337843930d826db6cc9b64e61557db862084e),(4,0x610510110010,0x1430028bd019b76981e6cf4c36dd988281800420dc04d801dcc7f5d30da8a72820c2ab9e000a22f26),(4,0x650550150050,0x1b782b8ccd209b62936000402f559025fc5398a60f3b004fdd086c7246fed9b36f8829427d82),(4,0x660560160060,0x10051a78000baee27a6f6c8011c05fa342501c2081f2b99a906e37e422f60881d2b002e4e87898dded90d96cb2c6e000599a802),(4,0x601501101001,0x3003c96806d1642c0067f6969345a0671807446236891f3d2901bab0011a64324db6ed10dc2),(4,0x611511111011,0x181977000d7746cb60588cf64981146b28093003029f8cc0374f900366abd1800343e9691b786d800607e4e),(4,0x651551151051,0x587300ab5ac024411ab9390476c2d79e001eada38e0c70a51b40691a643649821c3294f202d0033eea04a58dc0044e7d2),(4,0x661561161061,0x2836a4c8ca65a802a02e0b6a10200461d1d4048697bf26c10b1f012f734360583f7d82),(4,0x605505105005,0x4004c33e44e111b53702534674e4551c00653ff83604d9700109ad8249b4300722e500a),(4,0x615515115015,0xc188e8df186a9d4b804b1cdbd64e7e43b4d83aa6d11b6c9df679da6d80007927ab372e),(4,0x655555155055,0x203bda0bd0db70f946340015cbdd84c2e874db6ccdb78db6cd05816d91d182),(4,0x665565165065,0x13600017e1eeb06fbf31710c07afce400d8386d6000409a7a6013f7d056d8011d1fcc8c43c140d8023875076),(4,0x606506106006,0xb1f47c1e2f3548c9b1f73d8e6a938418a01ed7d10d806877bd5820603dac7f2249d1ca),(4,0x616516116016,0x1b00dffb5024d44a200023a78982e25d1e26c0215ac0002ede0743023fdf6cf9328360021b6ae),(4,0x656556156056,0x6d8a33fc87e8474e41b7090601bc474333650a50c01906c02a0023fca013428fc1a5a),(4,0x666566166066,0x90828bb1e815cb5a3003618f64d8024677a1993c80001e17e9f8e22e6299059436084828d0541805e52bb476)]),(3706952,[(4,0x900600100000,0xccb801d9ce9ab43b999ac08934de6821b0005ccf6660dbf90684601387b24d800058af226c3a00021ecfda),(4,0x910610110010,0x20e84c0135346661849b000491d4013793a4a720e4a3cdb72cdb724c6538e001524733187ec02ad692ec43c6),(4,0x960660160060,0x340186906d846f46e894409b2191b32eb6d884515ec00a2cf104090000419fb711b170c3939ca),(4,0x880680180080,0x300203ea0252cb5060b6db1b00187de88a3740027bfdd987898d780c38c00089f083d36003be7ea),(4,0x901601101001,0x20962f940e1902633c013f9a832616b5cd81013c7ddbcc0f5bcdaac2f40068fd3fc4a42b00752e61cd04646e00489b3006),(4,0x911611111011,0x20182f30c0f3616381cc9d300a2ec7edb8a2ec7bd11b3302397b4349800ae607b186d8a),(4,0x961661161061,0x628181b052fe00421f8a80d05bdb336c191564370580cad1ee4d802224fa08d9a),(4,0x881681181081,0x48368500002e5f8435dc9030c7a1b801849a53320e7f48214114ff608c18044223d0d50f1a82a),(4,0x906606106006,0x1b6004eb0f862755c80000fefc10fd1807c380020dd882306e18e66d36000ec57f23035e71b283000326f036c1c9e5f9022),(4,0x916616116016,0x2005317f8890f2dae000b89a038c1b6dc9b49306e869b62ac3517b52002f29fc93004c1d1aa18018947ca),(4,0x966666166066,0x1bd10dbd543001d21ed9611d300326d192a102d24463050c324db6c511a7804bf37b2),(4,0x886686186086,0x36c1a6bf8402606467b4109c03f3db424c00085fe68fb3a364edaf7f66e02cdb6f9080ab80071cf432),(4,0x707607107007,0x301b0a65002a95c058aec15183000b2dfab6d51198c90b005ae3629903757e826d97eff40a),(4,0x717617117017,0x18100fed10c3fa1ab30f25edd9b5033ca7c000d474742bc7804fb2fc521a7624c0043e350942818323fe6daa),(4,0x767667167067,0xd80e45c0023df492d02e00a85e874db421808e1773e5020625000270ff721fc86da1810bb9c2),(4,0x777677177077,0xda41898a765a82280805ed4c18e5801527444d800567f166db04a06e40009ffe5b047cd1ba)]),(3575880,[(4,0x900500100000,0xc843cc83629a00b5798098801d35cd1a1b63dca3fe37a6c03fffbf8221806c636c7a60372f600021c1ce826f5a00010597da),(4,0x910510110010,0x6172be429d036fd30761d1a130537620071ae8d69b67acc1bd0c6d8491fedb96),(4,0x950550150050,0x431a094ca0676dbacbf6bc00023d2fa6dc4aa37b4648c18aed1f1b6280cec00081cef48c01021fe1b5584ffc812),(4,0x880580180080,0x605c3fb6a623838041dfa099b6c4db207332e103a30c7b0ed81ba4d21409a7d094325efc0094fa4a),(4,0x901501101001,0x20803554fa86b2a7bd8103aadb02150c0b303a3136e19b0072e7f20c10ac57fb476cd80341e855b6db06),(4,0x911511111011,0x32b2ae96449f00a4afbd19013ba9a50639d18b0863eb2b7000051bcf88dbe6266f9b226d820a4df4a),(4,0x951551151051,0x4dba1e174e664589c00655841eb6dcb0557a370b3ada81a5043980000947e88db2),(4,0x881581181081,0xb27506000ff9f0300a3df20ef3a0dd81e000887a34c08c3b0e51836001accf45b6c05e5bf7e9b6c52306),(4,0x905505105005,0x298fc0049af5680253b34945dcf0058fa803944fea44020c8b00023af80c53f3c0014917e24c6d836d2c86bf0038567d2),(4,0x915515115015,0x1c00232e88679c81a6de1b007f00f92a120f852fcc961525cd89b61582830000851d846),(4,0x955555155055,0x2374d030c5e00140e96cdc145d8ea0e8567fa0d3600a04ff640f81fed400583e1e0c40e66e43f42e85804463426),(4,0x885585185085,0x2818012b5e008180120cf248041fd242aef58526dbf516fcc0009c7eca0325da4020694a13446),(4,0x707507107007,0xdb0001357ba8683d6d801a8bf550db54da307276ec228138d2d36c8d816ceba812),(4,0x717517117017,0x500151f80017eea049181d73f3c8312a6ba001c6bf86c2acde000bcaf966c88c560037dfa09b04eb8b50a66c002f3f83601bfa7b26),(4,0x757557157057,0xc316e0062384003107300140d782600fd7b032394dbf7c8da3936d9c800e94fdda),(4,0x777577177077,0x401d860043fa22db16012205fa324c3b66d801b3f4791000ad1d783e6da0810c1fa22)]),(3719240,[(4,0x600400100000,0x1800acce000a94ed18009ecf63f26c0c4c1fe001f75a436c02387b05804f0e8e59827d4f706db2),(4,0x610410110010,0xc09add10543175045684cc009fbd986001d16000c3fa1f315061cc1c4d933600449ec580d0380171b5096),(4,0x640440140040,0x20387743b59a0e6a0f5c273f50f4a2be05fedba5a6700eb9edb473c1953bd396c39cb300215fa010360938ead35e),(4,0x660460160060,0xdb66e402527b666d2dbbc00295ea0cb6c02ab3e8858641cd5409733841ccc2767bc6e12cadda056),(4,0x601401101001,0x8cc06f1a2b4327a4103ec011079065a06d800e87f4ce684fb27508234e80032f3e50400214fb045076),(4,0x611411111011,0x1b60d3176806c00183becc46c898004667dd2187cdbf73600171ff83600317fa6),(4,0x641441141041,0x186d82475972ac0517e000c09f576da758e3482c1ca30c000231f57204609a37536ad519c100490a4665840ce),(4,0x661461161061,0x206689ede8aeded8004707d1202d52ea0282562e419331e7a30032fde136c939a1fb0cf100413d41d3fbf8030965022),(4,0x604404104004,0x3604b9bdf2d90726c4d3ac00249d391ca6f0027ffe12ea5a306c1b6e89ebc02583d08d80669bed8a),(4,0x614414114014,0x774bb0c4436dfa60cdad401d314457b0065aca005b000ccbfca18364b2bd7d182),(4,0x644444144044,0x8a50ec005c7fa14e28bb1d60068842074bdc009c9f496205b4b8008134226f5617eb21db9b02a2a5a02),(4,0x664464164064,0x62089c46c001af7bc9fa86d92c1817740505270f7660d5bc00ae67eb3623a5f666d9a),(4,0x606406106006,0x6d800b03c80d4096ff20c66c0b94f0005fdd01b05fa1a121da7c83ac3bffc8324c00557ee8c70b42bdaa),(4,0x616416116016,0x80077ce872db6c8966d00c7bf93e5db6c9c5cfa3644818c00953434c0e0afd8a0b596503a),(4,0x646446146046,0x2180463cdbc5b6db330ac70f41dad9080b67cc1ab600c247a250005e7f00007adfa7980487e000d87a22),(4,0x666466166066,0x1907e6103251907a8fe8246000a17f6264c955c000eb8f11591cc5155e4000c177c56dd2)]),(3817544,[(4,0x600400100000,0x6c0022ef5308d0c00779a31480565dec9216e6c9230060cf7b0c044caf0001727b310fda3f36436),(4,0x610410110010,0x1a1f21b336db664480d551cf8746736f193619a3e8753a0667234d6cc4a),(4,0x640440140040,0x6dc0353279cdb6edf230084bd88b037c900b19f7a6db74e6a032e75a836465b30741a),(4,0x660460160060,0x43302201f98a3023a832db14dac24c8aff0047173f6408617cc9981037cd816),(4,0x601401101001,0x1b6c0a00edd06ce7e3f470f9e7b90f21a34db848c03636000871a84259fd0006fbb069364886402c51cf416),(4,0x611411111011,0x2800515ee53613c289e894dc2d1297218604d679826d88819ac70815840084d6000495d1dbcc0388fed92),(4,0x641441141041,0x36d801481f6c46ed360078dec49818f4bb0253e803d5c01c859804f173d9a6da2dbe6),(4,0x661461161061,0x200323791a0d460a1d853ea60a07e839430146434664d29a80ac06def629b6dc18601a62ef06),(4,0x604404104004,0x36dbc4d8088868d1f3781b1b5c801a6ce80f96dd80180545d84446da23002be7e000281ee7e),(4,0x614414114014,0xccfb0047ad4004f19d02cdb746001f17d3136d884aad401200c091a82bb615bbdd842),(4,0x644444144044,0x2106c1109d168650ba80b886f16e31675800133e10526db42463f9bc647fa3020e13af9360d427eda3e),(4,0x664464164064,0xc2f807d730808a1b668c2024772e86647a91b02ac06c611432711b68b6d82),(4,0x606406106006,0x136c4606d394129b6e23e4216001cd58d28db605517be401cdb6c0d82c9031a4a7a1c2),(4,0x616416116016,0x99b4140e3d034628411d00009ade46051cbed9a610e1cc37d262e8cc009b4cc25e65d20c002abd18c0864c003256501a),(4,0x646446146046,0x14079e34268a01fe8e9a0336e4d8030c3fe9207b4f80154e6929b84d818627db85080baee9d06e),(4,0x666466166066,0xdff90c12200003d5bdd88c007e341200923ad011836c16ebff0808d44a4d884007b5d802)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List ExplicitEntry := [(3588168,[(4,0x500400100000,0xc364d0d8004cde0cdb0006cde0401f5b08253d01a827c721e10bb9072cc095ad85100cb09800128f432),(4,0x510410110010,0x13731d8fc53bdd1b6c110017f3d34db6e90047cf606c3e31d3d00c8d80c00e7a05a007304fc2),(4,0x540440140040,0xdb211b7b06c843f59d2179b26afece8645811a53ee06a00c893609d8082957b46),(4,0x550450150050,0xc101658b2da0e486d008739334145c0f00f17e684044b7b7ef30230e003abd28d816e1a853201843ee8db6d82),(4,0x501401101001,0x13356ad800973e826cb0324dcbd4286989b46c8fa47a12c50726c50350959ecde),(4,0x511411111011,0x141b00a2ec7f461bb71247802813e82c9f9c06e6c0009c3b0162930c00c5f4c36c0114c5ec98f203001b8f21ab609a7d1a2),(4,0x541441141041,0x136d5300076978b398f5f54d0880985a026c57bcfdea38ff024c2e849b0010ffa8ccb982),(4,0x551451151051,0x607fadd8210d902b3680da43e40c4000128fe26c4c361a811b283a6037ff8000eafc9606e0fb06),(4,0x504404104004,0xc8233ede160039bfed936c00107be8b68cede7a9a63342358a6001359f4f7cc36ae676698cc004b36d01b2005bfc822),(4,0x514414114014,0x368d9f1d8388d9230685775d809a9453000f174064da9b3ac9df53c4007ecf000173ff06540d1bd6),(4,0x544444144044,0x26c3802c0f313003146ffa9828c60092fa1336c9080036aea1a330ef6c50481cd47623004cfa1a),(4,0x554454154054,0x3117ef424808b7f64a6000c8fc0db6c8a16dd02e4d74a46fa09546f8012d1a3d4db00058279a60db4cc295d3d1bbe),(4,0x505405105005,0x1b4efc07e66c314c1e7de0025e5e83dabc9b71dcfcc85c7a11b600e13e86504c0b50458157da842),(4,0x515415115015,0x460a9a1e826c0ed7f214c754f36042209ab7f201784004845f123518080fc860980c487b1463941802a93b016),(4,0x545445145045,0x62fa0003c5fccdb68e1823aee31ec56098f2819e6c0019d7edb6db6e9886661427218a),(4,0x555455155055,0x9bb5b6001fbefb736da2982e1ef74c4db45b689181989ba2480f04fa0a)]),(3703368,[(4,0x900600100000,0xdb686f13741bd60fcec935956b474db2a765d74f20073457d260b2c380089efb0f8d810a7741a),(4,0x910610110010,0x6502534b7cc1040c0aaef1b501f6f649fa8bdfe86e0c18e7a1822cad41b003bb980001c9f99023fe74e),(4,0x960660160060,0xc3335036adb920234db606d8007dd7b162818010ef7898118e71b36899cd00008063d96dba),(4,0x880680180080,0x261bef3a0102603c0022fe84c21bd68acd431306cdd1262717484e1ad80213b431357a326),(4,0x901601101001,0x3600169fb6304a33000d9bb9e9b620771f50a118442dc4ee446022854cf8486d8003093f19b602749de624df2),(4,0x911611111011,0x4455018d133a68c9b76a0a009b6000977800018bf9086f60cca5f71b50199d6e24dba),(4,0x961661161061,0x725c0ef203300ff6501b11b60a6d9a21409e44de0000b03611a3321a746e56299bedb77616333a0a),(4,0x881681181081,0x1101c934780403b501750db6d91e4d0ddc8326a00843c708e4f6001800c00097df73c46c89c2),(4,0x906606106006,0xc5917a62c271eca06e136da5e3cba09b017c9e400b6eacc700001c9fa080971bfbc5f1011dff6dc0e0016747b76),(4,0x916616116016,0x60169fba589ab720d5260a316c9feedb6f511885bc940be9bd29b74e6db44401a57618a),(4,0x966666166066,0x6dd1b7a94180430fedc8203fb0600e4578f566db811c2618015f167f56db16),(4,0x886686186086,0x900375ed0cc140e181888403554fa5136c19b78f734da9e6a95cf4425802),(4,0x707607107007,0x36000fef82106fb668b3d3c0079c7f2db44800dcded562340ec2d84e1a84082852),(4,0x717617117017,0xdb60a10d6073444dc89e574326c00b2b501302837000823a5b28a009833fa399332b005491a52),(4,0x767667167067,0x8db01fe1b41091b0483c8686c0285c00234d40dc8c095fc0044e74398328dec0006e9fa7ccc33b060de0046de836),(4,0x777677177077,0x1b6001df3d08f59b03e1f60032d01e4a1811bbb0578c009723e410c018adfc12359c67da07596ddb5096)]),(3572296,[(4,0x900500100000,0xa5f999b272600a177b8226fb1116870001393d8a600f203dd8400003c6f74e6f0861d700018d7d62c0d92),(4,0x910510110010,0x318643e23641396534c4c81eb57cc00680016b3bf09b0fe1e360498002e8f62e3c6c8008b9e1ec46d8a),(4,0x950550150050,0x282acbf74618d9c005b6ff220400001f27a9827bf001eff8d860046c9a8022000050bbe54c07ddf7a3477e60e),(4,0x880580180080,0xdb3591510df2c0b89b5024d90183908d41d3638e340fc0a6da3e),(4,0x901501101001,0x4db82011b7404840000968f2362ab2074a100240ee0001e635006a0db048084fbe810f874001a1717e21fe),(4,0x911511111011,0x136027bf3508236064129a2a46001bf37c91a5b0cd36c010157d8184f1c80001c4cfe5436db612036d9a),(4,0x951551151051,0xd9fc4fa3a418d8ebf443300d46fd908bd2b4ba34338c3c00e35d89418fb567000bf87d4d86a323dba),(4,0x881581181081,0x21b6d0db01145edd2323f3a6c8c92045042d24c096390a66386f80101e8e342f474e),(4,0x905505105005,0x46008369e82d773066de0f41fc0011b575a8613a86503643daf802986c1b9000feb8be964080b06f3ac992),(4,0x915515115015,0x210c121b162028d1c8fe88601b3d70000c07d284007cfac04a001b6c7ca2007aefb036d8a),(4,0x955555155055,0x461e05b92051c0067fec9810202c8c4e831d8746ccd846c368ea02f976818326ec900027e3afc6),(4,0x885585185085,0x81ec86e02003bf39084219327a9d1e6099bfec910006d1f1305813b057f145fb6dd36d82),(4,0x707507107007,0x5001c81b146c1512d60064c871c346c936d994ecea18b483b3653fd3bda3607b068d1e),(4,0x717517117017,0x410990d1400f7fd1a8c31a82a6bce6c52329968dd801b600805e84b36f050e6),(4,0x757557157057,0xd801726a10900633f5054c146f80088b50c303daf7ac7db7470837972069b0ceebcc1886009733a80a),(4,0x777577177077,0x800d647da326db464f084bda01c18068080518e415992507001067240d3600222bf698e38760ce86dca)]),(3674696,[(4,0x900600100000,0x8d919805247da126c08eff307a1b6a9903aaf6d83cc10f151d2a274b7372b6c24629d81a),(4,0x910610110010,0x4065f3dbb13dfb0dba4105d797e0002107325b68e74688e03003848ba02db6ed36c006c5ee08877e2f21a2),(4,0x960660160060,0x493d832d8539d68e94006adf4776d92609b56c2aa0ced2db8000b1cd8d48d0340013cb5e095179b56),(4,0x880680180080,0x2845b0b0efe10126467fa09860bfac18c436c1ec2b99800c7b639f1008e47d016cfb80ec3426),(4,0x901601101001,0x2364636db05378c32de94801a397af9b10c073818000815cef480a276e8ad30404ed0ff3e),(4,0x911611111011,0x200354ff1630406c439b02f517608db6006006bf136e4c02bcaf4b937aa1ba6),(4,0x961661161061,0x4c6214b60c60011c1fb4d800fefb266a1cdbf661481e7a9b689b6000285dfc61fecb00062fe46),(4,0x881681181081,0xc5a0d80093b495b6c111b14059b7454400839e43d2cfd8345818aa44be808476),(4,0x906606106006,0x113e8a14c9df72839981a8660000169fe2b6db852000c9b7d4c300032af366088bdb94003d0fb96),(4,0x916616116016,0x2706c01b68d15840040fe00229c7f030d830289c6d43b0657dcbcba11b000a31f8886db6c8007d79cd8ca2dfa22),(4,0x966666166066,0x6222d1bcd9bb6d9207790005c587b086e018544e8a9822db800409985904c21c812480075547ecd8013f78000258f36),(4,0x886686186086,0x17972000529fa4c005abfe480848f6f843749b4c259cc93628a00037dfc7e912661032),(4,0x707607107007,0x6db848c00bcaf46b813369da2d6c084fb0b26c88e1d87691b86),(4,0x717617117017,0x30de7b4065030e51de60565cc163a9ec00409e8120813d24141b08843642f1a198570013ebb5e),(4,0x767667167067,0x191e29b94800aebfa667e518e8c981e13c8305b083b976f97cd800e4bec4d9e),(4,0x777677177077,0x5003b0d3db6c1369024c3b6427bb72007799e80c904315355a12)]),(3686984,[(4,0x600400100000,0x2030489ef604d033c4b5d211936800919be5ec3609b0011c5ffadb6db27c435859b0084365032),(4,0x610410110010,0x4028084b8e4182218de77e8d36db24c0efaf0005c3fc4b00ad2ad847ccc316c04a4bed022),(4,0x640440140040,0x6c9460064dd1e9b0412402390c4db76a04d87cf20214b6102e8c8002aa792),(4,0x660460160060,0x1ab1cd0dac31843713c70145e5802a89eeadc60c305588e000948bbde60657dc0d84c04e),(4,0x601401101001,0x99023b8006a1a4a640c986c0d31238327e5a0a6df30537d8668d00003ddf561233600758e106a),(4,0x611411111011,0x2305b008c7b464c005faf94b4f8001657833026afbdc3ed943598206ac1037ae),(4,0x641441141041,0x4826c10f5a0aa321803daf21ac43236009239404986db26de3e),(4,0x661461161061,0x34354b7d0cf3a100ca0e4d8169fd106c098cd20f518310bb80092fd14ce830d801a9fdd2),(4,0x604404104004,0x805cbd16421a46c091be785f9013d7dbf49b662396201f470b006439a0a),(4,0x614414114014,0x23d45e1c03a8e8b44ff80903081d33784a113a3a415b6d18c34852e809380d411506dda),(4,0x644444144044,0x7841a17d1e37260524e64c4b2f3007d1b00005eef87ac1b6c006222ff1a198c66c2101686cd82),(4,0x664464164064,0x6c07d3e83210536dba980029bf9bf26463d2cd059b1b7cda60a06c00f347e2),(4,0x606406106006,0xd8138efd006dbe6600b693c93007ebc016b5ff14306e50cb43ab533070d81fb3001d5eb052),(4,0x616416116016,0x27030084f9d3611c1e729b6d934428f92d050527ee8054054bd19a4dbf0b57db46),(4,0x646446146046,0xdb0526c7a205243c602a5e105326d8816aec1b3040a40271f2089005b86d8c7604066),(4,0x666466166066,0xdb306b78b21802b2fa090b70c201424a1d0091933b6e6e91ac18a6200bc7a52)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
abbrev c10g10 : List ExplicitEntry := [(3326536,[(4,0x500400100000,0x23fa57903346013209ec00e1019827c8c203420022c1fb0801c99ee53989b7ebde26db62e),(4,0x510410110010,0x8c57ac78001b2cd409d94319b006d8bf211b44d8a1b7d41091f601df3a093466db001ce7febe),(4,0x540440140040,0x60fd6a0e20868fd3c91ad6b01886218cdd894d83650c00118f2b9159c00302fbc66db43600acbfa096),(4,0x550450150050,0x1433f878d0550dfa604ffd0c6cffa368ccdb064639a0b21b70a86c03b59a1a0f80f90f6),(4,0x501401101001,0x1400207d10d80d943a720a00a6de2228126aa0f94400166decf84118e24b99d6066),(4,0x511411111011,0x302b683608db6dde9b7286a9b6888e0b466a10da2a184896f4b6),(4,0x541441141041,0x461154f3539709e2e6d9fe6c0121fed140062ffeae6d90388690345dbc034eca02325a),(4,0x551451151051,0x196f307cf17280130593fc83046002d3f24d94f42368372a68900562fa32),(4,0x504404104004,0x1280308084087c9300914fec5a05c7cdc11cc02497bf3284332139af0f5a6a),(4,0x514414114014,0x1b7a506c898f93062673e10333c9bb5ba32860025df939a222842e8436cc22),(4,0x544444144044,0x26042bfb1360cc1a038012d1a106c5d816600fffd87311896003276a108400131afb6436dbe6),(4,0x554454154054,0x6db448a7e00e21a73920dd04019dcf41536f4c9a8f9b8813f4d7a60c1802af69ae),(4,0x505405105005,0x41891c787354c81bb49064900287fb2236022bfc00082c6c33e6d9a5be350d49ffd18a),(4,0x515415115015,0x302416a0d9cdf26db000b97dea6dda600049e5e0c55dedfbc21b84e9f99a),(4,0x545445145045,0x11b686166fa8134478ec36ea4e67e003c9f46ab00b5e7d0f2f7ee6084117c10ba80a),(4,0x555455155055,0x8013ffb6383740098188f34547a4048dec0009c3a164bcae00142ec63cc3048be746b610ea7376)]),(3835464,[]),(3708488,[(4,0x600300100000,0x9a3c6bdc04db6c53600168fd8b6dbc6140c0293bf44a22fe01c7e8dda46fd007271a02),(4,0x610310110010,0x6433ad30db51a9b000b8ff90b5b200016bbe531e1de8c9604994f433501fe9d1c8c55c0e1042),(4,0x630330130030,0x1844fe641068359078bac0040ae82f6836093002e16cff36d5eb02809b600920e8e6),(4,0x660360160060,0x509e02acf00045dd18296f61834d80e4334611b15431b338cd14db374945cc0ad3a060a001d98ec2a),(4,0x601301101001,0x30d82d806713a53084821a08bc0e1052627e3cc0ae9bf630000d85ea300117bdc2),(4,0x611311111011,0xd6ae804b3710f85b6e0c353ee502384f5c016ce926c0150bdd262a83462201655ec93012bf4b303d5b000685c84a),(4,0x631331131031,0x26c983f3bdbf70f3b016572184d922cad00023f7c0db26181f817147b166c0a021d80a),(4,0x661361161061,0x212253ec475d601d5e107a9a0c49ec026c0adf3a1980963dcb989d434336d9a),(4,0x603303103003,0xc204b588e8b36c598601bee8ad807dac0010ff40332118e62f36e9e35afc86ee61c2),(4,0x613313113013,0x60356f64c10323a6db6dc1b907449c3783de6006c5b0230018aec334c08ec6b80098005ada02),(4,0x633333133033,0x25560194e800014a7b03617c04d8f11fec81b5581409c000fb7425313183266db60db000a087ba),(4,0x663363163063,0x6a1b16db2330c7a01880713ac066e02551e3d15101022d80275afa5b6dca000c07a62),(4,0x606306106006,0x2003737d3403b9c006dfa1a251c86c4db055cdf444306c7a8dab4c4103604cdeb4b498957dd8001545e27d006b88e816),(4,0x616316116016,0x1382262a602d71ed4d8007ede0894650748f38e99c8403e9f23a),(4,0x636336136036,0xb65cd4a0c6aae3a130be18030fe8a10de350d91e3cea1eb046afd39260015df8a6d82),(4,0x666366166066,0x360a8fd80012a6806a1136fc426288d873c13f480a9409904617c00232fda69fa)]),(3577416,[(4,0x500300100000,0xd000099bd82d80660af82a1c900542f0001e77c26036ff000c5fa3a8600324ff9536b081342209f401387da85a),(4,0x510310110010,0x1101c86dd2919a6c04a053e4a1b14c046b3a191800407edb27150b98bb74e),(4,0x530330130030,0x133369c6e4029f5e760ac7b17803917a384360014a1e6cc4d7a60013c3ca6c0eedd40c7fa41b00ad57b536cc0a),(4,0x550350150050,0x4d89b0002f9f866dbe201066a06a6f16deaa006c6f646d472),(4,0x501301101001,0x6c00c8fdb880af1d00c60c00fe69e46c011767ba4266d4182836f47aa8003f0e8e360f47d1aa),(4,0x511311111011,0x46c0f35efe0edb6c536d800e27d88d9290642004d4c2014db3b6827469b63f469d802),(4,0x531331131031,0x86cbaf7600099fb5465966350670f38c0109743066142343d83e50602985b9071359f2030a0c0dcf6e80254f01dc4e60e6),(4,0x551351151051,0xdb0003607d90a014400f9bff8136c108002127db9b24a609a6e00091795b1024993721ae),(4,0x503303103003,0x35e74686ca0486fb90d19b6d93022f737308aff48440685cc1ab0b40ba81a),(4,0x513313113013,0x68017f2770e0aeff609fd679064db6ecdb0793c7981d2301f71fa34a00292650431b5cf00c3bf80002f9e1630004643eee),(4,0x533333133033,0xd80ce11bd5edc301f1e81543000449eecc829b60002caf23993019ef434db6d9410a54df9e2),(4,0x553353153053,0x220872000308c0002c7fa280e357403cc3e1db0ab60383cd2126ec370721ab1c80c80010b1f881ffba1aa),(4,0x505305105005,0x11b84e809d7d3a0936c015a37926c00ab5f466db008a5e412c86046dae4354e028e86e8034f42e00403ea06e),(4,0x515315115015,0x1019a0e6c043c4d0000201799801669e89808222f206205954c00153f4a4c5a93a3c581b56),(4,0x535335135035,0x200340ea0070fed1b5064d80495d3d36a059003bafd24b000fa8e41591839bf000b57dc9b56c0e79a2),(4,0x555355155055,0xdb706dca5009355edc80b29ec59a850d9dc022fe480a84001305f5306887a81a)]),(3847752,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g10ok : ∀ e ∈ c10g10, c10valid e = true := c10good c10g10
abbrev c10g11 : List ExplicitEntry := [(3720776,[]),(3819080,[]),(3589704,[]),(3702920,[(4,0x600200100000,0x1b0007dbe29655cdca2c7e00316e00027fd10d06e991813acf188fd9a40000869eaa0105167df2),(4,0x610210110010,0x2302c76bc260c75c00595800052fd68430003e57f6281b1480c893000704ea5820f7f769b02d26c2025186f4a1cc1ca),(4,0x620220120020,0x9b6d9143027ddf72a401ca5b810863065fd8140800129fdca43806ee45b10843003aebd8d801f6b78a),(4,0x660260160060,0xdb6028346611d4fa00c02054a0d834f91f42369923dc746461bd5e419a),(4,0x601201101001,0xca0e788ef2fa91b9b9bb36c042e9d0588c0aa69d29ccfb90d59187041fd8632f1061002),(4,0x611211111011,0x90600517c8b702dc65d3d323448dca6ec0082213d829ee80085bdd36d87605c001b1b9d2c01997800294f26),(4,0x621221121021,0x26cea8eba1813669b00020ffc096f600b9f5819a447ef18001f8740b36fd36000ee7fb91b2812),(4,0x661261161061,0x1002f3fb0c01b11e94c249ef0001e29fd780419e60074c9e88c5a02fdca014d82),(4,0x602202102002,0xdb30c87c998314c05b6fb60f6c0248fdb14103003bb7214b506909ad5008cd7bd800d2ba72),(4,0x612212112012,0x180142fb136c829180f5006081b5500163bba19b000b67d440153b3404db626caf77307ada5eebc0002a5fd2),(4,0x622222122022,0x28001f4fde36d01d7e0d09f3a0c54be88b6c1d89d0299101bbb638955e950e275e00028bf22419b0db02e),(4,0x662262162062,0x360238380030fbb830c1cf3ed126fc21b028f19e8898f7302a4fd026010fb60407a6c7fc53000131f43b50e003fef422),(4,0x606206106006,0x6db836d18c364613c75ec136c805d889f416e8102a76099b4435c60002e8ea24002b931fe2),(4,0x616216116016,0xc5c4ba1d192bc7002d97402200317d1dc8de299f5af800551d6624766001097402604b0680627047326),(4,0x626226126026,0x6d800b269fca832d87938de200a73e64ea00143ba8026db27370780585790232310773c0011f5a8610002c8f8a),(4,0x666266166066,0xc623801c97a24c3b7ef39480ab5b80010a5a0880030aaf87f3601afc0fecdba064da02d211f20861ba6)]),(3571848,[(4,0x500200100000,0xd872d6004c7b186e932369c0089390f36d915df36246015593e0f340005b3fab6dba),(4,0x510210110010,0x106db7a83271090d90dd9b04f76743368c5d7ec66c23329b54bdb444973d0d1186daa80852600288e806),(4,0x520220120020,0x5000713e43d618065e7b60941b744c01213bc520070b8fd27be801b414f7498000d1ffa26c00028df46),(4,0x550250150050,0x40e56f37460c000bc6f24436d9a8160bd18a1002187c000b3fdc9189e01430e853030819d9601a),(4,0x501201101001,0x1860b069a1e8249b1d91ae80d0090d7083d841825b913fe6dd089b6174e768e0db66),(4,0x511211111011,0x1065ae649b6f99b065273a4e8bb80196f7ea9b0006d3fc980e57d0e5118001bb0ff36c24073a02),(4,0x521221121021,0x36dbc43a6e73a18352002e313f1619e7000bd5fb136c1789c7a1530c14eaabf90436ce),(4,0x551251151051,0x109063581d108c2388fba1911800267f72d0017d8f93e6d811b0530019c7e0c04bded9a),(4,0x502202102002,0x8c60ec58000b93a82bc713cddb740db0d9969062d30a0478f3ef594273027059a4066c0cd44eff2306c0236ade01837ae),(4,0x512212112012,0x1b408c20743c518001a57cd8c4dca0228474a3b0016c7f5a65c7968c0c08f7e81660b0384eba2a),(4,0x522222122022,0x2d3d00007f7ed4f7e8dfbcc03d1fdb61047500133c7239b00443c8b6019f763d9927e8000903d021b2),(4,0x552252152052,0x1a878b6c000a2bdd4c26870d2094953fb266d8000d03f63a2c206a88db0686db16),(4,0x505205105005,0x302e19e0001fef87462aaaf8001653b5236db613eb400118de0c8c0131e98a3524adb0cedb001e37e8801456100a),(4,0x515215115015,0x647e8007b5f68c9801e15db1830d8000511f0f317d19d0022df8502a3ff601eee844d8a),(4,0x525225125025,0x1409204ba5dd0244297f2ef229ec5bd086a6e1417cdcac7af5ed80436f920c3be7ab0e75edd2),(4,0x555255155055,0x31151c86fd6d8005517e99b60056387ca9be46058022ceb9bf64e96c424ce0017e7da036)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g11ok : ∀ e ∈ c10g11, c10valid e = true := c10good c10g11
abbrev c10g12 : List ExplicitEntry := [(3674248,[(4,0x600200100000,0x4db6d93000ea3af8a470fcfe7507e4310c803c1ec625005786e60d936c1309d7896d82439b0000e13436),(4,0x610210110010,0x62bf057e2b00061e1c808181ffa9795e4793e81d9b70a84c704cbd369c9b6d8940e89e8776a1b86),(4,0x620220120020,0x1b001307b3317015da004de044ca184061c5f010a7a5c427cf5054ebd49b0a8c1ac0c66b79c2),(4,0x660260160060,0xd803c19f8bd0050270001fdd8b4db02a4edb18c0c57081b366db64da7a1b24d8006d5fc36e81da),(4,0x601201101001,0x14000043fe66c0012877ba6db510d807214f422464df73000409b0a5e1c8000c8fe1f10348bee0d80033efb2),(4,0x611211111011,0x100181af4473480243f90c00c828f1494029e0c7b41c9d0669d9800106ed8042c0001b47e9f3730c8b4cf42a300005b978a),(4,0x621221121021,0x6d8000d87e446434c8f0812e86231af8d800aa17d0ca183ffdc3f8a006d38010668abc8631b200003d6fca),(4,0x661261161061,0x6c035cfe2200583e1013340011373e8cab87bc0004517b38b65ec0236f21ab6db78fc82d86e1021386),(4,0x602202102002,0x6d906bbf98930008cbec890251e4ed38d8000edbcd9b6d33bd69a02c5df180144dd0e6c3443b790691b60003f6f36),(4,0x612212112012,0x6c4ab7ace4510b79c04f2da12306cb4ad5dc26c34d4bead41d2347c5fa4ad9010db6f46323276847401300020cf8a),(4,0x622222122022,0x26014387c831eb7072f4801d75e00031dfb9236d136c994082c57ff208f36db55b6dea),(4,0x662262162062,0x3503839f9b52606c16db609ec879095862bae66503165000079ff298be97b629069b56),(4,0x606206106006,0x2be7cecc300b30b7ed384c87b000abc709b6dd2300e0980497d28d3c3158f4bc85dca094803091da22),(4,0x616216116016,0x139536e8acba1a936dd330c00ad60f9a98252bb4001636dea6dd2),(4,0x626226126026,0xac1d1bf39842683d4112010bbc2db841481b68190802e1003e140425c0003fbfda6c0a92c00212e8b4436aa8853c8e),(4,0x666266166066,0x18161cec1181838d4391836077a97bf210f979cbf20b4fe7246a67935054db42f3f99180aeda02)]),(3743880,[(4,0x600200100000,0x6c0032df2140036fd864b40264c643e26cd300de3d906c5f0130b7ccc88b61b7ab6dc2),(4,0x610210110010,0x181137da3bd930a42d21e6c54083614cc314c0893c02a579f16c07ddf7ec9b62c856d8008135016),(4,0x620220120020,0x6c166fada0674002b35f6fd300b2bd9183c2fb629b62bbcce87720c0ab4abd8f367b65320000d56f3400c9efb86),(4,0x660260160060,0x4360fcde3b006200055c7d130edba25436a9b706c0257e000aef4063064a140fb0c640010fb7901a),(4,0x601201101001,0xc0ec3c00ebb57e16c3ce9f97d9f2300b1ec301dc6157edd11d3680003a7fc48c1e5c0f1a8c00583f92),(4,0x611211111011,0x1b605bfcb98d8080d7ec53179ff63d46d5306003c000c31fc2032715bd83e27668cc30303ddf50e6),(4,0x621221121021,0x500102731b001b2fe4903bf321bc44286280281e70002986a046029bf80016573a6c01795f918a6ad418a),(4,0x661261161061,0x6a1b030fa004e17a3454db0005e8bc19859969d089b1034fc0b7811e7ad8a536ab6009041f56),(4,0x602202102002,0x911c86d9102f4dc8e18362a304bb464384d34360cce57b64a400142780030e5e27bebcdb66),(4,0x612212112012,0x40362f6000118fb9b7201c6bc6c0246dea3fd986aa1b079388fb046ca72da334c02144ec6db466de14d3406),(4,0x622222122022,0x70b7426e803d06d698b47cc80f8cfb08320e7c06001b7bca0067403173bf40060898537b74be6225b9b5329ebb982),(4,0x662262162062,0x4d8008475f14192763d8d9b580114aec12d8000fd7c22eac0599cd89b606d319b06980883e000605fb5890630014ff61ea),(4,0x606206106006,0xc1bf7b6421eae9be008cf7684ce7817ba3421192870a7ec144c9e01f4f506c930755e0013affa9b6da2),(4,0x616216116016,0x36d4e038e7db66460739b4821b6248a0d1520c3480171bad8c360ee6234b30d87381600040fa1a),(4,0x626226126026,0x2304830f3f66cd6ee9ccdb6dbb5b0a70fc00083fee6db04128e0118e8edb6002c96faa),(4,0x666266166066,0x1300152fd847a9af123000dfb683cdbe48d007a9bf21b6e16cc737d1c88d806606742)]),(3842184,[]),(3686536,[]),(3326088,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g12ok : ∀ e ∈ c10g12, c10valid e = true := c10good c10g12
abbrev c10g13 : List ExplicitEntry := [(3670664,[(4,0x600200100000,0x16ae800586fea48ec86c5100b8dcd9a8600428f83260052c6c31940002750f87986005b860001d568ab41a681cee),(4,0x610210110010,0x4b3b218880009f47e223000d36be98611ec06f04e869a1e4753f10f3ba15f1c8bde6d80ddc5c832),(4,0x620220120020,0xd800172f88a180ca47e411077380599dc0d5f9410b7060ec7ee8710cc2842817c9a86050e730637fbb6),(4,0x660260160060,0x36cc09ff95a86017edf4054db6dcbd6330cb9b34a0db5040c808fb8399f3425cbd6c0083f983a),(4,0x601201101001,0x65d7e6c31536d93884426a05500438bc0005cfcea1405a87e3f6a1c70d0a3ba802),(4,0x611211111011,0x806fed8f10c070e6fd508003c5e84360055d9f291800871e81e36801e5df40736c10b1f1d02d7e1780006c5e2e),(4,0x621221121021,0xc0d9b5d1a60935cc116560260e7c641697ac00245347ccc1925fa4db0000f77c5286c4cc7a),(4,0x661261161061,0x101353d9ae06d9336d005902e608b0911d0da82017316ec1d9822e85b10860c8462f3e3b1946f809fcd1b2),(4,0x602202102002,0x400216ef06db0000917d936e8c14d58005fbb0cf11800c0fe907b3f012573f5528b4c07a0004483eee),(4,0x612212112012,0x2a530210600101e844703354ef41b162b800098fe1606863b189b02405cdca00acc69ccd37e506016bbdb96),(4,0x622222122022,0x8c0285f7cb6dd3cd800bf7cd3625ab3c690c4300039bf70c70cb240e560d81d8eba118607d832),(4,0x662262162062,0x46c0d589d791b0008e0f9a2030fa6003b5ae336dba58266e90db84d809b0e8c94180494278b60e377a12),(4,0x606206106006,0x28012fc694c836c92039c702db6dd4d2124dd4c4541f13469900013efd9a),(4,0x616216116016,0x20003b6f908c936df8c378cdb2531842c344e8c4db06),(4,0x626226126026,0x21b036c123016ebcd4db60b6025bbe0001d8692fa36dd36d80fbcdeb0ce7cc18a),(4,0x666266166066,0x11b6030c005b978215de4311180c89580009eaec7cda8144fbefc0b6e0e6beed411872d73f3a112c867a32)]),(3740296,[(4,0x600200100000,0x36dbe42940d0120c82680009017d120c9b0008c7c4d394c24af37583f65a0a),(4,0x610210110010,0x5060022c4f8943728834c025ecc2137a9600edb6306a7b7444c0e51f0003c5fa7215a),(4,0x620220120020,0x100defdb6020513f7ed8a9808847e81584374db6001979fb6db67340120db0dca1a3ff0011a7c8e),(4,0x660260160060,0xd856a9f0005da7d0c0af01f78a600057d7f4c1f87800afbfb730039847b3269f400064afa441c7a40a109ba),(4,0x601201101001,0x325d4f00115b84db6e886db78203ef6d1826c00709c640350e854d86a517511b0b1cbdda12),(4,0x611211111011,0x804293958eefe0a71923ed4dbc48c19b096a8f478abb4720d59b985380f3c650354c9d876),(4,0x621221121021,0xd901ca4f670a792d1b858aa1b00156b0801142fc9541bd7601f360046c9e04c1286c4a1ca),(4,0x661261161061,0x20624b80075cd408c9a23e6691bd32c2ae6295d4e0125d1d2219a6c014975ff190008e62f66),(4,0x602202102002,0xa00006e07c4d941136fc8c9f0003f4fb94d368db6119976d804fcc446300354fbcdb6db2),(4,0x612212112012,0x1b00039c3c03bce6000aebf46236a2307db04db74200094fbdfbd36e8d80124f42a),(4,0x622222122022,0x26dc9b026c6f7ac401ce6f64a1814269acc781e00bc3800079fc469e5ac86e9e483822dc3c861950b9cdaa),(4,0x662262162062,0x9b6cc2f19b21cb84368a3600284f443a8780112742864190dbc79b001c4be4c6bb904017b42f3a),(4,0x606206106006,0x309825f666b00001a11f29802766000935c6d853dbedb3364a10c00fd3940888db0d2f676986c14002),(4,0x616216116016,0x60db7686c032def61510db928286c98c1b63655cdf9e3308b2c5f9b9001b7bd9a),(4,0x626226126026,0x10c2ee3d1ea9a1045b6d1936d898230e008698000821a0a506d8a50360023acbcd30788af0001b6fe10801ddf001b7f62),(4,0x666266166066,0x640fe1bf321003f91d0ccc189e3de9812b5efd20003fde26180088af74c3608ae47cc182c1780466e000227f42a)]),(3838600,[]),(3711624,[(4,0x600200100000,0x1a8ec32d036da34182b750c6c25d9d3d31a60e8c1a010bf58418e12b320011fcfea620000a94f76),(4,0x610210110010,0x50087f00407c69967a1b6cd981a07d8001927d36c1c968dd494000d02ff0280001c4fd5a6c415108c1b0817eb0092fa81a),(4,0x620220120020,0xd18c3e6576a6cc5a4c00994ffb4003dafa0b507b936000a26e3618db003fb9833412a1c006bcd016d82),(4,0x660260160060,0x73873a5b6e0663870000fd7b13619c5bd0c980125ff693006455fc16c0431a2f4536d82d8006947f2),(4,0x601201101001,0x6db3431ee6dc2c8000713fa18df3746dba17ce801065b0000679e2e9243c0083ce77c9b267d195a85bf609539aa),(4,0x611211111011,0x60c000181fa8a0d82ebf23a39cdb2368d17204641a9e7c9b600678ec0cc79ebf60001c7f83e2e9de012b03d98a0d82),(4,0x621221121021,0x367ae8fc0009b6cc1c43085cac00134fd6d0b01fb4db74900f17dbc536c0085fafe7f9180247bf236d8a),(4,0x661261161061,0x137c614c3c021b5f45a4e05802d1f40b6c1bc918000fef4264c5ace4321a086006d73f6fa607d9fb66b007683e816),(4,0x602202102002,0x409731306306c3266355660045fec86eb02547d059000700bc195318006adcf1100edbc005237ea),(4,0x612212112012,0xdb6000e84fd84e46c2a6db336db64d436c8c27ddf529095326000da75026d800192792),(4,0x622222122022,0x6dc99398fdba00120f30636c2021b03e180290c395bfbc36da2607acc00935c62818047f8201a),(4,0x662262162062,0x30118f80108ebe421b6065c9fad943371c03d09863f7802437f93e50db7e9b6d9a180f21b60480015617c2),(4,0x606206106006,0x320fb0040073c5b6002dfd7bb301c8dcdcd800270fd42139b62c21b6e1603ac6c4a),(4,0x616216116016,0x6db0001913e4db608c1812c6b621dbf4c1477fb236db342d6d1f9b605bdfb7da),(4,0x626226126026,0x6db180c9b434c25668c6d83925d6db6c2701ad8223df00a0700047fd89b6dcb607ba1c002c01743e),(4,0x666266166066,0x11b1317d3f000d5b9da01f0ee040b04e84c4ca3e1303607b74a600678e80300518ca006)]),(3580552,[(4,0x500200100000,0x6c5241fdc1b0061af60130db736c5c21808688d38dbc621982fde8000089bec6c80e),(4,0x510210110010,0x4206af70ec3cdb052fd57a934edb2f3c37d0066db18401fd41120047bf4191b86),(4,0x520220120020,0x6c31ea8c000270e24d24b5d1ca6c1071f66edb01b56c00150bda88d800caede630d8005cfed928001b47a09fa),(4,0x550250150050,0x302700a39ca6db00193bf44c3024bf800a9bffdb6db14d81febb4024f7e40006bbe0e6006a1ed9b6c142539b2),(4,0x501201101001,0xdb013677d28db4276243b08a6c00221bfea836a982b9f403321839dddb60913378044fcf88027afb36),(4,0x511211111011,0x3601fbbde98188ecff09b003606681c2c0db25200bd1a3db36db14240681769de9583327001446c5a),(4,0x521221121021,0x6c02d5e420024ed0d6c1649b8003029e8402c0d09f36c048c9bd0423da5672831b6db17db6b026),(4,0x551251151051,0x4db15b6de3201653680a36de29b688923d299025faff083d60c022b48782),(4,0x502202102002,0x4001c25f036c2a3394e8491b6d1300f936fb4362e0131e8ed4000837d18d98f46fcb80b005eeea6),(4,0x512212112012,0x1117d3a377364941c00a9b68ddb6db6ecc06c2d05f843680ff736a88c001a1781b1373e73a),(4,0x522222122022,0x2d61cdb04c3248c006d1fd5400783d19840004717e865044c3c4264380017ede07100035a7e2),(4,0x552252152052,0x100395b8002ed3cd1b091c89bcdf9b6e51c7e43684c0afcde96cdb00c6569ecd8d17ba1e),(4,0x505205105005,0x21b6f4cca3980088be801a6ed24b58024ee669b60a086001d5600008ab9d60fefc0c2d75ff1e6c0029ef89b3f67b0026feb4e6),(4,0x515215115015,0x1b6da9b62a743800117fe80d3096dbd8240043f9fca4010fc7610b01f2600294d8d7e200008dde86f6b7a0475046),(4,0x525225125025,0x3003daf766db0001337e08c8f21b43600300df8a23000595ec6d8057e4fcc7f8860a4aed058c00d02f60000fd7ade),(4,0x555255155055,0x36d9b43001337d120080fdb15004ecaf42a6d925fdd41ebe6629606a3a1a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g13ok : ∀ e ∈ c10g13, c10valid e = true := c10good c10g13
abbrev c10g14 : List ExplicitEntry := [(3752584,[]),(3850888,[]),(3736712,[(4,0x600200100000,0x36c8436c3c8e1fa1c9d1436f510db236dc29817739908c0003ac78a),(4,0x610210110010,0x60d42f800418b4b5b78f980f56e80321a376396db1313afcd926103fb6061ea77006),(4,0x620220120020,0x61b02011cb9941ae1b0b0800002ccf25191e37c00128f40330db001e17ee9008e2fdba6025f9ed0c360b9febdea),(4,0x660260160060,0x26f110db24db6e825ee00625be536dc9b017d9c000f5dd092301e4fed0c07735a346),(4,0x601201101001,0x1360ad0c5686173f900a4baf000042dd4f88f9e05711cc0039d6024be8c9b606d80006c6fd78802165e41944c92882f3a),(4,0x611211111011,0x4499000581ef910000b57cd31364c010b35025c8067459cecdb0001250fa7ccd34ce0060e37adf0d3b01026503f060dcda2),(4,0x621221121021,0x1b183980ab2e854c0704f600b600423af9a30d510d8e0ff36d82980e5bc00184b2192),(4,0x661261161061,0x6c01f3d5fa020600babd9260c0beda1a0357003edbcac9b00024907eba5dbc58003bc391f8400950f498b27ba812),(4,0x602202102002,0x1b0063f698642a8b7d088fadc01959c000679ceac024ec7a18a32df6db1b00055c9f09b00de3d9a1664f9b2),(4,0x612212112012,0x4001147e691929008298a011b6c00089bf8a0d3f90d4da76237c4aff00133fb36),(4,0x622222122022,0x30022ffb6d9210e1230002ca6f37d40035dc901136c00bb53fce4ac4dcda2602db8ec3746c002ca792),(4,0x662262162062,0x201623df2984c424f4226c503739f427a0085bdcb10d8012d8fe6c125fdb64806ddbc0f625606000fc73a),(4,0x606206106006,0x981439eb4158a34cd1e26c147c33a96dbc440058fb04c8003173c9382b1d580013fb5074c1b16),(4,0x616216116016,0x2033a0002a8fd36143ee00217740221b51804fbf000917c1d362a50f09bb80024d7d69283771bc001d21b10306c00b0d782),(4,0x626226126026,0x32320b00367df10801f13fa190020c6fba5090164dcd6004947e0050b87bf36dea21b7301f4fdfa),(4,0x666266166066,0x61bd202a0bfa1931040fc00c7bdbd5e247720d9b20032de80345624350047b2dc01e86e88a194fbd321ea)]),(3835016,[]),(3708040,[(4,0x600200100000,0x2009e2ed049b001cf9e0a6db749000c5bbd5260046af836c02980bfb60f1bc02173d045fc099b61e2),(4,0x610210110010,0xe0d806543b841a6dfa71ff5bb8000461d0dec1b59300041434c66d807a7d75184ee980187dec5b6d91d6ccbfcb4e56),(4,0x620220120020,0x402291d0c653a6e86a1b95430006847933600fb6fdab183e44005e673dccc1a),(4,0x660260160060,0x26c05a9a1f036da26de1b6ca6c03c696bddb03841801aad90e59b01b7b99a6d9a),(4,0x601201101001,0x4c00113fa1843e30025679c261effc0020cf8918086fac1005460a960026c3d83b6d807833ec0936dd188319457481ce),(4,0x611211111011,0x500163da8008db44401357e000cd49ee5051efa8600f7cec3a3036d9a6089d600118f28c00a897800094fc6e),(4,0x621221121021,0x1b02183d1e0200ed87db2c15032182c5e70d1536c000234f7a41427fb0ecdb9260221a0792),(4,0x661261161061,0x1bc0d8e4ec007a9e86c91809e537df936a980f737bdedb6e96001e90c001d4ba81b6d800cc1fba),(4,0x602202102002,0x3600aebe835001a4b3d93064af002481f776c1ba7c003b474a6c0222e87290c0049cf833084d7801c2ffc1f6c05dfda822),(4,0x612212112012,0x23289b2fa0c64c79a29b15e280fb51596437491200141b353137c6c00187ed2550c01d7d6fda),(4,0x622222122022,0x61e4ae00130701963c60074de94800023f3f4958f90f5fd436db636016029bc52810752d3625ea1b56),(4,0x662262162062,0x36060abd9043006e0fcd4db76c568f800a23a01360014cdf250db649b00281d7a8c87643000a97faa),(4,0x606206106006,0x60983d41488b9e2740c0009b3fc360a1fa736c02dcb0004876612593f9b0667990c08043d937b31660e7a0a),(4,0x616216116016,0xd8028c4f11800ab0b580d368d8cd2a37a840047963ddcdb30929c001085a1956b40354360002cb752a340bcbcc9980014bf93e),(4,0x626226126026,0x1b0020827a3b0abd38002d6e60449b454364c0192643c08009856000332d3d280070af7dd3600316fda),(4,0x666266166066,0x48001596804097e0c864cd9d000d8116fc81b18360026f73c09047cab4c64da10073478f66e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g14ok : ∀ e ∈ c10g14, c10valid e = true := c10good c10g14
abbrev c10g15 : List ExplicitEntry := [(3576968,[(4,0x500200100000,0x4837c483004837ffa611a7b6a506d8001bd7f08a0db86c5c52c005b1fd29b00128f79433e),(4,0x510210110010,0x360a532a799842cd00006dffca860c923001a00f82982e79cc00020ff3185a4f307e6064bec004c7e031dbcdb2),(4,0x520220120020,0x4001775fe18243cf000204dee88003abafc1816a3c002cff8b2033cb8003aaca0f2374e00a50d099b0d77b5062b0d0643cef416),(4,0x550250150050,0x6d91b016b7b14db6d5b184271cfc0289e68cd6c817760e57360059d3d4ab93218a),(4,0x501201101001,0x40037efd9100d2b38001633d29364280025c379221b6e600479fb0758349ea4e0002cff19b10f63f4a),(4,0x511211111011,0x400cb867f43184260a367d09a14d3190fd304cb600378d1c10104ce3ec13438c0c26966db000831782),(4,0x521221121021,0x36ec306ed4da88608e97a1930879d00021cd7b8c1b40023eafaa122f0007e3d8c00ad07dba),(4,0x551251151051,0x4d148f0180008c7432c7c86f1283720000773ea88000461f57cd8051db44580460e0043075223062abdb445b6427bab2fa0a),(4,0x502202102002,0x4d898caa7004d939d36c27cbf9e4153807c01b27cb0019600004f7f8052790000c1bf866c00c869f236132a7000275e4192),(4,0x512212112012,0x186187800648e405607710c0003edd0150198ef396c1e6ff7a992a4f001a4350c311813a6b500eafe8216c004304f36),(4,0x522222122022,0x26dc181db68c5985867801f207cadb123214b6251880a384f313649b6cc4306),(4,0x552252152052,0xd89edbf3420107f9840483f6f8127e8e900086021af8000dfba115423ecb59c4a003ca72b10d80276c4fb26c0098cfdf3e),(4,0x505205105005,0x26401e81c1c8111b600091dee98503626c002f878a740db6c9b708c00545e000593b04a80ba0b00188f62),(4,0x515215115015,0x6c03f1a5a872602d5c005a7cc9e6d8ff8de876b6032d6d35a802c81c000d2bd811b6c54c002e5be0b4285fa73a6),(4,0x525225125025,0x26ed6059fe001e63ed9b6da9c6ba7720a9b406db566db6db3418363aaa78be),(4,0x555255155055,0xd83ab85d8371009343d0a9b6da90116f800ce3b169b0ded7d26c00161bfc971ef800b85fc4464c1a25a72)]),(3679368,[(4,0x600200100000,0xdb60b043cdf622013568d431a3db608f3b803a1d5f0f0455a83a4655c0030bfd23000dd27aa),(4,0x610210110010,0x202335b08269bb0c009a18bd9f8c01a3f9a1b6c0c6f839014db6650000f1bc53121a465d0c823efbdd2),(4,0x620220120020,0xdb12b35bf4b149f3449f2a0c6003121b0809196e4006cb3000179e826c000ec4ff481006e001237a0940126bd8a),(4,0x660260160060,0x460001e37930555c0085fcae6d8010c9e858b3800cff000227f2016460193bdd06001797dbab1665fda095180a8653dc2),(4,0x601201101001,0x2304bd657bc683330000520be9e605b2f62b6d8b0aef47e91b7450186653e84cbb90c162e1d1ca),(4,0x611211111011,0xd39365363af5064c838d689a0ac04ebedea20002ff9f26c013ffb04d83641ae0791f361b2),(4,0x621221121021,0x1b6d8d8002327f0c2000aac1f2242980cd8c000f0dd49400d43da1b20565cbda5b9b6ecd36b28000142fda),(4,0x661261161061,0x10ceb73e72911ab43580004b1a4a6db64db6000591fa48db6023609b6c01877d0a23000b3fdca),(4,0x602202102002,0x3000493d849b6d1cc0b07e4185e7c0004417e26dbc283029c8df6a9b743d3740a),(4,0x612212112012,0x11a6860044c8b41581ecba3e66db70c80009663c5c9b138574c3d493746db76),(4,0x622222122022,0x840005d83fdf36db6f1e6c0024b5f8a82c5fe60c530d517f68d8028875f44d9dc23b507254c103e50366e),(4,0x662262162062,0xd802fc8bd49279bd4c300030ff81503600ce3d43d360a7f1f4524a0f20f510c005dcfb3097d98005a01a2a),(4,0x606206106006,0x36d82d81ecf0801a60052fe0000917d520db34d8c05300168effd53060db6c0022f67da),(4,0x616216116016,0x69ab4a99800203ec126d8347e13a688001b378a6c15adf8000c23b4d802b2eb43fefb76edb001852f92),(4,0x626226126026,0x3701f38fba14d80080ff56db6c043168f81b003524fd26c02c9f689dab400de5efab360732bc000492d0cd06d8a),(4,0x666266166066,0x43078d730a4d801ac95f2cdb26d8ac000a8bb006dbb5362936c0065594026db04436c13021a7b66)]),(3720328,[]),(3818632,[]),(3589256,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g15ok : ∀ e ∈ c10g15, c10valid e = true := c10good c10g15
abbrev c10g16 : List ExplicitEntry := [(3704456,[]),(3573384,[]),(3675784,[]),(3774088,[]),(3745416,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g16ok : ∀ e ∈ c10g16, c10valid e = true := c10good c10g16
abbrev c10g17 : List ExplicitEntry := [(3843720,[]),(3716744,[]),(3585672,[]),(3688072,[]),(3786376,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g17ok : ∀ e ∈ c10g17, c10valid e = true := c10good c10g17
abbrev c10g18 : List ExplicitEntry := [(3327624,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g18ok : ∀ e ∈ c10g18, c10valid e = true := c10good c10g18
set_option maxRecDepth 50000 in
def c10rows : List ExplicitEntry := ((((c10g0 ++ c10g1) ++ (c10g2 ++ c10g3)) ++ ((c10g4 ++ c10g5) ++ (c10g6 ++ (c10g7 ++ c10g8)))) ++ (((c10g9 ++ c10g10) ++ (c10g11 ++ (c10g12 ++ c10g13))) ++ ((c10g14 ++ c10g15) ++ (c10g16 ++ (c10g17 ++ c10g18)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 19)
    (selected : c10mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1)
    (hrange : 4540000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=9) (cut:=7) (depth:=3)
    (prefMode:=c10pref) (by decide) c10rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c10g0ok c10g1ok) (goodAppend c10g2ok c10g3ok)) (goodAppend (goodAppend c10g4ok c10g5ok) (goodAppend c10g6ok (goodAppend c10g7ok c10g8ok)))) (goodAppend (goodAppend (goodAppend c10g9ok c10g10ok) (goodAppend c10g11ok (goodAppend c10g12ok c10g13ok))) (goodAppend (goodAppend c10g14ok c10g15ok) (goodAppend c10g16ok (goodAppend c10g17ok c10g18ok))))) hp hl selected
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
      have hb₀ : (signature ((Nat.digits 10 p).take 1)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4540000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4540000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4540000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4540000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4540000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4540000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4540000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4540000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4540000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4540000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H2_R1_H2_R1.H4 := CryptPrime.PacketNew.excluded
