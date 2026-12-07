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
def c1pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (1443110 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 3533000))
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
    (hrange : 1443110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 3533000) : p ∈ ([] : List Nat) := by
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
def c2pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (1443110 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 3533000))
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
    (hrange : 1443110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 3533000) : p ∈ ([] : List Nat) := by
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
def c3pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (1443110 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 3533000))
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
    (hmod : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 2)
    (hrange : 1443110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 3533000) : p ∈ ([] : List Nat) := by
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

def c4mode (k : ℕ) : Bool := decide (k=5)
def c4pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (1443110 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 3533000))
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
    (hmod : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 2)
    (hrange : 1443110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 3533000) : p ∈ ([] : List Nat) := by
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

def c5mode (k : ℕ) : Bool := decide (k=5)
def c5pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (1443110 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 3533000))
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
    (hmod : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 2)
    (hrange : 1443110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 3533000) : p ∈ ([] : List Nat) := by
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

def c6mode (k : ℕ) : Bool := decide (k=5)
def c6pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (1443110 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 3533000))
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
    (hmod : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 2)
    (hrange : 1443110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 3533000) : p ∈ ([] : List Nat) := by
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

def c7mode (k : ℕ) : Bool := decide (k=5)
def c7pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (1443110 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 3533000))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(3048960,[]),(3032576,[]),(2695296,[]),(2793600,[]),(2637952,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(2688128,[]),(2786432,[]),(2630784,[]),(2770048,[]),(2885248,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(2983552,[]),(2696832,[]),(2795136,[]),(2897536,[]),(2995840,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(2639488,[]),(2967168,[]),(2737792,[]),(2527240,[]),(2539528,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(2523656,[]),(2917896,[]),(2889224,[]),(2987528,[]),(2528776,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(2930184,[]),(2901512,[]),(2999816,[]),(2541064,[(1,0x0,0xc31138f9036)]),(2523208,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(2885192,[]),(2983496,[]),(2524744,[]),(3053128,[]),(2897480,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(2995784,[]),(2537032,[]),(2508360,[]),(2621576,[]),(2691208,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(2789512,[]),(2662536,[]),(2531464,[]),(2703496,[]),(2801800,[(1,0x0,0xc30d03a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List ExplicitEntry := [(2687624,[]),(2785928,[]),(2658952,[]),(2527880,[]),(2630280,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
abbrev c7g10 : List ExplicitEntry := [(2671240,[]),(2769544,[]),(2540168,[(1,0x0,0x68288db2)]),(2655368,[]),(2524296,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g10ok : ∀ e ∈ c7g10, c7valid e = true := c7good c7g10
abbrev c7g11 : List ExplicitEntry := [(2626696,[]),(2696328,[]),(2794632,[]),(2638984,[]),(2623112,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g11ok : ∀ e ∈ c7g11, c7valid e = true := c7good c7g11
abbrev c7g12 : List ExplicitEntry := [(2950792,[]),(2721416,[]),(3049096,[(1,0x0,0x502581a)]),(2922120,[]),(2692744,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g12ok : ∀ e ∈ c7g12, c7valid e = true := c7good c7g12
abbrev c7g13 : List ExplicitEntry := [(2791048,[(1,0x0,0x6fc0c0b6)]),(2893448,[]),(2664072,[]),(2991752,[]),(2533000,[(1,0x0,0x1362262)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g13ok : ∀ e ∈ c7g13, c7valid e = true := c7good c7g13
abbrev c7g14 : List ExplicitEntry := [(2635400,[]),(2963080,[]),(2733704,[]),(2934408,[(1,0x0,0x944822)]),(2705032,[(1,0x0,0x231d25cd9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g14ok : ∀ e ∈ c7g14, c7valid e = true := c7good c7g14
abbrev c7g15 : List ExplicitEntry := [(3032712,[(1,0x0,0x309398144a)]),(2803336,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g15ok : ∀ e ∈ c7g15, c7valid e = true := c7good c7g15
set_option maxRecDepth 50000 in
def c7rows : List ExplicitEntry := ((((c7g0 ++ c7g1) ++ (c7g2 ++ c7g3)) ++ ((c7g4 ++ c7g5) ++ (c7g6 ++ c7g7))) ++ (((c7g8 ++ c7g9) ++ (c7g10 ++ c7g11)) ++ ((c7g12 ++ c7g13) ++ (c7g14 ++ c7g15))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 13)
    (selected : c7mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2)
    (hrange : 1443110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 3533000) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=6) (cut:=7) (depth:=0)
    (prefMode:=c7pref) (by decide) c7rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c7g0ok c7g1ok) (goodAppend c7g2ok c7g3ok)) (goodAppend (goodAppend c7g4ok c7g5ok) (goodAppend c7g6ok c7g7ok))) (goodAppend (goodAppend (goodAppend c7g8ok c7g9ok) (goodAppend c7g10ok c7g11ok)) (goodAppend (goodAppend c7g12ok c7g13ok) (goodAppend c7g14ok c7g15ok)))) hp hl selected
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
def c8pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (1443110 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 3533000))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(3048960,[]),(3032576,[]),(2695296,[]),(2793600,[]),(2637952,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(2688128,[]),(2786432,[]),(2630784,[]),(2770048,[]),(2885248,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(2983552,[]),(2696832,[]),(2795136,[(1,0x7,0x184e61f4181bf712)]),(2897536,[]),(2995840,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(2639488,[(1,0x7,0x3766df2)]),(2967168,[(1,0x7,0x684cc0a)]),(2737792,[(1,0x7,0x13d7db5308cf7782)]),(2527240,[]),(2539528,[(1,0x7,0x12078384a73a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(2523656,[]),(2917896,[]),(2889224,[]),(2987528,[]),(2528776,[(1,0x7,0x10dd29aa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(2930184,[]),(2901512,[(1,0x7,0xb00db9d846dda)]),(2999816,[(1,0x7,0x236cc1faf4336)]),(2541064,[(4,0x4310,0xdb5307f87125f10ec5b248db266c012a7d24f49b026db46),(1,0x5,0x4001447ea9c2)]),(2523208,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(2885192,[]),(2983496,[]),(2524744,[(1,0x7,0x50d214680e)]),(3053128,[(1,0x7,0x285e609447b26)]),(2897480,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(2995784,[]),(2537032,[(1,0x7,0x30dba1026ada52)]),(2508360,[(1,0x7,0x34812d82)]),(2621576,[]),(2691208,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(2789512,[(1,0x7,0xc353d87aba83a)]),(2662536,[]),(2531464,[(1,0x7,0x6d91b72e)]),(2703496,[(1,0x7,0x2c0d8adb56)]),(2801800,[(4,0x4210,0x108eb28036d82c09ab7216998252c0c021fd2143847d08a4076),(1,0x5,0x15b3618db16)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List ExplicitEntry := [(2687624,[]),(2785928,[(1,0x7,0xc57909686457ebc822)]),(2658952,[]),(2527880,[(1,0x7,0x21c1b66)]),(2630280,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
abbrev c8g10 : List ExplicitEntry := [(2671240,[(1,0x7,0x607cc4c283b397d0c6)]),(2769544,[(1,0x7,0x36c03107a1007f7dda)]),(2540168,[(4,0x4210,0x105154da0336d824d48edf400c25a2a17ced0419360643566de086dca),(1,0x5,0x475e80cdd2)]),(2655368,[]),(2524296,[(1,0x7,0xc00db8e8262203a22)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g10ok : ∀ e ∈ c8g10, c8valid e = true := c8good c8g10
abbrev c8g11 : List ExplicitEntry := [(2626696,[]),(2696328,[]),(2794632,[(1,0x7,0x36db450d9a)]),(2638984,[(1,0x7,0x18b5cb4736d92)]),(2623112,[(1,0x7,0xcbbcc14d5ec2a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g11ok : ∀ e ∈ c8g11, c8valid e = true := c8good c8g11
abbrev c8g12 : List ExplicitEntry := [(2950792,[(1,0x7,0x306e8c3095d832)]),(2721416,[(1,0x7,0x26c600839e816)]),(3049096,[(4,0x3210,0x18d82e60a4daa1c2be642426dbbb10c9301533904104f9d2),(1,0x5,0x347fb0b3202)]),(2922120,[(1,0x7,0x21b64b03c2e92e)]),(2692744,[(1,0x7,0x12066da2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g12ok : ∀ e ∈ c8g12, c8valid e = true := c8good c8g12
abbrev c8g13 : List ExplicitEntry := [(2791048,[(4,0x3210,0xd805c9fa03f1d83260815ecc61a2670f186c558f78bd14d7929a3a),(1,0x5,0x21400619a)]),(2893448,[(1,0x7,0x2400b03a10a1b36)]),(2664072,[(1,0x7,0x1b7860bcf406)]),(2991752,[(1,0x7,0x1803fefb03282a)]),(2533000,[(4,0x3210,0xd80441f610dd2474e006d9e83d9f4372cd42918a644326a),(1,0x5,0x306f1e852c0afaeb02a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g13ok : ∀ e ∈ c8g13, c8valid e = true := c8good c8g13
abbrev c8g14 : List ExplicitEntry := [(2635400,[(1,0x7,0x31472e8ae6d82)]),(2963080,[(1,0x7,0x1b6c0d42a)]),(2733704,[(1,0x7,0x20210ba2483be5012)]),(2934408,[(4,0x3210,0x80d5b4436cd953de8d065bd0e89029b6088f4c05fb80463a6a),(1,0x4,0x18347105cdd852)]),(2705032,[(4,0x3210,0x310b9d2c46c12c1905a7ce916cf2006c04c2d292011327936456),(1,0x4,0xc199680224fa02)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g14ok : ∀ e ∈ c8g14, c8valid e = true := c8good c8g14
abbrev c8g15 : List ExplicitEntry := [(3032712,[(4,0x3210,0x4649be41bcb4214189b73993500489cfb12a832984fa1a),(1,0x4,0x6800497f89b04523416)]),(2803336,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g15ok : ∀ e ∈ c8g15, c8valid e = true := c8good c8g15
set_option maxRecDepth 50000 in
def c8rows : List ExplicitEntry := ((((c8g0 ++ c8g1) ++ (c8g2 ++ c8g3)) ++ ((c8g4 ++ c8g5) ++ (c8g6 ++ c8g7))) ++ (((c8g8 ++ c8g9) ++ (c8g10 ++ c8g11)) ++ ((c8g12 ++ c8g13) ++ (c8g14 ++ c8g15))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 15)
    (selected : c8mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2)
    (hrange : 1443110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 3533000) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=7) (cut:=7) (depth:=1)
    (prefMode:=c8pref) (by decide) c8rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c8g0ok c8g1ok) (goodAppend c8g2ok c8g3ok)) (goodAppend (goodAppend c8g4ok c8g5ok) (goodAppend c8g6ok c8g7ok))) (goodAppend (goodAppend (goodAppend c8g8ok c8g9ok) (goodAppend c8g10ok c8g11ok)) (goodAppend (goodAppend c8g12ok c8g13ok) (goodAppend c8g14ok c8g15ok)))) hp hl selected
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
def c9pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (1443110 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 3533000))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(3048960,[(1,0x87,0x6da1b0411ef432)]),(3032576,[(1,0x87,0xdb03580a)]),(2695296,[]),(2793600,[(1,0x87,0x60d83a137d9d41f2)]),(2637952,[(1,0x87,0x36c4db00b2dede2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(2688128,[]),(2786432,[(1,0x87,0x800852f35b6d9a)]),(2630784,[]),(2770048,[(1,0x87,0x254f020a47493065cf000374fa2)]),(2885248,[(1,0x87,0x8426e1e264af2a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(2983552,[(1,0x87,0x6db61832e0c7000779c802)]),(2696832,[(1,0x87,0x61811f3da08dc2)]),(2795136,[(4,0x85838280,0xc098e0deeba06cc73f3802043954360026afd90c0d8b50101b29f54d60fcc1e97b9d2),(4,0x57372707,0x6c032c5fa0814e5ba1826c8db6f182061e3b4facc36cd11b93600739efb6),(1,0x77,0x26001a03c8a182)]),(2897536,[(1,0x87,0x5800507fe0db12babff52)]),(2995840,[(1,0x87,0x872980315f6daa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(2639488,[(4,0x84838280,0x183b4b0017cf69b6c9980618f66900024f5e4a4107dd5bf1a9b6d9a6d99b6dba),(4,0x47372707,0x8e182c7ff00015df9210dba4600073af07122e43830407ca8bc16889182),(1,0x77,0xc165fb629607497d9a)]),(2967168,[(4,0x84838280,0x80781f291b6d82506203b6799a07d1b74c98e2d8026dd10d800aaffcdca),(4,0x47372707,0xd805da9fd2c09c8d291e37005f633d56d8291c7c4a86d81892e7a0d42871ea3207dd670a),(1,0x77,0xc4f64f39398039ce71c4e)]),(2737792,[(4,0x84838280,0x6c041987f2905817ce602982a2f5a41825bbd018c005af75080028dfc104010bbef4c36d2c002a076a),(4,0x47372707,0x62a3c87623748c21d451f66441a3edba6d80b616f26a1b62c900014a79b6ca079a3cad19e),(1,0x77,0x184c73ed46001856fd2)]),(2527240,[(1,0x87,0x4f5e6e1c3647d82)]),(2539528,[(4,0x85848180,0x18028e7008e9176e8c5b6c008c7e59b01b9db02a30038ffe416070001d57cadbc6),(4,0x57471707,0x1447b6846000737e28bdd80bf7adc81b629a5629f9ec661008f8d41fbc75a),(1,0x77,0x181347d9ad807a6e36)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(2523656,[(1,0x87,0x3056c0089ba860c00b89752)]),(2917896,[(1,0x87,0x10063bef3370e6c22)]),(2889224,[(1,0x87,0x3433983db04300777e46)]),(2987528,[(1,0x87,0x8449be720108c67ca)]),(2528776,[(4,0x85838180,0x1b047483d06b019717926c01b27f5363c69f61ba236f84349e8468a9a14c0c00a94f16),(4,0x57371707,0x6d801d5fe90004e1f2880125f90db6c9b601545bf7283000d55f9203fcdb3102180144782),(1,0x77,0x40fe75a6032472a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(2930184,[(1,0x87,0x81343a8414007e28f82)]),(2901512,[(4,0x84838180,0x606e4c00445984b6c602983fbc870603bafbd9b7ad364e084d816e180050fe36),(4,0x47371707,0x1b6011da7ee600777f6488d90071fee9101646abfd2f3c86d9260c09f7281e34b61b2),(1,0x77,0x708eb7af018238702)]),(2999816,[(4,0x84838180,0x268402bc742a60917d89b6f536d81401a7fc0016cf931700ea36d82),(4,0x47371707,0x430075bbe668510c1cf2ff60d034fe8c1d04c2e87330a886d8900296fd82),(1,0x77,0x3017b3bf2202174bfe2)]),(2541064,[(4,0x40301000,0x6db6e654783dd29802af4fa880f90c138eec36a6da148006d3e89b017e8ea6),(4,0x31110150,0xc1c97d82603a003e2986d4c486d80127de2737127823d2275f6d8b427ff00329cc24d00205600641c8e),(4,0x13035141,0x6c00266fa36008f5e09b0295de472376e8077860007eb40340db44685e029873d5b6c813745ec02),(4,0x4534333,0x1a811a2fcc18d81fa4db4309bcbd8d0206480a6780094740485c832458ed8d6),(4,0x54443414,0x3604811e05828ef395500709ed8c3e34c8608c180e21c68449c0cd8087fdc1b03bf3d9a),(4,0x45351505,0x6db282e7b8cc8da244b60004b1e09b06f17ec0db0791a51ffcd56c0709f5a),(1,0x55,0x21b930054bcf13e)]),(2523208,[(1,0x87,0x60a039b605507a02)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(2885192,[(1,0x87,0xdb01645840821432)]),(2983496,[(1,0x87,0x36e0dba6)]),(2524744,[(4,0x85838180,0xa18d813aad093629b6f5209b2680887082e8e4159f7721f2),(4,0x57371707,0x10011a1f6b6d9a61be486008e2f46dbe30db669b740e6c19f43a32),(1,0x77,0x185e7e86058fa12)]),(3053128,[(4,0x85838180,0x50c087a743133540bdcc0148da31800c77e0c35e747ab0935c82aa1121bb4b2419e),(4,0x57371707,0x30ccc2cb7ee1360757b83a8dd393c6308a033b9a32a018b3a2a),(1,0x77,0x26c0414d18a)]),(2897480,[(1,0x87,0x18005fdf23006847ca)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(2995784,[(1,0x87,0x742799a5c2fa7a)]),(2537032,[(4,0x85838180,0x310427b72b02c0e86db004f83c021fa60a0c1eccca7a3a6046ed24c093ee501a),(4,0x57371707,0x699b40a0c4c1377d056194fd1911b6c9b6c548b50d89401ab73042),(1,0x77,0xdc3b482a)]),(2508360,[(4,0x84838180,0x803c5d11a03925a233080ecee0d0920d83280da23a018100ba01102777a089b16),(4,0x47371707,0x11df6c2286cd36012b3a04dac1536d88019e7ba6395ea0c4718b992),(1,0x77,0x410fcdb272)]),(2621576,[(1,0x87,0x1b686c248f44a)]),(2691208,[(1,0x87,0x34a77481046c0ea18782)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(2789512,[(4,0x85828180,0x4d801c3bf9813afd41908022083c8879e7ce50240a320a6ca1ada846),(4,0x57271707,0xc07d4bf6067bc866b19b9d89301eeea00db04cde826238b9b31003fc37b98e71fa0a),(1,0x77,0x4dbf6de2)]),(2662536,[(1,0x87,0x1c0c48017ce102a)]),(2531464,[(4,0x85828180,0x120db95b6d936ccc9ab7ecd1863160e3608d218a86e84465a2a),(4,0x57271707,0x300028e7b0435638373506936846406a6f4331d70c017cec4ac07cfafca),(1,0x77,0x360011ebc4cc3a)]),(2703496,[(4,0x84828180,0x4c0074ffea7af6104330666582d61c2fc0022ef36588ed4150b1cd501c8da2),(4,0x47271707,0x6db15024dada024c37eb232617e8e7399d46e411d0f1b360ca0452abdda),(1,0x77,0x30470c20230102b98a)]),(2801800,[(4,0x40201000,0x36b7389a0398a33b68c8afe7b68281250e1364cc0b1fdd39b6db2),(4,0x21110150,0x689c4d102cdb6e9b1542ba09b6d9306cda87a60059bfd3f32b6ac00e84d30e01619a2a),(4,0x12025141,0x1d74643e085def53208c304c36db63874bf7a128a0c5940a),(4,0x4524222,0x8379600947a96138ba7b4c8db64a084f619a86f9500af1cddb8217e7a1a),(4,0x54442414,0x36db9952478004aae57b08a2d2db2e093960624140e80c918009034254322955d0aa347153f63e),(4,0x45251505,0x880cfd415400b0ae435307c3b4d50064f708192eae86c0dbb446c4c102a),(1,0x55,0xdb23678d4008c39800373782)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List ExplicitEntry := [(2687624,[(1,0x87,0x236f8db6ee)]),(2785928,[(4,0x85828180,0x4001b7fa2c3fadd10c0818b8b2746e53021fd101d86e0f594461037458a3c87a),(4,0x57271707,0x3600c72f336d826339ca5d08430013affc739a5d3761b2657ed5e41114be40011f5e260fe9940ee),(1,0x77,0x581ec1460d800dd3fb6)]),(2658952,[(1,0x87,0x1436c618b78002c8fe2)]),(2527880,[(4,0x85828180,0x1048cfd936c5a3b800887d037283782f4b43637ef00fa750b30db60a2250c004ffa222192),(4,0x57271707,0x85161836894c979a941bb73021186826a1b241e7b644db96),(1,0x77,0x6db1b6dba)]),(2630280,[(1,0x87,0x14010b8f61b68e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
abbrev c9g10 : List ExplicitEntry := [(2671240,[(4,0x84828180,0x1b007688fc36dd38a6790ccdb002f77ca5064769bff46dd217660db936dba),(4,0x47271707,0xdb62cc092161043279dc04e993ed40320f68886075c2fd1b6c50ed3e82cc9acf9813900e17fa2a),(1,0x77,0x306c605ed9a6a)]),(2769544,[(4,0x84828180,0x6c0a21b90548f56412ffb158120db1ecc3adeb0316af400c4c2f346c55cdc91b00df3a0a),(4,0x47271707,0x47e1e8f0092ba22501407741988447ed1a0bc168c340c0f2797b2506c062caf0119018486680e),(1,0x77,0x2ad604acca0d20041ba4a)]),(2540168,[(4,0x40201000,0x13649aee8e110e7a836dd03c2b7214c821b5a3c100051bfd260a63a3c354e),(4,0x21110150,0x8d89b6c110064da5bd42808b09ba3991b1002798436f0765b3a353084373226daa),(4,0x12025141,0x758e8001433e4a36c2d672d1999153036ae23016afa01181b60cdb964b63982),(4,0x4524222,0x282386d81287dbf7309ab2800db048024cdea6db6bce77a09a402f0e1011b04135a32),(4,0x54442414,0x4000ff7f1b6c59b0a9c7ca0c30cf80eba05301ecee558acdc205669f8c1b66e),(4,0x45251505,0x6dda581a470f8032dd84318d8ec2d307ef7d0a608891b310001a87e2),(1,0x55,0x26c96d472)]),(2655368,[(1,0x87,0x1841a8d21405d4fa1a)]),(2524296,[(4,0x85828180,0x9b11d23ec41940d3649280553dd12c8c8440118279a62e94f44886d8a),(4,0x57271707,0x120f46dab60b0e790c610007adf436c008d8f92630336e1e4175ded89839ae103a),(1,0x77,0xc002ee7c181241a32)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g10ok : ∀ e ∈ c9g10, c9valid e = true := c9good c9g10
abbrev c9g11 : List ExplicitEntry := [(2626696,[(1,0x87,0xdb6a6db36)]),(2696328,[(1,0x87,0x136c4daa)]),(2794632,[(4,0x85828180,0x3a134786c0c30fb0366db436c43c85b0099025eb5a811b002e8f74d06d56dca),(4,0x57271707,0x6c012e7f440af1c82223540a6f80135773980195698aabd19a6402a00428fea),(1,0x77,0x4e9d1848208f0be)]),(2638984,[(4,0x84828180,0x320c599e1002d812db5a3246d8a1800d3de8886ed800210782906c461c2),(4,0x47271707,0x36e8dda10c001097b180d49f689b0bd0c7a31a0dba6e1125ed089c2f48192),(1,0x77,0x4786d67f1d182)]),(2623112,[(4,0x83828180,0xd6868da3f741c3a468498303c7210610729d069878d0f8e408454436db72906c9e),(4,0x37271707,0x1b00f95fb261813ab7e08206f061d26db72e6ed26d560d402),(1,0x77,0x236000cf3c96ab1f6c0a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g11ok : ∀ e ∈ c9g11, c9valid e = true := c9good c9g11
abbrev c9g12 : List ExplicitEntry := [(2950792,[(4,0x83828180,0x43480398009ffda28567fdb346dd341e72274c518448bb445b6f1361f0c75096),(4,0x37271707,0xd79a83649840c8740a6ca1c600173f9230d80f56e86cd6d80929d40090600146faa),(1,0x77,0x181a4da21b602d19fca)]),(2721416,[(4,0x83828180,0x1b01f139eae604ef986dbc4d64d41d36d8603e74edb7427a),(4,0x37271707,0x36006f1e8ad9c870c82321e408d600a6d8980167f8a66344331eecec42),(1,0x77,0x6c00c83c16c049f743a)]),(3049096,[(4,0x30201000,0x6c6cd03d83b3abc8008a2d113600839f56988de5e8e9c228bef5330e59b5086c7c40fa83a),(4,0x21110150,0x46d8081b24c098213e4c1810e6a3843366db981197e856),(4,0x12025131,0x100a427f218032a9c2044d9404c212f6d1c81a68ec982160036c04cb2fba),(4,0x3523222,0x1b6c5b6dd3085a9a40210d94809b636c09300a59dd089b60c06326a9f7b56),(4,0x53332313,0x9b6030c5c24aec3b6dd0087b3e80e61ae4e001a76883fc6c0080fa05920730434336dbd6),(4,0x35251505,0x1247cc184c7e002b9bd536c8c02ccfe690968d0255f00727b4089b766dca),(1,0x55,0x323f36d82)]),(2922120,[(4,0x83828180,0x62d197a0546090d7d199b6dd6619a50dcdb8540036ced6c043447ba),(4,0x37271707,0x1986fc900083cd40530cfbda6d8b93031593c00b89a1a600acbd1222e4000c2a7ea),(1,0x77,0x60953bde2092943406)]),(2692744,[(4,0x83828180,0xd421b00cbbed12757c0167f580d663d50c028bf6ae8d8a462205bf09b6d1e),(4,0x37271707,0xdb554002c63fc480c5f983184b992734f46df9b6fd33036327d24e57d02e),(1,0x77,0x87c80e7dc83a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g12ok : ∀ e ∈ c9g12, c9valid e = true := c9good c9g12
abbrev c9g13 : List ExplicitEntry := [(2791048,[(4,0x30201000,0xa001347e94600668fd2c253600a2f441a06d51000a93e46c01a9fe5360bd09f50136daa),(4,0x21110150,0x286d8180f0bd823214157a096d8b7e7fd25368270bd0e1000b1bf0988acc01336806dd2),(4,0x12025131,0xa16f218b89ebd8029b66860fe8168172711d04284bd80798350be9210dbc6),(4,0x3523222,0x13a44316608c1d1eb650643071830abfda2388db1996a0dfa),(4,0x53332313,0x11b173408a84625137b63cdb7c9806f16d02323a21bb1c7f4000babdda),(4,0x35251505,0x1228734303093de26de11b04db763bb6d02a6e8c354f002a16c12),(1,0x55,0x3064ad10c16b5a22)]),(2893448,[(4,0x83828180,0xd80ff0d8336c029be101a1df3a0915839b74834d321f2812275ef91004bddee2300287fd2),(4,0x37271707,0x364367ba84ac1ccafa11504fcfcecc079d5caf102231d0c6c54b004c0a),(1,0x77,0x8d49da)]),(2664072,[(4,0x83828180,0x685901ed7ec7a6dd857de100b36002fa7f3b60055c7f9f11aac321a),(4,0x37271707,0x110594e000aedf888fae66300f46d9e1b368d0460461374034d84b3b8008a5a79c1917677a1a),(1,0x77,0x40061ffb0480a86bdb2)]),(2991752,[(4,0x83828180,0xd8074ba8526075d6988842006b37ddb30a22d0569807a9a669a88d9adb055d13446),(4,0x37271707,0x180b5cbd941409152bd146dcadb0fcde390a3613bbfa3a237087fdda),(1,0x77,0x11b2301937472)]),(2533000,[(4,0x30201000,0x2316c059cff93c3ac6c61b00126bd5300187fb054fe6f91088400369f46),(4,0x21110150,0x186983dc1426ae6cd3606d1e68109e8888069f692600d79f0874fa378db1a7631a52),(4,0x12025131,0x4d9a6c1eb25d824a62b009fbf3401039186e4800bcbea9b02c41a1850366),(4,0x3523222,0x3038ff7461197d431109064b60020df60843536db608679a12b02a40e1a4a),(4,0x53332313,0x3903e70906c8a989a5b230117efe5b50ea6d0c4a57cc5f6d807d2fb2307dcba82a),(4,0x35251505,0x4f10865f4420406b075dbd8466012a618046db24db66b2822),(1,0x55,0x201181e80c0077d74be)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g13ok : ∀ e ∈ c9g13, c9valid e = true := c9good c9g13
abbrev c9g14 : List ExplicitEntry := [(2635400,[(4,0x83828180,0x3045dbdb1b609b07ede002aef1586c4740460c0a256d8030db3660044fe8114011b0c7d2),(4,0x37271707,0x1986d443669a411a0d41b8a0d5b016a345620113ac002dfd348c6a),(1,0x77,0x61eb346c9005c677ba)]),(2963080,[(4,0x83828180,0x39d1f61010bf8002e4fabe236e6d83217e8003bebcca0008d3d536dc180df7d1ba),(4,0x37271707,0x64e0ba010c9804ebc82a6109f13a0db27901befb23090635024c0119bf050daa),(1,0x77,0x18ba170a020982)]),(2733704,[(4,0x83828180,0x10470ea00a29019b21d6739664ec774b6a0d01a8b4e7e85dbcad9458da22),(4,0x37271707,0xc3a00340611f815a0a6992366c203d418daf588e6e886f0db86),(1,0x77,0x26d888dd2)]),(2934408,[(4,0x30201000,0x4a3a09042e5694c420172ecd89400574bc5230032d793602d807c191e9600757940e4d82),(4,0x21110140,0x286d081d165002329e6dd1b026097d18481e00b2bc8db6c880776ec0a1cde1002),(4,0x12024131,0x36db666c1556ea12c80531f5072609463a4a30032d0e89101f986c0311b73669dcde816),(4,0x3423222,0x460116fa22c07562f54d87e6f74024026939044a0c1673fa49001aefe31206c4586a),(4,0x43332313,0x1b6163d6f190de9b6d8c4c686106a4da1b608a99808139023060dfa80a),(4,0x34241404,0x89fc045c8f73603f59a6b104f21d9b032efb7a9b00959ff36db149b238b9f0ec1a),(1,0x44,0x3007c06866db2)]),(2705032,[(4,0x30201000,0x1180504c194169b768b5746e4601d66f0486f9bc00cedd189803dad40948365b877e649b173553a1ba),(4,0x21110140,0x10c0015cbc56c0b95bd8e660540e88306a1ec124d8db4625ee41b2201d5ed012),(4,0x12024131,0x26c4da14043a84a145e8e6dbe43c5f6fcc033fdd0259bc20560d826),(4,0x3423222,0x583708c198e66c848713e274604acf7a934dc0285d8c2f9e0073e7826196bb021b6ee),(4,0x43332313,0x23261915b0c530254ba219860985d13e946c18fbe8891b62d476d1d2),(4,0x34241404,0x1b280adb6002377d26cfcfa785a41b066047b55fc8b1bedd9b6dcc3914fb78e),(1,0x44,0xdb2593dc0fd92)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g14ok : ∀ e ∈ c9g14, c9valid e = true := c9good c9g14
abbrev c9g15 : List ExplicitEntry := [(3032712,[(4,0x30201000,0x980ce3a01240536db76a0012abe1d0085b4552b37983136fc218a),(4,0x21110140,0x11b0728339368222b80563f20691a42d00ae0d1916568d99b52052),(4,0x12024131,0xf36c077d6a14d21ca3a82a633fbe86379790726cdf6c191ccc206440e60128e886014eb50a6),(4,0x3423222,0xd97d193e49d4e8dab22309d750f1ae790126c00d43f143115f432),(4,0x43332313,0x8295f32c5d95cd5a86d8529f7d146d826db6421b70c436c070e5d10e),(4,0x34241404,0x1b0006def774019072109b61926887405b6cd36050bd0288019fefed520d8186906d8a),(1,0x44,0x18083aee8c18000fefb36)]),(2803336,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g15ok : ∀ e ∈ c9g15, c9valid e = true := c9good c9g15
set_option maxRecDepth 50000 in
def c9rows : List ExplicitEntry := ((((c9g0 ++ c9g1) ++ (c9g2 ++ c9g3)) ++ ((c9g4 ++ c9g5) ++ (c9g6 ++ c9g7))) ++ (((c9g8 ++ c9g9) ++ (c9g10 ++ c9g11)) ++ ((c9g12 ++ c9g13) ++ (c9g14 ++ c9g15))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 17)
    (selected : c9mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2)
    (hrange : 1443110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 3533000) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=8) (cut:=7) (depth:=2)
    (prefMode:=c9pref) (by decide) c9rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c9g0ok c9g1ok) (goodAppend c9g2ok c9g3ok)) (goodAppend (goodAppend c9g4ok c9g5ok) (goodAppend c9g6ok c9g7ok))) (goodAppend (goodAppend (goodAppend c9g8ok c9g9ok) (goodAppend c9g10ok c9g11ok)) (goodAppend (goodAppend c9g12ok c9g13ok) (goodAppend c9g14ok c9g15ok)))) hp hl selected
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
def c10pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (1443110 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 3533000))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(3048960,[(4,0x907985983980,0xc542e503130302e8883edd180004937c59334e8c4c375cfdb636005957b17cd83f973c81180465f00000ff792),(4,0x87977957937,0x30577ef8c276bcd924002f93a3520001813f6880015e87935005c3697dde61375e000e13a15b2622b9b46),(4,0x887787587387,0x2fc3c00617ec5a27f36f92800b87300009d760cdc095b5d800010b61800915e39814a845fc184952f80001c13c98549600fb761c4314987c00047fa72)]),(3032576,[(4,0x907984983980,0x46ba4a78000298fe3b6c0038c5ec58c0087569f94e010289c0000be7082d10db72b00de3a1fb30062a1bdb1723900239af68e),(4,0x87977947937,0x720b8bca9a3b4f136da261b33004d1f00008139003688b3668090a16fb600256cef06),(4,0x887787487387,0x1b0115780004b8f5662e760000f0bfce280164335bc5b662d670000fe33d916f7462860000051be4cd9e8375cecc7ed4c01af9750f6)]),(2695296,[(1,0x987,0x40857c00c9b21fa18040dfcaf46ee)]),(2793600,[(4,0x907985982980,0x4b5e7a6c515698005bb06c322836c148277bc5000986e6662ac5801345ce468660db0000672ea4db6c8c131f80078af9a),(4,0x87977957927,0x18324a5c718b5ef6020822f9a6d00af7df949abe00052c7ab0902060044f42180338f6a2300012c789b0a804600029871a),(4,0x887787587287,0x1137c3b9b802d5e84c8c0137ba2b21e2d81e74c43018d1c8edb6d932e3e6c345b10050c77a)]),(2637952,[(4,0x907984982980,0x691a3005a4b78a9809a3a713000c49fba4c07d97ec4c0016cbfd3069a780007e3dd1379990000d2adf96),(4,0x87977947927,0xd8018177edd41b6d1401cb3db63001c13d80001187f136c0bde3d066c002d3fd58a876a000023f7c4db039ddad8b6),(4,0x887787487287,0x4d9ec3b7236e51f6fa000156bc56d8002f34f44d8066afbc362a1d378f2483f936400001187c8a1b3e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(2688128,[(1,0x987,0x36db46c0833992)]),(2786432,[(4,0x907985982980,0x230b063330a0bf7464e4600010c1e66d922c7f0003edee266c9ea3e6ab0c008d11fc6228117a8737530ce35097ea),(4,0x87977957927,0xd10417fb0e9b0c523fc4cdb62b7009e2aba530a17c800001f27c346011e0e00021fbc0e3556c3b48d8000d207aa),(4,0x887787587287,0xd80d3c6000cd7ec4100487f3b840f80813400049c07a8400d2003d105a7e00e1dbd8090b6dcb000659ae366c09bc58000bb78c31fb0076dd1ca)]),(2630784,[(1,0x987,0x3085d9ec36041f6e76)]),(2770048,[(4,0x907984982980,0x182082a2377246e188d98c11fff8007bbcacd82147460887c9b07ddc00a49a3d36024058001c7798a),(4,0x87977947927,0x863f68db9b6001edaff166c0076097dd21b0107d378bc4419bdac000517d6981f3087f83f9b6000566cf223644cccd742),(4,0x887787487287,0x7c991401d449d0fdc1afbe00f47d3edcdb60b6001247c1c5bfcdd29adb01f466f28002777e6cf17906db2)]),(2885248,[(4,0x907983982980,0x101b4f8002e7fec60413e64db729000bd3fe13605fe8d8fd36c01a88cf0621ff60000cadf5360007e9fc6),(4,0x87977937927,0x10d303919d73066a0896e1118886b1a334c174830014dcf8d0751a5aa1b37bf6ea3600c2a679a),(4,0x887787387287,0x1b6db23173e743f42000b34f5360085b84fa40800572f0003921f0180385380026171a981812fd8afc1713022b600209f40a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(2983552,[(4,0x907983982980,0x11942ae7000479330a403407b64e9801c45791b000191f826dba2608652b3c5a8000b03d8a8007c895e0e),(4,0x87977937927,0x6d8001177c991ba32d700ba960007d0e77236cd20043a98000a7a739401c457472880265060001ce1c04d8007717b36),(4,0x887787387287,0x1824618dec60533e166db6a710472d18a6c00756f00002e7f108004cd300007e3ed200c98f686506da2)]),(2696832,[(4,0x907983982980,0x100800012e3c061098038334065000aa9e00017cfa960d91229b0f2004d80659f9fa6c6797a1a24c011d7d8ec056d39ca),(4,0x87977937927,0x4601149f3f0315b594f6dabe46c17e258000af3c86142bbd4db686255760031a3b936b88d300002477ca),(4,0x887787387287,0x118001353debb6dc24dbe1003458f66cc0be27d0b1c296001a86c233140e04d5f52)]),(2795136,[(4,0x950930920900,0xdb00e1b2e7a1b1814f800281e649b13602e5637bb18aed00042cf326aa6002c9e5583850e0021c600009ff3056),(4,0x580380280080,0xd8622c61ff6db0004a6c0000833dd074fe005e278000110f898207c98041beecd803807f749b6db1b6d9a),(4,0x932922902880,0xcf233cdd0c0f21bd4db4ed24bf00091e9f149c39b686d802ec03ea9b6090048e23626243a802),(4,0x382282082952,0x480072438000b08f718a17f60010afea886adbaf0003b9e68db0097ebe0a015cfd6ff2c00527ed9360091b2f75185f98015bcec3a),(4,0x923903882582,0x5d19c000785f94ae8e8000defdda8001107f226d8a4c032a4f8bb049d3c000e59b1cea1b01f9a38000407f61941da),(4,0x283083953933,0x181c8eaf6c2003e1ec43c5f6e9368300dfb80000c83f2880d69dc22362cd80919f5982b79f41ba),(4,0x905883583383,0x30cd2f0010afec4dfa40003a8f362008743bdca60786f729b7e981313c0199ae78261c19622aec6),(4,0x85955935925,0x1314c0273b000146f4091b600005cfe28c0135dcecdb649004ce17ee8c000117bf136dc136da2),(4,0x885585385285,0x6d80009c3c0c02d5ec4c0f896f6e6c113cb279ace003a0007b01facc1b32131800066c763e4dca4192),(4,0x507307207007,0x1357d069b7093663fbe10523a3789b36803fd6fb0627ef615057bd0e5a660036b71d062033a83b6),(4,0x327227027707,0x2058d6f514360000837f9086e6db000a75ec5fd401a87a236d822cb53db44c9c65cc136d92),(4,0x237037727527,0x1830004be8fa2dc876bfd80103066c5a680b5eaf29b601e93c9f1691b761803c1ae602218089b3ca88dca600a3fb783e),(4,0x57737537337,0x80009e3e24c623881d4c88036ee1ce161a8ea0e536012efbc49ae60e72f3ff94db00006a3f86c03eb1e06),(4,0x757557357257,0x8d85a8f87b54303f67e0007d59c8e4c0e20074153020743bd936db230b1b802b2d15116fcd500567ee6),(4,0x577377277077,0x6db2c0ccd7354d8298f66106d80c0a67722300085decd7f9f436aa6d988d816398752),(1,0x777,0x460db319841b6d92)]),(2897536,[(4,0x907983982980,0x341b130f43c4b6057dc9feadb001d6efe2a1b0000dc7e69b046647d086c8c536d8002fcaf940ff78035f7daa),(4,0x87977937927,0x261b795c000c6bd0cd109a2740002f59be5080055ac0007eb803f4fb6d9a6d8750f68c4100113a361d3402de826050efb16),(4,0x887787387287,0x1208db3425e3d09060399d70b481976700127643c32304963081b05bb11e26c02a07b0000c85f926c02555ff019068db96)]),(2995840,[(4,0x907983982980,0x24964300026d1790c37cac33a43001b047808c00063de690002fabe9850b273b48892b373136db16),(4,0x87977937927,0xd80a0b580002ccf64236ca6db322241f3d983b9b01fdf5286d8a200052ffc6c48f23081aa),(4,0x887787387287,0x8cb9855c4400a5a7b1504fde008b6f30b035e04573000001a8ff24600da4fdb8436dcbcda01682f3b9360004f1f36)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(2639488,[(4,0x940930920900,0x5000935a83b9b60c61b14d0db67cdd36f0a93d0c1f931e804d0384fa66026d8001bb7d92),(4,0x480380280080,0x36dbb284b8b70e00019b5c6cd802c09ee4a0adcc00ee6f19a2ee409e673ef444e81001768ac802a0aec0a),(4,0x932922902880,0x13ff80c5b781edb03e9800964f2168436a081920d3e0011e97626c4392f8582b54f8b3206b03e60c980c27cc0031afeb6),(4,0x382282082942,0x26c01dacbdf36c000641e68806c73ce30c1f4235e7b726a335e36200b3fed8b6d02309e66c02),(4,0x923903882482,0x30933ec0040ce7418eee600630d1930dbd40ea4ddcf4db686c00e98e0000e5df890187180102ba6a6c0004bbf06),(4,0x283083943933,0x180dc06000d34ef360b1a68be0da00565e000ac8f526ca28b1b6c023abc86f043000549f16404163c000542e216af301f89a70a),(4,0x904883483383,0xc3003f5eeca00fac7db448a19a5518117743a64220c00d817085d1cc03a83f4048d80ba27db12637883d1ba),(4,0x84944934924,0x61c6c345b0542f6c14024778001ec5ee4105e380047aef480ec3b89b26e81b35b6dc2),(4,0x884484384284,0x6db000230f8ac115b46ec82af001cfb000145e866d02d07c000413e148500023d91e488488f492bb0c730d8000599fe5b6d92),(4,0x407307207007,0x1a210959da236e98e13980453fa550db34db2ff833c6a8001a1ffe536000234f37c5cbcde2),(4,0x327227027707,0x1010360545e022ed8000549979a7414df070a019b77d9269eb4830488bde26b06dc080017bbdc2),(4,0x237037727427,0x18418080fdba4d8019987ba32583c00963a182600524bb16a19d3eae0009f5d02983b507b9360115fe00017874d6),(4,0x47737437337,0x160c9f7cb61d46c0023e7b54d43628334c9cf705a40009c0efb501ce8fdb04ba346000a75fc06d9ed80002627ea),(4,0x747447347247,0x36de26c00e3059f4bd836be000db7c021bd42009a513e4506db84db600140afd4c045aefdb06),(4,0x477377277077,0x13600058bdea3929cdc2614b1a80002381fc03106015db85cc53836003fbcec091b05af1c730a4c36156001364eb50c3d11b8f7a),(1,0x777,0x36da8430017077a2)]),(2967168,[(4,0x940930920900,0xd88398cf7a11b6c009efe000022afc620014f6f3e9e9b78a6d4032bc09f198a2ee4300001f8f1481a78c00879c000156ba0d8709b72a),(4,0x480380280080,0x3667eab68c2da1eb000e8806c5b3d471c7601d1b0f0d5c872cd80f93c00035df6046008c9fbb79071b7fb7c6c09be4c00022eee6),(4,0x932922902880,0x1bcb80041ff761080f901c712c177346e650000743f644000e13d826002057b849a4d31c0003a6bc0c3513001c4f0a),(4,0x382282082942,0x26dd3b6609186608f8fee8d0c493ac00253f332830295f80023ff4100039678b23601f9ecf0546cc035dd1c2),(4,0x923903882482,0xdb600a73e4643008ac300010e3ec4d8001ff53c09b76f8400024ef5301f6b7ba4500344e60d021ba6),(4,0x283083943933,0xa001542f90c662e7b0c4f66fd891a0712ff136db24db02519ed1207da36e9b01181d18403e82bda2),(4,0x904883483383,0x30046ee87aa01f8d7314c4f91c00006edfa36c13a7a74766d812039c00011170196cb9a2603674fb650db7ae),(4,0x84944934924,0xc01cfdf0000f87f5ec33e0046ae0001747326db66a17d983609812445cc5060046b1eed2351eb400023a6f66),(4,0x884484384284,0x2302204b57e3728bb1c000dbf9936db72483b4c4368b68f839800425bd6e30039bf606c0021097fae),(4,0x407307207007,0x300a23b936000da7d5c559740050bd1fd1b6c23de2f2260c31f1edd82926a0c000150bcd314986a104000fd79a),(4,0x327227027707,0x301298f0005f3e000028df12280009b42f5729923ecb70130757bc70260191e826db54671e0128730446a7c01bef2a),(4,0x237037727427,0x862245d7912180da7c005e01fa4dff9000192bd7f2009fbbbfd2706db000909a7c34c001d2c780b4fd80031b93d1e),(4,0x47737437337,0x1003a3df45b6d8a1a5b00511a325a26369e86db83436bc3460000680f74c0bd5e001202e92418a),(4,0x747447347247,0x1300452f6c9c1fae6e98284e00022afa4b970801c559d782d80b505cc096db074300001e9be53079a376e),(4,0x477377277077,0x1211e309ee8606a59b6002b740f4215f4003abbdda6db76613e91e5f8886c005245e646072e3a2a),(1,0x777,0x1e219ebc446d8a)]),(2737792,[(4,0x940930920900,0x227e000465fd8d803dac001426c6a62303a385a41cb820641e198c007685cc6c0e1300204e628b587394c0569bcdd2),(4,0x480380280080,0x1000157df1300f44c00113f4f4db64300d1fc00c23894c000851feb639245c000fb7bb1407f9b0027edf43016afb06),(4,0x932922902880,0x1fdf406426f804360818b4db6238fc86e19a015dbb3a394f7e0455627fd9b605827b836c408a64f0a),(4,0x382282082942,0x28024760ef44c06e8c43cd2001accf686d08203ced2840a66b6e736d801590a7bb2020a780399cbee6c13c7d97da),(4,0x923903882482,0x617ab3466413a57dc9430008777d1b80da5eba936001f5bd8abfb2004fffdfec98283bec6431d80fcdba6),(4,0x283083943933,0xc001f9bf036db00102c78adb6f0c2c0f01360a3f0ccc06a5fdd0f186f3dd0e130f7fb000b29a28814b6e003cee26),(4,0x904883483383,0xda31e671e41f1b221f49b898b01b6fd40620e87e91b000bcf8000216f1186d9360cba6fe5230000530f7ae),(4,0x84944934924,0x6d8014b68fe11b6a8b002450f000020579260295da2f748022e580008bba4d8951934a62001675dfe40093978000491f0a),(4,0x884484384284,0x36c074d433eeec02463df69843a3c00164ea086c03083cf966db11b6daa200943ec00004a3e069b2),(4,0x407307207007,0x6c2679b21c321b6db3d0494f80922d3f570dfb46dba6d8059b6000773c239e0c0171cc87a9b000830fb1180004d1f46),(4,0x327227027707,0x46cb9635f43150484d9c82ebf7246c0c34933f8f480839e6eb4005af7800062dfa444bd0f5e06867bd8300093d6c2a),(4,0x237037727427,0x1b6c2551ed9f0ed9de4b5cd09cdb686d1441e76e600611800133740844cdadbffd284003a0df644110c02df96),(4,0x47737437337,0x230000457fc3ec5b9c8b5e28c7b800f7ef68a836f12ff1ca000085f8000297fd44079033c89b46d21901f3606c5804a3b0ae),(4,0x747447347247,0xda7c02a8e57a08f3efb6c19419af38c36b575dc583651d4dbb94dac88cbdc230032b37e49b1c9a6c001ee0eb36c0006127e2),(4,0x477377277077,0x1b69e7c5fd2b6db379436c12f2aee22033a3e0005ea34142818991ba66c0a1ac761401210b000118f52),(1,0x777,0x1b60c3c9be6004db03ed56ec1a)]),(2527240,[(4,0x907985981980,0x1ab9a3606d8013dcfe6936c5b6d8002da7e9c9060bc52c3d5580019b0ef873613ecdbb8d85c36f62),(4,0x87977957917,0x16000493d4db64a15c9b082d506c00a22f669b6d880232ec5a6d29b62e),(4,0x887787587187,0x4031af0009a1e5206f3f7a8400124bddb112d57b54c625de88363059121a9c08804052e4642876)]),(2539528,[(4,0x950940910900,0x43762394e115efb0000f93410c91c00ee0df74880600737f440045ff0000bcfe28e0e8047ce8e316339812),(4,0x580480180080,0x201393e000207ec3da18395ffdea6c003c4af43686334d1d26306412efc02bf5fcd2a93e6c1b6dea),(4,0x941911901880,0xc02fdd0898000843f24d840cb61c39b7c88d9bf037f380080fed4957c801649f686107f9c2),(4,0x481181081951,0x8012fd2fe66c461c16e8966db11b0aae2c6c3a1836a6c07b1927ea200c7bdbf7436d1bfa63a1e),(4,0x914904881581,0x187b2fc00306ff668438a7a136c003ddf1663483a3ea0693411800be9e091b652cae760cd9021107f22),(4,0x184084954944,0x10f1d46ddba6c01466be2b6c00163fca2836d4db4ea00cf6c0014d5b162ccfd068f5c49e405e),(4,0x905884584484,0x186dc99b3067739b030c52cc4c01d6f9c4300d1ea7e54db6001697f04bbe000b687a2),(4,0x85955945915,0x2002d34fee6d809c3ea4db00016a9eefe6d9b4cc0161e0f5336c4e9273ee4800883ed1628db802063a02),(4,0x885585485185,0xc5c89801476e45b00706bf6a9301c31d7e4b6038f94f14db8750852263e60f366b526dc0d46d92),(4,0x507407107007,0x10834737c0007a9e526d89cfe078d1836008b833e9300e14fb2543804cb9b9c93720f9e066c0f01d8001871dc48539b46),(4,0x417117017707,0x1207efcfb94db0004bdff0970f813d5cd120db74f2346634195c80887b62ed561f329b6e96db64e),(4,0x147047717517,0x50c00fd76a30001b8fc930116f983986c51289e0003977b41b1640035ddec5c92395ac0032a3ad6cc2a),(4,0x57747547447,0x3015e7db9286209a2fb98212f600021a791000ef33f774393d8020a1ce6a19a6dfa150377a),(4,0x757557457157,0x2382e6ab6c000a5fd92800098fec901607b0c98841abe00f7cfc288002ca71a50f5c6b6fdfa),(4,0x577477177077,0x805c6f7e91b6274047d40d234c5309236f62a6dd9927e01e7be94681800144de4850ee00a31a36ce),(1,0x777,0x283d36de2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(2523656,[(4,0x907985981980,0x6db7589677806ea5ff64c8c08c8ab34d5ec43cd82db5cd98204f01cfd3dc3cd8493c1ee537318a77afa22),(4,0x87977957917,0x545e60007c3ee6102bcee0c939ba1bb78006debfc210c0b4869a436c01a09e44db6c985a4f12),(4,0x887787587187,0x360981bda1b19b0b90dea6d9b18971b218a10c07a0d719370a5e46de2)]),(2917896,[(4,0x907983981980,0xf2951bd2c38ab40000c11e09917a5264e640e5060023b1d89a9488b4004337f4e2019e0c00bb4f31b0014dfdca),(4,0x87977937917,0x186dc8934c8004eadfcb36c00228bf0436e9080fd414c1dc1f000b94fbd3026af9a34d80017cf8a),(4,0x887787387187,0xdb000ed5eeda3f2570227be430003d3fa1b0041ff709342800c21ea4db06fd7d86c0b0d86f86)]),(2889224,[(4,0x907983981980,0xc818019b27d9c81bb9537760000b80fd15db80b29b0004836c639a0c147d36c587fb46060a37d8848c071e4c0002cfd0c3b6e43a6),(4,0x87977937917,0x236c0f22572311b671009b42c00114ee658b5833f7a88796437e6d80076deca01c9f8002e8fd736dbf6),(4,0x887787387187,0x36d6f47a0770c1b654f997b8d5005a8f7c281805507d0c3fb80fd6436863509e6189b00e29e0002dbf22c1b56)]),(2987528,[(4,0x907983981980,0x460c0753a0c98143276a4c3fa89e96db6d9043fe183546dca60fa1c8649a2360d93dbec52),(4,0x87977937917,0x1b67d97170ac3044e60018bf03cdb045517f7880028f7b74436ca8f12bcc46001eefb44d983052dbdd24200001027ba),(4,0x887787387187,0x305e8bdd221b576cc0579a7b5b4d8a374f00871b0891b94a10038273a08a0627a9986a)]),(2528776,[(4,0x950930910900,0x6c029fad865b3e828f8d36e802b737ed6601307fd69977d81ca0051a8f6e93460ca8a760cc055da3a6),(4,0x580380180080,0x7227ddd8608000a23dd88c004ed1e04003c9be1cd80004faf936dd250c002630fb1b6d82),(4,0x931911901880,0x26cee7ab6f33403b0e8a449af980b99d001189ffa6db94f939800788af8736c00ea5c6001a5b4602bb32c6036),(4,0x381181081951,0x36008fbf614f6e8223da3adf4a030fcfbc001541e436dc24612e67620600056d079aca4979f9b6c000d8efd2),(4,0x913903881581,0x360115f9fa506c0150d7ba4436d16dea1001c31e0001357508c1c0188ec3a6c003277ca410563001b0385e),(4,0x183083953933,0x26003c9ff4d80002aef35b51637d000016f7ecd32460db1968938004b89f8b300a5f28193300b52dfba),(4,0x905883583383,0xc39d7200033a9fb2db76a606b4d00db76cda63b1f21a2a80c85aca40e74994e8008a9c3f56c00f77f56),(4,0x85955935915,0x26cbe8ddb016723c6a06c5f726c007ebf830de5841223629b6f892a),(4,0x885585385185,0x1b66b6c004bbfc447891b0244b7c4a0192b000b1bb0dcdb000bcf000084fc9cdb0a50b0f21050006ca1f16),(4,0x507307107007,0x305306e8530db29b0009287b020601e53000542e405c800d757a24081734377cce2836a4400829e063aa4782),(4,0x317117017707,0xa1b936c0236fb44f2a47f800679794a0171ba1823707a189e04b48b993600b11ec99f439027a),(4,0x137037717517,0x2a7f328315ebb108d46004cdd02901492f0317ef0054b3c298cd2fc001fef4303683c0016837a362b26eb38296),(4,0x57737537337,0x206f7d0b676c756c3a4d8fbcdc001a1f8921b6ec015804fa5200b61c001499b18c801481c002dbf334818effc0004f5f2236016b96fd6),(4,0x757557357157,0x3600e125e2a1b67300fd1c62340ed9bb94c002b9f036c01a8ea129b000085bc920c0d415983a),(4,0x577377177077,0x260012fde8b6c00cf0779240531f001016d189b6098410c0be44c12587ad36c99d7db850015dfb66),(1,0x777,0xef360013d7db9268ef2f001d5af5a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(2930184,[(4,0x907983981980,0x6c030ff5021001a897f9280817f3606c87727ca91b7aec014ce7cdc443b0017cff621301448f52),(4,0x87977937917,0x91dcc22ed3ea02b4005c0048bcc8c006d07b250000a8ff042005287b833000042cfb4da430d81503de2),(4,0x887787387187,0x8001637c45a3f2182815dfb66db0006c6fd94cfc8b795c800a649ff2500f801c487e1999cf20cde)]),(2901512,[(4,0x940930910900,0x27ee6c867d700581c4c46056901eb142ed1b6421b4518fc3360004bda6246c63e95f21b6079c600154732),(4,0x480380180080,0x100199af6c8d000a40c3f8c43000ebafb918018f70328001bfbff1979c0178746e993aed90de369b2),(4,0x931911901880,0x160d8a1bc44327000e8df330f9590ed45234e431662ba390026a0be94b4060c0ba3a1b16),(4,0x381181081941,0x2c0d1a9148318009e3a13cc1f75b1e6c12c05c000207e54db00955e000326f70483000263f839b571dfa3e6cabdbd866),(4,0x913903881481,0x4163c00e777faa0001473dea202fd3800013f7b2436f519268c4dc0cbfd2ee75aea8f80028bec28608f191f82),(4,0x183083943933,0xa2bd800b36fb45830360ef60536d9980224e94c36db688c8f21eb4098f6c87e6d82),(4,0x904883483383,0x85bda6001e21e15b6d5314e8b3074d3d4f0775df0a6e99600026fcf706c000dd87d2),(4,0x84944934914,0xc3a7c01c9f5a8d95cbafad8c0001ef9f230d757800d141ca91b6440bc268c192036c15097f6a),(4,0x884484384184,0x102add941260385f1aa1b00350e03c859b77b360b8db47f44049ab8008d468c984485c00314fb4da28aec00227f326),(4,0x407307107007,0x2002a24f8286e986c0065a5fd100362d211362dc89ec1200a239da600011a793e1a434000133fc2),(4,0x317117017707,0x11837db13c06db7c9b01872f6e089d1d83649b630db166de900f3b2182),(4,0x137037717417,0x11b785015a6e00472b8d9817a83000b6741331e8c97601505c26d2d1238000d21ca9600080cfe8c09a7f41a),(4,0x47737437337,0x4360462810227626d80160379982e46f5a981ba8cbf73c53a9ba0536d800bb2bd9cc0ae0c00301f3a),(4,0x747447347147,0x36c1757ff00801547b62860dc9b6000531fd536003d9df0c8000de3d1e6c000943f636ff009178001e2b792),(4,0x477377177077,0x1360e6c00165bc19b6c49c5e6db04db33019c4fb066c80e91085c4b06c41635a81a),(1,0x777,0x6c000675f511bf6)]),(2999816,[(4,0x940930910900,0x10006047f550dbe53536ef79cd8017a6be9d100011a1eca1436f12330621965f60461ca),(4,0x480380180080,0x21b6e4c6971f7ec2025e11ef099be82fde6c1e7a04aaffa31203cc7c278e294ef6),(4,0x931911901880,0x13c304b1af41da403a2c00341d04d80207f6f136000575fba8609b778005491cc88ffc17bf600058f9831005839efc6),(4,0x381181081941,0x647810028f1f41b810000693bc4a1802827bf0c07f9b6002cdef64231b7a1c24c007fd3d9320c8d7a98001b91dce),(4,0x913903881481,0x36c1ae2f77be32ef0020b1fe289018d95ed4c0509347480668c5e246413eff69ed4d8b2a9940c56021fbdc2),(4,0x183083943933,0x26d4c12cfc007d276a47ee8000f03f5360fa30b9b3e6d800671fc50085c7953604ff2ed361305f0008c6e46),(4,0x904883483383,0xc0bf00ae6e6307d278001207f26c01007fd060d7badf0004d1f89366534b000427b0050c004df17e29b6001a0f80bb79f2),(4,0x84944934914,0x2a11b4537d2b601d100f04db00b111ee09727327f815ce961b9fe6dd2511c991ec9d84688e2e3edc2),(4,0x884484384184,0x4005f65c4985e865ed5363054c00aa9fdd30db6118adb6c8d802930fea),(4,0x407307107007,0x1f47472982a7bc60a4a0da7080e000827d1e4810d11ec518781136054dc26c00d9b078a),(4,0x317117017707,0x1f1b806c5ce200199380006dfa43cd034a82634630949e007c3f44bc980053dff236c00a03bc94c006dc1ea4d962bb4ea6),(4,0x137037717417,0x360028e7b0dbfc0612ed74c001f99f2641a6f6f991b60046d3fa51b6f93608197bf10099ee001021985a),(4,0x47737437337,0x11b7ea038337daa7403f60300015db88db40cfada17126d9019fad6a0dd1002ee7ee1e204fd1ef102192),(4,0x747447347147,0xa003df5e444e2e009c399236ad803a5e426fd36db02fecbe3587bf8f7aa6db084ec80055db7a2),(4,0x477377177077,0x2602bb84f82300103f924e408147298373907b8200911f60cd80018afa94308ac7e00039d72a),(1,0x777,0x360003f1edb3c8db76)]),(2541064,[(4,0x400300100000,0xdb0000aafc99b6c51dd2d0016595e66c043fecd300c93c0009efe06d9a6db5286007ca7f46),(4,0x310110010500,0x93030893ee06091b6da1b62e21866a66be00c1de648e1f6000b2af2580fb3f6dea),(4,0x130030510410,0x130014b7fb0cf38000b15ffb360450afbd87a33006bce14db6ac210600e8b81c89b836c01c14a78a),(4,0x40530430330,0x9366edc3c1c00c347b06cc646e00a17d2db5821eb4cfa1d36db241b6f939035cbb4c0bb1d418a),(4,0x540440340140,0x1000aefb88a9320432bff38896ea49060000893c0d800429fb66c0109769000190792),(4,0x450350150050,0x6d83e465ca2000c007b2165719b6c62802be87520bc7001d89a3444025cde0009b3f07268c3e60029a1c6b40ff3a712),(4,0x301101001550,0x9833d9b8930001bc9fc136db60b0920be00041ef0a10c00255fe5d0d4186d32643609b0087fc000c7ffe0565a372e),(4,0x111011501401,0x180b5478080075c3dd3481217a30002e5d8736c00545ff260057dfd1a566c12a1d1b1848af0a),(4,0x31511411311,0x4012f6c303641ccefbde9520897541a0000266f059efae008f271a6d80441e16dbd480b63fdb1541e06c726c3a),(4,0x531431331131,0x10d82016234d113ec30055955f6a41b776db3302df8e6cc2abf6fdcd802653e4f5016b671f72),(4,0x441341141041,0xdc07898f511b2054c2fca93623f6457981d5ec364dc947dc6e13306246548e0650c467b5ef4219a),(4,0x351151051541,0x10db04c0001973c110c01b3701bb00c5d0e44db003e37a4436dd1cb3d806ed39f0304c37c00367ae46),(4,0x103003551451,0x62f5de76b6058ac00369e8b43fbc800aee8fa8c301141df708a0c0014a1ec403b4ff6c8810c631eecc0817f8000588f76),(4,0x13503403303,0x3c2f3720580de0009bdf54d801709f2403c5f0021c93f190012b38000d55c26d823065f4b2300e5ebfb4680918d41b76e),(4,0x513413313113,0xa06dc1180311fbd2800b21fb55b7e943334a860004fbd8b140002767ba6472417391c7b46),(4,0x433333133033,0x50c00146fea9b261a7d0c9b6c6403f53d70a605e7edc184f476000959e54db6dc960d39bb6),(4,0x343143043533,0x240ee657c0b09d31aef3087ea68f44365d1d9c29b60131ebf5294a0c023bcbc598064f50f06),(4,0x153053543443,0x26341b3cb888db15a0d02775b02b5b5d680005dbfa738fc55a78cdb12736630326cdc2e8ec4adb7ee),(4,0x4553453353,0x1020cc86f0dba74db05362f1004a9cf68ce0c0157fc4e607ffe43e6b03503bdfdcb476),(4,0x504404304104,0xc078bd8371834d804a7d82417bbdb44c39aec520448960003dde8d536c0019fde6d812c2f5a),(4,0x414314114014,0x4c005cdf6a9b000284f753005cf9809a322cf974033605a905c260e278108669a09e014cedfd2),(4,0x334134034514,0x815900001473dcd27df8024dcf3e7cdb726df26cfd6500cdb42ccc28c36f5186001053f0d807a3fd92),(4,0x144044534434,0xda469823ca930f58734179a606361d1fdc4f0c1a6060959800101b001aa8fc2db6a40490380045bf02),(4,0x54544444344,0x1300016a9e8716dea58000449d29b001b2fe46db1dd2a37631836c236498612d41a0a01f2a),(4,0x554454354154,0x2664729cc5986005fb2fec0818c06bd5b1a9008c625fe240c097a4f6c1e236c06039e4c006dbd15e),(4,0x405305105005,0x6ccec3e6e2327cd812c229fa6c005aa3ecd9b601385feccd80055dea936ab60159d7dca),(4,0x315115015505,0x6db68a0061fca9b6f13c4b00f43b08cc1b5cc0024973336d988e802894475182086107a),(4,0x135035515415,0xc1855800d3b63060db6dea618146cc00153fa0db60c58ad2040a55d807db6e93700f1d6d41c92d6a0df2),(4,0x45535435335,0x280d82d000011a7c2d902632ec43304536c001073b14a860139fedb348db007499f52300210bfd0800610e000216d8048d66802cc5e7aa),(4,0x545445345145,0x9bd51b00bf3f73140db7c76073800c39536007d1e72014c8f6b0443e090d26792c29a7ed8a),(4,0x455355155055,0x980038cafe23010e3f6896b730000445f86c01848f2014dbc10e02f813000ed1e09181e123e5518043afdba),(1,0x555,0x3601e41f638d81517a2a)]),(2523208,[(4,0x907985981980,0x117be606dab30775e80b09adedb65364c1c340582b3ae8e53679f35b50c4da2),(4,0x87977957917,0x6d8bb05e977027330ed6c2837c001a0fb26c1115ed1b6ed0c100bb301d8198675b00203e102a),(4,0x887787587187,0x12666a4acd1bf5020cea06406fd1d05367c3edb4049802c9ebe5325b46dd2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(2885192,[(4,0x907983981980,0x6d80c40dd38db24d80625b412017a5a5a60a6fa41b76cdb7ec4acd1e2),(4,0x87977937917,0x4803223745ad94118968f600107fe8d80457b424db601cfb42236cd2010a16503a2c9c860e),(4,0x887787387187,0x36719f790274600713d887360c73cc94504ccd727db126ec21bb6c300ee7ec12)]),(2983496,[(4,0x907983981980,0x69070987a980ec0ec7984806d8249020b0c9bcc58189d800c41b0e984d61e86200f875036),(4,0x87977937917,0x36db146f0f4106387d822370f21b6cd4c0622bd875b60297b000b93a3b230085fedda6d82),(4,0x887787387187,0xe838921ba71a804432014e3374836d8a0802fa8f44081fd900a140246dd06a)]),(2524744,[(4,0x950930910900,0x1436f92d6d098e6c0d9ccb404a00c014d82054beaf3344e1dcfc8d83703800d13a7a),(4,0x580380180080,0x1414598636677cd511b810db34a10e4013002af69cc285f009bd6c21436cde),(4,0x931911901880,0x340846c00a9af9a6de2db9440019c7c16605d30036f79011b002fdee036),(4,0x381181081951,0x50d9b27efc1030065ad10c3084f5004d80acb9015891afb689003cb5b06580a),(4,0x913903881581,0x9b3f003f5d420813337b78c21800099be861a0eb473d11c80fd9a12d826fd8e88b6dd9b6c0f852f5056),(4,0x183083953933,0x1b6f880b91e41136db3b6402dc9fe43da8212db14c1fdf21a69ca),(4,0x905883583383,0x36f1da874d8ad0634e5b000cc0fc736c9cb03d214c202463350708abdb0007d3eae),(4,0x85955935915,0x821361b6f8c00aa4fd4805cb67eca283336c0db84c11b9b071aca066),(4,0x885585385185,0x308d1a053e8666018db28314c7545da84ad8d2c65d1da6698ee34f3283e76c02593a13237ae),(4,0x507307107007,0x36005003e265551c00087fc930a765a6ba02297e80ba04a0b737c3a8e8d5019b5a84a86dda),(4,0x317117017707,0xa1a8c22ef3c51a7d0530c065e8f329a0e76a6c00a893d08dbb69ba209e7740a),(4,0x137037717517,0x1800203e835836c1331a21919cc9d8ed4012374d803e034a0df7982),(4,0x57737537337,0x9036ccd802d9650226db04e4ba836e9157da00053d3d1cb2ba31d10071c71d1e200232f41a),(4,0x757557357157,0x2c00706b400e27414d801b157b932646c000f77dcae1353ded219b6daad800688fd2),(4,0x577377177077,0x1b005b13608db54ca049bc5e8c111abe4046171b008cb9410960da8545e001c4cf46),(1,0x777,0x6d8886002b67ea)]),(3053128,[(4,0x950930910900,0x980b27d818a0840fefb053750da095b650966db6c40829300b3d9f32540e8b6),(4,0x580380180080,0x1b001aa7e4b0d7ff9827431dd3500540237c4b424d3c434dae419b4d800a1df5500dd260009ada4a),(4,0x931911901880,0x286db6ccd802b38f24a0c12c3577d04a8abd0e86506db688ff1b002176a12b6004c1a42),(4,0x381181081951,0x104a23e000207f449b64cd009034072815201b66c316db6d510d40319489a6b20c00109792),(4,0x913903881581,0x50001043d8db94c03ee1d0ab0363becd2301097b366da3143bc001951f04db26),(4,0x183083953933,0x120c00306f5360007ebe1c8a46d00010f3efda1b6e1200463a40ef5c0c440606f46a6c1002),(4,0x905883583383,0xcc3718015b7d2861fa362b14b4f00142fe6d0dd38005045e29003b21b0443cb46cd0d55b0001dcf8b625f0e86e),(4,0x85955935915,0x18054f6c096000e26740258428bb1d6006e1264bdd0a8400071af4280217fb16506db240201bd82a),(4,0x885585385185,0xa0dbb5b74c3f5e726265b004bd9414c91f62ff7307310c515cfd06a90db06),(4,0x507307107007,0x500479fe4189b04d8008a63f8d803daf6ae990d6d80096c7a227bf3c180542d18a),(4,0x317117017707,0x100040fe26c01f4f90739b69b088e807303eb668298025c6b01b6c52c56c20866c0bb4ba7bb6758fe003ee1a5a),(4,0x137037717517,0x8d90e0ce8e9b0344cd3c60141e3406200655fa79ad58084f44026c9d979414607e1a832),(4,0x57737537337,0x63074ed82492f4948019e5d082107e2261a0a6172fe88d804ae68ca0ddba210023f9a62),(4,0x757557357157,0x1b0003e9f04206d9a23fc86c0420e62cdb600c73e40064adee9483f1e0045ff20421afa22),(4,0x577377177077,0xdb8360c36a1246009302fd560c0821ecc9ba736d99b002c37d526d8985d1edea),(1,0x777,0x86835608ebbb076)]),(2897480,[(4,0x907983981980,0x12418c2a7f7901b36c002db5e4d0bfa009d31a4a46e0c05c9d1d302073dc9b25a),(4,0x87977937917,0x4db6242400650023c9d084d92601d91d1d60391dc2014db001747b7348efe002417412),(4,0x887787387187,0x360002f9fc603b4f47e98087dda81a60055f3eed000755f260212e8948daad967e77416)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(2995784,[(4,0x907983981980,0x238122bfb5036d0515b1820333607a3e883014bbb90543f8bcc92801eee8ddb4073cec02d819d9bc80a),(4,0x87977937917,0x786d55ea065002abcd399b0b847d34b7f981bda39400ce80b214741a2803a907a726820dc5b4048903a182),(4,0x887787387187,0x893801707be6a0e12cc52bb0031cb6808d807097d4014c0d507b92600898fc26c030fe4144034d7dda)]),(2537032,[(4,0x950930910900,0x18343007575f66936c922973001c8ef046fbd0dc293d1826db336014ebda2),(4,0x580380180080,0x3e1d40004e1fc1f5fc01c2fa3196020b60b65801836849b00289bdb9810f1ea1890505390c19003c00c543f16),(4,0x931911901880,0x3601337a14655a0336f5a1160fb9fe81523650032021e768c3a30ec0080461d803e),(4,0x381181081951,0x181ca3b0dd6c0605cbe6934303edc86f110088c7b6e5607e87d82500198fcd60bf761c2),(4,0x913903881581,0x1b0f9cbf08196db26236a6842d3f800109688f370a1610b4423602d986fc7900ab5f6cde80067f7b46),(4,0x183083953933,0x817578002717e8a006e29a126c0dca3e401306fde9088003eb7f998266089ffb1860368f3072),(4,0x905883583383,0xd814bfb0028e978b6873bc00faeb414c0801fa00761667b0011b978a21b27907868a6d8240b40346046dea),(4,0x85955935915,0x2408c120a2898011374061e373000455efcd82054c2d9e62236e88c9d04b6a1260524ba42),(4,0x885585385185,0x51cc07eda8008d92400b7fdc307cda83d4c47c38009a3ce0c17ef744264b5be886dccb493afa7a),(4,0x507307107007,0x36872b74249d9b00758ec7a50000503e6a1e3e66c35a6c32303e6f6099035b83e8016c82e),(4,0x317117017707,0x9925b6d9b286d0d91624e82cdb0afd0e8026c00425e4d36fcd800085bf9e),(4,0x137037717517,0x36c4c1378610026db910085df68cc01bcb50236a015e8db46db6650d92),(4,0x57737537337,0xdca8cf97468c19854b4047a06d130d8bd82ca00001f8f766d801fdf68a69908e10316),(4,0x757557357157,0x640a32ea6a0260b5da40691b6e91b6c9140e1436c5360288f64e98a),(4,0x577377177077,0x181a07ec0ca2130f61600a7b6c37714718050bf20e8e0c010364901721bc86241da),(1,0x777,0x30608ed33d3d430c413da2)]),(2508360,[(4,0x940930910900,0x2344482d0002107bc4d801d387d1b00878ca034815b0d102f6cc00133f4732302faed00706ee),(4,0x480380180080,0x1a7e1d63464920b9c2d80ab5edbbe40182f79075b6c1886dbb5185428fa62),(4,0x931911901880,0x1b6dd661b34a0066b1e405666b1d419212674165072ba037e5d084c1a346),(4,0x381181081941,0x31d60350b400106f926db64db166c00563fe2306ddc36f73130405b5036),(4,0x913903881481,0x182af9f6826ae708a0816647d4394d590601eadb8001fde84f36c00157be0da035947940c91b6fd49889580069da1a),(4,0x183083943933,0xb0303be3b423654f3b415303e1b5c879b7316c577d069e0a8846c4a571b00511d04c7eb81ab76026025c73062),(4,0x904883483383,0x1b0036df20860b4efdda4e378077c74e31044e41d256f9d43d400110fa26d80de0ba41e3d61f00040fa62),(4,0x84944934914,0x3cb0d66000edbb0926c53662c61918418a86c592eba19b6ed2308040aabe8530c01ab7b7ce),(4,0x884484384184,0xc4097b6fcc1f01cdd3c2120c4f3b00b51c8434c15dbdd9a01b133b41aae06e1305337740a),(4,0x407307107007,0x1b6e0c013f694a6c500dfc6101244e7434c1b66a86e143000be5f86),(4,0x317117017707,0x36093b5073600112de498b008db34436c9b1192fd00d36026c4b581c21aa),(4,0x137037717417,0x6c009843cc671e628369f41fbdb6d52013b3d928db74db00551d004040fa1a),(4,0x47737437337,0x9b009306f15b00950ed0626c04812e815b606e7bd80ad82fc938003c1f6143067ccf64d0dcc1bb9f46e89318c5a8386),(4,0x747447347147,0x3601476d10db7ae3e4d082613afa84b9b000542f436dca6d9844da2),(4,0x477377177077,0x8c08114ca0936d93c89f6004da6942024327a1136d4800e4979ac1d69a36301f0cb486),(1,0x777,0x86dd085990011b561022)]),(2621576,[(4,0x907982981980,0x4460d87925edc2237586daa2d8cc017e1c4f84d45c0030bf03e44025a019e6c0a),(4,0x87977927917,0xc1b61b34c36ee81ab70004549e68ec3c026874866d6574fa69b00630e411317d17a1bb20083fee5e),(4,0x887787287187,0x6d81eeddea0ad3c4a0053fc0079da11a6e9b602ac67901aa0dab423c83ec500172f42a)]),(2691208,[(4,0x907982981980,0x800db8f92773c83566106d35060206f518360454a7d8ac113f7a29360030367a287401fe79a0a),(4,0x87977927917,0x1b075fbc000d03fe6d8017e87b54212e8666016763d18cdb6c627db4649003f30e86280868e),(4,0x887787287187,0x136000445eed50117dde40930be09d811b6a9b00e5da8218016ce502281139cf0d8203c2076)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(2789512,[(4,0x950920910900,0x8004d41f2906dba50d6fe900002195e430013a6d40d36d936db31182d4a1fe8a3030efd82a),(4,0x580280180080,0xd806d8def130d8252df75b980b9af4671266f002a52bf9986a0141a7f50f4a0d2802a62e4374801c240f9a),(4,0x921911901880,0xa0d842caf6886500721182dced8769b00fd1ed943603a6b21924c0003227c34351470009cec2096),(4,0x281181081951,0x80e21801c3b42364248cf014ba8008103dfa0cd2088c78005aefa30c076b5a4a4600362f6f12e27b60e),(4,0x912902881581,0xc01b1bb1983600f6607ab9bc0ba01f20ca318d6db414981883404256b0052be6e93251efb000517e291a2),(4,0x182082952922,0x10093cf0005ad688b0593edf24d89850b6fbd454fc06dfa8111b640ecc0a64325b63f6179a2),(4,0x905882582282,0x181b8630000c934076c061278004253e8e68c6874b5d00a306b98ba113173dfdb35b3a163cf41250001ee0fe740002bbf96),(4,0x85955925915,0x9a17b136f4388062cdf6e11185f2979d29b44a0005e7d066dc08242ec5a4613d86bb6dbb6),(4,0x885585285185,0x600d66fb62f50001be7dd336d92a1b6d59b60024f0f7808bb30379d04efb1d38801a17a86a),(4,0x507207107007,0x61c094783a291b001d5bf7acd8025c6c51b00226e000413d253601df24f7363f771e6af1836e9a6d8a),(4,0x217117017707,0xc0276733586003129f86213db6c010d66f04db600081fc1835c3801387a20632009035044800208fa2),(4,0x127027717517,0x46c2100234b6c1d057b6488db9293e003f0d401c4300165bcdc837690028ad284aad41a2),(4,0x57727527227,0xc2daef00010b6c68500008e97c9cc6035ec6183b460042ee8564db736401507b3a0936daaf6aae409401642bd82),(4,0x757557257157,0x6c1d6ca7cd54005957fb0a06cb6c0231b50144004c3c7f56d83bd0d7a12624b5d0001cde7e993e6),(4,0x577277177077,0x2602288e004c1f20a4dea610ca9c46c10f3e0003ddf0791b000ba77cac36002963c11001facfd88982df0ba52),(1,0x777,0x2000fef90030813c0ef7d5f86)]),(2662536,[(4,0x907982981980,0x1860f94ada093042e700102bd0e980cb2ee083bcd0005bd5fec5bde012070000cf7e86dbe4aebf00470cb028db0033bd7d2),(4,0x87977927917,0x4db73626d66a069c95e46d8851b649436c6dbf45060008f5fc50060326),(4,0x887787287187,0x800a5ee861ec8c00f7700014be98a600cabd81b024cdd82aa03c6ed50109043d6ab5046406fbfd0e46d839a37446)]),(2531464,[(4,0x950920910900,0x2035ffc006d3e9c4e5d086f4d9c922e000e46d11986cfbe8636016eda404e6800620efb646c101fd82),(4,0x580280180080,0x132027ce09b0a2002b667d59981379919964141d3621debd0e6db3646ed3078112267900a),(4,0x921911901880,0xd805cc3a230099ba2510d202c6a2fb01725006fc4b89c0d3dc8728c18002a079ac2805b1efe80a),(4,0x281181081951,0x6d39951c80bc1f8e6ed400389f6e28300b41ef64436c8db6dca6db03601b7f8400e),(4,0x912902881581,0xa18036905f68110fb24500524361a980d93e000648d2130d809533076c4f16cc1b6e9b13f99762cca0268f1f40a),(4,0x182082952922,0xdd16c300020ffa84acc80001287e50f0dcd4c1a4cb000369e804d836dce0004cdac0e1e1b98000b57c90a4f8000b27d8db26),(4,0x905882582282,0x65301d8d47e3db4610d86b8f0050ee98a6c08cdf6c23000be77e9186dba4eb9002f75a42),(4,0x85955925915,0x192643027fa1d18a008225a4260965fb1236c54d8027b1fb76dd2205c16c209300abbd8a),(4,0x885585285185,0x136d92a21d08282d04d42536164da3f400683003c57fd58436dc186c001544f17e24151832f20310c064c7d04e),(4,0x507207107007,0x6f61e045b421083edc47a2a6d8006a3ee6d8000d5be936c0072d7b3119b31043e36f905130b9b2),(4,0x217117017707,0xba8ea106d80146fedd246c018aec23040c04f7ec02408a8cd30d801607e5100e2d341480101f346),(4,0x127027717517,0x595c0080fa08db0b3f8009e1d111157b6cc6dbe6001406f76135739100016b7cbe10001bfbe910c0020df46),(4,0x57727527227,0x661d3e815b01c953611360787eeee0958a99600576d3536d800531f04c002b2f44846d56008ab7d04d8029a5f96),(4,0x757557257157,0x9b0000b5bc4db749b001091e8a6ac9b006b807d0c04cb2fbe7e460a611f764dd2),(4,0x577277177077,0x10016097d82c3c6e72d20c0b1739e24605a9b90b468590de33609005834d43c942a),(1,0x777,0x4a0545ad8e848362e)]),(2703496,[(4,0x940920910900,0x9801997f374c0042efda4d8000c53f86d80cedf2076236261b8a6003b4b21b3236d87a27386),(4,0x480280180080,0x10db6046dfb4c0033bcf9367160e1002609dff61261ffbc0c8384fe7e6c3bcd7ed182180f704d20a6),(4,0x921911901880,0x86c4a0c0063dd089b60023e5fa30648c00a4f605c9b6c195043801559ea149001763ed4c54b3d0dda),(4,0x281181081941,0xdba0544360ab34ce808204e80014a53e421bb9b000d17fc75404518aba01360084ee404db082c3c0680e),(4,0x912902881481,0x136ed260d321b246d800157790c30008aefc1301577bc361215fda22180530f3e4460184bbda2),(4,0x182082942922,0x6002209a3a402141efd8e8b817360fb34db68b6c05117e820b15804ffa80a6dcbc852),(4,0x904882482282,0x14786ee0029cf48128e43b48d810e1b72066c004c35f66240d1b6dc10004ad78be236fc648ca078e),(4,0x84944924914,0x6c02975ed8d9a6feba2988c1aa73a82901802ccfd6fa000131fd83a5c86d933641cc390349279801b5c5a1a),(4,0x884484284184,0x1b8d6a75e424db74907f464b29ec7b4730db726db04230700a31b04ca0db06),(4,0x407207107007,0x13075fae9031b00965e8699c78067433f14f0204eb8410c40281fb184c414f90d1911bd48a7e880db16),(4,0x217117017707,0xc09079d5f402dc4e500a6c0106fb76dba62573200006817fa549d90000a85e0cdb0360547ec000581a32),(4,0x127027717417,0x100010e3d906f9e87e9b709b066106174646099cbb00c4613595394004601a3fd8a),(4,0x47727427227,0x224e6826db048c00b3300022ae4012008ff7a1d50dbc345426c726d821980ca043602bf37c82a),(4,0x747447247147,0x9b668c04f3b4a4d8078bed046003b8bfd131346d8074e643d4c0bd41ee136450f580009834d6),(4,0x477277177077,0x286ccc00a43fdca461a21e6798ac48f6c008351b029b097c31dadb0b706b081511fa6dbb6),(1,0x777,0x136dd280f4283a)]),(2801800,[(4,0x400200100000,0x61964e6420a3011e73b1610d802f59f8b3066b1d8236907e6d9d867040db00387dee581b60002477d2),(4,0x210110010500,0x403d7ba2021b680637e8a621b649800c7bd8217eb4623dda80b508d93d144f7b300097df82),(4,0x120020510410,0xdb078bd00031b78a2c6e432201b8380027df21e9b60709ef681081591ed93029ea7a1dd002),(4,0x40520420220,0x1102c3c876126639306e3c00be7b054db6e536fcd82df8c00213b9824c5040dc2),(4,0x540440240140,0x36da3b6c1389f36894304216d0d506540253002303e0f7a0a7ac79052),(4,0x450250150050,0xdb00017efc2d8024cdf6d0146f5ec5a04e464356314c0305c3494db0001387a9b000fefba),(4,0x201101001550,0x4001c2fe1619f7a1aa295e8cc4668a0d6b6bbe502181549a3c4c3003f23d16dba),(4,0x111011501401,0x1b650606db8450600646e98200137e3e8980893f6c6102b61926d80c43ae06f609ea65a62),(4,0x21511411211,0xc19b60210741a60120fdfb4e99b1c83a4ef4836de33006fb800270ec1149dd02c000f901a),(4,0x521421221121,0x77170074b72800ca06ac0cb05800fe9b066ceaef7000254e17888084b7f6292007209be59806123a0c66e79ca),(4,0x441241141041,0x301b7f357900d0d35060986c952943c8102021029503219311b2119b100dfaf44580099ba6a),(4,0x251151051541,0x137ed016517dea1a89a51b00da15a5a6dbd4db23802bea0ec9b1b000f0bf16),(4,0x102002551451,0x6df1b6dbb51da044db74a1b60002a5feb9017ebc013735e64af8e004dee80981c13b186a1ea),(4,0x12502402202,0x8646db6dd9b00036ffe8a0a019b3dcd3f4126c5304a97462db60002f3f92),(4,0x512412212112,0x4d80066e7f446091ff4324c01a60e0011278410b282539b8320ab7e30003abd359b0024fbe160449ac0ee),(4,0x422222122022,0x6f1aa118003f6b4911b24d416eae6101086dd11b136daa20049cc1e84c001639ece),(4,0x242142042522,0xa0045bbec44017efb748306f012f9b2810d8fb5ad118803d3e003d36a1a20011efea8b9798483a3da0a110f80551ba0a),(4,0x152052542442,0x1b60135dd0d0d9b50d8c092fa73f69b830400f80085e3c13602253a682db0203a),(4,0x4552452252,0x120038abc001763ee61b0a4ebf4c479b6017c34686ccc554be4049b6db11e7a8354c01e7f60450034a3d82),(4,0x504404204104,0x6c1068649a80336db12c7a70000ef381d8147300101e8ed20d1858e405601c099202a200a174810414ca39e2),(4,0x414214114014,0x4002450efb91b01de1c000593a024d053839000022ef545a7d06f41ae651b6af300234d28081ca),(4,0x224124024514,0xd8193b0017f7629b6e1886cd9060316744443000ba83ccda5de3742b1180006f7e46df2),(4,0x144044524424,0x286c8db03e491a7b3031ee6c8bbb0c001ed6c224086430004c2fc51b0e807f96a39b536e1e),(4,0x54544444244,0x1b66ffeba7457d8400d6386c02d8233cd56de3860c01ecd7b2ca802b24e9e003406a00272),(4,0x554454254154,0x362814d80023a743325feb24014c2d57fb1a03e03a19a6db8180e8d000fcd01fe6105350f3602b835006),(4,0x405205105005,0x1b0588fdb16490fb9d05a30e040db0752583631d430050e5781802aff454c0bdcf6db1b6c008a7fc2),(4,0x215115015505,0x11800683ee8db02bae0fdbe60024ef66b0c828a53db15b090ade00042cd159b6c0cdff3c80a60dcd9a),(4,0x125025515415,0x4601d4cf79182483e82590e346002af5f926d90ae790d4428e6e14157669e6d8004ad782),(4,0x45525425225,0x26c1e9ef8000a75c4a00adac0009634d65066c0b039b31004465ec9282824c0c47de118d856fddbe),(4,0x545445245145,0x4c4e0005343c11937d1da236ed87c9a34536a59d5d746198478801e366d02039ae4306),(4,0x455255155055,0x236d041803c21b646db879b60005bfe2600c93dbe49b60e8d80030bf56),(1,0x555,0x1402a7ee76d809cdec0a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List ExplicitEntry := [(2687624,[(4,0x907982981980,0xb2798002a8be6405eae23e136c008370c0551a7cd92280039e7dc99bcb9b24db1118a),(4,0x87977927917,0x180d47c0001e37c282fdff001079f45a68495c00445d0e2303c005737b70cc604c4384959d2535005079374026),(4,0x887787287187,0x403917c0007a87eb600e4a69887459400002927e91a0202efd8446000441d8653e5403d1ff3320002b67aa)]),(2785928,[(4,0x950920910900,0x8dbb1007dd78000aefd504bdb0d408013600a923c530b0d48db7e6de2),(4,0x580280180080,0x1b02d9f476e9fbe024fba364c4ad6e80597d23a0b065dd1b02360e66d5d1d2806b37d99d72d1c2),(4,0x921911901880,0x86e8d808fac001c7f302a6c70c99a1b6d3495746d14dc1b0b5d33d094d884005172782),(4,0x281181081951,0x340302ef0ac00c91f4cc36d8a6c536a00a1273501236a93085ca2b509100044fedca),(4,0x912902881581,0x136673011265065800e30c14b473682272361da640e82339aadbc4d802beafa8547e00d73c818a),(4,0x182082952922,0x30430b0009adc869b72cc300c2f940c99804001f24b3f9801b919604ba000e56faa6d1449b82d391800745ea00a),(4,0x905882582282,0x186df36003186bdd11b2681f3b68f91d87c0002cb7f2d8c8e3cd113e2e000d03f49a6b4e7a802),(4,0x85955925915,0x1b6c002d6f6ea60054f7f6cd84aed8e926d9301f4d8a4d8035b7ee8a1ba4982e43324081933fa22),(4,0x885585285185,0xc036fc80001b1be4200293227fa46cc38b8dd0d802fb08fb504c41c002fdba821b47243ed062604a3b046db01a3d1800065dee701fe),(4,0x507207107007,0x30c94a513bd6101a4c5064c60055ae8a421a2801655ecd29c3c90d30dc2),(4,0x217117017707,0x367d2f9c828827b0d934db0003bb7c8c00d71c0002d6f07d436e4c0398aef24db0736c00131f9a),(4,0x127027717517,0xdb60d4401bd16c0040f9eec38ff014ac60001996c20f893800080a7d26db15b078609d258c0c190b3d7f90208dfa),(4,0x57727527227,0x100c30fd0ddb1b1a2e8c930bfba800022e5e0600a85a82b9b6fc98005ba7f136c00aea07d100808bdc2),(4,0x757557257157,0x46dd22000545f7087cda0002313ff5008bfa02680016afbc36f10df3a0000393fa4dbd6),(4,0x577277177077,0x37152efcad00b0024ed7b366c011f360d50266006efe8a88c1661866c3a326d86d9a98007292fb510e170f8000be9a02),(1,0x777,0x1ecb3843ea124da2)]),(2658952,[(4,0x907982981980,0x36c2ae896e0e602d6b90042d5f00540e26d87568f94109000a1aef1230054807d5373251f40ba12864aad7000f2bb486),(4,0x87977927917,0x137098102d3318001f3745a6c43d1b4e8b5b6ed30db76fb6c0c49dbd0ce9bb76b61bc008e0f42a),(4,0x887787287187,0x1b6c0001307b181f8e854db766c0fb3e60b52083b1e39a0a20b1c31cd126c51a861012)]),(2527880,[(4,0x950920910900,0x9800051ef05b6dca42538077ff44141d2a0227fb3300eb97b448c0906c0014a69a4dba),(4,0x580280180080,0x120c0006f1782c8d936c65f48e786c00384fa4837b80024c07d90203417cfb646c18f37a42),(4,0x921911901880,0x12bf98335b98678baba82a21b052d7ce43cb06d8b50db6004b1dfb98860d0347f800a13e49060024fbdb2),(4,0x281181081951,0x3237080007d3ed53701efac74a36e120464ff3736dfb36da2096cbb036),(4,0x912902881581,0x618038ee80391dce5225ba000851eeb6e19b626467e6ca00f8a2fd414c022ad1d2),(4,0x182082952922,0x181bff9a36c031b6d03a60d2cbd9a6d9264a34c0052fa38f7f1cdb0730ea3de10acd9a326),(4,0x905882582282,0x36c0028d57f886c001b7dfbb36db9b6da26da03816e361c4648b2746c00085df4c306cc1b46),(4,0x85955925915,0x5180f18368c60232e00f87a1a248362b6cb170b21a26caa95e001f11e8719ff3649b6000b5bdcdb6c1dee4fdee),(4,0x885585285185,0x230004c7e8300b8218004bb3a213c892cb90336dc2323760010487c1b005ad8002abd0930c1104d05b6007aebc3601fe),(4,0x507207107007,0x118017d3000113f43924f660001cb5f54a21c0019bcf4580bf5ad1130d8036161f864034aa3280d50c0c72e8b4192a7456),(4,0x217117017707,0x60001fe9f436c221b5d69ecc329f8007cf841a90003867d19b0436bfda886db9c0bce530690e74902396),(4,0x127027717517,0x1000ec6dfd4d8d490e000f226c729803aa7000120b41621b2536485627500060790c19836e70010a745302d9743a),(4,0x57727527227,0x1b30f2e45a78206d89bafcb4b42001e17ec88db7cf3212be180ca1802372f748d83f62bd8a40c031d5a7406),(4,0x757557257157,0x1300b26c7cc61b679278900ad980258e4183340015617fac1b30c20c4600bb27ac0291da),(4,0x577277177077,0x360d81a90f9f4f88017c3000515d06900145fb44882cc21c83a86dda6c0b1fdbb6db06),(1,0x777,0x2820f0c91a50436dc2)]),(2630280,[(4,0x907982981980,0x8dbd1180c5354fd7276bcc453dca000879692a41b10249b414d8468ab34a4503003f209eeb6c3660be856),(4,0x87977927917,0x50d0db64c4563e82520c910d8000c26f2310d9840000350f130daa),(4,0x887787287187,0xa4fd80145f8000a81fed823271836c8c55776002e89c20e4d4000cea5e660d17c0040ad425cd901bf4f896883746c396)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
abbrev c10g10 : List ExplicitEntry := [(2671240,[(4,0x940920910900,0x469840c5603e6d8688b6273061556f8015a5cf048c1f330b5004d28f6f5241b2a0c05e6e506a),(4,0x480280180080,0x3600055af21973800077cfc65ea300751d82b4005abed9bc35cf40533956a06d3a8f800f7fa82280586b9012830013c97aa),(4,0x921911901880,0x1022b7b7610da2622e1b0c904583c001bff404da100a6d00191936db6042bbff8000a84fda),(4,0x281181081941,0x301a8f63d314401f6e18f930dbc301fe355b00d1ad42df6de39b600d22ec38803247b36),(4,0x912902881481,0x1b6c17d925e84300b11cd198179f61b610012574e48dc9418571f7d02a6f2014ef5bd430c06b261072),(4,0x182082942922,0x61b0021e3fd10d71cd98000a7bc8f26ddb60b6b384089006c56d00f663520f44a2080015617d9b6034373fa6),(4,0x904882482282,0x1b60004157fd608e9b0f9100596c86e9b6a3814c00024ed0d4c9c6ef3e87ca846a049a3a50d604e),(4,0x84944924914,0x4c1bd1f0e8e6c0c59fc80b086d94689ca78003dbba9ec2c7d1c91ecb002aed411328491b0d56217a42),(4,0x884484284184,0x6d8ac0a2fdaba600ab5a5880003f4bd5368a76b000a25f21034f18025672089b60043cbc1c804b0fc0021b3a82a),(4,0x407207107007,0x118d5868ed80eb6c0b94b3c822606a7f0002b2f43600647b1498879bc001caf638980eb35da01736d80019c7e49aa),(4,0x217117017707,0xa202307ee84c001499e0e65147e800012efc1364e2374f0124b000f6b46484601ec55b0290664001c13a52),(4,0x127027717417,0x52c68c03c3a3f8a9b269b00356fee60ae4ae814d8015f6bea82066cd801d2fde817379b2),(4,0x47727427227,0x46a04dc145d8f206cc02b2300032d6c5ba1ff25c000dbf5074940f2946000757d006c07481d094ce0fc7a00a0043beff8a),(4,0x747447247147,0x226380957d152b9fa029452f41a48249d1d0d0c6cdb001fdd2512b3ec0388092ec04da8e77800fcef45a6c00196fb2db002ac07b26),(4,0x477277177077,0x322446001a0f60a260d4002ddba15200347fd96c0a6cfa139b6000893ec8c4324982c69fb1a5a0045ff7d85a),(1,0x777,0xa08662821f1a403a6b466)]),(2769544,[(4,0x940920910900,0x4dba58bf2df0000ddbe29b6180deaf2400bb604bf600187f2149b00963403401115f709014db3d0e74de9856a3d7d872),(4,0x480280180080,0x50600955ec988cf7a1b3403f1a8405f3cdaa30f0d9c0994d05a4674651d86621b0001e37a2),(4,0x921911901880,0x402e9ecc15db047718005cce94902ed6d1cf66f562e86b400085be0c25023bde6c40ef678e8a9ba6),(4,0x281181081941,0xc3727f473a86f1330e9db0464fd83378a6f26a086c0d2bb418cd8002f4bc56ade),(4,0x912902881481,0xb000058af928141bd44019ef00226f0280397717b3c60d900297c004a9a11848b3c00133e502b36c07971ff52600464ffba),(4,0x182082942922,0x28618834b0825b06d825c9b00030bc00048ba8026d9a8666b00475f206200093bc5360053abdcc8177f07a22),(4,0x904882482282,0x1b00997abf2cc8ba63d40123650635fd05a86db54c33dec0025368e1d538033fc87484e3e860000a53d8d8007a10f46),(4,0x84944924914,0xc00ef0e000455a870901b36c013f7b70d03e00e7afd04a8a0de0ed2c86e9301741d0850db2),(4,0x884484284184,0x6c16a51d02407f3651a32bc8331517c0165b483605c9f800112de490986d59b4c0d02ad802829eed01fe),(4,0x407207107007,0xb0002f370000ee74a26c1989e1cd0c342e6a98164e43526da26db16db6d92),(4,0x217117017707,0x4e844c169891db800968d01b6dc2a01ffbdbd66129e7fec0d102552e00090348461c2),(4,0x127027717417,0x1b006f7e0003a37c9db6c0018edf04d8cd3429d00400e4fde34982c156be000938f64db00606f43520dea),(4,0x47727427227,0x50db7040c079acd42d11b06d90dd3961cd1f20000131faa1fb643c0a003f4b9929803ef700015db6214300257fb66),(4,0x747447247147,0x143583836db44d82b8cb000391bb9640000805e8cdb25880135d8000d07e805301c6ff791a30a344ef42a),(4,0x477277177077,0x4005927f53060035402421b1536afc5dc1b0f4a0d90c633155e404988da7800852d24da0dea),(1,0x777,0x6ca8086c28ca77a22)]),(2540168,[(4,0x400200100000,0xc266674928000f9cf64db6c0203fffa22d3e300982a4b46c90601c05c2074e2f7dae10402003c93c000e9e792),(4,0x210110010500,0x800122a3e0d362a002edea00813e8e64c55d79b2338b36001836869b010d34136c0002edff2),(4,0x120020510410,0x69b6c60497f7888647513281198a0249811c336c05e1f6230c0022ff82),(4,0x40520420220,0x2c19fc931a832a0d8000af1ec918000588f720877dc860db0b6a6826d43a6d9400508602c46c3a),(4,0x540440240140,0x1b4eb8b0019c7d1c540c86c9427e79a336d54db7418470049f7dca40495ae1e6c1a7b99a),(4,0x450250150050,0x236a5339d419cdb6c6025269488c061a37404200b8dd028a800195bd213606a75600011a6c6a),(4,0x201101001550,0x3624ae8d815807e9c0016af43a8504b320726c0c68ee62273edb22673406e9691808bfd04280032375fa6),(4,0x111011501401,0x3611018e7e23000215bf0b174ec01327a86a60010bb7c5818003183a05581879f86436530905df5054126ab0010da744a),(4,0x21511411211,0x3022ef6da3378e601047fc13007dba828802794739503d2b00117b50536c04aaf0007caf379b6d47000a97a3a),(4,0x521421221121,0xd80d1fd820860b6acaf0bcd80babb0608628ec346000618fc4506f936d91b3590fb6012),(4,0x441241141041,0x2630f8fca4502ab8f8003d6690e6010976044499008225d80221829efec00890d4db62236d92),(4,0x251151051541,0x27fd000df97fa2d800dfbf25309171650350c0001ad3f5141d2804065e896456680168a37e18724b002f41d8e),(4,0x102002551451,0x50db0002acdf44026c89bc1320f2e0056d36318c2f9802007f5260f57e4d42540011effa26c010fded8b5001913d82),(4,0x12502402202,0x26407c1f731400474c000c1b95e9805d5d007b43e81b941e88a1aa8d80016579a540cc1b89a2c8002acfd1e),(4,0x512412212112,0x110000683ed03000074bec19b664161bd10d436db71181e3d7a1a1002c5e7b432396),(4,0x422222122022,0x6d801dff9f14091fe0027af364524746c0c238889b00f5e69260c9e3dab36c141b03a088c017405f9a),(4,0x242142042522,0x22096f5f4536dfa20176c1d654f68009b6294033b7c0096aea0c9c4fd801f3bf6a9293db626d863fe0000c9dece),(4,0x152052542442,0xdb726c202dcc9169de8c5a1840d9ad82582e5f005eddf6cb6c002f29e289efe0049aabc0c22),(4,0x4552452252,0x1b6c50a5f61a26d800084ffcd9ba379800041bb1293049a99d410b339f26c00ad25f61002f4b000203eb002),(4,0x504404204104,0x408f17b031086c108610daa68223769b41592357608c051bf0003d1f42a8017597d9635d8fa12),(4,0x414214114014,0xa1b750db16200078de86db94db6e08c5f39f00002c0f3610008aff6e980cda37f86),(4,0x224124024514,0x1b404718361e09d79b68a6061360014cfa2c7f6d8093a27e484504fd58d14a001d49b280d1541e4190dbfc020ce616e),(4,0x144044524424,0x1b601c8ee501b1890f41938491f6c5900903281b45035bd8004c4e835191dc4e0008b4e824d9d32fe430300621682e),(4,0x54544444244,0xc21a600aa3b01591ea20003903f51a164009417bedcc118f7b336e1981f3e003fda83983fbe00b3e7dda),(4,0x554454254154,0x36c00a6fed8db6619679dadb000e57ed94db8236dbe6040c274b70f01b600356f78e),(4,0x405205105005,0x3301dfadb642d55f2074c564f80009ddf03018bf3a788d3e42018fe7808020335fd203fcc36c00587ef818600a27e101a),(4,0x215115015505,0x6b7fa08d802f1ba2110d80066b7d02273a1f580ff3646e183648860aea4d10b060de1a3a2a),(4,0x125025515415,0x86db32306b93eed01fe6d95fa2fe8240b87f900a10dbf4c1439183076db64e),(4,0x45525425225,0x1b02d6f0023c05e0d81337efd9b3f2a8c000b2b9051c0c8044670d3169814c100b506560ec9802bc4fd2),(4,0x545445245145,0xdb60db1efe6c000f00d012312d3cf20f443609a8015ebee8c3650df4eb0226d80618e32308802e7fd101fe),(4,0x455255155055,0x802e927e8d40042f5aff736c4dba6e8c44300b4c794129b6dbd5b002cff78e03fd4326c96d2446d9a),(1,0x555,0x36c10f86f6a6c0c3f9fa)]),(2655368,[(4,0x907982981980,0x252f017d300065ba210c00003cff14c60d84006fe398193283a086f19b0f8ffd8136003727ea),(4,0x87977927917,0x378b0d6732367161d9c81a3406804150e9463773f21a9b6df1b048c66d00a4163e7681bf7801d5da3a),(4,0x887787287187,0xc0424af6464e6218034b760e9a35a36c88c0003a8f3360009abc18861e45da1145c6800a13ff66)]),(2524296,[(4,0x950920910900,0x1b766c2b169cfd9b626b3c7b82610b1068895e7300002aef323000d36bed23047398005abf6106c05126e876),(4,0x580280180080,0x186e6e6adb02c739c26c027b3a0ab001d09fdb766d8bb6019229f6884059b47cd0cc0bf5e0027bdf46),(4,0x921911901880,0x4f420026b79f2662ac36a0e6028bd8001445a32623db36345060006f57c936c038f17e66c01607a832),(4,0x281181081951,0x6db6849da300034fbcd3c433c746dd1b01eeea1c9b6c0d86f52bd84530fd3bb9a18c06e165a4a),(4,0x912902881581,0x9b005fc6bfe60aeb9e66c2191418085ce0007d2696a8007d1f62b6003f4df74436cbfe5cde846c00189be4e),(4,0x182082952922,0x60f90391a300bb09a7221b6810dba4c11778007f5bc130c000d47fd08014d5edd244f6f4306),(4,0x905882582282,0x236cdb600bc9350466c2e1c5a39074b4e41528000785f11ad7e80c5000280c7f246005125edb2),(4,0x85955925915,0xc03f5edf36c0131f444db36785bfebdee340b0085b628c8184c3434066c04a45edf1b6caf6487e82e),(4,0x885585285185,0x130b3217ec38c36dda6c0c8c0de74a00ffc70bca1d9b00251fdf3b134f80306d8e20026afa5e),(4,0x507207107007,0xa1801503da36c0146e8a92000944ba39a007ebedcb368170ec3f40753bb049b4ae7259aa58604a),(4,0x217117017707,0xdb60003ae7a261194c00be1d069860de337b781ad580266e89421e9b6c59b0b3c2b5000eb1ca0a6),(4,0x127027717517,0x1404d07d1c18288bc002987ed536610d801807eaa6db28d800fbdbc5cf03002283bf66db6001a84f66),(4,0x57727527227,0x303876c000c6fd1d4501b6a2f2815200415efe51b0dfab73545d1cd81b0c4dafa19ba211b6d82),(4,0x757557257157,0x364336c0035d37ea9b60022ef7e93d9cd83cc3157ec7a8004bebf9bf30c8d991da),(4,0x577277177077,0x14016c660010176989b002b5179b323536631fe00500f9ca5001e9fc001b7bc1420d6598e37836360081f424c00172782),(1,0x777,0xc1f278020ff9fe36da2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g10ok : ∀ e ∈ c10g10, c10valid e = true := c10good c10g10
abbrev c10g11 : List ExplicitEntry := [(2626696,[(4,0x907982981980,0x236c49b789862ff000bb7b1b6da246db42806e622f609b003157dec400347f8a),(4,0x87977927917,0x1b60008f9f89b6c931ef9e7e9888759fc812280003f5ee6db7e988e3e0050fd60511b36),(4,0x887787287187,0x3a06f480005e7f3491be4cc86c009a4f68ca00b67dd93048db9901096217412)]),(2696328,[(4,0x907982981980,0xc042ce7ab65017216730004a6f55b009ca9fba7086d16c01784ff26c07951fb6183730003a6f9a),(4,0x87977927917,0xdb74260fd008206053d7747585e9761ebf319d6e400005fbf06c907a40f83ea0ab011b7d9a),(4,0x887787287187,0x10c81cdb00abbc00042dfcc80069d6f8990004bf760a9b6c0ee5de8cd82e8d0000a27f83360386d696b6d92)]),(2794632,[(4,0x950920910900,0x6a043bb4bd0936c9e408d5f000fd07b536c518462d164f60ab6db2448ae800a7a2f676c0151180008f5a3a),(4,0x580280180080,0x361762dcea126c001faf54d82028d1a79b0013d5e8a0112d8003d66c5a21b5736e402b406fa08676ea0ce),(4,0x921911901880,0x36f110d9a6d600f618c000cf6d382180a5fd3fc8449edba2001d87a27051021b000550782),(4,0x281181081951,0x6d8249a8d408c1273a33543246d7f036189da3e749b25836023fbfc81220060d8008ffa2104807e0001d5fc2),(4,0x912902881581,0x61d72e6e4dba48001657f080027ff57304687b6044f53816766ec7a0081fd856),(4,0x182082952922,0x21b001d3c3e2c003cff46505c44ede9b6c07c7e8f950007793fc7c2a5f376a1bf6),(4,0x905882582282,0x36c936c9e629b004c3b1e4219313600d79ed56c000c8af54c0010bf000176f441005d77b60e),(4,0x85955925915,0x985215b6258d47011768ccc686b800b9fa1a186dba50206186d9a240c8da339821a1a72),(4,0x885585285185,0x1a08475d06ec36d80086d1fee42343600414e66ccd04b4a37201db20bc9000c1cef60006c5a133090db002418ca011012c7721da),(4,0x507207107007,0x430196750904e1804c1a5b64746d9a47b85d18c26a68d0906000bcfd9336d800581ed040200a),(4,0x217117017707,0x686e5298d048d8004aff04db64d028c598e8144180f950ebc830dc58617502620075bf62e8300c0f07b46),(4,0x127027717517,0x119173380770cc20249808c71bd18c545fa8026d41100ce860005a7e9ad08cff00165720a6db06),(4,0x57727527227,0x296f9800fd97e09b11efb3d11675eae642921b87a4005a13e230d8242d3f9087e5001077f68a006cd4f86),(4,0x757557257157,0x12ab8001387d88f1cc5a3b98adb610a335680f2005e37f5741120e8d5186d80a06a9e),(4,0x577277177077,0x43002c46bd5200a185ff073079d90e5b600575f83900af3ce4c2737a314338f30000565e26c9052),(1,0x777,0xc8445c00b07ba82980e5538f86)]),(2638984,[(4,0x940920910900,0x4362f5066b9abe821500081cf626d8002205f750709d062d6b0128f820522c00ed157b64dbd6),(4,0x480280180080,0xc12b5cda3200485ba029e065ec686327bc0004ad79a62fae3001c863454db61b0fee7404c8c4202c3d6db002c147ba),(4,0x921911901880,0x6dbb2255f6002eabf8a6b561c00577941460b2da3a6c0cf65d184601f159e288c2bd946d810805a376e),(4,0x281181081941,0xdb0107d2ff36c1e712e40001403f9301e5ac006d9692cd8ec73ce6283003e93da3880078fbea4094060039af47a),(4,0x912902881481,0x1b6ccdb729b6c10299e8d1e9b0087a25ee6d34459fa003173a04e5ffa765062),(4,0x182082942922,0x6181e80700011274006fbe014c7d1530968c9009218850bbd9a4c092310ff2c00b9340002d3f94db72b6d82),(4,0x904882482282,0x36c59d57d815368cc0254e789b6d53c91f06000917a298ea34669885974a0f3fa1b0b336a5a72),(4,0x84944924914,0x30a9fcdab886c00e59b783200969ded460d800581f09b6db6d4db4036c5e68e88c55000df7db2),(4,0x884484284184,0x4db14849f002c7b0001053447a6b0c2cb640026bafe38802ac5ec1cd82dff3dc310dd9b011c160001ed6c0a),(4,0x407207107007,0x36c0047af66d1fe84f4b002958e25b01a4e3a6336d80067d9f1086c4a3b26e8441426103000069de2c7a3fb06ac6b7a22),(4,0x217117017707,0x36d8241470095ccd0d60fc3c0061f80004bde2835634649a37056f6d09821800fe9799a10b470052a5a5a),(4,0x127027717417,0xc08c4d91c386d5660dba86d9a6371cf1430269343d52011e7800579d84621b0ccf422f43a),(4,0x47727427227,0x4da203d8fa0116d9ec000adb7a086db6cf301f3706dcb100075bf3141801e8c6f66),(4,0x747447247147,0xd8000d43d47f31b643600259bcd1002ea0cc1db042b3a29989f4780041c7ddad37460db26dc2),(4,0x477277177077,0x2e476316cb02384300af7bbfca6ff8017c3901623610d9b286c14327ee94434e6daa),(1,0x777,0x4ae980a7fedf2)]),(2623112,[(4,0x930920910900,0xc103ae806d8409127a404cc06c9f000331e106a9b629b00249c20518366886c236dba),(4,0x380280180080,0x7eda800035dfc10408c84fa2d201b7e0033ce6e1a8dec003bf3bf2e428418aa69d86d136000245f410001357aa),(4,0x921911901880,0x367831fcda08d8aa01f295ed5f96036000a9bf6a9b015246884a4c86000222bdd283450e17d7600f2060194f03e),(4,0x281181081931,0x30c00b3fc801b6d998242ac20736d20084ecc20953c4d800fdaf723603f084792),(4,0x912902881381,0x666b1d10420f00738f6288559dec3726d802813d1090f0d3cc00b60a1681ee52003d7cf23d9da88da32),(4,0x182082932922,0x13002ccbe210d110184457b136d80012bffec7cf7ca1e2fb0004497d9e0804c0b0025c6c2260c014fa7ba),(4,0x903882382282,0x23cd079c00228b421bef3607222fc81310c016a57ca80022af166d82500017ebf19c0d7fae41f886dea),(4,0x83933923913,0x26cd3c9b48192218801481d102916a346c5261682cdb422f179e2),(4,0x883383283183,0x5e6f3606d85ace798a60690e6fb9b6c99400ac307b936a4054d8a06307267a802),(4,0x307207107007,0xd80041bec6540163c6be8364b8fd16e40d1836e4046697204c2cb73036d54832c69683a52),(4,0x217117017707,0x23fd1a9b600b4c83d5e6dbc36fd50c002e5ff30db65420c3b5f40a46390db56),(4,0x127027717317,0x802be66d81ec2c7c3011100275fa0ad800581f88ca721b0591a25a798441f6d53069c3c000a8ff05003f3b4b7e),(4,0x37727327227,0x649c8301a73c1ea62627ed136000dd5e012572000fd7bf28c11c00477ff16d91ba23025b98f44a504832),(4,0x737337237137,0x1184e60000c83f05eed0002abfb736c0360b00030fe411611ecb34084d896a73082c25fb46d1236e9607e406),(4,0x377277177077,0xdb60046a9ecdb6c00384f454444cb7000470ec01b617ca9e8062f9c084f989b009311b04d36c000530f7241da),(1,0x777,0x11b7a5bfc04115ffaa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g11ok : ∀ e ∈ c10g11, c10valid e = true := c10good c10g11
abbrev c10g12 : List ExplicitEntry := [(2950792,[(4,0x930920910900,0x36db6dd183b4506dcb7a4065cc5b6810bfbee8e4c9886d801f853e8c04e19c87a),(4,0x380280180080,0x20001835fe801bc580006cda7b3656e26e6ecc3017c002e4d053556436fcc49bde00113f477483003b2bc9b600428fda),(4,0x921911901880,0xd396f802713720230092fced312623a10db1394646d05b10db004b60f73642173000e91b476609f53a139800ef3000144792),(4,0x281181081931,0x86de1182af3c002952d1d886d888016a6f6c508644a5dcc936d81ed5ba08d81d869800040fa52),(4,0x912902881381,0x1015dfb6e919e7008f765e0cdb6782d6f6dbe610012e3b0362ff590d936d918240f60e),(4,0x182082932922,0x28605c35e7919418aa00d3fac0e6067dd807400cc9f6e6db2604307b414218a),(4,0x903882382282,0xc3303d2d46836bc3001755f42678863773a4f07f360a627ed3c0009bbfc1b0052be4353613f4fd8a36824e4e9d832),(4,0x83933923913,0x4017a6d24d8a752fa064c0f225f6e2001675eacdb54d4746ae6de9b6d8a),(4,0x883383283183,0xd98740045bbdea28ae6f5c600188f202d84b5e41822043330da00478b34d6401473000db3443603dfb7aa052),(4,0x307207107007,0x222cc01bee8d4d8033de7934c13fa99ee0c42cf3fbe123f14ec2212b5a80000d73fd1ceba1b74c90d7001e36809b07b2ce505a),(4,0x217117017707,0xd81eefbb2800bdcd092321b3cc3b3aa0352629800cff4641debc0065590dfb3760029299dc6dbcd01fe),(4,0x127027717317,0x7fb98002346f5584423cd19b014e09c812a18001937ab236d805d5ac169607a3623b6f000eb1f16),(4,0x37727327227,0x2a67b62447856a0061aef7000216d435903edba402607db801357402453b00c9330666db801111bd199600121e692ca291a02),(4,0x737337237137,0x10dbe1004dfbd8e6db139878995a842606a7c878b6c1f937f0bd31a6dae966db96),(4,0x377277177077,0xdb00056cfe5b0014bc7f5220c218fa124368d3649b6299023b800914e3360170fed301fe),(1,0x777,0x1b81898b800084f63ddb600ae9bd8a)]),(2721416,[(4,0x930920910900,0x6c122b8008934e50c31302c0024b5a1261b4013763e8450c01f58fe69437641a60350e6299404d805347a86a),(4,0x380280180080,0xc18003c7bc8db3058176294db6a6da539cf7a1e4f040035113e0e4000d9be9cda1a62237a02),(4,0x921911901880,0x1b64083863d886efac0047cea71fde7e6db04f63888bcee9a22370b6002ee7b46),(4,0x281181081931,0x3001836000288c20631d62e00aa0f68012400497a5faad867df03de203fd007fb50a0f47ac0aa8001634f47b60f5474e856),(4,0x912902881381,0x40ff5ca0c36db564017e1ec4c08ab5062a6da8c2400a8ed1d85b370724dee826db2),(4,0x182082932922,0x6c01a857b18ed92ddce0004cdec325f63c000dae7ed8a0001aefaba844db1ba07a3c4d8987c3e8b1d5ea0daa),(4,0x903882382282,0x21a7fe60d36002bb7be126ddbb13ede003f4ba152000e8ff4a20157c8d113d111864362ed810b9ba72),(4,0x83933923913,0x232402981bc4254f6c5d36cc430160ace8c30fc8c01ac9d02cd125240d208cc4c0071ae836),(4,0x883383283183,0x18521b80020cd428bf9e66f2c0c1414678501230f19b6090e02f8fda323000737fc82246002e6f8a),(4,0x307207107007,0x36500360023d17926d9af723c0f3d338021a68c9428630106743a4dba11b04c202e86e),(4,0x217117017707,0x803c6f6e9b72886dbb4400b65940c13045cbdb91b84c81b726480190d9a),(4,0x127027717317,0x1b0d115ceea00480009920f66340f5b004afee73051d380038bf60e4604669e80d00a427db85ccf80d5288f36),(4,0x37727327227,0x28629023dc00100941f0005f0e874991b9b0032f9f4984460ec41300366d7aa2071ad80146269411268000164fb2),(4,0x737337237137,0x1430297ff62484b402679ec1de605b4e001247a14c366e640d893003e77e09e32ee5d41ead918a),(4,0x377277177077,0x4d825dcfa29825f9ac009120b43847604c90729b64283729825c7800ed65ee230377ef412),(1,0x777,0x26db636db2)]),(3049096,[(4,0x300200100000,0x3008e51ec1c261798d646d81002401f9242e750151918ba33b40c986c1af22fd82d8078bfbf6),(4,0x210110010500,0x318f012bf50236c00194f8a906007a3f646d3f01f36286e4600983a11b000ba0f94dd01329c6c1a9da),(4,0x120020510310,0x3431dd8d42964656f000249f748c05fb76c046c1b0000a67f4900332bdfc6055664fa3c4360032dfc0cfbedba),(4,0x30520320220,0xc1304ba2999bef00112dcd9300ba3d99b7ce21836680d1bc632260420d80701457800fbaf46),(4,0x530330230130,0x1a0c0971840a081804fddff92042473066d508013e16a1e6da238d602ad6506298047bbdd2),(4,0x350250150050,0x6dbd788600087d7dd108000761ee306003bc0f34c069ec002f9d3d3603e813b16e161990de8802c98f44a),(4,0x201101001550,0x50db24d800c5abd136439ac59d24c97b3470c86670804c01a17b3730da98262e742a),(4,0x111011501301,0x3600ff7b436c08a825f748db004fd1f8326fa62280400c5490d8336d9247052e0ec868fe6dba),(4,0x21511311211,0x607cdb1b70933086c01307b049107e5b181da8607cf7c82bae06d8a845ef06742a),(4,0x521321221121,0x1b453b074750c37cb4750a623726c41f5de4312c0d80092cbe68001e77ab236cc46c10740f7ba),(4,0x331231131031,0xda6235380aabb406e6c68b2bd0660773a30728206d7b9e100141b261a9390dba04bda346),(4,0x251151051531,0x80067b7b9280131560006b9a813360002c4be880a37ad874c26af766c01c7ff37330d49806a13dca),(4,0x102002551351,0x40095fd28100096b8418d30335a0dcc485072e62986d90da0c0302e0004a3b129808706000a58e418db6d8a),(4,0x12502302202,0x3000c215f1305024db78306f21bf501fe6052c6001d5744182c9cf0000d0b4a4506f499b1b39d18a),(4,0x512312212112,0x13626224fc83d58c76f3666d0a915bb9044c5ffeea18168f618b0fa1e43c6d804edbdb2),(4,0x322222122022,0x6ddac087fd926c0b99e1f620507a23002c8fb66edb5440299721b141b000166782),(4,0x232132032522,0x310dea6c8a99581d90f080599f0002fa686810240020004717d22acbc40b153d0d00d8013fcbdb2),(4,0x152052532332,0x106427ed4db369b666db78603fcc52d3002b970205383ed8bc4705802a4f20e50089d6c0006b9a1a),(4,0x3552352252,0x135dc0049b5e46dc1550f750f5051bec3046009f2c7d9a4883117314c300bc16d0532114db0007d2fa2),(4,0x503303203103,0x407c93b4126dea540c0f3b435b44420e88b60df7982980e79d419c8078dadff66db2),(4,0x313213113013,0x6088bc00366f6210ee00f38e836604493e90588009d6c7da628bd90c5b6e0f665ba3260639d97ed23000ad3f9a),(4,0x223123023513,0x360094567a3ccd40aa34c318041800285e6088d917cf6053ff79024503017b3b405014c93000e1db426),(4,0x133033523323,0x20ca7580052fc8218267d4194d800ef9e430c01e6fd190c006846000b6de03013983a0de68c53a11b6da2),(4,0x53533333233,0x1b6c00055ff810186778000aabf6e21b721001426a14a401d676c1268b1802cb736a9b65071faa011b690c6),(4,0x553353253153,0x26006977e1cd95041e00065cd09317a5f000ac7fd7b0cd8c874cd992439cccc146e8cdd2061537419537a80001befb06),(4,0x305205105005,0x8a05364dffbcd5989c0ca07e4181f9a226c6997f43900887db769b46c0e27dca),(4,0x215115015505,0x3097bdb530dc53a35303dd4692b6c668c9c864918537f5808910760cd300813a00c177230002dfe41c2),(4,0x125025515315,0x103abaf2121001a7bc000923f364003462f55b7e88638db0daa7af4472046f9b36c022ffbd6),(4,0x35525325225,0x2190a4bc00138650233001787db047ce7009ee4f60db6ddb11b204a390c1500bb741160364e),(4,0x535335235135,0x36db643baf8003d43ec9b6c8c07ce61808980214e00212e82302886501336d82ec61d2d03e1d1b2),(4,0x355255155055,0x21464002e2c0ff660d04260782fc0005bdfa86adedb14db613833f4348c07ba77435413e5f0011d3453680bc68f43a),(1,0x555,0xa0c0060c0fc300d07c003e287ba)]),(2922120,[(4,0x930920910900,0x1b6c8b00012abed305efe0043269040014c7db56081bf75030e10aed09186000576f70c4336),(4,0x380280180080,0x1132bfdcfc777fa00421815be4e80db00260fc50a066a001bfe5e2e61ab1e00067ff26f1b008efa3a),(4,0x921911901880,0x833a2f6ddac80d578c00079fa5b3653b5f0011c169890d12b2e001367a23186c89fb399132851ec443000ed2f76),(4,0x281181081931,0x2273d834c8ee06c101b7000466e1052601871fba35739b048db9302b35ba4054db66edb36),(4,0x912902881381,0x403d73ef1b6cd08600013378b187c90f87913d81eed5181c91c002d9da6a6db6c9f10dc2),(4,0x182082932922,0x6c1427d90200bcfdd05646d8c4c99a3e46191010bbcd536d800bdfbe840600a),(4,0x903882382282,0x321b8fa4c868a01e0fb0a586c0381b5f28a06c5dcfbc000288e348d83cda41874b70049e6100a),(4,0x83933923913,0x6cc07010ef43090239a16a02c1002f5cb90236006817eea6d802f513ec87ebbdd40de75f0008057f13003616d01a),(4,0x883383283183,0x3720e0ec000d77a8d80009c0fc73601293000595a6049829c38004a1d40528641306d06c3f4db6004248fd5817ce80002b9ffa),(4,0x307207107007,0x30d16f6e4d8a0228ec6a500248fda1b70a0a67c002441eeec80e16c72be2300096be8a8062739d2),(4,0x217117017707,0x4da1b0013d7d9240ca75a11027ab003d36c7246c365cd3690082039eb4e969b6ec431d67ed1aa),(4,0x127027717317,0x180595e00052878bb177f7b649b311b749b6df11b60156b631d1876d8c1e2),(4,0x37727327227,0x13624d26f3f9926c19217461b0805910f34a44e801b648d20164006d97214982f99c00258da42d80120600041ba1a),(4,0x737337237137,0x23704a3d00427d7ff5c86fd5d24403e779d0168aa4d10808849d6004db600121b7ca9b96),(4,0x377277177077,0x2326d8399b840091b6d8adac800234fc936005230feac1ff7c004bc3dbf736010433fd2db00033c782),(1,0x777,0x36cefd5ba62d827ede866)]),(2692744,[(4,0x930920910900,0x86d81b606c6e824c00b5bd9082c3f7681193080bd39b1b3a3a04d0d10ff36c95cf600103067b2),(4,0x380280180080,0x183dbb5043600cc9e8c4db60980146ff048c11f934f15f7c0054c9f148db666d800340f92),(4,0x921911901880,0x1304741b682ce28bb1d415861df993a0015df46adb6a400feec1a740e9e834111079b60e),(4,0x281181081931,0x3780d802ed486c086ce000d26e8269b00f56bd0b1329c86dd98256ada0036d82940bc80028aff6),(4,0x912902881381,0x2836c258eb7790e3c03b9d09c819ef4e36db15b0949d00005b53d93fa7304db6e021aa),(4,0x182082932922,0xd80923e8d36c09fdbba1a6351a6618b6dbe504fcf800a21d106c0f6b983469a831182fee4f702a),(4,0x903882382282,0x6df98375b001e89eacd801582fd29b3793679ba4bd4c000b03dea6c00d355f8306bee00284c2036),(4,0x83933923913,0x114083cd82d901307bbfb6ab6c0e10d68c90fe8dd3608487506421802d7caf95b021fb80027ed8a6),(4,0x883383283183,0x30058fec4c07fee82736d855aa35e230248fc001a09e17a6005003fcb6cb0f6b69cedb00a71f90336dd2),(4,0x307207107007,0x5cf9001be13d89b01356889816cfb87d0d43669840dff3326d510d800ba33fcc1e53d9a),(4,0x217117017707,0x26002c5ef10865024619303733f800020cf75436dc472a6df1c4ca5ec0007c9a7a),(4,0x127027717317,0xa02829c00236f034027ff002163e59b003ecf4426d8b0655cc846c87ab5fa332001c94fea4045fd1aa),(4,0x37727327227,0x6dc803b905daec01d41a87a506de082d4d7083134ac80403c7618cc5c63c00ec1f0824d45a),(4,0x737337237137,0xdb6f536c130219b00986c04e1ce8c946bd0980192870251e8706c58049e091e06b80430db76),(4,0x377277177077,0x605387841a6db24605f3b14477f80004b1e69b784c031e9efca898a9ec156db2df41aba32),(1,0x777,0x1b6df1b60c057e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g12ok : ∀ e ∈ c10g12, c10valid e = true := c10good c10g12
abbrev c10g13 : List ExplicitEntry := [(2791048,[(4,0x300200100000,0x7fbb00898e88603cdba254db0000fa7d54c004a3ece6c0ae5edb310db65b02b58f78db606886b8de),(4,0x210110010500,0xdb64c424500002a2f9b6daba41b55009383f62998027504c60568cf3c00481d84a),(4,0x120020510310,0x9b64cc4299fd81663a6bc00c6ff154013f3d6e6d6026025d6f6bc8d39010c619b045000a8b82052),(4,0x30520320220,0x1843a3a5b6552f500650604fcf208db2bae88d60153006065ecda7490013743c51fd320005cffee),(4,0x530330230130,0x5d1cc4706de24db986dc39b002b0af136009cd7abe50001085e6b636545a52),(4,0x350250150050,0x143626c00317fb6730a3a98005b3b42100a515c868ea1b2c8d9d835404d1f00323d113048c6d00b436c00027afba),(4,0x201101001550,0x6d8ab7fb9808d80110be09400d2ded4c194fb6c9b643151399ec0087c7fb325e6003cfe8a7871c39da),(4,0x111011501301,0xc912fa04cd03a237460ac27b0a9908db64bfe87d8a6642eb9603900229610001807eae),(4,0x21511311211,0x403e87b1300f0dd088ea3800d0790030605361b24d801137e0222c206ed30c38d410b036de2),(4,0x521321221121,0x443cd921602b37468291b0aec7de8890e41996625f841288dda8c756dee8a66d801404bf62000e09fae),(4,0x331231131031,0xdb000955f46d41c3bac04900b70f78202507800842d05db6001482f6236cc8c48d8256f7462),(4,0x251151051531,0x5036c607db7581fa6dc08f8abd024404bf60c1360097bbda14366340df3ec81b7ae),(4,0x102002551351,0x137c60113f4526c324fc0044adb1088004e9efd635de80014863f6ec09ada86acdecd8009add169847d60058fc82a),(4,0x12502302202,0x4053abb14a0aa73c0006fde09b72edb009330fc59b6db90800168fdd1005bfd0464ec468000106fca),(4,0x512312212112,0x1b621a3ec000565d001181cf5bc83a9b74db61bbc1ba11db786c098346dd22886a0ab209f301a52),(4,0x322222122022,0x180811dd1efdb6d404c569fd2546630e66d1802a64f9b3600c6efd0a1b68843f286da2),(4,0x232132032522,0x805c97c10008cb79d5f445b60105a1e0c3b9f141c9b6122933283446f53254e68000bf7dd23056be91a3a),(4,0x152052532332,0x10017bb4248035cf3fd42198f1a134436043c8f78a672c2e0001dcf80860e610179a06901130629eec2a),(4,0x3552352252,0x30c145a80ac11f3905446db3a251763d008599a0001823dcc0d47dd255da36e90c1b19e001083436),(4,0x503303203103,0x6c0055eef53500be53cec2d3016a30007f749203ce300101e8d93007fbdc1b01e2f20f136dbe264c6b022),(4,0x313213113013,0xc1f0eb029b0674abec530afcf46a42a04268ee5995d4356c0e97cc7da6d9648c61041b604d7335036),(4,0x223123023513,0xa0a4e9b8db60768bb0dc21bab400067d7c58831c986000209ec13074bcd99815f7cd826097e7b323006129f96),(4,0x133033523323,0x1b6c0dbf1ec41b17c9c361d18031a4660a6d4b92c7d4e10c0208971ba60009ddfaa60758e00314f0c041a0e0599a386),(4,0x53533333233,0xa000067fef08dba7b36da141b25303c6f2064d3311f41ca3000549e40d9b0fb9f7456),(4,0x553353253153,0x3e9e002d5fd8918904dc0012c68c9c8601b5b8d0500085df49c2be99d40cdc0327e5a626c263bb0c4d46a),(4,0x305205105005,0x30e9b7800f44fc916f700e9f474db12b9736ed9962230015df452480b1836003333eddb0065bc812),(4,0x215115015505,0xc56386001709d0246db674c3ac8f6808db24d80d03e10191b00010a3f2937023001d4782),(4,0x125025515315,0x4d8003cff2710061fe00145ec6b9b0e76bd0a6c0300f484d9bd77efb086c1abbc86e9b708860002297da),(4,0x35525325225,0x83d83c001823d043879356d41110db45b693dbdcc06c6a5b008e3f365014543ed1e2080461d06c31b6dd2),(4,0x535335235135,0x6d800150bf46c0cadc2006522cc01ad7a40221b34821b980188f42b2830022f7e6db0054fc000955a1a),(4,0x355255155055,0x21b746c015882f84da40cdcac156009ad8e948a9af000843fe549ae000c83fa9b6002dff6c47f7801efbfa2),(1,0x555,0x1b421c3f8ef743236105a1a)]),(2893448,[(4,0x930920910900,0x400bf7c7a086060f3000629e503aa1a2f86e6a44cd9b001983fe6c325da2a500000d8bdc8077e741a),(4,0x380280180080,0x118008567a2d808e88d151062c023a60004818d00c6db94d811447000193b620db6dda4a0e6004ee747c9902953e6b06a),(4,0x921911901880,0x183a678004d6d08c13253dd33417439fa054842c007e3903483fec8063c0d60033f1c8726c05fa3c00079b7c1b6004687f2),(4,0x281181081931,0x64609805d5ed924c002e27ca6db7443626c007fdf65000a99e46d8a),(4,0x912902881381,0x86df27bafcc9a6614216c86cd8a00e4397109da33736c00155fa98075cb001e0ba1a),(4,0x182082932922,0x615cf8000abef636c07f6d390b71190c1b001ca6f74c0187eb0010014269a918009acfb84a9a80010157f76),(4,0x903882382282,0x1a6dd52d398b236d91b76fcdb748a26c01cde86f200477d8850d9a),(4,0x83933923913,0xa00e01ee3d1410d833600350f627cd43000593ee58002266fb26571e73a76c224b8017f5a22),(4,0x883383283183,0xdb6000b5dfc6c04d586f579b0a1369d00d80e17ce00a208700126cf6141b2489f1b6c000852f96),(4,0x307207107007,0x906007575f7224219b64d86d8a6c0003b9fc141e26d8a21da),(4,0x217117017707,0x4db31100d301fa7000a4f30036c034ff985388018ae60c845668d1c618009426f8312641b0dea),(4,0x127027717317,0x11a7a50d7a0a60dbb360232f3536870e6f50a4c487f3810061bcef164097d9800159650020168460002926c5a),(4,0x37727327227,0xc0727d26040aec0385036d4d806deda024c0465f00021fe86e4d824e42e9899177f800882c2025816cfa52),(4,0x737337237137,0x143af6d99b075b5d4f0800042cf4044390df26db64b600214ff2236c96c500a),(4,0x377277177077,0x1b60464b00f72148c232208cc356a146c097bb5014db001e2e94b6e109c3c0d86bdaa419c000248fba),(1,0x777,0x3c368e099a)]),(2664072,[(4,0x930920910900,0x118db40e8db600085bddcdb666c193680cd81ebcf706de336100d2daf4811b6dba),(4,0x380280180080,0x617a59deb02947800118f4624d8000c59f73600d5bd9a608c6761281fe86c7a7f9682cc36db141e17de806),(4,0x921911901880,0xbe5d1ba463fec200461b66d9ebbb30c6dcc43fdcf50466d8a2a07ea1e081b6e9b005247c08db26),(4,0x281181081931,0x302683a59806ebbdd26cc122f3e8c000cdfffb6db6c0018d1f2611b96002813f40290123bdc9b00771bedea),(4,0x912902881381,0x4c2b4626c0043ebe2c800573f64c002da1b1298dd76c386d13aafec20b48db230c601cd80005d5a42),(4,0x182082932922,0x262c0530fa5d00001f27c26a86c00d1fc86ab165590d8a200c60b000214f3c64609b60036cf3580f1b99be),(4,0x903882382282,0x50e199ba0185f09d0e91421fbed16a066c00164fe265fc3c0047fa3b40b5798210c00aa4fa76013eda7a),(4,0x83933923913,0x266f00d8c7b86d800ae7f4cc808f6a73123415356e86688000cba7bb6c028e7fa264231e0058bdd4db00c8dda2a),(4,0x883383283183,0x2a06440a8cbddc008d800449fdab26f1a6db3480d9b00503d0cd80fa7ed18f769b0e84c1cd1e),(4,0x307207107007,0x18034d300013ae500a80949a364d808c40bf0d0314bab9f360885c00545d847c2000653f62000139fe8e),(4,0x217117017707,0x1003b6fa2cdb57119e85421d1b600ae37bf650173bb003846d0c905d0c0b85b79046306c5a006e7afa2),(4,0x127027717317,0x36c028ccbc5200621def94f60cb9cb7443205e653d844db637110e3ad1130d460dfa),(4,0x37727327227,0x4c0d829800081341083362021525d8a4cab2dc00a2299813b6db0555ca6d07a6cbae9d4e86a6d8a40477fc000491d11f9b0b61d3a52),(4,0x737337237137,0x10c01814e897403055a3f66103f801655fc22ee8669805ab8404f98300009abd1409715eda0fe630049e6b002),(4,0x377277177077,0x4d8036d8f1204887464400285f78d807904f62e44166c028c7b6a92f642049c169a01002e07d872),(1,0x777,0xa1a0cfae860d0dba)]),(2991752,[(4,0x930920910900,0x6fbcdb00015e7ed6db62934746db1b6c5d8213e3410372cda896d801a347d2),(4,0x380280180080,0x6030858005403adb6dba4dcaa1a3c8db399df375b61b4bbf43661a706003841d06c327ba3a),(4,0x921911901880,0x1b0001463d028ae6d98a0d81b0155f2049b0169b43fcd0c044f9ef5cd8020a3d80800215fe1e),(4,0x281181081931,0x1b000e203e2e6182db707003573a1e880ff300222f6d99b649b6c4c005527aa),(4,0x912902881381,0x187cb6c0033ae8ed602a2fb54c0203d40cd88ae0ea1ac42033b88ca01720d8a400a9fc0e21814f87f412),(4,0x182082932922,0x6003439e9028001e17cd2646c023fd89660fd70062bd066881a3e0012d74266cd2124f018133f7a01e),(4,0x903882382282,0x6d89a94f443b4b8003481e6d436daad8008147c9200953dbb360245e8544626157f97b66),(4,0x83933923913,0x36c0034cbf931c17bed93cd93d89d7a24833a202bd98686991320008123ecd801e7fb64c7051801334da0c50db36),(4,0x883383283183,0x3600773ee90596e40510024bf90b36c03ffc742a647ad01215f2805980acf800761cec98fe0126bcc076),(4,0x307207107007,0xbd1600c6be6661b749b710c9970db41aa0358c7604886e536c1e74fe60a10c03a47de2),(4,0x217117017707,0x14000a147c080ce00a13b402900a0fdfd56dc270e271600040fdcb19e9c011d362d8659c86f898001713c9e),(4,0x127027717317,0x1300d219fa130121cef84c08afbdbb4d800b3fdba9b00903a18db60005be7c26c000577ed5fb05c0fdb2),(4,0x37727327227,0x13e18360c8006fcdf46d839360b6c067b6f66e37a9802d5c86cb67bf2e003bb9d8e),(4,0x737337237137,0x4306e60d03c80a200190600099b4264d93cc8221b728774b6002af52fab60755e0049817d2),(4,0x377277177077,0x6c00f907b110d7983c7318eba3e300431fd4012362820dfd014c017ee846151fb842),(1,0x777,0x142207b9c000960d08d316)]),(2533000,[(4,0x300200100000,0x6852f3daadb6aa86e1cc5fc147dec03e780d67fea046d80140f442600d3dedfb33fb00ba3a18a),(4,0x210110010500,0x2060c5b68a647440c9e32199001c09a42a08864bc9f6f150d80054cf45ae0a6),(4,0x120020510310,0x41000bc5e6826c1012281b644000be7c9414009a6881af674749818217b558b08da7a),(4,0x30520320220,0xc04b8f6e6c00393affb4da2955900042594009838ca7412c7a7dd0c1881345da3649b00463a1a),(4,0x530330230130,0x21203130396fa359b23410c05bdd834db62cc18eb9de8d52f88e6d99834446e866),(4,0x350250150050,0xa0c32256c22c36e988c83f0ca070c181f315807b16009f9d219a10c607341039c812),(4,0x201101001550,0xdf37460d831ffa1240189e7ff94146c2ded1740db142f7572bd012579e26c001a87e900a61ec02),(4,0x111011501301,0x236e60aaf414d80d386d30c430484f7cdb3306ffe7ccc15830027bea06b6cecd0fd182),(4,0x21511311211,0x11b106a65b98c03b59ef1e201bee9c081b6c5941b0d0531f458a003496742aa18553c8ba3a2627b00d957a02),(4,0x521321221121,0x36d8ae1b66102986db04c92200064efd66c502dc005183a213cfd86f950d38a7c002d47538656761d2),(4,0x331231131031,0x6c0cc3b000351e83286da8dca6929e14b8cd188d80146dff710005ca7e6cc0234b4b668549b300043fb023b573032bb5c802),(4,0x251151051531,0x18374c8003683f59836a000955df8b6d810aaef6e985c9a83725000b1f6fc1c200ac09ee0c8dda408e),(4,0x102002551351,0x5cf840002a0e7fcdb62ca0c0341b3b9d23670d153d8c668afc0790336c030efee928026491bc850600688bc5e),(4,0x12502302202,0x3605957800424fb24605b082d86445071bb1cc520c5ff4f498003b39eed80687d42d9b6d906178a00a),(4,0x512312212112,0x1b0d86ed8f3223348725716a129b600fce9f91360a5a6e00010b69288654a0f80042c5a318061735006),(4,0x322222122022,0x322adb66890c9df38000653a1bb6250398001a16c2a48052b190ddf105066c861c26e0357e1d8e6),(4,0x232132032522,0xc469600a81d0d1f9ceb0124b00048ba0a2231c50fb485b600afa7c80120016e53c961802a5affd301f8f666c00c82b7c2),(4,0x152052532332,0x30c3fc00ab5b006dbf66c037db9e228bd1eb91b0000b5bf16d1a626fcc94102780137be06c08ccfbc6),(4,0x3552352252,0x308df5d1c2011806f669acc31012da31072c5c001fde8363bcd86002af7c882380f87c81d2584184ebf24006),(4,0x503303203103,0x1000907ac18c8180f4ad394da316c4e789d30060d7b149003bebdb558bb0746323001fee83511000b9a01a72),(4,0x313213113013,0x60f080080f414d88a6e39200925f21b46500018e7c906e87dc1a399428db0095b1ff2),(4,0x223123023513,0xf3b46f1b18324c003f4f79919b86dfe4002218bed8be25cd1a606c00d9bf4420fbed9a),(4,0x133033523323,0xdb3aa093a195682c80012725ee9b689b3c3e92100328b424906860ea3d800413f262396c04633a81a),(4,0x53533333233,0x180cabc00159fdaac003227904b140c5cc060d9742a51c6db14d802986c48a06456),(4,0x553353253153,0x1b60001f77c5031cf200e10608db6e9b00725fdf22aef00509d10c2191a0ea39c000abb21c2),(4,0x305205105005,0x36a10e9800130b0835a1807ea67c50874146c1dc4d7422281b6c0600a46c0091bd11a6b9711cd0c0923a82a),(4,0x215115015505,0x824a18024969a230006b9e2c5e7840a6d80007e9fa48162390322536b21b7640462360002dee866002627a2),(4,0x125025515315,0x23039fef3079b6d12606d046d9a6c486e7da82906766fb74d89942f21a136db2),(4,0x35525325225,0x4b60d80004c01f06c0051ef666db7480410c00293d3536cf203e6eb6013d7c00044fb0cf360e611800135720eb1854ca026),(4,0x535335235135,0x130020d93d5c7859801199d0530ce380204e622222e4e7b4c4db762818000949e89407e73800e09d1cc015bba02),(4,0x355255155055,0x6c00b0e7d8b6051ec20f4cc00ee740129160002f869282050dcc05d5a7210d8ac54457377e),(1,0x555,0x2090edc004b77850066c0c72da82a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g13ok : ∀ e ∈ c10g13, c10valid e = true := c10good c10g13
abbrev c10g14 : List ExplicitEntry := [(2635400,[(4,0x930920910900,0x1199cc0bec04d022a4ffe436c0808f26a0090003b0fa2d80cffa0536d9b4321a),(4,0x380280180080,0x1b14c7fc000a17306cf23005af2fc2500567bc00077cd0d6db8621b6dd21bc4d1be6f37494d800973fda),(4,0x921911901880,0x30bb721d186be17d9264999e9e207e002682f629b6f0807bba3748a9fc0039bffe7db2c7ade806),(4,0x281181081931,0x1986c560e96fb266db36604297a3a69b33602451ba2511e1b006047dca),(4,0x912902881381,0x62693007ebd0690d5d26f484c1d90c0055ad850606c8a0600067d7f420014dfa79ba02aee0650362e),(4,0x182082932922,0x20a00200f8761c26c04a63dc050300224e17a035ffc00098f494cd236db93e6),(4,0x903882382282,0x10db66b06a01732835045001e7bf74ec53c7506a985bdc0126bb0a6db6ccd06e46023800ff7700a),(4,0x83933923913,0x13059dfdc3d1b046f667412621d2e78cdb6db469067697e00588346ec39af202e46c0026af7cb6db46),(4,0x883383283183,0x627abdb541ad3218bc88ae66711883da526c3a5ef90326d924c358bf907cc8d9a),(4,0x307207107007,0xd80761ec8db0017c9e4f14c1d056db64843000213fc6980300cef764d80295dec93036b30005b3a72),(4,0x217117017707,0xc07ddf00184b7b36068334066db779b60a572f90b58594e8000317f9296f021c73709823cff45086d8a),(4,0x127027717317,0x4a1e2585207dbb2017bb44401964ed0029b6001ebdfb18600ce7d31368599b688b60d116003d1f2182),(4,0x37727327227,0xa0d8002bbf026a9900103fb0038827a326179fa8000201fcc21d2a0269be0006c0fa3660444d15a52),(4,0x737337237137,0x2000222be2602ee7ec9e1a4bf0069aaf2302801d013602e491610303661c2c3fe67d434e218127db10e),(4,0x377277177077,0x8db006e4c0008ddef8d8001387eb3077ce6e9b648c47c0297c862a00cb92ff2c12574804dea),(1,0x777,0x6c01f373ea43ebc001992fb6)]),(2963080,[(4,0x930920910900,0x30a91bcd1ccd01a6096cba79804b59edab4db25825af801a7978adb6d9cdfed9b048880633eea00e),(4,0x380280180080,0x602fee081eedb6d91019d18920c0071ff6d360e5a338d18378d2041a69ba3d227f000527fc2),(4,0x921911901880,0x2026d575097619ede000e7de8c8d0646dc256cc868ca02130f0b5004d8d0853b0a46a09dfc7800225b8de),(4,0x281181081931,0x8e4069bc4702200233cf93985e1b80069dc831b6da26c677439b18605697000ae2d864986a3572d0966fe3c00324e806),(4,0x912902881381,0xc031ce8001696bf1b6455a6000773fa694af62d256d80823cc460c07e460011b750b4c102b6d8a),(4,0x182082932922,0x60709fb2266b41bb1830214ea0d13504b12b380320f384c629fc8298ebce00bc173f6),(4,0x903882382282,0x4c0dccdc20a38f63e7219a60e3bed9946ea001039800200741443587ac00bc38000a4f45583be741181f07d1aa),(4,0x83933923913,0x30fc1b7b0519c43279926db6c9a9153bb06a6e8604e13af44984381e180ca0def9a2d608e),(4,0x883383283183,0x10aa734649a0e8c136dc996e1004361c001187a39230577b0012dfcae9e06d67ec029ba5812a6d03a),(4,0x307207107007,0x77e2e666d4226b02dc009c6696b1f4fe107a22af01ccdd892008e9ee5086d42080dd058742a),(4,0x217117017707,0x6c9f072e400c1cd5b404200012abc48c000465fa726dc086c989b60d946d7608c009ebf8e),(4,0x127027717317,0x13d2b4000156beab10673800275ec3da86004f7c0004c2d20ccdf7d149381079ea152005f5af554180eabdbd6),(4,0x37727327227,0x6dab00e29e0004e1b0c99b600105dfa0802ec7000713cdd380366f6c863dd004c5c67cb36cf851e8a68658bf9f2),(4,0x737337237137,0x6c29cf5cdb173837a91b9236e8c0ef0006e67f5118e10304a08b56c301cc04ebe016e8fb076),(4,0x377277177077,0x36c00cadfab6279330005abb0c9b817669d30d1ce39a01b36004537fb3a02a20c0017cec4a43fc0724d9f988d8a),(1,0x777,0xd80470f669b3564bce846)]),(2733704,[(4,0x930920910900,0x9b6ecd8015b4ff661bed30005b3a0b42cd160037f76109b60e600088bd8a61990f85a43b600ce737a822),(4,0x380280180080,0x86ce8dcd08e21e8acd8175e1b046098f800fa7a1fb88dcd202b5a16e43130275f00016af92),(4,0x921911901880,0x3411990c000b93a79801a6bf68581c0008cbe021b6c59a0cc20ec092a7ea0002113eac8c13be7f7a6e51763d4e),(4,0x281181081931,0xc0489bd0d4a56d8026af9074484016580005e7a6aa0061c1cc32c07f9b62dc1b006b699ec98e25e83100093bdbc6),(4,0x912902881381,0x1844fa84b0963c019ac7d9236d5cc0056effa4dbd587fdd1b324001127f6500026ddfee),(4,0x182082932922,0xdb1dd65d5a21970f464c101fdb3200013eff511b536c49474e684c20010bbc6d003ad8fba),(4,0x903882382282,0xdb6c0db06294474026db132062f969a238860066d7b2d80bf0ec11e1e32c00a134436daa),(4,0x83933923913,0x1137980004a7f77430ee97bd4d9502386b039b09776c000b7f5054db7e89fb46c981dbdd014600659c00085fa02),(4,0x883383283183,0x4836dbd2418b16532800035e7e1b62c9000b07e646cdcccfad0d3681c80cfc20a020483a),(4,0x307207107007,0x63858fde3300939d312029ca7b15b0207363150db664c1140022fea146a0cb8e6c0a),(4,0x217117017707,0x1a6d45000d895fcd36dd36c025667e4a016d0c0007f74e32184f9289a1241783600207e10800b89d3f5e),(4,0x127027717317,0x6c5e6d9a1100026b7da48300deeff45005cfed9981bdf21220097bb03447e6c00214fb2),(4,0x37727327227,0x81a57d25080440760033a2d155000a827c8c48030d8be68c8fe68000e0d7bb320deed7f46320217743a16cfd0db66),(4,0x737337237137,0x8d35bddfb006db7898160733310dd310c986d86997e909b6c921819eda95a4a),(4,0x377277177077,0x1b3b0067c804405541f40136008d5d190d9bca0ac95b730f5b03273bd1693187c00549f520212e00014bf8a),(1,0x777,0x1408380117b3046506001dcff2)]),(2934408,[(4,0x300200100000,0x46f05d76016fe0009abb024a0d8023a7b76a60d095b84088a0f536db86a1b7261503004c7d1ba),(4,0x210110010400,0x506c00419e46dbd4c0d597b761bd1804afd894424317069769ec3466d8334d87a05d36db76),(4,0x120020410310,0x18617918e4009b6082004c7e00bab7d888c212ff502446d0e3a32805982073a5b03e35e1032),(4,0x30420320220,0xc10dcbcce767e436292769317a95e7cab6f591b22004fc7dca600d26f7210007a57f76),(4,0x430330230130,0x2082bda32643748919ba1cb4ddd60d877655bb1cd82dbbe5062a1972ae850cb580b3fe204a),(4,0x340240140040,0x1036074a8fa0aa0db72e6d83e43014dadbf6860d936db74c0463e0001157d09807c9e65032),(4,0x201101001440,0xe2c92dd60230dae7ec9200c4fdfc56c0284f789865165059806f50c00087f4a54cf02e90a6d82),(4,0x111011401301,0x23037e17a800902653b00009b2bdd412d194164026cbeed100217cbed031d9d0522f660016747479b60fad80172f41a),(4,0x21411311211,0xc0e09f000227fa183063f4950810f000a447e9b007eba7246c004291e2f3f47208d36000591fe231dcf3d6e),(4,0x421321221121,0x218000617e4c4c97d9b3689fff8001a9f600800779e8f9b6a3c7d3c001dcfa2460399ef666060e6b7ca),(4,0x331231131031,0x36d80f2051f302064c3ae3f4326c000617fa086d800023ff65a0dc1b2822389d41aa9801ae6ac012),(4,0x241141041431,0xd8005b0fd94cbcd8a502c234f6df26db0630dda10004ee9f0468271103a9e),(4,0x102002441341,0x187a6fa1d302c670008bb4c41bde8cc9060016bbc911eb801f1bee536151efd312573b06a10a7db2),(4,0x12402302202,0x44d8be420c02543e41588d44021e3001727214941b0003a2f336da33602d717fc1784d000c941fae),(4,0x412312212112,0x1b6f9e4b1c001c383d9332e01aa8d84583a8d05cd3010001df3dd080007e97936c00b5da0a),(4,0x322222122022,0x28608a20579a46ec2aa6c3323a8c00ff64325205c80f3436d82237860fb3f456),(4,0x232132032422,0x61feee8850045ef000179e86a6c006a31fb45e970004b65ef5f34075a669416d3a4069b2059a6bd81300374fb812),(4,0x142042432332,0x2602249f4ab0321bf6492d000d12df7580028ca3c926cfd096b2f72089b60018bfb64e0c1b3ae000d01a8611b0567ab9076),(4,0x3442342242,0x36db900092bf938a041103a1f1a83064e6ddb6018bd5f744323843b6),(4,0x403303203103,0x102e274f6c40a0e5cd917bec02777a6a6411330c002c37d2536e81d42c0e7983040c05d731e66c2967be82e),(4,0x313213113013,0x31432bce99745ad46a4001847d3407adf6c94d80184af768ca9c01be16809015726000779a83060c0002497ba),(4,0x223123023413,0x9853f3d126a0315e7d01200a92d04db6f92bbd1800155fe8a5d268004b8cfc5d280f25dfd10436c9e),(4,0x133033423323,0x901af3d811f0d807e8ec259418003bb7e9806c21bc5740c01b43f89874dc01883a0d904eab218ad805446000425a22),(4,0x43433333233,0x9b7c6d90a3d803fda1982627b64db608d9be9ab201afbbd4114d800220fe8b4802),(4,0x443343243143,0x36c0fe63ec8311e72cd356db7c91b05cc33d83114224836c8e1ab7b3b406),(4,0x304204104004,0x3080e145c390a08200d693e84a6c480530f609360005cdfd314fdb501440001a8ff9b6d82),(4,0x214114014404,0x1436d16dd3230000653e6219bcc1f77f744202e9f8c500916b2c0103ec322022b3a5e),(4,0x124024414314,0x2303bcf6e3fe720003b0fdba6d9079836516500a21b6d0db62c20006f1ed10bc93dc2),(4,0x34424324224,0x8003bbf91b6de23f4ae004c377a46e1860c5cd1ff9b05300f13e1022e6551164f432),(4,0x434334234134,0x11024d2de9420098c9c8229b784ace400197cf466c045b77c84167b601151d40518368d2099997a0a),(4,0x344244144044,0x36cfb77f9dc6797ce6c5e78f5afc006fafc240006ab7c38a0d140059b6fb2200336350451805299a00a),(1,0x444,0x40005a3f64a1e2)]),(2705032,[(4,0x300200100000,0x6d001fe80001083e513868c000d1fe0d0c27cc005e22d3cd8006fde4c22b7805eeffdc9b480a604e6f615d95503800cc7a62),(4,0x210110010400,0xa36ec37a600f499e09c4489ae958d2eea04e236a21b6002a0afaa80065dff1406c012773a6),(4,0x120020410310,0x1b655256cec32a204922574039806243d836d2f6b46f3366c98a362888c409d38000c2330066e24e860e),(4,0x30420320220,0x36d920dab08033d96c236c42b8bd0d1e1721801f51e0db051ffc87c988a0ba116d80340f412),(4,0x430330230130,0x90606d74d1d6db14c05141f62ec12f0da0a43e09a8024833520c00172f826dc2),(4,0x340240140040,0x18783f00124b4d596037400024affa6d8110750368431e38e6c9c516fb000effe806157b006a1d12cdb226b3ba0c83a27a12),(4,0x201101001440,0xd800b624f3580c1dcf76cdb7861bb03d20853b001726c6b187d8032de40123624a8172814c13c4fdca),(4,0x111011401301,0x2307727142f2168e274006fbfa043c6f1408c8174bbedbc513878a19e00182ede261b5ce8da3e),(4,0x21411311211,0x618c5e8c6d815776ca02650c02fd3dbf50db24d8e23af08247f4bd1e92001a69841621b60007fdf66),(4,0x421321221121,0xc360d0f677ac1b37302d76002e8cc016d81f8d09a439447cef2e87e22f7c83a64d95a36ca16022),(4,0x331231131031,0x6db0000407eee86001597a3b6006ae7a3b044edc000d3ee86640fc9075b03aeafb24cbcdfe6c602897a02),(4,0x241141041431,0x803f4ba146c1cc71afa1a2d802dc01eca16eb900001c13ccdb689372b04a9a22),(4,0x102002441341,0xb93c0518f9849e1a1f073bc4d6e0047eaf377339da1b4052786db874c748ac0067c1a879b2822),(4,0x12402302202,0xc03d0f461b6c000509ea8c36d4db9708c70101f00007e1e4cc00bf0ff4db6d8c0c72d1ba),(4,0x412312212112,0xb036dab80c83d87b408b1f7623470627fcaf36dd3430bfbc6c2a6c1969bba31829d16500a),(4,0x322222122022,0x3080e00e20d30d3c66c26263a08803520afb66d22cc6e4293304cdc812506c000103fba281ba),(4,0x232132032422,0x21818027da32db6089813a12514021e82344230168caffccda069e36c734c7ec1b6cd855af0012778136c23937fe846),(4,0x142042432332,0x101566d18d8002fabe284026e7d1aac06c2c019573a6306df3f46df3e60147b00366e87365c5a7218a),(4,0x3442342242,0x184ebe01ac8f21690040e86f1d8418009cfc00099b621118ef82bca064fb1e25cc130a8fd1946c003ecfea),(4,0x403303203103,0x80c8f9ef930066cda3a84378b6000288f6cd32c8c10fba3600e80f4231180002f9f3300bcafd92),(4,0x313213113013,0x10457f8005167b45b6015a21e4936db310c007e01e4cd98187f628319b27827cd83012e6c001e9b85e),(4,0x223123023413,0x360461c00449c831b6a88d800315bd498011c5fab60745a398600455840a9b17ebf77436de03329ba02),(4,0x133033423323,0xc0777d04103f304d81588f41a6cc73db001ae3e4c79dede32309e82e434c08e91a1a),(4,0x43433333233,0x26d4800293ff90511c01fb4b3c421b6e9812a780094ffa6118df42502363e626034847412),(4,0x443343243143,0x14180b6f273b603da7e40d186c000a4fc0db68993363800c71ea103000fe27d9b501490f000497f43011ac7b26),(4,0x304204104004,0x36d83e31b841030601ec0b43460c9f741e40cdb6d9a40062dba213000f2ff8336004b1ec510d92),(4,0x214114014404,0x4832108c000db5f944300588dff243a4339084db15ca8d418db60862fcc061b053045fe84a),(4,0x124024414314,0xc97398014dff2085b0005f3f0886d520db669115f346826d800d427826c05fcea1260b36c00713a62),(4,0x34424324224,0x2097de00607cdcac7b3bd843350dcbd401f99800f25d1ccdb0126eca074805cba3a4601127b6e10d9625acda2a),(4,0x434334234134,0x430f9cb307691ab36d918864f182a032cc07f78e4334200320f62218977f0041e7a6a),(4,0x344244144044,0x5af6a00009e7fdcc38acd868e60003f6f036c0b99c32811641207bec0cdb5421850aa74f3011bbdc2),(1,0x444,0x18406357390c26040813a12)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g14ok : ∀ e ∈ c10g14, c10valid e = true := c10good c10g14
abbrev c10g15 : List ExplicitEntry := [(3032712,[(4,0x300200100000,0x9b232c1b368f930487f4113078149e805b00a99711b000a92f77cd80037fbf414ebd9e714a9a12),(4,0x210110010400,0x801f4fb6823d48c864225a6d3dd3eb9d3317027002c96e806db6efc60c0a06af40b400b9fdaa),(4,0x120020410310,0x13005a85ea60e6ffa196597cd0007f07f92db6c93600871ee940a223d9a27f6a0f4db1e890b746a),(4,0x30420320220,0x800209f20e50c0061b46a1ab6da9b6c13609e29fa3185343002b8361136d08cbd3d0c436db66),(4,0x430330230130,0x2830b357c0007f7f40446002111f64d8241fbf733016180033dec7b1010236033ed6001b0b434db111810e8b5f26),(4,0x340240140040,0x143adb614947ce84900280384186470cdb236fd843312a489a51b000306f86),(4,0x201101001440,0x6d8083cf8000a8be4cc04aff80004fef230878e800017e9ee8c36c186a37d0098009b6f04c0504580006fdb04342c080f9a2),(4,0x111011401301,0x30d06d89886def73a714c3982c13b767200e00009fffd49967bccd20294f000dd3fc130c09dcf40a),(4,0x21411311211,0xcc324db62846ee6d4889418fa02230b4e7dc8593a004f4220f002748e8430c857000ae5a3a),(4,0x421321221121,0x1b029eafb626e1230afd0d10147c1300a7f98334700020d37eb60407d5f34d8dc004ea7c51db68d9a),(4,0x331231131031,0x30503ec00a9a3d56c012398f84db236da0d124e39b60d8200b94f68e8eedc033ae000495d40c8dbd6),(4,0x241141041431,0xdb15137404308e0003bb7c92025cde416c5997c8194c13047fa3b36004e4f9a),(4,0x102002441341,0x305123ca049b05041ee80c9a8606db600443de603fcc3a2a6ded8d40001c6bdcbb6d90c1b6c082d6fa52),(4,0x12402302202,0x4042d06da014db766c023c05793c201643341620c00848e62cdba01d44b1d849b4058799a7a),(4,0x412312212112,0x133750ce7b0ffa4096232300fa000300ef8b2004adbcc19a60c4dc0061f6c69b60007803e9cd36f4d806fa6792),(4,0x322222122022,0x187936003f1a0884813a40338f507a6c060e6f7a90e34002d1dec6e9e8deb8c0011f34c103fcda2),(4,0x232132032422,0x9b23687d0a6c00a19f9a480021def3790c08fac00298e809025aa6000999682271f4365365859e345280073867e2),(4,0x142042432332,0x42864d80055af64a1b6ec82c37e0002659fee6d801154fb510c0450fa3926d530600a75c83a),(4,0x3442342242,0x40983e751b0058a9fee882682df4372cc0d3dd804800a877b036d9a82d9f0a02936c0002c9f06),(4,0x403303203103,0x2416860027de9e63d90849f6cfd01b141b6e6d8a10d8181674e4398803aa7a2cc400014a7f2),(4,0x313213113013,0x236264acfc0065ac87ee6c00b4f9011c6fb484db62fbfc368c6180a39800449941290065f39011002f4ba02),(4,0x223123023413,0x218002017a1b6ce21bd61036dc246db9302066f46461b61182dd416c1a),(4,0x133033423323,0x6c0759fd7f33026123d93d300280df15b610a9dba1a6ca166db6c988a6ec003e29d0ee607396743a),(4,0x43433333233,0x6e102070fd013306da26d91b6002bf3e0cda60b20e629a0a808af610426dea),(4,0x443343243143,0x6db9374014208d19ca0cc05c23b000213d8336c04821d35316b5a0018c9bf6a26a6d35a240cbd2804e2e000e3f85e),(4,0x304204104004,0x3600abec00063bd00c34320b00168f4661400b053a48f6b903d6eaea0295b970019fe8490acd0910011b16f41639cdc2),(4,0x214114014404,0x120008c13dd6d83368122bc3c6f6c6f027744260ebaee0a6288a720a8481cc08efcb434dc0f433dd872),(4,0x124024414314,0x1ad3906f862ce01ab6a069800b33c4717d01360b106003c179e10003e7f37919008db2),(4,0x34424324224,0x602c8eb4808410c81ec93c843348365906db1e0015e3407300f5ba491b6498135ef6048dfa),(4,0x434334234134,0x234ed0098136980083ce857076d90c000c61f66d800d939fc98f0c3d80006f1e26c04f333eed0803f13fbb30251c87ce),(4,0x344244144044,0x9007cafc000bf0f1683ee0230e8d93cd8007c13cd43000c47f749b61d777f4626d38f9ec736c06f4bec00db0014ee7a2),(1,0x444,0x3071f90c56c0078da85a)]),(2803336,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g15ok : ∀ e ∈ c10g15, c10valid e = true := c10good c10g15
set_option maxRecDepth 50000 in
def c10rows : List ExplicitEntry := ((((c10g0 ++ c10g1) ++ (c10g2 ++ c10g3)) ++ ((c10g4 ++ c10g5) ++ (c10g6 ++ c10g7))) ++ (((c10g8 ++ c10g9) ++ (c10g10 ++ c10g11)) ++ ((c10g12 ++ c10g13) ++ (c10g14 ++ c10g15))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 19)
    (selected : c10mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2)
    (hrange : 1443110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 3533000) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=9) (cut:=7) (depth:=3)
    (prefMode:=c10pref) (by decide) c10rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c10g0ok c10g1ok) (goodAppend c10g2ok c10g3ok)) (goodAppend (goodAppend c10g4ok c10g5ok) (goodAppend c10g6ok c10g7ok))) (goodAppend (goodAppend (goodAppend c10g8ok c10g9ok) (goodAppend c10g10ok c10g11ok)) (goodAppend (goodAppend c10g12ok c10g13ok) (goodAppend c10g14ok c10g15ok)))) hp hl selected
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
      have hb₁ : 1443110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 3533000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1443110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 3533000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1443110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 3533000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1443110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 3533000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1443110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 3533000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1443110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 3533000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1443110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 3533000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1443110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 3533000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1443110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 3533000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1443110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 3533000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using hcount) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H3_R1_H3_R1.H2 := CryptPrime.PacketNew.excluded
