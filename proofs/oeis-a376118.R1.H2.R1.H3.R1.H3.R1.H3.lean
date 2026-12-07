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
def c1pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (3533000 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6103010))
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
    (hrange : 3533000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 6103010) : p ∈ ([] : List Nat) := by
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
def c2pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (3533000 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6103010))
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
    (hrange : 3533000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 6103010) : p ∈ ([] : List Nat) := by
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
def c3pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (3533000 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6103010))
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
    (hrange : 3533000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 6103010) : p ∈ ([] : List Nat) := by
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
def c4pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (3533000 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6103010))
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
    (hrange : 3533000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 6103010) : p ∈ ([] : List Nat) := by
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
def c5pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (3533000 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6103010))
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
    (hrange : 3533000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 6103010) : p ∈ ([] : List Nat) := by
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
def c6pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (3533000 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6103010))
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
    (hrange : 3533000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 6103010) : p ∈ ([] : List Nat) := by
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
def c7pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (3533000 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6103010))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(3162112,[]),(3588096,[]),(3061248,[]),(3163648,[]),(3261952,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(3589632,[]),(3670144,[]),(3580032,[]),(3293312,[]),(3572864,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(3687552,[]),(3228800,[]),(3327104,[]),(3671680,[]),(3581568,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(3683968,[]),(3294848,[]),(3065472,[(1,0x0,0xc0203fc407cd9812)]),(3702792,[]),(3571720,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(3674120,[]),(3686408,[]),(3325960,[]),(3670536,[]),(3195400,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(3293704,[]),(3573256,[]),(3675656,[]),(3585544,[]),(3687944,[(1,0x0,0x6191b26)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(3327496,[(1,0x0,0x4208cc0ca1aa)]),(3670088,[]),(3194952,[]),(3293256,[]),(3576392,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(3162696,[]),(3588680,[]),(3671624,[]),(3683912,[]),(3196488,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(3294792,[]),(3065416,[(1,0x0,0x745cdcdd2)]),(3575944,[]),(3678344,[]),(3162248,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List ExplicitEntry := [(3588232,[(1,0x0,0x8e5cc1a)]),(3703432,[]),(3572360,[]),(3674760,[]),(3687048,[(1,0x0,0x1b60a066)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
abbrev c7g10 : List ExplicitEntry := [(3228296,[]),(3326600,[(1,0x0,0x2762822)]),(3671176,[]),(3581064,[]),(3196040,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g10ok : ∀ e ∈ c7g10, c7valid e = true := c7good c7g10
abbrev c7g11 : List ExplicitEntry := [(3294344,[]),(3577480,[(1,0x0,0x189aef64a383e842)]),(3679880,[(1,0x0,0xd3db0c98a)]),(3061384,[(1,0x0,0xda221a)]),(3163784,[(1,0x0,0x6db34a0d8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g11ok : ∀ e ∈ c7g11, c7valid e = true := c7good c7g11
abbrev c7g12 : List ExplicitEntry := [(3262088,[(1,0x0,0xdb620a743a)]),(3589768,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g12ok : ∀ e ∈ c7g12, c7valid e = true := c7good c7g12
set_option maxRecDepth 50000 in
def c7rows : List ExplicitEntry := (((c7g0 ++ (c7g1 ++ c7g2)) ++ (c7g3 ++ (c7g4 ++ c7g5))) ++ ((c7g6 ++ (c7g7 ++ c7g8)) ++ ((c7g9 ++ c7g10) ++ (c7g11 ++ c7g12))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 13)
    (selected : c7mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2)
    (hrange : 3533000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6103010) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=6) (cut:=7) (depth:=0)
    (prefMode:=c7pref) (by decide) c7rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c7g0ok (goodAppend c7g1ok c7g2ok)) (goodAppend c7g3ok (goodAppend c7g4ok c7g5ok))) (goodAppend (goodAppend c7g6ok (goodAppend c7g7ok c7g8ok)) (goodAppend (goodAppend c7g9ok c7g10ok) (goodAppend c7g11ok c7g12ok)))) hp hl selected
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
def c8pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (3533000 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6103010))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(3162112,[]),(3588096,[]),(3061248,[]),(3163648,[]),(3261952,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(3589632,[(1,0x7,0xce08c10fec3a)]),(3670144,[]),(3580032,[]),(3293312,[]),(3572864,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(3687552,[(1,0x7,0xdfa619a)]),(3228800,[]),(3327104,[(1,0x7,0x650744d82)]),(3671680,[(1,0x7,0x6db84006e778a)]),(3581568,[(1,0x7,0x3db580212e26c251a740a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(3683968,[(1,0x7,0xc48cbbe6961ef12)]),(3294848,[(1,0x7,0x111b9a8de722)]),(3065472,[(4,0x4320,0x9b44da22edcc1b1257219a23450d8a903e2de8c964c36743a),(1,0x5,0x1901ee77b001ad3081ca)]),(3702792,[]),(3571720,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(3674120,[]),(3686408,[(1,0x7,0x36016afc8c439ff452)]),(3325960,[(1,0x7,0x10db326dda)]),(3670536,[]),(3195400,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(3293704,[]),(3573256,[(1,0x7,0x18109f298076df82)]),(3675656,[(1,0x7,0x61a4363861d2)]),(3585544,[(1,0x7,0x50db2689872321c2)]),(3687944,[(4,0x4310,0x30f7eda0d36d11c2661c39fb8030fd35a6d03bada4a287e01d5f03b662fbf42),(1,0x6,0x4049db066d402)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(3327496,[(4,0x4310,0xa01e2fc26854de598034dd1b769b6cc75bdaa8372930700b0e79b6dda),(1,0x5,0x9b78420a)]),(3670088,[]),(3194952,[]),(3293256,[]),(3576392,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(3162696,[]),(3588680,[(1,0x7,0x1bbfd096d8a)]),(3671624,[(1,0x7,0x94098179f456)]),(3683912,[(1,0x7,0x86ab4240f402)]),(3196488,[(1,0x7,0x1b51218336)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(3294792,[(1,0x7,0x5000b57fc4a9a22)]),(3065416,[(4,0x4310,0x4c84973f437421ba401e3783241439b7e930200a4fd92),(1,0x5,0xf3bd8918a)]),(3575944,[(1,0x7,0x601a07f16df2)]),(3678344,[(1,0x7,0x30e8c24a0fd05a)]),(3162248,[(1,0x7,0x1116dda)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List ExplicitEntry := [(3588232,[(4,0x4210,0x992536d8a4ace8c46e936e4ca02850007d47ea90c6),(1,0x5,0x141b1113aca036)]),(3703432,[(1,0x7,0x1410c900a)]),(3572360,[(1,0x7,0x9032007b17aa)]),(3674760,[(1,0x7,0x5129026500a)]),(3687048,[(4,0x4210,0x36f8c1b57c801304d1c87e6db379a82266886d9063dedc2),(1,0x6,0x28314a1cd92)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
abbrev c8g10 : List ExplicitEntry := [(3228296,[(1,0x7,0x613afb6a6d208e)]),(3326600,[(4,0x4210,0x3f0d1921b16400fbf5860fb90e543483a9f26474daa),(1,0x5,0x143626dc2)]),(3671176,[(1,0x7,0x1a0e56db2)]),(3581064,[(1,0x7,0x6c08e0e8e40ce8fb46)]),(3196040,[(1,0x7,0x36cd6406)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g10ok : ∀ e ∈ c8g10, c8valid e = true := c8good c8g10
abbrev c8g11 : List ExplicitEntry := [(3294344,[(1,0x7,0x4f4db6ee)]),(3577480,[(4,0x3210,0x6da88c0120fdd25803a0c102814db727ab6d96df2),(1,0x5,0x90689422)]),(3679880,[(4,0x3210,0x1010b6c21208b109ad08dba4db2236c9452db6da2),(1,0x6,0x804a6f78aedb6106a)]),(3061384,[(4,0x3210,0x80a88d894011a7826d9a540c3035232526e98206d48c06527a2),(1,0x5,0x9001bff9c8c12183c9e)]),(3163784,[(4,0x3210,0x160ccdb446dbc2026149fb249b4118a6de11a2),(1,0x4,0x18ddf380800896f76)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g11ok : ∀ e ∈ c8g11, c8valid e = true := c8good c8g11
abbrev c8g12 : List ExplicitEntry := [(3262088,[(4,0x3210,0x28298288d844ea9ca060d35520d99c1c44dbc701fe60bcfa79b036bff56),(1,0x4,0xdbd36dc2)]),(3589768,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g12ok : ∀ e ∈ c8g12, c8valid e = true := c8good c8g12
set_option maxRecDepth 50000 in
def c8rows : List ExplicitEntry := (((c8g0 ++ (c8g1 ++ c8g2)) ++ (c8g3 ++ (c8g4 ++ c8g5))) ++ ((c8g6 ++ (c8g7 ++ c8g8)) ++ ((c8g9 ++ c8g10) ++ (c8g11 ++ c8g12))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 15)
    (selected : c8mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2)
    (hrange : 3533000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6103010) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=7) (cut:=7) (depth:=1)
    (prefMode:=c8pref) (by decide) c8rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c8g0ok (goodAppend c8g1ok c8g2ok)) (goodAppend c8g3ok (goodAppend c8g4ok c8g5ok))) (goodAppend (goodAppend c8g6ok (goodAppend c8g7ok c8g8ok)) (goodAppend (goodAppend c8g9ok c8g10ok) (goodAppend c8g11ok c8g12ok)))) hp hl selected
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
def c9pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (3533000 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6103010))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(3162112,[]),(3588096,[(1,0x87,0x36c0610b61936dde)]),(3061248,[(1,0x87,0xc203e68b60a2bba4a)]),(3163648,[(1,0x87,0x36db68981027800ef4792)]),(3261952,[(1,0x87,0x36c00216f02184f79aa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(3589632,[(4,0x85848380,0x80a0c6431372d361390cec20860002dff44db008dbecc17bb21926db82800728fda),(4,0x57473707,0x9b15407e94100080fa113622b59d0d9306d24d32f43a407f13d00b0070bc0014c7e1200e6efc0c18afc88e806),(1,0x77,0xd802193dc19c8db98a)]),(3670144,[(1,0x87,0x84f46d0c7fff326)]),(3580032,[(1,0x87,0x360064efb11c2)]),(3293312,[(1,0x87,0x97bc1161b9d01d573da2)]),(3572864,[(1,0x87,0x8066738009daf7b400ec321a2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(3687552,[(4,0x86848280,0x802237f322e0b0051d3c49b0a87784c20f97000696d87664213c2f462f20db94dbf6700140f8003877f2),(4,0x67472707,0x6dd886c007db7d1303a6f118b1abfdab11d780517982398006743ddb6850f6bf29923902),(1,0x77,0x446820029d5eae)]),(3228800,[(1,0x87,0x6081259ce61615d0001f27d2)]),(3327104,[(4,0x85848280,0xdcc6a2cc5a79b6d584378cdbb1354680506dbb4e9760031dbecb6ca3715f32),(4,0x57472707,0x260f78602bc6001fdf43a40140f09a064349b680d3b9bc4d00039af2200f677da2),(1,0x77,0x8189b6694fe001b673a)]),(3671680,[(4,0x86838280,0x8c019adfa4803727231a8ec0388b90e314133002cccea5362b6926da77a400551edc83f5cd1c2),(4,0x67372707,0x400cade84580477f64e982ab9c06c0bcbc1f8c3b0e00a1e9fb9b8957b2e9cc303240ec8db26),(1,0x77,0xb2dcc0209b7f469ea)]),(3581568,[(4,0x85838280,0x4874291d46db6cd91b9b6d9a6df0b23cd926db76004297aa),(4,0x57372707,0x9b706db243f0d86da049f6c376b22186004606c088055817824ccd874e780102f71a),(1,0x77,0x1400035cf15000d5bf92)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(3683968,[(4,0x86838280,0x1a00f95801bc729b11e0cda4a68480bbd761136018367e1b4a8bf9e6f98adc00118fd2),(4,0x67372707,0x8da9811fe2f34db7eb36d56c0a1001b64f9180400ef60cc0302fb418013e17b16),(1,0x77,0x60551a36690d9a)]),(3294848,[(4,0x84838280,0x459178011276180f3180043fced2987125086aa1b99a2305b6ed20e380bf4c2054c00b1a782),(4,0x47372707,0x88fef8021ded044362117f2a680022e5e4a16e8b4cfb1bd0c8c432410000fa13c4c30002b97ba),(1,0x77,0xdb211ea)]),(3065472,[(4,0x40302000,0x6c8cc3c0f007b58000fef12821fc86c712e6177b91b62e83154bee809b6c29541e16601d72f36),(4,0x32220250,0x3600e23fc8800fc56f36818f6c108047ce348d911805287e26dc9b003ffc7da),(4,0x23035242,0x60593e8e44fe000903e936db1630a3803557893002c0fe43e0fcdca6db536d5e),(4,0x4534333,0x188d0f00912f79adb689b4fe8bc8805f4e57644577072db6c5a802387f7c3d03804ebf22),(4,0x54443424,0x678e138c81ec0026174240053dfc20022bb3cd9b3360db5ea621b3e4ad470180e067dda),(4,0x45352505,0x46c48da0bf66c0054c5e8960037e7bcda8406123ba153633d86b8c61ebcc12df15e84602666e56),(1,0x55,0xf2fafec87a616af801a771a)]),(3702792,[(1,0x87,0xc0470760160456e46)]),(3571720,[(1,0x87,0x371109c7bd902)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(3674120,[(1,0x87,0x32e4ee8da1b3aecb615e)]),(3686408,[(4,0x86848180,0x26dc98c19103f1100c4397c126660ef9da9b41099b8d38d009d2b3086),(4,0x67471707,0x264e818246db2c26b3730648c02ffb8d401304e3c00737d69b001ddbc8db07e449ee6),(1,0x77,0xc832dd06dc2)]),(3325960,[(4,0x85848180,0x4d98b3f9aa46d4db628c7a4046379f06258c8002c9f33291360082b3456),(4,0x57471707,0x1b067b6d8636da398078bb12b805cd51169eda10507780ff50da99817e),(1,0x77,0xdb76b60fa626c4a)]),(3670536,[(1,0x87,0x1c4f20007b5e06106f60014a73a)]),(3195400,[(1,0x87,0xc0d82c576a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(3293704,[(1,0x87,0xd85b31ee36d9a)]),(3573256,[(4,0x85838180,0x406babdb9bf8e966db6acdf26db6291b749b6f910b74a),(4,0x57371707,0x5007904fc8dba4d816d8df291a2406da3f11b181cb5f2a),(1,0x77,0x807d86f8c1376f496)]),(3675656,[(4,0x86838180,0x9f986dbad801473c0d8062a5e89896c027ee751b062ee7a5949e8031b3ef6),(4,0x67371707,0x286a46db4279401d69b01c931f22010a3ed5959f3000232efa1041eae829366320f32),(1,0x77,0x6da9855acc1fa)]),(3585544,[(4,0x85838180,0x4d8028b4791b6e91164311c33ea51802843c1100b3fed101e1b70a670e7cc1372bda2),(4,0x57371707,0xc748fb93589445b084fac0c8f507284b5e41b136d936c14cb97e4d80054478a),(1,0x77,0x6896dba)]),(3687944,[(4,0x40301000,0x127296bda02d04ad800d82fb4c0b65c863ad5d2901307c890daa),(4,0x31110160,0x1931538004cdb146c0bef3cc98222e979200fd1118ae8e410020739520879f61991e2),(4,0x13036141,0xdb511b5639677b20d41e0e60c880278f613688901b68e2192),(4,0x4634333,0x6dbe36dd24781f541c497564384436822de66064d9e5513996d41f12b0e26),(4,0x64443414,0x1b000630f31000ff4f9a604afd8750085defd50c01067d0c0087973318300906ffb314e3a0001997c2),(4,0x46361606,0x43001357ecdb6d826dd90883d8021c6e84c2a83bc5000109faa6db669c9f00a89330d6),(1,0x66,0x1b245345d090c9479f0a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(3327496,[(4,0x40301000,0x186007c3e86d9bf36db031ddc600299f43250506f54323000ca8d30c07f9a804fef982),(4,0x31110150,0x5063df6c0355bc9cdb14db09807f9b00704f15315d03011f7df26dc2),(4,0x13035141,0x26dbb1804a497ef4c07f9a011b3270460072cf34da28001457da),(4,0x4534333,0x980a31cc90a9c46d0907291bd5cc67dc005e5d8e66b9c40182aec6),(4,0x54443414,0x288f6fc506d972886f2a46e9cc1be4d80e57800420ea4daa46dd60083cfcf01fe),(4,0x45351505,0xc06d31e2c0ffbc0db60849e6360b54e41db36c0c80003f0fcf01fee80030bef4dff8104746ce),(1,0x55,0x407cd896b0e007c23f76)]),(3670088,[(1,0x87,0xc01c8dea601db6503a)]),(3194952,[(1,0x87,0x1818efd9184723d2043e)]),(3293256,[(1,0x87,0x10844fa79802f9f16)]),(3576392,[(1,0x87,0x1a0510de2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(3162696,[(1,0x87,0xc1dc6e86cd03a)]),(3588680,[(4,0x85848180,0xc3a1f20adb729b516232273b4469ca6008d35074b016),(4,0x57471707,0x36dd6d9a6c11dff60273fb03723606027fd1d36d8c374e),(1,0x77,0x8d8b31a03a)]),(3671624,[(4,0x86838180,0x60eb7e4026340ce80940a802c86021cf700736280c8ac8c12c63f69ce),(4,0x67371707,0x824c50726c0757a22dbb4a46da01750e934852004f67aa),(1,0x77,0x989833c1d14e)]),(3683912,[(4,0x86838180,0x10db011b34c2e273d4436daba6c0db74db007d3a851b6e933350b6),(4,0x67371707,0x191db419a334c0229761ab021c6849b232322b880f9068648cda22),(1,0x77,0x36c5d002c0fba)]),(3196488,[(4,0x84838180,0xd7780107fe4dbc61ffb4736f51ea2f906100430b444c1575d8713c66003fda12),(4,0x47371707,0x46d5cb5da3609b69d8db69090db5646d826477b9a63086c6021f5a812),(1,0x77,0x1c64d60e6262)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(3294792,[(4,0x84838180,0x26e4c3051d7d05303c65c803d01c2f4059036d80c3e70d858074bd80086db2),(4,0x47371707,0xc0311d860802f16f74cb0323c3465400e60e10026043126250dbc80a5b3cc011ffd9aeacc192),(1,0x77,0x80c9f3db98680a55be98e)]),(3065416,[(4,0x40301000,0x841cc5b28526157b9f886cd2071aba2c1bb7dc250283a30075bfc6),(4,0x31110150,0x3023035046421ca5cf42330a10ca0910daa60f6bdbb48edc76f70040fd0a9b23a),(4,0x13035141,0x26c8db74cdb8678a0ac47634d82d8306d216dba),(4,0x4534333,0x190cf06d424f08d516849854dfbb6c84c624d840e682cc82a033c1e5052),(4,0x54443414,0xd80318fc1740a88601073e6239430251860095ff64c618ba336401a69d2096),(4,0x45351505,0xe1dd0ecd8341f7a09886d8a04466c01047f564046213a30d10dc873f6),(1,0x55,0xdb744017ffa87a)]),(3575944,[(4,0x85828180,0x104f503520b02d9e6c98060adf260ea321da60ae368c0c0bff790668037df6a28192),(4,0x57271707,0xc960f9814c2b09ec5240638743280c896c2094d20d41f8e669b62d8368d9a),(1,0x77,0x180a17a2cdb76)]),(3678344,[(4,0x86828180,0x1b66906c988618462cc21ddd128242bf900adb0301e8f416),(4,0x67271707,0x301d71c853306464d5fe9a879b6e985f5dd04b6c00149faa6d40704406826dca),(1,0x77,0x6061e3d00f37e53466)]),(3162248,[(4,0x84828180,0xdb68a8a26004bdc8126d4ce7e6d103011a0ab2d1e1888afba49b1309f46c72),(4,0x47271707,0x40c1cb6742b2bbd0521d2d0001463c8804743f7982acb001547a0e305054401b4a3dcbb60586fa12),(1,0x77,0x6836e500469f41a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List ExplicitEntry := [(3588232,[(4,0x40201000,0x6db5412603a190ddfe86230e94030211a406c43a01bfc0d113401c80336da100f4c3840ce),(4,0x21110150,0x4046afb640fdbd92604271d10d9502d3604b1bd9260c01628001d2fa1b36f41a62),(4,0x12025141,0x3c7830fa25506c5cc6154e8cc281510c1001b6a8919f1a081b86),(4,0x4524222,0x4038dbfc0d82f9de8b4c20837a096c0d15ffda50c9830be60ca1b8493a376),(4,0x54442414,0x208c3dfe40004aff073c651c34c366154c003867eddb6cd26e0604a),(4,0x45251505,0x90002cb3e469078d3284adbda721e2f61bf04a9940e9886cc9ea),(1,0x55,0x6b57d8d8e2de100a)]),(3703432,[(4,0x86828180,0x76d81206d021b015593d126c8d8c51b80098fb028eeb600f1b0838db55363ad58f50410ff0012c7ba),(4,0x67271707,0x623f7c01debf647247c00648d194d9f3ebd0f58a9fa230c8f4620631f60088dbf300e3ba42),(1,0x77,0x11eed418800c7ffa2)]),(3572360,[(4,0x85828180,0x6d8b4406d80263e874c17874811ef803abe884db6ea80d8063f7212cdb6e89c2),(4,0x57271707,0x436d99aa281810b7dfe6db6489d79b236d49fdf9074db736db2),(1,0x77,0x1ba0f4c7b982)]),(3674760,[(4,0x86828180,0x4300139fe4200abda525f579b1302103d1b3a60944e8818a372a3476d84460dca),(4,0x67271707,0x633fb2183906c310bf5034d802f75f047ccc001877e891b20533198428b93a3b3341836ab5016),(1,0x77,0x1b6491b2)]),(3687048,[(4,0x40201000,0x18219de1940dd44f19c1e700249745259173e7810364981257f414db74811da7a2a),(4,0x21110160,0x6db1365026614edf507490d609fbd801233ff30549f6c1311373470dbc5b7d822),(4,0x12026141,0x804091f8fd9019814f7a2040485341446db941b0017cf9a2c0c6d92),(4,0x4624222,0x28601842f066d119bfc013bba41b7e8d03db0f88d8a30de26ad814bf402),(4,0x64442414,0x13626cef3efe86b6c00a3de4460d98ba03e5020536b8d4248dea4dd980e6fdba),(4,0x46261606,0x186d9b6db649436e9ba4c0620c20348db44db036db2),(1,0x66,0xa1aa992)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
abbrev c9g10 : List ExplicitEntry := [(3228296,[(4,0x84828180,0xc2cabdc953f7364894da82201712d1d302061354db0360540c008efa81a),(4,0x47271707,0x141b6410e91b30d401b6ede4c865cf46bb1013c008d34f4d995167d046406),(1,0x77,0x236c9cfb2818a)]),(3326600,[(4,0x40201000,0x2837a6d8b0823d3d98157dc001127426038b4f6ef183011174280281e783b605604e8750c0178e782),(4,0x21110150,0x283684383631ce7ae0122e86085b99a4db18450bdfa6dbd30fe9c00c5ba02),(4,0x12025141,0x1b70988fa221bb740006ade46d926855b05e8124c4d848b0c2006cc02),(4,0x4524222,0x10aceda82880250ea0a8449a003e23e26c8098801ab1a61b6d8b50c007133d1b318e),(4,0x54442414,0x1807d32fa1b6c04fdcaf14bac01b7b5046864350068fc0011ff093b5e00b93629d401fed1e200551e4e),(4,0x45251505,0xc9bec3330f6aba292006c7de4a1b979b64b604d67ff99b31f735c045b6d92),(1,0x55,0x1c66ce8b4875200a)]),(3671176,[(4,0x86828180,0x6c1840fb6192c1bdf394c8d122d2b462d436449d361888c0673e8ecd801bdfb9b6e5e),(4,0x67271707,0xdb2720c2057464a602cdf50262d3b90e93d9f69373624041ac8c655abc8390b062),(1,0x77,0x1b004739f96d03601f1bd84a)]),(3581064,[(4,0x85828180,0x1b6d8086d504009407b250b68dab36d0d437616cb61b1839750fd6),(4,0x57271707,0x11079b436d829813ea7449b4bc3f081b26dbd68db34c051c7204a321a),(1,0x77,0xc33de6a126c1ee9eec1a)]),(3196040,[(4,0x84828180,0xd80fd7438c1b3530572d40536ecdb4360187dd86a50d8cb6a9d1084b424a),(4,0x47271707,0x22f601756c5103b13df2609095f64b03ffdc6f2a168df36c450ff28018a88c0316ea1050064c7dd2),(1,0x77,0x8de980cf7a32)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g10ok : ∀ e ∈ c9g10, c9valid e = true := c9good c9g10
abbrev c9g11 : List ExplicitEntry := [(3294344,[(4,0x84828180,0xc8f48d0124d0493a00427d0ccc097bb50b32c0a928e436445be024ed866),(4,0x47271707,0x3d1fb800581a260ab30ef5a278a0000a99f0b601eefb664d9b6dbb6),(1,0x77,0x3486a0e48dd2)]),(3577480,[(4,0x30201000,0x36db3c8021e5a86336db46db18af474c69832adcaca000dbff47360a186862802),(4,0x21110150,0x5000278fb11ae3b0866e818c0f8e7dbc4d83c6be7b011ebb74e47b5b0dc900d63f402),(4,0x12025131,0xd86eeaf634cb8a1d0d83a5d3d6a01ba7fa41a98110432810db5698fa84b200cede2272e),(4,0x3523222,0x6c19f9b4d182852943adb68a86dd19421b60828db16),(4,0x53332313,0x100508cff220027872809d8f5eb6019e25000b67f176c06809f94dbc36db2),(4,0x35251505,0xc0f5b1a118ad8109dd4e6d956ca7d12236c531445f21061393e8e9b6f9031ee6066),(1,0x55,0x186003827b14182997df2)]),(3679880,[(4,0x30201000,0x304cd840e64549b66d802363e2e30c8db6acc5dada80080176ec1a),(4,0x21110160,0x202d53db8c06011940cda0a67983636de26c01ef7e89821475054d80138bf143ca6012bfade),(4,0x12026131,0x18266d10da0ef107a2250db94c0a6c739400567d00c04d0e8e9b320aef43ac34865022),(4,0x3623222,0x46d09b26401c1c7dd2901511fec003bebdd4601d4742a605b2fa02282816),(4,0x63332313,0xc2b23b567155c00fbdd8274db95814c23cf936d1a36ac9f7494c75cbc0072cf45c444dad1ba),(4,0x36261606,0x58f7a0dbd6c025ed111016e83d0031ed8553606c01b7ffa858190c8c3f4b00294ca006),(1,0x66,0x464fc6f7421b584a)]),(3061384,[(4,0x30201000,0xd8031aff85804b1a83a4fd6dae736c06538601ad89b45eed36db76b6d82),(4,0x21110150,0x9be301334ec710009c0f87300827ed826db6dab9d262adbd8d4436),(4,0x12025131,0x4098a7d412e398b9836069a6197768012836056e1f4e8006b9e8c8600827e6e),(4,0x3523222,0xd1563a5100c71e92982a6dd102832480bf770aade5002a6fe238374e),(4,0x53332313,0x185c730c02769df36d1886d9b3074f8028dee28689d7781e8142f801de1fb36cc0bdb497e),(4,0x35251505,0x234f619ad8cf6a3a4a236ea1b6f5f28024bf9074e06d8a369f9b6eb00d13f402e),(1,0x55,0x3040f521a046)]),(3163784,[(4,0x30201000,0xc36d8243253689b614a0b9de61118f000b93d4c03c5f6f1183646db86),(4,0x21110140,0x10cddd3bc22096f98903cc29c3f7aa609e1c900cc81c26d988019efdca),(4,0x12024131,0x1adff3a19a223f7a011565983548e936fc4013a9ff621e0dd27e8c2306),(4,0x3423222,0x108e1c8368f284c14db00060de688813478ec7efb84009b6c035af850204cc11e),(4,0x43332313,0x4b1a4a67fb40dd2662195279c331d797bb23179b6d56104fd8a),(4,0x34241404,0x814a187c91b6f1370cd28d702db74f50c0db1186de82941bb30f826d062),(1,0x44,0x184801adbe00122faa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g11ok : ∀ e ∈ c9g11, c9valid e = true := c9good c9g11
abbrev c9g12 : List ExplicitEntry := [(3262088,[(4,0x30201000,0x30d85a1b5d0cc285c50193207ce7287af0f1bd9adbf4db6e4981b2),(4,0x21110140,0x1b0071eff010008dbe4f9b0279da0ad7dc05f26988e4f9cb2011f73a350dbf6000146f8a601293d9a),(4,0x12024131,0x9a390f16d51d4bd012c30c0428f21cc414e87cd8c355b003fa6808d03002e37f8b2ad1f2),(4,0x3423222,0x2657ef99cedb709005d07602fb00999be8c4613a45d8310a9fed0d30798e7646c9036db91e),(4,0x43332313,0x43f18db0124b60d40d64c20f12d7013072109818c49ec5986fdc8d8039be851147a),(4,0x34241404,0x685daa2f6500b93936001b66ee72372203860002017a1c23a1da812),(1,0x44,0x6ca146db06)]),(3589768,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g12ok : ∀ e ∈ c9g12, c9valid e = true := c9good c9g12
set_option maxRecDepth 50000 in
def c9rows : List ExplicitEntry := (((c9g0 ++ (c9g1 ++ c9g2)) ++ (c9g3 ++ (c9g4 ++ c9g5))) ++ ((c9g6 ++ (c9g7 ++ c9g8)) ++ ((c9g9 ++ c9g10) ++ (c9g11 ++ c9g12))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 17)
    (selected : c9mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2)
    (hrange : 3533000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6103010) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=8) (cut:=7) (depth:=2)
    (prefMode:=c9pref) (by decide) c9rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c9g0ok (goodAppend c9g1ok c9g2ok)) (goodAppend c9g3ok (goodAppend c9g4ok c9g5ok))) (goodAppend (goodAppend c9g6ok (goodAppend c9g7ok c9g8ok)) (goodAppend (goodAppend c9g9ok c9g10ok) (goodAppend c9g11ok c9g12ok)))) hp hl selected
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
def c10pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (3533000 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6103010))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(3162112,[(1,0x987,0x1b603543ba808802f3f8005121f26)]),(3588096,[(4,0x907985984980,0x2238284266a58000de3680520273b957b9c7aaf58001ce3a09e440006e3f44860007b5ed540b336182d8044e1c000191f41a),(4,0x87977957947,0xc08d5fd09a00a57e001ff5f24d972f5b8000492d15140db64d20d4c014e3fb2535400ca37462),(4,0x887787587487,0x360097de0001d2b61143f736c99b6062bac0014bae80cdb2680af3a33300bc9f346db6f0db62ffe733e812)]),(3061248,[(4,0x907985983980,0x36db1b60072c1fe298006297f0a53db6e9ca305fb3fb04edb00193bf128086e6ca027abf6000755fc85a),(4,0x87977957937,0x438f6000225efc643632ffa5a2836d838a0001e90f266c2148c002766e1a6db464db6eb6dca),(4,0x887787587387,0x1401471c80a8c0367fabf89b600153f9f14dab99a268ee16afb6eb6cd9b1512fcd191b12a97c001343d0ce)]),(3163648,[(4,0x907984983980,0x212be013e16e0012c7a000316dec8f4af008d4f20850db64cc1b73ec8db60c200191b8000e97082d6dbc6),(4,0x87977947937,0x86d19eca525a284360003e39f552002ccfec4136ed8444488da4b23f4c1172f0006a37ea31cb00b0ae86ae),(4,0x887787487387,0x6c009a3ec8d80a8b8bfc536c01a8fb746db60cc0864c00203d1cd804ce1a333601e8dc000db368450032a78001596c52)]),(3261952,[(4,0x907984983980,0x6db726c00d5f6000148de6e60c3fc1dc64bff2612d9180012b36316c949a30f34da8033098cd86e420000acfe6e),(4,0x87977947937,0x86db8249d00199b0df69b1350b70001185ca024d881e763afea0e9b6000c43be87773006aac0008cba83246daa557f30005d3efaa),(4,0x887787487387,0x1b23c36d80010097d530decbc0029a1e0a06f1a364cdb0187bddf036861ec38000159760898600ed1f8000140fe043000160782)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(3589632,[(4,0x950940930900,0x30604ee9841c9c1b000404b793cdb00055dedd6c00209faa98f8ffe74616fe60db564087fc00469799b06d035efea),(4,0x580480380080,0x4d5c8088804236f4468d038500ec6e00152ad875ba06db29a8036d8faefb9d2100167d6501ad80354abdca),(4,0x943933903880,0xdb000450be53282a281807f640fe4d8070bf0004c99fdad5745801b5de86cd8bca78019341f64d807cdba12c0a61a42),(4,0x483383083953,0x28010273736cf3a32f21a2218d502b803089f649408f56db0010233dd982387b0001a177b2a0008e67bf6e),(4,0x934904883583,0xf4162be9d0ecc800ad53bdbe5360027db0000805e6524c86d8e8e35fb0b4db0002eb2f610097e73769b6c001ce2fe0c5e968bdb66),(4,0x384084954944,0x1b060099d8918004fa5ec98798d00043a9fcb50c000207fb690618bc77440103051315c00007e3a09218b686c27259c740a),(4,0x905884584484,0x6c014de3f9620157000906fa0f424004126fec8c23980012d7f136e1cdb001f8fdea8be9940c0016c99e621826),(4,0x85955945935,0x8c05401df60df3a370880637fb838acecb9ca8194ec3836c00095b9e4820601d90e8c36d82),(4,0x885585485385,0x6db62fdb43e5ed5dc1d36409513fc0002a5350b660005eef629b6da91b003d43e91247d344cc0cdbcc009357b016),(4,0x507407307007,0x80089f3f4db0a613f0001965e80489f1b6c5c853cc00038a7feb6a1335dbb10906ff2df70506c0009b2fa2),(4,0x437337037707,0x15b6d1e08e1d1bd460d800087fc0d01223c35044db6d1e6d3af50437a3377800de2390953463e8d0444fcc1ca),(4,0x347047737537,0x10052df433838e1e00067dfc78623ed80004fe7e909a61800a174148d81a3767212b6c0580e9f5646c00c297de086db46),(4,0x57747547447,0x63039d00000d13f09135dc3fc0027e56a1ee6c0023f9e298001257c5db4c12b9b1b1df357a0162483c05fa09f631072e002c8e0000c47406),(4,0x757557457357,0x8db11836c523c681bbf7000a35ca086461bbf98008364d823089818002bbda0d5080007efbf0d000bb7daa),(4,0x577477377077,0x842bf367a69e10015d64f832802b25c000acb4236b715bc000d55d40de369fd41ea800dcff922001b68c00016bbf0a000e6bfaa),(1,0x777,0x364710d804331e886)]),(3670144,[(4,0x907986982980,0x8c0038d7e6e43000fb7cdca0c07cfd1bea2103548e7633602bdad861cfaf00316f44a210145b37d0db66d543f4a),(4,0x87977967927,0x300101fd95bab9e2c6817802e89cc05304912f80006bbfe9b014a8cf1260c1304f0a411261c64c0be3507aa),(4,0x887787687287,0x2800d655c8604109b08e6c002c875ea6d800fdaf64518d8130d18ee0c9a80ccb400006c5f646d9a)]),(3580032,[(4,0x907985982980,0x3007bbc46c0014bfba647a9c0082af31527462d400434ffb25b6d8a9b0006567dea400247f80001bef9a),(4,0x87977957927,0x6c01fef746d800191abcd30c857c00364dfe36cf8d5c5983f646c226cdee200d9df7e88df9b0125a4f92),(4,0x887787587287,0x2e4700a5f99423aae002d1f326d8dc54e8de9810117b962b839000036e17b118016391fba193b9aaa006f7d7dd2)]),(3293312,[(4,0x907984982980,0xdb6a53a0001085fa607ebe0015b5fa8bf7605b31adde86db558356f6ec80ee37000457e60091c80d65b4e726d8001f9cfc2),(4,0x87977947927,0xc044965ea6d8000aabfc8800eb8f00001757d1b197ebb8d8a70f00eb976b30d8001e21fa4c112a5edb36dd2),(4,0x887787487287,0x424ef321c3439852bdff3ac86786db003ee67ad03b39a00005d0bcd10298dfd0430db07303809e00056d684b6010bfd9a)]),(3572864,[(4,0x907985982980,0x36dbb36c16e4aea0f923600713e000184799288b00e0c7b53a0002b77d8240009a83d536c0002f3f92731dc6ab800022f772),(4,0x87977957927,0x709a000427bf526c5067f174260384f000644e6ad82263e000c5f7f2618361c40f5c2a00143117e29b0034ed35880003607b2),(4,0x887787587287,0xeab80419ed80d35d8146031f5bdb45854db800070b7fb6de1000303bc5902139e4bed1002ab46ff26)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(3687552,[(4,0x960940920900,0x360047317fa60037ea3ec98155f8001071fd5804fdedd3600b4fa1c9acb73219a1633802e7e6c6f61668767442),(4,0x680480280080,0x36c0055d7c16de332001427b06880d91f0008817b59b001343fa46f598417c7b6ec8003209f8a),(4,0x942922902880,0xa0131fc00315e0000164fa26c3fdd11ced480800041a7c8c257400042a97928b735801567cc8800010678a6c1d0fbf23c43000ad3fd2),(4,0x482282082962,0x2e3ec86f0c27678020a11e0cdb485c734d3603bf3a18a46e03b2198001b7b909b00122cfc93024b9e05b6dd2),(4,0x924904882682,0xc61c306c2f0f774a10068c9fbeee801ffbc000761ed1c641a36c368e047ae54d89e5b0018ef46836ab8013459832),(4,0x284084964944,0x6c85af70005c736244002867eede6c01bb7a014350042207c0000bb78d4d95042b94cd2a780059398721f264304b187f49b6de2),(4,0x906884684484,0x18273bb83f5e862f8d7fe801b1c4fb9b00747f7930709b0d9204d33e0006a13f9981f86c80024121fb1b000eabdfa),(4,0x86966946926,0xa180031cbdc1810fb6c4a28093dbc002fff4819e81646e0021ddcaa800b9be000a8bafc4c39064ec132800755d066c0bb2bd9a),(4,0x886686486286,0x436c96d921004c1a8ff0c3dbca8bd536000cf3c4d6a980138f791b6f61fe),(4,0x607407207007,0x4028e63db361c10dc24f334d8001c08becd8cf6870005491a1aa1b05106bc68c1b57312d5d00033877ece40d181fe74f03e),(4,0x427227027707,0x1894df5e00002c9f048a9ea73466d80009f9fb589e7fc027b2d3e936d1b6cda6db000154f788600115ba1ca),(4,0x247047727627,0x10004505e6a1b00aafc000441fe198680f0390e03e4501bcc0064ee9e0cdb6c53c80419ffe814db000118df2831fbdbc6),(4,0x67747647447,0x606095ea14dfa1b36460cd8e15e49808300e8c738b332e8ad04fe743e66c002d5f60e26268db46),(4,0x767667467267,0x36000af3f050e520a06c8db24d0000084bc0c2e626c6314182adb7000109f8a),(4,0x677477277077,0x638ddc001327bd1600833db0530041177a9b0002d3f3723064b52053639ec0c55b000aa0f0336c004c1fe406eeba1ca),(1,0x777,0x4018cd4ffd600c2fdca)]),(3228800,[(4,0x907984982980,0x34ab7e437e816534d4a1b00016678a86c0019e5f5421b0000c967a07aef366886e0db0593f9a2),(4,0x87977947927,0x6800008cbec60ed9e86e98164fec0000b57ecc860f79bee164c0005f3ed880474b8000d0b91f203040e00055ad1c6238103e8003941fb2),(4,0x887787487287,0x186d8b2304c86fb1360044a6f536c6e3c3800203271a6180ba623d97430729ef000186fe55368db681597bc0002e5e96)]),(3327104,[(4,0x950940920900,0x2001ebce25800116fe8886c486b56614db600060f3e19c8855e730c26ddc9bc5b6dd2),(4,0x580480280080,0x10868685d0590c11989dd0136d90e0d8a1606a0d04007d9fb249063400b7bff04a4fc02086c1a),(4,0x942922902880,0x286049bcc6d8407dbc0036aafea98808fa316906e936028bb9e46d202983f33002e1f8849930a6eec02),(4,0x482282082952,0xc01683732691fe6001e2f02c4000f66ef60402f0bee1e6dbd26dca47018156e822453980003e1ffde),(4,0x924904882582,0x6d800560fc18015e7f99028dfd0c16c02726ff8c618000c683d06ffe86d90a67e1ba3a18f26d6a),(4,0x284084954944,0x181500d000093d7c8b93c0001347e5cd8012f61fe88bb20000c1af4726e936008f260001cdf3a6d8000903c8d81867987a),(4,0x905884584484,0x100049efdcd315b423870c0049cff208d820fb730702c9c862a80943a83411801897c7cde),(4,0x85955945925,0x6071f96038501e2160026260000647d6a8601ab9e966c0d3c78000864fd49b0000610fc1b011f07424db00050bfc88dda),(4,0x885585485285,0x329e8628c41a3e66c00b7fd8b4601f7d5e6a649001bbd11f29b111ce0002f08fab6c058c1f7a),(4,0x507407207007,0xc36c0dea14f60072367726db60000aefd1ca0db194ad7f5074cc59141072febe837cdb6fcdb000429782),(4,0x427227027707,0x1980942e5b90cfbc003e1d800010ffea61e06b41f1a85970098ef200000419e8a6db1852b5c8db246b6fa1536db065036d1e),(4,0x247047727527,0x101c278014bf356d80002aefa66c0001bf7a20089bef581038443beaf29b080e4d62c0003b3fa9183600620a7f919733e6cec02de56),(4,0x57747547447,0x597fc007e39e20824f8004cb723e48002d455e4b6a64443c09b6d0d81a1cdce810368b0d8002fc3e6e),(4,0x757557457257,0xc57400a2f19e446d88acb5e9291b600e09b838419d4000b7fbd91408f48dbe48ade0147b46e5981b9f47f8a),(4,0x577477277077,0x30a17f6030fd360812c0077ce8a1c0047d8f23303c5f64409015cc221fe4668bb1700007d3c268180a61cad8e6),(1,0x777,0xc16bd800d1fc06cd354ad886)]),(3671680,[(4,0x960930920900,0x1190073dbb9d17d5e010a11e89b02007c00aa71782d802bbf689b602dd278000103ec02436c536ca40c380024b9ec034d92),(4,0x680380280080,0xd0e77ccd9b70c180018aec0003c7bf4d80140f6b91b6c0000da7c8203fdb2618301bd91c0000b279480f347000cf06c02),(4,0x932922902880,0x36c003ad3c96c4b67139e088ab21b0000bcbfa1000522efff66c01935f66b600a651f0cc36c50929e80004297b76),(4,0x382282082962,0xda3ca53916db68e43f1ec00084fbd0c00439fbd7302a9ecc0910c48b8ee78cc5bb3fdefcdb600051ef36),(4,0x923903882682,0x27dba0004bbc0002c9fa4de2868eac007e174336d9a4019c8f996c12fde00099f4c536e20badc00626ce88d8ed0b98a),(4,0x283083963933,0xc1e5dfc000227fd11823f9d83943397a128372e6608cc08ab61826db666c003503fb4c6dc3a3b316b4e001d3f22),(4,0x906883683383,0x26db704001dd7ec9c60003b1ef0360005bafbc78e79d183125af600206e1e2c9b73603a5b3b066),(4,0x86966936926,0x3601d8a9e2800515e0000792fd69c26036794a0019f7a1ba6c002e6fbc5c6b60008c6c000227fd536d82db02036f02),(4,0x886686386286,0xdb0154403d4db0002b83dc263201e3310d0f6d1102b9b0053fe786087078000c23c5cd800320f8300447a71a),(4,0x607307207007,0xa180b360c00013df614a19c1db801775e07db600a5d7aa86c9804dd02cd80e97c1f2b600edd7f691b294ab5d2218001567f0e),(4,0x327227027707,0xd3669008c0c00224e884419b0c5b423b553959b03e564326037e502f8a4db1b15226df02),(4,0x237037727627,0xd41c67fccd00de00051afa26dcfe2eb5b6ee6c00064ebc04f1f6c96a043da9b0006faaff6112702),(4,0x67737637337,0x101069e000653ec44406004cb7b2718c82700029d5d06a21d03ba0c003b2b90c05883506288db706c067eaec02),(4,0x767667367267,0x4d01e26ce5317b67800353e9091b5fa9e70000ff5e236c2889af7e69c7fb9b000dbfe858f17f00099bf9302af16616680013dfc000642bc1a01fe),(4,0x677377277077,0x330a9e0053ab000028dea1bef00ab2f7e9b0004257f232422cad1b6a46033f160001eb730870c1800b65fae60101173a),(1,0x777,0x860003aaf548616009c380002147c9e)]),(3581568,[(4,0x950930920900,0x715600e3f9f88b8600be79f3869f6430002a7fcb403c5fd924c000de3e50809e2d800f59d6901498769372e),(4,0x580380280080,0xd81d06e4360a009bbfbe4f118dac000bf5d040b163cc118436013763fcd8001d2fda10051dbc000a85ff500c3190d82),(4,0x932922902880,0x1067810ec11f9942f436c000a13c1905a77f4bb0187f801403c0002343d528600a8c0fd0c34f8d9800a03ba9100001847a9b035b0f0a),(4,0x382282082952,0x46c000266f736038543bd1862930499adb050a355cd99a3bbb16ae46),(4,0x923903882582,0x2003bafc000231cc1080cf0001f86fe500d01f72b0e96e929825ae8d91200001a57c54a00003d97d4c203f9fa),(4,0x283083953933,0x6d063263000400ec12704499b7ad91b6dcc083cf62a6a1f3fa3b32300004087b330e80acd64e958290fc00295f2a),(4,0x905883583383,0x5031046a6f1646f111b0260009a3ee9b60000d1ff25b010ceba1829b6da9b020a71a),(4,0x85955935925,0x61f90000142ff9b50cd36d8985cd5e001acbb9198054af21b6c000c8af4535133b460c43001147b7b2),(4,0x885585385285,0x6183e3d537d046c00015d7e484300d920dfabd3762300c5afdca6c0092bd8e6c5d8615b297ff45b6d9a),(4,0x507307207007,0xde5cddf6d8464ff0006018ec4804ccce0002c8ec329b0000f2d79a900f1ed000029bfa380eabd80004d779336c02d6b00037dcc10db6daa),(4,0x327227027707,0x6c01f5ff726c8607fce5c284000825ef8447ce0000927e58aa0f36ddfa3608c1b7646c069f907ca),(4,0x237037727527,0x80088b37f1b5ea9babfb90db60d530fed4c14aef00057df08647b00001ce3c54db70a6c000c0a7da),(4,0x57737537337,0x6d6067ab560e711b97cdb600152ff36db0018b6f7a88002163c85cfa087ccd800517bdb10400013afba),(4,0x757557357257,0x11800982fe29206d9b20018c797b120c914afd02169fe86aa86e110008327dba200149f02),(4,0x577377277077,0x1b03bbfb748066b7c000865faa6c90aa3000368f30032bb170001293dd440d82eec000205719021a68fda60e38de86e6e9e01a09f70e),(1,0x777,0x86dbc24180425df752)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(3683968,[(4,0x960930920900,0x6c12afe60000b7f4136000939f60cdb0e3be000251ef500d68399b680dae0048cda40c183330e45ce991b411fa),(4,0x680380280080,0x8f5c04f4b741b053e23a1301923444860001337cbf1fa7472d8911ac001f5bb98fada00048f9f8368cbc980099852),(4,0x932922902880,0x1b600953e922000644fb4c10bba1d2cb9af7e0002921f2449f7437260004def93c61ba5a62e3002467a1a),(4,0x382282082962,0x64236b3f0000181fa9b009a91ce8a51e40046c4f8900428f6e1e650666239acc0000d2be89a62b04d0f376),(4,0x923903882682,0x4c045c16101ad800573f6c8c77cd9a802cad8001a0e616936e56da4d33d80005d1d48c364a180116bf82),(4,0x283083963933,0x6db063041ff2118a2832273e7bcd8130797fd6db440081d72900c9bc003ba5f6c401f20763b6db00010c97f2),(4,0x906883683383,0x6d8006f773f4c9b9bb3e87803c6e6ad8360027c2f8498418036639450cfc0128f80007c3ec1a40b61b4f9c46dba),(4,0x86966936926,0x3468196ee1186dc21000129bed4300870c78b30f1c70b800224e16db0bd9ebfc6886dbc440006544f8a),(4,0x886686386286,0x5004fb74370602ccf0000451fa2db786d00b3a14ef5401e9580076dd0861805a35c0000d8bed8100047fc6f60b3ac00685982a),(4,0x607307207007,0x6d80006607a2d85fb390f1327fd60049c73298080dafca6d8a1c1b85b0b9fc002147a2a1b7460c61800a2b00009fb5076),(4,0x327227027707,0x6d8005e27f661b6bedbf737836e8d800134cec72c1edde000579f04816aec005fc2dfe26002ad60001577ca6c75beb000735e11bbe600859ac0c1e),(4,0x237037727627,0x200113f8860043cfb7cb94000d5dfc110f5b800a376114b0009c1b709b612e477952359806e6d00005a13f048306d76147aa),(4,0x67737637337,0xb4fa0002d9f00005e37a9314c1926a0c0c800f35cdfa4db03a5f6daba810000b5ffeae64ac0c86c48dc2),(4,0x767667367267,0x1af3eb98067fd0db448026fabc5415ce00948b4364c00a153e208bb9ea9b7aa6d9a),(4,0x677377277077,0x6c058d87b530386700098398b4c09c3db601b90584b218210c0a46f3b05202057001e2e92e4e2f00c1dd0cdb002f807db2),(1,0x777,0x1a6df0c3084a66732)]),(3294848,[(4,0x940930920900,0x46d1e90f7d04086d823b6e6deadb000290df074d8298c823f19b004a4ffb49b47502367c007579802),(4,0x480380280080,0x6800d8def4db2685e300759c708ee001db6602a848d6ec3729b6481da2e004337b08c351f6db2),(4,0x932922902880,0x86c004c6600007dbfc46cdd18a2192ec10e136c0024cdeca056ef801d451f7040db1623072042f40500336b000301f32),(4,0x382282082942,0x1013f3ec4db0020fa7b246db77880007e3f5100393a60000c0f9921b648ab2871b28de6c920d7a),(4,0x923903882482,0x3000005d1eab6004383e5898cc8014c9d5f4240068dd1f6a8218be00341e030db328921e606d33005c23b46270d001382fba),(4,0x283083943933,0x202dc467fbb44a640f5eb400009fbc5400d85ee98edb9006f62398d0002ad7b84da1776969d2d93c8780171f762),(4,0x904883483383,0xdb7300b7fc007071bf0e6c07fee73760c849b15a813e040c000617fe4d807cda2031498cd850cb0263f006fcf792),(4,0x84944934924,0x3060da0e60001535f6283137b06000967e8ce66be5c0154bb80d8c9e390789b00fec3948cd6800353df744077b3a336c2291e0015f39f06),(4,0x884484384284,0x11870420e824db688be07b763e84c01835cd936db24db68f663c180373fa87333a55ba32),(4,0x407307207007,0x4005ebbec96460bf002826fe1204f7e60063435c8669b00002c7f83d3bdbf30b724af805f0e72c1a5d30014856c42),(4,0x327227027707,0x12d67b0040df3ecd812811c8983b0f009f71bfaee021507bda6c0003a7f448c530d6bc86c0db0006dffda),(4,0x237037727427,0xc35a68002063f0500022cbf7f3c460a447ae8160019ffb84a0c0853a830328362c983c4292f826026e70cf96),(4,0x47737437337,0x478bc19aa8ec4db010f5a4f4302ae93a05e6c8e149c0009897bd80216e8629b6f0de0b0b572a),(4,0x747447347247,0xd87dfcef60e89b769a40002cb97e4cd1b577adba9f50db000037278aa0044fb8000aa385cd39bc0ba01f12),(4,0x477377277077,0xa97a37edac1aa6d8049a4be460111ce64c18199800217f6c0207a7d800532e889860947b61800ff4f02),(1,0x777,0x1b5364b257e896)]),(3065472,[(4,0x400300200000,0x169e8022e27bf81207a464658f7224c8be71c000217e90bc1f313cac7685a8300061f7ca92bc233ddfb68c440782039a91ae59b80035dd1d2),(4,0x320220020500,0x13031e6bdd25060000ea3e5303fade71000a1b4fb4866b1c00852d24d036d91b4bbda229b08a3167129b0050f15ff2),(4,0x230030520420,0xd00ff3a60000779d0c6e866cdbb3e14400366e043cfd001b988bf19300332d38400488f46b40abfc005cf800042da1ac5454c0033c75a),(4,0x40530430330,0x4dcad800ac997daa1808f4ba08a1bc6604cdfb920092bee930c16d69a03800078bb04e),(4,0x540440340240,0x8e4049764c0003abb60020001cc1f44c21ec3000324d28db00b03c0cc0440b8001401d010f959004d3549f87a740ab45a6c43441e00e3ff3a),(4,0x450350250050,0x6c07bb957820bb0f8001ff7c5900194c0f82806a1edbe630ca122a600008ff91207d18a3ce380bb4d2f64604cde00003cef66fe),(4,0x302202002550,0xa086433dcf8844d2be4f000298e61e88100000a3dea6dba4d8002f3fd420098a9f66a5086db36),(4,0x222022502402,0x141ba308f59a00001d63e182e8f006bfa78260335a17f26843ee44c0177300027f70246de9b29e59e0001a78fda),(4,0x32522422322,0x8c8091b8004b9af11002377fb97cdb0022978880361418f750421b001b1ba9602539f314c33886000ea39cdb0005eef56),(4,0x532432332232,0x137adb001c6bc528005f4ea5184c6f9d89b6d01d3f436694317d55ffda6c21b05ec72),(4,0x442342242042,0xc19fdc820818d7e00245cf14db64c4ecc0254d182402165f6d840204f6f93002217de9b001c4580004e47da),(4,0x352252052542,0x4ca56fdaf8480134fa5a2319d067d1b0c72c206dba61b0ea76d9fc2400ca37b6688df1b0038d7ca),(4,0x203003552452,0xd0b5eff0007faf39b81221578d6c03c5f6980837c0024bfc536c02f9eee53003fa7be4e3de43a36cd9a65ae0016a1b3056),(4,0x23503403303,0x1851b00214f933603004f61668000603fe62a97ed9a600349bcd500b2de01f1363fe60329d1c2),(4,0x523423323223,0x4000cc0f6a23e680a3b7be51b6c9360bf4776086c5280005a7e69003af0de6e),(4,0x433333233033,0xd8007450bf8a004b5f78a6c00c1805ec6c08b07a1324014f8ac7c0db60f7e5e748c0153d98694184110afec1a),(4,0x343243043533,0x1665e722100023b1fc33617a4e81f45839ab72336dc3ed848cded8330316f60d0d80df27376),(4,0x253053543443,0x11829599a09b045fa5de0b37e5c00641b1ca66f00041cfaa20019abe0000245f354039f300420e44a0da593f5e60836d8a),(4,0x4553453353,0x358352011dfa1150d80061cbcda182a91c65cc1d8968e6ece95a803337ed79250d82a0c0ce0e43a6),(4,0x504404304204,0x2630257edbc76db76e6c08d1d3dc9b200ec0fe0446d8984f5ff0002d9ef248d8001645f0980b16fee6),(4,0x424324224024,0x1360d45bd87a74236bb18000d88f43100207f000659f428004d6c001bf660e980939f0002457d9434636dee9ef59018068a06000c3ee56c063ef281b2),(4,0x334234034524,0xdbe0b4ef001ebf27faa1b6c56c00e58fda2a182056721b0016a3d9e6d806317b061006353dc2),(4,0x244044534434,0x83826c00005b67dbb6c806d908d41ca60316ea00002263f86c041a0c000538762914e3803f5b0d0c4933e00109da81b36007af0cfe6db65b0661f22),(4,0x54544444344,0x227e86d48dea20370b29fd1b00299f63880257e0017cf610001a11f69300004e1fb9b419a),(4,0x554454354254,0x2649e0044d25790fd1ba0005a87f6888cd5b63808001fdfd4db013b6d7e081514f8002b8b9d30dc037bf3f5b6c5c1d1ebb0e101fe),(4,0x405305205005,0x1b0b39b6846c3834bf914082d70005c9e95b6db5b43028e411e5b968da1c4168d923015a87df82803cf68fbc6),(4,0x325225025505,0x5203093f1ce6db6c9fcdb04ebe4f41182e6eb038536d8003227989a4e005547bc5a86da26dc2),(4,0x235035525425,0x4c00d6bc00032e7a1430034f2c0000983c13600010e3c9e63ecb6006993ad94003b6d1ba32ae6019d95bf64636c0577c8384edbca000042178be),(4,0x45535435335,0x611878000fa9deab2031c71b4f48c00917dd1b40c09dfccc46cae1196f4b631fadd80072372b36db000cdc1fa50607b2f0003f1a0be),(4,0x545445345245,0x7e3c025c78000428f736820c0d7cc980d8b8003ddd8036008a179a6d0178a0e230004b0deedcf606f0fba598c517b70e),(4,0x455355255055,0x581b6000a8bfa5b7854126d19e6ca02bcef19983361b62b44771bf94300149ff6283789b6e4800af19202a),(1,0x555,0xd80425940e536dd2)]),(3702792,[(4,0x907986981980,0x461b059fa0038fb8f94cc3646c000612f0612b5e00347ff1001df72ff6820000696f46c3101939da),(4,0x87977967917,0x241b236ca00142dfcc09268902eabb9c37b0f6f40000c31ec267d80011593e0986a4f21b01df300084b21ba),(4,0x887787687187,0x18534bcd5985e8c000ae5f69362988c807b37902accdfe4a1a1b75c0a86c037ce5ecd4d82)]),(3571720,[(4,0x907985981980,0x4600c587410ff70009e87ee8a0009017b97500f36321b22316db648c30789d2e05b253a0f5a),(4,0x87977957917,0x11800023ff73641308011986326db936ed18005aec000defa188004219e4d436cd81623fa1ba),(4,0x887787587187,0xc0f2f9c49b6c936da086db1480227e55b6007ba7fcd1000218ff9080ebde00037378a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(3674120,[(4,0x907986981980,0xdb6ad20db54db60014fc7f0a81a30018b6fe66c005d1e66db349b021fd1b76),(4,0x87977967917,0x203e606d86cb5780006d9c88bdd8089fa9370cb12001e17d9a46db35327a),(4,0x887787687187,0x8c007607c1603dae709393e017a8c000212eb25bbc02e7fccd086dd302311f130862289b21f2)]),(3686408,[(4,0x960940910900,0x1300ac27e40ef3c04603660cc6ef380480bce6052f60009638da0d1f900001597f136a94cbcf57000258e179192),(4,0x680480180080,0x1b004e4f8000266f13181be804db60b093ec005cbb00f303ff6001fdf396db34009b6cd236000385fe2),(4,0x941911901880,0x1b6c433d06f22c1f52f00025ee8c4db002d5a7e886c001087fea482e6dba741bf66c01e4c5f326d8267edef56),(4,0x481181081961,0x2255ff00183598433002c39eac90600344fc85b2e78a03fcdb002f7afe3211223bb8936d81b013a06f72e),(4,0x914904881681,0x14028d7b06869b26681b0d1f665d00903f0000e3fcd3007bbe000560d867436f1980dfc741048b007713a18a),(4,0x184084964944,0x31826f90fd800a13e29cde07eb8001076f34006fecfdd36cc38d17ef11807000de4de4984d26c0001fdff1300d7dc001849cce),(4,0x906884684484,0x6014cf21c18e033913602813de60aaf5064c210600c5f400010a3f6681801cf7f6d13906666bb9ec00b54d19a),(4,0x86966946916,0xbb7c00c5168661b04335d1e8c8d80220bfd0803adf53c8d9b8e8ae60ecc01617c000465eb446e4da0556d5f0a),(4,0x886686486186,0x1832d7be419a5f43d4c26f0c0085cf488e2fa54c5010c0055e3acd9804c039737c8819568da2),(4,0x607407107007,0x6db2fe98ba32260038873f14db7ea00180fdea6187ed1b4536ac43005d05e6db42e),(4,0x417117017707,0x44fe00869ec86c05a35543060df00c388f2181d3cf90a7cca4d8fc000e5f7b94362984d1d7db336c329da722),(4,0x147047717617,0x6d93a24e6c9cdb028d457c5d433cf6efd8d66c14fd74b66019725ea4d6001f609c66c01b31b12e),(4,0x67747647447,0xc1d99c8b6db44400dd27b13480001bd9e488000577e6a18001f8f24c8001440f6298201a86875a),(4,0x767667467167,0x6077e74a817b2b9d1c95e79b5374019f50732db786c0ddedba7398106fb6e0d80022aaf56),(4,0x677477177077,0x36df286003df3efdc407d0e93600c60f68a6007e5fb04103d224e60a6010bb07e5906c79f83702),(1,0x777,0x4304cd89ed0d8a)]),(3325960,[(4,0x950940910900,0x1900ae0098ff624600308cfeda413adbd064ee8e00128f226c176736f136003f1ee990cde0047ad873012ef466),(4,0x580480180080,0x421e8284f6db8520d011e336008e1a026c1f9bd18241800823ee523002036fc36001eb9f26),(4,0x941911901880,0x13606251d4c436288008f66f73d02af54c002581c2983ac7001647acdb74e2e478000c61f2628d7300045fd856),(4,0x481181081951,0x322700322d4fc10d4eeee40000dd3e888daad8d4236000fdf752d06c081ebdfb36c013c3a8231f73d1a2d840c33a8bf62),(4,0x914904881581,0xdb6e8db666dc9b00dffb0c886c07adb3a04d2261b03ffc7b75b6a00d097f1a),(4,0x184084954944,0xdb626a4f5a0f21c9b4928a5a8526c01c11af8b36c0016affe600fb3ee51836cdb00393e16),(4,0x905884584484,0x23000540f7c61b110dbe8693609847dd9832208008cb97e8db4498108c6f610460016517d9e),(4,0x85955945915,0x10101fa830443d4c015127304de28874c0006dbe940531d800375da124d9ac1d8dc002db7919b02772b4036d800122ff2),(4,0x885585485185,0x1818d8eff8a2418bded9ee4427ed1b636d9a21fc8724050ef4387b308dc0097180004cfc6a6de2),(4,0x507407107007,0x3191cab063fed8378c1b6e9b06c05ac5f81501b9f361d9b000122fa228be86c461b06),(4,0x417117017707,0x9811ebc0018787f1301ece39e6e6c0bd2f74c80169f374db6000c33f94097b466e52fec034f1dfd61f35712),(4,0x147047717517,0x6c93b7bd1e509d19b8865f8020b1f4da6d8a6c04c316feb844e781dc5dff3467f90db41c000a087ea),(4,0x57747547447,0x26aa60f293002248fa2448323600277df969c80850830001aeec72406a268c54db6f543016ea6792),(4,0x757557457157,0x46d808da2601f421e2618156bc00045deac481432e40e00483e6493184d6b90e9981b3d9c81a),(4,0x577477177077,0x366f9b568934629819e7b68a360be9b1c0936861ca0c005f0d1a261b04ab1f11e68236001b23d83a),(1,0x777,0x800226f8080300fd80003abf26)]),(3670536,[(4,0x907986981980,0x186000c7bd1a83000c1bd8a6a042011d3506ad4499222c87c404b2fa1b231eb900048bfd83e7eda404225b476),(4,0x87977967917,0xdb6dc3a300120de49b000618f371001c2fa0d36d800b4fe8c3a92d862d43600125ffeea0ace8fd8c6),(4,0x887787687187,0x30f60bd0e200660fc0001b7fca6c000d77f1b0aabee6cce19f0ac00084f85900cb5e001f0fbb6661cc21ca7edca)]),(3195400,[(4,0x907984981980,0x4b49ce8d8006127ca647e609d9e0029c0f07201667f6e631bfc00245c86c9b00fc68d5ed8073f4e26),(4,0x87977947917,0x8d911b0005497a28019dce9316e2c01145c6cd800fb3e4b6c990711ee629b0025afe2),(4,0x887787487187,0x60c8fc00f42bdc91b002f03fe4c12778050733f76603cc3f4366c66b7bccb03540c3ed3600604fc9831656b0336)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(3293704,[(4,0x907984981980,0x14df804ea7a0cd87b5b6e0dd0c18201de0010cdf2b61b6c004ed27ca4600651bf132060062cff99b6000ec3ec4006dfa802),(4,0x87977947917,0x306d186b23800f4ae04dab30467b80030fe36a18225c574a7e5000081a7b26c0067fc0b01da2e26),(4,0x887787487187,0xd314c4dd0f0ce9f7912327b50f18c08491800be76219b600386fe89b0000ef9ec91a370cc976a)]),(3573256,[(4,0x950930910900,0x5061a043ef0001f3740ac0b238015cb414d8096f68cf00edbec0002aefa4d80296fec9a6c136d7290dce338e4002fe700016ff22),(4,0x580380180080,0x9000163fb85b0298ebb0c4c0b22dde26e833864e1660bf4c008f9c6b183a26dcc964e6c62519801ce3a1da),(4,0x931911901880,0xc34fb004b46c388600379ef143f4b464fa000aabfacc3f67e002d71d2d080ef2f7851475a00017c3d0c149f32),(4,0x381181081951,0x34002d77b64b64c229c0005f4e34d809e38792093df800140f9260e267b060e71b0000418bdd84008f9cc40010a47c2),(4,0x913903881581,0x6db6e7877177122012073473e0580629f03b6c033c1800094730228004c847c136c0100afcbc0120c74a),(4,0x183083953933,0x120c0156e18f066db2db6e136c002f97e8d99b40f362918123002a0600027f7a2),(4,0x905883583383,0x300438c00081f916057a9d4860f4c3707840d59579e00c7b4406ecc019fee75b01d31d1f04db2),(4,0x85955935915,0xa001eada590001727926db00006f7e0d1815e5c7126db0016d9f130289ad1507fb800801ff82800249c792),(4,0x885585385185,0x40c00d4380d8000b27d53037f1de991e800124ffa46015cf87f420814184e41d30270d41920692fdaa),(4,0x507307107007,0x1b6f4c395f801367f4f36df20e68da12a13536dab14d2f37a4da2),(4,0x317117017707,0xdc04fdeb88db6f12644cf938d7688ca22f9b21f6b9b04201358adfe9b6db06),(4,0x137037717517,0x143bd620081ef424c4097b723be05d5a1b1839d24bb000344e604f50002b79e54d80c8dd3f446dbe6),(4,0x57737537337,0x4002d127a98441c019e66069b005a1afa3084bdb143a2e784ebe8c000d8d792237581727b86),(4,0x757557357157,0x26da5ebd199b001d6b7c536db708a02012b9f3ef67404819b90766b4d1e336c850360c09d3cee),(4,0x577377177077,0x389dc5d8000def88200bb869f24a0c2ae4bcec20053ae8a791b836d816ba9998324c96c4f402301ba5676a),(1,0x777,0x195529c000477f7ca826f80002fdfd6)]),(3675656,[(4,0x960930910900,0x13610850f109d568dcaa18d2f5d1a3647c9180297b90a646dbc610004b3a7d8a00ad09d792),(4,0x680380180080,0x40067b0f936c1d36001cb4bc4d002ca53f09b6c970de7d405310bc01051cd13118e9f6252df803c2f3a),(4,0x931911901880,0x61b6000a95f126c900007ebe6a801202f788a0004a5fb148da3789c19b08f09cc663958002383a42),(4,0x381181081961,0x99a66031f4a6000149f5b82ede50f29a002619f1446040e0ebddb207b800be24f83a00eb177d2),(4,0x913903881681,0x236c0002aa7a3a9d68c24f22f3266cb3113c2100052fed58ec32000224f6f93c0c6e0bb0099825c89580005e7d44c9e02bcf42a),(4,0x183083963933,0x2802dab308008db6e88f7601183d0c49b7c9197591ce0d80e5985e898200037ddf83043c6e0002a5f22),(4,0x906883683383,0x26daaa008c3a3061067583da36dd08f5ed989efa3729605009b02f5a803ede66e),(4,0x86966936916,0x200d72b78a6007c6f2b8a13c0266d8b31247990ed22366ed9d3cc46003067ee9b6c4c447d8721ea),(4,0x886686386186,0x100008777a1b00ca7db54a0d088dd0f0da83626167f4000d727c9e23600040aff246d8a),(4,0x607307107007,0x6d51b460eecbbbd1043758c2b70016ce8f1ac0433ac00356e8449021a5d7ad9b37379f33c49ad0009367ca),(4,0x317117017707,0x1001231d4d000c1bdec1368930d57c07d8a8600509ffa6c061721e4986000da7d9b6dd2),(4,0x137037717617,0x1b708044b1d0988609cd71bc5db2228b7625fd87d464323600582600013afabcc02cc475286c22b0dd9832),(4,0x67737637337,0x36e560db749b736c05b2d4192801f67ff1280030dcbf5342bde9e300bb0d80005a3f96),(4,0x767667367167,0x136e6db14dc17ee25b1a9b6c510db00906b3d8db64430037af000088bd520d8001c5fdaa),(4,0x677377177077,0x10d8040087f61561f6b47296ae8d80cd3d74444274d80aa0e0023a6104a6182968d3ee136dda),(1,0x777,0x88d9166dc0221d1a2)]),(3585544,[(4,0x950930910900,0x8c088bc003b57d9c80dce0c008e01eb621801ffff4b342114fddadb1a165ce8853806c5800266cc314db7c900d56c005e7e06),(4,0x580380180080,0x2c000293f14c28ad7190c1984227d8ad82841e415360025d6fb36f9361495fd08e6c25ed1f3016),(4,0x931911901880,0x9e19e898000fc72adb0023e3e0e46c00041ff311b60c400455ec4c6809e74329321c2abf2d4193e),(4,0x381181081951,0x186c0084d7b65b6c1086db527a996ec09b6f9cf4bcbb800e9138cdb02c71fd0e),(4,0x913903881581,0xdb6d105735f304d8323e6a63aace00191ec024600545f831492700195ba0319e0721b601b47579a),(4,0x183083953933,0x6d865376c198b7d700588dc29828df4742007e55feae65be96c00c040fb0012775a65eb8c00e52e605b6ec3060c606c0a),(4,0x905883583383,0x2600438f12eefd000b215f89b36d33800e93bca84000717f669b00a99edcadb61317d7c8843210c0c57eeb6),(4,0x85955935915,0x36d8246c516d9c00171efc9616b8c00729742236f5b608c10c86aac0b009f02da38c3b10e),(4,0x885585385185,0x6c6831f2199b0062175bc49dcdb0cb580b7bccfd0ac09800857eb26698468c591800557edba),(4,0x507307107007,0x6f1cdb11021eafd826c00abe1f56c2987b68a6012aafe6a022a0d834d285c831e11364c01541a386),(4,0x317117017707,0x142720c000d17f336d9a6c00600cf21893b0029ff334cc181802329d87a8184a78936c00b16be536e9e),(4,0x137037717517,0x4f8a5eb06ccdb66986a27000161be8800e5def1e685683a33e2af9e46),(4,0x57737537337,0x2301646f7d56568dce9374009f53ea02a84d88aecb7980a6c3d58fa0d97cc8e0009ebf0a6dd103188e001549d802),(4,0x757557357157,0x131105074e690236003ed7b8540929c00f3b000117761180c63d152813cd83b6d065c01877fb9e),(4,0x577377177077,0x465152d8003be1c8edb7e8a0003a03f930a73c008338523139667000089fa56db3744000087fd05716c3a6),(1,0x777,0x803e8e61848a6a59da822)]),(3687944,[(4,0x400300100000,0x1b01607b926c0004e1f92596f80130ac000245d1c98043dc3c52805245e000857f313769887aed803f9a79a),(4,0x310110010600,0xc861afbf1c8640bf84fc4cd9864146bb0f5cda7cd390ccdb60016f7e531319eda88435037a1aa),(4,0x130030610410,0x191b92bdca21b6c96dc1eb857422016fcf4322567361b2f56e60ab41e7007600f28782027ff2000074ffea),(4,0x40630430330,0x1b646db664b8400201fcd26dabe6c01b99be4cc3bdce030d8009cb4f36),(4,0x640440340140,0x21b76d40021b38000511d06e500091e74980170e1d6c401a2fb5ecb10419bd980210047ed77a34ca730bfc2e),(4,0x460360160060,0x30c002089ec9db6297265d2e6c0014437d335dfc8000c7ebc1cdb0006bbed0c0358fcc9003059ed16da051a33f02),(4,0x301101001660,0x506c02192fe4b00ff5c00f36d1be7303426d8684ed91168fded1d5ff00005cffa907f61b4236d8a),(4,0x111011601401,0xdb005827b258470f800773c29b6d4f06372b30566c040f6c2991ceb0019075a60653800aaf8520f1d8f6a),(4,0x31611411311,0x8706aea5b0131035ead401cd0d83083346c58aaf307ab65d85fe60ce506d5300183ef78e),(4,0x631431331131,0x280380685cdd1016a5feede646c5a1809b9fca9b4662027581c2f408d5be00095389e784683b8143268db2),(4,0x441341141041,0xd8e749800ee2710802102c00156ee14c0df7db6661b62c0bf73be28ae7649e73b4db3044a15798088c0005087aa),(4,0x361161061641,0x104f2b003fa750595983078801ae58fe94600fa3c2e6018e7819b48ad45dacd81727a313702dbc2ec02),(4,0x103003661461,0x218288afc26dfa990c30690b91e3682e0089f7a2d9075b1c00c53f30d21eee00e01720d1286f5106ea0d82),(4,0x13603403303,0x1b0094de000106f81803f4e600941b6e6db78a6d880e5fb4629061dae9728002bcede2506c000584fb2),(4,0x613413313113,0x61803dabec0c213c6000c31d2c4001297e0406ced6bf121bcb30013b388c058d9f62c6e81d0cbe79800106f9a),(4,0x433333133033,0x6d005d0e39c9800069de8f236d0d385b6d0401d8df6cd36a72258002a83a32db54bdb80073273a),(4,0x343143043633,0x184088db180013df9ea02d6c86c90c319811b6dcbd129c30021e3a1c3a36dd30ebec01c26a066c1700ec6),(4,0x163063643443,0x4db65b4bbf9e4192db6da9b6c9b60049e7b936db5461b8301e32f7ee),(4,0x4663463363,0x2fef40045153da9b029f947ece21b31dfcae130461f03cb7efeab233315967ce5cc0a13c00213fc7401047de2),(4,0x604404304104,0x1005f963c0d93b62700030e385c460020d3d1868bf3e4d80f9a9779b00407ee936002e0eff4a0c00149fff6),(4,0x414314114014,0x2c0c00fae178ac11c3e00077d7ba6d82192fcc46013fafe6a022e5ed4f415133094db786c0029f7fb7e),(4,0x334134034614,0x6d09c6257bbad40094760dd81e2fde2906df8848e86dfa980d02e126ce),(4,0x144044634434,0x62282e666ca63ffce9b464f607f412636720c936d928db46306c000959e046c8c9c0873a),(4,0x64644444344,0xd82ebd39ead005abdc91c1c292e47db6002bbef472604e727de2acf0165bad07e18074fc62000d43d82),(4,0x664464364164,0xa001490ef36d8000227fb49b136c1a8601151f68ec030bcc19400741be2306c9816f76a),(4,0x406306106006,0x20610220fb0483609aca879aa04020e248085deec436c15e35bfa4d800ca7ffb40290ef02),(4,0x316116016606,0x200837180d8c529a82800a0c6bc198c6db081c89d7d1800b313c533ab2f3a280082af72),(4,0x136036616416,0x829e029bf29b2cd061a8126c00afe7fb6db6ae2605d820029abdba9b33c1d0d772a),(4,0x46636436336,0x36db349aeb7a01b68991b8a82e70cd80838f8000805dc41a7d80204e6f936d8b6c0b2a8679a),(4,0x646446346146,0x6486db3d1e0f5a63175e000f7798906c10800266ee23602db7619205cb76bf4d852e0d1aa),(4,0x466366166066,0x1e9ba0032399e06c020439136da2176180745a005e81bd94c103d2314b85c0b6c07403eb5b65840a742),(1,0x666,0x61148f6830500f51b3e26)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(3327496,[(4,0x400300100000,0x10c8787c643110400d380733982ff860006ffd80080005337c1d0469e028d74bf0d03688315e5590f61a0a),(4,0x310110010500,0x3680c58c77050378943020b3dde6db002ad7d128346c77c0e9f791b6c19b0091dfd8230010d8bbde),(4,0x130030510410,0x286c001bf7e2d80072d7d221bd5b0055b65e6886d9a402d5cf0a25de80003daf7589b568dd2),(4,0x40530430330,0x8075676fa9026afba110fe8db7236d136d92600e23f421847c257e42ec628c03f9c5f4e),(4,0x540440340140,0x1a4be746c7802e000df3b02cc8a8cd11b043bd80064d7a19b53602b9f0a6db12202fc87835a7b00a7e15e0e),(4,0x450350150050,0x48be81ac980f0b6c77e498000f9f6150def306c96128cee4813ebdbb58d3ef6c136c0664f4885bd804db97d2),(4,0x301101001550,0x21b542fdc7d84277362cdb0445cf5cdb47c21b2c084d600164fcaf20270ed8f6db18d69f12),(4,0x111011501401,0x1b4c3a474609a68ad5d800447dbe910008993d0db64cc3000ee7c5108d83ea1dec2a),(4,0x31511411311,0x1b1fd4dfc29ebd601fe9cc0884358ad3363940186a27f38e97db633dc43742484bbba370b603800e00020a722),(4,0x531431331131,0x18c00013ebfc6dbb4d852c0f983bb14f47c0965ba0a0c4abe6000fb5d84a710ec1dce6c016f5702),(4,0x441341141041,0x601f5b3016db000dfdf8982bce8e89833642cac729b000245ff69b0af7cf62918023dc79a),(4,0x351151051541,0x80004261e4cd8b3e13d09b3eba3ce8c0140fb74109640097016f32c0cffef6b36a0c166702),(4,0x103003551451,0xd82fb6bfdbf365c12076394d84644fed36d826cf58c7281b25bfc01b17506a9b6db046085e7aba18a),(4,0x13503403303,0x1004c197dca0c0260e86906000ccbe1376003a279c89b006a7e526000768f04d80209c1f23013134f6),(4,0x513413313113,0x40223cba8c3fe00065dff490600124fa2c0c9197fc560007fbdb836d800821e08871b00260e893600b8dfd2),(4,0x433333133033,0x40afbfe835027c6f00223bf5014c8635d1800124f320227f7a93604283306ddf11f98b80760d92),(4,0x343143043533,0x2800a20fd81b6006d9bd8ba86de3b6003f67b67302673c0007eb4743025b6db25b232),(4,0x153053543443,0x1860002f4be8c36c9406f800d438936abdbd77a6c81317f360cd8000fa3fce6c032cb9861b66013b9a9c2e),(4,0x4553453353,0x1346ea3f11b669b6db26d9a6c0034b7ba6b29a00e5928f1502b13a87282d56cf64e),(4,0x504404304104,0x6c009a7feccd8051ab0001096606990467001c27084360000b7fed6d833faaaf5399f0dc006631a6a9849544ff0701e179aa),(4,0x414314114014,0x786530ea0c910333c1ec909ffc01d96ea40841ec000608fb4b61f8009a2ef84db1695c8ec49b6ecd9e8baf21d2),(4,0x334134034514,0x13602080004413c5e20159bec0dbf64c008faf7360696993e9480f1ae80058e57dc9efc02f3d18a),(4,0x144044534434,0x1c1da21b6d826c04367a560809ec0a30c008099f050f5d0a85e600014ffc842be0194ec5a),(4,0x54544444344,0x30df9b6db94c2c1f61da83002a8cc21a586d01a309800160fc498037ed418b4048f39b76),(4,0x554454354154,0x509c016707f436000b97d926dc9180a2f30c64c00027ffa36db26c00a85fe4c15ef33faa),(4,0x405305105005,0x201cbfb7c47f8d801f3f000037dfc508786c60cd100445e7fd88002dbfba405fa3dc18a07f0011ff0a),(4,0x315115015505,0x3713d2243a508f5e50d461c68fd886db753626c2264af9b369b00710f62a00cb5982a),(4,0x135035515415,0x36c0d0dcd832000e3bf887b5d04506025427ff596e9c0567fa4db6dd36001a1c7b9247200954d7daa),(4,0x45535435335,0x244925ae62904ad70003caef3365bb1799c46db2367603f436acd80040b7ecc4002e67dea),(4,0x545445345145,0x6410560f1831b01cf9e000e963e13600a5389b049dcdfb345517b6a4cc32c71930032ae56db2),(4,0x455355155055,0x1005b19c00063dd16a6c536dea135d3fb6ed02c0f001107e5b6c000389fb336dda0bab78000145ff3e),(1,0x555,0x300f8160002e7e946d77008efed04a)]),(3670088,[(4,0x907986981980,0x11b13064af72cd81196f7c90113f21f336c0f2f7682120004025eca86000947c1cb27cc1ca),(4,0x87977967917,0x6902360098ffd14d800349bc51276774064db232f0f394da8048222),(4,0x887787687187,0x3100002caf066dfa6da8283884da0c6c0385700068fd42520a8a9a4043366c056f3a31b0001d57a2)]),(3194952,[(4,0x907984981980,0x1b6db408601b05d169840a384082002fee809b174ca6a1ac4125cc03bc3d8a86db06),(4,0x87977947917,0x4b7e8d160c0482f4c4d8f70e3db576cd021b280d365474fd04db78c20010d300022ad39db6d82),(4,0x887787487187,0x2541743684830377e5d2136d90bebdc902cd3062830082354c3a734626dca)]),(3293256,[(4,0x907984981980,0xda404c8f1104500720ab6e50fdbdb7e6c03e1f6e9b618283e41eb820603a0a),(4,0x87977947917,0x1b6369bcdd2d6d300261b0026d5ee4c90c5e7c80047e74f5b6da220001a77c24300678c0015574a6),(4,0x887787487187,0x11d340434fd089b6c000b5de6a0049dec52000bdffc11a26007fee807a6015bff42a)]),(3576392,[(4,0x907985981980,0xc01fad8d7db00346b4671533b030a02450008bb61c46df2094db2404650c6),(4,0x87977957917,0x8db60506db249888c136de9b6c936404800dc1e806),(4,0x887787587187,0x400eab900301726d8068b3ffa24c2599720498012d7281c49eb004afd4059247c90636d95865da0a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(3162696,[(4,0x907984981980,0x30fef86062dbf4db730c3dfabe949827378400a00cb9ef5101bd5d4096d8a),(4,0x87977947917,0x9bb40221d399809095d16a1b6ca78ed7427e61b008f64f76507ccdb74ce191159d11e),(4,0x887787487187,0xd8008e1e246f118000a92f7597375b418cc0b38ec718ecab0022734d4c03dc75032400655e001faff8e)]),(3588680,[(4,0x950940910900,0x1b004c7f6ddb007459605255ad86ecc43c50159fd8c3fb63d13d1536de04356),(4,0x580480180080,0x2005357602db6d58858c03a6f6068240d0536116f3d04606c2ae41d3015b390c36df2),(4,0x941911901880,0x6db086deb36dcac130b494c05a3e439c8003d9fea6581511a580382692e),(4,0x481181081951,0xdb14c1bf681d324b0ba4ec1086d8221b51013f742a21b726dbf6),(4,0x914904881581,0x260907a73b600ba77bb200d7bea14b23330ea1e500886dca2036ab0034ee408c0c00a),(4,0x184084954944,0xc1800907f0b052ebdb24c001b7f8266a516001197447a86d1db789317202cffedb16),(4,0x905884584484,0x3109efa10580001117926c0064ef4010051000112799121a9b03132e84586dea),(4,0x85955945915,0xdb75cb460b8c5ca5a3a2c13a181b6cd4810d276a6049ad3cdb06),(4,0x885585485185,0x344fa0d4d8d141b06f36a009b5660ffae8f5f616325d06a0023684f15b000e87cfcd01fe),(4,0x507407107007,0x1b4aa0f90a275f6028a6eb02b230fbcdf20348d520c5d0d1203af13a152a6d80735d28d80a48740a),(4,0x417117017707,0x280106750e76d9b36605b060018f7d22005f074211882392d2108606182),(4,0x147047717517,0x481b747d6d3d4db614080cc055dd1c6c0ad634073073ad20c23bfb46),(4,0x57747547447,0x46d161375fbe736c88004affc26db02041dfdcb36a09ec00106740a),(4,0x757557457157,0x1859fec007af7f04004d5a7b99052e63a2c81b73686984b5f64e830a3f38736d99b044abf64e),(4,0x577477177077,0x1400eccd084f67605308fae72f408a180024ed25f2050f6d0cd800409e090f77a053c9b8012bbfc2),(1,0x777,0x2aae8e6d9022)]),(3671624,[(4,0x960930910900,0x4124761e29ae3f32d29d36171f5a22c0e46e894502831b611989d069b600b9bed881900f422),(4,0x680380180080,0x286e030ab007c9a1b286003c37a11816bdb406886d8000defcdb038abfb650360600565a3c36da2),(4,0x931911901880,0x364b3601087eb06a6dbd5601a9ee0032d733461b9686de3131f4005b21fead3e6),(4,0x381181081961,0x4836db1109e3ac12326c20a4006f2ca037909e96d1e26c9a868a6dc2),(4,0x913903881681,0x1d56050ba315a844c01034d8b31400cd844beb84046c2f7e60c8d91c768a20de60e),(4,0x183083963933,0x1b602364353e9b1e925703c5e643e1d1b344db3802a87445b7e9b945d8fd000c2320004c2f46),(4,0x906883683383,0xc36cd60f4df210c9c9b66c40ac0315d19b63009724b50b6506ec13746dcd8c10e3dba),(4,0x86966936916,0x86d94c12aee86dd9b6db24d08f6876166db64ccc2c0d18b402b965052),(4,0x886686386186,0x1a0c96db649810b6003fba513944301503dc18222b000b2b582110089fdb11b6ada3e418a),(4,0x607307107007,0x4d8075ab9025827ef78e6da0c214f402140d1436cd36c109003a82b60a5be92e),(4,0x317117017707,0x36c01ae13e59b0200c6d0d363c0f461003602947b02918002a93e0e114c4e88e9c02c6d5c20965c77a4a),(4,0x137037717617,0x21e936a943623a0000231f466d814fc9d04430029abfa881013e644d8a),(4,0x67737637337,0x15cb200ffefb1ae6df2609078400641f039c82a65315800fdb4811b005037cd6d856a6686900059fa82a),(4,0x767667367167,0x12000a1dd6026810b95b40296000220fc3a001de688cdb816bcc5a870c8f9ba74d80031bfed82001569b446),(4,0x677377177077,0x1b6c006c3f0580560d42d302cf1d836d8a423d1cb2316dba640c9e3d8080177bd822),(1,0x777,0x6d849dded0560b587412)]),(3683912,[(4,0x960930910900,0x2604db666d9b6dc2863f5802b58e8258e433a05303071a5a83c4de001463b026),(4,0x680380180080,0x600e8a9e009ab99bc46c0a18b8e0c4f94ce98a62465f7140d66c30edef434ac4e010fda822),(4,0x931911901880,0xdb0cadeb4838305a8f7a15301ad78002d1e92283002d2df34c37a6dbb47815c00fa8fa0a7b0234bd8a),(4,0x381181081961,0x1886220107bba29cdc2b8c6d086dfa335011c5cd89061186b6d01223448d8a),(4,0x913903881681,0x22ff430011197888c000cffd50a06fc400a130fa269b3c206e526dd3b602fd83a80a),(4,0x183083963933,0x6c01dad1e698000e7de4c572f61832567e86137e93600063deea8008e0e0004cfa6b0fc75803a1dcd29db005feb406),(4,0x906883683383,0x1881dfd163ae6439736c2975cba0ac07ebc00121ff6f18000b4ff96d8017468298394ad41cd880357c822),(4,0x86966936916,0x287f80101e86b0bd9e87670a2ec7a39b600b6fecd36808381bc83ac42b5e000837a09281b4bf504313afa0a),(4,0x886686386186,0x3800260d405b01fdeb47e986be686de26db2783e4fa0d118312a643050c605957336),(4,0x607307107007,0xdb273b579e9b0934afa3b36dc9b6f5365a10fa3136cd4db6000c8fd5fb6d8a),(4,0x317117017707,0x1b6deb306051be40ed20683edb84370886db94432481fd825c712f6001fafa1a),(4,0x137037717617,0x621f1e0020874211b7633f2c01fbec90290fc6a0d5143f430801d4db464db06dbf0004ffe86c3edecec33e),(4,0x67737637337,0x2600465de2419e60ca0c04bf3d8186d82cad70c0020dda0536db64db6cc500024bbf8e),(4,0x767667367167,0xa4db624d84fdaf68196d8264fdcb6010d11ecc9bc535660f1bc8096c01a34bd80a),(4,0x677377177077,0x2601f6f20a991025360040fe0db5d37920738e8ba000745de0691721ba628d580162be809b1613e00331fd2),(1,0x777,0x681cde2)]),(3196488,[(4,0x940930910900,0x311b747e4e5fcc53d066bc321e2433410cdcdc19eecb00c43367aeec133650649039aa),(4,0x480380180080,0xc08423ed8506c9576c62c2c2de86a9b0ddcad435037df9005005c6e4288dea),(4,0x931911901880,0x46c8c9ac8d801b55e26c006e3fb6400e6fa14a1273e4931fa3a5b60013ff9a),(4,0x381181081941,0x3601b32f2026db166259b46a2837094109bc361a3c9b8360007bbe4e),(4,0x913903881481,0x4413403654b741a83bb0e8fa3669bb4d8006f7e430813ea31d0c9130426ce50d57406),(4,0x183083943933,0x65d0ba12c81b54c0b84f765043425307b5f50d5b6dbe646f54cb04a),(4,0x904883483383,0x6c05b399e09eef314d25673d91181d2e00407b0edd36cc4001107d99b6f02401fd0065268df2),(4,0x84944934914,0xc012ab4d503ae43248de37002fded0536db70615b47a8326dae31805014e9e46db76e),(4,0x884484384184,0x60815c00407a0a6c005dbf77a6fcdbf4c748da291b5e8212702c6dd84048c427366),(4,0x407307107007,0x506d5d08ccbded59b66d17a38c0029ef3073b6d0d96192e8ecdc078b91d0c9d5700be8dc87a),(4,0x317117017707,0x136e90406153041664c446ccc8fb9b02902f118016ced404c32f3a872),(4,0x137037717417,0xc424e00fefda049b20d90d19982fdda7ad80599b400843436dc26c06011a52d80583fb56),(4,0x47737437337,0x60dbebd0cbc19655a224c0db6cd1188c1b648d22f0810800833d8a),(4,0x747447347147,0x6c821e39a61b0137ba5b9008046106a0a9edc05900ac1b046d800490792464a589d235046),(4,0x477377177077,0x6c01d71d1060ba76000ec3414db7261bd4801a27dfacd068c130300f001003a387c990dc2),(1,0x777,0x4d82c00a37982)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(3294792,[(4,0x940930910900,0x304c78024ed0d70d3cb688e258d00054d7e152618023be829b0f6fd3d0e61b25800f6b43794354cfcfec3c8102a6c336),(4,0x480380180080,0x11b836db1736cf645dfa41183d19800c33d0536007b3d8f36f911401f3fef426d06dca),(4,0x931911901880,0x2376506c203578416cdb03209979b4660378eeb01900a281d3136d401a5e63a0c982),(4,0x381181081941,0x50c000b11ea23649a23d3006f05d05c3e1f6c002b07cd36c0f440fa216c0d1ad4152ef3b001a86d04ac1733486),(4,0x913903881481,0x36d91633d0002d2fd53159b803d668c0db34db7201bb43477a05667000f29a3a41a03eed3b0d6),(4,0x183083943933,0xdb95918a6089bedc81037cc4004d5ed120db94d82057a0e946d92),(4,0x904883483383,0x86daac050fe8b61583c81b1871ffa0d237423000555f26a1b0002bcfca6b99412e),(4,0x84944934914,0xc2d1fb6cd83347a721c33d84982052b11ea1698bd72c002a4b4f64309995fb16c366321eb6dba),(4,0x884484384184,0x3605f437be28300100bed3306cf7660dab801fde900a6d80479e9636f6600024f3cd93a56862aed1e2),(4,0x407307107007,0xa185671983b3099f61b04c00cf19207186e10ae6e6dd6019f5d15266e51f5a3f6),(4,0x317117017707,0x801381840eb46a5e579057200081fd8a0207db0093021dc7442d84e32fa2242174808b031d700084ba21e),(4,0x137037717417,0x101fa3db93603ea3db661be75000151fe2cb27026ad40136d4db6e0d6f5d8478f00d1bb44842),(4,0x47737437337,0x26de2d83899800d8c68ccdb320619e6104260685ea049012e05a6a6db74d1a2),(4,0x747447347147,0x2802cd5f4c28c44353480fe420cab20a0291b12002d9e8366df860db2),(4,0x477377177077,0x1b502b014afa1ca6c00257fc188f0f61d9b00293d876dba48db63037f8c005497412),(1,0x777,0x1b6fc21fa)]),(3065416,[(4,0x400300100000,0x1801039f84836c5cd802149a8116e3e824a1913c83a52983186e4635e01d6300024ed836),(4,0x310110010500,0x246f98003877a1b6dc3941b869800268f83207d0001177b908c930c01a0fb636c39bc004a3a22),(4,0x130030510410,0x13000bf77ebb6c9201700d83310cd31acb6009e4ba2cdbc49800332fed2378e),(4,0x40530430330,0x6db64800032df64db036000d0ffc8672f0095ce429607f86104298a4cf3281d9014759600a),(4,0x540440340140,0x400887902300f7ee41d36000cf3d9086d8d3a3fa158c43cad6d3cb2b9800903c94dc8c0281fc002dd7436),(4,0x450350150050,0x6daa8db34db4de6790848db2f52a5d09236de02a8d351074082600185fba),(4,0x301101001550,0x34001156a00b6c920038017daa8db5062f36c8c1fdc86298343fb6a6c189ba02),(4,0x111011501401,0xda824db7e93a6d90cfba437326841da6804c001669f288004cb799723a003cc69ce),(4,0x31511411311,0x5d474786c00254bec98185e60fcdb500900fada4a921881036283064b35046),(4,0x531431331131,0x6d8c24f6b900628000a7dfcd847ae66db6c13032e68cd94447080936b9ece8e6dba),(4,0x441341141041,0x1330bdaecfd0d125c60c76a560007fb4551800883feb36183166824f59b600917a01b07337d41de),(4,0x351151051541,0x4000c1bdc4667ec6501a0bf700b1f90336db54c36a90138f004c1cd9214a68e96c02253740a),(4,0x103003551451,0x801faf6c9db44c10018257e00389d153663cc3b5ae829c7f306e434312c6c00b1ba842),(4,0x13503403303,0x1063cdb007da46c4310a1cdb0033e6fb3cd804d1ec010b363001d6f46736000681fb186c0032cff8e),(4,0x513413313113,0x192605c9a2130480131ea0dcc10f3a5b36d8014bf7c14655630ec63e600445a8182eac868e),(4,0x433333133033,0xc06fdf204824bec3742004cf1ea08375d802fa730732d3fb9b236464a86522917d2db65e6bb0005aba72),(4,0x343143043533,0x36c00f863ec40077b8fd66207b44741e02eefba129b626db0284edd31a41b4593283a1b2),(4,0x153053543443,0x4c0941f204618206710c02e6fa3b986c900e1be107300f8d36113661854e790d6),(4,0x4553453353,0x136002e4d815b601102e9698157da6ac02afbb40c9b091337081cd8125dd21086e50947992),(4,0x504404304104,0x6c0034ef148f1203aae8820476869b00e4ab90d28a007d4df41b1001ff8d1c8da2),(4,0x414314114014,0x86df1b04e59fb66e6d800469e4a85bc014df5085154e60107cf47adb45a68b603887402),(4,0x334134034514,0x3603306c3c20230aedb1e9b6c5aaeee4354c1583ee59800168fdd36f88dc2),(4,0x144044534434,0x4db60c83798b2aee6d88c02bbf0034a3c12600d92fc1200d13ee9e2888c01c458402b6db2),(4,0x54544444344,0x71ad8602118a0c44b1d0cd3661ccd6f395a8d10d834c8690db80755ab08184381a),(4,0x554454354154,0x283001112f72043bb460d847ce434d8070f741336d41298134210820876d35cdb601ca390003e8fd2),(4,0x405305105005,0x1fdf4c11c477b0151e2f4dd84069b252f67000818f8a4076f1d34a1800ea5ff4c30a08f9013603623ec1a),(4,0x315115015505,0x4cd262af4c128f40262854e00173e1069806b9ec988e5d80b4c7d1eb604fcfc800da781364fd9a),(4,0x135035515415,0xd79d1c20137e1b41e9b78886c08621328299b000b29e2d832c9a23cd8033af42086de2),(4,0x45535435335,0x3000c27be4b6df244e92bf3ed926d894626011a2da0676c01a96f96),(4,0x545445345145,0x36db689b1c5bec7a8f2b9a0ad82607cb436706dd2430123e9a85a6c1f7d5d129000111782),(4,0x455355155055,0x1b001199f530159bc8726d4212130ce8f1c0021c73736dfa4dfa8192d7da2),(1,0x555,0x9b66756a7dc029418001097aa)]),(3575944,[(4,0x950920910900,0xdb52a026491cc4144efb023600927db166d42d80dfb0013868c9c8c022678000b934b373081c6a6d042),(4,0x580280180080,0x1d879000b471f236c0ad70e8a4658fcdb9b0234e6e8c000328bc8db0340bd864d80275f76700a55ee8ee),(4,0x921911901880,0xa2c798de6045a2aa0cf45a6db15b0186a6be936d4c134fefd4d8a80175740a),(4,0x281181081951,0x18059fd401436fd2862b0576d2074c36793972191b10dc172089376b6dd2),(4,0x912902881581,0x23488c07e846d800920f34482040da833600441fc926fdc9f5c501b14db6d5a83014d77bc6),(4,0x182082952922,0x254c87646dd21003be7f68db003303fd99b01c97fac124010007a3d50167d7fef4411ba),(4,0x905882582282,0x30c3d52c86f09b228453c0c9e81591d2231842f7b629a0c0f839bed5987d3cf4db6dba),(4,0x85955925915,0xc01335fc5ec08a57219b124e8db36d80492dbd019b0002a679181aee8e905ad90e8616fa32),(4,0x885585285185,0x6d86b3d1e829c146a23a5a63cfee9c30e930317c860dc8296f03c78f60118e944d82),(4,0x507207107007,0x6c04b0fd0cc03fba82a21b669015e86001305e874c36d75f4746618307cc36dcade05f2679016),(4,0x217117017707,0x1813ff6b032640ee6c002107e889004c36000299f92c4b53f60936f88099bc82a),(4,0x127027717517,0xda1cfa6000792e16db866db87b6da39b7e92afc001e89eee6d80c6abe8c22bd6a0dcbe),(4,0x57727527227,0x1b6702e1368230600c5b84029b6db68b40d83a2076105b36c002e33eeb0c01032f68f13373685064b7a5c872),(4,0x757557257157,0x13231957e006946829418014193fca00fa37903728019e16502936488c017187f44a17842195401a12),(4,0x577277177077,0x8622ecbd3589fb3000ff610224039bc00665b0490c0ef6700020cc20544404e0e3282cd805efe94cdb28c25cc086c0c69f0002c9e806),(1,0x777,0xc7ac024965012c2d3f212)]),(3678344,[(4,0x960920910900,0x1fef50517fb0e60b5919a63cf7cc18f98e8d940af1aed240e004553eae1800067f79a308ff2bd4182),(4,0x680280180080,0x22916723c400010b3e936dc3060018a97f3886000bf7d521b3736001e87d4c21fe6dd2),(4,0x921911901880,0x18690f6e60170fa5a981c6bdbacb04336063ff000ac8e8f306feec09513eb6ed26c5e),(4,0x281181081961,0xdb31c4e68e3c5e8dca219978380283670ac3a020eb17edb01fe6c17b9f40c453dd0a028617b14b2822),(4,0x912902881681,0xc09535036db35902da32580436c6db000ecb7b3236f1436c00addbeea41b02d6b9b04b300c017f5a2a),(4,0x182082962922,0x18b7e7a29611fef800492bf688d80001faf16f03013d79062cc02728fb64d1c19d113701b67aca0150c01c585a1a),(4,0x906882682282,0x1034a4ef5b62f230012a4fc546c007254fa4c1379f00059a69461b688b99e6d0db6d82),(4,0x86966926916,0x1415010dbf4db6d8800241faa6d8002c9ff29210e506c0004a3fc3b6dba),(4,0x886686286186,0x6dc9b620c171a2a81b4781380003d4f93936d4398398372cd82e8d74810db76),(4,0x607207107007,0x360078f6c49b2033606dcf800126b4658492d0000c60f6480120fdf1941d36d8b3000a0f7da),(4,0x217117017707,0xdbfa1ba1577001358ff1171b4005c6fac0061050f0006fdeeb91616e414c100eba3c0008dba1a40009ffc4c155cd418a),(4,0x127027717617,0x6db7612b380018e7f136c02f8dffc2836db966db001274fb8301b001a2bf14500396f0808d804a33de2),(4,0x67727627227,0x227e8001337e11542f9b31190013bd18b20000185ff26c00b274d31592e0037cfd03a9891ffe80e86a013bf0e856),(4,0x767667267167,0xd968cee40507b7790d511a1870e3c00153fd51442ec3b3600c2ffb84100923efd80f3f61b56),(4,0x677277177077,0x2868f200163faf0201c87761d8d3878015c5a031001436f50048db11182480a68491c8022eb73a088089fdda),(1,0x777,0x2cd346fc40565a306)]),(3162248,[(4,0x940920910900,0xe8061de0146b800081f89db404d75347433ef0000e8bf8845340532481230000d434c6c097bf444db7cdb0f3e675066),(4,0x480280180080,0x6c0631ffb97979c39b3628001f08f05b38749b85e4613c474e10476984d338007fde558b1575096),(4,0x921911901880,0x36c11b9f740a436db241f8e84340a6c3f204c8d8001067e2db1addaf611a8002225e4cdb05db8df432),(4,0x281181081941,0xdb6c054ae0155e43564d9186c6f002a9dd8a03fcd81e37bb4da07cc2f4062d8746edb74e),(4,0x912902881481,0x802f087c054abd8b8a00000acbd1e1c81c82a6db0140d941b5404dbbda2),(4,0x182082942922,0x436c01832fec6d9a9b6260ccfb4a4cc3a7ec00041bee26ae01bf8fb779901ca3b800277794c520bd070e),(4,0x904882482282,0x213d1d855ee6ea1bbfe425608ce806889b01a4da3e4ed4434db336da2),(4,0x84944924914,0xca0c1836c992b5b004469e4056d93217b779d88001b3d7c59942eefb6a6dc2),(4,0x884484284184,0x6c814d3c610da08004eb3fec43e3a0c5c8eb0333240840089f8fba),(4,0x407207107007,0xc1fe1a8106050949d31a036098962795b06c7cfba57011a360044fd104d800163fca),(4,0x217117017707,0xdb50d0099e5d02900255712bfb815cf70d680b5e6f6090026a6f782dc810db0c0801b31a6a),(4,0x127027717417,0xa06c44141be43ecfb60b04fa3dbc4db6272c42e824fda83007f2ff54202294cfde3f30283cfb16),(4,0x47727427227,0x20a06ec0004b1a53400a97a62622d2b0018b568660b93c00542d09a7307870cbb0d8c89b684e75bd001c4cf988d92),(4,0x747447247147,0x604c2c002d3e8c341d4600278f44261e76a08234510567361c83a46d99828df5046),(4,0x477277177077,0x58360f711f6e6dbc62360c281eb30aa768f8800564fd96a0b9aa6001d09a321827a),(1,0x777,0x181a178001475ea6c01c799d2006)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List ExplicitEntry := [(3588232,[(4,0x400200100000,0x303b5960005bae90a0329e66cdb62b61c29c00b2dd0ecd949957281d6db44c183b791908cb4cabb436),(4,0x210110010500,0x42c3c21ba4282846801343be98cc1bd1c0042964326830006f2fd646980021801b017c2),(4,0x120020510410,0x9807dbefc400135afb26c0338873ada030989941ccc243b46d12605900022e5ec51567ed800ae27dc4363ac7ba6a),(4,0x40520420220,0x1b502b840c4cea08981dd7cd92d60737e8436180149e969180071fedc8d9510b7412),(4,0x540440240140,0x40c8cf003aa9a22405173fb8460c2b18bb9464574dc98291b414c11acd108c1077d80010a7436),(4,0x450250150050,0xa49809a9cc08641fc2054436e8c164fd87ed400341c00169f61c100378d6066c1137db3301a7780088afa2),(4,0x201101001550,0x6443c001b8fc911e210c07a6ddea0ce400af3a029b606c00a147b39ac1808d92),(4,0x111011501401,0x7400482f08252527cd53a00269860004457336641cd1150c005abf37b6cfeaee4d259b64a600022b782),(4,0x21511411211,0x30da191367306c124000b99d0480187fb769b6003cbfe0a801f19fbe6081b0004d5fa4073f79006),(4,0x521421221121,0xdb261b01d35a3232773220de86cc100188f801757fe4da2067c80a60260e0020001fdfb17e),(4,0x441241141041,0x3b5f80743d09b027dfb7ab0b5be00f965e836218005fbe699602360047fcc12880fa1926dca),(4,0x251151051541,0x1378db2402896bedb64681b6d19b0f91eca0750042460026274365113dfa0080b107a12),(4,0x102002551451,0x6dd9a0c2837344d82ea86000275d016e936db6302aa6901261831d1a3a008d8a),(4,0x12502402202,0x2fff01817000469d1050014f09f57ca0000253fe140015fabe936619906dd261140b80012e3a0c9078e),(4,0x512412212112,0xdbe100078bffba83fad750430929c00b15cd19180581fc3008a6ad0000943fecd91cdb002057d9a),(4,0x422222122022,0x36c2b2a6b6016587ee100b10dc95f3422360007a6fa4c33de7800202decedb00021ffa533046dea),(4,0x242142042522,0x1b6d9adb01a3e5e8e461aa002a3787096092d32b1696e6348a0fcdc474c8769b67f966000fd7606621f2),(4,0x152052542442,0xd8001655e48302f4bcde164fde8231a71731646db442cad000346bc5408b6f43336ce4b4e9a6a),(4,0x4552452252,0x30088eba41b010a39014cc0ba10bb072a0a00b0ab5c0002b0780100002501f2f368499685b06212815a02),(4,0x504404204104,0x6db24c05b0f80008134f6a13836d9ba4184f28f000199682415dfa81231fa2336004b7e00b65d14506c025fb5026),(4,0x414214114014,0x4600343f88b0321800b567fee63347dbd236ec8c901830031d5e88bbde60e860009f8fe2),(4,0x224124024514,0xa141ac30efe0002b3fd26c014e1fc90008a3f653600027ffe3605234d834d84afe100adb56),(4,0x144044524424,0x18301c4f80029abfcca0285bf9837aedb6d8a503966c0ae5cc206300a2b63127a61b6d82),(4,0x54544444244,0x6dca465e600032df942000fa3ef0db656b94e9098232a708296d93d36c002eebd19f9b0007d6f61800356d7c2),(4,0x554454254154,0x1406037cecc3b47e002117d09364ecddc2d80204b0006f1b08cdb231b97404900004b2fdd4c08b57a79804cfa1a),(4,0x405205105005,0x4dc1804defbf48a084af2c390db7ce601d3f8002f9384801e2fbd7086dab9b00d18fb7ce),(4,0x215115015505,0x9e33008c1c5039db6e5e6cab0811a13304810539408f046c3c79b785010e7fa1a),(4,0x125025515415,0x1306fc273a846dfb306869d2200089fd5e10d8010000647eaa219cc01104d188db66),(4,0x45525425225,0x183c1fe408d418637dae6786a7d405460049abe291a0de5f301067300019eff1e6db6d92d85d0b99e),(4,0x545445245145,0xd816e05840e6c2011b281124004d6f686c0626e86b6c000245fc36db09da7a6606fb60085fa0b0fef80081fd92),(4,0x455255155055,0x286c010d0d356db6c888b3176003497e45b033f36000709e9ee281800591ffc26d8bc4637b284e904126cc00b9982062),(1,0x555,0x1b06af790736d8a)]),(3703432,[(4,0x960920910900,0x23052e9c000ec3d4b6d8a5f765d31cc73e5d024c03d617d140172e9042a24138375a0210dc2c0471f000544741a),(4,0x680280180080,0xd880863a91b0210d925002dcb8016573279b06386da0e7edb6dea9b1a96ff439d082b8f80004cdf86),(4,0x921911901880,0xc9d98402526d803d6660f14d855cacc20220dfc800121dea8792e0037afec8db30acd804688cf936db66),(4,0x281181081961,0xb655124708256dea99d1fda536237d7303807f9b7e654ddec050e7da3646d83367dbd84a),(4,0x912902881681,0x3601e39690626c03183d7c26999b605e1f64c906a0160e476308db2463f40010d21f839006485c81a),(4,0x182082962922,0x2606e07b996c004e47cb9b604e9665009b6f53600c9257c1303602db30008f5a33446d88c37b2a3301ec52),(4,0x906882682282,0x61ccae006cafc8719011d2f302dc4dc2a056cc2078cdb029f69d186c0fca1e7ea46ecdc28cbb86032),(4,0x86966926916,0xc36c480aff4634c4c0cf6e9308ea35017cdb05b60031d7bd118e75074a1b04dcd740a),(4,0x886686286186,0x2308ce779831503c1bba22c6f5780002a67dbad62fa182300fae6c0943a027f283a3234fbd411d0193196002),(4,0x607207107007,0x60cf5f800f8dd156dba5058de6e152be002b07f336de910689e4e82cbe761d3a0ff9c00b939ba),(4,0x217117017707,0x6d8003486f05b00b7175841a880002457dc46e980547fb26507f006dbc00045ed2136c00d5c3dd0a0d92),(4,0x127027717617,0x8092770764c0e77bb4561000129bcd8b3edac04cd893c0ed001a0f005d0e7f466db0a000d3bd92),(4,0x67727627227,0xdbf280086a9f669305b0359531eef0800051cf55b700930f6a088909040bed014020b6),(4,0x767667267167,0xc160fe001170f3186cb22bb90c1981231efdd1814b5ee884ca00ed91b629b000201fc843600192782),(4,0x677277177077,0x20325733134746000717f8483959d35106e8dd303ac79d36db444600008ffd12e5d1c2),(1,0x777,0x3008fdb435b0edea1a832)]),(3572360,[(4,0x950920910900,0xdb64e284e5037e9b0001a87b084991d9001dab0001493434b000397dea65387d0d82),(4,0x580280180080,0x311fb6d00353639071f414c2f39c00b11b89a040893de3a806cc686d402c334000417bf6f11b1204897a802),(4,0x921911901880,0x640150b01c9f20093009f50fe8404b06c530a06e8db04907b0001527f94fa0125431a4a),(4,0x281181081951,0xd800a73f70923a354c402b800c23440fbbed82db7e90602507c0004a9a80a485300aa308153000165792),(4,0x912902881581,0x804266600032ce9a6c03347ed59b112f37d0598093d7b14cd0a78967366e8db27265446e6c424004f9bf76),(4,0x182082952922,0x141b1c6d903a48409a026d027172690b018378002fa74126d8003b6fa30173f430506edfe788001ed7ea),(4,0x905882582282,0x6dba10022b368688d5db0098fe505261086c005a3e8f1000c38fd9201c9e8da900cf18601a),(4,0x85955925915,0x807a1f000f73f92436d80d5a0bd58f6ec040af36640ab71a4a8c170e86c05c9cc2b005ec3d48013a860008f5b048a06db06),(4,0x885585285185,0x36d01d6b61b021ff6e53b03f481cdc9911cd803618fb36db068a20fc00bc28f7621b004a3fbe501fe),(4,0x507207107007,0x6dc380193b902244fe4b0010e3b4c47d0c0833cfd9ecf200047e7c536d1b74d68e6d402aa8fca05500939c00118f3bb60069efb26),(4,0x217117017707,0x4d80bc5dc8fb3316f983148d8475d5b416201c43c002987f26c51d66ea0084111e000a65f7460025576f82db00128fb2),(4,0x127027717517,0x6c00af75fcdb65e41ecd800cfd5f32c1f0246f46493600033cf8623766c30cfc072f9f788800e97d82),(4,0x57727527227,0x136d1b33ec860003227a22fde60fd027db9b260257fc00024ef2360faa7d8a9b4c3c2fb0136d8035fefb16),(4,0x757557257157,0x31172761b1b6fd183350db6d5399c5fe51d8f1438e8000a23d9203f20444d779b086e80a2973fa32),(4,0x577277177077,0x1b00b0cff4311b5c007e3083536c01a407889638002eaffc26dbf20c4b60032dc864a02757f62db6004586fe6),(1,0x777,0x3c3978f9fb90b6e0d82)]),(3674760,[(4,0x960920910900,0x460190743b3000c2feea6c00376fea6c0b58f692a06b9e004817ccd801306869907ab003d2da526c024316fa2),(4,0x680280180080,0x1300072bf32830b903a872500016cfe46d891bb5a1a6c0d17c0031fbb075b0015e3fcc07f985af643f641b0096b47b36),(4,0x921911901880,0x1b6e16db001a4adfaca745b416369f00bcb90fd3601f04f6cc443ed839374daa),(4,0x281181081961,0x695e000426be8218b6e67cd8466c318fdc1b0859a85224813daf6bd3c393e60010e7e09b01d83e00017ef40b302719fa2a),(4,0x912902881681,0x2626dfa6d0169283b084600392f3066d81070ba0a8c0491e649810a7001dce90236ee),(4,0x182082962922,0x67fcde1b04124f6c1a6003827cdc82300005f3e8c20066080f45b34d67001cf9c8026dc9378e),(4,0x906882682282,0x46ccc800040fbed36db1b600366f70b0a1721d392074374920017cb80011275be10ede),(4,0x86966926916,0x5036404619e5e6cd36802998fa18800576d82508dbf99141b600035cfe543762ba5e0030c7f2),(4,0x886686286186,0x9f5d0002412bd4689d1f2db6fd46502480004d27f920d80037a3d924088c67be7406),(4,0x607207107007,0x133f105e8f5816afc001787d121187fcd8db6ae80324f0000b23e874344026b416383215df902d9f973a6),(4,0x217117017707,0x60086d3f410db0056b1e8e6db648cdc03edd1a3ce046c8d189807f87ef930496da524180184bd92),(4,0x127027717617,0x1402c568e610ce6cbe501b098fdb10aea0e1050cc0d8008b9f7a34c12dc1c810800931ff2c9b60905f5c700145bff86),(4,0x67727627227,0x8c94304fc9e94c88b8005fbcc00c15f968f536cd369011df21c398bb8300586db16a32842),(4,0x767667267167,0x306003275ec9030398b8db0e8124f36a982ddb991b6d930807d1b811f2),(4,0x677277177077,0x424e8000959ec4c1d2ea14900175de46c000d07c1a6005003fd9a708c363c5b58d60d5194f757d82),(1,0x777,0x2767b74c01d09d802)]),(3687048,[(4,0x400200100000,0xa01031c00e0cc901d9b0152fc0008dba80a6d05d273d3ce40587a3474d846a0c002a7e8e620f37e9600007e381a01fe506c15a34d89384ad6da62),(4,0x210110010600,0x10285778cc3827e84f36c9300aceb000149fdce03fd33dab9f7023600671fb4542d8648dbe6),(4,0x120020610410,0x284c80068b67d0c017d3dfd80ff50c0091e7923fbd202ae5da029b6a9acc715d8166c0eab3a3a585b6721c2),(4,0x40620420220,0x98064f7d99105cc0fae8e88e2c7e60db68c8d8186c0002e279280035cfc1919f00072d78a),(4,0x640440240140,0x120cddcfc20e173f354db6e6db148c7f36ec1180bcdd2044a1bac0145f8013667fcd01fe),(4,0x460260160060,0x900851c00ed5b04edbc4d936546106941941d363ae5a721ad101fe4d1b60295b6100a),(4,0x201101001660,0x6c8046b00085234c2635cdb669b0176e001fee8011b62e61bffdb40cf3f40074d0694a6003f33cc306ce5c69ec72),(4,0x111011601401,0x406bbee830601fdfd7ab240058393e4b6d826cb0a2d1d143001e87d53602bef9818d929ca3a3a),(4,0x21611411211,0x604cb650111b6000918fa4c09a06943119a378c5abf3536001586ff136c35687ce409611a6f9a2),(4,0x621421221121,0x302f363602058d2540b256c00026ad092836fd3074ffb6821b6c9202ee7ed5b6436),(4,0x441241141041,0x69c28db3502a1780050bf9998b502983c0000a2bec216643d72307dcbe000159fc190360002b97da),(4,0x261161061641,0xdb64230e8c7b7304a10d80049d3fc9b949b6646ec0044a3ec088d627818f9a3a1a),(4,0x102002661461,0x6c2cb3ec006acbf66db547079a000240f2113fa1b2200a509e9024580d9005c5ef67400971a12),(4,0x12602402202,0xc1c90e8c4c1430bd82a4bc3c014f4f200200ead7dba5060061b473390db5e2e17d06c81c3dfdba41a3fe00803bbe9e),(4,0x612412212112,0xdb606d801543a3a6c08281a80adb06f83f408cc1b554fb86c8f5c2c57000420f833665f000f67e0e),(4,0x422222122022,0x3601a4b3d99b2226c819587c1c26db72f28600101fb748300e27a3348014758004a9a1333cde8d92),(4,0x242142042622,0x6238cdaea066db4032adc4f22017342f635e6dd2300093ff7c1301e84b5094db7a462011da822),(4,0x162062642442,0x9189dcec500193de50726c0251e77941b04db6ed6c90325f5d80ba63b81d6db00564744a),(4,0x4662462262,0x6c01020bc1436009299ec19b0006453d1608e0e61ae50009fce893604f8b0005adcc0ac8189b8010e30000d078d6d800643bc1e),(4,0x604404204104,0x6d04b01bf9e9040ef9d2205257e50213000e6fd9388696f538001b9b6810a0026a0fc5361aadac000266d41083321b1f4a73ec32),(4,0x414214114014,0x84000dc9f861b6e99a1c408686828327376605ddf8001a64f85023df48318b81eb011b815a29740a),(4,0x224124024614,0x1746b0000234f706c01e87501730d5c60810552b8023d7616886000e5de2371ea0016607d027323236c27da7e816),(4,0x144044624424,0x200554d82304187d9a66cdcda2c8cedd38db0ace80d800a75e04a01eeace8d4c0ae9bd04600d2ded8a),(4,0x64644444244,0x9b03601b5eea00a86c00124f896001193d1d157f900087b3ed8c577b00493742618a7a36323a),(4,0x664464264164,0x2dfc0b27614db66c570bc003fa7d8d8895ded07ab006e6d852e36c30002343d1cb3c58408b600232078a),(4,0x406206106006,0x18147bdd9d08dcbfa2d3025f4f62db62e80e3a2230607e79cd8d800864f05202558d1c87cfb0dfa),(4,0x216116016606,0x3385de00507f46aa1b06557d06c800929f45836d93183000b57e020c187d6d2c2005b0617c00c5fb0a3a0c2493992),(4,0x126026616416,0x36d14366506e0043d0c2075b283536db164db26da03c933d200749b2c868fe9a852),(4,0x46626426226,0x6d800affdf046ee800ff0f7891802ece2f7360036e7cda13d43000a94d0d0410152badb03d936dc8c7ac048c643d6),(4,0x646446246146,0x99080023ff044360033ebe230d80012c792db600016bbf9db607486da426f04050da5180fa7e80002cff16),(4,0x466266166066,0x98037a9f726c1046399a602d9e3360510a4d41dd300aef7b766c862368adb436193680332f47b2275d1d2),(1,0x666,0x36d99180cb27b60e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
abbrev c10g10 : List ExplicitEntry := [(3228296,[(4,0x940920910900,0x1196b04b74088600443941a910e8c1485d2e8650c2d1b34db52edb84d881b6eb6b060432a2e876),(4,0x480280180080,0xb078ed68ab6017a0cd01982000f3b000eabe835360e24f7a31106269c00747d0cc301394e000236ec1a6dba0410e56d42cda2),(4,0x921911901880,0x10c8b9f600271bd404081926157f74726a000355782980a087422d81c2ae8c18f53a40db548db2),(4,0x281181081941,0x860001b67a35adcf11c180006eaf368ccde6c9d830be0001357e3e4505c2034d845ea60004afe8349f0600e52d836),(4,0x912902881481,0x25198048a6c52d06e9b21193a3c3005c29f09b6db2415a3fb04403c034646c006cfefca),(4,0x182082942922,0x1b665086736a9b002a9cfc501fe6c1ea1edd102107334db0032f3ec51c64000bf7ed104720004ecf3080244eb446),(4,0x904882482282,0x36d8001183fc6c0a9e6a7838c47983e0ddb84f3f5bb9bbc549e40001a7bcca0103238339b136d92),(4,0x84944924914,0x140029bacff9b603167470936e8db72cc6113d02a1b44cd68a9006fff6c146d92),(4,0x884484284184,0xd806065ed8c5427004607462a1b000e27e6a836814ed690cdb01169eddd838d598327e340d0c01447b76),(4,0x407207107007,0x780b258e8835c260058cf40a651f3f64b283a686c9e62a300f3b081936e93d1e01a1684e),(4,0x217117017707,0x6d039ce83f4b740da2480009fff9300654f4864db3309de2a24e002ddc7ddd8e12f000164fe2),(4,0x127027717417,0x26c1b600c7577c98c3000191f8960da26db19a42d43cc547e00c418000b89a3248000a9bfa6c8c8bc00631ffa),(4,0x47727427227,0x506dc1b6d91000047d7e1b6d536d89b6db54a00a2300509a84903f3600449ffa),(4,0x747447247147,0x8001237f89b66b6c00bcf6196400084f1f0860028bcfdb908050c9ea14900a85eda080019c0fb2),(4,0x477277177077,0xf24d868db729b6d893600014f7e52e70f3066db019ae7639b6c001e9be4400c4b7ba6),(1,0x777,0x36012bf6312183462d846)]),(3326600,[(4,0x400200100000,0x4e4bdc00019dbe8401fdf37a981e813df994b8b000fc6281e9b6d834d86f2fbe8291b6060ca7dca),(4,0x210110010500,0x601766f7ab6c908000893c426af80003cef748018ef904312037ac53434824a2f425a),(4,0x120020510410,0xdb0001511f020822429a34a4dd3cd800f936ff66dbd7882102df780005b3a1a6db44f4d80935d802),(4,0x40520420220,0x36dbd73060028df20666c0012f7c0ae6ca06cde21d9400369f0001913487194be8e8c0daac004d3f43a),(4,0x540440240140,0xab078011c34b324e279ab360109238d6c1c1abdcb38a1f3590c5236a991041d819b000332f56),(4,0x450250150050,0x10c10610032e7905a6d81b6db74800302fba20015778aa1d9b000599e2e),(4,0x201101001550,0x202e03e6810687741be80660fb380115720810d929b6dc0a001f26000fd6105a1cf990f136072e33b036),(4,0x111011501401,0x1b624d953e1e6d8a463dd0b095b0ce7a1ed920049ad408dbc4300155dbfd1444086),(4,0x21511411211,0x10016eeaff240005d07922378b6dea0ec3db04eaa56826c0035cf4481d874368460085cf402),(4,0x521421221121,0x1b0aca6d8140f8ffb0cf417cb3a12c01dcfb14db023001e397d21203736dc2),(4,0x441241141041,0x10d47a7c00adffd10c0261bfe2213c4c1cc02f57e908800461e4209b366d81216eb0588d3506de2),(4,0x251151051541,0x10001a0f89b0024f2f74c40e73924cb34776112042bfec2881498df0000e59e08c30031657b15300308c3f6e),(4,0x102002551451,0x36cd883600d80ecdde8f5241800a832f436c0005ddfc26066d7da101c90fb56405fb900009627dcd87b907d6e),(4,0x12502402202,0x50c0be93a811b02f8337f2c67b74315b000dfdf29b643f2e1d3546e5e6da3e4022b68db26),(4,0x512412212112,0x36eca1cd8811469e8b4db6d14728d2cdba4cb65cb95c86b88b22c05aeeb73787654e481c48af30cc66d9a0a),(4,0x422222122022,0x11d3e53ad0804ff189a13232729bda6920db223000b537888dbc44002162fec0ff68006d77df2),(4,0x242142042522,0xa07b2320000768f67e62840014347ea859d8e000ddbcc9910e8c00122f8990001ea7f52001553c0d80451e8ee),(4,0x152052542442,0x46c1c3d78e8a168f8002903e49b6f96a3d440666ccf90a0860040af54d97fa85c80201cfb618a),(4,0x4552452252,0x16187545b0001d3745494c69e9807edee1f3005fd744b2c0002cffb066dcb26d811801353dda),(4,0x504404204104,0x21b00ed8bd46d800c6e3d83981087ced88c7a18336f5e40a06e9b04e60c0009a39852d800959f56),(4,0x414214114014,0x1834ff90c9b60b37b00053fd314121da31365056c43f7c003b9f25b6399ec1f404c248e00a53a016d81a3f3a52),(4,0x224124024514,0x7fb4005f6bfea6dd325dcf001f9da81931bdf7fa2336c000cb3fa38bf36acdb214434012fbc3f8e),(4,0x144044524424,0x6dd240030d7a80a6da04360055791014c8c86477c80c2010785f74879bb00356e8e5403bebda82a),(4,0x54544444244,0x157bd06a901314d1e259b7980021f1ec6db85302b7731f6db62042dd41822010ee67e860c021e58000d21a2a),(4,0x554454254154,0xd964ca5c2d4f6fb5fe6db8849d000817deed312021b6520fcb4b4c041cf9893103a32273446),(4,0x405205105005,0x89a0f801955f5a91afceb08118be1a0040bf000233799c00213fb4db75b00615330ff01fe8a81b0830d8008c2fda),(4,0x215115015505,0x184fafc0d89787b64e6c01f095fd4c1186d8001884ec701fe4c0595d8400f99b3f004fa9f0905261ec18db6dba),(4,0x125025515415,0x10c054e55f24cdaf6000dd5b7e480ff36d81b7b031faf8412a02a8e784003573f536ddb300fd9a0a),(4,0x45525425225,0x122e03fda3220006923c922827b47c6c9e74b00026b6a1281036dc2c11c30027ed396db0595386a12d81727c832),(4,0x545445245145,0xc1b00317df6cc3000a73d4019b01fecbd8980c5bafd9323771447432530575185e0e5066a863edd01fe),(4,0x455255155055,0x2608b50b60540530f0004c1a42a1b631c349a3182f3ed07250d89813368f4c07fa86c0a6bbd02740c00169f92),(1,0x555,0x4001dc13ccdb6ae)]),(3671176,[(4,0x960920910900,0x18844780043fa8326e16135bdb64b6d852771e106b986ead41dac61cf440cbafc002da1d00600e13db2),(4,0x680280180080,0xd2461031236000d02fc64fae41120c004d5bdb9666180400263f629639810e7a3050c8806b0008e5389e),(4,0x921911901880,0x1837960042fd418a2000511dfa2189da36174be6c911b19eba7c0d1b60e46d88d176ad09602dc7a306),(4,0x281181081961,0xd885888071ceb7010600ec7b983109800517a39003df52f26200f66bdaa405447d0136c000879f534c1c12d6d6e1072),(4,0x912902881681,0x36001159ec0cb22da81a6d822917da859b600f421e29b0282209e291818c9da023018ff3000579c2040acbc8000b1bedc2),(4,0x182082962922,0x300595800222d11876de001c5ff93106ac4e001766e862418004c2fa7412b30078da7bcf03d07f5004d8d9fcf36141ca),(4,0x906882682282,0x136a6cdea18cd8bb59cd84166c875e70000ce3fce6c8dd6014c3dba41dfbe8c5a6dea),(4,0x86966926916,0x63046aa0e7ec3d22801889fa0077ce8014de5f8a6c8db136d9b36c002fe7cd0defdb26),(4,0x886686286186,0x60c00126be9ec119e6a029b6db8c1b4c8ce874026095fc20b3100ff36891b18e0567a428583a),(4,0x607207107007,0x1b119c76246302a91dd1990000fcef71830601c7a5a413d1828dd85d26dabcdb002a89fac43f601085800062ba7a),(4,0x217117017707,0x337c7e8a151700859a72c3607d0c9d363e726bb049b033947b230280dec523c19ca9e232c01f983e),(4,0x127027717617,0x50361ad86e6caf1dcd42d15f7d0d89b0fbbf47a506c1817ebc004b6de49812c6a80a201b7e107a),(4,0x67727627227,0x1012fa7be4901800d34fc4213d1000005d1ec46d211b1f4754809780600051ae8a332d0000a23cd4040adc313be3e0438fbf56),(4,0x767667267167,0x6c1533a180a0d8adb0adf71b0ab6db2230cc4945a3389e7600a85d212800165bf1236ae),(4,0x677277177077,0x1300f47c6d85f9fa1b33009bbe5023a1812b568e9b1012d2427433300b7bc000985a822618000d58f136230cdf4d6),(1,0x777,0x200a0d6d0c680db36)]),(3581064,[(4,0x950920910900,0x36c000e27e4a00efcc0041ce808901b24b4ef5016374590de2626e3780008bbe190c60c9713e356e00c9d985a9b66),(4,0x580280180080,0x21b68a40d400003ecfe2616fdf9bb72149266d0150db6e4d88f2af70848009d9d0e7315f81b3a12),(4,0x921911901880,0xd868f81c84ac0c5fed9282ba942e976db62a86d130002017b64db4c19967504581f6ff412),(4,0x281181081951,0x6d850299ec0b6195c60016aec138f36e860009ddfa6800308c0001fdf765000cde781b004d5fb04db03fb0dbe0d86b5e00623a316),(4,0x912902881581,0x1b6000c5ff8db606d337a088a234000d37bfad418024cbe8981a57f6011a768c0160de79b360a901ef74bc3e80004fafba),(4,0x182082952922,0x3f00e649956a00123fe8662cc4c016e5a848a0018aa27f5327a500032b8f94a0445e077b0631198033ee503a),(4,0x905882582282,0xc30001527d160b647c000179fcd2436cc000120fd13602a1d8001a57a1d236a36ccc1b34907098007b5d872),(4,0x85955925915,0x6c19b5800a57a126d99b179aec000c7bb08236dbf4c08909ed4c044df66980165ba10db16),(4,0x885585285185,0x9b523206ec19c6c426d8ac587bc862610a88390003cc7c33600389fe236dc2),(4,0x507207107007,0x4c7a2170007a5b46636ee6004c1f681536c0304c37dbf603e0dc0005dbd01283628b66d04db093e1600026b6c333086b1f669b00017cbf6e),(4,0x217117017707,0x6d39b5e6af0655b9b5436cf0143af64e21f220e7a04281c3a862699a),(4,0x127027717517,0xd8007797f5ec06ef3800061fa528530b6002635b1862af5e00534f4b4d82673d08b5ae62c8c40b41c000470d0560244dc2086),(4,0x57727527227,0x1815fc17b65b06dd8f7b366c01ab9800058fa1360445cc1c8cbce10917a1be6e844a63001f426d0588008efa872),(4,0x757557257157,0x60455e002c93e2a04369983728c1b76d0c15ba2a86d1f502376038388dd02d223550c33cab007e1ecde),(4,0x577277177077,0x49c03f2a3400025ef53004cfa4a61608f47a28052881f6ae60a7bec002bb97d1b1061c2046359346fd0d340f00017eff2),(1,0x777,0x1b4cd1fc8666c185abdaa)]),(3196040,[(4,0x940920910900,0x231ec0072f300057f342591b629b0009c3dc9a317ceb4ba3536d8ba06c0009f17b325c73001936fa26dba),(4,0x480280180080,0x8deb60c05174fe0e6c1da160017c9e86802aa6000c5746a980605300019d7472300841a7f536d8a6db2),(4,0x921911901880,0xda1fa5c003901a63e276db0f1310fc906e930e10fb9eb660975ba0b98db639062ae07e41be6),(4,0x281181081941,0x1b6c86fee6c1f0221d2df981ab26c326dbb7e60b5de002327fe613ef9ca1c9f802927bf4455ea03e8a0a6d012),(4,0x912902881481,0x40fce6d003750fb1ce50eeda3f5b708b3301fed14db54c3f48f4096db66),(4,0x182082942922,0x32573e004d4d60848086d18005abd15040c08efc3fb2600509a7220c000061ff84009cd69cc90e60e43c803b606e758002a4b50b6),(4,0x904882482282,0x3041246c14025761282e8f002a06000216d60936214d3a324c3261b0127cb00007eb4a5402aee86d9401babc0038407b2),(4,0x84944924914,0x2200ebb9d0510c3c542e40d2832014f2b0c201360127fde698623f8040d17a3d80abc68484003129f836c4e9106c1a),(4,0x884484284184,0x18477ff20341786e0038ab50a481e89a3749474600a00ed02a9c02d78db1e6050bd0fdc2002f7dee9c0156ba0a),(4,0x407207107007,0xa1b0bfc5da39b15476ba1a6d2bc8db243068d975cd34230d80656f33d414bf700489bd00b6705cb000779a42),(4,0x217117017707,0x1b0305934d58e53610026c24e0aa69010d8bcdb0003c37d3b600114bf911b23690a6),(4,0x127027717417,0x26d80069ef65b636208b6259b300270c1b1462c014de331fb000e7e746500106ea049076730054af73a0515c82a),(4,0x47727427227,0x6bbcd924606d2cb4248db6c4082cb001079a2a4036d70013bb8c14b015f17200c8c00451fba2c0d44a),(4,0x747447247147,0x1b0277c97ccdb141d9ac209446edb6c9cc5d41914180509ec536db54ca761b2),(4,0x477277177077,0x6080add1420086e9ee9304d4da0220c1c330a36702981561b4b66d8507fb94088b3f9a2),(1,0x777,0x6c011059604bedcc54f28fa0a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g10ok : ∀ e ∈ c10g10, c10valid e = true := c10good c10g10
abbrev c10g11 : List ExplicitEntry := [(3294344,[(4,0x940920910900,0x36000c11eae460c4e07b4448054efd20536192fde60e1260003a57aac56e87bf7360cec17d166dc2),(4,0x480280180080,0x1d75b0000a8bfb50c00cab90f4d8079c61051b982e01b6849b00c21f6d84e3c074bc0005e7f6aca0c601813b04230026cbfa2),(4,0x921911901880,0x102f8c7000190747180c791fb066db316b2e68f436f1193be60001747c131644ddb18cdb630e7d78004d07a1e),(4,0x281181081941,0x12011171cc49b6cda902829355b106c001481fb4d18fd800ebde26db6f528000b8de2b419ce002d76a00e),(4,0x912902881481,0x3068bbc001104d04c03059ef1362f480fa089b6daa9801a2afea5c1cc00fe9da004db23c916d05988a4600844f346),(4,0x182082942922,0xd85e76fb011002723c00027af9b9933c600527ce9a1b60c2181f011d41136003327f535d2d60043072061000f07b5056),(4,0x904882482282,0x1b6df085ada0c36c000230f8a48603e0e3a02980eaef64a1054937fb108030a261002db000139ffe6dbc6),(4,0x84944924914,0x6242de27436d1c46d82dbb4db120a1c000727ac104d94c00914f54db16),(4,0x884484284184,0xd80511ed9b6f136f021b066c001b7fe1241cc006c978a2aae011568c4400011fffa),(4,0x407207107007,0x1b60006dff91b6d8a621bd744067c67bd204a6db43600eedc20073600061fef54c181c9f412),(4,0x217117017707,0x236011a47d918044070001e17496db003b71edc1b7cdb09f468d500fef4023000a0f70298033485f4e),(4,0x127027717417,0x2300b33452836dc26d8182c5f40c28360980852f000c72f2272701ed6000bb7680d233c627743330dbb6),(4,0x47727427227,0xdb60a267721e608af1d10c72d7006aae64b094fe008fe5fd91c7e8f4e00a6860047bb6259b000213f3125f803ddd1e2),(4,0x747447247147,0x1198d0c600130b7428c05bbfb057a884044980109e88c996c97a7336d8d3a6e8f9368881db0e1a1801e8fdea),(4,0x477277177077,0x30112fe0002b9e9a28df286a9b6db75c1800d406f066e66ef34f4320156f5a82a6db04856e8dba),(1,0x777,0x36db7c46c00032ef8a)]),(3577480,[(4,0x300200100000,0x2100bc0a76046d1bc96102394000649e46c1dc38e908ea380089cfd71aff983266db630463e00530e8d6),(4,0x210110010500,0xdb034c99b47a1d32ead0b07b23687d0ad41cd80125afd4c051be0000be7d8d8001c4f92),(4,0x120020510310,0x236e8ad1f90e66ca8da700027de9664053608c9bf7d8d811da7b004c2d97be4c008ffdaa),(4,0x30520320220,0x1871f303a0cce468c16db6304089a08b1ad380016e5d0d1b281cd8000093bc5360010c9f06ce05a024e8d6),(4,0x530330230130,0xd32bd046d8184727424c1b7f801147a3a99e3738ca0150087f6101f7799a408bde0020d5f7e6d92),(4,0x350250150050,0x941ee924d1d4639a8374da19851f30a36f5a8e6c5f28300d3860002d5e97e0735f907ae9802209ffc415593000595c86a),(4,0x201101001550,0x130083873e8150bcc0c1941316d036ed9430003841fab0c3e03983187896800cc23ffc8406),(4,0x111011501301,0x2025fbf20e36046afb65008b5f0001f868c60331a6fa4db0003d03f4ec961728014906423606e33a2a),(4,0x21511311211,0xc2c919f70db7a900383e7423b6db166db230a673d4013116bf73b0377de866),(4,0x521321221121,0x1b00cf81f06dc0f1d6d399b01d17800599f8b0c6ff681526000216f6646c65555cf59b00728f43304f2be1012),(4,0x331231131031,0x6004c17da981e60b000d7360530d6990db100089bed93e58304f16d2030004a5de0a421e7e2e6035b6d9a),(4,0x251151051531,0x1b00402d39f6c3492f90b4c5c2f733303c0180014a6c426dbbf6d04df651b402a4180071afb3021fbc001b29f16),(4,0x102002551351,0x1b6cc2007d73d1198166dedcdb071f2dec91418a467c5f9b62d20075a600031ce869b6e1e),(4,0x12502302202,0x1402c06d28801c1f3d53608f3f6c8d80384f608c1ed8ada5a5ce6db0000e9fd5f3302ec3011e7d822),(4,0x512312212112,0x1831b1a3237038c3de8966c0023cff1800d73a391001fed8646436559a8384839c9c00641b1461693801a03416),(4,0x322222122022,0x100027df891b6d932761000710f60903aa6f64880546bcc19450dbe73701adf774936d8a),(4,0x232132032522,0x34002276e00017cf128d802043f37a40dc9bd41a36db54275e709803bafd8a66c000a7fe6b6db2),(4,0x152052532332,0x30586b506340d839b6cc8e6b0090fc8669b6d93103a04e8248c0030c7b1ac1b06),(4,0x3552352252,0x8009eff46c0218bf8a401655ecd2abb80257f60a981b668c4806dae00115b508446d1db025e5b7d2),(4,0x503303203103,0x4c008af7c200c6da3b301983c000971c4e6023579086600c3f9d6d809bca6f36081800b6fed16c0001f87ba),(4,0x313213113013,0x1069b00e44b4168f990c12400f52bf6269cbd31e7d1d3d3413c0225a7f94c0a0378db502e2c0e8f6),(4,0x223123023513,0x4dd986dcb2270db015e13d9b3233308912e4199b00047afb3004d5a62),(4,0x133033523323,0xd80b3617e01349dce6c008ebfc62e97a8126db000341bfe4232c7b689b6c1645c84a),(4,0x53533333233,0x402a08b7e8ce8fcc0ed2cf423900d6317dd9818ee4f60cc57bbea04886d8250340a6c0018b3f66),(4,0x553353253153,0x4883008330404514321665bfa4a24028535b126c013ffc80350c10b474604cdb0d9a4c8430771be104a),(4,0x305205105005,0x1402bbc011169e6c01f0fa1a23414f58da0536e144bbb4d5b600f0bef4a0d53d36246c107a),(4,0x215115015505,0x1a050f0a7a48e80dd33016c3d1063be6dcb401faf0000cbbf6b6c9230006273d1613df7dfa),(4,0x125025515315,0xc43eb00374e8d950db34460cf42b93d5815115d84a2923ede980fd746acdb5ef553d0044160281e6e9e),(4,0x35525325225,0x8c1177cfa29a66a060f3c001105fa6fb81ae6a12c40f60155f45ac663bedb54da31f31f7ba1a68246a1a3a),(4,0x535335235135,0x430033afba193736db26d800067fe8b6d9a15999d1d3604b5d85283600063dfe90006def6a583c6),(4,0x355255155055,0x681801b157920887c06bf41e6c25ed1eb61b6e9b730b72313a2d36e10c00073afa0a99b0dba),(1,0x555,0x805736001cdf036c550e0ed8c6)]),(3679880,[(4,0x300200100000,0x7cd840c12129280cd638008218603b6182d09c2014d8003cff6cc436d926d8cd55e0008c3a848c0018337b2),(4,0x210110010600,0x1b09c2fa3d201fafb14cf398019ff4028d801d5ec52610bf46881053a05320921d7c809b04230fa026),(4,0x120020610310,0x1896c3d1f1827df302246da1b6c0005f4fa536edcdb6cd236008223ddb600be2f7e2),(4,0x30620320220,0x119ad18bbcf8034d3a52452d0db0580ae8c45000320e00024ed08a39c002d27e94db9b0941ec2a),(4,0x630330230130,0x640004a5fc0c1b087c18ca0f6623c9e0026cbfa6418705198638caba1b68604ff8011269e9b60df317da0d66c0043c7ba),(4,0x360260160060,0x260714f0004c198320c008cd1f7da50c1f3216904e2f00c6fc00071de8a4db640e4605857b55436485945dce),(4,0x201101001660,0x10a5bce6630019636102a997513a316da60b4c120760c4c0de7b40291b2fc375e8a590c4dda9ec2a),(4,0x111011601301,0x9b0d47a7431277b149802914afe368e03f42a0d73da2806be1a2a200b069a2981d2b486),(4,0x21611311211,0x8003093c5ec4374a6db0000449f0d1b18642da0e5039be37a866926fc033af364b40d92),(4,0x621321221121,0x3600fac7da1b13c20b4d4d8005d1e8c4e1e8dd88001257e47e3b066e1287a1b6c05020a),(4,0x331231131031,0x1817f742183600fd6ef04806f470003d670b4540c441ee8d9b6c03f23416906d81b26e833e876),(4,0x261161061631,0x15014d2c3cc1db6c1a6e020884db886a1498409c000927c1671e0257fd04a63c80e68981d843c84a),(4,0x102002661361,0x36db61c146b0378a00f38ca0711b54500254d1ab40018e33ed36402c5a610342cf6ce),(4,0x12602302202,0x52374012c77a1d6e079daee4013095ce069da200b1cf0001d2fb9b6c54024c5a862d8d6e77a12),(4,0x612312212112,0x18300bc3ef0402911cc99c17642e42064dc0014987936d801b68fc11800425f0986a1d15279d2),(4,0x322222122022,0x878b0006bbc8026db93d99bdd330748a75b0d8991536042aec000d9bea696cb20002177ca),(4,0x232132032622,0x263f43830bfbecd100a37d0cca65d802c01f202444d846e9f308bbc0062ff2236d82),(4,0x162062632332,0x30c0a5a5f7d880007fbcdcc33968e507621edeb286c5c5f49d05603fde000a2fd935800e5ece882300052c7a2),(4,0x3662362262,0x2abd0015cf5023c97eef3c61005d20d424dbd5b00a38f6e7d879bd4db00179f82c2fd30021c61062),(4,0x603303203103,0x412836d1c6082e80a720260fa7d0cb2000af1ecd926d7800419a226dd0501a),(4,0x313213113013,0x36001d09e4a1b629b03591c001cc1d0520de6c146e5ec0070ed0431ee6c59b6c9402c0f1721b46),(4,0x223123023613,0x619f96a1691b348db000e4fec6b0301044c8689826b6820c0740e84000bcf4248004a98fe2),(4,0x133033623323,0x245d0004ebf8b040dd141a9b6005af7b2300441760246db3530062fe88220a),(4,0x63633333233,0xdb31727f0592fb30f7087eb079c07608f36ed40758ec026035ebfd82242),(4,0x663363263163,0x26680e791b4169b3e8a1bb0667c05d1e240196e6989f8d0061368a90c0ac926000a65e409e0654fc000204f16),(4,0x306206106006,0x62225e83e350001b16fa330c26e626c8cd36079bbfde8378ca072d4016df28050a2f98a),(4,0x216116016606,0x30410616a1f000427a3266c000757fc61565fd0633008f7e87407169d8e5b6c88c8fa5fa2a),(4,0x126026616316,0x6d801fa63e9b65aca1b16e4011e76f644cff02dd2a72819202e39eda2db00cf0b48444b78085f2ee4c83800dffd04e),(4,0x36626326226,0x2012029fb376db1d007ba0384a3cdb98395e8fd103f0085897ec61593d439a6000a2cf50f25ed8a),(4,0x636336236136,0x866400350e884a9b1cecd81288ed818ac1b63600bab4a540289b00194ec3f6097c3a81a),(4,0x366266166066,0xd8002b9bd94e9cd353256d799aa180547e0006c5ee68360074df7ee646a2003ac6c6a),(1,0x666,0xa016983000bf7b9dd8b1a743a)]),(3061384,[(4,0x300200100000,0x100be5d24c57e5d0aa41b0072387d1b3019380e668c0005cff2602b56e27eb09997cc9d0536004b1a81a),(4,0x210110010500,0x40ae9a7b6260f62f689b01181c0006f7deb6d93204c40d8b7437a8437a301dc5d0000db47c2),(4,0x120020510310,0xdd815522c6966c008f63f56dba25800779a3adb7c9b6009e2c7da81424c006a3a52a0250260011698408fb6000ea9f56),(4,0x30520320220,0xd84d29b41314fcc1a2341c08bbb06c4d804839ec7187ed18b9250d4110641ec000d97f83023032c096),(4,0x530330230130,0x3f0d803f0b4f5b3a2c816a744f6113600fd9a832992601788ec1531b03ba22638aec01154e8ced4fcce806),(4,0x350250150050,0x1312e5bd800fd720d12300d703fe6609fbdb6aa02606e8736c0048f7f0989bfae8851b72e),(4,0x201101001550,0x30b8eb9a9b1b22f7a1517bad2d6d80168d9e4986bbfa2062418098ee000659d0d10001207b836db2),(4,0x111011501301,0x6db766c001177a212a7800d55f01e5ac01e2fd02cc201fa299a2ad9734d3b04986001c4fec50daa),(4,0x21511311211,0x402a17336b017cb1fd826db6e8d9778f79fb98020df7a6db148cda6ce6043665efe00b20de836),(4,0x521321221121,0x1b60e6ce003ea328148c00c4df44a000e267d5f6db0002eb1f0869ef315830111002cbbff686dab70f34c6),(4,0x331231131031,0x36d8ea71aba831b0014a3f34c04a3980018c1d06d5b8c0986dda85e87f3e582bbf00373af96),(4,0x251151051531,0xc5231d0862114130518d03e103449e39e955179016a1b5731ec8b99a52),(4,0x102002551351,0x18d97003c0f415b6cf07f13a83a6c0045dfc6df26c100191c39b0017efe26c001a87b2),(4,0x12502302202,0x400e8bda82b1e60b002adda406ca002402af46dbb7340001287c0db6d9236c454e7007bdf41a),(4,0x512312212112,0x300faf6002d5fbd6d9336d8189686c00184686f301409c000dc784106db14ae3f00746ee08c2ad8c007a7d846),(4,0x322222122022,0x6c14be5f491b6000204bf9c436deac006e03da26db61cc03dcc101b7ca6c0081f3ccdb72e),(4,0x232132032522,0xd3fed02ac2abe66cdbb3650ffae6498c246003aad0861b02c751beea1225e0025568450d92),(4,0x152052532332,0x26c01197f0723e68d8f3d5cdd169e8e583000d6f69ac1079cdb24496c01cc1c208300f5380039d69893630b8b6c22),(4,0x3552352252,0x186332cc05c40000761e0942e8ec081ded00b50c0128779b141bc710c0035cf45b4e59bc6506a),(4,0x503303203103,0xd0ac006002409d04d8214fb24120643f76c00027d7b262ee7d0c9b55c000410f54a18bfbae9e8a373800821e83a),(4,0x313213113013,0x3061bd300212d8d7987b71e00041ff046d3a129819fdeda3a39d600443cc089951a300e0ce010b9e76e),(4,0x223123023513,0x387660c0020a7cb6c0655cc2fb0112023a600329ca0d3600da1de8a118f7000dbd90f11f670080f9da18386d8001353c5e),(4,0x133033523323,0xd80ea5d404a0c9804cde88b0484c0a827000173e806c002d8cfd4c238f8010a3a293047cc2086),(4,0x53533333233,0x118002e6f91b400ea5cd399b600f5ebd81b6000ee37f99400295dfa31903b46088da2a1e2),(4,0x553353253153,0xdb6e4db6ca0949983c5b6c2f23579601a50000713ec04107471b000776f433360100bb077ec7adbd1800037df17e),(4,0x305205105005,0xe3f21db37ccd809d817c8843c049dd86262727a08c4293080536d831f77e40d25f78037ce43a6),(4,0x215115015505,0x36dbd360857d57f9a83b31ef214d0eb3200003e8fd2401f5fca033076dfcc049b2c6377c812c0071e1a62),(4,0x125025515315,0xdb626414e4fd09c744f435b7839d0dd0e880a70f80032d690726000aefd8a6db006ab4fb82600c40dfd6),(4,0x35525325225,0x981d82da20c2107b5f621ca00004e1f2d18207cc0019072815213e608c20fa01183d14b50764db2106f707a),(4,0x535335235135,0x36001b25ecd8344f36c9a813981cdba0a21b6da3368a29f800275f424d93f3dfb13011a373052),(4,0x355255155055,0xd83dffe000356d8074142538748f1d10d81ebc6d0920014d83da8802e338004d277b9b6d926060952da832),(1,0x555,0xc183ba2181473dfa)]),(3163784,[(4,0x300200100000,0x22804e953d885308e2a7ec0d1a0fa804ab53501300992df64c83928187a31b6001657a2819cf8017bfd12db6c0274907ba),(4,0x210110010400,0x1b601b7907fac253dcc588046f9edcc90e9b332048600cc1da60a63b0f198019c7db56),(4,0x120020410310,0x1b014e1fdb6364168a06c00864f55b003121ff8e483023d9b980136e9e7038586d4108c03a57b64e),(4,0x30420320220,0x146361a11b000fefc9221ec1a0f3c460005f0fb76d802ce1efd1800010d9fb4d44082036fc18000655a3a),(4,0x430330230130,0x26db261b0000c5bf6a66c22780020a68c993e600b518000493a3a204191c81fc808c31b36000e27508450617cf1c000317d14d81393d812),(4,0x340240140040,0x101505e0013dcfc7b6020ffd03ac5e4fbcdb6dbf640038b1f16d8053ad8d4d800b7cf62b06cc300089fa0a),(4,0x201101001440,0xd9b94bc002ff9a61b6013ebff04081908c0122dff04637e430017ffe0ef40590b8e81448768dca5137b68e),(4,0x111011401301,0x86d936fd9b6ca308c59843c460981a21e0007d6eb6da0f2f6000474d3130089f30800c08efa85a),(4,0x21411311211,0x26022c43fe36e9f2001febe66101e07dc3981ceba199436c8cff9800be1f06c1c6878016903a3a),(4,0x421321221121,0x18d8cf0014cf91b504a5e180070e34d64dda00ffc60002536948a2b3060001657e3400fa70003fbd1a900493ecc38d6016af21c2),(4,0x331231131031,0x292741b30d929b430025a3c98b93982a0506f1882861b6dca),(4,0x241141041431,0x263b0af0004e1c2d0294d73670b5190000172f91b007b236053146939a9b6cdf9813878001d479bc0ff0d1aa),(4,0x102002441341,0x6dbc4b8068003a3fb24b0006f3c0018f6a02b0efce6681000788b800040fd86ddb880beb1a533600aacd782),(4,0x12402302202,0xc0a2f9ea06cc3476ed06c1bea4eb03a8d8f86c75004394b00d43e45aae334819940216c3b1a00b0e7000088b436),(4,0x412312212112,0xd8005e7fc3027bf8001f87ca618cab609a3002333eacc06fe3c850b09e844c0d21e00062dfd3600785e1002),(4,0x322222122022,0x8207e6ddac0c9701fca61076c00407c6201dd775bcd8081f6962014b97b609b21b6ad19310a4f003a12fb2),(4,0x232132032422,0x4c4402841d85447d002c10f1d80b40297f000146fb153000d07c07f59d1ba63fa7004d6e842286a),(4,0x142042432332,0xa002c46001f87028d801c47fc6ca7d5c00212e865b6c18a61fb036f516084e75c8c0e2823a852),(4,0x3442342242,0x4daddbda3e88761259fa7a6db0002e5fc6d80520b0001446c6ad61930130023eba0de3e6d00673ef62b01e63446),(4,0x403303203103,0x182d1eb002c457fe002c69d055b1dc98012fa7431221e729b6d0dff9e40c46dca267f236d1903b0a421fa),(4,0x313213113013,0x26db6d48db54f66161c0007e308094310c13dbb100751e00470fc1b629b000f93e435dda346),(4,0x223123023413,0x40804300078dcf560c4c98001c77901730923b02b00f4af44420d3506c5b6434332dc1a120df2),(4,0x133033423323,0x26d8751c750a193640003fbf0cdb6e4db6cd04c7380087ef5bb2025401ff5e6db76989e8003b6fba),(4,0x43433333233,0x3dae49e2cc2cc5a25f3b736d89b6d939b6d800605fe69401c914744b16cf3636dc2),(4,0x443343243143,0x2c008ec600100ec3030d8024ed874d40adb107c09a1a24bf014f721b9b6c505a7c0026d5fef6d80033efb46),(4,0x304204104004,0x123b9b07436d8261a1780b415e63603097723cd8003c5fa3646e4b9e83666014dd07a1eceb31a0a),(4,0x214114014404,0x1b00d8dc819430e7f26ea0288c0180d4f24b69d19a8601f64d244600043ffc88fd10c0043d5fba),(4,0x124024414314,0x206635820e4c81902bc001597b0e40065bed53072f3a1b6cb600024778326f0c13d9edb16),(4,0x34424324224,0x20056c0bedc8c041cbd0e9b6005addf936a1b44c1727281c240acabcddf30fd7c002aa7bf380b6b4e1042),(4,0x434334234134,0x1b1163ad81698281693d8766c00d441fe1b60038bfb26db430bcf80434e68983551cc5d860224c3426),(4,0x344244144044,0x36078011a5e6a08a9bc1b0bfd8116ff4324a0d18a3f07609edb4081380034435064a0004e77f010316),(1,0x444,0x36d81b2190603eda02)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g11ok : ∀ e ∈ c10g11, c10valid e = true := c10good c10g11
abbrev c10g12 : List ExplicitEntry := [(3262088,[(4,0x300200100000,0x1823879051939362008db81a8bb464fc9b54c00ac97c91001336c1886cb00a),(4,0x210110010400,0x4c32774e6361e32eb4678800281f750b9bae844d823646000a57d026dbe536d5f200ed4e000d73466),(4,0x120020410310,0x4c7c851b6c18c08be9bd9286283530f551a365b6c14288bc005ee78b17739b66),(4,0x30420320220,0x6163380178748209b04db0001ef7eadb05e45d08885b46f4c465be001539e874dc1b7bda313730c917dbd6e),(4,0x430330230130,0x60352de000298f80f5ce0088badcd02833098cf6154d1aee7d82311bbc8d80017faf92b96c00058f7c2),(4,0x340240140040,0x6f067a271b884cdb002247fc246f94300213bc0c02fdd20d48c1c10f0007eb3cc1036dd2),(4,0x201101001440,0xd80a3d5a7b6409d7506a986593e0019d4790c364300ff36f10a1d60047ac00022ed1191801cb3ccc4c5cc00626e8f5e),(4,0x111011401301,0x850c9405381ef4c07f886db729b6a88c001280f9980b4bf6d5346c4e001c26102b56011aeb86c2a),(4,0x21411311211,0x4013c1e00023fe73701b6d3a81b8e0d88c3769b6094fdc7f88005bfee985fc273350c0019e07d2),(4,0x421321221121,0x60298ad194c0051bed8a6db0086003cc2f933606213000635ed029b602e201e1002301ea0c0dcc6e8f70001f8ed901fe),(4,0x331231131031,0x13000da7c89be590302b35c000d07a1164349addec2a690676e07ad776180ff356fbec0002de4f769b26),(4,0x241141041431,0x280455ad1b984ceee8cdcd800e974248c5d4ab0bf8407fa41801357b2300c11e0023f4bf1cdb02360cff0982),(4,0x102002441341,0x36c001cfcfc3b6d8a2011b1d3894033d6b674326c01571d156d801511e6c8f07008e2e56db24f246a00e),(4,0x12402302202,0x14c703cfe6a4e5135b9b00b279b565003c57445804a1d11900e8bc016057ec49b26),(4,0x412312212112,0x6d379c99813db006b5fb6a918056ee0004e1e8c40273fa1d9b6093c937a39b045f0f0002123c53007c3e0007157b3a0db0e1c9fb486),(4,0x322222122022,0x119aa3a0002219f91b6f593193b062fc9ba6092700455d029b24d9405b002527b2),(4,0x232132032422,0x8034f799900084b50f4a0187dd09607419d856811087906086db559258f30200316ef06),(4,0x142042432332,0x36e1d0c0067bf466db64b6db348c0214708e2747e3fc218007fbe96d958d8f7456),(4,0x3442342242,0x1b015d687a29821056da00543008beb8da0166135f698087a1cc4db0007a57cb88c1ac1df600a1b49e50ff2042),(4,0x403303203103,0x60696cc1b44c560ae860b6d83d6fd9dc6c00165bf99b017fc760147c761b848db72d30cc8eafa32),(4,0x313213113013,0x11b786d83fd2ddd1885ece962f974652095b0075c0d816db00e49688c2406c6dc2),(4,0x223123023413,0x304acd8e48fd26c52a48f20c495fa00f66b4f5120341ff0010cad05a684131472246dde),(4,0x133033423323,0x11434ca0e886db6cc7406c06e219ea886db023026d8e40593002bcf478c3020eb5c852),(4,0x43433333233,0x8df8a068800c5fdbc661a3300c8fc00124dfb28002a7fba63850f3731daab406),(4,0x443343243143,0x436db9b64836774974c0069f792c17f5b0002b9e9e997883c006b84f75b03f2e5bf53439d6137908016bbd8be),(4,0x304204104004,0xdb167df361042db6c94c00aa9b0e6075be8369b6470601a566782120f4536009665fd6),(4,0x214114014404,0xd06c6c461ec28d86861bfee82a6c0db729b0017abf6c6d0153a0e1800ac0af9f8010a35090b69d192),(4,0x124024414314,0x36011ff20021b669b001d96ff6c064cfb24c88b11f7c80000be7d150608de0ac60d10466e),(4,0x34424324224,0x301231840c40817dc8626081829b74c2a20c003ed7423e94188b9800a26d8d4d403974f462e4e32c0079da83a),(4,0x434334234134,0x71cfc81cb0419f60a0766737361a17790c191a736010d8a469846c00a7fd14e),(4,0x344244144044,0x1b1d11c13a30d83e1bf72e6180f9bdf89836002d7ec2005b600755d12b0806e500a200ea386fc886d8a),(1,0x444,0x4c790000f43781804bda62)]),(3589768,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g12ok : ∀ e ∈ c10g12, c10valid e = true := c10good c10g12
set_option maxRecDepth 50000 in
def c10rows : List ExplicitEntry := (((c10g0 ++ (c10g1 ++ c10g2)) ++ (c10g3 ++ (c10g4 ++ c10g5))) ++ ((c10g6 ++ (c10g7 ++ c10g8)) ++ ((c10g9 ++ c10g10) ++ (c10g11 ++ c10g12))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 19)
    (selected : c10mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2)
    (hrange : 3533000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6103010) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=9) (cut:=7) (depth:=3)
    (prefMode:=c10pref) (by decide) c10rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c10g0ok (goodAppend c10g1ok c10g2ok)) (goodAppend c10g3ok (goodAppend c10g4ok c10g5ok))) (goodAppend (goodAppend c10g6ok (goodAppend c10g7ok c10g8ok)) (goodAppend (goodAppend c10g9ok c10g10ok) (goodAppend c10g11ok c10g12ok)))) hp hl selected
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
      have hb₁ : 3533000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 6103010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 3533000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 6103010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 3533000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 6103010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 3533000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 6103010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 3533000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 6103010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 3533000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 6103010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 3533000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6103010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 3533000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6103010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 3533000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6103010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 3533000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6103010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using hcount) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H3_R1_H3_R1.H3 := CryptPrime.PacketNew.excluded
