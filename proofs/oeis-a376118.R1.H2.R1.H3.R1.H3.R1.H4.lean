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
def c1pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (6103010 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6103010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1)))) : p ∈ ([] : List Nat) := by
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
def c2pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (6103010 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6103010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2)))) : p ∈ ([] : List Nat) := by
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
def c3pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (6103010 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6103010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3)))) : p ∈ ([] : List Nat) := by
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
def c4pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (6103010 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6103010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4)))) : p ∈ ([] : List Nat) := by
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
def c5pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (6103010 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6103010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5)))) : p ∈ ([] : List Nat) := by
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
def c6pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (6103010 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6103010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6)))) : p ∈ ([] : List Nat) := by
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
def c7pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (6103010 ≤ (Nat.ofDigits 10 t)))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(3833856,[]),(3817472,[]),(3835392,[]),(3847680,[]),(3819008,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(3752064,[]),(3850368,[(1,0x0,0x51cd87e6daa)]),(3744896,[]),(3843200,[]),(3769984,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(3782272,[]),(3753600,[(1,0x0,0x36d019ff0a)]),(3851904,[]),(3838472,[]),(3850760,[(1,0x0,0x24831ce)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(3704328,[]),(3773960,[]),(3716616,[]),(3786248,[(1,0x0,0xc362314f9b2)]),(3838024,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(3850312,[(1,0x0,0xdb221fa)]),(3834440,[]),(3707464,[]),(3719752,[]),(3818056,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(3769928,[]),(3839560,[(1,0x0,0x26421402)]),(3782216,[]),(3851848,[]),(3735688,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(3833992,[(1,0x0,0xc0c5762c21aa)]),(3707016,[]),(3719304,[(1,0x0,0x2ef7445404f66505a)]),(3817608,[(1,0x0,0x16026d92)]),(3744392,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(3842696,[(1,0x0,0x8c1982)]),(3740808,[]),(3839112,[(1,0x0,0x135062fa62)]),(3712136,[]),(3753096,[(1,0x0,0xa1269086)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(3851400,[]),(3737224,[(1,0x0,0x8621eb34f6)]),(3835528,[]),(3708552,[(1,0x0,0x3140220a)]),(3778184,[(1,0x0,0x449d06647a1a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List ExplicitEntry := [(3749512,[(1,0x0,0x11f380757cc1e)]),(3847816,[]),(3720840,[]),(3819144,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
set_option maxRecDepth 50000 in
def c7rows : List ExplicitEntry := (((c7g0 ++ c7g1) ++ (c7g2 ++ (c7g3 ++ c7g4))) ++ ((c7g5 ++ c7g6) ++ (c7g7 ++ (c7g8 ++ c7g9))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 13)
    (selected : c7mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2)
    (hrange : 6103010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=6) (cut:=7) (depth:=0)
    (prefMode:=c7pref) (by decide) c7rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c7g0ok c7g1ok) (goodAppend c7g2ok (goodAppend c7g3ok c7g4ok))) (goodAppend (goodAppend c7g5ok c7g6ok) (goodAppend c7g7ok (goodAppend c7g8ok c7g9ok)))) hp hl selected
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
def c8pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (6103010 ≤ (Nat.ofDigits 10 t)))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(3833856,[]),(3817472,[]),(3835392,[(1,0x7,0x20213f6adb004ebe6e)]),(3847680,[(1,0x7,0x3121f7cd0c0503a862)]),(3819008,[(1,0x7,0x815cbc00fa3c87a6db06)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(3752064,[(1,0x7,0x4db70400a2b21ca)]),(3850368,[(4,0x5420,0x61d473b1057a673260369e736cd36db1801b6fdd26c8619a),(1,0x6,0x6013d2771326)]),(3744896,[]),(3843200,[(1,0x7,0xc610202383a43e)]),(3769984,[(1,0x7,0xcadd04bb7981ca)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(3782272,[(1,0x7,0x601549fea112)]),(3753600,[(4,0x4320,0x36e0acbbd2837a24bf22426796c328c7b563c0886ecc00aaf5016),(1,0x6,0x1034f7320779ed9a)]),(3851904,[]),(3838472,[(1,0x7,0x1b2f2facc24278e01eee608e)]),(3850760,[(4,0x5410,0x69b97cbb1a9181aabd043000a13dd305adc83c36c1268b0a806c62),(1,0x6,0x18369e04d9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(3704328,[(1,0x7,0xb7d79a0886fb06)]),(3773960,[(1,0x7,0x12f0d41a26db2)]),(3716616,[(1,0x7,0x6db4106f001e379a)]),(3786248,[(4,0x4310,0x2c6fb786c74c878d3040fca6dba6c04b63d45060642be0500ff26101527992),(1,0x6,0x35de630db2)]),(3838024,[(1,0x7,0x8d89b96)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(3850312,[(4,0x5410,0x30c3f08302819240e267b037ee40a1fee0abfb5064d410c024bf90e6),(1,0x6,0xc4cdfc80c83fbfd83a)]),(3834440,[(1,0x7,0xb9f433480a)]),(3707464,[]),(3719752,[(1,0x7,0xcd00143b6)]),(3818056,[(1,0x7,0x185e8d41004c2b416)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(3769928,[(1,0x7,0x8c6db2)]),(3839560,[(4,0x5310,0x4300df7c58500a28368621934266c068ff3358221726102ac1a2),(1,0x6,0x402a5fb3047b1a32)]),(3782216,[(1,0x7,0x1b743064e)]),(3851848,[]),(3735688,[(1,0x7,0x828ad60414eba18a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(3833992,[(4,0x5210,0x1b288afa39b709b6c284a6c8da26d9a406dfed05a),(1,0x6,0x266980128eb012)]),(3707016,[(1,0x7,0x181757b436dd3e)]),(3719304,[(4,0x4210,0x3096321a9b6c114007f9bcddb6fd26fc8daa99a0226d8a),(1,0x6,0x3047101052)]),(3817608,[(4,0x4210,0x2080feec320e6fd09474834db00a23c9303d8b50d5b74986c08dbc6),(1,0x6,0x35cd92f2f46a)]),(3744392,[(1,0x7,0x2b6d940261133ba12)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(3842696,[(4,0x5210,0x368b3fe2812400aeff0080503310db7480d9b4628f3f47060c77a12),(1,0x6,0xc0da73f061402)]),(3740808,[(1,0x7,0x1bf690fb6db2)]),(3839112,[(4,0x5210,0xd6734736f1102e47b50c2846636ab473835bc7414a0d860d82),(1,0x6,0x1a84326a)]),(3712136,[(1,0x7,0x18c52e9e6192)]),(3753096,[(4,0x4210,0x8dd920d8b93664dbb996c73a3982b13dd203fc33fe722822),(1,0x6,0x62edd41c940167e504a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(3851400,[]),(3737224,[(4,0x3210,0x31d698022ae5205c4c0120703cde1942132c08994fb14492d24dd012),(1,0x6,0x5800d32fa578c7b5d8c6)]),(3835528,[]),(3708552,[(4,0x3210,0x2327e0cd28428a5328230704c20b505cb746358624da8971e80a),(1,0x6,0x3060b0df66c4316)]),(3778184,[(4,0x3210,0x637e01606822a052639b3a1043053746260acc32407f900b97d9941b60e),(1,0x6,0x18650100a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List ExplicitEntry := [(3749512,[(4,0x3210,0xa39a840a0e588f080473858e3765018a63a0a62404118f306),(1,0x6,0x19716886da2)]),(3847816,[]),(3720840,[]),(3819144,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
set_option maxRecDepth 50000 in
def c8rows : List ExplicitEntry := (((c8g0 ++ c8g1) ++ (c8g2 ++ (c8g3 ++ c8g4))) ++ ((c8g5 ++ c8g6) ++ (c8g7 ++ (c8g8 ++ c8g9))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 15)
    (selected : c8mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2)
    (hrange : 6103010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=7) (cut:=7) (depth:=1)
    (prefMode:=c8pref) (by decide) c8rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c8g0ok c8g1ok) (goodAppend c8g2ok (goodAppend c8g3ok c8g4ok))) (goodAppend (goodAppend c8g5ok c8g6ok) (goodAppend c8g7ok (goodAppend c8g8ok c8g9ok)))) hp hl selected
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
def c9pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (6103010 ≤ (Nat.ofDigits 10 t)))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(3833856,[(1,0x87,0xd9b53439b3646dfa)]),(3817472,[(1,0x87,0x46d8b7ca9d04db09d4f5a81a)]),(3835392,[(4,0x86858380,0x106546f7ea21e5b5e814ce02db6cd9b5ee80d08d84b3bfc81d1180171abc4c04227000285e876),(4,0x67573707,0x49a34329432f40245ef80275c20f30d69a6b50dbc4dd00a42df282d983067b50736190aac0013861022),(1,0x77,0xdba36df2)]),(3847680,[(4,0x86858380,0x9025a403b37d419296de000256781b22b06889b23011b0698008f3f77d8738f00af1e78a),(4,0x67573707,0xd8158c9d83200060df091804f3dfdcd80517ed96c13be34744c00ecb7be536a69ea),(1,0x77,0x14335ee25a82ad801226f76)]),(3819008,[(4,0x86848380,0xd3d324a43000b75d053602c0fd10600833dda6db7668c3eee1036c60060fff96),(4,0x67473707,0x13d36cd50c4218037b3dd30443ee56142b1a5a9b1200b8788bb9a22),(1,0x77,0x8006aafd16af40d131bfca)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(3752064,[(4,0x86848280,0x180eaf43450365303fbe8201f8e8242a67000937faa9830fbfc69cc789f5ca30dc2),(4,0x67472707,0x2131b6ea01e8f8002ad698236007ac6f44218000a37dcd0b20482c0172f69b0334af7ae),(1,0x77,0x301547bc72f3c81ed5b2ffa)]),(3850368,[(4,0x50402000,0x136410dc3c46c49ab101546e00230762d2180247078a6c01d173a650eff80014573a),(4,0x42220260,0x305b5e7da2d1a10000c6cff50bbc005cb7fd42327984ac4c63b45eb44606d83385fc832),(4,0x24046252,0x309e6fb6e6044d9f64a0b99d1b08003f478b419223000617b0ab15f3fb53c71c2e6180b7fc04a41fa2),(4,0x5645444,0x237e601ee0f94c002d5f330c13ab700035de046023279803a00329f7a940b03f3500adbe712),(4,0x65554525,0x60cb5ec000449eaabd5f32609fbc0549afe2b6002e5ffc599ecb9a9b196c7e8e9c80062be630db96),(4,0x56462606,0xc1b4f800f6bb06100d6775ea886d439be40000685eef3060a07dc36c3933de618c60dc02f0ec59b6da2),(1,0x66,0x3600cb2fe1809e96f66)]),(3744896,[(1,0x87,0x4836ec30bf802def21a2)]),(3843200,[(4,0x86858280,0x60fefb35b013cd3f92a0f02fa30202965dee9a6541b0004ecf64a1b666e8098c171a),(4,0x67572707,0x100031cbc8c36ed6dba6db67f417d96001306a0820be3ac0016ff124027c5dc3396103b6),(1,0x77,0xdb408110f0a218a)]),(3769984,[(4,0x86838280,0x6c07a9f6ccc03c5f5094db6d91430059ff344a99000decfe5021db51a059398221e7f8018bf92),(4,0x67372707,0x3c6f6d5230010d3d59b01a35a3448e932098483fce4600128fea9b606cbcf7860187da22),(1,0x77,0x882d5a40a2f2001090dece)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(3782272,[(4,0x86838280,0x306f83da8800106f9240376d3c56c01cdf4326d9592b739cd2384004c1c2996d46722),(4,0x67372707,0x4db23041434e4d0266202992f31628360fec02ede41b333321e7d924097377a),(1,0x77,0x9bb3b8b400048af82)]),(3753600,[(4,0x40302000,0xa01364c009d9b1a10c00971ee1186018c3a00c0d6ac9019a2181d9453fd90c27b3b9f49b6d809c7e02c33fba),(4,0x32220260,0x6d80107fda9801e1bf1988fce50393100008d3fa7e654d1e15b00bc93d1311638017cf78eb7ce5e),(4,0x23036242,0x6c1093ceb09639b06400051ef45986c5a606c8c07fa32bcd9437a30dea),(4,0x4634333,0x1b64f50af72c1865d11263a8a788c23124a6e9c90040a9f2582f4fc0017339d320ebc68ee283610a37e36),(4,0x64443424,0x28254c30006dff888c0003fde26db54c370180098389c4394c124f800aadfd1d30053c8792),(4,0x46362606,0x26c0807d3e0d025f00579b953108d0a7a9305257fb36217d80227e903d36d9221b602033f6f10236ba316),(1,0x66,0x44e73e640a182)]),(3851904,[]),(3838472,[(4,0x86858180,0x1b7660216f6a900162f7e98f610010539185000773fd8400aabccd36482288c0023fe76),(4,0x67571707,0x2fa6425101207b6d5241c9808879190073ef7c6c0948bdea9b7a6db72e),(1,0x77,0x500e23db0a851f7a0a)]),(3850760,[(4,0x50401000,0x6d91b0440d8f4498012f2f9b2836c54c11261b029836e930258f684d1e),(4,0x41110160,0x100ee63b1e40120dd1e886002c7fd5811c5a83221b6c192bd8b9928d8031df8a),(4,0x14046151,0x1b6dc5b9700157b7ab3016fe88a83015061f8c9b0235040d958d25e4c591cf81e8db2),(4,0x5645444,0x26db322aec536c48c010087ebc6000edbf644040fed829a81e0ea3a14d9a),(4,0x65554515,0x639f5f300eb9840c911b55858f600474e2621803abcc25fec162cd8e726c4db16),(4,0x56461606,0x120c01537f6ac7c15474384d80ae7a128d826c019ca3e921853e4d89735821e00257e6046c01c7ec02),(1,0x66,0x1cb2e4393685e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(3704328,[(4,0x86838180,0x981c81b1262239d0cd408a5799a241aa29bfa5843943cfe958164f7a),(4,0x67371707,0x28000af3e49303b48c0176578281464360940308760981faf002ca5f4663f2576109b6d92),(1,0x77,0x1b0115bec18da026b49a62)]),(3773960,[(4,0x86838180,0x13617fae036dc2608374d5b66988fe7b1340b343fef44d3f000751ec6c000fefb2),(4,0x67371707,0x6d8032de5317f171a6d82f7a578ac01a03ec123604da17a2537c8001027db141b6dc88d3992),(1,0x77,0xd812c1c0c2cccc015ea73a)]),(3716616,[(4,0x86838180,0xb76e0003fbf264199a03d4195033add20db566234fac436e9a16dd9a721b64e),(4,0x67371707,0x36c00e1deecd813afecd0b9fdb036dd2836db74d79c00234fe587f7e2197cd192),(1,0x77,0x2cb70980d02ea6)]),(3786248,[(4,0x40301000,0x100fa4c002def6ad95a8f68a8456f6d8404cdf748f53c024a0fc9b3109000224f4500da7db56),(4,0x31110160,0x30c11c83a20003f5e4cc0c5ce8711b609b6df0c354d7941b66),(4,0x13036141,0x2836d9180097b63d200689d8f6804559e54de7ecc74186c00ccbfd306d94fd98303c0245d419a),(4,0x4634333,0xdfb506cd0c0008bbd1086d08d814f4cf673055ef6e0a01fdf6b360f4ce001176c418db906c1e),(4,0x64443414,0x1b2040c00193bfd8d1fe936da2d00f7ec86ec113a39934db41801457b36),(4,0x46361606,0x8d4d88cc4b89c9801997810120b98a60c0ae3c7118710c868910f36a420af752),(1,0x66,0xc008298003cfe3360164fd862)]),(3838024,[(4,0x86858180,0x1810a3e8391299089eed0cc18db00258e87421b7e46dea404fef766c0b5dedf2),(4,0x67571707,0x62659d0ccd9038421d330d11021e9807bbedb25974ff506e9b202),(1,0x77,0x60578d789a4ccf456)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(3850312,[(4,0x50401000,0x36b277ce8459500987d9f72b6d8b36c0805bfa4a10dba2aa603f1a2a),(4,0x41110160,0x800234f906a18051ba5bf4da28dbc69b25b7c9b0807f684d11025e),(4,0x14046151,0x4f55813e6db91b4e436490f9e0156bd14f224fa09421b648d82),(4,0x5645444,0x6c0567c033fd1d020022769003abdc01b583d4460900a0369ee),(4,0x65554515,0xd03008c0f9986debc402a7f3536dbd46833081b9581756bb0776d80080fcd2336),(4,0x56461606,0x800823e610d8a040001f0fda8c1cfdd401886c1fe1b98203a5d3de63059a79a0e089f9da),(1,0x66,0x483d6daa)]),(3834440,[(4,0x86858180,0xd888d536026eff42185b25a8025067517740360422fd109b683fdcd82),(4,0x67571707,0x12c2cfe8de270602d1fa309cdf47a6dbb24068f86d0d6d8a),(1,0x77,0x1b62b6dca)]),(3707464,[(1,0x87,0x30e6dba)]),(3719752,[(4,0x86848180,0x180ffba3ad80983e92c4604020739024d92964e4be6088e120c0f27f6ce),(4,0x67471707,0x8e0e8adb03046869020a06500b6edac1c112d6db15419012),(1,0x77,0xb3fa20b6740035cf96)]),(3818056,[(4,0x86848180,0x180d5c1d02601bc7b862c9ec14c84c806827a104360920c19365072),(4,0x67471707,0x6db1020548c01387aa89622f47250610e5305d77ba309056),(1,0x77,0x4040c0fb79b76)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(3769928,[(4,0x86838180,0x4d0824bbd10cdb666d80104fcd9000fb3e69b046dfe011fe968101c2),(4,0x67371707,0x103661ac0a230726d4c03ca6c526de1606dda80413d20942a),(1,0x77,0x10160696b600f00fb6)]),(3839560,[(4,0x50301000,0xc360014bf9bf6d8240a3dd08dbd4e0c030eff491b04d0f019ea0485ce1f40a),(4,0x31110160,0x236e4b9b008e1d10a02cce82582033ac028861287bd42c80a91f415402e5ba58d9ae00ceba842),(4,0x13036151,0x50c0581a132f43731443077974e36086be1042200420e8230c23c00595fec9d186e9d6046),(4,0x5635333,0x900cc08d3d0550139da200b6502660465e8e5472f42a2306c032ce8ae),(4,0x65553515,0xc0393f60681bd49b624c510683d86dfa82aa00254be09b3713f9ba),(4,0x56361606,0x601f4e8a60550688981951a3180dd5ec98800ae5ecc39e79004c8e400a7fd812),(1,0x66,0x21a10c5a)]),(3782216,[(4,0x86838180,0x86e56db6ec857c860c80192ee804b01ac5e9750729b6075d068c3000e4bec5e),(4,0x67371707,0x8da990206466909a81097a720cb652d37a154d89b6e1186a6cc02),(1,0x77,0x6013d2782453fa18a)]),(3851848,[]),(3735688,[(4,0x86828180,0x1b6e504ac5b1ea0243fa385a7e445430601122e802ca6c2aa180491fb4323a),(4,0x67271707,0xd8105cf6ab6dc26185b543a488db453040a21bb0d4f32430fd8626de2),(1,0x77,0xc42b1f74506dca)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(3833992,[(4,0x50201000,0x18a08600c4dd0821a8a4c8682078c122fb000c2fcd26bb507ae8102a8df2),(4,0x21110160,0xd00317fa3a6d9b10c0055df6ba06e91b34db002a8f766db9310d5e),(4,0x12026151,0x9e390db04a0d9b26e9e53a1cb3262ad1f3d76d7cc96db2116390006e0f8a),(4,0x5625222,0x680c04079879655a83779802fdf606dd33203c2ead29436d9a80266f60d0cb5a87a),(4,0x65552515,0xcf227a1990702fdd1d3c73d76905982024db53007cda02611b8b4d498380421fbf6),(4,0x56261606,0x16fe0463d026076194189127e88205644f453483005fdf41002f734574db45a2e6c3d842),(1,0x66,0x61e17de9346)]),(3707016,[(4,0x86828180,0x1b6da9a81a32a5c0f196721930bb7619d0a69d7dc15539ea460213012),(4,0x67271707,0x86dc9237c87a1907804bdea022838e101363ff1e824d5074aec08d51db800755a5a),(1,0x77,0x48f34766db86)]),(3719304,[(4,0x40201000,0x32af169051b0248fde26c08923f47963fad21376341c86498047176148c6a),(4,0x21110160,0x1047ce6a0a6c00c2a7cac8017e4fa8398900114119a9079044c16d67a38820c0fd9a),(4,0x12026141,0x1043051b372803296e8c82fde82498ac167e86985a4fb5170f8404e),(4,0x4624222,0x181b7fa320e1d80449b00844dc8602004d5b10c957d149bf488290f0d43c4241da),(4,0x64442414,0x29fe808d44d0d2324129061bd76ec2d6d7616e8c26d531b55801fee8541bc6),(4,0x46261606,0x603abd8c51b74943036c3342302b9c6104a081b7808bba1833605323746180d55a42),(1,0x66,0x3089bd0e6cc6a)]),(3817608,[(4,0x40201000,0x8c0859277a9bba6db6a6d9b98b7a832a00403bf736c18acdc01cde8e4db06),(4,0x21110160,0x36c0c5117d4154029bf4108a0120d1e80cd03600879fc8499eb615d874100aebe80361b41d822),(4,0x12026141,0x61ecee8736cd242443017207fd36dbb15768c53601f6740228b6),(4,0x4624222,0x9bb300a75a3748dd1b6e19000abbecc307407da23a0310512cd30c10e3f6e9e),(4,0x64442414,0x179f303e84fa318030bd0908a2d41a3b60bff4fd0936dd2d30121e172000d64f54c9042),(4,0x46261606,0x136ec401a1bd42d36de2c2dab3dab319a6e0020cd002ad60109f21ca15d45d046c7cabf402),(1,0x66,0x55b78078af44a6d92)]),(3744392,[(4,0x86828180,0x362dac9c46345fa25cc3021b90751eae7a886c944004899f60e7602ead3b4636de2),(4,0x67271707,0x43b1a64cb00d6818c230176fdf325bfa04db6d9236f9983600810f96),(1,0x77,0x180524c20048f3d1da)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(3842696,[(4,0x50201000,0xd03f0944b980b52ba28c093cbd0a49911b66a41b6c898a),(4,0x21110160,0x419b0d4506cd36db183e1b281d36c0443ec8436c150d888dca),(4,0x12026151,0x6145f3cf4c0124fb7684edb0092ef4613688e51c019fe9464dd0d511532872),(4,0x5625222,0x36c44590c1ef6bdcf50c047eec0ac145f304db6000983c9647c9b600557f80b0010fdb84a),(4,0x65552515,0x6dcc08d91a6b36da9b729b7a6c00a2ff1c8c0628bb0030497ec22),(4,0x56261606,0x15db46a5000f53e2ce3c875d1807e9e857362f54fd02401445ed59b583ba127a3fd8a),(1,0x66,0x104ee01c62d80480f9aa)]),(3740808,[(4,0x86828180,0x46cc436c99b6058e57d1480da9f3d8666006aaf7310ed60021fd019d0129a2e817b60d5ef412),(4,0x67271707,0x1910b06c88d0d8149ab494c8849ae6019efbc996676106c0d85a42),(1,0x77,0x4726dca)]),(3839112,[(4,0x50201000,0x11b8304359d804430e2387ed00180880fba1eb746d888c0116bfb26db7ec0757d852),(4,0x21110160,0x43340902e103064221b0a5a174445814c4c369a89b4c0204d1908db2),(4,0x12026151,0xa0dd3236d9360029fffa20237e5ed94e8642612f4e36006d578210c4c033df432),(4,0x5625222,0xa1b0272c4060f761b34dbe6cd01a6c032f3cc5b8f9ca),(4,0x65552515,0x681f3a0c054d40150db000599e6b6db1736d82c0d3da52506c002edf828092f3eda2),(4,0x56261606,0xc78a7001c4f2046d204a8602b6ded4a37283930674dde02217a0913ffb7ccdb06),(1,0x66,0x622f7f6c621ba)]),(3712136,[(4,0x86828180,0x2001b7fe1013479066b00121dec0506cd36d8d8e370f0811a0122f20e5000b09fc6),(4,0x67271707,0x4c16ddf7a11b66a601f47fd821b64a099fb06eb00f10faa6c00421f914008abc002ca782),(1,0x77,0x21fc800490bc5e393300647a0a)]),(3753096,[(4,0x40201000,0x240f622f537430c36298668a17473204768cd1727a005858f848129e5941498234e74a49ba),(4,0x21110160,0x6a1a1b0404996b1bbda4bf21b24694b9c0c6673789800983b0035812),(4,0x12026141,0x36b14600903f92c3d460425a812222b8048c6c016079001f853cd1ab73766d92),(4,0x4624222,0xa0088ba088001f37ab26c4a062509174f27f3a000133f9a9b000549f4276e),(4,0x64442414,0x77c7007cfa19b66cdb64a00432684936456cc3009438fc1f7240291d7ba),(4,0x46261606,0xd9051e43f4908004ad5f08a0601893d25365fe6d74743b2b46307bf6004e1e84cc1a3b68e09aa7ffa7a),(1,0x66,0x120c006dcf998860e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(3851400,[]),(3737224,[(4,0x30201000,0xa187b1c8995b109b65995db1c1000226faa08bb46621b76886c0466e886df2),(4,0x21110160,0x183f5d248d021f57d353605383ec52394bffc0648d4354c5306450ec11402fd60062fa2a),(4,0x12026131,0x60100bc003f0f970338e10126db0236d5070ee626dca38d78400a006e6f56),(4,0x3623222,0x942665a4049a803098fed8a6065dca0010da21f8c86028083f17a1a1a),(4,0x63332313,0x1b6011a7b23023cbba213211b70a04d4f00045ffb2362e6daa6a042e82740a),(4,0x36261606,0x23726db348c0418b2804d90326db60a82956746e936c520c0016cf9a),(1,0x66,0xd800737e26c06f9ca0e6)]),(3835528,[]),(3708552,[(4,0x30201000,0x360149e944c6702adbcf64d089660e897c2063790da4a6d92d800d0fea8beaf6d9f3f0da02),(4,0x21110160,0xc12ab5834c04457dba9800f03f20528300e87a872db6c21e7169490379f69ccaa158027e746a91b46),(4,0x12026131,0x412a00a2b9024c1b33bf6214a73064c3a819a818df746fd903f33b051bb16233098a3436),(4,0x3623222,0x36cc4ffed92db6c9c0e2fa03236d0ec0404dcd0558618a35c0101e1022),(4,0x63332313,0x80515a821941919e68da9b0084b7ed30ba0d4114dba5b01ce8405c09a832),(4,0x36261606,0x6c97d2fa19a0d19bea8009b6cc80492e60cc2fab800e1350407bbc8626c009107c9407600b22e876),(1,0x66,0x1604fa0030d88ec5a)]),(3778184,[(4,0x30201000,0x1ecbd04c88029400860e400841c7d092ce380578d28c04c7c80aa1b240a61e001c7f8a),(4,0x21110160,0x4d56dfa193731180a096646c4db62e21b323010d3fe2),(4,0x12026131,0x40166684cb147424d8044fed4cabb014461ac7eca0241da2e804435fc45b83b4017f3fca),(4,0x3623222,0x400326f68b64a84ffb8644cd6a393021c5fb2850062001257c421a2),(4,0x63332313,0x603fdac066cd7b66a029b06745cf52905a6a6da347a5cd9ad21a0d7720ee),(4,0x36261606,0x36da198ee7405a00a2f4a201747b6426cf007d1ca0d7b6d1e8c3081d149fd00c1022),(1,0x66,0x236db3140d433e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List ExplicitEntry := [(3749512,[(4,0x30201000,0xc5f906cedb153415a1811a5ee926ca6dd1844fac798983b5fa32),(4,0x21110160,0x36d89b6d8a6fba79b00257ffd1aee8030937f91ba4da646c0165bfe301fe),(4,0x12026131,0xb979988e1cc265b460c25804a9cf113bff6c184d4e64a8600c21f851b16),(4,0x3623222,0x65fd0d8d286ccaf3750962195e0bec3984367583d3600b51e6db669b6c0c0477978a),(4,0x63332313,0x6b02208f3442818016b7b086d04d249ac00c30cfbd36ae32260221e873601c3b406),(4,0x36261606,0x10146ec6936c1150bc021a6c110188dfdda6c0378be87e35406aa4000ea11e0404e3300162330cd01fe),(1,0x66,0x4cdd34cc0a)]),(3847816,[]),(3720840,[]),(3819144,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
set_option maxRecDepth 50000 in
def c9rows : List ExplicitEntry := (((c9g0 ++ c9g1) ++ (c9g2 ++ (c9g3 ++ c9g4))) ++ ((c9g5 ++ c9g6) ++ (c9g7 ++ (c9g8 ++ c9g9))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 17)
    (selected : c9mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2)
    (hrange : 6103010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=8) (cut:=7) (depth:=2)
    (prefMode:=c9pref) (by decide) c9rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c9g0ok c9g1ok) (goodAppend c9g2ok (goodAppend c9g3ok c9g4ok))) (goodAppend (goodAppend c9g5ok c9g6ok) (goodAppend c9g7ok (goodAppend c9g8ok c9g9ok)))) hp hl selected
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
def c10pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (6103010 ≤ (Nat.ofDigits 10 t)))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(3833856,[(4,0x907986985980,0x307fd7502448021fe59b1af2860228fb7e4c6413a00042afbdd11b002036fb36d8064c7efd36cbc05b00230e5f20f5bd86685d9a2a),(4,0x87977967957,0x308fde6c0c30037dca0868156bc00936792c60db1421b74cc00a2575f6920c9f7f6b5097611b7c0036f7c2),(4,0x887787687587,0x6c0b820d791b0217143c136793c38000ba3a14c301747354c7897436d8a15aa7464cc00603f4109660dc2)]),(3817472,[(4,0x907986984980,0x3651449a81b6c0093cf709b6a9937c6c86691a686dba466cf80034955fa223316f919e1012),(4,0x87977967947,0x10004fffbc5b653eafa402918fffbd1b99c1b94c650bc0003be7a160dbb366d89fb0000bb1e4296047dda02),(4,0x887787687487,0x1002c0ec0086cec2447a6261611c0090f7a16fd83ff668cd36c9a186713d00941b600077d791183c45fbd8a)]),(3835392,[(4,0x960950930900,0x326e860025220fd6d80f2c1dc1123312c19cf801273cc5c20df60006153c16db60e71070ad14c4316),(4,0x680580380080,0x4606df5c0008b4e87080058a3b0ac1a8ec30002087e1b061e89af24d9f873f6a184c6c4b1fa802633fde0011879a2415cd4c86c9e),(4,0x953933903880,0x303d97a0b8c000393f6088c005cdf606c0e96e0011f1d15c81b16e8c8db0000c23e1360469e000f817b11b460099a5a),(4,0x583383083963,0x9828f0747610dba581f006b61d7a2db60000463e2cd811483d0b460c01801e3c9cdb64cd8011d047b2),(4,0x935905883683,0x10dbb28201bdbde8ef9b605cfa5d046dd592e6acc0147bc063348fdd0cf7802cce709b049fbc00101f43169f3000169f9a),(4,0x385085965955,0x36c00d92c000213ca02207a430009fda80a3e6e6c000191ff2dc2dd8cb00005dba5b233437346823fd8a0bf7121d008827537b4f612f7000103fca),(4,0x906885685585,0x286cc01a67db464222ba06e48b3bfd36d0f8abc99c87ad90b659b009b6e16c008c4bddf103eaafbd2032ef3d6),(4,0x86966956936,0x434d564c71e434c01bbff68cc36c13688112dd836234315abcd1209fd192603c19fb513564362f0b06b4d6),(4,0x886686586386,0x3014107ee5804e3f6dd36d0b27cce6098063bd862fc61bf260005827b34d8108479f0590d3ba86008183f462),(4,0x607507307007,0x1b20ad85f579dc0d360099bf6e38ee8c0113ccfe29b003f363d8db60c43001e2fb416ce042dcdf2),(4,0x537337037707,0x6830540da80a2f3d41ab184b9801ad5af720027ff00003cc79a6c04bf4e5f86d801a8bfc4d8207305f9920daa699a8e886),(4,0x357057737637,0xa001081affa3002700083798b36000605fa4d82fec3f20aa6c000d2dec89d7cc1be660a92c003f5a7210303657ba0a),(4,0x67757657557,0x983a9944f86054bce8ed98285d1a38a06cdd430029d54f4576130032268c90860493c44ff500509e41da),(4,0x767667567367,0x3049de03beee3f4a61a37ac810f60003ea3f0d80214ba01c70cf801d5f441808d9f000297b4e4db6aae8fbd25620e4ba0a),(4,0x677577377077,0xd84192750707409ef7a600004cfa8226c001aaefd96d801907b7ea6df1b6242bcdd874d9170ded421360311cba81a),(1,0x777,0x8c45447c0009687a04db408bd3416)]),(3847680,[(4,0x960950930900,0x1b6f96c346704d4051639cc026b3dfeb906dba34d3503640dbf640050123f12c01e4ef70d6),(4,0x680580380080,0xa1b0000858fb51b6d828183780089f5050c60d8648d2473606c002543e69418845298000612d846c40003e28792),(4,0x953933903880,0x1b004aedf8f9332c02afb0001957204981bdf8022523fe56d05d3830011d65b0488d991b7a88100000c7bd820000f44fa6),(4,0x583383083963,0x238380601e00051ae929060015bbdf2cd0000488f9043b78a001d4bef505db8028bd1ba4600d347dd33c5e8001699fbd6),(4,0x935905883683,0x8d36180002c0f933abd05443cd36192c000876bd441da3f99a6c233d3e8b305ff3c0063adfa39b6d890009ac777a2),(4,0x385085965955,0x506dc942e400a9943d9a741f30539d296c6bd0a7b0cc418077b45a334300095cc00007f7e9201260c2f1286dd2),(4,0x906885685585,0x2301a17a3f68c4c7d2d439308e6b9b6660d824ff123cd9082346062756f00005cfe4c20739990001c4fdca),(4,0x86966956936,0x1b000128ff36d80f9c368e9b14166c02c0fa10cdc806acbf00023874e30907c812db01b6a27b91b22e19800424ec52),(4,0x886686586386,0x1b18041d600408b4d41aa6d9fabb6002051f415b22f8ed8d46d3a83b41a07db6ccda7f877365864c7306),(4,0x607507307007,0xd80011a7d1b00020e7f4cd803901ec594cf506001011cf267002375f00010b35024d80023db3e11840e173e0004636c11b23a),(4,0x537337037707,0x11b1b340e0002feec63e9b4543272e2684cd00194cd87e5361f67e00566ba22c36075ccb4b4bed9cdb3b607ba128f86),(4,0x357057737637,0x30c001e2feada3745c00366fa293601907366d200220df210886298001a779b8c1b28a08ba1f88cb41fa7b066),(4,0x67757657557,0x1813ffb66b600079de2d36d81400043927cb2b9f306577e00039f6a00cef9b80362de8b4d8000abbc96c0040dfe6e),(4,0x767667567367,0x6d801a57e9b60084fbf86230000ec3e5400317f6f52004208f9ae25a19b9ab290102ed0c0000a239084d0b9a2),(4,0x677577377077,0x36008a7afaad96d7ec001066900b9437e6ca0d853ee7d028c0046c95ff71b7b00649800110eb002d800395fe38042abf792),(1,0x777,0xc0329cec0d300270d78a)]),(3819008,[(4,0x960940930900,0x2360012570000492f35e9dbc6002383b18d40a066ea0284346a9300016afb04b1c002ea5e0d40ed870031d5b1a6c05b4fd836),(4,0x680480380080,0x5bdc86d9cb00a044db001872fe084b200006453d131338f9d1a3644d9c91a126c53bc79a9b00b89d812),(4,0x943933903880,0x361703e8d94003b57b84db0012c2cf610c02b9a67fd36036a0ff2a605ad73280110c02ba3efd911b162c62ec1a),(4,0x483383083963,0x10dfbcf72a03151e43549b6edb6ddb9b258ba5a02d84a83cbbe1360224613e8436dba),(4,0x934904883683,0x286ccd8f3dc3fa86a6c40d53859d1250644f5cda6b3219e83f39d40d46807232ce834d1a8421dd21781eb9ac00013535026),(4,0x384084964944,0xc860f21b2086c0003805e6a41b00003f5f73058aba126ce064078a79bc4c27d736868001d5f82),(4,0x906884684484,0x98006ac792003e09e49300f2827e6440009ca7fa4898182a8d1d3940357be019bf55eed437ee),(4,0x86966946936,0x180419efdb095ab61c310002338feb46c004c4f64894721ab3a01a2c1d0ce62309d0000cedf86c0315b000620c2026),(4,0x886686486386,0xd6026007e3df246101ad5d93a3920227f003a1fe6986dba10db0025de000369d0936c00014a7d920c0106f306),(4,0x607407307007,0x40c33b600c22f6e02c82757c006d3e00005dba811b8c633ba219b60095e9ec530c9c8db06aa48e886c25ed192),(4,0x437337037707,0x110bc0685b7bf10c2c30bedf314000a3597b1b0006157832d3f80010d7f236d0db90e56828801c0255686a30105bf5006),(4,0x347047737637,0x61267fccd6db000285be2cd800058e7f1c1b64e100138ae100886c70c25cd9c45db0c4c60c5d86dda),(4,0x67747647447,0x118adb6d9e632634628128f36e8b7f980004817dd980128f2028f9fa000b2da0adb08f73eec1a),(4,0x767667467367,0xa0c1c4dd8001a07d0272003ca7c8025dedc00d2da3e6d9401391cfa86adb00a8ff68b6d93fb6c0000d47c1200511cfbc6),(4,0x677477377077,0x194d3002fd6829b00d2e47933d324bc004d934a36c5cdbd31389b0023c4d1bb660248ebf120f773800588d8a6),(1,0x777,0x453e568000119af15015cba1aa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(3752064,[(4,0x960940920900,0x419ec01443bd419a360480a4e864c43eb218b401f207b54c10bd6bd99b001ffb000091dee9b600c7b5f74d240a496f9842),(4,0x680480280080,0x1840b209b906a6ce9f6f3a46db44a0001f7c7f1f91b690f40d3ea36c01b169de08c300dd14c79981787dd2),(4,0x942922902880,0xa00393cc11c1bdf31536d10578e00001447ba9b78b60282f70a3042d1e9027bf395e),(4,0x482282082962,0x203752eff8db429814243ee85cde86fdc07fa0754e0027dec3c12031d4580005ee6c12a18037717c0b9f9b76),(4,0x924904882682,0x860a49d2e420400515f144002b2f302303eef800332fe8e3010248240f816db00008bdfe8e0dc258af6da2),(4,0x284084964944,0x6c000f4fe0db6c002887b26c2405273676d41af2735c29133c86468241b16a662f5700096fc866447399a),(4,0x906884684484,0x1b06fbe003b2b00006feff0405d1ccfecd7b4f7ea180353ccfb1b6c03a8247a2616fc9d67361703e3c2cc01b57856d12),(4,0x86966946926,0xe1da007e99bfa204b0bd8900ce5800d8b50748600253fab28001efdef0c4113002d5e60da26808f3e7623b6f0028f72a),(4,0x886686486286,0x180dfde43d1040b9b51b0e90034a3f5280387b9d1481e60609d7b0000033978210d45af601a5b476),(4,0x607407207007,0x360040efd8c014d5b12944c20c82df583000085d8000231f66cd0227b1bc0c410cbc12bf022300490600047ef40b46d92),(4,0x427227027707,0xb036db42340027408029d780036e7b1281131e236d8b50d80c30780013b4721b60000bf4fa66c0175ae7b376365f9fa),(4,0x247047727627,0xd9d159b81b21b073ccb62990075a18000a6fc6306023eb000332e04c10f8f0002df2ff08c000284f044f20007dd7be6),(4,0x67747647447,0x8db251b6cd18421344b1b14d181c5427ba440042efba520dca4001f0f98208acabb9d2),(4,0x767667467267,0x13606daa608538010273f309980d81439be0019913e06c96c801f3534662001adfe26),(4,0x677477277077,0x3d1e4000aa0f12037486c7826f106e0c001fc5e3140823f7da3999b6db62db000018af9b3119170008b4cfc045bfb000163fc2),(1,0x777,0x2849a36e13878038e700024777a)]),(3850368,[(4,0x500400200000,0x4360314d8d356d8002593fc9b3ae37a69b000cd1fb14455d0c0db006b78ffec46e6c00852c00026178a),(4,0x420220020600,0x180009a1fc3600468be6a1013f0003c1fd08600f6f0fb4da228b70001ab7336c0125fdea6127f7cc0db0022dfd9a),(4,0x240040620520,0x4836d8938ae76cd9e61eb61fa2184eab5ccbc841af46ed4d8f87d51055374036f9202717464d3000117fc9e),(4,0x50640540440,0x26c0403bb005b8c56cb800084f8518017793d92c300fc2f78f118004d5fa360c19b77000251e3750c2f967c000335385db6010bc3d8a),(4,0x650550450250,0xc130b9b88db16491e86d0db5994c003497985b26c08a007a1f180001757122836001a6bf8a4001301f02),(4,0x560460260060,0x98855bc0010b778690e40002e04f8221b726050c9cca010978034e3bf1483cc03c97000054ff84d8381cffdc890000254f06),(4,0x402202002660,0x9a18d54600c257354d80d5060006f9e81360225f378a6c00de67ff25036d536cd1b8b000e177842e4f000241efe6),(4,0x222022602502,0x26c0502dea36013517c5cc316ee86e8d81645d800155477a6c0079b78ad83233c001c7721fb4c0d993bdaa7c990c000d2be4e),(4,0x42622522422,0x4300098f800021a7937b4ee33c000222f84400097ef3301cdfb7c8b71f3000022aff36db7c90864de001669e6610446c356),(4,0x642542442242,0x792fd8c000bb7a1b60075a70a10d81a0bd3dd981d58efbc4681b2361c168e1e49597aa03b5640e001dcb782),(4,0x552452252052,0x36c9c70b000a07fad9b495ac5743756ccbfc80006efff2815eb99ffc3980830f80001c9f8336d98400dc0e00055ae440493edca),(4,0x462262062652,0x10db43204ec90300002a8d8652081b6ff477224ec321ab36db1886c510801ddc075930000179fba),(4,0x204004662562,0x8c00d415e8d88000b1937a26331dc0078f77ad37e9b6c11be73c82000b334f24c283c60021c5f522f00f2182),(4,0x24604504404,0xd89357cc000113f94c293b64304d81acdafec846c5583000098fe0ec436e980fdb46e4da2),(4,0x624524424224,0xc10007797c4c198fdb609126800035cfd6d800460bf54d8021e5ed82db6dca6d80005497dadb60b12fa5f76),(4,0x544444244044,0x26009c66f8360118f60f9fe28360370e5fba80098c0f826c08c49733601128b0000445a4a24c5a83686c032df600257b1e4e),(4,0x454254054644,0x9b7ab40173300581e4641fe6a07429dc4ef9560eebc00b2acc0d340319678002d92f5086f510da1d8451ccc400409edb2),(4,0x264064654554,0x26416c32300053f5840259fa0104358bc936042c5d44011f02fa321c7f13623f380117643348ff460006817f4ec3663db26),(4,0x5664564464,0x60f7f180029d7d8d1b00394dee13600761e626c120049eb27a1b6f136db7221b0bc8d4f782),(4,0x605505405205,0x2314d178003a1fd3906004fe3f162180246300010d3420599a83b4cc9e4180af3c71ad9ee9dd3130d8003f23ecc0710edf01fe),(4,0x525425225025,0x10db60014dc7f6081805339f6288de9000420f844726c39f0289fc203fc436ecd03601a8cdf26),(4,0x445245045625,0x23ddcc0003047ba830c5341e5b3cd4379e80062c9cfc301fe21b1325700e203d4a86011777b8c8bf7801fc5e56),(4,0x255055645545,0xc18fdedc2dbe301fe20c0a577ec0361907b21400579845fe21b0782ce0003e9f0a6d8001387b72360e),(4,0x65655555455,0x36d8000d77dbad229b00022bfc4d9030e801e84886c2a531a3e6d00f9fa13005cfa3b36dca),(4,0x665565465265,0xa80411c1800019e778491d18001bf6fd13053af6f5d0612a666bdd36b12e70004fdc66db0000b2bc5a88bdc3b001ddb20011b3fbc901fe),(4,0x506406206006,0x1003615f6cd8179fed800131afa4335b8018477b6dbb3402badfe51428e80009adf0f900dd27b836d82),(4,0x426226026606,0x136d991800723bf58a0001c45f0b6db34d8060e6e81844f40000591f2481043506e48143c38001a3b75a),(4,0x246046626526,0x18600017cbec8306f00475e0001de74b9b6e1100be6dc000e5371a6c01a57fee6c014bc7c51001bbb57b39857a16ec6a),(4,0x56646546446,0x8204eec9fcc6c169e347fa21979400000456f136c1cdb00028bbf2405bfcdd055dc00e061fd614bfb006648f26),(4,0x656556456256,0x28027a1fb436cc015924c0005e9b99174be60007c77f42111c80003d379b9b000fe9ee5f33d0c07d501fb71000adf99e6fb6dc2),(4,0x566466266066,0x36d88d00028bc1eefc6000f83ff82804c017fa4801ec5d84db66986f68d414b060000b19f26),(1,0x666,0x4000fd7c0000815e6581e0231d807abe)]),(3744896,[(4,0x907986982980,0x2c9f00792ff110c010a5ced06da399920c06644e0000cfbd088d8005fd47910147b200002017aa60a35f6d85036db96),(4,0x87977967927,0x9b000df07c93e7c8001c1ac000088bc14a18a61523f626db001076cfd20590e7ff94c025dbf9926ae0101f9da),(4,0x887787687287,0x1b64a00abbc0010a3f4a6051af800eaa73e8db00546347e232a6c0236fc0002a87ac25a3a000058af249806734fe1a000738ff06)]),(3843200,[(4,0x960950920900,0x6c149dbdf883dc80045eff4980c0be00017c3fc4c1f46dea21b2ef945be77894af21bb141b086db2),(4,0x680580280080,0xbeae40000e2dfb032de003c41f62cd8a8c76606a05362bdc24640c20bb44020cf00aa528fa26433fe007cb6e076dfa),(4,0x952922902880,0x1002491ee0663331f18002c6f3d500509d2d4dbd48c007a2600010c9e2a3630a79800661c75226a6436c4c3f61b16),(4,0x582282082962,0x86c00034fbc910c0b93bc89b41c39cc3cc027a4ef66c02ebb88a1b7c982165f0002687a0180e8b98a),(4,0x925905882682,0x87a76f00014bf9230002ed90f344332b71f618a0db2664736d14a9b20b8936db3116a),(4,0x285085965955,0x6c35d6a360000d91f0730aee38002c7e56db0052c3800024d7a2203a15e006e26af53607656179b0dfbd38402e4945e6e),(4,0x906885685585,0x403fcfc00e5ba78b500000d7ff350c0001f27a8f3f4709b0053aefa3b6d8001dfbfba8234b003a2d016500e460ef6),(4,0x86966956926,0x236820303bdc26c279b0ea24001fc57b1730c0014dfff0c00241fb66886cc8a0075006c12),(4,0x886686586286,0x1b006fde0001277d9b809e72e0000871cab6469d9a2092015523fa43900b357e351800db3d53600320f00020b7f9ad824b1c866e),(4,0x607507207007,0x111d67801e8ebbd230cb713ccc688e4376019518004e3e34506016a42f16db004de55e28596c039bca078460c118023d7386),(4,0x527227027707,0x80f21743c360eeb74126d80ffc7200301915c002bc97e0f4cffadf000d5dfce928304ed1fe9c98685e8fc80062b7b46),(4,0x257057727627,0x1b001cd7dead739815e20f7cd305cfa373200c06076221800b65ec96508dc206a9817bfc208000c37f9a),(4,0x67757657557,0x8db67b0623b0000cf9decd858ce40000971e2fc133f87e505bfe51ecbc102f0c3fc61ff43566d82369f1996c97800a37fc6),(4,0x767667567267,0x4808138d87a6db6000fc83c531d30bedaadb00005267fa28c68009f11cf8302d54f64db03297f66ed80180f436),(4,0x677577277077,0x1138c1b16400005c9e29b007e34430dc99e0003447c98c1b800099bc9bb003cb7f72339412ce0019a9d0b0053fed6),(1,0x777,0x61b6ccdcc3337dc0003a1f5a)]),(3769984,[(4,0x960930920900,0x4d0a0ad90e42800017870000216f84a0c0001623d8920189b41decc0c08ec0001e4bfd0401266c000953a55c017e1a372b6d82),(4,0x680380280080,0x141b6e103e7d1da63a13a19ba0c02ee9f689025a3991b02beef3f101fe263e0bd2480f528ad08029fa180003a3f7a),(4,0x932922902880,0x11b67326e673b0939d141b114005a7f03c9a1812d7c008357f24460096efe89b46),(4,0x382282082962,0x3703bd886f2874fe20a124077226c006f7ec4a1801dd05eacdc03112b000074fa03b6db349b6c6c003184fba),(4,0x923903882682,0x36d800549dbf0d803095efdc81e68e0025f9cab0fb9f00018dfe4986c184eb57536ce096e8dd10db331b9cfa0982),(4,0x283083963933,0x6db76c2bb6c00203f0362313e26d95333ef0b91800464fc9436db221b600163feb90600042bf9a),(4,0x906883683383,0x2000b8fbd1604f0e002193a9480124e8d9adb0004277d26db0081af66886db568803be7afa2936049e9fd21e),(4,0x86966936926,0x21b6e6c001c6bd936d9bd0000e27df38c7b211832434b494dca6c5533f90d8c814073a6c12),(4,0x886686386286,0x617cda0c36f988d13e405cf8af705303647000ba0e0443000e4bf26008a580012076b360057f38fe360e7fee000555bc0e),(4,0x607307207007,0xdb6d8c4256f12403a138003d6e90986c14bebdc08c0675f0013eefeca41b05daffbe443a029472df23186da98506e73a),(4,0x327227027707,0x1b0777ecd7e1b000f709e2c834f2e7866b720141ff93e19b07ea7e9e6613335ef60cc1c88f94c0bcbe000905e2e),(4,0x237037727627,0x1343c7d6380800320f048db136d926d8554db9831b05bcb6000f44bc09b000ba978986d9a),(4,0x67737637337,0x36dc930b4d85ea4db6c0ec044b5bc0007497629880159732db00d29fc0000b9fa5a4557157bc400dc67dba),(4,0x767667367267,0x506002bbe936c00b1389e687d9f005fad09a31ad07800572d854180db26809b358002d9e8c7886811ec1c00684b800011a7ca),(4,0x677377277077,0xd70e00ef3a1cdb00d172fc937600d8558e454002b775054c37f600b7bce88028b30001f4ec3b0b3fd80eaf5ea70bfbeda2),(1,0x777,0x68d680071ce0001d63d124be80090f9fd82)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(3782272,[(4,0x960930920900,0x1b0042aef41136f3144602e97a802c5773003ac91f071a57902b8ccbb1a941b76d3036fcc363c6df800ea17f12),(4,0x680380280080,0x404eba80001e8fffc5011d6c014cb840dcab125f16000293dc0160a70f8003ac72192900b1669e50de280ff0a06000e811f05b00d1aabdaa),(4,0x932922902880,0x2ceaa558000e6f996c53d022dfaf302142f68618002bbf0526e49aad19a6d8000dbfc93bc301cfb21c2),(4,0x382282082962,0xdb000335bece2ae7b00100b91880960fa1d980786f000c5b7d261ea4fb6699a212e01c1d44fba00188f82),(4,0x923903882682,0x4001fae000109fc9b6c17e723763b6c181bf7ccb00266f0003d83f9300e27c043c17dca803027444d17d3ff90e01e455800041e73a),(4,0x283083963933,0x180732780007b3be1b6076272000005adeca0477f07257fefb2d8c2523604abefc0002c0e82edb0000cfbe4910f30008a19ee2005402f56),(4,0x906883683383,0x50dbb60615ec000cd8e448d802e37b64e77730423506fa2606a271ac05b7e34da3bda6001385f21c2c0044df6cde),(4,0x86966936926,0xa001c6b30f236000216f1736db033000022a3fccd80542e574a399b0085a73054c0472867aa),(4,0x886686386286,0xdb000cd1fa9b6c0001c9f9a6c011e987a1b60103283e99418034a8af11830029daffa0406f8c147e3c00012f7aa),(4,0x607307207007,0xd8089f9b7236009efc00071ae405307080d1c2219246db2200f1bc048e5fdeac803fef8000569fc8d80f1f3f0a),(4,0x327227027707,0x370274d2b304587e67d028c1805dcf948019df9e2c3a8f01655ee02a8016eab611c21b6061007041073a),(4,0x237037727627,0x1360026c8fe49419bd3601634cf75015cdcd1f41931c2a5138063be06d06c000469f6b73214ee3ce86),(4,0x67737637337,0x61be311166431736c482cd7c0b06039bf6a8c02c69800c839080080a95eee6a0575d30010c2dc00d90929780006d1f22),(4,0x767667367267,0x100813a191b2b50f939111b76cd1a2e000dbfa5313db7800400fdb961a1cd99b6db3362cb372be),(4,0x677377277077,0x6000c4efa328324c51df960340893db0009b27c336c435b3f784419d0df26d8048c2c00016bb30e79b55a0010e2fb2),(1,0x777,0x1842ef6012e845c060818e0040538de)]),(3753600,[(4,0x400300200000,0x20860d1db622b1e40000818fe3e6c02514bf25405216f326488f40000fdbf4986c90be64a09000014b2fd1f3f4329666f5f22),(4,0x320220020600,0xd81b6f077bad822187414db0087f9fc5172602a8d4000009abe9286c003c85f050db26d8ea49be6746d921b740e06),(4,0x230030620420,0x2011f3c0016ffb1805c2f98026c0027ef95b6005a87d12c73801042e00012d1fa5c00214fc690006e6fb367f21e4306),(4,0x40630430330,0x336bc084b480f131194f8f1be9b0b62a6e92886c92360c39fd8000106711803f4600070be242113d6f339890017e31f92),(4,0x640440340240,0x4d2a0bc00149e60ca18009d37a261abf300204dec5086861b4038403000567d051811f87d044601f4fb66),(4,0x460360260060,0x30499b44315d86002b2e66c80f0bf002ac2f326003bbe000169fb2300e77b0008cbe8408206a54ae24c3c85a288600149faa),(4,0x302202002660,0xaa3980647afe885d31e047bbefcde2241001327c890b346f53060099ef133621bff981883fc000a36f8a),(4,0x222022602402,0x6c10184e0360735b80018f7131655ec000c5be0604cf70002d6e466c1d1461f60b0adc38404987e9e86c4db00b7d700008ada42),(4,0x32622422322,0x30041dcf606db4504d5f00009b2791b00abef4425000e2ae230224f6d52022f1c0018bf853806ae579de),(4,0x632432332232,0x1b3328d80135239940c76e43b4200af219fea4151aea0e5a600654ff853003290fb78860108c3cf636d8a),(4,0x442342242042,0x8c00c51bdca0d3a61f4f60f9430251130001da5a43e605b2c30191300b14b60001fafb049986c615cf9a2),(4,0x362262062642,0xdb600ea4ebec600acbde39b601bd4fb25836db311b1ad2b07d056c0345ba0d36c0007fcfe06db66e),(4,0x203003662462,0x1b4e7ffd2b88d80203fd926db6c5a6c06affe00009adc6a6c1e8c6c000680d8750db6a9b61002b368d8636001f7700004ecf16),(4,0x23603403303,0x461484cc001d3cf98c77d780838eff1943000a0117b36119e7000737d0288c04980ffe44001737dc328614b710e82800f318001cdf6a),(4,0x623423323223,0x20084bdb1237ef368167d3f416506e9b6004c7d20c4f2bc0593785eecc801f854779c464aeed6),(4,0x433333233033,0xf4fb0c002127c8db09a7f0f0a6c11c71ed0c03c12eb5b018b3fb94223b0de3cd8a107b1fd8436d9a),(4,0x343243043633,0x30db276c08b73e04405030fc000602fe0b601f7537ed366516590f98463cd8a180a0746c69be0f0a),(4,0x263063643443,0x1b00c0bef80a2328000581fbb4db07293b8421ba301f004fa05e2fb03fee43f48db6288001f637ca),(4,0x4663463363,0x28781cb34e8895e6cb031360056d079ae1334ab800049c72b36000443f0698326d89b04484c001d09a5a),(4,0x604404304204,0x6106ae0021cf42518047dce804423731a025ebd490180ec3df94344db268afe608fb6003cfbf46),(4,0x424324224024,0x100004b3fe561b246cdcdc9001ba4f7a8c36213ae43219b5a1d3926c56db0f741df62),(4,0x334234034624,0xc24fbf00042e7b0551b668eaa72000778f7fc44b8eb5b6560426e43e80176f1300002dfe15b0cc698e00099ba1f1902bcbb4d856),(4,0x244044634434,0x369f80abefbcae0d77460000533fb71bbe73b4430452e9840cd35dc1b00083760db6d420caad806506d93ee6cbd06c1607481c2),(4,0x64644444344,0x60000b1fc4400cfeec4db60008499f9320fef1bc20649b0ec12fb26c373fce89079000839878bce2d63d801679ae86),(4,0x664464364264,0x8ddb02ce730002bb0e24db00008daf918332f0007297fa6d803d4af71203c5f0030047aa506020fcee4e077736e26),(4,0x406306206006,0x1b622281a4d2700012b03e9f118597d1f5055ae50370842833f1d9e786d80404fd8b50dbd36db46),(4,0x326226026606,0x1808e1cab068d3b92b3f80425c884005db801597314103600027ef91499a334d8044aefc0d811c4b0001aef4a),(4,0x236036626426,0xd901d830de54c1e938273a200487eec30d831ff5f60e6c0336efeaa007cfcc911b34ddfd8e377836203000109f22),(4,0x46636436336,0x6d801b30f8541801ce5e7cdc90300bdbff766c060a0f212c426bc0079decd401983e860941b0000bc3ecd813afb0001d88792),(4,0x646446346246,0xd8155c73c86667430660d22fc0004247f1301d07d742dc3bb20ef33a190a8bd1b609825fb84d93e6bf12),(4,0x466366266066,0x8da808092f8777e2a18281d409613df414db6e48db044906800341f786d80798f406),(1,0x666,0x506dd2db9277eaba5a)]),(3851904,[]),(3838472,[(4,0x960950910900,0x6b520d83956fb0a88077434002065ece21b6c0001e378adc5434bee571fdfc800214660260227d816),(4,0x680580180080,0x8dba4316b78cc0923008d5e32800b24d1f09815b9e000644d30da6b04935d0295b320001bb7ccd800f1bd9a),(4,0x951911901880,0x1905908f90c9b085be7bf0d33309f5a3b0c181097ce56980deb10fc4ac7f00438ee68210b5cc00115712),(4,0x581181081961,0x6c3c8cdcd2da329c0002dff26d80848e85b007b1ec3228193b4125d8ce149aac2f81e000807fa6),(4,0x915905881681,0x1b4f54bc001471c26d9e71d4682a027ff4406e6c39bb801247d028f6d6008cb800107f30111b7085cb90006ac7a9b0d0ff7dea),(4,0x185085965955,0x1b000045ef140c8958003d8fa3bc07f88002b2fe2dfe219266c7d8ca0c036f78002383da84cdb00980f0c300023875086c02c37d7ba),(4,0x906885685585,0x331cd9d6639d30db1942b37d0b601104ee66c13daf7dc1ab736e86d5d40000347f8a4241d2),(4,0x86966956916,0x36a0d7ce54c682d81218b8595fcc031eb21aad80026d3dd100601f432211b220208c75397eb992),(4,0x886686586186,0x3f77400ac738082835fd9a5627a1d2800eccc000ca8ef4dbc0586fdd26d800356f073c3312b9cd803add2f26),(4,0x607507107007,0x323a1b40001d37e96d817583a11860064d7fa646ed2830bd04b80680cb5f7ebdb3402ec3ec8c12786c42),(4,0x517117017707,0xdb0b7658b8020011699fb39860341f684ae6c38493e5801773bcdb0002209f0c436c0093cbfcd80179ec0a),(4,0x157057717617,0x18809e006d9719a001565ec130a00e8d99140ec0e8cc29307e1bd8a6db34e0c001607d060d81ffb7732),(4,0x67757657557,0x340001a31f236c004e1ecd9b600cfaf39000421df64c03f6e8621006dce000e135014db618c40ee044201a23f8000511a12),(4,0x767667567167,0x8626db17c50669836c1eb09ae886601674d0d440149406c1261741c88cbe99862),(4,0x677577177077,0x180400e0002d6d31607068b6111f62c0266f192b39ba4829dcd41938401b6f8002b07f629a230209f02),(1,0x777,0x6db436dda)]),(3850760,[(4,0x500400100000,0x18c3ef35646d130c2ee5fb78b60a31edb36990284d853600b47feb18360223c4fd86fab00434e76),(4,0x410110010600,0xdb7c6c00d35f942000943d82335c086e000294d887860021a10fe4079260015e399a440746000ff0f450c01378f7da),(4,0x140040610510,0xdb31a030c9b05f87c0009fde895d7b129349c001577b05b63d3d5b0cd231d41c1253cdaa),(4,0x50640540440,0x298fd00007fbbdd9090324d800224be2e6dc2081b66a0006e77caa1b686d829f8fec12),(4,0x650550450150,0x1b203ab469da6c60a9a12134e726db54d3983d9fe000cbcf626db6ed1907c27e433d8a),(4,0x560460160060,0x40a9307b4540033245fca5808509cdb14506828000133f924de91b60e),(4,0x401101001660,0x309cdb6cdcc36c002963f93eb736140870fb5e40777f207460fcd7d92406a7e441fe9f000453bdba),(4,0x111011601501,0x184f55f11b6c5f0435f2a26036ccc0deaf30536f510c016961f1541860081905e6c002e4f3a),(4,0x41611511411,0xa016561039100517b0009c671b9826057b62db6c00239af84c0b1661403524130057a728e766d801b455fb4844e),(4,0x641541441141,0x906c000a81eacc8525f526da37de6d0598c40260010e976a7409033729b60019e3c1303a1e8dd194ff0a),(4,0x551451151051,0xa0c0023bfa3ad1fb219b3410c8b99802d81557c002c09ec9b009e4b9dec2c73c0014b1f4d8550760f53806c5d0dea),(4,0x461161061651,0x46000d81f2278700a53506e90076aea5eb7a31a324db644008e8eb53000b5de41d4712),(4,0x104004661561,0x1a76db2126c82833790c4906023a8f629b506d56c3d04200cf4f80005b3f6a41800fd3bc5905fb6f2a),(4,0x14604504404,0x8c006cdfa18298e61ecd1019c539bd83a4db72844fcdbac09a83db5481b71f81b6dea),(4,0x614514414114,0x10ca0fdf6db709c1e87db6056db6ede40aab7507440004bf7fb40b04e348c0003e4f96),(4,0x544444144044,0x4606bbed981f378005faf74f043d1300011df9d20c04806eb4c3c96004e1ca72cf991d1131799590e1933c600857f3a),(4,0x454154054644,0x118666b37c000fcbd2876dc0823b0e886067b3f9d2906e936283187ed081275bcc88c0487efcce00022fe0001927f2),(4,0x164064654554,0x600b72facdbd6500470e35b6c2a4aae364da9b749e80f63999b05267bd6),(4,0x5664564464,0x396f4000124f9bb60149fbc62d5d41a92c5f982236dc800605f74600e84e000827d690bd92577a),(4,0x605505405105,0xa1b60886008ac3d1237a40fff720f9991ce9800829ce20107ce000ddbc884001357f2d600032df00004affcf01fe),(4,0x515415115015,0x4c0004297c9b6dea6c0024d7e3e9a803cc1afa59b644c158001cd74c11fe903306c302eb5e506280ff368208601d4d00b41f1a),(4,0x445145045615,0x11b64081b0003a5f04db1a3052da0051b7c603fcdba1009fe6e67329c3fbb2004abf12),(4,0x155055645545,0xdc8153fdd4fa0d76c00299f7f3407f9b6c0af5d729b60882fbb5140db0005b6bc8a0d800fa97eafc21a840005b7f36),(4,0x65655555455,0xd83b779ef446ae60425edbb6045be0013eb818e95cc04094f307200ad43de4dd000829800455ee19b0003c5fa2),(4,0x665565465165,0x32dd86d4c179f62236418b7c01255bc9087e6c007fec00022efb646001a40791151c38007e34c701fe),(4,0x506406106006,0x6c03fa7b5624f5e8ed3600985ec5366e800ba33ffd5a06d56a1b1e641be34c00b269c8e6b05c0000c7bc057df1866),(4,0x416116016606,0x1b055f722c4563f00017a5f8a808f23d24c000285f54dba321c512cda068cd405b3eda2),(4,0x146046616516,0x4003903f420251ea6506db0963c01a7661c9908a786000bcfa1cc3a13b838630048be00e29cfea41b06),(4,0x56646546446,0x301d2ee0d8315e86c1e18376610e89edb048d80019d7e5602681c6cd802caef20a1ab002a2f9a2),(4,0x656556456156,0x3609ec1c000483eb4d50700115fe2c8c01813d0e6c9f6f003047339b333e746e50000080ff59b15b41c26db03c19dcee),(4,0x566466166066,0x9800e0cfb834e833afb6e249e41b54d805667a108100e538e4113600a9fec936da15f094e86),(1,0x666,0xd8039e0fe6b6008a367da)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(3704328,[(4,0x960930910900,0xcc2dbe000369fe0407fb5cde26802422e003167b08e841d0c00335be09b6000445f04606fbe009dc6f9a1d5e437ab670d506ec0a),(4,0x680380180080,0x6481812b3a317f360097d3e0e40c28b12fa064935780a2f90000221f78d83f80e0012f97022317536b6118a85ea6),(4,0x931911901880,0x1406e52bb162113b218311b0165c7df08e59cc00398bf49b704f06aba851b6cfc6c4ddea15ccf0112cfbe54acfe419be),(4,0x381181081961,0xa0650fa017adb00449ee1e687a6998004087d46db14c480d3ee510ca064a1f12a18061bf0001606c7a96c1d0dda),(4,0x913903881681,0x4836dc9b6a918f3655b35fd8430e6751b81741ad19cecdb7ccc18470000461f50c25a83a6),(4,0x183083963933,0x81b68ed8019f03eacc083175888b1c9f6ec4db60c7cdf1121ed8009f32e24c1131d800109dc8610f2f000c0df9a),(4,0x906883683383,0x198037bf1dab07c3682c804d9f00804e2f8014961f47286002100bd046cd229643600488f909fb6001fdf0003daec7a),(4,0x86966936916,0x2065ebe036c434acf8931458b472cc5dc4fc8e70703429ba333143d7e0003edf14d80f3f9cb21412),(4,0x886686386186,0xfd6d0000102789b68c4c5154e9093230136df9ca1a2390c0809fb700060d90e9a6d0143b5e0bdee),(4,0x607307107007,0xdfb4600047f3fca0c0020cf9420000145f99008328f6ed4c00b1847bb42dc403d8ef8000685c09c2e85baec22c10e8b8000a23b026),(4,0x317117017707,0xa0015cb811e2ec3847e7b00445d0e50027227629846dc602146f808cde04da80660b29d046c6c4b7772),(4,0x137037717617,0x6c00465f60c003167b5860df2c3423a1830f53edb55b6c1361f2efa39a0073d3d792),(4,0x67737637337,0x2075be30959d0f11c09cf97060019e7a311b004bb3e2542e436088c00d9237f1e0d6d3f12),(4,0x767667367167,0x36c8c2b696001d69d02980d35cc294080fa314c20a338520038cef8a6da4230131870a),(4,0x677377177077,0x30818b5e9fad4d9320050bd0a8021e30005eed83726d808c1f6ed98124002c39e046da2),(1,0x777,0x285f21ad36a19829024f0c0051af3a)]),(3773960,[(4,0x960930910900,0x26844fdc0006aae843028af00211b3d54cedabd80360414c57d94c14253732db6c9000b84fd23013546c12),(4,0x680380180080,0x13000101fee10d826d8124e2af336f03c39bb9c8000745e86d83b9687601360195751014d19a),(4,0x931911901880,0x50706d86a93600118f6809919b7f7c00c57fd30c20223ad203b57ba6c0163fb4441490e43f34000308f96),(4,0x381181081961,0x1b00a331e86c008130001fed804d8002537b7e350e606b62698603fd3722354533e60201227dc81f08002bcf0a),(4,0x913903881681,0x6c8d446da3cded049d8bd26805f94fb5ce4f9b2363224f74b6db661a4380008d67fa),(4,0x183083963933,0x1b01646bd29f64c031739ba6db85b082a4c002369e978c02c1413f86490ac00bb9f1214006e5bc000738e36db64e),(4,0x906883683383,0x3e56800579ea0807cc000226df14de0a586fb8cc3b736c008e1c641f89f9b147e1c00cb7df0605c02a0732),(4,0x86966936916,0x6d8001337fd0c1bf4c47079140204f78e61811c3bef020020d3a120abb9da46c4fa05d85a),(4,0x886686386186,0x20871b84db6e99834c2340680a6c009cec00028bfa7600e11ec1b3052be70c100003e87e2),(4,0x607307107007,0xc30212e6df0a1a04b043f426834029e9f8000a99d23062e61e76330036de000268f9214a9600303e76e5003e3e6c62c32cb9822),(4,0x317117017707,0x140128ce41e2e03b9e84d8008effd280715de041036d8db7e99602c60d1da10c00160b7aa),(4,0x137037717617,0xa81ccd6021c6a04c80b647edf9a5de34db6246c0036ff073042deda3740a0f7f356),(4,0x67737637337,0xc110e8c8db0002f75ec988f71b04cc0016cf9aa1803ecfdb44da0ea9f63908c300742779012064366),(4,0x767667367167,0x10d8000bfff536cc5260a3a7003dff4285033de2c6e34dba08da97f11b6c1f30c00df7fe9b02aebb16e),(4,0x677377177077,0x9132814f4d8e64f6c06bffb148432ab8ad72321029772f818084ec00221d8e7320964c8f608c82e6c00fe05c8e),(1,0x777,0x460b536000d3b4436d9a)]),(3716616,[(4,0x960930910900,0x100c3bd87612c7e602907b75d81080078fbe2c30001ab7b68cbab98000ec3e5c8001babda391b36),(4,0x680380180080,0x20189b80058ae665060068d7eaa2812de9501de37a1d2200a34f0004ed7bcb76e001d70f26583001be97d5b09f0b99a),(4,0x931911901880,0x236edb0c0003fbeacc4bbd19901fef017c5ef86601fd398c4314c0871ccd2d5d18a),(4,0x381181081961,0xdb42001a17b6098153273025b7c84300031ef56c100001512f44c131fe6e23100a0cba22),(4,0x913903881681,0x10d9980b89800419a81ba60da3e00133e8e0db64a8000e106c521bee40012e7f64db028336),(4,0x183083963933,0x1b600323e7e9b6d99800ab5ef9c436c9249c86c002b7ff8b609f5c004c7c6cdb6f96c1e0e2bd8a),(4,0x906883683383,0x360baaee74580194e60023d5d88509c800078de22005ac6f34c9e4bc004b27468cc306606037800465f89340d8a),(4,0x86966936916,0x10a0c914368f438300336db6d56048dec203447d68c019447e2684601d3e9ad322dd2a7411b6d5a3f6ec42),(4,0x886686386186,0x11840fcef8cc456db00001dcfba3000c6ff783ea6c00e57981a6dbf35498757711402bc6b00a),(4,0x607307107007,0x60106f29b01ded05e49e2a343d04601788c000783e45a685b4704e94c0a5a380010a762880035e78a),(4,0x317117017707,0xc037ff811a2c0fb404091d0cd1c1bc020022df7a19c411cb4606c022e83fa98ca1740001e2fe0436ee),(4,0x137037717617,0xdb453ba600a318000fc6c3b9b6ddb006d1e00031b76a6bc4305471d093000b0df5318cb9e000c03f66),(4,0x67737637337,0x36db669b60006b1fc530ef0dc189803dff1220001d3fa88c510dbaf02960ba5a),(4,0x767667367167,0x628dce6cf60470c872cc0683983adb729402f3fe00242e73283695769294300026af920ce7ae),(4,0x677377177077,0x2800a186000241690601e25ec536d998029d78000b89e888db290997f732230040fbc446db62e),(1,0x777,0x80577780023fee760088bd8a)]),(3786248,[(4,0x400300100000,0xc0bb9800bb74c186dd36dfa8dbbcd8007f7dfa081fc00c19f8a283000be7d1b6c00347fb06),(4,0x310110010600,0xa0038be0010268a46de39882f7992d8c66176a24833b8bc6d866880012bfc148237b6db06),(4,0x130030610410,0x28601c7eef736037fad8942a8361f88d0011c60e750641cf8a00f947c002d05f9a6d8004a4fa36d92),(4,0x40630430330,0x1811c5ec4400c8f13ed0c2077854b88800043f7bbcc07aeec327d739fa3d8f609040c011963e9e),(4,0x640440340140,0x46d801241dff363feeb7987b36c000a807e2cb7a1b562831366023ff7e7bdcd80c957db2dc4f5dc56c3a),(4,0x460360160060,0x386db2e000b2bbd600b7f85203260f000064de06c002c07f17980704f019eb81e0b0281338526d2506537528005af7da),(4,0x301101001660,0x103acd801085cc61fa9b0348379603fcdb6f931c15afa1111802ac1782db6d92),(4,0x111011601401,0xc3000089fe8d8000b1bf8603fc40001577b840af0042dcecdb600020df930432f000acba015040005cdfb581979a12),(4,0x31611411311,0x21b6010ed98690f6e49d00a6a4389cd0043c6c129082622e14db00449a7a88132001190f82),(4,0x631431331131,0x60887c000581fa886c002f2bda23bbec3729a04584df5b99c456a0c8e33f8580022b71a6c0035ec791b0791ea7fcd01fe),(4,0x441341141041,0x23000c0ffca1b9717cf40070df303213e86df26d803da41e462b26c011cd746880ff501a07bd8a081b06),(4,0x361161061641,0xd0601d2e61a21b6e591b6c96c0a32bd1a603fcd8276239f06d800fbd3c1233193b0006d3dc60a7ab8001b6f21d2),(4,0x103003661461,0x80099fa0860000601f9a6db70e1977859b857c0b00090b391b60295e000b67b9a86db7240050fe66),(4,0x13603403303,0x576c0378e867c802149fec108a3c8606a015aa4c0010f2d2d88deadb00c5fc0006a3e29422329ffd856),(4,0x613413313113,0x19dec78002f06fc6f443d3460c8d80006bbfcff6c0031b8f1660e7da6086db26db000d937f4d823e6762),(4,0x433333133033,0x136dd6c45e33d8044383bc507306ea80618b98539ac3cd8032ce000773ecd1003335cea004a5f5a),(4,0x343143043633,0x36c4545f000293d08d800d25ff34d2031d2ce39589ff9b44c0e52d800029ffd9b012bf894c7ace6002b41e774dba6),(4,0x163063643443,0x1b62c8608744c000743e34db0005c9e6600813dd3a86a7433081b7e6d94fc57324a1c860d90004820f92),(4,0x4663463363,0x8c002398fa28021d8df8864dcdf3fccfafbd80011a1d02b283ff149fb085c1d72b362fe61dcb60034267d2),(4,0x604404304104,0x181a168e4a0d8070cf671a60fef9badb60037bf06615d7edbad16a873000754ba3d3625d93001b19b81218ab3c6016),(4,0x414314114014,0x26219159c680a6ed40d3e004f57355b00e40d84360031df8a380b806cef323041f2e0005c3f42),(4,0x334134034614,0x4008e0b98db66ccd8d780189bda3040a9ea773886db160a27d8c1491c24a3c78146dca),(4,0x144044634434,0x30047bfb64c010d0ef44000a0ffcb0b3380053abe1261ec62e55b0025bfd9a40503cf0c76964346),(4,0x64644444344,0x6dbd5b0509d0000d11fa64600628be4c00927dbe74c03200ec634076dc86c8103001657a2d8035dd836),(4,0x664464364164,0x1900369cc18a0000be9e89809cde60ab6c00a38f45401b03dc8b71f43964d4436002311f9a),(4,0x406306106006,0x4363d719f3013601e4bd926068d6c5a44c1986fcc16ffb6c8a0d0c0c3f21ba),(4,0x316116016606,0x2108739c60001ab75904457368cdb2ce6d7e436d800170ffd7843003494fd42b99bc0a98fde3982600c371e8e),(4,0x136036616416,0x286c315fb8d63995e002e678d11b034268fa8da031283953103e6608ea0db5738d3607321c80a813400b07e66),(4,0x46636436336,0x1b6c0002d3f368d1d4b81a301cdacc002a6fe436e58c001c9ffc9b0047efbe4d618a446996e8ce),(4,0x646446346146,0x284b38256d11ac8be0019bffb71fde6dbc0800acfe000550f424a05013d9c82800198f8920c2ab9e2389e46),(4,0x466366166066,0x621a983a97ec7b9a2083bd1fac06683000227ef7cdb9302bc74307e6c001279ec0c36004ae7b46),(1,0x666,0x6029c8ec1adb01746732)]),(3838024,[(4,0x960950910900,0x1b64210109062c2074db7e4784600da84a6c23778002c1fc0408e1fe806236d839b6d8a),(4,0x680580180080,0x11007909100b58682904505801079e9e492da060c98f191cf481bd18059fcf1ca0db876daa),(4,0x951911901880,0x181761d9812e30019e73f63a67cdaa2f3fc0e0a5d019b6c016735eaec0231d8566c01e5fd6071004748d01e),(4,0x581181081961,0x40003fdf46dcb100a000080007e34244a3f20005af78a9a29804078003fdefcdb2ab8b3e846),(4,0x915905881681,0xdb93032298002cfe669b00afd9f83158a6f6c9b2cc35e84c8d9a6218b4a1d111bd8a9a2a),(4,0x185085965955,0x301d718003a1f45360d825a862837a0e002ab9a60419e6895cf46c002c2fec6d8727ab7414db01bd6fa8375b6dca),(4,0x906885685585,0x4da980aeefdd3086d1b601019d255806cc68edb7a9c602c31d20a7b0728fb7ee),(4,0x86966956916,0x1b4039fe80f6d82a06d14e60ccb9b0db2421bf280124affca10de9b0016afa2),(4,0x886686586186,0x300de7ed81b6c936401c5c1e8450c01572df49b009274d5b28c8af44b36019f7d89b00ac36faa),(4,0x607507107007,0xdb622e0cca0c11802147466400c6e36801806f8fa0220894a213080936fd1836f5c86c3b23d5a832),(4,0x517117017707,0x36c0594c0030fdd01c581b4610c0148dfecc8149b7a2a559f3605070a83eba02b001fae868257f9076e),(4,0x157057717617,0x6d85a9bb078332746c960e4c36c922bf00e134666d1034d85421b6ea00c57df82),(4,0x67757657557,0xc0002d5f91b6d2eef51b1cc50006c77e28206c057d70839360c435f7acf47a3031ae4f208cdb0044f6fb08dd940007fb0c006),(4,0x767667567167,0x932db8e9a460923f455b6d4d801c4fb24d805ad60006f7a79372c4300012c79a8466e),(4,0x677577177077,0x4600965ff759c702d468a9e7ad7f30541b268133643106fdd0c930db5c00949b0eb60060e3c9e),(1,0x777,0x6dba8d9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(3850312,[(4,0x500400100000,0x40176e000fd74812ed82401313c0006d9f4220c6a0fa52236dc060c8c40f4566c021c7840e6060fbd9be),(4,0x410110010600,0x902005307f432300c5afa25936dcd06d1180125dd3db011598004246949001faf68ec0192afd2),(4,0x140040610510,0x3209b40bdccf4d48030be9f82003bb73022c803605e003d49f0281e7c8c19940003a3fa2),(4,0x50640540440,0x204da37088bda30459e3d0d1edb6a9c7315d8001156982013d700250e968860162ce4208db55932da72),(4,0x650550450150,0xdb60629ee88610a7d405502b386001bc6d00ade808ebe4e60a69b408681955e743260449d0046c18c2ba822),(4,0x560460160060,0x4c0aaff6c89804fefd419300bcfe8050376269688d92f2f1f5c8124080c5b74c20413698059fc80a),(4,0x401101001660,0x60de18e033470cd809deda851d031621b83382ad408518e86acc126d76046dba),(4,0x111011601501,0x81f200d6fea18f600fc2d4158a16057e364d396db94c02d3f7680cd1e001241a7b2704af56d072),(4,0x41611511411,0x60b85f20000463f0886a9825e1a43613af3044b36d83ee67a3290100002bbf430291b9026),(4,0x641541441141,0x3501b3846a1274a39b27165d37a088a003a020720288bf8080f0203d40688b4474d900c968e3060020cfda),(4,0x551451151051,0x50dbe1a2d90dc26c28dfb1835e768021c60e409122e8c006e3f60cdb00c5fa12506dd28140a8fbee0e9e),(4,0x461161061651,0xd8403ecca01360004aaf34d800833e8b0e40740a6c6f65a00014cfd4db5974b8d844db01a3da7f9b6da2),(4,0x104004661561,0x152f506000221f636c0e8f1e421307d273160792c0052f940294372200b2bb9084436d060003247b66),(4,0x14604504404,0x1b00397af06d8ac07e439480160bf10c1929b76d819fda4330192cd8c6c19498005d1c862),(4,0x614514414114,0x9b436a0111933484c6d7b800c95a205aa005b8bd9b222c8000457fc9b12053bec5e6d800171bd92810e7e02ec32),(4,0x544444144044,0x6c0528690b60131e98f30299e10623d7798a6d8aee9eb62d6db7a937c214f39800fb3d6086),(4,0x454154054644,0x36c00d47bf48db6add036f9d0d80263ea0ce9b65ed5b9f107390d530671f000302f98c000251f06),(4,0x164064654554,0x28600120790abb46e9b07d46802830d4b6b5094587300527c87983d6e43a4d8311ca05131fb60002d9f36),(4,0x5664564464,0x6d9f0d9468ab6068f0ae8a4d80527ec1302b1f460e50db8500b3d3d82629e770804d801443da2),(4,0x605505405105,0x400321cf3486c077cf5a8133603bf168e40b2f7d15e21b013ea7436cc05a004f44be4d04a97c00511e4e),(4,0x515415115015,0x16cb46cdd91fa60c239829302997000cb7282dc9fdb0808badf9831201530b6259b6c860055af6d82),(4,0x445145045615,0x2003fdec5d832873880470f840660303e4115a04ebaa01190299ee688c43c278e8d92),(4,0x155055645545,0x381b7ab74848280e4b99e8a886c009377d3e80715680982225d2590db70918014ca3c991b06),(4,0x65655555455,0x30d82c007e1a82b1d2b47c46db6884017b0fec4db6d517f5cf1a05017e),(4,0x665565465165,0x43011962799ba09f3006a069879bb707c60a5ef6d51005fbe004549eacc00251f078a000263ec49b600ef0cfa6),(4,0x506406106006,0x861dcdfa070621b669b786d93ab44ba0117e9cf9b1592e8d59833530019f7508302a6ba832),(4,0x416116016606,0x83cc0989a3217a5e6e9b6deaa00a641df28436000263f136db6418007194d434c4fa5a22),(4,0x146046616516,0x1428850d9a306da980efd0e99a62a1b03307a85b36d91345ff6216cde39fda12),(4,0x56646546446,0x50027a4c000e6f446c03f0f6ed36c000e6fd14020b18200a46810b5ccd020db000aae7a2460051178b9b00221d2086),(4,0x656556456156,0x21800164fe2404bde6a0695b581183cf8db00d24bff6b0600ff3ff83094defd6db034a769c9b0006d5fc6),(4,0x566466166066,0x100f17a410268dc00106e88cd80068479a8b57d000231f142dfd1a2c1e7f307f36c25706d01db6d81f3c6b0811e),(1,0x666,0x642547d3ec4a2c06e001f8747a)]),(3834440,[(4,0x960950910900,0x311c1c01069b06d8350e93211a411e35a1cdde5b81e82c81087a3b30d9a),(4,0x680580180080,0x1c0050b7a801b61daa1f42a6832e198404980203eb04a8808f800f9cd29d813ae003f1b1890091721e2c504dfba6),(4,0x951911901880,0x1b0bb37300bb6c53005a3bed0cd217c81126dbd5b6dbb480b57cc00142e929180527f42a),(4,0x581181081961,0x280064db40860c0249b6f1606b33b084c062384069b6c01854fe130a2b420b65cde2),(4,0x915905881681,0x28613d51ecd60c0757b7d0acdb6d13000617d02988567b746db744003ca5f50565a42),(4,0x185085965955,0x608ab50646de980ff2836d81b88337b61136dba22a01a3aae72d90ceb9b6b436),(4,0x906885685585,0x6d823f1a812506c00369fc56dba4a061161d3e505261f6032eec3711fa),(4,0x86966956916,0xa001983f8119b0901b01631f3c660f7fe0009d7e4c2e673b4d80dbc07c801364e),(4,0x886686586186,0x183b6c0164e861eef304da0090d3e8cdb13bc9e857360112f9fe25a1000393f40d0180449a4a),(4,0x607507107007,0xd99b603dcbc179fdbc5b6d4203e8768b03618980b4ff749b6f080eb36d05a),(4,0x517117017707,0x36d834b97b40e6d8143390f4db0005dcf76502416a400122fda056885d1b066c001e9fe4c1022),(4,0x157057717617,0x1036c002b23d56dab82e3780103ff81affa366236c4d807ecd114c0050b7f16c01b1686e),(4,0x67757657557,0x136c1801befb565b07bf83d400d9f920c690a418313c9b12db0023ff6ccd91e6bec192360e),(4,0x767667567167,0x36dfa80a5ffd6062955e436ab6c147c8761536fd681b03e399d049b6008efd84a8d43a),(4,0x677577177077,0x10a17800fa1f66d20af2c0c631657ba096802bf2d8d7263d41950db68223180402d18a),(1,0x777,0xc8fda3000758f26)]),(3707464,[(4,0x907986981980,0xa0249ec2c607a314db374c936d0d92110c5001376),(4,0x87977967917,0x1058480e9900c012a6d00231afc80cc036f6989377a40a02e),(4,0x887787687187,0x87dbe80c181da650836281d11174236c15f16107bcca14613ebd8a)]),(3719752,[(4,0x960940910900,0xd8012c6d059b00052feaba002aec86427d7e609b001fae8a483780d9a1d1da304506df2),(4,0x680480180080,0x18c8434227cdb6c8e80e1e4c3011e9b0024d68861085ee9213d1e9b032d1a02),(4,0x941911901880,0x2000565f06c9496b0c031de8291b4460c15a13e8c9b2fa006723d096db00841eedb6dc2),(4,0x481181081961,0x171b46e564443da85a1000da73d9bd09e280ff36c00685e46dbb28b1001c9ec4a),(4,0x914904881681,0x6d81b1dfb14433f32bb4c64d8db45063b081d4d91970f080cdbc4c113e102344822),(4,0x184084964944,0x2c1fc0175bf858085dd0536443670a46000f6b49236db2912e5cf90284da0b6),(4,0x906884684484,0xa18084ed2920c142fe412cd800c47f4482c0477e84425c7314710d1aa2e4e8766043c690e),(4,0x86966946916,0x1436d98e1f6902a6183ee42cd80b34d1d202b8b50c11b04943a00d13f5056),(4,0x886686486186,0x40860e741027b60d200379e8ccd00a2147219286c2b8d8026cba4a3a7c07e39b248de107a),(4,0x607407107007,0x26e150dcb646e42831623011a6ca5d3d086f8db66),(4,0x417117017707,0x1811d3001cdf43ad808439d8d4da4348c08f8e96918024ae90c8de26460b02db3000f17436),(4,0x147047717617,0x360df33a3143766cd2a07e8630cd36c0abf834e5327304e1a3076101ea8c6d022),(4,0x67747647447,0xf46e8e0a0d9261b704acf01b68c2044dbc6d8025df46280f0c3d82688e4356),(4,0x767667467167,0x9f6e86c0a00c2a650326d9b580db126db6c9180041bea661f33487a6da2),(4,0x677477177077,0x6d9cb387421785d1b6898623a315b2822518330686db348014eb5829e8c0066d7e2),(1,0x777,0x12e300aaf630cee4fa1a)]),(3818056,[(4,0x960940910900,0x44058328026c5cb0bb63cd966eae82e58345815c1d009415c2bcec396),(4,0x680480180080,0x993c0427a2084803899e3008d67468206c060b268e9b819420e9e44c136001fdfb230c51b98a),(4,0x941911901880,0x2861a37c20419b7bf682387003b6d04d800860fa4999b6006fdd009b3813dea01a404819800cf1a52),(4,0x481181081961,0xd2bef0343201424ee86c53a5d1b24db4c18306467860131ced01186c09e6f412),(4,0x914904881681,0x2291d10d1b097baba053608c2e002886c428392d694cdb04db398f877941246c0016ffa2),(4,0x184084964944,0x4da9a1713a60006fba3cb01fe6001553083cc003437e298d60fd12644ad80389f281110dfb0083fb85a),(4,0x906884684484,0x20aedc7b221203443d3c41c9790b48d8a41b000509ec9808912d30681ba),(4,0x86966946916,0xd80827bd831b70f4895a872d813c7d9a0256b4d4c0b67e8f301c27d1ed40486fe817e0e279da),(4,0x886686486186,0x236f8d93962d2910f1a1221801faf43b11b766dba49fb9cb6c02c4c7b2),(4,0x607407107007,0xda415608bbd8264cbd86dcc00c5fa3b8d1ff0098a6a046d61cc437462f74686e),(4,0x417117017707,0x20020a6c2bb60024179b99190fb14894b001fae8548c1029b655e8934f4ca397800085bed69fa),(4,0x147047717617,0xeefc0060cfcd14191415a6c9b6f16c10e17c80a443f80214694c60014f4d8c6),(4,0x67747647447,0x36c0653b1c801324c0959c00524d2dd05a6c2715bee4d8065dd603461b7661b76e),(4,0x767667467167,0x1737014a60011fe80a1b7288daa801d1801279f8c8082536cd30227de60f36d92),(4,0x677477177077,0x327a660d3041287ee4e8047e32002ca7b210d91d36035efec18ea1e5032),(1,0x777,0x38388a614e886063dc83a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(3769928,[(4,0x960930910900,0xd820c4d827bd7b149b623d8c191bf41b9b001dcff4581c9e080290122ec3b1e7268dde),(4,0x680380180080,0x18572d607369813579054c16d0fdbac21dda33c1a7737227e4216c0266bf400a0002aefd6),(4,0x931911901880,0x2199dcdbd401cc3049a59d8239b68248fb669b00c75cb02990db7287b590c5500dbde00439f43a),(4,0x381181081961,0x4001157a8a0c016e3e804a0c8422f800085bb94300c6efa37c07f9b1b4d9a829374306d1cc501066a14e),(4,0x913903881681,0x421b13000c73a5a580de244d09b34c0839c86046c04b3f47506d92ca0c6d80950d7ca),(4,0x183083963933,0x10dd20e3f98a23830011f3a19207953f6dd9b6ed11bf11c2),(4,0x906883683383,0x26c831b6f188c0119ac3024a12379d643c480a170048bc83180593e80c775b00b91dc00805eed2046),(4,0x86966936916,0x260114efe49c3360020a1ea46dd32dc790de184292d0e60f598646db66),(4,0x886686386186,0x9832b7a3524004fbd2084c070fb54046a1da040c2ee571a12476106f36e120c033b7d8a),(4,0x607307107007,0x6c00de5e4220d5657d218f5de005efe906daa9905adc0012768246acd9f5c23a86221b2),(4,0x317117017707,0x1806aada0f35002f010e854db60c8871d09e46092a41a5a40957d60572368986b1fa0cf2dbcdaa),(4,0x137037717617,0x4626db006d3a2012618ee83d81b01067000fc3424d800b2afc5b201665cb9ec3360d17f000492f36),(4,0x67737637337,0x62cc261034710d10a0025f4e8f643d72b9e8d96c02c09b16e983fa7463d4516f98a),(4,0x767667367167,0x34d178fc83e884d800456ffc4366f2800d3db14640d9c9b68aa5066065e7dba),(4,0x677377177077,0x5fad41b608a00980c3b5a523a3e439736dd3980868986c8600162d782),(1,0x777,0x3008ebd089b1b68182)]),(3839560,[(4,0x500300100000,0x1c1b62851be0014f7c5e200a97fa21b6007cdec19b267e3cd08ca14982477300b6c002e5f26),(4,0x310110010600,0xdb685dbc0d06f80014a69cc5050ae991a79f740350c59e53c86288006f1800163e9e60818a),(4,0x130030610510,0x26db33002e087eb9b786d802448fe59b6c6181fa011d00a1749a4394b7a3636c53468ba5a),(4,0x50630530330,0x2003a430002cfd21206b57b000492ff4d80823fefcd9a1ed698ca0d870306707dab99409ce791a52),(4,0x650550350150,0x6db936d926db786db6432ce60e5f260fdc00196e104a2366a18049af50a6),(4,0x560360160060,0x6159be002625f462543c86e9b0009f6f650dcadb6f4a0164fa86a179f3c300f77dda),(4,0x301101001660,0x3600ccba089b46607958dc10581d3880272bfb8303dfe00452e70c5cbe02c0fd1adb40739a9b852),(4,0x111011601501,0x2011ebd81b21a6db02815956e82982aa7e861a000aaabf4119b00f874336d975ed7f46a),(4,0x31611511311,0x18c00736646018235f09b029677bc68156e3dc22214c3024449d12f086cf8e24fa388001c47fc6),(4,0x631531331131,0x9836c00549f47e40db780260c2025b010181a2336e19800b5bc1141b64a1b76e),(4,0x551351151051,0x1b6c0800f0cbe0980681c0018365012d83587d09985a5e823000518f144133803b134241f5b9aa),(4,0x361161061651,0x232018344e00605d4054db4edd29694d01f46d9a6c01f11de86051cb800164e8adb034bb8001f8e8131ec201416e),(4,0x103003661561,0xdb72428206cdcd4113141a9b006629f28a3da3010369f503534ba3f8002fd69099691f75036),(4,0x13603503303,0xd87b0c46e80d0c1808823bc09000026b7d39a862db6c013e86fd03ac2a9350536dfa),(4,0x613513313113,0x6e10de11d439cc36af364f36fd8308a0481edf1b00d3fb0c984bbf003b4fc4c4cd7c002eae409e),(4,0x533333133033,0x3bace642147a6c010c2f25021d22141d88d9aa1b2c76166505260c2650680e),(4,0x353153053633,0x10c00a715ee0e9f46d9216e001353ccd80743c0012b360536004ccaf3086f9305e2dc873c2231801aaba2a),(4,0x163063653553,0x32a21f003614d8d0eb78065cd41536c002d47a182b9c7b879003bcd41560943b9826c124e35046baba192),(4,0x5663563363,0xd197207b746261314474348e75801eee826db7ef3bd4096c0038abd0a1b6424830092bd820b5bdb56),(4,0x605505305105,0x9b6dbb442169bfed09311d2e006047281c9bd4db03b60f50019d74004f5fdb6736d84002e8d876),(4,0x515315115015,0x1b01fee4190f95808adce191808123a28a405730f036b0321338180025ee421b7027e4fb4611ea),(4,0x335135035615,0x810b6a1246c52feb98ac042be006cdcd136de8c78b61dd36fcc039f69042),(4,0x155055635535,0x2600133f81b00b6bbd15cdb6db98172a3dd261c2f0809b4dda600786d845c1c3f7be822),(4,0x65655555355,0x60da79a980b6cca024c0bc8b00030bd0131ca53b14e43fcc59a1f98b1000d7579ad804b9bb036),(4,0x665565365165,0x4702811aaab89f60d18666089f36119026a0d9a73f0203e000917424d800b51ec629c3e82e),(4,0x506306106006,0xd8003c93d560254b800869cc54c016afb0f308fde6493025803a316c5a6a7e86690009373a5ac00ffba32),(4,0x316116016606,0x831460fd720c5f9b8ed4ed08e0c00599ee14027f7b11193c9b92007171faa),(4,0x136036616516,0x30947e60a650002287edd50db36db44db082aac74112c00fb27d01b6ec46dd2),(4,0x56636536336,0x201131c0027ff4530b5ac00ae5e41a90094d8008e9840a5000a2f692cc9cb218ff416d2511d1804d6c20112a68d8a),(4,0x656556356156,0x13bbe00bcae8436a4c26002b3fa1a74bcc8386df90001593f45029eda626016a3040371c00534fde2200ae2c0026b7402),(4,0x566366166066,0x100a0d63f8d8003d2bf5e44003f4b61d20dbb490224353600033cfe5b000bf0fea),(1,0x666,0x187e0201a)]),(3782216,[(4,0x960930910900,0x6c88c627c869b0523cf463360aae69416ff3549c13669b6d91b600c5fa5a),(4,0x680380180080,0x202255d815b0028dd844d8a044de3d30004cdedcc2c1536db210d9a),(4,0x931911901880,0xc05086845002d97b34a001733a31b000941f92617556a0e0c04812c0036b34c4a0c08030f20e410a7c020927a2),(4,0x381181081961,0x1cbb9800175790103154360549968460203f002902afdf01fe30c0928da4a8127990cdcc8c39ce8428e6d92),(4,0x913903881681,0x260bc778001067208f302f27a22200949a318c5cf0040f9eed330219f1a1040187d80023fd0528d70265b475ec24d3f6c2a),(4,0x183083963933,0xd803d6696cc00213d6015387fb805a0a8ef90c0df5a9a23204980c000fb7415b6d193606d92),(4,0x906883683383,0x36026ab4fb30815321fa6c0a3668cedb6006b52f74436c5a19dfa0a6c08dbef53033de0050fe8d4c2af4e00089fa2a),(4,0x86966936916,0x3aa700ce5a508d8a59590db226288d4d82f29800537e8b4d4236c88e),(4,0x886686386186,0x810f080961f298052717fa5061ee70cd15280029334f36c0c078006a1a7a100051cf411aa),(4,0x607307107007,0x1b000649e8b01051a3a4e980edb635a6005b0fdadb6c93600230fbf5b6dba),(4,0x317117017707,0x300690f7cbb035635054436000963ddec04b77c82b8515ec002bcfba46d9302809600f9fd8a),(4,0x137037717617,0x18681d1911047693a19c48f7a3c0c5ce800120dec99285676bd408857e02b60745336da36da97ecf486),(4,0x67737637337,0x36d8004bf7c0ffdc8368a6c3ec670004d6d856980a4247e5a6da399f973748d800d28fa76dda),(4,0x767667367167,0x2f09803f66a18b6fd11d1803abba159b0001b37b2db6db866ada8364906d82),(4,0x677377177077,0x8622184681ed1a027b9940c353f20490be5be86086cf31023681123087a25ef995dbc1002),(1,0x777,0x26059997d988bfd0db2)]),(3851848,[]),(3735688,[(4,0x960920910900,0x601fee0426b8ba31c404028860006effcbe618adf000b08e88d00a4f4164601bcf0811218059b87e2),(4,0x680280180080,0x36ff053e2fd8ac181093a3e436d761b258a487364d806a4bc869bb734d0841a802),(4,0x921911901880,0x160046de865b66a8600dfd5ecc8030887216998647dde66cc55b7800f6ba838dde9800b679ea),(4,0x281181081961,0x1b1b947c8334c0773750266d8533e6ec2065dd0006123d5a0045fd194c51192a0022ed1f2),(4,0x912902881681,0x8dbc1183bf25d051eb74605479da80848be005bfeed330106601d41ccc2336011c1d016135b982),(4,0x182082962922,0x1b669003347ed1241b1101eddc00389ea0aa044fbaa078c1a8064d80028dbf69db700eaf456),(4,0x906882682282,0x1832de609480553be80936db92000ec3800184694c48000557e061d1ae004ad5b06b6cd480ac000366eb486c9dba3e9ce),(4,0x86966926916,0x300563fb0410a3c0136dbf88c33c021c688602e668c8a0d0dc25d6ab580d9b60a41aa),(4,0x886686286186,0x2fed802cfe62db0f80bde88e46db1b0016d9ec9b0e144e894c182ae2fa80a6db13021fcc1aa),(4,0x607207107007,0xd803b4713a0069da521e6300c318001b169089530103f4229800903c000267f668d82074d8000893c4a4fc0482cc19a),(4,0x217117017707,0x3120a98004653a30db1d23cfd89834e47a39b0a206001fed3d360673e88200f2980096308052300bb83080d404b9b5026),(4,0x127027717617,0x3007669a208254268ed9187c93a0a0fadec90a06c0400294d19904ebd600084b42390d435a2a),(4,0x67727627227,0x36db88cd1adfc8624dbb6400fd7db27618fbfb566d8a67cba83904dee4336),(4,0x767667267167,0x101a3590c4601448ec0adb0f5d17e8179805a8c0154743a61a69a802c0c7ffa32230000493e2d834a3426),(4,0x677277177077,0x1b044538002b069e61b6db84c0b75d826c342c016b6a0a989c3d1a246dd98800037cf92db36),(1,0x777,0x34d94301fab741a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(3833992,[(4,0x500200100000,0x30f86e744cda0ab3c01271c802c01d5743e4c821fdc9a29b408b281f4c66df9402748e41c2),(4,0x210110010600,0x460157f8001e9b624c011c5a1336db1372990000887e8db6065d6ee92cdb6cc3a7c073786032),(4,0x120020610510,0xda028a6039014c1b266c14dfd8004c2f626c69ec5c8026db6306ec30008e9b10a942c85c83286cbb2a4f436),(4,0x50620520220,0x20005b6f98c1b6c92cad1b061a35d000099be298603606a0c081b6c53626e44dd1c6db46),(4,0x650550250150,0xd8004cd3c5506005aba726d3002051a1a4261579e002cb7ac1669060985118d42c8d9a),(4,0x560260160060,0x1c170056c19192034d80b0b7dda08c72f10052006c3f66306003d1f826d8097bd93cc01af7c00425a52),(4,0x201101001660,0x180639f72d8020b45064c86c8dc1b74013eb3e92d03827b0807b5a1a),(4,0x111011601501,0x137ccd77f004a1d199b00b76ec04db6c90033cd418adb6d936db624800018afba),(4,0x21611511211,0x1b6e6ca0cd408c47cc0c8d136001f4fc440145f5b88db187b6bdf2),(4,0x621521221121,0x505b13f32270cd60c8c085b2193360947472bb600e09d2536db00b1e4f84577e80a6f774a6),(4,0x551251151051,0x602b19c000911e2206c9b95f10db436e99b008f8bfd06085801f6ea0e16d801881fb300b7bed92),(4,0x261161061651,0x600f8cf8000c3ffb48f5cd42943789436c6c04985e866940600469ecdc4a3e004087a2),(4,0x102002661561,0x36c0007ecf2742c27dd41d9b00815ecd236debe60871a09859e3a83a4d81393c3a61b011410f92),(4,0x12602502202,0x26461b64e8002678fda86a390c1c91aa824c87acc00d246000d9b415b601a3879023675c3f436),(4,0x612512212112,0x141800117fe532050fa3b4db00027b3d4db709044e660000623e46c03bcf729b6d91e0ba741310dc2),(4,0x522222122022,0xc4353c005d5b98290616e404ad7b536002fefb3d60000abbde3601c7740668b8006a0087607da2),(4,0x252152052622,0xd802a2ff2286dc29b64940161cf60cc3018f7801786fa36434db600171bf332228d1ba),(4,0x162062652552,0x36db68d18009ee7fb18ef800518fec9f36c236f33a3136292869d0c36e9d0fd10d800625fea9005cd7fa3a),(4,0x5662562262,0x1b622bc7b4d10d82c069e8c990a8876002b6fa0b352acf50049b001782fc3283a6db6870bb68b456),(4,0x605505205105,0x18076ce906c3684a7482120027ed2c7c37c8226dbc36013cef7ce6c9ca6b0c044c1b62ca79f432),(4,0x515215115015,0x23009feafc88062fd837087ee099fa5e6db6272d7750744326a1b006a4bef1dc0e421c000679d6e),(4,0x225125025615,0x1b00392feea02dbf303be464f20ce543cef201721cf858086db166c008b7f148003d37c2),(4,0x155055625525,0x46030c5c000adde076c03ef57ed88686dbd4d802646f95b207f5e8ab0455a3222ee6010c45faa),(4,0x65655555255,0x13305a3d1546da263f5be4806612d7006fdd049b6d918b75c00c8f484db636dde),(4,0x665565265165,0x7b09c95f4404486c930cede0000fb7c8980f8cf212880011a53c1b6c0263c7f1cd8010b7bd36d92),(4,0x506206106006,0x40db60971cf53003fb841288086af21c263beb61003270e8609b6dd1005778602a),(4,0x216116016606,0x36003c2fc160aaf00509d8026db7ae502a04b30dbd5c0c4eba3b4c0b11800a39b10f360e15be5022),(4,0x126026616516,0xd85b1934e48f9edc2690666c001ec7ecc5d19001a7f435182209ec992ece8811c3c842),(4,0x56626526226,0x1854f7a12c180771742270eaf0ba3d50002b367aa23264cf1dc028c304ad3ddf89003b12be2e),(4,0x656556256156,0x141b65b6c9b0002537d8e59cddbd30074fd08d183015a903a26b70000833a1e6013f743a),(4,0x566266166066,0x314e1f449b6149f17d07a4011a58001883a9fa0c42ae7a422058f1fda14185e9b4e66c01867a1180a98ba0a),(1,0x666,0xb06301e190c14484a)]),(3707016,[(4,0x960920910900,0xc3f2f9e26000c2fe936c000c83f26c14927a80a2009ece846df30e48e8000e157cca0d80013dfc9e),(4,0x680280180080,0x2047e964396e03607d1d5d1134f4801a430002c5686914134611c859815593df26c000455e06db76),(4,0x921911901880,0x46014bec6100469ec5ce86b0b001e81363da1fdb244669ad3b4789b60037627d36d8a),(4,0x281181081961,0x1a06c089cfec01036ddbcc15c1e8cd6dbc66db44c6afd24c027778000c9b4b64002d6fa687307dada3a),(4,0x912902881681,0x80704f68b70b5647a1d10c0906bd396371bf21ecc847037e418c047070001fed81466674354db26),(4,0x182082962922,0x2419be62600098cd08db04087b40460db74b6f16c0dbb421a336000113fc1b5e80b9b36),(4,0x906882682282,0x1b0007fbe8c83518009630815204a6d643e730076968e9139307ba1a803300eabc000ab2f11000664fda),(4,0x86966926916,0x2023a7b00800680d3194c7e805b601bf9c2074436a50080133026d8034757aa),(4,0x886686286186,0xd8005969fa0dc7c000a99eae2003e515f09b61074cb50f4db708ff73b450627684690200167f43a),(4,0x607207107007,0x4c12e5bc20036c053ad41da460038efb736dbb4d8058a3a8191b0345d17d99b03278c000e97605f9b64e),(4,0x217117017707,0x2c00648f6a174180567d8e65025cde00245e8d118022e3f6e9b6000245fd30c5ff60d3641c902a02a),(4,0x127027717617,0x503600017d3c03f5c047fb0ef086c00016678bdb27e47b47e986c01e00d43860dba429ef367611df0819a),(4,0x67727627227,0x1b0e17f419b03fecad1ba3af700943a593000118fea9005883a18d93325d804c2411062be80004147b2),(4,0x767667267167,0x3981d1e80087892028040e108600419578bcc744ffd89881f3258b4d4db078b793412351bb3a81a),(4,0x677277177077,0x4001427ba06084dc093014bf80095cffc2005227f9321e780281ad1d6a26436ec96c73c3830dbe73db86),(1,0x777,0x60db831727a0001c4feee)]),(3719304,[(4,0x400200100000,0x1b0004cfe89a0f26cd3d10db030ae18c0007b5a2a6d430dd10cb4b4de24dbb460d92),(4,0x210110010600,0x1183d913f784000e6be6a60134fe60969b37a14c57b6050036f60019364375b6db68f21b107b37a4a),(4,0x120020610410,0x137826941cc6c3ce21f1bc8002b2fc8d8060dfec5099f46c0985a37ce48ba836da9862a81f3406),(4,0x40620420220,0x36db782c93804b068a9809d20d418db0021d17d9b6cfe03fd819a000b3a7ab1800265bf0706db66),(4,0x640440240140,0x3140f8436e91a03a3511b336cdec38f9b636d8210023e1d1936001923d8a),(4,0x460260160060,0x283600f8f4032b1fc01893fa0266d894360fa8500aabacfa0737c00011ffcbe6306b9b623677ca1b496),(4,0x201101001660,0x160db724db001cbbdcbf98166074948dd236e607dd5a3a9980eb720210679aa),(4,0x111011601401,0x4db124131c3f19f42b214f8fd12cdbc4da07ee87468752e500a689f7d400c368c24935f406),(4,0x21611411211,0x1802a165010820d2721924444e1f4f624c314f7dd21002b7db624e0db77cc015aeb981b6177b38002fabd8e),(4,0x621421221121,0x26c038033df330b58360005e7ed784011c7f0005827fb607b359f93cc34531182e41983d6e004f1e07982a73800685d46c90e),(4,0x441241141041,0x50656bbadd0463092fb05411e9746660f5bee9c2c5680005707f268bbfbd20a48c4c02f000439e8a452f200117c3a4066),(4,0x261161061641,0xde1028f7a24d915d6e0003b0e7afc4636d01c869b3460b00102b50866d91e22a06e96a6a28d89f4477a0a),(4,0x102002661461,0x10003c5f968db0afb7ba01850374da0291886a02c802217d8840020739034c1b4e00b33540d4d806bbe0001f3fc2),(4,0x12602402202,0x740d050c13ba0901a168000c857a336001272fd5b6c00ccb8de200b659a29b4b9c2ba364d803c179986e9d1fa),(4,0x612412212112,0xd8003187913729b6a906d5c68007825d0e9a0281a6c21721ed1a0cf4de842),(4,0x422222122022,0x4dd2ca1c38010c2d409360cfb8012f6a1410d80106fb64930f5e456889a235c79ba30d0fa2a),(4,0x242142042622,0x36036afb06d04362fa5e6c05b66df058252fc8359a8153f0e7c68ab4f180033a3c6f30091375005b00aefd9a),(4,0x162062642442,0x3001b49fba621b3840106517bd4a000041cf839886ddfb660c84618f81e687d86a841226c32),(4,0x4662462262,0x103c6f0009fbe4c294ed860a7979f4d2071b03c0124ea029b6c8a0004a9fa8ec34e802511639d201d1f0051bd8e),(4,0x604404204104,0x46c003247e2ca0adb600385ff98170fd0ea42828f34e000213d881831b4f1ccd930006fef77307c36104a),(4,0x414214114014,0x30554f002adafe8db16e659a3a6cde6ef8000b7f60533534442000d8b00028ad34d8864cc9c9c801ab37e107a),(4,0x224124024614,0xc04c7ed804300150be4b60227343074580577d14b0c26e686c03cc23d9e6c00594fa283294beda12),(4,0x144044624424,0xd859bd800918d8d305aec2094ee7a00238fa86133446c00d4750336082938203ac208fb736db86),(4,0x64644444244,0x8600221f64608e1f609850026000d71e4646ed11800469edc3612505a3a53644d8429ed7d8e),(4,0x664464264164,0x286d52906cd9400f265c839418e723646086afd9a6893f286a04b6028f9e5072),(4,0x406206106006,0x60f870821a77b600a71e17843628fc721499051001a3048502a5257941cfcc276bd08db46),(4,0x216116016606,0x30d02f008f663d08126774e4806e591ffb6c00b873ff724002ef57f04640cbae03a159b609b1fb49124b00e2761ba),(4,0x126026616416,0x37f74324b0bf200981e7e005d5d04187f324d8c8eec87e30e19b6dcc3232),(4,0x46626426226,0x36da0810d8b9b26d4108ca085bda86969b6db930eabb8604a6dd84008a1f40a),(4,0x646446246146,0x28f60595cdaad80fbdf0004053edc8a0b7c9ef21b36deb26c016fafff1b6e5e46dabd36da2),(4,0x466266166066,0xc8c9400dffecd50c07ffb583cc302a39054db6e9b6dda4f673046c5e01f6bc0004cfa52),(1,0x666,0x40195bf62ed80653a4a)]),(3817608,[(4,0x400200100000,0x2008871f311b0498f7cffba936db072607ce5d048f5dd80016a9f890115fa859b6dda),(4,0x210110010600,0x26580adda202189c01a1a6310bc00529cd0c105300511e0023f9fe43d1f20000a49e6e6125b600132dc6e802a2eb042),(4,0x120020610410,0x586b081e980679a2a600ee750d541b628b036c94db04406e8180034865010c0012c4fa2),(4,0x40620420220,0xc28ea692a22c2c0750d46863cf1201c8b8018ef44440439000016b7fbec1b352726cd3a03a32),(4,0x640440240140,0xa0db5308663f40ec82990da26da23ec9803b0f18a00090399e60320e622003f0f62e),(4,0x460260160060,0x36db612b1ba208d8007017e51836c5000893d1136d00eb15fd102050aee0033bcd1931bbc01a7b506325cdf326),(4,0x201101001660,0x22ee6e1903629b000d9bcd6db4291d823a6da0860122f7f908698353477d106c003a67ec1e),(4,0x111011601401,0x34099b1fc8ec0150c72d188720c00573f00051a3fce10c036eabf66002108feb3600647c80a824856003a8321d2),(4,0x21611411211,0x1400166deab6c045254f271d560294d42cdb64cd8b815773b6c18d48516f6001bc760e3000dae78a),(4,0x621421221121,0x100134fc6d811a180047fa7a980f826a800640001d5fc34c0081b3e26c062b6000c418603a6db6d877de6c140db2),(4,0x441241141041,0x13001e6c7c1870668c19a1b8cf3480584c7cd13183686dca1830f3ce4e4156d306),(4,0x261161061641,0xa1b0058abec8c04c0ba3d110c1bf6000785d81230d88f80090b34d4c36f790c1c4e7f3179b0041f9e4627d86003183446),(4,0x102002661461,0x9802e5d42cd8050fdbe4ce4028638073321b0012ddfb26db0a13d0f99848be80532d268458180bcc99e8e),(4,0x12602402202,0x4aff200c20f3620476f1101d9c77d1ca00dee279a46dbb11b6c9802a07200683c0731a42),(4,0x612412212112,0x1b60004a9e8460605f6c8311f6e829869098e2c980033fd3821802b99a4068f5ee00ebae26db36),(4,0x422222122022,0xdbe4c034745f491b0156ee4141030485b40054ff76f6d45b36d83c46278024d9a376),(4,0x242142042622,0x36c0032e7b980503a0b30a73381a36e9236c4c0125f5024a07605d20d40a),(4,0x162062642442,0xc9b3761baca109844dec688030f03d0d330c504c55d8ea1806584e8b50d8a),(4,0x4662462262,0xdbc14002525fb2d2d51d0cda0012e7fc901fe227c80028b3d9436698497dc0c5800236d744a),(4,0x604404204104,0x186d8000b3fec8c5502600150b280136c1b25ad82086a8709f800a37c48dbe73653e3e003551d006c440d361d2),(4,0x414214114014,0x1800e002757de8f06c5cdb24d800685ef0a0c5e606c0fdb236dfa237cab6dba),(4,0x224124024614,0x36dab740add48688f3026cac000aaf2820b03026159402a08afb000b03240a30db78cd8d517c002f05a01025efc003cb5a52),(4,0x144044624424,0x506df1b008d5fd0098a823611740c0d43e690426d88def4362b0fb0e002ad6c5b8672f0037f680db61e07536c3a),(4,0x64644444244,0x10fdc4039cef7a5d4193decb58013183649697a0a63e18e000f3fa201fdd1e28ece9801f91c450d8008c73c5e),(4,0x664464264164,0x60d9b472200263d152002e8c0008ff0830d92014c185cc003d3e103b10dde230024617cadb06),(4,0x406206106006,0x2634214e6c6900413f00063eff984000117bf910d7e76fc463c002a83f127b3d83a30013cee41910dba),(4,0x216116016606,0x629fdd87461751c20766dbb3903e581b049b0acdbe9a9802aaf2069b40e64536056c025fdfb2),(4,0x126026616416,0x600fa7504503109cdc330a60fb644b8c0e138000827e4ccacf1a000032df96c40ff58f8ea73100c64374b607c3fbb6),(4,0x46626426226,0x5066ff0b50b3217af98a6db836c1e2cf907b360567d740341a438368294db7a6c0094fc822),(4,0x646446246146,0x100f3cfde6906c35e2f0001a0e9c98f0cbc8206aad1e2181d802a5f3348d5fa7a469db8e00552cd31402c56900a),(4,0x466266166066,0x200f13ea1e9805bf1a4149b6c094197a9d4001eaf3f29b6000d117e9870f69f7377369d980b2bbb086),(1,0x666,0xff0d41910004db7ba)]),(3744392,[(4,0x960920910900,0x86d8000263f5261a1f797ba8126cdec9d86400b0ae8b5361c0b47a5b0aebc007c9a3a2c2b91e626d7e741a),(4,0x680280180080,0x60adde851aa7a80002e4fc9308715c01302b140a5b228ece76a20000c72f35800e26750a478be01fdf90810010f1800076da3a),(4,0x921911901880,0x61b136c0071fa22236a6e1d6c0e000257e8a83d0e43b11b70128e98cdb00549f4f36c00018affa),(4,0x281181081961,0x6099f082896bcde2680101f90e61036c9821cff0001bc70ac237600b03000212c872e61b6de9301194c000989c822),(4,0x912902881681,0x350000101fca2b2bf3b640419ff704c1d30071ff9034c001a7be8cdb6e5003be60016535096),(4,0x182082962922,0xdb02407b5f23051cfec501fe2eae00a22f4136d92d81f2e3614db6dda460023ebc560cc17035a1a),(4,0x906882682282,0x360002d4789a0019fdeed23427dfd3b06324a40284f3466f180ff760cd3c092f8b080840a086),(4,0x86966926916,0xdbf621b768dae6800238fec9809b6d8b46a2f00493c8387c801bd9650430fa721b06db0c98874a6),(4,0x886686286186,0x36009467b14c0231fb61d9b67e467000c16f606b60072068423f6982c2ee642110418d86ae),(4,0x607207107007,0xa003ebfec0c32cd73a4c2933c001157c2c304f7e811308249b084dfa90abd669e10db76),(4,0x217117017707,0x2264d860001caff12000ce2ff4ca1c9a8000decbed3016a3c8308005cfd0291b2c0c87a812219a),(4,0x127027717617,0x36db6e6079390829a36dba7cdc122135d80200c26f68980b23b4046048c020626680e930075a23ededb35d3d73b036),(4,0x67727627227,0xd801fbbecc8d152dea0d19b60a916fb40261be540eba3dea6ffe40001e2ffa0c000935ee0800992ebc5e),(4,0x767667267167,0x10c0113f40987e418005abd1c9b6cf2000653f498fe730800001127cb644a97200c40138bd0a87ebc872),(4,0x677277177077,0xc05fbb4736dba48c00966d18806c2becd3085d90e0c33fde0005c9d1ae6db72a86051b7dbf6),(1,0x777,0x46001f73f23732ed98abd4e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(3842696,[(4,0x500200100000,0x186d973f118012377ed35de00ab2d6071001813d0aa820223673d0d6dbb14000a81d08160fc862),(4,0x210110010600,0x6c583c3b5044c85dd0e8864283835cc02c7c0010b74626c0016ffb326af8018d6deab6c22c21ce0080015cda0a),(4,0x120020610510,0x7832d2f50230f8dc2024c087fd81805917b7684945800989d00a0509e90d4a001b0ae1011bc800754e6103a),(4,0x50620520220,0x26095aedbccc0b1fc0047acf94c0ed0053f2e7d9004a7c0035dd40136d8000bf0f1610035c79e24cd6c00cb9c048302a140fdde),(4,0x650550250150,0x437c61816784168419a80001bdffb6ec182979cb9014782ba30633ef001062f04323d1ca60c008af78a),(4,0x560260160060,0x28d0fdfc002c4696d00195f7abe4603aeb57e1b6d9120743664177c87a639ebc00080ff08102a),(4,0x201101001660,0x18023c37c19b6ed3011527bc302837dca491fce930026bba3d9848e7ea188190e866),(4,0x111011601501,0x17cf30003e4f8230080b6000176e929a408d90c7ea66506b36c35ae54e96de48d3fd00e6c1caf8b407b0394de00029eec1a),(4,0x21611511211,0x36c4df77a3a30232ee0cd36dd1b00080fea84368a804437db16a005fcf0003a2d8a36db06),(4,0x621521221121,0x6c0212df7c3e6d000495f34980079fe0db45d4798008687a3246a314662ae70006346b0129b6d9fe13eb00481b16e),(4,0x551251151051,0x362c9db800260f433607d1c0fe5da0d7b49500d4761b04c058fa3c76001b368f52c7d002102fd19071d19a),(4,0x261161061651,0x90fe0062de8c5325a6db00008cbf260dd5cc1f36db0221880980147a1a2a70664fee8308600392d782),(4,0x102002661561,0x1b00802dfdcdb6c988d91b03ddf6c136ccc02856dfec200118380005e7a12851c07b5cd92),(4,0x12602502202,0xe4f801ecf3f4c2cb7b000008ffe19804a1f6fcdb609b60000983e94076bfdbb54329515b624d192b0c008dd3a80a),(4,0x612512212112,0xc1b001588fa9b641520db00e8f1f636c21d54e6988800338fead827f32ea1e900737800b5b581cc837fa182),(4,0x522222122022,0x440bd463b14420d5e429860dbd1000288f74a002b13841046010ccbc01e77616f30dca),(4,0x252152052622,0x1b002387604b6c0059bfa3360b43dee1ccac1b60015c1a4b4db600008bbd964717801047629286cd3ae747a),(4,0x162062652552,0xd3658c89f462936c22a69f424d8198f2c0345000231ef43004b27d82b000167fc8c0129fd9a),(4,0x5662562262,0xdb60a41814c8dd8f6631afc00680fb982e7cc001caf61d8c30000581f621b618f535a626db26900008f9e8e),(4,0x605505205105,0x7e9f0058b9fa7dc6f99763c990caec7a81086c000ce3e298374f327b6db54db6d1b61022543601201fe),(4,0x515215115015,0x2108f2c7420a0676705ed60a44030d1e5003b4fdcc570780155794db18fbf7b3407f984730000443ecd06d92),(4,0x225125025615,0x6c004a3e2c37dc8649b6db45885e1801279f7480ff26e93000ac45e2f3600932cfe5b99caf4934c6),(4,0x155055625525,0x3fb98303457bbf12c1800728eff480ff30b0bb00189ba09a425310c560173746737029e5d69051a007a439aa),(4,0x65655555255,0x18309adf6a4478cf402b0cae4284030ffd421900042efd66015383c936dba77c700bcaca006),(4,0x665565265165,0x16bdc01f866f6e6c0bcf48f5481db3cd92460001083f93656b2ab4536cd30dbd337fb0dbd901fe),(4,0x506206106006,0x7810926ee5101ed64d421cd8037df6f8db004bf1a4a607fbda84304680177ba200866d68df2),(4,0x216116016606,0x5b964300261f7fe3be64000dd3ff4db6de93003229f8d303c3a7b7498061f7d41196b64393097bc018720f16),(4,0x126026616516,0xd80b75c0012afdccfe338019871f089a9b0e421ab236d8868299b6004e17f2edb16),(4,0x56626526226,0x30de3db988966d568ee98205590002ff3faa6c04bda31b010805e2c426b0092fc000285d056c29b1dba62),(4,0x656556256156,0xc0142bb8006fe9a51744f368c9a1b0e38dd1e26dbb3601372698a6da014e90772d8198330001e1b456),(4,0x566266166066,0x30af91f784601121e782616afe0009abd5f60923eed3600e024f6cd34391860007643c54005f3a0a),(1,0x666,0xc1013b6dca)]),(3740808,[(4,0x960920910900,0xdb6f16db873039259204ab6398029e3a2aa1b76b6cf3e074748d3cc1b13606859a5a),(4,0x680280180080,0x236d0ca189b0b4e5a639806977a9c4f5e66b6f9100ad48f726d9a),(4,0x921911901880,0x20028bb1fa6e28bb1e8748427e77677ae504260067dd09300336bb025b62cd8e47ac002cb696830c27d82),(4,0x281181081961,0x2000063bf43606da390f6c6287db6e237a203fc8dbd2360d44353434c866df2),(4,0x912902881681,0x3601600fb4580e32bdb348059ccfe0a6dc336a506361b90bddec2de4f0680987a3af64ec0087ef92),(4,0x182082962922,0x6da0e3bb8000463c646dcb9b0002e85fc23000511fe9b20b0df3682cc068b7b689b6c8d8080e78000455d6e),(4,0x906882682282,0x2180052bbc49fb9b3560db00628c1fc13c38041fd431405c6fa003fcf00c03d15901176a0dcdb7ce),(4,0x86966926916,0x9b000d0dfa181973d8a100275d28c394dc006c0fa051de69022356dc809b6347b83e864a187982e000524ca0a0eb9b40dca),(4,0x886686286186,0x402711cfc0816bd8029c76012800419f6498dd4a7b74d838f3fde3236ed603104da0836004c67e2),(4,0x607207107007,0xd8944a7b6c0db043be746678814e6000c2576a433ce53ce9acdb6df9b042df7f728400102bc560bab9c2),(4,0x217117017707,0x1b60012bfc4db649872cbd0e9b005299a01a40093b9081400735f00030bd80646081b8f940ad8319a2bef40a),(4,0x127027717617,0x6d8f226001115d6021023ee7b72900142760836c9c01e06e7a9b68ac203e604c0077980006c5e884326c002c0fd82),(4,0x67727627227,0x6c00b19fc5b688f4d34a3041bcdfa2000113fd1b6e9996e0b003093b0400b9adeee),(4,0x767667267167,0x9c906990c94018cfc000f7eed4cd1e00ae7ac16cd364861c5839c336e9b20008c2f9a),(4,0x677277177077,0x3f5c0bab611a8005abe0002f7740b360097ccfc0880f81e9b32e808800267cc01edb70cc892da3331379f0021ecf41a),(1,0x777,0x641b17268f4236dd2)]),(3839112,[(4,0x500200100000,0xdb600254f23005a77619301af30814d8460fb68db60a1b6e99036e87c000465d0cc30033c7462),(4,0x210110010600,0x1436c00085dfc2302edfb64dbc62a6b802c6e000199686c84335126fa811916139ba6d838575a8108dba),(4,0x120020610510,0x82b9b21f903174c86e59b000a23e4c23eaea06cd801d0c9e1303107bb739a6ae2d6e5230002afbf6e),(4,0x50620520220,0xdc9858db8536c25e13ec4b91b3b615e7490006b8fe2462850c00443a09191ebc6001090ec2311802303ee2008edbe802),(4,0x650550250150,0x600203f89b6c004a9ef936003b47a180119ada01710c086990e99ba6236aa003b0fda),(4,0x560260160060,0x21b336c000983fd2000d8bfcc9bd640019edeee6db46db0715dc000841c80b50dab5721a09862d7800b3fa52),(4,0x201101001660,0x3604fda82184f9de0007dae8866c81426ebd110021cf9014c999b8412081b557fa7a813480b2bb0013572082006fb9204a),(4,0x111011601501,0x40610b002327d08a01315dec92800433c7e4300000833cd8c36d48c128cf769b6dcb6dd2),(4,0x21611511211,0x52fa30020e5f05b6dc220013c1f8181154e100a549f40030f87cc551cc1cca0c6a0e8431f724f9f2),(4,0x621521221121,0xc05dcf6000afaf98c1b6da2690782b2f00949a42980597bfba4c000683ee54c8f071940060323c37daa),(4,0x551251151051,0x14141b870577ec00109de2f48e59da09404c7e00a057e6cc06b7b916dfb40f59b0ed61b68e),(4,0x261161061651,0x14000113ffc6db000322bcd94003e6f0001287d4e01bf8ba526dd8436c8b5a7988860323d1ba),(4,0x102002661561,0x5563803bcba798407ec028a0778a1f43d8001110f3640093cf60cdb786d801358fc910c019d1e82236c81a1f889a7a),(4,0x12602502202,0xdb6d9b04d737b872901b032b8ed409449e04bbc8689884de7b74b0eab21b26c065f3a80b36733ffe7462),(4,0x612512212112,0x4c82a4219d00624c58025aea12863ff400369ef8aa6294f95c500d2077cd910042ef74e24d737430c06a89f426),(4,0x522222122022,0x238360f5c9a1b308cadd0c90c0ab5f7081936c042d3ecd3ae60275e41136d80011acf936dd2),(4,0x252152052622,0xc41639828627338fee144d29edd600d69d81b10061b5f400b02c5ac01527698a000aefcd8a21a316),(4,0x162062652552,0x120d8001a03c4c0539f43bcd8267bd2a62458fe8cd20c01b59ceb6d40050ba7487280067c2be562225a5d419a),(4,0x5662562262,0x11b22101b9bb50db000204f26b01062e744d82191320000859e833af3027aabde49a0601ceee74941002a834a6),(4,0x605505205105,0x108e6c03a73c81936108e275b28017e9a1a6da330ccb03000511a2a6db936ccf7afe1032),(4,0x515215115015,0x70f589b509201a57a15140d80306cf6223b4400ed590e9db6fd4e16dfa2761cdb74e),(4,0x225125025615,0x330313a3e80e6001297e29b0213360002c9d40d9cc0bdb8f94149b681ba178d09301d3f45a4011d35e8306003a1f92),(4,0x155055625525,0x401684dcaed8010b6000425d0ec08033a4e0030e0f525000053ff64e60d164f66d902c747f4266dbd31fb939076),(4,0x65655555255,0x36c436029ec096cd0722317671b00010bb4f106bd6c01ab87214c90c0aef9b436d8e601c002bb72049809ffc000810f351b72e),(4,0x665565265165,0xdb358085dac0491b2e2a560002f3e76db6c00a31ea9b6f1049e1cd92802abd1b210030cfd82),(4,0x506206106006,0x2608ba990c0c02f3c002d6d25cdb6c44009b21f66100d4f7d81b6cd28ba63f68e09a3820da02),(4,0x216116016606,0x75f720a15a41b1736d9b4db37360012c1f21be4e6065b000c77ee8e1dc001a0e0000fd7b2),(4,0x126026616516,0x6c06cbe8e20020673e1314eb3c000b9fe8c09d1b179004c18008bb000080f63cdb14db761000bcfdda),(4,0x56626526226,0x34315e799a6027ff6cf4c0902fd2880628b4746ec300cb2ea160fefb03fe339044c8afb80014cfd930010ffaa),(4,0x656556256156,0x36252f3bed85d1cc87edddc2094836cb800172fe39000018afd2401b7de00045a70101669c83078d0024c1c007f7db2),(4,0x566266166066,0x8280184cde7aa60d078fcddbd06042ee8166c0d6fe1001b1408a23f36016a9a1a),(1,0x666,0x1b00545e081850db36)]),(3712136,[(4,0x960920910900,0x1b81dd25b0410dab4c134176128c008da01484f4600a7befc9ca2833006e4036),(4,0x680280180080,0x4b138041fea118116093e9e601b738001426966d806d547202c98000cd4f820b7cec003c1fa85310507160012d8e803003fda7a),(4,0x921911901880,0x1ca2ec72820c2410f3c4db7c6d8000833f6c080c0185fb92a8ba2036c19b8e77138000493a5020603097422),(4,0x281181081961,0xb84c20001709ed04308848fd0a99189b017b073e1119096d010bf8d0126c0003737926db46),(4,0x912902881681,0x2d1e8a8cbe720000c57c110043825bf1980112c83c9cd940ce8643f07c000258d156cde2ac004707435b6d9a),(4,0x182082962922,0x6c01d3ddf8d901ad27e8c4a446c001452be6401919ff99795e836e527d6436efdb6c019c157d8400970bdba),(4,0x906882682282,0x224f00acfa83850001357bb11800842f6ae6083bf0347443000761f76d9a014c36a2000b2dfffa),(4,0x86966926916,0x63d7cc01cd6e500100009cefa46005d19a861a40c0d074d101d3840457000308e811001ed69c9920c6f83e002050fa2),(4,0x886686286186,0xdb6c4332e4143cb3b4041b7e8f0db64a010676ac0de9bb0067369ec69f81a07bc604b3ebe3496),(4,0x607207107007,0x819126001968e400c779e7e8bd574a6283430782f334dc2bd09cf428882e0003eefca3571a7303fcfd9a),(4,0x217117017707,0x61062e781eff9bd4c1f07ca045830f15afa81b6c005fbe4db6c1360078be176da2),(4,0x127027717617,0xe804efedca02302036e405b03f5ccd2e8c8004a9fc93706be93ac02600943c8326c105f5778941907c2348e419a),(4,0x67727627227,0xa005bfe0003d6f81851cf002b8df8986010a5c809b00428a3f50b01d08001ac3fabf3606383d2cd9a006),(4,0x767667267167,0x182e5d8d30f25e00212e78e9b600636f25bc09fb4f4264c01ac17b980810db108911c0249c001157599429f8004f1d0de),(4,0x677277177077,0x29cb6400182b7891c10bc2e10229b6f4603d1b0698aa393000179fd011b013947082123019c1c20332f476b052),(1,0x777,0xdb6e9301e3dcdba)]),(3753096,[(4,0x400200100000,0xc397dcf920008d63e91836000b03ea221d000b12f6cf1800387600022aca022021674316040de24045fd40010b7ff8a),(4,0x210110010600,0x1b025f4c001340e61f86980bd34bb1c080042ed30400bd9f6e91b336cd1007dbd818436c00c21c7d2),(4,0x120020610410,0x2001725fdc80019bff04d0dde3b2e80486bd4e00236e8ac5fbd000249f60db0008351f6f9b6a6117bc00d43d18a),(4,0x40620420220,0x6d8017917e2d801313cd220000df7cc40017579a19d7006b9b0e040c000e5bff6369cc0227ce426dde),(4,0x640440240140,0xc02bbda091b62890517484c32e78009358000407f8c8121ee3506ccdb6e4da31bfc0029003e5e10c821822f631f86),(4,0x460260160060,0x806d1f6f7f4dcb36077792fc0c1fb580135dc0f10c0100b90e761a890d8003f5e8269b000824ffe65045a346),(4,0x201101001660,0x10afb0dd936d19600297b5ec501cbbc001287d96c03fcc30c5acd503d20058023d5310fd629a363dd2),(4,0x111011601401,0xfcef000b67c532c1a203fc9adc001e68fa30401e7b34db6e0c048ec00441e6a9b6002a2abd50063bf6dd2),(4,0x21611411211,0x6dc140103949b20ccb21b6446db7668000142f931e7e600053f3ea4da2),(4,0x621421221121,0xda6c85ce68605d8e0015d7c6fc436001e9bd994000735f9446c520d800058fec88db1984e6deda3ff01fe),(4,0x441241141041,0x28775800c1d2bc000dc9efd886c0133cbd040d70f9b2500035dafd8c30e219c004f6376480ff2c1b9343ddd41ba),(4,0x261161061641,0x55bba1b1b6acd809c9c0014470b6c00893de780ff100786bd99b012bfa344d98026d92),(4,0x102002661461,0x63a9ed1c980d817606a0c21e41b14db6cc8db20802ba2f46b3014e1fb7314719a62),(4,0x12602402202,0x86db61004b47ba45002965dc60a4860021fb47732619f478c86f948002caf66db008fe67aa),(4,0x612412212112,0x3a5c80041eea06db418a0fa81b9b6098204d081b04e10c017a9fd9480ee4164305b607584e44430535074b6),(4,0x422222122022,0xd8000fd7f84101f00607841acdb60802147d8262727005cce8560605b3dffd19813865053080fd1aa),(4,0x242142042622,0x6205f7d0414003593000403ea02cc2fd773836d8a10ca9c46d051cbb80aa8f57a336dba6db16),(4,0x162062642442,0x2043eb6088f9c0012bfe1100011ffb878dce542b83f48049b70cd8b62c74e250ea0d8a),(4,0x4662462262,0x61c47c00f5de25b03734fde330ddfd4199b04753da8226a400004505e06c15409efd302f82ba18a0c01a4300020161022),(4,0x604404204104,0x1b3075617e70b4c00120ff59a4be00bfb983536dcb91a2ec4141bc4248f806f4bd18d809f7800427a42),(4,0x414214114014,0xdb7646c01a97f7939b6c00d58c2024db7e9b6ed990d95c29ded09930010bfd0c43bb9b2),(4,0x224124024614,0x320ee7e72146104f21d246d82408c7a0c50000a3e8f043d2ba18000419f31401a8ec394d02feba64802b6001727ea),(4,0x144044624424,0x103cb9c9025a0d80aea5bcd36c01b47f030a335d21cb8c1d005000eaf282120408d869ff21e2),(4,0x64644444244,0x8098abe808db608c065f3a32362b601e6c94305ac236316d730cc006e33d068a0062285fc8a08c24db8ba0a),(4,0x664464264164,0x60c06ded3d4800106f43a620000dd87b086db6d93201bcf0009f5c832601bd43fd830804f67b434000c467a2),(4,0x406206106006,0x6c00445ec3977806ac60004b8da024c0020cd854db6d591a41e0c1b1d8917c81e24836c415700b4f000455d822),(4,0x216116016606,0x5b8b007e360020104b26d0d99261e000879e27908d0360b0818a9b6729790f449b600121afaa),(4,0x126026616416,0x9b21559b0d4db094f6dd008ae5a0000ca4fd328238dba7600002a0bd1001d869ecdb6db5367a2af9c2),(4,0x46626426226,0x1368cda25002f97da27e6f2182791c6e75ad03431c7474cdb6d89b6db96),(4,0x646446246146,0x30456fc000edbec8d739b3bc03c001aded05dc80595423941e888bc01bee100a9cc2e110bd0ab60271e105980d8cb4a6),(4,0x466266166066,0x1991b7476c4004bdedc20818064cf902ac1fa700356e814db600e0d7b5141b64cc437c5000509f62e),(1,0x666,0x6d8a7557722dbc0a2606a04e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(3851400,[]),(3737224,[(4,0x300200100000,0x403b6e8244374874590f0da2fdb5d40536d451b0049d3f70fe6c3145800eb1a5ac0265bc004b57dda),(4,0x210110010600,0x132db875a829b6018af3f8a50db786dba44300155fe86db3445a4c02314e86e),(4,0x120020610310,0x2186621c002c17b044601560fd5914ee0014543fc980018edf466800dae6000aaf6306825300249f64740b824c9a72),(4,0x30620320220,0xa1811bd05e6b02fe74e4d8008e3ff0bdfb464e406d07d00b41f283004920ca0a4db00044cfc13054bf9a2a),(4,0x630330230130,0x4abe8e1b6cc226dbbded09f37503498a436d92607022f4223d36b002),(4,0x360260160060,0xd8a0b141b0b0d0b74d663797d40cd407bb7300039334566c1864fb65b3a317003066d41136d89b6de2),(4,0x201101001660,0x3400aff4e805801cf9f8b36d898384f00b4a87bd4c3009a0b280d362d6fcb404904e517d04d8782fd92),(4,0x111011601301,0xdb4369b1a3987a56c3048108e77bb36d90a382fa096126bdb02418005471e8905fa3003d3f03404283800281d6036),(4,0x21611311211,0xdb15a387a4887877d3760688c000510ff3cc1d6e43f498042fb502283700d74ed0db3358f60c59b0a4c15a842),(4,0x621321221121,0x127bd1d26c5f753218a20208780181dee8985bb0bef12d886851628006c0448fedc26ccabff21ba565b0dca),(4,0x331231131031,0x402b83f50058066f3d8246e4818575c89b0023bafbbd201872600133e84172700032cfa260160fe0000c7be8d8375e5a84a),(4,0x261161061631,0x36c0004d0f8142a79218249c876d87e1bdbc4466c4204f4a1f44a430c9b6003457e0e),(4,0x102002661361,0x6ddad80cfbec510c80db800833a0150d90f682c21b157490fdab6c00caded73453f1bb90c9d306),(4,0x12602302202,0x261a925f88db0e5e88721ce6025c600103e88880043e3db26db6a803b8b000294c2044c221ba1860db0006937da),(4,0x612312212112,0x109ece00ebeca0f080158c3a111830792bca014db44931b21ee000456e86d85829f68901d1f902361123e1012),(4,0x322222122022,0x182129d10d80e6987b34c43208023e390c5380a67ce824049f74426d800281ffc21b600045bfca),(4,0x232132032622,0xdb7c6d93c4d8d1d201800b28105036d8000266fb48db603d3788422b7a7a131077c00fdb507361b72fc000438d826),(4,0x162062632332,0x3080ce00142e8e20072f4fe0e6d800a97f061b2fb19e6ccc31734046165dfb6a8565a3323491d67746a),(4,0x3662362262,0x18312fc502421d3edb60b17af600b1b3ff462990176004aad895020e4531f00784e926d9a),(4,0x603303203103,0x10002549fc0db6000c13bcd981a8c70001a27630103816924b50a4c5a3f981caf3601fb39b14c0c26f74201ea7001ab7452),(4,0x313213113013,0x236c820062fbec14107e6001a8ec794010c73000424e80c3060045c3c56037f6106a3ee1c811b009c786012),(4,0x223123023613,0x18a020401233d059b003192fd96db4085f7f341530a3c7a188de269d34c003e6d0021800649eafe),(4,0x133033623323,0x341266cfa18d8338fc81fa236c60163bb4453002ef5f96067d7080536da181cc8c001846c4a),(4,0x63633333233,0x74127b2ba7981d2bc002616f34c11173604002e7d8a736adfddce5edc550d074c43000091de0d356),(4,0x663363263163,0x104ef5c0014ff081cdb60001c4f9a6d801f85deb600184be1902b746c0141b7299516b466d1018c6003127682e),(4,0x306206106006,0x20ae5a83100420d8558ee6e00438e8f4db6c13600745ed8c009d4fb84d84219ded4db6c010cebda2),(4,0x216116016606,0xc1881c004afe811027038000320f2520c0113fdfa4184666a0da2403e9cd40080a46c00ac1a0b36003299e68c00131e101a),(4,0x126026616316,0x100918e176d80217f7f30fef436c1cb7e014ffbf6c804d5e60e1a6268dc398219b6c5e3e18000a174c6),(4,0x36626326226,0x11771e8005b2cfc4d801c73eca072ce7262a38e6eca85e40f4aa5f36acdb66b60021187ea),(4,0x636336236136,0x10074d6d001814afc0040187ba6db0e96fdb4936df246c0a80ba1900297b50949a401e9a473426d9479661002),(4,0x366266166066,0xc8e0e0c66e1ee897cdb704c00914fc630002d95f141fcf7d398001c77deb36d8043000340f8a),(1,0x666,0x21aa309a83001091d02e)]),(3835528,[]),(3708552,[(4,0x300200100000,0x10315328fd038413f749b0788e682b6c058707464c19afec00280db14ce0c506e024f5dfa0b6),(4,0x210110010600,0x240db63615aa776049b1251ec000bcfa3c8dbb440037dc000acb50d180204f6cd8c013dce8258176f00110f402),(4,0x120020610310,0x6c007c6ef25b769b004debda1b64b17f9a4b10d80051b3ccc181e480000080fd59058bcf6297f79ca),(4,0x30620320220,0x6d811dbe432187c8a39a408c4a3deb02e953c000c89fc9b601b6f4236c06229e809804c1a40433de025ee41ea),(4,0x630330230130,0x1b6c02d71804b1bd014d90c577cc226b3d4190c02bbff00012a694ec005abc81210c13ddfff502314d76004187426),(4,0x360260160060,0x6c008aff03605c8a73ed421fb00425a383089fcc59b60328b17a2db64cd8285ba83426df2),(4,0x201101001660,0x804acd1b15802f2bb0a58527e004f7e7a6d800cb7fd10de33e1e86f136d8009663e9cdb38013ffb36),(4,0x111011601301,0xe37bf58003bf3444db6660d923c002a29fb0ea0d0dcc5087f3f323452000f0015db42141b0568cdf486),(4,0x21611311211,0x30a5ddec9dcad4dd90e198560f005eb23e8a1836db1f511800385f61b6d939b60028bf7c98042da842),(4,0x621321221121,0x18797f98ac1733db04d80217e1021cbe44dd8326c228c39d9b54329d088acc643e36e9e),(4,0x331231131031,0x3408000088bc420de6d130d8204086095714e43936054ef3d06c81adc3001c9e8e9b66a1ca),(4,0x261161061631,0x1b6210003977830b1b802eddc14656ea0dba46c86a6a0680b6c9086db8304a45802947c842),(4,0x102002661361,0x4c0016dbec95079b134e0011aa69092c28da8248000f0bee209ff00165bf99807b590c0d9a),(4,0x12602302202,0x12050046a106c0bbb17fd28447300327742a0c03d294dbf59b47f50666db6657e10bbc600f874c6),(4,0x612312212112,0x180411f669b168e0333007200108c0cf1c740646066b1d10db629866b1c000fd6c411a8a6),(4,0x322222122022,0x481d8061f76085fa6a0d92236003b33d5cdbbd50d41eff7bd0daa6c341a741094fa800273b4b6),(4,0x232132032622,0x1b606db0098fe103260fd3b00125de4214d59d33fa5a663f0e6e0d992623615183600492bf0301f01a1a),(4,0x162062632332,0x10a346461e88f204901fd3edea6005f4d824db6ddb3323c866cdb726dea),(4,0x3662362262,0x625f9d006d8265a72c014ee73734d1283102c5d21d0601969eff497b400bdf1de890043e1a0a),(4,0x603303203103,0x1445f00660643870a2bda01c41b3434d032b984709b071efb81f3720131d0d429017cf60a8c0c03fbedcd96c035933dca),(4,0x313213113013,0xc03a79a19814a3c00180fa11a063dcd9015eff50a660bf8bdbad82ed43d0d13bb983245121c00599a0a),(4,0x223123023613,0xdecab7e63f404c28ea6000b574a495361934222683136e6e6084d88989fb0dab316a2da20805b97bd6),(4,0x133033623323,0x8d801d0b7d2c3a937b1443666c06b5fb6e1260cbf47840060c83cd10c3ec200003407cc481bcf01fe),(4,0x63633333233,0x6c000542fe50d8532074346e3d1e1b39c5b78de6012bfa800206c148141b60b93c06e7ba12),(4,0x663363263163,0x49b08e4ab5a30649b0000c91e088600270f81405b19801fe1cc59b6edc819b58001b55a522f3e6db9b34f87a22),(4,0x306206106006,0x2002443d10b0cb3edb066ca9a5b9c060df26172e6f6e4040d3908621b002a65ecddb05ea0cfb66),(4,0x216116016606,0x6273bc014e07e9188f47e9301e1ecffcdb6ed0a036063b8bf20c5b600355bdd4d800f7e7f46c0254ba12),(4,0x126026616316,0x6db6c23aec019d6e409902df9c0046eea66120ca600c82759823af0024ae43979b24adf8006e95a5156e30039d6d04a),(4,0x36626326226,0x1180002f3f01017ac32815183003b0f7610db1736d9b0d537f40a9e7654fa0c1370e),(4,0x636336236136,0xdb7b27723fe6c6219a464c693ce56b0e520e4f27b0025c174251ec5fdc4ed3d36c2130a7d40960d41a),(4,0x366266166066,0x908152cabc81139eda3cc138f002edd418c05b4fb24db6d0a01362180007cda32500b883720a6c004277ea),(1,0x666,0xef3506e53649ac4b98a)]),(3778184,[(4,0x300200100000,0x360221af4736008a2d2936db7569f300c8edbf8e608dbe002057fb6ca14a0784e8ca1a40217a52),(4,0x210110010600,0x8d8a219bcc36d9920c0120f434db15b084d3b4769810b78002c4bf58eabf219a),(4,0x120020610310,0x130688bd41de3ac780550ad41d9b2a98fa7421dd6d25222b65094a189fa1b7d8136dbb6),(4,0x30620320220,0x1b001dc9beaec2273b0dda41b56db6c54c16f6d27b3a500939f35074db6c9800530f7ce),(4,0x630330230130,0xd41a6c1d1984362f9b430ba2b7200400ce3d29342f733d8e236cd5cd7b1db8822ebc423000427f2e),(4,0x360260160060,0xb570251e6698360904961c00880f410805436c0008c6e867a60041ef898cce9800b207496800a67a391800356f06),(4,0x201101001660,0x1b62398568e4c0423bc20c6287e8dc21800ba17de380ff236c8db6cc4d1c2dcd9a),(4,0x111011601301,0xc39b0edd4fcc1cdb01703d433407f882525ec3c10852b69fa0a441a048030346041bd0e1323b1800d16ca0d6),(4,0x21611311211,0xc15b4fa0536c0084b4c66c001cfdff4861c6446929b6fc801d5bd4092360600b15a02),(4,0x621321221121,0x136d543600e41be43d360207b465c1a4e2f74026df2812c63d8a6c0023db3c1b6c03ff0cffd01fe),(4,0x331231131031,0x1816e53a04c144743b32ded3db8500dd18000c25e0e82497366436c5201fe637c9c831302c98f41a),(4,0x261161061631,0x3094fe002f7ef45b0030afbe13606af0e0003ddf41300883f6d80ff4d98834c089b497af6b03030ca4e868e),(4,0x102002661361,0xd80769e94980085bd13510460061379a6db643aad0101223050f5da7ac0a68741a),(4,0x12602302202,0xd89d0bd08d00ebe1e80886001577b60d84985c00421fa5b304579fbd3605ed9e10139b6a64483803f8ba72),(4,0x612312212112,0x21b0002327e4880078dec53602ee21ff257f800779c82b1ab1a36fcde040f63c84a805e0ba249b06),(4,0x322222122022,0xd821d2f7a6db34468653b0f10827e0075c7ba36c532b780aa5e0001c9e8c46c0016cf8a),(4,0x232132032622,0x104789a8318600725d0510992c1b3ae9c986d4ca18cd80088bc0001277eb9b60e),(4,0x162062632332,0x180a823adc706b46ce10c007854f209fda842913aa0f9e0c18156b800a13a4a15bba372f6de2),(4,0x3662362262,0x830046000db7a6a6ca109173bd0d8dd00b22034473600abc6986206ff000a25faa980e6ce9428000109faa),(4,0x603303203103,0x43602b337c017ef372f28d8f92bd0e201c7c3000159f61d30636e7261878b8e0005cb841e98087db630c30062d5a02),(4,0x313213113013,0x20226060002d968ca0711f5062855dcdc202eefa1d20eebd400014aef1721b14c6278e701af3011872182),(4,0x223123023613,0x138116ebfa145eec0823840ab60179e600b6dcb236011073bcda24a6c50402fdf6d9a),(4,0x133033623323,0x6c03c2f000299e986d8013edb84b1e4b21bb07bfe86e9b00045df6600893454630c044fd87391d004ae4ba862),(4,0x63633333233,0x1b6c006053d0d4324c228f9d867be844d0d21198000985d42faec009ad9402e20b766d40083249d182),(4,0x663363263163,0x804e76d031b6d83140000fd7e8eefcd006f9e3081526e116ce82990431514d00436d92),(4,0x306206106006,0x83ee5c004fec20069906e0e8048c068d7b250c0116afe532848c1be4db6c0d841501f42a),(4,0x216116016606,0xe07c730e081c20257e9c8c50146220e8e66db6a98117f7c8126c536dba08c0f6dba),(4,0x126026616316,0x6dbc302cc6fa1150d802c0f6eb6184d6fb1670decec005d3b90b53709b600dd7723a8037ef60000feff2),(4,0x36626326226,0xddfc86db223001469fda4db6c538fe6df21fc8e8626c06d07bb7483006fd800324d35fb01835c83a),(4,0x636336236136,0x36dbc4400263fa810cdb000725f211b6daa46005d1bf7334677cd0ba3540528769eb6d5e),(4,0x366266166066,0x26000241791b8378e7a1e26602770ec86e60005d77ba66c08078ffab262c7dbac253f3a36daa),(1,0x666,0x7b3e003145f2986b4f5a02)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List ExplicitEntry := [(3749512,[(4,0x300200100000,0x361ab5e57a0340b43d90d907fbc06a3d80013fb63c6c3c0549d400006c2f778266e86d0d8cd63a8026c04f2da41b0521ba2042),(4,0x210110010600,0x1005747000da3ec08c438f9ba600e064f0640011ebc11005f571b6db60c7927d0336db007d81fe2),(4,0x120020610310,0x6042cd83fd4c0630d7e4a6c005dc7f020009dedea96a39800236ffa5837364a00e5eb001228746395c7da80a),(4,0x30620320220,0x44c009b60014ffd1362d02cd30618004a34fb4db6c029cfd91b3d89f68291977011268000f743c4dc00c2a27416),(4,0x630330230130,0x1300c6db90421f5ea23b1f24cb8076dd1416af40052ccfa246c0491fa09b2353cea0c1201cb5ef912f68001ab879a),(4,0x360260160060,0x2425fe473a3780f259e101bb6dbe581913fcfa48008a2fc48db053030ab4251b6d92),(4,0x201101001660,0x1861058aee14f5d601cd0d60c64608a3db4033ac8e0001a7bd93020df62b600e27d19c60e860535afb0645dd0a00e988e866),(4,0x111011601301,0x275c8622477c209421b634680d39e8c4db76d807f7ede26db64e6d9a),(4,0x21611311211,0x26c99cb896906db7488613d5ee86d846e06000757d049a310d9e1f8d8cc4d800edb46ecd9a0e36077746000a4f436),(4,0x621321221121,0x120c41105d11aa9c73609209007efdda430283dcc0698b24380003ae7da86c59f5800157fa42606a4eb041c803cd23681aa),(4,0x331231131031,0x6d800549f351354d80a81d4f0503a3d4dc808e0ee0612778073e5ac188c95a800a9859e6506dea),(4,0x261161061631,0x1b483120607f4977cb3601283f409b0042deed3600665a6886065a9d4259b6ed3641dfcf9a2),(4,0x102002661361,0x1b6cf602af68810fcd8031487cc8c00fdf3e0e980033a25f6165743000887bf083f190fc284d1f2),(4,0x12602302202,0x3600565a81237dfa000dcd2f8a420e686da2641d10be709b16141da0a1836d8899f20000439fd2),(4,0x612312212112,0x13000fc3c1315b28ba3b9b68804cb93c3999701c030cfb03450000b1a7ddb1201c9abcd83232ed20d811b6efdba),(4,0x322222122022,0x1830006deff286003f5fe2e5eafd8686c80cdb7230dbe6101021b50e1d0c6d88e2d6000bdda812),(4,0x232132032622,0xdb68651d9720a87f7c8706c84f3094c1d0001760f3304a89800694b434d94a12ba28c007b847c3e),(4,0x162062632332,0x86de193d1005004de210f9311af3219243726f4709b6dbd50d0075e865002),(4,0x3662362262,0x9801523bc85a86a0c1288afd049cc578578000a39c84db37cdb6ab0db6710db211b000187faa),(4,0x603303203103,0x5060093d73a8337ac80003d77edd3000827f42364d81b2d23f8cb95e8493a6c43c6008bda83a),(4,0x313213113013,0x13000637de8406b93ec53600f27d05b6cd141cc474ca680b061ff7f74e294e86500e8b46db2),(4,0x223123023613,0xb003087c0012efa088d9e662ab58093a0c30c6d001000a49a128209f36380baed69e90032261041b6c5e9f37e866),(4,0x133033623323,0xc539e008c746369b21f99210db04c95365814360b21401288af4a46800a901df011b04c0fddf62b0603f3fafba),(4,0x63633333233,0x2196b1ed401610c2f46a9825d93601980c0bba7a10c01c48ef33d05eff444db60c1e165041b03a8e9a02),(4,0x663363263163,0x5fbd0ccda3304df6740665066886ed20c166c00034b7d9b6d1e988606daa),(4,0x306206106006,0x236e0b00056cef79866b1e0736c0bd1ced3d3054dbdb418300156bed1360ed79d0e300497f903a),(4,0x216116016606,0xb060003bcf36c30bf940cdfc9072e95b7a000acebc9360267f0004c4f71830026cfd9310cf38afa000c1ba),(4,0x126026616316,0x606dc7df29801440f37200a556f64d8a7867b7e8d0d8085bb415056dbc006737e2100036f79a),(4,0x36626326226,0x6002abf14a1b86369ccc29306d1a277d0ac402f87b713d700e9fe80536c1e4feba0d88c3b80126ed836),(4,0x636336236136,0x313df90ed6275f004a3a5221a2b9f8a68ac01e6ee429108770870001b9de431af014bdb02a003687f1300c12ba02),(4,0x366266166066,0x224f6f16e0b348ea069847b2e4681350002e8f729b6c5032a4e5022604ecf6000236f32db76),(1,0x666,0x14300503efc1fafa8c6)]),(3847816,[]),(3720840,[]),(3819144,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
set_option maxRecDepth 50000 in
def c10rows : List ExplicitEntry := (((c10g0 ++ c10g1) ++ (c10g2 ++ (c10g3 ++ c10g4))) ++ ((c10g5 ++ c10g6) ++ (c10g7 ++ (c10g8 ++ c10g9))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 19)
    (selected : c10mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2)
    (hrange : 6103010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=9) (cut:=7) (depth:=3)
    (prefMode:=c10pref) (by decide) c10rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c10g0ok c10g1ok) (goodAppend c10g2ok (goodAppend c10g3ok c10g4ok))) (goodAppend (goodAppend c10g5ok c10g6ok) (goodAppend c10g7ok (goodAppend c10g8ok c10g9ok)))) hp hl selected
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
      have hb₁ : 6103010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6103010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6103010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6103010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6103010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6103010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6103010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6103010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6103010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6103010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using hcount) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H3_R1_H3_R1.H4 := CryptPrime.PacketNew.excluded
