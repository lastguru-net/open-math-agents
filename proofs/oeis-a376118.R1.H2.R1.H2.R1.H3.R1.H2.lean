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
def c1pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (1003010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2213210))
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
    (hrange : 1003010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 2213210) : p ∈ ([] : List Nat) := by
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
def c2pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (1003010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2213210))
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
    (hrange : 1003010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 2213210) : p ∈ ([] : List Nat) := by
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
def c3pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (1003010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2213210))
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
    (hrange : 1003010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 2213210) : p ∈ ([] : List Nat) := by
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
def c4pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (1003010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2213210))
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
    (hrange : 1003010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 2213210) : p ∈ ([] : List Nat) := by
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
def c5pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (1003010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2213210))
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
    (hrange : 1003010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 2213210) : p ∈ ([] : List Nat) := by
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
def c6pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (1003010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2213210))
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
    (hrange : 1003010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 2213210) : p ∈ ([] : List Nat) := by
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
def c7pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (1003010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2213210))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(2637952,[(1,0x0,0xdb711aa)]),(2688128,[]),(2630784,[]),(2639488,[(1,0x0,0xd812b3d0681e2)]),(2527240,[(1,0x0,0xc1b5640236ffa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(2539528,[(1,0x0,0x2546dba)]),(2523656,[(1,0x0,0x5d8e826d82)]),(2396680,[]),(2408968,[(1,0x0,0x237027fe46)]),(2507272,[(1,0x0,0x4643276)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(2360840,[(1,0x0,0xdb6d4dbc6)]),(2459144,[(1,0x0,0xdd0b95f366)]),(2528776,[(1,0x0,0x870213e)]),(2373128,[(1,0x0,0x1181a693b6)]),(2471432,[(1,0x0,0xc901941422)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(2541064,[]),(2523208,[(1,0x0,0xa3d16002)]),(2396232,[]),(2408520,[(1,0x0,0x445c810500a)]),(2506824,[(1,0x0,0x507c2177b26)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(2392648,[]),(2363976,[]),(2376264,[(1,0x0,0x3ce0fe721ec4316)]),(2524744,[(1,0x0,0x14092852)]),(2397768,[(1,0x0,0x2c00222)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(2537032,[(1,0x0,0x280adf2)]),(2410056,[(1,0x0,0xdb76406)]),(2508360,[(1,0x0,0x473212)]),(2621576,[(1,0x0,0xcf547a818fef306)]),(2392200,[(1,0x0,0x7d9f53411a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(2363528,[(1,0x0,0x28146180833dda)]),(2691208,[(1,0x0,0x143220c0a)]),(2662536,[(1,0x0,0x61b91a)]),(2433160,[(1,0x0,0x4d54316)]),(2531464,[(1,0x0,0x55ad289a2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(2375816,[(1,0x0,0xa7fa61b16)]),(2687624,[(1,0x0,0x11b9bd6)]),(2658952,[(1,0x0,0x21414232)]),(2429576,[(1,0x0,0x28603b6faa281ba)]),(2527880,[(1,0x0,0x142820a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(2630280,[(1,0x0,0x36d8c3ed2de)]),(2400904,[(1,0x0,0x50f84f7f396)]),(2671240,[(1,0x0,0x260202)]),(2441864,[(1,0x0,0x30421aa)]),(2540168,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List ExplicitEntry := [(2655368,[(1,0x0,0x3028c26ada02)]),(2425992,[(1,0x0,0xa80c4218a)]),(2524296,[(1,0x0,0x1411286a)]),(2626696,[(1,0x0,0x4c2d3d1ea)]),(2397320,[(1,0x0,0x6192306)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
abbrev c7g10 : List ExplicitEntry := [(2368648,[(1,0x0,0xa1892a)]),(2638984,[(1,0x0,0xa01d5e8221422)]),(2409608,[(1,0x0,0x15fee805192)]),(2507912,[(1,0x0,0x21b7370e)]),(2623112,[(1,0x0,0x4869412)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g10ok : ∀ e ∈ c7g10, c7valid e = true := c7good c7g10
abbrev c7g11 : List ExplicitEntry := [(2393736,[(1,0x0,0x906e0db36)]),(2365064,[(1,0x0,0x2606dca)]),(2463368,[(1,0x0,0x6a08db16)]),(2664072,[(1,0x0,0x320e766dda)]),(2434696,[(1,0x0,0x4e903397da)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g11ok : ∀ e ∈ c7g11, c7valid e = true := c7good c7g11
abbrev c7g12 : List ExplicitEntry := [(2533000,[]),(2635400,[(1,0x0,0x9bd1a046)]),(2406024,[(1,0x0,0x19418daa)]),(2377352,[]),(2475656,[])]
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
    (hrange : 1003010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2213210) : p ∈ ([] : List Nat) := by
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

def c8mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c8pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (1003010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2213210))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(2637952,[(4,0x7420,0xc3152fe27c3dcc1d2210f07a326295e34411b062005184f120bbbd182)]),(2688128,[(1,0x7,0x887948d92)]),(2630784,[(1,0x7,0x4368700254d7aa)]),(2639488,[(4,0x4320,0xa007393b06b00a1fe093b1802359a4a602d471190004d1fa723467f8ceef2c4760d82)]),(2527240,[(4,0x7510,0x180df3dc8b0530d11812c68f560e2fcc9368730ba14c19b8f44a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(2539528,[(4,0x5410,0x6c0966d806cc02603c93c4d1260308f764ac7fde83002def82)]),(2523656,[(4,0x7510,0x8d907dee8f9090003b0f6347f61936e6043fa02)]),(2396680,[(1,0x7,0x286df9805e57da)]),(2408968,[(4,0x7410,0x360cc8350913f68df24cc200777f7a8800871f24042bea18880d6b8f436db56)]),(2507272,[(4,0x7410,0x440c3fc03407c9301fc5f6cb0217f3a30f4c360231f4536410d82)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(2360840,[(4,0x7310,0x278f2a4228079cc051199b6aa41b005dcf3100a4fd8b8436d4a0d82)]),(2459144,[(4,0x7310,0x2779637ec2a407d9d0146dc23a7991cf213e6c590306ceb310fb6c22)]),(2528776,[(4,0x5310,0x36dd8456f729b05ba3ed0f29886e5536a1d53cc88f480bab496)]),(2373128,[(4,0x7310,0x3601bd9e221a9726f4c0bb9f7310db43601247d9a81408a03857d06e)]),(2471432,[(4,0x7310,0x180582f896c06a3ed19500dd1050fc07fb819b6c4005aef2736d4d80e6cfb2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(2541064,[]),(2523208,[(4,0x7510,0x981b643b560299e9882180de3896cd0021206966dfa)]),(2396232,[(1,0x7,0x40848d1146dba)]),(2408520,[(4,0x7410,0x61e163bd2d35042d33d40108018b77ba6c1360554d438db06)]),(2506824,[(4,0x7410,0x18297fd151a5ba2950da1b14db0711ce6614882dcd711b626f80f42)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(2392648,[(1,0x7,0xc00ac8fb4c2a)]),(2363976,[(1,0x7,0x6c09b1df84df2)]),(2376264,[(4,0x7410,0x42d17d1c602089a42815327fa0679a8222ddff40aa844db6ea023ac7b56)]),(2524744,[(4,0x5310,0x212486db669b24d908db341036ec8d8a)]),(2397768,[(4,0x7310,0x1b31e98a4f5c4f3e610db949395d2b6ed941bc11aa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(2537032,[(4,0x5310,0xc31622341646c1114cc52b062b090efa03439c34450df2)]),(2410056,[(4,0x4310,0xd9086dd36d9190108001973d9f0a57a0a65016d9a)]),(2508360,[(4,0x4310,0x6a08d2049a419374c20a3981db06d110c0db06)]),(2621576,[(4,0x7210,0x3010a7d4081e261c70d1062438002b2f066db1b6c1b41b6dda86daa)]),(2392200,[(4,0x7210,0x10d79d41520c10d80220f9217eea0c9816478da362e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(2363528,[(4,0x7210,0xc179d7606886d10d406540729b74c84618a)]),(2691208,[(4,0x7210,0x81fa1b6e6db342b673084d67c006add4cc0feb3e08b23a1b414f7600c074e744a)]),(2662536,[(4,0x7210,0x6c1b34009b311b6d198031afc04319c379406cd90a13218a)]),(2433160,[(4,0x7210,0x1965a75022c19adba400b23e49b001f4fc8db362d6ec0cd8043f7ba)]),(2531464,[(4,0x5210,0x18626062e76a19fec71940a26c3a01920284270450194e793e992)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(2375816,[(4,0x4210,0x36e84a7ca034980443ce9a13316f2002d3f547643982)]),(2687624,[(4,0x7210,0x1cccd07acc26add69855c7b160573e7662403e855b789b4801b2055bf1c842)]),(2658952,[(4,0x7210,0x137690010ffba2001787c96f1873ad8622939d894ec0570b5b0ad0d92)]),(2429576,[(4,0x7210,0x460f2024c1886008f7f3443a4808d3e85207ef7d00a80329d3d40241752)]),(2527880,[(4,0x5210,0x89f94008202d8400cdbc24112352a1b149815a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(2630280,[(4,0x7210,0x41bcb9c3f6b46090121fa29b076bfb910c895b0dc00c0d21a0320022b7c14d9f99a)]),(2400904,[(4,0x7210,0x605cdf601dcf30304d38b3c4ec16a6f20b53686010187b32360c38ee1012)]),(2671240,[(4,0x4210,0x5f57999b44dd1b648addf6eedb77cdb62343fb96)]),(2441864,[(4,0x4210,0xdb6e4c009b09a98d089b1425364324dd26f4dc2)]),(2540168,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List ExplicitEntry := [(2655368,[(4,0x7210,0x50db630177beec61bd5836e920ec1036d8a603f1a87b6dca)]),(2425992,[(4,0x7210,0x3485a6cd100ae7ee8dbe4d80647e061766cc159b01c8ef70aeda12)]),(2524296,[(4,0x5210,0x1b64283b4dca9b3452373a309d01cecc24b6f686d82)]),(2626696,[(4,0x7210,0xcdc750a36c9327a011529004d5f10803a43c13218b78cd1a)]),(2397320,[(4,0x7210,0x11e9b62e6c07cfedc88f98e15c201580a2f7ba45d9d0650daa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
abbrev c8g10 : List ExplicitEntry := [(2368648,[(4,0x7210,0x9efc0794e46801c5f9034906a50d1226180828f34d909caf62db2)]),(2638984,[(4,0x4210,0x6db14d9a204e6e6db24d40108498766021a745a)]),(2409608,[(4,0x4210,0x138d73280111a1b6d59a43151c938231d1c2)]),(2507912,[(4,0x4210,0x383331f487427231b21ab36e5cc82b6014b7e29b646d9a)]),(2623112,[(4,0x3210,0x18c01b0c028b3d54e48d921fd34a5043660579f68b099afa22)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g10ok : ∀ e ∈ c8g10, c8valid e = true := c8good c8g10
abbrev c8g11 : List ExplicitEntry := [(2393736,[(4,0x3210,0xd73314b6db747b3c0253610522c188016f7cd1bef21e6c0a0f6c0a)]),(2365064,[(4,0x3210,0x4cf7896c0203f6aa0c551d12b6f5301347f518378939b089cc2016)]),(2463368,[(4,0x3210,0x1b7c6db6a9934db463bdcc00dd5d6d8225bb1e2b9ea0fc403f10fe2)]),(2664072,[(4,0x3210,0xe4b98323052c682888750c26c9b6a46dda6c04887e4f25c91a0a)]),(2434696,[(4,0x3210,0xdbe7452d0921a1a1180b5ef24c718ffa7526c071cf89a856)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g11ok : ∀ e ∈ c8g11, c8valid e = true := c8good c8g11
abbrev c8g12 : List ExplicitEntry := [(2533000,[]),(2635400,[(4,0x3210,0x980122fa185b6ba09364940909d7474e401619a80a30481adb76)]),(2406024,[(4,0x3210,0x1868604d27e0cdb6223161f67610dba332e647b5fa0a)]),(2377352,[]),(2475656,[])]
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
    (hrange : 1003010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2213210) : p ∈ ([] : List Nat) := by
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

def c9mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c9pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (1003010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2213210))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(2637952,[(4,0x80402000,0xd806efa3e12024e3b536dc98007a1f266cfe24c860edb66da01171dd8d063d1b9ec0a),(4,0x82422202,0x506c147263d934dbb222180dc8e7a4c5093bd8a465cba5430391e2f926c1f99e86cdbd6),(4,0x84442404,0xc1b62c7a3f036d808077c3304680026cfc5118012a7fa710dea6120fdb904e1edc2),(4,0x77472707,0x1b003707c11247c012c9fc443063b798784c0b27919b5850a006743dd2a1bc663882ee6)]),(2688128,[(4,0x27078280,0x5abf400010c1f0b01c21f5250134ff80023be9e6c0665dfd136db6e93094c15f826d8006a2bf060110f5a),(2,0x8777,0x301be70008136284689b00b9340200fd7dc2)]),(2630784,[(4,0x27078280,0x8dea46694e1e0112ff1a8949a764aff0089ff3d54d8336dba),(2,0x8777,0x2600051bea6d8012ecf144360026d3e530c50f45a84a)]),(2639488,[(4,0x40302000,0x1b0005c9e29bf4c67858016b2ee36c1cc8c56d923f1cd81b16),(4,0x42322202,0x4dbd361d006d15981ccae60cf780527b0888db87660933b9cf01006adbfca),(4,0x43332303,0x4072d7b0c4914d41bb5008f877075a74db6c8d805f0af729b04e6d78569025e325b86a),(4,0x44342404,0x104030ebf9802c5fa1b54a1a004ec03a146c02acf414d421a578d1c639e000f93cd8c0306f418850980833a182)]),(2527240,[(4,0x80501000,0x3237ec8d1a6db730291d9e2c5aba0099be9610c0081edf466db68980124b5016),(4,0x81511101,0x6df1a74c0361600663e666c8e9a0ee2d1b258d29350b66d8181f0df02),(4,0x85551505,0x8d9b7902e0f2a0be7de1b0139ded50dcff4391a07b07325cd2536dccc22),(4,0x77571707,0x400434f904b1ee59b72a40028b3282df26db35364f9a53097bdba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(2539528,[(4,0x50401000,0x32f9137ba36ee60406291a3f060023f6bfa26db6a9b6c6dba6),(4,0x51411101,0x60e87ecd11b666d800ae5f614476b9b6ccd80050beee783883b451181482e06),(4,0x54441404,0x110f30080e7f8601998792603f1ed56d8e7a69f121c6b4626242dc00bd5e8ca8231426f2f7a),(4,0x55451505,0x141b001f67c969d33bf860050bec221d3f80830ffb4c3b33f3236639144720c16d92)]),(2523656,[(4,0x80501000,0x26d1601a4ff61da6c4c156b88f6cae793b8136dd19ddab472dd008606c01273fae),(4,0x81511101,0x8cc68206d83960c901884ca0848c06b85f645070b7a57682f50c01048bd44c7c00176fea),(4,0x85551505,0x24dd740003bb7ba43036d7d8ac1bb480146beeb024b1d401c442e50290a),(4,0x77571707,0x301733007cfd8606c6379a236d8ad56c372a6c174040c17810dfb016b694cdb2)]),(2396680,[(4,0x17078180,0x1004aad80540185fda3c811c7e8336d1096bc8360a06edc8de36c0011c3dde),(2,0x8777,0x60db7cb0389f32611c398c32356)]),(2408968,[(4,0x80401000,0x1e42e788d0780091de69848b9800b8da0941a4c16afa59b4d89b25004937608986ba83b6),(4,0x81411101,0x4e5c253f1a6c55e830002bbd158b0bb001fed429c40005d1eae81dd4798a4091ce536dda),(4,0x84441404,0x18fdb7d81368a7c5f534d80024e7d04035e7edeb40396b46c6c07a04e2446ee62f6c2fb61e66),(4,0x77471707,0x61a9b943eb737286de1b9a33302767239430bf43044a1c03fbcf9019636c42)]),(2507272,[(4,0x80401000,0xc0165bf330b0de166025ddca074cebc36900b8409e80c666f9036db06cfe385871de6c980022b7ca),(4,0x81411101,0x36c5b40d746180270d814db6db644cd0805b18ed021b6c00181fba480aec34a36d4934bec02),(4,0x84441404,0x1839af10474e4630dcd81647a1a22fdc05298003f5c2909dc0273abc54c00d247faa00033efca),(4,0x77471707,0x68003d593d0dbb4db01bb7a04db14c29cad424d81069ef51860464d9fc7ec096af6a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(2360840,[(4,0x80301000,0x81670fad6c0730df2540180f00146f41ba30819ffb99003a97c0c078dc69b6001f85f4718fd570a),(4,0x81311101,0xd8008abdf98a3b68d5885b801a03e46c12336e148d802d1fb336ac80049af131514ec02),(4,0x83331303,0x6cc42d98090c180b57910c1b76d2143800d1fd2084c6467c0020cd1da052000f6f0f436811401fa1a),(4,0x77371707,0xc3002b58fb500d90f7f3084b4003917c4db6cde9b766016b5da9b606dba)]),(2459144,[(4,0x80301000,0xc56c01d2f419b0062cf8b9a786d1221e3671fc0db6c598609d7cf11419d3874e36),(4,0x81311101,0x3012ceff2363f59361598265b989b6ed117736010c00db9fd5a6000827fe2800209f2a),(4,0x83331303,0xdb7a4789b0fbf70006a1a6ac8cd34b397b2301aad912fe69ba6819a),(4,0x77371707,0x36db664e4bc02792e166a0547dfa4f349e33062cd5e59c293fbbd6c06b2ef23622c53e409e)]),(2528776,[(4,0x50301000,0x1b6c54013ff026da5e53e8066d932fff50609baf600b15b85bcc0231e74d8a),(4,0x51311101,0x1436c8db6c5419e5c0092bc0b60cd836767000511a39b6db87c8ff21c0cd9f2a),(4,0x53331303,0xdb6486c97173a1230e742c81c8bfa026db336001ae7cbe10f9ac7321b2),(4,0x55351505,0x9b8740da2906da1a8d540a3e8d289cbc803aae2512)]),(2373128,[(4,0x80301000,0x10c43036dca60c7ef60100007b5f69b70500050d5f688c0028df53202),(4,0x81311101,0x3680fca86503ad80bd9dff39b607ffbd89b281a6db6a46001cc5f07270409cb7d8a6),(4,0x83331303,0xdb110c0032a3e9cc03e876886c8aebc7a426c3ec25f6044f99a813605c00192bbc98a),(4,0x77371707,0xd8007ebf4d91ee1e90d3000b4ff215b6ddd40113f00196f0155f94000f3c79ad80563b7b9873f798a)]),(2471432,[(4,0x80301000,0x201a2dc08268b9bf66c06530f9a484db6d84300ba3c001a11f0c80044fec0db0047f9412e),(4,0x81311101,0x80034ef51b30e76b06deb3010a3ed536d92c0c68f6e9b00184af030083fa0a),(4,0x83331303,0x40007fbf180173a3c14da1757ecc012083357cf8150436d2bf6049f6f36d184a7e4000c8af686d44a),(4,0x77371707,0xc36da920db26c222e3b1605fcfb110021a7fb30d9a6d80250fa14564346)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(2541064,[]),(2523208,[(4,0x80501000,0x46003727c34dcb98b1a1d00db24c8dc0a0d921345d0e60aa3db36),(4,0x81511101,0x2231802312ec01350a6cbaeb3cf990215ba4ac7133d06926ce62804973a1a),(4,0x85551505,0x186d9221b00481fce50612ceea30428034fa0140303c004c1b0646d921ce3db865527a12),(4,0x77571707,0xd9396da26db13602dc3d415260b261e854db00c6ded99b2c0061e8cc004fda1a)]),(2396232,[(4,0x17078180,0x1807fa7467803edd864a0a1c8436aa6c0fa1ac827a87bb4dbbdcc60050c00263fc2),(2,0x8777,0x120b7b7e866db344319945b0ab68636ba83a)]),(2408520,[(4,0x80401000,0x1b6d9021234c4c0cc77d80a0dc2340005fd5f89ba7a014dd3d336),(4,0x81411101,0x22a9b54db0acebfa3a62de73f6aca13d064260f85e6d81941a2),(4,0x84441404,0x30de2c058b9f54406d5d8d4579c86003ef7de26285092ee7360051cfa5029436824504401ff9a72),(4,0x77471707,0x4360d43e6c09a1780a8be802db600e988f91a05004607744793625839fb70805301ed61042852e41da)]),(2506824,[(4,0x80401000,0x137c119b940a8e70e86081973001fee74981733d09060378f0001a8fe29b602fd3005db984a),(4,0x81411101,0x455d0e3c93400c1bfc59b928df9ea53a006ccc71b103b7d6c1b6072d7a16db9402501c802),(4,0x84441404,0x200fee969b76a6003407a2c267bcacdb6060b27e804c24c0920d14c452dc00461d826),(4,0x77471707,0x302c8bda0ad9d0c5c77cc05a3e88321328649400c8a6c2223f2015c8fb66)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(2392648,[(4,0x17078180,0x8058df6eda669b440af1a8121927208d84b2f0024a750a6db14836d9a),(2,0x8777,0x46ed6c06d17a0936012b63fd70600042cf16)]),(2363976,[(4,0x17078180,0x112d87d0f0d9a611eda5f46185a4ddf70f9426c3d2002bb7ca041ca58e00267efc2),(2,0x8777,0x142cc0250e8ca02fee1000dab96022)]),(2376264,[(4,0x80401000,0x6dc2db6e8800acd6f23318ccc3f086d90dcd8095fa1182a7ec02),(4,0x81411101,0x100bdfd1486168d51091d9b00930364b9a9c4f27b434c075cba08405de7cfe6),(4,0x84441404,0x884c01f3610030803175ff06d8fd74d0d205aa3800805d026c00db7f4983e33d419bb20a0741a),(4,0x77471707,0xc0eeda84b324a73a124d101b83a2a283b301aefb370c72c2084efc3a1da)]),(2524744,[(4,0x50301000,0xc00258d388d92906a2384cc3668dbc66414a006df8015df452),(4,0x51311101,0x98021fbe42001e76a16980cff50e0de2d0930d0c3c034266c003d6ff260d98d6),(4,0x53331303,0xd92c0143fdfa33ebc829181d8fea1a9b4838f8ffa3263e4e006dfd04e8d9a),(4,0x55351505,0x241540b7ab50a45063003b9e435301facd3d4360cc07d9d4399001f5bd92)]),(2397768,[(4,0x80301000,0x607934e6015812cfd01200ba3c81462fa30498a80baeec05236e8c64fa0a),(4,0x81311101,0x342bd56f45b281812068aa4000d47c1646688d0dcda85b236c9449288bc81a),(4,0x83331303,0x4641c6c085bd8313df80576e70d8246fa136d119979814c01a30fe66194ea0dc2),(4,0x77371707,0x1b7aa6e51f6be42d41119801067f186b57b64981a42be8e21b2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(2537032,[(4,0x50301000,0x1b6c0c1d16103a901bcf6c21a40517e9cdb1b6c9c4013d83fce61f2),(4,0x51311101,0x210be96680613eb4c461badb24d9b6ffb466db64d860d97a216040e7fc2),(4,0x53331303,0x6c96ac1b24c101241b66db638087e864dbf4c18aee824da2),(4,0x55351505,0x506fcc1305684a045a7b730b07d093635a774218302841d01a86d91b00b8b7aa)]),(2410056,[(4,0x40301000,0x9a069d80b934148c199ceb0218175698a30c8c00e71a21b6dba4cd6db7ee),(4,0x41311101,0x60d85d1461b7536cb08318f6c9459b046084f605364042023fd1fa),(4,0x43331303,0x1b601ffb4609a6c4688804086c0608e60641b4f80084bc0c126cd1f2),(4,0x44341404,0x401768e501b35004730f4a48d98bca601115a333014eb608a0998269ba8114182)]),(2508360,[(4,0x40301000,0x4781cd7280dcda91bb9004d816df4730adae6c1cdb11438e94e),(4,0x41311101,0x284d15ac092a5e43e087a9b6c846dd450f36076bfd9a),(4,0x43331303,0x2809f8f45086dc26df1879afa2a4f8821a24db843c6),(4,0x44341404,0xc0308d2136f12866300882d01360391da084001a05f29b09336b45541826)]),(2621576,[(4,0x80201000,0x46c8c183ec0022b7426d45506013af20d83360eb6fb10b6044e7de3206c96bdc043f7306a),(4,0x81211101,0x9c11394918ffbcbc82886019edbf931406401a7ba84368056bae92d02812),(4,0x82221202,0x3033cf644b5236ccd0d37d8e34db000275f420008d3e910037dd3cc430bdca),(4,0x77271707,0xdb3ee52e6076d804193ee9a0adedb6dd241b4e60010e3b9434ccdb000511e0306d8553caf42)]),(2392200,[(4,0x80201000,0x1837feca0e38017d5dfd6081b5180011b7d1a80258190ec4b5f01da8ff69b6ef432),(4,0x81211101,0x14006f3e8536d826d3829bb002eaf6007255f286002301ec35b05234f769b6c0c5e2ba02),(4,0x82221202,0x1b2822341208353d4ca0004c15ec60690e8648c0083fe830bf2012d90378b200ce7f6863bd7c822),(4,0x77271707,0xc0630d434d96f7a790026503862e719403c64e903a200bf434534e5086da207e3c001dcfea)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(2363528,[(4,0x80201000,0xc2f3d14dbf4d82bac9ed1b01d63db24027f33a29b6007253e5501807a000234f2736c0eedfa12),(4,0x81211101,0x1b82119cf4a6c0c3bc0041fd3d100601e000887620db6fd23947303124b180047475268084421a),(4,0x82221202,0x4019b1a12db6d536db1b002b2f67360e192bedd11fec36669eb07e3992),(4,0x77271707,0x60b81fb166024bbd80a6d8360042dedd30af1ae836c110c048cdc2b1fa9e0024bec32)]),(2691208,[(4,0x80201000,0x140c2cc0b4036259b6003d2bc043564b0e6037cdb000213f836dfa4275db002c81d31d19a),(4,0x81211101,0x25836508d1980c323dd32c0f536d8186e87d09988a8f803400bd0a0db56),(4,0x82221202,0x11be5b01ac479b314001830480e5aea16401d37d06ccd80f0def0460e0271e5012),(4,0x77271707,0x6dbc5b68941ba10d3a0932b3837b938c291b639638ff8013af5ae02466d896)]),(2662536,[(4,0x80201000,0x21b83008c3a3170a2b61ab46c23c2dd89b626224feccdb607c523fb66db0360102dfa2),(4,0x81211101,0x973380373ba20c829b09997b7250db749b6e96dd39008f3c003d0f02a19df01ba22),(4,0x82221202,0x36054bf746db769b020927b117d3c0253ed0122301599d08d824fdaf64f2545ae9439768005cdf68e),(4,0x77271707,0x86da12009b60b0903bec5b6d912e321fb3175b600275d60230ac7d418a)]),(2433160,[(4,0x80201000,0x4009f7d04f61653b06c51928f3648600cc03cde21b003d97e8218000c7be988a05391b4e6),(4,0x81211101,0x1b00c167b058628188f6054db6c028000acdfc4db232344c6babc00420f224001effd8a),(4,0x82221202,0x46db24800cc9b404d9a649d80300da70809200b65a536c60ec285f6f9ed800fc7da),(4,0x77271707,0x132ddf5c2023021ddecd2303389ca0342387d014bf5a800141efc304a4f60981f5bf80c0253752)]),(2531464,[(4,0x50201000,0x883ce8dbb646d8e0d81847f4072006d73f436c536db9356),(4,0x51211101,0x420bde8b36c59adf3b94daab91bd00cd839adc002aebd146049433ffedb606405c8cfa52),(4,0x52221202,0x6d929ebd2b157f7214c6aae006bbcea8289f650211bf4218117ff982),(4,0x55251505,0x61107a00d8ba77ba4a401d1c3fb26f9cc1b93003487204620d3f9014db75a27483f98a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(2375816,[(4,0x40201000,0xdb7503abc17ca252780447361d304c1a7780055efa350982dbe61440141efa6),(4,0x41211101,0x185a3b21e93096766501a982685b89b64a0834d18b41b95a010e780208ec298798c023e7204e),(4,0x42221202,0x86c32a97b0c2a2399b8a8fc86a214354e81b921c4b72c04494bc05d5cc9b08e560044e6c0a),(4,0x44241404,0x10109d800a2b4254939b4648020387b95b041ccc0366c201319b3c00a61a226db554010a47412)]),(2687624,[(4,0x80201000,0x60f935031184985d394417a3fd8310daa580002c7f76db729cc619ed1d4b6da2),(4,0x81211101,0x36121ae43163fade6660397dc66d8a906d16c0016678a406fa5ea30cb9ed9a),(4,0x82221202,0x31f9f69e6d9a10d9b601e17ec98ee9e82cc181de35ff4c04853427a368e),(4,0x77271707,0x9b536d9a2531b0c190611be9ec2001067b136e8fd746e46d9a)]),(2658952,[(4,0x80201000,0x10c342836a98054ff6ed71acb1e857302c9e8736d8149c17a311800887dd21402),(4,0x81211101,0x108b047ff42d4b278b6db76d20db08b156c615db50001df3f5b4004b1a873a00207ea6),(4,0x82221202,0x64d26c9d11015600591beccb06d48df2356e66a18284d6c42),(4,0x77271707,0x20ebee431b386b36db05808c7db84c11b961613edb84c88640c0581ec4a)]),(2429576,[(4,0x80201000,0x3187ef78918a83d8ce8b3119ae876db6f0409d6ba1d26c00340faadb86),(4,0x81211101,0x203e96b2d7ec00acb4064800eedf6840c094c394dd28303d38fd9188e51c85a),(4,0x82221202,0x505050d21ce94d0842afa182c49257d9a21834710fc41027801c77c5c9800a8bef136053eaff2),(4,0x77271707,0x230e644712866fbc9a52233641ae258409e003c03e5e2180157bc536c93a30271fb46)]),(2527880,[(4,0x50201000,0x3119ee4335b08a19a22609b3d821544e7447490c18239a026c05fa35087606be61f0e),(4,0x51211101,0xdb2100091dec9f33fc200013ebe650f550c0a979205086c27d4e889b00409e26dca),(4,0x52221202,0xd8012d67b9b0591fe83461b210002dff9736da1a11d00e6019a998391df9bf6),(4,0x55251505,0xb28bb06d029979aa236a6d800527f4a872b06fd236660ff79002)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(2630280,[(4,0x80201000,0x9940a563424906c53a2c012bfd886f1cd8180feed06a140db726104f21b2),(4,0x81211101,0x23118011f3da24dc36de336db2141826d930b4fc00653a32),(4,0x82221202,0x470b6c93094af618182e93a346293f94801cbef64d80419f6e61b6de2),(4,0x77271707,0x21dfe6002c7d1e27ece6c9b6c5356e6e950db6ad0127dd0923748021a782)]),(2400904,[(4,0x80201000,0x43000f1bc5e580d918186c00149f9a6dc36de010674466026cfa20300085bd8a),(4,0x81211101,0xd9bac7e74c066cfa8800655bc19801aa377246e8400a247081c9ba6),(4,0x82221202,0xc13643b1c69054c234d19687dcf3281930db913e8fcd84d79bd219b006a94fead800bcfcde),(4,0x77271707,0xc5c3f00258d8936c1962fad28626d802af1ec917cf34135743005f57eab6e660a0ad8d360113fb66)]),(2671240,[(4,0x40201000,0x26d4db74db76a00b54f76cdb68b2c0d5323bc5c4e56),(4,0x41211101,0x6c0b57c00469f49802987926bd980a00be9663b83e438123fc200009f7f4da004fb74234314f8c63062),(4,0x42221202,0xda313fe8a88d665037869004e80e2f69b045000626f9a992021ca),(4,0x44241404,0x2346e9aba0cda0885a1250060c97432420e23d09302a1b6846c7224f62a08acd410c107a)]),(2441864,[(4,0x40201000,0x1864480009e3fef1363600594cc187f31c0161cd8049b73123b790a713568dc9123c0064ee56),(4,0x41211101,0xc187f46a0226f3a50da901f9dd0982aaf4437419eebda93d4c02556c02),(4,0x42221202,0x9145da21ea6183cd80920d884c0ec3e34d9c300b4e72419a6df2),(4,0x44241404,0x1b052667d0e2057dc308ef90d8d801523fea60420d24347fb72c102ac9b608c0e7dcd9be)]),(2540168,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List ExplicitEntry := [(2655368,[(4,0x80201000,0x1479d2db16b629cfc00b8e692943003e993d043015f9bf8886075a7efc9b70988f0f9a1182b67b56),(4,0x81211101,0x3680c04b63dba4d804457000272390c7a70e6c38b64f7261a7fe8f3f612474726c828e87772),(4,0x82221202,0x86da1b076eff48481e81da04360472bfc5202469ff54dba43a56d00b9fa),(4,0x77271707,0x1b30d1bb90310b024980092fe4460b49f64cc8a601997d49b0013dfecc260e)]),(2425992,[(4,0x80201000,0xdab5ee83919866c54bf9b15060dd3323616008fcf429a25bf1f94129436c88048c7b96),(4,0x81211101,0x186e5ec2087b609b5a9b569b0302ca6002c570a646f510008efff2),(4,0x82221202,0x1b02655b88db6a9b0060adf89ecd84eba118c18510c1a903b028c3000fa879a4308932dfb6),(4,0x77271707,0x23009ffa2cc0f43d0499854533e6d13c43cd130789bafc4dbb0f8721da)]),(2524296,[(4,0x50201000,0x400bf0f336d826c04e5df676ca42f3a532007a15e889defe86e982076d412),(4,0x51211101,0x1824181b6000a2fe513c7a1b0c19a581800402f736dd8401f3fbd9b9dad684e),(4,0x52221202,0x30434c206206c59fb849ba6ce81ac503cdb732ce96008c0747421b141b26),(4,0x55251505,0x26f93900ba5d3a5f10e8db6c126cc9ea483a46d82)]),(2626696,[(4,0x80201000,0x1b6d5435010428d4053091c42000fff79313fb9b03035fee94cd9617be000529d0a935b982),(4,0x81211101,0x136d80da750050131fc20651314c03e7d016002cff54c02ed6fe36d92),(4,0x82221202,0x1418de44e8623169a4e4093601e3fbfcf0ac1d395143be008ddd0d9b1247ee110e4082b03410a07d92),(4,0x77271707,0x4302c217e9043086ccc067df729b6c4249643f480f9f00234e6210db2)]),(2397320,[(4,0x80201000,0x1d0300264be4a360cc0f46dc56ef6089b66bdcee26c7cef300736d16c1e),(4,0x81211101,0x6dca4cd9b6837dbef608a0c51034defb4360bf5edab902b2790dc98354e7426),(4,0x82221202,0x2860b5f8f648c4a69f1b00b1ba226c02ede80208cd36c56d44a),(4,0x77271707,0x6e4f001d95ec8c89ce527c3af3d09b15b609b0b0abdb1c004bd9a02)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
abbrev c9g10 : List ExplicitEntry := [(2368648,[(4,0x80201000,0x3603e693e04378a73464f6fa5db19a77f602cd806d2c3ff48db079b78706d9a),(4,0x81211101,0xdb74959a3749b60014ebddb2219f324c3ab1f611b64d15e45d66d92),(4,0x82221202,0xc0dcdef0452e014ac1e09b6c0db6d530035eff022d39bb2e157098112762),(4,0x77271707,0x617bbdd980c9475024851cccdb6a8a001088fdd9b6dca50cd6d82)]),(2638984,[(4,0x40201000,0x28015b4ffd5001257f87cc9a6c00649e0e9b6cd313564e829b6db710c00560faa),(4,0x41211101,0x30d8024a7c10215fd8b50dbf48308163fa54c072d9f0607eb9852607cdba08a0094de0019578a),(4,0x42221202,0x2180ee2ff00d67e405c60db6651e9438700204e7304c798400cdb684daa),(4,0x44241404,0x37860fff7534c0493a5a6105e3d15305fba3d7d8ca3600308d01c60cd03dc0033cd00c708dc812)]),(2409608,[(4,0x40201000,0x80bbbd10dbb428bf60043edf6d8021c7c3992c77f3800f3f481536996d9a),(4,0x41211101,0x1b3b7479a1b709b766c829837c53dd3d83c36d8b681ef2391240154e67b16),(4,0x42221202,0x2062b1c97d870a604813ec48b034c2e07e001127e6600c41ec903d0f9042d8126157c2),(4,0x44241404,0x906ccc7aa5b0cc8c00463f221880fac20f4c4fb96806d80212f04c188fd2410ff7d812)]),(2507912,[(4,0x40201000,0x374b6098e3b089b6cd21b648db924001c85f8be9406c93a5d86ae),(4,0x41211101,0x6c01463d590481bc008cdd1536d91010bed8249665d04db028892fd4c1617cc0c532f316),(4,0x42221202,0x1b0b94fc80142dd0285e7d0a419d89180196be858000be7c9303647c81820430074ad1da),(4,0x44241404,0x340c007d1fa64027697b60a6481c84b421b6db13a66d8027bfe536db2)]),(2623112,[(4,0x30201000,0xd779b646c11115e64b0da26d888b7cf58438d09360ce7d29203dafc0128e742),(4,0x31211101,0x45b747230009a75e89123d809274249b010db668fe9721b086c6ad3ec6a),(4,0x32221202,0x100164eb06118590f621e642508cbe968b7b8099fa4c05cfa0a506d02419f6dd2),(4,0x33231303,0x60bd0b90b30227d18320a04360040a3c51007621de028bc8001f47e5f3742240a9a1361d2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g10ok : ∀ e ∈ c9g10, c9valid e = true := c9good c9g10
abbrev c9g11 : List ExplicitEntry := [(2393736,[(4,0x30201000,0x188245a812c0c57d8246d8db6fd900469a188059d643b4466680010b7d2),(4,0x31211101,0x304c7a1936d9268202b8d1920002497c3910c300328b9134cdb7051ba812),(4,0x32221202,0x88be5736c40c37298604fac005abccd12566c004aad2dcdbb236d5e69789d408d801f87ea),(4,0x33231303,0x138457338207086d8026dde88c1b530ca8d1be64600c61ed5031de003e9d40df36f885f76a)]),(2365064,[(4,0x30201000,0x61b1200a53a0936d12c6f7639801f91f4e6db65b600b3fe536c8e603b66435036),(4,0x31211101,0xcc009f464345378304c1acdb1309d300124fa186c003abf46),(4,0x32221202,0x26c962a2fc007bfcc3136f5360f306f3c00acfc869054802e8d8460463e005fa7c2),(4,0x33231303,0x36dca0c01fbbe0d0acd7001e174b36c00737e4c8f18156780096bb12f40d3de42501c97e56)]),(2463368,[(4,0x30201000,0x3ede7a6d869abee8a4cc0a747c91bb655fec005aee815e6f6c99806f53dd31b321aa),(4,0x31211101,0x26e1a40949b600a26f63dae4fc3d3d06f7a333074dc00927a05086cd607759d81a),(4,0x32221202,0x27b06233fa089826f046225c82918029abe5cc12c96c22d83f41a0a2852202),(4,0x33231303,0x5a7d0c9c110fbf4b030339ff81436de221e980350e8d5b62e602986102a6f47800572f46)]),(2664072,[(4,0x30201000,0xdb66fc5abc02abe766c63c3da2260c534c274742cb600a175830c21abd1d26691b76),(4,0x31211101,0x30c37613848dba28336393001fdfea5b6f5886db762d9e6699642fb066dc2),(4,0x32221202,0x36d9bb6dd280a9a38004d6e35b7cd37461ba4db64206ca0ce1f42a),(4,0x33231303,0x40825300f9f006f7a344c2def80c0b49ec560db1b23f4db62a2a6)]),(2434696,[(4,0x30201000,0x46dba9d8579d1b66e482a4cd4fd305363d858402714f5026),(4,0x31211101,0x1b6a00b003f226c025d0fb26c058968ea013187ba4c604b00983d9336db3310df5a22),(4,0x32221202,0x3087f9e9aee6b50161b17465b184b3099b4c91d35d8346404386),(4,0x33231303,0xd84859cdd2047f760018be869b7a6db139073ed4de2f155cc0db72982bbc86fdb7a010fcc68cfe)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g11ok : ∀ e ∈ c9g11, c9valid e = true := c9good c9g11
abbrev c9g12 : List ExplicitEntry := [(2533000,[]),(2635400,[(4,0x30201000,0x8600b03ee8db004547cd36db9b6ed14000a1fe06d99f5ca73a46db00425ed8505872),(4,0x31211101,0x200e84f8587a1d055044daf311b002567b646e4c059986068a0db6a8826321801571f36),(4,0x32221202,0x36001cfbd070af378cdb0024d7928a0888c6cfbfa841c4ac4dd69b4ee7f507514a),(4,0x33231303,0x40d5bda1b52d36f08d2d1ea24bf0095fdea3601999f0851ed87818211dd073f6)]),(2406024,[(4,0x30201000,0x379ea6de71667336a180468efb8c3b7e362390f414036888cfb40646d89b6ae),(4,0x31211101,0x4cd438d940aa1307a52b7bd049a41d9841cfda2607be742212dc02683a0a),(4,0x32221202,0x14105f390a20a4fe8acc13fe00947b130001f8f748c30e300131f3a8df2609f6d20136d82),(4,0x33231303,0x7317007ecc6043407468982dc300230ec21c79637626c04437df34d1a21b0e8c5820001443d8a)]),(2377352,[]),(2475656,[])]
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
    (hrange : 1003010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2213210) : p ∈ ([] : List Nat) := by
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

def c10mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c10pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (1003010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2213210))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(2637952,[(4,0x900400200000,0x118e8c005493df46c00745df29b40da9386c0360e6473c6d7077cd8a403f5dc00327732736014496a10cda2),(4,0x920420220020,0x800037ef2443000ea3c99c389c5cc19b609b7e21b015871bc5941b00ce233fb336d8a),(4,0x940440240040,0x1b00d6e6af82438f90000051cf273633e6000288fd48dbb460db6c5b456b347ae40fbac0142fe40c0db6de2),(4,0x880480280080,0x10c706098000f43b08cc007dc3c136000a2f7f221479b1736da281a93ed83e650bec011027491b6dfa),(4,0x902402202002,0x6d56cffe9743000bd17c127661073d1d3730fe5f380001faf21cc0410ca05750d8006f61f4d84a62f6c000afbe86),(4,0x922422222022,0xdb455a81103dbe61243f841e90142fe0014cb800012778a6c0558ba0d83f5d1c8860549d41b74cd808e4e4fc1b6fd8a7a02),(4,0x942442242042,0x4c09494df85b6019d27810685c0013b9f236dba6db002c9fd99180710e349802607c000131fd4c1e95801a6980001ae702),(4,0x882482282082,0x1b0c8fcba85305627c001276c5a9b6eca19a6db136db62cd800dd38000c0be4d8064572a),(4,0x904404204004,0xdb000100feef00c31c48e4ba364b00751ec528376610020acbd1191860c4600074fa31b0122f0fb6),(4,0x924424224024,0x4c5671980041f46c7886db029902f02462f495ca078b186aa09974c005da79804040c623291e648001d3fb908327b9e),(4,0x944444244044,0x36003b81f210db9520392980181e1070a10137b2c00012938550d8000f71f0586d8fcf2e80000482f15b00143af05b660893cc63d0f6),(4,0x884484284084,0x64ac062dd870b7175383f686989a832000007d3f8b203f05fcac8c80db6000020df26306dd26c812f46000099bd046),(4,0x707407207007,0x101ace07fb46dfec170fcec1a6d9086ba5f8703301bfb0014279cdb00081d7c188db24c000131fd2),(4,0x727427227027,0x1b004bbe4182dc8abd1800848576a6006b4f643a7f21ba4801d96ff02305000e8f48c9a6f1c4b61d1af4a),(4,0x747447247047,0x1ba11b97e8db036002697f72c802e31f22c294e00024afa24183600007f7e42002087b3641ec068fd203833e000c757b2),(4,0x777477277077,0x1c7e8056b2e7a404d540f629b0b31ff6d93007108bd5930003c3782e2a1ac1ba5d436c86a273000055af36)]),(2688128,[(4,0x280080920900,0x261f569c0023e7330836d5f901053c00bf6cf6f1011a6c1b36d928c30866c000781f1a602bb60012c731b0c30f68da2),(4,0x922902980880,0x22922c0080f9fa8002c13f9300220f99b01169efd34d9b89abc03221d3136c7ef47f000028bee30b57e81ba6),(4,0x982882282082,0x260336bd908600617eb7186e5db43b8d94b5077365007a74236806fb1f436700386761bb483c6),(4,0x907707207007,0x383630230c00133fb74992d81865e86ecd9d3999983b24ce30016e2e54be79918876e),(4,0x927727227027,0xd035653e0000761d66c02a799e69b6db366fd9187634c005917a3e1860738174aa1900e2877d49b0219af9f82),(4,0x977777277077,0x20005ee7c10597b900000323f04a0a07c27c60002d6b70636d801d79fd64c00304a3c46d31803af3d0cd36da1830c7800540f06),(4,0x887787287087,0x6c000e27e4c61b629002630ec501a93ce56d811be73adb84d80183d7d9a003b56ec32)]),(2630784,[(4,0x280080920900,0x3612be4dff460314580035a7204c230cf6fdc20d803bffecd300ca7fec1129c30018d9a406d3626c0012f7b96),(4,0x922902980880,0x80089f800204ca0550c0a1ebca017cdb12039e74cd800eb1f7e936c00021078276f180212750629b6e9a0f47f02),(4,0x982882282082,0x30581fd9983ed7800687e74db02830008c2793cdb020e50bdd986c9a091d90000311f510003adfea),(4,0x907707207007,0x800b53bfe1f4e4330637ae91e827a6c623e70003ede8524d5c04645a8034021cc9f336d8e918e001bee7c281030db1b0c0000abb0820c1e4b200009817e2),(4,0x927727227027,0x286c2be65c83061777dfaf44da8595ad80286ed0d3f804f5d41c9b6d93080000917fc8599fe002557b2),(4,0x977777277077,0x4c7e523d03060042de78b300c427b112530b8fb002829c2074d8000464fe591807bbf21b00b24e00029bf4a),(4,0x887787287087,0x188654c001aeec3980393e64c3b5d3dbe28607039dd2c230380003ddf2730609c31f7fb36c00207f7a30d82)]),(2639488,[(4,0x400300200000,0x460d253000e1bf1b4c06e4174a62231980adb0000c25f0e6a1894180d637b749839dae000b1673a6d9cdb06),(4,0x420320220020,0x4c8db1580b93c0005b2ff410000c95eee60c001597f6f20017467f8400ada688c600680970f710c0002d5f9a),(4,0x430330230030,0x1840efe536805b54990e59862b780fd95c3f4c96e0e77405093d81028e4307cc84aa3360c8032c9cee),(4,0x440340240040,0x86006fdd1866ef9b0000c9efc39430e03bfe7ca0fadb0f130569f9d706c415f6f3a384e6db7486db66),(4,0x402302202002,0x2800080fd8a6c004409fac9bc1bb74748503021232f2a801d60f91f1007b2e000a3785f506035ffa1da),(4,0x422322222022,0x14068e1e895827ef6c52868037fc98000581d2b37d06f78e297c8002c0ff6994f36ed36c019584fd136c011509e2e),(4,0x432332232032,0xac8c0258e41911922370b6db76886c000293fe0db6dda2679c01e1ac00017ee9a60cf20024f02f76),(4,0x442342242042,0x1b00ba01ff36dc35cb2fb91880bb7ec002afef46181b54b6a6a0019840f928d1ec14d394cae2ab47cb40e),(4,0x403303203003,0xd85489c001137b0d8039903c143ba0d86e8c40ef40004817d14e3d6c0f21a82037a9827abb9d807d7b0000fd6c02),(4,0x423323223023,0xd8c474bbd502beef80020f78d3502a7dd68dc43042b7f6cc4301551b000090590f56c8249bb9b32800057e4789b6dea),(4,0x433333233033,0x10d9702eed4d801168c7f5e6c077637ff5aee805e9a60f349b68a860003f5f891b0333bbafb1b00833a1aa),(4,0x443343243043,0x18053b793e8db01de1dd79a41bed70007a9bf8a2f3f9b966c0169f11915e790f19180365f0002d474260071df06),(4,0x404304204004,0x1b6da250bf36ed11b9278258f1a72c5723cee306000277fe8cdb0012e1791088b9d419a),(4,0x424324224024,0x906da14e780b65a366237ea180423e43d59b9a54936f311800cbcf7088934600be5f7eb6d82),(4,0x434334234034,0x14e7e00853a300001b7f90436c0024b9f8210019e5d18c2ba77b44db6d82002f3460000def9dca1416248a7fa4d0005087b46),(4,0x444344244044,0x817b9ed8b06c0001f47f5edb4b547b88d80d58f0005bbc7cbcc0812f62a766b00000fc3c5362ea6292ff3640350826600e)]),(2527240,[(4,0x900500100000,0x98079da82302909c0020ff3566c0b5cdd8436c150599fd1b236db74db6182fa3bc00018372b6db001aa39f56),(4,0x910510110010,0x118001e17e8281b003415bd1ca043f671186024b4d87628372002429e488c1e6f08d8027a78000641a5a),(4,0x950550150050,0x10a70203c003fdd0d8c230efb6646c29834c00028be0248117acdf3b275ac0120fa4c1ab8c002d9d43d0800e21b792d800818fb6ce),(4,0x880580180080,0xdb34c53beb50d009df01cae6d80207a2fd0c0050cfd8a8004c2f12a83807db800188ec0b414cba3611b46),(4,0x901501101001,0x419b0dcc28bcd87421b62006023ee1ca003187b766c07a88fb015b05d17e000a437b080e4f61b2),(4,0x911511111011,0x430639e60726d8c87e4d18b982cae683f3780bdd6a00e230005307f56000d8c6f26612a7380020cea02db14dec5a6a),(4,0x951551151051,0x88096835d4403fbe002025fd987036a60532f1261b002a8e8e3005fbe0001471e4c3000531f08208d12),(4,0x881581181081,0x10117780137ef92600630d824f6151d33cedb0a08f68d1140002043c56db78a601f864f92360b8006b1bdb2),(4,0x905505105005,0xa14026e4fc6a03b564326604469c00050ba85a904c7b3800043fc89b60017d3d0218f932a0d8d6982b58d1b65981df21d2),(4,0x915515115015,0x3606504ef9138643000452f17f378d6d3e8d917734708438e6fd304e926f7ccd8095fe55a68e),(4,0x955555155055,0x61613cc5080190ac001d5f0a14002693443046b18017f750d4c071c3800334bf206360715f941ac81d62684602abeb9026),(4,0x885585185085,0x1b0ec7ce6f16db066c08fac002cae40c7b00ba3b18803b0f6f48db62a8602bbdc28ef6b8006fbb83f6),(4,0x707507107007,0x9c3506000263f1236c4814a34c44ffa30021c71a8c295da0000689f1630600e477b566d80023d7b848dab402369e66),(4,0x717517117017,0x18f48bb00801fb6c226068c5b06d09b14c165be7ca60060197be8c9bd6c1443c00cc09782),(4,0x757557157057,0x14360058137c88c0366cc19a3ee7805c4b2811db003056fbf4c2d80d1ab5c3bf30530049eef6490dba6),(4,0x777577177077,0x304c190de0f7ce438610002a0bccd83f3350629800a85e6360003b0f94e80baa37c8802c23985a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(2539528,[(4,0x500400100000,0x12612585dc2b1670d1925003a489c21001258bdaa25fb21bb331489010d8ce84f20d83f155b08e),(4,0x510410110010,0x1860733af6a532e4378984afd1a2db000837d13602538da322368cd80db08f89b6d9a),(4,0x540440140040,0xc28d700213d108db44c103dc6618017ebed36d88bc397e9410087f29ecd30035cf68a18b603a6c22),(4,0x550450150050,0x1cbff8b9d40071a0ff59b6d8a6000ebebcd306a3bdd843000584f8a608f5edb5226f2000da7f66e),(4,0x501401101001,0x1b626222f422001cf3e6f36000529fc401cf9b8433602b4f33c4b025436c89800d56f56),(4,0x511411111011,0x1b57e6c0a1826db6c9d2005a3d1a26c010bbdf82022d1cd6de24db6ae8c00ba0bdb2),(4,0x541441141041,0xc3145801047943bcc800123cff4905284c7fa2a230207016790db003447dd0288610e5781527ce00203d1ca),(4,0x551451151051,0x366100ed854c3c11801273b00880474d0000203f93b600483600023a71b186003659eecd80a39eda26c02556c3243382f2a),(4,0x504404104004,0xc19799df726999b288819b8cdb233b7801dff5c890086e2e25858fed9a6b8b0e6448346),(4,0x514414114014,0xc1cde43e36db56240ec980c119ca8903de35b0821b44420b43a6c7ac0529e0007b07aa),(4,0x544444144044,0x1801acfa4280c9d90dba79004882bc52181ee5677b28342fb3001ba7ccd6c3ad76e966081d9b6cb3ab4bf3a),(4,0x554454154054,0xdb1b9b009d86d87d7f68eb66138bd8e76db6ccdb6a900128f4231001aa3f90db01fa57dc2),(4,0x505405105005,0x369e9a248db6d4c7223e94db059e32eb36daa6db600009c3c9834a4c0020ff0a),(4,0x515415115015,0x6d841f7d90c360058dfe6980133e9ad12dc835a164f4a6db746db141b4170a6c0029e3e4d00070cfda),(4,0x545445145045,0x620f3007f4e630131ec0a25af003740e250db000fd97c22b07db73600079fe09b00a88d4059180fe69ee6),(4,0x555455155055,0x36c000a3679b376d4301725fd8328d1c007e39fbd436df26c00117fd11006eae86674117a8600147df02)]),(2523656,[(4,0x900500100000,0x800ef46000537f4d6a26c5d0413ed6230ae44e5d8a36d19b46039263ce1c7fd87c936e6368fd0000145fba),(4,0x910510110010,0x467612ec62db00b5e35f498247bef26dd1945cd8c9283be826dd1000284c0001f8f1668b8ad0a702),(4,0x950550150050,0x26c830600059b7e913ae400097d3c0438384696889b03008ddcc06a6fcdb01e1a7dea),(4,0x880580180080,0x1b5fb0b002f39e8811805aceff28edb21bd10d8004e1e2ac0016060008c7ac436c530153fdb35800b57d92),(4,0x901501101001,0x6db64db01ff27b944340bd8bf3c62002369d0536c000203fe44360d4553a2945b17e80001151f6e595b005d7ee26),(4,0x911511111011,0xdb74460383360130c06e4e6cd506c013f47e1118a93fa560027f97618979f37481ce064346),(4,0x951551151051,0x40157dcc1060936c2677780007eba39636af712249c800340bfd140019152ff5340003a6bf562134001685fca),(4,0x881581181081,0x6db64c0c6dd2e2025997b540e01aaf7ae4a1dc06d82c7e4b894d83b1f300012b34e100083b7e2),(4,0x905505105005,0x60c16c3fb6890005cdf34a45a952e308429b6dea436c58c26a23797339996a0daa),(4,0x915515115015,0x31151d86fc430187a3954c00a99eda1b000d53f653006295a868245f001ff3fad43646c817a4b10000350fb6),(4,0x955555155055,0x9000a273fa327dbc01e81d87622a0f6db43628ddfc0007d9c20d4da0306e9800041fe824802176a08e46c10f2161059b60f10ae6c0a),(4,0x885585185085,0x2673dc1cba99e4cf6730473691b3f46444002ff8f82467f396f3c11b07e82abbedbac010447ba),(4,0x707507107007,0x6c3535a395460227f0000779ee8c003f91b833a00171b46c83bce66608c6d87a91a0c61dc852980339f7ca),(4,0x717517117017,0x9b6cd838ee002f3cc1110c1a520d85368d6d0de9f0a6dabec25d6e78980e13e7ab6d8a),(4,0x757557157057,0x98001a23e4b6d61fe3002e53e420026873034d8221becd60d24f47e19b01b0e65f446c008800fa2),(4,0x777577177077,0x86cd234200a398f68c00fc3d8be85984e64c4000e647b240d1bded8a580055d9802)]),(2396680,[(4,0x180080910900,0x6db630085a9b8726d0d4b5b026db74ea186288ba3c8015be2f66160747c990a96f1bf22),(4,0x911901980880,0x1090b3c005abf1682e98d8448a4a5c00492c8b76c1ed48afb97040d8280603836c1180000329f83701f28de86),(4,0x981881181081,0x1ae22aec0002a13e6e6d80b29b80600a1766009b1e9efa3050d8b8bd1b1a88c0a420e60048cef084574c6),(4,0x907707107007,0x2001a7bc4c0acbb06736d91b6001c77000042df0a860b468cc00006ede0441d9f57c00010ffd3e21516d980001543f219ff80187f3a),(4,0x917717117017,0x1b02823f78d8aabb780009c3fb4601b73ce8db449a37008e3e8d4306d83239a6400008617d28c002f5c78a),(4,0x977777177077,0xda87b70730436d19a2180cd1c86f936009f52fa26f1a44bc20566113602dbd1fc34602d1fb66),(4,0x887787187087,0x53d346c5653a6bc000c73f29b138c3bc640c1d927d260457fa305b03b55d1f8840027a57c12000cade302a)]),(2408968,[(4,0x900400100000,0x1302a770e444026df7a13302e7d14db043405a0a6c4b2747625036c94db01bee7a936d81812e5a5a),(4,0x910410110010,0x312b1730302d978004e7fc248003c9a78160000680fa536014e2def14601a97becd307eb306f926d8a),(4,0x940440140040,0x36c4981ec43d1e91b00ef65df54059c15fecc898bdb0041417920b6760000fd7c9b05abed8a),(4,0x880480180080,0x2234c373bb000da73bd4c02068bd5ed800903dd36005bafa9b6cd10dbc0d9bdb045850f62),(4,0x901401101001,0xc18016f7ffd346c38c41ae834c00e9744320cbafe0000f03fa4db1bef8be4084302727682534425bbc0008938160d13800d079f2),(4,0x911411111011,0xc1a6be000649fcb09b3eb508c4bd911b6c98608195d1945ef6c0003e6f7640905e00630643a1d8790da2),(4,0x941441141041,0x218135873001184bbd8f5220ffec83a67ba00779c00f93dd26db6c484979d41b27302926e000419e8a581cd79e2),(4,0x881481181081,0x10020d06886d8003e76f6668495c018dfe806c5c124e466c00a13d8b10001493000048bf0f3201916ffc62351804def0a),(4,0x904404104004,0xc64780d07c1f2580d35d1b84f667907cc89279ca4dd6c0e3c847d9c4327cc000ab3f14c1b6daa),(4,0x914414114014,0x102d89fd91a2e001800ffaf42383cfe600261af81300c1c600054df1ad8289f800655ca888d9e629b000254f34c2501800e27c842),(4,0x944444144044,0x609f16000254f844a7b9b87b9071d68db07260cb2ae136d8002263e299e3500066b1fd6c0099fd9a),(4,0x884484184084,0x36db9b6c9370f20d19016b68d8185888e0023a3702283a6638a438000def3044db1d6bb9e5586c02064af92),(4,0x707407107007,0x19489fb6e460602a2f0b310d991043002b2e44c3c8260008c3a718322b0011b791cd82c806000704ca036da36b20fa934c6),(4,0x717417117017,0x11b403ea3dc06dba6c0c2321b312fda8324c224430005e97316dc059267b1320001b05fe6c045b7df2),(4,0x747447147047,0x1b6020617fe7ec808146001597caa86db261bc7f00a0c7800ff70a6c51b658000d55c8506d8509dae3042),(4,0x777477177077,0x187949e6e850641428e8fce880033ff0001aa8f176c001115ec9208d9b1f618db372510e66d94ffe008f63b033652d730005c4e56)]),(2507272,[(4,0x900400100000,0x4de0ff0f9933629726ec5ac0fc7800649feddcc0467ba2a6c036173a6140fb0000713f0301b5fe506a),(4,0x910410110010,0x186c51c5f000575f71b1f456b9faa0005ac7f90c1b08a2b03ea88603358fa0eedd00e723c0006dee179978750960cd63b842),(4,0x940440140040,0x503610c0cfe91fc7360881b8008441d819b636054e16506d9b0477f6dd2327b98036d8a1332f0a),(4,0x880480180080,0x26c02ec5f98c324f6000251fe47cfcd8b102b9b00046a3c10f5b90000deafbc3600a3bfda26c6b1cecc1d360110f90316),(4,0x901401101001,0x3603a263bf0db0022c37ca6403e553000e053c0d0e5140003badee8878e4cc7ddf005f3a85a),(4,0x911411111011,0x70666838000427c2b6147bc0010b792988a995e2204b60c0018b9c89b0055ec2021a0360007c69f082009f81c0009cec8766c01bffdc2),(4,0x941441141041,0x8d1313e366828805e239cb3631d3270a5f269811ae7e8d2360008b6f8b6c0947b80011d1a01b6c0333eefb2),(4,0x881481181081,0x50c097d9c046e83d081e321ea6d03c3e90e62ac2e618a23176c01c2ecf244600045dea6c01332bdd2),(4,0x904404104004,0x50366626667a11221e1370350458001646f1b2604f7339e42001cf9ee51418002aadf136dca),(4,0x914414114014,0x8f122f643b64037bf0005dbe82ff9802ccd817100028a3f7061df374900245360d6018911fb2),(4,0x944444144044,0xdb6437ec860109b0f04db00c7bdb764000cd8f789b6c9601d87bd991548403eb6dc86a),(4,0x884484184084,0x24241667581b046c80f15ef9014db0008433c0c4000021ff46500c0200ebcd18a0047d600230e98f4dba9ea),(4,0x707407107007,0x43001a03ee60a16e001b36a12f9b6000782ff2c360b9ca3ef4d8115752d800a85f0cc04b371fba57c302aa7612e),(4,0x717417117017,0x981085d81a8c001c43f94d800303f6760d8000a4ff90c187ccaf5981a9060003bb7e520704fb624602b2257c2),(4,0x747447147047,0x18383300125761c9899db3000103ec426c024defc9ec4e9a780031a0f47086f8c7707e46405c39cc6d802d776a),(4,0x777477177077,0xc3e739c0bbbc86e51860f0a9af5b09f5c0006cbfb39b19a87347582e03ed8b315f6f000a5f50536cde11f000abafa43e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(2360840,[(4,0x900300100000,0x186e9e6c86800348be834db0003ca7bd36d8ebf50d3150db82a05b1ace885341bd0de730443000157dece),(4,0x910310110010,0x8d812b3ebb0ccd63802b88f44221b0006b9fe6db14b689fd059b6f0d8e4737434db1f6766e826db7ae),(4,0x930330130030,0xd8007267fed92a5b46db064830001797f0a19a25de800222fc64003a13fdb2fe7b06db199ef7462),(4,0x880380180080,0x1000617dc602f56643d644d53018b65cd9a283004b54fc6d87ccb000df7a519779801a3ff061814d856),(4,0x901301101001,0xe91c02f936110690e70c779b0026b3b83336010e40fca46c5b601a48e44813a9e6312d4f000eb7b84a),(4,0x911311111011,0x899b6d803b82f6c9c895790d9ad9b59273658a16f6082030607370a6db25219e82623ee6001d71a862),(4,0x931331131031,0x18184af6ed012a7b6dd30dc12b57801e2fe89b00181f9a6d826caee864d36c9c000ce3800015cbf5b11f1f66e),(4,0x881381181081,0x8086bfb6cc80021ff948db010011fbceca0003eb7f9b6d16c012f6a164900a5e2e6c4a),(4,0x903303103003,0x11b0002bf3f86005d76306b36c000afa7c96db44a0004920fd5cc3001500bfd36c0031c7ec8db0254f0004ecf16),(4,0x913313113013,0x36c040f366086464d58059dbf0003307940c864da3d4500254f0002e5f5643017eb8d10c00540f7eecc5a),(4,0x933333133033,0x802dc5ec124e7a1b0650cf6b2185c5577f09b6c049ae1e2f23600230fe8540f00281f669b0856b001ce1a2847cd80001607c2),(4,0x883383183083,0x1a766d81b71ff6a10c08e0d7948a110db070154341230af9980080c38130ba0b001fb2e16cc4a),(4,0x707307107007,0x6db0004cdeac80419c00e4f481f3360c6eaf45661b164738e0091fec4900379e306a46c8db01a4f5ed6),(4,0x717317117017,0x6c15ab47447257f0001067ba9b6c06bab00053d38946d8001e14f66438c080f990524d1be44001a1cfcde0274f6304a),(4,0x737337137037,0x60ef36000022b7b180e7ce14da346dba73046c936c196f7802d4600058fa3410015cf1fce),(4,0x777377177077,0xb9321d36db688860723a56c09b60d6923a91800a3dd08e2afb9d309f81c0037beee310258016b6c02)]),(2459144,[(4,0x900300100000,0x36c0004b5fe3501554f3605106800008adfe05e7d0d10d1ff6001183e26038bec62622e1ed836653fc006dce5042),(4,0x910310110010,0x8d800f452f928360048f3f54d800d17f1248f60c0015377e136001ff3e4c8c0026af44806d0607ee63653e80003562ff2),(4,0x930330130030,0x11cadb6c1207b9b2582834630d90809f9c0042fe689b0668f46c56d800252d7f2),(4,0x880380180080,0x50c04adbb0646d8006d39eccca23bc00cce5c26d8272f7d8e630e96c004a6fb5b01453f9e618001bbcfba),(4,0x901301101001,0x201adbc000fd1c2b6000afe7e340989e00175722803a5600156b47446d4db6cda000470fa1ceb800115782),(4,0x911311111011,0xe80fc98fc2b6dc34c0071b57a93f48c0040f9ecd6c105d2d50353603605ef0427c0304ec000455d08e),(4,0x931331131031,0x61010b30730441b21ec000b84e74db025dff76a801e3f1b78b3604c8dfa80918069baaf93980e27405c92c02377326),(4,0x881381181081,0x28dabfac0003cfe009c7ec11d2380e5ad18b0470f005b62df0b18f6d000063decedb003b810fe7a6c154726882000b9300011173a),(4,0x903303103003,0x8c014cb2d84236acdb62c8c681e458c1190c9fe46d80000e6fe0c0b135d1d2600133cde66c000fd7b86),(4,0x913313113013,0xb0046ef6d5b4ec80196b00069dd0e8874f40168ff000051be098596f001543a4b2819aa864d3d360010b7888008b1f6ee),(4,0x933333133033,0x1b36805f3209e6fbc646c00c26f6ad426802e07efd36c0c40e3f6f936d8001e01e2db6dea),(4,0x883383183083,0x80ec4c0064ad875b66f88003353dc1b00e718002c0f1b9007f746e6414db003672bccc21e79aa),(4,0x707307107007,0x1ac07356346ec1002e26005a7a83949b6200275fd8a6c00f27d80236e934006cff2f5680477bf0001eefe0e),(4,0x717317117017,0x8013169f936c029c0f6a9b629b6a94084e86fb0e4e11c01db8d18a46008cc4f726c05424712),(4,0x737337137037,0xc3fa69e6db14384f0001253b10f892d6c30001475ee8a0a00c1f51d68800234fc5202e67b0001c33f08953802ff3f2184227702),(4,0x777377177077,0x11b60312b79c8005387cd38c3aa75012360019edf298f3930043eda187f9e8d511805e23d989e330080cfb022)]),(2528776,[(4,0x500300100000,0x6c9540d7a161c08bc0017a17ba4010bc68ee46ddb0dd3c83b17a7ec12219e2c87384d839fced8b6),(4,0x510310110010,0x18298f80d9c4fe860d4390061fb7b003afdec8d93e01a81220409711a87e98172f000010279b8a8bd852),(4,0x530330130030,0x1b600016b78a8013ef0004a9c488db07b50c1184620ae8d79cc3aa740009737f6c8c06123db11827ae00351e56),(4,0x550350150050,0x36005ad80012f721b6f16d94706e6e0da3209f1dd8cc04fdedc2007cd4ec66c0435fa7820507bd92),(4,0x501301101001,0x767e8c1300152be6c6004ffd09d73a1e219264000ec7fed395e8d92066f9ee638cf8022ff288d8a),(4,0x511311111011,0x46bc99b9d260453b4682c376059b780e236f018581c014260004e1d8c424054c07544f7ae),(4,0x531331131031,0x303ff1e000323f6280010a3f69a6e201b16ec0a6c009725f0140d8a4094af9b130d42),(4,0x551351151051,0x36002a7bed30a07e8d988683ded068f991b2640068bafd3edb6c1a612fa13606e0f0003b0e0201bff9a2),(4,0x503303103003,0x361802cd84634674dbb66095db601002e03f08595d000078bfe887098e51fbc43223bf000b5ba1a2),(4,0x513313113013,0x1b6c5b6c8d2d5dd8c647fd000883a81204ebd0dd3629e71fe90cebb000371df6488600b2877808d80126bf26),(4,0x533333133033,0x1105ca0330a10104f4629802fd180035cec36e910c0953c00713fb82cfe004cdcbe0cd80668300023afa08db46),(4,0x553353153053,0x207dad90f9436ac4600021ff6ecdb6d5230416ef0be80154780009ade4e21d02098f800285ba308004a380011774a),(4,0x505305105005,0x367cfeb99918024af5aa08e460d9019a4ec4b3601d573470f1aec36e986cce0db30d180540300145f52),(4,0x515315115015,0x136d0ca0e9b000407e26dea6d800afecf77610693a3672606c058fed8a),(4,0x535335135035,0x50dbf2800b99c001069ed53606ec260003a7f497460a22f000683a63cc36d9020620987121001e63d841766e044c0bdfee),(4,0x555355155055,0x402adbe868d004f4980006d9cccdb602477283214cb3b605d360016cf81ba07b3e0e14436e3cbfa000020cfe6)]),(2373128,[(4,0x900300100000,0x1403419edc88dea661b9b00384f66886c561b1712c1147800b9f91310e5820302a1c07a2),(4,0x910310110010,0x9b6ad06157364c36d0d81e2f36e99b620b4f8008ab1e258049af600017bbddd30002d1afa3c8600016daf66),(4,0x930330130030,0xa403b36f60c281b3530644861f6aa86d8f1e28dc68517e8420dbaf411b0011f2fb27c5b3b0d8089cf003796000362c807e),(4,0x880380180080,0x2bbe4180043cfeb6306b9b44254f600216c3f0d9d177b0c9f50081b6169dd5031f9b0006c0f03077c7000abb99e),(4,0x901301101001,0x618004affbe3602f75ecd302f93001af3c821b415a187226d8012377c59b789b0315051f736c000c76fb2),(4,0x911311111011,0x1028df8006fbc2b02b6773309320e64b609377c0027d4f5336d8002a060000509e0f00af38005e7c09b00b0abdb76db68e696000270e06),(4,0x931331131031,0xc373f801599ea36dab1f61d001fcd3e936c90d1fe0230981cbe479a002d5f0010f1d12db2872),(4,0x881381181081,0x1b2307600693ba8d8412d3e54d819a63df1b05c2c91b129b23caf68f88db62c9b9b448433e000466f62),(4,0x903303103003,0x26820391cfb4d80270e64a18207d6b2828d9a093e86d10ae2c860f3505e78006b41c6c2000681f7261b6dfa),(4,0x913313113013,0x6db2286c5100c1d84f15833fc01926c372d04559c0016ce46ac33bd72bcd8011387f8a2f9ca),(4,0x933333133033,0x468ce75fbcf96d80146be29b000ed17b110d80104f62550db76400d1df6359b2802e72a4d424db0001d47b2),(4,0x883383183083,0x6c034bcbfe36c0005dbef5e6dc88da2a0048ecf6a400c8139520432a60013db728c07a7f003796c1a),(4,0x707307107007,0x4005d5bea981c7b5d844a1508db569a0904721983918877af5a6c0dbf7d66d8155a2eb6),(4,0x717317117017,0x36d80006bbeee407ab1fb06273f30686da004d8533075200e0ce14c2a0d8e84480852f9821cc13b74fb26),(4,0x737337137037,0x603c57c0000b7fc4c3ae3c03c954f37e6c52d19d8236999b6d146018ae43746cdc00e79c000896e436d11b00f9ba),(4,0x777377177077,0x6d8000527ee705814bd88300073cea0d5900409900001d17da230001c8dfc6c5631c001d5f13020001c4fd183b06f22)]),(2471432,[(4,0x900300100000,0x20c2abdb52366a8235c314640bbd021bd00001091eed42347ded04db000ca7fe2980581f0001a69ff30968e6ee),(4,0x910310110010,0x400aafdf346019ac76215008c78000d9b7b06b00ec8583f2646db004774ff41adb418637000051bcf5e60c83d8246dd2),(4,0x930330130030,0x300732771b6e508017633befca1be4a007c3190e548bc06e5e7bc1ca04310db2),(4,0x880380180080,0x461e40000dea79ad802123dd3f3603d8ce13066a73c4db6c82bce0106f314e8614bdfec0b0098e7db2),(4,0x901301101001,0x285d005ffe75a0a93e011282f60e6db6db058121ded5903659f6e8db7a9b297d5cd1a8fedba6),(4,0x911311111011,0x6d820316f621ceaeac00781f039b200d35cc00094f6c5a8607e4d9fd9e21b03c7bbd1a2184e0ffa3537207afc9800def5f6308efe00900fd9a),(4,0x931331131031,0x203c2e0036ce875b2a678cf302621b6f89b344ebb001beb1f407f4e6076886da24671480f12),(4,0x881381181081,0x304b57918b8b650233028a0f61d6c00fdf7f1c2000a487fb9b4953bb686f91b00019e7a9b6bda4927422),(4,0x903303103003,0x914e6e46c00872be2c9b6c6c01aea43e1373301b35b404218048e63de24d810000c2ffb16),(4,0x913313113013,0x10d80019cff44c941051cc49b74c8e25800c0b80002cce536daa21d3f208c706c961b0b52e30001061e76),(4,0x933333133033,0x236ecc417ef000226ff3286c14d5ff5006db02ea6bbd111b2482816db6b46290057f61e89800be7d8a),(4,0x883383183083,0x25ffef22c0f6b800b5b61d3410e82eb6a33d0b6c1fa8f6c328ba2730158097bdba117fd8007a9be0840c004d6f36),(4,0x707307107007,0x6d88e323000147321a1b6c003441bd9f36d88101844d945ff690368f8070f6a04f9b648d82c0149f62),(4,0x717317117017,0x614e3d0d4792c092bb0d536077ebd99821737b9460d80062be46d8a972d9862db62506db96),(4,0x737337137037,0x26c8c0a23c095d2ff9a3000a0f7b6417d399503260c0059fc8db000a61ec9b5977f80091c9cab4016374378a),(4,0x777377177077,0x1b60223691783a0b8200402598510236be00088b3e1638719000644e7c1236f5204c684601457b36)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(2541064,[]),(2523208,[(4,0x900500100000,0x2f45ea0d0db6f5976f800ace3d96d82db001a87b251e7fa11362394b3074300655e003008f46),(4,0x910510110010,0x87a815d1e405c2001dbbbf8e0100fedd32c180aba1ffd1b1e167a0a6c017b1afc36c010258000f53b00e),(4,0x950550150050,0x6d802c0fa831b6e19b601a2bd7dd0400c595d049b0024dff2b08d26f7a9b60014478b01dafe16),(4,0x880580180080,0x3233302633e9a9b001b47ed936da362d49940c200139dfc9c6ff2d5cd94800240eec12),(4,0x901501101001,0x63556694db6c00409ec936028959f14850e66db4316ddb5a3ac1844df68a802ccf6000b27db068d80017a2f86),(4,0x911511111011,0x6c02a09d2020016cef863e7d1b87408d8f000eb1c836a3fce0a2ec7a38c0a94c001de772580007edff983c964004ad0cf06),(4,0x951551151051,0x2300415afd901ab734711807b034680995680afadf1fc91b067d6ee8065410f4126db686c006c8fa2),(4,0x881581181081,0x30c0026d3c59a4013584aca12fef936d80001d47b086176549feef9b07069b24093600550fb2),(4,0x905505105005,0x1045362c59800c474366c001445f2e5d1d001854e41511ba3604b85800181e829980d61ae86d180b6fedb96),(4,0x915515115015,0x9c1a11dd0cd01378b4f610ddb36c588db14db1610cf92238000815d30c01a0f72),(4,0x955555155055,0x206d161566e86cdf16b68d800030c7836db60003477f166c159179b1280f361abc0f40438f6e502d97432),(4,0x885585185085,0xc36d8191bb22b43f21c140021157eac8db686105e39ba6d987206b624d82327ed92),(4,0x707507107007,0x120085afd410c32c9a6a08180572d3c920d051f79b908488c400003fbf47cc8630863f24005b6c05f8fb446),(4,0x717517117017,0x8f7d3801488da00300c47d60861493008ab4666db44c05737bf5b609315ce8e8c860db86),(4,0x757557157057,0x30baf5d2d1ad7cf96c017c3d92c82f5e0ba81a9b6850a05a6e5d0dbf6),(4,0x777577177077,0x40003107f18f8d30013872069008910fc0db6c551051763a87b1705700126b50845e7e00cad96f57b069a7b0a6)]),(2396232,[(4,0x180080910900,0xdb6ecc2afc74026c019dcd8058087cbfdd3180eed05ce4db72d0593cf0f60885cbd802),(4,0x911901980880,0x12011f076183625d9b400000f7ff0f36c002309e43431d86699a0b36000dcde8cc124df00047ef832396),(4,0x981881181081,0x86d94dbb4a9f90f060c5802886db4369d7cfd40535903e0025366141343a0006f5faa),(4,0x907707107007,0xd000943b42320e4443cddac306b0774a23002b16bfa3b8f32c2f726c1123762cc75f5cc0004fef36),(4,0x917717117017,0x9805355fa40a96bd2d1418271318000bfbc264058a43bd086002efefd364016fa3260474640000196fc07aef4a),(4,0x977777177077,0x4e4d813efa0d8ab5a0006fdf020005627dd36db6d8db0025f1fb4c0873c86c6a1ca),(4,0x887787187087,0xc3b9fedaa010ac7404d84c63ee400c3938013a03e49b3d10f90c30db60980f0bf6d502a7b001f6f442)]),(2408520,[(4,0x900400100000,0x195f97cfd6db948d8a306408ba6c34043f6601e17b5d3020895ff530db443d0ed002),(4,0x910410110010,0x3015468a6d23396433731483b001851e044536c00e82b2183c74ad1c1b0008f8f9a48801ea2a8330b6d3022),(4,0x940440140040,0xa1800be9e210c0016bbc158388174ddc22001ad078b4132a1a288019ef0008bb6013032dcc000eefb08986194863a62),(4,0x880480180080,0x1b001021f0b1250f000f1affa61e7174d180175da5a7939f7ca0036dbb4d899be6c310a6f807ed8001747422),(4,0x901401101001,0x1b026b9b5835ce136c000fe9ef9a0088b61d23000603ef50a160064dce5378c405c000cffb4a02cdb7982),(4,0x911411111011,0x680005eef70c93016cf3548c05ec7c0002ede5077980481d6886c5201f77c002fded4d802c6f41001dc0c00037cfca),(4,0x941441141041,0x1b00191fa18312774384d2a7340003e1fd45e37c00646f72c1e0fc00342fdb9c3c9474966cf28758000aa9ca3001533b3e6e),(4,0x881481181081,0x6d800c82bd16049dec54dd241803b6f46a6c027bf0005a3d113582250d945cbb485b09557edd2),(4,0x904404104004,0x80da3f3b60ae05d85336ccadfa8db005bfac069b003be6000299e82b08a171b3608d3c0075bec108d92),(4,0x914414114014,0x284ec218019d33c536c8400df474053008a1e0003ca6c6310eddb0f67980077870280002af7fa),(4,0x944444144044,0x6e803f7506503babb6308011180006cdfc935ae8dba40051763e86c00a2ec7ed101f7a643666992),(4,0x884484184084,0x9842ba3dc1a28125dc86c19a000e5df4210c034525ec8a5bd1b8e0d53835805936a1d0eb6dc2),(4,0x707407107007,0x4c1b02405d40d34c910c008bfdef34c820165ff0003c5d11cc0393d14e55a1ba862),(4,0x717417117017,0x21411185500cffda11800493fe9c180a2aae82616eb90e919e1743e2800b5217da),(4,0x747447147047,0x2d5e4108c67581d4d80180f0001207433b613f6002376a1c941b0081580016af4798343f9012a180a523ff13618cf8e1002),(4,0x777477177077,0x1b01b07784028f14e00cf6d1d10c0022e1f8b61900d57840ccc32e6098009216884dbb4db5066c007327aa)]),(2506824,[(4,0x900400100000,0x180147bfd04d0c0894da8026c097892f2450411f217b0d520d2746582ccf02bfa3fca69aa8f7ed0402062e),(4,0x910410110010,0x1362a6c3c002d8ff344cfc017307000061fd1aa3600091bf342199b50d5920c00042ddecdb6028171ec5a),(4,0x940440140040,0xd80695d3c08000a1717eff43c4bc00d8de000089bc68e45c01f4f000196b50d660a27980024dfd1e222f6c017e3ec0001c276a9b10369be836da2),(4,0x880480180080,0x20054ff6fd6c01cc5f7ae0bb7483615a1e4d2d3667bf5e86c27d7bc64c001b4fca9ba),(4,0x901401101001,0x340da460f1a2998c4c12ee7b006db709941b94208e9cac001fedc099002837580440203d1e2),(4,0x911411111011,0x36022b32f433903d207737b03858ffa4d81a0d3434326e00226fb2370319f2c00019ef89a04a9e000defc550da2),(4,0x941441141041,0x1980b87f7b06500b11a3b443600009ebe4ca08b6db230392f80027f6080282ccf004fdfdc0c3001773f56),(4,0x881481181081,0x10506328526152b801096866db6cd36812a190d38c1445350d496c7372ce806e),(4,0x904404104004,0x36db1a687f4a2000823f0a6de930301fac9d82aceb772000159fda22d5d86fde3dcfc00593fe8980153fdd2),(4,0x914414114014,0xdb7863076a6016afb6c62311f80018afb4610f1cd98860d777b60903e8004264fa9b520d4d05e),(4,0x944444144044,0x11b74a75900047f3d528ae602607ec089302221b6da2c5d7ec00458e8cd860d8078ded8adb26),(4,0x884484184084,0x4481a629bde002db5a40ccdbc233b72aba3511eb460029ccf07b206e941b0360688bdd2),(4,0x707407107007,0x16b0fa399185f61fdb461276430302147000df74b4d8040a9edda3001981e0e607798603a98a4b6dc82a),(4,0x717417117017,0xc868f509800d4a8e64dbe7c9539b6f96c00c4df04988cf77458b77e80028faf16605d1a626dc2),(4,0x747447147047,0x6e801e1f8e830b3ad40128300cf59f25b60baf5e88a2209801e7eb001b113e6cec1ba6c18b57fa31b43377000b934d6),(4,0x777477177077,0x180779ee0cbd00c01c0a74c62fc3c83ad8000fefab1800248f3c4c3601c034fa3e6dc34008bbd82)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(2392648,[(4,0x180080910900,0x80008bbd4d0180ccf6153042c580038fc0000c3f5026851cd8001fdf8b9b6000107ffc6c075efd1950db2200aafc00155df66),(4,0x911901980880,0xc02fa64372cc001fafba818825f6e60743fdbd66dea8601553dc263026d836e97df2),(4,0x981881181081,0x6d80155f604461d1fdd26db72800ef9d06cc0438f7095b68c4005acb94d03713a104af7a),(4,0x907707107007,0x690c36c03f3474944a4c0477d191b0059787fc4da40c20800f3a8d0941859f94db6da2),(4,0x917717117017,0xd8022f686cdba66d47b280a50c2279c790c36c004b6df69b08c67b0002e07ccc3b5f800fb5a812),(4,0x977777177077,0x10fe09c837580e75a2b260021c7ec99b04801097800116ffee0adaca01443600010f3f66d800f3fdd2),(4,0x887787187087,0x625d761021e0187eda2261697940d0c085dd04e6d802926f83202a85ec5b1180a67a3d6)]),(2363976,[(4,0x180080910900,0x985afb80077ce65b6d99b602329fa203ede36444362f002d5bb80db003a6b0000a7fd4a6d98593f36d9e),(4,0x911901980880,0x1436c92172fd1e949b986d8c83db28153023fe404c4277be540263f78419c0fdb80398543c9e),(4,0x981881181081,0x368d2574211b34506e636ffc0040a3c9ca0414975e00258c760df2650226c790b5a6b36c0048c7b56),(4,0x907707107007,0x36d936500530115bd82831a733ba11cd800080fc5a36d8262627801293423608e1fa02),(4,0x917717117017,0x6046dfb23014843467202fa7b706120ed36076007b7300acb464686b8054a9c4b023a),(4,0x977777177077,0x603093682d409fb3800d3b454db233773745a4483a46006604afe6db0245160003b6e8ed36d0db16),(4,0x887787187087,0x30349dac003267009fdd1693d5a49374e6c01b7ba28c9ecdd2d8a0c00bf9ef4c310bf474d6)]),(2376264,[(4,0x900400100000,0x18192720c6da2131fd0910db000fa3ec56c0005a8f37c299f36e94607029e40dcd94c0f700012074031c5f281aa),(4,0x910410110010,0x10251d883600892f9b1832585a65a85920dea6c07853db6050092e7859b6006d730000751e6a8303c0d80060e34f6),(4,0x940440140040,0x6c006cdb001807e004fe7aa4023e6a165227802ec7a1ab36de9b0001d0ff522e473624769e6d92),(4,0x880480180080,0x4b92c00a97840e8c00c06be824c3107bd58020066017d35062500141eea7986c8c0ae3746a),(4,0x901401101001,0x286d8201079ed92204e0490c0ef55d0d85fd83f4809cd9478cf375801b68f24306450401fd5fa80a),(4,0x911411111011,0x13c8c00a85a0263941cc8e028bb1e94a44dc0000a50fe50da24da18109f800fe2bede),(4,0x941441141041,0x6c8a4006cda7a251c86c000d2bff1a41b066d80007cafb501e36d0354f0d053e823059a7200000576f06),(4,0x881481181081,0x6daa743e34149b6f872fb005e7b40c995a297b54c012bf43421b56d92),(4,0x904404104004,0x11b6caacf81f7ba02fa5cfd3500bcdc74236110fa0e19cbb0208700002927fb6d9a6c06147e35b0012bfe4e),(4,0x914414114014,0xc30027fc000893dcb6d9409c77b9c001532f6a50dfb301583a3851800e97e9cda801b23a74223a),(4,0x944444144044,0x1b004e1940246c998365459ecde46e532247c01025b0261306e8d9162cc02d7b98102312d09e),(4,0x884484184084,0x736e33b743460216ef68cc361ac54f4823005cfec9a0a50c20b30c093cbe92c8d9bc77f20830245d8d6),(4,0x707407107007,0xe0d88612bc0cca00f3603981e8136df2238696b0276a6c5a4f4c22f61072),(4,0x717417117017,0x6024e70048ee68f2813a0a606d17d8112720081936003e9f918064d728350977808e1a49002df3496),(4,0x747447147047,0x900016b5e2986b7f218328528df0142ea1aa30e2e85e6e984b3f08354368754b61ea),(4,0x777477177077,0x31085a08a089b007159f444e8c86c5f26f0c502a98bece10311b26)]),(2524744,[(4,0x500300100000,0xdb2806e2818006048e5780455edb74c81d8418d0d60db33404ac190c51ade9940ccf8de40923004681e66db46),(4,0x510310110010,0x50c0062fe220dbe649b60003fbfca418003c17c99001bc6846c19fed01314010355b21e2),(4,0x530330130030,0x1b280b3e4d1b629a3464377b096c0216321926db43680f262720e9b6004b77ea6cc0a),(4,0x550350150050,0x100c6598000413cc156847daf98377201d25b421006b4360936fd9000aebf6ce345b21b6da2232),(4,0x501301101001,0x104307c0010a7630428329801e8b7dbf98ba7a8394a0c1900536842129b601ea190db2),(4,0x511311111011,0x1b04b51df21050d926067847ee0792580155e080cac185819fee4850363098640f74a362b8f6ba72),(4,0x531331131031,0x1808f53ef4db66cdb396bfd35c34ae8688dcda088f01a82a1801992f00001157c36096cb9ebe),(4,0x551351151051,0x1558380084fa30d823e3a73f0409f08009d9ec5886d0c0641c001f274384a7ba000adafb76d8a),(4,0x503303103003,0xdb00076af24fd721870b4868690009d9f4edb54c47c16a08b6cd443b8d3c4004c7a4a),(4,0x513313113013,0x8025e9fb0430e8df6e8a1fe01b25800149e8e607043581150c02ac74fd55d5a4b89e3e019edd869b2086),(4,0x533333133033,0x10e3fbd18236e931144e9863de3d1fa4f19419a20ae45d418986901d205a),(4,0x553353153053,0x306ec05e5f0005b67e26078ba2a20160103e90c814dfe662344c2a4b999b003677436),(4,0x505305105005,0xc800088bc860db6e168c3a2a6db45040f5abed022238b4b108701e1a38536d80005c3f832005dbd04e),(4,0x515315115015,0x8dd136ecd80853ae405a33bee2d1126da2d8003fbec892fcfc8db76),(4,0x535335135035,0x9b6f0c10a3002c7f20d5376606aded90b75c024f34458285f6a980d43083130e358013f7d04a),(4,0x555355155055,0x136dd10d9256e746099bd433304c0b000977a0986d922375306300ec2016)]),(2397768,[(4,0x900300100000,0xe36afb47ab613daf692979fcdaad0c041700047473a42dbe100008c0f726d8001dd83c99b6c1376f0001d17615c6e0086c3fba),(4,0x910310110010,0x26e460c00a577da9c43dbaf20c4cd89f4600dfda6b9e4cde3800f31bed498008b4f962a7e8dc2),(4,0x930330130030,0x11805426f99b000ad9e4e6d35bfa567b41ee9b7541329321e2306ed36dd9b3c5e14075574b6),(4,0x880380180080,0x1b008b7d6065b74ca5ec083dd056d9147f1c86a47a2e6dcd88d88f4222300bca7bb30858c00653a22),(4,0x901301101001,0x306edcc1a1b3709de80a6c6bbf780001a1fe0db6f9c79374323600b3cbeed3014273560cf3992),(4,0x911311111011,0x9c145d8eb0505b0ec000275fc44005eef6810d9261bd7a002064d781b62d2ffcf3bcdb766c2138f432),(4,0x931331131031,0x183c5f6e16db945fba36ea0631f314d8005a77f1607d3f8000aafa059180e497318c00002ca7f2),(4,0x881381181081,0xdb004590f020ec5d8207aa1b2d1f87a81221422448022eaf90131e14684e61b29c00c3ee8e34d3801f2741a),(4,0x903303103003,0x200a6af0003047b0503808d19ba35a24cbd86e9b3687e366c2ecf70bec900309bda33605ca05fba306d9a),(4,0x913313113013,0xfd7c1048c30001d17e26dd143663c9cfa29207c74abf03671fee007771b1292f7007f79800198ef693462ea58da1a),(4,0x933333133033,0xd800babecc13aad1826f06878e844dd16d4bb0524201a64db04cdb0027e93c47f983ece48fd2),(4,0x883383183083,0x1000350fe4963801ca5d0291b64e86dfa7a6eabd83b3809e001a16b01a6c34b5bd0a4480a),(4,0x707307107007,0xaa579b2258e3444d3136ca068a0c003acdecaa0180923d1bc4222e00031efc02072e),(4,0x717317117017,0xf9f9b62200ca519a631190de756c025066a61575c00593b00b400069deedb6855302d40c5e5741a),(4,0x737337137037,0x43414c32fd12cc364db510dc2419c004438606ad402c3a15a5b6da2),(4,0x777377177077,0x1b40eb4cc20826c029e3edd91b744c10b2c3a3262a83983a210c3f4316638cfa861869da)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(2537032,[(4,0x500300100000,0x1c3871b0003fbac001001b4f90034e1124dc001223cd1f6c00bf7dba9b01856e000bfabad871380362d83647e6ae78c00b57cc3de),(4,0x510310110010,0x6148af000d8ef364c01aabe0001547f3cd82c07bd819219b6fd9808f001517a15321b980059bfb2),(4,0x530330130030,0x6dbb9b94429e6c9f0a026200d3df68db6c00042df49b6c11991c0003b0e604ed815e99a842),(4,0x550350150050,0x106736e2000925f49b0811f4b9836db8446d8dba79b815292b62d6db36),(4,0x501301101001,0x3007d93c0000e8bc1ed806a7f7e901f19f40060c0733969899296c0c1fb6c2336009c3455b66e),(4,0x511311111011,0x156165041981dc89983273413e6006276d0184311617b44408192565e8e8c4f1de40d306fde001ed791b001d8740a),(4,0x531331131031,0xa1f91b5498b888721ba621a817cf4e86c902811200841d0846d92),(4,0x551351151051,0x9b751b66982d09f68a6acc4f83a1b7eec2daf7a191090936c102a),(4,0x503303103003,0xc939f886d45310a70109f9001b111eba2344f1e7439400427e000986f74da08d0159c1fa32),(4,0x513313113013,0x430002ca7a8c002f0dd0d2836dc50600485bfc8a0dba3602e4e4800e60266f6e9637992),(4,0x533333133033,0x1d87b09425dfa054ccb9834ccdb76e1a168996db70e6c00f037a9436db66),(4,0x553353153053,0x101b29f7ccd93906e500388c48000b03c9e3000c006942a66437a984e31f43436dba),(4,0x505305105005,0x304bc3000fdb90346000579d05cc41a600f7708319802c78f04db6698000452f36236e456c09fb98a),(4,0x515315115015,0x87ec038d65039b00085decd310c53009397cc0e9402eadc20e4c004e2fea6f0d8a016),(4,0x535335135035,0x81e52e6126283dd40c2600f6a50db26c08f69a20900031ee854c253f20d93044153a72),(4,0x555355155055,0x26f48c0bd4fd00980fb5a01813534b49a41ca5cc8db438723280d114c1ed7dfa)]),(2410056,[(4,0x400300100000,0x2362406a19e804db6de14362985e970012074336d801835f29b600036cfa5b08aebda32),(4,0x410310110010,0x30d80cadaaf89036bdc0040fba9f4db4286e5c8016cfb636db64c2b83d1d1b6dd2),(4,0x430330130030,0x3867e7221b6fd9a4053cc6018ae437461800356fe3120529b6e6daa),(4,0x440340140040,0x2002fee00051bc8c801ccdf72f236000c23c9f51058fa3cc9986db2294d1931000b7fd8a6c8ae),(4,0x401301101001,0x1884e0edc20736d9a3e6d1b5288a64375053d3a2113eb820304c3004f57412844f15a0a),(4,0x411311111011,0xdb6e4095f1d31302d95d41b75344b800496bf1e2edd1bf258c117688a6cc46d92),(4,0x431331131031,0x18503741201926105326220843983582d10268dd9b6db649837ed866b118f60048dec02),(4,0x441341141041,0xc2e19c001f8d09b68cd8ca296d07ac30739bdb27204e6f4126c536cc64e0015039045c1b6dca),(4,0x403303103003,0x10a05a753350150db94d8bbfcfcad81e876809e8173f80456bf43cfaa0e85542853016f74d6),(4,0x413313113013,0x801f357b3486014333f85300016b788ca7081b47400127dec6d8128f16a06d3d0860720de001e01a5a),(4,0x433333133033,0xd73200013ff9b10c118b3c868409e1e66ab00abea6c20800581a0b36db6323f6),(4,0x443343143043,0x40fc87218b786305f6009839778054fcbfb284e1f26fcc12a7f6cd3054cbd9a602a307200e),(4,0x404304104004,0x23556fbae9a460a6e3e8369800679f6b6e12000517e4628d760000f93d83e826cd6003a9ee8317d86d1e),(4,0x414314114014,0xb2b803a6da72510a6d9130008abc9209736844c01f9f7307a60c7b3d81b2802),(4,0x434334134034,0x36d191ff360cd80dccde83169e400dc85a6b217267a8036d984481c67d1820d02a),(4,0x444344144044,0x8db6ce43af340c4a85e6c160c70e8aa86014bd3d6cc031374c61867e0145d8f8ad832cfb76e)]),(2508360,[(4,0x400300100000,0x181493a2443024f3456401fb389980001b5cfa79b6123cc0036cd873601a7e1f9446c00468be84a04a21fa32),(4,0x410310110010,0x198220443581d9b6700115ef7536dd210c276115a0a304a5843fccd36d8900c5d40898a),(4,0x430330130030,0x2619049d253f6e6eb6c0002af7ab6d5b064b4e72c001e68f91e36a9b000843cc29e4db3a2177f00551ba22),(4,0x440340140040,0x4015cb009a3d0860e087438621bc336f9bc000bf7daa28004c7ec8da894775d8029268e1c8dba),(4,0x401301101001,0x186ed500017edf34a04484e00db91a21051cc0c91b40338d405c81aa01ec5a40ca4d00c1931800bcfa84a),(4,0x411311111011,0x740d8a9b6a8430018e7c44ae6c3049b6c700d3b2e8494360617d7200ec0bc03a862),(4,0x431331131031,0x136228df46cd36d0e27f4da2b36db226db629b6642d90dda),(4,0x441341141041,0x2600078bf830560ba31448ff9f061af434a02007fa08d8006387ed14049f2741aa061aa),(4,0x403303103003,0x136d4c07bf1edd84000555f858320e8d6661c361001c231d86a200df798ac137ba0a),(4,0x413313113013,0x1836ffa08d2dd16886c4c0368e000cff4245615edc3005d1ec99b0090dba096c00f3df92),(4,0x433333133033,0xc0b65a40662d17d8049bf6a1800665e4cd80724e3e815394d91553d0000120bd098000d47dde),(4,0x443343143043,0x2003a14df08d4f840c9cd809ab3402832ece34f64678fbec7b4f136c501a80a6fa02),(4,0x404304104004,0x80002e4f03042ead193c9b110da244990434802af77b24db0c37fb405b01c45a5a),(4,0x414314114014,0xdb00d9d45f26cbdc8e0000821f2f34712d8b40188f361964f3d0dc5b97801503433204ee98c29d69e840d801e5cf9a),(4,0x434334134034,0x61358da36806d840bfe834c1300688600dc1d1d4c0258da09b00d7b7b065b60005dade840c6eefde6fe),(4,0x444344144044,0x10ec015864da00105346dbb886c0074ffdac834d37000bb7a80a1b4f941082343a09211b37409e478204a)]),(2621576,[(4,0x900200100000,0xa7fcdc1b039aa3f66a2095b00084f580cd90191ace8530b807eda041a600e27a326c006da3e150045c4f45a),(4,0x910210110010,0x12a73a106278c0107e6c126dbe305496002d6ea6400d0727918231bdc210db1360028df0000222f16),(4,0x920220120020,0x4001fa5e260ae0c86ed4df23007553000fa7462e61b68910a619efd804c3fe789b0193c7b96),(4,0x880280180080,0x102b830012f68ec6000b24e604f4c82c7b41a70206023e37bd4db0f7d42ea360779edbc49b6da0860311e66),(4,0x901201101001,0xd898195c04c00b657e8c80015e13cdcf8746c5994d08f8000a503cd36f93135780293c20736008f8f8a),(4,0x911211111011,0x80389f000c4f7e2b6703c82e8282cfc0204d4000029d7a0c00acdc000dbf702646d89912af3000f6977a35190146389d1c2678d192),(4,0x921221121021,0x369110cd86df106bcf809d271f89b6d4e28bb1d4011176405dfba478a071f8fbd736001ecb7fdb6017ecf62),(4,0x881281181081,0x301d0f94306f9cdb600933686e441b40103414d966aa752daf953daf118003b57eb0eadfa42),(4,0x902202102002,0x1b04ff2ca045606e591b70b13c3c0001f8f444c06841fa7a10286e930390d5f7e6d801079f82),(4,0x912212112012,0x804614690d00db3db54081bd36286ae3540daf740001177bad80061ff8b26002a73ec08d8052c5ff6),(4,0x922222122022,0x25ee41e28ccf6834264625b4ea0f8218065c35f4cdb0000aefcda8601c9cfaf579230d5dcc910daa),(4,0x882282182082,0x1f6368db08c0389e00087f4b4479fb6f0db6094300004a3fe6c430e9d8966d833195d896d92),(4,0x707207107007,0x1364a0d8234d7ff6a860282df2066db04b0300074af730db6064f1d04d839470013aea068020730003726c12),(4,0x717217117017,0xdb6d8877e7801ed7f1455ed8020d321b626d8025a39d8eb190dcb1253cc0c980e851c44c00f5e7a2),(4,0x727227127027,0x7083e5fb8406839d4e0007e350187f9400fb5a3f54361f87a721d2218002a67cb4304a89840290a38b012b2721b76),(4,0x777277177077,0x143001c50dfc404dd1ea06983aebe0001faf730406f9b602312f7e603556c4a2fef62d9b85a0eb6)]),(2392200,[(4,0x900200100000,0x4c022ed80009f5d14d876dc0167fa1502081183358f2009b11d45c000685c8cc01d458bf1cc2b0600cab9834dca),(4,0x910210110010,0x1180564f89a00d5bdfb12030275f04ffabcf9b6d82fb03f43749b6890015dad7eba860754e000d3b9dc7716c12),(4,0x920220120020,0x40058f728ada6007dba81a200d4dd80004c2e808600139fec526db00737a7a2862dcf38ea4c642f200008daf9a103601cf1afcde),(4,0x880280180080,0x36001e63de26d1ed82787000edbb457e7a9305916d08db62a86c83623d446000e21f6e),(4,0x901201101001,0x977d0dc2db6c46f754e94436c00bc03ec6c32dd5ba1183b9e000a2677bbf4000ce3fa9b0780f6ec31c800127782),(4,0x911211111011,0x40acb004bd90f96c0a1a5f6ec81f21059476db16627f33001eb634f44061e5c000bf5d044f668cd23001192fe0a285a),(4,0x921221121021,0x61bf6a0a128028dc868b6008874b48d8008f7f426d536d10179f3a),(4,0x881281181081,0x81bd2f000f65e75b6c136c34ca636202627805d65f6ce6d8182c7f6002e9ff83cd800b738fa5803217800b36c2066e),(4,0x902202102002,0x86d807d1a3f8fb99156ce6a0c9b6db6d83300f8dcc0536c000711789826d300155f5b060361e9f50d01cabb08008e4e7b26),(4,0x912212112012,0x40dabd1c60925ad0126001f4be2d8184e70000284f548c502de8135000082879a31b7b0001b6be8996d5f7bec5e),(4,0x922222122022,0x506000775bd8c43d3d8001faf24d9fb8d64340851d1b2340db136c001fe1fa981f2630000b579a23abd80087e87a2),(4,0x882282182082,0x3c1e8dd8c364a13115800288728389e6d5124bdb2300fbaf68a4003bcf6c86000709800109698e),(4,0x707207107007,0xa1b0031dec4a8043fce9086c4d98764d80050edf26070bf000463d4a80965fb0006d97c9b6de2),(4,0x717217117017,0x4db211b02e90ad058801dd78001177bf36066f3c000841d2983f378004a9a49330bc1ba1d26e4c8081b57a02),(4,0x727227127027,0x7ddd801760bf9131eafc9b069b646db6cd36d4dcc8f120fa324d834094c74a),(4,0x777277177077,0x3005b132808805b678000630ff460c06a3800665ca9800310741360b11a01b6c06b57f0801241815a23e23600cb2fc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(2363528,[(4,0x900200100000,0x141b6000b5de8bd8d434b9da21816a57318081dec3a2567015fd3eda2b0edd831440064b9781401eefed8a),(4,0x910210110010,0x11800ffdea6c010a37bc5f36400d3a9f711807ebefd9842f960008d2d314a57802af742402c9f60000a4ff8794cc1bd6),(4,0x920220120020,0x837df0026ad8776dba4c00406f7933dae03b371de4cdb002784d8000115721e500130ae804d98d57800611e40c4001f2780000887d1e),(4,0x880280180080,0x266a1f87dec3d32e9ee400009c3f236005449fc25060061f7b98a4218003b0e85440e6c315b000a93fb2),(4,0x901201101001,0xa00229da3c6db11744b7454d80ced06a04e15b3a1b26db98776c1000004c6bc1c7835984378841f7416),(4,0x911211111011,0xc284e60c43183400026f7d14297c38d104a1fb5bdda61ac9b0a4c000f98fb323140080530f600015479a),(4,0x921221121021,0x6d800e09e661517dc1aa6d8002caf26c04bd6f626e0c95a5a01b00090b7e930c25e00dc49e89802117f96),(4,0x881281181081,0x4ebeda26d9336002ad7d934097a7f50a624ed0942183dafd1fb3f26d93d0003877b2),(4,0x902202102002,0x204f6610344a0027e4bb511b2d804879bf9f36c2208cc00032268acd828dbdfa1204b49e000351f686c8f60e001ff3ec32),(4,0x912212112012,0x236de1819607d838c36f4db5479370001c5fd53a2e013fb7ecd9202587071918eaccd3742),(4,0x922222122022,0x1b0004fde08454700266ea088a0d98a0a0cc6047ad5015c4f66432720dea68146d11b101ebbcd9a),(4,0x882282182082,0x1b027efee1ec522cf68cc8ce3800b6f983f584f8b618398630b7dc0c8db6dd36dbf483602c8bdea),(4,0x707207107007,0x10db56d805fdd31040990d913354002cfe0006b9ce600bfb80013ff6a40bf9c00737841cb061fa),(4,0x717217117017,0x360019ede03095803e56000133ec033035418005af6c2ba00f95a80b8e22ec001e239f04c920094db00d1ea),(4,0x727227127027,0x36c18d103ed961b6493606c001f37b246c0035ffc8c59a7b1490004109e2e8720098a4eb012),(4,0x777277177077,0x6c01d638000a17a18db042edc86c94dba60f3f00def8920c02717ac06c980a07de9b00a1669fce)]),(2691208,[(4,0x900200100000,0x9b6a981b78c403746e1834031d69a0b360935560007159d8736267cf85229fc008ec60000aa3edb6dda),(4,0x910210110010,0x308a1ef6d040166d0fa2981a907db2100332f6c92219b6191f09d2511d003dc379066ca3d5a832),(4,0x920220120020,0xc19f5ec18db6ec8c140bb7b140196fb7490380fc00615388d98007adf698cdb60000e1df08301800663d7d2),(4,0x880280180080,0x6cb9ebc86c6db0013f67e9e27ee008a3f6e6c380f0bd089b6c0093b1f3141f3cdb32366fbbb40000581e6e),(4,0x901201101001,0x6c00110f936d901736086c1b36c0001ed7e9a000c537f5613bbd00cad81dc850000a213e810daa),(4,0x911211111011,0x350e898fea0c9989063306dba36c031ce78a48300110dfc1000e87edba3c12cc18a6c00442f8a),(4,0x921221121021,0x10409530c9a7a8bfcdf28b44ec00583ee08506d8028bb1f2736d8180d87a024db732346),(4,0x881281181081,0x622b7c861cc7f980936001b68f336c000196fca100887aca0330be4f0009ebfa9372a3001e1bd9a),(4,0x902202102002,0xa013a6bd12a0020cec1936d8db86980c9570002883e80500eb3df7e99180f4b600100ed8530077d6c3a),(4,0x912212112012,0x6d80263f74d80b62600097674240b4bc005adf4042011a1800438da06440fd0c32c7679e2919b980b4593d9130003749fa6),(4,0x922222122022,0x32df5c00755d640a31c0011eaf76a6c2a65e600026c98412db0a4ffb768577c01412ffa2edd4180076df729b780fb3ac0000fc66126c0754bdca),(4,0x882282182082,0xc4360b03813d8d4a181986ce5997009f7b0ea9a0c02f27ccc194e011ff59184a226c0a),(4,0x707207107007,0x20008327d1500684fd01f341ae1e60003b0e5518007d87f9302d27506d5b6d12004cde7383cbfba72),(4,0x717217117017,0x46e99b629069ff460606c234166db9364a66db64cd851b4ba32),(4,0x727227127027,0x8000509fb31744fa02646ca18022a9f64e69d34df618e216df68c9b08732d43ca0c00963da2),(4,0x777277177077,0x1190be8a668e6c00052fec986d4cd640000332fa7432f2cbbd09b02b23dd9b6c48412be8a4d800326f552a64002113a02)]),(2662536,[(4,0x900200100000,0xd4ce02795a38421473d455de0246b8001a8e924010a3db6666df7d0d1464a459cac9b60001817f9860ede),(4,0x910210110010,0x511273ae818000595e484008eb18000915c8a7b03215e000351d8053028f23456d85dfcd15e60bcfd1898946006fb9872),(4,0x920220120020,0x6c9804dd0c180254d68e8a0c044f3f438e96e80095627ecf1a0013d615e0b1cadb21b388db0000cabc4218a),(4,0x880280180080,0x1b0006dffc9b6c1468ef447c6004e77b750004d4fb48dd981443000ee76099b503e0f935044e0a62f6e86),(4,0x901201101001,0x4376a017a5eed4c0015f33f846000ee2f34c8000113f818a7ff5070a600a321e840194ff422),(4,0x911211111011,0x11bbb0db000a13e936d80001a778086dba30c363dce80b600438f46403dff3664602ca7b16),(4,0x921221121021,0xdb001367e4b6db6cd9c28bb1e4108e051763c842d8012475e66009a9ce9b60001d2bd921eb79c2),(4,0x881281181081,0x2360008d5f0408357a053022c3684b6c10827a591b68d80be96b03250dd9b6dda),(4,0x902202102002,0x4f7e6fca003b93ec5a169f6000028df6eba00adac74377100010fdecb60016afd550c012a1ac0002217e81180173f0a),(4,0x912212112012,0x3160c33143fa2d0176c399e88357c3b0649b7a982062cc314293e8000a7beca60002767aa),(4,0x922222122022,0x4600e22ee82a18105af41b36d167dbae72e6db6f1404f50e60000284f56198f0084f80001f75e41ab70013a0af46),(4,0x882282182082,0x63f75c01dbc70a8d95b6fd1113f9cc543604cb3d7eadb3547cf3e11b35b6292697902495af6005657f78e),(4,0x707207107007,0x31b027e69d14a85580122f6bd30005d9bd1cdb6cc51bf009cd779b0d326002767394dd008813f608a867b91a2a),(4,0x717217117017,0x206ed1b93300378b0815f36c00010b78bcc032d6e854de148edec356869d80228300ba4cbed09d798a),(4,0x727227127027,0x14014eb90d45800078da1a6c192a7ce8bcfb00410300022ff988d9a6db1318376),(4,0x777277177077,0x28c492fbd49b24db6cb1050d00011ff926db0653b000005cffef360285c86854060ab81e806)]),(2433160,[(4,0x900200100000,0x100989cc62cb4e003c93404b0000e647f1b0296573f11c4b80a22c000b3f6208016cf80000c93d988c001a0fff172e60000d01edca),(4,0x910210110010,0x1360a025bf80003f1e884cfc800015df80d63ec001cbaebddf26060438c00779d89b6c136de2),(4,0x920220120020,0x8aa6cd414e4045643b4008968d0000270f466f113fe0443a0002fd0f711bc6460018dbd96d80001907f2),(4,0x880280180080,0x10000dbfccd88c679cbcc3639be66e1059b6cd17ce8cc081800e9e7e2993e16dd1db001154fb2),(4,0x901201101001,0x6d81f6b5c484007acd091967e00b8a75f07e57857a09200aac1f13064c7a863236c6f1a39813000266f82),(4,0x911211111011,0x60dad927772630666019e314085050648e9cc01d860005db9829404b3c6106a3a57316d80402af8a),(4,0x921221121021,0x800222e3d422ed8d4a01067b00229b7b1b007b2f4272001d8a4f23609f164346326d002b99a83880133e10356),(4,0x881281181081,0x191b8536447125ea4d344a37d19323a73d12805026273002736405cba59b049967416),(4,0x902202102002,0x50d843aa39c9be646f0436000cdafe490009c0bfb2db3265f4d198cc0d41d198206ab469ce),(4,0x912212112012,0x1b6df886000837d9a9b4dc1000b70f24db059c43cfe120093e9f0002da7ed36db78b6005591faa),(4,0x922222122022,0xc18114bdb764a96c868a60491980047a5b0421804f7f66a01636ef450019cfe4900540db0ab138ce000d938f36),(4,0x882282182082,0x1a06c1400530c20d69b646dbf6709a33da2886da080af000169e809b6cb01e2bc812),(4,0x707207107007,0x50d80014dfccdb6c0017f9ffde9b60138fdb05300f09c3d5a86df28df1f0064bb50036db46),(4,0x717217117017,0x4c2f6004bf5f6460e2b350f4c833133a22980215f9d30f547cc90101a50998000a13c0c04086000551a52),(4,0x727227127027,0x36c2db518000851d18606129c30359b453a29dc08c36488683bf1a0b6895be00100a3f889db600fd1d00946c580089fd2e),(4,0x777277177077,0xdb6d929ca6c0084e7d06fdd0db966149ab0008fe749891061002a00a69f301a824b9321e2)]),(2531464,[(4,0x500200100000,0x26846db24d808afb2838db040e6720ab2f1078004aaf9360e19f6c9b6c89ca),(4,0x510210110010,0x36c0d2cdbd044603ddce868c351661c8b800fd6a0c91b6dcdb76883cc02146c0ac1a1ae1012),(4,0x520220120020,0x13600179fd8400022af17c801355cf44218ba6012b3db8c09c35b0c5402b23c000d61fd9f24afb03cc47cce),(4,0x550250150050,0x460055ffba36db6e10fd9f336c81824d20ea57450c83506000f6bd93680eff0ec2cd8008aded92),(4,0x501201101001,0x36c003737f0e4f21b20c93d8012470fa36c126fec012dfc86db026c9b0d7d5750068cc22),(4,0x511211111011,0x1b60023b7f536c00041bee9b651b87800a029d01e543b9a270600b477f0db0009cefd4c1d87c0017f5fc6d9a),(4,0x521221121021,0x18062e7b426c91fbb80c11b0e46c74b49d4351001dfcfc093b40005d17eef100a416001e2f1ae31af03a1a),(4,0x551251151051,0x3400068ff98800326f94db6df986000b87f64400931b7ec196721c221b6dc18704e7800042ef97e),(4,0x502202102002,0x36cdd0008b9741b0007ccbf9e6c00b0390226f191b0092d5e8a69d6c324d8073230002687948c9032),(4,0x512212112012,0x8c2f10e1320000e1df4b6db63183a698fe40bf439c086c00a34fcd201bef4304e61b86ab3066),(4,0x522222122022,0x506622209e4364fbccd1926f03b12ba42d805e585eee466a0d3c2a20b0f26c1b8a0db06c14d71a22),(4,0x552252152052,0x2086a0dc185ffe8d9a47069816e050db46c1faf4036b78e810dbd536210e11c043107e8dca),(4,0x505205105005,0x1b090780227f21010c003b6f666d1b036131f1a6a0c3293cfe40dc8c000427eab6c0003b6fca1836d050610a48e96),(4,0x515215115015,0xcc366a35189dc20554300012779a600049f7f9e46d9572d1888001e2fc5a86d80037bf210d8a),(4,0x525225125025,0x207fe3500001fbef1708000aa390166dc091cf6903ad99191fa0e4d9f43ac006d5f85a0002147ddc2dc39a985085c00377fa02),(4,0x555255155055,0xdb248db689656c3436408d03cccc0893a1f991ea588c80001357d9110d1e2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(2375816,[(4,0x400200100000,0x806f801237ee6d808a2c862947576ae00011374c6e19532f33698004e3f62517a36f92303a2be0002f9c20b66c00146ff2),(4,0x410210110010,0x41271c82086fd36d926c031dd72108a0db176f0f83fc002991d351180383afe5025a3e1032),(4,0x420220120020,0x186c12203f080dd86d129130001607622016e1ee56c89b37000284c20074011f592021010975b1b26f3720cdbbe802),(4,0x440240140040,0x46c000216f130c0ac82df77140c099bc4a008e0055ad81610c00091dfeb63428efb74d329078d824db36),(4,0x401201101001,0x4d802876f05b0020969f6a005a3c000871a869b689895ab00166660c4d800267c78be2c9f80605e8136db2),(4,0x411211111011,0x1f4f0086517c1134798a21b6c1361376f0005e7cc1c40017ef8a00c6cdb0cfe6d80d9363fe619c7802c33486),(4,0x421221121021,0x860d373648c01de8e96602297b23048f9e56812076184887003c57ade60428f660f07a836d1e),(4,0x441241141041,0x236d45dba0133223cd28202d5b9e866d8a610048d5346ab06c0037bf47c3d67000defdc88006a380030beb6),(4,0x402202102002,0x1b103afdbaf9846001176f24d813470de8c5298400027d7f54db614ef0af412db04db6849b3306d8a),(4,0x412212112012,0xd802849ec16db6630d91b6d5323f6e64a30003247c22836dd983d97a316),(4,0x422222122022,0x1b004b8f60b650e45a23e606ada835230102690980713f200230ed15bb0298007f885f0601e87d82),(4,0x442242142042,0x5a7a3a4039bc0052fcc118a07db8363db6d8000e8df973026dbf23b6004cde81730be219ef96daa),(4,0x404204104004,0x1b01c4fed843689887cb04de1a1a98301ba1ea5008686a0c511800c467b860da2),(4,0x414214114014,0x26085a70a56904db97c307a6db6e9b00bb06000298f39b61a3626889b00e5f721aa4182),(4,0x424224124024,0x1b02eb3f6e0f43802c9c86c8437250dba7a05f251d25009f2f800158362d0fb5cfd6009f6d60d6),(4,0x444244144044,0xae2e001b4a3e56c0013fff29b632fa7b0c6d8002e24fcbcd800264be8b6dab317d5d0c06182)]),(2687624,[(4,0x900200100000,0xc36deb60bbbe9446d03bc8e8e91bef3006481bd425202e1d9bf8980af9ec1b36c0011bbd4c0249c2086),(4,0x910210110010,0x1b000e879eef34001ebb800339f91e6dbd7c74d68db336c00fca7fa6c08a7e6149b66445ae900096ae01367a316),(4,0x920220120020,0x61dacf000216ff304f2b000e75cdd9b0284c800002aef423287326c00012a793457f8012f6000254e279a820af1699414b0420d1d2),(4,0x880280180080,0x434e00973d3cce37cc36c7be980afedfec6db6dd3003a7f686db64dc6def6849b02da4ce94e),(4,0x901201101001,0x2890656e99fa3430d8383730d0928996abda38800008e1ecc40024ecfb76505064001469293536d9a),(4,0x911211111011,0x821fc000368f91b0131fb7e98bb9ac001f97b1078f7f07082d3640280555c00216e8049b6cbd4ab19d18d0073803ab7f3a),(4,0x921221121021,0x31d50b00076da7b069dd0ed410bfbd818db285def02a61d47e000b5b62060c008e1f750e65731489b90008beff26),(4,0x881281181081,0x60d818791e424c04e95d08c389d400081287f9b0002d6bd191ec6017e8e305fb805d1cd8b0c76e8ecc46c36c1a),(4,0x902202102002,0x36136d801156a0dcdb769b0b1cae000951f90348db62e46c38d8fa52da4253039abd1c1b10b3a7422),(4,0x912212112012,0x10db6dd32ef701003a0336c000551ec44cd624539c301c05b000a0f3c83b360fd1e40041c790a),(4,0x922222122022,0x6e86bd9d631d0f3bf346f588ed618126330002aff0815d3037bc004ebcd8f24341d1c29b44e16eea2ec42),(4,0x882282182082,0x9808c3e0001ae3e02180ba39c3e6dc11b12c2eb9bc4db1a0453471ab8c02a17625f169de6102360e),(4,0x707207107007,0x11c7c0222b8c60db000049afa791b02592f7461c72e0048bf99a6d81368a602cf8e826d9a),(4,0x717217117017,0x5d60e74cdcc7eb66c1d59839cd80192b00018db444da32e8d182c3ec58008f5a1b30100174649c330043064396),(4,0x727227127027,0xd418fec39ca461a60e3a12384e00923c000aa9c66c004d87d99e9160e0010674f58f876d01399d1cb61b936daa),(4,0x777277177077,0x36c2e73df8cdb516fe8e901a2fd3a000428fd5b6fd320787d3a8110011e7a81a6db45a33985cfa1a)]),(2658952,[(4,0x900200100000,0x953e018be00084bb9b601131e841050064027326dc3241b6ccc1f8d7b2498001757a34f6238a7da12),(4,0x910210110010,0x8c242efb16402bf2c000cd5e84d80054bf5740c009543fd4400a37db7690c000df7f136c0063845ee980276b27c2),(4,0x920220120020,0x189c7ec00143fc8a0068c0d40d4db6c0002dcbf168879a67039180006f7e4b508df3448dbc000371f829ba),(4,0x880280180080,0x8436888002c9f0000fefe5140027ddec2a404f6da134dbf3320a682901485742db000fae7ea),(4,0x901201101001,0xe6ef0007d0ff544ffd4000669ef1669cd06d9c59fd000aae9e8675e01ae1f0b9a23ecf90d81480683ff1a),(4,0x911211111011,0x36000326f42370c3f46402119353d0c03c4aec35c81bd1c00016afc34400066d7ea408e65e8130829a5a),(4,0x921221121021,0x36d9892ba36a9a0600b0cd8054003ad9d79bcdb418047b18001e2e100326d99b001b1bdda),(4,0x881281181081,0xda8634c0019cb28004006213a29c980004cfe09b587a500618f6d807db84001fd69f0fa0e7180253f30236c206f3e66),(4,0x902202102002,0xd80b07fbfd0905a83264def20000e1dee99737800c85fca401fde55b1339fd06a6db6f110db06),(4,0x912212112012,0x3f6f48dc4a57091a854527e43440e2fcd136c0be9e0062c8bf11cfba1b14c11a9b109117c2e),(4,0x922222122022,0xdb6e4db60121fed59b6c56d8035df6c8c0078ddc22801bdf8086d73fd2a18e203ed885b3809fb9b36),(4,0x882282182082,0x30aca6d0533d1ab444a0145f43b36c998648235ec0298ce0011e6fe4e467214e003d834810c661f7605e),(4,0x707207107007,0x2111278921360c8c08bbc0279797b36c00fd75b36cc390da15c8123f0b8000a2bf02182),(4,0x717217117017,0x23bfc0080cf01b2e943800639eb48db7c300091037c5f36dbf36daa6c0be6b414c00110fa2),(4,0x727227127027,0xdb6e5a07ff7c00241ec7a4bbd0430d94f68e419801a05eec0136020ebb5097258d1b64db126daa),(4,0x777277177077,0x4dc1b6c00022b7aa640dca4f401b3f7202d60c00594dfe6d89f55ffef53600785e000145f8142)]),(2429576,[(4,0x900200100000,0x803e1e41df6c00a21ee1315b7c008ada813407d41ca5b390f4c05b6e0007eb6151302e6ecc17f00ff36c4a),(4,0x910210110010,0x2062ff9c180ff0f62936282d9008619e354300a07d99bc11792c000a60f62250085470ec5832578001db7b2),(4,0x920220120020,0x36004c7d892866982f3f37ce757cd111b1230390dd26b06c9ed802247f86),(4,0x880280180080,0x62417d00007fcfc0a06dcb8a75600a6fa7220109e3000336b404c0434d8a5b2127ce0d05245f90c000a127d34005678f66),(4,0x901201101001,0x550f00013ff928c59d1ba96c8275de9e0000297ea7c86003a97fe3cdb4c4ead34db649b6019a4c3c93005c99fd2),(4,0x911211111011,0xc786bc00a03bd16018dba0d317597807652f7fdb0c00f8cbe4936cc8c00040fe687667b51182),(4,0x921221121021,0xd80793fb7304ffe8d550a2ec70002dbf28807d002d88bf530978be36c4d4d895e0ce51763800487e9063e7300915c887e),(4,0x881281181081,0x364ff4ba03641f2e8d8bd334934c00061fc801830163136bb028c3460107b90d8d87ba85d833b09e3b40df886db46),(4,0x902202102002,0x6c02a83a828c004b1b0001066c7ba05d5e003967999038371d0acc36d4c00fa38001107dca6c007c3a42c02b06fb66),(4,0x912212112012,0x20125179042c50bb99a61b66ee55d01b005e1d834db6d1b6019382f166668fc01a05e443f4600481a7a),(4,0x922222122022,0x1b08076110d602403cec87898602933000350e2286dba64c1c17ae3ec434230d6c0060fe32811a6608f27d010de2),(4,0x882282182082,0x1b6c0266f43740dac63ff98a460273f000540e048daa9834f6004c2c0002cfec5b61c8bba2be9b001353da24a08b764e8c6),(4,0x707207107007,0xc9e239408a70a86db532037f000b6770648c07716a0430db24d803e4f76e4068bf3d6),(4,0x717217117017,0x36d884a990c12a1736dc8d0436a7ec29c64da305446ae1011b41f73d8b4c62766104062a5800727b406),(4,0x727227127027,0x10c0989800b4fad0c1ca593a0006def4080aec300099f9f23000161efb9b679db9800179ba1a203b23e000768f9361727f8002813a22),(4,0x777277177077,0x1b14b37c0008bba15b6c02c7b7d530d809039c1b6c6d426763136d43fb840dd100452b92020600016af82)]),(2527880,[(4,0x500200100000,0x3626951d1c36016439e8e9b60040ab78b906c00289e78a4800fadb0ec80a6e7a2a400c887c4c3635e0008bfa80a),(4,0x510210110010,0x1320b1473c00042bf4b6d80009c7fac8c0608879db005814ff536c02e06781b02cc4c002364e94db666e860394f7a0a),(4,0x520220120020,0x6047fe0003247c24010978004d9fba706c00062e7badb000267f749b17e7906cd8200011a7bb23ad8053fd04c1002),(4,0x550250150050,0x4c2d1b1304b32f4b0794f01ef787d280260df6db26d8ca6c3d0c0c047be581ad436003b37f85b68e),(4,0x501201101001,0x31aaa2f68b204f01a8d051bee8f0d800452f348150b5ce16db45350ed2363eb4c35016),(4,0x511211111011,0x1001b98fd884a4d8119e72280154af5014c03f5cc1b166016cfb14c012f68c56db26),(4,0x521221121021,0xc146300216e7e3003719c0026ddd0f90347e013df21b3a10da12c001517b51f6b400554d1d6d4102135745b9000559799823379c2),(4,0x551251151051,0xdb6cd2025e63472cd2106012bfed536c56db2205fd7609886d92808faf600353d7c2),(4,0x502202102002,0xdb320008ade4610fb7a1c913e2301e096100a6c00bfb800102b30848007c07f89b08453c001e81d81180022bc782),(4,0x512212112012,0x265035b68295a7332003b0ff4d80084fc92364901a2c0686fa0b6de55b00172e000133f82),(4,0x522222122022,0xa1301274afe99370e780a12b76a167e61210001d2bfd0c1b8019057b01283c01e9f000110e98e),(4,0x552252152052,0xd8001d47a1b628ecbb0d9a80a721e950d3e005abc87a581abbddc001fafac1a0c080f13ed392008c8b70c54e1d192),(4,0x505205105005,0x10d9576eb610c18876001517501480018bfc8500072867cd1000923c000220fd8600015cbfe79b600ffdbc89d2),(4,0x515215115015,0x11b6000abbe821b54d5368185bcbd401ac1b0008acff528070e30dc19f40ba29ef880d9af402),(4,0x525225125025,0x1cc8c55a3c6db6d5e6311c0137bd661886c5179bd80003f0be6e9ce9a0026a4dfe7e44c00393a7c18251d19a),(4,0x555255155055,0x6948c02a17a11930b6835ba0b06f9040c000aabfa401756ec33e1fed0002891f11979d0d8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(2630280,[(4,0x900200100000,0x134f1bf800250ec19900008f7f7791800983f673796c36698062fe0000ba3c0c15589a8434c0870f9f208938008c9cfb6),(4,0x910210110010,0x1b02a1a51e8204d98000a079f4d01ccae646d8001ab79a63170f8010894fcb98001967dc20a07462604c18012770a),(4,0x920220120020,0x4db526df24fa39b3680212e6f9888bc1ad8b7da8c5b79e260960f080c558b0055da802),(4,0x880280180080,0x1b6000e87ef03060100cc9f0f2803e6d1bac3d13004acea00c4065b8cc182def21f3e2836fd4133a81a),(4,0x901201101001,0x2028ac0099b47821b6a90061ff1f140de5ec00012e3ed107101c00b32ec3a880d9467a21886464dca),(4,0x911211111011,0x4d800234ff4d8c234399a6da1623ca20de76cdb510c2c0111684c8c001957aa8d1a),(4,0x921221121021,0x60002ef8f52d4d85b383bc86b168d019000f25e481ed3f334404551e766c23f9398a),(4,0x881281181081,0x260db8430d4b615c431485768e61d063000689e75b6000fd7fa60c051783cd36353bd740460d82),(4,0x902202102002,0x603009b6d10a0c299773a46374fd86d81cd1f9380031e2ef66c24666c7184397a1ff26cbf00bdbba81b406b959605a),(4,0x912212112012,0x9b2148d1c846c00ecbb7839404b9f9c9428449813e1cea04e005c6fdb3340009c23f4e40c00e878000f934a6),(4,0x922222122022,0x103057657b9e8527206c4100968dd9ae763004679f1b1009030045db1c40ed10fbf479b7d003428a6889001fc18fa2),(4,0x882282182082,0x34381d1cc1db6d530002a2fd880466ef62c460001c3bd446c86009e5dc000a22e168dd831c1ea6fa22),(4,0x707207107007,0xdb4c25d5d163836140ff20010eefc580434f76892701fdd00010b79b30d9bc9bc5b0001927b2),(4,0x717217117017,0xb1227eec6144da304db03ce63307140021cf0829c462db6cd9b2a71fa38c3000be5fd6),(4,0x727227127027,0x280009c3c5d3629b60006153ecdb6acd80103f790028df474d80511cfb8fee421b24bb745a),(4,0x777277177077,0x482038075e444170a0600955c2d18289ba0d8810ec1d66a9340e3befb8c044e73a)]),(2400904,[(4,0x900200100000,0x3602f29800196f40360805ed1cc3bd790dd1b1c9d56000bebb4b42000663c0002d5f06d11f1872c024d8008d71f26dba181d06ff1be),(4,0x910210110010,0xc138f4646dbb140c1a16ab8cdb691359bc83318b56a0d800027b3f081df003419ed510db650e9576c19b6dca),(4,0x920220120020,0x314026db68a0528d6000389d016004ecf6d59c4379ac000529b0834fb30343a3f036db96),(4,0x880280180080,0x28224e68c20108a600093b4a7988f0121ef7ab21a57cab902736db936c53a83da98083ffa2180b27982),(4,0x901201101001,0x6dbd2008675ec19b09539ed99002036fba4cc0fa838ae4293023226f64cdb00cbe7d38d8a6f1bb7d2),(4,0x911211111011,0x1b0672a8fdf2c9092c001e772069a83820d7e8e30db55480281913082482e58f0001968f7736db000c992fd1b0036e7f72e),(4,0x921221121021,0x860227f3431cef643c4c031d700155ec31b13d3f274326c0441a7b236c188709da066d819ac78d60cd63a4a),(4,0x881281181081,0x36cc777160000a2b8dd4d930080c39d8b2da300336c7b0c10067f937c50860003ae5ec6db6cfb2000a53dbd08000284f82),(4,0x902202102002,0x8d1513d1db0a733444506000fd55f246c00741be89b6c02180008efe29b6001469fb84c30053de350c6),(4,0x912212112012,0x1b600201dec1800df37edd3602e5befd4354f394bcfcc2a336dd000a2b9b56100106745f8e500001d87da),(4,0x922222122022,0x6aad18106dffc9f0b57c09752e8f44300ad6340386d16ef2a980ed4fba360504790e936861b1600012efb0d81c237bc6),(4,0x882282182082,0x61e2ff80045bfb9b709cd320bb1db0205e83e12071c7992c56e5c00793f6a9901008030c0e580d8ba872),(4,0x707207107007,0x1b6dc529d0c0040dfe8f2300e79f6ddfb64b5e1d3d8600111969c6093eea04a6d83685879a12),(4,0x717217117017,0x1b1469279c29b42a553f5a300045ef90d36c90cd7e8d820165684cdb0016cfe88026146c32),(4,0x727227127027,0x8018c1a813ec02d98e80f34c94d1f80104b2792303154700172bffd0c0000457fa3930d157e55b6c00aaf578a),(4,0x777277177077,0x30c04f5ec00048af5bb58304e6d5752f000909da4adb0048c7b57a0b36e002a5e8450001574fc537b169ebfb4042005a7e1012)]),(2671240,[(4,0x400200100000,0x350f4c41ab800527a1a71a16a2eb6db84bbfba1bf6436c1040db24045e957d2),(4,0x410210110010,0x9bb6c0a1fee923002d2f000097bf4426ec8f4081cb302023b792610e8d9a),(4,0x420220120020,0x131080002dffd54007eda3d6665d0f1274dd1b836c74513f280d10e618282b4f086c00aabd80a),(4,0x440240140040,0x34d16c0a6d9d409c506c8db26db7850c000347f9240074ad18d9344df62),(4,0x401201101001,0xd80145fbe20029860002927b3a601b340f91b0457fb0015e6ff66146ec3f36302df7e4357e6002ccf436000267fb6),(4,0x411211111011,0x6a1d2c4314c02a5750936dbe6302829640007ebf3023e6c002bbbf6482846),(4,0x421221121021,0xd6cbbc0008b4f730ecb7436646734a600228bb04600ca7fea4dd21b72f36c0248f3dc3609affa22),(4,0x441241141041,0x1b38abe2d288d800159793401aa1ec608c0cccaf4633bbe5000c6fd8f212dfc003443d1f9b01992c002d65d80986c2111c5cee),(4,0x402202102002,0x1812d7980400449f3a50003c063c5300a5fdb2421b2612a68de26cd5685c09845bef376),(4,0x412212112012,0xbfa1803318e6850047e7a059b6c0e88efd4edc089836849b6c73448208e8f5236001f3bf25897e3426),(4,0x422222122022,0x10c7a71e0018ede68341b9837acd8880f700061534d6d8011e99e2c402b77b4e360326cfef591b602300283cfda),(4,0x442242142042,0x6db7c725d184f17bcd0128000c1bda242cc055dceae06eca1b36db7cb015cda12),(4,0x404204104004,0x19036e08bfa8362880207d0826a7304c7eb46468bbf1e6c526d80a8c180004afd29f210670e8f6),(4,0x414214114014,0x62aeb80498b44326b98128fcf1f805072f72cdb6dd18288e629d6321b46c18b6e000b67a182),(4,0x424224124024,0x13023ce7304781139e814db000192bc4db02b7c9d8750a186a18d202c92180010976a6db62301557dba),(4,0x444244144044,0x20906fd39b600505f7826d0002519e89a401d6021b636d8230c1831ba248c85a6ec3a6)]),(2441864,[(4,0x400200100000,0x36deac35d5e8fd2636188d1888b7fa034d800c827914c147e7f6809815dbdc952f9fa),(4,0x410210110010,0x4c40ea7000901686609c0b21d22300155fb183b9ee000e326c3261ff7b060002343dcc3d7750629b6db858124700113f21aa),(4,0x420220120020,0x4db3304d87000a13a099b028db6fec3b0b1ba8364982e1f46fc5883800b9bbcd4c0371e80cd9a),(4,0x440240140040,0x234580b76c000d87b182a89c005013bd130fd18024d6a024439b778002777406601e25ee4c3006a67fe85ada8368600eeda22),(4,0x401201101001,0xcc0a764b9a1b00fdac000f25a8631cf5f2000068ff66c18e0b2730446003a147d22e7e8649876f7003683a012010f1cdaa),(4,0x411211111011,0xe150fd3c041117380094fb3084a1b536db84992c9975e70c9905e07a8a0155f38002635a02),(4,0x421221121021,0x46003d67b1530000ae5eea40056f3a81100c228d35cdb6da26c04bdd6c8005fbec6db06),(4,0x441241141041,0xb339000be1efa183b468f936fcdb2de6a3b61d10000ef9e010003903f66906d800069afc1821c0f9dbe),(4,0x402202102002,0x181387b619d1c019374a0802cab20000254fe2a0ded977a09330147aa70001583a0986dbf7cc15ea7b530362f000893da2),(4,0x412212112012,0x1b408f5c6437010c03548d1193008d96cc3498f2003f5ee988c2f99d1c44608d7cfb37cdb6000ed9fa5b024ae600049c75a),(4,0x422222122022,0x360061bfd0dc80887460020da74a6d8004ffeccc19e34466c4141f217f1a50d1f100b449800225b4d36db2),(4,0x442242142042,0xc3600674168261a21e013619ff4da469b14495fa194c087ea3a9f36088e60012f68c58402c00f93436),(4,0x404204104004,0x7fb90002bbe83331f7c00665a4b30ac9f34338f00e3f5054b3f04cf9808a7f730b4860c12e1d8118339830c000947a1e),(4,0x414214114014,0x6c0184719360005d1ecc2f864005328f40b24f3569c11a43b50236d82606d3ed8c23639842),(4,0x424224124024,0x132a93be9c6db01e449be09a1e6b81d86d806d1ea10c6a1cda89f5c430e7629eb61c974012e127d828007dcc2fe2),(4,0x444244144044,0x31235b8005caf8558003a69fec5f98600d0760543c07325f23901473db9488b46db553706da0680f2da32)]),(2540168,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List ExplicitEntry := [(2655368,[(4,0x900200100000,0x6db600007fbe480c9580123b9829b64f3b06806db669b121ae135075b43d146a1a022005235ef969adc003358fc2),(4,0x910210110010,0x8de08daa400e1ef7e204ee2e106a46d858e3f0002ede84e800871a5a62b13804fa346d4dc299ea4b9086),(4,0x920220120020,0x3603a73df6a906d83461fcc19c980043feec2696fc0003f1e4e3e4e001c55f2b6c00a373c9881bf4e00332ea63060124f7b66),(4,0x880280180080,0x30044fc410c0025c17ddf20025afb736db84c09e0f68250275f729905443b0003f1d861a78ea6),(4,0x901201101001,0x98e29ddd1d63e2ae004a61ee0444364b4f670000952e413b41800302fab081546da331010f4347ac4e3c0529a3b2c2700fc70000beaf16),(4,0x911211111011,0x4c1d8746a3830446d021b44403a13c0017a9789b001814fc2db0024c7afe360c30fd9a),(4,0x921221121021,0x3000013f78b6d8bcd9da72621c1b009883c80221c3ef4d8004e5bf29930df99b9b178adc004ca8690b6c01c2dbd8a),(4,0x881281181081,0x41251b0004bdd849b6d5411caf6db91b64e617326d001b0ec07c000a4cd1530839d1a8c180051ef16),(4,0x902202102002,0x6db0001b4fba6c00a1f87e24dd18021cf635086db05ec522b390f58800913df826d8a),(4,0x912212112012,0x13230778180049ef4b4db50b2dd18cd81bcfc000515f234860245ee49800044e79986d8028d8bdc2),(4,0x922222122022,0x480262af6108d80047bff0986d8299013a14db01859fe8e483fc204782f7230d1a48b9a22326c38566001a7da22),(4,0x882282182082,0x9800328bc843004801f2a028e5e37a0602d6b21b228de80390172800dbb73c65226000ef39a9b6dfa),(4,0x707207107007,0x1d0fe62ac0c0c2b3800121fa73e6db136c2ef33841e901a387db85b06b57ef99b0c6d801d4709b003358fba),(4,0x717217117017,0xb06d446006f57e1230010a3dc1c1802633fc669069ebf61e7540005499783e50018361011b6c16aa29a7a),(4,0x727227127027,0xcb9efcc1500002e5f072134436d8260c618011bb60db028dec1d360033d13d14c3be76ec42),(4,0x777277177077,0xe400578eb45378d81ab840ca6c06bc4ba11a300227e614a6cf8a7e000823a3bb622be30006c0d8473616ac9c000481c4cd9a)]),(2425992,[(4,0x900200100000,0x10001a70f83280378de1a326c04ae6c345b7e9b61d4e9800169ea08b605b125bdd483005e7a0adb6000d715ece),(4,0x910210110010,0x36c06bf37a0da006032f14db0006f5ef99180fc59b0c98a000751ee58019bb3ed9b2038e700cab2182),(4,0x920220120020,0x1007807b7861b6db34801187d81b00d71d4fa4d40001e00f84db863c5fd818b93f611b000777f46),(4,0x880280180080,0x260cfd67c853fa83002fdbf8f36db6e63adc6f7cc43c606a2f9c29b7520f9800f1b7f83e),(4,0x901201101001,0x306e4688b6de3b6dbb9801746a1ae46017512be0c2e67a000043ff0d307b2e436c38180023bfba),(4,0x911211111011,0x82bba60015e7a1061a22e8f9f20f4e0e4dcb0000fd9d0984474b9532324d823fe7b84c2d6bec3080530ffcf36),(4,0x921221121021,0x4279b801f3f310800042de6d3603b79e840089b790d4846d8d9c39d38000a8071b36db4730d92),(4,0x881281181081,0x6dba400906304044220f30001a27ddca0072df2b8ea5d101a3ec3667cd72831fcd801ed60004fdcab27a),(4,0x902202102002,0x3a03022deee6e30f94d0045aef62c300001fd3f0db66a1b7e9b6d800347a3f8c08da7d0e),(4,0x912212112012,0x283413cab434d4dbd640054a70ad9a0b4c1127800da4bfdb60113f00041fe74db06552f416992),(4,0x922222122022,0x374f805ccc00089ba02418178add8966077403197b3e2e047af04215dbf7621b6a395f00024bf8a6f613b8ce00014ff88db06),(4,0x882282182082,0x14360d94c9becf081b000146f9230c3a4d0da3ba06db260369673ac5aefe0006a1ec5240d18b3c7cf84c30a068c000acb468e),(4,0x707207107007,0x8058bbf8000646fc8c3000313bf1e200d073dd141b4501eb9c001d568c180053a772b88db728336),(4,0x717217117017,0xdd3c8001773d80b0323040614a8d867218033d5f44c237673118040e741a9b6006f9c000761a0882396),(4,0x727227127027,0x1025dfc002d2f08004f7c0503b41ac8c020435041000279bf89b6011c3cc98a0600695fa564e801013c0006f1d08e),(4,0x777277177077,0x1b27131a37ab4d93ef4d860d9dbbbed8a286746fdb669a5f68f536c17db1fd0d20dca)]),(2524296,[(4,0x500200100000,0x360a6f50f6240095390648d911801652f92de04c053483cc3b9b800b7f50642c06050225160027ae906be),(4,0x510210110010,0x600d5bdda304642fe380013df4b748302f853f683f5d1b6088d590de39b01523788464e),(4,0x520220120020,0x136db7251370040f7ee1e27a798618c4b6003edeb49b21a8736e530c004fef0124368db2),(4,0x550250150050,0x618ffc00a086c28581e0572cf66c87cf9a0808518034ee6ccdb41ee569b401e2f081e31d4d40926ccc822e36398a),(4,0x501201101001,0x62629b000aa0ed58439e43e71011a79d86035ce68e300080fcfc40e2198314806871d0a88b403afedde8e),(4,0x511211111011,0xc4a4bd1ca2fee3f7ac403a5e726cbc28f6c94006fbb16463680074df629b66c51e8f479b6db66),(4,0x521221121021,0x36db68b47e17509446034565a711b54d81fa300167f1246c000384f56a07901800427b4101e01edb76),(4,0x551251151051,0xa0003c03dcdb358a10682e6d01bcfc5d12edccdf24730869b000214bc4d0ccbf1ee84400b95ec2941854ebb98a),(4,0x502202102002,0x89063048e6d0db600024d7d3d20c33ef10456e70c45d980293394db00ac1a82a1814244003a8f6dba),(4,0x512212112012,0x392e0378c00231e8310db96817abcc141036001f4bfe9b6001003e04661325a12db6da08d807968ba32),(4,0x522222122022,0xdb6069a29827e93acdc1554ae181e8c1be300d8b11f40b21b002d8d5e08e59b002aeec31420bb99e9012),(4,0x552252152052,0x50db45b60014a78260445ec05bfec06913bf14d19f499c0019fd84069b000395bfccdb7680478569012),(4,0x505205105005,0x848ba37a6c0b4d8c00031ee8500577ccb608797b1710db6c0d0f2a3d8971000dea7a20d0093168dd2),(4,0x515215115015,0x7000065afb201957b948d803acffe28006adef94dbe1098000311f251833e205c7a23b6dca),(4,0x525225125025,0x306e0d82ad798005ad6a00f35f2ce00cb03d6ed808753b0144000bf5ed0421f804adbec56db16ba1800284e17600b67d82),(4,0x555255155055,0xa302adb0aa0874b0026aeb4c8f53c00205ebc8540c0425b83344003be7bc381cb9adb06c98126f33f06dbb6)]),(2626696,[(4,0x900200100000,0xd838906f0202c7bdb39263d15eb61d600cfee8f4c022f6003fba00cb2720005e337d512000464fd510dbe6),(4,0x910210110010,0x1191840d7d107401ce47ac0ec819853f6ddb6c092b75e4848000261617c1ccab906c0077f2bd5fa01f5a61ecd200293b79a),(4,0x920220120020,0x36d8db6e94000d9bb9a04d4f02b8c0fe13601a574330c6e10edbeaf40366f60004ed2f47b003c757422),(4,0x880280180080,0x1b00045c3d9286007d2fb27cc095ad08d80002eaf07307cd8032dd40863da36484cdf6043070d421e600146f43e),(4,0x901201101001,0xdb405da54718e0014ee73a157740011fbed8ca82700281e358920f002f09f629b84c597590c1506dba),(4,0x911211111011,0x4cc0243eee60c6008bffa8233605508b9e08fbfe0080fcf14d404f66fe4006066064335300093cf646c813b7f539026),(4,0x921221121021,0x1615b8bee70470f6c902c33e000b96f4290012071a460249f76b6c011695ec14c11f1b000581e60a68002d4792),(4,0x881281181081,0x11804e4fb266db64c503005b52fc12bf21d26c019d6fc56c00849f35b6a9007e55a02),(4,0x902202102002,0x8ff306015f57600c30076db1e2fcd8c3b8b0800db7ac43633bda57488f5cdb6dbc4c0e92ec3a),(4,0x912212112012,0x36006077ba6c0d66ec0003e4e8597bd7db2613af80060df290086bb5ec09e3c0207cc00063da5263bffcf9460027bf8a),(4,0x922222122022,0xa0c20ac862edb74cf792cf8001b56f32c04a02b404db05a9f7a09b6e9b01a45c0009ffb536dea),(4,0x882282182082,0x1331ccce8c136dab302caf68cdb7a9b6d1b0c047464cc267ec1bd346c404f5a),(4,0x707207107007,0x4c03d0c1e040201de0021869e0fa7430507bfcc682c74be4111044d0030443d8db77841039473f32584cabf4a),(4,0x717217117017,0x30a1460c14d27000578e8264c00a5fda984aedede29b568d801c361f54c0587b8000a39c2460893fb64e),(4,0x727227127027,0xdefd800266f8590000e6be6b0cb5a0001f4be66158ff50f4d0d899c002f9d88020e4218440c93a8403fd812),(4,0x777277177077,0x6db6e50afbc86c90ffff206050895397a05086db2523b21b148c011a7b230219f7472)]),(2397320,[(4,0x900200100000,0x284446a8334e36000c61e2e300300f8881d80f8007219f69841c2f5233c780295e8c9b015f9ba5a44812),(4,0x910210110010,0x80d5be001b67473c80107dc0014ebc8115002838e8043c5f6c136c0a8cff8c46000a71f6ddcc4485c004bef600c079fe003f17f66),(4,0x920220120020,0x36d8010ba9ec6c24dcf45b9b6c0013cebe0b20597fcd604430e3415006f6cef064db76955cc008c8278a),(4,0x880280180080,0x4c05d5377e283000023ff7430022f7d296c1a238011a7d00cc3e9f6d92db72a6d0ee91dd1a2a0dc2),(4,0x901201101001,0x36dbc36da24000cf7fa23001d5f9a6db60605dcf000641b028b8fe40001f2c3d946d82),(4,0x911211111011,0xd80045dbd110dea21b001500fd4830000351fc5301517a318044df0000c9bed901cfbb9480146ded6),(4,0x921221121021,0x902d19721b710c070758000acfda9b000bbc9e66026db281ea1fb580224e600006b3f8bca00004b7bc5989cfc00b5b47e18368e),(4,0x881281181081,0x10db64edb6cd10000dbfc0c130737c9b1c1d1c8128ec002db1bcd95bfec31141b16),(4,0x902202102002,0xc431fc833268c4362c2e3c0007a3d096033ef434471aba0843004056f14c153d1801318744110a),(4,0x912212112012,0x1b7c63358e809817d11c6b0c42f493cea87021bdbbf40a40007acf866010fde00015cff82fefb0213b0ec4a),(4,0x922222122022,0xd3c760d4e78001047a1140263e00146e435721b600004c1fec8041ee000b93a3a806d3ec9304853db311b2),(4,0x882282182082,0x136000e1f78a60db05dec7360d844fa3a1088aa1bf2b360375da08eb43006f46500a604cde000511ee4b1c203ed8f3e96),(4,0x707207107007,0x6c00032df83600986e84db6e9a836c520a15dc003eb9b029b2bbc2d8f430600023aff5c5aa6011c5b0ce),(4,0x717217117017,0x80e4f6800003f5e26c1c975a6336011d6e91656c36c51400041cfc821b6cd4e0a2ec7605a0088bdb76),(4,0x727227127027,0x4d8014a7307b207f11aa49f85e6dba10d1b20a275f2b880181bd056c01675eed2015cb98265398306),(4,0x777277177077,0x6611b003bf3cd236db75b6c0c755e74c00da0c002fd3a39742fb6b1a80264195701ba01acb07a32)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
abbrev c10g10 : List ExplicitEntry := [(2368648,[(4,0x900200100000,0x133b0c814cdb9f85c86c0150ed874c460ec00263c876306cdce837aa35003600d49f60c46c19809cef62e),(4,0x910210110010,0x200ec439db601d1f62d15f7a3d1088fecc3c6cf40747068ddb040f98a06db01c10d182),(4,0x920220120020,0x280006b57d94331c71c01159a36e6d8155ee688f1a64d1b00044e7d98d4938008a46c739b6002484be2d3001197dd2),(4,0x880280180080,0x3600805a12c1b0078c9fc78c362650f4db260d8f9d6c00d77a0914bdcda09b6e00048be6e),(4,0x901201101001,0x4c1f32cc2c6038da74a982c0f506edb602063dfa443002c0f9d9d23a0029cfff8b6002bafece80dfa),(4,0x911211111011,0x18509fcd1cd8019374022000866fc0400bbbca044a1b03f0a06a181d5f378e6dbf12ef61ba),(4,0x921221121021,0x2620ca2d2cd80035e792a07075d0cdfb00f4cf3bcc00332c000270f8301cadf78cdb43e4bce1c20136db26),(4,0x881281181081,0x506c53399b129b6698d79e00647a104000bcafc4460002d5f87b0025eea6603084e86c9212177da02),(4,0x902202102002,0x9805d0be8e4d8a60f6bdb211000b65edda605a7edc8c0117fd9e4c8c006d5f236804ba5f446),(4,0x912212112012,0xc49e00f7f8402b416e45c0013b3405047f7e5004d35580314fd874d800ce3e22312241975332db6f800768fc081738a3fdaa),(4,0x922222122022,0x3600bead7bb0207c8c36020315f00b975dfc6b0503b4aef3040b4804c1e0746185fac081fa007c9c802),(4,0x882282182082,0x6c003008f81337d815b0dec480f80e6ae9064e9b44a05bab9cd158374801306faa),(4,0x707207107007,0x262ac0378db04b1bc530004c1d4f31a02bdf2d80c207ef8537646c00a17a093007a69e046db0eb6b3f406),(4,0x717217117017,0x9a2803233ea008fc0b00764768089b5049b6da1366d302a014e7953002cc33e1e),(4,0x727227127027,0x480dc9b6109d2600024533087f36c222fa7b057c800499700010b75336c0706b45071fc8000649ec1241d2cc3a6),(4,0x777277177077,0x6d80201f88d8c159804fa3db6e30c74477f6add86a882179bb306e6f629a18cc41a336dba)]),(2638984,[(4,0x400200100000,0xacb80137ba11b2421b6410a931853fdbe6600adffe69b6898dfe336c3209cf3a),(4,0x410210110010,0x609b19e864cdb6c9f0858c01e6361440159740a617a374317cf01a005b46e9b6f4986cdc70001067402),(4,0x420220120020,0x304a9cc12979e90a04bce88da702183cef001807ea9b0070acf6e65034a0088b6d04cdb73cda2),(4,0x440240140040,0x434029201c660e98e0059039d36c0007c37c2d8004ffec9323076ade76081b502acc2f84802ee7b46),(4,0x401201101001,0x360a4a841f0806dbf000199afd790b68fdc2a2f61da10db2d800192bf9186d0d80dfc7bf6),(4,0x411211111011,0x6a180655e40262742cc183040d9143f498001ae3fc6db6db464836c0d800369f76e),(4,0x421221121021,0x14316334fc48803653e000256bd1480f0be6c5634680041a8f8660183761a1d1f001b25b149b0066b1fe5a52dcaf6c0a),(4,0x441241141041,0xe0d8030e17b2d9019a86d8500df4cf74f31914e7ca1a8344e6f00743e68b0df2),(4,0x402202102002,0x1b6dbe12070017d3db3373564373603d1b47f9b6db6221374f0925c000258f310dd2),(4,0x412212112012,0x4ebc03965c0004d5d0a163f0016037d8a61b247e2e0003bbe8210c001b17c1302c0e8a28314d8054ecfa30605f0002943f5e),(4,0x422222122022,0x6d36aef1f54180035ce74401eb3001083a0c2091600142de439c81851f000196f9343648804b32f20a6c011a0792),(4,0x442242142042,0x3077a30016f7d8126bbedb60cdb3368227857f40c9023caf7b35b54901a07b30079ca),(4,0x404204104004,0xdb038249cddb0d80200df266d1e8c39012b8b4004ae7d9a627d7800653fab600119afc4db6e0db46),(4,0x414214114014,0x20301a12ac2051830f6a14d3934022038016fea026c0044fe4936037e9d8440ba7b00092fccc4360006d5f2182318706000a4ff6a),(4,0x424224124024,0x600f1b608de14194f38730e35804f1e176c2adda81a6c826d21c94376a11e5da2a),(4,0x444244144044,0x61f476433728000a97fa336dd0c00dc7700010974636d8073bb04012011a78069e27c93c377030001bdf0941ba)]),(2409608,[(4,0x400200100000,0x19606dd3b0c0291b9026680749e6c4180b90f24034c4edf7daa8052bb00150bd0cc0ebaf682001e1bc0068d77e2),(4,0x410210110010,0x42686d9a087eb4c1684f1960d8291346a04c24064e58127bbd926d84246fb4a220134adec12),(4,0x420220120020,0x6053574404350d4361867ff3848062e9fb2765af6d3d2813cf8c00230f5336c0b5f0b424c0041e79a),(4,0x440240140040,0xf203004e3e8040078afb166243dc0b6d5c500006c2fe6c302e00a858408910001ab9eeb6c012907ca),(4,0x401201101001,0x10180edde227ff307e9cc46e719e7360bdbb941c8e1f700009ffdc46d94ff8790d6433ff3c086db2),(4,0x411211111011,0x1b6c8191e60ccdbd64010ad7403a06b7b001105a39b34c0868a9b64e40b3b76182),(4,0x421221121021,0x367d5438001c99a08d96601733a1a10d8de48f75200d3dd00a600032d1eacc357e2a1da0000935fa6db6ce),(4,0x441241141041,0x1b6dc400a0f720c9b03329fa3b6238be72f36d140c47d800595e6886000c023f9b602413cf92),(4,0x402202102002,0x980127bf22052bb4609b001c0cf926d930ab5840c0010ffe9b06d451a126db7e201ac9ec396),(4,0x412212112012,0x3c6e0014c3dc4633e7f464c041f98000ccb88c005dcf6c99b20cdccdf8db6c01305fc59180cb3fb7a6c3b9e2742a),(4,0x422222122022,0x1836e4db13b35ae748133721b20aaf9b6cf08704980ed09054279eadb62b6000806f82),(4,0x442242142042,0x6d800f941f42ca720124f3f7022842c6a0e8d821e1680cb8d8145ec5b6dba66486d90dbe360047d7a2),(4,0x404204104004,0xc0fb16c6b3efce9b001409ff0c0326bcac8400024d7b2c2e10f001160f4b5b6043bcfd82432d1cf216e),(4,0x414214114014,0x34a600456f64863d60081394db00403e00020cd41d31014c860000acfecfad5e680009fffd986c012c53ea9b0089d6c02),(4,0x424224124024,0x3619733b0858300a57dd1936d960294f00049d3e6e6c089cf746cc017142d1988de1b638bd75f4f6),(4,0x444244144044,0x1808dded90800f2d6c0a60463ec0015b57b36c0692fad36000593e821b00035c7d1182409303c0a5f98a)]),(2507912,[(4,0x400200100000,0x46db436006605f9b2059bee82736f12323600fcce824d8021060003f5b04283d6),(4,0x410210110010,0x5036ec86c9360913fb9d39015a373e180a9b00f38c0009d7d024437af2420ab5a8698427e021991ff2),(4,0x420220120020,0x182742f628503d310e4db6e984200d1d8e636c81a2934580dc06d073e),(4,0x440240140040,0xd80664dca4ffe01de69e8acb9066d82ce0bdbbcd823a300113e966d40aa2d439d1862e8cd9b66),(4,0x401201101001,0x1b6c0acc7e94d3c638fe41991a80002123d9cc4f8361c241d01bdcbc75240bf80070da7cb61b76),(4,0x411211111011,0x66fbfa36224ee800b14b7b3980b52779b3dfbf0019936c4aa1b005847dcd808e9840d928099ad92069b6426),(4,0x421221121021,0x86afbd6002b3da2180a4c3dd240081f618b6c0132dedc338b90c4da01240930050ff6cdb050dcda3a),(4,0x441241141041,0x468b98fc37676069b6dd350db67360c839b10b606e7fa3de6d0c650c00400ec5a21861dd698e),(4,0x402202102002,0x469a00ccd198408fd4c0191f7ff146c1720434473641711a3e48d9a605402c000517b16306daa),(4,0x412212112012,0x401b0f42263d68098234c201310107dec191e7ec03105de0236cb13aaf001d81f7c906d8770d5c85a),(4,0x422222122022,0x11b000345fe8d902a6db91142ec05c306f803f738f76db4bfe2e0001b1742a601f7ba6ad80173f472),(4,0x442242142042,0x1a0d801e1ba14843f90023e273fa91cd648046d88849fa0936da26d13609db774736d83e),(4,0x404204104004,0x665f459859f1c002556c0390385660006cdb0c6c120a2fa09360324743d36db47321891fa27d819b6002836f92),(4,0x414214114014,0x21b6cf425a30e10326c05118aff055dc002117f06236000892fa1b60a86003714fd3435750ba2a),(4,0x424224124024,0x2000532fa1827ae4374db500e0a8990e97601eb56ec6b3603182c0011a9e23782f4fcd112000ab3f74d804d363fde),(4,0x444244144044,0x27a45efc8395436c08f7f6d0a5f860d5a3374f61ab0db04d80665d0e252f400178e7ba)]),(2623112,[(4,0x300200100000,0x360a5f7fc86180009ffdd0809e6107b95b71fc1cf89ef5b5098ad805098faac164e00b034973600231779a),(4,0x310210110010,0xdd81dbcf8d8458210fb080936010476818c1349b10b6c002dfef7591924005fb5f0360594d8001a05a1a),(4,0x320220120020,0x5d17c00a6a0fd501a03003c5d81630045ee736c13600e7969c6c00109f82801fe9e802318683ec0a),(4,0x330230130030,0xfc6d0325b6280d092b803f1a8354c00ba9fc536c7e23b0690000c26f44cc0afd94e8b36db2),(4,0x301201101001,0x6c61630c669be2ec44015de8d16204779053a207aca3a1cd808634eb4db6f16db01ec43a1a),(4,0x311211111011,0x272686ebc1a5b086f52659ce1959bc009f580013ff5198c48f44f83c020057a2),(4,0x321221121021,0x11be361edfd8004cbed35f6d818199a332374db05b64148d921837801d5e5002),(4,0x331231131031,0x1b6da9b005813407086f040196b0013eb5064c45be006a1d22180185f6049b0017239e48860056b578a),(4,0x302202102002,0xc1fae00887acdb019d1c00199ae9480595ec56d823a0da4069191f60001633e2e4c07766f33d436000b6779280e34da22),(4,0x312212112012,0x181fa5800481b1ecc32b2580006addcf6db3407538c0003edd018c1b6044151007b18be92901f2),(4,0x322222122022,0x606cdb0012a1d864d8000222f0613af0003b2de6cffbd049839bd1b6242ca83a19a62772b9c8d8038bfb06),(4,0x332232132032,0x60465dcc400bf4f689874afd419900076f1f6e9b03a97b4d094f139ba6283fe001e9bd4982),(4,0x303203103003,0x500678f0004e2fe53d5b00ed9e64e60a1db605641fbf37480ce4fd81886c9b78b6dba6),(4,0x313213113013,0x8dc824e1aafa32b014c3c4ac00b1ab624db58a60124de8a4d9a1863941e8a0099af80024bfa39cc078c9f7ae),(4,0x323223123023,0x640d1fd38cdb00178dedd36db608602b2adf164c000af3e4b03a7f00011a7a27415c7c9b1a6180541742),(4,0x333233133033,0xdb56d98ab968e8a5cb426db24436487ed80595a80b1834a297804bcbc00018afda)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g10ok : ∀ e ∈ c10g10, c10valid e = true := c10good c10g10
abbrev c10g11 : List ExplicitEntry := [(2393736,[(4,0x300200100000,0x28b39b3072cea536002000fb1b0106ea0d13627c91969e23043245ed48167ec3120058de826),(4,0x310210110010,0x1b002961f0621e7400030a9eae441d003b4bc800d92457bd405040db6d89b600132df4c8902801ffce44822),(4,0x320220120020,0x1857cf00184dcaeca7d360000266fe71180686f000157761aa003cdbf34506c8c36dcb96d0ca06ed6d805b01a0a),(4,0x330230130030,0x118009ec7d110d8337603b404c8c157fd7f3411b4f000d02d204536f0db72c8001019f3118086b37d2),(4,0x301201101001,0x12ef999b60002aef24db606db45980779e2d801bfb0001be79dc4fd90c003f6df908402ec211a02),(4,0x311211111011,0x10cda321b68d0d8001a87e8b66efe600125f4836dba6605522f449b6009003cd981313f00002fdf4720098321fbe),(4,0x321221121021,0x260ff5f000920e8a4402608ba292600c937e08955d49a62b6da03ba5ce74d8048f23e443018dbd82),(4,0x331231131031,0x36b3326003b13a3d6d85b9372c014db786207b219388502679a014db5a029b620de338d36dca),(4,0x302202102002,0x36dd28da1df363a026d80012f7fa9044579037af128fce8803e6ec319902e5d9f4162300010278a),(4,0x312212112012,0x4007973c809125d1f350c034ff60001bcb9cdb78fcc245700350e626c002e13fd23705000673fea),(4,0x322222122022,0x62030e68b629b47e5723299000058f791b6fdc98a0266cd33d8dc2f0dcee76cc080f98a),(4,0x332232132032,0x241b44d80241716889d00d2d7c0005c9a61b0103feed500306f34094c066c8708114091e7800062ff636d9a),(4,0x303203103003,0x68ccdeed04506c9985177462d36002fcaf44a82c86a38c5a3609b6c6d5a),(4,0x313213113013,0xdb000e687b2a0dcb3008bf8001fae8352009200018c1e8561580827f9da205e01d41d443d03076),(4,0x323223123023,0x360644cfd312afb21a21c99b0c9913df00188360124003be76fa1b601459df4a6491d758075074a),(4,0x333233133033,0xb06434a1661021a529733d60c07dbada0a3600729720cc4007243f8207c86001517dda612c78074f2df574080e)]),(2365064,[(4,0x300200100000,0x5060010017c44b5ec0001b2bfd26d965c4de17a836e19b6da21207000ba77aaa1b00e6d5af2708826006a3c8e),(4,0x310210110010,0xe0013df46446c18687e649db740012b9e2e27c5c00d7e0faa86d19b69904b08000117678ac90396),(4,0x320220120020,0x46e80231066a0222a0c0214fac1ca600e2ac000581ee585f65e0007b068a8d0798004b43ea403e238005236a02e6c009c3a40d4c002f3f62),(4,0x330230130030,0x114b780006a3f264162cc60009d7e8a98250fb0025ac9ea9865c49e9c87345789f002fe4f90400128e7b14a00343f471b0128ec1a),(4,0x301201101001,0x3076cf800620f68e86c111b43618c18f21da6c01c0a7f9e2921a2a4008d5f68b6c0c1c1f9de),(4,0x311211111011,0x1b601826ff8ce0f5a0ed111000109fd29b56081b0006a67d4d9690de608ed5807cdd0db662c12fe),(4,0x321221121021,0x3007eb62590022187f94db6c16d866ab8fd49b017d5f20e2a939d88d831a06e50032006dff52),(4,0x331231131031,0xa004a4f901580ce7e8d610c2678bb828804ace612e609f93ec0499a63cd5e8d36d8a),(4,0x302202102002,0x120145de8a186d80002abf3441f3ed8941b6cd36c002033e810c013ae96e58a980457b4c5b008734792),(4,0x312212112012,0x23236dfa9b6ccdb7498a121f9b219113f20001faf8a4602f05e3cc8db2),(4,0x322222122022,0x800bc83e6d86009f8fc22080ce64c0013df85af5dd1929800d9df35b6d9b10a346dd9b232),(4,0x332232132032,0x801f4f4871390004190f25402074834167e31a82b3183c362019a454ea7b05d1e03c2b7f24d8013a478a),(4,0x303203103003,0x6058ad1c9b6624180a2c2e92b40322f4d854a199b62a1fdd09000663f050c17ade002225c2026),(4,0x313213113013,0x30da14db66e19139d25d1d0005403c59b60de4b6d02184675fcec87088c86db1bb0cec4a),(4,0x323223123023,0x18550db4610dbc7b01639800190746a460081ef6f8c7269d876983e63ee998a7e00f4b7396),(4,0x333233133033,0x10db64db39205b404a85e6a9b264174d38001926c3141b437bb9ba2a550750706c138a67dca)]),(2463368,[(4,0x300200100000,0xd8189af9fae42560c0035dc0002aef27b6c00201ff873025edf78bfbec00689f72980255fb8c0419a3db2),(4,0x310210110010,0x32188643644c02adcafe5e219e74cc0024fba29b64f310d82cc32493cb400095fe0cd8a),(4,0x320220120020,0x1b002d9f74506db1536e0a180cd18fd26cc7e21380401ffb0006dfb149326c0610b476),(4,0x330230130030,0x30121b6c3936e1982bf3ec00918f508cdb0005513c040a69f80b5b2fee936dc4c06a67f5a),(4,0x301201101001,0x8c5ffb87338ccb4002630f44db6f54d920a06d5a3d68002b9f83e4da18a37fbd6),(4,0x311211111011,0x141dac03febaa0126d800b2be49801bbfce94007eb9bf09b005c0a9fa7a402a7c790d2800fef800164f82),(4,0x321221121021,0x20083cf0000953f15000713840ca00d79ec000181fa08c003779fea9b52e4ea001334ea7e2000103f83600801a7851ec1a),(4,0x331231131031,0x36039adf4708d50a0000fa7e6b6c0727ed5360258da10c3000366bfef4c9324c009207a56d4f831a80a),(4,0x302202102002,0x8fbe8dc8c85246435446000ff6bdd675d1434db6e46068e15ec936ddb600f98f52),(4,0x312212112012,0x35cd1ea8db0a47516e1a9b3061aef767b4c077d7239b6000c317c9f2345b460221800a279c46db7ce),(4,0x322222122022,0x50ad9e79c2812ac600475b4652666c1e239a8622e4d001956000c2385b600461ff4db64b6c080750f36),(4,0x332232132032,0x183cff600025afc88d13011e6fa69b61c2d1f21c8fef46421b74b6e846d80003c1fb3e),(4,0x303203103003,0x419d8010f1ba50883c000212f549b771601309f06001b179012681e954f90f689b7947982d82015788d80d527dca),(4,0x313213113013,0x130de745c83918410a661291638094da08decc031ce000428d0113c08121e9b50046da2),(4,0x323223123023,0x25031383001cb7d0407a1f00105f3f94d82033626181610032400607f3fb289a302eba012301742ec23db58c04d0000155faa),(4,0x333233133033,0x200491fbe6c2aef6e118302e67b6aa6dd2906d84887300010432831b048b80234e566c008287e1aa6)]),(2664072,[(4,0x300200100000,0x6d89691027c9b6dbc788008aeff8517edb94da1148bf2261f328240e5b3d42d305cbe0243bd9a),(4,0x310210110010,0x28600bcafc9900888bdb0736c000604fb905af7b0084403f89432452eb9b0360715dc83263631ac0d94006268782),(4,0x320220120020,0x8c1b697111b54460fb64cc0d700397723cc0bc3800b47a82b30003e03dca6db64600cb7db76),(4,0x330230130030,0x4c0d8004f1f240293f649430062dec2cc042ded1341b1236001067e3941b7e46103ed7416),(4,0x301201101001,0xdb6dd986c08ea2e501a6008486f6e2d9f415b4cb6014a3d01a6009624f236d82),(4,0x311211111011,0x19415623f79d242354d829b63607793f6290826386bd410980c66974a),(4,0x321221121021,0x427bedc1eafd8001c4e9ecda5abfa3976a0ccebec00042dd168400cbb7298087c7b466d800815f821806c0fdc2),(4,0x331231131031,0x28868dd9807eb3605843601e8827f26db0011f59e4f4c11fb3b605699a6c200d1d07d02a9c2),(4,0x302202102002,0x2003f1cfe28028dfa126db6050c001fdf479847468f861b9428f6012f6c5060dc2),(4,0x312212112012,0x13000238bf52028636000d3fce8c3e1cb5e0018497c1236e16c4dd11b402d3010bd4f93d836d9a),(4,0x322222122022,0x36405174f9880094fd00f204c86e1cb72e60002cff24a80234b800d2eff84d47c0b0dfc00029d7d2d84acf1b36db36),(4,0x332232132032,0x400fce7deb26db40040fb78a622ae000a7fe26cc0eb288b41660e734df606db30166a0884146c00036ffc483380c83dca),(4,0x303203103003,0xd802409f93680dc4868c94c056674820c7ac016672b2300e35800212e6e6c099fadfacc37661812063d92),(4,0x313213113013,0x1b00dfbdf260c1603b06810364b0497d7206a41b0014867e114016007d834c240f39eb60833a80a),(4,0x323223123023,0xc5293801c05d196db37984463001936c191c0c53ad6502ac1116c0984c0b9aa4c6b2cfda326405387001af35086),(4,0x333233133033,0x404aac0106ec188d9ab06c5467ebd46d65fcc8629b6d80debe40055505fa3360edf93fdb36d800d8cff1e)]),(2434696,[(4,0x300200100000,0x1035f21b72363a80059f2fcbcd80049deaa140564003eeba0dd01230d784049c1b6c48110f316),(4,0x310210110010,0x9839b0e841000221be09403a6e00a1790f61067a1926a19a6c82e0b6c000ab5a1268411d1aac80cf32f4d6),(4,0x320220120020,0x18c321a080303f6d1183009b88e8810dea30da3c61afa1b298a4bdc001f3f4304e632af187a6be),(4,0x330230130030,0x4d80022ffbe7e8db80bcf99a186347cb6cde602d5d01663520932f000ca790120155e3a1a),(4,0x301201101001,0x625b2c002fdd4045fd60103f4031f4f8015777f9b40039e5840a8dd132198f9b4600bcbefd943d541980ee44e86),(4,0x311211111011,0xd802a0749b60113fdcb5000cab8930144d47c1e6c45d2dc8b6000709fe980842e802002f73d8a),(4,0x321221121021,0x36c0003d97c1db385e5f5aa05dc7c8a319d807481140b2b9b010c2573800953083d4db7a984c3109d350c6),(4,0x331231131031,0x1b21849fe1742ba000abde8c46db64604c5cf689b000b5be562060007bc97ea6c0176f000172ec72),(4,0x302202102002,0x286001d37d4c0bceb0001e37431405b69f18c1b6aa6c13789a825b0066eb792),(4,0x312212112012,0x500ac679da46dd360306863a7b4376980679edc8c1ebac00793f3853007d0f916184f79fa),(4,0x322222122022,0xe114eee000287f6b2800bb0f7d51da790d8a63cf7fccd91988363f01ec864900269bec92180644c0014a6c4a),(4,0x332232132032,0xcae45d0000be5f4301a2721d25109ac4db6afca000125fc9cdb622ed8d8e50d402),(4,0x303203103003,0x1b606cfa5e8b3202f5c98000b7fa3d340d8124516a1098bad8f0002a06606e30003313dfaa0fe07d3cf9e326fedb1b0208a47d2e),(4,0x313213113013,0x6d9186b83414d8a6d8edeef01b6000617f662387acc1527de26d93c58c1a12),(4,0x323223123023,0x190ad7ced46db709b0085da2a430dbe6ec4c10843b86182aaaf2b26000c6cfc36db149f60f472),(4,0x333233133033,0x4c1aaf8e5058c6ef800227f831a0000577e010db26db36c13315dfca460055367f04121e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g11ok : ∀ e ∈ c10g11, c10valid e = true := c10good c10g11
abbrev c10g12 : List ExplicitEntry := [(2533000,[]),(2635400,[(4,0x300200100000,0x1b003ef4f2647acc15fe9a6a000f143dd36c17b4dd3146c00ce5cef30285f28048d3e18b9fa),(4,0x310210110010,0x1120001079e898005c3fb1443623d0a7b1b62105ddb7f4a6c002ee7b98091dedca28364560d7e81720db76),(4,0x320220120020,0x402a44a9f84d8073987926d80048a7f986de280fd784db7536c05e1d0c8d82),(4,0x330230130030,0x18206f510006517ba6d801b17ffd466941e80e26bf619ec0dab800a37444c8ab38008ff63930033a3e4e),(4,0x301201101001,0x3405c0b3c828c334d0523800a97b046db35a875d0530262e7b5400887dca23001a61dfcb2376),(4,0x311211111011,0x18033d87c18bef5c002f3ec226cd38d79095b1aceee850f8930027668edb6e930cec346002932e80d6933d0d82),(4,0x321221121021,0x4d805c272064d24760a98bfbe80c510d0003fbfe0c18000d13e286f5f382d3d1b14d800e8bd56c081fdea),(4,0x331231131031,0x860004cfe034c1c017c39d26d8000a13e06d800b5bbec91b000303bc0d806ad80052fb1498f36380d8037f7ba6),(4,0x302202102002,0x4dbe23002db3f09b6e4306001ae7badb7ab76003b9ada7b30341f0462131e24db2),(4,0x312212112012,0xc75fb00428f7180ff373a17a5f40d926daa4001667f1560740ee84cc36d8a000488fe2),(4,0x322222122022,0x16008d3db05b68e8358001967a3d9c40a2790807ebd8003abf8440007adf6e6d9b36c081c5fcab6c0055147ebe),(4,0x332232132032,0x2301ac0d2c8005b87b290603b13858d2bd000e7f1e6cdb3310e93604739c0006e9d08c40163d82),(4,0x303203103003,0x46cc913736610000eb7f49b01733a40ca6db7a4cda02236690d054233000506f42),(4,0x313213113013,0x2053ac20706c026667c5920dab622f1d111b16800445ed89b60003607ca234024c31743b6c02261ffc2),(4,0x323223123023,0x83876007eb6384007aee501a54cd1ea4380f2a36c1b36db6580846fe4113461d5e80b0977cd8a),(4,0x333233133033,0x3c953cf60ea87600c5becec3d880e18f444a06e9140c0007f7c5602ffce4354c0b65c801c59955d826)]),(2406024,[(4,0x300200100000,0xc0641ed28124af43a60409a36646db44461d6738e8e6d80001a17ebc801a62bfd3669d2ed182),(4,0x310210110010,0xc8f8506dbc4db60cc197608d92eb6c3d4468c958cd3ee580234d8366c013dfa6143561c639de),(4,0x320220120020,0x79fa3540571b000b9ba223f5a00016578888088c668cb46936a0c0401227b900666199b00886fbd6),(4,0x330230130030,0x2892b1701e069eb36dca07edac029b016a8e000302ea16f6ce5a0f00043af6153062be000d3decb0641a52),(4,0x301201101001,0x4141960c0151defba232540073cba190015d379b2a8f607c3be866c007f4fc9b6ae),(4,0x311211111011,0x6db17460020a3d8330146cc000d47a096c006d0ff4cc02069c44dd9b6004f4ff150600ca8c0006cda22),(4,0x321221121021,0x30641dd00cc215628bd82477cf982b8591e00137af14db5101cb7d00a6db830c3f21b2),(4,0x331231131031,0x36dd1b54ca72ba00142127a2c0dfd80047fa7b3601b14bf220c25d36e4661b2),(4,0x302202102002,0x30c061f7df9b6166b6fa35945e084b001fdc86a9b6d526e10527fdaa6db7014a7807f23d9a),(4,0x312212112012,0x72e8316101280b9b8c000ec35004c06f7ed0db0012467ab519721872b6e86c79c1ff44445e10051cc742),(4,0x322222122022,0x6bba36a6187a3b4d01f9b60005fcff05dce500935d70061cb905502e9db12a60201fe408b0075000036af83e),(4,0x332232132032,0xc180538ea1060abbc127d567dbcdb033dba05002a5ed0726daa36dd260fc8da068b06a7c017379036),(4,0x303203103003,0x30125760824168000506f8240ae4700120db026daa6dc91b0734000b674e4c0b27f472),(4,0x313213113013,0x36c000bddfc80f893000577b9054db6d13c0339a7ad3dda4da808917a0804f487a62ac04dc89c6297f21b43493426),(4,0x323223123023,0x1a74a69763914ff61ca604b8e9edd36c5ab1bec6a0c180beff790f66db026942d35971bec0a),(4,0x333233133033,0x2860172bc000745a607ebcc9a41b64366711ca7a3d6db961ae3c031b39ba48d88c1b76e)]),(2377352,[]),(2475656,[])]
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
    (hrange : 1003010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2213210) : p ∈ ([] : List Nat) := by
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
      have hb₁ : 1003010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 2213210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1003010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 2213210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1003010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 2213210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1003010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 2213210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1003010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 2213210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1003010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 2213210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1003010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2213210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1003010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2213210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1003010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2213210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1003010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2213210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H2_R1_H3_R1.H2 := CryptPrime.PacketNew.excluded
