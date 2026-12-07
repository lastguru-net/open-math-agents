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
def c1pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (2213210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4542200))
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
    (hrange : 2213210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 4542200) : p ∈ ([] : List Nat) := by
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
def c2pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (2213210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4542200))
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
    (hrange : 2213210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 4542200) : p ∈ ([] : List Nat) := by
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
def c3pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (2213210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4542200))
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
    (hrange : 2213210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 4542200) : p ∈ ([] : List Nat) := by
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
def c4pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (2213210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4542200))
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
    (hrange : 2213210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 4542200) : p ∈ ([] : List Nat) := by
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
def c5pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (2213210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4542200))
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
    (hrange : 2213210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 4542200) : p ∈ ([] : List Nat) := by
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
def c6pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (2213210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4542200))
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
    (hrange : 2213210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 4542200) : p ∈ ([] : List Nat) := by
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
def c7pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (2213210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4542200))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(3162112,[]),(3048960,[(1,0x0,0x9b018f5e84d92)]),(3061248,[(1,0x0,0xa81d83181447e2)]),(3163648,[(1,0x0,0x82d1dee0db36)]),(3261952,[(1,0x0,0x6cc4b6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(3032576,[(1,0x0,0x9e78c53a08503ed82)]),(2695296,[]),(2793600,[(1,0x0,0x8dd100947f56)]),(3293312,[(1,0x0,0x4ffc46e9f9aa)]),(2786432,[(1,0x0,0x3600aa3c4d02)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(3228800,[(1,0x0,0x20ad8a)]),(2770048,[(1,0x0,0x3681600560fda)]),(2885248,[(1,0x0,0x6db181f5cf16)]),(2983552,[(1,0x0,0x9a2c0441d83286)]),(2696832,[(1,0x0,0x30df10a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(2795136,[(1,0x0,0x23606d9a)]),(2897536,[(1,0x0,0x131f9b320dc2)]),(2995840,[(1,0x0,0x3cc7018135742)]),(2967168,[(1,0x0,0xc15cde0232)]),(2737792,[(1,0x0,0x1b68661ba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(3294848,[(1,0x0,0x506ee133ec1a)]),(3065472,[]),(3325960,[(1,0x0,0x8c4a0c52f5a)]),(3195400,[(1,0x0,0xa062a04a)]),(3293704,[(1,0x0,0x6c444f980a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(2917896,[(1,0x0,0x6c5500470fc2)]),(2889224,[(1,0x0,0x103587e4009ea)]),(2987528,[(1,0x0,0x614dba)]),(2930184,[(1,0x0,0xd95010c723732)]),(2901512,[(1,0x0,0x1b6e0d62)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(2999816,[(1,0x0,0x11186d3f6a)]),(3194952,[(1,0x0,0x11b631862)]),(3293256,[(1,0x0,0x1db79018c1a)]),(3162696,[(1,0x0,0x48372822)]),(2885192,[(1,0x0,0x81456d39086)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(2983496,[(1,0x0,0x8c406)]),(3053128,[(1,0x0,0xb1a6a0a195bc85a)]),(2897480,[(1,0x0,0xd1152)]),(2995784,[(1,0x0,0x11420bb9a0a)]),(3196488,[(1,0x0,0x18216d048dc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(3294792,[(1,0x0,0x160020a)]),(3065416,[]),(2789512,[(1,0x0,0x9a18109792)]),(3162248,[(1,0x0,0x36260501a)]),(2703496,[(1,0x0,0x62fd08d82)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List ExplicitEntry := [(2801800,[]),(2785928,[(1,0x0,0x1810b7a8e0dba)]),(3228296,[(1,0x0,0x24084d03d8a)]),(2769544,[(1,0x0,0x3041261aa)]),(3326600,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
abbrev c7g10 : List ExplicitEntry := [(2696328,[(1,0x0,0x36df1802fef8a)]),(2794632,[(1,0x0,0x28f6c12dc2)]),(3196040,[(1,0x0,0x4ddb08bfa832)]),(3294344,[(1,0x0,0x24be1001192)]),(2950792,[(1,0x0,0x664f40221b16)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g10ok : ∀ e ∈ c7g10, c7valid e = true := c7good c7g10
abbrev c7g11 : List ExplicitEntry := [(2721416,[(1,0x0,0xdffed8db66)]),(3049096,[]),(2922120,[(1,0x0,0x22734722c7b046)]),(2692744,[(1,0x0,0x275fc8006ada0a)]),(2791048,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g11ok : ∀ e ∈ c7g11, c7valid e = true := c7good c7g11
abbrev c7g12 : List ExplicitEntry := [(2893448,[(1,0x0,0x3016572a906dfa)]),(2991752,[(1,0x0,0x1a80301a8faa)]),(2963080,[(1,0x0,0x63668c4872)]),(2733704,[(1,0x0,0x186d986c973a)]),(3061384,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g12ok : ∀ e ∈ c7g12, c7valid e = true := c7good c7g12
abbrev c7g13 : List ExplicitEntry := [(3163784,[]),(2934408,[]),(2705032,[]),(3262088,[]),(3032712,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g13ok : ∀ e ∈ c7g13, c7valid e = true := c7good c7g13
abbrev c7g14 : List ExplicitEntry := [(2803336,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g14ok : ∀ e ∈ c7g14, c7valid e = true := c7good c7g14
set_option maxRecDepth 50000 in
def c7rows : List ExplicitEntry := (((c7g0 ++ (c7g1 ++ c7g2)) ++ ((c7g3 ++ c7g4) ++ (c7g5 ++ c7g6))) ++ (((c7g7 ++ c7g8) ++ (c7g9 ++ c7g10)) ++ ((c7g11 ++ c7g12) ++ (c7g13 ++ c7g14))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 13)
    (selected : c7mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2)
    (hrange : 2213210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4542200) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=6) (cut:=7) (depth:=0)
    (prefMode:=c7pref) (by decide) c7rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c7g0ok (goodAppend c7g1ok c7g2ok)) (goodAppend (goodAppend c7g3ok c7g4ok) (goodAppend c7g5ok c7g6ok))) (goodAppend (goodAppend (goodAppend c7g7ok c7g8ok) (goodAppend c7g9ok c7g10ok)) (goodAppend (goodAppend c7g11ok c7g12ok) (goodAppend c7g13ok c7g14ok)))) hp hl selected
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
def c8pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (2213210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4542200))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(3162112,[(1,0x7,0x1a06dd268335076)]),(3048960,[(4,0x7530,0x1b6c09a02943911d2ce0a9202d1bb320031fff8740d92)]),(3061248,[(4,0x7530,0xc106700263d10c0527b1c864ff6e806db478c000c57e09b2)]),(3163648,[(4,0x7430,0xa03bb04486d1086a46ed9854996c11815503f0980935ec86001913daa)]),(3261952,[(4,0x7430,0x70645ae5059b6c108600b03c4d80865f9b983bcc862909643279142b611866a1a52)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(3032576,[(4,0x7430,0x20028af53013b3d9336df2600d87ec981683610288c11085d8487cdedea)]),(2695296,[(1,0x7,0x10d8ad02)]),(2793600,[(4,0x7520,0x19c43381602bf2f70860c1b50836dca241f813685ec3373a3a)]),(3293312,[(4,0x7420,0x502dd1d8208004e47da60f637b0c576c86c86c02943e961ba)]),(2786432,[(4,0x7520,0xa0f020452acf461b6d14966746a4125f005f3c46d9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(3228800,[(4,0x7420,0x1105283fa56913001797d94062ff9d3038c5edd1b6a9433cdb030c03877b96)]),(2770048,[(4,0x7420,0x9b64a7faf324d99001faf742ee7108a2f6d58800baefd44396)]),(2885248,[(4,0x7320,0x2182960d94cdc6875180594f066d0138428208dc2)]),(2983552,[(4,0x7320,0xd8abfb9e8b600903de221b136f50c094d7c4c42ed41ea)]),(2696832,[(4,0x7320,0x4861b048db0401871f29c74215d009800b167ba813299f610c3f60dea)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(2795136,[(4,0x5320,0x6c06a3d2a301a07a1ba0281181115e74d81c4b84146c001fef34db90b5b21aa)]),(2897536,[(4,0x7320,0x23230515c48800131fb9861a3a50c790b0023fd086c77d0df2)]),(2995840,[(4,0x7320,0x4dbe360b0cbf9a90600594f33602adbf14d804037d88cbf1a7d405a600281f34df2)]),(2967168,[(4,0x4320,0x1376ed10aacf478a6dcc38779e2886db85f3e032897ba40221df6a60dd0096c712)]),(2737792,[(4,0x4320,0x40843fa0921b7e9904fe007ace736cd91b42c1d336da2dbb6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(3294848,[(4,0x4320,0x1b7862e2d982b303b9ef9276a5010e18e81180581ff1a61459cc4c316)]),(3065472,[]),(3325960,[(4,0x5410,0x1a4045dec99b626dba183c3489b6e8248fdb46)]),(3195400,[(4,0x7410,0x40e75398010c4b2774d4189851c660c9899e6d05b6e99b6f09ba)]),(3293704,[(4,0x7410,0x301a6c1c43006aafd9374cd9ea08ba14d802a3fe13640533e2769470f02)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(2917896,[(4,0x7310,0x10d8609283004e3f65817d38936506236e1461cd8f910e5052)]),(2889224,[(4,0x7310,0x6013aff0b6ddb88454080fc69839496604b6d9304c38712c3c0af2a)]),(2987528,[(4,0x7310,0x6d80ff7b72ca0d90864c3d6f422c5e39ef12300212f6119a)]),(2930184,[(4,0x7310,0x101971791b602881fe9006c5a416000c0fc958362453f384db6a900c73b822)]),(2901512,[(4,0x4310,0xb54e6c569bcc19af3806dfc2a49e266dca9b7c8c06641eecdb16)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(2999816,[(4,0x4310,0x184b9b6ab0860f6e1300cfbf26da8a4d9420468f9b028b8f623370109732)]),(3194952,[(4,0x7410,0x1bd53e4c1d41a089c843606d91e4619abb08301d5bc7fa)]),(3293256,[(4,0x7410,0xdf9192594003533e4b681221cfa38859b008513d8a0dd2)]),(3162696,[(4,0x7410,0x1b25314c0a7219ad80ef9f0e46c02a89ecb21280432fd5b6da2)]),(2885192,[(4,0x7310,0x241b6260203fe54c398a6c5180393d0d9b96db3144300eaba19212)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(2983496,[(4,0x7310,0x2c14281da21ab0226db136c08fbefa48dfa8dc2)]),(3053128,[(4,0x5310,0x2e7d315008e8fa51864e502acb49640d149fc84ac457f422)]),(2897480,[(4,0x7310,0x36d42b2f70cdb76201983d20e66d90501130d13361136dca)]),(2995784,[(4,0x7310,0x3040eb6b0948c0234f70a78e604a9c0d800c23fdcdb6da99032)]),(3196488,[(4,0x4310,0x19b80e9224bf61e886c150d8b310601b1046d114026050ba62)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(3294792,[(4,0x4310,0x2260b5013afbd4c46d3a41915281420c8087484dbc3282a)]),(3065416,[]),(2789512,[(4,0x5210,0x6db16db9498a506c51f37798583747133b0e0ae5a81a)]),(3162248,[(4,0x4210,0x36d8adb348e982009b6c9203bb01e04f1e6dba370bb36f42)]),(2703496,[(4,0x4210,0x26ad9861ab423eb0076db0a4e52836c96d83182c06d0dd2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List ExplicitEntry := [(2801800,[]),(2785928,[(4,0x5210,0x3b6d8606609e081bc10ed8695e854025ee401f3008f9f26dda)]),(3228296,[(4,0x4210,0x301da3f47dba12807adfa1042443136d131512f492c1c2)]),(2769544,[(4,0x4210,0x14391206e18e0dd61356e81643066d82db62a001067c2)]),(3326600,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
abbrev c8g10 : List ExplicitEntry := [(2696328,[(4,0x7210,0x36dc1b7c8a0d8854cc0188f610d018bf61c42a5d3d6409e7b06d92)]),(2794632,[(4,0x5210,0x5810fb3c0294e94c2c73482376cc336c1073302fe7edcc3eaaf41a)]),(3196040,[(4,0x4210,0x9b6a6c01b17c91180c3c7204e6e1b68906743d36db26)]),(3294344,[(4,0x4210,0x26e214507b8729b64a6de26d98647edaa4c0c05aba02)]),(2950792,[(4,0x3210,0x2c0e6e9102d80d0943fa40a985c4b4250037bd824db66601833e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g10ok : ∀ e ∈ c8g10, c8valid e = true := c8good c8g10
abbrev c8g11 : List ExplicitEntry := [(2721416,[(4,0x3210,0x100204d8150c1012400e6fd4474cc80630e36801fcd421376)]),(3049096,[]),(2922120,[(4,0x3210,0x1915281646d1836ff60ca1bf4e2ae969b743a53c2036)]),(2692744,[(4,0x3210,0x30445c461a0c9843447fbc21aa990583917080536d511a2e5012)]),(2791048,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g11ok : ∀ e ∈ c8g11, c8valid e = true := c8good c8g11
abbrev c8g12 : List ExplicitEntry := [(2893448,[(4,0x3210,0x4428375b70b7afcdb450e120b9a832127ad886)]),(2991752,[(4,0x3210,0x26f0c3603f5c20342acba0c8f5236f5b60303d11f0aafd0871dd182)]),(2963080,[(4,0x3210,0x1402153fb058d362550e58773b04e6db55b6d91435b602f3e816)]),(2733704,[(4,0x3210,0x500a3dc6734256d0d9b036d9b58310e09e00281f27cc05e7d0d076d8044fa02)]),(3061384,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g12ok : ∀ e ∈ c8g12, c8valid e = true := c8good c8g12
abbrev c8g13 : List ExplicitEntry := [(3163784,[]),(2934408,[]),(2705032,[]),(3262088,[]),(3032712,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g13ok : ∀ e ∈ c8g13, c8valid e = true := c8good c8g13
abbrev c8g14 : List ExplicitEntry := [(2803336,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g14ok : ∀ e ∈ c8g14, c8valid e = true := c8good c8g14
set_option maxRecDepth 50000 in
def c8rows : List ExplicitEntry := (((c8g0 ++ (c8g1 ++ c8g2)) ++ ((c8g3 ++ c8g4) ++ (c8g5 ++ c8g6))) ++ (((c8g7 ++ c8g8) ++ (c8g9 ++ c8g10)) ++ ((c8g11 ++ c8g12) ++ (c8g13 ++ c8g14))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 15)
    (selected : c8mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2)
    (hrange : 2213210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4542200) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=7) (cut:=7) (depth:=1)
    (prefMode:=c8pref) (by decide) c8rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c8g0ok (goodAppend c8g1ok c8g2ok)) (goodAppend (goodAppend c8g3ok c8g4ok) (goodAppend c8g5ok c8g6ok))) (goodAppend (goodAppend (goodAppend c8g7ok c8g8ok) (goodAppend c8g9ok c8g10ok)) (goodAppend (goodAppend c8g11ok c8g12ok) (goodAppend c8g13ok c8g14ok)))) hp hl selected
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
def c9pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (2213210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4542200))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(3162112,[(4,0x47078480,0x2c6e8001a8f91b0165efb06c2c9fdc99108ec126988212d1eb9c02c13b0408bb9f2),(2,0x8777,0x222c74bc00300f2834218001257e136dbe36024d5ffe6)]),(3048960,[(4,0x80503000,0x1b600069efa36073f3c82a9b65b6d59b10624bdd9b6d1280342e744de2),(4,0x83533303,0x1b00ca7445b608f258f24d82590fcf4a1801a877c1100070b7911886c52006a260003fda0180f26df56),(4,0x85553505,0x4280bc7cd9c8711b000971e8a043fed9143001e2ff1301b25800392e949fde6c5410f2f62a419a),(4,0x77573707,0x231d8e0042ce84201d90dbada1c4fa326da25013b6c010bf90a58e93ba126c1520e792992)]),(3061248,[(4,0x80503000,0x1fb68da136e981286bec13eb800116fea81036c6c05fa7b96901aa4f41118ceedfa1d2),(4,0x83533303,0x363134fd40cdb04623e8db31c29500f2bfa00206dd228f6028c73e4d8a),(4,0x85553505,0x6c2e836c1a146bef19b7c20868c92c002bb7a0460717e70b61637d82a00498bd076),(4,0x77573707,0xcc357a0c02335f4e422dae3f510c9c26b7455a0c28133a11bb02aba6e7ef1c98fa0d603ea5fba)]),(3163648,[(4,0x80403000,0x1b6d9b42168001207e3906d64d419a086c040248a19b0e985da203ed981b05a7b10a31300427782),(4,0x83433303,0x1b057fe5efdf919a6d800275fe59fa1f5075a000085fe64032158001b16a1ac2b9b46c906336d3a5a),(4,0x84443404,0x200a2fdb186026327ba6c01067b2230002387d2218005eef6c985df15d42524c52002a73e0e),(4,0x77473707,0x1d5e8004aabfa4c00f377e08c008dd2f34c02fab00025ef443cfd1a2c021e3497a6fd6db2)]),(3261952,[(4,0x80403000,0xc4a81a318c0000d13f0cc6bfe9e236c5c4726dba481cb2fb86c1fdfd9a),(4,0x83433303,0x81d1ae0022ad40cc20477a0d3241b22006afea6d070b6f93605eb3d1498a),(4,0x84443404,0x4db1580c41a36e991e8837de56f34aeef4646592dc00d6af7094d908c0ef4da02),(4,0x77473707,0x19b1e051ae791a02d36001d1be891da410ed98402b0f2260058134f7980da29e220c52)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(3032576,[(4,0x80403000,0x36cc8602770fe107f804c1df066da2721e35054db14a0db410dcb9b638a4ae5058839d19a),(4,0x83433303,0xc0041be8200216f000c5b7826c19777cc09bd4fa045513c8319b006fded52183e6410daa),(4,0x84443404,0x8c056d6104181aed1f74c0fd9cde88e1b6c0ba7b000285d4094017f5a526c092d690a370e),(4,0x77473707,0x2236cb0016826db9afb21fa200640afdd414a989f04db78a3600142fa2601069edda00fc107fa)]),(2695296,[(4,0x27078280,0x6db943d66c051b7a209ba4b000e72778a1cd9e6ca6e0d800118fd2),(2,0x8777,0x1364d5f600179f30d6c184bc0009efe0a42e71cb9a2c84e)]),(2793600,[(4,0x80502000,0x1b67396609bb7c49009bddee4609f053fab2808af8e7c17139934c1288f21b003207782),(4,0x82522202,0xca8c01bab61ba6aa3800463e88860014c3c5600012c7d3cdb258aef60494980d0798b30c054ff7b91965c0210ba182),(4,0x85552505,0x40011d3dcd8179f3fedc60c849e3edd190d7917dd1c9b6d8000c5bea245d18be08143111d3a192),(4,0x77572707,0x46c0006fbe860141bdc8833d0008909f06c0fef633616aefb6c142374d82ea26fb53090aafdd2)]),(3293312,[(4,0x80402000,0x18264bd4107fa1ca506000d5bc4407fae005f0e442000035dfa30c06f61d40497d840aafdbf6),(4,0x82422202,0x80eb323d521b08979b509646c00a6fe460f20e2f1730030c7b062818000d8bfadb76db6d9e),(4,0x84442404,0x22308d19b4268f5e1483262e300179cf4336fc306a91b6842fcc1ba),(4,0x77472707,0x69ba3600c6b9f6f0b3f981600d7b1df04db72089fc04f55ff311b00101fecd841b4d3c8e)]),(2786432,[(4,0x80502000,0x1b74329fa6264190d59a809b602e02f44c3fee88cc000dbfc93602b6f8000bf708056c0527a02),(4,0x82522202,0x2038873a30144722603cfe41035c2edf2a86db1641839fe66980149fab6c6ce5ed806),(4,0x85552505,0x140e963e001ef7fedb6daaa1b60120f4a537c840122bedc18573e54c80805de9261b600537ff06),(4,0x77572707,0x30e48c0a99de9b60024cde891b74d8416a5a103cfc035de34785c8009acbe0612e8001b4fca)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(3228800,[(4,0x80402000,0xda4103899d8364c0689c00323c86e25f2d05c20026a8cf210c0c27da7b30404580038ef2069dce40185fc0015e3406),(4,0x82422202,0x1190106af90c37cc210b9a9b000275f065cc6d29da060cdb6ea04b113fba),(4,0x84442404,0x402531edc4345242f0250db7ab600b7abfd040db66706c13606988ef4202f586c02),(4,0x77472707,0x6bba345b314c3800475f726d8ac045fe41824037da79a6026dd8043af454c3000109fcb60006c5f06)]),(2770048,[(4,0x80402000,0x286c000fefdcdb94db68623cfdbd4db627291875a327e50c47b5d41aa),(4,0x82422202,0x58004977d8db709b033427fe6081f003fdc29b2687fcd4463b442e43187b5a535ea39d2),(4,0x84442404,0xc0d7fe6280577cdea281b54f6ae8da2417eec868609cef0003c5f24db6d942062b8dec02),(4,0x77472707,0xc236f801dc4fa0c00a08c7ee9b6c936ae3187200012c78bb0651a0dc4e10d89432)]),(2885248,[(4,0x80302000,0xc541dc00253f511b0008687a2b64355ace023465cb800255fb136dbc4d8006c6ff4d8001253e62c5743f7e),(4,0x82322202,0x612f63306201ecef7890e0e6d043729b007910fcc4300311fe96434fa0001db7eb6dfa),(4,0x83332303,0x80101fb616fe8c9086e5a1d771e000ca7fcbd4301fe81f6115a6896280e7462),(4,0x77372707,0x31b600b039b1284d994d868900690c00158380c5315b06f9842f0e11860232fa034d93f40ab05a4a)]),(2983552,[(4,0x80302000,0x236061307b7e886c02158fe89d9809274351199002c7ee66db7580d1fedea),(4,0x82322202,0x1b7a232640bdc8f6e760215ceee8a661255730c58024e7c1d00b2bd9152f982),(4,0x83332303,0x1b6c95b1a6b9798731d4ba3c686f1e2fd6e0d0db0021ffe44c4f0047fc4b6db2),(4,0x77372707,0x67d2dea2418002cff07e6c000a6fe4c2d3f013b6679b98351cff4582909c0031b3b99b002b9bd1c1fb73a)]),(2696832,[(4,0x80302000,0x130778b5ccb18f6eb794000ec3ec6c060cf0002c56a0af36dcdb1734d8c05b96001085a0a),(4,0x82322202,0xbfba347316b41eed26dd6e11f3cf0299e75f7a81399eb39c28a01741b4d69c2),(4,0x83332303,0xdb01a1667d390619ab1cc51c55ce4513f812108140ef609646891a4488c001427ad67895f4306),(4,0x77372707,0x6d81f73cf854009bf1f64800e593e46dd360c876a00f600c5789e60707dfc5c4000c1bda2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(2795136,[(4,0x50302000,0x8238be41a11b14d10f7a6d813563fa5b6d108d321a980425ed829b021bedf9962),(4,0x52322202,0x80985cdcd404e99321b24c1be78d312da7fa92418201ab7b6c140fef9be4079028f96),(4,0x53332303,0x180419e7060595a039b6c18bc87e22344d801003bc8db4ecce695801aabcac458fb26),(4,0x55352505,0x1c8ba0e006a7bc090011767d2980879f72cfd6114b8000b57fa98142fcf54db1186d92)]),(2897536,[(4,0x80302000,0xd815d2e4500306ef4db0059f1f6180002d1f82919021492fcd1dacc019efa010171bba72),(4,0x82322202,0x236f14e136c950597620d827e51984b986123cbd1cc32d743a66c01445eec7d3a0a),(4,0x83332303,0xc2b366000ffbdea0216f6c1960d9b6c0287f413d008b73f20449a0005b3e49c044ad8016af4336de2),(4,0x77372707,0x6db450ce879cc35e900a5477f464600509f942b66a0d480e13d8001187e1230361ba6d804e4f9a)]),(2995840,[(4,0x80302000,0x86f040d6387b948a01cb5a7a1915282f9380009d7f521b04db603ddd1c2),(4,0x82322202,0x6c05b41f15869179b260113fda9b6c89d4cf798231074000204f6086d19b1ed4a7365b0113efa2),(4,0x83332303,0x1b6c000b03e06d8020df066dead0f7df39b31810e1fccb6003c1f8a6ce0aae8db75b3d95fbcede),(4,0x77372707,0x10227d6000d4fc4a1b1597c6f8a50f4d80299a3d9280a5cf1781b012077e3311e66002abe83740a28af34a6)]),(2967168,[(4,0x40302000,0x80227380073e740a001224fc1910fe00c2f61d6db64a03439f3a10d9592b73b93640c0c018e7da2),(4,0x42322202,0x6cea3d268ae3a3a800142fe3c460016daf1200717fa4c3c46ec36304dcaea44b190088223d16c0264f7c2),(4,0x43332303,0x186db086779468e531761c02a6bd246dba6a18119245138025ee8b040dfa),(4,0x44342404,0x231e6e6db6a910f338c0030bf2180b1f8d303f3780019ff230582bd6f35006c0063f782)]),(2737792,[(4,0x40302000,0x218aa059f27850833e005e7f66db476c00d11fa0861b4c4b9822d0836f7dc2d0482a),(4,0x42322202,0x14120d4d928fd0e8942818fc033ec36c011cafa4d8ec37c007c138ccb02a11d3dd1b6d92),(4,0x43332303,0x36db15c6fcfb47bfc8c07327b510db44db6159029f24dca60c3ef62b6c0d81ff82),(4,0x44342404,0x1b000815ee602dea60035efb0894008f566046da87e1ef4bd11c8e43a4c016cbe16c0262aff36d82)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(3294848,[(4,0x40302000,0x1b6c8c173fc0028ad182157736017ce50372f4293b600221741360050c3cd901fdf6c4dbd6),(4,0x42322202,0x17a2e00555d8d76d8118e600083fd0a6015419821b6698687d04db6d5341da06dfac0d3a6fba),(4,0x43332303,0x27de023d71a9b001a0faa9b9536c90c1f61a9b006ffdee1688065e3982a9aa),(4,0x44342404,0x103761c6b029a7c49b000809fc941800c31ea88122c300107dd21446c80042b7e82192)]),(3065472,[]),(3325960,[(4,0x50401000,0x169f356600647e298593f3e1016db79017cdb004cfe81a3f21abf0d49d8641356d4182),(4,0x51411101,0x10c11831c5a379918300c2dbf54db544026d0be1400125fe5f88e8d0a),(4,0x54441404,0x1225e8c85037e6a04f80a9d010012f4bdd9b6c920db07cc31670ad81586c01aefb56),(4,0x55451505,0x265a47fd08804717c68f17506d0c02fabf6e9b6d8c5003e666d1d6201c5f9a2)]),(3195400,[(4,0x80401000,0x30000ae0f324193304fcfb70d20c00be1ee911a1b7c9b00f38e8536dca),(4,0x81411101,0xdb6002a23e480044fe4e6052dfa0dcd9a6d114aba4b36c3387221a5287aede436dda),(4,0x84441404,0x20abcc54600d2bec90052bbc560bf0f00018afd26c00449ec54119b302312e12800a2eff2),(4,0x77471707,0x40b8074aa009c5fbe47c9cdb64461a81d37d294050c350140747e847cc955bf7a9aa)]),(3293704,[(4,0x80401000,0x24286323ffc680713b0f136d5a80a185e04594d002c80bcd46030e51f8927743c3030c73a),(4,0x81411101,0x157b6800101f99b6d94c0b460f7409e576b30091ff8ac833d585dad436a68dcd23a02),(4,0x84441404,0xb69f004747b2a022df7b94db9501d13d0d955f4335019176003c1f4438cc6330a68c0a1fa84a),(4,0x77471707,0xc16d4f62306db72a6018ddfba185212a640000c6df0d8469a4be8101eb88c2787d8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(2917896,[(4,0x80301000,0x400d853e96c0013afb281142c005b3f429b056d38936e48c00450fdd36dbd300751d08e),(4,0x81311101,0x268814270245d90dba8016e5eed36453069ae003b0e9298c06a78b7604080181e007fb9a2),(4,0x83331303,0x1817f7a181b6d134e56d9229d680132fbc8c258347890a07696399a),(4,0x77371707,0x3085dc837640b88f98214000362f1141b3f1830b61fd9399d79062b17cd76009ad0f41e2)]),(2889224,[(4,0x80301000,0x9807d1d8258055c7cd28666c00cda3dd3604c2da014008d5c0023e6505222332b5afc4a1b56),(4,0x81311101,0xcbacbc85880ed6bdc34805c9e01120aa8b60025efe569310fb5ccd504156b3e536de2),(4,0x83331303,0x31b73d4366e6e9b6db2d847783494db60013fff11806c017d24d5c000887d82d1a),(4,0x77371707,0xd81f32d009d981d3e84932540009663c59b0057dbf458427b02a60117b0004b1a1b6c00b167aa)]),(2987528,[(4,0x80301000,0x608846e5203d1bd1217ce60c001043c98540d154c01d54f85a0c09ec6f65b202a8bb33046),(4,0x81311101,0xebb78034a3d208c040c07dd90006d3f6b6c013337fa209f93d408801784fa26c3328b43118a),(4,0x83331303,0xb0d68ed2240811d0370e680d40de8626cd0206ab002e37d862),(4,0x77371707,0x5001db7a831b68a6d9050b90db147cfa3e5b6aa86db448016af22)]),(2930184,[(4,0x80301000,0xc387b9cb46c336d299b0054cf62058d637cd981475a0a2002359f688d8a1a860145f02),(4,0x81311101,0x302881c465234c00c59e34480c1988ad8c3614b33c4cc2be66c42326300696f20b736db036dca),(4,0x83331303,0x86e8c1f86e25b001ad5eec32471b36d8013d5e24da336d813799e2f84d5ba18a),(4,0x77371707,0x2605b2f6c3835c09a85b0016d0f44db60d0e1e200977ce6d9a)]),(2901512,[(4,0x40301000,0x682044cb4d0c8d063e45c41589f89201713001d3f01072bae7a9b01529c6a012c7b86),(4,0x41311101,0xf3b61b0361a9eae24100c2846ddab00d93f2082004f1f689b8b33f5d4601a1600118e1012),(4,0x43331303,0x32e85e8604807e95c2047cdb00204fa704d5ed990016e9f8500efff0a1836d8c300fdd2),(4,0x44341404,0x6c1c4f0020cec41b02c6c6f04c4820e336c084ba79a6c24538d4e0c78a0f79d21f0c8664e9e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(2999816,[(4,0x40301000,0x60da1bb7994191b6cd100495cc316db94c0a768fdada66),(4,0x41311101,0x3076dc630d924002b5e3e0c07aa5d888d56c51d1ad158860635f412469732),(4,0x43331303,0x1026f7605d15064314605a827228c00665e2d88b1d1b194041a0398324539c24112),(4,0x44341404,0x1b6db430c0058fe2cdd01bba78d19d84fd56a00fcf426539062e9eac1f37803d037d3d98c6)]),(3194952,[(4,0x80401000,0xc1b53611989b00f4474605cfa12405bf3c646069f1bb1cc030b24f828ae6de2),(4,0x81411101,0x30258f6e8410d86f99b00308fc3649a574348dda0551cd191b666c19fe901a),(4,0x84441404,0x6c09126f136476db602801c01b4790e136dbb3152ffa1d0c0007faffa994eba192),(4,0x77471707,0x1bd7a80880bd5f507530650be904d932093177050b8de10129801c7fb75b6dda)]),(3293256,[(4,0x80401000,0xa21d0da88c5e4d889018007b078b34348ea10edb44747a23b4185d3ef52c0793ec376),(4,0x81411101,0xdffa31a6293469e7adc063f9cda0749b036c13053fbec9b6dfa),(4,0x84441404,0xdbb2c14903bcda0032971650026db4ba2f6a126017cf3664db164192),(4,0x77471707,0x60303e43962c034d840126c79011abb129b6d4c302617200983f3b426906d8a)]),(3162696,[(4,0x80401000,0x2b3da2071e79e5e8c8c0131f801180fea436dea9942c40a482c0029873350db6c3c2700b3fa12),(4,0x81411101,0x6c200074648020141036df3941b16201a8e434736d83307a6f001675d10610a4c009e1e16),(4,0x84441404,0x36a7d388c1cc0857bd0ed0005f0ff4581f91b02adde7eb18600033ff440e29ec2a),(4,0x77471707,0x3e865032c1bcba213d53d56c0b424111d000d8082afcbb208c1da)]),(2885192,[(4,0x80301000,0x1b00b22d08c0b0cd8a4cba27856d821da3f939b600507ff579504cf232567002f3f0231cd1f2),(4,0x81311101,0x10c12a1cab06ddb202cc0e61aa36b26008d034673626a76fccdb600b3d6f611ca),(4,0x83331303,0x191f341b448db9b40aca51982bcf13c67d0136c5c80e3bcc136005cf3f16),(4,0x77371707,0x1b6860c18ba8022b3e90324085fb0aa80551ed4c73a9e89660d774920417614e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(2983496,[(4,0x80301000,0x61337dd10207f5014ac8bcf8db011fe8690235ccfa13c9600c5ba5b3da0a471e2583606100a),(4,0x81311101,0xc1381b02d38f9800887f53000e1c8f8180048ef689824a1800798c8f48c0675f0004e9bc9e6c00a2fe8d8854efa3a),(4,0x83331303,0x281808c94006e9f426098107fe41090a4c02f7740a8c00c9bdca),(4,0x77371707,0x99180b3fa0d26c021b4591d681b00d0fedd25037c39d8431857ba02)]),(3053128,[(4,0x50301000,0x12ad770829b09d55940e9b04046da4019015ded434c11b5d1d124e43222806),(4,0x51311101,0x18301039a01008ff9f8ac09ca0092d7a1486847b6aa0280ed1536018dfa1187c5fd9a),(4,0x53331303,0x4002c0fb155e84cdba460e19827234110dc22813450222),(4,0x55351505,0x1180efaafe3e8c06f17433200275f35b0402e2836a10506480569f68354dfa)]),(2897480,[(4,0x80301000,0x212d303055a12236c820a14cdb6c1401693b8038201a010d002),(4,0x81311101,0xa21627a7d0e5a448d4380000fd7b3dd000046ef7650c000755fa10d94db43602bb1782),(4,0x83331303,0x230050ebfcda68b5b0cda040af6e54d9b141800636f36db68c3ef721bbb06d1c2),(4,0x77371707,0x437030a3d3601967fd300faa7e50ce5a839b6d589efd1d2d9a)]),(2995784,[(4,0x80301000,0xa1800b07f62e4301d7ed2136c006ca7d48a8e92cdb04db0663a6ecc096d92),(4,0x81311101,0xa00fef4136c11fabd189b029d73b480b367a1aa4d9ac8ed981418e6c407441c81a),(4,0x83331303,0x362c717a20436d9b3017bc7f0300012bfe136dbadb6e9805a6ef94c386),(4,0x77371707,0x93cf6c9864ed1d2601fec20e105a00d774474185945a6a44fcd432)]),(3196488,[(4,0x40301000,0x6da180a2b34044e83158f50836c530d890051bf43710db8971a376),(4,0x41311101,0xa002e5d608301b67442569f4853568882103f87fd15087ab2832),(4,0x43331303,0x69538e7281c3982337445915207ddf470a28029060003bcfe6d91a3e),(4,0x44341404,0x2186e44720e65044d41182deec5aa1b6cbc52a374a4a0c136dfd34c5012)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(3294792,[(4,0x40301000,0x6000b0afc319dbe8ccf0d331e8f362b2018c2790c4d822050ce60c8db6dba),(4,0x41311101,0x18746c009e3eea6d08d801583d927c62c54d35440a9d0c56073c9c832),(4,0x43331303,0x100623ed16db066a0d3690026e94911090644fdb0c0169fec3b90c8002a23f1e),(4,0x44341404,0x1a864366cc37c9b00fee8c341d0c239019937b51fda68a6d9341e516e)]),(3065416,[]),(2789512,[(4,0x50201000,0xc17574adb148886bd26c01b70985109cc0cc371b802395a1b1fde870c80076e3dca),(4,0x51211101,0xdb03689af510dbbc8c02e79e0641bc84e76cd80085bf0db6acd81e85709010b7442),(4,0x52221202,0x4db64dbe42df39a0a0c00ffbfe980959c4601ae660e98254f606d82),(4,0x55251505,0x1b6a30dd287ea801a6d76048cb5d2b7c86000927c462db00709a0a)]),(3162248,[(4,0x40201000,0xdb60ec6405ab5054a1806a3bd8c0cbcea06cdb009715f6d808a0bc52e19940e315d1b66),(4,0x41211101,0x2345a9530d13eda21808d03e5118003bb79160e5114bc81a1306),(4,0x42221202,0x1b6de1b6d91182db85360bb55794c2342f2048c362b6c00983f06),(4,0x44241404,0x29163bcc3120055ff81b6dd3cc01253e06c101223811ea)]),(2703496,[(4,0x40201000,0xdb95b6e9ed811a5ee546c5233f89fa09e2a3b206f2026dea),(4,0x41211101,0x30662811360fed7a628d8059fedfa20222169012a1814d84fa429bfb4196ec32),(4,0x42221202,0x4d984001197f1e50027174b3601b0cfcd9b6001d53ea6db26d0152d1b2260842e846),(4,0x44241404,0x83363cdb18d9da8023977236c0671a3f5e62b6dedb147a63246e87ad801104c2036)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List ExplicitEntry := [(2801800,[]),(2785928,[(4,0x50201000,0x32821b7cb600880fa2212e86ccdb7e761e600123bdd253ec0289b99908c7907412),(4,0x51211101,0x205fbd02b6f54da9b0118f33173300fdb281912105075cf3bc8c00d8bc0c103fbd6),(4,0x52221202,0x10080080efced50107fdb8a0c511b55b318b7a188c6c30356d82),(4,0x55251505,0x407da006807ffe002ead059b6c4055e3dda2a5fa32436f5f1046abf7bcc4a)]),(3228296,[(4,0x40201000,0x10d80cbcec0a220c2243985b9a64d1d2302edb68c5621e79066f36ddb6db2),(4,0x41211101,0xc0be9d1e9527e804db72a08a62c8749c7057b628d92f69b415b0b5eec6c0106f4a),(4,0x42221202,0xdb64b62986377a871175361ca21b6092cbe8948d98fc7022b300113e5022),(4,0x44241404,0x218317e107028dc86d9a98a01236f11a05805ab90c4c0b67f6c8800fd7b48dba6)]),(2769544,[(4,0x40201000,0x36db2d6a50dc8e9b8099f404d8697ae904dda685c8dba),(4,0x41211101,0x49bf01d9fb400040c00ad57aa040d929bd68d1e80ac9e903b4b4144186142),(4,0x42221202,0x801bc7be405efe82cc1c60ec2b17f1684e6c53321e70493ec9e10de0c180fc0f742),(4,0x44241404,0x5c4c022ee86ca64f360713f76d0b136554cdcc0d37ae186780389e86a4d82)]),(3326600,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
abbrev c9g10 : List ExplicitEntry := [(2696328,[(4,0x80201000,0x1f51804b1c8087f4466c018db7828068e1ee92366edb0022c7f948c75115c428007b5edda),(4,0x81211101,0x107323304486d930106f721e6d0cb7f41230d888c0085de2b41616e801c29e816),(4,0x82221202,0x22d3010bf453529b66b600581fb462180155f99b600034b783301877e10955cdc2),(4,0x77271707,0x300cd7ea0cc982e013d7906489430079b7211b84773a80088566f7b51868a265a10f3a)]),(2794632,[(4,0x50201000,0xdb136c004acf8a183c26ed9a41885d1cd136f81036001c9fd2),(4,0x51211101,0x2364839bf801aa0eb58fc879c1c7e8c5890003726a005000829fac91e601e0f41202f7361fa),(4,0x52221202,0x500152bc2a8000b47ec942ecd7b61d140c9e4d91b62a8dbdc0690009c3f62987ee),(4,0x55251505,0x1ca390d16183cd391f6f00f5c3faa6c02b9ba1d26c8c63c055fe84e220311811ca)]),(3196040,[(4,0x40201000,0x185ba3a3330562f941ac10001279e26d76d2fa72990c2028168064fa9e814c02d5fb014a76a),(4,0x41211101,0x1001183f0f836ce669b00ee6e806501662850c00cf6d002009cd99402e3001c10f048052fa4a),(4,0x42221202,0x6dba6602630e86858acc2c8c0037dfa4c209e006cdd291a8d41db421cadb26),(4,0x44241404,0x183ece84210f00c5ba0a62d07b50753b5001b53f8980b51ac1688c4cb0396)]),(3294344,[(4,0x40201000,0x775f3150da0264f4723b2b435128738646023af305360155fb6e8817b9a00028c7b1000fd782),(4,0x41211101,0x203dd7d1ab89467357318300200173bbdd50f0a1b94907eb6db2),(4,0x42221202,0x5060268f11d0e3e8c00251e81736daba0270f90e76db510d826e86a7df1fb004f5e),(4,0x44241404,0x181337b68a836ed26080d01c00384c607711bd5b6c936dc9b183a)]),(2950792,[(4,0x30201000,0x140069eb7936d8a4d988db4740227f39b083df000abb60150c0e6f6096da3e),(4,0x31211101,0x18296f466905445a4c00b57f536dd2c84f6094db56c00d79fba),(4,0x32221202,0x6da1d979b128ebdc013073d4c0ac1f91b212320d86cd200c803426639fc6886008abdd2),(4,0x33231303,0x389e40012a7ff53f4444b9022701aa6d92db62c1fdf08c8ac0267d866)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g10ok : ∀ e ∈ c9g10, c9valid e = true := c9good c9g10
abbrev c9g11 : List ExplicitEntry := [(2721416,[(4,0x30201000,0x35dd4192d800140fc262e85f40932f140bb136e8d9b6b78d011002661bf0470c07fba09e),(4,0x31211101,0x36d813473810fc6010ebec04db049cbd019b01071f0662bd0c56801565d0d05802),(4,0x32221202,0x3427303e8d1401236c236c19b61a55fb30136ed10673007faf9bb6dea),(4,0x33231303,0x3d04b6e904a9d0076f2df6b0d4f80317ec41981446cdb427f503b074c36c046db2)]),(3049096,[]),(2922120,[(4,0x30201000,0x9fba18d031a771fb06920921f68e6d9a6c4c483940260a25e868581d41ba762602e507a),(4,0x31211101,0x63457a859b09ffe84470cdb230d80818d4f629b00b61bfe6de2),(4,0x32221202,0x160dfa600318fc94e16c0df3b18a02717d888c730689a0d4c241aa),(4,0x33231303,0x35a6c0a46a9888043d8246cd3017b7d156daa1b5f4adb00d32ff25801cdfb46)]),(2692744,[(4,0x30201000,0x81019e41cc0b87e749b436da3a860119ffea0151fb400987d9e009e3d0410d8a),(4,0x31211101,0x86c08dc26441733dbd6236c196bdbd46204157b0f6),(4,0x32221202,0x50c0168b7f16dc3a5802d831d7001156a029b5b5e7f24020c1bb9924db38057ba2a),(4,0x33231303,0x136dd6db00cdcfb24803246e2256aea4a7b1800d4398b43049060029d68c8c002c057f1c445cee96)]),(2791048,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g11ok : ∀ e ∈ c9g11, c9valid e = true := c9good c9g11
abbrev c9g12 : List ExplicitEntry := [(2893448,[(4,0x30201000,0x10ec654da3669a263cce6c18f9db5004c92a300ea368059b6880d67390d6),(4,0x31211101,0xc0980f2810d83d086c6a4001b57d12376a812a6b9e136d130bfab21aa6dba),(4,0x32221202,0x293f681a069de50b72746c3c1ffb0a9a6061b0445146c0019e7b2),(4,0x33231303,0xc202c70dc26c1568bd09610f9074d1b6c13005c4be61a21cde2604800618369002)]),(2991752,[(4,0x30201000,0x2159002abed4c61c1e04206106407454081c1b0bd4fce9a000a46f736d82),(4,0x31211101,0x4df1b6c8121ed111008a0bdb2db066d800923e0a0014bfba60accc7dd2336),(4,0x32221202,0x1873af6da2401f537ea9b6ccc0e275d0a8c004cfec8080091da224605bb11e83dcf805eafa5e),(4,0x33231303,0x98fa837270ca0c156f1d0500685a34592510503646f16c07da77e2)]),(2963080,[(4,0x30201000,0x600581f6864f7981a43681c506ace0d902fa0166de2510d801d16616d86053edd2),(4,0x31211101,0x281b78b0768ba8326026b7ba5b72981a69ea11b60940a0c0813ffa207a),(4,0x32221202,0x36a37be4182463943709b006bffe2b4c185036c688c8917635e),(4,0x33231303,0x3028f7a2872364334c0853d0667d21c0045dc85a4c861da236d82b7721d3e)]),(2733704,[(4,0x30201000,0x286dbe48da2b06dc8d08f62980545f6e49bf66a38dbe6),(4,0x31211101,0x159ba38580da3b06cc58cf3820e48700140f42330d831f97d1d911609346eb400e327614d061f6eda32),(4,0x32221202,0x1b6c0079fe26010f2f7ec4accc1861b60936c230004a9fe810000a5fc0b6fcdb16673dcc21e),(4,0x33231303,0x408927a12db7a8c96688101a0fb6e128019de792d9fd7ae849841c7d41426a60172ec4a)]),(3061384,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g12ok : ∀ e ∈ c9g12, c9valid e = true := c9good c9g12
abbrev c9g13 : List ExplicitEntry := [(3163784,[]),(2934408,[]),(2705032,[]),(3262088,[]),(3032712,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g13ok : ∀ e ∈ c9g13, c9valid e = true := c9good c9g13
abbrev c9g14 : List ExplicitEntry := [(2803336,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g14ok : ∀ e ∈ c9g14, c9valid e = true := c9good c9g14
set_option maxRecDepth 50000 in
def c9rows : List ExplicitEntry := (((c9g0 ++ (c9g1 ++ c9g2)) ++ ((c9g3 ++ c9g4) ++ (c9g5 ++ c9g6))) ++ (((c9g7 ++ c9g8) ++ (c9g9 ++ c9g10)) ++ ((c9g11 ++ c9g12) ++ (c9g13 ++ c9g14))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 17)
    (selected : c9mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2)
    (hrange : 2213210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4542200) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=8) (cut:=7) (depth:=2)
    (prefMode:=c9pref) (by decide) c9rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c9g0ok (goodAppend c9g1ok c9g2ok)) (goodAppend (goodAppend c9g3ok c9g4ok) (goodAppend c9g5ok c9g6ok))) (goodAppend (goodAppend (goodAppend c9g7ok c9g8ok) (goodAppend c9g9ok c9g10ok)) (goodAppend (goodAppend c9g11ok c9g12ok) (goodAppend c9g13ok c9g14ok)))) hp hl selected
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
def c10pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (2213210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4542200))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(3162112,[(4,0x480080940900,0x3603b850ff09ca627db40001482f420227f000f25f6908321b000985ed8936cd9b00287e0001fae676c028d0c00038fe876),(4,0x944904980880,0xd801737f136c87257000324d19262c5fe001bff0000212ec01b6db10754ce9a8a5ed800ae101eadb0713e8c00044abfecc553f760699160538001583f9052),(4,0x984884484084,0x360404b7b56c08d378003cd5d29339c36c0988fb3b02d4318a07ac0000a23581cc1655300041ce88cd8185d53f0360163fe0003599a80a),(4,0x907707407007,0xd821e83cf99e0d9eee8762000aa8df13029c7c0002dff869061daf0001b7ea02da02ea0273c42c6e013af33040dba),(4,0x947747447047,0x1436c00576f64b6d80ebe5f45a6c18b2b4030d77d800469f48883ec0076da1ad9913cd18298002513f6d836c47edca),(4,0x977777477077,0x11b2d0387688c9b6c8000d313c188d80048b63fcd81b7eeffcd040d8001e87e1b23a69bb368042ccc1ea),(4,0x887787487087,0x19070031187f81b0017f7e531795e4364707acc7000204b5056db6032cf804d6e864c162ff0007c53a1cdb3c1459d82a)]),(3048960,[(4,0x900500300000,0x40000d0bf3310cf995e834e3d95da35686e126261b06392e8fd8a9f90c0068dbfe6c8db2),(4,0x930530330030,0x26d9bc86c0225d7e9221820d2b6c21b6c1159720004bdbf52860000690fa4c106de001833c870b242be8dca),(4,0x950550350050,0x1b009a84fb3b162aaee7fa6d800585fd56db44d8020057a1b00a1cae824d84e00d4190119ef40a),(4,0x880580380080,0x801b4fa04edb649b6001c96be4401258b0001133e82481205f800080f50c5300064f1f272003107b24a6398300c312792),(4,0x903503303003,0x808fffc017b2b4b50db663804b6efb0300a4370000ae5d108e84f00023647e1226b4b68e936d8d8150179ea),(4,0x933533333033,0x50c4c0babd8003a4efba4e150167590db44db6e400b5b079394300117eeff0a0000172f7da),(4,0x953553353053,0xc3000af9af9323266db00006817d13d84c60784028794c01f8d0827de015de8698e7800bbdf628019d7c0003a57f2),(4,0x883583383083,0x114fefa376b16938418cdb6dcda3a14fca004d40e4fbc002fdd8440d0e300059fb87a2360000a49e0a23a),(4,0x905505305005,0x980009abdab301c2f48018816e5e008cbe8d9d0268001db7df2200b4534e48c930345ef6446c00185f8a),(4,0x935535335035,0x8002da7fc91adb39800786d1936dd2c018f7b25980dbf36013c0fec104040001b678a8cb125e003358f402),(4,0x955555355055,0x41e018015037036801fe18000887081191b70633fde00231f766dc0660c5d4099b24b3321b000205fe2db0cd05d1de),(4,0x885585385085,0x189b80595840ccdb729000fefba301381efd36001907a181a18e00092fd0093c07d177434c16cc7982),(4,0x707507307007,0x432256003333a0195c5c16210dbf4902f856c4a04f679d30a06f5601b6b8023af63924015ed68d09000aa5ec7a),(4,0x737537337037,0xdb600045dbc1db6dd2990a0f0ab19400120351cf14cf5000060dfced90496fe8f736d8015001e264001a698001567a4a),(4,0x757557357057,0x103002ea3e610d8a46c041387e440008a2fb4d800c5507f0db08bc1e106a31154572d1cdb62e),(4,0x777577377077,0x142f3081d6b7469b06a31f0000681f54db6efd078de001befec013683357a600013569a27d7474f6db60db05cf9cdfa)]),(3061248,[(4,0x900500300000,0x407a012b23efdca06c47663b6a06a10d91b01786e000438f50361597a0bb3a8745b88a76c2310c0fc2e0011c3a80980b5b001176c6a),(4,0x930530330030,0x4000231bd5ed80012067e29852fe7a2b1006fa3b5054d98376dbf48c02b4bef8a1803f66fc20f6),(4,0x950550350050,0x3101a36f474618403700188ec36af26daa22f6c0000407f74c3afaf008a9737f1b02f3f00007157c24c319139b9cbce60005000f96),(4,0x880580380080,0x1e30d51c8385802c9fe000577bf1980d1fc0010a34b210ed31085802aed408c47b36000595c8722d279800e5643c4db26),(4,0x903503303003,0xdb000329f2543463dde6db036ad8065dc862a8159ec005b3a10c360008939e4899f800af43ed5025ddb9e2),(4,0x933533333033,0x18000b0af0283600329f34d800071af12614774fd42988c5b60812d8648b87e6c1f2007a2dc81a),(4,0x953553353053,0x1b20da76a1a208db7898a28ac001c8ba4b46e5304307800420d40c804e79800251cd15a6c03c1ea066d8a),(4,0x883583383083,0x20026a688885feda3a1aa8f000af3800027ef6589317800318fe136d42b11da073017a6c001bbfb04cccd97802a01a12981a31d3fd2),(4,0x905505305005,0x90007247fa9b032cb1b0e9b600d727e415c180474d8d62001b6f5055b60079b41e0e6d4c183000306c20850d82b614f456),(4,0x935535335035,0x86c00072dfa8c21f00a82b8000581f9002040ecd80775077fd91b7e6c03c8c71ec886db74c00bcae8e6),(4,0x955555355055,0x436003267e140021abc0000dfbd9d3674582e6c082fd802a55a12316e400072cbe89b012fcd15e6d80087dbd0d81678b00027b9a12),(4,0x885585385085,0x100acb46046daa6c03212ff0c36de3eb04044f63504301157b6cd94000014ebcd6dea),(4,0x707507307007,0x6d800131bbc05959004010ffca60f0a3a3236dc2808cdf7be30550f43649801b03081db63de7fa4a),(4,0x737537337037,0x120db468fb75014db0010f8fe43637001010fa1808fe37cb3203efb7000172e98100079937b46236226f79a2),(4,0x757557357057,0x6cfb55c00654fa38d8139c09ec84c4c03b9e0000cabc8d3609b60001e2fe28d275d70002deea028500081167d04ace74e),(4,0x777577377077,0x6552ec006bce7e81307e000851f24db60a6962e8b307057d0cda1dcfc01430e410c0fcfbc000a765e88947c8074875ffa979fcd812ff8bb1ae)]),(3163648,[(4,0x900400300000,0xc1cbbc002fedf06c18be40007ac97f13454cdf800a34f445b033d3a4230014a643c36004dbbdaa6c02ddfb1614630101f800040ffae),(4,0x930430330030,0x13d6d847d7c6a04a6d832600009c0f04ca24721b7025274001cb5fb5662262f000fffd85406bba0be),(4,0x940440340040,0x201517001293000037ee8e36d9a6e07e7f720ac43003caef76408fcf7d8183087f000753da432001fa57c88021aab792),(4,0x880480380080,0x36c0a1ca6db7100831b80018a1dc114d8000323fa6d3f783f62e1f90118200203d3d60fb7004a9a72),(4,0x903403303003,0x6c2556e9bf2ed800124bf5207b0600ecfe666c0062e1f60927bb219943001529e8a0c8db800559b98301833f000d1047d2),(4,0x933433333033,0x30ecff600fb825e4d8360520b3d834d0000a23e5b6db844673703ec1c33001e8c7da2a068ccd1d943f800c56cf56),(4,0x943443343043,0x286c96d80069df7ca605bbf0006a3b04887a9367a36d08d80354a7ec916dae87309173000893486),(4,0x883483383083,0x3606c0b000e2ad0dc800bcbed98551a354038591fb4c164bd3f641d7bcd833028df0031ff7b26da2),(4,0x904404304004,0x2e03e00110f80b89743609b610e9bb3f6a3e81958bcd3a3b41b2dbc000b27f931092b21d26d8011abec6d9d78bc1a336),(4,0x934434334034,0x1b6daa9b1f26f0698900669ba61b6019f6bbd9240030b21fe6e06ad2f3e63d9e80595afb04b072c433800019961042),(4,0x944444344044,0x10f73cc54a2ec7a3d12b380949ce5f66c00128fb6e88dbb712afac20d736db70b0604c577416),(4,0x884484384084,0x9b6df180c42d1ab2afb0275f0002f3e4314600812c00092bb843241d85036fd3044b7b6360b79f61022),(4,0x707407307007,0xd81e858b50426e92601f2ae5e2a1b014db17e260e09d0001ff40f75a00015cfc5f30122fd852611ac91690e),(4,0x737437337037,0x414bbb4163c75730536822b7805b6f80037a63cdd400c5bb000122e88db15102db0691d83a0020095be4c1fa5ce1e),(4,0x747447347047,0x999e56d400001693e06db000157cfe2a1b6221b66449f21b83672175ec36af230008de1f56db51ad3a80a),(4,0x777477377077,0x41020b4749b4717e6d0d36c0431faf6370367935ca0d66021c7d166db6f52376600168f63f21fee6d9a)]),(3261952,[(4,0x900400300000,0x2e6700a2ce6c84701a94d800047fa8122a8700883cde1941fb3b0685985c001a2e3908267e6dda6c0009409e294735000d116000582f436),(4,0x930430330030,0x10c134be682640000c93cdc401900e0009bc34830cedbc81786448f0829c803983ed8a820e129ea0e94d96f2b5828442aa49d182),(4,0x940440340040,0x20031ed05300015cbd54c0040ff4b02b3f8001fdf7e9b600e8968f26d80010a7edc9b6e498000263f07e),(4,0x880480380080,0x46c00f6b0001b4ed0026010a9af709b6c8a0db72e6cd69dd00009f7ec618ef003a367c50600074fec0d89933cc19a),(4,0x903403303003,0x80971edba58064d7a00000dabe2901a7f61b77276f3620f9ec1ba800b84f6000062fec8a0000572f076db66),(4,0x933433333033,0x64419180cf42c500005ffef9a6013068f861b043b19a81b43659cc001698fcd842be0072ec1018b30058fc8128c002bcfb46),(4,0x943443343043,0x6c01058e8453d5cc0001fafaa9b6c4d80af15fb34c92d5edb766403c7374866030c9f72c862fa32),(4,0x883483383083,0x1303d6ed37f36bcf4305842f72009b6db6fcc602484b172109b215f580060ee8c645d9f3862007242c7a10012fcf56),(4,0x904404304004,0xc7eeba000212bbdcdb173688682f11bba131eb60000131fcd26c000220ffc5bfc0088c7b34400cf36389b6ce),(4,0x934434334034,0x1b6c481fdb6485efe00abb46cedb00ea19ffe3c6a3d90c821800afdfe9241f08aed30d803976c2a),(4,0x944444344044,0x6d447cbe886c3b42c0018bea1e9b6dcc36da52a267e9acc07679c000495d2c9b5467fc8140115ec1a84160ed9bec0a),(4,0x884484384084,0x283000887d8e234a92e40df36c00210bec61b6f1236c042c63f146c1e2c6f4a62096b9c0036dea0290db2),(4,0x707407307007,0xc018b9b6f836d81420a5d169142e6dbb300bb750e5b03d3f800177f7f941b86602e834a2001b0178a),(4,0x737437337037,0x300000a2be1e6000023e7b266db000023ffa50c64de7608f8f040a6607207b7361693326c4a2146c00464a0fc96c8125d1df44a),(4,0x747447347047,0x1b09d43001183b084c2445f93c081fe69b03028edea109a7ea36e10e5dc002b3fb10800014bff2),(4,0x777477377077,0x3700a2ec7463019e6a0e131e92f8016e6bc5180005733d98805aec015039075b00e7cf6ca8702ab8db1c5e1d80026e7f46)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(3032576,[(4,0x900400300000,0x5c4d6002819c3d163605c000a217cd98610ae0003f5b0ddc9663906ed6142f400001043d021b063a798026a65010c02),(4,0x930430330030,0xc04eb0c0016ae1049a7a9b249f9ba20617ec3462a7d8222181d2380067fa08874336ab03650526c002792f64616655fd9a),(4,0x940440340040,0xdb60000fb5fa30014bd8002837507468062084e11e60941b101b5b432e7f80838e000722f42310c00297f0101b83d8a6),(4,0x880480380080,0x761a000833c4d0b6b28fa0b53600900f3d5a186366437a988bd980099fb909390f86c006e6e6c91a255c4743225b2c0213b21ca),(4,0x903403303003,0x400231f6080c77e0109b73f29b6002f7e0f44c369d9b84f429086c1b01edad42130140fb924019927800029bf45a),(4,0x933433333033,0x1e639800280dea6c8c01660000b9394069b008dff5fd2663f81efa6b000022af20a620de6ddb406aaf6d926d909a24f429b00230f462),(4,0x943443343043,0x130004fdeaf81fdfa252c0df9a38008f9d0610d800026a7ea4ae1e00f17f50c5a69bf8f70000567ca0953006157af710fe400333cbde2),(4,0x883483383083,0x58310074c886a0ed940000f5fbe498261733311f20033c4b5fae306c00009abd58aea700001493ed4db7e6844e0ce10356),(4,0x904404304004,0x660484f99a9b6c605c3f00076ad80464180ff660d9601b66e8549b0004747badb00ed02bfd2),(4,0x934434334034,0xc19060085b506c306db554051f3f60000b29f8c00afd1f664000216f744600024bfe1888b800a85ee0d8079130003a5ba12),(4,0x944444344044,0x1b6eda66c404040bfb076082cbc0001d9ff288c0019593e54300b587b273600b8da11b002e64f16),(4,0x884484384084,0x6d8009ffff49145a80000644f17ca005427a18a862180606f414810b78024798000a21c869a6daa9bd32019e0d80025e4f43a),(4,0x707407307007,0x40023fe7b185e5bc0023cf4d7f309ffdb00009637911800b677d30927db01b5298000297d0d368a06ada8126c05bfe001347f05077a4a77ba),(4,0x737437337037,0x6184d10ab70d4d8001757b218376fceb0376b6086413df166157700052df924cd401d16001ae68db1301912740001931fba),(4,0x747447347047,0x30a63edb15061c3c980434b2f836db869050d8000967f82c04046fdca4aac80199eff608e4cf0dbcfdbf16),(4,0x777477377077,0x390245ff800f425a68fef80fbb800324d405350228a9ce88c04f400f866180431cfe960384f000169fdb186f0d46a)]),(2695296,[(4,0x280080920900,0xc1bbfe00f007df569b6d108000d04bf646d80389a27c93cb7e0f462f264e590cd30d5cf00288bd420275cc1b96),(4,0x922902980880,0x40082dfecdcc5fa36e9483748903814433a0eec004653e41f31c029c799fd3000a9eff74c0091bfc6),(4,0x982882282082,0x1436c861803c7bd8a65747c009f173142800008717e9f98f2b9ef0db2205623fbad36c01e3b9e233de8d8a),(4,0x907707207007,0x29ff40001e38f510d9579a5ce9b0d299d1100361fb36306db7ab6db6891802b7ffd9b40a491a4a),(4,0x927727227027,0x3600e33f98a003c9feb69b6cc80261643078436dd2000defe140c68e78b6b066),(4,0x977777277077,0x1b6c6c009e8af56245e6c960ed1e0015a5f044606d46a6506c61b83c00910f42),(4,0x887787287087,0x26002543e8285e6c18903f063f5e000a7bfda9b00388bfe5286d143002e2d800047ef929b0070460fe1b003c9bdca)]),(2793600,[(4,0x900500200000,0xd802a91df0358354982c1bde6c232000d6ac0001a77a1b0cf3170001d6ae64d8346ef7bc8c176e430000164fe2),(4,0x920520220020,0xd8026897b708610d0d3e24903401a0cf6c0218001783bc1b2000066af934c00234fc930c6cd80124834436079efdb86),(4,0x950550250050,0xd800a6af0520c1cc22f6b36c026b5f0000275fc31729e0027fe8d446000443e02382d18000685fb04db60009e3e86d8d4e3672a),(4,0x880580280080,0x59fa000655e0207ba059b8f7ccdcc60e2ae6cc40101e0fe2b64318b7bb48c09be67ec60f4cbdb46),(4,0x902502202002,0x2083c40b00069a6e024c005dfbf26602eb1ec41fef600702efc1f2206f7d7e6446371d73f4b0d7300006077eb50602e5fd7da),(4,0x922522222022,0x1b229746000bef7427706638798b120f011fe8ccc4b31d1685036000c8f0f2581463c00864fe55848554dc0009d5710905fb78e),(4,0x952552252052,0x4002b4df3362f18fbbf74c097b7a3906a700236f432824ef1ec3626725ba18b9b600067b6fc7440608295fc0000ac1e0e),(4,0x882582282082,0x20a227c001dffd248c0004e77fa461a1656fc4439062889be1940498124f3d36003d6fb240445e00ab647ec601a21e000b7ba52),(4,0x905505205005,0x826751aaf03703bc2b0007fb5a1a600595ee4430a42b424d94361680a032bec00163ee1ac081800be7d9a83bdd0780000c5fe5e),(4,0x925525225025,0x36c687dd800561c7736c10f3cc9e4d36c372f3dd0446d8235060007ebde9b6001569bf5fa337b1569a880295f3a4447cd4336eb6),(4,0x955555255055,0x100b29e004c83cf64c1800b11f888d2db39b0801100013ff9260bf0c0081ce030ae7804afcd01c2620eef000853b801000613f7f2),(4,0x885585285085,0x21fcc181a000009a9e0d37ab633c751edd0c006147a18206fef0016ebdcf30269f802a53994b3f8114e317e8e),(4,0x707507207007,0x608c7c029a6bee236d18737b005e3eb3f837064adf0016b8e6498012caef536d801a0330271839856d81d8d4425a004da2c000118f62),(4,0x727527227027,0xdc14ee73a21b01e71ed8336d8a608e1c2f8336002357ecd839af80073ee04c52b6e05800e4fdb2),(4,0x757557257057,0x180cd8f41c36136ef21b251b063ca5e0644e1c00611b109072d700584ec13a0bde7c000c3f4c4a1b72230003bb7ba),(4,0x777577277077,0x8a8e00abb9e36db7e901102e001ca0e14cff25e000b75e36461303bf9a1b60017cfb14d8077a0bfc4017c3a0fa6)]),(3293312,[(4,0x900400200000,0x3330c8001e7f91828bcf0002c471a6300016d27b06d06e8c1b6d803b41bcc2b3f8048efa126db648dbc6),(4,0x920420220020,0xa0d1619ef9aa8278e0110780006557ec28394d81b81c003f3b605d036008063000081cf54db6cd600b67dc2),(4,0x940440240040,0x237c6aaf94d92cec6b156bc004205fc1b003e7f6ea0482f6d4837036001f678536010c067b3b0682721aa),(4,0x880480280080,0x100596f62615330044fc00002e4f45b6c47705f609b05f04cc1933604b68dc09300024530000409e89d04c35bc0005dcd01cc1802a073a),(4,0x902402202002,0x180278ee0000617f8b836c52ae476010fd0600b67c00051c680db014c8dc69063e7c008e9f09b066b1e053600099bc1db0eac0c47ca),(4,0x922422222022,0x100fbf7619086e58c3002be6bf59eca52d719c68df7d0000a6af353e96008bdd4900cf3bca4c00e33f82),(4,0x942442242042,0x2627fecec79b446b053ae1446091e2f6fd0800f2d91fbb0fef60000c6479a2836d88c1d801b558ea6),(4,0x882482282082,0x120c00e27800099ba92009eca9fc1f28301124f0000b6f985adb00011b7cd8892e43f1ffb46daa6db1b9bcc0029dce24d9a),(4,0x904404204004,0x36067a5daf50fe9d89b6c161945801e1b000081fa31b6dd19843caaf281ca1f6dd60000689f78a614b9beea6),(4,0x924424224024,0x470019a31e33082e73759b8c346c56c0194737f491a68929e86236e13a03efd321928029270a),(4,0x944444244044,0x1b6c001a9df36840005b67cd320c77defa3e5807b5e00004b1f89b01ff7cdc31d13f00690332836058f43801553dba),(4,0x884484284084,0x6c016e18000e1dca6802e6d38be5c466e8d91b2205a651980a6217179b02600ed66bf67e557f30000566f82db67a862fe8d6),(4,0x707407207007,0x4db64656b3b10137b6000a46e60cd804124f746d8462aad3f53601360fb65b6db6c536d120c4875d800349875a),(4,0x727427227027,0x6d8031dd3f88000b9bfaf361354d34d761589f0009c9cc19a650097a7be30801ed3f22230000263fe1b6dea),(4,0x747447247047,0x21b0005d5fc10c606b23175e568e510c06ae0c000575f09b603abaf334db3300801c000fd19852),(4,0x777477277077,0x1b6db14acb61800369fc4db6015507da0870743749b62403477c000ff3e06a22599bac782e1032)]),(2786432,[(4,0x900500200000,0x302e85e000798f42601d7b8000f9fb52324512c0052aa694411c5ec3b4db600051cff140c81b96c6000281e750595b0035279846ae4356),(4,0x920520220020,0x1b72d0c000c8fdd31258f39200cdeb504646db36864789a6a6f706899ac7002767402),(4,0x950550250050,0x100647e001443d8c04cdfbc6624fbfdb6a6a99b319d5cda930093761faa63cbb190fc21aa),(4,0x880580280080,0x121067c39d2563990001b072f84c437cb6db64c08735ec0d80097bda2306c0003ffdfab1115e86),(4,0x902502202002,0x580005f57e26db44a0c2f4de00125df7369075ba018860058fe7b200023ff24db35abf80026ad05b6d82),(4,0x922522222022,0xa1d841a6009ff9ba661606002b072a4350b9080716af63de4db6c56019ff3e446c16f02a437d806),(4,0x952552252052,0x492e00285b800028e7c1430000494fdb90247a3ef91b945d8f4a1ab9ec003f213c5401993d0690008bbf1b643cb5f62),(4,0x882582282082,0x246704e78542274803826b424267e00213eff65b02a88aff09b4f7ae9a3b621a350da0b235d8d8bf5f8015fbf4a),(4,0x905505205005,0x1c6bf76002bcd90cd6c02dcbc000241fdb36db460a88ae87ac42199d93504104643b1ccd8010313c100ec3e816),(4,0x925525225025,0x180cab60006f7b186db95b005e2bf6901b3736c9b6e56db3680d507fb26b5ae6daa),(4,0x955555255055,0x18001957b11f32e878920006590fa8430675f5ccda01709edd6025bf000761d6f6c0758f6c680003227c2),(4,0x885585285085,0x106dc7004d970000607ccf250e02c7d8666da9b0000a17c9100f00c002da7916c02d8e7b7443002bd7f7810c000a57e8e),(4,0x707507207007,0x18136ac0014c761a3b6c002b951f2900b91e7a6c031a1c0007aebb51583200001e17e8a4cd7eeb000221d090edb01177a0d81b001e9427da),(4,0x727527227027,0x122e0721e410002a07cbb6de86c1601c6bb1302756e616b022a75faa17f7462b6d90b53700022ed9822),(4,0x757557257057,0x4d88c18004717e89b01173bc82000509e69b0001c6bc16c0145df34324e0001937b0820011347f92),(4,0x777577277077,0x30c15adae886e39ccb000bf5ce9b601b8ff7f56db6d536b409b21b3100114ec0006d666168c363351557111941c2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(3228800,[(4,0x900400200000,0x2273506282a07000032ae06db0204668e9820de0004fa1f548991d1f0000402e44436db611fa60dd17d669016),(4,0x920420220020,0xd86b42c001cdf436d92d025bbc00a97a01b0031ed601720026b5fe6c1241d0df391804da09f758171bc0010117e2),(4,0x940440240040,0x78be8dd0ab3c00fb744540409e058067edbb6c001893f6646c16f6db7d0da19309de690cd804fdca6d8a),(4,0x880480280080,0x4db6c648fce86efa96a9cdcc08c4faf8006a1d290002147a30527a307e9008ed38002416c2240018e7081fa),(4,0x902402202002,0x180755d4880026949f54d91ba3e800009d9e0a006ae39510043e3a01b6d39faf0020616d804a006989edc89e2),(4,0x922422222022,0x4c01283b7e4a36d8a6a1b2c0f17c003257b366c0127bd8576c0457f30224c0004aaf436093ef005f5acfba),(4,0x942442242042,0x1000a2c5fc6d4023744e8469b00cfd5d304000883fbad81fef00a8727ba7c8c132d49b04f8366cc192db6c36a6700003b9f2076),(4,0x882482282082,0x483e0321cf6cd6d800054afca6a0918a79f58a49d0db966c46697204f4d80004937fdc81f61ba5004717801231b79a),(4,0x904404204004,0x219206c74c8649b21ae9c001443a1a9b0a74270001a52ca06788403d2ef892dd38046a79e2a180302dbe8800a07000425a32),(4,0x924424224024,0x10db02be7b8842c726000392fbf086f94c026017bb1307306999da2c004d0fc2a1803093d8a),(4,0x944444244044,0xfef380c8e13b146c0144fc00037dfc141106ba8532e4f081a24000287fb1b13a52c0060fd73a6c009d7de88f3d1bd6),(4,0x884484284084,0x87f506d81b6091b6d99372c9b6c4c81661a600062cf814db666d25f60aa6aa9f02),(4,0x707407207007,0x6c9ac829d1700155f439b02084c0008ada08798f005d4bd524481bb5eee7342860db0361967467240d800458447a2),(4,0x727427227027,0x305be68460cb5b0003f5dac980004d5f884c1b68e528286d8d9e4b780047ae24db7a3000164fb06),(4,0x747447247047,0x6c81962ee3600285e244014495b8388c7d7c0c000567dc2936017d65cf40800941d3c93601169eecc01537fb0000226fb2),(4,0x777477277077,0x202f89e43c30a37d1bd7918000a85f15b6002a4fb349800250f898b2de0061f60001237c4a04246e000e329d22003d087b2)]),(2770048,[(4,0x900400200000,0x45a6c3000ef27f09a86896007451fdb644bb5803f0e0003e3e7abc7eb981071ef44056c397013e0e3fc194130798006c5c0001d3f92),(4,0x920420220020,0x21b6ab6e022dd7f304906d847a35f30648012c18000b9f629f0fd392030163fb000b3c7daadb6b60cde3a0bb0c001ad7f8a),(4,0x940440240040,0x29dcd003c8d5f2924fc5022e5772604d8cebe93001c9f8000bd5fcd8800045efe36c00009d9eee46742438c284e0120742),(4,0x880480280080,0x46c000438fd10d162ae418a200cebc0ed2a906c0000b4fcd4d82320e6dba36001c4f92),(4,0x902402202002,0x9b6e1a80713c800018f7fa4db34c00445ee13002aec80000216f43625dac007f7c00013538108bfcab358f2a),(4,0x922422222022,0xc36260434feed2800bb6dec6d80028af048460002c1a7ca689adec337f36db35b600039779a),(4,0x942442242042,0x18b290b4bc9dc83319b91f132362b0e84c878600428f68cd801c1f3cd23a184c8257a0b1836000727e8d0daa),(4,0x882482282082,0xc14986000abb620d8015c57fb4db646c0fd7200000607ec9a06c002422de2506007b074526dd8091411c2c34b1f02),(4,0x904404204004,0xc1850665f6066db0000880f9b4d20d8b0024db2ff318036adc074315f89f9843105328e8664daa),(4,0x924424224024,0x1e73a1b000d13b1adb6d1880bfe7800073af35a54c17acf000163f47840064c7464cc31678bc000107f844004eef22),(4,0x944444244044,0xc035560120f460db007bda5ca8c0028678000d10e2200641a8026d8002a87e84003c4b0000813e1c306003a5c00035df43c23f158001ab7d856),(4,0x884484284084,0x2000c3ffb0c938002c8fb5543005a5f7114c5a5315038d21b600012fde08d44e8003e9b9fd91101b7abb2fb04e),(4,0x707407207007,0xdc9a005ca6b3e99b6c1301eafdec1e8505210fbd6c001637cd3013311bdba4c002f967c0c0f17c00295e00003f5980a),(4,0x727427227027,0xc3804497b4036c521e87426db7290626f95ff0cd8187a300051ffe6686c00030abc9b6db125fc82e53206c0000fc782),(4,0x747447247047,0x388408cf22d8068e1a0250c049c97fa9823a7800464fda26c00fae7b023608ad297321000fd7800039afc9365a4ad07a42),(4,0x777477277077,0x40efbd0157b0010b735530007d5e7911b80e32fb7056180174ee72800456f68f810604bcbbca31a3218000a5bf66)]),(2885248,[(4,0x900300200000,0x36daa1e2fc14585de95102edaf30000c21eb79988c45a3336c494d33d80186f54c0540e7231c9b2b506ce),(4,0x920320220020,0x5077b0003cbcaf57680022cdfeee2005c9cc000285f5046418001b06783140c62c0ec7f42007c643dba20002fd789b078cb00182ce96),(4,0x930330230030,0x30601fdf00040ad19d986cd2502640025c157c8806c5ec930128cbe829813f6c000019e7d26db4200d3cb5096),(4,0x880380280080,0x54270078bda6c0046f9e4db001f04f70b0c0c2b4e00008bfccc80a597b9517bb588091be0fb2db00a2a9a72),(4,0x902302202002,0x1180df6c3f06d89e51f85086001923df301fb321a2b06010ff80127b47f098e53bfb951297c4b3358f432),(4,0x922322222022,0x4c01246782aa6ccc1f240037b3c8a8351ab30003260e60070a5fd8007c037d36c00989178bfb6db00207e236000c5cf82),(4,0x932332232032,0xc8b2fc011d8fa5c203000052f8000109fb31e96f20685b2bc00ab1f7d5cdb6007fbdb13601f17c000a5bd4099008331a7e52045afe0022b2ec42),(4,0x882382282082,0x236f0c217f804c1abf58846eb601aada831502888f0000588f734e136d09dc06e46d813f25178a),(4,0x903303203003,0x8c8695f700d980b1e0bf00e5a37c99436c448012f473d832019e2b7ea6c60464b66e8298ae4ae0000122f8a6003fa7000067bf06),(4,0x923323223023,0x36db76d854cbdaa4c044a49ffb3006b1b0001ae3de87f9e00a39a325b60001014f04c0856e0006bbde31619000fe1bfc2),(4,0x933333233033,0xdb6ecc02693000227f2b36d80a12da09d7a1930c16e00bf3e0000841c83ad80209e23e19b6c0acb1afa5b6db2),(4,0x883383283083,0x4830002377b886010b3daa6e02017ae036c57b9d6c3a4860d08067f8d0029b605c9c0045fe0086008a5d3fe6),(4,0x707307207007,0x6113a1b6075d7a71330386fec16033cf0411e89f498253e00557c46c01b9ebfea6db136200007a3fb2),(4,0x727327227027,0xdb001b25e69b0b500000655ecd305daa47032a417819b0b157000a5f21b941801349f9aa1c806c0c3000133e43122b6a0d8000685f8a),(4,0x737337237037,0x464e706e00028f7d62818051d4f7c9529a800172661e6c078d01fb26db22618af9d2f505f515d086992),(4,0x777377277077,0x10da630a4afa8401b0fc00159ef64e4c008674de0081b223a86c15ce7b980c1b74f36dc26d92)]),(2983552,[(4,0x900300200000,0x6d8002087888e1c86c9981e06c0025de5069b6d011f4bb9a261ae380243f000084b424d85144980006f9d856db60000b87f46d800c40faa),(4,0x920320220020,0x139380801c0008dda59b68906dfb5b00986c000085be080e9a07b6498cec64f95c34ee74c8002297b64b03358e0002dbf42),(4,0x930330230030,0x15036012556105a297b21bbb6c0581fc00037a3859000f16fba6c912ebd14db0484a0763120adc390d1a836000c5b7dde),(4,0x880380280080,0xda7a007b00b602c06e0003367c2c565a36c0009c7ee511215edd39c4600ac47c85801ad5e000685ff3e200b889c0003967489e3c0110f700008ebe26),(4,0x902302202002,0x8cf6dcdb70403882d862c9837f4fb16db6c1080004d5ed4db256bc889f223b406cd805553bd92c1dc860040bd8000188fca),(4,0x922322222022,0x26002795f6056d012e25fa5e6c0051bfcd9da2e4362f10df2db6b99316d80113f8001201fea),(4,0x932332232032,0x30d038915a01b6dbb10030023e6b6412aaa93900738fdb0807420864c0dffb5a630f0551d83a6),(4,0x882382282082,0x260013dfdbf48047ec37e5e688bc4e9e93d26c01516dfe82a8ec00036ea1e26c004bde0cdb18a0595dcb740d92),(4,0x903303203003,0x4836ddb03c438004faf4a46d8037cfdff0db6ca61978380051b9d660a57e0009bccf0646dd98ce7d8003fda32),(4,0x923323223023,0xf7740002db3ff586db290000edbc000089fc04600a7a0fe950c3113dc0005bde80428000c4a7e136007dba85b6074fedea),(4,0x933333233033,0x8000e107a2c3a8c59efd36000d2dec140125df6edc8d800d17f21864a625706399aa13460e5cd3a83a),(4,0x883383283083,0x6d9272cd801f2b00009ff8936c019539799408dba221da04761992d75000a51aff74db419ef73fec09b001fc9ef06),(4,0x707307207007,0x457f403de1b00007e9e40709e40014a5a0f34c3372e7002cd9e6588820c00480b46c98fc46780006c5f061337a7c7f51733c5299040de6960d0484dbe6003d19a62),(4,0x727327227027,0x4d8062616000e1d1cc7430698fa337cd80326f7db8cb70281d182251f906e0dbe4713e80000599eaa30005b6f82),(4,0x737337237037,0x50dafe20002e8f76508d5abb1e8730776e72c8d308f6001f01a2ac1b76cc07e05e00008c0fc280018b7df2),(4,0x777377277077,0x36033ebcaf64024d9800155f73362f200d4c0e53604b1dc000529c0851ba00030563d93035667c0000869e6e46859f1a17856da2)]),(2696832,[(4,0x900300200000,0x4000179ff4db0001e9bdd6d831d8ac00023f791b00e3a300007fb8d206e51b7bd673ad0016dea3c9306faae6d5db6000d66fca),(4,0x920320220020,0xde041cc9d14d043543222c1293a32379743f66013dfa096004e1a3330d800099bed86d7ac0037bd18a),(4,0x930330230030,0x3131ae00037687988c053d1ea10f50d80e967f40d46027db89106427c0020b57b98222e00076b5f37cdb600d3fb7bb36dca),(4,0x880380280080,0xd837728e3cd140c000b03c12e7f41b051183b896cb06ee00089fad4d091ef20c5401421d6db46d38a65b422307b2f218a),(4,0x902302202002,0x241b7e7115a80000935fe9360e9e19c87241b866c00d17f43841efad401286db6a267b80838ec02),(4,0x922322222022,0x46c082e4660e228110597d1b54d82a1dde610003c357c96807277b0ec4360001463c5360532f8001ab6000043feec4001240f92),(4,0x932332232032,0x300231cc3db6c087ee795203e51c001da7c650d9a6db6688b9426c04d087e2214f4011628fda2),(4,0x882382282082,0x411fcc00a31985ac0dfb9924c445487a2b6d9aa781fd4e3d02c862e0072b3e4cd8361db800055d90df1b140e37b56),(4,0x903303203003,0x6c001447a8ee7980ae20ea0ee6f01c50b8000258d298dab3d6900eb9f9f8a005cdf21b2a022ddf6f1a0db05e0acf42),(4,0x923323223023,0xe65c8fdc0004b8ef30db7acc12773f68419ab2c86e880019e7be1884a00d9b40005db4f8203b6c86d9a),(4,0x933333233033,0x3b6e00150becdd010000c23d923ad80366e648813c023d2d0548306f99d219b075652f6088c00101f196025e378000173ec0a),(4,0x883383283083,0x180b71d8000b99e17601675a000047fe6c9b000dab7da8cee4db98526018c00cfedc0d2304c6da744a40b603000c7b0000481d831b6d41796d7a9e),(4,0x707307207007,0x21b11d8f0ec26d9218003d17fc4c36c182bbf42d430be66780004c1f7aa1c4e8bec0023ff3a5db600f706000179e9ee),(4,0x727327227027,0x136c49b21f4af324980114efd046da39887860a5f982608ebea0206000124fa2),(4,0x737337237037,0x60d28f000153ffd4ce62458003ca9f236c0190cfe848003605c8726d800de7cfb4234ef57c87a9800dfdb1ef49f2),(4,0x777377277077,0x400935e0003f0d15400ae5e0000245f74c5fb79b446b9c023f53bf52402e6bfe860a51d80171bc002159c489f5c04b5e6e910003797800013878a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(2795136,[(4,0x500300200000,0x5dbe80002b9791003fdd29b6c000917ddb12c794769d6799363095933c6c3749c0f2a36000375dc26d8e379bd8e6),(4,0x520320220020,0x6539cd98c360d04a27c800001dcfe9b6ed286d9edb001551df924654413bd9b0015ed7b2),(4,0x530330230030,0xdb601541f5daa3001a89fee980269f000106f3bb05c38600073f3b108a06f860023df91941915dafa02005e209f16),(4,0x550350250050,0x3643b1b360db676d70e6a849dec2d4eeede0d1b0002687d54d81310b4141fba6c417b279dac0c009a0fd2),(4,0x502302202002,0x2632e7dc0009efeb360002a079a12c68c8db64985007c0025b2f120014867b336c011dfdb036db05ace1732),(4,0x522322222022,0x26de3d8465e86e136d800ece7ec5b015760027fe366d824009ce4c000084fc5c21b64db0001a8f8a),(4,0x532332232032,0xc0085b949b78a60522300093cec300985cc9b00080fd983f5f406556c9a138409edba40d991d16e),(4,0x552352252052,0x6c0067abee604d1e749b0923f39cbb04229e0008143c286ded1be650017c43992830b40dd47c84800aededde),(4,0x503303203003,0x11b000287b780805c2600221e66166dd086d8002b25f6663aeba83136c54dc25e6421b006c83edc46dd2),(4,0x523323223023,0x183b9e6e9804aadffb4ced053000384d1b9418591800f6478da0079f017f59a398bbe144005003fc530dc2),(4,0x533333233033,0x320087093a0146cbd3ae003347a122309c00edb50528301846c376236e8db6c6ecf555d049a8000275f736d9a),(4,0x553353253053,0xd80149a3c1a02882700012b9cc11e32ee8002ff67c1a36000124f9233c7d80618006869b18d1c38a0d13004db68dea),(4,0x505305205005,0x4050be0068fe0001a8ffa485176380030cee750203fe000bc176244fd00130d985336c47808f21a287204006ee948002d3fe4931b64ce732),(4,0x525325225025,0x6d88d0344d8ab21b7230dfb9ed62cdbc24600a63c8f0468339c28dbcc0bb897346),(4,0x535335235035,0x3628660720dcd0a123ba0001424f56400018afeb2283378a7c004b00f634c57580128f0a6dbd5b300e2933f6a),(4,0x555355255055,0x6a4f36c000121decec0c9de025d6e7d5113e80062c300005fbe2d384db601e697d4600db3c0000773ecc2184ae1e7bd4cbc6005b3b436)]),(2897536,[(4,0x900300200000,0x802b97cd940753d981a601e8f000495e5331ecd1800036abc9085bdb6e4d87cfae00083de854db6dbad8c4833074e),(4,0x920320220020,0x10db6f0c0a61eb072402d87db08981a4a2c60031841b400c8c066f3e8d6d80006fbea9820168c1400dc08f00001157da),(4,0x930330230030,0x1b66db00456c000853ef540cc0dd1c6c0338e00061fcc98091e6000737840c5033d86003947a550d04aa6000cab9e88c11872fb36),(4,0x880380280080,0x13600cc6adf17b6c2c80b1ffce6c000591f566117bc00812c000107fb536dda400276dec50200006bcf230365f0016338000106f0a),(4,0x902302202002,0x4c160d75cecd80409e0017ae9f34d8117c34c28eb46000a61e8a86c00099fcce96350266db63251a6f30520fd6433fc2),(4,0x922322222022,0x4a6e6ce0f2d7bb00dd085c2060004c01c4a0ec3e013ecc6fd30747d1aa427c09ddf41b834ec016cf62100faeda11b6bc593f402),(4,0x932332232032,0xc91ed8011c380003b0f58801c575ff750027fc9fd1e2580630ef4d800accf99976700656f46663ca9e002193a18a98fe8dd2),(4,0x882382282082,0x1180b6b38000d45f11b660817800101f85f9b6c4c04acfc000483e171e01cc6812705c00063dce9201140780024771119d5bf1a52),(4,0x903303203003,0x36002527f21eefb005bfc67d26d854759e43031078001619e48206028976fc3b02d9e41fa6c0a687b6c0db6daa),(4,0x923323223023,0x11b6000249f55859ff81302047b00016c3d8610e3f008569f7f261087e0016781e09b9b1b7bd70000c8aee5b10af9b7ce),(4,0x933333233033,0x1b642fe95b5e606a860003c12f7448bfa1b4661ca52f840c0020af5f0b6022847f76c600103f80005dba3b6d034dafa9c712),(4,0x883383283083,0x26c0005f3e26d8cb6eb0cc11d01e0b800648e265975a83c672860f0b21b3f3018e1f649870ed2c3b578041e6000565a0a),(4,0x707307207007,0x26605d1f010007343c98c30004d0df5360135d5bd58a3d809039b250004db78a6db68b0c05cc9c6e),(4,0x727327227027,0x186c1da5fb0046d9be39ae8da9b00186778221bc3029215fe26db75b81124ada7a),(4,0x737337237037,0x9b6c16d802298da4b2007b3ca0179b6c9280001aa8fa8c1b6a9b2b3117326000d1bdf0e),(4,0x777377277077,0x286e0502d57346c18503920333112998004fedc21308f7e86dcadb6e8cdae6c49699734b2c0303be001f371a)]),(2995840,[(4,0x900300200000,0xbf9d191367a4b057a221000545f00004acff14af46d92608ca7ce83aae000915fa491af4000a4e7dfb30000469e8e),(4,0x920320220020,0x100040efdc89402824d8000e5ae8e5412676f214d4300a7f7c000042df2a1dc9f00209fe8836db70900880e0006dfc4100547dfd82),(4,0x930330230030,0x1ec6ab33c0002bcf49b6a88609fdfa3ff1000f5a37b33135e7908c006f47cb36048dfe0001ff3c8407ebe01813a3b6),(4,0x880380280080,0x36890619f80733703d5cd959d7e4326d91526a100003af3fafc680018af21b0050df78a),(4,0x902302202002,0x98f274671ad801705e3d1368430000c1dfa4d8160979fa205e22c0087ef431be775a27de011570a),(4,0x922322222022,0x154736002400f55b403d403000103dd49bc4fca798197a4fd09430027be606b27f5f46d18180c4db0022f7800033cf56),(4,0x932332232032,0x30c4d9f9dc39341a03c7c000099fa122120e607c10fee800469ec9f360003b0f1241b64906f00aefdb646e8113298e806),(4,0x882382282082,0xc4f9bd1c60df801206436dab100d3bc54f3203e8b2e3ae000e793f12830029cf000134fe2d45dd2936abda7c0012543b8850e570a),(4,0x903303203003,0x14570000851f04000dca9f343f4fb228c4fb62d6c00259de69b6d8c0b67a1b23a7f618efadfec50c00809fca),(4,0x923323223023,0x36891b9ae0001e95de6d83c521dc9a0db211800023ff153669e0fc2007258dcfe26c0f77d05941bd6),(4,0x933333233033,0x132c09f0009778000167f71b28b96b30a4d80c3f6191b076acea0ee400b2b40646dc230d074f6c0084b6faa),(4,0x883383283083,0x262ac65f60000341f9652fa37c9002525f8ad8006997ee9543cc0db0c6a32fb12378e4c7cc19a),(4,0x707307207007,0x160c00d75600009efe2f986c1e99866c00509ed536c0022dbec9e808009d5939004c0a93da5dbd0d82),(4,0x727327227027,0x5bfec02c84eff1b0254c70000af1a4a36e3cc162ba9c011edf5f0d26c413e6c1680061a3b8d808bb2ff8e),(4,0x737337237037,0xdb68d0db68c8014bff2840bda7c003470eb6235723764368cafe7364787910f000af5bd826),(4,0x777377277077,0x501f73e7db11b6d8a97f38000427d0ca01b470016df0000350e036c59b8135c9c000427698577a241ebe306da7da677c04da2)]),(2967168,[(4,0x400300200000,0x205abf000014ffc8db84cb5cc02a631fa1886c19b000935f46449da0000927cd1836c9b6de2),(4,0x420320220020,0x1b6001183af15b6d8000b49f5530226f000012efccd83570c0018db998420200ae05c6980aa3d800bfb6bfda1c4dc5c6ec0a),(4,0x430330230030,0x803f316c29b001cc327abf26d0a000d01f6c885390000384ff36d800256be9c231d41b364296c3d6),(4,0x440340240040,0x60daee004b9ba9317c8dec5a6cfc6b1e04c40797f9826d127dccc11600fa4ec79200011a8f8660a0dbea841c0e),(4,0x402302202002,0x8a5dd3cdb01d61360136e0d82aa3d57c336dc207e1e0019e5f34d964d5fa1f840022f727c5e),(4,0x422322222022,0x36d83ef967999b040d057b5736c01dcfbe08bb081b36646c4d803e9f0000757ec90d5bc0155e944000164ff6e),(4,0x432332232032,0x19656f004e85a68c004068be091801ad300034f702d821c0c47e5086d9096d37a8211a81caf00581e6a3ac4e0023767da),(4,0x442342242042,0x5ada40c005ebbe8404c7cdd98b69aee36d8def9cf639901f7fc00572e30fad80389e0710064af6f88012f7bf6),(4,0x403303203003,0x4db1304fff3a79c180073af020154be7736006f47e4d8048cbfc99b6c000b4fc18cfba336),(4,0x423323223023,0x1436c95008de3ed4db649802348fd3a8244df007b96bd44cfa300022bbf0460d00003ce3c56c8adc7422),(4,0x433333233033,0x4001b5c5ec12f6a00011d78000172f826c0a7fe000a23f0d88be9fd9a30d9a8015fee348e61e4a9ab81b60371fb76),(4,0x443343243043,0xc0021c6610901d57ec000009ffcd99180009857918029cfd80002447c1cdb00320fb6361e589d09b10ed4e000d811b166d01de3f1b08e),(4,0x404304204004,0x4410d920742b4039f600331f4394c17bc79826e991b350d8002fd600005cbe4cc020ce5086da2),(4,0x424324224024,0x202f7fa77c5b60036dfaa9877af5ef4000cf1ecc70c4c0188cd41b097ed1bd79b247819f7b6d9a),(4,0x434334234034,0x200638557a192bf39ab3043e346e1c8c019d75fe53010f391e837ef6c10bfcd3d204a279a980014917ba),(4,0x444344244044,0xc22f7800d078450006f30f84e38e6780005e1f3360407e64987e8d41cbb741b626f8000fdf71b323e36602941802d8bfa2)]),(2737792,[(4,0x400300200000,0x1300adbe5f2cb2975801300c666fe28300070e3ddcdb62002057e9e6d8284ec90182),(4,0x420320220020,0xc36ccbb5e3c06db36203e009ee7fc4c0176e000a07998d0362f122bc0016c97cbc3f6e6d8c0685d812),(4,0x430330230030,0x30818812ae9e231b81b468f9840006f79e86048ef7e983065e806d80003f47a3f36dbf301761c86d82),(4,0x440340240040,0x495f2199b15a23c000b4fad11b000272ff7483001b03f366811d9d68d530603be68c9f3609773e000378dc2d8679edaa),(4,0x402302202002,0x36c03b33dcb609ffe00008197b26d8ca4fff136c0007e67ba6c00c31d004600e5eb99236009a568f110c00f4d3d92),(4,0x422322222022,0xc38278191b367d0404ad5e00315e3fe4c43f762309802583a1824dd14187f2b937dd2600016cbd0a0df2),(4,0x432332232032,0x6dd9b769b607bf8e3301889fb6a9c613305cc1da040a3893068afa1b9286012e2bd82),(4,0x442342242042,0x8085ddeb6de24dbe10d803b01fcde6c1ac1d8002aaddc2081f4e6001133e06819fef0007d03f098013cac0000ff7e2),(4,0x403303203003,0x30347f802c28c3ccdb02260ad867cd8743ce00238bbb5e4889c00893f43d88c009247f4b67c821d1aa6c0071257a9b6d9b025dd702),(4,0x423323223023,0xdb6a608a5c8305700d8ef0011768ddee0c1e5163793361a92b000482d8108600416b9f49882e600a10ec5b02bbcc1f9a),(4,0x433333233033,0xa1838af3000208f3b2360026b7ca6d836cd6762600038ff776da54f34e894c0038260000713ec93644606f8b712),(4,0x443343243043,0x86db023207c9816ecd80008efcad8800003b6fd50338e005dbd891332303e8ec002e6fa842c08b7dd182),(4,0x404304204004,0x400145df4236d2dafdff8590013ebed936d833037b360c46dc24600006e9fa66d9dc00470c0001db722),(4,0x424324224024,0x1d37d88c3870d41c80bf7c00fbc3f2610d9a47d700071e8e576c2b366b8119e781f39b81436c5062ba37360164f800229752),(4,0x434334234034,0x1208c736eed1d3230ae62f024000364be4d800d55800078bf69b60bb5c2d0536d93360462a7b49f2),(4,0x444344244044,0x9c7a006d206fe5418b400065df36098348000a2e3f7500aa1c0058dcc159d01bbb7b0e6db0736d163d08c66b1f618801a92578a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(3294848,[(4,0x400300200000,0x120001d1fcc81f4b90000636fd4d8365be5030340c263ee800007d0f34431084787224349d1b3ed4db6006180f250c05846c000221e26),(4,0x420320220020,0x1327cc08e4040d8000c8bbfd080017fe27a9e08903f00003dde87e5c4e00e35f800018f7ca60329f6d560a079078b0dea),(4,0x430330230030,0x103d90daadbb463b746dd3c4430c007edcd1118002aaf90c338e0750609b6edb6178827ff16),(4,0x440340240040,0x803bb8f70a40235fd9f9b9b0044fcc058332f6027d7fa2a69112c720d940827e004a84f30c7b9b2),(4,0x402302202002,0x10b67c8000395f8886d4a414c8082178ff8886c1f36c0c1e0b80156ba1a6d800043ebf130160837ca),(4,0x422322222022,0x19768e0065e600016dbda98056f87ab4c231cc003ff643c30581cddb4d8247d207c1302dce35e498c8d21f9064b527200167fb26),(4,0x432332232032,0x46c0025ef766db44db0955f67b015db80e8188f743bf300d35e602317bf49c0c8046c8e74c8f82da3daa),(4,0x442342242042,0x801a7fdb24c0d08f749905a3c5e0003a8381a005abfb3453fe6c1288387a11b6289036dc8002c0fda),(4,0x403303203003,0x1b01d7ef7edb0cd73ad360be13dc0aef601345c831623c3683aafc69b0fb5fe9061b133bbc002936e46),(4,0x423323223023,0x2604c41dde306189075336cc306ed98274560008e1cc6db7412f7806aa4ed7b40c2173f6a),(4,0x433333233033,0x8037e9d208d8042485fb4d00f5b5e136dba62f7f008d3e8511bd4618005f4bcd36f071fbf72),(4,0x443343243043,0x628043803a46c2e7ec4323894c872f404fdf00095aeb705c9ec004448f030da2d8bb9110d8000a53d0d800428fb06),(4,0x404304204004,0x8d8020b3bcd6047bf8001087ed109efa36296a3dec1e530fd1d5108557b2e04c02753edd10d806155dab6c1bd18001471986a),(4,0x424324224024,0x8d80071b6fcae835fac38d3601fde6ec43644591bb02f3274c71280051aff26c025fb1eed86daa),(4,0x434334234034,0x3605accc0016fc6846f609b93ba52230846c8d11230000bfbfa9b2800eee338c977cc015893ef5e6124f8027d7000128ec22d801d572a),(4,0x444344244044,0x1b6d0c1ac3bd023eefa30015a27a26054dfd046dea64dcfd000edd13dba6d8016a4f24d909d0079420039d5762)]),(3065472,[]),(3325960,[(4,0x500400100000,0xd80475ee1530001187e9220f20d81b6c02b17df29b147bf8011c17d003060428fb0001127e3f3301c0812e01f8e016d17982a),(4,0x510410110010,0x18696e236842a5dd980a4064ef6d8400634a0f1560157fedb3307283c003c95e262802cb3e005322fc462fe16),(4,0x540440140040,0xd80368d1f65dce6c000062bf63fcc3529743107cdc004bc079b902740000b4fe960d0bc00a73fa4436c8d900008c0f8a),(4,0x550450150050,0x93d78017273b0156ec00101f422181e773b08698076db14f3c1ed67a3436d8a434fe004276d00b5004f2d80025e1a82be),(4,0x501401101001,0x36cd75e330240fb5f4a81283c00281d04d805ae362130b2b61a1820f7639201f238fb8fdb80ee6b000458f32),(4,0x511411111011,0xdb762107022002a4bdca88bbc8b9182e7f6d8180953db0480d28e000065be2c0491e56),(4,0x541441141041,0x1b6c8db1314d7cc5f3610317a5f27a120c008639ecb4c06c96014473a400e9bcc2043d6),(4,0x551451151051,0x11127f050545decd0c00131fc5280219cea218000c59f44c2997c01619ffb0fe8c19dbf0b94300cdca7c5681b06),(4,0x504404104004,0x18034fe827ae7f6ea4e03b33f80148b2fc501247400020ffeae2017eb9baa01367802a6600025375bb61282dc46c9fa3a00044caf26),(4,0x514414114014,0xc2431780032bef4593dcf800f6ee92f4db6a52bbce59cdfa088d5590080dce81866d463d49b09032ff1a),(4,0x544444144044,0x1008cde60030c26fcc0936e5e6a7d1b444076f74558c05ed8076dee1b01775e26),(4,0x554454154054,0xc0beda9010acd854c24827ee0dbb4d80646ef626d9d77e6e542d5c86001097be3600b25f782),(4,0x505405105005,0x2875805d06a1ec0dc99d4c4686db6ed11043052f4e94f0414d9b02c0864fc0014d179a),(4,0x515415115015,0x13c11d7ee56506c128000c5ff046006137b74d8075ce53001a7fe536ed937979ea),(4,0x545445145045,0xd81cbafec71a6c536010e3d9a218001d41eacc140e00887989937c5caa86c0cc5a47ba706cf3bd6eb6),(4,0x555455155055,0x1b3f732236ec0004fafc41607b6413d7db0000871e2c9fce4000209f8222e47618f9b0373593cd660a8ed6c5a)]),(3195400,[(4,0x900400100000,0x8c01e887e6a2b736c99941b0581fad05100005dbf736d9b3c79d1d8000833281a3600270c867e),(4,0x910410110010,0xd1825d81ee4012c7b70c4412b16fc00010f8c856993921bc44e9e6c739bdd06cdb67d913f6ad23496),(4,0x940440140040,0x6013d7c000a5ef442d5f432446002a93e4887984923c4fdb4836da9805dbef19b008d3db4690285a),(4,0x880480180080,0x436d89181db445f8629bfb6edca6f7900072a37dbb630609b7e8509f0e65e7db1edb2bd7fc003df8ec6),(4,0x901401101001,0xc03eef4b6c00ad13dd3509785e6db4711b5558092b83000215f85ed800b9bbd8db00017efba),(4,0x911411111011,0x11800dfded56ec00ee7ee60884e07e01d9dda0241b572648356076a74c44602399efc0501b0000a06fabe),(4,0x941441141041,0x9b000971f63fb127cda2241602d5d1ba6d136004147fad41b2007bbcf650204fbcf36),(4,0x881481181081,0x6db669809a6614981cbb99b097b2820db60f485bd00fb0cede6da9b000641ed8bf0c2fa0000a13e8db6dc2),(4,0x904404104004,0x18545e8236c01074779220016afdfad80c61d2f2ce8d0002335ee6c0a1a6fbe990005e13de11804ba9ee0ee),(4,0x914414114014,0x103227c003ae70b610f1e003c5fcd36dc0404d41d0c18a00650c4db011c17b62b298f741a),(4,0x944444144044,0x1a6cb6db664018d06980df7581aa4836006817f98655b40db47c455c000decdf4a180444afa2),(4,0x884484184084,0x11b66207105b0a941bc30c010d3fa29046c5cb800733761c306e78c8db7ef10d82),(4,0x707407107007,0x100abcfbcc008f8f929b82300532f0bd18108f6d4099e330150b98a241bc002a07aa),(4,0x717417117017,0x62b7fc0163be330c1ae41d260896f7a2000f4afd46b870051190d0dba4d19b97f803349b30f5b02e43a6c5a),(4,0x747447147047,0x1173bb98db0440c1dc011f39f1c37218b6096dba163f30610db6cda03af700146f0a),(4,0x777477177077,0x323028689b01d73bd414603addc0092fcc09095fe00599ec1b08e6de864f3607803c000e7afeadb76)]),(3293704,[(4,0x900400100000,0x4c02ff9b406d0773f61ba6282057caff19b608fc9ed9a98009fbdaa306e646000151fec0173f800cf3dda),(4,0x910410110010,0x6ccdcd0e84a0110be000836fe9c45bf52db00c50fb6660ea0c007b3e815ac13f506f12301eee106112),(4,0x940440140040,0x8db6e6db34d841c7dd9b6aa1b3ae96600393c0005e7c0cbbbe78fc430007707f2762636781e),(4,0x880480180080,0x30d12eef43a30dcbc33ae84ea1b603a1ffd09806a3b0001f26c3286993173024da1b4fb34c76d80c8fc5eee),(4,0x901401101001,0x130005ad7db0ba3476a6d83210a726e001107d824c3587c009edb610a1b5e7820b9c26c0263f00015cff030015bbd81a),(4,0x911411111011,0x2613f9ae130419c2984111c00007ede0e41800245fe2a6c14de5c008d3a01201607c66c16d6871a),(4,0x941441141041,0x6c15dc3f452d8000885f37182d309025a85a1001147800191e94a3006ab17b36809ad8009ffa189b6d92),(4,0x881481181081,0x1b01749e45324d8cd3c7ddac60e001a2dfaa104f507e80f7f800c2f90f45eed1bb0db3c08fd9eb6),(4,0x904404104004,0x11c5a3030602fa3e43000643b000118198710f8ba1da46d800b886ff7b6ddad80768b0000a2fa148d909b40a3a85a),(4,0x914414114014,0xa00c4138146d817666e2495ae6d89b6e9b6e9fa36ed30bc4735260007e77d2),(4,0x944444144044,0x60133f42be401b1df7a6030a3c0813aac00618ec666a52d1b76f2b0c7d0dbc45000c6cfd92d82c94bb7ea),(4,0x884484184084,0xdb250de6784c8180f8000b7fd910058ad8423080837ca9500351c350f36dc3e6c1c2ae000d67cc1d4d4d41aa),(4,0x707407107007,0x1b60000c73eaa007ffe8f9e6dc140297760023b6e86c2e1fdbacb619b218aa05d3b0028be646d82),(4,0x717417117017,0x1b024f17b96d4415c0028c74326c000fd7b53600a83eff12626c4c0fb0004e3ed66cc724d800161bd26c221ded6),(4,0x747447147047,0x37374300005e7ec9000dfdc89b001297fc6ddb36db26f286ec30428d8372051be003e4e0360081ce06),(4,0x777477177077,0x4c055e7800089fad40452e8633fc60000133791b628893466bdcf71c00192722603f4f800031efb36dd2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(2917896,[(4,0x900300100000,0xc1b6a6c01a89e000225bd1c5010820ea0ee03a09d88f000722ee00c80409b916c00983494db6c600fa700079fb04e),(4,0x910310110010,0xc01723d04ec015cfdbe49803eca979141b60f26e1da6e13237fb9b023000c5b8000308f26),(4,0x930330130030,0x76d84000b89c49f4e4007d2600040fc8c21223fc9dc20636c00b1c378a20013c7be26c0047af34da80aceb3d21d0c03c43e84a),(4,0x880380180080,0x43621459c903880ddc762dccb1a990db9205e0ef6d110011a2f626010ba73084d8940e300014a6c59b60034ff9a),(4,0x901301101001,0x19121fbe360930f59b64dd7dc001864f32d80586fb62a08bfa691844bb372336066b1e6319ac7001391841ae),(4,0x911311111011,0x133e4326c0086980007e3e118141b3984321da607d9e6c98300000425ee9d0c2e36816b05220051527d18829e0083b7a2),(4,0x931331131031,0x1b6dc8636c0452cc15cd83955f8000a1fa21b6d800f09f654360020e7ead0d80027f783830fd0000828f35021ca),(4,0x881381181081,0xdb00ca517f14df25a3b00859cc9486baa1ea74c8c54c891e1e64d88e489d2b01293daa),(4,0x903303103003,0x61a8bc0058fb0d4db003c50ff18c0008f7f62a57fa1800176f8b480001297fc9b035d93e6e9b6c80f9c00036cd08906dd2),(4,0x913313113013,0x188f9000020b2f46db94611ce0cce7bcac8019b73fe6d80060b3fd48d436000368f8a),(4,0x933333133033,0x3086b7c4edb060400016afebec303f011d3effb366003eb85a85189e33e0104b49f56687231c60002ad7b0336e0bf1760002ca682e),(4,0x883383183083,0x33ce860006217f2b01a87edcbe2181139f6adb02e697d01086d11b9b8002aef54d0394387004deee56),(4,0x707307107007,0x1a20d39b6410c00a85f663f23c037bcd21b6cdc2001449bc5361b4f2b37b62d36dba11b36),(4,0x717317117017,0x61b72a18001347f1f9b00363bf74d9a5798018b4f9d30464b6db14306c86c6c01a4a7d2),(4,0x737337137037,0x996d000a9cf9a865b4c7c000bd069cf683002665f44fa2f22699183eb780a3d0ffb4c3071800aaf8c320d866),(4,0x777377177077,0x236e5983e442bf0063bee1836dd36c005179ee50c029947b07d20021ce8bf4995e5b770a)]),(2889224,[(4,0x900300100000,0x26013037188c001f4fdb96460293e726c22e17789e6c012687c16db44203cc09edb3ecfa2e06),(4,0x910310110010,0x18161cf61b6cd3646b3ee6e6c00285de4cd96bb09cc6d8318300eb98c0ab496e6430000bc3eae),(4,0x930330130030,0x981b59cc46498297d00003defecd80064b3cdcc083f800a0784506009829e6852990015317e4d8300db872),(4,0x880380180080,0x8c860914d1b078186f30a10011b6b959ba143821dadb036dcf52469e7f6361ca002926c0a),(4,0x901301101001,0x436a56dc802474d3998a005a1180023379090b321b5610c05875f46a02273dca8268e8d8119e05b7000164f616e),(4,0x911311111011,0x3682887a9d08db730359b0075a4a9b68b0a9bf60d1800f38c3fa6db0078bf7cca00191e1806d801dce96e),(4,0x931331131031,0x430001583c93a79a002073fed25063c8bce44bd00bacb0003e4d31cd8025d6178991c26c2705cd1b42361f523c85a),(4,0x881381181081,0x140c0019ff920ded796031530dc71be510002c67e9c9b26c8c5360951f00067fe83536c0007defba),(4,0x903303103003,0x1b6c001e2ff1804ace000603e641dce011173d5b40c47630026db60000bcff82075fb007a3e0000c1b30d66c00c7780011d380d3a6),(4,0x913313113013,0xc017d2e55a2bfa98c109b6d4ae1863a1602354ff5440099a661a603e63a526313afd8081c15e005ece1042),(4,0x933333133033,0x1b600644d8164360670deb031650600396bcd37cc4002cfeb60841ecd10041e7c46db16),(4,0x883383183083,0x5036025aa6866a1dbce80824a03b97828ccbe0440db38f6e22ae7698040a9ee843010ccf52),(4,0x707307107007,0x1d01b065f08016d18765a3e630c000f5bf04449436e9b0348bed9a6db7586d800dfd3f66),(4,0x717317117017,0x4003d83bfe5b00e17aff2a1965a35721b2c16d3a1888076f9852db6009ec7c51004d3af6a6db46),(4,0x737337137037,0x26d0bb61c68ccdb64fb6c037b7fee1623ad1003371fdd9b617ff0ab95c836f008d2c0008adb0e90d8ce35fd802),(4,0x777377177077,0x6dbb36d9b30960c01231d8680af966e0f1284de5cf38800f743a6281dd77b236d92)]),(2987528,[(4,0x900300100000,0x11e11b6f9cd4303045ecc19315c9f21a1b600055c7c19ac1b236c001a87ca),(4,0x910310110010,0x559e8c1b39497336600d3b4126c0013af3e6cd802feb916cc4a8226fb649b011c9bedc2),(4,0x930330130030,0x362353ac8703410a2ec76012183011eb466850180016befc26c00301ff9821fd878cdc68091d8c4db2),(4,0x880380180080,0x1b097a76f906c23874001391f4f50c05347ed93b50886000b03e8506001360faa6c03c85edb1b6d92),(4,0x901301101001,0x100b8efde88602c9f474dbb36c001667cb36004561e06087f4a4240f6db53604f0e001f3f0a),(4,0x911311111011,0xb67f6dd11e060531cc19360131fb2086a0058735a4a50db91b0001b6fd9981a0f3644d82),(4,0x931331131031,0x113391e83069b6491b245f0c207018636534c0003fdc694010c5f50f2000813e19860211af4f6183600dc50fdca),(4,0x881381181081,0xd8014272b2046c531cb1e0065ce82800623eda260449f0004cdd14646dcbd3746c006def96),(4,0x903303103003,0x682c9257a22d00c739f2261583c053102f77361294ddefc78745e05d51f6c1237e98630c2f1e88301210bdda),(4,0x913313113013,0x401bc63bd08d851a727739b002edea1850022b1e0003f6e2446c0000288f67d1b0905feaf57302a8f0088223fe28048b90dc2),(4,0x933333133033,0xb002d3b90e8c601e008fdee460401091747cd10d0313b7f2f9dea181cfb267ed73871b00561bd05cf23065800970b4036dca),(4,0x883383183083,0xdb6c420035663e49b6dc42047f30e54b00c12515cc1304758c000d5bb0d81edd8003fda316),(4,0x707307107007,0xc17c300231ec7ed80022ffa3e2181cc36000a89711b2786ce3421bd20b180852c000e71841c9802e4f6d482ae5b2182),(4,0x717317117017,0x36000993fa2000267f342c06d54c52860003fbe6a08f14da3d7530001553443600016cf8a),(4,0x737337137037,0x4786c030bfc09b0004dc6f45d00ec1ce4736d99a94d87deaf428c50d27daa),(4,0x777377177077,0x1a06004d0fec4306c19df99a6268078b69d060738f7cd36d4c04e1c2da0c14c8072146c6de4f987a)]),(2930184,[(4,0x900300100000,0xdb2044206c11c94e6c9436ce2361fd00e50e16d88e5cc1b6ecd8fe43c0098dde801b2013805fa62),(4,0x910310110010,0x368ecb30005ccd144068e1c00163ec0a43a5a3b89a9ed9102b36e566d80bf4b7f55b6c1c6002d9f00242aff2300317c000a13416),(4,0x930330130030,0xdb6c131b590c002a65d090001e6deccc0326f0004debe926e6dbe4c20f7c005c303c8d800a51fba),(4,0x880380180080,0x43168c8c0027c8d04d8019cffcf2c5ba998000dc7c24db14839780b1860fb18002c2be52903d0c930dd2),(4,0x901301101001,0x500005e7fe61074f4e4e83a7f4c000b5ba187e9c03fdc0000b57fcfa6c017c0d82236000362fb4d80e4c137b87e380726c3f76),(4,0x911311111011,0xc43673060411dfd691f7f41813f604fe120f930902dcd0342dd7218a201101e419a8903bec00459079a),(4,0x931331131031,0x36c05d71bf44a01a5e071a081b00118fb61a7b081b7c9600312a4fe586dba61b6044fd5f41181b16c356),(4,0x881381181081,0x2e6fd00002bc799941ea10c007c3c7f9180186daf469006d9eddb6d804769dfa7360bf1cee5b22a4fa00002497b2),(4,0x903303103003,0xd80a624b814d92609e39ff89843f79fb11bb68000f974f9182a8c010b6a18986032c004c5591efb17b7d40000255782),(4,0x913313113013,0x186db4660d800505af641e7fb02610d4f328c25bfcc20c4d99c3be5304f16d354d8fe87687b572cfd0001d3fd2),(4,0x933333133033,0x400097bdfb2450c00971cd18de7c0000612fb5845ef0037560002c7d8779b726db8080f4b605360003bd1f6609f0bdfa),(4,0x883383183083,0xdb6015d0c7e1ac1b748cc362421065d732183126c510000511f49800190792),(4,0x707307107007,0x107862c00b05ec091be79418085dc66d80603d84499986c1c35b800142fc89b0b393800b213c2a1b05faa3752),(4,0x717317117017,0x1b6da180681c0015cb918c181cc238036fd862a001855fa23658665a3a50081fee6),(4,0x737337137037,0x4457218005035f46c1e2df6ccd820057888c340bc007737f1980019e3dbb36cc00b185ae6630303d5b7001633a12803b1b985a),(4,0x777377177077,0x30449e00f17bec8865601ba7081ea93680eb9cf598317d8536015ba1fcc50691bdbec1911b15708e86)]),(2901512,[(4,0x400300100000,0x306cdf0a2296480f923360ef407b6c0e1bdffe42182e8067baf23982b06002c9e41cc14c7d9a),(4,0x410310110010,0x253e180005a657ed602443cec85b981e731dca6c19099980085ba1082f51d0d930128f4372419c0d5b8001cdfca),(4,0x430330130030,0x50c018179021b66600d2dc4b07637dd261670c009efe336d826db0005a3fc18e279ca),(4,0x440340140040,0xd905977079480abfc008f5cd590007367da9b604006cfcba60109ec2ac0a48bb004506c98c300024af92),(4,0x401301101001,0x32024126dceb015b9f41a294e0006a13d8db7640073cfb26e0f353760d3a0000955f4b6f1abd2f02),(4,0x411311111011,0x258681c540690d3023567fe41836e14c7511300043cf70a6bb80025ef44c21a7c004159cab6dba),(4,0x431331131031,0x30b93cde843236ef91b5011aa4cfb91113e5e7a5303a6ea0469fbcdb6c4ccb05a316),(4,0x441341141041,0x6ce4c7ff42088da6413e18002a97cc4db848db6e0c3c71b108d0fc836c4c0010b7f2),(4,0x403303103003,0x1343dbe7f0a80f695a3dd9b6005e7ca9c10cef70250db611d210c8a1a2),(4,0x413313113013,0x17d3988b0390001591f2f4836025438bd8c0d09750f4dd00cd37c0009f7c46e803b14beb4d000b1fc001151f436c00063f7aa),(4,0x433333133033,0xdb6e6172e8dbf4400049af92089cd92460f78e3d8a8181ce000b5ba1236c0792fddb600e703db2),(4,0x443343143043,0xdb001c19f260c9da8324c80fcc00c7fd980adb6d59b6db182da98004a9c4986036ad3daadb29a8ce418a),(4,0x404304104004,0x201c5125fa360b8bb57c961e5fe871640e8e512768f446da230dfc000769f91832ee0090590d83e),(4,0x414314114014,0x1a001d4d1ed0d97e33600078dc6918045fe33601338fa1d363241ee426db381609f6093035de83018c1d80a),(4,0x434334134034,0x2c183b687e5500d5b00427c82a30ca08fc851a57c000558bfda6024f17a20e80003796000203fca15770017945f136810e58732),(4,0x444344144044,0xa04d3fa000037cf824224641ce98623f20ccd917a98008c6ee536c8db6d83500aaf88ca902d1da)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(2999816,[(4,0x400300100000,0x186db2515be86007221fc136a84b1ced300a37c00062fc46db464c019266086033aec3a),(4,0x410310110010,0x307fb981b003cec3e5e50c0121b5f030c00184df088051180284e50df7c01426c122000779ee61802e81fca),(4,0x430330130030,0x36020df6c8d909f8905cc3bced0275f6c98fee8db62a362e6c00a21ef96c0163e079a),(4,0x440340140040,0x4c0bdff6ccdc0e1c7743a41836c058000419a02200101f62d39a4f9bd2cd8575fa1244ed8c1dcc00ae59b08e),(4,0x401301101001,0x17d9c8001df5e223001b4acf87cc230ff00055c78c44c866437462db63aa66d0d303223e30040f8dbc6),(4,0x411311111011,0x60d80e1dae8f30d800dbfe5200683d0fd6d920c91d00096a01f2680dd3b0dfbe25670022967f04da2),(4,0x431331131031,0x12001b5eb0002c8f19b6daad80f60d01073df9a30fe9a36a6cbfcd0c000419d20979b6000db87e98028e6c12),(4,0x441341141041,0xa240044583a14db00a3c7fba10d89b213edc0023f6ef4d806e75cac6aae805bfb25eafcc30dabb9b0c304d7c3e36),(4,0x403303103003,0x8c239e9da6c060040feed9400ccbd8d10011c3a83a6db6cc8c0738175a6c0005d1e69b36),(4,0x413313113013,0x6c5f6c38000b11d2cb36e24a1800078df06d8001aefa336db74b014329b02904627a83236df2),(4,0x433333133033,0x4836cdb600d895ffd36c07741ef59b6b536de91b0020635e8b6db702040e),(4,0x443343143043,0x36c121b091fd47130449ec0004fde4403ced1db205675ef1941b5d1e155d6e8121fce8e1b6d3a52),(4,0x404304104004,0x363200f63c2002159a406c430098d71ad8166da84bfa805d060012073d32006a7cf30366207321b830387bdb2),(4,0x414314114014,0x403173a18a4de1c003f4bbc936d90d63f324c25c7324d801e7a3fdc907e28010daf6daa),(4,0x434334134034,0xc98bfa3611b30c25c80b741c002d9ea5436c46c085caf8d4d8003cb5e458fcc1839ec000270e425e),(4,0x444344144044,0xdb000371be86db261b606d8337f761d360060779187405559c1c2a6db646c01e8f57ca)]),(3194952,[(4,0x900400100000,0x3602adc6868ff645025c5abf20261757007ffb90010a3e0f0f6da7b50003cef686db0005f57f2cc05a7e0003565f84c4f007cda3e6),(4,0x910410110010,0x436045418030fe4299b6c136c1cc645bc00325688b027ef80063ae80880053dcf45804297422),(4,0x940440140040,0x2000366fd582b13ed1e4ca450df21e8406e1cc0013fec1b88db6350cf240099fc0163507b1360166e9f841fe),(4,0x880480180080,0x350c9d06c074e7a5b1436c3a5763d00d0601135ec424616f7800f9b4158a913800545f462628303af8005e6e886dfa),(4,0x901401101001,0xda060f801171e9820001fef466c2a1bab421a1180aa9840c9311a1fa83b26d59c3093b90d0d848ce6fee9e),(4,0x911411111011,0x11b7c4dd26052bf6e60651bee4d800024afc91807de8fc936c0048493e6ed1bd2c7a802),(4,0x941441141041,0x53aeec3b4c223eda81a4608247ff6e9cd7e7c9b6cb0efd80007e35804a1bc662d898027ab402519a30001c7fb2),(4,0x881481181081,0x36db4582f0f3066db24db3650c04d7682c50a49036c537ce),(4,0x904404104004,0x1b6d89b40b852f947f918f2046a680f1c5e415461bd26d9cd95203c0003c9fc5db6dda),(4,0x914414114014,0x13eba3436e13600221ffe5b004a18ffb6374f0075dbe8176c0194fb648c000332ff4d9a),(4,0x944444144044,0x136db446082d436909c28bb1c0009f46c222e2de006b39d2985ff1c00273b9c362877d8a218036df800013b3c590c09171cf06),(4,0x884484184084,0x6c7a5b5cc8db13c52e42150cb67ae001b6bb0ea8315647800400e82d43240260d73f000474d4351200015b300005fbe4f9002185a52),(4,0x707407107007,0x680020a34936c130db76801902ea3ec44016098004086a008436e50cde21cc443f0fa718111746a),(4,0x717417117017,0x540236093a14c361f69add41d20fb5f60e936055d6fa624d8ac11b7b0d4c47bee800b00624fdea),(4,0x747447147047,0x460131f1b63d25c874f369a201f52d82b7fc20a72689800124f9b216cc1b6d591fa),(4,0x777477177077,0x871377e75035b393a7472b6db26db97a67e436004d05a018183d6a089b76c800196b50b6)]),(3293256,[(4,0x900400100000,0x41231a418b60b39380010fe8c980d715c82880166c6100285f2fb6f080e04fb0e6602e13000599d4b45eb64396),(4,0x910410110010,0x6db6eed800126bd53691a09cc88600392f9333000622bbe0306d6afd87288063dbdf1b02a0c3dca),(4,0x940440140040,0x26006ab7b235063e568682900e04c20c36c34b363ad1d5d900024ef136db66cd8028d04fc180503fd82),(4,0x880480180080,0x7e1bc04cb68ff26dcbf50c001999e46d812cef6088b93c8795df3c4d11733131f21ea),(4,0x901401101001,0x60ff7802335e0b6c18c9b21b3725e1e009733fa9b66f7973da613b6e64e6c0474c00174738a17218a),(4,0x911411111011,0x307cdcdb14a700a26d0993809d9ea69a6d804e1bbb169b0009e0af35386203b8bc00faebc5183023c9b78a),(4,0x941441141041,0x5009fda29b6dc26129fdb1180173740000293f8443000f87d56009c7ced32224b61a7136dca),(4,0x881481181081,0x189b80449f41160051bfdab362029068420224f6d110075c7b66ea016ae8d83306f9bd431551a842),(4,0x904404104004,0x304a3ed893148da73dd239801801de743b4dd012e165fc8056c0a6af6fd9c98002b8bc56db76),(4,0x914414114014,0xc26056003551c81080060dee110d800469e0000649fa60d69b0dd20007572f15b6cd8204f209b0a1ad8004e3e06),(4,0x944444144044,0x120c46c747608a297e3800098feec6020a07000017f7c9372e6198fa0000a75f26c0131f3b36002b597b94eae0107de866),(4,0x884484184084,0x1b60607c068c963790689430c3fbe866db0a5951f41d3601e0f30b686f5980171bb0b688347db3a22),(4,0x707407107007,0x230011e3bc9303f776e9799865980080fd876853d0c005e7fb46408016d92a1b240aec321e2),(4,0x717417117017,0x61193c0083dda03500ccbc010e0f789b601276deee081800e477d5d009c0b3c9b822025841a8807296002f3d86eb013efdd2),(4,0x747447147047,0x41f39900002f9f030977f4689b6d16dba48c022e63c51f67d0000c2af87e179eb80f45dd79aa),(4,0x777477177077,0x4058ac00378d143fcdd1ea86c000f0dfa700a2ec79014200134fb028180cb940c9b020d77b50c182)]),(3162696,[(4,0x900400100000,0xc227ce8b72803d0c8800a2fd90284f0371e13dbb242ffc2dc290070a7001a6bb0e1cd80102180008f9e660ae5e0004457ea),(4,0x910410110010,0x6e01f33ed0cdb014937a1526c05007ab600783d1da60674580026a6c088338008e11f62d1faf7a0000882f53010f3edc2),(4,0x940440140040,0x9b830d07d7b46e9181bde846c0743f40480118fb666db72cde018df7c848407a8336),(4,0x880480180080,0x906004fb7ba7667cec00bd2d411c50636c9086419135000428abf5f360064abe6d9896),(4,0x901401101001,0x86c886809140c05a0d8000aef61190c1f8cb219243921099fa58ef8e004f5e6ccd903480c7b502301e1b000947983e),(4,0x911411111011,0x11316d9d091c201483129c006bb8000463c82ac30834afb74a0089fe0011ca7f9606d5201b67b824d1aa370011df8e46),(4,0x941441141041,0x18838fd04b251f0117f906439670001b7bdd40050b91f2918018d1dc4504a5b716436e16c0133780002fdf56),(4,0x881481181081,0x34dd18618a1c00675e894c0c9dfb04b04d4c20e49b279b4db635fb02a91e507b30449cdbba123606ec12),(4,0x904404104004,0x3008dcb426015dcb639301a8fb6c625fbc800016e2fe66c026f5ec8d851ec874a6da3327e27c82a),(4,0x914414114014,0xda2447fdd398dbfc48005a7c6f28195400025e63ed201dfae11206e5208ff000738f626000dc19f36),(4,0x944444144044,0x26007203c98d8b760d11b21200406a86db6c82c9f800977d0ea001aa8fc1b222),(4,0x884484184084,0x3639f8ff639cdda368f3623f9400456d3130ba558418d0c07d3d42925026db76),(4,0x707407107007,0xc04f1e8f126b404db130581fb34c67abb4006db065d91ec726db03709a7fa7b6d452),(4,0x717417117017,0xc013ba6c5b300761d129b3fec9d8a303bcf6e821ff607aa8b38004cfa232004d6c902160c5f992),(4,0x747447147047,0x329ec090c0628119445b46d6104120005cba0a2315b6d930dabe00461d095003497b04e),(4,0x777477177077,0xdb702191110c00c0e7f5a272668054c23345e8a981c2bc86982b83436)]),(2885192,[(4,0x900300100000,0x36c4344ecc396c19acfdb7736dba10c074791f4e1000271fe2609796fc0db0fd5bb014db2),(4,0x910310110010,0x1b60e460470b6c017ee92c501802b800320ee0176c031688fca230006442f92d00200030001926e1cd30014b7fa8ae780ac1d83e6),(4,0x930330130030,0x9c16a32b44300d3bdeb0d00011f38990c556274374434c860449036831d0ae92c004566c354ca295c206e5d83393c0013575a),(4,0x880380180080,0x36dd10cd3600ea56f276c1848c003c96105265c50e003e05a19150392019078013bfc0001bdfbb1b08c00d47406),(4,0x901301101001,0x11337f48598a46001322fc87c5f60000240fd4c128f86011b60c004c4b036000208af35b6dd2),(4,0x911311111011,0x8dd8c36091b6002ed9bf24001855e4c803e1fdf980266f2024c3358f0a40cd63a12),(4,0x931331131031,0x31597f36200d77000b97120259b00a9b1a7bb0db664000341fe2507782f001ab273948802871d189b99d7f573e16),(4,0x881381181081,0x810f8d00880e8c136c56c008f5a428142e8f1436fff5e86a038860052bd3cc0a179a2),(4,0x903303103003,0x1a60918005d83e56db60004c7f2a3748c93903c1de3a43e08001144fb223f6d8000c427da),(4,0x913313113013,0xbc0f00a22e836db2085b6c005d637f4a36c11c48e0000e9bcccd9f90aec199b6c1d32de42bf369c6a600345f28004781a0f4d60b6),(4,0x933333133033,0x30725d18218336d80008d3dd236311bdfd09b6dba460016a1f0718026c7650198bdbbe81a),(4,0x883383183083,0xd8015953c0d80bfee97e3f360beef507642c0b750f4740736e11606f04005bfa12),(4,0x707307107007,0x1e25a3132044da0da5c002123638db61cb06888a0c000481ee99e8b61d415120006dbd0cc3808e94bc862),(4,0x717317117017,0x136000edbcc465e81964324768d8688e04ec2d943d2329e8003a83c12341d7e0e8686dba),(4,0x737337137037,0x10429d803feb80003e6e24c015220578be6ce4ee744300325dfc980695e7cec0aefd9240923d1b136d82),(4,0x777377177077,0x136e04996e3d70819a2321326cc853cdc82001184c0012b34c4c8814580013379072)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(2983496,[(4,0x900300100000,0x3873063a868801b32eb01b36dbd34c54c0b9ffb6e121b6db3360de3bc001a4be9860f3c7b6ce),(4,0x910310110010,0xc03c2f403684e0e50344a905d1b93604157f4fc72000e436e987cc655d0000664fb0968ec000044e7ca),(4,0x930330130030,0x9b66400062be8984b4001583d808a1b695a1801e26fe94806ca700033fd04c090390043fbb0a4a0d9a),(4,0x880380180080,0x4600305be8d8af4000028dfc79a41c306d8b308e1e40c605f8720d51180e59940499a),(4,0x901301101001,0x6c1a64d18c03f91a4a2a03e76c01cdf8000396fd9984dfbc0001181e261669801176507b020000c91e2506d8a),(4,0x911311111011,0x286422000297f4661d75e00227fe26d52c7346db6331e8c300068ff80515d0006bb83f36),(4,0x931331131031,0x9bbf0002057f4b33e019e7432480156bec08c1d69e8f53600b760f40d5077398053f6e411040d80004acffa),(4,0x881381181081,0xdb666c00176fc110037df6e46728d41d240b70f6d4d8ac86b0003fadc2fc9b7cdb00aa0eb022),(4,0x903303103003,0x1092b0b0e7002089b0ecd85748d80009e1e336001337e6f371301bb50e484b4649a036879c989fe36),(4,0x913313113013,0x118004fef045fad1aa604c03eb052d4125e564024dcdf7e6ca06910fe4300019cfec605fa7800163fca),(4,0x933333133033,0x1b00cb21fa20047bffe8c0005c09e0d0464d9519dd600008ca73adb6d8bc90c1515d7411b019cffa802),(4,0x883383183083,0x6daa40b6338006546a129b469ed0dba3921b35865e6862432315c9341300c5bd812),(4,0x707307107007,0x6a09fd90cdfcbdc7447c436f9b600ff9de095cdd0e1300355741b3580a41b72e),(4,0x717317117017,0xa61a3038b1fe8928000176fc2350ce004fed60511805ef67dd342047c74106eac866879373f31409cc1ea),(4,0x737337137037,0x518c206cc80bb1fb069b0d50dd006d82bb7b46203683e000a2fa182019bae0014c3464436e17a31d7800bf4e872e),(4,0x777377177077,0x6d351ce438101fc019fe8a9b6da2d80595b1e8c36cb8a41768c9b4a41e002cfe0802981257d82)]),(3053128,[(4,0x500300100000,0x306d12ffb60000a57dedb00032f3da8ff3222c3540141906c2a60b5772808200264f504502bcfb70a8222),(4,0x510310110010,0x630d1b636e006ab03ec252c1b748d739b7480567e6e4600222be936c0029abe43f1c00dba7aa),(4,0x530330130030,0x1099ac0ae7a832102b50002cdfc8e3ed99c001bb74948c8c819b2deb6db6f9405ccc0048ee40036364316),(4,0x550350150050,0x36003edf336db544a9c009ab4b0903c1804956b8000231bccc0b15f8004025febcd8050ef21e4dbb6),(4,0x501301101001,0xa0017275c004540c662ba99836eb6d988f8906c5dafdfa82b9b0074df7e20aaa39d2),(4,0x511311111011,0x31d8f74d4a06262539c34dbc1a86dea31f75cfdc10010afa22400c11d008851e02ef6cfa08006840f66e),(4,0x531331131031,0x506cc600123bfc29b6ac0100b0801cc3fcdcf880098ffdd27168950ec298a98b8003bce836),(4,0x551351151051,0x40c61b472501e912ba2130c0891bd4104300557a87b36c003cddf0110370caf200b0f29e94407fe3466),(4,0x503303103003,0x3600d0dea109b011d2cf247b0720ad885b7801ecae92940946d031d7f00033fd154c0026b7b04c00109fd2),(4,0x513313113013,0x6d80311d04db64850002c398000ff9d156c0e8bb503762673d40d2901110009073fab6cd55bb681aa),(4,0x533333133033,0x3fba028011a68f5a86c001f91e2403e8477320e5aa6c72c0acc6889b02e1358154645cdda),(4,0x553353153053,0x404db96c408c010567fa61a23e000517e850600488fb7661803a4b7d2023d2ec329b23e50740adb1048b6c3a),(4,0x505305105005,0x1436e545048c3111016dbf1a326da605bb4b3378bc00a61a8725266c36a41efa0a),(4,0x515315115015,0x181d5f317a36db566db686140fd1a3324827c000a07e5300495f502615dfb002e9a0f8641b74e),(4,0x535335135035,0x21b60944260002c3391c410d35303aa7a08d864920ee8b7236e601bc01e0bc20c443002183f1212e8e6),(4,0x555355155055,0x4370c23df50654001057bed600fa1ec3a2c0004cdfb81831560dbd36d92)]),(2897480,[(4,0x900300100000,0x990625c00219390236db72901c6b9d94051cbe00477d3e6e602abd00d83df3b089b0003e6f6a6db86),(4,0x910310110010,0x202b2f00083342504689b6ca156573c402d1ea0c98461f00eff3fd96db769405b2ee4336cd012),(4,0x930330130030,0xc3293474b0186fc01181d6084c427d801b4f8000267e530244d8006f2cc2510d800de30001aef472db24c1ca5a09b043ba14f86),(4,0x880380180080,0x6c142238d311e0047acfb79b583159f357bd1836d1e63c2fe5002db373603641d14db66eff875066),(4,0x901301101001,0x6d3336e9cdb6dd08907817b43446c4db0002d0ff47400950f289617004fcf42),(4,0x911311111011,0x97b988828353600cb7000275ca0f15156801b7843e8cc20270a860054af43a082023de5a12),(4,0x931331131031,0xc64d7464910ea0f54c288bf4304c2ca060018a1d15a40f7da7c2b6c0014a7b76501968eb5b03ac762),(4,0x881381181081,0xd800c8fc146c006d5fcd36c000175de8b1089f9dbf23228800914d42910db46db0014bf82),(4,0x903303103003,0x6dbe236c06123445a6db3db6ea66fdce536000683ef8d8004f28f266dfb8afae010cbe76),(4,0x913313113013,0x180ca8da0f05a790d536db3361101da83a8449f300024afa8c1b00838f800050cec3336f0c04ddee26),(4,0x933333133033,0x26329c5d1a92c7e88cc2d03600087f903531820ff80003fef0b36051f2d4219800d9bf2461801d75e8b14d23218a),(4,0x883383183083,0x13000addfd3601e63b0d5301b30d108f77324689e6f5140082931107fbed08db005c4378a),(4,0x707307107007,0x604847ed9140b456c0025274bcdb1231a951b4128a63f3368c1157b3736000fd798dc07db06),(4,0x717317117017,0x1b5750f360b95fb66d924c372321d21b93a1ba32b756c126800e7cc001b1720af4180193600050ba32),(4,0x737337137037,0x42fd0c8d00f75f7b009a032e49b1cee80aa65fa626c0cf7b0466c7dc00679a1a66670ffb03600eb6bda2),(4,0x777377177077,0xf205d26c2980df390d9304b65800591650291b000641ea96005c9c00c2f608470e41a311b6f908180b11a52)]),(2995784,[(4,0x900300100000,0x6091dcc546c000bcbe89b6d80001997d9b003434f86184c92b0174361f36800015b3d83c1b7e4305b3802),(4,0x910310110010,0x3026b0e001fed41890387a3e17464d801d405e0b6db64a6d8000353f81b008e67f749b0028bbf0aec390001307fc6),(4,0x930330130030,0x4da1c91c6c19807487b060aa3801bb00feab6008c0fbf6a01ed70028bd4216232ee64986c0d07d3ef245d8e6e501a),(4,0x880380180080,0x36c02cf97c96db162baf434430096557f2a0027d68eb6003fa7c1db6e9101f992a03891eec22),(4,0x901301101001,0x1fdf0002a2f89bc19f9da726088bc00451f89b3e42bced3081f898ca016d80195bfa66c373ebcc4a0d42f8698c742),(4,0x911311111011,0x9068c5a6e0ea086c011fb7d310f3ed89a6821e026f5d08c67e6c4c06cc7b3709ab4110bb86002),(4,0x931331131031,0x24131193bd06e8b000075607c3f6064d700077cc20b78608efc865e43163637801797619b8872028718470b4c0583c7452),(4,0x881381181081,0x186c04c58c00020ce27db031e797fc7a602cffb02862dbec53600315f911a8879b03acdf4950c0608c004a6e866),(4,0x903303103003,0x13d9a31364f53600012f7f9b6c9903c1f51de9137218001145f09300a29bee68000be7db36),(4,0x913313113013,0x130102fe7d06918087c735660014a78a2181d496866d801d73b0641b4e8d998425c812),(4,0x933333133033,0x1b042d86501903533c82a6dab400ce15ef5300b6d7c8118039f3a219360ac1a597a7a),(4,0x883383183083,0x2102e987e883047421b749bf4d3436d82c60e09f2),(4,0x707307107007,0x365820400097bd14c0045ef251b34d8059e13ec4304c13727200b4812),(4,0x717317117017,0xf7ec0176e00059fa520140ea12e4dbd10c00b28bedcda015f9d6a1a8d643a83148a0140dc0d872800fb4da862),(4,0x737337137037,0x1b6db668024587db360064f5f81666c344d81400e7f11fd855896e0a91b6a6d831e4fa02),(4,0x777377177077,0x102aafb21307840490228ba04a0029993c59801493e50aa3007eb281d850081032)]),(3196488,[(4,0x400300100000,0x8009d750336da342e3ebb9ee53749da2b4db030123ed87662723452480a122742a),(4,0x410310110010,0x1b7b22c3c7d04db444c15ba026c2853efb620b1c50b4d80647a12c103f36084f7ec3c4c1ada3a84a),(4,0x430330130030,0x1b6cd6c00f393e5232e80085cfba48ec0805a86b36d8fceece92460714ee806d00e2bb5006400485cf36),(4,0x440340140040,0x30db706d171b4fc2024d80039afbc10daa980b32e5000a70f801c2afd29802db3d93b6004549e4e),(4,0x401301101001,0x58fe8362d00a00e8c91b3595157422c0257f208c214720e4a015f3d1993330c7ad856),(4,0x411311111011,0x1d8761b6d458208b6bba096805072c00113e94c88b9b34db128604634de41d2281118a),(4,0x431331131031,0x20885e864817c4b99a50db60202d59ea12a0266f01804fdfb7ec0109d800649c832200e496a1c61d5e800098fd82),(4,0x441341141041,0x3019d7281035af506e9b0374f386c810f21b210c013c01e48a1fc800119bbed19734000428fc1b6d02c189cf1e),(4,0x403303103003,0x1301c80f66f300245fe4d6009367202a2396b840cd4d49874beddbf1a27e430001097d2350e00631afd2),(4,0x413313113013,0x6241b400004607e3f300163decdb63ef6f2830c59ff46c99b01606d0432b48728193900774b4611b46),(4,0x433333133033,0x106929a0181d75c83b36c03a6c1fa9b44e4c20478503000b67f0db0421aac372b9a80a),(4,0x443343143043,0x9bb36054df9400a28f07003ad8721b6ede50c9cd67000315d04c8eaf802bf9ce111bd5b6d8862f7a32),(4,0x404304104004,0x36c00ef87ba708c47422eda0753366db536db261221e860949c842),(4,0x414314114014,0xe505aae41d47eda87b36d9b6c8298171cc00109ec43612d7db8500983f646ccebae000b4f436),(4,0x434334134034,0xc07d83b305db568eccc0f2cdb000539e61c46c000511eef3612d96790444001447b24c0293f6a46e81a0f0fc87a),(4,0x444344144044,0x36fe00087fdc131fb7421801ac6f37edb6ed36cd61bab61fa1180e441d08227f462)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(3294792,[(4,0x400300100000,0x40125dd010696e8b54069e5c010c1a37af093bd438903605a0395bed08094ded9a),(4,0x410310110010,0x8c9fa474536dab2836e88c005dcf14c11e668010db74cc4da8ca013500c9eef472),(4,0x430330130030,0x60fa1a01a16ecdf600d4674e4f000ccdafc38ff6c36662ef674036df26314b801e07d1084583f64e),(4,0x440340140040,0x2836a6db442006810cb015604a3b0488601229d1eac9e6cd141b51da301067366e),(4,0x401301101001,0x205b7e6c11000d55a82a8270bd41814000617f498084d69e2018f7d05a467f556e4049401003ff472),(4,0x411311111011,0xe21cdf9b81716b3a2a6c05a603c543c088b1b4166c01073ec04008d5dfa4d9007ca2b4366c126893416),(4,0x431331131031,0xa002687dcbb649661b84c06dcfb7691b600438f02600815d31987b96d19a800b94178a),(4,0x441341141041,0x6d822934f002a30d05d00608f6d1b6006a3a81350c0c089f98a2180636d894215f90f6),(4,0x403303103003,0x1b60000e97d96db11bf8ef4bcc0168f5814948343536da2c13378027b27f5e4169b1a3918009ddf9a),(4,0x413313113013,0x848e6dc9370bd008c37ab0cd7300099b484d9f93af204512780b67c80d286c0c0cb7d92),(4,0x433333133033,0x6db7098181657b6cd402e6720d96dbc66c001a17918a89680a8981959261394655a36e5e),(4,0x443343143043,0x104ebf307120018a1d318aafd000f35ffc650466db4228326236b6001645c84133f301132c79a),(4,0x404304104004,0x10c8adb3c050f61099ce1b001c3b682598007f7da0641036d8a9b3668b247f46a60043fa812),(4,0x414314114014,0x99b3003e4f788801952f40a9b77180097df4188768b2bb4c360024d792),(4,0x434334134034,0x141b662e923d216d8a0966c19a6bed03132524c02807ed09818261b1bf14f4636dba),(4,0x444344144044,0x374037e61a12503066dc1bbac866cd818c47a3c60da2b360111e9feca01bc3736ee)]),(3065416,[]),(2789512,[(4,0x500200100000,0xc90316306688007bdafc3600a38f60001b178a28360a0007a7fd499a600ce09f06),(4,0x510210110010,0x61cadc00b6ceb200d946bf6d36cf4f63a211803e4bfc111bd66a8d90c59020d2700012772a21827d7fa0a),(4,0x520220120020,0x18601e826356483a03f0b11b000d4aafaa8c91487c00020cd392009c673a8d8f08c75a813e60d82c00678e840206063b2cf62),(4,0x550250150050,0x306c1a0810fa3980eb35bf37e81d47314019db800449a0b1c0008fb07c986846c384218693d8e530d08b2192),(4,0x501201101001,0x40159b34231181d1829b6e90c01197f65300dbcba82131b2113ea80f13601838ef365104c7d02a),(4,0x511211111011,0x1b6c3504b80005f3a00a000133fb269803607b530864fa014c269f2800c137538000c47444d834b4b0017c1d05d800c2fd82),(4,0x521221121021,0x106860c00531e90ef9a0072101f17cc3605d6983c8db62e60863f4632353fd2e94356d000d46fd0d6a),(4,0x551251151051,0x6dc365a06d1fa2185c0084e07e50c183ea180983ea026d8c731c0016b6e0488c0006947f1b225bdda22),(4,0x502202102002,0x3602b80bec9b017d05af879883cd25906500557a33464db6d074b7a5a073873366279aaea6),(4,0x512212112012,0x82a59c00f17ca01102b13ee8028868284692b610199e6a9040868c16d9a6c863ee0647496a00fb5edb2),(4,0x522222122022,0x1b2200c5fdd336c4ca187dfae0025c01f35b66aa138d104002c370000e3f9d2241eb8005177fc1e906dd2),(4,0x552252152052,0x1bdf360b50c08153061cb0200044ef7b2db00883a8231000892deedb604626779a),(4,0x505205105005,0xa1a336f7c763cda0b3423404c362287ed037ce6d800759bf5632c1600145f4336017238001a3fa4c2fe7c80a),(4,0x515215115015,0x1b7ea002d3fe5d03659c4d0191b7a128004fcf202e504fcc034afb010c001447e2),(4,0x525225125025,0x43406a31f8b98001c4e80d0930cc003707430e45d87a96a1d800e8523d8db34d83110c002e9794186d9a),(4,0x555255155055,0x3207c3df00038fd05a0991fcaf4c1313e862322736dd29b20ca8fe8861803c89fcab06004cb600021475b47823eb773a)]),(3162248,[(4,0x400200100000,0x30ad438f62f6d800102bd5e685991f00167fe8c6c43cdfa59b601291684224098e86001732680cd9b714b00019cb809ca),(4,0x410210110010,0x280005dba29b020f3a926e84081fc206c19b60004143c0c1aab003c6d405a54eba54eb6),(4,0x420220120020,0x6f11808b1f956c00e937c111856297000204b4268e936c0572fdb2a0090258f14c0165b281cd805b873a),(4,0x440240140040,0x634acf79300234bd1c8c0fefe002e19ccc306d8b50ca0c818a5f6e92d5e609142a),(4,0x401201101001,0xd814e3fbe0c77d0d13601981e616dc081392d0108666017e1c00285d1e3cc1b0d0fb41a772015878e96),(4,0x411211111011,0x11b6dc190588cbb9b66c5e1300213b99b9b20539e1fb16d808fe0f6bd3014dfdb336c005e5f74e),(4,0x421221121021,0x26c004e2fd0cc76b5edcb204842d20a002c56c426c00f933fa3604ed1ef9f8865d495b9517ef00465e3e0e),(4,0x441241141041,0x24c6aa832698918755222e74d82e0ee611b00756df9be62d07a0001dcf9246629e61224da0b6004e1d85a),(4,0x402202102002,0x630cc0000524f05418072ec001a3f705fea00fc78007c83d9a6d5340806e5edf8b0fab33037b2a5ff001ebba812),(4,0x412212112012,0x8141adbe48c1fde7403039b380088af2069b02e7e7a26021973b10986000da7ed6d85b33fa12),(4,0x422222122022,0x1138286c241fade8c4653b0d939b70c817a97bf4cb746c536c081bcf7095ab9d2),(4,0x442242142042,0x2047c79c1b6f994000903f0c1021840ecc0c31f78792e6cd0077f3a879a86fde),(4,0x404204104004,0x1b6dbb21b20aa0927c80a6d394d8dc716000611a026c9c4e75f20410c9a00012e3dd24cc769f402),(4,0x414214114014,0x803aad43df6db15b00fa4c000ba3ac8db336c43bb5e283974a38245e804db236da2),(4,0x424224124024,0x26002877f018360002167b2614cf60560f1746a9834772f7e6c212f300036373b36265571d14d83a2ed1ea),(4,0x444244144044,0x4c049483ee4608fa5d3d231ef37acd80303bfba502733fbcdb6c99c7939c42872)]),(2703496,[(4,0x400200100000,0x1b6000303f6646c182c56686d36006e93f0d943e27da918d4cad1f1b07045e82cc59ff8019373a),(4,0x410210110010,0x102c63d1846018d0ef77e21d9b600cb7d9b36db60506fda11d65ef90173e6000a93f62),(4,0x420220120020,0x10999cd16db34db6d910b054fbc610a700f779a120c004faf74801c18ff03fbed87548b3a1a),(4,0x440240140040,0x36de9005ba79d94360001d87db30000f9bcd186775c5bd4db009f86fc5a0c00267beeb079b6002b3f6a),(4,0x401201101001,0x8c0000ca7d0986d35b80006fee978905c8049fc5d874da24080b50e36208d43980ff65a3180cb5a2a),(4,0x411211111011,0x36038f8610788dbe45b7e62b6daa6f1b2a8e000298731a014009b02043c001488d2cd805d41a1a),(4,0x421221121021,0xdb6ec906dfb36d419035730049ce84918007207a2c80066b1e405391b865a37c90c1ec07800118fa2),(4,0x441241141041,0x121c2a380095fce5880267bccc21b0000b5dfa20098fd8a95b478037cdf38c83030fc8000268f9a4020ed39050871e00c3ec000565a1a),(4,0x402202102002,0x1400441f504362c5878001ce39dd36001ab1e0c400419cc29a20e436c0db00047af742c6f801997e2b600112782),(4,0x412212112012,0x6db679658f9d8068dbdfb109ee4c00792e07d3000b8dfd193040f63d8618a27e003fda8314413bcf0017c3b0a5b0a2b8e4c02a),(4,0x422222122022,0x1b6144ad03443203bc033a2d10416e4ff4326500da8099a1330055da3a433227dca4df26c08f8c1d16e),(4,0x442242142042,0x9c5e8eadca451e60cd23004e6fde2c0f6078000b6fcaec57df3622d3e0009fbe1281e000203fc540018b9a2a),(4,0x404204104004,0x30741ece3fa2946db61115e3e889860b838c00062fc890c049da1a620000545fd8861e52c6a06fa6cd043a276a),(4,0x414214114014,0x1b63f3fae000263f3b6c28751d1e84018d7f010000362f466d9f42f800c4ee8f502ef74608d6de009d780db0075757b2),(4,0x424224124024,0x30071ad7c1a43f9d36d8272fce236e9e23501b7b2409086e14d18424c2cd30d80185ec2a),(4,0x444244144044,0x400d8c6f95806ac76068e0c0db60038fdff91852c52fbc2004c0be5c864611e7cd92)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List ExplicitEntry := [(2801800,[]),(2785928,[(4,0x500200100000,0x9907c062bc202684708206c00646fa120db6e5b6dc2506acc8000a53f07000355740a),(4,0x510210110010,0x14303637dfc18ac1d0d926b8db00529d8920618db00023d7ca655456c1b4331d2ffb16),(4,0x520220120020,0x143600936bff36810e02ce4e07f982abd438460002ddbc1cda666c0240efcda6da9b6d39548bf3a),(4,0x550250150050,0x4368b6db74db173433d88203d1b320826101385cfa87a2368b60f3fbfdb16),(4,0x501201101001,0xb8fe013f3a6aa0008123fd3634025e6c32c7454f0008f134e64437d707a3930270a7d69b6d90802837992),(4,0x511211111011,0x1b005d7998126d4a352d80356e64db629b214c1ea4830002987d20ccba24800644f6ce),(4,0x521221121021,0x2140477e1d89b17fb91a11436c59b6cd60e39f0001b7fba46054680fecc179fe0024f5f8a),(4,0x551251151051,0x36dbb24c5807a3e000326e96611076008379eada14c3260007fdcc20dc385c4f602960d8b9b09cd721e2),(4,0x502202102002,0x1418002afff0434d64d03a73f3a7d002b05f64a8003f66c02781a345d84581e9f001116c3e48cd61e0f39b2),(4,0x512212112012,0x286d1a6c53605b26f6308281edf64b7b1f55d0f4b36000adefb7472539bb15a36c1a),(4,0x522222122022,0x6c815fbae806c004db792256700f4da190b805c004bbeb690583d0d8b68602fe7d933213b700208c713a180163bbdaa),(4,0x552252152052,0xdb649b346f8fcc503abd0000191fc24db836dbf480c5cd430c01517dbd6),(4,0x505205105005,0x1b1fcf3b94c0099bd9a49819b913a50436748a5e436c95b346ed37ef26d92dcc30585dc803e),(4,0x515215115015,0x364146ec91dcb690322a22ef9054a1b6ab00131f8336d1704ca1fe47a9f000a5fd99b08b6a39b2),(4,0x525225125025,0x1b98c8f1a3a38fa1b0dea3fc3c009fb624d80fb3afd5640001737d0db23e3074a7e4da1b140454e3c6102a),(4,0x555255155055,0xdb6c000203f90d5c6c36dc26db148004855f29b0659f6ccc0f87d05f4c03d7700036fe2604cde0016e1fb2)]),(3228296,[(4,0x400200100000,0x6c01cbb0002cfc2096c01b373a61b64236c88601b7e0f136c05f9fb054d803849fd94118e746a),(4,0x410210110010,0x6c0af1df69032dbb79277a1733304a9747cdb8a3e4b50528600225bdea322ba1b111f3e),(4,0x420220120020,0x200043afe2463145746735a2b600396f8950602ccf68980518e33605be0e864933139d399867f90d92),(4,0x440240140040,0x302f8cb5007d835a175a468044b41303f5a22401302f646db0018dbdd26ad90df18027be80e),(4,0x401201101001,0x28646d92230e80004c1fd1b616bbf58414e602f3f4024000258f14cc69b204a5d35f6a),(4,0x411211111011,0x1844eb0021072118045de000aec3d5236041f57d026c0032cfd33660c1004980f60a600173fb025ee6691297413e),(4,0x421221121021,0x11d3700001c27f1b14b3b000f6bb1094190a382580015cfa3c9bc44417a2022c3000837e91180573f606a051cc47d842),(4,0x441241141041,0x8007087ec0d94f96ff4a5000133fb14d55c00285fed373680eb3bbfb12806449c002eb1ce9304ab1a09a66),(4,0x402202102002,0x48376b101a2c001bb0e17a41a40fdae8e92584b361d369e000610b5075b64f98801deda10005defba),(4,0x412212112012,0x10080875f0503f015b58000f6b50454360004c6bc0c033479034500067fee0c3e8de7015f36c008fc3d16d80357d7ca),(4,0x422222122022,0x6191b6d926d9826ac800105cf3496ef47469e3c28281bc15350d580a07d82),(4,0x442242142042,0x6dba72006b07c000389d0d2601e3de000215fd03004bca1ed936d9a20d27d8000455ed0ff36db81611e6e9e),(4,0x404204104004,0x637f8e64b6b006285e001e2f80b4fa1b352078691ac0690dac44e4f0005d1ec1ed8100ee66),(4,0x414214114014,0x1b02b2e844c8f98004ed7d9a6db7c8c0c4cabcd5cdb60fab475920229015ea78006d17c8436d8a),(4,0x424224124024,0x4da07068f3d318169e8d822a0640006fdeda1839f2ec1136ec7f78d5ba69499435042cd19be),(4,0x444244144044,0xf3773036c004c1e6941b06fe86000146e9a6204c6a1e8a00885c87884a1dec00114bed36da06000497d2046)]),(2769544,[(4,0x400200100000,0x4c02670c00c59f19b00becbb084219cdb1cd40460c07391a7a26c00a6c1e26d8000a53fd30130dd8395302ff6276a),(4,0x410210110010,0x26f4d8162737edd236c04eef80132b5ea983dbbcc0e8c02e0ed8e69b0581ba4d8d6),(4,0x420220120020,0x4c000c2a7b11a033130001883424c02c57198814a3d9f606c7fde00046af913628cff21827c50ea0250203d9230006606c3a),(4,0x440240140040,0x230000366fe54368f9002069e8a8044343a118002f73d046c15ea6fe8e65060019c4f99b6000abc792),(4,0x401201101001,0x3000c4bfdcd526c9d859f01b002537ab36d76b0e002ffcf486deec0510db183155bc68004217ca),(4,0x411211111011,0x40d02fdca8dd39a784027ed15363ad6f9910308237f29b0123263d160d800583f82),(4,0x421221121021,0x306c077134166d92be7eb4c4d5b40008c87f136d07f173d89a8646db00035df3420006ca7dd6478e),(4,0x441241141041,0xdb0006c3f01db7005cfc81a6db23a530fa5240013ecbf6a9b6d134dd63259802addd872),(4,0x402202102002,0x402ddba1020001237ef16c00263f89b6dbd4360602a07345b6d904006ffd8336d9a),(4,0x412212112012,0x1067dac00466e61c6081c24c000903bc9ca02e487ee6a6cba5b66128927a12efcad00d804f5f600057378a),(4,0x422222122022,0x1b0056898000342d11edb7691b701faf6c0008d4fb221b7a20274ad40536001bbe7b9b6c00725af16),(4,0x442242142042,0x3616763768a6c000577f295a37044e336fc3c436f54c08447000288d8d3085c790609b76d57e311b138a6fa1be),(4,0x404204104004,0x18e7cd800fde771b6e598623f1ba0312c78072fb000236f626db3748b2d1914000cabdbb79000becf99829268d82),(4,0x414214114014,0xdb0001a1792420d8d64d58b762c00a84f3a6c1541cd4d327c8ce012fcae76028727ea0154b5fa02),(4,0x424224124024,0x105a2990d8d15eb46661919f61530d8718667a091400108e0f6440fc01157b7bfcdb6a6c117ace3ede),(4,0x444244144044,0x1100ea79720260fb380160688089b59f9f0027b1e268123190d924f0400a2bb8000254f978a0db605db0d1b2)]),(3326600,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
abbrev c10g10 : List ExplicitEntry := [(2696328,[(4,0x900200100000,0xdb7e6c0293f7cc8db63034aec6b50c243f80001a43e5254d0000b1fcd141b01b4fd982ad806126905a),(4,0x910210110010,0x981bc5f8000342e3577c730043c2f47c40708ef80007b17c2a55bd8222362642b9c1e001042f2a4f1d18035e8be4fb6d84c02f0000def9ea),(4,0x920220120020,0x102868f61b1b600dc63fa226c002077f66053c700058ae846604ecd3d340db7d676018400303bdab9b16),(4,0x880280180080,0x1b258f5bcb41e4301a05ee136dd08203723f0003827339180d0c7de140812ba97324c03ac7c8006c794aa69ae),(4,0x901201101001,0x795dde790336d80b8a1bf4880020df7aa1805437a0260274b34b6db00b245f78bcd85b6a3e06c63f933db2),(4,0x911211111011,0x688c99b76adb756183c008d8710037a3dab4c01ec77ba222e6d851ae57a1086c898718381a5a),(4,0x921221121021,0x534caafc0014bdca887f46c11ea7f000407ec5209ba6d08ed17a1b077addecc2df8480106fb86),(4,0x881281181081,0x8c0eebb00092c79536eb097ef7eb607932c000260d09c9800ff7ba36d9be60b93e000665edddb000173fda),(4,0x902202102002,0xa199a0ba00ef399aa1608f3082b1e8ed36f4300f6051180080bbdc844cef4360000e9f30f6),(4,0x912212112012,0x9b250013c3ee511800176fb536d936c0016ffb2271e044dc00306d1143358ec18c4a),(4,0x922222122022,0x218030080f536472730008acd31f9004eac9e221807d1a3facc14d53d0400a92e148014e7fa26de2),(4,0x882282182082,0x26c549986e532050acbc000234d0936049f6002167696479ea602d7722d800e0cf8a28366db6db26),(4,0x707207107007,0x4cf84001f78b414d80079dfaa6048c761446050990e90c95a837262fcd929ba3651af7ba2a),(4,0x717217117017,0x6db531247e003947d59b6ee400939d0191b64ba201b4636c008cbd0684300034eff726c6e0002933d1e),(4,0x727227127027,0x107760c001b574a3608ec56fdd2c1b6ed0130ba9145e4365b013afb629b01853f900299e041ba0a),(4,0x777277177077,0x9023b4f630700189beed37820043af800040fb049b6893d946576f8080091ffe26c000325799c9e735ba1a)]),(2794632,[(4,0x500200100000,0x204b5f001211fa11812f69ca6dba4bcd3003abe6d136004407c98085d4c20344646180ca8c00145ec1a),(4,0x510210110010,0x180046bbfe8100000c0fc90201802c2777dba2806f905fbd30c00bd07ca69b05800c70f6a),(4,0x520220120020,0x1000212f34df278198f8e40c2005449a0260ff5d408c9ed31450d87db986c107a8e9ae),(4,0x550250150050,0x1b745f3cdb74e80394f74e75000064af62941801f596ff183614dc7cf9116980393c902cda08808e856),(4,0x501201101001,0xdb000cfcbd16db4478dcc013536f885033dfa9e00027ee7440128798980ec7b24045b6173546d2c1eeec000524f76),(4,0x511211111011,0x6141ada151e8c9a70d01c61b600318d7d5919003c537434db0034869a41f0d840c001604f554369dab9fa842dea68d9a),(4,0x521221121021,0x225a332181b00947c000cb9d06996a8600503b1a6db24d303a6e1186c480501b984a),(4,0x551251151051,0x1a0dc01757323009f7a3e4da0aa0b1d852761c0989800429d8f4c0f936256738fe87ecc241d82c9f6c5e),(4,0x502202102002,0x5030002f7fc4db6dd30000c83d91b0002a7bcdc1bcbb0000ea9bdcc60a5cfdd398c9f3da080a0e58001e0ba2a),(4,0x512212112012,0x6c000b1fd898156e7a1840027329f05b7c86a8745d0df3297e002231e693636da2),(4,0x522222122022,0x1b6db6080230efb6c986bff80032e7ebd8965ea069b64ed8019f760131889e0050bf44a70000ffbed92),(4,0x552252152052,0x18bb0ea166cff86d7a126dd9b6c0e2e0d7ead98e9bd1013fb21b94d60da8206072cbedb2),(4,0x505205105005,0x655ce0e8103086a1ca860d187c0006deea21f76140026c492e5c0981d626c2b114066543a046000833426),(4,0x515215115015,0x30807c00eaf42317d1dacd7d1800fefc809b03b71ef1365ba7be0004ccba18dc7ec00932f8b101d1776027a05ac07800224f446),(4,0x525225125025,0xa1370604d5800fc6a04c8b79c006dfd1e6dbc6200b867d1c1a8f20001efff110013803c8c3013f0be56),(4,0x555255155055,0x232195130a3630d9b5a59b0a89b4e007b9f4a486db44db7c90de3e641489de60421974ff3436)]),(3196040,[(4,0x400200100000,0xdb218300315bf8b362f13ce843408e823605300e6effa4001177e250dead8371be000e5f75a),(4,0x410210110010,0x5004ffda59b6001f517eb2402bbc3d8448029f7d7c1398e78143d4663d1527e8601241b00001447ca),(4,0x420220120020,0x3601345e0000af3ec6080fd405f305c33db024424d79ea303d8002416103243007ed820326d031a398000c2f80d800458fb2),(4,0x440240140040,0x21851831e0c001cbb21f246002a6781830d2fdaa24ae01cde8609ffdd26c4e5dc00374f45340011a782),(4,0x401201101001,0x23d673c537e986d0c0665b0c136000495f606c011ebdd284bf5fb689c18a),(4,0x411211111011,0x4c2f022e3c20d5b987e136ea00cc408600971ce49815a0016169fed080003e9f07db0171bf00007dbfa9438265521ea499f46d82),(4,0x421221121021,0x188e3eb02100ae0b000185f63edb00939ff668c783160008bb4762d61802e6739360c4303fff0008bb9540b08ec0033a1a80a),(4,0x441241141041,0x26dd9b00e0d7626cc35a1800178dc26c02dfd2150cf8c6ca0d50da6082c000df721eb2366e498328dc2036),(4,0x402202102002,0x36c033be7d8904d2600c8996002431ac3b56b0314c4f82d8609062044bd603446160da6502ad06db2),(4,0x412212112012,0x1b6010bba18e16c0316e43d536006bdefa36c02aef7b5e60482f504360190d7a526c82a2300554d806),(4,0x422222122022,0x3680578a3000e20b8db600649ed142c9eb62db840a3d690128003d6f826000fb87a39031c0317e236c005917c2),(4,0x442242142042,0x4dd9801973000eaf98221b0015aebe06cf2e86001789e82e6d8a049f42207c47dfa48300007b3f92350f9e),(4,0x404204104004,0x4d802639f9084f460c3ddd4191b02defa12b17ca06864103b4b30753600ec4df44252),(4,0x414214114014,0x1b054a5f90068c00e377d26c004d1f15b53fcfe60cdb661400a1f7daa64026de3e5580d5bdfa),(4,0x424224124024,0xc00258385b621b4ba01986264c001a7b9c2004523d93c8d8442fe6806da3fefbd0530b9838002b2f4a1d2f2003a3180010e34f7e),(4,0x444244144044,0xd20d0d8042cc0019073c62300e2c1d8b4a68f98a200f0da355232d339e395930008dafb9b60033efba)]),(3294344,[(4,0x400200100000,0x6563fd1a186b3e5012706cd825dac007e46501a401936e78097ba1b64920da120de2),(4,0x410210110010,0x2219212f50e286da2461afffb618006aad051231ce5613bbb169b60018d9e46c02c13000187f902a),(4,0x420220120020,0x8016e9e41000a5f5034d803c5d1895805864fa510de8a50e8e4200269fa50281f01003fa12),(4,0x440240140040,0x20252eeb581b37d086c173202001273d2cc00a81ec170518bed11360046d8f834326),(4,0x401201101001,0x6d82fd8fd248ad1d00002e8f5440a63f0000cb9f04cbdaadce56a1b9141ba315e86d98d4260184ae56),(4,0x411211111011,0x6150668c4dfd34749b6f821b16663c07cdc66c461cfd415330c0e0b03ebb456),(4,0x421221121021,0x481b011a819b09f4bd3d2626c2064632db61ca640cc26d778c4000a23e136c006e373e020031edeede),(4,0x441241141041,0x3a1b2765f7a5cf8e00c301cef10c01b331e2b601ac0f6c52fdba79b03fbf6e98103000094fe298224bbba822),(4,0x402202102002,0x583a5b017fb2da027236e13060598afa398a0db22304811afa4f110dfa),(4,0x412212112012,0x619ac7000427c2603f5ed5333247335007b2f4e6db0038ee000231e8245e7e80019ac7e165b1cc00fe9d099892e400009acfdbe),(4,0x422222122022,0x230edeee8070e55ec001e6dd08981b7fed931662bc00375ed19c6acb003fdc81317abf004b7de60164a4190d9b18366e),(4,0x442242142042,0x36d136dd2204185e78cd9063cec3310043270182665cccc05cfedc46dda),(4,0x404204104004,0x36c01d5fb8620013938000da7b536006dad3ecd80875ec5b9b6a534ba207cfee60c9376e88c4304227e4584e79a2a),(4,0x414214114014,0x6cd8f2fd84cba40700050934d4200bdcd1b9b04bf350e66c006b9f0db50a27d15180271e92b6cbe93f7466),(4,0x424224124024,0x14268e0db6c900bee6fcda836c9b6c08c1ee68b60d3202b11da873b6d92),(4,0x444244144044,0x136000324f370c4578006df8400e61000df79f240c4d7a3aec3a5aa6a0de8868a8fff00062cea00a6e440004e1faa)]),(2950792,[(4,0x300200100000,0x20860b183600d800169dfa531ab64e0012a7342581fae4368f3093574236000903c53b46801759c9e450a705743e),(4,0x310210110010,0x8009fb7a34c4857e0001cafc53602dfed28008d353ed36c0378dedd436c000de2f04d808a47610217af52),(4,0x320220120020,0x6c0474cc1d2319d3774b341a6818002e268ac685fb0004555f899806ab47a8506016dba726db6d81b6d9a),(4,0x330230130030,0x1007cb6e420c6cebb08e694d80bc45efd6de0a124fb41a600a28f60910c0533f7090dba),(4,0x301201101001,0xcacab801742e43803c4c79988a63200024f5f4c8600024bf9a60ecad8005aa5cc3d6c00a6daf77cc3001117b010c58327422),(4,0x311211111011,0x36443085f8038fd3d4830091973fa36435544aa7a1f9a78cdd2a07a3f80041bee91b91cd93e),(4,0x321221121021,0x233de3bc0016b0e43646e0cc0009a4e748006c5efdb6daa10dd90c695fb74982edb6842c39c0002d9fa6),(4,0x331231131031,0x30fa7e037605f650fec0aee5a23413fb50663a3f90c628e95d2c437a6c0001d3f833263e600253f71819e9ba1ba),(4,0x302202102002,0x39be68b837886000146af048c0004c4f70f300afcb44300395e60ecc436410d8a),(4,0x312212112012,0x8c05027cc25d634e900b342d08453218a72449cb000203e608db709b0d406d410d9169af6c4a),(4,0x322222122022,0xc1b6ad81e7e50394603d003e57a51b001a7bd8261e0b9408404c67c60d5003363a041026c1b8004d875007e),(4,0x332232132032,0x6ca91f39d100079da0a701a87dee0fa7db0b1067f4138a000a172800d41250007470f050dca),(4,0x303203103003,0x6c07f9f2049b60029553fde60935e000b9ffc306d198a0ef9bf580849f669b6040f2ba16dea),(4,0x313213113013,0x36dbf369f0fdcd11182e91e3a09b60004fcf8250c4b7339ec5d86befb7891b0025befa9ba01579cf412),(4,0x323223123023,0x36c0148acfb9b0e177d00923d0febd14389d86d8b18407fdaf600c1af3ed191b6da9b6d9a),(4,0x333233133033,0x2803c3600e3b8000a39c8b6464c0800112720878f5f3e70d07097425b9a83be5a0a4cd266cc1877dc87d435e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g10ok : ∀ e ∈ c10g10, c10valid e = true := c10good c10g10
abbrev c10g11 : List ExplicitEntry := [(2721416,[(4,0x300200100000,0x8e5721f3fcf791d801978f9b1000be9ffe4dd3019278000493ea236424ec802e0609e01002198ec42),(4,0x310210110010,0x4d811989732606db453003fbfea55af658be35a4a6db646db266251f200021e9e221b56),(4,0x320220120020,0x6dbb5b000856ffb10074cfdc1b000181f8b074ba80040419fe33df3e00da71ced36edb6dbd6),(4,0x330230130030,0x2c000007fbc1e09aef000abafdb11b1285832af3a1e392c720c1409b2281e78f8f445903201c1718001093a488001097c2),(4,0x301201101001,0x8fcc1b1eb506e900b93800527cc6db14db00021ff636dabe399321e1b6177c2f42),(4,0x311211111011,0x1037ed003f4b00075590dfa609ea5c7dcd80ba0ceb63002600c00052bd8a067fed858291730c7a6ceb998768c20162b002bc74a),(4,0x321221121021,0xc17ad700055273ac300d560ffd300d49ec119c9f9ec3d4d8050ac780d3b9b6af9b44db074342b70e1012),(4,0x331231131031,0x4c005bfed461268c0018e3f70b642724c8eb225d6300314ba029009483c00053af136d802f59bf1e10d85821dd8f48c255db5d802),(4,0x302202102002,0xdb0000e5de66c6803f0003ca73a6db6c3496adc20436cd3648a7af6881b4e9298951374086d80440bc832),(4,0x312212112012,0x1401b23a0adb0002cffd4d800e327f943a4d03005ffe00021fe26d89f47c003847b089801f63ec3180a13a02),(4,0x322222122022,0x1b007f7b43f0e72886d8bd5b7e500a87403d72f698e415f473e5b6d923001375fab6dfa),(4,0x332232132032,0xd802c0e84b06dfbc8081534fe306c56d8f444803852bb00155e61a9b6cc6a1d0d82),(4,0x303203103003,0xd808efc8941a3202a9a58fc536dc3cc826d0891a06c02809c8e33607a729fba),(4,0x313213113013,0x181fd2f4390003617b14c16af3083602a8330c48013ef60c9b70842150c06b8ed032),(4,0x323223123023,0x981241ef8c09ba1ec123d8d22fe79015b001294bf54dd06870fb6c054d8a0d97000acf1c20036000335feffe),(4,0x333233133033,0x616f7002abd8b58854c8b1e81c0ff36c58028dbef05307c64f0001307ea4635e2f414218b848f439b07aa8e806)]),(3049096,[]),(2922120,[(4,0x300200100000,0x1b6dc1b0010563e9c41ba36690c008820fb4d860fb0021e3903360a402f8000b11d891173a3810010fb7d2),(4,0x310210110010,0x40fa37ee307dd2d0316fb2086fd36c00bb07c1b6d939813fb0010b7300878e),(4,0x320220120020,0x99671b79d3edb0061093e29b6039972e8f60948b000a234e61c4580604e0002a0753a36c536c006974f3710da2),(4,0x330230130030,0xca0c936c92360036b9f0d023689a80fcecf0000b4f41306f16829400127df036c0b13947da),(4,0x301201101001,0x21be11b0001f4fe936db069889a8f9b9660c7380131f9b04bdcdbe446d4db00143bfb76),(4,0x311211111011,0x6df9803fbd053621aab1dafc2940d8048d76196d01ea06dd0ece536c00f143d8c013d7dc2),(4,0x321221121021,0x2032b66000185e8e983003eec7ab1c1b6541ebc7a0942d98fb5e706aea002297b75c751470011df6c126d9a),(4,0x331231131031,0x1b6055abb0000db7c8c80240f68e23001e5b3f869ba46dbd086d931b6b90d54c06308ea14e),(4,0x302202102002,0x3400117ffd96c26a8bb90d6600fa7610405cbc6c2b6830713e90a3c114dfe8aa6d80020cf83401f19d3de),(4,0x312212112012,0xf65e41e941b2444b601ed7905305c81c000907d29b001cabdf2e0a99e0005b87e218bf240243358fd012),(4,0x322222122022,0x75bc08e1cde9b6c4b95f982b9b6007ce7b21b25840000a17c11993c0003617ba86008c7db76c9800042cf21c000f9317ca),(4,0x332232132032,0x280005c4f1761b00936fbe510c44956000f59a494370f2cad002639c2054518f0073afa024800586f826d82),(4,0x303203103003,0x36db9286d96836000fefb29d2a1b70b0957e74c98005cfedd4c000e387ba),(4,0x313213113013,0x1400ae8fac4300bb069003e621ca86cd3621b5da2bed8005702fa4d825d9a38383482bb406),(4,0x323223123023,0x300efd03f068fe76f4c0d061ac3416673ed8e65060024fa7d8bc2f1cf000755ee9b6c000254f75b0d7f1e806),(4,0x333233133033,0xc6e81e000bf7c94004fcf421a09d18a41b098c0014e3b109b602586d4016c00dfc7cb310d9d8d2300bf7d9a)]),(2692744,[(4,0x300200100000,0x2300fd3b0000dffc618370fa82c32e00303b420ac1e0025ccf82403772fb1100373dd8a6ca70f581cbb608656907a),(4,0x310210110010,0xdb6344745650318098f985a6968d85981368462e0c00028ad8148c36c2dd7a0000943ec84310f29c80a),(4,0x320220120020,0x200983fd8434384ff001979a2a40005faf630c25bf7ba72a069bdbca0f36005427c114002e67b24c002107aa),(4,0x330230130030,0x40001fef210dab36d9acc77f841c9b6001b74f06ae96c334081f8a06c36765ce66),(4,0x301201101001,0x28001ce3a05773c02719a86b303f5e00081ef86db14813b06003c0db16f6766ec006a7d1524b5600617e436c1f386e816),(4,0x311211111011,0x6d8000a53e4c07fa79d262aa15e41a606df801956c2a306edd85532360d36011d770160dc2),(4,0x321221121021,0x2218807a3a7b20c001737c99b05f2660e4db480000b93f46a1128c148d43f60cc155c3d0a6d82),(4,0x331231131031,0x36029357fb10d802be7ee1fa41183d5a9e9646343bb8000dbf444c142643236c262c0661a8a046506d3117852b4f6),(4,0x302202102002,0xdb01287d91607c01207304ca0d898e7bf001fdf470d07df9e7610f11d3773736006d38000cb7b5e),(4,0x312212112012,0xc54d26001076d152307122600048774a460af3380016a9a2981545e574d8590f3f95d829d17a14d86cd67d10d80fc95a12),(4,0x322222122022,0x117b21b75001787df3250215523b5b212558c00362e84d800140fbadb0017ebed880007c9e23110f41ba),(4,0x332232132032,0x210ca2dd34210004e6f78a625f804b039e9009174166c27e3fb62c07c2e4fee1fe22306eea9d20211b06),(4,0x303203103003,0xa0c002a17fd6d800212f246000b621f62a8c2eeadcd1f08600bb9ed99000d0ba1363b6aa79c8099e74b6),(4,0x313213113013,0x9060095f800113f033600b11e8323443dbf3026af000d3dce8a0101bd840c6dc32201e0072684aa0b94a),(4,0x323223123023,0x4c17abf6014247344e6fa19248360153f2000042c79a40c2fedfb6025f0e107b36c0028e3dc60c0004fffe2),(4,0x333233133033,0x1834b7b121ace0090fe86557a30000bcff89443a1b44db649334c008001995c0003ca7bbe)]),(2791048,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g11ok : ∀ e ∈ c10g11, c10valid e = true := c10good c10g11
abbrev c10g12 : List ExplicitEntry := [(2893448,[(4,0x300200100000,0xc125ad865360b7f93ca0654331e6f21d04374941b7855f5be886506bf4540d39236066b1d08866b1c00a7ba02),(4,0x310210110010,0x21b54842c86c1293fd008c0fdb74c168e39404300275f6d80005d5eee30c051d3fb836dc2),(4,0x320220120020,0x16ff000470f9118676ffba122016000e9f000cb7502537ea836d536a127bb1070b6d804acff16),(4,0x330230130030,0x10324c01b4ff82212adb6d933345ec0170fe2361d50dd0c802e2da11b0fc59ec6a),(4,0x301201101001,0xdc7cdb61830dab600188e60d12836c8142731421a3a02997308402d6b5a8129b00017a7f9be748e50327e),(4,0x311211111011,0xc1b378007427d2c103dec5a86d912001de19e4d36c560252f424d8018c3610c569f436),(4,0x321221121021,0x3600439a7c4db0163bc000b57a0d3ddb32d08db6498607d0d1c208f346801729f44287108ba4036),(4,0x331231131031,0x8c3c4370006ab68a6db0076ec3e9a0c95e00da3fec1436c91979e032eefda132710006ede811cfb98a),(4,0x302202102002,0x23472180027bfe5840014bf1b404d4c86c88dd9b31c9b005cbd3f84a000266fb6ae),(4,0x312212112012,0x40fed817833fa3270c8c050370829b6d8786311e844800041bff4483648c48c01247c0002d1fd2),(4,0x322222122022,0x300069a6c1937299856e8e3baeea4c322564341803f590f9a82a9ab0018b7bc61a12cfbcae),(4,0x332232132032,0x46db2369fb807a0d3600e36b7d1b60db5d740b36c0038ffe2409793d0091b02140923c70e56),(4,0x303203103003,0x3600607ed16db64425840dd9b6f9240018053e90224d19a40bd9f0001353d1600903dba),(4,0x313213113013,0xa00c26d40000087fd52bbd19bcd98431460c018b3a326d854452cc1db6dba402f967f448600220fea),(4,0x323223123023,0x2726dfa21b8057c7b3ed4388600a5330a531c48d8012abb30311b6dc2a18809ec6cfa09b00129ef06),(4,0x333233133033,0x36db2751cdda400063bf33671393a02081fc01db7ce1137db150295d800d16e43c6baba182)]),(2991752,[(4,0x300200100000,0x11b2340002cb7b26d80196700013b3c0c236fc0020dd11cc0d80b000284e410436f9280231bdb4541d2),(4,0x310210110010,0x3020e7c0037277d1b6c0328a0f871e4dca8db769867b68c4983e9ad4d09a40004faf6050c048a9c7da),(4,0x320220120020,0x6c000ffdfa6b0b66219e00085fe69b001cf99fe8813ea1ec1b00187ec000b33281136c5000155fba),(4,0x330230130030,0x20097b42309317800369cff4db6ad0270bfb266c7c26fb608f06a8468eb6de9e75b4b9006),(4,0x301201101001,0x4c5cd6f2f66149606000ffde894003d378000c3f464c49bd7fb46099fd807559e96f0aa398180df3a82a),(4,0x311211111011,0xb050a24df000bd9e815b00174ef94c290cd876b08ab800052fe8e465d8cb8000d9b18014a19be4a82e8004205e0a11159105a12),(4,0x321221121021,0x32de7a200b21cd40d9b3407a756b67e42602b797d2024200109ad78075bd00034187fbfcb3f8a05d2df6fbd6d99fa3f0001ea7a1e),(4,0x331231131031,0x115f7f802f2be81181765b5004428c079dcdc2600429c0005ada6b20089851f99300096dbf37d3304b6da2),(4,0x302202102002,0xc36698105f8771d009b001fc57a08c0004c1ffa6c4e9cb9a081019321f26c076af64db600eeb8f92),(4,0x312212112012,0x1a1ef8980245cfa4a1be4c47bf80101fd808f9bd0649b3acdcd0481666009ff99adb00109fbc2a9272000021e3f5e),(4,0x322222122022,0x1808c7c000264fd1db6e68f800216d41188600c78bdb1a06000251f04393d2017256e843649536dfbb600d2efaa),(4,0x332232132032,0x14008993db984fbd2532831661b86450c14c00009fbede6525d1926fec8600113fdca),(4,0x303203103003,0xd80f8a7b60ce3ff368f08b4f001713da106e43665000022ef726c59887050c0169bbd92),(4,0x313213113013,0x2005e9d7c4f71c2e0012f7331f6bd000653fd56db1419773a0a460723487b85ece84e21b006880be8801864fb06),(4,0x323223123023,0x981bb300466ec02a63bdb7bd2001408620c264745427e7c01176d194db45436d897f8e0207cd856),(4,0x333233133033,0xdb0a12c6c6100b27d8006f99f54d83c0b7a24d80ba261fa4df404244f9508cde6e981762fedf0863ec659941ae)]),(2963080,[(4,0x300200100000,0x1b011019bc8303c86ac400055c9ea2002fd37f2a1b6e960cc39698094a580003f1a3180427e000c8fdc2),(4,0x310210110010,0x40c31380034b74036478231e405419fd80103ec00605f01296efc136025007f568d8004ebe8c50781b586e82b6c007c3fe2),(4,0x320220120020,0x210047fa3d640125fee1506023edfb729b6d9900275f74b6da1b0049bbdea),(4,0x330230130030,0x403215f480eedb3ba39ee742003beefdb1b004131fc120e88321ca6d8008c6ff49b6d9181332c002d27426),(4,0x301201101001,0x6c0dfdcf06185e313a12081b62ac1ea906c0c74dc00024ee8036f9363cb1321a1a56),(4,0x311211111011,0x36dc1b002782fba2ca6418411b075005312ef0c0001c5fe110071fc0001b83fce268b21f2),(4,0x321221121021,0x809f9fc000439fda800969da1a6f05499f000279dc2f400080fe936d8852d1b629b0bf24f43b4806c6ca00003fefa3e),(4,0x331231131031,0x364cc0600a18dc829b00d08f6a941b64b6db68c43618475655a408a009b7743336db886db2),(4,0x302202102002,0x18135b81fc6600ff3682a370b2f646c00daaf37988c130044fb9416407400d874c0a58d2d3482a),(4,0x312212112012,0x410288a8d8a629a7e000b27e52480c3e4c001e6381b600b4f484c9e0c8321c210c0d9600db1a6be),(4,0x322222122022,0x80c36b634d90afaa3e729b6811bf83fa2cdb604142278261bdfb7cd67ef960032c002f7fd89b6d8a),(4,0x332232132032,0x800bb9fc1b600b23800099f425b6d91b000c013fa880fddd189436ae21a40461f2),(4,0x303203103003,0x6c73d4ba87180f9cc8000f2ede0c470d8146fc00340b9c31000d71f758294f6f5202199d41044de50e0010fec63e),(4,0x313213113013,0x6031bfc00036ff1486c0393b3e59b003adf19a566c08991efc4c116f5800a13615141d36d80203d806),(4,0x323223123023,0x48000323fd36c04d25979330c0cf7ed82db272b55d049b600443c66db0581ffd04cc302ae79cf376c2f89ec4a),(4,0x333233133033,0xd81252dea582c33e00055dd0c32cf412db1471c72838c238741a460000cf3d8306d82)]),(2733704,[(4,0x300200100000,0x8c2a08b8000f9fa04dabfaf46929b6e4db57336033cd036cd8329d000104fdda60e683d0dde),(4,0x310210110010,0x9106c300020b9f6cd08e0be3ad36d99b78ea24fdf6a06743148df4634826aa8001157ca),(4,0x320220120020,0x24809b0ef4175b236063ae17f9b98befbbceeb8240c52dec365816b7b6e9814d83d8a60007eefb2),(4,0x330230130030,0x6c420ad8000503a4185c52c00118f45a940002173ef14017f5eed936d56c02ed2e9ea80b3fc02f5fdff3b6d92),(4,0x301201101001,0x6db766c0429e84c03f6ea176ec52400192bc14606c3511e8fe605ee6c396c03f5c00b030801e),(4,0x311211111011,0xdb2204573e001341e94db00ef87450b5974a6476e80f7fefde61801997fe2c90223feba32),(4,0x321221121021,0x186c6db148fdf3a300d803fbc8666db03c7dba4a2eae0694e0fdb240be47f6c21fe4db635babf7a3118024513f1e),(4,0x331231131031,0x51037219709b6e88e9c80000b93c16db966c0b4c34fb436c5f9b015b507f0d4a),(4,0x302202102002,0x4639723ef4db57db60003b579264ee72a0135761641439f26dba4c000eb1f76),(4,0x312212112012,0x2abd41ab604ecf20e4971d0c00717f10b7b80477e804819ac700022eef1fd817a8c00270fa910db663dad1800099bef9e),(4,0x322222122022,0x6140169c4f79b6acd8400ee308e72360001b9bfd30121e71bdb230681257c80920a0dabfb5c80a),(4,0x332232132032,0x64ed1800eab4b5b6c13083fee4c0551edda6dd1e49806cdcd136db84862729e3f302a),(4,0x303203103003,0x460ef4b0360d36000dfcfda60a2ba421b962300f1b30000c4794681b62a6560d5e0001bf70b46d9a),(4,0x313213113013,0x36d800387bcc982c4bc3a18c22c268e91fde6ed300d3ef6e9308ade018800fb3a6da2),(4,0x323223123023,0x860000aa3c8db600066c782d803335c2b0a075035423745a6d4388e40b00e2ce81662ffcf36d8a82e3ac87ee),(4,0x333233133033,0x6d385b6a9b00ed4fb7aa80392f809cc17fe986d14d41b77638c1d019903ea8f9d8b03400053dfb6)]),(3061384,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g12ok : ∀ e ∈ c10g12, c10valid e = true := c10good c10g12
abbrev c10g13 : List ExplicitEntry := [(3163784,[]),(2934408,[]),(2705032,[]),(3262088,[]),(3032712,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g13ok : ∀ e ∈ c10g13, c10valid e = true := c10good c10g13
abbrev c10g14 : List ExplicitEntry := [(2803336,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g14ok : ∀ e ∈ c10g14, c10valid e = true := c10good c10g14
set_option maxRecDepth 50000 in
def c10rows : List ExplicitEntry := (((c10g0 ++ (c10g1 ++ c10g2)) ++ ((c10g3 ++ c10g4) ++ (c10g5 ++ c10g6))) ++ (((c10g7 ++ c10g8) ++ (c10g9 ++ c10g10)) ++ ((c10g11 ++ c10g12) ++ (c10g13 ++ c10g14))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 19)
    (selected : c10mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2)
    (hrange : 2213210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4542200) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=9) (cut:=7) (depth:=3)
    (prefMode:=c10pref) (by decide) c10rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c10g0ok (goodAppend c10g1ok c10g2ok)) (goodAppend (goodAppend c10g3ok c10g4ok) (goodAppend c10g5ok c10g6ok))) (goodAppend (goodAppend (goodAppend c10g7ok c10g8ok) (goodAppend c10g9ok c10g10ok)) (goodAppend (goodAppend c10g11ok c10g12ok) (goodAppend c10g13ok c10g14ok)))) hp hl selected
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
      have hb₁ : 2213210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 4542200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2213210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 4542200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2213210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 4542200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2213210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 4542200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2213210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 4542200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2213210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 4542200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2213210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4542200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2213210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4542200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2213210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4542200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2213210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4542200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H2_R1_H3_R1.H3 := CryptPrime.PacketNew.excluded
