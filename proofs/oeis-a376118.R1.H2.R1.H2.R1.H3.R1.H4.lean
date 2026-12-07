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
def c1pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (4542200 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 4542200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1)))) : p ∈ ([] : List Nat) := by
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
def c2pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (4542200 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 4542200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2)))) : p ∈ ([] : List Nat) := by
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
def c3pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (4542200 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 4542200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3)))) : p ∈ ([] : List Nat) := by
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
def c4pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (4542200 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 4542200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4)))) : p ∈ ([] : List Nat) := by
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
def c5pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (4542200 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 4542200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5)))) : p ∈ ([] : List Nat) := by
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
def c6pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (4542200 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 4542200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6)))) : p ∈ ([] : List Nat) := by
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
def c7pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (4542200 ≤ (Nat.ofDigits 10 t)))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(3833856,[(1,0x0,0x30d42c9d192)]),(3817472,[(1,0x0,0x3202304b1a32)]),(3588096,[(1,0x0,0x4f734d370e)]),(3835392,[(1,0x0,0x1b9db0e205945e822)]),(3847680,[(1,0x0,0x6c118dec6d422)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(3819008,[(1,0x0,0x20362d38983a182)]),(3589632,[(1,0x0,0x8622802)]),(3670144,[(1,0x0,0x10a940a)]),(3580032,[(1,0x0,0x30609e1e4201d2f42)]),(3752064,[(1,0x0,0x286c8c0560f86)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(3850368,[]),(3572864,[(1,0x0,0x13448c0131fd2)]),(3744896,[(1,0x0,0xa0f0db76)]),(3843200,[(1,0x0,0x286c96db64e)]),(3687552,[(1,0x0,0x106acbb4218a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(3327104,[(1,0x0,0x11d1a0a86dea)]),(3671680,[(1,0x0,0xd8c24992)]),(3769984,[(1,0x0,0x8d9112)]),(3581568,[(1,0x0,0x36ec4b072a)]),(3683968,[(1,0x0,0xc73c26d82)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(3782272,[(1,0x0,0x4746c6ad82)]),(3753600,[]),(3851904,[]),(3702792,[(1,0x0,0x435b36)]),(3571720,[(1,0x0,0x2066d78cd0a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(3674120,[(1,0x0,0xdba4d8a)]),(3686408,[(1,0x0,0x10dd11ba6)]),(3670536,[(1,0x0,0x9891ba)]),(3838472,[(1,0x0,0x1b53040af82)]),(3850760,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(3704328,[(1,0x0,0x8d8da2)]),(3573256,[(1,0x0,0x64be9e66992)]),(3675656,[(1,0x0,0x506e0a1da)]),(3773960,[(1,0x0,0x102cffa41b6d92)]),(3716616,[(1,0x0,0xc8fdc0fd79aa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(3585544,[(1,0x0,0x30acde2)]),(3687944,[]),(3786248,[]),(3327496,[]),(3670088,[(1,0x0,0x2841b610f87d2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(3838024,[(1,0x0,0x8865026)]),(3850312,[]),(3834440,[(1,0x0,0x1862202)]),(3707464,[(1,0x0,0x204d87d9432)]),(3576392,[(1,0x0,0xd1c0fa801b76)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List ExplicitEntry := [(3719752,[(1,0x0,0x5070a016)]),(3818056,[(1,0x0,0xe800476)]),(3588680,[(1,0x0,0x5040d8da4a)]),(3671624,[(1,0x0,0x1362a002)]),(3769928,[(1,0x0,0x9f1422)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
abbrev c7g10 : List ExplicitEntry := [(3839560,[]),(3683912,[(1,0x0,0x8cc98a)]),(3782216,[(1,0x0,0x4037614db06)]),(3851848,[]),(3735688,[(1,0x0,0x1b7c1c73a02)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g10ok : ∀ e ∈ c7g10, c7valid e = true := c7good c7g10
abbrev c7g11 : List ExplicitEntry := [(3833992,[]),(3707016,[(1,0x0,0x6dc8b11a02)]),(3575944,[(1,0x0,0x6079fe2c2416c12)]),(3678344,[(1,0x0,0xa0157dca9bf6)]),(3719304,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g11ok : ∀ e ∈ c7g11, c7valid e = true := c7good c7g11
abbrev c7g12 : List ExplicitEntry := [(3817608,[]),(3588232,[]),(3703432,[(1,0x0,0x144db0ddb25a)]),(3572360,[(1,0x0,0x36a3f37a1a)]),(3674760,[(1,0x0,0x11520d82)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g12ok : ∀ e ∈ c7g12, c7valid e = true := c7good c7g12
abbrev c7g13 : List ExplicitEntry := [(3744392,[(1,0x0,0x210c02)]),(3842696,[]),(3687048,[]),(3671176,[(1,0x0,0x20acd8e1fd3219a)]),(3740808,[(1,0x0,0x81763c26daa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g13ok : ∀ e ∈ c7g13, c7valid e = true := c7good c7g13
abbrev c7g14 : List ExplicitEntry := [(3839112,[]),(3712136,[(1,0x0,0x75cf6cc88a7a1b2)]),(3581064,[(1,0x0,0x33086d8a)]),(3753096,[]),(3851400,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g14ok : ∀ e ∈ c7g14, c7valid e = true := c7good c7g14
abbrev c7g15 : List ExplicitEntry := [(3737224,[]),(3835528,[]),(3708552,[]),(3577480,[]),(3679880,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g15ok : ∀ e ∈ c7g15, c7valid e = true := c7good c7g15
abbrev c7g16 : List ExplicitEntry := [(3778184,[]),(3749512,[]),(3847816,[]),(3720840,[]),(3819144,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g16ok : ∀ e ∈ c7g16, c7valid e = true := c7good c7g16
abbrev c7g17 : List ExplicitEntry := [(3589768,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g17ok : ∀ e ∈ c7g17, c7valid e = true := c7good c7g17
set_option maxRecDepth 50000 in
def c7rows : List ExplicitEntry := ((((c7g0 ++ c7g1) ++ (c7g2 ++ c7g3)) ++ ((c7g4 ++ c7g5) ++ (c7g6 ++ (c7g7 ++ c7g8)))) ++ (((c7g9 ++ c7g10) ++ (c7g11 ++ c7g12)) ++ ((c7g13 ++ c7g14) ++ (c7g15 ++ (c7g16 ++ c7g17)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 13)
    (selected : c7mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2)
    (hrange : 4542200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=6) (cut:=7) (depth:=0)
    (prefMode:=c7pref) (by decide) c7rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c7g0ok c7g1ok) (goodAppend c7g2ok c7g3ok)) (goodAppend (goodAppend c7g4ok c7g5ok) (goodAppend c7g6ok (goodAppend c7g7ok c7g8ok)))) (goodAppend (goodAppend (goodAppend c7g9ok c7g10ok) (goodAppend c7g11ok c7g12ok)) (goodAppend (goodAppend c7g13ok c7g14ok) (goodAppend c7g15ok (goodAppend c7g16ok c7g17ok))))) hp hl selected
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
def c8pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (4542200 ≤ (Nat.ofDigits 10 t)))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(3833856,[(4,0x7650,0x10229df42120d536d0c028f7ca2309a6084e6c01147fa724f7e5c822)]),(3817472,[(4,0x7640,0x2804a270017ef902ac2c15d1132802806657d8a21b130c0260f60cdb9b280e8769a02)]),(3588096,[(4,0x7540,0x14383048487ca6db25191c7ee87660ce3d054300238bf136d96d8018379a)]),(3835392,[(4,0x6530,0x137ae98b241b626dfa9b7c10e150db44dba)]),(3847680,[(4,0x6530,0x88721a185c260055eca0a79a8442113802b3ec12616dbedca6006c5c2046201827720a6dd2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(3819008,[(4,0x6430,0x130adfdbc0c0b04ff149b002963d0cfa13d06902da7307660aa2fb84c340cea044d8a)]),(3589632,[(4,0x5430,0xa0250d9326086d3ed9b6a92d1d106cc33304fbb840850609daeb002)]),(3670144,[(4,0x7620,0x364a46f303daf68b4f92b56e6dcc014eb00194f73360244dfc30d8a)]),(3580032,[(4,0x7520,0x50fe60268fb74db6f59bc6603f1ed588b4d804a0a700a94ea36a535a772)]),(3752064,[(4,0x6420,0x360297ff10d0287e668c3686a01901737002e4e248c5fa608ddd860cf18015df52)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(3850368,[]),(3572864,[(4,0x7520,0x1b6cd9b04db570d58c86484f1c20e0cf78099bc49b70d805e6fda)]),(3744896,[(4,0x7620,0x2110ab169ab6d4c23874326a191b1c4b3c6a646112745a)]),(3843200,[(4,0x6520,0x143609002a53dd50da12eae9a6ddb0e09e01721f82194f0a6dc1700c0353f72)]),(3687552,[(4,0x6420,0xdb230429f609437264566db151805007c1086c44d6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(3327104,[(4,0x5420,0x1b0024e7d12010a3819b000fc791364db311ca35c7507ad830ff6ce)]),(3671680,[(4,0x6320,0x23600983d5b009fbf55017eb9b230407f70d016b6c006df80acb50d4c10b2f1ad82)]),(3769984,[(4,0x6320,0x18469a85180a97d6c991b6c9972fe023a5e7302aecfcd252c8f0a)]),(3581568,[(4,0x5320,0x131696f441362ac0384f004def3919292803917e52860e434a0e6086c1f51c4e)]),(3683968,[(4,0x6320,0x309f6f614d8de77f64cda7010e198868a1b74c1c53d8458042bffa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(3782272,[(4,0x6320,0x8003a57b3153178964015277220477ed530123f3cc47482008160c14ed69b2)]),(3753600,[]),(3851904,[]),(3702792,[(4,0x7610,0x8df9a06dbb3040af6068136db550c0610ffb3c59f878920d9a)]),(3571720,[(4,0x7510,0x4c81801402241fe262b6c0dd27406a0dca21800d43c9b64a6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(3674120,[(4,0x7610,0x435329c86dd8779d8c315d11121dcd9499b010a76839301503c84497dfa)]),(3686408,[(4,0x6410,0x136040801d354c0a40ffa6df30c61a51b6cf920d804368e)]),(3670536,[(4,0x7610,0x23c48364b20621001713d91a9ef34286ac22fe8ccc0393fc6)]),(3838472,[(4,0x6510,0x1180206ab6d5fb037f7b753023c5f868002617ab8a0dcbf0ea6)]),(3850760,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(3704328,[(4,0x6310,0x626d5b0f8c36d92624dfceb60c8c407ae824d6c5b1837c6d8a)]),(3573256,[(4,0x5310,0x186c01353c0db7421b9ac3de9be4db166c0572e254df219a)]),(3675656,[(4,0x6310,0x18591c01f3771b5461c593c4c8db62113ec1350de971321ca)]),(3773960,[(4,0x6310,0x120c516bd940e90b27219ac20de34b04443d7cd606ed12)]),(3716616,[(4,0x6310,0x8d8a310901b4ffb08ff4c596a97a199926819ee98c046db86)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(3585544,[(4,0x5310,0x4dd46dd1079d82060a87e3a3cc3b53c891b002edf86401ff7a1e2)]),(3687944,[]),(3786248,[]),(3327496,[]),(3670088,[(4,0x7610,0x2801231f0a8688c323628b00101534696cb000c5f5809422a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(3838024,[(4,0x6510,0xaa3a3d20ee7bb00936846dd21a0353359534760cdb96)]),(3850312,[]),(3834440,[(4,0x6510,0x428d59012360dac191a059a814d91cd9012)]),(3707464,[(4,0x7610,0x2013483a6a843446dc9b7c9b7246dca)]),(3576392,[(4,0x7510,0x514c1030538b0623c04f530cc0d1921d3322a9fb8d82)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List ExplicitEntry := [(3719752,[(4,0x6410,0xd82727455b7ec8e82818223606d93fda7bcd44144a)]),(3818056,[(4,0x6410,0x5cba19b54db8a168c32db6621b211f2)]),(3588680,[(4,0x5410,0x241b217eb4d4db6e040a9a8208729b6dc99a)]),(3671624,[(4,0x6310,0x300b5ae74d90430c198619e8fdc28bca08240d0fefee4281ea)]),(3769928,[(4,0x6310,0x434e1376104749a844565ef52c36d825435b1af8d9b08052832)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
abbrev c8g10 : List ExplicitEntry := [(3839560,[]),(3683912,[(4,0x6310,0xa084485a52368e050069b646102b414167e9891a7b06)]),(3782216,[(4,0x6310,0x2c739aa6c110a301937b65164fbc06216eec79819fe5069bf6)]),(3851848,[]),(3735688,[(4,0x6210,0x806db34d8060dd36286129b6dd0409b4c6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g10ok : ∀ e ∈ c8g10, c8valid e = true := c8good c8g10
abbrev c8g11 : List ExplicitEntry := [(3833992,[]),(3707016,[(4,0x6210,0x2e39cf0d626c8a00266e74a3c8db609031e8251b1d6de76)]),(3575944,[(4,0x5210,0xc263d85528066c89062cdb708709b68600245f46)]),(3678344,[(4,0x6210,0x4d803a1fb9402923d0e60146fa9433447ee0124e96a1e3d040f73d6d80903615e)]),(3719304,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g11ok : ∀ e ∈ c8g11, c8valid e = true := c8good c8g11
abbrev c8g12 : List ExplicitEntry := [(3817608,[]),(3588232,[]),(3703432,[(4,0x6210,0x36f09c2306d4df213d79d1257d8be14f74236d8a)]),(3572360,[(4,0x5210,0x47e903009451b76d928db54433d3e100a)]),(3674760,[(4,0x6210,0x6e4c809b7010dd29b32c1d29869f468ed412)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g12ok : ∀ e ∈ c8g12, c8valid e = true := c8good c8g12
abbrev c8g13 : List ExplicitEntry := [(3744392,[(4,0x6210,0x8e920d821066c3a903498980887b0444d4f66480012778a)]),(3842696,[]),(3687048,[]),(3671176,[(4,0x6210,0x47a6958595b041503c013ebe53055c7d99b460e5e84d89947c2a356)]),(3740808,[(4,0x6210,0x6845a1a22335a2d15304def1a64cdb404ffd838fd1bbf1836dc9da)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g13ok : ∀ e ∈ c8g13, c8valid e = true := c8good c8g13
abbrev c8g14 : List ExplicitEntry := [(3839112,[]),(3712136,[(4,0x6210,0x4d8a14f68c6db6dd9b6e46d926d80527e46cd26d191ca)]),(3581064,[(4,0x5210,0x23b60bd71d8426d8366e538c55dd051183436d5295b68e5335c77984be)]),(3753096,[]),(3851400,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g14ok : ∀ e ∈ c8g14, c8valid e = true := c8good c8g14
abbrev c8g15 : List ExplicitEntry := [(3737224,[]),(3835528,[]),(3708552,[]),(3577480,[]),(3679880,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g15ok : ∀ e ∈ c8g15, c8valid e = true := c8good c8g15
abbrev c8g16 : List ExplicitEntry := [(3778184,[]),(3749512,[]),(3847816,[]),(3720840,[]),(3819144,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g16ok : ∀ e ∈ c8g16, c8valid e = true := c8good c8g16
abbrev c8g17 : List ExplicitEntry := [(3589768,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g17ok : ∀ e ∈ c8g17, c8valid e = true := c8good c8g17
set_option maxRecDepth 50000 in
def c8rows : List ExplicitEntry := ((((c8g0 ++ c8g1) ++ (c8g2 ++ c8g3)) ++ ((c8g4 ++ c8g5) ++ (c8g6 ++ (c8g7 ++ c8g8)))) ++ (((c8g9 ++ c8g10) ++ (c8g11 ++ c8g12)) ++ ((c8g13 ++ c8g14) ++ (c8g15 ++ (c8g16 ++ c8g17)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 15)
    (selected : c8mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2)
    (hrange : 4542200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=7) (cut:=7) (depth:=1)
    (prefMode:=c8pref) (by decide) c8rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c8g0ok c8g1ok) (goodAppend c8g2ok c8g3ok)) (goodAppend (goodAppend c8g4ok c8g5ok) (goodAppend c8g6ok (goodAppend c8g7ok c8g8ok)))) (goodAppend (goodAppend (goodAppend c8g9ok c8g10ok) (goodAppend c8g11ok c8g12ok)) (goodAppend (goodAppend c8g13ok c8g14ok) (goodAppend c8g15ok (goodAppend c8g16ok c8g17ok))))) hp hl selected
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
def c9pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (4542200 ≤ (Nat.ofDigits 10 t)))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(3833856,[(4,0x80605000,0x180bac6000f67a820c4ea196ea18c43026bb000a2f21e8adbf3a48e2fcc0795ed800d21fae6d9a8f23f60c8c06043782),(4,0x85655505,0x6105180125f6103f5f004d6d41ab9b6d4c0d833611894de500dfa5e6806de228324dc2),(4,0x86665606,0xdb6f136e92fd64366500067a27c21003b05bd88e6bcdb066c202afd980016ae8a50dba),(4,0x77675707,0x11801313fd608fd9d40918686276bf20374d8096ff7a82003f0f0042f1edd9b63b2ea7429b19b8fc852)]),(3817472,[(4,0x80604000,0xae7a093607e758fb64c08d8260d99f80022f6a0263265fbf5b0655fedb9000bc3ed8a),(4,0x84644404,0x6c037df6dcc267ed25ca0253cb2804db6c004d97cd040152798a400c3ee649b6c02c5684200893f7ce),(4,0x86664606,0x4de04000591f66986d5f50318008dafba6c0689d14d81dd7742311e9009dcfb26),(4,0x77674707,0xb001ab8be262dc5b1e8c300026279a88848c1dc2d366a5a3a80374238e18013e1f2029628571b066db000d79fc2)]),(3588096,[(4,0x80504000,0x398b8035cc2051b173466019779024e0334b5779402a6307ea6c28e4ce6482060ac4fa71049abd02e),(4,0x84544404,0x1e202d8ee166db24c10f51ed1b634d09b82a2d80c02a38e8011bd540083fed043a6),(4,0x85554505,0xc0270fd0036c00fb7d9100d3b378820001387e89b6dbd10326bec014d41e8c42fbb0b28e39fa),(4,0x77574707,0xc30a02197a3db679b6046ba7fb10000b27c53062f237a990ab2f9b0c998099e74b44300125a782)]),(3835392,[(4,0x60503000,0x3239e68f8d8026f5f49860087fd818109fb24d80274b78a6dba520c1b2e9d042f51a852),(4,0x63533303,0x46d99b67ab308d43998fcfba33309834c7320330a7a80288df8e844401c68f7891081af000361fca),(4,0x65553505,0x5dde8002db7c4d394a1b448000c5fe130d954b23a79b6c03cdbcda608aa3d0c30021cf982),(4,0x66563606,0x266fd8005597d862b7b0017a2faa6015e3d898d22e43548203ec3075821089f746a4d0d8023d7da)]),(3847680,[(4,0x60503000,0x1b6d81b7892017e17000ff5d244302ae3a423e8e43e30092fd0290026a7e341c956003616c02),(4,0x63533303,0x340d8002abf336d8025b9fc920f13e9c657acf32641990dc28c00311f56603b0f00049df4e80713a0a),(4,0x65553505,0x216abfa40669ab3502e16b7d02281b6dc30bbdf002defa9940000827e2904e10e003457c820cff4012bfcfba),(4,0x66563606,0x6d9991aaa180a99741b683b2dc1d986945c00156b4c340c81db16a029b6c3461fe6a60085bd82)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(3819008,[(4,0x60403000,0x1bc3c3a1b8718c3473b4d8281f600044ffe11b17cdb6fdb1a5a9bfea37ef30644c02edd1c2),(4,0x63433303,0x11b789b000213f450c5bb2199c00c8380099b61d086d48c0830bf09b6e502700c11a2a),(4,0x64443404,0x591e86c0d87b7f6e10f3506b7438d00bb7400e1dd06c5cd78024e7906082000084fc198140f8002fdf0188f3c6),(4,0x66463606,0x136ddb6a213cf1cf60033eb8410ef6c7114a9b1c98301e47bbec073df9047305f8d8fca6c02f73da2)]),(3589632,[(4,0x50403000,0x230001f0f9108dbb9bdab2e2e94626f0c20749302023e67f8941803707eda0086ce0012d1d83a),(4,0x53433303,0x300851ecddb6f9886d16a0007393e89b78c1e378004bdec536e190d081cca6c2a),(4,0x54443404,0x43711ba36638003fbee8abb013ff43b360c0a10d910002b69e431ede830002e4f46),(4,0x55453505,0x10bf4da611bb42193e042d14992e0118e92f3660658953ca0236c0987dffe9b6cd4b65b4a6c0e2fa862)]),(3670144,[(4,0x80602000,0x9030020ec799a142aef5a795772f13980016afbc48db7e90002309fa85c4c87ad02),(4,0x82622202,0x308ed3ee36049a1e34db62cc21a96001359ea66c07117761d300040b1fccc0a85f64200917daa),(4,0x86662606,0xcc181800ce7e34a0c19ec82175a822402b1870a61d6768dc761c0630cc1926d9102),(4,0x77672707,0xc5b4fe3e8fdb6daa604021c2813afe6660a49c0b6c0074bfacb024008c0a)]),(3580032,[(4,0x80502000,0x236364cdb00493e64012077336002217cd980addbed5c46ed60790b426),(4,0x82522202,0x800bb042f2bd00019fdf0c5d5ec00383afb4083de86c98817ac0029aba08403f98c00275f8936473c36970a01a11edc2),(4,0x85552505,0x4d8034053f0c01ba7000315ff66db120377913d9888ae769807d27b57304cf2c000607840c4065dc00ae7d1ae),(4,0x77572707,0x806217ee8a24b46d136dba7683a1600146e8ccd8688307ccdb01c8579d26f071fa2a)]),(3752064,[(4,0x60402000,0x50c186dbde6b601935fe518302a86c00081f856096bced430474ed20a97a77d8800be0f02),(4,0x62422202,0x18070a7e1b4c84662f3221b76b6dab360711bf8b6db24809837001adbeb18083b30fb2),(4,0x64442404,0x3601b297fc135b46ec9a207156001facc059b002417e21b2be002cfe8d788c44006a3a12),(4,0x66462606,0x6d80150dbf49b264c00419f5594e7001bef2b93048cb87988001a179b11b00024bf81843b5cf1e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(3850368,[]),(3572864,[(4,0x80502000,0x6d85d21fbd0436898080f307588c2600683a2b3049171bc8e8ae40003fbe2d00fd2da024df2),(4,0x82522202,0xdbb3603aeb3f3520297dea0c9602c7f7498234bc000695fb10c016595ea9866c47e8cc21e2),(4,0x85552505,0x460efce320084b953600b9384db0c9b75f74c84463db6a6dcaa04300a0600142f92),(4,0x77572707,0x2795802cfe43656c1b0002cfd118430001b4fd9394db0039d5f10409ca7c1399038be0084fa1e2)]),(3744896,[(4,0x80602000,0x1360114ef46c1549ec5c50a68607a45e9484b980092bea941b662001b05e26d089a732),(4,0x82622202,0x1181ad0fa16d9250d836857b424d7002d43e4c407f8030ff14dba40018f799b6dc2),(4,0x86662606,0x6c00c62ff4d2a8603033e1d0040112da81b0af3a29b8ac696d0131400e98fb9200585782),(4,0x77672707,0x8f7f007507ee400c941f349a3b48c4600099fccc3668c00150d7a2220f30001067a2)]),(3843200,[(4,0x60502000,0x306c6e6049f7367cc2382ef30d9ee95800c2a71b2aadc04735d8a14a6db6c6293cf02),(4,0x62522202,0x30121ddfe7b74a136ef80db6d90cd1c019569af436000263fa4db6f480fdefdaa),(4,0x65552505,0x118074ffb6ed80227fb4c5e7580249be14802d89d0f1513722f887228001d17a210c0d91bc86c224e6ce),(4,0x66562606,0x33ee010ff2adb668856e43a10c001c8be09914db003d138cdb6491409a831e836e6d8a)]),(3687552,[(4,0x60402000,0x1096801efde291b1b628ba53612077281d186d1303635dc9206804efefe8e9b30aafe41ba),(4,0x62422202,0x628b7b3032b074000405bc5211b610000a53f194014ec7ff93649b30846da2),(4,0x64442404,0xd80160ffa9002ac53f82300b0af6695030191f43b4c16ebedc1000227fda2006d1ff149a6e8dba),(4,0x66462606,0xd800ef67c9edb7500b5b300360666efcb26d0d9eef4c005a0f60510c00316fbb30004e47da)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(3327104,[(4,0x50402000,0x6db76c9c6df126c05378f54b51b0003cef6481f08e3302436c866980fe4600041bc4340dc3e),(4,0x52422202,0x3600bf7909535983e4db6f9991126c52836aa2791b0002fa79a),(4,0x54442404,0x21b11017d2e40d2800210bc03b0e00fd70a483636de246e08c170393d9e),(4,0x55452505,0xa0868446db649848bf90744c02c41de6cd85047800957e248c06624de49b61ecb7eea485fa02)]),(3671680,[(4,0x60302000,0xc3000aa3c1721fc4f5a614a1c069ca581a1d2ec9ef5ca14fe5dacd17c802041782dcff22),(4,0x62322202,0x1006869fa46db46401628388d80b8e60006adc2cdb64227c86d1a6dc218004a9eae),(4,0x63332303,0x2803a37c000e9fd841c01232076997fca4469c00917425980230044438d61d90c01337ef7920e8db86),(4,0x66362606,0x10d8ac0bb7deb3051a7ee54d9228ad18d7092e82db600b697f26db7c788c27f42)]),(3769984,[(4,0x60302000,0x36c20f3e81a1c180091bf25300016af888c0eed3e84c209ef3ac13f3ed550c0c04fbc0035de06),(4,0x62322202,0x1b600f6bd9981e32ee430bf00139bf35b008827c26dbd4565a003721bfd99025f462b607279f3a),(4,0x63332303,0x143000f1bc5b11f0ba397906f5e00b49e831c9ee00191fc25803f2d7334dab5cb27913600bcaf60edb66),(4,0x66362606,0x1433ceb190c9b6c31afc7a39c79dc01483bd5a10193c0031fff2d36d81b051b3e1012493c001c4f93604d20f0a)]),(3581568,[(4,0x50302000,0x36067597b5367a430c208671d34c5ceb0c9760037eea73051c76a46c54078dede33009c156782),(4,0x52322202,0x6c830df13e8acd9a680f338ea236db23e0ce626c2291cc98849c012b34b36c8039433cae),(4,0x53332303,0x2ebb40063e57ba613e4d4ff4c02e67905857430536d11a7f61ab0862cc10b0085cf19002481f76),(4,0x55352505,0x36c016c13dcd97873e8609b0201f4032304d8c1e5785a60d3e00f84db66580011c3fe2)]),(3683968,[(4,0x60302000,0x18248073c4542f38421ff009767b7413f908f0714a604a9a82ac45cbf339b6010dba),(4,0x62322202,0x236036fdf9b409c0e648e525a321a346007ebc084a7e41c9b2188cde3f4149b710008bd8001457a2),(4,0x63332303,0xc83f9bf800292661063c15c87af10c05646000c2fa5136d19b21571dd2f46db74c025ed89171b9b2),(4,0x66362606,0x2c13a1b9300ad37ed36002b8de6b0114bdda9b6d8c006a7ed70de30106f60610dda)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(3782272,[(4,0x60302000,0x301fa9e8246e9f0abbdd26038718001027021aab00b0391372982bccec3536c3c384732),(4,0x62322202,0x21b6821b60981a21a108cbe0085b4a53706c150f1d0a8c0007e9fa61f2702),(4,0x63332303,0x3600301f9186c5ac7b98293017c3db230d21fc491b000361f91a36ca13bd9b03ebbb88db0029bffea),(4,0x66362606,0x1b6c8c300157bc598037f3800a35712db001d2be99b39605de6d8021c93d134ec275f982)]),(3753600,[]),(3851904,[]),(3702792,[(4,0x80601000,0x1b6c0d813d0fdaaa0695fdb9b6d1886da3041460048bb10887a6da2),(4,0x81611101,0x12fde60eb52d436c056f79b94917810421ed59b14400b15c81983ac6c52),(4,0x86661606,0x61c97e61ab60409b0098a79cd1cb400a49a5a12c6800207cf36d800d55e89b78d501805c21f82),(4,0x77671707,0x6c0a492fba5836cf100092bf639cd806306612c9001463dfa41be4d87f04f6ecc01a779a)]),(3571720,[(4,0x80501000,0x1008c2ec718b919ea5009ad80040f90f86180023a79b300f80d8936dbd6c8e4db0013ffa2),(4,0x81511101,0x3042005fff9a2818006517b284111803c4b4b4506c00095cf931b68d8650142e8250caf69e9ce),(4,0x85551505,0x286000445ee6db7efa6001137fd4314dbf60d0c040ce91ceb36dda6c0f1e7f63818c76106a),(4,0x77571707,0xdb60f63077a6028bf74283059bd5d08e09c0351d2d0b97a199b62998d57983a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(3674120,[(4,0x80601000,0x30498ff7c50cd11888d800474fd59b9700b93e053f1257e4074e),(4,0x81611101,0x3600d55b0427d701307d80b36103150782d85300ca9ec42618304cdc87a6c0089ffc8daa),(4,0x86661606,0xc47dba20126bd9a6db64609280c2f4d00db748e1dcdc60d800413f56),(4,0x77671707,0x4304a0ed36c584ccec2766094c4ffa441a7d838936dc186811a12)]),(3686408,[(4,0x60401000,0x1b6db0804ebe8c91005f27494000c007f24062df6e9182630a483239ddec12),(4,0x61411101,0x4db5630269b021e79a183fbd6e4621a70e61850c5371bd3bbb8d802538792),(4,0x64441404,0x360b6cdf886db6a456602c8e8ce68002da7f91b66a134fc015cb61a2d800676ff2),(4,0x66461606,0x431480f2bfd6a118a760cdb72f23606380164344d80119bf6627319771a)]),(3670536,[(4,0x80601000,0x466bb9e001ea742361bce3c69b6d96cb5c5b00026ae411960db548360033a3faa09fff4628de84822),(4,0x81611101,0x241faf360163f221dce8d0c1116c314da1a11fa0a26000032af446014f7c02d74ff26d9a),(4,0x86661606,0xd0625d3404c055cb7b336f8c1b61b4790424ae61cdb6c536d8dcd16b43a42),(4,0x77671707,0x370fe4335b6dca6dba36ed0878b2847b3054c2bc711b02fd7800102792)]),(3838472,[(4,0x60501000,0x4d8985ee743b2830021c7f1b00554fb480e9730e236f123006906ae),(4,0x61511101,0x1b629c14631625983918600813d91c19984223d42de82d8e7708d8a),(4,0x65551505,0x11d1c032f3c69837491b05ec8d1b64dc2d803646fa340fa3edd63ad6f02),(4,0x66561606,0x880db503a0617e03d37be4600779ef5400217deecdb6c960e21ed83b06d9c46d8a)]),(3850760,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(3704328,[(4,0x60301000,0x81a31247200028c78b36c003cff63025c75b135b46e56dd2a3f7aae26da024dd1ba),(4,0x61311101,0x8909c00b3fd67190b2e342dfe6d89823b4f4766c9508f431d89b60035f7e51b3b80389e26),(4,0x63331303,0x7002ca24f56822e0b466906504c00188f084364d8172374436c418e6d421e66c0e6c1a17b56),(4,0x66361606,0x6c002bc792c85c381360d18aec01ed6829aa608d3dc90df5b98722c7e6f0db66)]),(3573256,[(4,0x50301000,0x136d91837b3852807c3ea121002da72801f280311f949ba9800d77f8d8131fd8a),(4,0x51311101,0x14014ff81b50fd4c02838f24068d6002bef8933170f6adb66984b3660e6190af442),(4,0x53331303,0x1b61b73b682d04b4998626c32ce006a384069b788428d1db46c01bd4f926dc112a),(4,0x55351505,0x230ce761cee91e47cc00196f4091800557f4f89ffd1b14db24c1b2bfb22356e)]),(3675656,[(4,0x60301000,0x111b96305a972f01bf2f0307b3b810a7bedb180b2dcecdb6ecdaa),(4,0x61311101,0x1a69c008fdf608737c6cb3f468b1f03ded8350db834556a6bc69180196bd0dbc6),(4,0x63331303,0x6c040f7298671f74e6da9b028f1f4a6d80bc6e8318012d3bcd19a9a361c2d8065cd826),(4,0x66361606,0x367f13e43e4d3b9930613ee3580955decc0f63e932d6d0550d807b35ea6c058517aa)]),(3773960,[(4,0x60301000,0x1209a3de65043a148c01967b9c8d808c930ec0ac1736294a3d001073e2a6db646d8a),(4,0x61311101,0x258e54dca6daadb008c3c29b1466f75004405583e8c74366f00407b14d06d82),(4,0x63331303,0x203cfd6002014f7dca10c0801347e528005aa3e6a180248fea21bb304127e16),(4,0x66361606,0x30285f61d4d92db116f7980013f7826dd0cbdaad6c1159f8010278a181a1f8e40003d0fba)]),(3716616,[(4,0x60301000,0xdb1bc2cbb1a6db64124ea0c0c0fb3cc01e62983d0c56d8a176ee0d44304412ff46),(4,0x61311101,0xdb610ca17df61ac8c3e05a85aa052531d4001e305f4f2830101b76361187d9210d9ba1023cf99812),(4,0x63331303,0x26268109d750003173dc95ac045eea4618604d3e82c825b76193602fe7fa0a174001bdf82),(4,0x66361606,0x1a87221b649b6e9b25304bfbf7830d9241cf01c8ba362303281f4a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(3585544,[(4,0x50301000,0x320ad8b3849ba603ae3da1b5133b000751c28c1828be8403b0ee6c808dbaa0b072),(4,0x51311101,0x1c29ea0b65807f7de98066d7018241ee2480054ffa19b590c0055dfea6c1f6ff9802014b4fb6),(4,0x53331303,0x2600617eed301a69a631ce6c02c7390c36aa6db686124b47ce608ada0b61076e86),(4,0x55351505,0x9b6c90096bb1a850ba0001ab7904334c08d3992c244dc0022ac20a4400abef6c56481a2)]),(3687944,[]),(3786248,[]),(3327496,[]),(3670088,[(4,0x80601000,0xc1804c1bea6d922012eef419b66eab4d40d36443012c0ef4b332c0310d81026e56),(4,0x81611101,0x4052fd026d43b9b00e27800142e1022199743d4db62980bf9b2fc4db6d0db027c97be9fe),(4,0x86661606,0x2831207f4749b0ed5ba42c625fed1164ec00e2a27a2620df8c1b62288d2086),(4,0x77671707,0xdb6a400ba342714189942d36c534032b9839a6da1936e5c81a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(3838024,[(4,0x60501000,0x4d813b7640de2a1b649b02cc4d04200594be698919e46d116db06),(4,0x61511101,0x186a3a02db74981404726ba6ec1b36097b1ec0c8691aa6d92),(4,0x65551505,0x1b285a6c5911613078023a740a4d85637db1e64c4ce5a3236dea),(4,0x66561606,0x403527635986c1303f1eecd801b17e132992743b993c95e8546add1cb0de59a6a)]),(3850312,[]),(3834440,[(4,0x60501000,0xefae64611d1a8020c5f280cde2544b47a6de2385fb14b02171e8d6),(4,0x61511101,0x11a346e50c5fec1a0c2e8ae849981284ca01502ebb4811f2),(4,0x65551505,0x14eb462940b9b6e6db241314f6010000696f87cd2106d026),(4,0x66561606,0xcbcabe820c41a8226dc36c149cf4324d268c8d4521d87346a0010b6c12)]),(3707464,[(4,0x80601000,0x228a2824c1de68c0c7577b466a1800118fa98ff4d800856e9acd9805e6c12dbf98a),(4,0x81611101,0x12ef9bac115200e171e810d5236002a8fd323a9b6e4201bc931e6e),(4,0x86661606,0x2822ad8901d31cea0c00c3fda2dc3b7abba23cd9e6ae6a0df105489df01a87b418e0351a62),(4,0x77671707,0xa0db0212528718d6283765050a98a003212)]),(3576392,[(4,0x80501000,0x33e0d08da35c53d04b6db137416d411889e9f356620c7166fb1808d4f5a),(4,0x81511101,0x30d88a029b60005c9e66db774da80681ff90826af186ecdb16),(4,0x85551505,0x6a0964d66c0012a5fb7557cd94db72706c8c911606dda),(4,0x77571707,0x11b430dc1fd02adb20936e999400c94a6ecd47a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List ExplicitEntry := [(3719752,[(4,0x60401000,0x11910d80271f8a6daad1269a124d92468b0b6cc20e486d8a),(4,0x61411101,0x183310a750f4dd08d907403600e87a842500012a783c432536ccc2777d9a),(4,0x64441404,0x4a04480d9266196c1b912e8248063ded4a60e0104f4541036a604061a1a),(4,0x66461606,0x3c1798b8a0466d91b60cd809a9a821b74888761d222)]),(3818056,[(4,0x60401000,0xd904d80da7df261d373415a8d4404c2ba01604643b18cdb148d9a),(4,0x61411101,0x26fd1c01c400920f7a460487ea08d9434d15eba2b100b72f454406),(4,0x64441404,0x9472006e9f446419961bcfd196ec31b6cc436db8360222f501128436d92),(4,0x66461606,0x640a2354cebc1a12db64810335836cda074757e0fbf3a1985beba1a)]),(3588680,[(4,0x50401000,0x48325ac16ce80886cdb605e5d214d409b7688d3f6c521c2d0c5a52),(4,0x51411101,0x6a2140263fa0166d432d935982fa720248bc61593712086),(4,0x54441404,0x140638db76a7e6d8c0ecce17c4286b6444d96793b046db2),(4,0x55451505,0x302dff6c1e9e336c543046068e880d34d0dc081c9b63703c3b0c81a2e3e81cbe)]),(3671624,[(4,0x60301000,0x1005c335071030fba05cdb012c9d434c36c9983527da1ac151253d049b6d9a),(4,0x61311101,0x8080cc015bbd04b4049739ec5b7ccd82d20091861a848d03a822),(4,0x63331303,0x2b3f73b61e8fa87a1c9ea1ab6db6ccc305fe686c03ec3f890653f081bd2418a),(4,0x66361606,0x184000e846033fd091823426c8e9b7aa1802617db483900e33a69009000713f6e)]),(3769928,[(4,0x60301000,0x1b6d84303feea1e91e1803d9fc24d89b689b0070b7ba5b00952fd2),(4,0x61311101,0x1355a429249737e401b66f34a1a193d36c0c09c57615e),(4,0x63331303,0x803e7390151b1630d8d95befc8529807b5c4db04dd3e419945103ac7d82),(4,0x66361606,0x101f8684c8da2601bc5ed1425a36e110d81c217a5194d53d08b0a5fb16c0d77686e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
abbrev c9g10 : List ExplicitEntry := [(3839560,[]),(3683912,[(4,0x60301000,0x2c7d428c557e00823a4b31af3eda0b02b9b0028df42300989a3266096089c3a4a),(4,0x61311101,0x4db920e1362443ce9e6de227b300a2b580c424a10017ce826d9a),(4,0x63331303,0x6d88850566ca1abba0a80d0bd924004c2f636dba4d8d40a),(4,0x66361606,0x60c9c4c04861fa78717e807308727cfb614502c1ebe345f619941a)]),(3782216,[(4,0x60301000,0xd0020337691b6dcc0b8defdc84936c00761eac46e461b86),(4,0x61311101,0xa036fdfb64452f649a6ad82dae06db7ac546da36721b6c98a1261600ec22),(4,0x63331303,0x308d39054db844033c69a30dc246d800de5fe8a06c9280123b50034832),(4,0x66361606,0x9b65803bb7d1321b6045a6a129b014d5e8d301027b54db233ee8d8a)]),(3851848,[]),(3735688,[(4,0x60201000,0x121d90db68b043d9e77cdfa99261b000c93db1727082060bcff66b0b52696e),(4,0x61211101,0x9841db3dfb100ba5d650726009d61ee517ccb0026c022a4f830921b61d36d16daa),(4,0x62221202,0x6d9a41648013823e2f990f3e4371067300007f7ed21438c06effb44d918d161c9321ca),(4,0x66261606,0x1320f795ceb003e73c16db4131f4669d027eacca0e3600c2ffe9073b06d00468b63de)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g10ok : ∀ e ∈ c9g10, c9valid e = true := c9good c9g10
abbrev c9g11 : List ExplicitEntry := [(3833992,[]),(3707016,[(4,0x60201000,0x3602351ecb0d602a6c188e503a0841a372d024be00483d1448000133fca41df46ed7568dba),(4,0x61211101,0x21a223d7906b268269b802bbca0f480bd074233e97472c430158e1ee1b101f5016),(4,0x62221202,0x6da11bd62f6700ccba087ed81c26d02244e7b033601560bc53641683d0adb6c001177c2),(4,0x66261606,0x254604899d21930366b0097f7a802d8042b3d580097bd59b6d9110b5b5bd18e)]),(3575944,[(4,0x50201000,0x6d89b6daa407d45cec8e512ef50650db7498f400a993e49b1a13976a),(4,0x51211101,0x36a156db74db62272700813414c00427f46d1d3046c02b007f4f666dca),(4,0x52221202,0x5062d22fb1a9820e3ed8a6cc493328321503d4d8f67af9b6d926db2),(4,0x55251505,0x49c01000179feb180145fb3286cc5117ca402103e566c34e35d08dbf6)]),(3678344,[(4,0x60201000,0xdb6ed8332fe8367cd800b27da1b709b00823f46c00293f84c1796f3005b009d7dc2),(4,0x61211101,0x181d53ec4306e6cdb6026b5f06c0ae96c1246db110001607ca6c170201e2e8011f7f16),(4,0x62221202,0x43666db07cdb7448273e8690870990da08023cf0c006db7a60da7bedaa),(4,0x66261606,0x309007d0460363ed80589a7e4370e2ae669b6ed50016cfa0be4004457e9b448ca3a12)]),(3719304,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g11ok : ∀ e ∈ c9g11, c9valid e = true := c9good c9g11
abbrev c9g12 : List ExplicitEntry := [(3817608,[]),(3588232,[]),(3703432,[(4,0x60201000,0x80275f0821b6d5323b2002343e5264a748d80212f41001b36f76),(4,0x61211101,0xdb336c536d8d8017b3e098413bcd8a18be0dbf474dc2),(4,0x62221202,0x1836e140807d3d50094f610018adf5a026c426d8e844400b27b05482b02721a61806c607d2),(4,0x66261606,0xdb68b0201f281130388bdd9b669698f006beea020aaba3669b010730f87a1bc6)]),(3572360,[(4,0x50201000,0x1082ce593a5b605fdd29d36c16c09ebd089027db840800361e0011d39d118b906dda),(4,0x51211101,0x13008ad8002e7e2086d936c09b6dda011c3da8fd6800bb7eaa6d99316),(4,0x52221202,0x6da9b6fd36c3e3f3a05968ecc1b85b600385faa8c0045ef1446cc46f9e),(4,0x55251505,0x340885660102b8c0af1701936c958f1b982fabc3e16c01f27b7af2283366c006)]),(3674760,[(4,0x60201000,0xefcc035ce051a6044bc73002b2e846db709087f368e19ef4f48058f8014bf4353005c4f96),(4,0x61211101,0x18228b44006db6004e6bc1360839574334066a8f6c8a03320d5c008f5a85261b6ecc12778010b792),(4,0x62221202,0x1836001977d4db729b003469e2506c01076f14db686c009c3f26a061a356e6dea),(4,0x66261606,0x40c88da2a0754e96e6dd943f48d3b9aa80226f52608ab59828540cc1ba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g12ok : ∀ e ∈ c9g12, c9valid e = true := c9good c9g12
abbrev c9g13 : List ExplicitEntry := [(3744392,[(4,0x60201000,0x16021433ec0188ff9b7a4446261650363689cf4741a0fc68c8d8a),(4,0x61211101,0x50d863c077111b002c33d5353a2e92a05707206f88008137d9b6c9b6001ad5ecf0dfbb006),(4,0x62221202,0xda4b21f21e0d01336c2f1df3aa0d938bcfa00a987e030e59b6f86015a607aa),(4,0x66261606,0x18407e5e9a11334db6860115b998b7bd8136d9b1c19cc563109edba)]),(3842696,[]),(3687048,[]),(3671176,[(4,0x60201000,0xe074c165000f27f419260142f51b7c8c3036c93016f74510dc2),(4,0x61211101,0x106d04e553688a0d0c2007282dc59a601f0f3536e14c164ccd08a1a2),(4,0x62221202,0x36c16e34742084dd3cd8fe813de6c010f2f36608e1a85181387b70980f3bb4a1e2),(4,0x66261606,0x203ee3fb953cdd394db81f6b0c034cc04800300035e77f8d3bc04413e9900982bb56dc2)]),(3740808,[(4,0x60201000,0x160c009efe042c64366614934736dbc4c0de2f6d8db6a917be626d8a),(4,0x61211101,0xa2ba19202cab0010a7414d89de0b082546c881764fa38d900f746f43446ec04a3cf0d62),(4,0x62221202,0x8c805e6a0c56c13fd7a92266602f9c2026906c0a24b7a91327800f17b06c481f1001f0f9a),(4,0x66261606,0x6db2434d182873858018d7d4c8f117c1c01127402c3012b73c927d68e3737442)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g13ok : ∀ e ∈ c9g13, c9valid e = true := c9good c9g13
abbrev c9g14 : List ExplicitEntry := [(3839112,[]),(3712136,[(4,0x60201000,0xa1b00fc35074b37b0027fe411997a35a611a34c25a25748436c190798f00314f281d9854dfe832),(4,0x61211101,0xc301d75c872dec1a6c32f3cc4ae5b0d98200316760519074b241c0940afda6504a),(4,0x62221202,0x180e3f98db034d3a7b36db736da39b000e46f8108298cb264320800130792),(4,0x66261606,0x6c01d168c2087c344699bed53412025269c820604b1af9b450dba6c149fe803640719e7a3a)]),(3581064,[(4,0x50201000,0x2726d92b003ff1edba4768800d79f70fb60520ae88900172fc9a836),(4,0x51211101,0x3113fc207627ae020dd0d3604098e43166fb464f4da1b02d96a1c9b6eb6d8a),(4,0x52221202,0x1b02adda42db00065beee6087093d9bdb6d9b36d8aa0f1804f3fa2a6c02b2eff3600c2af72e),(4,0x55251505,0x33fb4027635e630c9260048cfd9237643b4c048a68a601229d6952f02f9e7a6dd02be)]),(3753096,[]),(3851400,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g14ok : ∀ e ∈ c9g14, c9valid e = true := c9good c9g14
abbrev c9g15 : List ExplicitEntry := [(3737224,[]),(3835528,[]),(3708552,[]),(3577480,[]),(3679880,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g15ok : ∀ e ∈ c9g15, c9valid e = true := c9good c9g15
abbrev c9g16 : List ExplicitEntry := [(3778184,[]),(3749512,[]),(3847816,[]),(3720840,[]),(3819144,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g16ok : ∀ e ∈ c9g16, c9valid e = true := c9good c9g16
abbrev c9g17 : List ExplicitEntry := [(3589768,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g17ok : ∀ e ∈ c9g17, c9valid e = true := c9good c9g17
set_option maxRecDepth 50000 in
def c9rows : List ExplicitEntry := ((((c9g0 ++ c9g1) ++ (c9g2 ++ c9g3)) ++ ((c9g4 ++ c9g5) ++ (c9g6 ++ (c9g7 ++ c9g8)))) ++ (((c9g9 ++ c9g10) ++ (c9g11 ++ c9g12)) ++ ((c9g13 ++ c9g14) ++ (c9g15 ++ (c9g16 ++ c9g17)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 17)
    (selected : c9mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2)
    (hrange : 4542200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=8) (cut:=7) (depth:=2)
    (prefMode:=c9pref) (by decide) c9rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c9g0ok c9g1ok) (goodAppend c9g2ok c9g3ok)) (goodAppend (goodAppend c9g4ok c9g5ok) (goodAppend c9g6ok (goodAppend c9g7ok c9g8ok)))) (goodAppend (goodAppend (goodAppend c9g9ok c9g10ok) (goodAppend c9g11ok c9g12ok)) (goodAppend (goodAppend c9g13ok c9g14ok) (goodAppend c9g15ok (goodAppend c9g16ok c9g17ok))))) hp hl selected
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
def c10pref (t : List ℕ) : Bool := decide (t.sum % 3 = 2 ∧ (4542200 ≤ (Nat.ofDigits 10 t)))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(3833856,[(4,0x900600500000,0x6c050897b7622c7802ec85bea9b002dbe000250fc2c041c7c00220ffb6d8004bd9f4cadedc003b9c0000d4390940fd7b6d9a60001c9fca),(4,0x950650550050,0x461991a6e130de9b00045bcfe26c982060020e7d046c00fb19fc45064c84db2),(4,0x960660560060,0x4ca5376001723a8184013c8bfb37cc0469ecd681c449c000419a4a6db036db6d42b5edd093c8567e0025efd044b37b66997700e856),(4,0x880680580080,0x4606adf9a388c008893de6db683f9953000054bd4117b0ccbbd8000317d0198266e50393601bcbcdf54c800913bbf236da2),(4,0x905605505005,0x1400c9058000be4d0536d8a58366d8072cdedca6a1b781f978000aa350b7616560110e8db31ab9c0041da782),(4,0x955655555055,0x11b626c00455eed36e028bb1d00106680051763e8e4d800074ffcf3f5a8006afb5086203fa0004c3780c0194fb0035a1ffca),(4,0x965665565065,0x1b6c004707e88dbe50b37b46ea8002d3f0000ec3e8cdb0000407fe4389e87acdb083eb7ecca1fa),(4,0x885685585085,0xd0079a1b680c6195e81530247f80062b745900266f0000620f049a0f60c0204e0001443ede21815cd940e0db6051b4bc80a),(4,0x906606506006,0x8d9a6832e967324ac5f9d1b02987e0008ab3e09b01381ed1da0f0f65a1336c002dad3eec782e80000533fb6),(4,0x956656556056,0x36c9a43134782003658f7ea6d8789cd8001059610088d5e2309af1bcc4982a610e000044fd049b746c00124bda2),(4,0x966666566066,0x80001b28781002a8687bb3606b52e825008a16000e1d94049b6dc91b0032774629b0130efc0000a17a088c02525e7a2),(4,0x886686586086,0xc074c7000187f431b0083ddee5100091ded5230fa3b9bdb336c000feffe40441f0003fc6f54804f6da108c0023afd9a),(4,0x707607507007,0x30d8139198000f9b00016678a818fd600048bb066db54db6db3b6db66506c06897d419d565e8da2),(4,0x757657557057,0x750f400161dbd02f3d86ac21804cd6ff1000ac1fc13600b1ee8364010d0047ab8804ef5e86ecdb46),(4,0x767667567067,0x23626db6af362a1ea60002e676146181d879830665940db976d97a8361e8766cb03eb000ecdfa14c3480f00083ff82),(4,0x777677577077,0x36c002039fa1b6000234f3710d80fa0bb61046298011bbdaac8ad3038303d781b664bd3aec0a)]),(3817472,[(4,0x900600400000,0x2c1800044fe8d8ebaba000144f3d136733bb0023abe8e90082849fcb140c5956ee0019ac7c130800bb0c56c01570e78a),(4,0x940640440040,0xdb10801fbffbfce6cc1c9e8db19babf40005c0cf248c014c3a05340f558003cee11fdb6000491f8a),(4,0x960660460060,0x468cd4896b78406a027aa3dd25000460bf0040d8003b2de6886d809d51df86d80201b80005c9a82b30b32f80018379083fed82),(4,0x880680480080,0x6d801cdd3cc665e027ff08150b89cc0000893d4c457e006658200b9941eb600687ec29305a85a7799032d67396),(4,0x904604404004,0x180955ecd6d80cb9b74326db1b4c924dda0005dcf6a6dbe4982a02873d0c561bd80001f9cfba),(4,0x944644444044,0x13000ffff686db6c3c8bf4356575f124a017bee07f166d80009ffd0e80074a6bfd4d806b57fb32018049b04e),(4,0x964664464064,0x230002edfd236c0001997b3a6db724dbd640e73780411a7fec206e6dcb31d9d09cc82a57b6d82c5640030017f3e),(4,0x884684484084,0x9b0015a3791b0000e97e1369f95e9a10bf7801474fe29360004c77c09e33a1d3c803c897c8430232fe0001a8fc2),(4,0x906606406006,0xd800540f24d800088be13619f81b7e6a6db34c300027af83b035d113e4e281b67e64a7b9dede779800001faf46),(4,0x946646446046,0x36950a721aa36f91607016fe8d1db0002633d5941a8e4f9b36db6cd6dd2),(4,0x966666466066,0xae0d812606011a5fe68ddb8088b21ab682a2718003c5d836a02035ef8e86d5436d8b36d2e77a9f416d031149307ffa),(4,0x886686486086,0x40a673c004023746886130ebc000f00f081d2462a518d688a1c0461ab000033fc20062b3f3024c2473021808fe690cdb0000369f515dbdb6d9e),(4,0x707607407007,0xc11147b24da2c92f000188ee0d134dbc11803b6c00106f43a671bac01851f486d80fdae834db0915efff418b6003fadeee),(4,0x747647447047,0x3790107911a31120f4286a6c99a89cc1a321b00944be8e6d80111fbe478490c721bc715468000b57d92c35b0fb37e),(4,0x767667467067,0x36c34452f2808c1a8ec36446025a2fa5aaddd180040eabdd9b001127bc362de49bd010803035e00030ff43536d8a),(4,0x777677477077,0x36c08c6279f49b600249c1ea9b6cc4000355bd99b000875fe8db000378bc5cd810e9d5bed0aa2e8dda)]),(3588096,[(4,0x900500400000,0x41be168dd4062de8c4c2a83c005f85f44460678be86b6cc040266dd00b6d80cc634d460db85b31cdf9a2),(4,0x940540440040,0x128b48c46cdb80013b6d40550005d5e0000c3ef8119dd7e54350e71266c86ae6000203f7c9448ec326c0054af82),(4,0x950550450050,0xc3b952fdd1897e6c0002ca5f966d8022fdf9aa1514e9a0a6c736df70b2300923c001b7b404db729befc01837e000582ba822),(4,0x880580480080,0x205e5ca06c9007ad8c0001446909b6c0224c0fc11b7aa60303e300004c7d8236c642d1d1eb840001d2ff1b301946313507ae),(4,0x904504404004,0x2000891bf6b236cd98afdf4000031dfa24057f160008321d068779ac0da18c59c860c17568019aefbdcc45dbde2),(4,0x944544444044,0x7402c74980015fbea02506c00cf3de26407f4ca60000551d046c0337c60000d87a8229bf48c39d41dc873c4200c01de8246dda),(4,0x954554454054,0x302656ba0521895900c78b003637c83b0ec3681b14c36001cd12f30206e1cd8032252f432920bc81ca),(4,0x884584484084,0x800d17e806da20c2c0031f7cd511b00802a59d3d0f27d1b6e8d8006ebbc10d81a800b285ff75b6df2),(4,0x905505405005,0x4601ab70f682198d4460c8220ef5ff953048c7403604749bfc4db0d504657820048836fb2),(4,0x945545445045,0x1b5780597fe876602087800141efb7314fa6006fab581d6d800a57ef99887a109abd43025ece78b63000006cdfd2),(4,0x955555455055,0x1096a0016d0d860912d6638001021a80b36c0339b7e942167278000851f24e36c6b000d4fa12c3093c0009abe98db3db5186de2),(4,0x885585485085,0x1b05349e833618c7f800543b46a981a1f400004a3fb93f6e8d92a2107d36a0e421fbc4001844fb1b69026),(4,0x707507407007,0x301928e000d687431b7cf9b6d536c10a44ea16cd802a5fb66e80013a9fd4d807fd6ff8a004a3ec42),(4,0x747547447047,0x860812f800122ec08c33d0056df0f34436000beaf219b3f6e998d4eb980004653f9c646e86edb0055433e48024be92e),(4,0x757557457057,0x1e77437485009df4fd0688c0123aaf70cc0e3f31de4f30191300084f50626d85329f3a81a155f30029cf7f8200326f0005093dda),(4,0x777577477077,0x9b08270dfa3d6de03c63ba09180028bb1fc48052722bf249173004ff9000021e3e04301b4e7d043c46d421b03876587b2)]),(3835392,[(4,0x600500300000,0x10d8ac125de6ccc23f93704200e25c001fdf50565820f8d2f9a3336dc26c40c1c4a0684a18108fa078a),(4,0x630530330030,0x4081f736260040ab7a228004a717d0d8066711f04dc1495670000588c20b543009f28be5365fd62c0002c9e810c001a387c2),(4,0x650550350050,0x183096edcbff11b62c740001e7fb9142730001b79afe44081468daadb0021c3df8a6c0003ebffae4013e0b5026),(4,0x660560360060,0x6d80079617c88056972182a185a2d33d34db60e5003e7f626c07f7dc2981ad06d029a0f29bf40000155fe2),(4,0x603503303003,0x1b6dcdb668b8dd00003ca5fb38a280e8c1a32d6600f6bfa29c7ce6800ea6c7826da00cad0c2016866b5ebb0000109f8a),(4,0x633533333033,0xc025ef0005b87eaa99a3ff1ec20c4d8288c97204c86000278fea4467c0175de839838dd8008d2e8d49ab2001d5ffec6d0085177d1ae),(4,0x653553353053,0x9802f9b7f00823566db2236028611f249b4d8226d520110fb0017cb3fb250300fa7c0001345f0e),(4,0x663563363063,0xd804c3137dc98ef0007303ec92300404efd2406449e00181df7ea01c8b8003b0f200b60084ed114205bf000bd0b6096c01979a1a),(4,0x605505305005,0x9b9361677bf7f9710c50a53a0540ee2adfcda6e001c477d1a9800709fca61b6c85b3bd1c88d838c72f7006),(4,0x635535335035,0x4d800fdefddb02db3c00185e9ee999ac7604d60db3d36002157de6fa41b002a6efbd66180539fffcf6c1bcfdb36),(4,0x655555355055,0x1c820ea4c005597a819b6d93258ff00d879bdcd801ad362d9b070b3b9f33617924f444db350fc0000983f3360145d8ff2),(4,0x665565365065,0xce000073eff200b974353002cebc5b122ff000837dba46d80eb336bd56d934db6c12346),(4,0x606506306006,0x36c005c5ef14a0600022e5e29c1ad5870000717e8523067f6b00012a7c208791b728008147db26c0858b0002f3f405376),(4,0x636536336036,0x852006005f7bb0eec1e1bc003f2fd599434db6e1e4007b09fec80ab5a3166c812774d1122b680115de0001836c1a),(4,0x656556356056,0x320e0194e00004e1c839b61508e1840a8436dba0b339800da7fc5302485ed82c11a77bd66c40000ffc7da992),(4,0x666566366066,0x36062dc0041bd0ad82c9e8688838bf600317d420da0df4409fa018adbed03ada8064f6e743a21b0054db5056c26e7c007936c0a)]),(3847680,[(4,0x600500300000,0x1b6001877e2ecb5cc0041e78a4dc360da7d8004e6f478f3615d73ed443006eacfc13065260025ee662356),(4,0x630530330030,0x1830002b8bf1940000794f066c002803e06c00ec09f666268bd800047fec2360000b33d130f83e005dde000089ba811b60053a6f16),(4,0x650550350050,0x26092d346243b5c0085fcdaa76060b1d80013b3a04a61a300115bc9300e9cd882830035f0fa4567f00857e0002dbf448c083e780208ad1e2),(4,0x660560360060,0x311eb3000515a86a9b6e111801f3cfed02c0e8e8c30001e8ff5b60004997c9cd800859e8d91bbe),(4,0x603503303003,0xc2800e856fd026c1e32d25cc09dd587fb37de6d91957e017cce0000b51d08b6dc39b40717e30000d0fa1180bcfedfa),(4,0x633533333033,0x3051cf6f598e25d2d1536db1a1507739e263c997b7170fed9a6c005bfec8e6618c580125eb7402),(4,0x653553353053,0x10c008c27fa25fa700003e73c1080171df60dcdb6591092ec4a49af9b6a603e4180014df21cb36018fdeda9869f780040e7ba),(4,0x663563363063,0xdb6de0910e80008f3fc662d0bf0044c227b18544600407ce9da0006f1dfb2800b729d08991b9d35c40307b5e000043fd81a),(4,0x605505305005,0x16f70241600106680886a1bea8a0e6e8fc70076aef9ae46ca07eb0a75b0d52191b0f2e824081b35b600204c7b27e),(4,0x635535335035,0x580d80221e86c50b00ee7eec0b346b663aba016c0571073f4906db1b31331c00194fd058802bf8f3dcda12e1201c15a6a),(4,0x655555355055,0xdb63b96ae8426c00496bdc3e260d18003c7df26db84db008b4f0002267f26c00b81e00006b9e29b07f38b083c60137f99edaa),(4,0x665565365065,0xfd7e037703423600c41a626c00dd3a829a0327e370e6981216efdaac659ac0030bd2d4db64d8a),(4,0x606506306006,0x1b0018c18000267fe661340c9ae8db96430dbd311c03d054428f6c0db60082fde8e6c060da0c09972fda2),(4,0x636536336036,0x6db7c604836001066c026da24000c2f5094417b8027bf00000a53c84303db97c78a68b61e00048ffda36cecd5c0021665002),(4,0x656556356056,0x31551b8006c8e10008c7800e04fff50ddf58004cfb08986003182f8723096a6e000a987d0c60630f001cc8f7691b78edb00166f7a2),(4,0x666566366066,0xdb04a343a15f3060052567a2a1b0063f7b6860887700048af317cd35cd8021426d02a88e7336401067c00021a7b34dc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(3819008,[(4,0x600400300000,0x46c5ccc219fada0dcbd4d31040d8043737d080536fc0007253507560cc0095a334818a0001553d93e340db3b0d800502bf26),(4,0x630430330030,0xdb2e4e83bd0a9b6cd118005e37b648db24648e00004aaf2237b0329d2d2136c000672f7409c790d8a),(4,0x640440340040,0x1b000de337898a6970015cfa1528303fa6ec1a80277c7b6736005e97fc861b14d932d3174126c493007a3a),(4,0x660460360060,0x61baed34d9a925f0001ba7281526e498000c57c99b6eb6c6378cd1a24473010a3a00004c0df260dd2600109f316),(4,0x603403303003,0x632d2d088efcd003e4d7b049b76fb6c00f2a2fe10c000b87f24d84eeff60daa6db00008eff84001729b7f2),(4,0x633433333033,0x260181d800179fa79848efc0000410f14d82477f628108346660ac578002a174518694fb0ed304369800cf2f419a02356),(4,0x643443343043,0x1001855e223a030329f600fcdb002635eaed8024e0fe1300829edd500003277f29b6db626c14d570004a639046),(4,0x663463363063,0x8032bb7d029b2c798c002a4dec0b64831801c774762c140222918000e04d2d0fef360000648f67609e3a32690ee5af8000887445b002c14fb76),(4,0x604404304004,0x102f6cf0001d63b0372001f47468906a91800ea34058b44bf6c96d802b4a3fc8c0483ca0709b00685b87204086c003425e421e),(4,0x634434334034,0xd80574ae0000617d066015e860003a63c843e6406f77e000abff420c87f15ed4ec2d36e397d8004a1fd08f025af9e40991b9860bdbe102a),(4,0x644444344044,0x80067f60001447f91b0003b31f1440176f38260270ebedd36191cc59f03a135000cba83f1a86c53538f90732a1c7d036),(4,0x664464364064,0xdd0c70272834c581f37800d0b6fe6db00087abf925aea0d89fc32d299b5610b0012cdd026c816ae70e8e498000ed6799b60033030000959fe6),(4,0x606406306006,0x1005797fe43003911e000a625c86aa252c3ba1c9b6d58c01907805dbf3ee5230012247fce600923a090000438f86),(4,0x636436336036,0x201059f00082174736db0012cfff4841e456d8000a92d24db20f4884a9d8625060006123f7f20061878000596c20f42e130818b6d23b17412),(4,0x646446346046,0x4000368ffba21a733c0014be8ac6b9c01097be20bb83c001a7bec9b0008f7f23600b02fdf6a86db6fd349b9a2),(4,0x666466366066,0x3659c67cd41d20db74460046ed193116778011c3f70c78103013991be26839e74f72ea1b03e519708202a674000f197da)]),(3589632,[(4,0x500400300000,0x4e93c00ed1a879c11a3368d827d0355aff9a3120331c79fa226b7b0e403db1eb6c62199f424ec12ef5b21ca608c97b00003a2e826),(4,0x530430330030,0x36c0076b5ecd6c047a895fc9b4c6e78d41d602fa3f203480dbd800a99a81b36e530d81e022c3effc72d9d418be),(4,0x540440340040,0x183ac70011d300004c1a5b0828f603705ecf24e45fa52d3db60342bd11b4f9f739236c5a732bd04cdc0a2a3dd00b382a),(4,0x550450350050,0x1856fbe4324c004e277e49b11946c000bcb84146c249786d95b4bcd3643667876e731331e91014ebba2136d8090e59f8f980012fa7aa),(4,0x503403303003,0x3605e681ef860d81ba34abd9cb7f8001c47fd362556dcd83e6daad370f899b218007b167e9430001127c2),(4,0x533433333033,0x36c000327bfafd9000008d3c14830079ded0c289b00445682fc713c019a3bdec6830003c0fdba19e643711264000c5fd82),(4,0x543443343043,0xdb0005abf7236c9878ac5e4168e19e09cceb3fe1816cc750f53005bb8f92811e40005b3e00005f3f29436cb65e0eb500000183792),(4,0x553453353053,0x9bd1bd7c8000b1ffed03f590cdfb01ee4f6d1f360bca7e60fc21800070cfb36db20438a9be8c6c1197002b2e8d6),(4,0x504404304004,0x30babdbb1366e00ab3d19218649f67cb43000e8be9cb03a00050ebf930464bfba4600d0285ed13e49f41aa),(4,0x534434334034,0xdb615d7b9ec312039b77ce136d9960d3912ff3d79d89804e1c00037efc7e56f720000326be6938f21b769000ad5bdaa),(4,0x544444344044,0xc96635004400acbded8a8106780c3b12ffa40808fa91d14d30377f8008a7e9a6c1fe6c001b36e1cc432db3ae41aa9844bcb00060dfa7a),(4,0x554454354054,0x2a2f8000639f54c000bc41f8981bcf00140e8250678fb360d240001936000085beccc3242818110c7cbd8d8001207ba),(4,0x505405305005,0x2400aafa1a1187ab4fb7a9b048606fd99b0004653d54041b4d10db000e0cffb2b7e61800000879f97db000ecff7ce),(4,0x535435335035,0x450604f3e2d0590c3b3d60010bb5014db0ec3087460c3b79117300008cbe6fdb000acdf76c6001008f45b071fba8356),(4,0x545445345045,0x1b0e751600033fe6025b7084374db0005e5f7ae21b00072d7c54cd7f3c86088d898d8cb9e2),(4,0x555455355055,0xa0d83aa9d1a91402f94aec325c2fa33236888c020b02b2800163fe1a54700275da0f6)]),(3670144,[(4,0x900600200000,0x1b40f6898ba0d262981976f000045bfab60e59102453bf42b36c001687fe274037752741ad87688c00224fd842),(4,0x920620220020,0x24080fdb0310ec00269bc6cc22ff40001512f1212e86322edb1891b00296580003d3fa84d764006b653eee5a5e8d8d557bac20330c0353eb03f6),(4,0x960660260060,0x80379cdf88b9f300b0bb000072be26276700012abda0a103031aec0b086d9b281801f4718000d3dea4180964d13bdd050fd1bd6),(4,0x880680280080,0x6d800919fb960020b5ed784306df4980002a2f11b604ef6ba21310000704fa3090f9cdf8f200eef180006fdda24d5d886),(4,0x902602202002,0x2802a24e6a181b6cd39840eb953600025bbf94a016e13e6f67400350f24500297b00214785d06c2181d8ea6),(4,0x922622222022,0x30c0001b9bdc30701d15b8000329c87a9200ff5f00189ba614360050cfe54d8002419fedb1fde2dd6cb8f1a46db6db630f67fb2095ff4f0a),(4,0x962662262062,0x1b6dd33314b800afcfc4918069f53c84cd0781da9863d6005d5a8305a3e00043ff6cdb0f910e8c4f2013c068722),(4,0x882682282082,0x187b3c86ed6c2569679db8c005e7cc099b68849997ee48f87401583cbf9b690328825271a6001c3b98da332ff722),(4,0x906606206006,0x8c014f4c0003cdbe8d828eb21da464309966069936b044e248d800dd77b1b0052541e4d02149e000b0edfed8cda7bc000362fe2),(4,0x926626226026,0x5328b627e05050874b36028a4f6c5db603eb61fc646d80002ee7f18800004aafe4c040fa3408d38006f5bf8a),(4,0x966666266066,0x2184442abf910000a92f35004cde0000cabfcc0f65c004fb6c0311a920000ccbdc3840013ae43a8014d77a3e),(4,0x886686286086,0xdb6e043624e516fdfb1861a16cf1ea6c0e27a1b182a2311313c002fa5c49b6db926d82),(4,0x707607207007,0x182d6f6dc260c5bad6eb79b6028bb1fb488a2ec700131e3ce9000761f34d828b35dc0d118006941f8128e4003320f06),(4,0x727627227027,0x10c0005bfeee40377d6c0000cc3bed8808a6350602001026c0b98527ec033a25fd50005af7ea0c4700b0346d85e536818a),(4,0x767667267067,0x24000c349e6b256c600871785860c6d3789b0470913f4236d80099b1ff7c8003023e4c1fdf80004fffea),(4,0x777677277077,0x66576c009c5cc0c81ec7cc110db76a60013a9fd44a3a000cc0bf85400626f1336c1403c3600299e00007f73096)]),(3580032,[(4,0x900500200000,0xc2030f6d990007e3fd305a78027ee13200006a1fe3d03ed643b08db90fd2014a97904f6d8ce5c6f3a),(4,0x920520220020,0x9b679ce4fce6d8008adb3c19b006e89efcd83199b1ee9b0899db4830194d3460a000c73e4c02fd39b2),(4,0x950550250050,0xda4782e8749abbe6ccc509300554d30431665580023bf22406b4f0003d3ff26df31bde436fcd9fd34780007a2762),(4,0x880580280080,0x136d9661926c098f3dbe308c7a18a6a535032ab57f9cdb6ed365a0002fb058506e00745a7a),(4,0x902502202002,0xd478001b37ea30c035abb150d800a3b79b73331db3af22db6f5e8025574a6db7a711616c0034ae280ae),(4,0x922522222022,0x430bd41ba66e5086ddc8c19537730548da9e0860000737a86a8db976d808f77cfe2f6c984279026),(4,0x952552252052,0x990b69e8a769811493000742da7b94739b6536d9250d1e72056c08ed3f0087c3a1d2617fcc00aab8000267c8604d82),(4,0x882582282082,0x247736cb6013339e0cdaa087bdc46001900fd31df1d1b830947f6000281f0660037bfc36c000b567e8e),(4,0x905505205005,0x4003df4fa2d9aad3800f29760136c9905d657e3480145d8feb50c0575a30000203ec708bb0103f43e361792660dea),(4,0x925525225025,0x79c68008e9e00020cf1897b46df2c6745c00194a9f050280060006f3eb69050c08001913f83986db6cb034ef600038d782),(4,0x955555255055,0x2860104398db000557f89b6d83b6dca395f40080015e2a36ed11800064af24c2e5780161580001a7702),(4,0x885585285085,0xc4000594c0000d47f56042ef000373ff6f740d49b66980745700015b3bcd805d3ffb791805f4f00002defda480000194fd2),(4,0x707507207007,0x141836db4520a5717d8958f42ba00036bdff936c072cfffc10c000e35e08560f003e1d3c400b6a740a),(4,0x727527227027,0x2182a767875bb6db5730f3d7a31820f76c6b9b60e1750bfa10c1b03c0042be6169b891416c000394b84c051bce1e),(4,0x757557257057,0x1b0008e1f6e400bfe3ed1f1381e03224f31541805c098000b6cf3223236d8000c4a3e5942f0003705fc493a),(4,0x777577277077,0xf0108c3c0000a5330c7637dde729b006e24f45b04682bf7a6d808aaabbc128368f2d2f5a0f3f218008dc5f646001727aa)]),(3752064,[(4,0x600400200000,0x9b6bf346df9b6dd2460429157a3adbf4db000022ff90860a1d660004625c09b0d980b5cfb166d8000fefda),(4,0x620420220020,0x10001786fdadb000f8e7f0982a8d1b236c00e0853e12c0009ee7be30c01dbfe29436489179aa),(4,0x640440240040,0x1b0016e5e0b62ddacdcfd49b63038fc00cf350e5081b1c00bbf9ce46d824610527dcb43cb99e),(4,0x660460260060,0x80ea7bb7ed36000189bf09b000eafc41b0b9a34cbbf4bed198d7340015557c93098418004abf124022f780033c78a),(4,0x602402202002,0xc1800267f7332a5c014c7e84ef5e6003453ff768091a6cc2d0861f82d731080014c3fb7a03fba6000cd3fc690d42a51d856),(4,0x622422222022,0x501f77c80249ecd40d6c257687feb862bcc0a4b975a858010fb07734c001910fb1902d1019837af30527e000e3ffc886db00631780005baf02),(4,0x642442242042,0xc01b7e43a360074af70cc04b77dc2cc26a8f0002975eadb6dd280122bedc3f3661c943000112ffba),(4,0x662462262062,0xdc09f3e9cc0c76a0c006d3a1a1001be27c82203681ba0a6147bf000935ef16013eee000da7e8d788046dc006d9cdc4300088380002057da),(4,0x604404204004,0x31737771b98568d0fb53600189cf1286076b9b8d9b601133f74b04853d800023dfc930de3422e02ee6f72),(4,0x624424224024,0x5061fb40f5bb70297d0b899b60008d3bd523c085f7e00008adb04b06a3a364d83dbbd29a15fdcf1ce6e4e52728192),(4,0x644444244044,0x1184530bedcd90b996f3a1e6593a1fa466880709c00148fde86c0863fdd3363cf47800487ef515378045fd1ba),(4,0x664464264064,0x3404f143f81034877a6d8059b3d26db789b6003257c2db0107dc000757ce9001a17b20bf5edb0000b9bf92),(4,0x606406206006,0x2343c007c3f8905c2fde88ce3874c000378b90c3c9700189af7e2218694f80049dc8d82bf0b00061bf61536c4094fc0300019c7fb2),(4,0x626426226026,0x80565cdd9b6db266d866a91def36dd364a0cba3d6d806d6198022000919bf68a2021c3756f42a),(4,0x646446246046,0x6c23b3fec4a1b6ca8004cded8b60f216a1ccdb6db66a5346d1884122b0b000541be076a1b36),(4,0x666466266066,0x36da181777e0002687f444036cb80000935e0140de3cd835f1f503159b9812b0783a3770007d45c802da577475a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(3850368,[]),(3572864,[(4,0x900500200000,0x40315f6e6c40000843fed100afcb460786c0df3c6040c0014eaf76d0d80048dfbb98402f6c0c0e1c742),(4,0x920520220020,0x6fdb003358f1bb6db44493730c350cc003f0b53e0c7d0e878e99ba80287e80000852fe6c1f5ba1aa),(4,0x950550250050,0x828d1a103df2c3dca6d80c747f721a4600f983ffa6c6082270143000015778a807ddf85315281d47da),(4,0x880580280080,0x303d606d9f40bae5bbdd4c4db62c60e08b35ee64103000a37000084bd5e46da68e6e836d82),(4,0x902502202002,0x60817d9836690c01fb6ff5286c7271c3ac27aea0c188db686d80342d9e29b0089f5b08a80aee5ed82),(4,0x922522222022,0x33dd46580f0d20754ec1d691efe011f1c0003f6d805837ef6df2a022a8b00020a68861d4736096806c0004d17b86db6016d9ffda),(4,0x952552252052,0x23000869e7a33000d513f8ce1b0cdba04db62c9f8f3646db84db00261b4230800172ffa),(4,0x882582282082,0x60dc8fc7b6042f774e4f640a96f411b6e51180821ce0100d4fec00675f70cc10ebe788072bf6dba),(4,0x905505205005,0x5135e86ed203d1b54303600449fe1ae7ff00217dcd9880058278000140f9103d900000b1fe9cc146a8f789828015edfa),(4,0x925525225025,0x1b00de786fa0517a0000c537c5c4295b008a5e578b14dfd86eb15f5c00f3f9cbc8047d7208d82),(4,0x955555255055,0x30b3a6c50400509a8314db00210bc0000a9ff4fb6d849d3587eb40ca2c00a61a360db62e43a68094100550e8d9a),(4,0x885585285085,0x508c64d76190c1801dc87cbcb061f08f64316d95defef4ca4db005d4746624072190f426c1da8427cc500005abe6e),(4,0x707507207007,0xdec4c052f85b60661803dbb422e8e004165a364d803ea18000deaf6a6db64400e6b8001f4f533602766c0005c9b08202eb8c8f8a),(4,0x727527227027,0x10301af61d100d79d0ddbf3027bf0990000061fe8d4300129fd53000abc5ed99b30d4481201573a),(4,0x757557257057,0x12085c60b8000d01d22830001657c3cc01f7730848ccf02edc6e6db60000258f63602030300005e5e2649c6045168000051be41837b0145d8f82),(4,0x777577277077,0xc61a36d2006221c06d8005207fdc20000b4ff1601053b16d01aac58001c18f309efc0266e85498017543f89000559fb96)]),(3744896,[(4,0x900600200000,0x1808547c00011569665762c02a68f2a4c8d8001a0f9a60d1a7b64619979830dbbba7b5362c39590da1b17542ec7f2),(4,0x920620220020,0x6db303008fa49b825bc7763a6039219f5183600032d1fac9b0130b5f7a9bd66db3be61b7d4a1bf6),(4,0x960660260060,0x212d00333a0fe20f77c82da5179caa658c6670000529c66c001706fb4c02ae7ba35283391b344d060006719a832d80d3ec0010b745a),(4,0x880680280080,0x30000d28f78201233d1bb30094bc000aa37094d924d92db054618003b6f6bf205a32e000379f70b7ce0002540f06),(4,0x902602202002,0x36022d1d80150ee02cfedfb8536ed23d700ac39d0a80ae7a0006c087d08c0364e60000805a83384302051a84980b84f0001e92f82),(4,0x922622222022,0x36d80004707ccdb018c44e24c3fc350335069b6180fec86cc8181127b00fa2228d0003c6978ac2a664370e),(4,0x962662262062,0x1400150bf4db050ac1800036fd39360012c7b1702115f0004d2bea5b010b3c000285fe1721e0131fea029b6e4c14c3c004abaf46),(4,0x882682282082,0xc9ca70075d742258e00049cf923fee0133e4334dccc4b71a7b1892019b3c0091db0f5979ee100ebb4e8293eb4629412),(4,0x906606206006,0xdb75e5800996753918a1f567b1139d8058fa498cd7e80005e57924fbd1b6d4db00eb9eed820733fe0e9770130464fdf2),(4,0x926626226026,0x60c38b3fe854fe8000012c7da6d973b1980009b76c03280b633fad105de800f6fc78a80110e60d5a14e75cf8c285f40002621fabe),(4,0x966666266066,0xc438399a6c004e4579350d9021af50703c86262f8003557b12c00382bd093004d9f224035789cfe36d0585c9d192),(4,0x886686286086,0x236421b1442ff47b203d85800c0ee78602773ee588c000c2fc098a40a04f39664c9802d9f3036),(4,0x707607207007,0x202007ce6ef9cdb066e0ad2eba21b68c6aea700029ef1b8805cdd305b390fd84300023a799657400b039e876),(4,0x727627227027,0x401fdf00035de26d80aaba3749b64fd60dabc5028353a0b8ba980017b3d898283265364ea6),(4,0x767667267067,0x52c7308d4f7f42ec0300c03b1101a94b000681e631273802fd6000362e34c4fa9f0002d9fc68008e23bf8c48ee86c886dda),(4,0x777677277077,0x36e10133f1a4f931fba18a4da08d4269b44d93e02380011ca6c2a)]),(3843200,[(4,0x600500200000,0x100045ef6217468f926c6f0c2de75852c68db336264e8e0001e9f7015b00be997f940899f60dc5004a6f0945a02f26),(4,0x620520220020,0x2850c8109f8080c30003749d8332300da2efdb98589782b40c3fc5f36087a8c0006d5ee368fca92e24e2aca390fd92c68dca),(4,0x650550250050,0x231e24ee11846f2b600a98790c5280186e69fc626f6d1da3000a139851808acc000def3044db26b104d8749ebb90de2),(4,0x660560260060,0x26a1c29800ec75f54436c02616a0c5236ed4315cf6bf76ca0a0001c653fcda1a12fd0dd2),(4,0x602502202002,0x80ac62f606c006b9e8cd8026f2fb83ede4443503fee9998716002821b4263406001e49eca62f7aa99852),(4,0x622522222022,0xa0002bdb7bac9ef5e0034285f29043983d4a5fd89b0002173f49b0860f46c13601579e000276dc2e495fa0000dab7ea86d8a),(4,0x652552252052,0x90600c3f986adb000109df29b82190b7916c0aefc006539e6ca0c022218000b1f4311cbe00c0ee14580000e4bec918096a417f2),(4,0x662562262062,0x8025b2c0008c4f61d6114ae0044576318ab2e0036dfafa1829e98011c1e65b6da08db354251c4e6000114efa36db4060881752),(4,0x605505205005,0x12063049df59919b937f3500000695f9541803d03d0e98228fc000eb4f14800d01300005f3a62625ae79d2e2ca38f3a),(4,0x625525225025,0x24b9e06b91c8fba6c028a57d24813886de536cc1914ba6f8d10dd39060376662fc4266d008c0030eff1e),(4,0x655555255055,0x5001359e9360134fef1986a1b04607000e57c2a263e60064ac00027d6866036947b244000b65fc886d9d4b6bdf0a),(4,0x665565265065,0x80058a9ea6407b2118000469b1ecdb558d420f36e13034ec69c406bc021f1d4a6cb127afec4986a19a),(4,0x606506206006,0x7fd300297e6f12001214c00022dfd188c007d1f12649c0e7b9d30db6c76cde75da60dbff002ae4f6698a00700243b9a2db000edf6782),(4,0x626526226026,0x185c918050e47cd9800a57ec0d801a34ff7364335fc183635e80254d7aa8266f08c0806f80c1b34759af85e),(4,0x656556256056,0x661b1482984000341c0005b3e4f10018dfff1b6d9ba60086860001c19e0632cd6e04fcd8003c6f7a6d9797b79d2),(4,0x666566266066,0x3004faf3686d987e04ae066db14801e9b281530106761b16c03ceec72011196000281e732346)]),(3687552,[(4,0x600400200000,0x4604a2e78f0200007897c3400419edd6c04d37c0003565f4c40ae626d8168ced3591800261af80aaf200167767a2),(4,0x620420220020,0x401ae38005d8e96db005900fc262dc7840c001a0df130e70e00024b0f939b6001848f64b0214bdb44263e800014dffc4dc2),(4,0x640440240040,0x14000c4278143641adb49ec115ccf007a3fd91b60c4f9ae249b6c9b6d926c33197c9e2c542d1dbe),(4,0x660460260060,0x2c7e86e035ce62ac18129d9d0840195ba729b06ca5f3096880c0001657d26c01aefb4361beaee000122f45a),(4,0x602402202002,0x812c77464101b3a7a392ae390001eef4f636c000283fe688c5210da9f4f42a6702107e7bf06000272e1e0e),(4,0x622422222022,0x4df98e45598396603366c00030be730037ef72db67638fb38466598001645a4a280795ee91302c8001560fc5e),(4,0x642442242042,0x124b50072e4d7b053154200d11b3a21506c0004acf4746002e68ed803a5f0000d7779a9801e7fba4d802ce4a7d2),(4,0x662462262062,0x302678f7c6d3e58f3b500663ec5959370a605d1e00069ff25b568c19010dcd300003f5c2b602dc3dc2),(4,0x604404204004,0x628e9d000074fe04142c00fa1800072bd15200f93c0013efe8c538b741246368dd08008838001d1733cdb600254f0000257fa0430000b107b2),(4,0x624424224024,0x1df5c80004bc3e8d147b1c0045b7956db6c4406113800943d4cc257f98086c000aa27f264e98c019a2e9e906125a6000ef361d2),(4,0x644444244044,0xd8005d6fd0853b9c3c80043f7cdf124fb0277c7ec64da26c00014cbfccd6c67d0dab20048fbdaa),(4,0x664464264064,0x121d3281b29b6e59818be00493c8336d927b2d866a200023bfb18087f46ef084abd3e8dd2),(4,0x606406206006,0x343b301e6cf001293f45b6757af9b10c1d3061ffb6eb05ee60887db2802994978a),(4,0x626426226026,0x36db1254d86c0000503ea9c1878bfb6dbb413dfa0000173ffba600d0bc00022ef523603857cf04d8032717f147367b7ae76a),(4,0x646446246046,0xbab200002c47a9302c4e2682e80551ec0c1aef8009527e691b8204f1fe9040dff0092469f471f260425b0d99000ed4fda),(4,0x666466266066,0x13015e6e769b0043d57fddb60643cf29a81ec30e879c836775df6fa446c00b22f3d5220a8ebd99b600037ef76)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(3327104,[(4,0x500400200000,0x81b6c8d800983c1360031d7db21d87cd11d87a00024ddfec40003215e69b0187c60001eef31b6024bfb9822),(4,0x520420220020,0x317c1e0009b24f81c20db579cb88da1418df38921808445c000138f89112730596ff0000a979841b60ad6f3adca0c119e37e82580c76f413e),(4,0x540440240040,0x230029edf9641b815ec6aea79b6db75b60e4cf472cc125fc010e8fec218c644ed75c0c08ccdf000081cf310c0045a7ea),(4,0x550450250050,0x6d96c92a71360218927a22183cc44d1824000493e6e6e0c8a587a016db60a30409ffc00ff0e76),(4,0x502402202002,0x11805c5b5064442651efc69000f86fa30044a2ea61f8680010283f00600005e3e3ed94003ee5e010001603fca),(4,0x522422222022,0x1b00929f4019b0002c6fea517cd927a6e6f191937799e68402b93af4446d5d88c857fb66),(4,0x542442242042,0x60293f000140fe8c3002dcbcd301c8bb0c000049de823000d5f7a29b6267e14d1b6e8f3b21bf36da2),(4,0x552452252052,0x6c0022a0f436001b8fde24db24db272360011ffc9b284da72029b6e9886000ed1ece),(4,0x504404204004,0x141b13438de5bc00008bba1e4609f9c007d0ea20ca23c05d7bfbe690d169b00004beff994193153da30000af1e66db6070d8b486),(4,0x524424224024,0xca0346af8cc251f002efe7c250d80062dbc4883fc08fa12508cff257d014031ef001702fe310c444390008c827da),(4,0x544444244044,0xc63ab80005c4f2364395b8007bf1c69b6c426af6e190ad94d817d41b4631b64af1a4c00048af8b684fd518001426c0a),(4,0x554454254054,0xa63ec003fbec930105ae9d1d28755cdb15802acbc0000a4fcdca010284b8338528022a4c0020439da52eb46000aa4fe09b3815c1702),(4,0x505405205005,0xc80fcc80000317fe9b5095377800050be66c0803f800092bb0ec7d434126d9c3fcb001de7000036abc5e4bf0600224f5016),(4,0x525425225025,0x6c5b6179f8d200136578a500002cb7ca6dc26c009ffdc148776002de55fd110c0004e77db6c007b7f7b2),(4,0x545445245045,0x1300002387a8607a000c3f00017cfeb50602b8f1800465dc050037bc7a0290a36afb0000266f17c86d8816adcdab893bf980066737c0c302f20ede),(4,0x555455255055,0x1b001330bc513dee00882743273a001657bda2c0529edc328001f6fbb6b14700572d2551054e72f40918046c38792)]),(3671680,[(4,0x600300200000,0xdb6460bc6e6ce21b7a6d816de5e8b4923e600251f685008ee3c00b82dfeac218000ea0f8320838d41a306),(4,0x620320220020,0x20600f87c0005cce8f5b6c0006c3f766d8db6e945f00093773c4a040738c7d06e6c009521e4483da3ce76),(4,0x630330230030,0x36dbe7e41ff0058fe0001607fd3008229f3200e6bfbc9986455af7e98823bf899113316cd24200c4719ff5e),(4,0x660360260060,0xe2c75b800176e60aa3870e7f60000d03d29b4f255b0000db7d4818a19fdbd520c000e21e2ec0241e000887bde6db626d813f6e0003a8ef6),(4,0x602302202002,0x8119798265e7800dae7d26da0519245987b600afae000113fb041c26a001a936fb8c77a0545e477f29b000ff82789b04c7f0001f4fb56),(4,0x622322222022,0xa92d180007fef878400defbd3112cadc001446c69c64925d0ccd80798468c606f2f6cd9b6d1ed89247f80011767ca),(4,0x632332232032,0x80864c86ccdb00040af24c5062d831dade3f541874f0004a3a29360e980214b4a180c0003d99ff2),(4,0x662362262062,0x4ce6f1d80011b1d3cc210f46888cbc03aab7b6462000300042dcc9304a4f004a8a3cd200e2d3dcbcd84c7af0024aaf088684e9de41ba),(4,0x603303203003,0x1b6c1140a2bec1a5780008037ed36c04845b9cdb000030c7db302a62c000c53e6a94938c374d8a8b5800cd5e04e9f5060ad8a8efa6),(4,0x623323223023,0x83ee8df87f746e525e621bb3600057780001127e243002148f862028636001517c88a001612380005e6f72),(4,0x633333233033,0x36000c76df23868f66d870cdbc740d9a30dbb2d96d03342ceb46d5ec422fe00084378a),(4,0x663363263063,0x46d91b616bcf7004302006617e61c618e1f6c93602f42e646d80c54c4bede515cdbe30511cdb2),(4,0x606306206006,0x186d8181149fdca9060009fbc59b0020671e8886db07a45de16d8e2dcdc000126b993601ef4f518a7a2012e53e8ee),(4,0x626326226026,0x36daa430012aff09821cfb49bd6403d3057912060f308c002b2e14d81cb5b18529a241fa),(4,0x636336236036,0x61ba36c00012efc142d79b91407a0fd8983adf80604a7c8db60fc85f73764003e3380000fc782),(4,0x666366266066,0x614603000362ec6db0122f45336005d47e86d80068d7ec88c019220fb9b600140f8bf9b046b1a801b6016537f82)]),(3769984,[(4,0x600300200000,0xa1854249d7c9c849c0329e64e1d47437c236c89370f308113438bd9c0017ef4f7596f301bdef7fe3e236ea0090b70000e35a02),(4,0x620320220020,0x11800245ff421b649b00b03c00085b98d8028133e6c8da0f92203611607b3f6000b3f7f979b0035cf6eb304f79e2),(4,0x630330230030,0x86e0db0d5d5e785930000f3fdcdb6d91f8736f4c9b7ec00982ec43c5000eb96000322721b03d66600094c74a),(4,0x660360260060,0x180a2bdb6d8d14e4aa69ccc0249d1d4fdcc652c52f4234c888138000c1bad300128ffcf350d8db0045ce3f16),(4,0x602302202002,0x100858b4150db05a0db60b0839e10345c490fb00133cec1043600009c0f24234c8010763ca88dda),(4,0x622322222022,0x300ff7800366fc0db07083f8f16d80957fe41000c10bd9360036c47da848334500ad251ecc60019217ca),(4,0x632332232032,0xa1b6c61cf178cd862ea3000297bade6d87deaf4606db0008fd679b203fba9bf090057b6c001d4bb84a6d80a49b8000d63762c30494c87b17e),(4,0x662362262062,0x808069ca78001093a398003027bd240115674804db7c98c5fe0062fc501f8e13980003d6f923a2c800ae8fb33606134b783e),(4,0x603303203003,0x360b64de0005dc7b0cb7ed1b44409966d2cd05d9801867c4c60c016763e29b001697e0e300011ffb5086ce),(4,0x623323223023,0x6d82c2d3f8cd80bbdadf0f36db2040c31b9f000327733382003ad1d843758414e000251f930419edca),(4,0x633333233033,0x6c0405300022ff1a9003cc78000d87e6c46eb6002351eac80a6604a60099bff8a0082780022aed30b51c0001f27d2),(4,0x663363263063,0x60c009809ee988913e148000993f8588e2f0dd842d9ea2bd87a7416d54fa00000e7dee9b6c00b4f7e8cc9e2fe001d9f9822),(4,0x606306206006,0x900661da0001a8fa88c00f7b4bc1740d8094837097ceb47ad4361e970e000368f8cd841abc003c0330e4d8004821f10e09cdb2),(4,0x626326226026,0x433b8fc7303206d7767fdef6601d3fb028bc800c08a79a6c4eb11f71b6cd36c5b314ec1006a7e856),(4,0x636336236036,0x6c03e9b6c68c1b011c3db44c812efb8307e1b00171a31f09b31840054bf30265400a1d5f088090f2fbfce),(4,0x666366266066,0x36db666c01d839e0f10000853f261a087fb471b9da0000099bc9671f80692f99a48ae8003a2fc5428081fae1a4a)]),(3581568,[(4,0x500300200000,0x4397ec1a243a06476ff6356db005464af9361a30f8002183992010101fff1418d5e53da7a4c0196f4385b0312d80057171a),(4,0x520320220020,0x6db2260000de7e0984fdd421803297be2f2860089fbec52f7d80875ec3f4c60000142ef4301187d9a),(4,0x530330230030,0x30f04b94794d8006adee131087f0009be4fe5b6f988007e119efd4006fbeed88c133f74786d80222a878a),(4,0x550350250050,0x366d1b2362bd5f2314180ed6c93c443405bee3adf086cd6c00a61982a6dc92002b9d479a),(4,0x502302202002,0x24b1c00b679d980f77c0009ff0000240f84803ddfdb180695f000a2467bac347e0101fa1b7086ed36c0078667f89727804def336),(4,0x522322222022,0x406e3af60c4f370023764364d862c223b7bc98000c9bc1d8576c013dfb08da18a2ce6aa0d674defc3dff3001072fea),(4,0x532332232032,0x200320e447a1c02e3640000b2dfef30a2170005f3b839b6c0000983e93705c39e7308368cfcba3bf403e218118e3330b36000430782),(4,0x552352252052,0x6c4033f423a8d80ae6180009ada86a10005abffb1b00e37da1a6c05c4d8002391e951b0d12da40d936c037a35f65093406),(4,0x503303203003,0x236da240038077fa4910e0000fb3ff50c7af6fb0b66c000ae7f41836c8b278089fe43248da2),(4,0x523323223023,0x1eca4c9f9928c26345f72c6f47a86641c8334506d98b6ce6dcb91e48c4fc04800098cf26),(4,0x533333233033,0x60b23edc186db7440197c9ec8b00174a78550c355d4fa4d13e4369077800075f6c33e6c00ca4c00034ffa1366e),(4,0x553353253053,0xc80000fc7f3601700e969ab06da3c6db463372a249f62a9610bf15b05b19a34621808bb68fb163c1f60001d5fd2),(4,0x505305205005,0xd974773f22765b00617d41fb186403388271100e5bc00430600005779803e6d8246c8aea73018300a9bed6),(4,0x525325225025,0x28360037080fa40461cf00004a9ea98639f6c91090700133f5aa1b000b3dbcc6783400007ebdaa301f077a21778ad9cf16f416),(4,0x535335235035,0xc07be7de9b51854e8649b036afb00011a77fa601c4e8f9884d091f6012879d2384790dc1846a235f4da1a),(4,0x555355255055,0x3000064c7809ab46daa200673fb7c17c3481be4dab582f1b000e4f81286db3769da)]),(3683968,[(4,0x600300200000,0x1002acdc822c107dc87a886c095d43d058846a735710c03f0bdb221b64d300147bdd09c3400001157ea),(4,0x620320220020,0x1b002a4be8c03a2c00fd75261d6330436810b3460001c33d4842da0006c7a3f1a016cfb609810b3db511b35ed46e16),(4,0x630330230030,0x136dc0c1800bf7dba48cdc86d4c16177bd4c0fdaf6000149fb43087f385314037fb300071d1c2251c084b61aa),(4,0x660360260060,0x20047070000c4798db083f69e606f300b7fbdb34836811fe43000033ced4c1ebb60011a5ceb60001bf7d222036deadb0a4000179a),(4,0x602302202002,0x1a80f5f9e60c4047fedb2536c00005abea50d123003843f60a6c9e84037dda436313ede2f36),(4,0x622322222022,0x181b0ae4335b6da3305a1b6000d513c6ec35e7ce19b60e7d730000482c202302282e0004db75a2000e3c5f660c38d1ca),(4,0x632332232032,0x21b336615f300899bb02c80130780497b1e2ac13217e123619899bce9b008beb3d93609c8fe007261f52),(4,0x662362262062,0x8e032ef3c64c00031d5e091807b1e906dbf6621b22822e838003d76d3d11802049b3ccd1fc8001058f16),(4,0x603303203003,0x4006a1fd04c4e00012f7a2c83970041477adb0016bdec98c8f80049f7f186828fb58003c971a6db050004bdedc2),(4,0x623323223023,0x44a4be001fde66a6d8bf10c0dec34c4812832f7ed1110f20000043fe261b001410f3648b90c3262a3ec1b9803d922f64e),(4,0x633333233033,0x9801b666e76b755b0daa8405ee6f5027afbb484b21800294a79280329e866a6d82310fb610420a),(4,0x663363263063,0x302c0c00a2ba316812b2d3ad36dea788ba73a136c06eb6abfcfac0ab40027be7ea8c1b6e68ce9b5b21d2),(4,0x606306206006,0x4300002a7fb1b60005f0f6698949e00324e1269c9d7795201e90b0001a22e136d9bf186da8b11a366),(4,0x626326226026,0x9806b813000122b9840c00ecc98000a5f81a6e6db007be9f44e54700270e72b1008f21aa4db7a787a0afa192),(4,0x636336236036,0x1b6c4c425d33d9b4c5dc65ec1b130014cedf0c8d8000185f92ca0d130db053e9d800027ee927db01c6b000419e886),(4,0x666366266066,0x180d18e000551d6c443cf136c019bfd3f421a6d826003f5c49005061bd88a1ca)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(3782272,[(4,0x600300200000,0x286c850643c6e75d834c2c09a00000ff79ba1b000135be936db010011a4df07e46d80007f7f136c0088c7ca),(4,0x620320220020,0xdb6020d5c0010ade330acfa397a601ff37b5500a5f907091b00444a78a8db6ede401333779b01e6037d2),(4,0x630330230030,0x2818aef80007d1f158401c9ac5ac0e9fc80c72f7e2000b70fc911b33006917ed93f6db03a7b1d6c736db06),(4,0x660360260060,0x185dd8e6200edbc0000c2fcda868d1b0f81f41b60038d60001473c5986d8004da17e101d17b68f98336346c93657c4b400009d7d9a),(4,0x602302202002,0x50d8005ba4fd0d802f8e47f1f11eb991998c60076974a288d872f902bb72dffcc0810502a0384d80245f00018c5fba),(4,0x622322222022,0x36c002343c936001a1bfe43036f485963c00761c0000f6b910d13a362301bfde8084366ec12836ff82),(4,0x632332232032,0x2c141c52b8c00023a388436d8a4cfeae24db6138cfc002d1a3619317576f4a70c3371e020002ec7e51c013b9f60000554fe7a03f46c00012f792),(4,0x662362262062,0xdb00620d2f0260e46cbced800013870330e3218000a17f25b00013c7c9229dcd14233c6c001702e869a80bc81f2a98095a7ec02),(4,0x603303203003,0xce5a3413165e86600000425e0981202f000107f90db00324600024ef562035dd862f450580865ec03985f39000008abe84278e),(4,0x623323223023,0x43600022c7dcb0650285f7914d91001ddf60193aab00503746090017e1d6c9800fcec0000c7bd920796b80023bf92),(4,0x633333233033,0x204a6ba2a500fe7b8031f068e9b6291803a6ba5360002f2fbe668181bb2fffd39b6001112af35b071c6e4366),(4,0x663363263063,0x618086b2bedd21b000f38f064d17d0000281c0000fc789b2daddc000fe9da93600270f95132323c00024a1f08c3034ac6e6126480bfcca77a),(4,0x606306206006,0x4001177b5360dd09e24081b630b93d40000bc57d5086c8db84d802cf9fc8c1305c003c96c0a),(4,0x626326226026,0x201369ef0c6081da8ee64dc6f400040a3eeb0252c30000dc9c29b01cdab4136c21ae9fbe4d325436e8d81b60062ffdb2),(4,0x636336236036,0x23726172dc0072cec4460029ffbc36d802d2edf488db1b0073ae37ca0db7720030e3daa),(4,0x666366266066,0xd3761737982db0000af1e2230f4001c6b7094db6e29c1e000a63e0985e7f811c4803dca0d801a9f000169ec72)]),(3753600,[]),(3851904,[]),(3702792,[(4,0x900600100000,0x40006fe7c84321ce5c8980837c0061b97a9b6c04d4bb7b94e0d8adb1ba41f7133353800602fe86e021f0db02e),(4,0x910610110010,0x368d33b38e02bbe00008d3e910a1040bd8026ac86a87cc700559ec19994ff1a6c01b437818600188e00017478a),(4,0x960660160060,0x20a7f940c55064651b21b57982119b9b3365c4660004b1b639ca0101ec00035c27dbb6c001d57bb4c09ddf6a889bedfa),(4,0x880680180080,0x2801ffbf3f330c095b1800137bc09809e933085b04459e0000fc3c91de1c000ee7d5ec2823d9e3b11b0b01a434c4e159801537a82a),(4,0x901601101001,0x11800d8cbd1ac18000a35f35061c6009a7d41044145d8ea12a60d3843e8a6c6a4573a63300e0001157b0282034768fa42),(4,0x911611111011,0x102c0ad82110e8d1e600914d875b62e7641c2cdb005c39e44000be7fd9b6c1663bae8c6),(4,0x961661161061,0x906df33600d867e6d360032a3d811a86f1918529f78000469c49804735a314db0000181feb180f99a),(4,0x881681181081,0x6cdedb13c61451a424023801490e046aac80008a0be165012ba0eb3601a9423c54db7c6c0049d8000fd702),(4,0x906606106006,0x18593a3651b64a2488600dc8ba2d6d987475f6e00020eff8902eabb0027747952002df5ff4d20c581130014585d846),(4,0x916616116016,0x3400b1e3f62b6dbf66db60c6085211d9b90f048c0165e0fc269b66db6001a8792),(4,0x966666166066,0x80c7390f016cf3b9360211a5c8b0d42a97000999b444d80bde1179350c9b6c48db62e),(4,0x886686186086,0x98efd3608981cebbe60acc36c0db000665e6e6db736027d7f649370ec0a48700314f9ba),(4,0x707607107007,0xdb00549f44230303e14c249e000abdfae8db7ecdb7c253f20deaa18390fc11398a),(4,0x717617117017,0x6117ba08d9b0d3ec017270a406b63d86c9b016f2b6112024b5d49b6da8c1ba6),(4,0x767667167067,0x1b6e8e9cd1fb3014c7ada1801ac6fb4a1807d549e060c843000966d1590003a7fc1d8415af02),(4,0x777677177077,0x2627842e70c8cf300547f22500f8d780040aed141803707c0001a87a3192361a84360352dfd19f0509cc0001bc7b9b695b85a22)]),(3571720,[(4,0x900500100000,0x1436d0c1f552fef1103e400bfd2df008033ae0032469c980ac7f000232ec11b6d92500f401ce007d19237376),(4,0x910510110010,0x69b23600188fd24d4c28f16a0aa01226f6d18c364d00901fafa72836e041832),(4,0x950550150050,0x23031733062418a227f801fad41bf76c13454df44460277eba810c109167dd864d91ef0e0012a2f4864000676f8a),(4,0x880580180080,0x4023006f706da94d9c929c00a0bdb109a02fe498000455a3a9b0176970000b4f84d82246e00142de9ee6c0396fb1203f5fdb2),(4,0x901501101001,0x12c1b0e8649c01cd2b952300134df13605b2d0000124bfd904c668de240007d3e8a0af2a7b64602bc6bd82),(4,0x911511111011,0x617f3e002af70281f4ee00269f89a6c0098cd11171bb8005cce6dd36cd9cb6c000c52e84236cca180005fff8143d6),(4,0x951551151051,0x1b010ebe0004aae828366e8cd8003469a1a2030ced408db05081dbe5cd868fa350a660002ac5f4cc4adc37000989ec0940496ac007fd730b6),(4,0x881581181081,0x236000c5fdb0e51d86482004a3d83b3014be00263c00024ee147c9cdbc18600150beaa15d36009fb750c214f804c1cdb2),(4,0x905505105005,0x32843ba1a04b117d2d1b9b28191b00989c28802fd1ede1a8609d0d79b280d42da3600595b0000daaf46),(4,0x915515115015,0x277de80860118fbf4da4b007a9c0002bbd410430011dfdba6d91064b84d9f6e5f1b140c0d44460008e8e86500608e7fa),(4,0x955555155055,0x18b415f6430db16681803dd9c0001973a9da0c0bbe00222f390e66c4111ef4da4d91d86ba606c003819f236d907e51702),(4,0x885585185085,0x141800b9aff4c042c6a0f10800013c7c96d274543e374d00a157f61d6ce3504cc3dcc2b33ed9301d43dd8e),(4,0x707507107007,0x143501dc57f681b1b002eeff1127dc80011767b88611080f8014e75ee96c3641ae1608181cfde6586c8048f0ee6),(4,0x717517117017,0x363843e6c0800675bf044667dbc6b65c82147ccfe0737034235a490273348efe0142ec3c5d029221a72),(4,0x757557157057,0x6d808455f79b07454f72b0c73ecd6137bc803cdb1d6a4ea08658c6e006d4fa5bc9b64b6c01c3bd92),(4,0x777577177077,0x9a3811fec00a49c00f3b4649b419ed8833160014b0f2a81784f6a6db053006036f16c4023c001c4ec2a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(3674120,[(4,0x900600100000,0x3600bd0b3f1342d4dd1e2605fb8010b6c12c0b45b80010b1a6263f0a680a0001e737b3ea180011c5e8906df2),(4,0x910610110010,0x460071d17d240742db04cd415ae0c0070a79ca46a6d80006527db36cd36db326dca),(4,0x960660160060,0x36c37a3e0e866dad49944e15d836e027fec00c5770b3600977b12b0dba4d89372009124e00013eb416),(4,0x880680180080,0x3039d5e036c1cbcfc78a236dd218004eabfd26030ad57e13200a5827a1a6c77f6f3acdcc4be0da722),(4,0x901601101001,0x6ce2f53db21997cdea6c23fb4c8f7d923800a2ec7c9f30b4ee0052df08a0d82066aefc59b00113b7e44162632000042778a),(4,0x911611111011,0x10daa20100df6ea6c843600eefd06900079de0000588fc500547e8f599f7a0024fbf888c044eaf44a),(4,0x961661161061,0x497c86003ecfcd6d8944069d2b2044289b8001d5641adb0029dafbd7a6da1b6cc60c00068d1e6b021668ae),(4,0x881681181081,0x67fd0000470f436dc230dd91c80bf94600232ae82cd9a206dd04040dabe2180302f32a06326ec1a),(4,0x906606106006,0x1830ca781a49b90000481f69b02c163e94c2bc77db60c1bc7b60afa24d206630009d778fb66375da203a600833da2),(4,0x916616116016,0x401c2460004c4cc1dd4360884e43d373000150bf5c9f9b0001e8fcd9b65a1f7f40cc633fa1b2),(4,0x966666166066,0x30b7ecf6c8db7c8202800004fef45b005a95e2a0008c1f1441bcd82369e01eab3cf35b081c953b0b6),(4,0x886686186086,0x109bf321abd1b24d02cad7615304739ec936c0033efc37349b7de0736c05f8700049bf4b3602e7927ba),(4,0x707607107007,0xd81d1e571adb546004bb580049aba439a01e47c71d4cc07f967b03243ce000d55fe4f9e3de2f50d76c037051fd2),(4,0x717617117017,0x800179fe0f557a370918030fb3041313a0003445fea70f9b18b6c5236a6db56),(4,0x767667167067,0x447e1fe000676faac4c98f0017507a2236a630770c23c00655c84a21b132a3ddc9b6e510d8000610fa2),(4,0x777677177077,0xd80b5d7e718000405bd51c55cc8c0e736c3a60617ed91324882601a57000285e2280043ce00026a722)]),(3686408,[(4,0x600400100000,0xf3b401b7bf6e21b064800017cf92469d23006c05e2b2891ea0cd1b29e68316dc079ae0fa2),(4,0x610410110010,0x2300058df244ef6c012bbf43640081cf000777f4360534fd8b4a335c00e4339070b6d8a07fc9e26340c9a86d8a),(4,0x640440140040,0x9b6d81b0266e779820859910e8dd25002991e60123603d73a6bc801712f44d801226f36),(4,0x660460160060,0x120c3e8dfae8672830b90cf13340a04415f506dc218b32b76192c056898000833615d411c85b2c0234dc1d2),(4,0x601401101001,0x6899bff3625cd800216fc4436deb6d81fd03d8c6d3b0ec3e7c2097cd800591f14d8005e5792),(4,0x611411111011,0x8c0177b5fc4db7ca01f498001d2e60010db35b10dabd82cce8a7a600778791303c85d6e),(4,0x641441141041,0x1b21f71f0180c185e34d8043dc3e19b2013e44801cf7af16d44be6c29083deb298cba1c2),(4,0x661461161061,0x236d09b564e0dba66d8001a87998f13d801767ba2df1862a1b16),(4,0x604404104004,0x236002c1f78b6c018efd8b2022b70000f4de2b02bb7bf661a25a835580cc09214032dc39f991ea),(4,0x614414114014,0x202e1cf6e9100002e4f609027b3dbc360247fee940893c6040c282b0f1fb06c815eeb0005cbb1014bfb1663d7eb6),(4,0x644444144044,0x36e8db6ed36c0000837fcd8101cf0001b47a05fc218000de3e45f4b460b1085a36c2198066f24722),(4,0x664464164064,0x199537362405ca7a3b7cd036e160fbd39ca6b029ac180073e660a2a0315b60c848d68a61a93d0d9e),(4,0x606406106006,0x10b2074324100154b0bec9b0bb5b800450f61db604453edbb3007d598002ec762855ed8000d21e4b600aafc000581d0cb6c0001747aa),(4,0x616416116016,0xc20056003fdad8e303650c000c0bd4cc093b00240e4362cbf98007705c2c2c9d0000e13d0c13c700207e5488670acd415e8d80a3b470a),(4,0x646446146046,0x4d9b9800218ff24db606d6189804a89b02b60008eb7939b025fceee48db6b2253f12),(4,0x666466166066,0x509a36c521b7acd98da9e000df570918273af8004d1d35313cfe005e0b21bb586042a5f7a9b7c6d82)]),(3670536,[(4,0x900600100000,0x6cc0169b0360dd90599b98002eb7ce88002a5fecd86d80024cefea6c0060b3d99b000212f6ccc1f8700000fd7a91ec87beafe8d6),(4,0x910610110010,0x68000708fcde418044dc001357426c114c711b163d0e405118005ac3f20d87c0082831ef1983b39800efcd429637f1f306),(4,0x960660160060,0x20c107df3f600d802383da930003d73ec8981c1a7bbc9e25ec09279aac1465ea1ca6503d702980003bce6ddea1145d8f02),(4,0x880680180080,0x2c9d1b686c00306f4461b54204001d153f11d168c39b1bfb0274360010505fcf40691790d861c2),(4,0x901601101001,0x1fd399187d75ce12da48505d41cd1862a69b60516cfb6db919e68dbb36001143f00901b1935bff3a),(4,0x911611111011,0x36c0014ebe4332f00419ce9b0e5e9ff7e186403a577c69897b3c000e09ea6c148afc0003af7dfb4d80020d3c5dbc6),(4,0x961661161061,0x1015d78005119809078a190e596f701b7f448c370cdb0086db64d364b83aa43ba1a),(4,0x881681181081,0x5060006d77c16cf1e36001ecbd8062005957c4b80190660dda4db6db068087ec00aefa211d43e4001b1f5ffdd81187d82),(4,0x906606106006,0x1036c4d04706ed71247f3460005cc9f661b629b48dc51c446c5102180010a5fa9c05062),(4,0x916616116016,0x1a4be01086e6d8599e02303ec06a4188e13d6c33c024539d6c00f42cff48c0023f13d9b0d87ec00ce1ef7ea600017ffe2e),(4,0x966666166066,0x317ec002cd83f06d85d31f7e349fbd8002a1bf56c04bde0002193c51807a3709823e670001dab487181d61300368fdc661da),(4,0x886686186086,0xc36c00d88fb9b02dd3ed53130b5f0001c8dec1f436c00558cf7e8dd87325b51c3ae000231e04c8e1606ae3c000145f82),(4,0x707607107007,0x4db454bf000d5c792213cc18002fefe8c0021563e2c460005a7e45066004a042e4446c5a1800e7afc2),(4,0x717617117017,0x6db0173bae61e55790c4d97b00045172336f50ea3c182974f8b36d841c560010c3f404368a0c221a11b0098cfa03e),(4,0x767667167067,0x6218fe001027220c2360d311efeccd9bb137226619e86498a759c4b60048c7e2),(4,0x777677177077,0xdb28d1780021fee300251c0008bb913601577b646d98952781348a4cf3d8b012f9bc4cd81313e8a4836d82)]),(3838472,[(4,0x600500100000,0x3608ebb50606db1610c6217f1b60489b0008c1e2620008abccc51af368900f4dbb0ea002dfe46),(4,0x610510110010,0x1b01285dd46c0396b981a4000ffa7d136dc26db001bff0000d8bc88000366f2667489983000113fb18270d41bb6),(4,0x650550150050,0x236df245470074de44db600196bc9583c4a0134ffce06f78404819b11f39c2c1569b681e2),(4,0x660560160060,0x50c8558e0013c3b0630008d3f00009a3e49b0216f0012b3edda6003cc7da6da9a85b01ee2d3e830dbe6),(4,0x601501101001,0x62818280b84c00266e04c89d1800db34f5b024fbf9fcf05ade3008629e6c2bb8411cd8000947631980893ee3d2a46d1ba),(4,0x611511111011,0x316d59c87b401c23721cc14a7809a40d05e86010b78003a547e3cd93d1347b846cd36c74b66000b29cc08a47e38b8006f0dc6e),(4,0x651551151051,0x9b24de204000a7df3c469dd86b364746e1a7a2ec4d9d51fe60425fb0138f0003f5d0e),(4,0x661561161061,0x6c38e37b068d06da26033a7fec0805697000950ec6b2aa53907890daa50d82c15bbede2),(4,0x605505105005,0x11b48b5cdc1b55360164f20d5981410c009834c4dc3e9ac056e0011d470a61337cc000b6f982a),(4,0x615515115015,0xd80010ffaac0ca9e0013f9dcb600f465f2402447deaa02069dad30044c53c66c01eb7da20ff309d97cd1f6dbe6),(4,0x655555155055,0x46ee0018dbf461059736f8d325b2c8000b89bcc8c092bed8ad8303bfb6ae5f5da63d430043ab1e26c00c5d7e0e),(4,0x665565165065,0x19314f002a7e84224c2061b2e3df852619ec286e1850004f17fc8636c0284c800016ebecf8841983e2c0c02787d9a),(4,0x606506106006,0x8ebe68a30003f5ff13602c637a8d82c5e1df09b6d87e35fae54d85cf9362a9c4789b6da6f4c01864be06),(4,0x616516116016,0x2cdb9b830062b6000203eb71f80600b94f9930001197ed30b282d84664db1f5060c21b6861597b000389fa2),(4,0x656556156056,0x237c6cab8dba1c3db6ecc2383801669a1bcc4b68d8002ba6f93506d801c952f7736dc9c8222a219832),(4,0x666566166066,0x36da02abd168ef506c010999e0a41b003899f734a88da2914590f1283056fbbd908c3114b4c6)]),(3850760,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(3704328,[(4,0x600300100000,0x6cc226dcb28059d1a305b6db5660524e6c936000630f049bb241f2),(4,0x610310110010,0x1b0094f840e6c0155f5a10d0766ccf65c0038870a60d438000671f1543f9800a346f766c038ab27a0400943e0020477e2),(4,0x630330130030,0x8ca216b0001fae2660019087c326dd181b7b46e131591c0009367c18e657000f17b588db236d9a),(4,0x660360160060,0x20280dea2360558e3f25b95131c01a7fda80ac08e2c0018af7a2801ba13bee300275ef440013727ab6e831d6f21b2),(4,0x601301101001,0x15fee7e50c08afbde26dbd6c823595ce1627ed1b70b62ff03f7b9b5b768719951ed800455a5a),(4,0x611311111011,0x18000227f34713fb002a08f6891b00567d8008932015749ff839b6c9026bebc000145ffa4db75376),(4,0x631331131031,0x18555e0002fabe06d80152ffd9986f7ccc9000732b303421b67cfd2dceb6db14cfae34435303c360020cd05e),(4,0x661361161061,0x21874eb2fe23272bf0002017b258a26b006dc7a20d9cc613424c055367718307ad804d0dba06000b27a34dc13a3cf6a),(4,0x603303103003,0x1b66900b75d41bd610db66b31e98388b462a00fc743b622973000fc9be6b2026700346f6c3a),(4,0x613313113013,0x31478f3136011f9d0168241a280072ef94c0077cf54506c5cd8056ef218c38ea6),(4,0x633333133033,0x140da2619be605acb8d2997400172fa33d23e0c006139c66d8049b5840e8cfbc0038c1fc481107600002147ba),(4,0x663363163063,0xb5790dfa824af804707ad092bec00101ffe236c00541cfcb30303f60001f0f89c5a18baddb6410d8a),(4,0x606306106006,0x8cf700685e41c6dbc710db666d926d89e1a37394000bc38000595e4a6001cb5f5308bdfd8a),(4,0x616316116016,0x1b147078012f4fdc6f8fc0000babc90d21a361556c46c19180144378b952590c019816fd330d007b72ce09f351e44d924de6746a),(4,0x636336136036,0x19806effae429b602aed8779b1459d8001b4ec1a9800384fdb3c46da9a1359e1741a6c41acb4e1c2055b1c85f3d0f1e),(4,0x666366166066,0x297e226000bbaf823187b6f8d81f75adc39e6d129b669b35806acb000184762)]),(3573256,[(4,0x500300100000,0x183e4c0185e43320f740001b83f89869aea04edb4661bd6a3746ad3039dee31f6f00068bfea),(4,0x510310110010,0x4600fc24f2305993c004140d05203dd9d199b6bb051cf62607f7db2360004097bb4c0058af2086db78e),(4,0x530330130030,0x1d35cd52018bf500003d4fd2427390dbb100d8f5da9a64f60284fec41427b0002fa78056ce41ba),(4,0x550350150050,0xa1a34383dc3de27367285bb94c0237cc000294e54c9751800c47a05958142e8002eabfa31b6f46298016c670001fb6c2a),(4,0x501301101001,0x236d4c0ce7d90dcba86db064ec3cc2820001511eaa81c6041cc1081b7f801ff700011878920e5ac0184b407a3014358e46),(4,0x511311111011,0xc011f580076da307605af68e5202ec01fa388430306f6e51836262c98003b4f615f9b44d81360f800091bfd086148e6702),(4,0x531331131031,0x6c0272779b4405f2ca7e364a35ce80007e73e29067361770471a6db34b06dc21c2),(4,0x551351151051,0x4c6fe3a9680d0c00b757f0664151a87cc42d8700843d39e6c0024ef1410b6c126db78d0128700303ee6),(4,0x503303103003,0x4dd1b605724b427a424294ed8a30dbc73602256d7a8918e011367bd8debe000b93d8d800dfb000149faa),(4,0x513313113013,0xb1f4000639f6020de0097cbf04d8009ceff277980b65cedb204e98f90669b18a7b8011129c49c3b02aaf5a),(4,0x533333133033,0x3600af6278840074e60006bce94d900e14006c0028d5b0acc02b3e92b610307e5460028c68087e3d82084d742),(4,0x553353153053,0xabd38012b3608d43c4460014d179b186be68d37c6c2ba5dec13437ba360002fde271180048ecf06),(4,0x505305105005,0x6a00003e57c1b6db44db0582a6614400242cf150011176aa0db366075a7b75b6d8a),(4,0x515315115015,0x624d98023be8c41030447ef6d11926c30007439e8b209821e9af4d0118f06c0166736d99067a000e35cca441cc0019a57b2),(4,0x535335135035,0x9f2da4ab6ef4b0b002d031c064e3db0d59b6db5bc75fcca9bf30009d7f94065e78001101f4100011feffa),(4,0x555355155055,0x900045a6000316f6a1a45d19a607487432340005dbf8ce61334c1d10d8eec8df4024dbb650403ee6d33096)]),(3675656,[(4,0x600300100000,0x360653ee4c10af8018e76353c78e6bc4d0c01669d8888f065f400004a1f950c189ef98229888306602b6d8a),(4,0x610310110010,0x80fe6d08020cec37a981c11f61c08110d63da26d8002949f45b0003f1f08c9b8024dc6fd990dc4fe3a42),(4,0x630330130030,0x6c6ca2780014c39cdb60000e4ff51bf720a8b97a20b93d0024839c268825e3001c18ec4a2b6b00449b1c9606df8feb601e32c60f6),(4,0x660360160060,0x88c1afbdb0c6da0023d6000685dacdb3ac0dd1c2dbb64c55871d84360004fdec90c47d84bd21718104333c000be07f2),(4,0x601301101001,0x183627a20fad2908001742ff8db6c1f2000eedfd2c08c380087fa128002e4f6a6db6de2),(4,0x611311111011,0x6c7e7c3ced752d1b6da2600d8bed8c0dcffb766c3b0390d146cd28000b263e46124b9b86),(4,0x631331131031,0x46009fb0003f5c29b366db7221374c88690c0577c00172dfb64dc1a08de7a94810051b416),(4,0x661361161061,0x86d95b3f27a71b600026278230441864e6c474c8c00ce5edc554e600039c3f120005cbe2db000aa27f2),(4,0x603303103003,0x306c63000959d26c0411cbed3688b373333d13cc059b60003cfffb682449b000469840ef91c191b00e49c7f0e),(4,0x613313113013,0x273f6193460c1f43993310a36d9a6060d90d98800179fe21b3700b0643fa115980527a316),(4,0x633333133033,0x2860014c7d4487e0102746bd842ded8000bcdf65811274a60935801bc719a844a1e400e8e247e9b007959ff6),(4,0x663363163063,0x16c4e62e1d6fd80588a1fce6c0006517c1b00d8bc688c71a4e004a0e722604a279e31006ade00d96f1eef61ba7d92),(4,0x606306106006,0x6dd9b37b27003a686a168f63e832797e0034f7b5984137d8436c0decf6ecc06c0b0002f3e87581e8700181f907be),(4,0x616316116016,0x1a87afd06004b2fd8246c001faf7736056e23fe4ba3446c5283e6e136c40c7bb0e510d8000384fd4c0022b3d82),(4,0x636336136036,0x36e0bb703a5ac284fe7e9e803873d10c7f21e005ea7e666078d9d1a8c1026dca86dea),(4,0x666366166066,0x1b1751135077a1b004367d1c8c045fbe0000b6760102a8d25f300ba39e1b6c07f8770ad02837efb70216df732)]),(3773960,[(4,0x600300100000,0x118e602241c3009436006f39be9e6c01e7ec03613536f618320708dcccd8012a7f2610c01027b6c6c4b31eda2),(4,0x610310110010,0x100026f7eded802ad660291b0b9f184114e0004d5c4d3686db62c20093f35f7e6c01ee0d8a6),(4,0x630330130030,0x18284f0398a81fc6c342f005a5e96f281b3896ee146fa42a4b2b721c8663c0429e9540040fb0a941b0002b6bd82),(4,0x660360160060,0x18d9b7355b000479f9b3034ee40c1a02d8b074a506c01c8ec0001fde55064e2f1a46dd990eb7001ab712),(4,0x601301101001,0x6243630016d2ea040ccb8007c5fd1c8c02c3cfddbb005b67b54552f46421b879b6c00f63fd302b77d8a),(4,0x611311111011,0x322b4743969ba489d640006fd8000463ee809a2cc052600118fb831f7d3c000ac4ff3c30605393300085bb080560112780008adf0e),(4,0x631331131031,0x6c025afb030898e8d5360001027e2db2508d800694bb5220115c7d0982eaf00368f0000a93f2f20acf18003263adedb001234dfce),(4,0x661361161061,0x7d014433300016df85600694fd49008078af26dbb4a6ae436580355790c793424a9f12e810eca7a3f6),(4,0x603303103003,0x401727dba243116ac000bfba6bd300216bfc05030d1e387a1b900ce0f7adb366d800c4ef7236dba),(4,0x613313113013,0x14bf001f369e8a098430039be84619f3130053dd82646857f15759b2fd2bc4919b8cb80064ae7680017ef9a),(4,0x633333133033,0x101b8f20015158fd51f330058671a6071ae72c1032fb8c0054d8ef6202678f000569f4b2005ee6000310732cd4d3004acf1b09ebcda2),(4,0x663363163063,0x1401949ec0d8cecdd019b00022af67180006bbf4980fef000b2b4e286001067c1c46dd30543b800249e06),(4,0x606306106006,0xd98b3cd86860351decd36d8013c76096038fc00419d09820917b430c489ec007fe3a3d2302477fa0a486c0f8b0ec3e6),(4,0x616316116016,0x50d800b91cf44a0c001fef247d2f00545ffb953000df3bc19b6e18802a55a6be6db00331d7d5980da7d9852),(4,0x636336136036,0x1597000b04f369b789001a5dfc36c0010867924c003f2ff563f7f3fed1cc40000851ec96c813d20702),(4,0x666366166066,0x1b6fd6db6710050070004b7f5221b44d8134de64600033457fa828ad0002fd1e64c00d73da2)]),(3716616,[(4,0x600300100000,0xc12479b16d934c3f0002463a9236d8b0300465bfbb30892ee10cffb07400980344fb7e60903db000538fa2),(4,0x610310110010,0xc5171a0000b84fc580ccbe00369e7c90198f0022f6e084dfb306cdec01d461fd986e9f6c0003a5f761bfb8520c125872407ee),(4,0x630330130030,0x20032568e6d9be9b66614d1e003d9761d361e55e0055ed9404a4a3600696e87360085f73edd80b2af0000cb7c9e),(4,0x660360160060,0x30a88c0081f47a506197efe000109f7260aef506661b203dbcc12300ddba841436acdb6f43fd900040d7f56),(4,0x601301101001,0x33f1cd91b6dd9d5ee490821d1ab4f799d6e000af43e2d300b192fec6db948d800126bf1cdd2),(4,0x611311111011,0x180221f6a218004a7fe446d988003827a93623c9ac0006e9e110c12157fb2501d560042dd83151c15f9975a),(4,0x631331131031,0x218005da3fa94000d29fd9a21469c13776d314d906a2dca4012d1eda3360113fe1302d6d41b2),(4,0x661361161061,0x61a22e6aec1ae4e82e401e1e63c8db27079d9c0b6d8001265f3186c000617f68864c439a6c520725c0097b98a),(4,0x603303103003,0x6c1bf47624b066fd308c07fbfc500b9f9800268ec3a2b010065bccd803933631236d2ae749a0300b57c00188f610e),(4,0x613313113013,0x11b73651ba271f03fc4b680efb82e11de743649039fa366b6dba2b9b98002abf6e0db1713a9980a),(4,0x633333133033,0x10c0044ff6a006fefadc8157643626dbc4d8000807f8231bde2fe5736c5c2564e8861b00047d7aa),(4,0x663363163063,0x50073434136dba461064517c88c220c2c000234d35f4db6c100014cfd9880106d391b019b5ede2),(4,0x606306106006,0xdc1a88580013572a7dde00204f70982dbf18379680001913d19b06f25f9829c57446c00078bc4a410001782f85016fe8c0001127c2),(4,0x616316116016,0x30660b85da543fa3456e9570b08028d941e8db1fc536732615cbc0085fa3d360124cd3c94041ffbcdb043a34ec6),(4,0x636336136036,0x36019afc00044fd6601deb66069447000133fb576db6ec87858010bb98b36d8246c0c40fb0236ee),(4,0x666366166066,0x407e79d6c83eded8a6d801010ff9b55254c8768b80e8e1a6d340043a1fed3206db56db0e186f22)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(3585544,[(4,0x500300100000,0x1b6df886dbd4c251f010d12fe480223f793980517b0001576c21b6007704f74460011be7aa400a97f12),(4,0x510310110010,0x208e8c4400853afe2900b4b5ccb6c01570f7ca6c20d4e842004ebb0d93016538da830057fa792),(4,0x530330130030,0x6c8961ba18306d9b3602db3f786c002e68f84c01b1f7e29b14c05cbcc6d8a),(4,0x550350150050,0x605bbfdf0813a2b001d25d1bbca002129f603f5d1b64a802c57ec0cc0b236025277d89b0092abeae),(4,0x501301101001,0x4d800132cf93308ac1b0000e27d040006cde29c32ae8744308b1c00d69c49810867b410dc2),(4,0x511311111011,0x800c39bd9b21b00a48fbd4e567219186173982607ddc86e6c044cef426db25b6000261782),(4,0x531331131031,0x9805aa33e46055ee3536df0db9c0403ec3a4d83ac510f93b6ed24219e179f20f79b024c5773a),(4,0x551351151051,0x1cb8ee70010ef6c01000203fd4c0bd5ccc0cdb19f60fa3e6463ac91c000ff0e830e57ef58800257f9180a187d6e),(4,0x503303103003,0x30744f7be5b2453add1c9b6c079da36e93134cdc306d4c4889f00044e7a2),(4,0x513313113013,0x142746d1661b210d9113f9b250f9abdba6db6cf186db002b6dee98249732),(4,0x533333133033,0xd8035017eaa6c0075efea5802f15d19183b7bb84230000eb77f58800cb3c0e65b6df6d130002d5fa2),(4,0x553353153053,0xdb74db05828c002670eb4c8d9601d2bdbf4d43a0306e9a410c025197dd2),(4,0x505305105005,0x300858f6623000f38f5537050afb3b064e68487fb78998754b0012c6000103f5a6c19c800019dbe8cd80041cfd5641e6df2),(4,0x515315115015,0x6128fcd92a03998e000a2bbd18ad90ccc0ddbedb14dbc073dc7a810018ddb7fccd896383a5a9b76),(4,0x535335135035,0x23646d546e34b064c5a0f081cb437481029001773dd236c006085fc60fa67000b0bf0a),(4,0x555355155055,0x26da0800061dfea6c017d3804019d1c876c284e002892fd76c0011917e2219003534dd6a194192)]),(3687944,[]),(3786248,[]),(3327496,[]),(3670088,[(4,0x900600100000,0x369a083d1cc2b073f4c0bf4f0000527f61000fb87bf4491ed01b611013e6495f96010fac00023bf42adb0001f4f82),(4,0x910610110010,0x20a3dc837086cd8c30001457b98c42e628bcf9000676fbc30a48e10304c517ce000757b04605ada3a),(4,0x960660160060,0x218011c1f63306171428e86736de99c1b17230025af9fe08002476c2a6db6c9a8241ca),(4,0x880680180080,0x9b53209989cb7d1a27b3636ba83ad806aafbf4846f5b8488225a026c043013a1bb6c2aee4fa72),(4,0x901601101001,0xdb000c9adf83d9183ce15c04d17431a80cd4ffa1136032593fb141b000c7b3c59035774b7e0802d31e9012),(4,0x911611111011,0xd98628eb0091b269b41615498000456690a88f181a700002c0e266c002d97aadb004fce0004a7ec520c015e7dbc089f980002447dde),(4,0x961661161061,0x13476db0386c5741a338fa1b9b4663d79c000bffd3190560abc000b243dcdb6d1c8431deec5b02b6c010c2f16),(4,0x881681181081,0x220f7356db0001b7ff30872b6db15b6db136001727fdf38009447d92b06d9a),(4,0x906606106006,0xdb41d9be606d83d967fa1136a0d9b7b06236c0f88dd83a6db7e11df804d7b3e487d2e009f5a1880113e68c032),(4,0x916616116016,0x3236d4200259b280128301775f6c40428cd009360452eec29b65d96d7a0d9b00abbdb211b6010c27df66),(4,0x966666166066,0x8d43ccc024d4c87e603833dba215ba001625e2a1b0004f678a6118e6d011b6001ddcf86),(4,0x886686186086,0x22519f000c98ca0c27098188c30004729d14f36d10fd396079b709b00345fc4081ca),(4,0x707607107007,0xa016cf6c2182605a31417cea0db330a0dc01043283511b666c01e2ec0bd20c00133fb036db96),(4,0x717617117017,0x9b76d430086163d212011713a0398000a2bedcc073af6260a7be404982d1f80017f7cd46d92),(4,0x767667167067,0x4052067daac0fee8e9284d1b6e506dc26070dc3f65a00020a3d936c8d8a5cbc822),(4,0x777677177077,0x6d8d5c1d0c400bb79f44db000e96fc8c394511cddac2a17280521edd79b91800271f9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(3838024,[(4,0x600500100000,0x2001ab2781b000187fe26db17caa394126db7a9b15694f43a8db84d800a31ef5b0470fb66),(4,0x610510110010,0x253736ecd814a95a7a6c06697d084db6e8a81b0db4065b804ebd189ccd529f304986da2),(4,0x650550150050,0x30c033d35b83600de1af24c1932f9081058d4ec3186e3d0c5a4dc83a50de33000ae9792),(4,0x660560160060,0x1000620f0300ae7a2a9b05071800131f2046c1dffd15390077a7fb1e6db164dbf59536399a),(4,0x601501101001,0x13e4db766d305886f95049ebf0055bb5f2edb6d936df8c50f2000097ef66),(4,0x611511111011,0x9b3746f0d814bc9bc1236cd4d936da300b51a32990c818004a9d495b72e),(4,0x651551151051,0x4016bbd82984b3b5b02cdb013e5f42230017ebc14c05a3bd9886c02c2fa0a6c6baf60029aba71428b6),(4,0x661561161061,0x28501b37de9694305360007ecfc306c47001571e804bbbcc198a06f9409cf034b65a03600c5d3f96),(4,0x605505105005,0x30c10fae001d4bb1ccc76f20e9a6c01071d00db602be534972001746c087a56008139a336daa6de2),(4,0x615515115015,0x136c53486a60c06f501200593dfc4d81719b442015cb474db6848200d05461002),(4,0x655555155055,0x208418404dc145d8f20c8960f600125fcd300332e8d7360203baf336006b4e8866c185d08807f7a8386),(4,0x665565165065,0x285d900016d9fc6d75835ac049171e01247218900713d2d36db7066a6ed8a64d51b93982),(4,0x606506106006,0xfa7c0197328252d3d4192de27343a63214067b19d08a600861fd02c8ba0d88de34d8c8f0e502a),(4,0x616516116016,0x1002a8980023868e6531dee923600fb3c20120f361c210000785fc36d5c9b736d92),(4,0x656556156056,0x61ce346dd419cc00413f944625331ee01460c006c5a5a0834dff7c004b75728a0db1810f13b0ef9c8174d51a3653bb80cebc802),(4,0x666566166066,0xd807a005cc1e6c991b6c821800b7becd331c6042def108003b334e400695da016)]),(3850312,[]),(3834440,[(4,0x600500100000,0x46d8481dee964db970fef00111690a18208e8808941b6f900feed05a6c008c4bc58c78b0010ff47a),(4,0x610510110010,0xc1657b135e7d60020ce10126d80033c7fa6d80ff86c2024c04a7ba20c13eef9a04310a156209dc00a8ba1a),(4,0x650550150050,0x36130e0f89a6406e46d882cff98354db76c59f84089400becb46314fa746a),(4,0x660560160060,0x110db34c3648398c33ae6c626c14e8b0403286ecda5a479202298002c5782),(4,0x601501101001,0x1300065df37300112de2936a16989b08922ea0d1f9b4045ee8e854b357e40136d800306f35b78e),(4,0x611511111011,0x9b608649b01f85ffe5db00b8da4a6ddad80540f6e8949e83752d1d0001937c2),(4,0x651551151051,0x10a022818060adec31981c3ded4db001784f74c0ff2ba8023257b68984465ec209002),(4,0x661561161061,0x1007ae7280ca18041eec4a6d80cc69ca065b6c8c53d28c1aee80c61b62f6746020af1a52),(4,0x605505105005,0x1b00183c3c18801983d39cc09ab46cd180042effa6c001cdfcb6478f36dbe306f5e002ede9052),(4,0x615515115015,0x36019fefa00ca109b003b0fb436024c5a3a981a2be6f0db87902c13d8390c71d81745a),(4,0x655555155055,0x143b940f543600b537be7a6db311b14daf7237af262e9a2),(4,0x665565165065,0x2317318f30568d8174ff281598235e7d009a80494746d96115de001a573072f6d818b4af429b001c2df6e),(4,0x606506106006,0x2180983f68a18047c7b064c96e5a310046c37f242132b07e60a4e9f4006daf20688c00157be8d80c839a1a),(4,0x616516116016,0x119175b680c6000213f0450011c034b420689366618423e8298860785e8a30167f462),(4,0x656556156056,0x3062ff60da8789b654fd3da219808471ec33389c6365069b3b40b62d36e1402211e6086),(4,0x666566166066,0x141800162a7b3c9db940109fb64b6a1d4c00c57a2c8d8246c34c6bd30a0db26)]),(3707464,[(4,0x900600100000,0x11f34304e6817e612d366d8452f0601623f37d0004a4fc4c076d9400373b01279b048841a300383a9f61838fc28e002913e8c6),(4,0x910610110010,0x220e84a307dbec11fb6a0a00892c8e2360bc463052209d5f4dec0c0dbfd800253efd440413f83283ba78c218034879fca),(4,0x960660160060,0x36ca4fffa3b65096206669a6be16c11b3ec0003def8da8007647624d300a61b252558fad36022d4b457e),(4,0x880680180080,0x1301bb2803929f2804861737ea6d88d90d0200187fb8204fb7b16),(4,0x901601101001,0x604f10d6e679cf7bd066c0ba10dfdb614bac0074b91edb000557fc398714f84436c0252a07d2),(4,0x911611111011,0x8055da51010fe849b30dace60c281926c006cdf8398eee2f3c4c05a3460001877940acce93cf5e),(4,0x961661161061,0x6c00f9350136e974001c37d895ab08308151bde03fbc0003187e15770011b7f1400c69df8a99a),(4,0x881681181081,0x42c08c0530d8b4db68580b0426c00ce54fc5101467b80013b347cf18017efbe50d462),(4,0x906606106006,0x461768ec70f3b34b4e36fb0f437254fe41d4db7109eb60a4fe7c10dba),(4,0x916616116016,0x30d0b401b4f4628b6298009ff8cca0a9b6e0d197ba04f4e64db20ba360007d057f2),(4,0x966666166066,0xc00a58e8410d32227404c16eab6056c0594ca094a82bc00c98fed95003fd76192860011e27b03027019675096),(4,0x886686186086,0x10c42a7ec4a6a003a6e018234448d9194d85a1399404cd00a),(4,0x707607107007,0x4db67b3f25e8acdb6af22a1001af3a226c8354078bd874dd012),(4,0x717617117017,0x7c3cc0802e4e425317ad790536a5946c0b140098a46db91903a),(4,0x767667167067,0x26dd649532871b164c9f3600005cbfadb74e140421b2),(4,0x777677177077,0xa2b08156408c99bf28311aa2c17840e8a0c4c1d87ec8c3b67df2)]),(3576392,[(4,0x900500100000,0x604449d8f3605bdd31eafb2002233e00018ae8c46c1eac7000a463a8431004b0efdb06c68d6809b6002d9ff4c05f5740a),(4,0x910510110010,0x264b85c7501736e98ddf300a07e103b305cba80a2edd086407d380227e0662e02b4770f67741a),(4,0x950550150050,0x3608c3d02cb69f6080136017583de0a008c6f8004636a04e6df95063751a3466c0fa51c69192),(4,0x880580180080,0xe2793dd8109eaf484a60cb7082496f760e530037bf74a0292610125001fb688208672bff4d6),(4,0x901501101001,0x1a8116eda3d4a0002f3ff36005bf1f9b8e020d3381cd1a8605b69fffc9b1a7e5800187ee1e6db2),(4,0x911511111011,0xc8056e7c822c5d2f002f869489f0b9b1b00723d7ea6c01d2e69022de0338b9d06e6d8085e0bfe46003b8ef16),(4,0x951551151051,0x1b6c4dbe46006e44dfb0800d49bbf9683d02f6e14e807d2e346ef3600a01e0001bdf4626dfa),(4,0x881581181081,0x411f017d1744213e668caaf00567e841532d09c507ab0a8ba8026c100100515a02),(4,0x905505105005,0x3032f3454a0ccc277fcd836b014d800611ea4035e682e4bbe64a37dd9e4159e4073c6),(4,0x915515115015,0x2376c20edb02c5aa6c02c135bc0012b9f62c8169fb948dd384333018478003263fa6),(4,0x955555155055,0x3068335026cb746c54db02ebd78000d17b215b6c455204fcde610bbc03a33ded8c145f4000e7227839b600575f837145d8e3042),(4,0x885585185085,0xdb9b81997dd1d1003b8d7f5fa36f910db6d9ad8000df7ede62d7b4258a647426),(4,0x707507107007,0x300ef9a84b370843018019bfd0d201f9b72241b501587c980234e41460c0463a6a),(4,0x717517117017,0xa1ba6c1cd750643027180a9bd392351098176fbd481ab4a2ffcdb10f0d4e37e),(4,0x757557157057,0x300247bd08484311e6c9b0b0870a93cdc26ed367379f6008ad9a84a),(4,0x777577177077,0x886e0370728358d34d432ae0016b5cf16db6e5c8c0b52b504536d9350021bf6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List ExplicitEntry := [(3719752,[(4,0x600400100000,0x36853efb8116001cdfc336006a77d1436e5918106fbf146cc00e4f906483000089abf9360a95d05e),(4,0x610410110010,0x3636e9ab4948d82201ad3a1aadb155107a726081d50dd2628096db60e),(4,0x640440140040,0x1b6d0a10085727452128f307a0d80bacbd1a9864407328133438efbe854c5f6182),(4,0x660460160060,0x829d5e6db952848ae3dc85bb61f397b30e46f0088d3840ee21b6e1640e99b8196d3a7a603dfb4a6),(4,0x601401101001,0x8c1e22cf20649aac00b5b44421800f9fd93436d9a6dc2d81b3ae0009a06c1be4272f7283865d300303fa0e6),(4,0x611411111011,0x300e6bccd61c73edab91af2bae800005d5f2e80950fb84d8018230001a8f20a6d82190a750e78c1109383ea748002cedfe6),(4,0x641441141041,0x6db9319cfea00a82819190475803415400c83281b23609316edfaf299b940e4db16),(4,0x661461161061,0xc47c86c1edf296004f7ec03d41b4d481578daf1117f80150ec0003daf13f820514603eb745a),(4,0x604404104004,0xc0094ff8b608312feac019c7a1cadb574826a6065ba0a41391ed8ac264f003b6d19a),(4,0x614414114014,0x36d83b6db44412cc2307d83a09a4d08203f601050d0988c0f4f56824c0fbf17462),(4,0x644444144044,0x65062609e2f4ddc839b6e90a06f1b60028dfcd26d8268f0007fdf76),(4,0x664464164064,0xd9424d36c9b284886dbd5355bdde9630dba60120fd89b00115bdba),(4,0x606406106006,0x1a0330000df7c08e4514d64386661a8fef027fca06084004a1d24db01bae7a3336d81b68e),(4,0x616416116016,0x36c04de37f68b6db372c46e63d08d413a72bf4626c03167630dac7b39d1532dfbe8c860e16691e62e),(4,0x646446146046,0x69b8a53a1922002c9da0f22bf462906689c86b602106001bc6889901b746d9d4394b3e846),(4,0x666466166066,0xa1b28d389a998b3601aada431931c015e34330ff9f66f10c0572d3536db2)]),(3818056,[(4,0x600400100000,0xdb44831306e43e4a0cc77bfa091ae034d887f3de984bb0031cf43391d770002abf94c1ba),(4,0x610410110010,0x1b675d487500315ebfbb5437400d86d8a88d5bc0001ec7ee20e7c000860f77d36e4a1c2),(4,0x640440140040,0x19d65f32582416103332b8cb7075b6dd304c1bc8085c6c20f4db706c00449eae),(4,0x660460160060,0x1b00de2d2442298020f308094c0a75edf396c9c98f9c3fdc1a844c9ccf4000bf0f8770a754dd876),(4,0x601401101001,0x86d9c948fe3d8088c0000f3fc5f88e22896839cded8aedb003f1c812410e69eb0d92),(4,0x611411111011,0x6d806ddee9cb6db761a86028bda0c5b00cff60511abd81c779004c0641d0968d14953a42),(4,0x641441141041,0x36c969b94c26cf00378d3046cf88d81b6cc84ed4c86061050321c2),(4,0x661461161061,0x1b6e06a3b0d531412604512bdeb36004fdd10a36de2683606db2),(4,0x604404104004,0x8466606dbf6ca66296d8a46080ade0000565e2fed804d373077e60aa37443015c4e92e),(4,0x614414114014,0x1b6dc2d5e800d21bc936002687dbbd84067615340032957f1259700414e7ef086000abde6b6000a2fd1e),(4,0x644444144044,0x36db1b37932d01c8076da85240a03b2818b18128f54fd8ac0554fdaf10d9b23a6),(4,0x664464164064,0x2642fb5d0259a70034a4f64db6f18b974629c02768cc1148001e767b6f1e201036e8edb01073c85a),(4,0x606406106006,0x10c0024f3e4c97b8d86498470e609b64f080032ad8f376dcb2c9f009fb540f0cabc01d21d832),(4,0x616416116016,0xc3622260b662ed03509128fa130c239b24db04dbb6a001f99aa012),(4,0x646446146046,0x70014cdd051119b0ea0f9e06f3da034cc00c00903d9b2766db06),(4,0x666466166066,0x180c8573b8581e018c8e40d1004d6f20136dea50ed3043d4b49443d300695e7c6c0224e8a6)]),(3588680,[(4,0x500400100000,0x726650188d533801b6d1174bd0d2d960188e50429b00003cff54c1800409f4e),(4,0x510410110010,0x108462db3c0042db0c92a1d868174720e948302337b0436dc33055f65079b6dba),(4,0x540440140040,0xa1b436c033ffa024c0653c83060dbe4d045f0a6846db6ed3003b334c660491e886),(4,0x550450150050,0x1b00740790959570002dbfc225ed4148cdd415300665ec4db08cccd1d98cbc3840ca1ea),(4,0x501401101001,0x18157f750748c83911aad04394398a4600026effa60636ee0a7287e900cf1e82a),(4,0x511411111011,0x3fba063f9fdc0833d9062c9d1d9b27725a20130a0dc0168f6353b0e6db327ab4566db6364f6),(4,0x541441141041,0xaaf801fa69ec1300912f7b3e9bf5b0176e00207d2044db51913a000400f8a100021e5ea94180023ffb6),(4,0x551451151051,0x32274311871840e87507333004acd112c1802555f81311259692920db6d9edb26),(4,0x504404104004,0x8460f338e8ab1955e92cd801023f06d07cc2fcc0d46011974602044db636dca),(4,0x514414114014,0x6eabd845b6e13675d7f3310023768ac81549ec8d8338c9d41d36db4367801ec62),(4,0x544444144044,0xd23e2e8c00aad4f408c004ebfc9e61a42f2089b19b2dd8453665f33d0558a693ba01b204a766a0c500f727422),(4,0x554454154054,0x41149f4536c20c0b68888d4da578f98395304a1e418101f400591f78b600b04d38c136da32),(4,0x505405105005,0x180b9fb8119b282a6a0421a2403d2b4d4d875e3fed7cc346bf7491ba),(4,0x515415115015,0x159724116db00214be93222d94fb2d1aa9b000eafdd1b50116d17e9ef7f7cc1972cb6016d61ce),(4,0x545445145045,0x8004687f90a04cdb84de336d918228b9bc79b013e2da026c4a63d82),(4,0x555455155055,0x436262065a32669e1b031a4745a44000a625f8d0d5f20c0002c1ff5e6d9983ae6901a)]),(3671624,[(4,0x600300100000,0x30000324fa203d1f404b036f8800167fb058ca1700169e5072440504b86c4a60577b5013060336),(4,0x610310110010,0x200403b50a5b00bb9ee11820793073d040dcb36db1501274f50b443000deff07fdc078ba42),(4,0x630330130030,0x1157311ab3b7cc21d8accae854c1f43a1cb491e02bbe83796c7ea1ab18b3a0002867c988db1b026c9a80a),(4,0x660360160060,0x10362c01156c7985a06d3531c76e00b2375020d4700d0b000679a853ac1b1911cb90411800204f44c03145ed5a1b601b6df472),(4,0x601301101001,0x1418049f7b028368e286182877dd250d936db0fbffa0333b99e00267e8610d002),(4,0x611311111011,0xa625a810802a83d9b360009b57926db0015f93f17cc1553280d000641f24400303cf54a0001dabdca),(4,0x631331131031,0x36002fd7b4407e5e808aaf46c5f40e27db3621f98c1ffed11777804aad8110dfa),(4,0x661361161061,0x18c877350af390e1931301f30041f47832304b0bc821ac3971b4a5cf149aa),(4,0x603303103003,0x30f8900014b1f49b600228bc02477367408096598ed40d10038d7600d040d553ec32),(4,0x613313113013,0x80448ff450504d3cd04d85421880d9bd4096db84d99259f3f1f679bf750c002787c5c4e06007eb9ba),(4,0x633333133033,0x61b6d1b6de3cc10588709bc2a80ad8150355bdb174c5aeded214db2),(4,0x663363163063,0xcc93d802547f4388c56157a3143809e8cd6d9cf8c5d169b60d436ca6ed1b620a4bba12),(4,0x606306106006,0xdb017bd3e4093060049afc510058f66c11a069b9afa1d30d84b31b69040044fffc4d9eee6d940eca0007def9032),(4,0x616316116016,0xd888b8c00231b4e58937600bb1c868cd09e04f08199b00518ff89b239180837f474c1163800805b026db6ce),(4,0x636336136036,0x69da001c29c0000fa7e16c43e7e230030eb7b9b729b3aebf504360f31e80934053fc3282cd80080fda2),(4,0x666366166066,0xc25ae7680840210d84009bc6176321db601f4867dbe10d8d0f64d019b68255fe60a806e0f5062f612a47bdba)]),(3769928,[(4,0x600300100000,0x2360600d43a0d2c0db0264d6f4036d9d988d7508480c6bf6061b22a6db936c0271f40a),(4,0x610310110010,0x6425768cda1809f2d34609365430856ba253034e01159b2828db0001657b3b6dfb23e7452),(4,0x630330130030,0x2000103fd1b621a577000085fd4fc8001ad7ee62d9d90c1cd80cae68d18e802114e64c47c9639805cce816),(4,0x660360160060,0x69dc0003cff312ded88421b232ada000f77ed210d6db6ed363bfabe0003c5fa28401d69ed9be),(4,0x601301101001,0xdb6661a4fb7d40597e56a00036dbf63c8ab5e0031f7a42200713ae228360108b3f6f0841edba686dba6),(4,0x611311111011,0x228bdb873769b6001133ff7b30e5b6db560906ef7983bcc01926a0850dda),(4,0x631331131031,0xc0dab3ac00281adb63c4484f4adb1059c001463631d30010087a88dbff8a00018c1e4e850c9e),(4,0x661361161061,0x343a9e5800373742993cbba3a2831300a13464c16539b036d016ba6600008d3080df145de78a47700581e1002),(4,0x603303103003,0x1421a000168bf8a6c00b58bf07c8db51836ccc91810a744063282a60dfb90818003e49f16),(4,0x613313113013,0xd3e65800641cc46dde603fbec8d886e981e95a35591db6db011800fa7466),(4,0x633333133033,0xdb6e88000249f0537080619f47a7b309efee034586968c907f80652ad11406d1ea14e),(4,0x663363163063,0x18428c0091746018db76e6db0a0e5a602ec1a484cfa37e903e8db76d808bdc82a),(4,0x606306106006,0x402d3d81040cac151c80a602a66c128d82bc21a4aa182e37fb1e936072168c360a8d41d2d403edba5a),(4,0x616316116016,0x451ec3973032d1a3a628937b6f99401639a1a48300ff9c0008ab4c30266d60d64004ea7ddaa0ced6361ba),(4,0x636336136036,0x360625fa0ac004bdecd322b9f991b6db544766d836292b4b53604d679f2),(4,0x666366166066,0xc3c14665e8a803bb8d29a021ec34376c007b5edd101d9980115688e600d71d3939fbc0003edf64d82f7afd822)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
abbrev c10g10 : List ExplicitEntry := [(3839560,[]),(3683912,[(4,0x600300100000,0x36d12163009039076236cd90a5a8122e4e00b5c9fecfa0193dd2950d8002d127ab9b36),(4,0x610310110010,0x30db510db87c567f6dd37ef40006c2f04d820d5ea1e2abd00240bef120b5e8b304c07ed8a),(4,0x630330130030,0x440090331e446c00007e3ddf18002dee806c0017cffa6d8080162bc000a076056127bf6f5f0d69c830000ff7ea),(4,0x660360160060,0xc2556a109814bda324ffa34286397085d0c9828dcea122354db61551af208e9a2),(4,0x601301101001,0xb1ba8367e40a30050996013236c83a7d18b997299a83e302dc5d822981ca8da5a0b99da056),(4,0x611311111011,0x251e6d09da1bf73060800689f6e9960f1800f05d24d92b50fefd0fd6c364a03524e5002),(4,0x631331131031,0x23430516742a236a4a3a36ee4db60998948c0374e84040d9a),(4,0x661361161061,0x2086c4c006076849b6e51cfb00b9f50786d800320fe44040ef08148e056765d0ec9b940021e7da2),(4,0x603303103003,0x8181d801cebb0930112f780003607e3c46d4db6e19b6c846c9a86d937b84b465b6dfa),(4,0x613313113013,0x860cccf9cd802084d40136d9180ea960005a7a222321000f25a8524de243606dde3c80a),(4,0x633333133033,0x463a3d41185c0040ae8746c6b9a364a726c8801d872088a4ce8b36dbe6),(4,0x663363163063,0x1b08efa37302383a2a3b6f0243dde602a2f4679300093cf46c172e8c99b6c4f1d2ffa6a),(4,0x606306106006,0x1b00258dec626031152f49647cdba21960908038dd69ecde06dd1b416dc52a07000409a42),(4,0x616316116016,0x1b60e6b97c83d4e936cb1e7b000221d1cdbe66d807b4127a8a0dbbe205162d41c21b6ce),(4,0x636336136036,0xc010ff80015c4ff36dbe48db2363d92a74377c46c4d84e0b9941ab600f07e8e9004465a1a),(4,0x666366166066,0x4320936c0018379b36da1461320de849a1c177068810d9d00b4e9e88006ac7a08d82)]),(3782216,[(4,0x600300100000,0x3152c027198000c03e347017cc83105ce408dafe0ad405a0c646a0dc2b83004bda4b39009457ec6a852a5800fee501a),(4,0x610310110010,0x74f80917a094c007823cd50d82f863a1181112e92a06a2720c90799206a6d88fd0fd822),(4,0x630330130030,0xd802faba1db6149bc8d0d0c1bc586cc3357f20d5401cfbdb331b26d0988339a894fcdea),(4,0x660360160060,0x451cd1806350f34a1b6ede01a0e82cc22ddf6d9dd57e8c9860e09b001ebcf86),(4,0x601301101001,0x3abec0c43055307e105a30d84c0bbd107bfd1a20d43d80064f9fb0436dfbe1313906dcc31af9d2),(4,0x611311111011,0x2800cd63ea6c000407fecdb75011b81a126db6494370f370a059ba1c941c0b3e4f21ae),(4,0x631331131031,0x7eda3136dbe64a3d9803fbe9e912700133718c181008e07e4db132482afd002),(4,0x661361161061,0x400a85cf11060aee1af2089868be00655cf4c0e0ebd8243035bd7000a31cd0371fb7e3fc9b1b008bdf4748600732792),(4,0x603303103003,0x2800023ffd283e6685b2221d80a6fd20800bf6d1b1c60212f7a985efb00230f306a74bd0dfa),(4,0x613313113013,0x6d80755e00030efc8d8000631fc3c8014af4620028e3c9db05d78e80300976fb00cd9954ad200127db0025a9cfe6),(4,0x633333133033,0x4103ae00d8ef40088b802dd3d08969e8001a84fe5b60384f000c6bd113601143e804cff68c9282e401e8d230003fbf9a),(4,0x663363163063,0xb526018ebc841b7cca0905183f3cd0d50c01158fc49ba6d81e626da04480a4ff41a),(4,0x606306106006,0x3609bcfa61b6ed8977a01ab947cd980120bdb0661337d0c618ecf46b3067865ee44007441a84a),(4,0x616316116016,0x88101f18acc01a64e7a0131ab7a20d023c2074331983db001633335094c8035f8b000285bcac8db76),(4,0x636336136036,0x300009c3f9581a8fbf536db615c1e83479b6d8a49b37a189ade45442883024af9072),(4,0x666366166066,0xdb11bfa6d8458b33f434577cc8823bae8dd3b092fe037e17ea20cfb002cddfda6d80dff5f7e2069e2f7d83e)]),(3851848,[]),(3735688,[(4,0x600200100000,0x99805843f7307100630600210b9ca0d8a50c0852ef09800fefc9e401dc0e7203a7f0011e97ea),(4,0x610210110010,0x125f9b231cecf001d4bd00849de8350dd0e8e901f8c30019bae502be802d898000a2fb070c89b10988ea340000b15fe642ba73b6),(4,0x620220120020,0x81b6c6c2a6f0052c73a46dd29ab9b347dee8b4db6ccc2d92f003134bf2ec0e78e57c2),(4,0x660260160060,0x6e0a2ec7281c8d8051763eef8a0d936dad64113424c11f221a6600e1f7374c6af700298f12dc06f3ab426),(4,0x601201101001,0x1000833db1b649b6000a73f16d801abacf063d9e400581fb1591c328300b337808db05c572fc822),(4,0x611211111011,0x8010fd800a57a809820e4d80081a5799b000a04fcbcc1dcd6433110506b0b434db0002a8f6ea36c00101fd2),(4,0x621221121021,0x36da1b0492c780002e4febc6dfc00651bd0d8168be000735e948db176d9343cdb280d98467b600090fca004860110eb01a),(4,0x661261161061,0x25fb0096350b142fb187d4fa13128cc00ff9ed140db966d802218fee6c0009d9e6a6dbac045f7a80a),(4,0x602202102002,0x260284f2136684300698af1360408fd7da231e6061b0010e4f826147d780090f3c4d801e08f06),(4,0x612212112012,0x64550c4525bb1e600655ef55002b6ad894d80e1d800685d0cb0023cfd5f0c00027bfa28bdcdf2),(4,0x622222122022,0xa17c176d78000abda61b01112da0249b66800a7f8001043083130c002acbc8db729b6d0872213a1616af9b7ee),(4,0x662262162062,0x8db1822ae64cdb043d513b08185dd4fca60a3af00058fe83018d97001849b12db6db14833ed82),(4,0x606206106006,0xc345780134fd08b0264cc00647d68a0dbadb002940fd4da50048033617c5140d80227cfeefa8309cde004096c42),(4,0x616216116016,0x61983f6dc1807e39826082d594061caf4f4c36db230d801523dbce1fe50dc61aa),(4,0x626226126026,0x460471e2be1e01a17b94c3001be6fe10dd5f801500e884d83ea5f39b0ef64b5026578e86db346dda),(4,0x666266166066,0x4db06c243ab50256c1e3bede41d6db6c99300070cbe998e50b6c5b92d96800da4bfd11fa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g10ok : ∀ e ∈ c10g10, c10valid e = true := c10good c10g10
abbrev c10g11 : List ExplicitEntry := [(3833992,[]),(3707016,[(4,0x600200100000,0x4376a1b600c8ad3582cff6000641f6a0008f7f274050d1e803c5f37e82a8e41c1848ed182),(4,0x610210110010,0x13600c9772066db6736dca4003f6dfb7536c0402c578003f4f92260d0002547f24dba),(4,0x620220120020,0x3603a9a3d8932010f563434c4889e6dd1b7cc173f4000214799b6dfa6c07d26c31283601144600020e7b5e),(4,0x660260160060,0x23625082e05ce941b003a43e9090e27800095ff6f8c305e36010bf4c62feb84db86),(4,0x601201101001,0xe100d4c9f43c8008375014b006809e60b36e78cca7a3c009c2f6296800152a7ebe449c027d23a104311fcffb0d6),(4,0x611211111011,0x401fdc86e4d801e17b402fcd8015e3db2140d80b128752a180b3a6000925a69180236bd06c430015c9bf1b6111b5752),(4,0x621221121021,0x1b689239b1831c0c8cdc0006e4d0988601bdfb6c9007a3fa1513030037d4a08d92),(4,0x661261161061,0x11b70184d90db05601f0d800d474a460ee0085dac08cdb1f5796a1260882680e6c04758be88100a),(4,0x602202102002,0xd803971f06d8253e05e8980a39a315b72860c16424806f434400142e1e0c430002027e8e),(4,0x612212112012,0x36c871c98000bf5a19825e5d1ea236d021800e357ea1936302a6a198006183c202721831b000f0000ce3c2f4daa),(4,0x622222122022,0x230094bf7c30dd26db957a96103648906c89ecf3a308dd3202144c001863b4c0cd8c6096),(4,0x662262162062,0x8037fc6c08c011c1e425f846df6c44363beb0e848c02c8e00098f6099841453c6c2a6db440035d5fca),(4,0x606206106006,0x19383e65800fef3f456590f0c93024ec0042dcdfb10d808ddc86ac429ee001fe7c8024093b460fc802909ec6a),(4,0x616216116016,0xa0b2065713400386fcccd80284f68b6c1247e73b2c8fe00bc6d60730a07c001ed7d212030037960002ad6c62db01678e00025c76a),(4,0x626226126026,0x1b1c1e19d292cb780470741661676e00355b47288e00b93ec1305cbe000812f14db7ea62c5bf0006fdf2166dbf6),(4,0x666266166066,0x10dba48305737b000aaf480920088af44275cc8002aa742a4db93669181253c819b6dfa)]),(3575944,[(4,0x500200100000,0x214dcf90554010c5f62126dd30001c278260126b18116c01369d08a6039bfe4226ed01a),(4,0x510210110010,0x14c3d00158d77e08c006817922313fe2b90e44369544c74a6c4259f88fd86c1bbb05ec4db0a7b2da29a0bd67e0012d9742),(4,0x520220120020,0x100510d3c639f03aa45ec19446fb02b8cdb06838a7444991b6d1c436a46af5085b00058cfa2),(4,0x550250150050,0x3619b4780006dfe4d806a9fbe66c9061ae1c0074dd1ebf334ba6009b6321e9929cf001207206986edf6daa200833dbf6),(4,0x501201101001,0x1ab2d18298001ed7c33093b48186a982b56e833114d3d1884f5f60001353e48dadfae71a32),(4,0x511211111011,0x180997ebc822172e6ed4acb9d1577009bdc000fef5064d00271ef7ab206816c74220944b800c8390dd10c00a2607ea),(4,0x521221121021,0x2d6c110f61a2080001737d194328083fda1a6c0047af33600677afa49c332000346bdb8641b06b43e866),(4,0x551251151051,0x6d8008a05f72416dee9b8dc9800096be00c0011beb3094d8220bb085b508c180439fb068508e),(4,0x502202102002,0x2000a8d7b05655fec0091af4a10ff804746c22e8153b87cc1d11eb081bf6db07975af6a8503d0580043cb0d149f5e6003f47f2),(4,0x512212112012,0x641f6f6c4e16f89e7488dd36c01a069f834c05924fba361b167edcbcd80455b00b45039273a),(4,0x522222122022,0x1c4fa80880bcd0936c0716e74c621b62d3dd8002183b5c3e6390d1a03c03cc1960fe800a04fda20199e2f7e990164d035036),(4,0x552252152052,0x3601d0f507c21fd4000193bd59b20940ba17db60a6f0db1f80bbb08d364a040b21e9b005cdf4f6),(4,0x505205105005,0xdb0001cdffa8600c4cfee5263d81ba7d2b601235ffd7d9ae2b0047d5e89360ec48e5710c0b6cc864401fd873a),(4,0x515215115015,0x1b01619f0000d77443712c8263a321d87081828c00253efd4d19d527b40d560b9bf40bf187046dba),(4,0x525225125025,0x6db0009997b15007a0c3f1bcc6b76e76402a91bad2378680f3a6ec133a02db07c000461e274d9a),(4,0x555255155055,0xc040fc6b6db227fd18001313f77a6033d383e54c008e9ea3797c00e5dc803301ceba0d8122a8df06)]),(3678344,[(4,0x600200100000,0x126fd008c86e921fb1ea020cef360255cf999b618f91d79102068980b6df6e902a23001f86b01a),(4,0x610210110010,0x3630c3da1b607cdbd0aa6d8349f2b4436c2869db109b76237c9424187799f614b0600018bf82),(4,0x620220120020,0x2001716f01860010e7ec998ab71de50e930d81a4059fdba36004b47fd44368b6daa),(4,0x660260160060,0x629896001d39a4ac181c278005abca0364b3b218000947dd6db6d1e6dbe14066b1c003ede742007667b7e240dc2),(4,0x601201101001,0x268c46dbb30dffec0791ab50011b7c8d28e4000296fc4d185525d08f920020fe6049b04913e1022),(4,0x611211111011,0x360011333fcf6e801c3a47334c002d3f753009ced09058fe409b927fa3011a68df3c60d1d6ae0024f2cc18a007d7b00042fe826),(4,0x621221121021,0x46c9c8c13e858fe5e80e736000fb5ac1a660d10d876197501368352f2bd06fc30606da622b2a2ec12),(4,0x661261161061,0xc873003fdc246db6e5200441af93cdb3341846583f50800b75eb788298ae6d4c62a3e64e),(4,0x602202102002,0x210339cb0003abe15b0030fc000c23dbb11b2586c936dc886016e7d791c4cda82a4b8d00001d5fc2),(4,0x612212112012,0x4c00008abcd6306c5f362ee5e000fa7907a614e38026cf464485579b8002225d81646f19815db00110f1a50603fbf8000fc65032),(4,0x622222122022,0x1010b3981908cd238fc02a0e33d8c1657800f62fed305f2cf2046d8771d1a81a61280e92173a0073717e2),(4,0x662262162062,0x6d89815077dab2c0f8020fe86b6082cfb109a6e6c46abdd69b62b36fcd0db2c16fc6501a),(4,0x606206106006,0x51ee6db3b6cd301df34606db600479bfca6d8bb601ce3a536058f742c2e3e65012),(4,0x616216116016,0x100147b000106721aa01329d1920037f73adb000d5cf049bb58221f728c1819d0f000071fe8730702d7a7a),(4,0x626226126026,0x14183b06ce4d617d1130557ed0c181aec1a602a2fd10db001273eed3002b2f60792c868e),(4,0x666266166066,0x31d18d1b1400f00e855286a9906500013053cdcd8009aef2481361b043a8d4000617ec536dda)]),(3719304,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g11ok : ∀ e ∈ c10g11, c10valid e = true := c10good c10g11
abbrev c10g12 : List ExplicitEntry := [(3817608,[]),(3588232,[]),(3703432,[(4,0x600200100000,0x6d8011753cd00599ef1236d80a1f168a28405187b9d9879c7d429201226e8f4989b0c0abe11a59b02eb2fb26),(4,0x610210110010,0x374f30002129f2740c03e6a8822a846bf387a1e24c02174fb3260023d2fa336d402fec0002f1bf8bb6db2),(4,0x620220120020,0x60353d67a2d856b25d8234dbf730c036d7db5735f7e000de7bdd9b62cc05a5e9840263ba22),(4,0x660260160060,0x1d36e860a35c600bd3753120517a79d30194e68c1a41b6c101d496000565840c90017f43c558000fb7d82),(4,0x601201101001,0x43000e6fd9886c1338e801877fdb8579f6c51d3e400aca7f7c9a0084c5f000054cfd79817cebb443fec00453cf86),(4,0x611211111011,0x36c00ae5cf41009eac004f7d0d353f9ec2118d471da4a987d3e25c099877cdb631167be836d80014a792),(4,0x621221121021,0x65064c00dcf788c0310bd8b986db88d8a6db630e8de6f5e6db16e2c6863c81a),(4,0x661261161061,0x86040851fa08c6a139000056cf14200139d3c961c1af45c20165f118027f7430300517d87bc9d90005c9f8a),(4,0x602202102002,0x621db466f36ed9b9b540028ac8638813a0b50c0101f634db004b1ee536dc28446),(4,0x612212112012,0x1a058718489b001f77a3536dc380980ba05abc0002b83f1a6d8000a5bfd5b60008e51fef8a06c0009f9f7cb600ebaa79a),(4,0x622222122022,0x230029297d4436d92427cd90c42e68cdb6360004d27ea25fb8000b27d91000175782),(4,0x662262162062,0x36d92c479b689b10e50f90918363e7e566c1b1ce4eb009b6db24b4bc862d80f667a832),(4,0x606206106006,0x28600304df90400a0b47c9a86f0db3660005803f8141b00843399cc350e0019913d4a0db26),(4,0x616216116016,0x118c20006cc7821d460207e84444600ee49d89813b2f7c16c00446fedcdb6130161ba5e),(4,0x626226126026,0x136000b5efc3001013c000b29cae6c7203b94021008499dc01a027c18418a29700080fefd36c21e679d91025c81b0c9e),(4,0x666266166066,0x10360076ef7b9b0003f1f69b8428a1740180935dc00982a4bc000cd5f766c0917768ca636b123e33183a)]),(3572360,[(4,0x500200100000,0x36dabf6c0016cfbb446d81b01577b066cc7c0da3a2850968e8ea53602329afd20080cf42),(4,0x510210110010,0xe0df9b00395e00017ce8a9b6ee3068860001393be8cff7805f99d8670abd8402db002a61fe0e),(4,0x520220120020,0x9b3461bc4c0849f7a10020acd0536d882cf60011df6846c01293494c09509b0a616a3005f380009ab416),(4,0x550250150050,0x167f0015f93fa66c54d811438f098053af72f90002def824181a1674022300011578886dca),(4,0x501201101001,0x100407ed19b47ac1b7a7428070d39f2981d01f127c25030168c1bca064c0cc0f98ac1163edb2),(4,0x511211111011,0x6cccbdc00a73f50c76d96bd13d8260f0bc871b6c084153f0481667c00224ea4dba6a1cd0ad815b6dba),(4,0x521221121021,0x180da7dba08302708eed0532000015cbe98989edd26281be0013d7daac02e4fc805175643604092c3800648cc05e),(4,0x551251151051,0x98021ddfda42fb0058fb0c9b00c091d0ac836e58e71900113fda87fbc80fc2a3454d8005b3fc6c015dbe4016),(4,0x502202102002,0x4fbc80001c3be87cad189277860802843059777ed360d7fe666d81dabee946c0008ffc59366f48000ee07d2),(4,0x512212112012,0xcf320002b8de8162ba016e8b688cc332fdea07e0ef3326001e77b226c012a684986d95ff901c66d9a),(4,0x522222122022,0x6d8173b5f90d5b08dc30e95b029bec12c0ae2d405157680033cff363709e43d4432369cc356daa),(4,0x552252152052,0x120d8fe4bf7e610e01b205d029b00517ef921825ce60007066c0293606c15ac3ee110454436073fd1eb6),(4,0x505205105005,0x26e56db65430676e43636000a37fb87ca1b7a3d43993e6c27c86e14e8ae0184d8000577a22),(4,0x515215115015,0x62f7f218000481fec500168b7daa6a0ad1cbf2881fdb64a28030049cdbb60c3c65800b2b497c8016d27f664dba),(4,0x525225125025,0x26c5a6d8308626d8067c0fb14c27dbc007b40f9b02497801b19fe3c45cb003ede686d801b497b2),(4,0x555255155055,0x1a7bf3001d6f40286ed300829a33710c1f1a1680c436da82061001cbc930825f50800127afe8cc351fe)]),(3674760,[(4,0x600200100000,0x10b030f29461ca30d8bc83a4b8025f7b14230440000bf67c9a8819478ec7bf88709a247dcef84066c1843a12),(4,0x610210110010,0xc1831ba11d81d5d728116c09a1bedca102dcc9fd099976134818c8dd3cd80c101d86d472),(4,0x620220120020,0x6a1d360d8198b46439bd002394bdca0086be0012c7202e6c000299fb321f6f0009abfb78c00061fec9b56),(4,0x660260160060,0x1436d08a1e8d9bf91b6c1900027ef24600230f376d800ff7b57c91ef30836dea),(4,0x601201101001,0x202933b0353409ee11cc2590436e4600f07e43709006b3ea044cc575f000247741a63662f0001d41f89400ed3fdb2),(4,0x611211111011,0xc84c39e1b40c4a0c000a13a87b340d1db00d4b9bdcbf1180028e7a2dbd4807b3d1136000b1bf4e),(4,0x621221121021,0x80213f78a613ff1e74db3261a8cdd0d36dbf36e936000263ffa86cfd02be67e),(4,0x661261161061,0x6c1d23865019b609a41b9b00369cff4cc6e3896e3b94a7081530c9bb20b941622a),(4,0x602202102002,0x6db132b85c00bb9d0c5220f013eda1101271d6c800d562f8304fbf003635f6a010278001159e6615cb218a),(4,0x612212112012,0x18052fb04931de472f4a2409eec2c20511e4e874830be0000f17d0d80574de8264d90609a6e6e4ec2a),(4,0x622222122022,0x90a08bb6dcdc810bfb902440ed29bed0c3000f15fa6a1b521409cda33ba38d6d0168eeda1a),(4,0x662262162062,0x8d800653e648257840e566c01df57b7457e8f4530815e01205bd06c01a09f64a600089fe66238380221ba832),(4,0x606206106006,0x6c27575d022280afbbf21ecdbb5344db017c91df0b2453e00311e40d36da2d8090f7bd6),(4,0x616216116016,0xa1f725e8c50db70e6cc0120d83495b3813dced1c1a1b000bcdfb650200c1b0224bed8a),(4,0x626226126026,0x3610875d1d503c70e39d88c00c1df20c1b34c224f002dbe103ac3761c85246c07b8f214b22f5b0007c3a22),(4,0x666266166066,0x1733807acc000e1360591a61b980252e9d094012715d8190072fd9418cc5489c005ecf29e858bec314db684b048e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g12ok : ∀ e ∈ c10g12, c10valid e = true := c10good c10g12
abbrev c10g13 : List ExplicitEntry := [(3744392,[(4,0x600200100000,0x1802e83da180b8ddaf302416a064d824140f1980041a7926007d53eae9f2),(4,0x610210110010,0x4db1b117101f628accf800bddf4402a87f4f420090b760c8dfa2000fefdc1b6002ab3fb6),(4,0x620220120020,0x36db86041455968c95000a2bb1118e1df6b04260509e00096bf498603d08c0003b6ef63853e00307dd0e),(4,0x660260160060,0x6c0ee4fd004d8238d1686cc57a1f62205ad5c00a37ba7a6db60b20a6004ae7b611a006f3a1a),(4,0x601201101001,0x186d4db0038dabc948360c8c00d4b7ca9ba58050876a2d43edb911b6ede),(4,0x611211111011,0x595ec00056cf136d83c6ae8fb4c388f8016374428406d0918410e40070e8f773205476000234d846d189d940860d9b7376),(4,0x621221121021,0x304abf8001837c3983600260bef528006e4cc1cc24ee609b002ad60004ecd866db0045841e89b64c72f238d93b070003a3fba),(4,0x661261161061,0x860f720f84d81d0f16c5a986012372cdb60700b5ed41dd04087200003637b906a1a326),(4,0x602202102002,0x286db0000fef99a0db68e729b0008ffd1c830003fffd96d800a0aaf476db07cd80068267eb988f36ce),(4,0x612212112012,0x50d800427ecd30005c4be914171005909e666db6f0c3005a00de2fa00878f6f9201960bdb2),(4,0x622222122022,0x51afd030022ee75b6288d3460dceafa231816830c00a12fd09b606c0d38b0003bcd0df509aa6dda),(4,0x662262162062,0x43184980d2e3000154680cdb6c4800e7af82353bc008895f4580eefd4f1d90e621dce8da2),(4,0x606206106006,0xdb66537cbe92a219b6713e401118c4f87d0621cb36dbc58309b001907a0d3069de005a377a2d8369ff752),(4,0x616216116016,0x1802f0eb02103d9f216c860d460bc10c0004ecd1131b5fea0834d7a0013738f82188e80000b67fc275e62e),(4,0x626226126026,0x65e0ec008e1e823600e695e49b00079e3dcd90d35516dd00d43682836e886c3af678000a57b12f36dda),(4,0x666266166066,0x2000ceb8000393f27ea00228b982403d79ef110044a1d0d436c50016a06fc99823df40000474fa26fde)]),(3842696,[]),(3687048,[]),(3671176,[(4,0x600200100000,0x36c1455f00048a7471b60ca045541bf73675470c86c8db689a1682c8d82),(4,0x610210110010,0x23105324fb514c7008698602b36dd007d7d7cde21b72400e43066db88c0022b78a),(4,0x620220120020,0x188e2c018ae9a61ff8c00e5bd118defa01dc9f000317d100968271031b10d28a4c61edb460819013de2749b2812),(4,0x660260160060,0xc1b0001127ea6c0e407b04db6c470042538402f60c8fa00002d5f9736026736c19810467f66b098176126ae5cc00eadf3a),(4,0x601201101001,0x1b2335b66a04b274766836ed3600222f35b6267a49d8669b6e89fb883f17a1a72),(4,0x611211111011,0x1b1e521a3136d929975877202905394d3d40967be04c0523660e8493b00cb333da2),(4,0x621221121021,0x36c1342bdb0a4c004e4fbe78b1fd02a242d8330a355edc26c5a797000266e83235897e1d311b4ec6103f6db00051a1f0e),(4,0x661261161061,0x136de1b0237f7a1b2807eadc67020e0db823140645d801affdc6500331f7e60a736e9a0008d17c2),(4,0x602202102002,0x6db766424ca0e604fd90ed309a1c009f5a341101069ef8e9ea80f6030008d3b074305872),(4,0x612212112012,0x36d9232768db879886a6db66a016470005a7c8028c00fcf3ed3583ddd1f2),(4,0x622222122022,0x4016c9e3ecdb002043d1483c2b643ea1101f521d8c54360331ffe84db02a28eb416182326db36),(4,0x662262162062,0x6c103a6dcb3612af26a046c0326ca025480db00021e7d0c3d6e8f936c04cfed4c0c029cf76),(4,0x606206106006,0x3126170008bb88db64d36c5940c936c86347147b802c1c6afdbc45002fce72946bc001443c1e),(4,0x616216116016,0x2c56436201fed60f498a0045dce9b6c4430074fd1ea8000893e52023acb446),(4,0x626226126026,0x118f4b6b940448000a5bf74d80aa4e72366f98d984040594eb8d00436c007c9e0e9a80a23211a02c03ce3d8a),(4,0x666266166066,0x80032e7d942c02f483f4a30c7d616001d75e8136db44436c6d96aea7b50366d80011a7d918031d750d6)]),(3740808,[(4,0x600200100000,0x36d8011a8ff15b0174701f47cdb05873d3bd62a2321b94c1487e00240bb106c1e096000871d891823b398f0596e2bc0008b87f2),(4,0x610210110010,0x90ed1bd30db8501f4f3d0b11807d3b83f4db6c8da05bbd418332320655c001a8f78a),(4,0x620220120020,0x21b6d8190d26cc4315d753d0c8d8005483f33600b660f34d123b97956db4148ff6a),(4,0x660260160060,0xca7c7c005135c0f6db16460676fd64dea332e002697f16c7dbecc1db101d4db42381046ef52),(4,0x601201101001,0x286db02603835df924637d9cce1141b77154990de3500001faf8be40403f982a4b1ed8a),(4,0x611211111011,0x6d892cb3cc6da51a47681b44db630aeb4f4748017d1fba4db7325bcdb649b0013afb06),(4,0x621221121021,0x360032e791b6000ef3c19b000e27d821801a70fd4e049f63694e4315d3bc88007f2334c0cea16c4d22de0001d87fa),(4,0x661261161061,0x400ef9a626ec00d73e2ca044e80721c7a4086dba6d81e4ee35404686c005573d9f14180016cf917d6b3076),(4,0x602202102002,0xc305a230c0005fbd12b0494fb669360d411fa007ebe81cb901cc37b836283926d92d8001ab1eee),(4,0x612212112012,0x6c3d0178f6150908b8007c6f5bcd8184e6000491c200360491e00179760d364b179a7a86dea201409f0005e1d4242005f1e9fc2),(4,0x622222122022,0x6d86d46d41a8b6fcdb54db6c6cb8121d05300d37768305dde43342302a90bca6db16),(4,0x662262162062,0x324e84d3a6281bd36f19b6002b54f808cb1608e100b36d8074f773ac01d5f472),(4,0x606206106006,0x6c8f663001767da02c71f5c4f36046e5ef0c049a42f92140ccc0524f7a9b00197ff90800977ed9be),(4,0x616216116016,0xd80433f9e04a0d3002773ec0400191fe22877006d9cc0800bf7dab3a06c66180011a7a13da3ac5a72),(4,0x626226126026,0xd80fafa3f81db7208ca1b7e6c05b3fb27241800250fb1328565bd14e6d032e62f48483012c2fd032),(4,0x666266166066,0x4025278002cdb4036f9200957d0cdb6885000503a10d81ccd11801029efc1b0005e37f67e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g13ok : ∀ e ∈ c10g13, c10valid e = true := c10good c10g13
abbrev c10g14 : List ExplicitEntry := [(3839112,[]),(3712136,[(4,0x600200100000,0x6d81f7cbe9885d5fc00236e82f9437360125b6c3a6e81b936882b9d5f95ce62fe59f462941b06),(4,0x610210110010,0x30db6e1b6e8960026ad8a4c0ac9746481ef6d5f0a06d4305007a304e8a4db2409cf4b258e78102cf6c1a),(4,0x620220120020,0x4db00740cfb36c00087fe96d8031819e04076b5a1261a3402d86a6c064d7fd930d15e008f8e80a52bc018eba812),(4,0x660260160060,0x9b0004b1e01836acd343613ea0b2801a1b56e6a46c002e4ff1cdb600404fc4a007705df82),(4,0x601201101001,0x300bab6c001145a810080cdf1f16e834306d9181b4f526c2204274a400853d00843000577f6f348493a822),(4,0x611211111011,0x1e7f99700224b69878ea56e689b60eff6f410c00208f6a4a3d0db60b60802ed119b62a3c4ae43e506e8c8a005bcae),(4,0x621221121021,0x185fecea0a10c3276bad36059a7b1100016afa3230029bec0a210b20002963f5a8280002f3fe200e84e5032),(4,0x661261161061,0xc2590fcc3003e4d2dc98f8493000109729b6d9b36f200c2f2e700ec3e01e17a84a401ba4f21b07da8dc20e6),(4,0x602202102002,0xdeaf3560bdded8a60da23800da3d83126d9a500443f8005e53916c0724bdb149852004d2065bec0085f7aa),(4,0x612212112012,0x30d85f13bd8b5180105efba6c3e65a3d3c7eb465014d80928b00012aba0d806cfdec523001758f7c6dba),(4,0x622222122022,0x607fbc004ec7f81316b1ddd2136d5b50eed00c36dfa6c01247daac02bf9cceb0100eca0c26db2),(4,0x662262162062,0x1b7691b66cb00008faf45b1aea7680908cd61bd4db706066a61002),(4,0x606206106006,0x280265bb808db6f13f5cd89430ec07d35cd9ee04c0013efa88879b04d80e17fbf2c0411790c0013f7432),(4,0x616216116016,0x6c8b3bf000414779b68cd8355b0018b79d1213d33cc2034db68133e8d82db335ce74b6d8a),(4,0x626226126026,0x8c20477e94d0c5a41b000167f99860656ce47096398001a87e1b587a30617e1136296d82864e86),(4,0x666266166066,0xdb6000f03f07609355d28a06c86691805c6a1b3446004a5fb68217f3a483336c8f9cf0fa1e)]),(3581064,[(4,0x500200100000,0x11918524b80053ad050402250c00d3de60a0228b61db14001b41ee5646c93010b7413200801c00175742),(4,0x510210110010,0x4047fa426dba18363199a3a0908b97b6e9941b72b0a9bf000bc43e91280f6c10943bd1e467a66e001746c1a),(4,0x520220120020,0x33093600271744486db330e0f30014b1b182182913f61da613c8fdb7a80220fd8f306488c20111b26),(4,0x550250150050,0x36f0201dec1024805cc9800109743221858d3adb0064264836010d9b36ca05c15cc116c003709f92),(4,0x501201101001,0xdb6e1cd9fd8e08d092830405d8005e7f411808bfcc5104a04745891fe00953468e3b59b0d445da02),(4,0x511211111011,0x62204c0070ed31d6cf362cc1d1600bf7604d861f1fa907f7c07de2d877983590e9cc13bfc005aed215842),(4,0x521221121021,0x222b479de85bb69055404577ac08a10b01c4e000a1798b30da4b0010e7ce6d98367dc4f30369cc00c239370004cdec42),(4,0x551251151051,0x1bd790003011f40dbf4014987f562aae0224e606c008c1fb4db7e30c00c8aed5460e4b200002ccf86cb5cb007b77a1e),(4,0x502202102002,0x1b600006d9e8b2b443f00010b3cdc8dcacfc37800905a83260f7feecd8323edd3930c00509f2b6235283a12),(4,0x512212112012,0x3b9e800138cdf06d89246ba225030e6074e190dd30d800517e8218005f87ea10b7007ac1cc24c09c499a072),(4,0x522222122022,0x183b5fed4db6bf37a01879dedc08c1b7177b12936d918ab96c003f6b44536c520027de82e),(4,0x552252152052,0x11b006d1d7d3da19ac930003573a936db05b6807339ee0e9323ba0c006e45ee9b6dda964e86),(4,0x505205105005,0x136c8d8eef4e0006119400a8348d6002a8e7c9005cafd9313fb20007773f04140111b62202f77b6d8a),(4,0x515215115015,0x6d8001482f12304b9b0007b5a13a503ee590d1d9b1c1d6742a901bbf8033fb470506c00869eccd8342cc001f6f31b203e),(4,0x525225125025,0x36c0048d7d160a40fedfa1eb3506c26ef80475ec03360c02cf7c0d911c87adf3a40083bfb536003423df2),(4,0x555255155055,0x431ff03b42207f478cdb76d701a604b6d80024f34430461300663ea4d4316497e01ce350c6)]),(3753096,[]),(3851400,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g14ok : ∀ e ∈ c10g14, c10valid e = true := c10good c10g14
abbrev c10g15 : List ExplicitEntry := [(3737224,[]),(3835528,[]),(3708552,[]),(3577480,[]),(3679880,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g15ok : ∀ e ∈ c10g15, c10valid e = true := c10good c10g15
abbrev c10g16 : List ExplicitEntry := [(3778184,[]),(3749512,[]),(3847816,[]),(3720840,[]),(3819144,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g16ok : ∀ e ∈ c10g16, c10valid e = true := c10good c10g16
abbrev c10g17 : List ExplicitEntry := [(3589768,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g17ok : ∀ e ∈ c10g17, c10valid e = true := c10good c10g17
set_option maxRecDepth 50000 in
def c10rows : List ExplicitEntry := ((((c10g0 ++ c10g1) ++ (c10g2 ++ c10g3)) ++ ((c10g4 ++ c10g5) ++ (c10g6 ++ (c10g7 ++ c10g8)))) ++ (((c10g9 ++ c10g10) ++ (c10g11 ++ c10g12)) ++ ((c10g13 ++ c10g14) ++ (c10g15 ++ (c10g16 ++ c10g17)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 19)
    (selected : c10mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2)
    (hrange : 4542200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=9) (cut:=7) (depth:=3)
    (prefMode:=c10pref) (by decide) c10rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c10g0ok c10g1ok) (goodAppend c10g2ok c10g3ok)) (goodAppend (goodAppend c10g4ok c10g5ok) (goodAppend c10g6ok (goodAppend c10g7ok c10g8ok)))) (goodAppend (goodAppend (goodAppend c10g9ok c10g10ok) (goodAppend c10g11ok c10g12ok)) (goodAppend (goodAppend c10g13ok c10g14ok) (goodAppend c10g15ok (goodAppend c10g16ok c10g17ok))))) hp hl selected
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
      have hb₁ : 4542200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4542200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4542200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4542200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4542200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4542200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4542200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4542200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4542200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 2 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4542200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H2_R1_H3_R1.H4 := CryptPrime.PacketNew.excluded
