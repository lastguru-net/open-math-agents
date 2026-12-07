import OMAReductions.R_oeis_a376118_R1_H2_R1_H3_R1_H2_R1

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
def c1pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ ((Nat.ofDigits 10 t) < 1510210))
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
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 1510210) : p ∈ ([] : List Nat) := by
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
def c2pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ ((Nat.ofDigits 10 t) < 1510210))
def c2valid := explicitValid trial [] c2mode 2 0
theorem c2good (xs : List ExplicitEntry) (h : xs.all c2valid = true := by
  simp only [List.all_cons,List.all_nil,c2valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c2valid e = true := List.all_eq_true.mp h
abbrev c2g0 : List ExplicitEntry := [(72,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c2g0ok : ∀ e ∈ c2g0, c2valid e = true := c2good c2g0
set_option maxRecDepth 50000 in
def c2rows : List ExplicitEntry := c2g0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c2cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 3)
    (selected : c2mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 1510210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=1) (cut:=2) (depth:=0)
    (prefMode:=c2pref) (by decide) c2rows (by decide +kernel) c2g0ok hp hl selected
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
def c3pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ ((Nat.ofDigits 10 t) < 1510210))
def c3valid := explicitValid trial [] c3mode 3 0
theorem c3good (xs : List ExplicitEntry) (h : xs.all c3valid = true := by
  simp only [List.all_cons,List.all_nil,c3valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c3valid e = true := List.all_eq_true.mp h
abbrev c3g0 : List ExplicitEntry := [(520,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c3g0ok : ∀ e ∈ c3g0, c3valid e = true := c3good c3g0
set_option maxRecDepth 50000 in
def c3rows : List ExplicitEntry := c3g0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c3cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 5)
    (selected : c3mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 1510210) : p ∈ ([] : List Nat) := by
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
def c4pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ ((Nat.ofDigits 10 t) < 1510210))
def c4valid := explicitValid trial [] c4mode 4 0
theorem c4good (xs : List ExplicitEntry) (h : xs.all c4valid = true := by
  simp only [List.all_cons,List.all_nil,c4valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c4valid e = true := List.all_eq_true.mp h
abbrev c4g0 : List ExplicitEntry := [(5248,[]),(4104,[]),(5640,[]),(4744,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c4g0ok : ∀ e ∈ c4g0, c4valid e = true := c4good c4g0
set_option maxRecDepth 50000 in
def c4rows : List ExplicitEntry := c4g0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c4cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 7)
    (selected : c4mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 1510210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=3) (cut:=4) (depth:=0)
    (prefMode:=c4pref) (by decide) c4rows (by decide +kernel) c4g0ok hp hl selected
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
def c5pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ ((Nat.ofDigits 10 t) < 1510210))
def c5valid := explicitValid trial [] c5mode 5 0
theorem c5good (xs : List ExplicitEntry) (h : xs.all c5valid = true := by
  simp only [List.all_cons,List.all_nil,c5valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c5valid e = true := List.all_eq_true.mp h
abbrev c5g0 : List ExplicitEntry := [(49152,[]),(50688,[]),(41088,[]),(33920,[]),(42624,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g0ok : ∀ e ∈ c5g0, c5valid e = true := c5good c5g0
abbrev c5g1 : List ExplicitEntry := [(32776,[]),(34312,[]),(46600,[]),(37448,[]),(49736,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g1ok : ∀ e ∈ c5g1, c5valid e = true := c5good c5g1
abbrev c5g2 : List ExplicitEntry := [(37000,[]),(49288,[]),(33416,[]),(42120,[]),(38536,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g2ok : ∀ e ∈ c5g2, c5valid e = true := c5good c5g2
abbrev c5g3 : List ExplicitEntry := [(50824,[(1,0x0,0xd9982)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g3ok : ∀ e ∈ c5g3, c5valid e = true := c5good c5g3
set_option maxRecDepth 50000 in
def c5rows : List ExplicitEntry := ((c5g0 ++ c5g1) ++ (c5g2 ++ c5g3))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 9)
    (selected : c5mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 1510210) : p ∈ ([] : List Nat) := by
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
def c6pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ ((Nat.ofDigits 10 t) < 1510210))
def c6valid := explicitValid trial [] c6mode 6 0
theorem c6good (xs : List ExplicitEntry) (h : xs.all c6valid = true := by
  simp only [List.all_cons,List.all_nil,c6valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c6valid e = true := List.all_eq_true.mp h
abbrev c6g0 : List ExplicitEntry := [(278528,[]),(280064,[]),(378368,[]),(327808,[]),(426112,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g0ok : ∀ e ∈ c6g0, c6valid e = true := c6good c6g0
abbrev c6g1 : List ExplicitEntry := [(270464,[]),(409728,[]),(263296,[]),(345216,[]),(443520,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g1ok : ∀ e ∈ c6g1, c6valid e = true := c6good c6g1
abbrev c6g2 : List ExplicitEntry := [(329344,[]),(427648,[]),(272000,[]),(370304,[]),(341632,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g2ok : ∀ e ∈ c6g2, c6valid e = true := c6good c6g2
abbrev c6g3 : List ExplicitEntry := [(439936,[]),(411264,[]),(262152,[]),(430088,[]),(442376,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g3ok : ∀ e ∈ c6g3, c6valid e = true := c6good c6g3
abbrev c6g4 : List ExplicitEntry := [(426504,[]),(299528,[]),(311816,[]),(410120,[]),(263688,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g4ok : ∀ e ∈ c6g4, c6valid e = true := c6good c6g4
abbrev c6g5 : List ExplicitEntry := [(361992,[]),(431624,[]),(275976,[]),(374280,[]),(443912,[(1,0x0,0x1d47b1226)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g5ok : ∀ e ∈ c6g5, c6valid e = true := c6good c6g5
abbrev c6g6 : List ExplicitEntry := [(426056,[]),(299080,[]),(311368,[]),(409672,[]),(295496,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g6ok : ∀ e ∈ c6g6, c6valid e = true := c6good c6g6
abbrev c6g7 : List ExplicitEntry := [(266824,[]),(279112,[]),(427592,[]),(300616,[]),(439880,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g7ok : ∀ e ∈ c6g7, c6valid e = true := c6good c6g7
abbrev c6g8 : List ExplicitEntry := [(312904,[]),(411208,[]),(295048,[]),(266376,[]),(336008,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g8ok : ∀ e ∈ c6g8, c6valid e = true := c6good c6g8
abbrev c6g9 : List ExplicitEntry := [(434312,[]),(278664,[]),(262792,[]),(332424,[]),(430728,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g9ok : ∀ e ∈ c6g9, c6valid e = true := c6good c6g9
abbrev c6g10 : List ExplicitEntry := [(303752,[]),(344712,[]),(443016,[(1,0x0,0x10da0dba)]),(328840,[]),(427144,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g10ok : ∀ e ∈ c6g10, c6valid e = true := c6good c6g10
abbrev c6g11 : List ExplicitEntry := [(300168,[]),(271496,[]),(312456,[]),(410760,[]),(296584,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g11ok : ∀ e ∈ c6g11, c6valid e = true := c6good c6g11
abbrev c6g12 : List ExplicitEntry := [(267912,[]),(366216,[]),(337544,[]),(435848,[(1,0x0,0x101adaa)]),(308872,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g12ok : ∀ e ∈ c6g12, c6valid e = true := c6good c6g12
abbrev c6g13 : List ExplicitEntry := [(280200,[(1,0x0,0x11e8c22)]),(378504,[(1,0x0,0x3762822)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g13ok : ∀ e ∈ c6g13, c6valid e = true := c6good c6g13
set_option maxRecDepth 50000 in
def c6rows : List ExplicitEntry := (((c6g0 ++ (c6g1 ++ c6g2)) ++ ((c6g3 ++ c6g4) ++ (c6g5 ++ c6g6))) ++ ((c6g7 ++ (c6g8 ++ c6g9)) ++ ((c6g10 ++ c6g11) ++ (c6g12 ++ c6g13))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 11)
    (selected : c6mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 1510210) : p ∈ ([] : List Nat) := by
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
def c7pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ ((Nat.ofDigits 10 t) < 1510210))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(2113536,[]),(2115072,[]),(2213376,[]),(2162816,[]),(2261120,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(2105472,[]),(2244736,[]),(2098304,[]),(2180224,[]),(2278528,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(2164352,[]),(2262656,[]),(2107008,[]),(2205312,[]),(2176640,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(2274944,[]),(2246272,[]),(2097160,[]),(2523144,[]),(2396168,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(2265096,[]),(2408456,[]),(2506760,[]),(2277384,[]),(2392584,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(2261512,[]),(2363912,[]),(2134536,[]),(2376200,[]),(2146824,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(2245128,[]),(2098696,[]),(2197000,[]),(2524680,[]),(2397704,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(2266632,[]),(2110984,[]),(2209288,[]),(2409992,[]),(2508296,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(2278920,[(1,0x0,0xdfaa182)]),(2392136,[]),(2261064,[]),(2363464,[]),(2134088,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List ExplicitEntry := [(2375752,[]),(2146376,[]),(2244680,[]),(2359880,[]),(2130504,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
abbrev c7g10 : List ExplicitEntry := [(2101832,[]),(2114120,[]),(2393672,[]),(2262600,[]),(2365000,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g10ok : ∀ e ∈ c7g10, c7valid e = true := c7good c7g10
abbrev c7g11 : List ExplicitEntry := [(2135624,[]),(2463304,[]),(2405960,[]),(2274888,[]),(2377288,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g11ok : ∀ e ∈ c7g11, c7valid e = true := c7good c7g11
abbrev c7g12 : List ExplicitEntry := [(2147912,[]),(2475592,[]),(2246216,[]),(2359432,[]),(2130056,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g12ok : ∀ e ∈ c7g12, c7valid e = true := c7good c7g12
abbrev c7g13 : List ExplicitEntry := [(2101384,[]),(2429064,[]),(2400392,[]),(2171016,[]),(2269320,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g13ok : ∀ e ∈ c7g13, c7valid e = true := c7good c7g13
abbrev c7g14 : List ExplicitEntry := [(2113672,[]),(2441352,[]),(2097800,[]),(2425480,[]),(2523784,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g14ok : ∀ e ∈ c7g14, c7valid e = true := c7good c7g14
abbrev c7g15 : List ExplicitEntry := [(2396808,[]),(2167432,[]),(2265736,[]),(2368136,[]),(2138760,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g15ok : ∀ e ∈ c7g15, c7valid e = true := c7good c7g15
abbrev c7g16 : List ExplicitEntry := [(2409096,[]),(2179720,[]),(2507400,[]),(2278024,[(1,0x0,0x6de1192)]),(2393224,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g16ok : ∀ e ∈ c7g16, c7valid e = true := c7good c7g16
abbrev c7g17 : List ExplicitEntry := [(2163848,[]),(2262152,[]),(2364552,[]),(2135176,[]),(2106504,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g17ok : ∀ e ∈ c7g17, c7valid e = true := c7good c7g17
abbrev c7g18 : List ExplicitEntry := [(2434184,[]),(2376840,[]),(2147464,[]),(2245768,[]),(2360968,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g18ok : ∀ e ∈ c7g18, c7valid e = true := c7good c7g18
abbrev c7g19 : List ExplicitEntry := [(2131592,[]),(2459272,[]),(2102920,[]),(2430600,[]),(2201224,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g19ok : ∀ e ∈ c7g19, c7valid e = true := c7good c7g19
abbrev c7g20 : List ExplicitEntry := [(2401928,[]),(2172552,[]),(2270856,[(1,0x0,0xc31302042)]),(2373256,[]),(2143880,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g20ok : ∀ e ∈ c7g20, c7valid e = true := c7good c7g20
abbrev c7g21 : List ExplicitEntry := [(2471560,[]),(2115208,[(1,0x0,0x21bf362e)]),(2442888,[(1,0x0,0x26e6da2)]),(2213512,[(1,0x0,0x10309b4545fb9204a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g21ok : ∀ e ∈ c7g21, c7valid e = true := c7good c7g21
set_option maxRecDepth 50000 in
def c7rows : List ExplicitEntry := ((((c7g0 ++ c7g1) ++ (c7g2 ++ (c7g3 ++ c7g4))) ++ ((c7g5 ++ (c7g6 ++ c7g7)) ++ (c7g8 ++ (c7g9 ++ c7g10)))) ++ (((c7g11 ++ c7g12) ++ (c7g13 ++ (c7g14 ++ c7g15))) ++ ((c7g16 ++ (c7g17 ++ c7g18)) ++ (c7g19 ++ (c7g20 ++ c7g21)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 13)
    (selected : c7mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1510210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=6) (cut:=7) (depth:=0)
    (prefMode:=c7pref) (by decide) c7rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c7g0ok c7g1ok) (goodAppend c7g2ok (goodAppend c7g3ok c7g4ok))) (goodAppend (goodAppend c7g5ok (goodAppend c7g6ok c7g7ok)) (goodAppend c7g8ok (goodAppend c7g9ok c7g10ok)))) (goodAppend (goodAppend (goodAppend c7g11ok c7g12ok) (goodAppend c7g13ok (goodAppend c7g14ok c7g15ok))) (goodAppend (goodAppend c7g16ok (goodAppend c7g17ok c7g18ok)) (goodAppend c7g19ok (goodAppend c7g20ok c7g21ok))))) hp hl selected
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
def c8pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ ((Nat.ofDigits 10 t) < 1510210))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(2113536,[]),(2115072,[]),(2213376,[]),(2162816,[]),(2261120,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(2105472,[]),(2244736,[]),(2098304,[]),(2180224,[]),(2278528,[(1,0x7,0x6db46df2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(2164352,[]),(2262656,[(1,0x7,0xd806d93e4b0dfa)]),(2107008,[]),(2205312,[]),(2176640,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(2274944,[(1,0x7,0x362404b437a2)]),(2246272,[(1,0x7,0x8f49d2)]),(2097160,[]),(2523144,[]),(2396168,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(2265096,[]),(2408456,[]),(2506760,[]),(2277384,[(1,0x7,0x82fe7809da)]),(2392584,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(2261512,[]),(2363912,[]),(2134536,[]),(2376200,[]),(2146824,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(2245128,[]),(2098696,[]),(2197000,[]),(2524680,[(1,0x7,0x61b8f84c256)]),(2397704,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(2266632,[(1,0x7,0x6d8dbe6)]),(2110984,[]),(2209288,[]),(2409992,[(1,0x7,0x6c190cc0a)]),(2508296,[(1,0x7,0xdb85034acfea)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(2278920,[(4,0x4310,0x145f313026adea85a3ca0624e59b6c4fd18a24a7982),(1,0x5,0x1b629fa)]),(2392136,[]),(2261064,[]),(2363464,[]),(2134088,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List ExplicitEntry := [(2375752,[]),(2146376,[]),(2244680,[]),(2359880,[]),(2130504,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
abbrev c8g10 : List ExplicitEntry := [(2101832,[]),(2114120,[]),(2393672,[]),(2262600,[(1,0x7,0x6c09d7d2cc02076)]),(2365000,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g10ok : ∀ e ∈ c8g10, c8valid e = true := c8good c8g10
abbrev c8g11 : List ExplicitEntry := [(2135624,[]),(2463304,[]),(2405960,[]),(2274888,[(1,0x7,0x6c8156dc2)]),(2377288,[(1,0x7,0x62f29a0140a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g11ok : ∀ e ∈ c8g11, c8valid e = true := c8good c8g11
abbrev c8g12 : List ExplicitEntry := [(2147912,[(1,0x7,0x64268094fd822)]),(2475592,[(1,0x7,0x1b6621a)]),(2246216,[(1,0x7,0x86e98aaf9ca)]),(2359432,[]),(2130056,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g12ok : ∀ e ∈ c8g12, c8valid e = true := c8good c8g12
abbrev c8g13 : List ExplicitEntry := [(2101384,[]),(2429064,[]),(2400392,[]),(2171016,[]),(2269320,[(1,0x7,0x988c12)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g13ok : ∀ e ∈ c8g13, c8valid e = true := c8good c8g13
abbrev c8g14 : List ExplicitEntry := [(2113672,[(1,0x7,0xdb2119ba0a)]),(2441352,[(1,0x7,0x50de1809ff5a22)]),(2097800,[]),(2425480,[]),(2523784,[(1,0x7,0x6d453c8396)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g14ok : ∀ e ∈ c8g14, c8valid e = true := c8good c8g14
abbrev c8g15 : List ExplicitEntry := [(2396808,[]),(2167432,[]),(2265736,[(1,0x7,0x3e7d428c02ca7a2)]),(2368136,[]),(2138760,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g15ok : ∀ e ∈ c8g15, c8valid e = true := c8good c8g15
abbrev c8g16 : List ExplicitEntry := [(2409096,[(1,0x7,0x23574236dd2)]),(2179720,[(1,0x7,0x1004dab470907c872)]),(2507400,[(1,0x7,0x23050db06)]),(2278024,[(4,0x4210,0x233375721e84ffeda998e49607395b200e7d82280d00226f82),(1,0x5,0xdb01804eba02)]),(2393224,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g16ok : ∀ e ∈ c8g16, c8valid e = true := c8good c8g16
abbrev c8g17 : List ExplicitEntry := [(2163848,[]),(2262152,[(1,0x7,0x1b0dea7d808dc2)]),(2364552,[]),(2135176,[]),(2106504,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g17ok : ∀ e ∈ c8g17, c8valid e = true := c8good c8g17
abbrev c8g18 : List ExplicitEntry := [(2434184,[]),(2376840,[(1,0x7,0x8e0c08f5a32)]),(2147464,[(1,0x7,0x4da22872)]),(2245768,[(1,0x7,0x28084463d000c89ece)]),(2360968,[(1,0x7,0x28a3d410c8d82)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g18ok : ∀ e ∈ c8g18, c8valid e = true := c8good c8g18
abbrev c8g19 : List ExplicitEntry := [(2131592,[(1,0x7,0x629abd99b655cd7416)]),(2459272,[(1,0x7,0x46fc40278ec3a)]),(2102920,[(1,0x7,0x1a669aa)]),(2430600,[(1,0x7,0x429741ac53ab5006)]),(2201224,[(1,0x7,0xa18332c045da6a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g19ok : ∀ e ∈ c8g19, c8valid e = true := c8good c8g19
abbrev c8g20 : List ExplicitEntry := [(2401928,[(1,0x7,0x1067b6e6dd2)]),(2172552,[(1,0x7,0xa2060d82)]),(2270856,[(4,0x3210,0xd430a0cdb1c07e101191564e4cbb72128a06081c8d92),(1,0x5,0x8281060d7200e)]),(2373256,[(1,0x7,0x644c9a19b0200a)]),(2143880,[(1,0x7,0x1b6c50acb3f6c9e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g20ok : ∀ e ∈ c8g20, c8valid e = true := c8good c8g20
abbrev c8g21 : List ExplicitEntry := [(2471560,[(1,0x7,0x383931e4da802)]),(2115208,[(4,0x3210,0x436dc912f61072040d0354f60d509053259da314db746320e836),(1,0x4,0x25c61001b0144782)]),(2442888,[(4,0x3210,0xc4b274e2768850aa401163e8c14632663415436114f3900580a67a3a),(1,0x4,0x8fcd73992)]),(2213512,[(4,0x3210,0xdb6057474f47f7a87182c0f6284024b0fec7001f37bcf01fe6021ff54d042),(1,0x4,0x6c00c3ff0807cfa2a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g21ok : ∀ e ∈ c8g21, c8valid e = true := c8good c8g21
set_option maxRecDepth 50000 in
def c8rows : List ExplicitEntry := ((((c8g0 ++ c8g1) ++ (c8g2 ++ (c8g3 ++ c8g4))) ++ ((c8g5 ++ (c8g6 ++ c8g7)) ++ (c8g8 ++ (c8g9 ++ c8g10)))) ++ (((c8g11 ++ c8g12) ++ (c8g13 ++ (c8g14 ++ c8g15))) ++ ((c8g16 ++ (c8g17 ++ c8g18)) ++ (c8g19 ++ (c8g20 ++ c8g21)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 15)
    (selected : c8mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1510210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=7) (cut:=7) (depth:=1)
    (prefMode:=c8pref) (by decide) c8rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c8g0ok c8g1ok) (goodAppend c8g2ok (goodAppend c8g3ok c8g4ok))) (goodAppend (goodAppend c8g5ok (goodAppend c8g6ok c8g7ok)) (goodAppend c8g8ok (goodAppend c8g9ok c8g10ok)))) (goodAppend (goodAppend (goodAppend c8g11ok c8g12ok) (goodAppend c8g13ok (goodAppend c8g14ok c8g15ok))) (goodAppend (goodAppend c8g16ok (goodAppend c8g17ok c8g18ok)) (goodAppend c8g19ok (goodAppend c8g20ok c8g21ok))))) hp hl selected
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
def c9pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ ((Nat.ofDigits 10 t) < 1510210))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(2113536,[]),(2115072,[(1,0x87,0x193380737a48804f9f7aa)]),(2213376,[(1,0x87,0x6c3772ea0a982)]),(2162816,[]),(2261120,[(1,0x87,0x1b13c98f94d8008cbf92)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(2105472,[]),(2244736,[(1,0x87,0x4cdc0007f7f0d180127bf16)]),(2098304,[]),(2180224,[(1,0x87,0xc5d4d45f621a96)]),(2278528,[(4,0x85848280,0x4d16d80493af64c2d8ce1032586c000493ec9b0345a27934c0021afee9b0166fc0c11eba182),(4,0x57472707,0x25ed192d8254b07e931354db086c3b41b4e47c1b80390390a0c06e9fdfa601b8cfd8a0dda),(1,0x77,0x21fb47018bf3001ae7ea)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(2164352,[(1,0x87,0xdb576c66e76c0a)]),(2262656,[(4,0x85838280,0x951f0081473523874304db0169f49b01d875076402ddb0009d7aded80027bfe1203af7896cce1cc0020cf6a),(4,0x57372707,0xd8e5253d83367065ce9505c4f6f0d800b9fd1f20ce005a77fa240004f7f15300456f036df2),(1,0x77,0x1a0992c742318c5f5a)]),(2107008,[(1,0x87,0x3d1f36c09812619ff2)]),(2205312,[(1,0x87,0x8c04abec114191ea)]),(2176640,[(1,0x87,0x5b4e0113e8c23175a1af32)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(2274944,[(4,0x85838280,0x2c1db6152c7ef24213b6c01c96df89b4855f68d9986de2a000bcff06),(4,0x57372707,0x851c048bccc618642e78d36dab24fbe0052cb9136020a7bf30281826d3548028a4e96),(1,0x77,0x83bcbcc03a2f08ac70782)]),(2246272,[(4,0x84838280,0x8017a1de06c023a7b24306db2e27b744f7311801034fc5b6c8ce073025158260ed6),(4,0x47372707,0x10052bf6694526c0a17a1cac1e5078820dc86e09bd4102055de07593649b5ff3056),(1,0x77,0x136c44ea9f42c0226f412)]),(2097160,[]),(2523144,[(1,0x87,0xdb6c48002a67f2)]),(2396168,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(2265096,[(1,0x87,0x18710e34dd776a)]),(2408456,[(1,0x87,0xd801353ddb03c5f001117e2)]),(2506760,[(1,0x87,0x36daac470818002f7792)]),(2277384,[(4,0x85848180,0x180097bf89b94daa58121cef064006791e0d0c61cb46084747803c487a360af3edda),(4,0x57471707,0x27fae436260145c79aa18010eef4301d5e00266d86460da137af7062ec035c7d936ec027208b49236da2),(1,0x77,0x73bb464980be00f05e1062)]),(2392584,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(2261512,[(1,0x87,0x28009ffdba586d82)]),(2363912,[]),(2134536,[]),(2376200,[(1,0x87,0xc1f6fb65400722f12)]),(2146824,[(1,0x87,0x1017d6f8d91ba6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(2245128,[(1,0x87,0x10c0c93db64b20941d39fa)]),(2098696,[(1,0x87,0x4c0428f78d011f5edaa)]),(2197000,[(1,0x87,0x609dfe0012bf956c0080fe8e)]),(2524680,[(4,0x85838180,0xa0db6292e346a9b72685242b0fd390d80a31ff13412800d85040db2),(4,0x57371707,0x11a93fe400c9dc4980838fbe50d8039be844d88a5b744b820016076a784897b6249da),(1,0x77,0x21b1087f0102712)]),(2397704,[(1,0x87,0xc8c18a0798a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(2266632,[(4,0x85838180,0x1b6b8c76e8cb50c99106fe126f5a860040af6312c0e6acc2633db464035c3a0a),(4,0x57371707,0x3043f74240cb1b21ba5004cdb04605567c0fa6df21262c00c83da9b6d0619a),(1,0x77,0xc187201c3a8ffa)]),(2110984,[(1,0x87,0x6d51b60e)]),(2209288,[(1,0x87,0x409f6ee08029cb76a)]),(2409992,[(4,0x84838180,0x31b3ef6316558194f3c48521bcc6dd23636c303680e0bfeb0332231809c5d0d6cf07be16),(4,0x47371707,0x46d8db64871568002007dd6de230004d67c0d2a10c07d2bbd050021d6f72),(1,0x77,0x9b085105cab22a)]),(2508296,[(4,0x84838180,0x893ea0f0db14816156c3150074af6d13600edbcc50003413e2a91f2ac00414680a18619585712),(4,0x47371707,0x4338fc004fdc090dba4d801883c56db0d7711d355800204bf56c0019079a2000a21f8b6d82),(1,0x77,0xc07c2cf3201123f6a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(2278920,[(4,0x40301000,0x9f26d8230a5436f50977a8360d8019cbe19b6671346ed0cd99270a),(4,0x31110150,0xb330080f414ba8ec000cde7b26c6d435a5286d09f813eb72009ff415b6dd26c00983e99cb39ba6),(4,0x13035141,0x6d9884dd10db2308d3c003a8f04081d9b001747fb0be9b049006f19872),(4,0x4534333,0x1000ce5efd6dd3e6db3400dd5e498048a7b1508c88e49e2),(4,0x54443414,0x1c005a7f42136c5300a17db933149007e9e128368a04c1d0d98a0d92),(4,0x45351505,0x1b6d0502844fdec1cb1eeb4c014e3ecd30213e678c1a3fca7d29039af4356681aa),(1,0x55,0x541643f079fed8a)]),(2392136,[]),(2261064,[(1,0x87,0x982055180d15ec6a)]),(2363464,[]),(2134088,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List ExplicitEntry := [(2375752,[(1,0x87,0x83fed4821f5a62)]),(2146376,[(1,0x87,0x7d1c019c750e64e4f801d86d02a)]),(2244680,[(1,0x87,0xc505ac87e234e0061f7da)]),(2359880,[]),(2130504,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
abbrev c9g10 : List ExplicitEntry := [(2101832,[]),(2114120,[(1,0x87,0x6d9063dd84a)]),(2393672,[(1,0x87,0x1816c8f630943a2a)]),(2262600,[(4,0x85838180,0x188ec0ad8260ee9688d460e0a9b6e9864dedd400f6be6472fc802),(4,0x57371707,0x12007c8350231e01a84261ff3ba28500159fdf264a086ef9b01491f72c5056),(1,0x77,0x2301182)]),(2365000,[(1,0x87,0x400529f06426)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g10ok : ∀ e ∈ c9g10, c9valid e = true := c9good c9g10
abbrev c9g11 : List ExplicitEntry := [(2135624,[(1,0x87,0x1b00baabdc3003c4be8f6)]),(2463304,[(1,0x87,0x6dd8c48321aa)]),(2405960,[(1,0x87,0x81e90e64e19ef9ba)]),(2274888,[(4,0x85838180,0xd834f1f66c024ef60981e64e8c60567d0126e6c020ce90020a079fada846),(4,0x57371707,0x8a0690018f680984c4c86c4db66c6001bb746300c41a80a6db11452),(1,0x77,0x218310eba209c2)]),(2377288,[(4,0x84838180,0xc3a0508e1d872305ba3630e98e43448deab2da0019ff8a517ba032c5012),(4,0x47371707,0x1000419ff282cd3ba124dee92f4082174449d85dbc022aca0b48058afa20c098dda02),(1,0x77,0x216f01d7ee421140d9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g11ok : ∀ e ∈ c9g11, c9valid e = true := c9good c9g11
abbrev c9g12 : List ExplicitEntry := [(2147912,[(4,0x84838180,0x2682d886c140a304c56ceb79e40d266e50000d47d4d9f093b0a843644df2),(4,0x47371707,0x210696a0b755a128294a7b936fd1ba7e4181374c03fbfa0b1886),(1,0x77,0x200320f649182)]),(2475592,[(4,0x84838180,0x3636dbb50436d591b330e8112053ad8636d530d21ec160db3dda),(4,0x47371707,0x1b7637dfa153010672104769986a2378db1ba7e828c3bc01447402),(1,0x77,0x460fb42354807406)]),(2246216,[(4,0x84838180,0xc18ccec1cdb84db7040b65ec1c517e4001f9bd2d200761800aa34a78735d431f23504e),(4,0x47371707,0x236e1d995776819b3d32e78c20b73052fa8228500211ff3820e7cd9a),(1,0x77,0x3055dd87a20a)]),(2359432,[(1,0x87,0x304a0f582d0c47dba)]),(2130056,[(1,0x87,0x6d801062)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g12ok : ∀ e ∈ c9g12, c9valid e = true := c9good c9g12
abbrev c9g13 : List ExplicitEntry := [(2101384,[(1,0x87,0x42388de2)]),(2429064,[(1,0x87,0x80a0f72146d8a)]),(2400392,[(1,0x87,0x40011fbe86c006b5f8a)]),(2171016,[(1,0x87,0x50db66db46)]),(2269320,[(4,0x85828180,0x21b0303275ecdd02f3e80b6cd0e9750f2c191400145fe1435ae),(4,0x57271707,0xdb686045fcb025301f8ca072b02c14d30a4024f92c1d2b002aa69fa03fcc0a2fa40d321a),(1,0x77,0x17ffa791b001457a2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g13ok : ∀ e ∈ c9g13, c9valid e = true := c9good c9g13
abbrev c9g14 : List ExplicitEntry := [(2113672,[(4,0x84828180,0xc00799382029360980d8b61d61b243b6d38ca497900446c8c85f9e606a),(4,0x47271707,0xdb236db30b9bb12b60c1b34551424da29b02d6fbe4b20a),(1,0x77,0x6dba502936f85e)]),(2441352,[(4,0x84828180,0x36c103186de221376db6cd26dcd802777e8902b9b34800a38f06),(4,0x47271707,0x1a408c1f3e0084f6351fb5cdb9eeed5ec2a634e9735286d82306de1b50291b0f496),(1,0x77,0x2069e3da1335b21ba)]),(2097800,[(1,0x87,0x506dba581af3da2)]),(2425480,[(1,0x87,0x3029940e0c0ae7d852)]),(2523784,[(4,0x85828180,0x228236d988d81b6098055aeb7b6c0ec73d4051606f4d856b2c2006),(4,0x57271707,0x1a00010afee512886f143000a23fd50d8006d3fc6c1044ef71404a4d82),(1,0x77,0xa3dcc44283a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g14ok : ∀ e ∈ c9g14, c9valid e = true := c9good c9g14
abbrev c9g15 : List ExplicitEntry := [(2396808,[(1,0x87,0x28bd1bf11fa)]),(2167432,[(1,0x87,0x6c05e47f50b0000420fb6)]),(2265736,[(4,0x85828180,0x182182743a2c1b766c8c8250f36688dd050376985f670016ff6066c00feea06e),(4,0x57271707,0x120d8c99b74d308f17b566d90807e6f198332fb188efa32440084f4410db2),(1,0x77,0x36b8227e96e)]),(2368136,[(1,0x87,0x2965f34086d9a)]),(2138760,[(1,0x87,0x40a24ad14da3315677606e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g15ok : ∀ e ∈ c9g15, c9valid e = true := c9good c9g15
abbrev c9g16 : List ExplicitEntry := [(2409096,[(4,0x84828180,0xc838371a32080187a7d931b7072146db54c81d0d01b080e75c83866090eec2caaf8334dfdfa),(4,0x47271707,0x1e48cfdc620dea7840ce3e9e60f051ce7aa60833a81280dbfc00971d0cc1800e6f3d6d901dc3a747a),(1,0x77,0x4028c760049bb21f2)]),(2179720,[(4,0x84828180,0x31910e84a08893a729043302cd8461bfbe854307250093574446142086d8a),(4,0x47271707,0x360ef9d81227033072b60e915ac0a60f678018db2c0048d8d8076ada094430707cd8d5b6dea),(1,0x77,0x1086600892fba)]),(2507400,[(4,0x84828180,0x8c8a18a61f75800fee8acdfa6c004bdea78aa42f20cac00e4fc001c5fcd408847dba6),(4,0x47271707,0x4c015a27d9835bfd8226c0c11c80ad9b02936db6046db0460ad6db46),(1,0x77,0x1071dd41b181a35a84a)]),(2278024,[(4,0x40201000,0x6db86603a4350174d91709a3e690604b9fdc8402e066989b6e6c0821a6a),(4,0x21110150,0x1b0073af2020001e4be935079695e87620050ce9e9b7acb0abb03738388c781841d46a0ce),(4,0x12025141,0x286cd4da26db06407c00d2be2fa809a9a3e11268a9b1cb74d418992),(4,0x4524222,0x118063f7ea64857b434de39befa1adb6536dda65074a2074acb4636dda),(4,0x54442414,0x1b6005e7ec5db62b6c5a222d8f18300aef7cbc8d98a000727e48103b44316),(4,0x45251505,0x4808d0fa0748ade0eed4ff93600a57e0b007e1c812140e8dd201142f7686d1e017f3a207b0600dbf98a),(1,0x55,0x4003c0fc9368e02b3ec7a)]),(2393224,[(1,0x87,0x6c055ad35b6d8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g16ok : ∀ e ∈ c9g16, c9valid e = true := c9good c9g16
abbrev c9g17 : List ExplicitEntry := [(2163848,[(1,0x87,0x2326d802d97b2)]),(2262152,[(4,0x85828180,0x11a2140f3a3b26ada3c2179b6d950e126c9403f6744a),(4,0x57271707,0x843d878a836289b5ec2bf3040d3d409b3b8ee07ccf0bfce52818037f3ec88d13003257a2),(1,0x77,0x10c96dba)]),(2364552,[(1,0x87,0x4c5a0ea5fa0a)]),(2135176,[(1,0x87,0x320e0dc721e10de2)]),(2106504,[(1,0x87,0x2c1300cff403600403f9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g17ok : ∀ e ∈ c9g17, c9valid e = true := c9good c9g17
abbrev c9g18 : List ExplicitEntry := [(2434184,[(1,0x87,0x6c001fef6e4c0033ff36)]),(2376840,[(4,0x84828180,0x6c06e6fa025370979e966d800685fc9b0567d601260071fe6c8503894f600b57a2a),(4,0x47271707,0x12008a16c210be798205280983db2236c911e8fa5e6cde605184ec1c6e0e8dba),(1,0x77,0x751cd9a80b3d3dba)]),(2147464,[(4,0x84828180,0x18601012b1d8d897d38004d5a0a10d8d90126c02a1791c804938fd58456d41c218008cdf06),(4,0x47271707,0x36f96d8ac14df9b100288f34408867d02b1ad5cf1313e073e275fe01f1a792),(1,0x77,0xc3023a831b000ff7ba)]),(2245768,[(4,0x84828180,0x6120b005aba3505d1a3a6d80041bee490548462200f4fa73100e21b00b604bf378a),(4,0x47271707,0x4dc4b26cf40adb6f13131aca0b26f930c0ede804dbc6403955f41a468e),(1,0x77,0x6c01af3c9465dcdf2)]),(2360968,[(4,0x83828180,0xc2725e1021855d90e92b06fd050580dbb4db6db66500432b434426db0eef6fa32),(4,0x37271707,0x36da086414db67d00a2300407f89b6f9c61080fa4d876),(1,0x77,0x9a605999c802)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g18ok : ∀ e ∈ c9g18, c9valid e = true := c9good c9g18
abbrev c9g19 : List ExplicitEntry := [(2131592,[(4,0x83828180,0x4755fb4183b03a02a1808567b31c3d805b7d09a04ac5cadbf7933dd1f99c8179c2),(4,0x37271707,0x4837290d161ee0d801003389fe7204ccebe8c8000e8fe884004a6d184356),(1,0x77,0x14085672006016fe5012)]),(2459272,[(4,0x83828180,0x414d28c0a88d1950ca2eff422628324e66b150ab0008d361536d0241eee41c2003846fa6),(4,0x37271707,0x3622df4d86304143681593620836fa2290600b9efe46db3d01fed804c01277da),(1,0x77,0x10130db066dba016)]),(2102920,[(4,0x83828180,0x10406129dd8226003ddfa462fa59b0214e001fae42d0402441c6ed816647fc4db936dba),(4,0x37271707,0xc09dde1768362880725af64886e184b5e70b6db27360062ff310d7ca036),(1,0x77,0x36c4e365b3a62)]),(2430600,[(4,0x83828180,0x4a50408e6c2367d86360113f20ce6a389d230e3468d8033aff2),(4,0x37271707,0x102e76e846d89f83f47440530e36c10738f26e6c4084f9db98d27600655d0a63f00610326),(1,0x77,0x800f1760141acfd802)]),(2201224,[(4,0x83828180,0x6d93b02b69d00d6003260d8527098792c01336a1641d6998354c8a6daa),(4,0x37271707,0x3010fdd056480780155e50029bb48037f738443630fd1a31902f2e93601860dcc7ed3a72),(1,0x77,0x36de1820a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g19ok : ∀ e ∈ c9g19, c9valid e = true := c9good c9g19
abbrev c9g20 : List ExplicitEntry := [(2401928,[(4,0x83828180,0x120c19cf80142791db38ff3e4356db661115d1d9b6d92362cde3a44ed5001b00841ed82),(4,0x37271707,0x2032b708199833175a0a6253ec00eb7a82860c1991a9b04f83000f3b46630601edace8c6646dc006f7a832),(1,0x77,0x8601657806a77da2)]),(2172552,[(4,0x83828180,0x30789aa6db92309c8ad419236008897d1494f006367826c01226fdb481b40bfda2),(4,0x37271707,0x10da96704f96b50267900e3a3328019b049bf5b286380ff201794e36c12006),(1,0x77,0x8041ba59b6da2)]),(2270856,[(4,0x30201000,0x4c0025bfd16179fd0ac9b000306ff10001d47b394193603fbf7f203fcd362280a),(4,0x21110150,0x36008e3fc0901a3f6ee8e88051dfd861194150f7c80ff36482596026346d80385b509301b7bdc2),(4,0x12025131,0x36da24303807f8a0ccdb64d84763080d0093c7f8981735f900080036af9a),(4,0x3523222,0x100531d054689b7261292f50349b4303d4ec0a604604fc1b66e),(4,0x53332313,0x18604dd400c0231e864d828c01ab7fc4270c868c9abc75773689bc501fe),(4,0x35251505,0x29d7001e77d863da374cc361c8d80bbbca044c3646b1c07f851668cb0cc52),(1,0x55,0x1b6063ea5ec02)]),(2373256,[(4,0x83828180,0xd798129f21bb2029a801f080f266db1453e740a0a987edca6c0174791315302353b00901e63a192),(4,0x37271707,0x1ba0f140089bc842643500042de49b63c89f6148a8ea0dd3348618179bc872),(1,0x77,0x346a19b3c8128600c2fe0e)]),(2143880,[(4,0x83828180,0x18a0430905ec93600494f91360ca192364b33df6001fae8a20034f7b76),(4,0x37271707,0x36d9984bef424d8dc577d0450284b40261ba2165f056501a60eb1e83d4d8a),(1,0x77,0x8042f1a338017efea)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g20ok : ∀ e ∈ c9g20, c9valid e = true := c9good c9g20
abbrev c9g21 : List ExplicitEntry := [(2471560,[(4,0x83828180,0x36c6125f464877058009d9a4318b7307710f90c4190c1202945330479b6ccc01907ba),(4,0x37271707,0x36d4db5661c13800cb749264980ddd36196c0194e5063200713ecda0119750e6),(1,0x77,0x3604ebec01036dd3e)]),(2115208,[(4,0x30201000,0x1b008abb05314fee10522000a2fd92365367080d692a1b6db310f561bc6),(4,0x21110140,0xc07bfd40c21826c035ff5060206d536e8cc354200089be8ed801117f2),(4,0x12024131,0x12af90db836cd9b606ebfb6808be18048ed4113726944e9a6d887df7602a600b334210c0737a0a),(4,0x3423222,0x303a8da02582723001d5747260477d34db60c0be6889401e17ef96017134548db769ba),(4,0x43332313,0x104000263f236848929a83354302f70bc4c79cdedba4c3600f36f15815bcea02980156be06dc2),(4,0x34241404,0x2006fdbf0300883a8429998141dfb1748c90266d8936f099fdbd0e61ffb468a0183ba200a),(1,0x44,0xc82e53dd0c8326)]),(2442888,[(4,0x30201000,0xdb6784d16100a6329ce8c480320f6ac4364617b9b46421b0102b40016cfca),(4,0x21110140,0x424e43d61a03db06db78b028ac0091760550db410180c92822a0700db7a5a),(4,0x12024131,0x20efd68f421926c0815d41cdb728c3607852b13d04c60db5183512335026),(4,0x3423222,0xd77906dda36e536c01036011e27d223b5b6a9066f8d0d4dd02a),(4,0x43332313,0x200948be94361e411936694526db531b4efa1936608a72b007ce742a),(4,0x34241404,0x22103c86c4a001d9fe4e60978600113e8660a793a2262e9df080d4833644e650004032fe24ed18a),(1,0x44,0x6018aec1985bb1c852)]),(2213512,[(4,0x30201000,0x26dc281b6452593a13c757a0010ff8a9039730836cd0c5f874b6081b4674c6a0246d82),(4,0x21110140,0x814aefdb284e72600166684e3e9f3a86dab98049cfb101025a72615c7ed009a06063db6c036),(4,0x12024131,0x6db6a10c20190a2b2819280129fdeb40839ea166d8011d1ec136d9118f5aa9a52),(4,0x3423222,0x18139ded8d993403434d82feb00140e100a1d66c00b03c6f2005b01e6a40aed6610623226a0db286daa),(4,0x43332313,0xa1807bf1e043e3009efa03363e39ff4080e9f6096d81cf5d8327891836cbf416c00ff7402),(4,0x34241404,0x6109f21c427c00503ea88d3a31b86a54e1012d806ec350b36d926ca046b16ce8d6),(1,0x44,0x185753ec24618010f8f26)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g21ok : ∀ e ∈ c9g21, c9valid e = true := c9good c9g21
set_option maxRecDepth 50000 in
def c9rows : List ExplicitEntry := ((((c9g0 ++ c9g1) ++ (c9g2 ++ (c9g3 ++ c9g4))) ++ ((c9g5 ++ (c9g6 ++ c9g7)) ++ (c9g8 ++ (c9g9 ++ c9g10)))) ++ (((c9g11 ++ c9g12) ++ (c9g13 ++ (c9g14 ++ c9g15))) ++ ((c9g16 ++ (c9g17 ++ c9g18)) ++ (c9g19 ++ (c9g20 ++ c9g21)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 17)
    (selected : c9mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1510210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=8) (cut:=7) (depth:=2)
    (prefMode:=c9pref) (by decide) c9rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c9g0ok c9g1ok) (goodAppend c9g2ok (goodAppend c9g3ok c9g4ok))) (goodAppend (goodAppend c9g5ok (goodAppend c9g6ok c9g7ok)) (goodAppend c9g8ok (goodAppend c9g9ok c9g10ok)))) (goodAppend (goodAppend (goodAppend c9g11ok c9g12ok) (goodAppend c9g13ok (goodAppend c9g14ok c9g15ok))) (goodAppend (goodAppend c9g16ok (goodAppend c9g17ok c9g18ok)) (goodAppend c9g19ok (goodAppend c9g20ok c9g21ok))))) hp hl selected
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
def c10pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ ((Nat.ofDigits 10 t) < 1510210))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(2113536,[(1,0x987,0x36c314a93db3d0c02cab5056)]),(2115072,[(4,0x907984983980,0x23a0379b77a809b002a16c031c0c001625eaa804bdc7a85a4561cdb5260025da5f0661600b0003e6d3c420aed465c83a),(4,0x87977947937,0x400035e791b601747be4d82890b0002c13a30d801a14df2798541bd28c2903800985b8314d85ea7ae00004a9a85350daa),(4,0x887787487387,0x3a0003e35f7c3746436cd918084b9ef88f7cfb00000b2bf550d00a30d300002dfe435600ea4b21d3919360d82)]),(2213376,[(4,0x907984983980,0x1b6005aa4afe586c00c5335e4cdb6c8298e0128f0001083c18850a0840ca610c0000b27a193606ae736e68ce83ade876),(4,0x87977947937,0x8403935de8226164008471f924021c57000046dca0f536c512bf80636c86a187f000f05f66884d601181b819008cba52),(4,0x887787487387,0x6c396169e6cc7a4e86d1e78317e7a1cc59b68001db1fee886c0055d80007e3c9b05147ed926dd1b6da4ee54fe84a)]),(2162816,[(1,0x987,0x140db6a10c44aa7400002a4faa)]),(2261120,[(4,0x907985982980,0x21ba0200052d43ddc9bc5b049b73fec9768f4262763dcc936c1002bc00022f7b260d030b792),(4,0x87977957927,0x10026e6cde66d8000a9cf8b141b236005bdfca6d800bfbe66d800ccbe19806d5fd93300288f0006cdf8a),(4,0x887787587287,0xc804319fc464731c00ddfd1d3314b2803e6d035034c8fd5c490604c33c8ecc3961657802e25f06)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(2105472,[(1,0x987,0x6d8006571f2cdb66)]),(2244736,[(4,0x907984982980,0x10011213ed48ccb2ecd732347fd00014d5e8982868bb5b8012fa3ec3b9b0bfff6861b0000bcfe536c0018f7f88dbb6),(4,0x87977947927,0x186a19f121bf9936d80068d2fa22014d8e000fcef41530db000054bf6360893ca06fd941c2f5fce000331e608500005a3f96),(4,0x887787487287,0x2afb809c8e8d3601f05c7bb3054e730602300298780003bb78bf36c00c6cf636098d1e0001973b13666abbc87a32de8604a75ccd866)]),(2098304,[(1,0x987,0x181ed7000fef33b00156bdca)]),(2180224,[(4,0x907984982980,0x4010974391801f78f7d19b600b74e946ad6db7020821ef4c000b7f9536883cf53cca58b6d8003c5f02),(4,0x87977947927,0x23018b7f5ee40e219800c9e395253f372ec18d7b0daa8212300329c000455a126d8a71e5c1e0000c9de0282e005d573000132dc8e),(4,0x887787487287,0x1b689ffb00fef0001ba7f151b3ab82da49400475faf161163b0c14350cc8fa8e00008c0f14c2480e000ec4ea6)]),(2278528,[(4,0x950940920900,0xcf0d380088b8d20004837db3051ab9536a19ad8a4f3c8f600081a72b36d8986c003b6e9e0e),(4,0x580480280080,0x3601565bfef6cb655bc6880dfdacff9307d3fc0936d821a0f00036287a33003c01ec913746de2),(4,0x942922902880,0x301f3fb6c0d036000655ea9a2215bb00034efe628982460ee000060dc0878be00cab50a6c02f3d31a8a143d3e800007a6f43ce7b5f3a),(4,0x482282082952,0x4009a91f610006c5eae2360084b95ee565a002221c8cd305b96f00405b61d31220e7e8aef46d82),(4,0x924904882582,0x4025d9ee9a301fae6284301a8bcef969acfc819a5386dafb000a4cf34c02232c0028de04db600060de63235c0005ee7a2),(4,0x284084954944,0x1b811756f3a1836e936a8d8456c3180214f0a6c0cf61ce8802f37c000a175e49b389a6c00240ef326c1820d7cae),(4,0x905884584484,0x3279bfc006401f952b34054e475a4604293000579e8636c011f5b0000285f47cd85b81e001578d0018ae1000053f3fc9b018df800342e7300c0a6001836c22),(4,0x85955945925,0x6c65f6bd984150399a6d8001ca6fd102161e0005f3ca9b6db1b0000ffbf4c46c8461d000a37dfa),(4,0x885585485285,0x21b00001a77bba41806c417d1cd82fdb0c00027176113600013f3ee896bccd6c04dd17ec53601b6bed8362e800075a7ca),(4,0x507407207007,0x3096ba3736011ea7ff71606e537a934375b00052fc8300348360001d175a4db602082efa2000dbc378a),(4,0x427227027707,0x185a40e000b1073a63c55600169e0000a37a53000180fed21b00308f64cdb64ac15f90db6cd204da7bdee5619abc000418df96),(4,0x247047727527,0x1b6000bb7dc9a86f530c939e9a37640362f8356e9079b8a1fb800491b7fe6c007d3f16215ae00503778160000132cf06),(4,0x57747547447,0x6036de00172784db00831fbf04500007fdf1202ef73094c44f9802e25b041f6f002ad74f4c84a8bf743136db00024d7ba),(4,0x757557457257,0x6c9c55e003167b0e288d1b6ac779d04d3e9da12db6f12860187fbe369be6202963d08c32ada000016cf92),(4,0x577477277077,0x1600185f800145e7a26c67cfcdd1936e0660dcf0adb0001a9dfa4506f12180444bfc1cc01745f99b60124de46),(1,0x777,0x18be80013bbf6286c15d2ef3a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(2164352,[(4,0x907983982980,0x340b7647536d07df30c34f420016163c0db968af0de000284f6360000a71fd4c0771da83968c0b7e7d80000c1bede),(4,0x87977937927,0x3cdd801e63470e61ab28fbd086c5b6db2188f1280ce3f0000275f066d803d975ee100060b279a),(4,0x887787387287,0x1000b0df55b612f15ba1301ea18004416c71861114bd8323416b21e510a721b2421801ae8bd881bd1802afb9a2)]),(2262656,[(4,0x950930920900,0x368d15997b73a86dd36d9be66a759b64a460c00055df4c836032f63eed363c2f794c081fdba6),(4,0x580380280080,0x378e60011f45f022179f954e1640091dc83d280091f3e89000f7f37d904a6f01ff4bbcd36db60200007d9f56),(4,0x932922902880,0x1478a000f15f60cc2fabc00a26ba19b6c0027a07a223b6c10a46a9b375e15336),(4,0x382282082952,0x6c1623c008399fc5b600c7677cd36d0318d82e436098aa70a09d770686db169b6c914e3f0a),(4,0x923903882582,0x4c0090fdeadc82b7700000b5be9986dbf7cc00041b7e2981a1ae000851983b7400782fbe64c752552e55c1242e730f6),(4,0x283083953933,0x101e8d80008c1fa3650a90c001a897a526da91800028d7f52607eb773c5a86e9809abc0016999ecdb04400f8000318712),(4,0x905883583383,0x26dbc5b0ac613dc84321005a8c8629b61098221f74b007562f7426735b603f36821b00039afb96),(4,0x85955935925,0x11b01304b80001f0f084360d401bed5436dc2ce0db066c075552f8340d80025d3fcd985b6700180fbce007add1b2),(4,0x885585385285,0x6db00045de0334dd41c26d851eac0037b0e6236d8a88094241e88c9bdb006207081c3c203b62fb06db60006d97b2),(4,0x507307207007,0x6048e6c5c5b9600bcf30349800cb99f0a01d13e77428d5802dc3218adb6c141e7bc006bcc00010676099860b4df42),(4,0x327227027707,0x52364000fb3fe8da60e3c42c00f9363811568000356fa78b334187bd4e7a1e12fc6361128005c437b236db03d89f0001364d876),(4,0x237037727527,0xdb01e7fb23617718edf14d800419af130834e86a9300103de2edb6c598022c7d9b400ab546f36),(4,0x57737537337,0x8c00a85ed5605b6be864949380274f1e4506002f3fc48c230234ff0b6db629b606bf83bd046c89ad00e602e),(4,0x757557357257,0xd809106000639e33600185fbbcc56efb05b6d9a6d09bd7472a252601bdf0000a2bcd36f182ce7422021b5d20336),(4,0x577377277077,0x130161c7cf21dc5c008ca75bb6c135703d411ff324c040ef4e6c495580239ae667347732c008136f634c15dd3000d9872a),(1,0x777,0x5cfcd828005a8f00004d279a)]),(2107008,[(4,0x907983982980,0x511c017d96000340fce641fef7f709847af0106bd3fa2982acd91b0e88001169ec2180eb20bf370c0fd822506d783b600174f792),(4,0x87977937927,0x187f026c43d89037127dd26c0461f68a600f83d3d1176ea0000899df26cfbbd70015d73b84a21b0001de79b01fdf0016c3e4e),(4,0x887787387287,0x6e032da3a428637f8019b5ce513f720856d2336870b207000022ae450fe8c0101d47f4a86d4518b3bf30000320f9a)]),(2205312,[(4,0x907983982980,0x1b849d1eeb0c18001d1fe530213d1f898f9b64c3707eaf0f1b0176f8001649f244016d9d7fa607b7df58182),(4,0x87977937927,0x367cc470014f4dc1948372d01503c0003f5f2db983b985b913003ecfb37d81a95de0000b99e6983e1f3050d4300ba39aa),(4,0x887787387287,0xd8fffadfd06d8000d9be936c00181fb64b6d80023dfc932430600a757415b012c1ed529ef3689b6d82)]),(2176640,[(4,0x907983982980,0x436dba6013753ef1e46d89916ecc316c17fcbfb46500014ff00003fdf046dea6370bbfdab60093be81ba),(4,0x87977937927,0x43c5013dfc005f99f298062df0000595e8b0daa46f4db000451fe2466021af1c75036d9b15bc000438f76),(4,0x887787387287,0x9801b930000f3b9cd82193753fa8051ecc1b76d85bad58000a75a1a805cbe00027dbf89800d29ff51533d06001b647f84602733fd9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(2274944,[(4,0x950930920900,0x2830029a0f105adc0008b7fd6218a8c7600032adc1c984ba7f61d88d883f5cdabc25afc2589e4b98db0c8309cf8a),(4,0x580380280080,0x120d8013ca3f436d003e8d739935f2ce0052c9dca1b6d9980888723100189738f94db000863ffc8c1a0fba83a),(4,0x932922902880,0x61b4df8f1e6052800aa4f00016ede2886c0010673ee408b2347c233db900000985fadb02c5a3a7ab13f3a3266019f7fe4e),(4,0x382282082952,0x1eef80743cc29411e8b0006f1cd5f32dc8384c1dacbdc32418003a15ee208856164f70e6402e678000e25ff300de23da2),(4,0x923903882582,0xd80d38adee1e60011d3db2a08ea4b30a70b04f0007a7f454319a57e0011449cadb89bbbb8000df3c69c153551cc090a0aae4182),(4,0x283083953933,0x1017c6c5f4db00e6ad5f9480ba8e00269fa1811b2ba49580002aaf22c803e418009d7200001e8ff06c3443003daf2b36db0b1df0001ec1e2e),(4,0x905883583383,0x1b013404bf2a00f909f5621b00a5d9c86db9421b6da91a1e7c65e361400003353d0f5efdf9da),(4,0x85955935925,0x10104f98d801cb679a606c5d418a61b161fb68000323f710db948db420149d397ba),(4,0x885585385285,0x81801b41ecc906db048a05e26d80000b4fc936d984199981886000c09f579a08779e0014b1f49b01a92f4396),(4,0x507307207007,0x8601ab6000c1b0000275d8f36052b831f061fdf30000fb5fe6d01f520e562002ccc001607b71001aba9e89b32fe1c2053021fed7aa),(4,0x327227027707,0x36098f21ea98783491a53369e86ed411a10bcc3ccc0d30801590e481731180065b2e1468164310821a),(4,0x237037727527,0x2364180041902bc9e606d67b0005630f251b000e19f176d898d2f3f5b6d5360003363c936d92),(4,0x57737537337,0x14001254e4f44c3056423e7421800b0447cb204289e00dcea7bad355b6c01c790ff29864cc4700081ce074dba),(4,0x757557357257,0xc18718017d590c86cde800747c8f267a0a9aa78006117dc00db5de7b800111bf930206d807f4e8c536002a8f7ab00b57980004d174a),(4,0x577377277077,0xc008a3c47e480833edb2600227f68620000a037e3081f98240711ee666c0bdc9d8330d4b1a02),(1,0x777,0xc8539b4747ab0c00460f92)]),(2246272,[(4,0x940930920900,0xa1801640fa2906009ffda32002d4bde410d92670001a5f2fe086c00129f7a26d9950cbc0001b7b814aab26c0008fcf0a),(4,0x480380280080,0x230cb016000601f18918f6db07980761f001ce31faa600004ffe6cd80531580008cbc228181369f76ad06006553ec1c90b9c00822b98a),(4,0x932922902880,0x4365569f6ba2121b666383138532121c26000779b0a980611800581d4cc2163c004e33f420405b91a020b9a49b50365c1ce860e),(4,0x382282082942,0xc0914c00213e56db003b6ea66d8003fef90c51737ea80fd1ec0001187c56da7c46134679b66b4d730000848e63606c3b7db2),(4,0x923903882482,0x14057d70fbb0a63edb666db62bc6de508648c098fe4362df78420df003ea3910e9f01a1744b60c6d1b96),(4,0x283083943933,0x1b6c569c2b604c00c93df248ad98e00289fc44db405bb51670260306c00469cc8db43d57d0e9048ea3fdd1b0ae07f42),(4,0x904883483383,0xc81a0783f83a4a0d82e803c9b9d936ec24768df118202c7800088977b09000064dc66db1013491b04e),(4,0x84944934924,0xd8023b8c0001287c1681a15206c321cf3a360d1b7c900b20003fbf6ee206580215f0000c1b890e3580509d384477499c0004d5b812),(4,0x884484384284,0x3651b3fc000419ca6658207c866981bcf61fadb04f0aaed487f9aa9d5643479c074dbd80014dfc08c00cfe9f06),(4,0x407307207007,0xce3c58011c380001c4f7918013872b36d99b58980b2afa104008dbd0f13205ebc0032cbe28800673e000428f2a),(4,0x327227027707,0x10d9ebc3adc4d8821fcd9a62c69ed30081f899266e00034cafe2d063afe001835ce9bb014158f9801b76e),(4,0x237037727427,0x496091bdca283166c7587700007a1bcc43158a5e866db1106f1a2836000ae32f630a06227e8d92),(4,0x47737437337,0x61517c00629e00015bbe268367a574bc8364db600feb7b8580a75cc0d51271ac0d8280ca36000a13a19221187131ba3c6266be006295d4e),(4,0x747447347247,0x11044b0a7e32001e49ed9360071aff0456d18336a044d30732db6d18871b5e52c0001b47614d819ae6c0a),(4,0x477377277077,0x1b726c0c2c3c00076574a60a34fd89abbe872a484aeb68c1241ecda3dd7e909180094ffae),(1,0x777,0x6d01e783d29613f3f7a)]),(2097160,[(1,0x987,0x200077aff4c0124bdb06)]),(2523144,[(4,0x907985981980,0x6081836c4dbf9cccdb6075b7fd04462c436ed9800f3479a6add03002617b86),(4,0x87977957917,0x1801736a790a02e9dfc0010e3dba6d9242def01d393d68803f190d96c00221f2484b54c00611ccd82273dba),(4,0x887787587187,0x136d91cbb010476312306e69c00093b85685385ebdad1b91936fdc006b93b4109b002345f84db6dca)]),(2396168,[(1,0x987,0x1b6006b87e4db6c9e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(2265096,[(4,0x907985981980,0x1b328fbc87c71d0a6e429f101b66d86410005a5f8336d421f26d995d70e473600a514f86),(4,0x87977957917,0x184b858012d26826db261fa300e57b18b0092bc6f2800016cf99b01a9c9be6cd808441d067110ff78de),(4,0x887787587187,0x8841a570010f8e16906c59b7af5c2c0010bb9836011913c1ca0e30c00a46af366d8fd529f59041d8fb46)]),(2408456,[(4,0x907984981980,0x36e4e18ae8f5b657bdbdb741026437788da3480cfa185cc091000871edddb620bb2e86),(4,0x87977947917,0x6c00df0bd5b6004b31ee9851f7c09ba4807ece236f51c9f3286045516c4a),(4,0x887787487187,0xcc088321ce89e7601e1b4629234b7f79b320000757e88ffbcd160c6a98001e9b81262b837deb6c575e79f0a)]),(2506760,[(4,0x907984981980,0x11c3c2909f6005aba72a1806365d85510c6fdb43de94b7c03e1cc04c370746cc4300030979320c006e77ba),(4,0x87977947917,0x2000e6ef814000212f46230000709f021800b72f14430037fdff60ccb20000f77c53161979a141b08c2c4e26),(4,0x887787487187,0x304165840ab0c62d738000a9fcccdb6e8d80655d04cc0185f4122e4f200e724f9d36c2239a7e04992)]),(2277384,[(4,0x950940910900,0x181babc0004c37b98296580060d68d5321b87fd721f182bc600533d8e4c3e35f21b5088c00059ff83087f3982),(4,0x580480180080,0x236df2c03071cecc231f00274f7c1704f008bd5d2c2db3007d3c2d83cb9c001caf4766dbb305cfed82),(4,0x941911901880,0x1005799f61a15746c16db96db600debc0008ebe8443640af5aa9a0227ab8000551fecdbf0d3fd83a),(4,0x481181081951,0x80489fabc4db8621ac1fd1cc460844178536d54afe800c5c27e5307fbd8001fe6fd30d9a),(4,0x914904881581,0x400c7bc00088afc1a000040b7e69b00560cc216dcc45123ef4260ecd7ed8800a80bfca9802f83c86c00e1f7a2),(4,0x184084954944,0x4d9516bc002f7f30c580312fd35d36d826d9c7e784e744e1cc0008fbfd920dbf490fd94e0015d1f2a98069a70a),(4,0x905884584484,0x283018ece9a4605310fd6070278000882f06408a8f7221b628c003a6bdd130002987c2),(4,0x85955945915,0x6007b5c004fbe734ec61bf200907d843987a87d91b4c111f9010ff02),(4,0x885585485185,0x800d82e936c004b11f8b36d8a40033a9f334c0d804debd91b60f365b25f440bb980a3980019e7356),(4,0x507407107007,0x6003b560016ff2a4602a2f1fb73054cf00014a7cb6c28fa3dba685f30ef4218250fba4db001b34bc1da000483f96),(4,0x417117017707,0x10878ec30dee670000caba930531f90a0024f5800289b625141b6200b61f6a986b95de00007ebfd6db66),(4,0x147047717517,0x4d80769f30bcad12a1517db11153278d8aa71cc88d90a2346dd37aa3a1c0055cee8e460d82),(4,0x57747547447,0x120000cb3f2b6c096fe666db62483789b6f0db26b37801e1abd4c46fcdb009f0f406),(4,0x757557457157,0x50783000458fbf5028c7b001119fdcd336932ec44029e3a3676c23836b75573b118000308fc086000c16fc2),(4,0x577477177077,0x1c7f3b4a0002f9f7e849ae8000204f02303e9f610a6af311ff816d80656f5f89814e09a302306),(1,0x777,0x10bf7b8023cb7293d6)]),(2392584,[(1,0x987,0x141b0ee2179d2229afe744a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(2261512,[(4,0x907985981980,0x82387e60cdb70843612c509d296d0550139e34c2237e92817ab30040bdc0a23eeb0008d321988c066a780006dbf76),(4,0x87977957917,0x40ff3f003766fc1800263fe8a600b2b69450004c1e001b17fc511b38419c830621b446d8066ee78a),(4,0x887787587187,0xa0da28044e8d60d4c8c7961657ef4adb6ef36d138c149ef30256275230f1615c4f4a)]),(2363912,[(1,0x987,0xd29e5395a879863e0dc192)]),(2134536,[(1,0x987,0x268701977991a09e0be0005dbd84a)]),(2376200,[(4,0x907984981980,0x1a86aa361b001d5f374dc804cbf300011ff68903906c510c002e7c0001fef76c0853acc11d86c0e65804cc2e36),(4,0x87977947917,0x812cbc0094fa4a04b1d00011ac7eb3032e7b0004fafee886d536190bbfd04d8075bd7ec9b04d30c001403cc10803c0dc0e),(4,0x887787487187,0x2001b6979a8003e24f24d38618e06302eb037286c3c92b7f0261850d70758861180ae1052)]),(2146824,[(4,0x907984981980,0x126a0ff7bd430fe7ac4364810001749f230f731800249d011806077fd82b011d2),(4,0x87977947917,0x230160720c1ef487d980014a75226af30c36c361c8a9ff2b286dbc50c0f7a580016eba0398126bf00015dbd4d036c16eb8da1a),(4,0x887787487187,0x62b2346a918817ef859e1391cc000679b00dd024c4de741003513bc8039e2686995a4bd043bb8003cc7a2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(2245128,[(4,0x907984981980,0x46748f62723301b323d9260d85edc1b68f4a1e464db64b71743948c3cda9b032a7fb16),(4,0x87977947917,0x3641ccd43000409b445b6d9364be8b4023661120173a33ccd80c24e849b686c031cf42),(4,0x887787487187,0x46d91b00016c3e098541640000da3f810d531505a31320001d39e4cdbd4dfa)]),(2098696,[(4,0x907983981980,0x6c44a1574a9d74600bffe24d9d43cc006367b0468000b3f61d50dba6d84679e612e90601dee6000118f03081b67945dcde2),(4,0x87977937917,0x6006f18001b1751820cfb6c900920f6da9b6000e23f8b1191858673b69c24ca5b308360233a61012),(4,0x887787387187,0x191613000eab3034a0004297ca236d0db7a9b6d536d8a110f366b00ca9ec5a)]),(2197000,[(4,0x907983981980,0x3047fe00e0a5fd66c00046878a55c4c01d7ee3012db619b04372108c3c7c8c000b3ff136c01bb7fd8a46001fb7bf6),(4,0x87977937917,0x19119b02d1dc000b573074607cc4c0ab3f6d5cb01b005dce94d806e3c001bdf46b3cda18300085e349624001600b3097e),(4,0x887787387187,0x653ec440628e8f0fd2e669842e56001411f5a98000c8afa4c14afc0015d87c936d930208fb2100007b77ca)]),(2524680,[(4,0x950930910900,0x46db88c0e2ffc2e906cacaf3e7c82193d1e3360092bd009b768b3f500019e7d9b6dfa),(4,0x580380180080,0x40036e9e0ec903f4d8021d7f550c084d6503a4d8050ff66906c3a02fbd8173a097599dc8236f9e),(4,0x931911901880,0x801a0fb60a84123126e54c0116fb04e8dba46bff8022bf9abb6dbc520db60a5f3da33535e73a6),(4,0x381181081951,0x5539803d77600d9184ac00c015e35348618f64375b2390c239813cf2d865436e52d773e7e),(4,0x913903881581,0x36db736e6c791f5f210d301a6c75e8280008a179b986d926c0011abfec431137df43579836ee),(4,0x183083953933,0x4044dd1b75b0385fde54841c807cc5eec1cc039470002e4ee4d89b75e610db010d7ec643651600497e55aa6),(4,0x905883583383,0xfb79b275d0b00aa9a3b69b6a23000db7e4886c028aa79097b9b668b3a78040e478a21e2),(4,0x85955935915,0x675e74401257a21cc5c1b60444146e0643b64031ed93e06842a470017706c22629c7d1d08003f47ba),(4,0x885585385185,0x140479f823dd61f064142147fa36ec90016f7e000537f4605e39a3e736002f37d91b6f93050d5c00b6ce9360080fa32),(4,0x507307107007,0x36c071e67df8fbdcc1bf4f2ee2fcdb338fee0066d6c1a331e8c1e9b0480812d8236d92),(4,0x317117017707,0x1000096be060d253813600f0d77acb78071f5eddcdbf66c00c62fc130db0582d66703e),(4,0x137037717517,0x11b60020c3fed5013b9f609b6d99048ff32c44568e5cc3445f49a43cac3b069b6c001593f75b6dda),(4,0x57737537337,0x189b3c7d9043066db6c040043d0f848c019f700020ded0c0032b0e6128f3180aab840061ac63c0002a67a2),(4,0x757557357157,0xa009cf3ad205b03e80001ddbe19c1b60001c9ff88c08de0e307a60bf7b06223749b00b0cbe86047edd80a),(4,0x577377177077,0x503212c746442166db6000b527b18e0a3dd3209917cde34c52c2766049e826640c00a212e0230c3cbb0ce),(1,0x777,0x18375346dfa)]),(2397704,[(4,0x907983981980,0x1800531f8c4310bbe15cad07a1d41b4100856e001837314d0463ab600106f3a50038878002a6bfe8a5f5000088bc9a6003cb7fd5e),(4,0x87977937917,0x1b2ef1cfc898027f38536c0ac897901b6db54c00d55f576c049f7d804d33330148417f4a),(4,0x887787387187,0x4305b6de54c3ff6072bdefd119fe8f8c0a697959a62906dd2688a12fd4208dba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(2266632,[(4,0x950930910900,0x100f93470a1b6000ccbe188dc189dfe0088acc1ab4c0821d02b540d730004a27cd305fdccc18d22),(4,0x580380180080,0x427c001615e46c00c6cbeccdbb7d18080f306e1236fddb63aedde74b4d802975b146c16800ef0ec6),(4,0x931911901880,0x8625e64b95c356d000266f7ac40c385800441d20c894b002b9e9498231e0002159e86c000adb78a6db626e800007237b2),(4,0x381181081951,0x1b0046dd1c4000fc7c260229fedf94006a1c6e6c014487d0c0445980009d9da8bcfa83f36d82),(4,0x913903881581,0x23606db44e523bbc22002ac2f7536db924c950000491f35b00fe460002af722),(4,0x183083953933,0x40246fde221b34db0001faf1361e7a336112385439af52609e7bfb74ab8e015772a658c091f22),(4,0x905883583383,0x46043025fab6c002309f29b184b608167eb19c0a86174a1a3536d926db60db60026b2f26),(4,0x85955935915,0x3500003267d9c80207d1f316534003d6f45b6c0527a85a6181f24312e6f8de12036ccd8e4ee700010673a),(4,0x885585385185,0xc1e9b99be830002057c999866fdb6c111ae6888c180a95c0027f3816c001247d16081d9853db61b2),(4,0x507307107007,0x1809eaf666d9a6d94042fe01000c1af24a213c693c6cc1b72a801b37b76a1b66),(4,0x317117017707,0x500445e0022f7804cdc0260c60609b0150b21f9b00011ffe3f34c1e679d0c7eba3a02f294a76a84a31c006a1c0e),(4,0x137037717517,0x4002159e4ca002a07b7e3266cc1f08000b22dec8b2df80b0d17a1b6de2d08afce8d80c5b980a),(4,0x57737537337,0x465c80162d1b10222c8011f647e3282b352a8bf5c7000216e92836b0d4b93b0dbb21fc87ee),(4,0x757557357157,0x6f2e41b436c1250fb004f4f2830db00069ef9223d40725f000792d05c8c81e8f9b2),(4,0x577377177077,0x280012e4bc5428d0096f93d9b4c0db68482f9ba200681c0028e7734d84b8ffd28a68720daa606f645e896),(1,0x777,0x1cafd5bd1b62e)]),(2110984,[(4,0x907983981980,0x1b0000a85e8240d80001117c213ffcd88d939b6c36113ec6a6a85457adcc78dde000577ec602e7f62e),(4,0x87977937917,0x360accf343068174324d0017645fd07dbcdb766c1d07bd8134db6afcc01b0bac602eb76c12),(4,0x887787387187,0xd383302360db54e244002c07f644a015cd44e82500ac8ee54017a3bd6b6d988dea)]),(2209288,[(4,0x907983981980,0x14d5c003eabfddb6c1cdb0d4cd76b6c01e68e74c0689f000696f51acce002a497f09b6c02a97800139dc464e3fe46),(4,0x87977937917,0x3099fc0249ed855b6c5901c673c0001307c0a06242e7c090002e4f55b00fb839f8c8ff2010007c0e8db36),(4,0x887787387187,0x2606c0002e8f6532be7a5a8326e01d90cd1c2455b001c3b000342d353601b7df11480a5a51c4986006797dc2ca601d3f0a)]),(2409992,[(4,0x940930910900,0x18aa73b8da0431f2f1b30d8bec0e02fb76142f3b69c288ef9e348d81df957401182),(4,0x480380180080,0x2111d80eacbee94db78c98a10c009d5fd843406bcf89d986060b9e73f6),(4,0x931911901880,0x6c001927b8800b3321b26d8642dbdcc6db34605f484d1b1b300c8af721189748e3702e4d41bf6),(4,0x381181081941,0x4003f1ed09039a31a8ea0007005fc1db01412fd4886803fce9cad0006b9ef93601ad39e3c6076c22),(4,0x913903881481,0x180b8b7b6240c1c281fb526e446f51c011bf9bf0200e9721be7cdb01779f81414000012c792),(4,0x183083943933,0x2603a92ef280051bb08a6fd2028b93000245ea73032abee5b609d5e9f9b36c00539fdadb26),(4,0x904883483383,0x1b5f8c790cdb0eb4c0087f99a6c004af47db1f98721c9b605c7fd7c4cfd6fe00d0487f5126be6f920d481c4e),(4,0x84944934914,0x181667d03134c536d8320b94f31e0bc0114b46ce4001018791b0070747db1da2e6d5b40d9a7c002ccd1a2),(4,0x884484384184,0x36121e6001f37449a649b020f447a9001539f6a9b2834372047c125d09b6f9987dc016cb000173ec52),(4,0x407307107007,0xd868647caedb8610036ac6f828d8221b3cddac00085bb1436f52033cdc8b5b464e),(4,0x317117017707,0x64560084b47e603e9f4126db5260043fa534a071b61c2e6db466d8002dd7e1a6006d9ecde),(4,0x137037717417,0x980107ff66d0008a7af06308e00419e3ec280001fafa49b00691ff8ba1a2957273330378b1f6a10d82),(4,0x47737437337,0x6b000018d9e66db00c12a1d09b0215f8004e4f12e4090f373a61b55b729b60462eaef180069da52),(4,0x747447347147,0x30318f001025c010c19c54ddccc82536b1c46db40d808c00088398125001205cc019c1340967a5c805dbed91b01d686c02),(4,0x477377177077,0x9b6d4db1706bf4bcc32ca5ed0c3401c0030472adb4ec9ce15b2127c712501265d1b0a007002e4f3a),(1,0x777,0x4c1355df80d8061e3eb6)]),(2508296,[(4,0x940930910900,0x1b36801f4721819e3800a328f1648300067feae6e5cd9d132d1e0800356d8f54301ed9760536dcbe),(4,0x480380180080,0x1b605e7800cd3fd02fa690000159ff50861063ef610daa4c42d80009d7c0db0dcdf9d0a60005917b436001589fc6),(4,0x931911901880,0x5dce729b14e18fa7336c00e4fffcc00c3fa90b5b46dddb6fd320fcc41360ca06311c0096af02),(4,0x381181081941,0x2483980022af630494f8002149e4cdb600ba0a7d92372843000cabc5209ba50e466b16c48dbfd866),(4,0x913903881481,0x16006d1c901d068ff622ced77a399044c80027a4fa230ceffd866306804ca678cdbf5055aed0304daa),(4,0x183083943933,0x2fee400185ffd2010fbbdb56647f7c00518e11536e0024d3fe4e6d8999abdc88026833f290000294f74803fb1cc1c2),(4,0x904883483383,0x200093c3c880678f769b60e5c13fe0e1addebb0e8fee8018fd840f84053c7000515b12a646d8038e1800062fcee),(4,0x84944934914,0x4db625b6cf802c7601d11a181727899b6e460c0f93d80002e4ff79a1c5e006c0e6285e8080cef7ea72a),(4,0x884484384184,0x2d5e005db2f89407712f7a4600d2cbf94300eccee66e630edc76a0edb6d800036ffa44600163de6202ee7cd92),(4,0x407307107007,0x1b2bc10fc2c8c002b079210c00e2f43a99806774fed20002b2fd5d08eb600fb3dac4f5e6c50f1bd41b1f4fa5f1a),(4,0x317117017707,0x24b797da3c58120b502498007cefdcc048dfb945e370000a38f6236125e0f1a6c603cae431486d844d1672a),(4,0x137037717417,0x36003373e2c8dc26e816e00c0014bdc8cdb4459ff9a1b004f7c0011f3b13061b25c0a1436c42),(4,0x47737437337,0x1b6db53020ced4c1992f00010bbe8a005a0fa536d805f86013539c260163b5f110c474cf3006),(4,0x747447347147,0x36d8000452fe370366a07126c8aa0dc00024ed29b600f3af7d24de1b6001b9bc19b172ef3000102b916c0426967f2),(4,0x477377177077,0x18577de8f4db001be6fc94c0ff6fcc013000407d6888761815d73fb87c40007e41ecf9b03ebcb3d1b28306),(1,0x777,0x182d2af46c604231e101a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(2278920,[(4,0x400300100000,0x6c0044cfd888001ecefc4d80534f00043e3463602f0fbd4d8dcc1c00b947b0ec2007219a208a5fa832086d82),(4,0x310110010500,0x160623657d250025dfb04d8fbffc0039bf983980e27ed8a6201c3000425d24d92271761914302e94e00032e71a),(4,0x130030510410,0x306dae19b1b1cd6c63a3d543786234b30846001271ec16cd09c3c0c9b536d8a),(4,0x40530430330,0x4016ffbfec5a7700878e64db6906bace766001c62d86730410f000b3bfc3080011bafe2880032efe1440c04b9f000205744a),(4,0x540440340140,0x1b03ba580024af198ba4f36f53308b5b3af6b1039a36f9e83063f001c64f81990059bbd8964408fe99f72),(4,0x450350150050,0x1b516b0cdac80000aefd13682a616000185e866db629b001f40f836dbd507fcec00004aaf1541b6ae),(4,0x301101001550,0x1120298f868ed02ad1fef9cdb6d8d83124ae44db000301f9b6d0496cdb0f9512572f32d82263d4e),(4,0x111011501401,0x36600bc95730f0a0610b40ae952726db608ca2c020deb72000607f09b0094fd8629015158ea6),(4,0x31511411311,0xdb0000fd7d8206dbc543624807a7b848b9cc59c3dd17759828d7b9236c15f61dcaf300a5b77a2),(4,0x531431331131,0x8c86b37026c6d919795cd90867f2e732d830270013af32880011d2ff10033def54d8008c27c5b60f048fdb2),(4,0x441341141041,0xdb210dcb9b0b1ecd1b0360253600106720c16db9118000a53e1936e040364d8006f5fb072),(4,0x351151051541,0x1b600cbce78081ec0293c86693749967803182ec48db140bd17a8324db0283205138f8000ae5a4a),(4,0x103003551451,0x6c00989b0a6c01c4fb45360025cdfeb61541e0022bdb16db6c6bd4fe806c04a05bf53010ff800032af76db0047bf42),(4,0x13503403303,0x149fcd88436001117b44bcae6000c023c8c17e7c003a5ef66129bdb2363305d7c89003c6dbf88db0131dd816),(4,0x513413313113,0x46ad300230fb04d88766c251af7e60acd101485e3009b0002a53f530101853d39e91a02adba192),(4,0x433333133033,0x200c2afdcaa0ca00c7b83004ecc20682a2fdb0da2ef3601303f5fc0078d67f3b00a243e0e24ae8c961b46),(4,0x343143043533,0x737a00d54712db0a4b72fc29b600feb7c5c8059fc83a4a0b253c00a62ba18306288413ddfe2286c0074c47da),(4,0x153053543443,0x49074979ea0005dfa7b33631afcc388d89855cce64862cdb036d487ea9c23be49b4410d80029fdff6),(4,0x4553453353,0x36deaec093ebbad984e8fe0005b3de2800333580005b3da91800089be6b0d93102b77d800bea3f6486010475ff2),(4,0x504404304104,0x9b0009bc5f452ff801fee64c798f00575e10104fe600887993601de7b6c6dd3302b82f6e4d804ebfdf2),(4,0x414314114014,0x6d804a86df10c18000a23e92819a7b3081b9b9b02cbbbfe2c60043ce0008d3a9a0001bc7aa5abba0002717e4606a1a326),(4,0x334134034514,0x1b007d9c000eaf600c08087914db0283143f1b9926c34195ce612b344066850868ed68d1a8aee86),(4,0x144044534434,0x3c40f5fe0140014417fd220ff4383674078981183ec92282bbc0d1f2100b547c00055afd50c9c7cf2a),(4,0x54544444344,0x2005b3dee869fc8629b6236433015b03bd85eb032404a2384066281b5460017bbde1b6db36),(4,0x554454354154,0x6045de002449fd98315e4530007b5e2f46003b8bc588177ddcc42c8b8de4ad700df8d1f25801f868ae),(4,0x405305105005,0xc4579e002659cf46000ec0be4e460007703d0c0336b89cdb000319fec810dd30002f3e14d0981c71c0019e7356),(4,0x315115015505,0x453ce6a46c99f21313e0df5a4607d4eec341800156ef346009a41c0004ece250c07e8e66401363711b6002063e0e),(4,0x135035515415,0x40c2cf80117668ed0845654fb014d8001177a182617b74a6d911b6ec5e8b41480076dfb36),(4,0x45535435335,0x368d367c298112c70003a474a4e41891dec3b58530c028e6000509cc8c00b34e550d832369b5790647a79881d761aa),(4,0x545445345145,0x6db02b2cc1a22181ea2be13280679826c0874b610c0d40fdc32007dde264600240cfb6),(4,0x455355155055,0xd9c2469ca40c00600156bd891bd233ce00e69f726dba10d800bcfdfc4cc00039adfe36c0059ffa6),(1,0x555,0x10025df0980260f0002cb72a)]),(2392136,[(1,0x987,0x8d39ba5b6dca)]),(2261064,[(4,0x907985981980,0x9b00aa5decdb01faf000515fce46c002e4f85b72c506615df8168d1b0ccd80d4fd12b62a856003cc7a2a),(4,0x87977957917,0x18ae66007a7e6c646cf50f0416e8d056c76d5e82cd0f07a315006e5ed059b22a50b47360228b90a6),(4,0x887787587187,0x8581bb814096e500b300aa95841c6c0d96720291a88d800e1efd4d0c5d1e4321099a)]),(2363464,[(1,0x987,0x1861f79b2086d92)]),(2134088,[(1,0x987,0xdb5621b76)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List ExplicitEntry := [(2375752,[(4,0x907984981980,0x50d609d6ba6274fe96e62822e88596044c02867000326d2d300bcbef19b6cd09ff6a08905872),(4,0x87977947917,0x2609f378001f0e9e3ae8c00ddba3a88b6f3e76083dd8001116c3261a7bed9bb60047af94d857069e60253600167ec72),(4,0x887787487187,0x60fc2c86e2080cf9ef4372007dad05e25ed86c19401a5bd89b68a228d660dca0819cb44ba22)]),(2146376,[(4,0x907984981980,0x2329c8101187f3002b187ba6dd10045a7b94d894c07a0de45668000227fd72e7e6ce89ba00080ffd6),(4,0x87977947917,0x36d08c01697a81a50007c92f73600daba6b2008ed3d8490a780664da2a4a390c5b00a26d836),(4,0x887787487187,0x8005167b9118008a7fa3306c6e881157b481244014d44d148c89396d8f7c430384f7eb6d8a)]),(2244680,[(4,0x907984981980,0x6d80014c7c4d80075a7bb14000499bc882b56d1e24022af6e1b027afb64430b363a19ac0fc07d2df2076),(4,0x87977947917,0x83be1c0003b0ff4836cd50c2d6b082db21260587dd3c60db64db50461365f90f6),(4,0x887787487187,0x350f970144dd14e627778021a682db234b4e4158d02300263d8e4c0760fa41e93009f23a09f60cd061002)]),(2359880,[(1,0x987,0x60429f402cad802b47d6026)]),(2130504,[(1,0x987,0xca6c1b16b014cf000923e83a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
abbrev c10g10 : List ExplicitEntry := [(2101832,[(1,0x987,0x400e09f6018396)]),(2114120,[(4,0x907984981980,0x46db376d907246a314007ce692886c00cc7d0e60281c301dc820780243f507c5011539a83a),(4,0x87977947917,0x10495b609b68f8b639eed36011ff60c0cf3d8a0661066944d9a),(4,0x887787487187,0x6cde8c6d1184859a3c5354f03d8689198a08600b87d09e468d0bd6846d8a)]),(2393672,[(4,0x907983981980,0x18870600858d20f2980fa7a1aa690d641a02ac0dea06b6db6e9ed20f5880996c87aac0d03f1318400e),(4,0x87977937917,0xc00709faa98035297da2800091ff91b00b69bb08e6043936f1890388c078fcf6c2a),(4,0x887787387187,0xd43b02236013e8d153410214d35b00b832fa034dbe48ade01797a291400a9aea08601c8ba85a)]),(2262600,[(4,0x950930910900,0xa0c0074ff66da26d8350966da022690743186c1124f43d236d8a),(4,0x580380180080,0x802ca6c61b20230db665ccec3b8c36c840afcf8009aed159be139d983cbfd812),(4,0x931911901880,0x618e6004217bac0510968a980a397c82adb6e910d1e5768010dbc6a08402d41d460028dfb6),(4,0x381181081951,0x1431402b01f4f208c21850ab16921937000554f965831586dab10db25b08c47c83a),(4,0x913903881581,0x1b01a3f50236fdf24141ac0455ed509635073619e5d1e26db7480285fdb2),(4,0x183083953933,0x4cfc9001231cfd36008e2fc8c1107db948c0bdf74033008adef9305a4fe86b6da2),(4,0x905883583383,0xd80f219b5013600d018001bc692f276bd0dd6d90136da81001201cadd82324a),(4,0x85955935915,0xa0dd12000266f56d80489ba80b30036aefb721d0312f1b2000194f8b36dc9000a9fa87a),(4,0x885585385185,0x30e1b2a3d69cd30002d5f74c1c10c86e6db666c3233dc04c2bf5f4c4430002d9f8582006),(4,0x507307107007,0x180bfbec1040c9e9b646d933427e00a44f081cc6d1f240e48c0886e000fbba039a01202a),(4,0x317117017707,0x6c230811b013c7501421b6ce6843f70d39224bb0005ffbe6c8142d140016dfc000617fccc1b00b8df600e),(4,0x137037717517,0x50d36d92371ba188605003d02e603607b35b6d934c84b0d8a),(4,0x57737537337,0x1b6ecd0bd17cd25119e686f08011605a6281ccc2a9b6fca18a),(4,0x757557357157,0x60d931dd6ee046a84cc21c832c0810fcd9db5c73d201a11ec1226216cec3d6),(4,0x577377177077,0x1181940c005e3782c0316f41212cdee81a7660fd1ab7b001607bb10b301d472048a2cd18003bb7c1b6dda),(1,0x777,0xcc07a1a8d415d80ff61012)]),(2365000,[(4,0x907983981980,0xc191b61ae50bd011247a002d6b4802068d20d8000d3bf1f60b626d02246db350226e007dba1a),(4,0x87977937917,0x983107d0029ab202288c002a4b4336c94fdea029b00ade4f90b7b8406ca26100a61d319186a11b476),(4,0x887787387187,0x50c0220fd0a20088a3d9a62a59f64981e4b50044285ac29fcf9086ec8b9601576b05a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g10ok : ∀ e ∈ c10g10, c10valid e = true := c10good c10g10
abbrev c10g11 : List ExplicitEntry := [(2135624,[(4,0x907983981980,0xd800dc7e818235078cc03087dd26d4008f046101b8a0d926d1d3411290dd38800e0ce90e),(4,0x87977937917,0x1055fdd2cda6ceb6a02e64a5810270dc72049b6c4389d41c2407a343461364c2086),(4,0x887787387187,0x6c3003981c1a414180363ba2b9808783ec219826db7a63c27495105407507a802)]),(2463304,[(4,0x907983981980,0x1886b3ec8db609b6f4768c06c5c2066db011c3d86100821b40a9b61ac46c20d6800586f82),(4,0x87977937917,0x819587dd1870fab057474d826c6f00022f7ebb001d39a842622bd7606d601ac7e86c001ae3eaa8601b0fda36d82),(4,0x887787387187,0x4c8d80339730029074100008c1f0621b7c6db4624068016105086dfa)]),(2405960,[(4,0x907983981980,0x2185551840c6c03774d60a6601febed04aff2001d45fdeb1189012abdab11a006db56),(4,0x87977937917,0xd800920fb7906006521e69b000a9ffe6d943d27a6283510cc50a000fe0ff36),(4,0x887787387187,0xd4721fac30cb86022947350000647f2e64dc9ed8838f60288d8a43222)]),(2274888,[(4,0x950930910900,0x61b008abd7d0c980b1ecf6ec98f90d911b0051c1fa22f458039bcc1b248d5e41135063c54e8c791807b8ba3a),(4,0x580380180080,0x48331a6813948c00411f02060d980063dc873cd1087a3728209e2060005e7a7a6d8f9494d35e182cd182),(4,0x931911901880,0x13000a4cf4310000f80f04e0c033eddf0db7e980f60d8023629b6dbc306809a832),(4,0x381181081951,0x1b0309ee180e48190f1d3c08e2a740a4729b6c0174bf0165b90cb9e3b4c44002011f8cdb56),(4,0x913903881581,0x13fe011fea1446058db69ef36cd49f761cd2008a00547e804661d36162d6000fb7425b602190ba02),(4,0x183083953933,0x1b6c46f56d0fe566001229a11940346af474506e5604229bef5240df9434d305e57b96),(4,0x905883583383,0xc0450d7216a1bc7840008efbd1c43eda3364d806dfa314da7899ea0425c6400124fbb6),(4,0x85955935915,0x6d89a9caf408430005f4f06db6d61ff68b86720691b00162cfb36da02e9ce827308d0e726dda),(4,0x885585385185,0xc487bd8001e7f8ab71e8c002f3fc4b632e7fd4345f0dc1800e937c14da9d5ffac12884a8241b003a9b79a),(4,0x507307107007,0xa050a331c98633f65a104366e405a790d8a0dbba6d81b00bf4636d80282bce816),(4,0x317117017707,0x668c3e401001265f24c34e0e726188da044c96ea2f46db62e60524df62b6dba),(4,0x137037717517,0x11b6cc10028dd81476a701262e8d6c0451f305a6c01a02de2db6dba1a1780217fd0326d1e),(4,0x57737537337,0x1012f01a2188923a426db2239e469c703abab9cb9b005348f645007b93df26d800424fa246df2),(4,0x757557357157,0x4001faa3e1a016f750b610d91b729b0299eb905736c2162b7a032310384d1b56),(4,0x577377177077,0x1b071fba370c286138e48c2017ec8038e1a112145d8ea81e889f80b4f503040080d0d08c013568c13001dfacf17e),(1,0x777,0x283406c6c9b001f8d1b06)]),(2377288,[(4,0x940930910900,0x2ee660f5f2370c436d8dbb4c38c4688006c0a0c686e21802054f8298007e77ba),(4,0x480380180080,0x1b0432b00103da00aa7b00a51ea16d37808ee16848864862835c066259f90e536d14300a76be4e),(4,0x931911901880,0x36c4faffa38c81d4ef80065168c88c13551d2560ee750d48000b5bd8d8042538418982507d02db0033ef412),(4,0x381181081941,0x61b766c04c7ec9f3008fe7b44c0084b3064843761c13ce10b600843be06df2),(4,0x913903881481,0x180d49c0029ab491c1452200284eb039b1ffdfd86ecc0d69800b4f9836db9688dba03d3f402),(4,0x183083943933,0x1b6006ebbe59b7400c377fd04a4db24dd26d9a9b6a4e4abd2dcc12c0c0044fd4299bdfe),(4,0x904883483383,0x86cfccd7a39b6cd986de4bd8a405bfd80001863e910db24a1321ba4e1d81b8f001b4f402),(4,0x84944934914,0xd479b6dea9b608517a80a2605a3011e66b05ac213e76b028144246100a),(4,0x884484384184,0x60d85790910000e97d54d800b03dc2db66cb8db14cdb24248e0191f20c6199643e6),(4,0x407307107007,0x81036903f2fa8022790f4a4cc110ea7a00db37e604be5e826db6e91800d817b9b64d838ba2a),(4,0x317117017707,0x60445edf2d80968c001e36889805e7d410db6d90405eb0ec31f6db64a2b80007e3cd981547301a),(4,0x137037717417,0x36d80a82d1d6a1c223629a154658d119b689b65436d4d80092be4e),(4,0x47737437337,0x1b6d8c080f218a6a00709a000463e0e260746ee966d45fed15c60e809b6dd2),(4,0x747447347147,0x41affed99206fd900c9b001546d0418116fa1220326f80107390f9a0704d0a1fe460040afb14a022a),(4,0x477377177077,0x1304b92c0015db619a7888db430c91b1898a010a0003106105a9a62a1ec15102b9b2),(1,0x777,0x4009ee6504b5406dba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g11ok : ∀ e ∈ c10g11, c10valid e = true := c10good c10g11
abbrev c10g12 : List ExplicitEntry := [(2147912,[(4,0x940930910900,0x270f00db3a11c5e7cc1301ceba3cca0c9908bf3376db003fa686962b21b70c409e065ffd8f6),(4,0x480380180080,0x360d3e3690465306fa80b300545f90c10dca9b6e5a7c9806a18003f5a318148da81a),(4,0x931911901880,0xd80082cbe5d9e1ab8006d3a42600af43d8a20037dfa3b14036e746f5c2af3c00bd2d4093282b60014afd8a),(4,0x381181081941,0x8db7c80f53a404c951f464940054d1d421c700433fe5022c02c93a8226c24e5e8fd808bb5046),(4,0x913903881481,0x4c4f006f5fbc280a35fda422043a1b6e8cb7d853125ec2ac3b5f800fa7a09cc3b6d816afb08301de780032dff6),(4,0x183083943933,0x30160600216d40920553b6868a0da2c0b7f46a9c1a439308070ecb414d405dd1a5828e896),(4,0x904883483383,0x813efdb411d362f09c87ec832c1ea601176c41b6d16db60066c78a82bc9e00626e101a),(4,0x84944934914,0x1009fbdbc1836c03e879fcd20db16a1eb1016caf2026c064d0beccf07a49c1b013cac000893426),(4,0x884484384184,0x17c35064d000c8df629b6dba583f29e00047fb0ea32e1e9421b00d07344534819d052),(4,0x407307107007,0x1b6d8c31f4f4e74cd87a177f20a38d68dc269004500e27d3414a1b858360014a7ba),(4,0x317117017707,0x4c0d355c20526d1cdb1412afcf536da8af373649048226001dc5eae),(4,0x137037717417,0x1386c18044f133476db689ea8aeb0004d4d1920323b6081499697f21826d9a6c3563a0c9800779fce),(4,0x47737437337,0x9b0733ebd904b464808a06b9ed960c00905fb3ce4caf761cc1733d14cdb321bafe505a),(4,0x747447347147,0x19050122c370366101d5037d06238790936002ba5f89b6488f7c02c6f361084f725eff01fe),(4,0x477377177077,0x36d4c9507e405200903be24c126ed400665750153003aad2d008ffde2),(1,0x777,0x34d0652643a6)]),(2475592,[(4,0x940930910900,0x201a86d011b66a41801fafe0db00d24698e6db6430e9a0efac00e7da7986c06d276c4a),(4,0x480380180080,0xa4f80025e1f0e800b118001d5684e21b7a96a3c835cdb764918c369ad31646bd858509b000172f8a),(4,0x931911901880,0x118000fefa33c2f80167fb24db6a647cd311b7f3336012b3a01040db35b21277a42),(4,0x381181081941,0x90003e9c0007eb49100134dd4051101e1996b300232e8f3407f9b02d65a42987acdb980d149f3d501052),(4,0x913903881481,0x71c7a1b05b6d5306f1e007e6fdcc0a51f327cdb11001a9de40908702bbe8d6),(4,0x183083943933,0x400b77afa2b0bb21b564c86c630141ed214d819137440743330346d941c6dbe6),(4,0x904883483383,0x17f3a3036026ae40d9b606da244c56dbc45084e975ba081036da2),(4,0x84944934914,0x1d54c010265000c000917e5304ae69208000be75054794b802ea3a00576d1e2741dbebc0061536111b374386),(4,0x884484384184,0xd2d80655a41866219b4767f7ed1ddb020267283d8100186005d31e68436c5604c1a812),(4,0x407307107007,0x26da89baf003fee5053080266fb436d82a086b1a2ac028d5c84a23600c0eea00f8c91a316),(4,0x317117017707,0x21115323d864d94fae9ac1af0804613db0de7c0041cfbf66c184c9e98600dfc6c2a46daa90c1a862),(4,0x137037717417,0x980a52f405c1efe5840cd880491f7482303003096c426dbb280153a6500a601280e9a6ccba53d872),(4,0x47737437337,0x13ffb6c4c098350c53601557d824abe0104f60d88a3d1d9c094f1e6a8846d800883ed8a),(4,0x747447347147,0xda063011c8111a4015033c1d83a36002c17fea41b001e9fc5278c55ae6f96c003a57aa),(4,0x477377177077,0x118d315650224068b1b12980266f68b8246e9c2034436002659f0c431ec8e9a4128858314083d0e886),(1,0x777,0x8010c1f283cd801e9fd93e)]),(2246216,[(4,0x940930910900,0x3608dd69a02db37cc0580db048501b9a309ffca012066c6c024041e89e9f4591801996fa2),(4,0x480380180080,0x2810c489064cc04d45e42cdb66cdb007f8dc84a6deba41b436db26),(4,0x931911901880,0xc1864cf2d42c9a261b60d00a7ce504b08037373626d802298bcd94180c275e86584b17c2026),(4,0x381181081941,0x804badfd0d80112dfa86cde013d8f6124600fd7b04ca104db466c03059d02f45c6f281aa),(4,0x913903881481,0x607cf4f20f36d200c20a00d1abd08c0524f62e20400ac00195682b69cfae67a0136dabd06dd2),(4,0x183083943933,0x368437e00124ba18a1a3118029077c39000567be9e607d7b000567d2c43021f5cc0d19b00ada1a822603dbba02),(4,0x904883483383,0x241ba6406409800963a09236000b67c021da6c004ecf5364913979004db4787f2046026a7b76),(4,0x84944934914,0x260445e00275fd546003ae8ff64c03eeea0ab6c0625f746b3015dd9ed952fd0c1cd80366f6ac8054fd8004a3a72),(4,0x884484384184,0x20003ddf03c72d2f61c26db6f060d8756b480d98e9efedd3a8629856838018bfd8f4f60c4e5ec42),(4,0x407307107007,0x3064ce505141b6fd30d8ee00344390c58855bd01204ffe280ed2000203ea08e6c000e8fea6a19e),(4,0x317117017707,0x27f737aa86e14004f73e0d914e73455a0dda608a139eea0cd88089574130353e6502a),(4,0x137037717417,0xdb010089fd8006e4f348210fe60623424fdd60961001b323d8943015839d15fa6a2377900140003f1e8e),(4,0x47737437337,0x40089b9f0e6d810f55e1053183c192d3b0c42da000d9bf7488c0c002e8f8736dfa824ddedba),(4,0x747447347147,0xc8ac1a3036d9d147fa3b4801a6ba851833df43166e810059d14c3719af00120db08b6025bf7200214f20df2),(4,0x477377177077,0x300c4a39e2464908a6e51763d048180c00f7ffe622c25e29ef0024547b866145a),(1,0x777,0x30001bc7bb0402e)]),(2359432,[(4,0x907982981980,0x3508edb7a88006f79bc148372f9b60b9487a28470f364281b766dc2),(4,0x87977927917,0xd8ccc79d08b0637f42a78544b780006a1dec7a1f809ae0b6254c007cf800081f4b2d43a3a205c18e8db080153fdc2),(4,0x887787287187,0xf1640cf46086d8b1000e2af7661b364c0077e2f45b0092e74267431713574236009262f82)]),(2130056,[(4,0x907982981980,0xdb6f8db06cf66929904cd1ec0c305bcc99419a074d80b9bec326d907c26fbd805b61685d740a),(4,0x87977927917,0x1a684a1d409232851050022027ec87a466cdb6da08852045a83a),(4,0x887787287187,0x3600abdbd92c39f600a13cd94d91b07d03840291428eab802925d4014c0d855de7080925a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g12ok : ∀ e ∈ c10g12, c10valid e = true := c10good c10g12
abbrev c10g13 : List ExplicitEntry := [(2101384,[(4,0x907982981980,0x3601bc9bda136c98de3800907e210dba6db609b141c9a4018049da386),(4,0x87977927917,0x1b6da88630979a233003b57b35853d360008e8d0dc21b55b01ae68cd40fb3a00899a),(4,0x887787287187,0x1b018578ff0602f36dd88d9b10d60a4dd26dd9b76e)]),(2429064,[(4,0x907982981980,0x132832c1a6b6c01597eddf3600ec7cf644134ab00097b4609231cd0906cd1086a30a0e9c6dbb6),(4,0x87977927917,0xc00088bf5360cccb580009534166c0070af928644f0ce7cec1e0fdb76c033ae9cc40000f1bd8c07d9d41a2),(4,0x887787287187,0xdb000427f489a4c015de8d94df88c1865df6dcd8006bcfdaa609ddf0002c0fcd30dca)]),(2400392,[(4,0x907982981980,0x1b6001927811bd7920df8647a026840d43146da26db78ac0484dc00c38e8b6),(4,0x87977927917,0xcf34004603e2b6174f35024c19ab8008934d582a4ea1098283d800617d0d904a402f0825983d7ba800800fae6c32),(4,0x887787287187,0x436dbc5b6c59b6440a1ccdc02a0be81136bee5e000aef487283a4b002fdb70831a00b31d9200a)]),(2171016,[(4,0x907982981980,0x1105a835360164f17ca6d9b6db5543600ef6e780a1361ba28020d36dfa),(4,0x87977927917,0x1a6e5b6dbc623a36c01cbf7ec9b72b6007e2b7ab285009b6c007297bd6),(4,0x887787287187,0x2c02a2fe00059c3f1db6e9823877b09720043d35e0f98758fb7c62dc350066d80606fd81a600020f3e9e)]),(2269320,[(4,0x950920910900,0x63eeb90251bf4996e86c6157f800aa39044dbb38323f97c860a1197c207282056d3f4b6),(4,0x580280180080,0x28003146fc1002fdd874c0238fedc46068c19139d00002c0f730d89b4168298605fd0a65230ed002),(4,0x921911901880,0x410c9862c39ba29268d0c8399aba3540e2de00353bc2ec534d70006396c624004c1bfcf99127c0019e7fa),(4,0x281181081951,0x1205c023a3415b6f1201fa5a214bf4370920214769f61104c6680002e5f145036a6da2),(4,0x912902881581,0x807386000a2b6016a394db1b6c05accd01cc00c57a10db24c13370016af2026dda),(4,0x182082952922,0x6d86d00bda0255ee0003f1f888c30023940e6d8047edfdd368230b9e88db2dbbce828773edb62c853b0dd2),(4,0x905882582282,0x10255fd9b460117b7c5f30fb7f0038e1ca0e11802021ff460db70a01087c83a0fefb457fe4f428d3b8003cef76),(4,0x85955925915,0x6db236db1672df8b8004ad6580ec01f19d3930118740699b2286c8c024af44a),(4,0x885585285185,0x23666da013347a06cd93c880ee0c936c003dc9e8891dedb27a6db080157f6c12),(4,0x507207107007,0x136c000e9af836db14db60002557a986d8075487e098df568e0c3e86007edb02980cd4d428470e6d82),(4,0x217117017707,0x28001a103c44fdd000128fba48000c42f440236e94d430158a3781810a348182a8605403504186dfa),(4,0x127027717517,0x3683a7e19c24db62bff97f1bca02965e000aa39d0402111d254d5ac1b6acc09e3a4a6000656fc2),(4,0x57727527227,0x23463081b463648d5ed0da1ab2f219adbc4c843bc000511eedb02eaac001e25a1a6c07a9c0028ad0438182),(4,0x757557257157,0x200c1b98b40e477b5500773800445c8f4e9300062cff37716f29dc053787cb96909b06),(4,0x577277177077,0xc122abd1278fc5cd1d2636abc80d360079e3f130493da026ccde33681144036dba),(1,0x777,0x26004e2fb3718300f2bfa12)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g13ok : ∀ e ∈ c10g13, c10valid e = true := c10good c10g13
abbrev c10g14 : List ExplicitEntry := [(2113672,[(4,0x940920910900,0x8c2759c00345b50136079b600142e8ee601609d126d800df33e8cd80041a7be0b2bc01bdfb148db6c5068d8d8ba3a),(4,0x480280180080,0x3020574a36d82600e97b53a5d18006283fae615713000af9e90d83600258fb4408a799404b6c00775fb2),(4,0x921911901880,0x1b6fcd80748f904a50d9b6dba4d5068e7a73c2c00109740a4c0104bfe4db6dba),(4,0x281181081941,0x300ffafb4543000254fc66c8e1b1160f5078603fc4000e3fd020024a700020cd11101016e411db00344bfb2),(4,0x912902881481,0x42387c006ac6c2201177bc4c003fb9849862401726f4dbf42002681d10a307307000d34c2006),(4,0x182082942922,0x10048cf50236d922f29802c2ba1cc1649f769b0220bc20150c8cd30ce3d1d229be43000298792),(4,0x904882482282,0xc024f7940460ab48e8373611e8bd8941c32657750472252db35cf3f98a3357e820982),(4,0x84944924914,0x8db313ae8001a77fe3c8035c760861801a7fda26c0028bdec4600b3fc000e09f64140006bb5bf4f071c2f301a),(4,0x884484284184,0x1b6db25b60051efc6466bc02d376c11b6c136c1c2ca68ee681ca46013bb8410b6db2),(4,0x407207107007,0xa017cf360236006c08f54d8001f8f036036265fe2600c0f5810db00fc324086d905b060007427da),(4,0x217117017707,0x218023034636682140b0a3da0834026b5c0050ba026d801573de46d1e02c016ba9d8e6c00419e2b06f57218a),(4,0x127027717417,0x50019cffb630c83d140c510fbf7941b6ed980308f6c4d0ef6f9a3a6dd984d26a00e),(4,0x47727427227,0x100696f6c6415eabad814db236f5313edb9045842bbc3da0e4460567bfd08d816bb07f67e),(4,0x747447247147,0x1882a6fed89c14b7bf6988c1802ad6c62500003b2bed26db8698269bac1ad7a3a),(4,0x477277177077,0x9cc0daa13a879493460deeffa81a6d89b0033bcf44a1b0800bf0d354d8005967d846032ad6c62),(1,0x777,0x4842646d7605a6db2)]),(2441352,[(4,0x940920910900,0x460011ffdadb0d96f48ae8e8be7db90aa3d806842c2074dd5c03c4b405b01f3fb6fd4db0008513fcd83414cda1a),(4,0x480280180080,0x30e9fe874a1b500b0106a0c9b43b23000fb7446631d8024a7611321b09fbf39a1bc80303b800482fbdcc2e278006adf6d0005c6f86),(4,0x921911901880,0xa1b0224f706db6e8284d860d825c2c2037141b2590c1b770e1023388ee360026e4d19612c6c02),(4,0x281181081941,0x2fef4378693d2759400988181308f41050a00ae614d8348db4680e067001159a221106f86f12db12f983b06e),(4,0x912902881481,0x40d8933728006475fa0d70e005f3cd9202d1e430586dbd66811660e86a90d83856fa4a),(4,0x182082942922,0xdb00896c00107ba3ada6289068ac7db1e6db6db24db626dda11764000240f7536df472e),(4,0x904882482282,0x1101c2df66a6007b3d3d26022e663dd6c0afa7080d820006f1723c20712fd55e4109b6022149bd59b000107fdde),(4,0x84944924914,0xd8010653d071ae87e9b0004c2f73620817d8a219dabee000267ed49d9b9fa4047bfb24c0065fba832),(4,0x884484284184,0x23688fef36e9b6d9aca239e8964837a98063b7454c1f2dbd89b00cb79e2),(4,0x407207107007,0x160c721ea1e6d8044a67e4cc182390a211ba140014244f736d8088c97b34d918db16),(4,0x217117017707,0x2c468c89c3c200027ae10022e37841a200a0aba0230c002e79e069b6296072000f1ef03222),(4,0x127027717417,0x213160c344f49b77800601b3076d1a5379d1b84c2e19801332ec3c9801163f83480765dded88c2edcf6d82),(4,0x47727427227,0x8c0003107dbd3bfe6cc4f674728600e375e89430007e5fa9820002eafa500ae2c0014d5b0cdb6001597ca),(4,0x747447247147,0x19429fed8478bdb221917c474f7605a17a1a21b072aded01184ad7403286cdb00037f7a2),(4,0x477277177077,0x203ea0073986b0290013ffbf43e1c86dd48e5803d0f300a84deb5076628a4c8709b7e980ccbd41ca),(1,0x777,0x48001c61fd2423cf9a1a)]),(2097800,[(4,0x907982981980,0x11aa54dfb0517a9a3b98088761b231e5630011fba022e3fa841b6ac1bef3604da2),(4,0x87977927917,0x230647dda31981526926a0ab408fe1ec94d03019cfa0a626032eb39f1b9862415bd290cfbc009096bfd6db36),(4,0x887787287187,0x19360abb08058285d1d2a1b7adb0013fbfdd315d2e621b57004cd9204338cf07c74076506c1e)]),(2425480,[(4,0x907982981980,0xd80134ff919e660d918600022af64d81bee0043fd02cdb25b6c136dd3643877306),(4,0x87977927917,0x46da26c14a5e0017c0e874d8069f60004f1e40536db2247dcc00058ff6db013ac7f66a40569bcc088b219a),(4,0x887787287187,0x80ca73c0f6c0bcfa3a6dbf6c0a1c0181374f4a193b6ed36432a421a6180449a1a)]),(2523784,[(4,0x950920910900,0xc301c136824a97840d800268fd330db1360006f1e0cd00d21f80045fe8c6d801c0e3cd9b00341d801000e87c802),(4,0x580280180080,0xd94456fd29000babd536cda038cee00085de8462109d6d3c82046d8a031fcd0536db136c001981eae),(4,0x921911901880,0x10c0a68f4436f01ba51a7a6400004a9f01a7bd8000477f769b03823bbf6340db961000fc5f580485002),(4,0x281181081951,0x8db530b9e7b742c064db46168b7a7424d06c006413e046c136000411fa4cc7900069affa),(4,0x912902881581,0x280b29a0a9bb4cdf1f005bde9a272761a2b0012d6df881000c80e7b14c47218000595f6c89056),(4,0x182082952922,0x6c0011a7d1b0002e5f0674069ed31c4d80005ada4a4605a9a5f76983570b7619d0851c0110f206b0637da62),(4,0x905882582282,0x36d81425f8f3205865e40936e1bda46b568e1904484f7084025dac004b1a3f4db6462c74f000047cf76),(4,0x85955925915,0x9b0000c6dec6c002e4bff22836a6d2ab9f0805480a064cdbc2744455e300a94e6660c47df2),(4,0x885585285185,0x286ce73fb9a9892fe0045fc0005d1a87a1ed7040b3601b76e8e9832d7372011a0a60356ec00813c99fbdf01fe),(4,0x507207107007,0x8939b05826530c003602befdd36c480d0db66c8005563e8d91136d04d5840db2),(4,0x217117017707,0xd8008b1f236049cbd119008356792db6000203fd530cb3ec07bf3b9016d8024781e2941800dc7e8a009c9f4e6),(4,0x127027717517,0x26c9ec325a0d47c00c0f431dcf00bb8afb26460011fbe2e52f6021e3482536d0db60d81a9c84a),(4,0x57727527227,0x367ab609a09b6e18e0218d0456da83903173d0dca32d6a0edb6c136d14dda),(4,0x757557257157,0x900019378040fec00017cf9a47fc02bbf20236db74d366ea82e92b6012e6bf090008d3bdb6760700bde2),(4,0x577277177077,0x1b6d9934761e240580f68261712d05980eb73000251f8961feef6f59804f097d8d002),(1,0x777,0x50ea2b1d82364c6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g14ok : ∀ e ∈ c10g14, c10valid e = true := c10good c10g14
abbrev c10g15 : List ExplicitEntry := [(2396808,[(4,0x907982981980,0x43066c02f6fa86b11e081597f36f1e860c8218a9b6e8d88175ba12),(4,0x87977927917,0x3400176ab3d921e26c79dd7ce9db60017cbe0e2002997d928db66e6c01447bf76ce5d9fd81a),(4,0x887787287187,0x11411506397fb00082c746221b646c1247e000d43e8666c43b7da80a201c6f1fdb2d82a6f99e6d9a)]),(2167432,[(4,0x907982981980,0x4c020c302d61a64f6291b44e40227e8f1406c5d0922068fce950d8e335f4108dc2),(4,0x87977927917,0x19230b4a36d8a4007507aa60fa3d0f6ac805f3f408db6e9e410ec1b40c1b2),(4,0x887787287187,0x86b00f2d0760f4c0234fdd26c001a22f85000d8bcd2c0058fa3708011b7b1f4a2836a46df2)]),(2265736,[(4,0x950920910900,0x6c00a2f631363794a3b406652ab7431602984bf180089cd0421d255acb00cc237abdd2),(4,0x580280180080,0x6dc1f4566742368171d31a0a401c1e7ff09b34419e6db6488043c00295ff3360e3be00045de86c02659a802),(4,0x921911901880,0xd800463e662a0178001d17d26da361366e436421b626d800950fcd205fcf306c588a590da2),(4,0x281181081951,0xd8870ea1b00de1bd19c43084b375032110d7a3a4da1b3441b0026c5e106223015e78d2c8c0215eff2),(4,0x912902881581,0x36c4327756886db64d801e6362c6001e8fef530a98b80035dc300d36e941c01f8c5a08959cdb2),(4,0x182082952922,0x86f4c4ae7db84d09e767d0d235b552746228300208ea02218b650600066c6829b6804f5799b04987ba7fd82),(4,0x905882582282,0x317a2e849b269802791fab469cdc260213eec24c0313700037ff4526706e10c06a885f92),(4,0x85955925915,0x137af21800c40fd3c460335fa223d3e8df29b000c31fed809c97a0b2305cce00066b9ee400cb37fc6),(4,0x885585285185,0x364fa2aec0cd80260fef130d06e003b674f48033078002737a1250da1b6001664fd1100055543e26dbe501fe),(4,0x507207107007,0x30aba80acd64ca013789136b000147361120216347828ae00e1043ecb2e2be00187e8eb6c578617b14db6e4c1cd9c87ae),(4,0x217117017707,0x1b30ca36001e8c6d924680d011e421e01b058003e6da00740366f0000c5fd48000bb7e1308c88673c862811aba7a),(4,0x127027717517,0xc287ea3e66d8000315f672182946befd22039263442260900566f2026c08b77dbf6),(4,0x57727527227,0xd8012705fe346f0f46a60599f8003d1ba1a8c010c3f9b9410d3635d4e8b36dd33601773c000510f469b01e8fc842),(4,0x757557257157,0x36c4437c9181743c3f630cee680002087824db110e0dbb679eb109fb64621bd6c12),(4,0x577277177077,0x1b61c073fa047f6d06e1e79a39180bb7800419b0e20cf39446df987bf7b00005bfe4900a321c83180224b9201a),(1,0x777,0x280028bd302007e5717aa)]),(2368136,[(4,0x907982981980,0x1b001544f0495ac80004517abc8c3074fb046c007eb5006230031c21eeb0c01926a009a606dc2),(4,0x87977927917,0x183afde72a36c93600ca4c000407d1c0818009a7f944113b7801927f461b6dd9b649bc6),(4,0x887787287187,0x100079a3c5517cc00372f7da297c86fc204e00737f4271279b006db6ca09ef941008181c3ded9a)]),(2138760,[(4,0x907982981980,0x2606906cbdd608d8209693d10cda86626b5d872acc5fff60a68283ba6909b620453f20038f0c016f9a2a),(4,0x87977927917,0x6c118ebf6eb289af6d8a1951d0e9809c86e421301c2df41021b1c6af2825101c13006f7a8304acc86d82),(4,0x887787287187,0x418310281cb205e85ec1b07be9c001044d3d9800a4fd88025d4bcd32733cc20803f5f66e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g15ok : ∀ e ∈ c10g15, c10valid e = true := c10good c10g15
abbrev c10g16 : List ExplicitEntry := [(2409096,[(4,0x940920910900,0x10c010e4fb711433989ffa05a86d9a86dc2403c2fb136dcb285ebf9d0143024eb7db26),(4,0x480280180080,0x6c01f36823ff60329d8c4a0000c6df6b081530011c5c4f941b0032dcf20870ccc0bfee3000560cc38db60e68de90e),(4,0x921911901880,0x360075cd8236c1143016308c2051830d21b05b08cc01607b136db44c05597ee043000301fca),(4,0x281181081941,0x30c004193e2e605bde002c374a70b7ba3a26de780ff36c52f51de80db01056b280936001f6f99401250c2056),(4,0x912902881481,0x286ddad90f37c87c8808eb60016072343315ef0000d47e9988cf700299ea10a3451bef62515187430245fa000d817ca),(4,0x182082942922,0x6c0025ef66e1666c000043ffe9b6c15c9f61d9ba88d5d00020e9f9a1061910db6ee),(4,0x904882482282,0x6ccf830d34d00e9663a256402cefa3036d93886db72b2d7560066cf41490adc1daf41091da336),(4,0x84944924914,0x49dc0022a8bf9400e8bd8336c00ba0dfaa00cb851e4e61801cafd91b6c1895fa374506db86),(4,0x884484284184,0xc24906000c2fa11901912ded05b408c39800251fa009800140ff84d80681d14da15338321e29b6e49bb6),(4,0x407207107007,0x401f48d5ea60196e682d20db250c00113fe2d822cfd9f614000c8f2821b140fed012d8007937a3e),(4,0x217117017707,0x1360327b74250c063ef800051ba3a6db0236c1cdb00ae5b40846c00d728fa44016adf9035b0271721b2),(4,0x127027717417,0x2300098cf128003863ff6306c00b22fd921b60008c73d1cc1094b97306b9fdfa1b07303c3e77e0b60285f97a2),(4,0x47727427227,0xdb4c909cf62db0000d87e8cd810c87b4046842cd1a31490014d3342097bf05a9ffa1e6cd42c3d809806c8e0008c6da046),(4,0x747447247147,0x36c073cb000457b624d18e3be436c8f47d0c00960ff960101fd8aa1b0576257a1099f4cba2a0b4f9b14da2),(4,0x477277177077,0x36df340e8eb800acce828717e6063494fd8a2000349be0c33affffa326d47a4ee102a218558a9a72),(1,0x777,0x9b0d10be00020de40020004d4f86)]),(2179720,[(4,0x940920910900,0x3ecf9f0abbc24551edb54a0a2b5db0a5105c19d6d03a6d8991ca302fb000c0fcdf9c09e00595c82a),(4,0x480280180080,0x3016b527c45fa743c7c405709c00a4b9dadb6dd26c0216f64b682be7a1926dd301de7800594bece),(4,0x921911901880,0x3602bc63bccd80a40f9fa66980043bff4086c049583d9301d47800120791b01313d405086e6354e8cb422943a192),(4,0x281181081941,0x10419de53a1f9bc1d19ee80711b0581716c206098745ede2515b83600eec9ee918606e66f5015ba011071741a),(4,0x912902881481,0x36db6c203a87801ce1a82a0c57c0628a6fa1b6cd36d9b16ef58009a06e0c88018bfb5317ff802cb7d022),(4,0x182082942922,0x906f1915b9eb80ff6d855e5fc205762af0f0010f97424ca81dcc8db6cf8d491e8d4c187e0081f5064c03277bf6),(4,0x904882482282,0xc3013458003cee8636c498167e9a88c12f21d34d9401238a0f33a878893e00bd4b9085264a01f49a1a),(4,0x84944924914,0x36d1af9b508236c910d19afcd41b1101195380033a1a53310e7f80041df5036d8d9b5e40d23249b274236d8a),(4,0x884484284184,0xd3e79242d1b26d84cc70af26437ae28303917d5b447340d9900dece846),(4,0x407207107007,0x1b14890bdd937293073685cce400169c8f94d8f66673926cd9e0b047ea1446db2),(4,0x217117017707,0x6005abd0e61915ce136c00b7bff736db260a39a85900a4fdf26c00606bf6861097901d14bc381e),(4,0x127027717417,0xd06d4db656c5d974666c51050d873c54156c000407ea736db60db600157fbf19b983ce4b395f43609bc4af40a),(4,0x47727427227,0x118bc77e0004d26c12011083a0a9804276986c21a02d059185ea5f80005a7c8a0059c21ecc9b990377df001cd074b6),(4,0x747447247147,0x4301416cbc0c0b8fb50708527d0a6e2c829d0d0870b22e63001acde8e44318ab9d04d8007f7d8a),(4,0x477277177077,0x236d9edf19fd00c707801527a0131340f60002defc05eec03f0ec199b005737be5b65004a0c00e7efb9b6db16),(1,0x777,0x4149a5ec49a7d1b2)]),(2507400,[(4,0x940920910900,0x1436d93040efc8d833d873b90110bb80107ba0b360117bd1c50026a6fd9ba4e49e00257e8a6dba6),(4,0x480280180080,0x7ed840dc8401863d82900a6390c080ae7e00109fb44c11b5bb0310c04097d40d203390001dcff86e21ecab4a6),(4,0x921911901880,0x3580980963583510c200c6ae60001c7e8a30601801cfeb58005abf000dc31e8e42ded8a6c601fdfa3420c12),(4,0x281181081941,0x46ab637c811321825b376c4a10c001babe5118b50c03ea34d543689831ef7bb26dea),(4,0x912902881481,0x5060143e1fa1001236ef2660e8f80129be804a0c0072fbd930e000f7e483769b6c9f5400c45ce846),(4,0x182082942922,0x20cde64314d8030229e4980a5fc0024bbecc17470002f18f547d93800237792c9e346db26c00a9d9e46c0373e7b66),(4,0x904882482282,0x360159fde8448044867d093602130f60db8696738601a6de989123e74f9b3334fcdc886dd2),(4,0x84944924914,0x1b666509fe0065c9fd99b04b57dd903557081d20163da3186c036f7b2623033631fe659e980429399a),(4,0x884484284184,0x1f47a0002c9f64445a0086052fc73026cbed92400a7d34048c19a3e6a4cd6db7ab600384fc701fe),(4,0x407207107007,0x802c5798731e4b6000f2a7e49b6002f3fb949ea732ef35fe96a191e5241d06a6c0385b84db2f8ebc000649d1ee),(4,0x217117017707,0x6d02b1ed38102c597b62fc461b67a953df81c11d36001bf6c52040de9b03cff005d8bf93318435f2d08d8ecf160005b6ec0a),(4,0x127027717417,0x980007cfe4cc0004cff2c8db651844621d8526180083e7e533a787000d26e60f893ba1bf3284a),(4,0x47727427227,0x19d491ec000a57fae20340f6790000332f3364272b8001083a0116ff362b604e1b404c4039d6d03986e647a86274e6),(4,0x747447247147,0x36db169945f449b635aa4dec7c7d93007c9a203a1115f6cd10973000ab5eee62647f3b4c0cff7b8260e),(4,0x477277177077,0x4011fe2f03073e7364a1803c22aff3a18bbacd9e8a480456bed2634d275c6f201c8d80095cd0161f1bbdd2),(1,0x777,0x360194ab944372e)]),(2278024,[(4,0x400200100000,0x8c0073507ab6db72a6083cc157780040a1f54db6ea43d241a5a4245fd1831733c024373f8e),(4,0x210110010500,0x36d3f7a6b680017347ca6bbfc80110167dc34c4db606c003bcf6a9b6e90611d1bdba),(4,0x120020510410,0x60193dc00050b9d0186837c025a1e834db20a00033f83c5360323f6d820000b537e250db728305025efa22),(4,0x40520420220,0xa4fdb60cdb386bba5e2368493ac00a134666d6caad8766e6276e04b46481fd1b9835acc002605a82a),(4,0x540440240140,0xdb0de25b68a9b35b06a2600238744136d127ab62036df1fa72200241bc00011a7f990b215b21b2),(4,0x450250150050,0x34c94096fc9015100f3fdb62006d660002abd4010a4fd886c80752d1d6f36db6611f321ca),(4,0x201101001550,0x3014d574150db65119a509840d9260d11c00918d10a0db266db07c58dd202202a5ec62),(4,0x111011501401,0x500bc63db2a0cf8dfc002e8e8564d5406d660017ce90989f5300201f9014401656c37640bf00ea0ca0358142239d2),(4,0x21511411211,0xc61f0fb6c6c02f37a2936c0a608d2536e950db604dbe4db74713398a),(4,0x521421221121,0x310061c839b0092ba422cfe4182c1ba57bf66db66a33e76507aca009865001139805d5a02),(4,0x441241141041,0xd801424fb60d33057da3a6c083ed5e06c2b18e00175da7a2305fa1fc86940042761f54c097368d16c00903de2),(4,0x251151051541,0x26dd100a2fc0095cf34d800d9dfd1418a987087cdb9b6d19b6001b17fc1b009a4fd82),(4,0x102002551451,0x3078be000cb5fe6db6dda6c1d957b036c77c3baec0221bd00c557a7218b6ce84e49e40d880c03780040c7e0578d1da),(4,0x12502402202,0x360865bf421cf7d41b149b2c68bc7b006232fd0d598140f8030db3c8af39600240581e800001faf14dba),(4,0x512412212112,0x100894b0003857ad601017761eb508ca0dd36000e957c8db7e91ca82e3a32d8009470000fd7f2),(4,0x422222122022,0xc27d7e4008460eb0448b630009fb402300430600022ae8466051bdc0006d1d185000d93f47b1860013ff78101eb38000c52fd2),(4,0x242142042522,0x1186f99f90640c5d3000419a2a411c86c002057c81fad1d36aa0c7d10db601a34c0003aad864c131ff6041c9e8000421782),(4,0x152052542442,0x6d804e38cf93264c761ca6dd6898cc7635cd80067f7d1b086a1bf7e9b001137da34095cc0176f436),(4,0x4552452252,0x36e560469b0edcdb042a2f6814d8a257696c2843dbc4d800047feac60039fee9aa00156bc85a),(4,0x504404204104,0x906709010053601bcf4bd0db6e53878535800118da1937094300191ffeea8001703f76),(4,0x414214114014,0x28600043d3cc8da374c77003a800decb4658870a86003ebc7c1b08c3e0035cf34d9202a68d080326c005fba52),(4,0x224124024514,0x210617907e824867a159b049a80001fa5f8a03186d000018d1fab2837ab6414d80063afa08c0b996ef82),(4,0x144044524424,0x1b78db6db966c078870006af744584eef0018c39d24641e1f4e000b81f126005507fde61a874362600491e8b6),(4,0x54544444244,0x4ecc099bc000aa0fa3ec1897088b0109e8a202b75700075ab40536e14c1c88160846103987a12d1d2),(4,0x554454254154,0x30db2c1ea79035400864ec0cd83a85dd825001523fd0d8ab2000052bf779b01b47da4c00abd8000665e8e),(4,0x405205105005,0x2d969403e44a7a0098002fd1facd80680e000586e966c016578000297f14409a800155fbf360009d7f79203fd301cb17dbad802211f96),(4,0x215115015505,0x50e4db64980bb7edc90480de000bade61a203fc408c4fc00563fbd101ffb6000b33484a0730001bb7f4d80a30f7ca),(4,0x125025515415,0xa1ba7003abf79a03fc40734f0811a7229cfde409243c933660f5cc12f79920322027ed390f22517366),(4,0x45525425225,0x4db6a91b001a5f7cd4800003fbf46c02cdba251319ce4bcb7c0038fafa45e4f46ce135da822),(4,0x545445245145,0x1b6cc8c004c2bcd17ee800222be961b76941b0000fefc92787506d9388107b9836c940a374e8cb01fe),(4,0x455255155055,0x1b0032d1ec40a3dd0cd740170cd400db609b6de180123bde780ff6c00e9b800069da22418f5c7486),(1,0x555,0x1b6d8a941d915e5022)]),(2393224,[(4,0x907982981980,0x520cbee257a044301173ef24da0285fa7216d81b9d68ae642172de690a1800794f653002b93fbb2346),(4,0x87977927917,0x1430e565da3a480880b6829802c7f6c5c228b4466c02dd417b2a1e2cf0db9a88301aeb7fc802),(4,0x887787287187,0xc9939b46d8003defdcb236cdd3f4172a9838801e6c3400041bec130317d0d401937b86)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g16ok : ∀ e ∈ c10g16, c10valid e = true := c10good c10g16
abbrev c10g17 : List ExplicitEntry := [(2163848,[(4,0x907982981980,0xd802a5fb324aad1a32800c65fb92a2f40004a9eac8c197748289819ab6e82a035abc00329ce850caf0e470be),(4,0x87977927917,0x10e18a75c0010a3ec9ccb817002cfe80802a1df668ebeb507270f05b750953179ccc00069da81bb6062ba316),(4,0x887787287187,0x12004fbef7a601a867283d88cb0fc1f4b30056edf148000971ed14db550b2b6007ace86e6dda)]),(2262152,[(4,0x950920910900,0x60a437809e3920c00427ea46c3cc77ee8a9b6bebe3bc6606daf903b9934be8d06000168efc6),(4,0x580280180080,0x6db7aa788bbbd418a000c9bc54098d9c0003abd08db053b2f5b06e6c0876ee854810000344ffa),(4,0x921911901880,0xc1e0bec594c346d932325f001a07b9a4d991c7d8007a533eced885e1a522000898fd0a5fc0ef73db72e),(4,0x281181081951,0x1003ab1f88e4ab99233db880c8cc35a298019fdedd086000d07e0db84821569f66c400ca7daa),(4,0x912902881581,0x602926846c0d18a3414c36ab005c3f412802ddf80027bfc80536d80167c3c0700c00001d178a1d86c49b2925b7da42),(4,0x182082952922,0xa00f04b62cc10226c006c6bcc53c7002c9e41bd4f5383d80041e692b001d47bc490372d8d6ccad182),(4,0x905882582282,0xa1144b6168488e130f6310607a109003a19c9f4cc62dba09002630f8a3fdcdb136c544713d2036),(4,0x85955925915,0x236c000abbd0c011fec1a602eb86fa184c4c00aaf468e4d809413840e283003347f0860daa60512465062),(4,0x885585285185,0x8c0002c7f5290ab0019ff5b8822278bc832436aec21b6d1e6095ad84100152ba802),(4,0x507207107007,0x36c8800107bed52831de4ba83b3603c30f7cc4000329f75b6e8c1946053d812460017c4782),(4,0x217117017707,0x1157e30019234e10000402f24df986c00653a2002708734b5033044e600240d8d620fe8000dab78138ae800037ef26),(4,0x127027717517,0x6fa0065839841a2090d604de6643a40f03c009eb8603b1b2cd86f0d800355be1986d4cac45800c0ba5a),(4,0x57727527227,0x3003593000366ee4c010f8f6e9cc2e4f602098f3b00005fbdee860c9b0074bb0c12801014b447a4d5e2e00141ba2a),(4,0x757557257157,0x286db04b36b07a20a0687169b404d8135da23db6fd2001b7fb74db2f621d2110000690fa6d452),(4,0x577277177077,0x18145e7b6e6029c7003ddca044c8d8c00853ec936d936dca1000775fb684b182072),(1,0x777,0x1820f3e8d3c56021d1aa)]),(2364552,[(4,0x907982981980,0x1b00506df35b18531d15086002b07d81000463dc10147f88dca506065aab4144b5c0527a8034d8a),(4,0x87977927917,0xa183c5e9b464a060100c3f888d88c6e32819360fe27e4356db17c72060115b9b18097ec00191f402),(4,0x887787287187,0x6db67d85dd3800f12d8653999a17b6d356db749b28e46be87389102ba01986c03d8c67dad008ffefb06)]),(2135176,[(4,0x907982981980,0x402e68d1a435304c57ed4db0001d23fcc6189181e54168c981549b48012f379086),(4,0x87977927917,0x3609591f78880075cd20d440cce5800655d0c90da228020e0b87d0d23614ce833443034ef0002caf66),(4,0x887787287187,0x106ec3351088fd6909b6003085e8b1cc175dd8132010b7b6088cde037e07fbe19e0600f5de866)]),(2106504,[(4,0x907982981980,0x2e0159ef001159efd6c007247f9330f020ed984026c001bfd7ba6db136dba41030026cfd8ad8c430e001d1069ce),(4,0x87977927917,0x3011867f6cc73ce106a6c047bfa12c02573a018a9f90000b65e4b6e53626742d4104370e),(4,0x887787287187,0x36010ccdfc9b62db8154fcec704009d3def198092b800258c20258748f4324d8ac202d87364040b816c02)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g17ok : ∀ e ∈ c10g17, c10valid e = true := c10good c10g17
abbrev c10g18 : List ExplicitEntry := [(2434184,[(4,0x907982981980,0xa1b0002377b35829db9d08c20004b37b281700fc00c6fef9be11398402420e5033a58ff4526db65376),(4,0x87977927917,0xee70096380001bf789b6c990468b80076da82b37af98df4b801cdfd8679800087fe5a480c88ee880860863711a42),(4,0x887787287187,0x6183cbb1a6180c68d1f26d8006978f24d83141b729b5520dab40a2b21a2)]),(2376840,[(4,0x940920910900,0x3204908fd86cda860a005688e405747404c378987c6f80bd0c7e2d7fcc043cf32660236c789403a51800434395e),(4,0x480280180080,0xd9d7cba0001b7f9a4600492bed5260167e001117443d004a60e88cdb6c00026a789b098ce805b0412a27ea00003dafe2),(4,0x921911901880,0xcd47b9b12016357b7661b63e1fbc000281d10740004ffb0298d46f2800007e67813f69805cfee48d86db65d60a6),(4,0x281181081941,0x6db6d8d8d1d8d3ec72766dbd66c16d50e8620273f00207fa1536002e6fe846c74f99e6036),(4,0x912902881481,0x94037925fd0860123b080991b55b50e9b0699e7d04671d00001337c222844523983d36c00943a822),(4,0x182082942922,0x862759ef41362a6ba2221b6c56cd5d9db40688061f7628db611aa73a8533600045df6b286a),(4,0x904882482282,0xc3007f7d40d6c014c74d4d8002c1fe8d9dc0407ccf360f5d3d401f124f8034f742a6d0c9ffdad05a64dad1ad41b2),(4,0x84944924914,0x26c22befa528118798330082cd8069cabc5274de7650c002bbf8736c9241700182779a),(4,0x884484284184,0x815e01df9d1a51ed00013e07ea400773ed14c084b7a051f0ec026a6a0c4db7543600a82e80366178ad8ec3a),(4,0x407207107007,0x61b873242020364b6000c36bf925b1a372c60bba6ac70ae8da9b6c000122f82),(4,0x217117017707,0x136d83b4742b36dbc36c006837c50cdae6d4d89846a6929bdb66e5f614f9004547476),(4,0x127027717417,0xd8001287d85266507b2300101b7811aa50cd0911800138bea985c18a88d27978074f9836d1e),(4,0x47727427227,0x21b308efedaa6db6e5464066d72df7b015b600042efb26dbb360013af8a),(4,0x747447247147,0x103fa316600805d0e99da6f001a7ba382810252e5a021000d133e1617c1f600084379a6db85181639edb2),(4,0x477277177077,0x2037d4fdf3b003c97fb26002335ec257e0260e870937ec8001ddbe8981e2fa104eba3a),(1,0x777,0x6608ee01cd4c1a7f456)]),(2147464,[(4,0x940920910900,0x1030000a17f5da09e7dfd08cdb726d8002f3f148f0b0a4f727e9e6cc81657b0246349bb13416),(4,0x480280180080,0x6c000579fd6c3500a006857e2d40067b7df488c56da0024e63e5788c00254f136d8a),(4,0x921911901880,0x360e50ac0002bbd1930021478000303fa64003ca7e348001edf1f64c0317d2cc159d7a2d36c00173fe0402050f432),(4,0x281181081941,0x72968000409ed9b12eedd009b604f25f2ba1bb6a04658f0005671f2907d3bea049180434d1cdb6001d87edf2),(4,0x912902881481,0x989839a7c83b314937000a97cf48046372068400441e606c04b9069499f79b3305446c7a),(4,0x182082942922,0x301710dedabb0d16c862b6d8183d77dbb309c5ca0136d826df1b002376d042),(4,0x904882482282,0x4c9600b5ef72a86c0a6c70003be720eb034f78002a0bf13014268e6d82cbf1e88cdb25c10e0607a1e),(4,0x84944924914,0x800213f236106b5f6cb6901260023879b04a9a3c379084f761aa825e930032e2d3c460033aff2),(4,0x884484284184,0x8ab80524bed1a1b3a74073017cf80008f3f3362717b74789b6c009787b08a1926c0610bd8246d80028e7d2),(4,0x407207107007,0x412d0e8a6c013edec93685b1196d430d89015324665f0000557e46277b60012c6949011278001b5cf436003557da),(4,0x217117017707,0xc3606f01df72ec710023ea3d44608d015fd5a60611076c0042cd38802627b5461891b607af2ec0a),(4,0x127027717417,0xbb1c038fe7021be4d8005e7f4a6db04d8013e9be70fedb74db686c167587c852),(4,0x47727427227,0x1b0bc3df306e46c010a5ec526c150080c253b00050636059b0167f415b0067655e8cd9094f3a158388600903619a),(4,0x747447247147,0x1b1bb1f60001d3e8a601ee09f4c9b74e03b39f6d13600c857d8a22ec03f5d14981349728256c0120da80a),(4,0x477277177077,0x6c002107c350037ef4d7987fce86d83ee8d4dc817d276348c00f7744648002353a41b16),(1,0x777,0x28360012dcbc56d29507c7b066)]),(2245768,[(4,0x940920910900,0x19375f43428002e6fb248050bcd8db689d045f6f000a4ce8210db6963384d4250c1807c470000aa340236dfa),(4,0x480280180080,0x300baec00098f2829404738affab609f9f000d7fd803600120bd52041a73c5805967dd31f3f4390d56d872e),(4,0x921911901880,0x4db6dd1806fdad21383ea35d872901b942cab218a42b70069dc82232ac8000080fe6b6c005ddf82),(4,0x281181081941,0x2b3e43d11b6e8860268dafa36db444000d3df8145e0231d41d8f0bc87628000f77cf06),(4,0x912902881481,0x1b6db443ec6d41d988147536c0074ffb44d808dd17cc0c0000743fc4a1b2004043e2e),(4,0x182082942922,0x60e79d20ae9b9a26c00fcef310185e00c1b5054db724426579ce136c02be947b28daa),(4,0x904882482282,0xc60d524006da300097794089b0169f80022ec2035b000fa7c1224e60df37c34118004297604980555d14dbd6),(4,0x84944924914,0x363ef001ef7e86de34c0258fd38d802a8f0000f9ff930617c00e8bbd9a279bb42001127d14ee05d230ba3a),(4,0x884484284184,0x285508b000a61f2919ccf61c8f48340d007b1f904b9400710d3861805e4acf17899b506e4d820d1bd82),(4,0x407207107007,0x21b0401896ec2148326ac09ee68cc4001127b836db0489e0cace020e3a3a),(4,0x217117017707,0x3601b246a10f4360051f3f6791b60f9b3358ddae4c668006fec3c56db08a01aea0488a032f7cde9e6c26bb9a2),(4,0x127027717417,0x20006b9fc228548000c5cf46d806287980d060600a691e068ff1c003fdd18cc0935580005d5a61c1b1496f7436),(4,0x47727427227,0x211a2816c7be0003967e2646e4d9b2300583dfbad80374fb74c37af60000e25f45b6003247d2),(4,0x747447247147,0x4da18aafc00f7760de6dbd360dfb61b1443002f9d081aab581b9420047337f21864a2ec3496),(4,0x477277177077,0x80001fef6060e2434d6205d65f600042c7d980297ba0950316176d835b01fbce415810320342ce5e9e6c0150bd782),(1,0x777,0x20032af6c8af8b00237600019ff2be)]),(2360968,[(4,0x930920910900,0xc0171cc2033635206000d079a2606a1edc080803b3d06c025050b30562f800361e500260585bb0e60edb00551d80a),(4,0x380280180080,0x6dd26d1979a600b11a8342002c81e6cd2d3101e414cc30660a42b50443f5d00022af26),(4,0x921911901880,0x87eb1083c028bb1f466db311aa6db8400409d3d92800baba00081da),(4,0x281181081931,0x18a55dbda886c6b777e8e4d8107fa199b74cdb0053cf3cd20ca6ccde886a1b6c8a409c01ddc61052),(4,0x912902881381,0x67d1db0d963533c009ced01ca8104a8f610c013d0bee9b25b62ba5dd312010a03c8784376),(4,0x182082932922,0x1b64a68bf466ec11db7000263e8ee620cdb00052be821c27362ce17cef2d00901bbf27b09636e7010a7a31010b55a0a),(4,0x903882382282,0x1b6011b94ff22384db7860466790b4c1757b6621c780775e9c9b02f075a4243f90004f21fd2),(4,0x83933923913,0x14372d0d80b167b779b0098fda0a0d9b9986c230001e4bf18c75d1c8a0022e4746a),(4,0x883383283183,0x47e230000611ec8dfb9080eaf2e421107a0f63d19ac08f89b6cd9b76ed346),(4,0x307207107007,0x1980da850009dff334a18081f5044db34c07c9ef0d80bdd7602985ac34e36dd2),(4,0x217117017707,0x81dbde6261a698402a6d82a9496a0088013d70f147c670146ad4012083c0d9cdd2001d67fdd882369b834b6),(4,0x127027717317,0x903ab2938d9b2f90002e3afd34c002307dcc20f30023d761298038fe40d98240d30455cde13002162f66),(4,0x37727327227,0x23328000b15f4cdb00028afc50135f8bf698966cd1d9898b1dcedb6d8b6c0047478a),(4,0x737337237137,0xd905dc85a30b7f40018efc55000f6ed24c381726ed4291008552af3186d1488afa390e120c06ada22),(4,0x377277177077,0x281908d818068fe09b6d818606c72009b0b477800278e80c13ff3262eefb042c0000683ece),(1,0x777,0xc031b68660665e001a1f90f6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g18ok : ∀ e ∈ c10g18, c10valid e = true := c10good c10g18
abbrev c10g19 : List ExplicitEntry := [(2131592,[(4,0x930920910900,0x8170abd122830012467da6c1bd64bd08685c7830021ea680a8088174c5819ef46f11a0e43000713f65b6d92),(4,0x380280180080,0x9b164007e2beafca191b205f4d0931937c0087fa19086172bbd8331e0f281b6104300a2f9d2),(4,0x921911901880,0xd60397b3a39842ecc1b9536dcd802abd21cc00469ec5b6a1e333035347e4dea),(4,0x281181081931,0x224d18046c7db920d822ddb01257848279d7002539f1be300060da3234ef2032fd639006a1b136d9a),(4,0x912902881381,0x4db18cadf314c00267ff5809536319b6db65402125742b0b339f2c3ffdc80001657da),(4,0x182082932922,0xd875fd700018aec42d822a2f94069b5031383414a00080fdb2980abd7d4e6c007fbfff472f39e98ef694f7ae),(4,0x903882382282,0xdb60009003c16d9a1bb7c0182cd0046c991a8336d877eeed2d9b60db6f5e),(4,0x83933923913,0x36c1e3ba77b428634bda817f1b9938f32799a8d8033db792a1321c0db0a50021e3dea),(4,0x883383283183,0x8d801cb7e6b60140fb94c119bcc5230001d17a36c48001c7ec1a222ca0b5933979a2),(4,0x307207107007,0x128e8009abdb0ecae78e60827e01bcf5e4db006bbbdb36a19816682b5f834b4c1032c00374e8063032c0062387004e),(4,0x217117017707,0x6d083df2046d83695fa251bdf343691cd39fa60792c0045dca9803848c001f2bb0b6506acf7ce86ed41bf6),(4,0x127027717317,0x78bce8e85e6cb000f0da2a270e6e87b3b80234f404436001ddfcdb27a4023a7b23684f0d5ea02e),(4,0x37727327227,0x11b1611a179034d2d61801541e766d835cb4321c33601433c46802a31ec3b9b00209fa0c2002fae79076),(4,0x737337237137,0x3601b29ec01b6ddb9b72300a3d84049b60de37074550da210db14672cc1aa),(4,0x377277177077,0xb067ec600032d680980da7240266c0134fd8844b37386524dc00b11cac813ff6003ef799b0a0000113f987bb80b33478e),(1,0x777,0xdc06f9774bc81bbc000163ff2)]),(2459272,[(4,0x930920910900,0x8010961002d80057efe0a8602eae424681b003ad3ff7f200ef6ffe1b007e47f4cdb601794f6c56d8fef03a22),(4,0x380280180080,0x360dbda80088ec6ab4e48c01dc58000b5dd295ccd878e6c0447af907ad8a0fdf44592b174225045cefd1ba),(4,0x921911901880,0x1081985fd08b007b765002a180169f6986d2937a34c646c96a1939d70b8001747b6283618276501a),(4,0x281181081931,0x36db26d820795b028c36a85cd7a3df01fe61b0001837c0542f6e1118015e3ffe064190dc2),(4,0x912902881381,0xdbe4b03729b02acdd808aef684cc158afa548181c14de8cc4307ec74fb934802),(4,0x182082932922,0x1180055ef054bf40244bd291418260b03a862a013d7f4f5012977b8186e865bcd1981b64e),(4,0x903882382282,0x286c0173ea106c0401df60d36da3f37095db581b34c304ab2c800989ec0b036d92),(4,0x83933923913,0x360066a6c19b7e91b002073c12194948b8200a0820d6f1c0010a3adb6d12e3231c837444c7db03601674bb006),(4,0x883383283183,0x6c0ef5df4c357b98000527e09b027df448b9fe848f6b9801609ec481fb9fda039821e7d1a34600122fca),(4,0x307207107007,0x86027e8e961000e4cfa02468116b06ca6000eeb3d910d9c40024ed009b16),(4,0x217117017707,0x30dbd0800dfdb08cdb658b71d80291a741a1000b11de236839dbc2d6f0137efb21182),(4,0x127027717317,0x31556e8021a3524d5fe8650ac62d388016ffb067943f6e0008fdd0446000a8bece040dead8a057e001448f92),(4,0x37727327227,0x10696ec1a1003d13a118dbf9000722e846c037e5e8c4c388f7411b60ba0ae9088000517e26f02ed1da2a),(4,0x737337237137,0x303d4fb7e22000a36690918011c8bff26e928120005c67d16db19641eeb041803dcf8003e9e1002),(4,0x377277177077,0x8c03b1536192130646d80107f4469b3536d9b60041fd8d4d9582b9f221b2),(1,0x777,0x46f9d9255700187ec326)]),(2102920,[(4,0x930920910900,0x61010514c0001fdeb6da2ab1c001e17a0ae81e025fb1b0cd86024ee8969800fd7c1435069c4d18bb2838d06d1d20e806),(4,0x380280180080,0x6c0d9323493601334f6cfc436dd604190c00b75d3d8d71c86e9c9b03e8111836f1600d304ff6),(4,0x921911901880,0x19000227f99bb0e6ce6db3236c6db816502a6db0f7eaea088ec3e01dc33a1d236d8d9d4ddc001e63486),(4,0x281181081931,0x86d98bd16013ffd02c438169fbb90b2001d17b662364980174fbc150cc34236db2),(4,0x912902881381,0x46d4ca06dd253d220ee0012b39a8ff36d800120782db004691fe34d19b6db64b0c030d67fd2),(4,0x182082932922,0x1b306102148e8c408c1ec2007303feec52d04790f1ec19840016ae2fa105fa6c005cba374c0f34448c00254be4e),(4,0x903882382282,0x3daec08665cc33de0be8844363d48785db6d191a8f2601b4d9b41e9b00579d411834458019a9a83a),(4,0x83933923913,0x1b6dc1307c2dee834d963be347c6db6c5e4d99b74cdb42571ea8006dbb6),(4,0x883383283183,0x3700fa4db634db74a01b2cc000c9da861804d3fb2664829b6dea6c319d70002aaf41985e53742a),(4,0x307207107007,0x363fe2bd8746db748c6cd5d93e40a200e8f7a01501127e0357447dcc0f583a1ac1022bcba2052),(4,0x217117017707,0x28003f7def08c17588db0198c00043f7a240f5998009ffd435100c6460009534736003cfc00067fa3b9b634499d199a0e800e8b4a6),(4,0x127027717317,0x1b6dcf18f4dc001d15d1d049d840000324f664014a78022b3db260cd09800125f50e260fdbffa03446e8db16),(4,0x37727327227,0xc129ec0035cd1560db66ca2b9afa7eafa6a0905cdbb36c06f11d109000496af94a0118fb97db00391de8e),(4,0x737337237137,0x9b00c320e8d817574314400bbdbbe4c16dad42923817f1af421b51cfcd8011b97936c0041e78a),(4,0x377277177077,0xc13fbfb0836d924c0262d6ee82986c735ecccc0cdb60ac181d6f4170cf800347fe282eddcda4a),(1,0x777,0x26303e9a00e8d113f20de2)]),(2430600,[(4,0x930920910900,0xa3b7d0362b646c536dda428258324f7a6d40b4db1100c91802ee7905a),(4,0x380280180080,0xd300016e1e21d7ba0004c7e6cd80ba4ea81860833ac0682060f947c001044fb3235661414e4392366e),(4,0x921911901880,0x201a9fdfa6c398270006d9b494db03408c001e6da7097b8037cef64943830d800b5afc4a0c0c541b402c5016),(4,0x281181081931,0x87f010269210b7940591b83adeb3686906e988002387d9266d7006936c7a262c622ec104367faf80024aec02),(4,0x912902881381,0x618003257b0103e800374fb849f0fd8f50c043ed686e60fa5f688800d55f60e69ab1d2e01fde816),(4,0x182082932922,0x1434362c79b75b669b34ab7001890e44826f35ef9a5ce860aebc87aa4180b03dab32d3f6dc802),(4,0x903882382282,0x1886f9e86db2db1322574420188e7d826d802151ff0c0ed1d0091a7cdb307079a812),(4,0x83933923913,0x866db15544061072600ad37d0801560ffd930257f9b2c01cfb68316e1bb83cd48c0e0d7b56),(4,0x883383283183,0xd800fd6a0630bc2014c0cef3493600e4f5024c023adba05100c31d8224dbc283057e7f76e),(4,0x307207107007,0x1202ee2300072ee8f5b00915c000cab4044000c91ea20228b5004c3028936c4941b007517f7ae10c806f161059000da4ef66),(4,0x217117017707,0x9b72b6c53602d6580035934750468931f212b406d9a400751c802bf7a1f2),(4,0x127027717317,0x1b60002f77b9b02f731d10c69ee6ed0d0178147a029b9239cc86dbb8a00301f80017c3d8db0123b466),(4,0x37727327227,0xd82238db50b2def36ae3b0c206e5a0603d49a7442208f19b0018c37923090027859d1cdb6dcbe),(4,0x737337237137,0xdac212830006e81f69b25abcda8370bcfc878a2d7b7b665830008d37e2e6c1db7001fb694614ebd4192),(4,0x377277177077,0x9665e40260be7c004cdfd918766db04c36025c374218021c5f60926eb6dfa),(1,0x777,0x6a1cdf0821f2ed012)]),(2201224,[(4,0x930920910900,0x60304903d800234bf111b68edb728bf721b0583c1e0064da5b36007fb4069c2),(4,0x380280180080,0xa0f01930fa2260001097ba906d934607831a3c5e460d4eec3a146cc0124f20493cac0217e1002d836b9e1002),(4,0x921911901880,0x1b010617dda980f18ed8466c0bb7d82183a5d1bf42ccf005f4c000b3343435c79b24d8e5e55d1adb1aa6a7c82a),(4,0x281181081931,0x4c2940fba5b23272489a0a21b001abf7f59807c1f633c07f880041cfd5d81b76cc0bd6f84c11b3f3be),(4,0x912902881381,0x436e9cd801640fec986a1c19e6c3e42002f6107a8326f00b9a47e21fde6cc5bb643b6),(4,0x182082932922,0x64736c19026181ac2004a87982185e6f81ff5d1f679b72b20004a1f6accb423004dbba0912a643a6),(4,0x903882382282,0x13538017f17fbb6db346a1d0d8bb6c005fa78b3032f3d8270c8d83a78474d6236c9f6cd002),(4,0x83933923913,0x5400dea8d2c8c00c41ee59b30032919d00db5008c7f0744221ba7f2183e002ad65002583236c0227efa2),(4,0x883383283183,0x2832304566c384c07c9a85b300491f72a86c34bc2ec49b0053dca0264db520258d1fa),(4,0x307207107007,0x1b6e0d000803728156c019e7b34859edb44db20f65c08e86607331c00048ba8135801667b62649b0d9a),(4,0x217117017707,0xb060092dbdc58968003b2e78a21880bf4625a31817c3002a0730610c190ae6ec3120552ae009ec9d0d4d82ab45c8620b157c0007c6fc2),(4,0x127027717317,0x20bc3eccd909faadd6948604dc01a73bc84a3c978063460001a8e82a302892c000515b009b001836a0098023a7bc6),(4,0x37727327227,0x6c7c9bc002176c21b0597ef60c200329b5f60a2f8001bfbe9221e000dabef88254f800fef40a280021ff6cdb0005abeee),(4,0x737337237137,0x323036c75ee3b404d82d62fb045436ea0e09c8765064bf1c728190d58d4089b1181327a32),(4,0x377277177077,0x1d00b26dec3a46d93fcdb00091ffc141807a43db2191e806dbe4d8001727e1b0df47c000529eae),(1,0x777,0x410e3b004969c81282306)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g19ok : ∀ e ∈ c10g19, c10valid e = true := c10good c10g19
abbrev c10g20 : List ExplicitEntry := [(2401928,[(4,0x930920910900,0xc27c1801609ce05001334c001ad3a2d202a5fa5adb461e6b90947c4fc017e66c29b20ab6f9b08396d8003dafd1816123d86a),(4,0x380280180080,0x2007a9d2cdb000141be6cc72e001628fd982be47dda2834051cfe7482114439b84d969e2341730213f1a22),(4,0x921911901880,0x108dd3800ffbcd890c08dc6600146ad01988f3362c5e7c038bfe8e8800191f908067e3a3110d8029cf5d0e6c9245fec3a),(4,0x281181081931,0x30dbe10de26c000b65e828bd001202f7ec9267538005f56a06237690951321d855d90000d9bdde),(4,0x912902881381,0x4c01912782e0db979957a7005b97a22c11f3460c46f4c4bf0054be41136df1b16e9299602a),(4,0x182082932922,0x1c00d34d8e31ce7e8c191b666d800947d5960db4527618010e7a6a0b15e00f591fb4c5110b61e2),(4,0x903882382282,0x1b000d713d0c424f806732bc1937632de0252fdc23eaae003f6d0c9b84db2763563b076),(4,0x83933923913,0x401cd97982d6142f374d8001749f276c00717f84db151b60015cdea93873704c157bdf412),(4,0x883383283183,0x1b08c047c6db6281c73a0da6004907b3703066f534a72011f2e000135688b6004255f88438584d8103fa6a),(4,0x307207107007,0x245e41b01040002e7fe7300d77b0053626280db474c0c474684019fd8001727a32208000907bd56dea),(4,0x217117017707,0x1b0004607988140c14cb8cf2d09689ec7b6394836009cd68c6db6ac400391bf9236010c5bfa6),(4,0x127027717317,0x1804126db366268dc00750720e236291bc2c01300572d414d80183a7aa),(4,0x37727327227,0x9b14db0585f2e846c0a36e809b600713d11468246a1800185e908f6b4746d92),(4,0x737337237137,0x1b6c8181803d3e92c46ddd0609f9fd9314c3082846d136012c107cddb003367f92),(4,0x377277177077,0x1e24ccfd08db6d8240047af6e6824ac3ff42b217721a0e51c01f8e6a900017d3db195625c85a),(1,0x777,0x3a8d000113f93d40a601567a83a)]),(2172552,[(4,0x930920910900,0x14202b4a75d116db9446df21db170027c5a52640acf6643a5808ffc012ec2fb28222b801c09a808c3965022),(4,0x380280180080,0xb49c8603620fef6d819a2f7208c201ea5347c6d8261b662f843a3185b6ea0ccdb61ec287bd9c9df316),(4,0x921911901880,0x50d1a17b7a1182767387c80e2ac00611dc221d0024d7a6336d800179fa086c00663f14c06a1ec0105016b60c860e),(4,0x281181081931,0x1000683b0a6c00350efab50db436191c75e0002e4e479030be88679b1d00005dbe4e81faf001995fc50470e),(4,0x912902881381,0x50001e9fd989630811364069b9e0005d0680931be836b0131800052ff86d9258182a28d7a0120db600045bfa2),(4,0x182082932922,0x40438bc0047c743536dc260dfcec191800395f8be3af3edb89ab600b2390dfa40005c9ec8311e00ec7c7c2),(4,0x903882382282,0x101afbee4db7290287f7474c830cc0f00116fa1b10c051763e66c009f9f94400c5f90a08ab21b16),(4,0x83933923913,0x28102a773200b153dca236046d92478b00ffba41b009c0e8144004b2f5c086602cb4fa5a),(4,0x883383283183,0x36c08143d6e2000e04f3446f5d85dce400016edf2c9b66d8560c0128ea10cc48066d18d9fe66c0a),(4,0x307207107007,0x1b68e88ea6e5a1a404a9cc1c3026737364c06a2b8004e18606886db8681027800c5cf706dea),(4,0x217117017707,0x1b65e4403f89d39e601ebcd0126d802d333f8d8089ccfcb980b9fa3cd5060168da0866db45b6005237e2),(4,0x127027717317,0xa0e820c2a6d3b7b6cc351bee0acc29bf800483f22c9fc800168fb067117b08000ec3f2360df22750d6),(4,0x37727327227,0xd8bf8b001ea79037cc0103e580acdb009c36048005fad0d30c041e6000c91d1820001657b24d0002f9f5122fe418a),(4,0x737337237137,0x6c00043ff2040002527e4c801bdf639eee8c01dfff148d80bac47ea2000a01fc241ca6f431583fa7306),(4,0x377277177077,0x6cea64068ccd4384d9083e7c86d9d372f6044b760a91b230531da87a),(1,0x777,0x69076d06ded06a)]),(2270856,[(4,0x300200100000,0x602386a083f1cd809e357e19018df94086005c4e8c4706002c9f6430db77363f0cf000c25a030c7b60088e6b032),(4,0x210110010500,0x43fec07d3f0001f8f13616fc6001b3720aa004e3da00366090cffd00c355e88234b46c9b6ab6d82),(4,0x120020510310,0x1b6f450011a69acd673fcdb103fcc0065cf7aa6441e6c00047cd8e260021f5ea919042ae00081ce767e6f99a),(4,0x30520320220,0x36da361b6d1141b7202eb1b00009c3474c7721840d470748ae96800164fc901c43000b33619a),(4,0x530330230130,0x237eb0153b3de3e460005fbfe21b00015f7f6e9803e1c001116c23196bd800261bc99436418ad802e5ca0e6),(4,0x350250150050,0xc866218a4051f0d10da425917bd1bc5b6c104262d093070bf00080fe460d1fc802),(4,0x201101001550,0xc400fe0015d7a3660173350f4578d86c000140ffadb00087f000084fc9860c13ce8d190d2a1fbe62015768cc619a),(4,0x111011501301,0x1b2b504698375da3b660420c3029b000be7dba6c0013fffaed8308e8964c00022b7c11b0018af92),(4,0x21511311211,0x8008f3d04db608cadec3476db6c9b80e84d729858973f711bbc901a),(4,0x521321221121,0x4c5a8f7494c7f638015a7e844c40d3a7b4260da1f60524000072cf45a15fd0686cd83cc7b1ab6daa),(4,0x331231131031,0x40db3302e11f484d40dd0b818a002b005802e01a3b230586e003967449b01386ef9a6db62093bdb64e),(4,0x251151051531,0x1b0097efd80a8181257a1136016ebfe24dd00b4603a1e230b0f7b70411f3cc035df62906106afb0000c2fe2e),(4,0x102002551351,0x50c019dd1f7b40034ef6acd94fc16000c2ad2cdb276646a0a98ccae01749d2991bb7c800026af37ca2c580088b460e),(4,0x12502302202,0x460007dd7f1b0464fd826a00d8016c4fd4c07c3d0c56dcb3088539011a0b6),(4,0x512312212112,0xd85c3f001f3760043e4770000f6bc9074b90d8980e487b025300030fbfe6c0023c1f0621be1862e),(4,0x322222122022,0x80050ff6260000a2bf9e210c204c12fdec9982c7300188ea08b0f5c980038bf4026daa05663406),(4,0x232132032522,0x180142e9fa6a1800d8bff4d874fe00bcad099b6a8794d0046b5479b60322b5ee854bf00265bc0a0857b63466),(4,0x152052532332,0x630b9c000911fa30059f80025eec151800dace258076df413941b0f627d180c18c018a120b494a00f8b7a11e3aa2da72),(4,0x3552352252,0x1b0e5ae6c86363a1bb72836003546ff5a06005fbde89b6c01d8e4fc2a0c0006a9fca301e73600106f6250eb0032aca016),(4,0x503303203103,0x4004cdedb2dbc48c5c0d6bb7ddba01aabc8698270344481242f0005103cdb24a),(4,0x313213113013,0x1832ce96a58e8689b661f7fd0fd4d9b9b6024960bf0c08aba190947300059ccfe6040003617b06),(4,0x223123023513,0x65828c02f2e809b0e2547a0c82dfa37ce6d800848f603080410edd4f9021a68000338f988d02eb0af44a),(4,0x133033523323,0x1ddb8000e21f26233ce876f40f17cdc36db1446000b19fd6800f0bc000b3f484436f91004954f7d2),(4,0x53533333233,0x8d81b6e9861a9b002c3750d7141b6639773a4431e9deec1918c1aa),(4,0x553353253153,0x3601eb9e892015659e60434831666d800d313483000593b089b6c0b3be986db766c0421fa1180fd7d1f2),(4,0x305205105005,0xc047cc00266e419280477fff470c0060df42240004c4f04c103ba00033efeb180044dc000509a22857f41a),(4,0x215115015505,0x8603e2c7dc886db240805eda140594dfe6dcbb6c000da7e54db6c9b604006),(4,0x125025515315,0xc01127f6cb6db248c46cce7418200659d42d984ebcf4db001cbbdb04436d80450112ecc0003a8d846),(4,0x35525325225,0x40f537d7b130234f2054c0e2f8008ff4b3040a9b404caec6180acd92683b304c9e00275e836),(4,0x535335235135,0x18468bed860c100a4c4d80080fd13013acec29831c3a80b2303abf6c9da350f7402),(4,0x355255155055,0x82bf2c00419b086dfb9b0395f4210118799ada02ee67c8e8cbc4b4c0da730003f46926d801097412),(1,0x555,0xc2d718007fb50236270e9a5a)]),(2373256,[(4,0x930920910900,0x1010374366e0257a350648cbb61168dc100091013e5511a4df7405b04bbbedd843569f4d1ca41b72e),(4,0x380280180080,0xc3131ac86f8b06ab386d600581f901305c60f6c9b60001277f9000493f2c400e5ac000bab47366feeb9d2),(4,0x921911901880,0x1a8726d800c3bf9b886db6c47c9a3176179f378660eef11690cb002a927a15100081fd82),(4,0x281181081931,0xc2021e64b21818fc16c0a6dbe230109f7b749ba00f4173a1c80456f6ac876b600036179a860a26f000185f8a),(4,0x912902881381,0x6003a7f61bb0d814c0074fd162016f7ef5110b64160003a2d3da834d5d36c0db2d77ff432),(4,0x182082932922,0x4c47a5934f1408236f11a7262121d41020007adf44d8bdcdd0460574ed019b22283a8346511a8356),(4,0x903882382282,0x1b6cd36c12177ca0e4600652fa819b011eee8648016163dd36db8536d8a0dca),(4,0x83933923913,0x37821c96e883c7cc4e0012ed686cdb004b3600012f6866d8001093ea843691b7a9b006d223e06e348deb74d6),(4,0x883383283183,0x137e49d9001c854fe9360093eea0810dba23381574000635fe086d8318efa056c101a),(4,0x307207107007,0x118fb60ffc6b4437604bdc9a3463c5d86dc260006e4f16236df1b6e136028c86c0a40c182),(4,0x217117017707,0x83b3d721afb4e536db6480005e6f92196fb62db6d8b11a93631d837422),(4,0x127027717317,0x313dc9800fc59a31b0263ee00037ed299400f486946c001b4fa260903c001757dad81c9a4bdbb10cbd049cf098004da6001039a6a),(4,0x37727327227,0x3696f773b7506021c600195692900971efcd801043c1cc0163700220e8cdf83f4e40002d6f9446080a6fed92),(4,0x737337237137,0x260003ddfc48d800040feab6db6d8d81e93bd149b6d91b6d8a9b1115fc00095fa842c01a62744a),(4,0x377277177077,0x24190742c002e3680601675d0298ec47419696b00264fadc8d135000665edd24a701583680ca0da2),(1,0x777,0x58000072bf776db010629c20a7e)]),(2143880,[(4,0x930920910900,0x6069c3d1584cf1801ca5a7a2035b86001f1275b6dbc41006e0700217e9e70da6568088c561b6dca),(4,0x380280180080,0x1b0411cbda2cc0ea4ec3a2988b7e66a1e0568eb4a59840b95a1b6ed858d300487703617a2d1b96),(4,0x921911901880,0x20002b2e8b791f3360332c0041bb0231a9849bb61fb300c9580053fd3591b6f960097b9076),(4,0x281181081931,0x1000737a50c36dea6d800163fe1b0094c6000249d15323a53166cb4a10d1d330035cd60a6),(4,0x912902881381,0xc22e1a11b6d9108c3d5f83a819b6aa081f98243609c2914dda687f7b1d4e),(4,0x182082932922,0x130001f87c08c00b3fdce7b40f71bd316407b2468cc8e4028fe6e855112ec0d1bf53004a71ffab043195a02),(4,0x903882382282,0x868cc2b6f1c6ec6dcc0d4299a8326de1b6f51512e86dc8b11d0d8b36462d860ee4316),(4,0x83933923913,0x9b60d991fb8096d801d69fba6177b802aaf4508f5260000edbe4c0293f748565fb6a6cddc99800099f4b6),(4,0x883383283183,0xd80025efe11b25a3abd016340624000149ff89b000497f60d53f4001b3aff26195ba32a0506a),(4,0x307207107007,0x4c24463cc4db74d9b29768a7ac755c80a133680006e07f4db600032a3e1283761b45a04802),(4,0x217117017707,0x1b6d9a9419860c003d8fa19c506d04fad000329f24a181ea76ec15c8180977b009b00254dc3d91c2),(4,0x127027717317,0x1b809495b305788d5f89026c31d119009fdeda3e6d8094d70000e134f23b0035ca0d415f8800b66fecf4103659b9c802),(4,0x37727327227,0x222891d6824bbe6f536c5e01597e82cd8000d9bd0c0d5bc014f39e0e040daab615426b629e),(4,0x737337237137,0x1a6364d0e7d8b788428fb58004f8b48521aeb1fd8024f5d1b62002b2da05440242dc00127ad15920f7801b4e782),(4,0x377277177077,0x1a8fb68db7e9b6a0dc6b6ef3436c00369f6a9a60000ded1fa451276a0d1a01ad7d1481463d82),(1,0x777,0x5004f1fe86a058df0107d2f36)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g20ok : ∀ e ∈ c10g20, c10valid e = true := c10good c10g20
abbrev c10g21 : List ExplicitEntry := [(2471560,[(4,0x930920910900,0x8bbc0190746989283b410b6c0001d87fa866019b63a588e94218326c5a1b16),(4,0x380280180080,0xd436248008365a2a61b6d88b9e6c5ec476054083552fd9360737ebbed6d8002f3f06),(4,0x921911901880,0x3e1e6d560821b0f508004ca1bc1b6045c16828c364b6003263d9cc5828f766cdb0145990daa),(4,0x281181081931,0x83533d11db00416bee12303a1e7690044ba5fc603fcdb3ae6bfa03342f0219a52400a2390e51b0573ada32),(4,0x912902881381,0x44fa32500ca7a1da40061fec95836e9b002ce4fa181062c00145f63da10ebec90803161800923cdc2),(4,0x182082932922,0x1b04d2f800623f4328081c8d0540438d87246db00013dfc9360361fb0587ebf003dc74c6b06000807f336d92),(4,0x903882382282,0x160c015a278391cb4c0062cfe0db6ed9b6e4dbd4804f87ac0cb608c3fe6066),(4,0x83933923913,0xe031b8bd8d1802e05f62909a5fd1baa1b0363afa0a6df0c1b64c46f0c0aa76c7a),(4,0x883383283183,0x6505580a4f00138696981cd8b000649a81ac585f00250e8091844abf8d211d9b6615b4862),(4,0x307207107007,0x3002d27dc282c667a1d1033cba130db790c5086db810db0026d3c14c00345fdc1302073bd896),(4,0x217117017707,0x23646201da12179fc00428f21058f6e590c150a90741a6d9236db98179fb68e),(4,0x127027717317,0x4600369d84302537b64860c001633e8088b281ea60fae6000b2b21d118001b7bede6c00054cfc0d8b61ea),(4,0x37727327227,0xec0195f96809c0499bdd04e46e813170ce8206178059fd0498441360008d0e5480a71c80000f9fedb20656f57002767f31b004e7ea0ce),(4,0x737337237137,0x86d4db6ea0a848f7664584c0062fd0cc46e604c7a3066120cd1c36122bedda),(4,0x377277177077,0x8b6b3cdcc0434ca004db666c178c3ef13204dbb34410e0141eada0f53000323f3307e8f000f29fea),(1,0x777,0xc15813df1b1000fb5006)]),(2115208,[(4,0x300200100000,0x983ab2dba00365f004bda62463b00478f6806c02e4fd93a03fccbee190c00842f566d31c80240427be60e),(4,0x210110010400,0x360192b506ea24e01021b90864860c000f1708116db08cf47c4e10304e1e00266e8242804320800c23d9a),(4,0x120020410310,0xb062b21b3f368987bff001183f46d83d09da40090297078001565fc135b006d3a000042de6f0e6f218a46e5e),(4,0x30420320220,0x10c8e01f204614758030bec7a176e8c0c09e1c862f3095590d58918f000751ea8a0d136c00020df86),(4,0x430330230130,0x37bd86aa36e5f36d91b62c2edf6d81b426d63ba4a5fad000e639e86098fe001596c72),(4,0x340240140040,0x1e803773d5b005c21f9b360a22bea00980118fb5536828626db1288e6d82),(4,0x201101001440,0x10db27f38d720c130b1bcdf26c59b02c7f0024afbedd803e81c812704e66f743886dc2),(4,0x111011401301,0x111473136e9b6e190d1cdb015d49a19086d0000853eca6c011bbdb173603c3d9f82),(4,0x21411311211,0xc09e380087f507103a0aec251001926102a8007d0f366d80049afb64360000833e950d3cd6c00187e8262dc3c81f2),(4,0x421321221121,0x10d824793dd24e60c01aa0e236d9f207f9a4f70c40012c761e9057c5a82986d82),(4,0x331231131031,0x74dd180ff86d25025c688b1365d18b69826c01f3e944e511b0db29bb0622a),(4,0x241141041431,0x9b50866e46c001d377d35030c96c02777da3db00892ea1085c9ca0724c0174257ca),(4,0x102002441341,0x48300675b5032130cf80241e2fe64dc9b6ddb640c08b5aec3b6d8001f37ba21b22b7ffa28204d1ea),(4,0x12402302202,0x80ba5380051d76166d038ccb4d358ac7d8606d806343fe0d39827fdd3a40c03b659faf44119c7b7a1a),(4,0x412312212112,0x36df36112ded19b6c56907cdb60cc33fa5d417ef9b40a9869045287a1b36),(4,0x322222122022,0x1836c000c93d88879b0f0e34d894c5b6700378e46db7505c6e8746121739014c0324e8718ef21ba),(4,0x232132032422,0x1b62b5184bda3444033a0cb94c007db7a0d36002a59f94dabc0234f50b4c00027abc01c7fb7afe),(4,0x142042432332,0x36d99803d3fb629370d840019c81b08d36c86a3efd08c0503b00b081eff1b0ed8b03d1da),(4,0x3442342242,0x6c2b3de000c7ef5141aa6c0ae7d3db2fa040e4bbd40d30db45e22a15e103a3fbb0e9c8039d68dca),(4,0x403303203103,0x4d0408360fdb21000672e8426d9b9b4832509ed884801d854c4045d12b886153a80a),(4,0x313213113013,0x401abdc000935a0a3daf206d5f3080590dcaa18027ef9404f40e01736419dbec000230fb3314413a8124001361f06),(4,0x223123023413,0x236d89305787ba1dcc7c374111b04db228b346ea03557581b1a0006c5f0e),(4,0x133033423323,0x26fd6c0b1fc000887d9ca02864321888002d47cb30f0bc20736d801289f54c90db4a100d02c006fda7a),(4,0x43433333233,0x1002287cae0636600458e1022202025bb035b01b03909461ea3d4f3629b6d421d2),(4,0x443343243143,0x1200033afda84fd50c02fb669042db66a82362b0031296946db00042de29180389fb322817777c0074a7d6e),(4,0x304204104004,0x11b0791ff45263a2986e8469b72d808ff74064143bec3026ed9b8847bed2dd83218e23435026),(4,0x214114014404,0x20de642180115fe6e6164708316022ed1bb936ca0d04250000b7fc8200032578a),(4,0x124024414314,0x884b170ec66d870187ad099b89960ba1b7610cd32f547002a86d116004b8f689b6250600a1bafb2),(4,0x34424324224,0x241bb11fb80407d84744566c00beaf404090ed4196c01f6b179aa0d80100c7d26c9033ff002b6df4e),(4,0x434334234134,0x4c109a2e5011b9fc86d90aa320001b0bc950d89bbcde9c95cf0256700006fde261b60071bbe1e618d50f0018d1a38a0d82),(4,0x344244144044,0x107071d41c400d279f09b69a7d0dc82aa0c026bb4a4d802386000595a58436d536581898007e77b56),(1,0x444,0x36010a4f7cb02aa7fb006)]),(2442888,[(4,0x300200100000,0x46c0c03813dda9803544fba6000110f8a3f1ce1f6c76500b47ecdb0011a47d16d9a),(4,0x210110010400,0x2300285d189b36b00649e00d59fbc90b99e00010a3cd30b5273020393f140edb060edc00093b62454ae1052),(4,0x120020410310,0xc10096913b08b6003347e2c2190eb7cdbb9816781940ab9c64ae00068d7ea9b0026437f1808ffd82),(4,0x30420320220,0x2602bef4a3305d1e068889abe003a3ea062003635d02a2076b18c20b71c9e43b4d803227b530dda),(4,0x430330230130,0x6db876e02073d69a981937800b67788814bef61b223004dbbd08db048c037eaf21a9b000266f8a),(4,0x340240140040,0x23005883dc9b001fdd1998250f800addfb3041ce4307301757be7918006c2fe6614a97210a07c47c0012f782),(4,0x201101001440,0x9b74ea0a213a090dc9cd56088438002ca76388c8db78c460009c3d96db16),(4,0x111011401301,0x46dbc4c0494ce8c5960a300264f4f5005381edd081db55fdd080402cdb6900941f374832f13c008c714006),(4,0x21411311211,0x70321279025800a8768c9105b7051a0b36003c4ffa8810d536f130d88e003e7e4002bc7802304f06),(4,0x421321221121,0x17aee800111cfe1418030ff68937321753db548001ed7f890278000315f7ae0a1760000103ffb46d82),(4,0x331231131031,0xd80279d1e846da3427a7d12d030ef80100b4173022eee0002e368ac384d1aa6c008e86f36b561e70e),(4,0x241141041431,0x6d8000254f230db8736f046aa801ddbb02d1b7e880089b800112692b0d8a),(4,0x102002441341,0x1021761039354db01f266d35e6c19a4c7d0691e12688f38bc86a6d5f026d00db68e),(4,0x12402302202,0x20347fb6e0947b800fd68f1e6d37490680d11804264faac6f574769a0836df00023be8611032dc9fa096),(4,0x412312212112,0x1b6c5609adcc5300185cfd36c004e1e0a86fcc2e61f0001247c59b03f62cf68b60200f5a12),(4,0x322222122022,0x6c00ec8cfa0ebce80007cde8a0173ed03ad992e5ec10401d2af6106c7fdafd0d36fc4c7f8005507ba),(4,0x232132032422,0xc75e5840494081933fa6a6da90c9eb50f302c034d802eae164a3cdc26db60d03b75bdb6000a07fde),(4,0x142042432332,0x9981b94c5741a603a7350444303587d84203ae69bf09b6f4320e88cc60cd6c00d69b1ce),(4,0x3442342242,0x141b6446da39b205360654694cc01997d46180af7f9e8e46db6d54383456),(4,0x403303203103,0x36c140fc00265ba5a41b949875e47351807bf600493a4312e7e2590cfbdbb35086aef43614c04fe7d022),(4,0x313213113013,0x61575e8c4cc5d2f5025303c65ccd811c3a63461d06ffc01e768ed9b31602ab639a86d9a),(4,0x223123023413,0x318d06008e6b4a2c099b20b9b6200a1dec1246da9862538003fbc843320140cb144dd802),(4,0x133033423323,0x69b036003fef8a6d80021ffd4c605fcc1360113ec0adb048c004faf548025ec7432),(4,0x43433333233,0x8600cdac20736c520031eec2c33cc80006bbe6880032ede8b60365f46730c00cabdc08d828775d852),(4,0x443343243143,0xd80a40e92b00769ec421087cdaa8001719f266c003a5f7306f1e001e7fb049b6d8db0003d6782),(4,0x304204104004,0x1920a0c08b4a2f14d801775f564010ac7a2110084ab44520c00f6977a30501b7e80115fa3a),(4,0x214114014404,0x5001a6ba8618646646091f5f7a61d5d90cd36005dc57d8db2938eda06730d493a82981d639b2),(4,0x124024414314,0x8c02d6f000654fd92364e980065be86d800126bf84cd06984162f3f3000d26f14c4dd7cc946019978000240f56),(4,0x34424324224,0x983220299536940800f0bc20465bcad86c0c0527f468f18361b899fd2881cb5f4029180711df81b008217b096),(4,0x434334234134,0x460010ffc9b6cd1477fa332b3dc00be4e47b60133e34c5b004c4c0008cbb060d5b21bbcd036db940153fda852),(4,0x344244144044,0x8005cbfe2f02c7e804d864639a02c1b00bab7629a86c5cc0228c7e49b01af9478a2ee7a832),(1,0x444,0xb9fc05c33d0e2b3780022247d2)]),(2213512,[(4,0x300200100000,0x10581a9818a70d0d330198063000085bac980046a7f9cd813f5fd9103cdde000ba34c48d943c297a51851cd1ea),(4,0x210110010400,0x4c25356ca060aa9c0fcd92d58361f32000823e0e6db34f17e09f096a18a6006346862c0de2),(4,0x120020410310,0x10002ccfe8300da8026470ee00113e106a6c50840951a73434e1886c009a2fc24008bf7a22),(4,0x30420320220,0xdb067eaf6b413947a0d1fb64002ab2dff36a04417d4d11500551ef0db6cd9180b038c4207ca193ade),(4,0x430330230130,0x4c005507b9400ffbcc150369cca0030f9078006d39e2b089f9c9805fdd411e6c00d9bf68b600bc86f8a),(4,0x340240140040,0x368c3bffc3d186158380007caf3440092fd1a086db5790806defdf419b00220ff69d0d92ee7ba41b6da2),(4,0x201101001440,0x185ffb96032d8059b5dec9b17c147da8eeda3e301fe6c0805a822c3632c62760e85036c0d9551b8f40a),(4,0x111011401301,0xa0c00472bda84000027d7e280ff4d845adec0003f1e4990731981a2b0edb21801fa0f31127a329b781bde800d70e92e),(4,0x21411311211,0xa1820d5f000118744518036f5fd8a98d68bc2074e8d94ad0d9b0088534948600c1c7a1a9bc424078402c40e7412),(4,0x421321221121,0xd800ca7c5b02883f6c986d73d9261e22f80013074722784d86e893ef3c43a2f601b96bf026dbf501fe),(4,0x331231131031,0x1b6da41fa7f61548001ecef67f09f7b1610f1c98297f5bfc13e0b002a1643cf01fe6900561213a1860008dda1a),(4,0x241141041431,0x699346d8d80427ee14db0aacb700004ffcedb6f7c07f91b6cdc6021bd1b444c2c2b004b06886c0117fdca),(4,0x102002441341,0x1b0045eaf96cc1246c97f83746a6db22e03cd0c5b4fc00268ec4b15c7e0154be8f5608c67a30ec4a),(4,0x12402302202,0x1326086902482d4d800ec39004db02db05d1ea51a4013ff800288d0911b0000779e6f21206a66486c22),(4,0x412312212112,0x2895b4624f0aeef3d30109d09720bfd3c4016bb434dba36cda84a873e83c36d801dd3f86),(4,0x322222122022,0xdb7cec187ef202450000989e22acb9d2081b60607ce5802b79d8450018f6500ada836),(4,0x232132032422,0x6da9809f7a126dc1b6f19b04066c0028dfc526001f19fd9b000c0fdca),(4,0x142042432332,0x181ddc7b630a80ba315376a00887404c04d07db261b87c60001448fa110e4201a23fa72),(4,0x3442342242,0xc0189174f536d2446afa0130291acf91b6500d4948f4a68057d70005507426600aed8d60c59e89f3a34021bf0ca0e6),(4,0x403303203103,0xc07133501366c054856e8d8a306ee7e826948ffc834362c28fb044d69c00776d4004600043c7da),(4,0x313213113013,0x860113f47d069b6002203e69b0317dfda01323a8c86c941b042287d34db0091a7fcd8801f4a47b36c34672fe84e),(4,0x223123023413,0xda9b6f14c00b99e4b09409edd241b14c013b78f453000268f984203745cfa2a),(4,0x133033423323,0x26cdb6d8c26123c82b301a57d9069fe6c1cd8c2cd80b9f0fdb969f1d801b1da98fa62),(4,0x43433333233,0x1b6db75190051961a2325020d89e80db60031d5fa24a0c3d37a698347e0030bf20c73daa6830d1c460297ff7e2),(4,0x443343243143,0x4db00022af75419ab85ba2a6c001562fb6a2346db14a0d8ad8421b0024bf60a986c56c1ccd4bdc2),(4,0x304204104004,0x1827d68d91001279ec136df2688ef7e6829b60002d3f030216bf50262cfe7e20019d6f92),(4,0x214114014404,0x118e41972805025f8cc19a6118f375b3602b80049cea08a6070eac76c00595a221a16c000151fe86c07a3c002106c22),(4,0x124024414314,0x18474e744c0f917f4426c0b89bd8901d37300054a686982616a0e0218b36ccc4561800a93a2a),(4,0x34424324224,0x400920bfd36db629b0aaf9c002f41b0aec52ebc00270f4421b6e6101fd8000c11ee9475f007a1bb0b30284a6c52),(4,0x434334234134,0x11902a5030842ff7e9b78602735ee5202106a0a600dd5d109b000de7be9ed915f7fa12),(4,0x344244144044,0x7dba83403a079d00db131a3e8866680d31498000815f258d7d43092c757404db001f8f3d09c2),(1,0x444,0xdb6d8288d5d14c8d8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g21ok : ∀ e ∈ c10g21, c10valid e = true := c10good c10g21
set_option maxRecDepth 50000 in
def c10rows : List ExplicitEntry := ((((c10g0 ++ c10g1) ++ (c10g2 ++ (c10g3 ++ c10g4))) ++ ((c10g5 ++ (c10g6 ++ c10g7)) ++ (c10g8 ++ (c10g9 ++ c10g10)))) ++ (((c10g11 ++ c10g12) ++ (c10g13 ++ (c10g14 ++ c10g15))) ++ ((c10g16 ++ (c10g17 ++ c10g18)) ++ (c10g19 ++ (c10g20 ++ c10g21)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 19)
    (selected : c10mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1510210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=9) (cut:=7) (depth:=3)
    (prefMode:=c10pref) (by decide) c10rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c10g0ok c10g1ok) (goodAppend c10g2ok (goodAppend c10g3ok c10g4ok))) (goodAppend (goodAppend c10g5ok (goodAppend c10g6ok c10g7ok)) (goodAppend c10g8ok (goodAppend c10g9ok c10g10ok)))) (goodAppend (goodAppend (goodAppend c10g11ok c10g12ok) (goodAppend c10g13ok (goodAppend c10g14ok c10g15ok))) (goodAppend (goodAppend c10g16ok (goodAppend c10g17ok c10g18ok)) (goodAppend c10g19ok (goodAppend c10g20ok c10g21ok))))) hp hl selected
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
      have hb₀ : (signature ((Nat.digits 10 p).take 1)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 1510210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 1510210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 1510210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 1510210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 1510210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 1510210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1510210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1510210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1510210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1510210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using hcount) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H3_R1_H2_R1.H1 := CryptPrime.PacketNew.excluded
