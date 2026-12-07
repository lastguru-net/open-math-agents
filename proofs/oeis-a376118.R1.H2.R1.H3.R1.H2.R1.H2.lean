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
def c1pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (1510210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 3543010))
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
    (hrange : 1510210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 3543010) : p ∈ ([] : List Nat) := by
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
def c2pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (1510210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 3543010))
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
    (hrange : 1510210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 3543010) : p ∈ ([] : List Nat) := by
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
def c3pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (1510210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 3543010))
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
    (hrange : 1510210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 3543010) : p ∈ ([] : List Nat) := by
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
def c4pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (1510210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 3543010))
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
    (hrange : 1510210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 3543010) : p ∈ ([] : List Nat) := by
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
def c5pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (1510210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 3543010))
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
    (hrange : 1510210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 3543010) : p ∈ ([] : List Nat) := by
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
def c6pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (1510210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 3543010))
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
    (hrange : 1510210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 3543010) : p ∈ ([] : List Nat) := by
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
def c7pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (1510210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 3543010))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(2901504,[]),(2999808,[]),(2621568,[]),(2703488,[]),(2801792,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(2696320,[]),(2794624,[]),(2638976,[]),(2623104,[]),(2950784,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(2721408,[]),(3049088,[]),(2893440,[]),(2991744,[]),(2635392,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(2963072,[]),(2733696,[]),(3061376,[]),(2705024,[]),(3032704,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(2803328,[(1,0x0,0x1b7276)]),(2885128,[]),(2983432,[]),(3053064,[]),(2897416,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(2995720,[]),(2536968,[]),(2527816,[]),(2540104,[]),(3049032,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(2922056,[]),(3061320,[]),(2934344,[]),(3032648,[]),(2687112,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(2785416,[]),(2658440,[]),(2527368,[]),(2629768,[]),(2670728,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(2769032,[]),(2539656,[(1,0x0,0x320f164f402)]),(2654856,[]),(2626184,[]),(2695816,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List ExplicitEntry := [(2794120,[]),(2638472,[]),(2622600,[]),(2692232,[]),(2790536,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
abbrev c7g10 : List ExplicitEntry := [(2663560,[]),(2532488,[]),(2704520,[]),(2802824,[(1,0x0,0x3fa61010d04a)]),(2918024,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g10ok : ∀ e ∈ c7g10, c7valid e = true := c7good c7g10
abbrev c7g11 : List ExplicitEntry := [(2688648,[]),(2786952,[(1,0x0,0x808dba)]),(2889352,[]),(2659976,[]),(2987656,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g11ok : ∀ e ∈ c7g11, c7valid e = true := c7good c7g11
abbrev c7g12 : List ExplicitEntry := [(2528904,[(1,0x0,0xda8901a)]),(2631304,[]),(2958984,[]),(2729608,[]),(3057288,[(1,0x0,0x814dbb6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g12ok : ∀ e ∈ c7g12, c7valid e = true := c7good c7g12
abbrev c7g13 : List ExplicitEntry := [(2930312,[]),(2700936,[]),(2799240,[(1,0x0,0xda063022a)]),(2901640,[(1,0x0,0x1012f792212)]),(2672264,[(1,0x0,0xd91d042)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g13ok : ∀ e ∈ c7g13, c7valid e = true := c7good c7g13
abbrev c7g14 : List ExplicitEntry := [(2999944,[(1,0x0,0xd4190c02)]),(2770568,[(1,0x0,0x90b10d8a)]),(2541192,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g14ok : ∀ e ∈ c7g14, c7valid e = true := c7good c7g14
set_option maxRecDepth 50000 in
def c7rows : List ExplicitEntry := (((c7g0 ++ (c7g1 ++ c7g2)) ++ ((c7g3 ++ c7g4) ++ (c7g5 ++ c7g6))) ++ (((c7g7 ++ c7g8) ++ (c7g9 ++ c7g10)) ++ ((c7g11 ++ c7g12) ++ (c7g13 ++ c7g14))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 13)
    (selected : c7mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1)
    (hrange : 1510210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 3543010) : p ∈ ([] : List Nat) := by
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

def c8mode (k : ℕ) : Bool := decide (k=5)
def c8pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (1510210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 3543010))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(2901504,[]),(2999808,[]),(2621568,[]),(2703488,[]),(2801792,[(1,0x7,0x23be8c4c01356f56)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(2696320,[]),(2794624,[]),(2638976,[]),(2623104,[]),(2950784,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(2721408,[]),(3049088,[(1,0x7,0x2878f6da70139d4e)]),(2893440,[]),(2991744,[]),(2635392,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(2963072,[]),(2733696,[]),(3061376,[(1,0x7,0x1436360a2f379a)]),(2705024,[(1,0x7,0x1e35f4ccc181db722)]),(3032704,[(1,0x7,0x4081346861527e41a2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(2803328,[(4,0x4320,0x90e8fff431964e64cd8db5db70337ccd961c67bd9b046800573e10400b51a366),(1,0x5,0x62819b6d8a)]),(2885128,[]),(2983432,[]),(3053064,[(1,0x7,0xb03f26f3a1802)]),(2897416,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(2995720,[]),(2536968,[(1,0x7,0x1848bb0a6d0a)]),(2527816,[]),(2540104,[(1,0x7,0x610617d81a)]),(3049032,[(1,0x7,0xda26db2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(2922056,[]),(3061320,[(1,0x7,0x20ac02e5f26)]),(2934344,[(1,0x7,0x22104d079076)]),(3032648,[(1,0x7,0x50d89820e7a42)]),(2687112,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(2785416,[(1,0x7,0x26d8ae066)]),(2658440,[]),(2527368,[(1,0x7,0x30028366)]),(2629768,[]),(2670728,[(1,0x7,0x46dd302b06b01a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(2769032,[(1,0x7,0x43f33400e)]),(2539656,[(4,0x4210,0x2023d6886dfb34802222690754304a08c01757b2),(1,0x5,0x86e6dd2)]),(2654856,[]),(2626184,[]),(2695816,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List ExplicitEntry := [(2794120,[(1,0x7,0x12050336010b3dda)]),(2638472,[(1,0x7,0x3608003e89a5da7a0a)]),(2622600,[]),(2692232,[]),(2790536,[(1,0x7,0x602573cc6014730059fa12)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
abbrev c8g10 : List ExplicitEntry := [(2663560,[]),(2532488,[(1,0x7,0xa0f4c7b98f60e)]),(2704520,[(1,0x7,0x1b22a000110fc2)]),(2802824,[(4,0x4210,0x4d49ab68a93e30cdc3ae857b78952368e45013433d15304a5ad8936696474b6),(1,0x5,0x189ab690208d9a)]),(2918024,[(1,0x7,0x41309cf1a2a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g10ok : ∀ e ∈ c8g10, c8valid e = true := c8good c8g10
abbrev c8g11 : List ExplicitEntry := [(2688648,[(1,0x7,0xc19070818a1b26)]),(2786952,[(4,0x3210,0x1368a36898299f7adb766de9808c6f04db048daa),(1,0x5,0x48322832)]),(2889352,[(1,0x7,0x3603ddf6dd6dd2)]),(2659976,[(1,0x7,0x5836e0d42a)]),(2987656,[(1,0x7,0x984eade816d402)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g11ok : ∀ e ∈ c8g11, c8valid e = true := c8good c8g11
abbrev c8g12 : List ExplicitEntry := [(2528904,[(4,0x3210,0x1be6618323e7435312bf8020dd41d99611bb9449ed03b520dca992),(1,0x5,0xda47486a)]),(2631304,[(1,0x7,0x13030a877416)]),(2958984,[(1,0x7,0x60073ef1241aa)]),(2729608,[(1,0x7,0x1322012c66fbe866)]),(3057288,[(4,0x3210,0x372d145228010f1e2599c035cc2014dbb237a850134326),(1,0x5,0xc0443cacb80ce)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g12ok : ∀ e ∈ c8g12, c8valid e = true := c8good c8g12
abbrev c8g13 : List ExplicitEntry := [(2930312,[(1,0x7,0x1865d3b0459b8a746a)]),(2700936,[(1,0x7,0x26c1316)]),(2799240,[(4,0x3210,0x110f3e746a0cd35074c1067fc0283598afe2d1c680194baec494bb406),(1,0x5,0x316e0317d08db96)]),(2901640,[(4,0x3210,0xa0d4029d26dc2db647aa5a08f6aba014ccdc2),(1,0x4,0x285d1d261a2)]),(2672264,[(4,0x3210,0x201643d350aa4f08399b1500f0bb16980c1b4a6df2902345b6812),(1,0x4,0x23626d016)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g13ok : ∀ e ∈ c8g13, c8valid e = true := c8good c8g13
abbrev c8g14 : List ExplicitEntry := [(2999944,[(4,0x3210,0x36dd03cd03841011f273d040dfb0c8f8d36f1c07f886db328d5a22),(1,0x4,0x2805d198011b7481cbe)]),(2770568,[(4,0x3210,0xdbb316361840c9b62d0310cc36872281dda054ac459404c5e75a2a),(1,0x4,0x103b07e8086ee)]),(2541192,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g14ok : ∀ e ∈ c8g14, c8valid e = true := c8good c8g14
set_option maxRecDepth 50000 in
def c8rows : List ExplicitEntry := (((c8g0 ++ (c8g1 ++ c8g2)) ++ ((c8g3 ++ c8g4) ++ (c8g5 ++ c8g6))) ++ (((c8g7 ++ c8g8) ++ (c8g9 ++ c8g10)) ++ ((c8g11 ++ c8g12) ++ (c8g13 ++ c8g14))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 15)
    (selected : c8mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1)
    (hrange : 1510210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 3543010) : p ∈ ([] : List Nat) := by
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

def c9mode (k : ℕ) : Bool := decide (k=5)
def c9pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (1510210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 3543010))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(2901504,[(1,0x87,0x1b66234631701ed816)]),(2999808,[(1,0x87,0x30b3fec002c59ecb847a1b5036)]),(2621568,[]),(2703488,[(1,0x87,0x3083ccc864d82127dca)]),(2801792,[(4,0x85848280,0x2606a91c261df3709b4551311ec09b40e673c000b279da0e5bcc09d10041e6e980bcfc000feec39b00925a3a),(4,0x57472707,0xc1800c6ff12300453fc9180bb7ecf9bb625daf0007eccc2136d8b6c0f4cb0002c7e9663647b0db6db70dfa336),(1,0x77,0x1b6db03b6e006e6f46)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(2696320,[]),(2794624,[(1,0x87,0x6db630337fa0a)]),(2638976,[(1,0x87,0x1b6db1b00873979a)]),(2623104,[(1,0x87,0x1016d9983a1eff99a)]),(2950784,[(1,0x87,0xd3e4cf6ef6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(2721408,[(1,0x87,0x11091b14f401c1a1f9da)]),(3049088,[(4,0x85838280,0x2002f3c0008abc8e81ad463f230c00688b791b6c13025e9fe0306016b8f766c14b1dcc35080006457ca),(4,0x57372707,0x26011fcf47c18ef950cab99280021daf929b08a923bc61e38725d41b2606ada22),(1,0x77,0x260063b7c4d22)]),(2893440,[(1,0x87,0x3624a3cf7a4381e1bba7a)]),(2991744,[(1,0x87,0x3141d3800cba6c11b0171dfb26)]),(2635392,[(1,0x87,0x88c65411f61060dda)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(2963072,[(1,0x87,0x81a2d800f31da92036daa)]),(2733696,[(1,0x87,0x100f07c000914f7640005f87ba)]),(3061376,[(4,0x85838280,0x2c0049de005c57f95b6df3900007fbd0dbb4d8001047ec9b762013368ecdb00581f66),(4,0x57372707,0x6db000935fd1022fbc00659741630d04303483f7a28a1c58015c1742a1829ba878a80e25c00231d34c76672a),(1,0x77,0x13036dfa)]),(2705024,[(4,0x84838280,0x40c659a39199ce36000427a726db0175bd7884004cde0008dbb02b6001dc0fa58641c8432017d5d8130fa61a7e2),(4,0x47372707,0x61800234f62b1ec2c018e1d253009ff421983d0001fffe8993847002e33c26d2f4b55ca988000120789b6808dab06c32),(1,0x77,0x1b506cf326e879802d5f0004e7fba)]),(3032704,[(4,0x84838280,0x506d8afd01e30860004f5f04807f5b000323e168049dfa5240afc86280842f62918800042c7e9b01420fe2),(4,0x47372707,0x2f3e4180bd28bd110004c7fb4d82665c835326777001421d49b57d20f9e9b6cf05f45b0ac653f999b0021c78a),(1,0x77,0x602940fd080001bc7fa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(2803328,[(4,0x40302000,0x6d8e5283ec5843e646c20010b9c60dc26c0b50e000fb5b16b6dd274307b89fe43636d33800167f6a),(4,0x32220250,0x3078da0008217d0a19bc21bd50c611730001fde572646d3f804c1e828d9430042ce12d9f2192),(4,0x23035242,0x10175e390626a0c2d3e5cca6d060031d5e4ac077c5a833307387801808fd1153f61d360efff12),(4,0x4534333,0x1b6c01127b8324473002b6ae34db00c69d79101bfb00324ea5b03cf9c00087f80c8e6045e091b84c08d9a),(4,0x54443424,0x6c00ab5e4c0def3301421b2240b76abe75b07bfdc2249d800a021f8f0e5dc07a60af8280039f782),(4,0x45352505,0x305506004307685bf90c1918265b6088d833600201789b001b0bd918006b3f8133ce00fa1a72),(1,0x55,0x180263eec210147b281aa)]),(2885128,[(1,0x87,0x6e08d9a)]),(2983432,[(1,0x87,0xc80409b3470eaf219a)]),(3053064,[(4,0x85838180,0xdfa6d8336001387c91a6c1be6db9339ab6c5260b0df60b0c70fb66),(4,0x57371707,0x40020cf52360d36e2c0db84a1b27b00a967c13607f20e736d92),(1,0x77,0x30e71802b3e6046d472)]),(2897416,[(1,0x87,0x1c5b33a781631f4346)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(2995720,[(1,0x87,0xc60842c6fe0068bf22)]),(2536968,[(4,0x85838180,0x2600fef9cd96c7bd0cd30ddd3001279c6b0155fdce4118c01e9f71132ce41d26d8b40301f76a),(4,0x57371707,0x4499780248f9085b000a21f0f23746db60843130c05abc8983cd1f6260edbc0093ce76),(1,0x77,0x7fb4706dc2)]),(2527816,[(1,0x87,0x31dd6c51b0c07a802)]),(2540104,[(4,0x85848180,0x1b62280ba0c7b21b36dba61bd327a6de18021a1a2a),(4,0x57471707,0x236c8c120720e936846daa4297435300f59a1a3abaf204b24a),(1,0x77,0x40e7fba5101072)]),(3049032,[(4,0x85838180,0x26db7e2c208301bfb4e710b00343be0bd059b6d8db608802defc805408321a12),(4,0x57371707,0x36d4db466db371b361741b20419d24618008d3c5e905205147a),(1,0x77,0x2e0950c42)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(2922056,[(1,0x87,0x1b00f1743321a)]),(3061320,[(4,0x85838180,0x1b6ecdc14049e43923000d9bc54004297a26dbb30065bece500039f7920539ec3a),(4,0x57371707,0x102a17b6301c7ec0b9b6e880b20692a280980167fb2d9d06ba6187860dafa1a),(1,0x77,0x206c120d50da0a)]),(2934344,[(4,0x84838180,0x36de112049247d83241b666db2118322836dfa),(4,0x47371707,0x30047be1011b7c810342a02411361307d430c79cfc86a6dc84cfed82),(1,0x77,0x130306c10a0f40a)]),(3032648,[(4,0x84838180,0xc366941f260b09d2032885d15300f9cbd16d805e8bc130530f748c91c802),(4,0x47371707,0x4d970830c10fde415208330e8020038ef8b9a0f0dbb4db6141d2),(1,0x77,0x4a3d4da2)]),(2687112,[(1,0x87,0xc3863d30c7b2fdba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(2785416,[(4,0x85828180,0x600babdf3503d0d136f8c208bb4b4c05d1a01a845436c4dba),(4,0x57271707,0x1c64d411b6f9230d43e680167e01656a81a8a020e1f581cc501ab34eafea146d4d76da80a),(1,0x77,0x6c232b76086c11e780089bd8e)]),(2658440,[(1,0x87,0x1a405b6db2)]),(2527368,[(4,0x85828180,0xc8246135468a986db42874d8273add249eb40533f66b0c811a1a),(4,0x57271707,0x36dd20b94f080d23001298fc30c04e2e00081f8de21b628d597452c4bb7d824c922288d8b6),(1,0x77,0x1b014e784040fd743a)]),(2629768,[(1,0x87,0xdb7460b3b7b0a6)]),(2670728,[(4,0x84828180,0xdbc4c082d20db4520dbc4c300be7a18b06dd48b158e000c8f8dc8daa),(4,0x47271707,0xa0e4c087d7b94f13ae0b90510dea218345bd01308af68c86002aa07e9b6dca),(1,0x77,0x128032d180527ea00e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(2769032,[(4,0x84828180,0x20320f6260683ac1a980466e9864647fb081b8a75cc5300241bcdd817ffc822),(4,0x47271707,0x6b27412f405615fa396db6e8db0117ba058800362f61a06ac3ddd825b0047efc2),(1,0x77,0x58973476940e6b05a)]),(2539656,[(4,0x40201000,0x46dcad9ffdad1a260118794506ef91b003e9f80800d7ff57b6d80341d805b6db2),(4,0x21110150,0x483646df242a56f4236cdd60dfa1e6da1b14c052b1e850500a),(4,0x12025141,0x1a434d96a591a024db68400e3f4c4436c8d9b4d00d842d3a122027774b241e0f97a32),(4,0x4524222,0x611eed6ca0c9b6c550de294236a05360212e8b086dfa),(4,0x54442414,0x173fd041b6ad90287a04a1b281532d28db6ed30853ed97201a),(4,0x45251505,0x20185e8c6042dd00ccc12db2f8b4f2129bc32b99daa4437b36c3479a722147da2),(1,0x55,0x2300ff65e24211874e806)]),(2654856,[(1,0x87,0x6a098089a512b9d1a2)]),(2626184,[(1,0x87,0x2028f973d5b6018cffa6)]),(2695816,[(1,0x87,0xe406e6d8fb18e5002)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List ExplicitEntry := [(2794120,[(4,0x85828180,0x666adcc0548372f36a18c0a3d820726d8201ffb6811401fa33ec61ba),(4,0x57271707,0x36500270c5caf003f0d8220428e876e23642581d5f374d8f90afd6b6db66),(1,0x77,0x50dc188f16c12)]),(2638472,[(4,0x84828180,0x9b6c046b134f6009890fc86c5e8f76c32446290c9699808001334081861b4e7a832),(4,0x47271707,0xd89018d82cb6740482796d89500181df366d80016afab6dc393800935b1ae89c62d4aca026),(1,0x77,0x5dee01f4799a009efa32)]),(2622600,[(1,0x87,0x81ba5b011d7d81a)]),(2692232,[(1,0x87,0x6ca0a906c001177a2)]),(2790536,[(4,0x85828180,0xdb01398eff30c4860052eb85e6db636c0a7a72bc21c9a14f6e6e8029b16a9be80b6dca),(4,0x57271707,0xdb70d19bd1ad1918663028c07840f021b866db8c300306fd82),(1,0x77,0x507a4c061c6c2a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
abbrev c9g10 : List ExplicitEntry := [(2663560,[(1,0x87,0x6dcacc22)]),(2532488,[(4,0x85828180,0x1374e6df3140981163d987462d83c2799a3bce7698044d7f26c00460f82),(4,0x57271707,0x40752e864cb9e3fec6b10004c1e0906de246df198d4c281fac1e46c25dfd6096),(1,0x77,0x21800224f44c003e2df82)]),(2704520,[(4,0x84828180,0x3a0cd273ec0983d2b9e3c9001095bf46c86c4360070e3c8db669b004ad791b008cbc842),(4,0x47271707,0x280404cd8a1a868db2600ba3cd9002a67f981283eb04a6c940b6d0510103a),(1,0x77,0x30191dbf148301862fb2)]),(2802824,[(4,0x40201000,0x136dcd802bebec9b6c00295fa886d826c019365049b18b3db50d49fb879fa12),(4,0x21110150,0xd47700378ffe32ac47a1536de8a21edba6464a0690f000d8bf6cdb209cfe814996d19a),(4,0x12025141,0xc4859a336df310c00edbd5c2a8ec1d330ccd80755ed8229ff004407df1020ce101a),(4,0x4524222,0x61069ff65038d2bb18936c1236e88d160f74390074c980f9d4341016e5ba6a),(4,0x54442414,0x6014434236d8a6db53602dd1d152301eb3000983452b69c0014bf9319e5d1bb08000665eee),(4,0x45251505,0x4766db709b01578c2013345a6c02401116a168249761ea117ab619b6dd2),(1,0x55,0x36d89805903dea)]),(2918024,[(4,0x83828180,0x6817432361563187da134357780188e86400875f826db6cc43689b02176580ca004db742a),(4,0x37271707,0xc71af9b1216d18028e7b76cd60e6d89274bd213500ee20d30c1053d9a65023600aa5fe2),(1,0x77,0x32c0d1050479207a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g10ok : ∀ e ∈ c9g10, c9valid e = true := c9good c9g10
abbrev c9g11 : List ExplicitEntry := [(2688648,[(4,0x83828180,0xa18a8c9160f20a9462c4d7a69290545fbc6d80e15f66a606f7c80940faaba7a),(4,0x37271707,0xcc0a50181eadbd1acd800805e06db348db46db6a8d036f4a0dea),(1,0x77,0x11c09f4b729b6ee)]),(2786952,[(4,0x30201000,0xd861bfd9186ae6c03a97280cd81c62d05393e802613f4c4034f60016ae94ccc3251f2fba02),(4,0x21110150,0x41b9011caef7237b3470886c18737a4856ee104aa01537f29606c347b200b41e00303e0580027bfa3e),(4,0x12025131,0x51214de05822a13dfb30e6beda13b69b011b729820ded21b05d5ba022),(4,0x3523222,0xc2e33eccdb46603971e865b6c18acbf280850649b0400b242),(4,0x53332313,0x1e8fd1a9b7c9a761059400959d011927b421f6bc0273b42499361da3dba),(4,0x35251505,0x2b2d30c907a172f80e4ef080421a22800aafd8d4c594323601685fca),(1,0x55,0xdb236db2)]),(2889352,[(4,0x83828180,0x364460b596848c918113f000aa34836dbb446d8cb40bb18cc020868e88a83a1b36),(4,0x37271707,0x31813801546c7ac2b8b476461cd18f436d8887e9a0a233300263fc81a20058fedd9836df2),(1,0x77,0x18110fb02270e)]),(2659976,[(4,0x83828180,0x817a5d865b78cad9a2084ed1da21b430762d7b370aedcc5b0c9b008d3472e),(4,0x37271707,0x14eae41e0c5bb61b62cd83e2384046db365bdb1acc34d9ca0a443148cb90ff50008066f5a12),(1,0x77,0x360a7ce00145ec59007e77aa)]),(2987656,[(4,0x83828180,0x212c60c02aecf14d41b4304c5ee9ea6e0c0b5bdfb991a9b01376fcde),(4,0x37271707,0x341802607fa26d8a604c7e683a7c8789b6d8ac32e31ef5e4047d6d41421b2),(1,0x77,0x4d3784c0117fcde)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g11ok : ∀ e ∈ c9g11, c9valid e = true := c9good c9g11
abbrev c9g12 : List ExplicitEntry := [(2528904,[(4,0x30201000,0x1867682b0ddcba2a342f21d141b00468783ccb5afa090900244fcd801ed79a),(4,0x21110150,0x184212cb3ca50a9c3dad256d40a6d810278f60d1364bb66d400d432),(4,0x12025131,0xc2c016a149b0e73fba1d26c5065ad18d9a44261c834c5835206a6db630552fdca),(4,0x3523222,0x33fe000b03c9db6a91b52004c07e0cc120db580ca1a24d27ce8c2bba6000a5f91e),(4,0x53332313,0x331ad378c254d418981ba7b10f8689f6e43070f23055af3461182),(4,0x35251505,0xdb7821b564889ee520629c829dabb01201002be2b0509a22c3a),(1,0x55,0x6c2fc95a0a906e21a)]),(2631304,[(4,0x83828180,0x208c6e8f2364880dec3b030da72001611f24573e6c94c1cc28373d3e4016d802927a2),(4,0x37271707,0x681b4123e5a1233e76c22404f0be80305363a7b908dce86c54ce874c9467da0c1afb80935c81a),(1,0x77,0x8db536de2)]),(2958984,[(4,0x83828180,0x201a69e408db44c0153e5a00c09e8361763b0d0b5b9aa5060ea5b07130d739ba),(4,0x37271707,0x300b6747303e7f7ecd3c241da6c02bb0f1245b2ccf9074c0e7dec0a0c011a7ba),(1,0x77,0xc0daba3be6c01f50ff6)]),(2729608,[(4,0x83828180,0x427b6d14c0eefa32642040c01977cd9b20a313b9d6014c0b47684992742a),(4,0x37271707,0x10c04d6e6e83b0ef3035d5cfdc61b85b6d930c199b6d82),(1,0x77,0x23b18033de86202)]),(3057288,[(4,0x30201000,0x3fe7a00b93900145686860d56280d23a3737251ee6e98063d68c642c5a42),(4,0x21110150,0x1b6d911869b9750648c05261fa3142de8066db31017692e6020ce8a8bc39000aaeffe21b60e),(4,0x12025131,0x506004067f8c10e38de6deb01f5fd804c0146ea1a9002ed0fb26da1b033fca026),(4,0x3523222,0x40518568e63445a8024dc9436d520f64736cc8028bf001613fe9000227f836cf8328f60e),(4,0x53332313,0x4ca039e8de9b0012a79b200746060611a0a4d48afe5011448402c87a3a),(4,0x35251505,0x6dfa374f3107e2eb6c0266a0cc362c607743f0d43a1d2003adf46138680891ba862),(1,0x55,0x180d3fcacd3b6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g12ok : ∀ e ∈ c9g12, c9valid e = true := c9good c9g12
abbrev c9g13 : List ExplicitEntry := [(2930312,[(4,0x83828180,0x141aa470e6d800be7e0da400db60150db95b0249f609a604485b21aa),(4,0x37271707,0x136d0c0f357508650be2839500017b9f0f107bf800551fa4d82cea3a85330bf9ec098652fac0ee),(1,0x77,0x2005357d983bd36007a3791e)]),(2700936,[(4,0x83828180,0x36dcc118d800b7f4c5b6db45925187790d801995fa5066c000edbe89b7cdb04553f452),(4,0x37271707,0x2238430009a9e4cc01197686d41b64881346fc80dab801156e80ac1d5e43646d2709dec52),(1,0x77,0xc1993cc1aa00893faa)]),(2799240,[(4,0x30201000,0x4d9ac11b8b5805886d058ac86f5c3a472800a1b74c36c992),(4,0x21110150,0x11b435ce4d19a889b800517a324620634f4e10d9a0b4fdb430252ee8b6),(4,0x12025131,0xdb68a30245fd872a08244f2bf20e930b6fc849b0062c3ed39bd1043d3008bf8408e),(4,0x3523222,0xc0c03760425a4d40126e4c171cd0d31d0ad25906c9100045dfab8002d77b2),(4,0x53332313,0x30ae030c043482a4818007d3e060172e82a7661a0116801e99c20811f3dbb6),(4,0x35251505,0x340c99018bfb6ed4061098c0edb0872ba8023137013138d6c00b027eb3406c58ec38c003397b26),(1,0x55,0x6d8013b5f6360e21eda2)]),(2901640,[(4,0x30201000,0x8a00c04a3b0892939f1b00690bee8e3868c0c12ab4142004c2ef63087466e),(4,0x21110140,0x4dd6db62a6db1b6e5943606174bf474809b76885c6ac007c9c82a),(4,0x12024131,0xdb062d66a16b62179ec20f44d6d0503c6d112804afc00fdb41118a6a1811b6dfa),(4,0x3423222,0x21800e9fe9455cdd36c00b4fdbbb5832c9c237c9837ffb12c1b36),(4,0x43332313,0x80551ec9b29ae30012b3464cb111a41b608773b0da9b214cf772089b648c42),(4,0x34241404,0x36c4d46a60cb43d99b6cd20c1836c15c6f20143003a4de41066b5a72),(1,0x44,0xf0bd1bb76db06)]),(2672264,[(4,0x30201000,0x36df100599a40291803b0f60cdb6432cf42b6db3421b45b424c1a82a),(4,0x21110140,0x36d22c4d18136ad404d5a819140274c9a86ada834424a40600c0ef991a8e6),(4,0x12024131,0x1b007e1a5adb0080ff04c2c0f6e0a0055174b48c8bdb13032aca014c1d6df540b36daa),(4,0x3423222,0x36db086c00451fbb11bd3689b624836fd364729f61010e13a1ba),(4,0x43332313,0x36003e37c8d8e5cfda8374d80b9dbd92c93dbd844db62002c0f8560c8830e10222192),(4,0x34241404,0x50d1b285a6ce9dbf50a2693605227e500138f7ca60052f7b15b5c822),(1,0x44,0x305a4e001f8d18dbc6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g13ok : ∀ e ∈ c9g13, c9valid e = true := c9good c9g13
abbrev c9g14 : List ExplicitEntry := [(2999944,[(4,0x30201000,0x1b0064dec60dc99a2a88d1378c581cc3299800e09a2a95e45d0a6d8a),(4,0x21110140,0x6103ec20a71d40136dc6f3e4051604e626dbe664119c00aa1d14d306),(4,0x12024131,0x1810c9c8011803a13ed36003fbeddb6c9213607853da3c40951fa24412347a62),(4,0x3423222,0x36f96d9250027c1ee5b6dd360c5cfb036e81da6c0c0dec21b0075efd2),(4,0x43332313,0x4361666d3455b6dba1e2f00041ff387f6db0458fc8221a5b6800424d8246f98149b2),(4,0x34241404,0x46609e9076a60022f7a1b78993a3fa48709a52608a3c0078da840581ed92),(1,0x44,0x745cddac2965a1a)]),(2770568,[(4,0x30201000,0x3b21802886846dcb36c4db6c9302ec2bf0b687602d116db6c981a7da3a),(4,0x21110140,0x46a3c00f47e436f68c1204368e8436d82cee19a863b021dee827196f007c534d590db240ba5e),(4,0x12024131,0x872f48000c3fc194001b7e602a378e1503db7091d0212278006c2d01e6c060cf90508282a),(4,0x3423222,0x60bcf4d0a06db666c009c5f7040b03421c1b6001177926a38db56),(4,0x43332313,0x50600903c44009a3fca6c821e7ea0cdc8ca0a61bf4ea0aca1f28c00cabede),(4,0x34241404,0xd8521e9a811b6e120208e003f5d009b60e2103eb658112633a27f192f7e0124de6ce),(1,0x44,0x182975e8b5185d4b4a6)]),(2541192,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g14ok : ∀ e ∈ c9g14, c9valid e = true := c9good c9g14
set_option maxRecDepth 50000 in
def c9rows : List ExplicitEntry := (((c9g0 ++ (c9g1 ++ c9g2)) ++ ((c9g3 ++ c9g4) ++ (c9g5 ++ c9g6))) ++ (((c9g7 ++ c9g8) ++ (c9g9 ++ c9g10)) ++ ((c9g11 ++ c9g12) ++ (c9g13 ++ c9g14))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 17)
    (selected : c9mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1)
    (hrange : 1510210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 3543010) : p ∈ ([] : List Nat) := by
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

def c10mode (k : ℕ) : Bool := decide (k=5)
def c10pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (1510210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 3543010))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(2901504,[(4,0x907984983980,0xa18054a0fe64c0c1e734536019eab90f36494da257b737621b6df326db280013878a),(4,0x87977947937,0x181a2dc8362a0029d7ed9e61005da73db70a826d668e4883cfe6c000dd77a04c8d800fd7bb15cb9ba6),(4,0x887787487387,0x18052bd010ccb7001e63601a6c517e26e8848001d178220601bc0024ed400000815eea80051c6000471747a406ac98004307412b36e027e70003ece1042)]),(2999808,[(4,0x907984983980,0x1802f3e889b0001a8ef751401b01197da336d8436dd36006a9bf8286da2),(4,0x87977947937,0x260007d55f310c103866d9c9e7ce88dbf79b01575e3e5986c0003cf1e4886db6ad60079b7336),(4,0x887787487387,0x186879d5fbd43d4d81ffc5f411400c8bafe49806c978000270fd0c0086b49e6a6c0b300ffc0c085bdca)]),(2621568,[(1,0x987,0x46dc9922270030ef8000145f2a)]),(2703488,[(4,0x907984982980,0x303fe9980ac0a5bd418b2300084bda185e1bac08a60113b7ddc31eb9b729008f990f0db0058bffe6),(4,0x87977947927,0x1306ddb3ec946db708c1b7a6d8001be7daa6db00aa05dfcfb02bac77b64426b9f9303ac4380004096c02),(4,0x887787487287,0x186c04896f8923669b012cff6c4db600776c00046eea5023f560004c7cccdb68936d0ba0d0013f39822)]),(2801792,[(4,0x950940920900,0xdb6d8ba36001159fcc2f3fb118026c6747661b55802df39c9b28087a968eb505b8640000917d56c009275e8e),(4,0x580480280080,0x61c24b954c05096f70779b6da36cad69de54103002b083f16db76a6471e87800842f76e),(4,0x942922902880,0x4024e7f4d270984c94d80015dfb164b07e0068dba9db0060cbf57483600cd4f6c4c1b66600298eeb6),(4,0x482282082952,0x2001d75f6cd0082b300037dd19c8004d26000080fda20e46f6e930d8207ce8010d95fda6f8930217f8002bbdee6c030d4ff86),(4,0x924904882582,0x10180cd593744ad8d04b1f73cdb1780ea9d6db740d51860011597df2d801157800028d7fd23124f6436649ae600023d7b2),(4,0x284084954944,0xc74dd80228780002bb731860886bc000bb0741a6d80001bf7a98050cfad30069ef6e6100016aef8a6c0008b1fa36c0ae1c75a),(4,0x905884584484,0x36d8042abbecb6db2116a06d0d9b3f5db8017a35c2a70bd1b629b418970056a67011b6c001a6ef92300593a2fda9bff402da96000388722),(4,0x85955945925,0x602447506621800754f8bfa6062349ba51b06069e60980dd3e000afbc87e6c037dfdb34835cbfa3060c0007cde0e),(4,0x885585485285,0x14302fc3edd6a1d3300e85bfb740267ef4626296990d89b148c02d5fb6ae860e2bbd5ff301fe),(4,0x507407207007,0x326d63d8000203f248c0014c9be6930002fadfa1b025a2ef6dc233ee8c8c301f91e00030fe14db0000419f46c001d377f2),(4,0x427227027707,0x481c127ad77228c0097bc000e35ff6918259fedb1302086d0326605f3ce88f1b746c00087f30a668c8ac549dc4a36dca),(4,0x247047727527,0x80b2deddb60004cdf4886051aa30000aa1e16218b36d832107915f8000cc7c69b00100df54c50907ed6),(4,0x57747547447,0x195f3d7f7a6de26c57178e5f0280029ebbe5365e13c34649be4c226a19dc0419e0267f0000782f8a),(4,0x757557457257,0xdb6c21800ad9e098112afb9486007e17fa67ab5e86ed33358730000b93bd186004e2bfcb00aa3dc2),(4,0x577477277077,0x36c1e7919a337b60037049fc886daa52722752db6fd8e86d993600535ded94ab1a00142df6aa028dd1ca4004a3a0a),(1,0x777,0x1207000c83c8278e4366)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(2696320,[(1,0x987,0x308af6005826000063dced0c00b72f46)]),(2794624,[(4,0x907985982980,0x800db2e5480143638000220f53986d99b04c9f9d098206ab6db153000fd7d143001ed9cfba),(4,0x87977957927,0x20760f8014d5a83f6418a4091f38002f7d9863a60000fc2fa58ed119821b00217af9a906c0001537e0906cf3771d1c2),(4,0x887787587287,0x36db606d051613a324d4108b45f31a1d4e519838660bf6b800642fa2046d1362b84d3afa6db56)]),(2638976,[(4,0x907984982980,0x3144d78007ab7b30a002047ec00007cffac8c16e5e8f4c07878f6284a3a100a8294d3060c18e0bf626db6890049bb982),(4,0x87977947927,0x3745cd536dba48006b8fd9b6dd36c62c7580040626c2bf6c007c69ffbcd8023ddc7d9b02075e76),(4,0x887787487287,0x89bf9800833435001566f34da1f478003f5e94d9192183606d43b4db00018e1fd2630e0f16c4a)]),(2623104,[(4,0x907983982980,0x1a0db7c415ee55320a49f0fd8a43d80aa0e80001d7df4c40230e00869c8393c089e6660688db636d8a),(4,0x87977937927,0x4c015227c536db54db6d998048a25fac50020ec53ff718aed0304a0c04e651f225ae808c29e3d82),(4,0x887787387287,0x136da0206c00f4cbe5260890f785931fe2b08cef7bce03e5edd0db0001108faa90811a50db5c034073be)]),(2950784,[(4,0x907983982980,0x137091fde791cd3697c00a5878d28011e96000420d25c31ffc000480bd5a6dbb4507f360cc04306000bcf84419d04305443aea6),(4,0x87977937927,0x68cb6fb3b610776e0002d978a340009690fd5b6d930fb39000124df358656ff7c0007dbd49b00509e111820a192e26),(4,0x887787387287,0x1b0061df450860019658f4646ed30d82f800240e26604ecf6000ea0fe18005c0be4a41b0025cdfa130047dd7b06)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(2721408,[(4,0x907983982980,0x2072ec01427354c001bcbcd236c07b191c610c05fbef812659804819869b94dc2e60288d87dbcc00064c1e6e),(4,0x87977937927,0xdb1100d5ce8729a6dcae2e80027e257aa50c01f9ee8a086cd1004bbd20d840f6da13e),(4,0x887787387287,0xc3600865f7aadb32aaf780005a7f1a4d84d947790c1ddf00122f624e4aa0f00109e9a91b6db1b6000b32f82)]),(3049088,[(4,0x950930920900,0x706e93002ecdec1717772c00917ba31b06cb5694fe60a37c0160d30000306f6196f00199780003b0f34d802632bd1db60005d5f2e),(4,0x580380280080,0xc169fb00193b3e9e4639b5b5c29b6dca0c1032b8000fefa11207006e4cc000119785090ece8789b0000a5fc4d81b9d702),(4,0x932922902880,0x3c0dac000043ffe4cd36db0403afdf0009b88fd791b0302dd4fa2c08bef4064d9bd00818f337e),(4,0x382282082952,0x6d801f53bc1d03601a390f166da36d95dba7d7b8691545801181ce60156bd8000f12f94280020c9f6d4a5879f2),(4,0x923903882582,0x21ba0099993614c02b068e9b9001f2a8e81086c1cdb6000e79efd50c004d260000f25e89126c301e4afbb64ac4e0004e079a),(4,0x283083953933,0xcc757802fe37469801f99ee1355c66007a7fac46daa82719800c5b8000267cc38c0923f70f0403c53800fc308189b00185fb76),(4,0x905883583383,0x40930180028dbdc10d8afd1f00012067ab08600224b9e2c8d8002d61f0991fc990001daeffd4018bf852c003b67c0003325f6577d0c00a06fda),(4,0x85955935925,0x58f900022af210a06157380ba99ba010fc1e000083fb0061b689319e9e3a74ba191679470b9b00079d9feb1203a6),(4,0x885585385285,0x6d1d3dc15dc39ae8da2402aad7dba4017d5e809b6c3eb7cbc66c02584bc1e6d816755c0001bef12db26),(4,0x507307207007,0xc4c40c00743f85ec8b4fe0002ba3f86438374c94bde86e6d22064e2d0880e51c003adf4b226f20daa8a0bfb1406c12),(4,0x327227027707,0x6080d78000da7b0db60e9ad98526db24d8007913f0646c00107bf2415980793f72428076c8f3d985180e0a87bda2),(4,0x237037727527,0x30d28b800a0373a9b00c5dae79b233e2ef6000e7cf9c93a2180176b3e42007eef0a6c15e1ec2076463356f02),(4,0x57737537337,0x414d021ec147a06002978d3c526c8d8015bffd2db0003e63ecdb6d85abb7d01947cf005ea30000689e076db00001597aa),(4,0x757557357257,0x260491ffd80406661c1fc90b978009a4f348844a0c000d3778936003d43800011778adb6ca6944e79b636db26),(4,0x577377277077,0x856d18780000be7e8d8051b980a40b5740014491fe5080294a5ee4d802a80ffa42060017a58000118f926c580d777b6e82cff0f21a2),(1,0x777,0x3c5d0010823dbb2a23400187c7da)]),(2893440,[(4,0x907983982980,0x6d236e864bbabf3054db03a1a07f66015f3c00084371a100013e1fe0c008a78dfacd80080d7f2906343a8336),(4,0x87977937927,0x607d93db11b14d3196037507e84000d383d4c0c8269ee60517a800002c37e0c2cffb6f9e),(4,0x887787387287,0x50507a490945036c02f3b7d5b600ce2fe49b091b276f2360116438936000da7cc7a45e36)]),(2991744,[(4,0x907983982980,0x131f00b3000178dd0eec05063959e765b389a1b628c02f0947b32836a6352e6cd42bd7e0001357ba36da2),(4,0x87977937927,0xd8002aaf894eac0222d86091b06f386b7a941807c539520ccd600618dc205bde466c043398001abee131158f99a),(4,0x887787387287,0xc30006ebdfc9826a9827e570001b57a18947805fc268a91b318e647cc63d394fe6884c4081d2)]),(2635392,[(4,0x907983982980,0x11b61cd44ff21b72a6d81f0591f4cc183dcde141d5ec37e6c07463000905f12625d6f409b06d2ee6782),(4,0x87977937927,0x4d803a1c4f35b00e69f4a9800bc6c0001977ecdb6d99945af46c8db000c4df769b0977df7610dea),(4,0x887787387287,0x61543e000c4b788a06dd200e6cdfd435ce66c858fae64d013a9e62ccc36c218012e3000138742)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(2963072,[(4,0x907983982980,0x9c13f82aec0800cab743661b938001262f87e80755cd05302f000eff3e51e68350000016ffd30401b27c00565c44009ab3d9a),(4,0x87977937927,0x23005e89be4a609954f1cc8db67cd880a9364f95de0fb4a6c12140024837a4100008abd92),(4,0x887787387287,0xd8017268256d801060dfc19811367c0005c0fe47b051b0b686edb60026f3fb986c00bd601e6b0bcb802ead2599d72000871986a)]),(2733696,[(4,0x907983982980,0x6c0e845bd99a00009d9f4912640000885f736c001553c19b6023b49e8eb70c86c4bc623b1ef23003eef11b6c00026b7a2),(4,0x87977937927,0x1259700601b6181b000d03ec91c02c01eb70001d5f3b6d802d65a3f9cd8320fa478982dff0005237922800120b000154741b0002eaf36),(4,0x887787387287,0x1b000398a7d3e6db566db6a3002b8b21b2640c0000b47e246db6d108010e89800028de8724192)]),(3061376,[(4,0x950930920900,0x4d0d73c2002621fb26d88784bd6b602dfd00000599ee99b57bc036a2abd53612d857e44db00457aff982881e000c157ea),(4,0x580380280080,0x6d8031edecc6180b6a33fd36fc8db6c99b4f68f6e573017578077e9ffe26c0116df7364112608d816),(4,0x932922902880,0x1b6001139fa36db39912c761d4604497615c43624b627306a3060000470f44601a2f6a1ea86dd2),(4,0x382282082952,0x46021c78fc2000eb4f84db000b46ff8398eeddb90688860001e9fd4801927b64a50cc495e40006538f9a),(4,0x923903882582,0xdb6688e0015e67a1d87eefb6a9b027a6d940c10058bbf43c90014d6f5fd9b02ce2f7a2240e195f1fda2b022aaf0002e67c2),(4,0x283083953933,0x48be0204cbf932366cd07b54f0002e7d18980379fba7cd86c5b8751b6032195df24d80d5bdb86d81774e000794eb6),(4,0x905883583383,0x36c001fb5ec6026ea3df250032f980023d72b3000ae7ee9096b600581a4a6376ff800970dee69a2),(4,0x85955935925,0x1e1aa8fcee1f5ef01288e2f7537e6dc29b0018edf6830983fd8c7da860028ca3000035ce036c00104fdba),(4,0x885585385285,0x1b6dc5e97435660248fd87ae91012d1ea50dcadb60f1b947b7789ddf2060037e6f351826bffff3012),(4,0x507307207007,0x66414c00b05e962805b532183ca1b90e57edb6ab608bdfb66807a9f70cd834c99e00003f6fa4dbe6),(4,0x327227027707,0x6c6efe68d49805da98000c8a742602c13dfb6c01d5dd2c9000101fe54db8458005781bd98a293b0000a7b7ba),(4,0x237037727527,0x4045dccdd41b011caf5f0461b003c26df536c00155f9b236c523e7b62cc30003e6f14c36dba041b90000d69de8e),(4,0x57737537337,0x611e4ba4a41b602705e0459fa00d265a11837a30018bf1a69b5260002b44fc4da2a0f5980004c2d08985058df22),(4,0x757557357257,0x6109f58a31c001733e536032dd04f94c0c2f3b1901804167c1437ad318b55fe536c000179faa),(4,0x577377277077,0xc03a5ee186d914006156c0b43647bb8e44d882158089708801eb570f171400fd9643c22ae000db780001e77ca),(1,0x777,0xdb0001553dd286c000a2f7a2)]),(2705024,[(4,0x940930920900,0xc12a75180612d88736db626d18f90b41e6169b06717e54c116fede3cdb6a306c0008717e4e),(4,0x480380280080,0x6215be002cf1f4311eec01c99800044de81661039d41d574005b6378260ba29eda8e4ba00401fc00014afe510db12c623d11527e033c7000015df9a),(4,0x932922902880,0x1b6b8a2f383589b00467bf8cb00147ab0001fee894a58c0481c004c9f9f06c0251cc00026ad8e7c45ee6d81388fea1621b62e),(4,0x382282082942,0x8cc3b9b57b0adcbdae299bb000190ef678518f6db3446df986c2d22afa5c40185f3b5b6ea1fe),(4,0x923903882482,0x36db6159760dea13ef802e59b3cc43466433365ac466046c1079ec238801f1bb10b0075d6000413ed6),(4,0x283083943933,0x8c0001337f4c0cf0b0007203818c36e440092bed12c0002203e86db0035fa5f698aa4f0043cfe86135b8012a1e1f8e),(4,0x904883483383,0xdb0167ca77e8a0e90820beeb730000293e14862133600131f52a10fb63390706d800577ec18bc6c0477e6611d3680001900f83e),(4,0x84944934924,0x26230100b5edb369b766023d78002f8bbe1231be007fdca015828d7db64859b0db36de1200fe26),(4,0x884484384284,0x130024e7c42004b7560001231b0afcc52c7802936e66102736491bb3062dc00b5bad9b001527c56dad9e4cda02),(4,0x407307207007,0x36c00e9bcfa96b7362901f80e4f0019ff60dc8c009c8f05436001f8ddf073212230000d9bc0db000f17dba),(4,0x327227027707,0x2800ea97b6c450360057d7de2230188a78000368f5897b805326df654342d4b800466b89366e1fad400007f7cd6d92),(4,0x237037727427,0x8c08d73f60103c4da330ba0006c227b2400cace7aa6db822a0d1b148db746db000316fc2),(4,0x47737437337,0x6c63e58e8769b7c9b0055807e0802fe974c4db000152ff56a0d8022b63e533771e684d92),(4,0x747447347247,0x6103f3f286c188d2c0231c862c482e6dba724011b5d8a36c0007dbee536c004829f93167fc870e),(4,0x477377277077,0x495d00f813ef526d838d5f6800ed2bf8941b0c6aa1ca07ca6c00113e7b2af390c26e414df28801593ba0146003c97bc6),(1,0x777,0x13022df4cc19b600da7f000063bf26)]),(3032704,[(4,0x940930920900,0xdb70218279dec99b6d88bd2ec029e29cf66640005cc4f3302fd6002ca7526c3db7b000254ec1ae680061df82),(4,0x480380280080,0x40156e76047f9f4023013de0cd807105fbc53607403dcff70d56e0002457ed646d55a5e19c0000d69f66c011170a),(4,0x932922902880,0x136003cfbf06d8870e980004d5c68aa3d800204f6e973fe0a64d60003749b1c98374f001231c86db9480481f3f49a000102b8000374f9a),(4,0x382282082942,0x180037952f1332f981ea59e04da2204bb46060685f30336618eaf5e00008797e996f3629c49d2b80002cff5360074f80012777a),(4,0x923903882482,0x7b385d17701b64998368a8206050fc00833940ddc8007f21fc21126800108d4f54ef3035ccc2d30b397c000923c2b2e943462e),(4,0x283083943933,0x198000ac9de46db6ca60a06ecc1ca001457b26185fa00560cbe46d8342c3fa18a0009829f6b0c4180128f2a),(4,0x904883483383,0x9802ad682f6c1c743c7d2609ff9b32802b7a3a118f9b800ea74f34c83c019026bf9300351f6e6db46),(4,0x84944934924,0x1b0045fe815b60000a5bfa446db186d1e00685b1e9b02638a4fd305dc07bf4641cda28834613000809f22),(4,0x884484384284,0x603b9f6c0db60f28608335c83236db572811b936001d3fb179e2db35800277794710c05b3cc0001a77ba),(4,0x407307207007,0x60e9fdb66c32de41b210d8000648f814be4027d9d7f262768e000076de0b00115792506c100e9ccc1d60cedc00366c00019ff5a),(4,0x327227027707,0x36c031bec00074cfb8c3003e5b78b6c00a3c7e448003c8cfba60e9b998384878d18001999fac984aded779a800023e792),(4,0x237037727427,0x4d8246dff3a49dd0c0275dbd5301d873045b0251160007a69d0a8ee2e600019a3fe24aa08d8ad88cdf70a),(4,0x47737437337,0x6c3469d0d84099000f4370a232a3a1d1b9101f00332fa2d6d4011fa5e0000ac1b0c41e78083fe00034f77b30c193b580030f46c01b6c0319fa5a),(4,0x747447347247,0x18967680001c6bf4db17a6c44a977730c3ad80079dd0cc6b23800869a83040131f9fe4c8879b6c60425d6e),(4,0x477377277077,0x1b0004787e462cd3c041387f1381b39a1e33064edc199019518bd989dde0022af7f203fcd80540ec0002dd7a8906c1f5ce5742),(1,0x777,0x30002af7d1b0001d5f9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(2803328,[(4,0x400300200000,0x14305ee7bc000f3939c4001c6bdd36d8a0387fc001003d69480933c69646dbd66db6c8d80096ffc6),(4,0x320220020500,0x2141577800026bbd1305e46cf6c943749bc307c7c2a6d8045e3cfd046005526f55b6c2b8426d145ffe0188e000a13a1d2),(4,0x230030520420,0x136ad000acbf64d859117ae86db60040a30000761e4db6d82d897bcc007de1e172ce18051be8688df1b27546682e),(4,0x40530430330,0x6d800085bdc98926f99246d0436000b12f34b477e81f9e1c051a83b68985b914037525ffa),(4,0x540440340240,0x494f94471d4aea2e13282aec344db600db68f9586c000457f8b10db000dbdfa6d814bb4bb11832de3266fdeec2bb6c0f42cd8f6),(4,0x450350250050,0x46d91804c7f001dd7c0937c40905ed8b8801733ec4d804abfb6d9b36c00448efdb2513600f9f478e),(4,0x302202002550,0x1b602d402ff3129af8004fbe646c5900026f33c4dd079ecf00257a7c8e6f1c644713b6d8718f5eb6244e10dbd0480015c1edca),(4,0x222022502402,0x6092e4c001df2b88db06572fe248c00acb47eb6dbc49988c00141bfce6d80be5d60000445dc74021425f0a),(4,0x32522422322,0x8046a700019273880c1bf9a3230185e001747304c01aeac003e979d3a0234bdc130074d47824067bc00de39cd8adf6c0010973a),(4,0x532432332232,0x1b6662c6a6001c81a6a106e8dcb10c990dd2e37b3b0050d2f7a68c0cd0fbef4dcdb080bf17b8db6de2),(4,0x442342242042,0x1b21bda0f9b43600399300005d1ec98828760dc2dc3dbbf95c491b6c02936e0612dfc00013579b084027c81d884d8a),(4,0x352252052542,0xc003be64f162fd6400019bcf47a6e8db6462a01e24db000441f0420601b1967d130b335000c4904f93658f9872),(4,0x203003552452,0x274e436c94c4f9c3800100b84c394ac00706750689b6d800133c7d898f628045f3b0001814e74817c268223be01e7772),(4,0x23503403303,0x6c031c8bc88000c6bf1464f9801b570000e9facdb6db262df5d1a022ed87093010ea8ec4830002d5fa2),(4,0x523423323223,0x2004a00c00030fe267b5c00cd9a6fb4f0196e6f415888bc013afe04c0d3ef000da0a79b2181169b833482d26c006aae4382013bbcd82),(4,0x433333233033,0x50d9ad8284fc003796c3a699886364e3c00264c7c26d016b157c44db24d00d1b19fa1847cf002e6b7b2),(4,0x343243043533,0x28618acf1c2b6c4be67000c78b8d937c61191f000a6ae8b480bf0e62b608f76c001d6d7133658409800759ce45b6dfa),(4,0x253053543443,0x20515dc000d43a5db6d8a100009b4f705101d82c7810c1b4600065e7bf36d9b8fee8c00d3b4e64000ae3783e),(4,0x4553453353,0xd800204f02360b0cc88f2428ae86c0004c7ffc500216f0002a4fbe5300103d8000232f931eebf3d49e94180a9c1985a),(4,0x504404304204,0x6e80c1614e4213748e4f64000263cf5086de246c004c7f6b04ace003e576bc9805f1a7f428ae002118792),(4,0x424324224024,0xdb600005abf223f4db626d8000169fca82d3fc0014ffe543600334bf17360689cf224202625f7a0a),(4,0x334234034524,0x80a5875075160a1076a0c9040d083747208649b71e00043afc2e600f017f221b70a03f5d1b6f930d8a),(4,0x244044534434,0x10c000071fe4d2b4c043fd0fcd801a46be96e40d1011940e48c80ec8577d0c99c6eb00364b9fadb0fe96e16),(4,0x54544444344,0xa102b065c000192b88dab87379da9b826db070e4b804cdd0c42160e9b09b405c06c033402fdda),(4,0x554454354254,0x9b64a017d5c000fbb980330578f0005e7f566180720179391800c683e900028267d230641ee6c166e06a411c3c58f2a),(4,0x405305205005,0x11bada82c57407734db110d8a6bede47cdb00442380003dffa26c000049dee88c0055d7fcdbb6),(4,0x325225025505,0x6c0163cbc9332bd0fdc400227ffe08da3f36200001727fe6d82b0915c8886c4e21893f2b6dca),(4,0x235035525425,0x1b6008f99f0183000396bd9080036e3eccdb3795777b4d802c36c0000d73c9421b02f77000c83daa),(4,0x45535435335,0x1b6002bbf626d86c85e3fe530176f0000262799b0001998782618081dfa6b46c013ae5ffd8f6b9844787474b50d9e),(4,0x545445345245,0x2000bb7db1b4dea7f476e619e70000c0fd0c2cffc004606c367283600565fead81cfdc001307612f30b90fc001d87fa6df2),(4,0x455355255055,0x8c1dd05b1edb6d59b6000557f993069c4affcbcd8625dd42184e2e0047fa3466010bfdb67601488ec6),(1,0x555,0x2600129af91b67d7fe8712)]),(2885128,[(4,0x907983981980,0xdb6e8436d9118b9e9ac28004b1d60e3fdb0003b4fd160818002036fa485c0669b00183790e80013d7dda),(4,0x87977937917,0x2e4e800b676000109f11e50d6f001293f4f5b0036bd7e1b0608cd206aa6da09316c433600d01c061ba700503d14e),(4,0x887787387187,0x9429087800885ec00d13d47fc4a02f3f6dd0d4574f71000601fc2d800491f826d991b26)]),(2983432,[(4,0x907983981980,0x37086a1ad865886f1f676b2c004d1760ec436d530d03300f30808db046180aafe34dbb6),(4,0x87977937917,0x1b00e8e71f22d6e6db2481c3b47618303cfc3913014c1d810801651a5e691fbc008887a0a06df2),(4,0x887787387187,0x180d45e000481a021030018f7b74db662f2f000020dfd4b279b6c00aaf6104fffa0003d1fc1a408398b8360cda56)]),(3053064,[(4,0x950930910900,0x230e8d88c0c3d380020fbc48d507285300496afe8986c1eaa3619b6077196d252836f46003c1687e2),(4,0x580380180080,0xc675ba0001fa3dd2ed3982b40044df5330889186000113e8299180805e7f6c998dab68d88d00118e16),(4,0x931911901880,0x4601f6f3b1493818906d850623a0008d47b87e9bd41a0e6506aa004307d843212c7000655a22),(4,0x381181081951,0x50c0655fc4c43002d26ff61353db662291a3466d8f722b8000515d8644e9d7ce144052d32181c2fe5b80017475a),(4,0x913903881581,0x88af300004c7ec4607ed6000b9395300efccc1d4de1cdba4db6263260d1d3008d4b57d1d806cd980a),(4,0x183083953933,0x8d83beb9fb9e6d80456c2f46401ec7ef9b6c06723e74a004a1f7e6c03f5de8925d0000fd7e930787e5987a),(4,0x905883583383,0x1fee6ccdaa50dd183c57001f3f20688c11f1b0006eeba59b650e13d824da4249c00bc21d054c18a46e7da),(4,0x85955935915,0x4802557b75b2c79cb30b61816b642e339e6ef2ddb200021eefd26d3ad809d291eee9b0002717fd918e25b7446),(4,0x885585385185,0xc6651d874fa0db78c65598030fb4de6b604dfbbd425985a93c001727fa9b075197d89c0a46fc00384e95b6d802fef1e4e),(4,0x507307107007,0x11b6224010330381ee64c36c00529edcd01e315c000288e44c0e5d800c239b136000172fbbf36db0002627f990cb58c004bdcda2),(4,0x317117017707,0x186a811bc49b04d800c12bea6ce13e3a1981997f6d4db00054ebfccc84d586ed6a09aa),(4,0x137037717517,0x1cd701907a5168fc1085cdf54a00829f67d2db1cc0d8013e8fde91b6dd20014473a4660231099342099bc015db3066),(4,0x57737537337,0xc48ff681b1644241622395286146d87a4c16a23981a683831faef20c5e63345f0027e69e0c880051a18001a8722),(4,0x757557357157,0x184306c3636dd24dcb6c129bc01b181e2c46c446daa2138a004b77d1ea),(4,0x577377177077,0x601727b0418026c029ab30c369a5e9a4a506cd805c00360760497f026d8297bcfd6cbefdc0020ce26),(1,0x777,0x36c00a539498009ffbf9e)]),(2897416,[(4,0x907983981980,0x5025c3780039f7c348c5472e1e14882340060002a67433600047cf55341db04e34c006c17c336c808e0df3b10daa),(4,0x87977937917,0x1ba03c4398e22467cdd36027fd7b16066d6003d6e98987267b0ccdb6dba4133f00027ff77c8300022afd6),(4,0x887787387187,0x1c3bd0ee602b6a313019eda0006d0ffc39c7000a23dd1caf0163f39806503ea4da22b9c720d8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(2995720,[(4,0x907983981980,0x6d1a7c3ce040022ff93e6c05580c0002f9cc14db6d598b0ab8d202a17dca98b366e0008d5ea36c00299be8fe),(4,0x87977937917,0xc378b4606c037ef6acdb7428300117f000085bdda6d8262308f926f93461a07c0019bfe051caef6),(4,0x887787387187,0x46c00f79dfee86db728d593007a7f30536d29ae000c2fb5205cbcc06d568006e6c0005f4d392077d0f5e2fb1c1ac01951981a)]),(2536968,[(4,0x950930910900,0x634e18021fba1db7c9aac0b85b0037cfbd4d983d40ea6c286d3918497e7a5000d847b36),(4,0x580380180080,0x20868b0477e7aa87115853799cdb21ee503d4c153300231d843486c6c30736c00042dfc6db60022e3f46),(4,0x931911901880,0xd4013a64e80e9b80618e608ac9e00a13000270ec0c880010ebfc32860c2e8ce13a10a67eb6397602ee60009f5c46c93b1d80015c1a1a),(4,0x381181081951,0x24007926966db6e1886c49347c87c930000641f6d96054d00003fbef1fb6dca),(4,0x913903881581,0x1b00553bd83604cfe00966e3dd3606313bfe56deb13568c000696f520000e4fdd0851c002e67b7e6db60e),(4,0x183083953933,0x800214fab6c013a69fcd01520f0002723a4db84d89794f62604a4ef8d1c264009052fba13b5f6a),(4,0x905883583383,0x1b57d2ee610db0019e6000249e241008bdf36440058dffc9b6d804f7fab4428e00cab89c3663c009f107b2),(4,0x85955935915,0x8cc5f39800097b63c60cc1260a138010a30000ee79c3e6e00063de4e474e746300ff0a21a2b36092998003347506609333dc18a),(4,0x885585385185,0xdb01db6ee805b6b7a092bb136002b9af82007c4b79b35014dc0c001674d056cc01611ce04c5a7e82ea0c001907d2),(4,0x507307107007,0x7d390dc29b54800ccddfc58d70f99246d07a87001090fc2c3703801871b002c01d1c2),(4,0x317117017707,0xa1780a442af15b65f43f60d22ee86c012d8f4314ba7a52c1f21b5118001d52f44c4eb8f3a798014ee782),(4,0x137037717517,0x4438d6fe623a34649bc8097f71772601af44f826c0524bc26c01cec3eda3db760026acc0c8c000f3bd82),(4,0x57737537337,0x200315072b5cfc09c53c00114fd1936001febfcc3a6e40002b8de4881386ba043000ad1fc5e600fc0379b409fffdb86),(4,0x757557357157,0x286075f7b1206af7001607c836446e1c4300128e61ccdbe360052adf24c9db1630dd2),(4,0x577377177077,0x63dcc6001c2f80280085795e08861b74e6027ee00ecb6000207e45b008b5cf3236098172fb236db62e),(1,0x777,0x1086eea190b8bea12fe)]),(2527816,[(4,0x907985981980,0xd820a7b6c84cdbb4d8101fa02466bf0055aca013a12b96f4f44666d92),(4,0x87977957917,0x6d9180b3344520c0aa3d9a50863001b6fa251014833bf75a0860db2),(4,0x887787587187,0x287e94141aa6fca31943408285a644056db06)]),(2540104,[(4,0x950940910900,0x6180332d004e1cb0142182987fa39b669b7e225fc010b39da64936dca),(4,0x580480180080,0x6d8b6db04b61e66ea0dd27998886c38c1bf4c2146103258782e00c72e8e6),(4,0x941911901880,0x180c6ef631b6002f41fce81028c75600eefa2220732300234e418d841e66d022236e14d9a),(4,0x481181081951,0x2005dbb808851ce14db45af3a1a6dc286d9814e0f186e6c6c003557e2),(4,0x914904881581,0x26018394db005d3df0b6004a97cdf117b21b12330c91b6ab6d82),(4,0x184084954944,0x7ace6821b44c05b87208b602000ea0c8800d5bdb1cd6478fb009865065b4822),(4,0x905884584484,0x6906245c86f510c11388d43cc03e9350566a0287c1d209484180aa341499bc5032300b5da42),(4,0x85955945915,0x600ed2fb0660c9d7412635afdb0087002a5fee934000493e2b040fefdc446327e3b06417300611c802),(4,0x885585485185,0xdc6e50098dd86a129ac1cdac392864c836c936d15c1e000a2b30470cf3d80173fbc901fe),(4,0x507407107007,0x460c3c7a01b64166120e6c0cff414db724317c03127d82b311eec20061036d82),(4,0x417117017707,0x2e4fb57637716c238c00ba7b43212e6721cb36da1839ae00757a23200204ec00d432),(4,0x147047717517,0x1ba22c3d4836dcc109a625fae10018018e7c9f2047c0042da5a6db36),(4,0x57747547447,0x21b63601d3e90121c55803b0c2024d8d1779b408c8c0586f905181d2e436e981ccdf6865066),(4,0x757557457157,0x26d883d1fb007051ecf0aede00dd87a8493edc34dda402626c1270755ab4b5b6dba),(4,0x577477177077,0x455b0e0d80735ec2dcd800d6bf4103934e505a6c32613a05014ffdd2615e799b6db16),(1,0x777,0x18899ec5980a61e5022)]),(3049032,[(4,0x950930910900,0x6630d036c00aafff4db610c0009d7dd36240a7d2c40002d5f4668dc502ed029b00580afa6),(4,0x580380180080,0xd9a0f5b6c930927c03921e88520dba66db6dcc08e734266d804ee2f9260470fbe6),(4,0x931911901880,0xc291ff4560c03da064c4606c00959a81a640f0f6d40cd43264232a00e8dc006658418e),(4,0x381181081951,0x1434305b4f3a4dd001dd5fd046c9a4be96d42142e67e43d31bc6c00ef0ca0f66c15c6fb4230416),(4,0x913903881581,0x3c08308682b600ade7f130934003513fc40027d7a21005d47a7b407c05d2198d7fe8036dbf6),(4,0x183083953933,0x28af003a1e90ec053fc001d87204cdb23640acdb6c080052c3e0f26c81bf7346),(4,0x905883583383,0xbf5c001fd3cdb0313b9aa40812ce8e300409c81a10d8346dbb48db431bb8ee0db2),(4,0x85955935915,0x1ba036db6ddf9b0191bb0a400ca74a4449a100d807edb41e984d96ed0432017c03d043d842),(4,0x885585385185,0x6c0dd5e000a3dfc655ede002167423f40815e435b6ed9b4820cdaf3742f3fa1f9822f661022),(4,0x507307107007,0x6460bc00577a851a3dd782f202f36db82011a682cc36a6c11489a81222bf46d146da2),(4,0x317117017707,0xdb72a7be101a6d81e9ecd8275129a6e1686c046c6b9b78d10ae8039ca),(4,0x137037717517,0x9396c029434972750e6d0cac979064c07b83901167e43d5b1c3fbd92c186179bec02),(4,0x57737537337,0x40653cdd1b444e3a3264c5cdaa21428d8c61c79026303062368c128909b1ee),(4,0x757557357157,0x1b4414b2820db6c1900411c900120c3e2734d623e086c94c0c0227cd009004c2b50f6),(4,0x577377177077,0x902327304240e8ea6c027dea0ca834c02ef98a6c007a3fa760743d603736c000b3ff46db1d2bee90e),(1,0x777,0x34d077600404813a1a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(2922056,[(4,0x907983981980,0x36d81c9b61225be8c4800d279f4c86fd0955cc000b8df8b6db1660f646002903d06b059fa802),(4,0x87977937917,0x1b286936a88d8936d9b100878dd84590927a3060017eff2),(4,0x887787387187,0xf6bf9ea1a531d0011509e4e868d3a1c271ae600545f15436c50381000a2a9ac0884364081b005eb4fca)]),(3061320,[(4,0x950930910900,0x14472032ba0744686e136d56c8ee63639c0b77f60ec827f40039e0f31001d3fbf6),(4,0x580380180080,0x2286c306c2820dda23331faca0f197361f26d8e810cf4b20481dca02660193dd0c8105a),(4,0x931911901880,0x6d40fd3ba6ac30063d74421e760297e60db027857d1088d080172ec3a53a2d4056cc6221a802),(4,0x381181081951,0x2646db373600976fe2a6d9200295fb250d8035e7b402986c381727a5a6dbe6),(4,0x913903881581,0x9b93709814f202cdb03e44ad42cc0b8dd1e9a314c897b02080323e6001297a1b2005a7eecdb0078b27aa),(4,0x183083953933,0xa2bd801332f464004c1178336c005347f25827c812d0042fb505360098ce80421c98456fdca),(4,0x905883583383,0xdb720400cc96249f60c0c43c0f800269ff820809803487f81b06a273a3a),(4,0x85955935915,0x800790df33304c653bec522dd700bab218351fed1838263e6466819364c322a),(4,0x885585385185,0x303f5c85820780c8c6d11312a27800fdbfe48c01c11fd5320705c6000cf1a22c17c27b14a1804d33a7b6dca),(4,0x507307107007,0x1081e00bf77d048a0db7ce443cb97006653d19a30494cc000cb7631d20df9021f7721e8c1b0bd265a5b9f6e0517c842),(4,0x317117017707,0x28af78681b689839d6946c01b529ee8dbcd802aece806c0949a5a46c01221f958599940ce),(4,0x137037717517,0x6c7f74e7ca9cf9b76a6044c9d02f374a60608817b0d36d1cc43ce00a1361d300b85ef36),(4,0x57737537337,0x61a5674624f717900a42d38e007589e809b6d8020297dd3001e374611b6cd1d57430016dfd04000b67fa6),(4,0x757557357157,0x143602180041dbe9c506fd20db7acdb051af31445803f8c7444c7b0425a7a14e7fd002),(4,0x577377177077,0x182f5c60004a3a0226d17453c5020172a3d2cdb729b6e16db6c9436223b6),(1,0x777,0x3407906c8c0bdd7376)]),(2934344,[(4,0x940930910900,0x412ddc1b6cd60a53435b7494bb30052869a6d8a60b1ce411a301b4f20c1e),(4,0x480380180080,0x11803a373a03601427dba980089bfeb34009a8274c512c6ca057db01aa46507a),(4,0x931911901880,0x1060e3000e97506726d3454db666c9884006d3ed065ce6e939443d742305109743a),(4,0x381181081941,0x1180690ba71b6dbd7886dba3200ce9fe8898660a6fea05b6d8011913dd3095990dd46d9a),(4,0x913903881481,0x7237937442830773424769e100386ac9940ee83517800805a5ac2005735b940a9b6000dbdee61822e5a22),(4,0x183083943933,0x10a026db2a60a750573047a5e41c0800b02ba19cc8da2506e526dc286de2),(4,0x904883483383,0x20035edfd325b88233c3de936d530359cd04ca32f9eb88c0087fdf317b3803f47346),(4,0x84944934914,0x4fff0003d0f89b78a14189c51763d873100e84e40146d56093b4a186c00482f56),(4,0x884484384184,0x1907b007e830805b6d5998e1c2973545bb64013252bd9c8253a79e2093b46c6c0091bf26),(4,0x407307107007,0x4c0474da1940300db0acd80022ff8241b003001f49820b3114ae8c1328c86c3073aec1ba),(4,0x317117017707,0x920008032ce86a01b93d89b68ca0128ed0344ca9f3341031398de6826db0041bfee5e),(4,0x137037717417,0x621b0f3b0216c870983934f3227cc80009ffc0812eedd069b000c5be020a),(4,0x47737437337,0x81877da0948072de1002460f198bda2808ade000581a40ef9b6820075e7a0136d0d9a0f6),(4,0x747447347147,0x1cf2c0234f61bb1ee3801b16969b60059fff362829e6a013025ed01340005fdfd156bcc32),(4,0x477377177077,0x4809d9fa8704fdc003c4bc936c4dbc4da0c6daa79deece41168586032),(1,0x777,0x21b72f44119c1f6b052)]),(3032648,[(4,0x940930910900,0x436064627be6d9965ae889817f7000aef405800a37dd3506613fea0db1736db951023421da6a),(4,0x480380180080,0x436828378881076c00c47423694eec003c5d11cdb510c5adf79c26c00f3b4d541801090f8a),(4,0x931911901880,0x436d91b2cfc6f9805159743c3400ce43d536c1c0915c00644d19e9b2306641fb86),(4,0x381181081941,0xc1b880e0c3a68c983fe7404d80124dfb36c927b3982db04a1b6c00eebfd130dca),(4,0x913903881481,0x6d9a7862c56949b64c800663f85362a3629887ee7ec820a7bd846),(4,0x183083943933,0x502829db6f998141ec3035b091bf76b4cf66003a7d21982622e7d36078737a18c36de2),(4,0x904883483383,0x2192c593f005a5e94cc153decd6d83301a2ae84742023927b0ab6a112c9d1b26),(4,0x84944934914,0x4c0010fff1b05b849694e6b07a626f580103ec3c66c2035e866cf34bc00c9ee849a4182cff8054cf68e),(4,0x884484384184,0x36d4d8016dfb03443600577ee1ed8387be500388600a053c1b600bd6fdd36db15b6c4dbd3b406e),(4,0x407307107007,0xc1527d8307ebc009abf6c134195d038412232126d0137543a20d93bff61033306b4d1f06cdcdaa),(4,0x317117017707,0x46001633f0f62616f7afa6c581619a6b204bd8e666daa462c0468d3790c9e),(4,0x137037717417,0x2364f6c010d9f544366465f9891b00294ca014d8719bb98992556d01a6e1013fad3c4a6e6dca),(4,0x47737437337,0x130010caf023b1f000b15f6902b67b6f48da001a7f1d87b9802c0e853020024cdcdeaa015a374808e),(4,0x747447347147,0x401727b636c1331fae6046267e7e9b6f185e5d8573600487f8adbd6),(4,0x477377177077,0x1c181d5721e98305360003a5f02753808c6d40de2c6f344db68f3601eb36296d900a),(1,0x777,0x36de9b0002e7f26)]),(2687112,[(4,0x907982981980,0x100b1a7615b219bf2044d995576c68879c0266d011180008aff65847074662365b300e),(4,0x87977927917,0x10c4400c64bfa44001d5fbe36b3a3600138686e822bdd4a372c6cdb62c7d1d1452),(4,0x887787287187,0x14362b600a4fe8e4c0950fb5182814db000defe51c979e3cdb980d3b2182)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(2785416,[(4,0x950920910900,0x104014b98d1c46dea8446ce00052fb18b0c24ad4b508664126004623f549878977a056185055a1a0a),(4,0x580280180080,0xd8825426ed1b880173474430ca2e686d8b3221cdf76cd8772b7d0a980410c000d3bb0c440056d5d85a),(4,0x921911901880,0x3601067b1b0165bc00ecf5fca80d26c01843ce046d932817abf80202774b10c01312ec7291bc0de000a21a62d3099c80a),(4,0x281181081951,0x1b62481801279aa0534db6d50006c19fa8a9239b1819dbd0291bc0a5af68a3aa6d1e2),(4,0x912902881581,0x36d800e7bfc96060878a720ea6280420c4b36016b7b70e83be568e536058cfb3308e190d83e),(4,0x182082952922,0x611939d0a3f67b76c430014d3f523e68da24db77ed80d90708019b0003c0df2db375de9d19a),(4,0x905882582282,0x6c00d8dfc9b004b54be190b052da3d8986ec3a4000fd7a1b0065268ac572fd839c51ba091e59f87219a),(4,0x85955925915,0xa01e17a84186e1300076397e085673769639cdc18878a6dbf4c003f67a2),(4,0x885585285185,0x18768e36db6ec8da49b29a8117d1f4335300aefb8510b078e30602c24f08016d92),(4,0x507207107007,0x181859f50426daa50123db0006d9ac04201e5fc00258da5b10d0c017268d8d83c9bddb98120b3064db6dda),(4,0x217117017707,0x18588e816db64a6da2c26d30034f68ee66179da4f0e022ec00203d8d7123b0131e9446973bbd2046),(4,0x127027717517,0x3615b7ed10d85fb7bba39086fd64889d25310eff9e8860685cc10d8297f6e13e9e00ff7402),(4,0x57727527227,0xc36008c7be49b7090c6a970fc0013fff218325b6cd9b66d0309934c6),(4,0x757557257157,0x136d48435a89ed00b898f30644b31840c1098fc00be750210c4bb4f468e21b68cc0cb03a802),(4,0x577277177077,0x308c0fb6e140891b001967f140275f0011f77aa81885c0e6c1947390b4db0c7e96d05b02033d802),(1,0x777,0x26c143600407d792)]),(2658440,[(4,0x907982981980,0x1b4836312785a842d863968d8db0bbf3e9489ab98067b2fa2c1f3f80089bece100085b28315845614ec0006bba2a),(4,0x87977927917,0x6dc28c01b73e92903401ce528b698003bcf6c646a88db94cb900004e4fda),(4,0x887787287187,0xc56c800fe8afc1b70c801649e0646fd984e46c36c4db6c136d861a2)]),(2527368,[(4,0x950920910900,0x10004a6beea374cd8111780096f7a3a360271ec2084db6e9800db2f166db0141247b2c1367a872),(4,0x580280180080,0x339f01537a400697b8c91e2ba83b48242046c126c018b36f93b6c04177c83a4c000a8bf110016b5a2a),(4,0x921911901880,0x86c0005dbf13603b446969b76681808bbd8bcdb6e6c41f4b00039bd411cd81c0145f6db56),(4,0x281181081951,0x6ddb23e68c51d41802e5d04c360003bcf048c03e9fb24db70c436db15a87b0016b8d7aa),(4,0x912902881581,0x81fae103110083efb7088d8042ee3146301a876388e5db02e678661cf9b09cb83a841200001bdfc2),(4,0x182082952922,0x1277b0000fc3c8c43844002dff20c4c00a7579221b7c480003bd1e28c11814cf50623eeb4000a9bfe6),(4,0x905882582282,0x6800c5fd850604e0121fa8124001b3bee4008e73dd343766f42a822a8ba0191b167161d0ec853a306),(4,0x85955925915,0x4db610b06ca71170ebccce90d1b84b0366edb04c37c6819ffc3fa12),(4,0x885585285185,0xda1933e2ba31b6662483a80391804fcf84082800097bed986db880f9b73017cf3ada58001906a1a25e1a81a),(4,0x507207107007,0x1b6026526ec24420000fd7bb36cca0de61051b09d7e00393e89500ae0c001b7b4114140d7d773248c324d7d821b0077f2f9a),(4,0x217117017707,0x1b04963720ab01163e00011578a6d8072b3d109b628bfef454408f3f800428e41c3030cab60020dd1b33930b1b680b6976f7316),(4,0x127027717517,0x3012b6e002ad76800db37f747691b6a60293300040fd4e236d0e41b5c5a22960e1c145ec32),(4,0x57727527227,0x2036f68000871ff085673d441af4f46e0c8cdd3608106147a601c4bbf0124e8c00124fba),(4,0x757557257157,0xc0464f42236000227ff4a0c01ddf000594e8147927206920db0001553e88006ac7a26d99425b68198903a),(4,0x577277177077,0x309609c000fada70c4260e656002b6f84066d854751b18cd805fa3be93000856fda629118023bf940cc40588a7d847e),(1,0x777,0x300d0ba15621fa)]),(2629768,[(4,0x907982981980,0x3600d55d104e4065010ed60007b5a87186c003698f16506dc246001997f6db6d4550e01427396),(4,0x87977927917,0x46c928006d17d8a603137c0009c8fd6d8230885e095d1efa0315c30049476c026d800342f810c0d8b001276c22),(4,0x887787287187,0xdb0411afc8254e02813f1bccbb38e87691ca60027e3ee1b6280d96ae800151fe09836f5e)]),(2670728,[(4,0x940920910900,0x11b6d47cae6db1660b50f33202717f41a650606c4d2bc0035ce4113646360340ed02a),(4,0x480280180080,0x4fd20408990e8a9b012f9effae87b236e1e8a6d831864391836db04a69180263ba2834ef6052a496c02),(4,0x921911901880,0x7d390038998bd5d86011ab800207f4758656f00015ccf35b6c5f23606539d86a6d817e3ed60b660e8bdec5ca07029da12),(4,0x281181081941,0x360067cded9485f11b421e22e00f4ce86900193c7e89b7ec434df687a3907f43800de3496),(4,0x912902881481,0xdc80194c4d05424151eff9bf3601cc84fa26e065134f3f08252601f8720260a53dba6),(4,0x182082942922,0x8c8d16db59ca698a60310bd8086db29b186d1ac9024db6cd364b79b0021d66c5221b86),(4,0x904882482282,0x26ecc2241d153155f38002c7e4397a07dfcd50da700ff73f68476e648d06d03f24805b391f472),(4,0x84944924914,0x26d813709b6245266922800aacf406241b9f1b7a8a0041efb64601daff60000bcfe9e),(4,0x884484284184,0x616fce001e2e9a406ff7a0b276edb6d93600fcf70bdb4e263981d301237800231d29906c0004e1eae),(4,0x407207107007,0x27c28006515f9a6db636d924006c6fc0188f374c8d6347460baa4d836),(4,0x217117017707,0x6064efdf980532ed800e676cad43c9072c9ded8038fad425434f803877452740dda62032),(4,0x127027717417,0x158361816c70e8c6c0167fa3530329d60536c9a99b000384e64a6d83ad767a22c89f5a8385890ff600035cf93c21e0ba4a),(4,0x47727427227,0x280b0cc86c44316353001225e1022387b400719f58108d824128cc0165b9023604f264e94cdb6e5400345b0000e13b9e),(4,0x747447247147,0x46dc8c009f9da0e4c1794c003be6104a600517a3386bba80a98012f4bc560cd9b000474d31fc4006a67d042fd3008ff436),(4,0x477277177077,0x3001cfbc0a1b66cd80005cfe66daa236dd886dd36d89830c6005d1a3a),(1,0x777,0x61b11810572d1a832)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(2769032,[(4,0x940920910900,0x36484c00a902bd53062bb8346800e0869c9b6484833080511cc594674f3b9734f90f6),(4,0x480280180080,0x8099bf00070ef606c5c86c99036eb08c47c7000b2cf3be6532ec002d3e3140c101edc000356e27c99f46c4d8022d778a),(4,0x921911901880,0xc8c4c384b800896ec15144346e16e0fcbdc000e13a212302f117431948430035e7a3b36c01993741b60a0455881a86a),(4,0x281181081941,0x51bb06e60446580025c720e9176a0d80766ce9293564304d03600c972d19a0c000e97d930fa67400008abf58805e9fa52),(4,0x912902881481,0x1b463ca35824db6a91b202b662348360062bac16981a78d11cc0052d1fe4d97d71fa34794e000392f82),(4,0x182082942922,0xc65e8c00597bc6a4d139b27236056f3feb48301604d40dcc43d4c04df0e500b360001f3f82db0024be500a),(4,0x904882482282,0x10c0d34d1d30ce8ba1136fdade730008334a4d8a68300122f21edb0185ff6e8be4d00040f7e06c00164ff2),(4,0x84944924914,0x5c9c8000104ffd6d8005c4bd930270f00184df66d808554f826da10ede5a0002fffc130811eec2c927044fa8002d001ece),(4,0x884484284184,0x860395d1fea61da159e178e56f30024617ebc2011b40888c5b01a8cbff9ca42b00c4ed408d800fbffa2),(4,0x407207107007,0x6b9a00283fec0430015b6fa5300047bfa9b6db26607e3da33e09e00532e80c9e02cccfa09b0231be82e),(4,0x217117017707,0x1b89fe9d9d8c10dd221b65a862c241737661733c0028bf628c01231eed50daa),(4,0x127027717417,0x1b6dc985cd1a307282335753800249ed100104fb5ec80225ec001f2723280012cff76b605ea389e6db16),(4,0x47727427227,0x6db6e63fa79b34d360b6de180ff0b03d0db54836d1236e536d82),(4,0x747447247147,0x1b72a05d8ee305b9300013dfe8db14d80216d15418266db6a8823edb56),(4,0x477277177077,0x3f0d0440490b4b49b0006ce9f75850cb751c1bb1c07f9b00406dff2608c5c6080099158c192),(1,0x777,0x16af40286155d3cda046)]),(2539656,[(4,0x400200100000,0x104a6e80086c0bdf66929322300145e000224f76200e94610126db26983b07daf0009f5a87a),(4,0x210110010500,0x18280dc0027d734100db6fd8a21b63045bf46a230a4367b00583e1f60908009e1d8f36dca),(4,0x120020510410,0x18212eb0001db6c434000905ec9b00617dc10c476cd2e8c9a8059e38d3851ef618b731ec139814afdba6981ce3bec03e),(4,0x40520420220,0x11b241f1db431864e0058fa2a2005e0dc64d83cd89f6da03ac2d3a0000d3efc42003d0e9628304abb765012),(4,0x540440240140,0x6dbb24000756bf0c801a7b0005abe408c304553cdd1800320e5032db045515f616a6e54d8a),(4,0x450250150050,0x36f96dbc48d8d8c67ccb6c023e67fcc99008f5980ca747c9589f0024aec6a86da2),(4,0x201101001550,0x360001a87ca63468db64d84e1d8602193991a86a60a5ffa0960c811a2a21fba1b1894bb00106fd012),(4,0x111011501401,0x18b951a0967f9ab36acea0e190601842d4059b00673f40901dd77b366c76c28ed07130010ffc2),(4,0x21511411211,0x404e4e8e4f1c0a5fa2525003113f8d638d78013fba2191b065578410b6c000425e08906ec76a0cd6db66),(4,0x521421221121,0x60c0d063e1021457396300098efb911ab985803f42185cf802e5c902188db11b480a),(4,0x441241141041,0x1000dc1f318300889c27606c6008efd02b6d936089c4d14db749b6c00c385e46cc1a),(4,0x251151051541,0x18320c01356906c0268e00098f4c48c05f73c000224d0d980051abd194180127dfd36dbf4f2a5abcf96c53d36c0a),(4,0x102002551451,0x167f400024bfea1036003407d21ffb21b426dbc441105fb6e986c110d800291bd44900832c57422),(4,0x12502402202,0x4836031fb0007ecd400c072bdc39a0cac9a821300040af246d9f4161406019ef3a253223d4fbd19b600146ffa),(4,0x512412212112,0x2e2580527f425003865e90936f9437a941b6000bd9fc084852026d40da6d800326f786da2),(4,0x422222122022,0x3606d1c006a1cdf140008bfedd086e46c5819972189b6d9c0dc487b54d307ac8174f01d802),(4,0x242142042522,0x3009dd3d99814ff00122f453361002f340d2862024251d43d360983c0012a790d036fd10e402d001d006db46),(4,0x152052542442,0x305b4bee120d8aa02cb6bc000329f37360248fb94db6660b62fce523000fe9f358421680e),(4,0x4552452252,0x4060bba090227f6d9aa1805e6e000a35d827cc09790de6982d49800ce3a81a4004c1e8298010233f432139c012b9e8b6),(4,0x504404204104,0x503002bdb7d499d8c77c8112346edf800e183cc6c05a7f6102397030120f62843007c69e698a0136d803f1a376),(4,0x414214114014,0x400513a7f1a830fefe9a9b6ec600460600140ec5a4000aefd58487ba1d2401f8d815b480a),(4,0x224124024514,0x114b46f0c02a89840688044ffa19008707bb64db1100e64d11260062fd0210de2),(4,0x144044524424,0x647a8313748e00681d40d0c0b90c4263c8013f49d80a601747b23783161ae8958509d408d44a),(4,0x54544444244,0x504738e001effa18b847c7002d7688a6186a3b53d1c6da24d87010a4d813650e4436e49e2),(4,0x554454254154,0x6dd0c8c89cea0061a1bd094c89b03ea0ecdd0d5b1cbd409cd800683e86d8119cbff69b61b058134d11ca),(4,0x405205105005,0x647450162e03c002209ea9f36c362f36d95a58b7a1904165d12cd8065a97f8602063a2a),(4,0x215115015505,0x113071dc4c86d1f2006b9ec58920f0292f97a33610919c005dcf280c856e8000d47cd3ce8ede002d0d696a86000e96f83e),(4,0x125025515415,0x109696e6021b05eecbea188101b6c316dc00288f54c4097b00030abc09b6ca860898e001247816c1e726480ce),(4,0x45525425225,0x4db600029ff83b6db26c00672f86510b80338ec5a61f5168d5db6dd1000557faec12c7f800040ff6e),(4,0x545445245145,0x1b010f0a7c4c22ac8600036ff048a4acd60f26012b3fd14c26e511a536c08c89b14edb1c05b003a0ac20436c00109fa2),(4,0x455255155055,0x953800203f7cc54af3148000641f148edcdb64c400240bfe893c36de2),(1,0x555,0x80f21b1480413e8d6)]),(2654856,[(4,0x907982981980,0x60de9b6ed100242afd9430059a74126c2399d3604c21a8ef7a9073d8563cfe8a1ecef306),(4,0x87977927917,0x6db98270d1e3e6d8080b68a2328429b0003eefb1b009ebda2b9b00aa1b90e36ac991a32),(4,0x887787287187,0x6305ee00125f46ad8260fa329b6c4d8003bdcf3628360002c9fdcd89cfcb000138f63d8c3b360025af82)]),(2626184,[(4,0x907982981980,0x101fb73c2605feed0959016ad3ce0ccbaaec2b36dd840000b1efd6400121ded48a06ca001ec12),(4,0x87977927917,0x606b43608dbe61c33cd8db00030d1fc98054cf6cc8edae70e4dd9b605411a7a),(4,0x887787287187,0x11b3f3b7e3a12ca7ea0d858193dd864d802284afb118002bbf9458000ae2f72608620d6fdf45a28000c3fb07236df2)]),(2695816,[(4,0x907982981980,0x6db0000dffe8b64e846e64cda058f42f12db001ba7dd36c2359ccca18bf7dea0eb6d909fdb8386),(4,0x87977927917,0xd801630efc1e63801a7ded126dc36034efc000906d1136c612f39b1a000d335bcd9842c0347e40000469ee1f51cda2),(4,0x887787287187,0x30dabda504004327d06a2183664ed1009b02129c00168fd0d0a372180003f5f6141802d00fb4db68a06233001d6f9c2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List ExplicitEntry := [(2794120,[(4,0x950920910900,0x50009497d069801ddf4b4c2e89f4824c4cf3d02a6c395b4fa10963b06ea117bc20318835a53d81a),(4,0x580280180080,0x61b55cd9901b25f40ecdb354a7a761a4e14c06cdedcc0538fa82a2800e2dfb436c0099bfea),(4,0x921911901880,0x3081ee8a36c000810f353658b5cf3d36db64cc009b4fd320c70ed3118029e9a85ad8431a4e82e),(4,0x281181081951,0x50d9875b60de0cf4164d89b02e066000155e8a9b001097b6f1a0002defc5241e40074d97f8e9788ee),(4,0x912902881581,0x5065e5e3d15140fb0c71add0e8c36db536c0887db54d81b3bec0c0368164812cc0d1fc002cfe141328f635e),(4,0x182082952922,0x4d800044feacc137a36c9180002d3fa2378f36d8002ee791376940335fe003ed7e8e08a75d856),(4,0x905882582282,0x6062ff0002eaf356019579a43e6db6c4b7c7473ec168cb476cc601de627846b63a29945f0576df2a970b9bb6),(4,0x85955925915,0x182ea5801643d41cd8e375801432643c4acc6c3626c0d62dec1a85af1b00077739d6dcb18013df9998400b6767472),(4,0x885585285185,0x32360b6731a2d1d930794e7a2300dbff6e8593910228cd7413901ca6cfcef83cc1601f3fbcb01fe),(4,0x507207107007,0xc2f86c37c830ab61d30c09767b72b642f307cfa258a806a1e63f6bdb64ca0d80852d4116c001d5792),(4,0x217117017707,0xb3af006dce9086f1d08fd41089569ac04a0545fdb84d8120c3fd0d801443d8a47431d02bd3a8028c001c237ea),(4,0x127027717517,0x500249f6c1c0ac9e50628130ac00463692a19861b67fa223e6c868f6d85fabfd01360467b6100b6dea),(4,0x57727527227,0x1b604e013ff880407e002e5ff7a9b601e25ea16f4194c01459cc5b6db6f8c2803cf5300ae8ea00b308e),(4,0x757557257157,0x9ba6c003f1a31ec1b771bda0272300959d24db003fded9a6db44ca3d72c000204d050a06d9ac6ebfedd2),(4,0x577277177077,0x202f8ecbe0600d88e00113f90a6506c00d8bfd1a36db942fdc86c0001b4fc08dbb36db936d82),(1,0x777,0x8db08422e98e806)]),(2638472,[(4,0x940920910900,0x136c00086178b4015c1a2ad849e78022313f22300da3a424c000c4df45723a314d9fa7a3ed88500230b8002077a1a),(4,0x480280180080,0x4c00044ff20c00001d57b26db476db6f136015e2a9e86c8321ee9da203fcdb6009a5fecc0f40bdca),(4,0x921911901880,0x18266f6009cc77b200576c000647d129e88cbd80011b7a20c18fdce1350d4d8002a48f26a00d8b983b3002f77d042),(4,0x281181081941,0x141801f9c7ba8c0270c00245d0926d4d803f25ff24603d18f2189b002bd3faa605655c0006dbe7325ef30024c5dae),(4,0x912902881481,0x7a1d1b8200b15d12a86d8003fe7c4c335f90fd1bf70001340f40804c0ae6c9940002273fcc0e71a80a),(4,0x182082942922,0x9b75850bad868a11e2bdc9b1589eb9aa62519802a5e9860039c7b2157ba1bb48d9e),(4,0x904882482282,0x53e79b36ac38c0126e7454c46b3983236cd10db60a95cf34533539e003826948437746d80079fec5e),(4,0x84944924914,0xd808087d9190bbba3c736db6fcd9e5cc3444829fdf0004a3a82190502573f80256b7a2b198fb070866e),(4,0x884484284184,0xa002b66c30743036e41ffe8b403a312411307f9e002cfe6453f3a3e4d9ae1330001b9340141ea),(4,0x407207107007,0x2c8035fd3000275d294002b47f349b7290f50a06e4eadc014f4e6af10c50036d82),(4,0x217117017707,0x6dbb481814b97d40041008fe68c4dbe4f205602e60001ae692a36fd086c19325f48633fc8202),(4,0x127027717417,0xc055ec00315d815b01b3d6000149e88cc0baec002a8d18d835e740246d908ccab1474963cef01723f40ed448044bf56500a),(4,0x47727427227,0x61b31fdb600cd4e894d80107fdeac08091d80000989e0cdb6662135802107314d41b18450ef30b211b62e),(4,0x747447247147,0x6043f741a6002195a842329c8019bafd03936ddb36d8a90463b159d40126001c43c546d8027aecfc6),(4,0x477277177077,0x1002aa565038c361906a13437c306c950022ffbd60e9fc016bbc80021b24008e1ec42007067462),(1,0x777,0x11d26004d3f9a)]),(2622600,[(4,0x907982981980,0x2837e50c0004fafbb0850a8600389bed8a4400fbbee02180019579b508394cc05925f8105a),(4,0x87977927917,0x1b6e89882f36d07a3b7b802f9d094001126c0b4df2d9b025a612f9bd809b6c0005ee7c2),(4,0x887787287187,0x449a3f20640d53c01979c87311b136c17123e411903363d80021c7b2d804836a10c5068e42838020f798a)]),(2692232,[(4,0x907982981980,0x1b602bb8f59b16d07000aa3a3d9006275f24dbb62c69a860a000356f6c8a9b60116f84169400019e7b2),(4,0x87977927917,0x60db2fd24feb4442aee3f71bc4302276f5004c36d9a661b60a63cdb366c0eb1867888801f7e1a22),(4,0x887787287187,0x80188fa0a44cf32574959813d800603d0846c136db7080006bbe6b6db54f0ed30e28984799a)]),(2790536,[(4,0x950920910900,0x23005a36793600882e854776e61e08aab43236db0736db6ce60d526c000785d2930d88685ec0e0e45a0a),(4,0x580280180080,0x36168d1b6008c9f218a6000407fc30fd9e0066a744a98015813dc4bbf6e53600cee7b1308c3a2a),(4,0x921911901880,0x36cc03d3c6ec59b6c540a00585f4d41a39951fb0013ff90e0db16137ba3a2373704771b3060e),(4,0x281181081951,0x1005feb68c21b24d3236c09f45c000224d1d11b2b0d6bda5b14507800823b402987014547b444f10ba1aa),(4,0x912902881581,0x1a0f00014f1fd32104b874526d815e6700027f3465b0038aadf2cc0bbdc00246fa056c007ecfe7e6da88de2),(4,0x182082952922,0x608f76000fc6c22e3df58ec1a6db00079bbc460dea61954bece80204467c003857503501e1f34f10a0001447aa),(4,0x905882582282,0x40047b9bd56c012fc793311247466a1b602d1e00120721ec460ec002f347c1b00ac7f404d86938f31240c007bffb6),(4,0x85955925915,0x6dc184a4e6c1e4c05b44dc6c287f367a36e47b0006c65f428de6d9a583000aefe4d82eb7eda2),(4,0x885585285185,0x417f5b0db36c0245f66991f236fd1805a04fb34d800624ef05b0170fc000da7681536c0005adf42cfe010427bc6),(4,0x507207107007,0x8c0052eff814000c19fdb286002d8cfe8d80949a2b118000a37dab4300458e106a6110fb62fa4f96012d8e8a6),(4,0x217117017707,0x10046039f650c156ed34e4b9798337f70001bfb4779d953a3a48c02ba580009c7a19b6d12020f9c0010f4d8d36044daaf9a),(4,0x127027717517,0x38b0db7000593ea08a00dabee511802fe2f548d13668f2e001883a098008cade8f4c001c27b9b6ae),(4,0x57727527227,0xa02263d04600bcdd421a6db534bbd6001f3e969806bbb0a406b9b129b6c000665ec46014b1800181e105a),(4,0x757557257157,0x6c033b7d81b021a713e9d07f23001db73a28122cf000ccb4d4db002933d84cf9408ab5d6f690981ae7b72d5e34212),(4,0x577277177077,0xdb0010d3ccdb6000cdafd3c43726db6092935033013569290178afb020023a6f56),(1,0x777,0xd036040a87b02b49fe5002)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
abbrev c10g10 : List ExplicitEntry := [(2663560,[(4,0x907982981980,0x60123bb093141ec9202654f96a0dd203f46fcdb00086c5f6a41b70b6dea),(4,0x87977927917,0x21a0255e92d0db6d10cab9888dd0296a36a0c9a0247a199366986076a0630c002417ea),(4,0x887787287187,0x101487fbe31a02b002f09ef79b6d0730a5ed10db6c4dbd3e414999613998b61e6cd2300038ff96b27cc19a)]),(2532488,[(4,0x950920910900,0x61b017ffee146c9334656843c2e436d9300511cc12e10357ffb982230000bdde46c0a77398a),(4,0x580280180080,0x79fce4d93509d1198524df6a6081a680d07759edb850014ab03f94db308f80074868c6d94d9afe1032),(4,0x921911901880,0x49070b6100b5a8533600e4f5fee75ebd00000ba3c1c433cd2f000a5fb03366b687000bab74e4e3970af41b4b08baf43e),(4,0x281181081951,0x20f0d3a088c0010fdf8db14f15ce43423db066d80012fbf136ca064ccfa74b66c06aefee680cc9740a),(4,0x912902881581,0x236c0010f1e0b683e4a9f200880329ff6a90022db800095fd12c43207ba1cae56804bc3dba68abb9edd9b0023a7da),(4,0x182082952922,0x4db000410f25a01cbbf800347f9a3000962afc8da6e89216a0e99b6c140f86c0087ed00a004e1aa04a),(4,0x905882582282,0x6d8b4b3be602cc539a30dd00f4332b380432692db64307466d1a3a8120f40000df3fa9816b0f081b0ccfb00216d1da),(4,0x85955925915,0x36db726cb9f4b00031cba1d180055f600028dec014daa6306c6c0298e000b5b4e5b7218e3d8000194f92),(4,0x885585285185,0x20704c996a4d85540506dd1b0541800bb9ec5e80267f0005d8fb508000a98bdd9864c7dd19031c266c2a),(4,0x507207107007,0x1b005f9cfe4c02ef3ff8a72b6d80003f5e89001e21fa320000428f44db009074fe8d356),(4,0x217117017707,0x4dbc51b046768de891479836496c6a0f17a199b688430004e77b3da0ad603000140f41a),(4,0x127027717517,0x30df243095b9a8733600565d80adb6a8576e78d3003083fe89c5fed70009bdb46586597dea),(4,0x57727527227,0x14a743d6db27223000893cc20c1be218862900fd79b5788cff14033018b56003a67a3a),(4,0x757557257157,0x6c02a6684b0142fb148c32729e87e820172517f68e68193c00f3ab4d36000b183c5364040ffde05aeb3782),(4,0x577277177077,0x6d1837debb4d4d819c3dc8526c04070e8f100016f9e48b1ddd0c96096afb709b6d8000366f90c003e4e3d9a),(1,0x777,0x40240d1d323d6)]),(2704520,[(4,0x940920910900,0xd55e03559e000111680506c000e8fe2843606048a26000110e9a909e6db6d196081ac513a31b23e97e102a),(4,0x480280180080,0x8c024256ff1b011d1b484d801ae3f66d80f502773e518108e9361d460667da7a3002a06c0015b6d10d00025af8a),(4,0x921911901880,0x63a31b0cb061fb000be74669072f612855ae88cc157dd184000131e80cc8885e418db00c7dec12),(4,0x281181081941,0x13471047684a608893747420006773d4c2d49e003f467e180ff360f587fb010304f96fa731503d8000805ec9e4da356),(4,0x912902881481,0x6db7020c5c00191fbc48d819685c20a4db6c591b204ee37a718aa5e80004d97e511b660c47780002f779a),(4,0x182082942922,0x46e88c936002e6fa11b0adc2668494360006fbfab032474124db6286d8a),(4,0x904882482282,0x118004297b1400232afaa906db011b1440002ccbee904f928321b4647c00f59a32),(4,0x84944924914,0x306e1605c5bd926c5323742285dd1b0443669afda51800687f7a9017d324062b68d0ab9a2),(4,0x884484284184,0x10da94364d863dbf0027de34736c0000fc7826f01cc25a39828dcc002a97d02ca19c0515983336c1ab9d8000577a1a),(4,0x407207107007,0xc87a9800887473605043db230d8ac1db2b9e243b5d180006e3f4580a5b7000a2b6098800b72e408c25a39ca),(4,0x217117017707,0x1b6c6a7307c20230c180082d6f6e8db6c9b00e9e6a0e6d80493a83a6c05be8e41440012c7b26),(4,0x127027717417,0x181b1b0280db747b36c2b7f9b0cd80e04f709b7e64c190fd3604641721afb280a),(4,0x47727427227,0x8c00398be2400d5bdb3140db15b0b415d4113030b9e7d5349ca321bb4de1b675ac65e74e),(4,0x747447247147,0x84d66f3e4dbb48417c7b78231b98b36c48ce5b106c0c77ef9362cd7f7423227398a),(4,0x477277177077,0x36bfc94d088acd8412d086a5800d85a091b6085880d018ce3cc8a001091a5a512a1051d1d61391800c835026),(1,0x777,0x14006d3ec1302ddb71eae)]),(2802824,[(4,0x400200100000,0x40bdcd1188669b4cd7dfa32c0cd6f8001591e6980285f0001443472801957b04c8c40c0089fe986c0060f37a2),(4,0x210110010500,0x509056ee6c5027772c014c60496004ee269abc06655b4e4db001a87b640663d09f36c002120f833a13081fa),(4,0x120020510410,0x26db0001025f6cd01fd48ca0b4cf5fb803435c200686dc30e21ac0a4d81973fe9e9b6dc46dd2),(4,0x40520420220,0x1b6000f1bc5d0535a7db966999b025e43a2a3fbe60ccd7d2cd8233dd1926cfc4ef473146f700326ba72),(4,0x540440240140,0x236c0c0299db9014dc1903dba018783f6c007504f8a705cd8ba2081ae4fb6cdcc34b8d3c818bdf0002e8d866),(4,0x450250150050,0x1ceb506dd46d8be2bc6c00002b2f12007f82be89b00115bd8900ae27474d807c9b08db6183f6ca046),(4,0x201101001550,0x141b2dd88e0001d5f423211826db649f03004ad60001b376388db18a51ec365300e3e6ff1300074afa6),(4,0x111011501401,0xd8805d31e7a4991acf9001200015773b04ffe02b992fd5e6c1d70b4c100320f8000c83c58b69d1b22863470c390d6),(4,0x21511411211,0x236065a67200506d8b300657dec9d20c000d87e4c4a0a06c13070ed864cdb594a3da83a),(4,0x521421221121,0x1b0015f6fc1a32db5ea0cde47ad00371fbe4c01447ba661b15b907b72b4549803f76dfab661eada02),(4,0x441241141041,0x10153360000539fd98020f7a1933404caeef080936d80052d3f4e663e5708299802eaf6cc80bb0e1022),(4,0x251151051541,0x1b6c03b77b4a58c17bef5cd80adbd7c0dba044c00a58c0002f3ff5b04b07fbe66d802c56000449b0250602eb47456),(4,0x102002551451,0xc8006eddbe4c4d778177105fa66d800ae0bc883009300083b744a46dbe28300025df9b118006692f3241a2),(4,0x12502402202,0xd8bc8000bf43dcca032c0023d660cde08180c23d9980f75f0000b33404481cdef761a50602676cfb4d80194bfb94190de),(4,0x512412212112,0xd800fc29fc99b9b7c9003a8bf43a4eef007303f402ac0c01180f9a40ae78c00040fd046c0abda32),(4,0x422222122022,0x36d9c9709fd056d800fd7da26c67d33000456733401187d9b4288ff4b50d7c86e91583da6db78e),(4,0x242142042522,0x882e4a0f0079b54db8304029b0008cbf6450ed3030f8f8000369fb100160af8a),(4,0x152052542442,0x2011414f82020a6460048fffe56e17804ecdd823cb643d41a181026c00157720e981e5300106742087404f524e846),(4,0x4552452252,0xc15dfb70e992460026d3d1405f268c130080fc00f58dea6c2699c004c0b414caf3380084fbcd416bcf1d0ce),(4,0x504404204104,0x6f1edf88c1c48c76815a6d98e7ef0018095eaa606a667da060cdd9ac3682cdb00943a7a46d92),(4,0x414214114014,0x6c0125f0001f8d38d9183360037187e9b09ebaf5402623953a6c0209e1063280ae78c002d07ac0a6c13015c7ba),(4,0x224124024514,0x23010db00f6e1df290bc9321ca4d4c0420e0001df5fce61b648000c1bf70a30db8a07a0020dfe17e),(4,0x144044524424,0x286db0720db04c06cf78f179b6d994a6c370801af67de0d300621dee4d80182ef9a),(4,0x54544444244,0xdb6c4d28a8cae8c558c0efe0005356a126d926006aaf6098048ae0007feec059b6c53008f9a52),(4,0x554454254154,0x3bce6c6c01163ed82471aaaaa5d02956b46f53604b1b0819203095800207d80680004d5e8237ee),(4,0x405205105005,0x321523ddd2b60073eda086802e46bf4d88d1b468c436db50c0db7cc900074fa3223001b9ff66),(4,0x215115015505,0x40bf89800e22b916c138bf6acd87f620da0310c1072f800061fe4e906db9236000d21ee984e5de72f302717466),(4,0x125025515415,0x8014695fc2db268e3ef61cc5028686c00a423edd6d803dbab463652d06e769334dbf1fe),(4,0x45525425225,0x6ca6f2bc812db200421204306f68256707606e213960675bdf39805aa9b40c21aecc2f61c2),(4,0x545445245145,0xdb010218003556a087961bf600063da8394cb030c0347f45b340c02490791200542c0126b98320003ca7f91a699ae0005b53f1e),(4,0x455255155055,0x80f1b00173e888c31681008a0d8261aa7cc560c42d801639cdc25002ce63ed1a3242),(1,0x555,0x6d83a48ee0361815567ba5e)]),(2918024,[(4,0x930920910900,0x9d1b0391da1a200cbb6a0e98129f6c1246c0104f0001b7e92608c3a326d221b346e800593fe2),(4,0x380280180080,0x280215fa3183727604e41118f744c009f77f34f1c70390c8c67fbdb466d827b8bbf726ae),(4,0x921911901880,0xac066918d2d85403005b8686e6c01558ffaa6d8b30ae6643b1de70003401f64c049f6103648daa),(4,0x281181081931,0x14078be8c9c8ed30dbb30c0757d6f545036c867fb60016c61e0a860ac8da06cb6d8a),(4,0x912902881381,0x11b00344bf8340d8a1800439f36af36dd08c2bd460c20e66c9f92c005a3e8685f816fe8da32800be5e8530cfb8022f6c12),(4,0x182082932922,0x23fa560081d72c0330d7ffddb234ab2c7412dac019b48c6a08982b2a70003707e8609c8f000582fd108485ac06c5a32),(4,0x903882382282,0x237850601e0fe6024d8000dc7fc82617b64fa6e1c2aa8c209620a0c0002d5ff1b09a21f41a),(4,0x83933923913,0x507e704d74dd255c0db34099e6fa0d4c0034e9da03660cf008b1c8628600c17394126c55af42c2066),(4,0x883383283183,0xc48edd835b2fcd92625d60f39db6db6a8905c03c4f7e46c020dd844104ba3d600131f4316da00eff0d826),(4,0x307207107007,0x917460013cff911808a77b729b600f917db55b6c43629ba192400009ecf20c02176c53a8699ac9cdb02000b33dba),(4,0x217117017707,0x90600fdf6c198067df001b59f296c0c0cc725c840cce7daa6c803c3db50b0ea39b84c113ec02743c04bda42),(4,0x127027717317,0x9ec0559ebde60b7be7ac981f23c1e66446602fa5d1a65060001bef9a48bcdbe22350f53e4306),(4,0x37727327227,0x3701b92ef73609fbe8019807fbdd9b60995fba7210c015fed40d6ca8298760136d8f2492f080960fb7db06),(4,0x737337237137,0x4d91a41f0001b36c19bda922ddd219b026b6001fde8036c9a87ad0988125038005d0b4358039107e1306014d86c6db2),(4,0x377277177077,0x8c038e0fc11df9800758fa26db0000d77c8c00542d013600e4a79a3abb40001bc7f2b06000424fb9088f2e886),(1,0x777,0x2c0061e8e81100137b8001bff9036)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g10ok : ∀ e ∈ c10g10, c10valid e = true := c10good c10g10
abbrev c10g11 : List ExplicitEntry := [(2688648,[(4,0x930920910900,0xc7e46008374a37012caad42d118190d9adb170f6ba80007acf60401a058004a5f32736c0a2f7800237cf4286da2),(4,0x380280180080,0x6d41c3ec28db000094feacd8035453f128182c5600320d15361d2c6a006c02aff4048ef983536d8a),(4,0x921911901880,0x11157065caabdc80a706081c77b65b76e6c02376000b33a24c38d5d0ea6c8d8012e7fe6),(4,0x281181081931,0x3726800307def59803976a1ad400204f666d0573e0011e7ba02a61b64a039eff6dd1c4f3e4d80037df56),(4,0x912902881381,0x1b6cb214990d1a6075ab583d362106cd013208096fd046c1833bb408e46d8000709fa621d7d08e),(4,0x182082932922,0x6f0400814f7e1a2830236d82176f43336c03bf40f54810b9b0004a4d40815dfb0002e3782),(4,0x903882382282,0x10dae64cc1b64f36f9906e5117f9f2d0a60a361929b76606031e96c62),(4,0x83933923913,0x1b01492e680cc807a4b8009172801140c10ad65002856dcd9b30195c7471b038d7a12613fdbede84023f861012),(4,0x883383283183,0x28152374603002ce9a82b368514b001d09fa1ea00aa9eda210d8bb6c001f47d9c4301218b281c984237fa0a),(4,0x307207107007,0x9b0114c5ec4980c6ddce6db636c00a94ff76400c8de6005007c5fcf060fc743c583583f3a6),(4,0x217117017707,0x30c0664dd042b07300a4c7d6bfa19604cc5f6dc00b50e1062280d800f7e3e12159f30014739c05307c8ba42),(4,0x127027717317,0x286c12c35edb088b325a5223a3600098fec98f720dcb6976f663d069b6c004f29f327eda060071cff2),(4,0x37727327227,0x1b0002d3be66bfe8d1b770c7af00501be461b5d46e5342525721000052feaa6d4d3f8100b496),(4,0x737337237137,0x218a0c3f600600cffc80923379b3140076969cc436de8830091b746c029bf42a),(4,0x377277177077,0xa000a007456606fd39441b37449813ffbb4804877307300001067e2a000dbffa0b200a61e4366),(1,0x777,0x373009ed6752c1b577907a)]),(2786952,[(4,0x300200100000,0x26c10c264c0027d761d305463f6ea7c9b6df30d1ff002dc5cc04e6d800e767e6236000191f92),(4,0x210110010500,0x6c0a1059811b007029f9735f79b6e7b4aef06b8de50001547b02303637b60d3011fbcf8e38aaef6d022),(4,0x120020510310,0x321024b06d0107fbc500a4be98c04c8bdc00271fba6db8200488f3b4c34439b39836dc2),(4,0x30520320220,0x36c9605cdc2085b0271ff01b000cda3e9c61f2492d8749b005c75ea9884d86ee),(4,0x530330230130,0x118a8d90127acfa311092a002d3d4012409da97a0c40489ec0009c39839b6c030212),(4,0x350250150050,0x6db2220b5ec7860df23f23006d3a5118012ab00020a6c1a18be436063f5ee8c530ebae279b024f3c001813a0a),(4,0x201101001550,0x4df9b6dca200038d7bac8972d19a61813ec1230002a93cd31aa735769c2),(4,0x111011501301,0x1b0044584004640121c2746b103072f00055afa0f10200dc00d18f47a401523bef8d801126a0c8fe9c009b1dea6dea),(4,0x21511311211,0x6c009813f9500441e8050bdd6005a7a22d877e779b250c9d829abdb3e9b2280301c2),(4,0x521321221121,0x8efb0051ab46623c9c0008f3f04db001cb3d4807a8688c5bde02c8b000281e2761b80e733680cc289b002f8746a7826497a22),(4,0x331231131031,0x1e3e13b44183074fe43647400ca024c92f9e8f96293fa199b000655e08103224addf413502af257a5a),(4,0x251151051531,0x6e06e43694a70e6d53044430008bb3092125cc660600c2580008dba59365f6f3f473e6db64d02be78028f69042),(4,0x102002551351,0x101bcba150da9f99a60080ff6dda46df8029c75024de350dba21a601421b66c6648c86ce),(4,0x12502302202,0x36003ecfb5763b5be834dbf31250d80003599f09b6d82000317f3621b720cf3009ff219a),(4,0x512312212112,0xa1819a23afc4b93cc00bb708053252ec01b03d43043fd003ebe83d9ad97ecc2d05ec52df003bccc1e26a03a23da1a6daa),(4,0x322222122022,0x8d8145dfb0cb6464c925ac00185ec3900c53f78837be878caedb500001e2f9adb6bc7c2f3f4db36),(4,0x232132032522,0x858b462402f1c37c39b0031df4301b6bed19a6d1ca0062706a009c1b236000ab2f76),(4,0x152052532332,0x3681b163a0a46dbc4a7f81d3f4362db019a3c001349d169b346bba1d26ab68c94c01591a2220036c4744a),(4,0x3552352252,0x6c00a46f64ec095fc00362e868fef816b49b0c6daa9b7ed1b001d7979223d361fbbe000a63fd2),(4,0x503303203103,0x63e779404cc0457def1f3601c50cfd06180267d82421b04836114a3b615f50d820b50c0e7aa27ca),(4,0x313213113013,0x260270fdb0a006287000c0dea1ccc6401c00ae37458366c0288da005301191bb00b1b29c00db7a8222836d80c376),(4,0x223123023513,0x11806c9f46321a403c5f6de1b0001843f68655c013363e0cc064d800b57a0d9ecca61e0010afa60726c00cbcfd2),(4,0x133033523323,0x30c8a1a802d808137094e84819b9a1b025111f929b6c520d853a8de844400329d18401b020fba),(4,0x53533333233,0x8db60c800fd78001597ee89173005275ebd020041bdef1e6db376db166c001c13d44601c79fa32),(4,0x553353253153,0x130300096bf86c0120b5014db093458e8459e41e004acd192135a3b07eb21f260982bd9987f9e8f5e),(4,0x305205105005,0x6c00102be086b0cfee94c888eb803b96e8950c3136334f5d84720c1918768b00132da862),(4,0x215115015505,0x436d8c2b070026b6505a21b6d1b0db6c9cd4be6b9818d88a3dff20493b30514e745a),(4,0x125025515315,0x980399ba21b001187f92002c27a00c9ad4c00aa4da2a6db1ea22ad2c37be0025df4622c0dd900f4dc81a),(4,0x35525325225,0x10443b6274e286db26cc03daeb1a43b122ada0b9b646c083238f64401e756f74a8360261b2fa2),(4,0x535335235135,0x30e6c30011cae883600518f689b0052dee806b6c01b18d3d283681ab68c9140002861ec04014275a802),(4,0x355255155055,0x1370cd03c717bae0041abe460222bedd2836dbd4437aa6db168336),(1,0x555,0xc0005827b448430ccd79a42)]),(2889352,[(4,0x930920910900,0x30db624a9f40029a3f349665a788c004025ee9a0db232f43600953ec1a6d873e0f4036dda),(4,0x380280180080,0x1b6dc7356c007e1a726c304e3de10d3390689b6db62b119be008f55f24c021cf00024d68240001b6782),(4,0x921911901880,0x811a03b02368c62b37fa15886002630f826c9a1597d02c9b20ee720001667d29b601447cbdd65036),(4,0x281181081931,0x300122f8900032df46d06d98d34e0110798159b6db0ef39b46a027d7fa0411b27e),(4,0x912902881381,0x8c15b02e48080c004d5ed9ac47f3c00567f576c0028c79bf26dc910181bfc743248c0958b41140d90163f442),(4,0x182082932922,0x4017d2dc094312c138416b606de360e3fc0011d3d10fc68d9141b64e4c00275fc286d92),(4,0x903882382282,0x183cc023be826ca0cd9d0f80fdc98000c8fa18aa3e81c350db68a800dc9eda26c0025c7a2d150586000b6fa802),(4,0x83933923913,0x50001f47ddb601657bd5b404e7734e440069e3daa6387073b307c073671029166002e9ed003fbc80028a278a),(4,0x883383283183,0x36d9844c01187cf9b9903001892fc190cfeea1d1d8fe9d1be2622db234179b6c75befecc09b6db86),(4,0x307207107007,0x1b0a6474943a6b9f749862e7003fffa1b0221f64e340c01337dca801aead05306a1ea0060169ec12),(4,0x217117017707,0x320ba4ccf8408a86ed086c4600798e40d37b6c1e339055b604f4cff6091b2c715578c713a800566bdae),(4,0x127027717317,0x58d3c00245f64d8b8c7fd0582d6f6c590db150a3e9a8b036846370b5b0093000a105e46dbc6),(4,0x37727327227,0xd28c876b095347a8bc5746246002caa7ca6020d4ea0081457805e097da401802bc823322a),(4,0x737337237137,0x1300e702f4360069e3e9480feb6b03040066ffa1d0c0071bbf6e6db62e6c002c27d8d8013649eee),(4,0x377277177077,0x18359be000109fb2c1b00048bfe9850bfb936daa350d192044a58d002886c121b6c2dd5b3dee),(1,0x777,0xdb6fcc475368daa)]),(2659976,[(4,0x930920910900,0x6c00aa4fe646ac60cc81d6001c21e92a45bfac20968088b90a46a3c0137f47ea6470900d43b0f6),(4,0x380280180080,0x4073eec002383b169bf7360070e5f228d9d0e991ac3480564ed0110c0b1081f12c0daa),(4,0x921911901880,0x8306d81b5168e7d1e84370cda27c43d7b026685600ed1b418c46c56c000ccd7c2),(4,0x281181081931,0x10003cc7b9bd80ea87ba2588d0d972cdd05981b172105836dd840029bfe4b0d5be00222f206ae),(4,0x912902881381,0x6c00861fe420003e6f8446e0d81d69800491d0d20045b7d8b986c113ff8041bb04844fc0011c1f76),(4,0x182082932922,0x26c04086a902b9b9e08dbe4219a9238118f35560d80013af91b6dba),(4,0x903882382282,0x46c001f0dfd1b40cf935f0001b7ea00e6e58ba17c86298428f336dfb11b786daa),(4,0x83933923913,0xdb7621b017bbfd8948c1adeee79324db0012063f5362980220e00030fd41821b06),(4,0x883383283183,0x608ab40005edfd16c00963b0145cfa830001da3e8db25ae4c00134dd39984c538096d73a87a30600ad61f22310eadfa42),(4,0x307207107007,0x26003be6000113f8020600793978be6d800710cf410031d42fd54006c17beec86de26db1606c11d816),(4,0x217117017707,0xc77cfa812c059584029b000842f136db24c3c1b2f000047fe8d186b8efa1588d808b1d1b96),(4,0x127027717317,0xa015bb4c0162cbf13306a16c53a00db668850f88013af902a),(4,0x37727327227,0xa1bd36a01361abd9c0006f3d8c14041b770d15273cc02c17a4146c8493600339ff412cec0140f4326),(4,0x737337237137,0xc08945ec583dc74866d81f56cb85d007ffb0809882093721d061996140226dbf36db39b35df85e),(4,0x377277177077,0x51a32698002e8e8b4e73f00941e9e8893800fdbdba080c3053a3603dc1a3a2cb700705bd405605a3c00649a12),(1,0x777,0x9000216c20c36004697ea)]),(2987656,[(4,0x930920910900,0x120db4842c1406ef3d3902736029faefd31361c015c5a0a9b0110583e850029b67d8a60c5fdb6e8c0a1abedb2),(4,0x380280180080,0x2830005efdf443042c00511d0e8e71840d911c1f88de2791801caf2818c086730006adf4266d9cebef4330dba6),(4,0x921911901880,0xd3611b162323098a60049cea00a8789520b40368071ec6100a616abd8001fd34e3600c83a0a),(4,0x281181081931,0x8c00983f80ecaf6000306fe121876401549b1b603fcdb06ecee94ec254f005730f44d81d5745ac08c5da0a),(4,0x912902881381,0x30573e8606c633eae8762416021fe6c0c179fb6cd118021c57f820013eb43793e4640001f3fb2868d2ce001c6b5086),(4,0x182082932922,0x1b02bbffcc032360318cb4a506903502518787dba32a18057e700012b344301187a09080057b5e06c9ebf743a),(4,0x903882382282,0x402637720c6dc238d740a015d7800554ec21889f21ba5b004ac4f44d8086f63d4db62781b0e1052),(4,0x83933923913,0x1b6db6f0d80318f3f1726c8ca16d200bea9800303b48208dbf9e34d03a010350113c3a00036cf86),(4,0x883383283183,0x18273b506ed400518c000a07a396d8001b03fc60027e46808803e0980036ada212000201dea98126170000b2b470a21a02),(4,0x307207107007,0x9b624648010a49cd48c013b5fe260a3b600391b46880903472cdb6df1b628c1a6b022),(4,0x217117017707,0x1b13afeeb4131c6ef000bcf5034306cd43729b7a3fac1b649b00c0ef0000653e037af200051257ba),(4,0x127027717317,0x4800009c5f74c0090b3da2a1b32000113fdb36d43843c000294e3731079e7ae4d8004407d8c32c98004c1d832),(4,0x37727327227,0x36c0d4236826dbf5d036003d0fb30c5f40016bbf130524d857221e01b2863403b9b024a869033ec129f001d3eb052),(4,0x737337237137,0x9b00193bc17b12ee8db08f36db25b1ab0cb9066700f825d28411d091ea8f0043d3445b6dda),(4,0x377277177077,0xd806449c2474e28180567bc820d8054bf62cc0317cc0db6dba2001381a61005a7a812),(1,0x777,0x460000343f92db000402ff6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g11ok : ∀ e ∈ c10g11, c10valid e = true := c10good c10g11
abbrev c10g12 : List ExplicitEntry := [(2528904,[(4,0x300200100000,0xb2dcdea46c07a66f4816980fa7dc841ba3971d86c36aa7558055780025ed894dc139b2db43283460e8687a832),(4,0x210110010500,0x1889930020cec13d021b964db7360252517aa400c40ede86043af60d10c08dde0000e13e56da2),(4,0x120020510310,0xa807cafe2230050b984be46d936c2c0f9cef183013e7da012b5940d8a500024afb768db96),(4,0x30520320220,0x1036156f6f90b000e4778df36b0198933999b6db000398bec9b42b00455940ce6e376b76f730d55cc5e),(4,0x530330230130,0x30000315bdce4e235b82bcc3a4c5edcdb0013ac3d550120cd60d08600425a84a506d89801a8f210e),(4,0x350250150050,0x36000b57c44364960dab1000185fd210c0013578a601cb3000b99a039814dfc00204321d0fc68001337a2),(4,0x201101001550,0x3976015e7a3cdb0003a8fc420252dfec8db6c908602497fff183e9798a1127a02e9c6fa81980f4f90000a0f7fa),(4,0x111011501301,0x18a5d7506a46dc26c29896000a67ce4db6004853e91e17281e2c3aace002121d42d48300173ec2adb96),(4,0x21511311211,0x4afd05cd200984607504211d26db336cbd4c3b0d5936c480a383d82),(4,0x521321221121,0x6c2b1ff3110017ce9e9b50056b834570fef98ba6c001da3fcda725adc2136dccb5d0d866),(4,0x331231131031,0x4dbf36d13629297d046d8072e2fbb6c2ea8f8000a2bc12006e4d01236b793d1932011b37000923a6a),(4,0x251151051531,0x1a0600b08df06db066c009797d960c1bf50c53c15cb1eb4db5711832643d088042834f6),(4,0x102002551351,0x606e7f89c86461411a43421b0543001b36102a6db0e91afed02284f4003b6e894594e874e606dea),(4,0x12502302202,0x3601e630006b4e408da804401cd3c00196b9da042d390c19b6e1b6007807ba1068018572c0150b0001503476),(4,0x512312212112,0x1b0293783c8d804f0e00053fd3110db0028a1de2db606b39fa82a180001107f63683c989daf3027c8e0006d3f791800617eee),(4,0x322222122022,0xd0c5b8008d362d0596e66f9b6c6d933001386c518ed0b91e618eb23d189406fb4c006aa399e),(4,0x232132032522,0x1b068737202d0c2309800949b41aa08293cecc3cece87db0d25f3369f8f3608436c6105bba12),(4,0x152052532332,0x182843a34c5141f4124c6794bed886db40b87a1a39b012207a0120026cd79b2c0f0e6ca052001b20fbe6),(4,0x3552352252,0x160205db5f686f0585bf4e4c1c16f00046174e360124e00103e88c800f43ee0d74e5c00056cf9488b9b0000e97c4db401a371ec42),(4,0x503303203103,0x2605198f60b6020d7bd8b9b6ca0cae30020de66cdb6051a43a84a81545190d9900b618005abf3581cb2fba6),(4,0x313213113013,0x1b01949bde691b14db95b0052abfc9b50326b7a3736004b3be98801d6980014cf993b60192bd8a),(4,0x223123023513,0x1b680238c1a82197b67703640a7fe00124f8149f81319cd83cdb4bc19795b6c0e87ff41b989dc5d19986dba),(4,0x133033523323,0x4002a2fb66001625ec9ca00214b4d23648c36aec0359f9034c31087aef4297ef20f961a7466),(4,0x53533333233,0x18216d00c31c78026add0d1c8c21265a32203f5f6c000268feb94ad9425d4086e6db77e),(4,0x553353253153,0x400b928be661a4d90e93040091b44db726dba4c41a5302cea180146bb40ae),(4,0x305205105005,0x264366dd2218002483c52080c8848e9c8ae0d00005e7f908011387281926da18cb03a0a),(4,0x215115015505,0xd028387852fedb84cf8058017fce069b6dd210d836c0c453f649b040df800534fadb6c9fa3700079e34d7e),(4,0x125025515315,0xdb60d816837000abc7ab9b04178f726dfad86d99b0e41f3e0122ea802880dabf3b3622b36003c11a81a),(4,0x35525325225,0x3601f516a08300f9000143fd53642398c77b06ccdb96230236000185ff391608200859a83a),(4,0x535335235135,0x4ecc034bf680930000f77d0436f94c001a3fc5b12c9c00cd5e814d4328c018bfd8a),(4,0x355255155055,0xdfb464626e3780027b6f478738cc1b6a201b4c6001871a122001aabf010206452ac68c8c00950e002051d0c6406),(1,0x555,0x182824a3edbadb56)]),(2631304,[(4,0x930920910900,0x119e044c000927583ce145d8f4026d8901981101d011800320f62b2011bb06a1ab1b11c0092bf402c3358f46a),(4,0x380280180080,0xa0d908600169f82866d700294e8310274f68ecd800c5be6ed8014dfa253612e52e60db020a87d8a),(4,0x921911901880,0x1400d933edcc36001a03edcdb007f7e0001b17d3602d00d834db336cd0860191f3a0da1b0083fc87a),(4,0x281181081931,0x60b9f30008efcd4c64afd01366fa25800328da2b27a9800d3de84375b17bf610021b3b83ae0d817b96f42a),(4,0x912902881381,0x4105180140ea106db260e86f7db1b401a564d3930a328d285eb5c0081ed2024460e2130f429b70de4bba1bb7e),(4,0x182082932922,0xa0005ae3d5d800fc7bc7261d714439598fd90000858f0724001277bd580b3bf40a6c20033300ec11605a8c0037eee0e6),(4,0x903882382282,0x60e1b5ee56c68bc51b089b18df56901ac01973a21240ad38ea0ecc14faf62d10c12bd4db026d412),(4,0x83933923913,0x800d3ee418c1cfce001d35a2a4c898048f7ac04db03055b16c01e9bf64f98c5160161ce17b07fbc00557f92),(4,0x883383283183,0x50607fb58001337a01b00d31e1f29b7e6db6c846a5ba0a9b72a836dfa232e80000f77e4985f9cfa0a),(4,0x307207107007,0x340632a7d168953801eac9e08820001073e26c081f68cf2300305bf6f60bd36100a88fbb50828001067a2),(4,0x217117017707,0x263d1aa86db069823a3000d5be81c11b00403e106a60241e84230760005815e2f2830013def98773cdd2),(4,0x127027717317,0x36dd1a0daa6c83e539b194f9398a4a89d00009a2f06300147bc8113a0cb94c00d483b0660156bd862),(4,0x37727327227,0x1615cd82836e0e6488d808d130eb8e6d9ac15c01eff4163ac736c001d31f7adb01b64f40a),(4,0x737337237137,0x3d930f90d8ba823821a3344b7e8013d8fb6ad0006d73e54d80b465e82b46f360db5f6c000581f836c1c80f1a22),(4,0x377277177077,0x8dc059f4932334c0269fec51f364000680f27e6012ef0003e7e414f6ee0fdccf3b070ebe1061b9022b00d806),(1,0x777,0x6040ffba38622364316)]),(2958984,[(4,0x930920910900,0x1210786ee00044dd802009f7ec93002583e4c28e6c000119bfa9374a11b244002dcbf0c076deaf16),(4,0x380280180080,0x11a68d0d60a9b614cd4f210180016afd1301a0f20464b4980122e9e886db08056f90fba),(4,0x921911901880,0x4803796c298b0fb800db2e42d3602af1ecdd85e4db9aa23003e77e6b6003ecfb2601a8e8d54306d9eda2),(4,0x281181081931,0x36c21be55c295e79212cd84cc5fb0746c0ecd3081d1592e618d5f858006b9b41acc5d3b00579b4730db01b3d979022),(4,0x912902881381,0x36c0032efbf620000db5f84c36db764184025872bd435cc9687415b264947a1b3039bf62db600f5aa73be),(4,0x182082932922,0xdb6db2340000419f0520c05a3f0003bffe230003404f644607fcfa0a99e3c02861e88c9020261661b0cb19d1d0000b6cfb2),(4,0x903882382282,0x26c4b119a86887ec86cd9835e746dd6c04d409f745e7a001e6efb36c00617f09400b713a85981d71a83a),(4,0x83933923913,0x1726c006fba1a80362f8000fa3fe9b6001e967a0800270d42d6db6a6c0bb7c87b36002c8bde1b41f9597a2a),(4,0x883383283183,0x217730000821f0b6162b09a426db97b0601775f4526dbb30a497000443a84350c01c978d90023dfdfa),(4,0x307207107007,0x60c05999ffe40080460001c4f5bcc1fb53f6088600013afa3183008f2df8418b3e824c6a69e000f31ee100d3de0001f0fd2),(4,0x217117017707,0x460bb9d80021e3410c1800951fc94db7a8121e6001169a4b11b14e00fd0246c007b37ec8b1be01aeea048fc399a),(4,0x127027717317,0x1b00227da045b20653a036d94d40942824db38b64ec418103ec6b9b705d7c1e8028023b8d876),(4,0x37727327227,0x36c00263ff4a129e8a4901224a7409a09562fb410941b6f0a00716980011d32811b1aadb10941ba),(4,0x737337237137,0x50d98f9302e7c2062a6001067ecdb021f633c5e62ad8e50084001cb1fb466c01f20ea6db26),(4,0x377277177077,0x2228e86d01b60fdf6001577413a6016c7f45980edbc0006f2f06335f8023d762c096f6c639b283a17b400fb0233721a2),(1,0x777,0x9803abbdb1418047bcfd2)]),(2729608,[(4,0x930920910900,0x260542f66d848334952004b1ce5e8052fe0049d03dd236df920000e8dff4d800a8c7e0886da2),(4,0x380280180080,0xdb001503789a824db6d8db00271ec0be6c80c1577a52610b61bb4610e68564355b000a58f68e),(4,0x921911901880,0x2368d755e6e6db14c86d536c57c805a1b17186c4c86d341ac19ca0d36007f49f66),(4,0x281181081931,0x50db6421b000364fe8cd8035f70000b33b0f36d800d73ffe407f8a106db64e15e010432199b2812),(4,0x912902881381,0x7dbedb2301a78d42111b0d11f722e958227fb6dd9b00060de49b266e18ea7d789c8bba19a),(4,0x182082932922,0x60b4fdb0000fb3ea208835cc18a133680100b3f66628018ca720001d63eda000a93ed1118000d8bfa64276e00188e1052),(4,0x903882382282,0x400cdae8236dcad20d9220001c20f066061f1ec8d92d8a4d0d9b074389841221a186002),(4,0x83933923913,0x143001583e9c0ec3801e2f42336c4c0088750648f1dd10c284f003f0bd14a1c1005f3a822),(4,0x883383283183,0x1b6d9a4027e741507e4738301747206904247b00043fee6d877064d43136d09ca),(4,0x307207107007,0x6058e60014568450035c4d198a088483399a601f87b0383495b0003c5ec7a6db000076de064a5f60015b35016),(4,0x217117017707,0x400a931ed0d8096277fa98165bc00080ff1b0131af60e4600dfb081061b66c8046276c126d9a),(4,0x127027717317,0x6c177475ce930003f14f34db25f3ac0004fda29190593c9ce8261000020df320299f364c8b099833303fd3a7a),(4,0x37727327227,0xc35279c100bd8fd80322bee606007cdd4e6d80102f788800577d02c464e01eb9f1b62e),(4,0x737337237137,0x3737306db66943f0864189b6c017eea1ea0124e82b0565eda88286a),(4,0x377277177077,0x323aae002c7b6804db4442088d90fd70122e580246f132770f3111f2),(1,0x777,0x11b02ceccfd058f6103a6)]),(3057288,[(4,0x300200100000,0x1801bdf3636c0254bd008878d20330d2d7480536d80893a779b282ba840567d0608202),(4,0x210110010500,0x6c1052a686f90c07a012fca62db8de0003637b20889ac00079fb06f181df039ee0db72cdb7aa0004247e2),(4,0x120020510310,0x236dfb9097dcceb736d81d794760c6c07357edda4021fe86d81b001c2bf090011a9f1728003afb000214f21ae),(4,0x30520320220,0x460388bfa8404f8b30d736811714cd836c98cd80c25682a05d78c0004fda22a03035da01483011df69032),(4,0x530330230130,0xc563fc600427c5ce5e6db1805c4ec3d1bcb46d4d801484fc1050202cec3a0a61817721ea),(4,0x350250150050,0x30289ba28a0dc133902d8f4c8a35d0c0c02edf900a6d800a81be5a629002a997e86c007d27c2),(4,0x201101001550,0x600b1bed8506dd2383544038b7a853fca1846ed4f463cc000a49e0c6c2e45b5070b6294022b780007f7f36),(4,0x111011501301,0x1b64d8bbf8d64220e60f2162cc0000266f63125dd86f92803bffac026db74b020ae174c868b03fbd0dda),(4,0x21511311211,0x4165743726d9a210763a12a00dcec004fda3a2818001faf525818ba1800bcba0b4032cec5b436de2),(4,0x521321221121,0x86df1c05c9e00b27414db6c1b166de27cc4230f6edb07a374b4db008afc0008139044de2),(4,0x331231131031,0xc1337460001e87fd40abd90c9301567a59c1c971d41d366f6a688614d93280936c04a6330d511e2),(4,0x251151051531,0x36dbc36db37f308461d184d8ccfb3d1a9801f8f7632e602cfd2988c02e4fb6a6db3532f3e1022),(4,0x102002551351,0x1b6002b3af07e50729837df002771bec6cbf33ec126c3ea180125ae84601823b024db6c9e4cb026ed02a),(4,0x12502302202,0x28021fbe000635fd98a5e39836090242aee00500438f68ca000420f68400c88749661ad7e002f4dee14dbc7e),(4,0x512312212112,0xd80059fec130005a4fc3cc35ccc1a0db2d0003b47aa60782cfb25b6d192026c05e57ba6),(4,0x322222122022,0x64969a300503ec00c8f48759049b9f003844b9dc4301207e3c19b00f65c00100fa5260011dfcd3680fa876e0a60530da096),(4,0x232132032522,0x617c87fb51860032df68e6c08b1d6984f93240a23000230fa26c018d7d8126c0769fedba),(4,0x152052532332,0xd81b8fc00e688f65368f98050eb000140f431b6001493d1233811799b5dcae00124e8493dfc002beefd36c06648e806),(4,0x3552352252,0x128023007ed8003edd0536c0dfbbf437d80364da3b36e03242dd3863e980164f900a233806cf5a20f13e8db2),(4,0x503303203103,0x1e9212e0016fe60e986f5d061ff325886dd1418009ecfc1e2b9d38002f7da13210c618342cb456),(4,0x313213113013,0x50b80983468e40f348c009f5f5068905402c00a06bb0010600002aa7ab302a2d6102a8601c9f42a5061125f6c236dca),(4,0x223123023513,0xdb6dd60a5fdb64d81183c872c00b03a0d10c134ab00044e6506086dca6d9385c16880a801eb7df2),(4,0x133033523323,0x6027fd4293000179fa26c013afb33602d1dec3a236cee1d002ed033616b5802a16000297ec10c223027b06),(4,0x53533333233,0x36dbb0f00c80000acbc59b01229a48800c497504698085c70000b4f484ff0f004b068e93626da30b4d08da32),(4,0x553353253153,0x980001d09ec34bbb0c59b01033bb0111b669edb651e63fb8db0ab213f0c0f6a1b72b0032638000c5f90e6),(4,0x305205105005,0x201bef356281b64c46368a2c2dc3031236ca63a0007a9ff79823a39b1480753ba1a),(4,0x215115015505,0xc58268ccd8074b1fc136618903d9761930bc3d7b6461b000419efd8d2bcc19b62e),(4,0x125025515315,0x36c2686dec51b6c92ba580695d404c368c103ea7415a0db36d9017a101f03d36d1b6d9a),(4,0x35525325225,0xc0b02a9ed53600110fe2140d89b989e6797a03236d8221b144001657b6e6c000709fee),(4,0x535335235135,0x4665807c500485062237846dd26da1b6001064fa282d3ff0029af5e8b03b1350d6),(4,0x355255155055,0x1b7ca17ec0096a8d8f662597fc000204f0722047aedba1936dcc0cf3478c60c0356f6c8cd002),(1,0x555,0xd81709a382abe602d2b57ba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g12ok : ∀ e ∈ c10g12, c10valid e = true := c10good c10g12
abbrev c10g13 : List ExplicitEntry := [(2930312,[(4,0x930920910900,0x84346d81803fbdfb103e8d9631778eb76c0164fd069b042dbcbe599f859cdc3295e052790c88c02cad8000a13a4a),(4,0x380280180080,0x3601c1c9f278401a84e6d8b36029087b050d202cdb6fc8db948d9ee58f000149ec4a6dfa),(4,0x921911901880,0x26e485dc007bf79a40011c3e8c4b77c84a4c0529bb40323e67000acb5062cdb6f8d861f87a2a),(4,0x281181081931,0x9b70db0139ac000611a6253d39b420a127b444206dc331b0ea18002cff973200e446fa7a41b092b3b5a5a),(4,0x912902881381,0x143002046fe19a00000a8beac503a36daac17f3e000db7a4ba6db36c6539ccf30224bed998075c6507a),(4,0x182082932922,0x30094f90e19c00031507d23001eb10bc8db7e9027400d100cff736c01fa9af166c81f2a25f90e36011a368ee),(4,0x903882382282,0x5fbc0054dfba2219af679046329e6c143a65d400c1fdf800e197aa461aa36b03c6c1c47e60e506e0d90c774779d80a),(4,0x83933923913,0x32b2ae8e90c26bce82a86a037758c68061b9bf5084db003f65e4a6dd9b1c45fa313005c27b66),(4,0x883383283183,0x183d1dc168e911b5202d6b61e33131ae43cd940d36db76b836bfcf300a),(4,0x307207107007,0x6161b6806db6335715e8164000abbc500487b90773600d717bc8a0073ef7089d746e598000247de4e),(4,0x217117017707,0x1414c63b40c141ba1260117f9054fef46c1303c6d8a236c02288f769437e6db080b46fa42),(4,0x127027717317,0x493c0116eaf89b0487f3066c0011a1ea38139bc4db6e6228580212347ee98023bfb6621a),(4,0x37727327227,0x34181451f8001058f278a21840db54c17ce8da1b6deb26022de9fe9b006188ff54df0807b867dba),(4,0x737337237137,0x40c71e0026cbd16b2a912f6c84316249d411087c40052ecf04460dcebe8c3085fd84a),(4,0x377277177077,0x59f90ec356e01f9617e115964000d0bf76506d930feb70004a3a201086002b2f04688e436f4401427b96),(1,0x777,0xc2c4bc0084338ca0db600e611f2e)]),(2700936,[(4,0x930920910900,0x600bfad500cc2e6de0010c1d049a01511dd438c126eb7b248039cdec536cd4d80c509a6186da2),(4,0x380280180080,0x40173f800176ff90019e741263a00743250c8e9dc004adba7269c3b6db94dafaf7dc8583f5e6d92),(4,0x921911901880,0xc32676502286544b321b366db66a6d51836da2d801a7741a506db3098fc015aad6036),(4,0x281181081931,0x360005bdf90c028f7b10cd8067f7728bdd034c9728310805ec36eb14684b8612e16c02605d5a316f3de8006e03dba),(4,0x912902881381,0x1f2605e7b0e0db60a6da2923d33da7a6422fe7e000918ec356c04a4fdb44d0178d1e41db00509e0005e0bc1e),(4,0x182082932922,0xe84c0287f411c83156f194028a0c00490dfc28000f175facdb6c0f6a73b14c70cbc003e9d19d1ebd69c3f5f016af80014e7a32),(4,0x903882382282,0xd4141d0e67193c101908026d5c7f52463d45b3074dbc400321a401f01a841b0024af9a),(4,0x83933923913,0x350f8c0e21800c579a22cce6dbd26db1460a0a64f3f8015cfb0f64d910c0255f5006),(4,0x883383283183,0x36e480ddd36093627a56ca042dcb20001f37ba62d31f4306401c2bee136dba231d192),(4,0x307207107007,0x11b223716ffa750762cae688a1f804c4d85759df4d802030399a6007a87d936db468dba),(4,0x217117017707,0x241864c4e8150007e30801a8044dc0098308082b978019134766d80e423ee940004cb79a65011733a0020107412),(4,0x127027717317,0x136edb6e136db84c00b4f46443601fe7d02b60275f6f9740db6f8470d1bb6),(4,0x37727327227,0x42fd099cc649bc8d010b3fb0001bc7a0bcf0263e709b64146db669810bfdc8802483992),(4,0x737337237137,0x6906c9081b007f969e8ca0c01ce6d835920c4c148c3caed1a43dbba0920574da1a86c000a6ffc2),(4,0x377277177077,0x25aa600d1a3a34db00079c7db30e70b2811a1d24db736d9964e3ac029bc0688b6809800c3479a),(1,0x777,0x6db706d306)]),(2799240,[(4,0x300200100000,0x47edb1aab7f2084c850673e400427a140c00d6d3fda00d4367fdcdb07f7e626033c0f62e),(4,0x210110010500,0x360cdb5bed95c1bb0a4c85a9bf884364e846eb736c8cc0bc98f2001abbd0050008bbd8a),(4,0x120020510310,0x10b7b0005e379ac1b6c515773746c0fa7b83549837415fa30c0118fbc48d8000529f6627fff6ae),(4,0x30520320220,0x1b6cc37be001cb5ec8577a8000051beeb600be8be6b6c02963d43c8da8cb33d41d90310ce82494e8c000263ff6),(4,0x530330230130,0x26c0106837f39060b43f000469dae236f0704c0419a0b9b001b47f46069dc8026d8f70d85d3d715d22c0012a70be),(4,0x350250150050,0x1801a876106db62c5000c33f7c4c09dad68a98326f001021f4e6023e1afa7d360002ef7fded81ab7452),(4,0x201101001550,0x10044e7fd5418a0c660369f6e4c159a268e9b00853d3ec41ab2f4f480d82c00641d041f364367e),(4,0x111011501301,0x306d40486eff7b30db64d80ae0b14002000139df2986000421bf49b68f4c001bcfc0d96f53f9de),(4,0x21511311211,0x800196fc2d8001367e69b001d2c7c9b996a1835a6326af0fd6437ea434770ba000010ff91b2a022),(4,0x521321221121,0x6d94fc3346d408000c11a2b91b7307026d0034d1b5008ea14d88c6d86d136060a0fa0ab600314fdd2),(4,0x331231131031,0x40112afc5db9972cb5a6a6d864fbd80008f9d4d0a18c16b780aaf1c201360047f278320960d1e8c189819af41a),(4,0x251151051531,0x36007eb8402a6dbb444c05a709c809b0010cc7c1427623dc243302acdf2ea79b6d4401e53dda),(4,0x102002551351,0xa0d8859dbcee16cae0092db6190517e00e59ef560d87d128f17ba3666c01603f9281608f280d74060008eb79a),(4,0x12502302202,0x1b6c35f148d43446db28c145940e1b8f600002b2fd69b6dcc07dad8e46140251e9c80ad83a4875046),(4,0x512312212112,0x26d892a4f0037dd096907a60402e41dc46c69da6c02f0c3d9524721f2),(4,0x322222122022,0x1b6e8545c05ab90cd262b0addeb74c3c3ffd3461b668206db84d88ed47a32),(4,0x232132032522,0x6c6869800a17a96db28133448007c83664164034166d802f81f06125fa822a183f4b001356d048b4f9f2),(4,0x152052532332,0x21898864a86c866db048d81ec7ed0cc1d956000be9a2a460b600d015f92),(4,0x3552352252,0xdb6f920d8b300389f609db00207bf166c01f58f911400e5ec6606f40668ff6d1301f61c0004e1b10e),(4,0x503303203103,0x46c009e3ec4c0659f635e23001535f6691b74905b87c83a68d9a604b8d20c0f29a02),(4,0x313213113013,0x6db0000df7d1a7691b6ed50c0d5ced0d2c101fa80b506532224609134345317a16c62),(4,0x223123023513,0xc1048c36131f99e4359b00b7fda8880667fe501a60d5cd40c8db00003fbeac98017c1f14c107a),(4,0x133033523323,0x36d9b90624d5bea1e9b812901b43168ef3032283013056d21b000755f4a86a1d07f7db06),(4,0x53533333233,0x8df181a69800527a3b2300be8ee102988205d0dcc3b3f50030a6de7b14d80a4a2be2b1affeda2),(4,0x553353253153,0x181cbed8c38d71be5d19cd606d820a92b5b0699522700205fc2c4f5e66c8d806efb840eb6c417e836c4a),(4,0x305205105005,0x1856ce68b60076dd35117643b766b89cd939014c7000bb78c9cb8480011265012803654c20c6),(4,0x215115015505,0x500864f0002e4f81b6c3fdeef08019b6dd581c0163f906ad8044bda8711b649b744d8a),(4,0x125025515315,0x11a9c86c56c019e0d8a4d802b9f13f400434d421d01c5dcfeaa418001657bb9b404f11a3239d2),(4,0x35525325225,0x251402edf50054d931b6f1236e546007c38f64c052787d01143686932b743a),(4,0x535335235135,0x62b8df40260745ec191b68b649df3001957e869200044b7990bcff90d58901b74203773f472),(4,0x355255155055,0x303c57c0009a3ffb2835336115d2900267d8f750d025fcf9cb84034da1ec4c123b00281d836),(1,0x555,0x6c008c1f94c08473bf06)]),(2901640,[(4,0x300200100000,0x800a236294c117b9a812c155f80131ff269b6dbaa0169cbd82607e1618104dbb6),(4,0x210110010400,0xc804bc002ead420d8371f4344c8981900002127d8c535746288126ce86d996ce4002a31fbe736da2601773bde2),(4,0x120020410310,0x10d8800bdda4009904cf3000167ff29806686fb311874000249f60403470c00067bd8748fb9801527454017a92ff2),(4,0x30420320220,0x2ddfcc004c64f86dc03bb775034c04697202c11c5d0f136dc9b61d24c35034db92b190cd36dabe),(4,0x430330230130,0x1000497f317a1740265e78e003c72c209186f520568d88937bd20c14a7608148a0600120fd146bb45a0a),(4,0x340240140040,0x360001d5fa9a340eca74349818a7ad1402dbf45a30d8eba69e10088db609184207f941269282e6d92),(4,0x201101001440,0x831c6d800e609fe6d4000655bdb1b00081fd936c000179fc2d806e03a319b2b65fe6030a31a82a),(4,0x111011401301,0x702585aed0a9fa239920a1800106fc2271ec86c8517edb247ffb4a36022dba0a),(4,0x21411311211,0x26066b1d42c99cf080019ac7d93cb20f68640002ccf66e6c2cf279a94119c139e401250e8c00051ef918017d9f72e),(4,0x421321221121,0x26db336133cf46a10dc9b689c649af3c8ca001c513ea985c2ae8ecda2),(4,0x331231131031,0x43001d87bf6db34db6adb0128b7fb1465c5801a8737c18304db622583f40194013d766c1a),(4,0x241141041431,0x9b035e43eb36d93a68cf33c82141b6dd400e75a85918bb44536006d3b106db0adbad1a32),(4,0x102002441341,0x4097e415b603145a1261dc1fdb7520dbb6c40002007fc801615b1298284d408506daa),(4,0x12402302202,0xc1819b1a42d82ad4f301791b001b7fe258e6c3369b0752bf1a83023cd9e603c17db1346125d03b466),(4,0x412312212112,0x8c032cb67aad900f4a59a7b0f9f01996103123001028f07c437a1313dca600751a810817e43a6),(4,0x322222122022,0xdb6005436f251b6c3c9cba3e62335b6d1209161ed1430d4cad21201ff7c001d5bf13d3d54c004696c2a),(4,0x232132032422,0x36d9138447fd11602501ea6c05098e8098cf7e0c00465ca0c5b603f1868894003f5a85a007e3dda),(4,0x142042432332,0x11a3340a15f896ced06d872f11eb400040ff44a0867e9e107a58086f3e51a3c4f5cf0bd31a4fda821042f5f00019278a),(4,0x3442342242,0x2e001156a1e11d30115b083d15e30145761ad0c26956d80288deb436e93628682d1cc01c32e846),(4,0x403303203103,0x6c1a279f26c136c042fd8136db244418e8367a5a01fa7466880324600216e4192b6740173c9a0a),(4,0x313213113013,0x92330c0620b963d0e9b6fcc3723c0051b3c523c8194aa53d01b6db261e41e0050c3620c02ea8782),(4,0x223123023413,0x8c0264efa04308318e3a424169de00ae8fa11740e33739ba200524594006db6ec569bc001949fc300213b982),(4,0x133033423323,0x181de1c80000a8bf26c012aafe1e6c01aee000a2b5054280d8336db604c0d9abe8bf739322a07cfed801b8df66),(4,0x43433333233,0xc1b23c4e5006ac37db74cf4916bec846a9b60811abd186c005bdfb646443600067df16),(4,0x443343243143,0xf32d7791e3060016e3fb5300053af23007e360918639068b02111fa06448000103ff86d8a),(4,0x304204104004,0xdb60285ca7f96170e610126db766c00fc5fdab3093ddd862e858013d70819bc4241ba2820188b2dd862),(4,0x214114014404,0x100d833a08d8257b1a86330028d9b829b6f12000425ee0800a409ff7302da960002d5e90440610c343dea),(4,0x124024414314,0x6456c394c041da688934321a273f50000a7fec4c0eef800887a1d2e4e6c008bb3cda04cd3426),(4,0x34424324224,0x1b6c0cc63000231ec34a2ab86b5060e23310010aff34e0db663c556005feb444c04bda01b01a62b7f2),(4,0x434334234134,0x605a9dcd4db34da11eb8d09b68023fc2f36debec08f9941c9e3ba6f9b42007f7daa),(4,0x344244144044,0x141800623ec4a0d1d44d1ba6c0f890bef550da31181143350b44a390d925dba001c687f6901e8173a6),(1,0x444,0x5f4e68da39005a47e7aa)]),(2672264,[(4,0x300200100000,0x36dc286d80008e2f64d81b17b654183e10da08d80a42ad1d90c09dd67000589610387deec396),(4,0x210110010400,0x2573400c27350e4493cd920dc1e00f27e420b036cd3600b5dd7f1b601ab10f25b233d5a71b061457456),(4,0x120020410310,0xcbbac05808528706906c437aa6dbd10d92989669c6804db1ce136d8b35cac00c25cc00e),(4,0x30420320220,0x3434cd4008d8a300214e9019b2138c63cc353007b1e907260c00408ec6000d8ba1da),(4,0x430330230130,0x3055fdb4146dbe4db044e78c9b676d93c90600463de4960d8bd8b8eb002f87d032),(4,0x340240140040,0x6e3ad72d114608a2c00449b08c744f9b611b6c843646c270e9d069b0271bfa0f3476dd1ca),(4,0x201101001440,0xc4372fde5843360116fed56db708c1b6c0001097e1b00340fbdd3609fcc008c3a10800dd3a1a),(4,0x111011401301,0x6d05c8c0022aec159911360033a8f426f5360244eb4f36805a6834b4d9ec7fa362db03106c366),(4,0x21411311211,0x6c167a6001df5a0adbe448f7c0011b1fe902b61826334ad1ba22af0080772048c3426c1e),(4,0x421321221121,0x361dd0df443b61a80dc84a6dcbede6450d54fcc21d7e0005cbe2993fdbb0682168e000b571809e),(4,0x331231131031,0x1b40e02349300addf2074d81639c848595a314c197870006533410a82e80012779e8cd86dfb1ef52836de2),(4,0x241141041431,0x364a459a34303fd7c000419e6985276e76c174bc00636f4296db00a07dd1376982af6906d804b9b5026),(4,0x102002441341,0x466d1800dbf4836d5274db3049f0f40308dc004453b0a68000455e0f220e3b747c0fa183384bdaa),(4,0x12402302202,0x901dd7a0ad436298fb170008d63c0d800375ef173600c977b088b9831832365881dec32),(4,0x412312212112,0x825c68e480020178246db7c460831b763930581e00234d414c04f3741646c4c67a3026c5e),(4,0x322222122022,0x23fd41a4196c0012c7fbcd070a8f441820ff324db0005ccf683a1350164dd1b00727ed92),(4,0x232132032422,0x4c009967b0206000fa7fd500062c07c962309ee7233415b9bc10c08886000ec3cd18c7ba19b4219a872),(4,0x142042432332,0x302a07432480dcee87a8430002b6be44015460023fc874e603d1f6048495f283536e5200515a82a),(4,0x3442342242,0x6db6d9b6c05b2ef612918186e36254183d7354db43babfdd1e778603573416db50ca33a20518f83ccba5a02),(4,0x403303203103,0x18eb4f9bba206e106337b1eb13bd20a60e70b000c93484b0c1e76200131df7536dea60007067a2),(4,0x313213113013,0x1980ff004c8fd2523c4c820ed05f2086d9ada039367b12407e02a0743cc3b7678000bb7e8d8651b21aa),(4,0x223123023413,0x30c71f436511332ec001d2e88d09abe6c90c0044e79a6cc0a42808182f7a1a6c3a3f6b54015b0002ca7aa),(4,0x133033423323,0x5460da02208a17806aab1e2e6c0d3bdba66c04f3b000169e84906a1e00ae5800088b4f181de6ed20d9086dea),(4,0x43433333233,0x906c11bb300054f74036db01247ad094c017033e0db049814d5b7b16b440cc085b08cd81137df12120188f59b14e),(4,0x443343243143,0xdb6c0ac36743260e750e50129800d01eeb0113eef62e6db90f0bb80a236c080fde6002ec79b2),(4,0x304204104004,0xc088d1c878b14a97bf4c045b9ff56ca2a07b0c936db636bb691a2260160780002ccf2762d07700051d690e),(4,0x214114014404,0x4202b67e1a839001fc7bfa910d532264362e4f8023afde33676317400008bfe46d93e1f4fa1bad4016de7fa32),(4,0x124024414314,0x506002114f044001044f07c903c0678000fe9d009a8e40046459410f186005bf8001207401378600757cc5a02961fb5d40009dcfc2),(4,0x34424324224,0x3090e4db000315fa4d8002eafc6306d93f3403210bdc1801f6fb76991ea815eefd4e),(4,0x434334234134,0x2001e81f86c49ab800a81b85a6db67f20d81cdb7e86c8de26c006c2f366c06896d8b7a210abd41fa),(4,0x344244144044,0x181c99d84b108096fd0e53781c6b5d41420004dededd293e8869f0e6e85b00014cfdda86ddb280003263db2),(1,0x444,0x6da1807e41a02)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g13ok : ∀ e ∈ c10g13, c10valid e = true := c10good c10g13
abbrev c10g14 : List ExplicitEntry := [(2999944,[(4,0x300200100000,0x182cb4ec3f4db68936d03000c3efb17a01a78c001223a111b628a06d8cd810e),(4,0x210110010400,0x3603513da18317f0075c33eddb2067cf7a61b6c5e6901e5dc60003aad400db6acdb6dca6c0010aff66),(4,0x120020410310,0x20246f0013b362d6db13915ba31900059dfc96db54db6e84649c1b7e886d82),(4,0x30420320220,0xc01accca0f11b6f923c0b27ee92e430085de0007bdfabd8cda300110f210203bdc7422706dbc10006d39fce),(4,0x430330230130,0x2001d73d8b306dfba6674579f9a0606f26e104a6033c7b34b9e6501292130000f3b600db0bb5f8f432),(4,0x340240140040,0xa001892f89b48626da3e05fbedd391b25000cf83e950db666c02f0ea10e),(4,0x201101001440,0x50db086005af37a2081802eff3fe494fb4071120ec901fe20ce002017c36ccfbbf8400e1e0f9a26c000d10f86),(4,0x111011401301,0x70b3b0e8df88d87490f0004cf1d9603fc9800b11f46c018aea02c6aa361813c4c5fdb46c6055a9c802),(4,0x21411311211,0x95ab9b007bbe05179e82e214b20003a6f9a9824008000f9de602417bc28629570fd169b6ec800232fca),(4,0x421321221121,0x301b9a750231e54f000a93a82a6d03b60379f76128fbf780005527c1b0030bf72e2829d1f2cc2f46f0000378fc301fe),(4,0x331231131031,0x9b64d29600aaf9bc7305abedab11b26d803be6000455980183aaf6f4c07f8cc9c80004d6f3302d89a4a),(4,0x241141041431,0x1b408a52ed29920001e31bdd3500d3eef307a90d95131c005213dae03fc40df9dfb5768c2298f44087e210c6d25ce70345060012f0f06),(4,0x102002441341,0x1036410c536001beff26496398344c016a9700013af206e21b6e5a04ccd8004d1d08503609eeb1f45a),(4,0x12402302202,0x143000d4b7ea6805fb2f080d268306c1e7a35e614e6019ff8002eadfa36dfb12d7c82ed6406a0a500229d9fca),(4,0x412312212112,0x240ec1b311fec011e26a0ed36dc8db062364b69ffe8137408c4ffe0156b610c0f07d812),(4,0x322222122022,0x8008a2d826c2bce10626db05b60016cf8a6d820a7436300dbde8ab052fedbb62e51f43a),(4,0x232132032422,0x278e43000a39e24c05e23a7b21836d80860382de9c906b0300604f204624298400a760d87986a12b6c654c6da32),(4,0x142042432332,0x58141918602fd68e1236220cf7a24d85b19ea0ccd803e9e96e8fe18011f3e80d50a8d5b9014107f462e),(4,0x3442342242,0x8c434ff200b601a7d760d083f807c3ac044ed8d2db0004cdef8cdbfbfb04b8ef2820d801118fc6),(4,0x403303203103,0x30257fb08544682985645f7281bcfd0766011f3680885024c0166d8000de3625d8206761042),(4,0x313213113013,0x185116106084f1941876b605f5da81a6db1037276051f2743729b6f0c2d765052),(4,0x223123023413,0x33cd05a6044db0402227f8101160005b3c82a46394a3000a8e350c48e8d86c921061aa1cd9cdca),(4,0x133033423323,0x212f6c42003ec9a410a41b66f6d80e0d9ef72002d874c104f980536c004337f2d0c079abc812),(4,0x43433333233,0x804d3fa3500ca7dd3f1ab7c05e2328093005307d923000a0ffa36db68981021a1b263fed9a),(4,0x443343243143,0xda0046b50530d8363fb0d2d3584937e87eb460000ca7f59869308359863de00527f8085b9f2),(4,0x304204104004,0xd0057f3002b23a049ba520c0033ff30a084db7245ee605bfd80010a34c49b25c5917901b8a289a0a),(4,0x214114014404,0x361989a69b4c7b1f91e502298e9a8e4056547ec00a93a032c1ea0ba0dd169803f5ef984deeb01a),(4,0x124024414314,0x6d8003541e26d83a0047d2530abee6efa0cd7327db00bbdff81b00769ec0246db686c098fcf9e),(4,0x34424324224,0x101bfffbeec8c28b3800205bf04c1529a83c3152370013cad18a618a3c1c004140d83404946f6e9b6451ad3e7020000b913c1e),(4,0x434334234134,0x18af3039de8fc9cc0bc3d741b43e497b36c04fda039a13c17d1988d828268cd894c418ba182d403e),(4,0x344244144044,0x38251af720a6d8b23673074c5023518aebb47541b61d472f21aa6db54803b5fc4f36c09dfe58046d828bea6d00a),(1,0x444,0x2864f7e60078c9e82661d8bbc802)]),(2770568,[(4,0x300200100000,0xcc3b5b6db60587baec1d1ba4d1c9326506da1300094decc326d1b1860180567c5e),(4,0x210110010400,0x36c01f2afe8641f6d1fba6dc0804310e834c98098009f5b1c9836d90d894d89750e4347e0147b9996daf99a),(4,0x120020410310,0x366f2002b3367e241b60f36002edf7a6c0414f5f24436c0d806e9b4f85383986747592410fc000173fcbe),(4,0x30420320220,0x400193b90c36012067b2530071fbb0ed200061ffbc69b6f484419ee7ce5f892746dc56df90e6),(4,0x430330230130,0xc117fdb736065dd1d125f8061a9ff0b6c004b47b39180e018e3d41048ba000f6bee82003527db321003d2d7a0a),(4,0x340240140040,0x6db15857c5d8e604d0f3164284446001e22f8bc43090c7750d4436cda60034afe2),(4,0x201101001440,0x1801ce3000220e8442dc40982a7d09368831d1d80a8c6c0828e41c261f8ddf686db6ea077cdc0007e1a8098108321c2),(4,0x111011401301,0x1b833c0bb10a1b61a29eef62926330176f315200a62b44064db6fcdb728a007255edb33600111782),(4,0x21411311211,0x316937b6096009043fb1661a136d800ff6be9f683006dbd1846e1040d8712f21c66c7000e8ce),(4,0x421321221121,0x4300d405a0984b9bdb564c0324f6c0c32802ce97a5b3609478b61cc3e8368ae506d8010e97b88c80d0b8001499d6e),(4,0x331231131031,0x80152f8c815473771180d5060005f2ea0046c001de7c223600097bc9b6c0597e750247f4c05fad2066c01e2ba12),(4,0x241141041431,0x130042dd0e6c28716c37410362890ae96203be1cc00930296c53fa9800a7ff09c4f436263050d6f466),(4,0x102002441341,0x4004ce3f17604bdee58510e41a28acc86298126d75285dec037f574035810067837606400f0bb605a),(4,0x12402302202,0x2142320c001447ba6d8000959f46dba6c00594bf262544f6f9360039678936575cf03446),(4,0x412312212112,0x1b63c0fcfa1cc3ee1a802418d4330604d8dfaff9dce414aef00076669028c1e268408d19adb23c72d1da),(4,0x322222122022,0x60024de5e0cc004a6ff4db67c49447415b09b13f6a984463c0011bbc1dc7a366762d9a429c81032b8001666d012),(4,0x232132032422,0x36c012abbf960434f6cd10ca55079135017f994330f73603788e67cc0cdc1a626d800443ee4df2),(4,0x142042432332,0x286c0008e1e8a8622e13a126ca0d1b6c005d5e2e50c00032aff7306dab400fd696f280002bbf86),(4,0x3442342242,0x860d199b01656f1f68860c7e0c69cb86255b0005baec4bc200b57ef8c03e9e84b412b6dbf6),(4,0x403303203103,0xd801756a062838c0098f800044fa734db74a000df7db30a5790e09b179b6d54303e9f432),(4,0x313213113013,0x2003e4d01600317f60b092760160d6736a68d5a118d802c0c87260839db01541ce0b8460db36a666b99e),(4,0x223123023413,0x18320e10375b4644de0002c7ec01f9b041ce002d3e862006bba9eecdb6d9810000595e89b500d0d8009967b2),(4,0x133033423323,0x26cd4001c4fb3536f9d4117d487a12314e081f50166db00149cf8ac004f5f74e),(4,0x43433333233,0x46d8005f2dfe0cc780599a3553780d4d5ec18216c874cdb2301186ebd90d19483600edeffd9003bbec22),(4,0x443343243143,0x1b601ecf4d251cc86e910c000644f36413a4f9ea6d40900cc9e8961830014fcfa26dd3e),(4,0x304204104004,0x602163d81b6c0138afe399e0d736cd578c071fa8354d2101caf00cbba426432a8e26a),(4,0x214114014404,0x23e6c355119a9c9c001a8ec526d859168c1b05f9f24024101a0a66d87bc335a0adb2b59bd41d6da2),(4,0x124024414314,0x6d834dfbd6ec13fbc006572f74c006e3f6ecbcf40392a6a18900503ee0db3446007207c9b009107b26),(4,0x34424324224,0x213055d85cf950c8323f47a8a0c88da088ba47df455b3418d436cde),(4,0x434334234134,0xf65c86daa4001f3fb65436d8003b5aff53609b045007bb2608ce18698a2f29746ea4180aa47f422),(4,0x344244144044,0xcba2fa28c3600366de2a4058c78022d7d1cdbd6200cd7ec3026c00a19f453005b547f84069fd1da),(1,0x444,0x50c09397a02cc72)]),(2541192,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g14ok : ∀ e ∈ c10g14, c10valid e = true := c10good c10g14
set_option maxRecDepth 50000 in
def c10rows : List ExplicitEntry := (((c10g0 ++ (c10g1 ++ c10g2)) ++ ((c10g3 ++ c10g4) ++ (c10g5 ++ c10g6))) ++ (((c10g7 ++ c10g8) ++ (c10g9 ++ c10g10)) ++ ((c10g11 ++ c10g12) ++ (c10g13 ++ c10g14))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 19)
    (selected : c10mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1)
    (hrange : 1510210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 3543010) : p ∈ ([] : List Nat) := by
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
      have hb₁ : 1510210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 3543010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1510210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 3543010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1510210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 3543010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1510210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 3543010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1510210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 3543010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1510210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 3543010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1510210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 3543010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1510210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 3543010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1510210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 3543010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1510210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 3543010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using hcount) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H3_R1_H2_R1.H2 := CryptPrime.PacketNew.excluded
