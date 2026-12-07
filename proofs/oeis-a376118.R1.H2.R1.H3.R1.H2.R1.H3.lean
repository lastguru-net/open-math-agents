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
def c1pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (3543010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6140110))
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
    (hrange : 3543010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 6140110) : p ∈ ([] : List Nat) := by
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
def c2pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (3543010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6140110))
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
    (hrange : 3543010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 6140110) : p ∈ ([] : List Nat) := by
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
def c3pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (3543010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6140110))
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
    (hrange : 3543010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 6140110) : p ∈ ([] : List Nat) := by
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
def c4pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (3543010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6140110))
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
    (hrange : 3543010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 6140110) : p ∈ ([] : List Nat) := by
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
def c5pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (3543010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6140110))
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
    (hrange : 3543010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 6140110) : p ∈ ([] : List Nat) := by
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
def c6pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (3543010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6140110))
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
    (hrange : 3543010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 6140110) : p ∈ ([] : List Nat) := by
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
def c7pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (3543010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6140110))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(3571712,[]),(3686400,[]),(3325952,[]),(3573248,[]),(3585536,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(3687936,[]),(3327488,[]),(3678336,[]),(3162240,[]),(3588224,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(3671168,[]),(3581056,[]),(3294336,[]),(3679872,[]),(3163776,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(3262080,[]),(3589760,[(1,0x0,0x8c84b992)]),(3670024,[]),(3194888,[]),(3293192,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(3707400,[]),(3576328,[]),(3162632,[]),(3588616,[]),(3671560,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(3683848,[]),(3196424,[]),(3294728,[]),(3065352,[(1,0x0,0x98adb46)]),(3706952,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(3575880,[]),(3162184,[]),(3588168,[]),(3703368,[]),(3572296,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(3674696,[]),(3686984,[]),(3326536,[]),(3708488,[]),(3577416,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(3163720,[]),(3262024,[]),(3589704,[(1,0x0,0x268b446486)]),(3702920,[]),(3571848,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List ExplicitEntry := [(3674248,[]),(3686536,[(1,0x0,0xca0c6d92)]),(3227784,[]),(3326088,[(1,0x0,0x27c2182)]),(3670664,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
abbrev c7g10 : List ExplicitEntry := [(3711624,[]),(3580552,[]),(3195528,[]),(3293832,[]),(3708040,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g10ok : ∀ e ∈ c7g10, c7valid e = true := c7good c7g10
abbrev c7g11 : List ExplicitEntry := [(3576968,[]),(3679368,[]),(3163272,[]),(3589256,[(1,0x0,0x6db983e6e866)]),(3704456,[(1,0x0,0x182f86a06219022)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g11ok : ∀ e ∈ c7g11, c7valid e = true := c7good c7g11
abbrev c7g12 : List ExplicitEntry := [(3573384,[(1,0x0,0x12d5d1d0400eb05a)]),(3675784,[(1,0x0,0x4e94212)]),(3716744,[(1,0x0,0xcc28bc39205a)]),(3585672,[(1,0x0,0x11a0103a)]),(3688072,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g12ok : ∀ e ∈ c7g12, c7valid e = true := c7good c7g12
abbrev c7g13 : List ExplicitEntry := [(3229320,[(1,0x0,0x3097b4804d92)]),(3327624,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g13ok : ∀ e ∈ c7g13, c7valid e = true := c7good c7g13
set_option maxRecDepth 50000 in
def c7rows : List ExplicitEntry := (((c7g0 ++ (c7g1 ++ c7g2)) ++ ((c7g3 ++ c7g4) ++ (c7g5 ++ c7g6))) ++ ((c7g7 ++ (c7g8 ++ c7g9)) ++ ((c7g10 ++ c7g11) ++ (c7g12 ++ c7g13))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 13)
    (selected : c7mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1)
    (hrange : 3543010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6140110) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=6) (cut:=7) (depth:=0)
    (prefMode:=c7pref) (by decide) c7rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c7g0ok (goodAppend c7g1ok c7g2ok)) (goodAppend (goodAppend c7g3ok c7g4ok) (goodAppend c7g5ok c7g6ok))) (goodAppend (goodAppend c7g7ok (goodAppend c7g8ok c7g9ok)) (goodAppend (goodAppend c7g10ok c7g11ok) (goodAppend c7g12ok c7g13ok)))) hp hl selected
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
def c8pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (3543010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6140110))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(3571712,[]),(3686400,[]),(3325952,[]),(3573248,[]),(3585536,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(3687936,[(1,0x7,0x6dbb36dfa)]),(3327488,[(1,0x7,0x85380bab4650c42)]),(3678336,[]),(3162240,[]),(3588224,[(1,0x7,0x1257c0120bc4db6db2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(3671168,[]),(3581056,[]),(3294336,[]),(3679872,[(1,0x7,0x200099bf08daa)]),(3163776,[(1,0x7,0x646c10dc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(3262080,[(1,0x7,0x14fbec6a826cd71a)]),(3589760,[(4,0x4320,0x9b70cdb06089f5074e8071fa83179b7a2ecded19ba4c0d9a),(1,0x5,0x128626135f5a42)]),(3670024,[]),(3194888,[]),(3293192,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(3707400,[]),(3576328,[]),(3162632,[]),(3588616,[(1,0x7,0x112d8a)]),(3671560,[(1,0x7,0x2014436288362ae66)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(3683848,[(1,0x7,0x34003797e99886)]),(3196424,[(1,0x7,0x36446d92)]),(3294728,[(1,0x7,0xa1b54d8be)]),(3065352,[(4,0x4310,0x1800ccb91d336901e0f660a98014bf9273d621771859b7626d9936d8a),(1,0x5,0x141b6c08110f32)]),(3706952,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(3575880,[]),(3162184,[]),(3588168,[(1,0x7,0x20a166c3e81a82a)]),(3703368,[]),(3572296,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(3674696,[]),(3686984,[(1,0x7,0x12148c12)]),(3326536,[(1,0x7,0xed674431a02a)]),(3708488,[(1,0x7,0x3e9e8f0cd1fa6a)]),(3577416,[(1,0x7,0x60c4774060595a62)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(3163720,[(1,0x7,0xc0a2b41360679a2a)]),(3262024,[(1,0x7,0x237a282a)]),(3589704,[(4,0x4310,0x36e4db065cbe4106a111092426445b56),(1,0x5,0x9b320d8a)]),(3702920,[(1,0x7,0x1dcf372626db005dbdae)]),(3571848,[(1,0x7,0xc33346806dbc6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List ExplicitEntry := [(3674248,[(1,0x7,0x6c480c6c0227f92)]),(3686536,[(4,0x4210,0x24248028ebdd241b982418f8536f94dbc501fe1d5fd001b06d3f452),(1,0x6,0x6db0322002)]),(3227784,[(1,0x7,0x322919a006)]),(3326088,[(4,0x4210,0x513fa3446e9b6a0400cc4883a24460920e5d1e2),(1,0x5,0x2b9ea1862669a22)]),(3670664,[(1,0x7,0x8043a14a1e2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
abbrev c8g10 : List ExplicitEntry := [(3711624,[(1,0x7,0x36c203f00d13a72)]),(3580552,[(1,0x7,0x3074acb0189c2)]),(3195528,[(1,0x7,0x191cd802f2fa2)]),(3293832,[(1,0x7,0x36daac3c2fd82)]),(3708040,[(1,0x7,0x1b6d00c096)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g10ok : ∀ e ∈ c8g10, c8valid e = true := c8good c8g10
abbrev c8g11 : List ExplicitEntry := [(3576968,[(1,0x7,0x26c015e7e861aa)]),(3679368,[(1,0x7,0x953a5b83382afa3a)]),(3163272,[(1,0x7,0x281213b45100169fc2)]),(3589256,[(4,0x4210,0x85f8196ec79b3ab31b068abed190b0e762132728202374124de5d010def1a80a),(1,0x5,0xc0396790fd68dde)]),(3704456,[(4,0x3210,0x1836dcb9747aa0338f4608dd344b6d1c46c284a),(1,0x6,0x1802e672086c01a87b2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g11ok : ∀ e ∈ c8g11, c8valid e = true := c8good c8g11
abbrev c8g12 : List ExplicitEntry := [(3573384,[(4,0x3210,0x2fce7411b14c1a86c01b266d99af94390146136a064e4ff4c01a),(1,0x5,0x8a10b81da)]),(3675784,[(4,0x3210,0x2006b9e64658254cb1f0f435b7484370b6dd4db111ca),(1,0x6,0x230103fea212)]),(3716744,[(4,0x3210,0xc30366a86c842415d3020492d42136f8a1aa),(1,0x6,0x1311471cdb2)]),(3585672,[(4,0x3210,0x38339a8851a2260560c20348a980245f03013aea06936587a27a42),(1,0x5,0x4820c1b36)]),(3688072,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g12ok : ∀ e ∈ c8g12, c8valid e = true := c8good c8g12
abbrev c8g13 : List ExplicitEntry := [(3229320,[(4,0x3210,0x581c8015c6e42c65bcc16d8ac472198c304c13475015b20261c64d83306c5a2a),(1,0x4,0xdb131000fd83a)]),(3327624,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g13ok : ∀ e ∈ c8g13, c8valid e = true := c8good c8g13
set_option maxRecDepth 50000 in
def c8rows : List ExplicitEntry := (((c8g0 ++ (c8g1 ++ c8g2)) ++ ((c8g3 ++ c8g4) ++ (c8g5 ++ c8g6))) ++ ((c8g7 ++ (c8g8 ++ c8g9)) ++ ((c8g10 ++ c8g11) ++ (c8g12 ++ c8g13))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 15)
    (selected : c8mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1)
    (hrange : 3543010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6140110) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=7) (cut:=7) (depth:=1)
    (prefMode:=c8pref) (by decide) c8rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c8g0ok (goodAppend c8g1ok c8g2ok)) (goodAppend (goodAppend c8g3ok c8g4ok) (goodAppend c8g5ok c8g6ok))) (goodAppend (goodAppend c8g7ok (goodAppend c8g8ok c8g9ok)) (goodAppend (goodAppend c8g10ok c8g11ok) (goodAppend c8g12ok c8g13ok)))) hp hl selected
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
def c9pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (3543010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6140110))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(3571712,[]),(3686400,[(1,0x87,0x287e8e0800c9a2fb6)]),(3325952,[(1,0x87,0x476601729fcbe)]),(3573248,[(1,0x87,0x5abb0d8180edc7412)]),(3585536,[(1,0x87,0x6d8004d1fd34000776f66)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(3687936,[(4,0x86848380,0x6d03d1660ecc0084bc1040c73c4d184b5d82438d590ec4028f6c630a1fc002ef8f41000728fa2),(4,0x67473707,0x4e7694b6c02343605086e807bfe8a5b6f07044dbd26db46),(1,0x77,0x8ab98005abe8eda0babc842)]),(3327488,[(4,0x85848380,0x60380bed56da26db6f8db0350af000a94e41136c00572f828001c62f94db089c1720c6dd2),(4,0x57473707,0xce02843b461539b136c00a757fa8322b462c40030e3f8c07f90765b0070274098452fe866),(1,0x77,0x36c02000a6ff8a)]),(3678336,[(1,0x87,0x11b5100899a7eae)]),(3162240,[(1,0x87,0x3699e066e111a5a82b4f02)]),(3588224,[(4,0x85848280,0x1b0027ffc085fcdf250de26e5360c15600167e8e62d8870005e7d2911d1a364c011c3f8a),(4,0x57472707,0x342646dba443cc140e2803d9a0818298fb686d804146000ab5b1a91b6fcdb6db6ae),(1,0x77,0x6dbc580427edc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(3671168,[(1,0x87,0xdc255e16e0479d13d80070b702)]),(3581056,[(1,0x87,0xd800b45fccc12587000402e66)]),(3294336,[(1,0x87,0x360cf797b321f1f399a)]),(3679872,[(4,0x86838280,0x21802d77a0a53d1b241b826f59b6db53006ade6a43fabf981bc80ad0d91a81a),(4,0x67372707,0x384242bb8db0043dcfda281800ad13d06b9e04b2f9991b0afd17b0a906048b9edf2600635fc360819a),(1,0x77,0x6c065ec7e2ed9a)]),(3163776,[(4,0x84838280,0x18401e3a8348308891b12919746c96495b6db34db34cb01b3005eba7e2),(4,0x47372707,0x300986e64cb86fe000d1fce900c16ea006a9e8c0066a6c1a32bee68db0007d6f448d8000927d1edb0078da72),(1,0x77,0x1a770100c5bf0d800c3fdda)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(3262080,[(4,0x84838280,0x2081498e0ee6d80a217cd36006cdbdcc05d65ea8ff643058a317f8807fb281f2db056218fab63d0d803611a62),(4,0x47372707,0x6c1ced789601367e00099bcd504705cde184e9bed526d9a1092b8001d17604e600a23da2c77af2192),(1,0x77,0x1200a73c0057790c85cce00e97b1e)]),(3589760,[(4,0x40302000,0x4a81a00a0e23cd5805227a37c880aa77111b166dd2d8037f3eee1c9f80af4cfb5378e),(4,0x32220250,0x40b678002f75e02019c7ea049b0a41300259de4660064dfe8c32301e05ef9bf136ee8430b29e0014a7e2),(4,0x23035242,0x6c00f9bcd6445b720e9998349839960329f7cc8dbe36db60b407bcef0018d7fa28c26db2192),(4,0x4534333,0xd80c25b1a1d6f00943a02635998040cbb0db007439ec992cef80186cfcd9b0e9a16808f107a365010a33086),(4,0x54443424,0x136cc400066a7bc484fd8146033085b603217dec4364628636580ed3405803fd210036f2fea),(4,0x45352505,0x183ee6c0db24b06046d9bb6d8175be250132839e388622ddba2260a01da),(1,0x55,0x8d98c89a346)]),(3670024,[(1,0x87,0x46c007b5fc614d77d8a)]),(3194888,[(1,0x87,0x1b6c01147e646d8a)]),(3293192,[(1,0x87,0x601f27b9640c04c4e36)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(3707400,[(1,0x87,0x100be5e2301b1bdc2)]),(3576328,[(1,0x87,0x1b05e82ec5bd9802f0c4d8e6)]),(3162632,[(1,0x87,0x50c05f4afc14326)]),(3588616,[(4,0x85848180,0x619bfe33600240f248043697ec411b84c2441c296a6db6c8081d2),(4,0x57471707,0x100028bf2100167ff762374400b6730d5303626c029faf34e5e81b00083fc09802a67ea),(1,0x77,0x174180a93daa02f59f02)]),(3671560,[(4,0x86838180,0x1861b3f626db466433c027a51e9b609020030353d87eb4600147bdd2005d78f16d809e3a4a),(4,0x67371707,0xc101e43c504375bd838709c8370c18d79bf40336fd6d8b64010176c517a),(1,0x77,0x1400eb179809d7401367ef5e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(3683848,[(4,0x86838180,0x1b48646af886ada0a08f4849bb40b27b54d27a35a0a60ef0005fffe2),(4,0x67371707,0x831204a00e0d7b939b38087ee749bdd1b71f0e04fd900010bbfe88c4d802a8efb2),(1,0x77,0x18604f1d001a8fb36)]),(3196424,[(4,0x84838180,0x8d8263929bd2ed80665ffdcfd70b36ca9a3476236288010afee0912),(4,0x47371707,0x1a1336f372adb6daa502052470e63a1993990c513a9c01027304b602ebc6ff501fedb136dc2),(1,0x77,0xd808b968c22810222e1062)]),(3294728,[(4,0x84838180,0x101727c6b0655d0e50db39cd46a583b36db24c03ad3300303b1bf42),(4,0x47371707,0xd846bce65b55020dd80080062ff69364f41808e002b3e9ae03fcd876acf61b01f277a),(1,0x77,0x36c0f59ed0db26)]),(3065352,[(4,0x40301000,0x3690547388dda4070f7fbb18767606b9bee7862dcfafb3486153f629006a64fe2),(4,0x31110150,0x46db006e4f6a50dea6c010917e8db0652c3a72dba64ec3aa7005cb9842),(4,0x13035141,0x159772d226c1f31e11081a544720c88d826bc7a0304a990e936d22b25e84427a306),(4,0x4534333,0xd8811e5e311b55436da9820b28301d43cf736031f7c8fe4955c4d0d85e28171a),(4,0x54443414,0x1ef9e41d1326c165c7a03a19844c5a870025ed894b03c81f246d9286dba),(4,0x45351505,0x1fb6800e64f9200e16f37cd800b67ed624afe4365406077214384cc1ad800a19fe2),(1,0x55,0x1822e5c64d4d00149fe2)]),(3706952,[(1,0x87,0xa004f97f73d01f869740a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(3575880,[(1,0x87,0x36cd4d82)]),(3162184,[(1,0x87,0x274066d92)]),(3588168,[(4,0x85848180,0x61b6810f1360221d14db769b00c68d08c3405d683424cc218fe63406),(4,0x57471707,0xdb626ca008bead805817a2fa0961806da0f7b603bf7fa4db74b01ea7dba),(1,0x77,0x313dcd8666db06)]),(3703368,[(1,0x87,0x1913a04eaf21432)]),(3572296,[(1,0x87,0x1d1bcc02147fca1c2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(3674696,[(1,0x87,0x6dbb36dda)]),(3686984,[(4,0x86848180,0x1200c4750638325223b1ff79b310ca06a50ce44e1974744a),(4,0x67471707,0xdb81eff5034db4130dd1a98329c012774336d9099b30851a02),(1,0x77,0x1a04a20338203a)]),(3326536,[(4,0x85848180,0x11bc18669b0dc8c87e0c93283d089ba832dca4814188c32),(4,0x57471707,0x364d5e34458a08682924e084f44140537691b24c3786cb05a),(1,0x77,0x19056416)]),(3708488,[(4,0x86838180,0x6dbadb6ac23e760d0c377f47447a77990d8a2182fcfed821ea),(4,0x67371707,0x5bf90dc29fb28325782e8813d36dc26f130d015df452),(1,0x77,0xc984087c5c862)]),(3577416,[(4,0x85838180,0x136c5394b90d536c91eb46a9400907d044deb3481a7e9c06f7a12),(4,0x57371707,0xd433db3956f50e5242db0475fb34db0236c14c0a07425396),(1,0x77,0x3e8e012a7602b0529c852)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(3163720,[(4,0x84838180,0xd98909ac103ed650033a0c2a84d82621cf681126d88953281da),(4,0x47371707,0x9807fec20261b4184108206dc3cfd1aa3853a2a4075d1d0cf40776c008c3a126db70e),(1,0x77,0xc5647b66ca030048af82)]),(3262024,[(4,0x84838180,0xda90d9c860900a4fec0287402980641c82182024d98bd3b45308d3dc2),(4,0x47371707,0xc8050536c4bb27502682e4e43c107f21b15300834d20d92936a6d9a),(1,0x77,0x183e370800d216e)]),(3589704,[(4,0x40301000,0x141b8c324c0acba0928324ca02571b48259b6e414e6db2),(4,0x31110150,0x303276744328229b6cdb64b5402b2fa1d9bc4c268139043285a),(4,0x13035141,0xc061fd0cd828a4744b1fd390dcb3008bdec1980573d815a074f325a8222),(4,0x4534333,0x1805a0fc4626ec35661517a708c936c84d9bd04958ff5040e27d0ae),(4,0x54443414,0x6c49c22800180fc028de6d5c993400559f9bc21d010b4fb086),(4,0x45351505,0xd82b3e005b390d467074b718021d66c51a8b663a13007b5e8274fd4300ee503873a5721ce),(1,0x55,0x4354827a)]),(3702920,[(4,0x86828180,0x8c0695f3b0b325a6f1203e41a4a1003bafd8a79b72a80612a6844862),(4,0x67271707,0xc81474f13569484138dbc588bdf2146da2231101951a2a),(1,0x77,0x306208339aa)]),(3571848,[(4,0x85828180,0xa43700537e800c0a16a6c48b7ed8c36fd114d8214750f44140821c2),(4,0x57271707,0x281d606a88d10c1dac8627d1598472b0018f73adb670c1e88db26),(1,0x77,0x89082063a85a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List ExplicitEntry := [(3674248,[(4,0x86828180,0x6cb661ff99271e0303d15902006d86668e884436f962911a82a6c800d80827edea),(4,0x67271707,0xe60055a831b6d110c0810bf730038efb20edb46030019e5f66317d102192),(1,0x77,0x42a35e8f4a1aa)]),(3686536,[(4,0x40201000,0x3d0dd14d80acb4d499f500080d7f46d5d607474d80b7f611b0c37a6340520ddacc0d7af6902a),(4,0x21110160,0x30080f41118a09630824db54c1079804168874064138ba3d6),(4,0x12026141,0x61863d1510e18c1a421332c097b404d0189c8325031eca025d020cdba098477f00411d846),(4,0x4624222,0x36fd9b349a2c4814c6f7a21a6d92300492f836c7214e106a),(4,0x64442414,0x1000e9fd9f9206a6df8ba17a0930605ec14d8003f1fc9849efdba330465d2e896),(4,0x46261606,0x8db850040bff64d82a6dd129b4487a72000044fead81c99a1b3624ed5d061e0ba396),(1,0x66,0x36d9776e103a)]),(3227784,[(4,0x84828180,0x68dcd80672d43d352d864b42a17b685e7cb08646029aba396992),(4,0x47271707,0x1908571686b040af001fa7d8db6d9bcd805847e901247d108c0234f0033feb644e27dda22),(1,0x77,0x2255ec194014cba62)]),(3326088,[(4,0x40201000,0x2003813c4c17b3dcf236c4c379e1073d3f302bc6889819dd3fe7404f5da06ee),(4,0x21110150,0x6c0103fc232b660088b3b5c752f41010026c9374c50168daa),(4,0x12025141,0xc8c8c2b30630d8c30e87fb025004acf3287c9b6c0081fa),(4,0x4524222,0x18207e872b500cd81b7a912dcc150647a7b4053137c3d835b7ae),(4,0x54442414,0x201044d102cad0d18368cc947581d69c369fcef3be6c0bd4b4440f6ba832),(4,0x45251505,0x20c5ff316801eb7000557dee284388004ffdeef1281de2034020149ea08b6db110d800607ece),(1,0x55,0x366e4089ca)]),(3670664,[(4,0x86828180,0x1b6f1e6dbb4430007ebd102b06a1e8a000f27f35334db64c003b0fa2),(4,0x67271707,0x28181dcfbf11b46c7d5a0320b33ea800c110e8ac0810c00f93d541273ec0c4a8fa3a),(1,0x77,0xc06ff5a0b6dea)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
abbrev c9g10 : List ExplicitEntry := [(3711624,[(4,0x86828180,0xdb4305294d886236230db66981b23049c744b36da29d2),(4,0x67271707,0x460dc7e40240215f000cab44536d987caca0c4472940a299a8d241ba),(1,0x77,0x202d72d1d05b0fa82a)]),(3580552,[(4,0x85828180,0x1b6ec40ef0062bb10e081b6e1ae3a84a10c00540f2180c2e3ed588060511b56),(4,0x57271707,0x1b6f1349627a85330d8002c47cb126b631302a8e68481f0e8daa6d1af9e6c6470e),(1,0x77,0x3061b8c336)]),(3195528,[(4,0x84828180,0xc0f5d73ad7e57800cc7a333283336dbb2b6b017eb99b6c59b6d97a5877a52),(4,0x47271707,0x72d700907b08d27643869b6d8db878810e3c009c35014048a7bb4e849d9360950d8a),(1,0x77,0x31116ae5c8111b96)]),(3293832,[(4,0x84828180,0x9a7d1c1b004a0fcd9842773038803616809858fa5a222e608c019d0ec356c012ed792),(4,0x47271707,0xc5cd04a0527a740a8517668a695e6db64b801607580510457791ad3d0e8ce),(1,0x77,0x6db6dd60113fa1ae)]),(3708040,[(4,0x86828180,0x816b960024168060880e1013344039fcd0dbd4c7f17de19314d419b007e1a6a),(4,0x67271707,0x608dbec0ca43414a1be3086ba11d8226c1ddb281167dd8da0d46181606d92),(1,0x77,0x1b6e48c501a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g10ok : ∀ e ∈ c9g10, c9valid e = true := c9good c9g10
abbrev c9g11 : List ExplicitEntry := [(3576968,[(4,0x85828180,0xe0c9aa8fc83a9ca66084004ea1fe9b6f8db7aa6a24600106fca),(4,0x57271707,0x118568dc8626c936db301ebaf688493ed91b63ab75e4093766146e5002),(1,0x77,0x4e0c1b25a52)]),(3679368,[(4,0x86828180,0xd0010c19a111a68dd333ee0630e428db649b046cde88a1804aafa0248c0332e8f6d8a),(4,0x67271707,0x5b3cdd1b07e168d936c10ad721c606095fa0e4db64601c7fbe485dcd18003bbf92),(1,0x77,0x36040e610388001957ea)]),(3163272,[(4,0x84828180,0x314563a621801ba7ad1d36d9360e73dd1aa41b40590fb0e26c9b6d96d836c2186d92),(4,0x47271707,0x104d46bdb8a0d8a080040bfd120c00159ff9e47406db458de9b0013f6a08d0148d35026),(1,0x77,0x200207f4305e5d1ca)]),(3589256,[(4,0x40201000,0x26ed3220cfbd9a4fcf820801e2f200230350449b24801008f36200611ee0100230ba02),(4,0x21110150,0xc0a397e4046c0045de89b0c8ac017eb4736181ce10129b066c536c8104a),(4,0x12025141,0x1ac0b55dbd3940c7506288e11f01e0028df7e9ab680c1a1f554019a6ec2183f5e8d6),(4,0x4524222,0x52bc86d8a0dd0133da342421b636db22f2f36661433801d5738682ea7d434824096),(4,0x54442414,0x11eb6c84b3d19db7a906d82609ff9061237e004f7f14a1b10a97e00389faa),(4,0x45251505,0x1fad190d439829b78b139c79b5799400db629931600dabfda),(1,0x55,0x9b68e402b35bdca)]),(3704456,[(4,0x30201000,0xdb0079c7da8d9220224e893612f8e8d19b6250602cf1d60548c618b6127d33476),(4,0x21110160,0x9be103ad86180ec24003259b0acc9ee00d85ac169b615296e83607521d85732c04462e),(4,0x12026131,0xc0491d4154c13150bcd8e0b432e92e30c26451d41d360989912bedc14bf3b6),(4,0x3623222,0x36a109d2219a3dbd8148301085ee5300882fc18882c92dd35306a3d046c20e3be856),(4,0x63332313,0x130511ddf7040023a692e100a79cf686080d301c38d14b63fcc055436d89b047a6bec1a01fe),(4,0x36261606,0x300e27ed81b10481e41136dea8d8009f7e4cd8894db0c14732193181832c0465a3982addc872),(1,0x66,0x42b3fa30b05e1032)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g11ok : ∀ e ∈ c9g11, c9valid e = true := c9good c9g11
abbrev c9g12 : List ExplicitEntry := [(3573384,[(4,0x30201000,0x42625d1ba672cc86c88d91b7cd28c12fde013f1d2076618b5d8e9a3ca60379e1022),(4,0x21110150,0x8d80273a7e1007def5b93e11b15b0ff7720a6c0155fe298059a7401816),(4,0x12025131,0x6db836dc3205236c41bc530062bd1a46dd29b0391e117422),(4,0x3523222,0x506122f4002148fe6a1b6120eff431868b67229f4291b3621387fe4106426),(4,0x53332313,0x6db041b19f4128b0f3d1b010d21d7d153078f6c2bb6ddc49f7002b2f20c36de2),(4,0x35251505,0x100b1fd89b729a646d8a209014d9161790d11836ff2fa84105597a32),(1,0x55,0x21bd35832)]),(3675784,[(4,0x30201000,0x9c986e1360dd3e8d501ff37b0446cc231c800392faa9b349a1f00bb0eb042),(4,0x21110160,0xd80145f9930000653e290d001b2126c192bdeac2652686a0124f41a6d82),(4,0x12026131,0x55ac860db6cd285d1cc430b4e4f1c579b0210cd4db23037a62),(4,0x3623222,0xb2a2c7e876adae81445be9a606b59a8726de3fa08687e84a46db9300b87fc2),(4,0x63332313,0x436f8100298e107a6dbc205c734d5360f0d8b282536c1b0c8f61ca),(4,0x36261606,0x990549bd34f30041a0f163e1db0db42005fa1f8a6000ec3ccc354c0d8fe7dd8593e00caafe5e),(1,0x66,0xc36d998031079a)]),(3716744,[(4,0x30201000,0x30e4ce86646043fefd23005cb8a02184e96d3523011a7bd12f73a66de066436a0c99a),(4,0x21110160,0xc0f0d800d9bb02641be445066dda4830360016afc5360014a7d28c0651b466),(4,0x12026131,0x611c09383f6e9b6ec46dda4cfe0289bb05623136de334d16da2),(4,0x3623222,0xa04a3e00f67a80188445f6edb0cadc0170f94166c00c77f4981681b463140c9283630b71fb86),(4,0x63332313,0x130008ebf336d5e465fe63d0e0267f002e7f364501ed79ea0c6db6536ed36dba),(4,0x36261606,0xd83527d9899f8029efa31c45803e4e405b6dbf48db646db326d8c02b66c02),(1,0x66,0x6ac68de919a)]),(3585672,[(4,0x30201000,0x475b041e9b6d16c31fa3a1a204345a6298d217002457420407ed8a),(4,0x21110150,0x1371257d04fedb68899b46d42000623e698096330e376e21900871c3c003a8fa6),(4,0x12025131,0xa8fdc0d20f19904db0dbcae94cb15bc878639e41b3cc083ce8236d82),(4,0x3523222,0x186d809a98246f0829200c47b094853a31981c496ec2b26c0045a7ea0c2303db2),(4,0x53332313,0x302b071bedb34c406700405bb107a43c0011c3c5e6c00685f064772045c34706c005defba),(4,0x35251505,0x46d8db7091839f1fdc46f5c9b33486b3626c3defbe836),(1,0x55,0xa30dc1c4e5b496)]),(3688072,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g12ok : ∀ e ∈ c9g12, c9valid e = true := c9good c9g12
abbrev c9g13 : List ExplicitEntry := [(3229320,[(4,0x30201000,0x5b1346690d02a1069a0333000450f8d68136cfec739b6f9b0378c68160125f44360094c7ca),(4,0x21110140,0x500e7f1a8530862f989b57800813e940fb0c1a6fcb53602183b064c03fbd084862),(4,0x12024131,0x20041cfd1384f6c5305cc3b1a18372f9b7a60837f41447a21836),(4,0x3423222,0x10c10c3e884c002a2fea9b62300527ecd993cc3048627dda191e8013637a22ee60088b639e),(4,0x43332313,0x1b6edb6db6620062bd0cb281240102b4765631fa077f36c12007ededb2),(4,0x34241404,0xa26b006b4c9028a1ba4d807c23f74a0dec79b0a2cd400d800e9fd59180a8bb028acb992),(1,0x44,0x94298262)]),(3327624,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g13ok : ∀ e ∈ c9g13, c9valid e = true := c9good c9g13
set_option maxRecDepth 50000 in
def c9rows : List ExplicitEntry := (((c9g0 ++ (c9g1 ++ c9g2)) ++ ((c9g3 ++ c9g4) ++ (c9g5 ++ c9g6))) ++ ((c9g7 ++ (c9g8 ++ c9g9)) ++ ((c9g10 ++ c9g11) ++ (c9g12 ++ c9g13))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 17)
    (selected : c9mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1)
    (hrange : 3543010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6140110) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=8) (cut:=7) (depth:=2)
    (prefMode:=c9pref) (by decide) c9rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c9g0ok (goodAppend c9g1ok c9g2ok)) (goodAppend (goodAppend c9g3ok c9g4ok) (goodAppend c9g5ok c9g6ok))) (goodAppend (goodAppend c9g7ok (goodAppend c9g8ok c9g9ok)) (goodAppend (goodAppend c9g10ok c9g11ok) (goodAppend c9g12ok c9g13ok)))) hp hl selected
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
def c10pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (3543010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6140110))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(3571712,[(1,0x987,0x60836f0008e8e884c004b185f6e)]),(3686400,[(4,0x907986984980,0x436db05b618b46d40961cf2c00b19e83203416f769600362e10000037a3ecdb6e1e243b46ae50003fbc0009279096),(4,0x87977967947,0xc1549fb54d820485b0e10400006403e2902190a87ea1ecd818bb67e0f6c4b146e4334db0003347c8e21e75800227ec32),(4,0x887787687487,0x10b6a0000c3efe260b17e1a822405e8b80060b7282c60206d1bff24db600052cef6263c7e637a3a61ebcc00020f7a04da00f7b1ec02)]),(3325952,[(4,0x907985984980,0x1400a0bbef99a027c630016c4ca024d9b0796b2805483158de70001137a0d2dc5900003d2df2a60001973d10801aeb45f148c0dc004c7a22),(4,0x87977957947,0x3035a696d8027ddc0002c33c8311448e013656a065edf8004be1f84db051fefe8c5072005ce8da12300040fa4ba600396defb6),(4,0x887787587487,0xdb05ff327e69807b06a0e94300f4dec061b6ae6153af41341b000b77ffb36db26ce3cfd1b06)]),(3573248,[(4,0x907985983980,0x1b6005e5d350c1ba906b1b09800160fa852161b700027dbf7650db32360037f7b487f9b4004dee1a851b6db46),(4,0x87977957937,0x303bd16005be68c9904799263ae43783e84c01b1ac0001bde94d885deda8402dc3a09200593ed136279e57da056),(4,0x887787587387,0x6b8afd0cdb009ba5f04c12c7b172360e85098e000fb3d18a805856c0b31a4b3906c42590dfa)]),(3585536,[(4,0x907985983980,0x10db0663347fd1b600757d3f368135a39ff0e61118ac0007fdda04498bdc0067fb801b003257b6a886db6e6c36a2c8bfce),(4,0x87977957937,0x436dcc0607e000176fd8b9822df21f1b40283a4fa3d3105e380028e7400904fa5b6014c005348f750db0754170000883b80a),(4,0x887787587387,0xd80da3b9f42d879934db6292c1d00033a43df3c2dc300b6cc00042ed182d803b11a80a2c7c07e321a1398e5d08750a6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(3687936,[(4,0x960940930900,0x60d1d9f700000a23c9d38be8001d47b6ec8c0da63db448dbb64036ff01bdefbf99a6c5360baede6212c7810895a82a),(4,0x680480380080,0x34051980e8e620001919faa080477bc005e07d879b65028fb77ec053032ae8b73618d7593900000332ff48cf22e6a0c161a00414d6006),(4,0x943933903880,0xd800216f621664303a955e84c4300527fb33600b934a4d814aed5fcc595810264314d9ef778021ddf21a6b9afc00dd8742a),(4,0x483383083963,0x1402bfa4bed112c7304b6cfa002d100fe2b66d00167fb64a4cc028de664697c2bcf54dba8d8003c3bfb6),(4,0x934904883683,0x1059b68c990633fa7a05901347d81650000223cf8a6d9a436d684cd81f0007b5efd32d91f0001877ed8b52f90db36),(4,0x384084964944,0x5183a016c0338f3c7db02e1f800222d1cdb6ed39b3e28b1e41baa93c00316efd4db76f444002e700006b9e822),(4,0x906884684484,0x1a836ad853704586000773ec9d3601f350f7e6801cc1dbd1a65e592f40303bb682c8de28173332fb2),(4,0x86966946936,0x5184e68600ec0e88e6db00042a0fb18d439b04432802c185faf6dd10c0091dd04b1d1ee00718b7006),(4,0x886686486386,0x581b3236c024afa3a91b0747468c91b78918003dd2bdd9b71aafe1b4c4c97d7c0051ae4323621a35ddc5a0a),(4,0x607407307007,0x6db0000c5b7a08add0dc33852c91ca04330ec20016d9a528c022a0e8a4a38e0e84803fba807ccef00007b1f82),(4,0x437337037707,0x3b0e86c0a1805e0b90a4802d3be000102bcd208d120486b840c6c9e2fe43f4da292f121a800c60f0069c5800028c78a),(4,0x347047737637,0x93187427803e4f6ecdb74ec060dcc92381111bd1eb805e369c9b60253cb90d26cde),(4,0x67747647447,0x36db91000228ff58841db17f0000f03e82323c4db6f95636820d880ece00226e743a6c296df6cd67096),(4,0x767667467367,0x80293f70886003f4ef6c1cda30ef797d106041ee480c14db7e23608ad3f0005a67f8a8002db3fefe),(4,0x677477377077,0x2300007b1f9b1172c86c123074dc53d81811d30019fe829a04812f504362b855d1ad309bff75025b6d92),(1,0x777,0x46000bc47b2db66)]),(3327488,[(4,0x950940930900,0x61800eb780007cde0609c8f649c11f61e6e16e8021e59b16a838225ad34c0810c878c436c00234d1f2040d9064dcd97d80a),(4,0x580480380080,0x108ecd84e8db93d10800040f7d1b0001978fb260c8778007254f45b6d8001313f5e6c57d5180013e0d846d26aad806),(4,0x943933903880,0x320b5626100000109fb1180b37e669b00a8b4fdd934a60046068c55828000683ed940a25f374c0567f6000074feab0315c009ab9b06),(4,0x483383083953,0x1203001a8b8f04fa4c03f6e0002c77e4e802a8f6dcd8014237ed3007ebb0f6d81f80ffa19237a40004acfca),(4,0x934904883583,0x184f47ef6246115a6f628206018556c51b6000b720f94a0009a1beadb6d11001a87b8580dc0d8000c466a02e),(4,0x384084954944,0x87d700639e6e6d8001517c53603263b0ac2f6790629b605ac360005cc9d1c5c6d000a31d08ca0120e7000d6068c4d8191898000779a2a),(4,0x905884584484,0x260006887c9b05c0011a778bf11b78427b7f0018bf4e4dc0dd9d1745b6c8298013cec20b10db64e),(4,0x85955945935,0xc0481e00044fe44008843f44db0c581d2f99860d06f800a553a0a600f87dd0c0008bbd9b30070b6000281d84730341b8004c1ec0a),(4,0x885585485385,0x13000b99f624c22983de8304c4a462e003077615c751a3000a85ef530172e4356d81399f45a6c6e45c83241b00016b9792),(4,0x507407307007,0xcacd749762466e800034efd63ea6e00074af74a0a0000316ff2221d000ee6ff36c3e612c0005a9ba05200b4ef8000084bcd200153fdc2),(4,0x437337037707,0xdb6dcd81872f66e608046001529b82336d8340179327b12a011148c0007eee82e84679e6c4708073e8f46a),(4,0x347047737537,0x206fbfb6f4d8000d8bd9a61808d4fb64203d3e4006d962bf91001597800087fa21ccf72274708206d54041df27d9a),(4,0x57747547447,0xc099b21d3c4006a0efe1305f56003f4600006b9d181fff94000669efb4db6076096df8c80eedf43000015df9a23689fd34601ba),(4,0x757557457357,0x85fc0000968f2584ad740000b697c110050c30004e6b474201faf6007627bdc26db6c16c004a1f64400045dfcd4001176000455a1a),(4,0x577477377077,0x6d801ec62fc9887ef6a8d03c0274db83236c1293ed1da41803ac8c0002a6f082cc4353d41da60b23c0002723e8c3a5600cc7c822),(1,0x777,0xc449f0001656f66682351b8001a3f21da)]),(3678336,[(4,0x907986982980,0x160c0504af69b1d9ebe0000581e0e6ca00002b2f536007e2b8000169f9b2400033fdec160fc3982340691727523d02300004837ca),(4,0x87977967927,0x1207a0db1360010bbfd366abcf0009c3e92568d1dfa182db012479981268132503a8d9054437cd5e),(4,0x887787687287,0xdb00096f79a0a13d0ed299ce6000484bbec460001a4bf35362b6c040a2efe14d59d58d1d181c13d8a)]),(3162240,[(4,0x907984982980,0x18110f6ba017ff800419b0d9461eb6c058ce6089a126c46c136db54d804a7f62d181337d8a),(4,0x87977947927,0xd81a36ca79060c3d3f7fc4c8037bee748c01493dfa6db0000469f03d75b0d9223047cb577100221f6e5e),(4,0x887787487287,0x323780bb8277ee2000829e891865a7727996071b46af0a31af80069627d4f4538f000a8b800016af1a803876a0e6ca4d5bb0ce)]),(3588224,[(4,0x950940920900,0x118001137ecc2a387b3d9fa00362f513001120f939b600996781b003c53ecd2662065cd5e),(4,0x580480280080,0x61b3868f9dcc089385a4018ba60012d79e8402cebb00031a0e54f1053fb0000a1384c8de29b2ffd9fa012006f401e8e),(4,0x942922902880,0x6ec1964283b38cc078af0a237c6c013b5f64d98a28c0026275b07d430060470000351e4520dbd1400c25bde2),(4,0x482282082952,0x1b6cc218000f677a2640fc17e0007bbc68171fc0023be0000599b04f886dcb6c67dfeae173a27804b7f5adb6000140fe2),(4,0x924904882582,0x4b7a8f40004753fa1b6000d023e5b65696f20e5c6dfd0db6482e4cc1808006cc73a53de001c5a7bd4db0000d507a2),(4,0x284084954944,0x436c6db06c5e7d894c05e1d08c0bcf9b7483a8d4005c360f62300e1d98526d8040587c4c39039b46),(4,0x905884584484,0xdb6d8f17ceb4a203a7f00117682f30c3a7a4fd0c9110e8de2460066ffdd65125d04900135afb8236001d3ef92),(4,0x85955945925,0x240d41c7a6ce436829e61dca5d25e006a75de6c019ff800035a7aa6c0513710f3474000043cbf586dfc0027175fc6100666019812),(4,0x885585485285,0x42760400e6021606c374d8013ef98c0067f7b9446002531ec60851b0c14d02236d89df6730c501fe),(4,0x507407207007,0x40084d71118008e53c1286e9a186919700002f0f9a6c03fe70007bbf2ad80474f444800968ed36861967800d408732),(4,0x427227027707,0x304fef6cc4c1a0039fc7b29b00001f8f336027de436a9b0be0b19821c1805ada356201c9fb6c0d80ba11fe1e),(4,0x247047727527,0x1b014f5dfb115b9b64f8389e001643fd48857ce7b518320820b0c0009b6395490c51b95fcc40009a3afd188a49a396),(4,0x57747547447,0x3084d86a306c000419feb71d926700026b71b6d80006353c536cdf20008d3b5e6c0c6ff8f3230024fbed92),(4,0x757557457257,0x6c14a3c003bb76a9aa280000a97ec08180013efc99828ae685c3f2080495d872260727ede9ba0031f3b00002cfe06),(4,0x577477277077,0xd1fc011eb9a1a7c936dda61805bf7f70f9022b780107fc0d8002d9f54800be9ec598340bb5e),(1,0x777,0x983db0260015617aa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(3671168,[(4,0x907986982980,0x1360001b17b8a003e2fd0900b5746a600ae5cc0cd86d9cdcd8b5ae643746153c023f560000cebd45830013fd77aa),(4,0x87977967927,0x1606f421b9432a3c03d6fbdcadef0000755ed126f4c0b0bfb94801b03c0003b67b99180002e37ba),(4,0x887787687287,0xda488d1a5c6a6e9141bb30c000a8abc19004e125fa5b601aa0ed723005c6f89db05162e00028de16)]),(3581056,[(4,0x907985982980,0x149f3020651c281bf68d92403733fb458284c011268c9985535743630565fa314c3af56003200c862e6c002defaa),(4,0x87977957927,0x6d8040619f45b60008ddeccdb60838dd70196ed0334d9d7bf3e8f236d82602513e00079fb0c810e7fa83b6),(4,0x887787587287,0xcab800400e0000947c1b6c19b6237a5bc66d80190d7c1300653800207d8b5b600002aef76701766de464d0fc000c275f36)]),(3294336,[(4,0x907984982980,0x3004fc7df2925a00aa3e4f1620c547801329ed5b08bff67f2920db450092aa61f4cc00cfbe28804bcdb2),(4,0x87977947927,0x10a36f0000173fd1b6d9336de2d849a2a9f7481a1c6000871b14a0060bba84b918109ec1e06cdef8d1b06),(4,0x887787487287,0x6db04d55e02345e04d8a32e678046db54db027fb0f70b1f46d8ad9419982b55a852)]),(3679872,[(4,0x960930920900,0x402d61a394c0e04c00222e94d80631fb30c0001c4fcdd004cb3d92828bb1c00026168ac6cbe802146fbf73608abdfa),(4,0x680380280080,0x9b09e6f372a6db076d8000f6d7d3c3f0c8000e901ff218d2f46dca6a1b918adf174a),(4,0x932922902880,0xdbcdd00f3056a7736ccc0a22edf10901b35b000815ef848bed8d31a0598734d805a28ef1086dca),(4,0x382282082962,0xdb0623eed28db006a69bf9500b57f0001992ff36d882c11fadcdbb10000bdd7da5008e0f436240027f742),(4,0x923903882682,0x303a8c00903507410db542000e7eff63028af68e28360884190c11003686c0002ad741b003537792),(4,0x283083963933,0x81b4fb001f51d0f0460000c24fa4c0396f000690e66218a60d2ba3180cdf7efdc80b89edd0ed1a800028c7a2),(4,0x906883683383,0x43b73708be4e018478bc4f0658e7226c01cfbdf3b6d06a408f4624c000362f336c00288bdea),(4,0x86966936926,0x11b6e982888e24db0004d6f1305fcfc2f36000a35f74c05483e44507261e8fc8000704779a),(4,0x886686386286,0xd988f9c001619d0d8a773f400008f9e8c400fd780000a13e6b28354c24c060015f3e630537e1534d4bb60006929d6fb2132b8e6c22),(4,0x607307207007,0x130008efef4db63c979b7d14d6110510b9483745802ce9c48860f438a9ea6d8004c847ed1085865f49723e6),(4,0x327227027707,0x2501cc2e5cdcd8002befd988c00011ffabb0190ed1b9412f68d91a00fb5b8386200087c5ecb69e2),(4,0x237037727627,0x2606c0005b3dee4c011c7e76500069dec8d83ff78019d73bed9180194e9e6147321ea6db166dc2),(4,0x67737637337,0x8e5202d9bf0005dbc09b8c52600795a6c006bf1fd94c0043fbf4597aeb90dab113ec0002a07a060013ff12),(4,0x767667367267,0x6014b7c0066ae000049dd04706001298f54d80a7ce0005dbe624180006527ba4614ead1c88bb80451ac0002fef0a9813f6dca608cadd14e),(4,0x677377277077,0x46d89922b2d8649b7c98636d41b04c5388b7095201ea7e001ca3a63800449ed8a),(1,0x777,0x50c01bd7beab61c6137be4e)]),(3163776,[(4,0x940930920900,0x1b6c00171bf97b0f9db0011fba6a6db6ecd8006ac7ba41b56e6a983eb9e0017763434cd1e3801fe1b10b6c055bd74a),(4,0x480380280080,0x1b6c5b24a0e8f12328815a3d800a0c02af177ba418021ff6ed0082618004ae7b9b705a9bbc0b04b8170a),(4,0x932922902880,0x188b1e706da94e66542dbd83310db70c0db7e9b60040ffb2360166c74a6d80003093dd6cbb17c0035739d2),(4,0x382282082942,0x500cdaf8000aa3f06000260be2982ad700181f79436fde6db6d0db6e9b6e8f463479b26),(4,0x923903882482,0x36ce4955ee02101f8087467e8e482192ce4fa9b6c000d0bdec9b001f14f7390226e7ee6c008b7e7b14000b2fbf26),(4,0x283083943933,0xc0c0ec00187f3b26563a5e80a6047869efcdb76a40b983a36e4a0db299543a526c2c7f2bf288003a8f86),(4,0x904883483383,0x30607dff21aa4038b42ffecc436cdb6dbb2100009d7c5b6dd33783b3ffacf11db0ec18a),(4,0x84944934924,0x86065de66cc36f1d600b4fde9802a5f80026dcbc130133f3a36ce001eefb70d3602d9f46034323e16),(4,0x884484384284,0x101387802a8bdf8a9800f304f8a218005093db1240069a8600006f7d699d14b800013ebe1d0069defd360955e001a6f7ec82b9e361da),(4,0x407307207007,0x60e90e7ab60002087db37244211dbb9db06af79922289c00b4fb9b602b3f5b10c00df7fab6db4678b21da),(4,0x327227027707,0x4db5d48ec000593981086d9a62eda6618b60081bff52360009bc5f26c1c32c00263e6e5236c5cc4c6ffe84a),(4,0x237037727427,0x1000807fe046001f5b6f5449ac200011f89e8500191e82880de230008b1cc01b600164fb6c8c1807ecf61bbe4082bdc8e),(4,0x47737437337,0xdec2c0169742ce7935000014ffe10805331efff9b0b3a7122364b09b0f09b1a6f4e8421c2a5c1cdb86),(4,0x747447347247,0x86da240a0000dfc5fa7e6d803849fbe446006e6e17989e4bc002387ac4030a5f00003b6fc650dbd6d9c56d600102df22),(4,0x477377277077,0xdb6c0174ed3dd654f8f3c7360038ff748b93e0e0278e86c2986020173348064dc00130af064c009cedf30821a5071af52),(1,0x777,0x4002b13ebdd208e60000a95f96)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(3262080,[(4,0x940930920900,0x1b6001298f86d8037d9fba3796436e4db600573f3cda6001277c9ecada4de00012b9d4c430003abf320105315f36),(4,0x480380280080,0x680a0f8f000034ecc08db43adf8bb149b03c19ffda800074ffb39b8caf6b8cd8813a22a76180ff0fc38003d7af5103186c013cad19e),(4,0x932922902880,0x801727b22320d39780004ebf2b23007fbd918a905cc054dae3819d218284610005173f8240022f36782),(4,0x382282082942,0xd8088e743131fb3c01f86e173c608bdd0e0db0012e3e93600081cfa4d807c59c00015cbad300f6bcab6068d69ee),(4,0x923903882482,0xc8624cd7dc04c019e7b848006504f211a4781cc10408421b6e9908356d1800b47ff33edb0409566f46),(4,0x283083943933,0x34048bc34044009e5b6051a07e6c0068c43c5cd8024bec799c02e8d41b37360529d89ec161000220faa),(4,0x904883483383,0xdb6c521b0d56e08fb2a1800ae9bcd33d06b21b15841e7377605ceded1300ead78cd829d9c6d0de),(4,0x84944934924,0xc360002e6fa8ef473f749b14c01192fd0e5cd800493edb93603a2f600021f1daa6003125f16800bdf752),(4,0x884484384284,0x12e3801184fc0dc811a6f6000b80e618e9b0000726789c3b783a3a4d0447b39b0ffbc003f4fb230054bd1b1a818ae5f982),(4,0x407307207007,0x9b31be36e648280305eb4db64f60301f2236cb90000f54af92661b2e0027a7dae6db54c11da9b486),(4,0x327227027707,0x1b01da5ce0db053c13000177bc0963d80a31ce5e21b6e85adc00cbcf6dcd8017127d54c003917f4403443bc78a),(4,0x237037727427,0x306e16c010a5df6520d800596f10a060192f83f6f2bdd70003259e460fef9c26c63a7b6986c006a41f66),(4,0x47737437337,0x20bdff6d81803707000197789e6d8065adf911821e9a3045a3c03b9e232000378bc9298e80054e9ec05be7000937fda),(4,0x747447347247,0x2000e9b8000aa9c0129b98000414f87e6d83990ef4b6db001a8127f263275ed8adb0001730ff3383d15ba1f1941a2),(4,0x477377277077,0x46c00aacfc96c00356f144015be727b07dbc002b47f4710008a17d93573ad5c0a862de4f00068ffb36db2),(1,0x777,0x2223f7002225ccc8c00247b7da)]),(3589760,[(4,0x400300200000,0x812347eede281bd463b1e0009ef7f9db00011a7b21b4e400037efe0d8006f65f69300d87d05cb8224c86c1e),(4,0x320220020500,0x10c04293fd1b07f7e62a6c07f63d5f8b40000915f373600647d46d802177800011dfc198126bd80044c7fecd896717c00011ff22),(4,0x230030520420,0x286c000829e4e80968d101ea6c009a4f450005403f985ada0000517e8b6d9d0c11cc002e3bee0e64c01d1743f6),(4,0x40530430330,0xa1800250fba400a03af266c9b98fdab0361fba680c939b0f1d5800bcf919b6de9b0000bb7d92),(4,0x540440340240,0x1b4048a5fa04c99b0f510089f9b44c28ec0000c577ca6da55db0002d9cc0d2133901b0f136c0015dfe1809ab21c2),(4,0x450350250050,0x1436003f6be44601dbfde29b600005f3ed0db74d010ff32443609b6e19813d4fd80002ee71a),(4,0x302202002550,0x183641427803543fa49b626d3886f5327f65001316b67b61000688c78a60078de00046ef174d81ec72),(4,0x222022502402,0x249e00709e0001737e5db2a353a0a500b92703f8306c003c1c78a686da86003cdfb066d8925becc3d9b0612958000229739400ee67edb3e),(4,0x32522422322,0x18b9db001d3f39b6001c8e0f16d80a38cf769855ac013d743604001cd0e07040c0a45fe7a336012f0f0000461f97415697d9f56),(4,0x532432332232,0x3dbb00425d06655dd183361b7fed42a2f0008f167ca9b600497fb179f5b460000419f69b61e0b6f7a1449a0007a3fd2),(4,0x442342242042,0x94fcdaa4300207e15b025fb000bf7219136016eecffd201021e0046ae7fc3611ef9adf26506815b2d3a849f7300a6becf06),(4,0x352252052542,0x102785f02c043e3d926df388002be7e6cc30e34536c000d4b1eea0abbc01f28f319000017cfaa),(4,0x203003552452,0x205387e007fa9df26daa8808474332302acbe073b79b00503c26dbe718360007acfa3995b607a1da),(4,0x23503403303,0x86031073f36c02319fc9302f7743f320ad59ee04c9c2fc003c6d04d8815b33bc9241612d0048043e2e),(4,0x523423323223,0xda80bb9af8000cfed2d21b0665db80001ab76b040c0224e7094807028d3b0d54300167d7929a36d8000b9bfc900b160fd82),(4,0x433333233033,0x11b79b04003c0da2a6d927b98bc46d800470fc24340c1886dba68d009663c0001357ca),(4,0x343243043533,0x8a0d921b6cafd55f1c4da001b470007ebb186c632548fe2907e2b8018d9b0e228669b6da28dbf6),(4,0x253053543443,0x13c1002112cbc19102998f8601b880000955e4e2333092fc83743c9fc00bd060000c41fe625eec006d5e76e),(4,0x4553453353,0x136dcd8016b0f94a053728e98a00648f68a221bdff4e61810d8005607783c517c0002c37f0db04752f8fcbe),(4,0x504404304204,0x10479b036c076b5e00005c4f866036cc0043fa090069061f836da09135839c6189eec980009efd0d36c8bf4b2385b6d9a),(4,0x424324224024,0xdb4b1e9ee36c017b3be14db642c57b60ee951a2a6d432c9b979f400b6f54638dc00493c8462567f000a95d1a2),(4,0x334234034524,0xc21bf64df4d030c7b6000d07ffa4db6de180e7cc0015476180ff31044e0002ca7abceedd8001aa1ffa6c0e0af85600946752),(4,0x244044534434,0x24e1a86c5db4d1a3330f24c019abd0d84d5804b1981a1723d000055af766c1984f80022b371a6d6b3db98b84e3f00341c0fda),(4,0x54544444344,0x28602a073ee894203e5c86fd990c13006427c2a83180653c09bd00b416660c8adab0025ae8d530b9f4036dda),(4,0x554454354254,0x5036ccdb008551ca9b01a43610436c006c19e4c9b002ec4fec889e6db191b792f291a786ba4682e),(4,0x405305205005,0x6461460033030810436c006131f9350c926043fedd3fc52b1c0003347ea6c2064304f03d8066c00432f0000204f92489fa1da),(4,0x325225025505,0x831919de736dcbe62610d18202759e814d813b2d6f47b6d839b600012d7e0c57cf6001ab8e16),(4,0x235035525425,0xc98e8000d43f1480c7607433240c1cc13dddc484003d8ce8536004443c0000a7fea88002877dd047bec00016afd92),(4,0x45535435335,0xc0222f6e051bb0c0093cfd94003bb7bb660003e287821000d9435f84c0001577f398159fbcdb032eee607ae),(4,0x545445345245,0x4c164330ff1d562e0c2732fb44c24f5800f17d6d03fc34600041bf29824bfc00de5f7c0c069ff7af0c1b7ab6dbf6),(4,0x455355255055,0x6f04f98780005fcec72db000617ea9b000106fa330c351f6d1fb84000ec90fc5d002ea5ed9426db0047fce08dbd6),(1,0x555,0x361162eed20d80015478a)]),(3670024,[(4,0x907986981980,0x5dde0220f34363570ef394d9f287c0017279cd8001313f64c5780470730610c0009d9e89a08cf37ccc2dc34f2a),(4,0x87977967917,0x8002a23d4db40a601faee4a596602c8fae87edb6f9cdc6d596a08a86d8a),(4,0x887787687187,0x6d8006effe4c0a9d99842a0196fbd2501a94dcf2a5b186007297432860689980050b76094836d83c0321b36)]),(3194888,[(4,0x907984981980,0x6834c6c009ab00020dd854a00f06ba1f88010b55e891831f4d1d3506c02dc89f466d800129bdd416ed802d6e56),(4,0x87977947917,0x28600157df2b83bcab000e67b8d020008a4600030bf72c2f46611a0220e001e76906c00518c0002edff4c2cfb701b008a5ed8a),(4,0x887787487187,0x1b642305f9cdd86543356b5f80db0000c07e2ce8061e18cc149113d0c54402b69ff40c58fb17b60e)]),(3293192,[(4,0x907984981980,0x3c97563a1f8400004d6f24d80abbbcc6db6c1310e82aef607b4078511c9843a3d1aa),(4,0x87977947917,0x261a8670005cbc68497e50002580bf49b6e634f1a0a6e4060decd18185286005e7e7736db74db36),(4,0x887787487187,0x1b6c006a9fe91b7e9b725060135a4ff4653f9b930256099fa980bd35b146c4bd4f99a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(3707400,[(4,0x907986981980,0xc0378b0010a7a120c003ddc000324fc6903147760cc46390da2633efe6e96017f70004d4e24167e8c0195e2f89b0024c2faa),(4,0x87977967917,0x1e47a9f5060db600051afa260729bcedb6406ef0006c0e945abb0c4e1121b0c6db6e8435c6d8629acd7e06),(4,0x887787687187,0x31d36e00055ef7200407c00062bc69b000298fd986d807091c6901ec8c0059bf226dbf49bf44d5ec029087bb6)]),(3576328,[(4,0x907985981980,0x13010cd89fa6db000b61f64cb0325e6a9d0ca639a87b0ecd8280dc0f274d9b36017cd4fe1b0749b8002fa712),(4,0x87977957917,0x86da102309800be5e6ce6201c991fb0ca8001ba09e2ac18001aefb1790db0443609a5d37e1802bbf000bb37a2),(4,0x887787587187,0x6ad23e6200e6eec29b0096af4b9b607ebff3043503bd570e70cc839b63007fde816)]),(3162632,[(4,0x907984981980,0x1002fff000477e894804eb90dba6d552ed5e409b3c014273c660792e4806060a2fc0086e2f6660c83500001a05e4e12f9bc00081cf06),(4,0x87977947917,0x36d8907e7c86db1e5e136119b0209fe0583e4c0131ea1ef92037ffd9812c12d8f6000596fc9cc2a4c730076db86),(4,0x887787487187,0x8106fb646db648a0005c36fe1450100176000230f127a6581a83914af4000cf83c93680d8050c12fa6)]),(3588616,[(4,0x950940910900,0x1300129ef241000552c0ff560d89b005dcf30f446da18fe09c000fac7d93014a78000bcfec61858abaf0a),(4,0x580480180080,0x20004853d0db6000266f26218216aaf46adb366c00983f921036e146033c7a2b446c07d69cf92),(4,0x941911901880,0xc1597efd21b6c92a1c86d8c256781c2837f748db407e321926db035d827f260cb7d82),(4,0x481181081951,0x4dc6ffd41fb1735e50508600ee37fb750da980e6ee300a50c1f324f7ac39f3c00257f62),(4,0x914904881581,0x40175d8001066a0c46c000164fa2a1b6027b6ff4661fe016bb639c725ca000012b5fc89efd18000da7d5ce06466f39b6dba),(4,0x184084954944,0x4c511e562c667894000124fba501091bb80ac7121800abbd82512036e238095d7b850c1b6c96c69e71c8e),(4,0x905884584484,0xe0001327ecb013d5eed2dfc206d93b0d0bd8b4d800f17e841389bda32600165bcd50fe8000eadfd2),(4,0x85955945915,0x43000d82f650db575046c9409cc03a463ecfa6016b7bb36d9b237a91bd6),(4,0x885585485185,0xdb0348ffdf88c912001a03c004dfefd25496c3c4607c81c1806c512131c756c785cd80260f768800217d8000260fd901fe),(4,0x507407107007,0x13726cd953e24c8399892311a71e1641048b000593ce98319fed54db2621b26),(4,0x417117017707,0x8ca73466a60145bef729b03afb7214001c17bee8a9ed0009b7a7d1b6e10588c016ff3830545fdb46),(4,0x147047717517,0x40c1099f89ab45158109f3a26e536d99b0004b1e0931a4e0e8691b06),(4,0x57747547447,0xaa340046d0fdc9baa01e8fa18330187c66128ff7358e990e65b01d698004acf4a4df8873132e6f12),(4,0x757557457157,0xa001993ccfa0db44c032806c536da4b31bc09b0051b7d0db6f14a1d2822d34f68e),(4,0x577477177077,0x1004aaffccdb150177b840d16c00f8347834838211376ee137be4011f4cd84622806c3a534011bd6),(1,0x777,0x2374b70e)]),(3671560,[(4,0x960930910900,0x28232241b24db6898c388c9181e9726f07c800602c3c1c758c058ad8e3048ae003d371a),(4,0x680380180080,0x802007426db00071df609190043159c4db6c5cca0ccc5043002c7e6e9a786081988bf980a),(4,0x931911901880,0x1362f936f301109d9b645efb80037f1c246464c291bdb6c5372c6533007e9da051a870005fcf92),(4,0x381181081961,0x6db0025dbf91b04f07d4e507410055ffc44ffcc0874ad72b080207d4191b637d2077b36c00427f4c800bf72182),(4,0x913903881681,0x2304b759bec6dbb36006fafbe4dba4f21039e0000641fa488340016263cde6c041e7b266c02bab07dbe),(4,0x183083963933,0xc371860016f9b060c23507c9b60034c9f86c55f3cdd250d99b08331600021fe7e9b33f7e7600b1400012f7faa),(4,0x906883683383,0x400213f936c005695f9260c1df0004707c1103f821af0bd1585f431b1446b1cc2e7070001667214b83466e),(4,0x86966936916,0x6da340008aabed4d06a9bc62c7b2001910fa90072a7fefd201cebdb9b6002ee77b2),(4,0x886686386186,0x6bb44c004a390d16c001f4fb649acea0c001027be1fdcc0000cebf893b36c00d17bc911bf63d36c42),(4,0x607307107007,0x260428016c74c0002dfeb480f12c003ddd8b286061469c2941a3f27e2141b243032f285e0002a2e9e50005c27c2),(4,0x317117017707,0xd80097efa7c2003565820354d8055ad3935d3869b02a600c77b1212036162bd1984b94401c98d98510456f002d97b052),(4,0x137037717617,0x1b00031b7b95b6664b47d48680e864278e801d66e846ade6010cf8e3236753cc7326c16f2600089fd06da2),(4,0x67737637337,0x400884cfaa606f51712e3efe7000d3b455b610091df73b536c0e1b57c29ed9ee941b049b6e5e40e58068000288f16),(4,0x767667367167,0x306c00bd17a08600e1db10c400617edab418012f17fc9904591df99436db750285e41a9039cd8a),(4,0x677377177077,0x404014f431c0e60038ef839b9b060827e07603e6d520095ce61e6c02397ea566198b9bd231e1802),(1,0x777,0x1b3086c09bf7dca)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(3683848,[(4,0x960930910900,0x3600a75d018307ac18143b8004cdd0628df802a7b9b60e6db249018007c9e0cc4aeb7b93004aad418a),(4,0x680380180080,0x2200a3441ceb155e6004417324a13c010f177998709b64642178cdb6aed9f8661a930177491e06db2),(4,0x931911901880,0x8dfa862b85edfa60558cd28db6c5e50c000216ff202e0dc488c98073e7c4e),(4,0x381181081961,0x64ce8dc1b600fe1dfcf88604bde93e4a0a01a839f3c009d98000493c45007ebe0055f3e0db6db6646db26),(4,0x913903881681,0x6d8017671ec6db349801bf29f0601ce37b464db46537d8608fc346da0c300041efb2),(4,0x183083963933,0x69af0003e9fb8bf5cd8a4dbac0511a36726fcc035273087c33c6b00003ae78ad800b09f16),(4,0x906883683383,0x10c00349bd0db7c9ee549b6a6c00465fddf080010eef604cfce9c00593f494841ff2000109fbb622b4600208ec32),(4,0x86966936916,0x5e5d18ad36d136c0543bda28003d3fb26db60023947f3141e26db2915cf5d26c14a2bd2e),(4,0x886686386186,0x191f1b000bfbe0c400078dfc8c422000f1b8db011ab0f964606db6ee),(4,0x607307107007,0x9daf3134204e9cdb23b59a000db5f287f70604fd5d3e9c9a9d0db210000aff7ca6875f0f474b1eba3c003367faa),(4,0x317117017707,0x43606eb6f39818af800460f8a20098fde1b6dbd5016ffb78230001e8fec98213d41d9b2037690e302a),(4,0x137037717617,0x3d7811c00e6e9b00d99581e369b622dbd7b84d805dbc00143fb19b008a6dec6065de15036cf6dcdb0022b47ea),(4,0x67737637337,0xd817204390da093d161ca0166c00a61ec4c01517edd36c9f76b50e2026c4fa298d01f803d1bc47b6706055d806),(4,0x767667367167,0x18cb270017e1a325840e7b24980f17814eb0006f1a3a4e4d803aafff7a6db9b0599f6192),(4,0x677377177077,0xa10c0266e736006e0fc99b63103a7b9db00df274a6d8a5001087ec2262079ca20010a179a),(1,0x777,0x11d19806)]),(3196424,[(4,0x940930910900,0xc30145bdd027b390db34db6059395da140002eaf68c1f860122e86682b3e74ec3188c0d7b26c19105a00069aaf46),(4,0x480380180080,0x9ab46c313580e45810f3f47a4367c01013c86a61a04db6c8d9f494a6c346c6f3d800a67ccb605a3bd82),(4,0x931911901880,0x61151d1d22000b657e694192827f98a58181a56be7610d160d536005b67ba36005f57da),(4,0x381181081941,0x1436eec41bfe0034a27ca638aee25b636a427123f796008f8e96cd8019c94f7481a2dd8e40db001b03d8a),(4,0x913903881481,0x17d3c015127ba213b60008f23e691b1845c389404353e376db7888c8dbd6),(4,0x183083943933,0x4040b90ff4c0678d814a0d81812d5e418a476dc66a7d76c7336cd6c00b19f46600032d7fa),(4,0x904883483383,0xa37896d801d16c129b559021e4cc000af3b128868736b3af02db49f1a5d8a003bb780006e3f16429b7f00103f12),(4,0x84944934914,0x90902e044d181b0051660003dfe929b6c15ccf6fe4d80f3de5f5475f700241e0f63680f070fc68c30018adead00a57cdaa),(4,0x884484384184,0x40154702db0255835074c0e9af6c90d803aac7f9231b192e311b60c436e56c5419fd08e),(4,0x407307107007,0xd90e5478cc308df3a98737cc4c00790bda261997f0001f3fa1898c3c00099fe1843686d92),(4,0x317117017707,0x3055adc000dffa411b26602dd83901300c0790dd209d6de666d80072f3debcdb00c445f8adb000a9cf8a),(4,0x137037717417,0x8b81c843c4c36000620f6280038fddf09b6c0002fef81b0296de3646990d800d79f60a180cf9bdfa),(4,0x47737437337,0x405dcfdb826dd4f050039a3243000347fdd10da12b5fe1360df4700051bccca19360db26),(4,0x747447347147,0x233d0784e20955a360cdb6a900fd770669300154afa1b01a4bfbb536ea86ce02d7bf45a),(4,0x477377177077,0x86d91b8295d9e2443004cdd8a6d86c43746491831f4e13600545d8c4414e6000bcfe2d80078f7e2),(1,0x777,0x1336a0d800857fd086c00881a7aa)]),(3294728,[(4,0x940930910900,0x36c001302f1202e3179ba46000b47e86d8068b4e1439e74666d9b10ff81e966612de1fca380031df0a),(4,0x480380180080,0x1360037c2ffcc0ae4fd813180285d86a0fef00010979a200d8b9b6e43d58f62b6d913c01a07bc829b6ae),(4,0x931911901880,0x621b53600a587e936c00040ffd98481e0025ef161b2fa33220ae4c6000680cc2130d8002b99e24efb9001dde3b016),(4,0x381181081941,0x207a289b00a1760926d920d8b296590da24000e70fa53001b9df0605e368d9e),(4,0x913903881481,0x130083f8c0ab6d80a04c7cd0c040a73db73129f7801a1abf24802d09ba04e0730304a475a83d403bb7800187f3a6),(4,0x183083943933,0x3836ed360014b7fa998026130c2b954810492e39aa745a00079a3e09819e600455900000a07c54d9a),(4,0x904883483383,0x26d896c683e636d800042ef74dacd07dc8a180279ff76e30502b9b21e261b574f64393668b53742),(4,0x84944934914,0x311a95cccd805349f6c9b1df9dc00074ba1b60157d980b32437e8f936d94f63604ae34430000af3e0e),(4,0x884484384184,0x36c001cafd02000392fa26c57a47c878c0f6160041cf951c33a8002511fe20033fe54dd0057044e41cc4a7776a),(4,0x407307107007,0x24f3c013e07b45b6000e397c9cc0551a21b6e1cdb0034025f4a36db544fdcd8a5337721b0131fc0005e57c2),(4,0x317117017707,0x21b00982b1fe6d826e3dccc98003827f120147143cd28004208fe2000a72de09b6e1f60341c004cf9852),(4,0x137037717417,0x1b4036d438845474689b4ea3008a5ed130104d7bc23092ff00102ff54c01a5b415e0bb4773a),(4,0x47737437337,0x143584b6d8952f314c12db7ba36005afbfae6d9184b46a0e110da077e61de136dca),(4,0x747447347147,0x3cb05f700115ebb41037289ab73a4c0077fd792601fafc446c001e87d1e281800f31fc2600320f68e),(4,0x477377177077,0x10c000fefd1201b47a94db000e9cfc200a73f7eda6c8406d9ed92db0067cef826d82),(1,0x777,0x86c0025eff534ae)]),(3065352,[(4,0x400300100000,0x360034befc5900be5257ba320980383346286ccb14da000646fba3e1e4000d537e0f10c690e00f66263ec376),(4,0x310110010500,0x10db9b6edd4300152bee480655ec9c5cfd03090f6c592c70042fb00013ef811000a99e0f74064f7f6a),(4,0x130030510410,0x361306e8df0ef990d136c0462d73102f4dec91004efbb0820076647c910301aa8d1da6dfa),(4,0x40530430330,0x859b810a69148e02af65000226e00062bc69848ff001a3fb0ccdbc72059f3ef0c3002d9f0001079fe989dff21b00f93d82),(4,0x540440340140,0x33fcc1b64401710bd9330893d1bf720171b98000aaf4f4c5ffe600349db0c70016aa7a16849d9800b7797a980675d816),(4,0x450350150050,0x11b54d85fad1b0288c0025cdf05011fef3176acc1a27e001f49cc5419037fb84c002bbc00240d856),(4,0x301101001550,0x1001c60f99b603e43ef6aa886c3db0008063adb00c59e000f77ad9b4094f40000509f2402ef7000833dccc203f3257dde017fae86),(4,0x111011501401,0x401aaf1ed076972038e9077228301de0b5f44f07806003472b613aad800501b608a0296de885600b22e168008bf800169f32),(4,0x31511411311,0xdc0ffbc39839b64a0357954906c8db209cfc60008bfa5a46c0a8c16faac5033520c04262ff8b6dda),(4,0x531431331131,0x8cb0aedd832556b03608306f00a4d2f720743fb930db01180187379a6d8ba5f03dea18110f800110f92),(4,0x441341141041,0x6c24438009fb416906cd263e063438009bdb909967400207a9ee982597eddb7024e95c6903e8f4e833a8f60006cef0a),(4,0x351151051541,0x9ab73876c5c388e419228bd00240e65b68c08180026af16625a4c00935e604cc135b476b41c726703e),(4,0x103003551451,0x6c00f00e855b6ce6db6650000899fd2283017d037aa200147b3f9a80a7fc83b36d8a),(4,0x13503403303,0x14010324ec63ce6caa3a6ed4d801d71e45836e12327eabc000cb784d800191fc39606c000566fe2c1805e45a6a),(4,0x513413313113,0xe61dc9cfa516a1737ccda6b2c8c4b94694b200017887a2609b1d80043afa11b04fbc1df09803f5ed931954e006ae712),(4,0x433333133033,0x1257c8725200aabf8d213022bd68e5db689831ebb1a6c90c0001dcd7a98228fd82),(4,0x343143043533,0xa22f0022af6a9003b8b000466f5a9819017fcd98289b0a81000735f9136c91d6300ff7200000b93f19000050bf8a),(4,0x153053543443,0xc0056e177ca77d73a300902f5adb1480004d9fa0de5a80055e5f8a3000a5fda2a0c01e21f7ca),(4,0x4553453353,0xc4ff5c00470f370850ed4cba90f47300d1fd88f17638db6c0015df79a6db00212af736003982782),(4,0x504404304104,0x36c82ca30009fe5a126d8859af4c20c901fed8098878000761dea09b0f801094fba4c0450cf68234f6000765bd13666cfb000828e04e0001bf792),(4,0x414314114014,0x299ec00566cfb31088e002d5f611f3719f862d002bbf5006f62ff0b36c00b05fb16478006b61f64db6293207402344803f982a),(4,0x334134034514,0x446474fbb10020e0df484d580887a0c1530fa0936c0aabedca802b13fdb2536c969ca),(4,0x144044534434,0x20010678000509f4543000c25e09b62628cf606c03a24ef54400294e15903df0001ae7b294300011ebc08d8a),(4,0x54544444344,0x86d0048b9f45360574fe7e780ff36df9b985bf22ec639b6407dd6709b6328b2321b350db94534df42),(4,0x554454354154,0x1198b5f1f43f30099bedf29b836de15749b009838d34479f39a1a20e33800a8bd15119320052980049d9832),(4,0x405305105005,0x36df118f40005eb0f54e61d98478868004dec1e8e1e9f400112df6681b70843626dbf6),(4,0x315115015505,0xc3648493e0677bbdea6c02d3be060fd7460002c1ff51856c320e86dd398176f80091bf06c06dc7eb6),(4,0x135035515415,0x6db1204a1e16601937413a000e2d9eecdb15b0001773d14db7e280385b99a),(4,0x45535435335,0x1a001760ec5b342138005cce60ae16bb00e4f639e384f9000024ef24db624d826c800048c7da500239e600045a70a),(4,0x545445345145,0x860df1f90d0402bf2f4876db0000a17f5204da2ec4db00051efe8d800087fe530a3b00059b7d142164004ae1fa2),(4,0x455355155055,0x65aa1bef0c043fc6f911cd863005b670a6c02685bccc864cb0e76e605b668c0db00140fe2),(1,0x555,0xdc292abb9b51a7b80057887b2)]),(3706952,[(4,0x907986981980,0x11980259d4e831ab605cfa73cca0c8a19a6db510002681e49b9a713aee82236de2),(4,0x87977967917,0x6d9a3650151b44b05ea044cb00b3600309bd4401f2650026d92c7193b08302d769012),(4,0x887787687187,0x1b60023dfe5c266d000207f54db6480447ee84a4182f6700227ec6a3f5c005e5e854d87c17bd388dbd6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(3575880,[(4,0x907985981980,0x314580331e8cac0055757bb66db6cc0a5fdb9446d8198648c0575f442600d776c4a),(4,0x87977957917,0x4800b4bf6eec00169fba187f0004cdf8e020cd18a4d094cad1885078c450446d82b0cda5a),(4,0x887787587187,0x803fa7ba36001fafe39804f67c8111b0087a690034c03c03ca0236d53600f87dc24011b7de2)]),(3162184,[(4,0x907984981980,0x86e1b15893ed536e8315e769190793c101821dbe306e1b034ed41d2),(4,0x87977947917,0xa0046c08974dd12e6da01b81469a6d80db3a252921d09232546fce501a10db9b019e9d41aa),(4,0x887787487187,0x360137e8f044000d13e0987c6e003fdd0d521b002cdef76283789182caa47494c2f417614db6dba)]),(3588168,[(4,0x950940910900,0x173f01ffb3a1580de3db248049f7a2163d2cd0df26da19a06761b2730027bdd30db061efb50d6),(4,0x580480180080,0x286f128344d80128fec8d20acdb60c1b534710c0093be81510097bc002e4f54281b36),(4,0x941911901880,0x30c00140fd069ef41ab27462306001d47ba61b9de000da7c04303c956fb22d3e004ecd3c801241a4a),(4,0x481181081951,0x10db2be11d811b6491b502224319804e4fb576db6f93646d92),(4,0x914904881581,0x86db08022dba8314506e997f8f3749860af2bd00b0a6f80465ca006600569fe5236d92),(4,0x184084954944,0xa0db626c08e99f60cd3007bc8f259000071ffce4281c3ed682a4f0d820b986012),(4,0x905884584484,0x5800534f486d8001347c9237c6cd05a9960218091af803e147ed18418941d161ff79ba),(4,0x85955945915,0x107b3b9d080053dfff520c004457c32003f1cc04e36fe00afe684469dcf5393ae437afa00e435fb2),(4,0x885585485185,0x14040080afcd10817c260013368d9300fb5b0c6d02c7bc347793606d85d893417a4654f21cfb6db2),(4,0x507407107007,0x2c819000033ffa080055c6793c47c46a38f47a026c20647803146e90680e000ff9f66644004a064032b426),(4,0x417117017707,0x1b6df086c6ba6bc84a52024bb27218b00a4e7a3930a68bc001e3dec6280e6002bef50d5362b5812),(4,0x147047717517,0x6ca175fa03ac564370f9b60613629b01c1f3d91b003523793323fbb460fb0d91f0010b7b56),(4,0x57747547447,0x6dbb36c00281be8982c56003fbd18dc802bea1fa21a7161dd7214e6005f87f2218006b43fd9b03ec00085dbfae),(4,0x757557457157,0xd8100b3fe8db6fd06bbc82336f950c00f79ffc8679f4109b604032d1d3002fa79a),(4,0x577477177077,0x43051dbd9362043dc3dca05066871e43049b036e9ca23200e9efed55802),(1,0x777,0xc0dceb47643041bff402e)]),(3703368,[(4,0x907986981980,0x281b6ccd80eebe81798842e606df261a5392c20579b0021fd0998425ffb1583f7d800857d39e),(4,0x87977967917,0x30d8005dbed16dbe4e4012b001367a11e064f869e9002c7b90836d302b8a0fc46dc2),(4,0x887787687187,0x10c09b64c62b3a1330495fd90a0ddb3009fcdc254287a9b6e30f0276fba802)]),(3572296,[(4,0x907985981980,0x6597475c0d81adf6d40536c4d81cb8fb34db66238390cd36de85af747a),(4,0x87977957917,0x36f191a24a7e86ca7131742306f7a0a2360ace67a125d76013af904a25ad802719f8a),(4,0x887787587187,0x19008464db3f7121c84b6026a65063286006273d0d804c9ed60067857b4fa2074bb1601bd621a42)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(3674696,[(4,0x907986981980,0x8c013d5a498708fdb24db0b1dcc06141b36d99b6aa6ed1bdfd04a),(4,0x87977967917,0xda8e365014802a1ad429a362e61a8f68c60234b46628243151f8e866),(4,0x887787687187,0xda28bba87b6e91d1ef60ca1820d30013afa0c8ceba838b1668fd1120a6106e4356)]),(3686984,[(4,0x960940910900,0x30a5f4a30c0adee80cc1ff79b1816d9d08902b619bcdb001127f3326b6dc2),(4,0x680480180080,0x18ba4f355b74d33ebf7e9861468da5a6d801221f726015da9fb203fcd923aae87101002),(4,0x941911901880,0xc0939f0011bbdd3000d85a6a3006c6b4f5d843118131cb744a8d832d4ae664280a),(4,0x481181081961,0x120db6712024db136c84e4183e2376ca00d70f46b46da2),(4,0x914904881681,0x55dc00c6cda0d0c1b4d7c82818db641a9285322336db136416),(4,0x184084964944,0x36c001b4fa186c98e259c1037de60248c00d03fe984d1c206c919344010c1a3a),(4,0x906884684484,0x2cf1e62cbac8d2d580637de98b0c63b08391000531fc56d99df1d83505d67a31201076f7ae),(4,0x86966946916,0xc8d8f4611ba4985eb71a436256d34e4d3936ed209ad408db00bb7c80a),(4,0x886686486186,0x88460258f66cc58062004717b767873c0720ca009eeb082526d32c2e96ed825cdedca),(4,0x607407107007,0x880f4368fd2f7f21c94279db4fce861936a34e2f1197414c04bded146c1002),(4,0x417117017707,0x60388f68840671e68cd80dd868c236c84004ffee8c0b47ec1483b189d1cb0f6d7b06),(4,0x147047717617,0x36db26c20dd439980b65a08b9390f48d9ad8082984109b0ac996882003ba5a62),(4,0x67747647447,0x86c2e10568a6093b4689a400c156239017e6db650089f5a1a040435064d79c2),(4,0x767667467167,0xc2f506a9000306fe681bde5029b64c80fe6d9436c926e9143bc81a),(4,0x677477177077,0xd800ca7c81d7321f336df0fb5a1ad997cfa3b6441c208514addaa0439b6bc802),(1,0x777,0x506c9ccc12)]),(3326536,[(4,0x950940910900,0x135022394713ce5d80f87de3a86dbb640c0a6c11dfc0036df42b46da2),(4,0x580480180080,0x100051be2a36dd26c8253238030c68a9867fbdb7c2f9e6db29b223f2d38db76),(4,0x941911901880,0xe0c9d2e803028c6c2a6b063004a7c20979b000833f6d9814d80565fa40c009e76d07a),(4,0x481181081951,0x18368a800a07ddb2062de6a607f7a4a50c0392a69cbcb8b5761536a0561327e004607d2),(4,0x914904881581,0x1915b40d940536db8e17f3c6669a3a49204b09639da05237ec0be),(4,0x184084954944,0x205118404283709b304601be760d50608c368918ea1c6c0230fb46),(4,0x905884584484,0xcebc8003b2af15c5430b41660b2bd81b6e14c0204678105dc1a0b284760dca),(4,0x85955945915,0x11955566e0f87ed64324850391eb01aee8d918a31349a124005027d04ebedb2),(4,0x885585485185,0x1816a3d89b04a96e4014c000df7e16c001f87cb9b33bff980c460b284e9ccc0cccc00396723400892cefe101fe),(4,0x507407107007,0x186b5780065afc6ce0b73456305085366c407c31d153608c36c0db62e),(4,0x417117017707,0x4c00c0ef24abb4343f5cd59800b7be2933040d800297f74da4008de2),(4,0x147047717517,0x304b5c0129f902660a31edab0207cedb62cd422780129ed356db62e21b7c462f0ba3a),(4,0x57747547447,0x491fb76ed303a9b20153709b302c834f29af40281a5b00689c86f5405551a0a),(4,0x757557457157,0x6c0509a126006a4fd336dbab06c59b0201b658213603ab7b10cd83ce69a84a),(4,0x577477177077,0x17a5c83000e09ee46afb7b082d22528fc001aefe9b600409a23097b47aa6e5e2e3390c48db64e),(1,0x777,0x86046374198010c1a0a)]),(3708488,[(4,0x960930910900,0xda4019b0027e72805e80dbd8009c7a8022a8c800140faba06d9a33600bfe1c8138da789692cf1a3a),(4,0x680380180080,0x18ae6d430d0469b0c6d21941c800c0f06a1e210fa1ba4434d3110000647ea9e094db65039b6dca),(4,0x931911901880,0x9b16da9c000c3f4d36cd4c022ad0160dc051763c872201028f4303a19011b868aa2c129900679af436),(4,0x381181081961,0x5a0bc009f7a5186c0a2ddfa7a21b6f04688abdc20966e03cf6b61d939200172bf936d1e),(4,0x913903881681,0x16b68da39483192032661efbe100b436cd5892f8ba0c8dd2500020edfae9064e),(4,0x183083963933,0xc0869fd40cdb6294000c5fdd366860db55b5480607d83d118003e93dde),(4,0x906883683383,0xd8061fa5280a331ac029b7e6d0233e8264149da00300a146828a0043ade42520d804d979096),(4,0x86966936916,0x46005abc83a600d21b1ec802c67080db0857e9aba226c00c57da1b6d9246c0a0d042),(4,0x886686386186,0x9800a36fb130076d800270c2094d858117ed020861b776f44a3d77a05601047daa23773f3280a),(4,0x607307107007,0x1b00628b62561b70fbd4d8007457d1a6e9b60bb97c84986c921164e25a2a9a09a770d847e),(4,0x317117017707,0x1b6de9b6ec204340da740660f50bd008d87cd5300dfb40640003ae79a),(4,0x137037717617,0x348000149fa2d9409980451f401b00acc6fd221b03c1536014201babb34748cb1b0002a1afe303ad3000ec39006),(4,0x67737637337,0x7269c202124b200080fec9330fd6db668c282360a20720a8f61600b93cd4b297a1c2),(4,0x767667367167,0xc03145d1444c19b02495d845b669b1834301945ed59b603dc1fd216c22fefdc2),(4,0x677377177077,0x20a17c5009b04025d056d9068bb1d86b90c00563fe4917df20d49800d6f7fa122f80457e0007c3a0255ee70e),(1,0x777,0xf257007f4ec120529d0d9e)]),(3577416,[(4,0x950930910900,0x237ac8600085df49b00893c0011074a64087ac85dd87421b01c157fe336ed6db64e),(4,0x580380180080,0x50da1903592b000533d1d9b0b0e65002c16d39c83f4db6d9191b3c2003182d04980eef7f47a),(4,0x931911901880,0x828577000503d02646d9a9060871f8001f3692c81767b14005a41d6dca628a9e7bf6a80c8d9a),(4,0x381181081951,0xdb6364e89d8e10c97256e834255f470230c4367c80a6c0cc9b6189b6c1f2dbbb089b6df18371bed06a),(4,0x913903881581,0x20a180509e8169b609825cdcfc737a3a004a023f0f0004cfb41246005abd80664724d8a),(4,0x183083953933,0x181c00b4536c65a7b681d8a13db23c5d4676801349780851d2cc02629a1a306037d2e9afc62bb281b96),(4,0x905883583383,0x1b600da3d3821b70ca0004837e0830c881356746986001773f9186db1300f8527d2),(4,0x85955935915,0x136e6d9c24fc813384517639418c163f384a1b05b6c007673f4f9b6df1865f30839e),(4,0x885585385185,0x23a60011a783e6db63019d721fb6c0560e000b29a21848ba32900441fdd3cc06367452),(4,0x507307107007,0x904409ce40cd3c6400d5b610db70c4934338f41ac0eb7a3b316069941ca1b6252cb1d836),(4,0x317117017707,0x1bf8e8a3666ddfc8298c3b6db6cd427ca300024d7fb886c09035e8af6d8a),(4,0x137037717517,0xcadd5c003a4346086e18ce3f00470f6029b18c016f7080d303a6ed002841bfb0d435cdcc5dabfda211809fda5a),(4,0x57737537337,0x208ddb0fe05d0a982070cc0496b98013600c810f36da6f77eb4d7092701097384a0003e57a2),(4,0x757557357157,0x6c0f67a49018eba13c8d083c303ec0352d1f007dd6c02500098f61d0c91f01bd06b455360a6da2),(4,0x577377177077,0xc81800bcfa15db62943157727908641c139a2a6de36dbb4db6002e4fdcdb283a),(1,0x777,0x26c00208f9b3003cd6f82)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(3163720,[(4,0x940930910900,0x6c569e7940a2044c7907cce69a169e8d5c19892d8c64daa8da30823ec11cc00601cd7902681e08e806),(4,0x480380180080,0x120030ced1124b3f00118798b981871840ec80a85e00285df0b231b6d19b6c0c018ef9016),(4,0x931911901880,0x1128b0810db866c0243fdb830a26e62850366b7401a4f0d835bc1e39ee89040c00340fd2),(4,0x381181081941,0x143146741b044d93c9bf086c90c0dbd0cfb80a6fd04e6c00871fe8fe7195801386c32),(4,0x913903881481,0x1e8700d7398b60c0e287840c9b00713b4045060028dfcdcc22a4b0c0e0fd79829b034483840881a1780106ffb2),(4,0x183083943933,0x2393641646c4ce1aa6e11fdf0766ee66cdb6353f33a236d82),(4,0x904883483383,0x6db00bc2750f36d8b26c002c2bcd4000e59f29b00a3708288f117e4686986c0021a7bb2000a6ffae),(4,0x84944934914,0x6c10479b3905f36e844c16981e5636151003947497c98c04dea0c85dfdc001027c2),(4,0x884484384184,0x236d8d800a13cd302fee1059305b011f590d51836d950db11805777a802),(4,0x407307107007,0x46db2065a3a09cd0cccc3e823601181a1a8277dd212836e5c82409c005a7a61b36ad3001bf7a2a),(4,0x317117017707,0x28192042af91c84b200e2dfb120494268af3603b3f000d02d3821bf51a034d82),(4,0x137037717417,0x9a806db64e9800c6cfe0db246191581cc66b6053030ff6dd300490da6a),(4,0x47737437337,0x186414f66cc0858da014b2de837421800d64fd4c4fa3db1486c540809400483f26),(4,0x747447347147,0x6420b9f98a115b43598544247804e9b426c051ce4059b6d1b6dca),(4,0x477377177077,0x1b00176fecca109171f60000ca8f7501c8be000425a2b2650c36007643ddcc6377b0f0da806),(1,0x777,0xe2df14008406)]),(3262024,[(4,0x940930910900,0x36b0773995ce530238743642108ab21a2b343d5418005bde90e9b64c11d2e000c9b9064cc01fa0e896),(4,0x480380180080,0x24318c2d0d9601736c0182b1e49011eac00511a6b98c1bdcd9a86f1300dea682b0dc1c00b7ba84a),(4,0x931911901880,0x182087ea0f1b6c00113fb33600c47b0150c08c3841a88d809142f41982b5334c49b067ddf460e),(4,0x381181081941,0x1b6a80fd7474c0783f00009cff732f79f479a03fd8adb6500181487e80c62fe0402bd149001f37bf6),(4,0x913903881481,0x1b650458212ca0e4438db317a11a6de3f520750ed6d004048ee854982e7d53504621b66e),(4,0x183083943933,0x30d1165b50048db367d09f60d34312f301941b789960f7840e6d803905fc2),(4,0x904883483383,0x8d9bd4301b908d3183f5e01f19e80506cd32069511d106c033fe8266da2d82a677a32),(4,0x84944934914,0x23439f1c8123e5743f4c56178402a8c7301bc91b00903602d8223000b107da9199ba508df2),(4,0x884484384184,0xbcbac04236298d6d3fb16da53da22d002c73000a4f476c06fbd83d4c0365fdb2c4052ca0b6),(4,0x407307107007,0x189147e606edb005ccf6c981d62f46b236c1304c66001bf610010173fb70e200377f000320d108037a5f8a),(4,0x317117017707,0x6c3154790e5b6c369b3ba5264e9b21f2c3136b3993283076bb3b0d080009d7c131876b001ec1d04400560fba),(4,0x137037717417,0x348208df310d8003f6bd4c080fc82213f7b6c122824e46cc18886000c5cf46),(4,0x47737437337,0xdba0d1fe66cca0c1984483a22108c6641874436dab3601e29dfe5ab6b008dcb9026),(4,0x747447347147,0x480017957e0c61b8f3d2dcd80103e86d814c7a09119b1edf44289ce00ef3a019a8a641e4f3a0a),(4,0x477377177077,0x6d818000f59eaf10282c8e536db78600e3fdba4506fd68dbff7a3a),(1,0x777,0x1b6efc86d8a)]),(3589704,[(4,0x400300100000,0x36c4c0a1468082060038bfd8c1801bf6829941e3c00564de264662d1b543c1f21e1aef00398b86032),(4,0x310110010500,0xd36a732e346ec529b6050db45432b9cb0820db05a71e4319b6dd30043fa4a),(4,0x130030510410,0x30001ecfd96db44db6a96230284f4039b00b01afc93001923ddc844e1e7ad1b006d5f66e),(4,0x40530430330,0x483140edcc7cb2f2801103607d0095332182db10ef9d430a1b6b27093d0acd9d005436d92),(4,0x540440340140,0x1836c613df08012a00ff3ce425b046380222d2550df1b06dac76012002c7d438da4fac6000425b04e),(4,0x450350150050,0x620bdc0062bb1afdd0072fd7d0cf100342e40490870e3460a243068c8d061e07c8531ab9cc0021b0333ece8e6),(4,0x301101001550,0x462ea865c202761b42dc5bb009005d27dd9b70a6dbbb001e2f8a6c0018c7f608bbd0134926a04e),(4,0x111011501401,0x80604e001797b06edb3f641ea1c9202dac78002fc3e0c01a0a5f48f4dfd1e886d53125fedb9b83cc7b486),(4,0x31511411311,0x50407e8c3506270cd037fd57450436c51169a368a2dbc0811934301e03fd90dc2),(4,0x531431331131,0x1b6c921b6000465f95a0401d3e7b18982e086628fbd1b190047ef7a8424661cdf35721b26),(4,0x441341141041,0x360113fa10d9607500dfafdd903e6aec053607e21d8b5843b410e506db4410004e7e0004a9a32),(4,0x351151051541,0xc1f3f3a5864764a14cc0c5df6000b9ba42851c3da074837e88000d79ea236ce),(4,0x103003551451,0x267e06c48f68245d1bf4d01d20fa40a6da711fe866cd08afd0c4df214bf80260f416900f0089cc87ee),(4,0x13503403303,0x36f0a0daa70dca2e8f562b9b219b2369d004dde5f8b080aebc7466612767db12011f7745a),(4,0x513413313113,0x13683065815183273b9e948fc70046afbd45f9f9b8863d3e3d09c829c38024d6961a7bdb06),(4,0x433333133033,0x1b66a33b813d314db330bc7d25647d2ec02a1b66c47b3684c4011c1b028e501a),(4,0x343143043533,0x21869d9eb0d3c9b1f6448e40d982c17a03e6005cce860e800886f899e827611caaf992c1833bff426),(4,0x153053543443,0xc2166005cfa6b6d801603ffaa192c9156ca094db6db86d5e6d83186000968ff302e1000b635ff2),(4,0x4553453353,0x36db636c0bddef130314b8002cad10db6e983fef20fdb6018b6e41936d1621c2),(4,0x504404304104,0x2199862c81634d1b1b618314984028202249f30315b6a8603f6d9b600c83de3e),(4,0x414314114014,0x8dbad82e69ed806cd1acaa4e80b3d5ec2548d9fc609748300896e804d8233b7841ed89d11bb9076),(4,0x334134034514,0xd2da00081ff126dbf7560564039b158864e612a1ca09303e506c3a1e77001669ea232e500a),(4,0x144044534434,0xc0b99d4348d8355e8ea0cf0860c455d01e600b8dfc1186032efb43848eaaec224f49bbe60012a28f56),(4,0x54544444344,0x6148d012730203d1b0cd5a024c00d40531d700e9f620dbd62006ae3c8159102377f3a5a),(4,0x554454354154,0x1208236c1cc0709a4086dca603ade8260d607b629851ae86b463ffff8d39e),(4,0x405305105005,0x1904709cc5886d8a9935811d4d1984b4600685b410600cb7dba),(4,0x315115015505,0x408c03a001036794fc5f40c9b0603982e57a4a6d90191fbfa810981600b33902449c74000de7e8b040f9a12),(4,0x135035515415,0x12207fb9d81a260c03fba3163c6d1bbb6c21fcef424c8877dc989647e8e664788710ce74e),(4,0x45535435335,0x40fa000d207be36a0d23409f61fc802c048be00106783f36004681f86ca02980cf7d0046de2),(4,0x545445345145,0x1b4b8f7a180c181dc8dc8426c01aab08158a5f46f136bb943a099d1ef34660539ea0ab05efdfdb2),(4,0x455355155055,0x26002c0f10800124fd336e44810aa8f610a600765be8619a4dcac23e7452),(1,0x555,0x427930007487d2)]),(3702920,[(4,0x960920910900,0x141b24001140bf298208f4186120073c56c6230025dec3a6c9ff9f743e306b24fe3e402b601497ba12),(4,0x680280180080,0x5f7ba03340d8a4600293fe46db6c9c8c010eb3dc5f57d836c986fed81ca2074f58445cf1e),(4,0x921911901880,0x2b3e8e8c0761d018c834002a8dfe28005e1c00117650126207300542c100c4000feed00b20287f43e10126bec016),(4,0x281181081961,0x26cce17d5f70001197add60c1c9fe002965c0d810f3edb4736c040f5f7fa650f621b6dc3254e50011057e8a6),(4,0x912902881681,0xc2986800085dee4c05c5b000fd76b9125ca01330e98222c00fd6430141e26858f5fb4b2832c97af472),(4,0x182082962922,0x1378813ef28014db0208413800d18ec1a3fdc049afdb370294f6dd4d80119bf0699a),(4,0x906882682282,0x1302a1c7f3bb6005b0a7e5e906c00cccff0800c2fe889820cf8000f6bc46001957b60984a7dd0ccc21ecf46a),(4,0x86966926916,0xc5784f200236c1f9a95a032282b325475b4db709812d5e72ecc88f801c45a126c035ec76b82d5fc0011ffba),(4,0x886686286186,0x1a0311be00961b9d46c01b4774026d8101fb55b7c9b6c5e8572f602a6002e7f608000c23dea),(4,0x607207107007,0x80a07004d590e161b3d74271800bf7da1b7088db0437cc64ce8007dcfd9bd0c042e7d8a),(4,0x217117017707,0x18396be646d815d73464d85868173bd30cfdd5d0e9b07f3dd894ce2d5b280d1e14e60e400fb0c7cde),(4,0x127027717617,0x1b01773219b9060aa46e40d1607c01cde8e1d70e6c117d5ec075e03a532b69cd526d8843000afbf46),(4,0x67727627227,0x183174d09436d8f8b2e7425b058aba01b649b84f8f5a8365c80b45a5a6db236d92),(4,0x767667267167,0x36c00088becc12120362f6f080042efa2d9401300b70d010b3380472d7f5b60155fa22),(4,0x677277177077,0x61de5f6891939c6bc819321e229800e3ba3189f168288c5997f000b4eec6340af3e02da5bf74db7301ba2e886),(1,0x777,0x6d811860adc822)]),(3571848,[(4,0x950920910900,0x40f840588d90d1200b4fe4309b7610ca0c78cc2070000fc68892763b0c0f1eaa9da0e6),(4,0x580280180080,0x6c04a4190d11000457afdb341b78636378018aec3b45695731486d136fcdb000b87fc2),(4,0x921911901880,0xd9ce75fa3963095a82221eceac0534258c5778009b6e6c13016ff410cb590c126c8c128cda0a6),(4,0x281181081951,0x1332c03d8f4836b80536db7c6c01150bd5f36000599e0e2b999813c900b6e61a81a4112b992f46a),(4,0x912902881581,0x11b6e6c009ab2819a6020cea0cb675cd7e96a6fdb1297cd9a4ce6e746d92),(4,0x182082952922,0x11804d1f6c2360c67bd1b318066f3d41ea46c0581e9e6dc2502cbac01a9dd1c98f24b446),(4,0x905882582282,0x28061f18003abb485727334c4505a291b066db624d9a4032ce00146e864da2),(4,0x85955925915,0xa078f6d4e77b484c5e20c005abf20a50d9a100032e7b1b508886ed6db2),(4,0x885585285185,0x202032300100bf12ee6c1988a8e00249d2d8c2380649a9ee6048e5edde1000bf6750736db2),(4,0x507207107007,0xa1b76c04b8e6c022e66c0000f3fc96c0745a83aa0071db8408ed801efde6e602ce18002e675057b4d8a),(4,0x217117017707,0x1b63137b768199b689805136000848d34457f3628444e6a2c876d436c9a6d801ac7f71e2b64396),(4,0x127027717517,0xdb60001b0be9e3060cd861cb20eec0b3f239bc48d834a67908660229bff34d8504bea02b00e9f0007f7db16),(4,0x57727527227,0x1b29105d003b9f8052474c420058abd16602e9780012ab414c1b6973052c0fd64304c1bb0c00421e90400b47a832),(4,0x757557257157,0xe27a37350c511b7360046d5f8e494e4572a79ab9816afee5906dba),(4,0x577277177077,0x40e02f33760481d82a5003367a426d83322381079a852a00c8df60d858ef002a73a6a),(1,0x777,0xf7ef0046dd0cdb46)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List ExplicitEntry := [(3674248,[(4,0x960920910900,0x101854c0039c6c0913788c1809498003f5a21b5049804516000acfa022b660173f905310db6c818be80006d3f92),(4,0x680280180080,0xc1957b6ab6c2093418400c41823215f8040fec13c8012803fd0849c0153346ca6038fe43446de2),(4,0x921911901880,0x8052de0012d791983ba35430300e0a347141839b6dc9b1319fdbe422ef60a817fc84bdb019b407200e),(4,0x281181081961,0x322a4fa1430d591b00003a8f03601a8f9f9a03fcc9e95cfcc1d70e479b60377d6806d830b7bf412),(4,0x912902881681,0x5066c4cc8c0059fdc0968331eab0814430b54ba334db6580d56f7a9b6d59002fd1c85a),(4,0x182082962922,0x10dda800594f2661ee7d0d36893acea0d91b649b6db1890600833a1c2),(4,0x906882682282,0x1b00993d35c83859f3dee18005234ec04db6da208019a3e00102bdb384014af46f99b021e7a01010afe00050cfa2),(4,0x86966926916,0x23c80c01833690609a37b004d901bed8f440f281936005b8781b00024aff3040c000837c940874378e),(4,0x886686286186,0x6c4eac4e803742531ff2069b60fc84c00060db0e303b0122380019ef4440828039587f409c4a3bb681136da1a3287e013486),(4,0x607207107007,0x1b0000f77cd4005294f14d800d2de246db669b0dc9d800222d41c8db449bf58263fa812),(4,0x217117017707,0x79c9cde2db848c500086c536c0117f000231e8730c6dc0028d9e09b03344c002263a08c012c780179d7c2),(4,0x127027717617,0x1b6f17192b5b400e603c9f9074d479b94a82e726c01a16c1b88819ba6),(4,0x67727627227,0x6c03ed761a6d9a619f060030465061b002d47212907f9841068d858ac6f9002491e000457f892cd9802a6eea04e),(4,0x767667267167,0xf9b46cd0006059f042e83600005d1e8db000833e5a0167d7a8698557ce82c4afc03b9d1b2584a),(4,0x677277177077,0x1034c03eef208b8e7c853d0c90026c9e822017f35ed1201eb977b04e801b601e44f42c61800c467da),(1,0x777,0xa535cd8b4bfc86a)]),(3686536,[(4,0x400200100000,0x4071560024bf90c5801b03d9b0c00657dee4d8063dc2f100020f7dfbb6c128008159a02a818e5a1a),(4,0x210110010600,0xc105ac00c2399e6c021b4d4296d82cbdfa32d8003187c886dd26d9b37961a59b6c10d3a5a832),(4,0x120020610410,0xc01977000537e8010c009c3db954300366df8a1c77301a6c01ff4f626db86600874bcc9a034901a4a),(4,0x40620420220,0x361bfe5ed54140e536ec181f8038cad30013023dc6e026c29e85f4048c2043943a14a9c10693b16e),(4,0x640440240140,0xdb6e5b7c9b6d0e0e63c4f3271fdc833200ebee6300dfd8001fee67cdb1984af4736da2),(4,0x460260160060,0x6c2d2c3b4045a01b363f9b32240c8f8e6001496bfe3cda048bd9fa3d86645c00975b414db18344d8a71865a62),(4,0x201101001660,0x1804b63000101e8cb6dbb4c01927bf50c1ffcc76980ff200678e50757c83d78b40300353e4342400d867a80a),(4,0x111011601401,0xd82b0ae4319b7ba03fcd81eab41ec878be015f4e90023001b6f9026104347c8800637fb1b01ca93f9a),(4,0x21611411211,0x918e010783bf0c1bee90c406f66001a16966c0035f7d5580587b8c1e886c1846990465804b77a32),(4,0x621421221121,0x21817f799a4687a0000b6fed5309f5cd8c2a534264bf1cfc61ff378981ff4f46240781f3c701fe),(4,0x441241141041,0x19abd0d89b69024c437a46d826c645ecc0002f3d81740e83acc33407f9b01a74b89db463c9a4a),(4,0x261161061641,0x43e94600a703a9a603440fa325836d0900fcdf3da203fc99181f49ee1991b6586aef00150bb046),(4,0x102002661461,0x9b136daa7253b5a302000bcffe902580ccb9023003039fa4c2bf2c001727614b46187643a832),(4,0x12602402202,0x81b700e686c62c1af300204d19a62139d016d8494603a7a46ecd0392f7d43950d807fef78cd811ccff3022),(4,0x612412212112,0x3688c893ec286e6f6d1c50323992a97619b086c8db7e9b600b34ca070a000620c0013ff41a),(4,0x422222122022,0x2d9f8012e350166f3d80181f33cc52df8004fb7ea80168a6280cac02a87b052302b998005bb761ca81cc8bce4dea),(4,0x242142042622,0x32063cc9e50729b2304231f6c13600a13af52699c653bd3950c1b03001a7763601a7ba42),(4,0x162062642442,0x980003fbeab6501480a23db80d3b3078d3646c031f57e210001517f511801223f0e),(4,0x4662462262,0x614d0d18b6c84e4d2080269c6d800574be120483f003534f131989b000f53a1336c01e17b18cb24300251e896),(4,0x604404204104,0x1b11e427bd3600010b7f214e7c000eabdb72008e1ec5f0e71841a6dba219256df2),(4,0x414214114014,0x18d0149b44db136cd9b749846e006add82a5000984ffd402d9741a),(4,0x224124024614,0xc36d8b6d8001533c19b271b602890e68069b6c07f8790dd2606e1002b2e836),(4,0x144044624424,0x4e0db6288d9883721b9543781000b1cd804d80ece27f06db2),(4,0x64644444244,0x490c10a18a67f58ae86fc46c80536c2fcebd400400517a0a581b0003a8f00b93a182),(4,0x664464264164,0xb0d049dc000bddf691887c6db669b6000261781b6c19b3d47d746ea02795a86a),(4,0x406206106006,0x6061a7d404d80fd91feea6c561809015d11d8495e6ac76da203a6033b74b3019a9d812),(4,0x216116016606,0x28380d8b481bb4c36db086de326dbac3207e8a83454815b97f7468ac1a306),(4,0x126026616416,0x26c073e47f0360ed8fd606661aeea02b6dc241892e0070af4b15b30142f47b301643e803601ed6b05a),(4,0x46626426226,0xd8ebb7edb436d92db0002d87f920d802da7903439af4002b747b2ae5b86c10692ba0510a9cd806f2b7ba),(4,0x646446246146,0x6db55181997800bd07aa9b096011d85b460549d47d5f3604c2bde91833acb35036c940700785fd04220005778000893f5e),(4,0x466266166066,0x98b923e103a86582d3048a3e986006c5edda37af802025782480669dbc801368736c00ec3ca086),(1,0x666,0x84b906d8ebd867c0e20009d7de2)]),(3227784,[(4,0x940920910900,0x2810d4f1bf389d88853462cd90559d2cdb04a035af40003097836c952550d2974337dfb02886d9a),(4,0x480280180080,0xc393800581f7100429300022f68a9019f362ca413006803a019b611634719b6c1f07f7f001fdfecc1ef9c001cde101a),(4,0x921911901880,0x11329300259fd16230dc907d83460dc2db68a69b186db74d82005014c5747a),(4,0x281181081941,0x302beee906db0660425d8011805cd1ef930ac34e74cdb24ca3b78017f748360027af78a),(4,0x912902881481,0x3206d5941cba52d800953deab06007497e9e8b5f004cda83844300af1d18409ace9e9315240cf3a80a),(4,0x182082942922,0x6de9102c6d2d1936003fbd802900599fd0915a3643e4cec9fd1599833280a),(4,0x904882482282,0xdb19e1e67d2f28001f8d4193504646088a34d80681ee7c8c01e7fb124000441f76e),(4,0x84944924914,0x3008c7a1a860dd82a3069002982e4fb7a5a601559e8a6d9b1d8790cd9b05d458d844803f1cec0a),(4,0x884484284184,0x3604c3139aa6d804723b06f33408508a2ec7a3d4826ed36dc391b94c104385e),(4,0x407207107007,0xa63f3a36471879fa6db6cdd8216d1aa9b736c0192bfdd26149b1a3614bec10554513a1a),(4,0x217117017707,0x182661f435851898c1936230ff50142d5f36236c93656fabf6b10c00906ded92),(4,0x127027717417,0x90249b0026f0f5446ecdb6daa1177b6d588602b4a3df26c67da4f468445e018993406),(4,0x47727427227,0xd3058547e00384e41935ab1469350566c130b00224d24d80f7750689b001199f9383640b9ba),(4,0x747447247147,0xc1659d862a180068b7e180ff086012e3df403600af77fb4b07e604f9200646b9086d89730afd82),(4,0x477277177077,0x10860159700031eff101fe606403d0e608113601fa5d08a6c1640060cf422500012c7fc2),(1,0x777,0x2677c7600380ba8518ba2ac002e79a02)]),(3326088,[(4,0x400200100000,0x1b26fd63ec1c8dbc4c1809ba810acbc0360743a621998957ee8f6d06417a688b6000aaefb2),(4,0x210110010500,0xd807bebd0440009c5ff69ba6d80ce7bd84a30d824600c1f692a86001d3f99835739d2),(4,0x120020510410,0x1b600b0dd046000643bc120dbb721a0abee884c038e4f626db6627ae43536c004affe6),(4,0x40520420220,0x1b6740006b6ffcdb7e980e8bdb230048c7604ea01511a39781a7b002496101a9b66b59e4e0028434d6),(4,0x540440240140,0xd3d90e8c0c47a15205b3b002a0b43100144d7b44e021b08d8aaed6f4348cf39a9b4832),(4,0x450250150050,0x18254f0010caf814bd80c25b0e9b6c004d4f66436c7a5493d259b2c46bf5bb60163fb24da9ae1c0013ef63d8601894b00430fa83a),(4,0x201101001550,0x8da100ef39c26db0033647c96c2777cfd18305a93db944003ffdee936c6785d8830c90bd91a812),(4,0x111011501401,0x6157c7ec4c2038610721002d72c000853b046d1c5104d1d331276001b4e806d89b6d864d8bcad7507305bd5d82a),(4,0x21511411211,0x1b00e71d820c0005cfe89a072c41d18a055ebec01d9101c0106ec1086fd36dbb30602a),(4,0x521421221121,0xc04ffe000a5399c8002087e26c008338fe8808b57dae236c29b50b081d6284c349540ab5d0cdb66),(4,0x441241141041,0x8504a1095001ea1c6d6af6301de6da81307ebedb241684db873367eb42ee68e18fad6ca066),(4,0x251151051541,0x360c57d37f4d2947a347122bcc00cbacf4589a83002106849b00496b08105064db6c002a4bcc498fe5f3a22),(4,0x102002551451,0x4879d1a23000149f828364b21c1b06e4660ed36000434f21bc58067bd0936da8580000194f92),(4,0x12502402202,0x80483e86085128b8de8d590054a68d5a58edb566dbf7cda3d50ba32),(4,0x512412212112,0x183b4fc00f035e26143b840e9b003b6f0000b339598370c474d870840db04d8133b7e102a90613150ec3a),(4,0x422222122022,0x2012a628146c028849ed136d856c4ef60edb6db26dc19c89d866c7874e68c8dbc50d008ed1e2),(4,0x242142042522,0xc0c8f482ca7001751f94d800c9bc543611542fc8f9b0000c2ff5095ae64cd91b86f405864ce2fa52),(4,0x152052542442,0x176f9b2249f1247a01362112faa7620c06c99a07e5cdc0001d4729b012d27fec80ff36e16da2),(4,0x4552452252,0xd814addedd00019079b0ca746d56cd03261b6cdb09107000016ffe280ff30f4c703c6),(4,0x504404204104,0x11b6f8c04defb34d8034da7c9809ab4153302b65be8c0cbfc7466cd809767d8a10020e6),(4,0x414214114014,0x1b66b046bbe80cc05c4bd898306da0e61004f37db211b6cd50092746ccd91c392b89e),(4,0x224124024514,0x9b6efa04cdf001cbb5027501726c3111875c7df30279b0248f8005d13e8b6474431028e6a6008cdc0003fbe812),(4,0x144044524424,0xc7b200065cf44c003d6fdb101f805dce41db4b8b5e814db0001ab799802b2f0000b57f5ca25f1a21944c5f204e),(4,0x54544444244,0x503a241b179b6e8403a6fa0c98c36f0d827b3fa23867830046de420401289878a),(4,0x554454254154,0x773c8c31567742c87f3a2d981cf394046c080291920adae6a860010ef9f236035422f92),(4,0x405205105005,0x46da39b2bd18a008aced3132365b62531779ef60f98045ec20436dbd52002d9dedca01d41a2a),(4,0x215115015505,0xdbb30122e60005a7f2bcc0790e02001b69cf2740557d83bd68be8c5e62863761263b10c015186c32),(4,0x125025515415,0x4606142e8f5cd80f3678000599d4db6c9360431cf4a10b6a0d5300056cd20d36dea),(4,0x45525425225,0xdb6c16db3e14268005a13ec5610d350b661b2049b3a0b9802a6fc0060fff44d05f9a7dd15b0695f00107bdce),(4,0x545445245145,0xc0cf234020070e4feaa1912b1a34304883a1ba61b3a48ac001381c846f5ccc29b0b39937416),(4,0x455255155055,0x50000bbe3e5100047cfc660cc0f2096db6c9e81ae780053ff014086136efbf89f36de1198e68e60de2),(1,0x555,0x236e6559de0011b75016)]),(3670664,[(4,0x960920910900,0x3087b4f6e2033c000b587c2b002069ac026c00538f82c8147c20c3633c74d21a6c0018afa19d5139da),(4,0x680280180080,0x3049bb9b2330cd9b0040003fc59d60323cb0012832ae15f52dbcf01fe60e053a31775f43a),(4,0x921911901880,0x36db35b8145d8ea16d2001d5dc0cd977938d827c470f40086be5f06c0544b00039d6502b327c3d1b0b5b9b86),(4,0x281181081961,0x1836450547b21d834d4107ac0ca02484c59b005b17f448589fa0561001007ef9886d9bd4af9b2),(4,0x912902881681,0xd8186fe7a6c005a32f879b81766de8636c0366472129a72986a9b0181f20a6cdcd3ca0b6),(4,0x182082962922,0x608f9e003169fa269c5a33c4a00802ce86d1b1441be02a4ea0c4002383eaac1b7862f1de0019e3a1fa),(4,0x906882682282,0x1b54700103fb7cf236f840b4fa3ed9a7b55f2ba20863a1ebb482540c2346c618effdbbe),(4,0x86966926916,0x301e5ce50413001d6af17e200d21ec5403599d85a4002121f1301bab42736d9a6023f38001511a32),(4,0x886686286186,0x6db94695c207ac928dcf0c2016829800e9f2808d80a37fba4432b00ac8c000618e536d83e),(4,0x607207107007,0x36015c4ef67480104b9899fb801978f2046c127be57d30c1b300002bb7c98d08d4393681bc35733db6caa7a1eec22),(4,0x217117017707,0x36c5ed513e82340c5aaa74b63ecfb06e91b629b60041f6fb4606db2661b147377d1ea),(4,0x127027717617,0x6072bc0044fb0c9b034feda8026df0807e3c00bd2f17204d5ef5ec11bb3060c8db6210d92),(4,0x67727627227,0x2bbe001623fcc29333464a6e8610f59d7417400c40fb04db68b2977b16931f00c90b0000c0f4473601e9a747a63b7a192),(4,0x767667267167,0x36c0011d8f441faf600a8ba81b36015db9cc112b6001915a1b98706db789b6f8db74e),(4,0x677277177077,0x8c00f9bda0871230160005cdc87cf6db6640089fddbcdb630043fa02106749b60014c7c1e),(1,0x777,0x6015c5b0e359f0130b9ca)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
abbrev c10g10 : List ExplicitEntry := [(3711624,[(4,0x960920910900,0x860faf6c4360e75a22803afb00035a761ac913390c9236c450600cff6c426db45b0024af432),(4,0x680280180080,0x640004a6f2305deba026e03978ba39b2188ef1d5ec70abbdb6280544600581c9011fc60d80c9eafd4c300d22f496),(4,0x921911901880,0x1b6004dfd3c96d3022218003fdecd9b6dd26c2c0add00d36c00a85ee9191ec19b001a5bdb2),(4,0x281181081961,0x2683a00008fffd600b3fa1da69e99e53743361d598000581d35c07f8c004d4f7adb6d59002d25781b42e27003c996103a),(4,0x912902881681,0x13000011d1e26c2b87dcc14fc63d9a002f94bfb340c217af39026645cb47cec60d8b118b30634b8c872e),(4,0x182082962922,0x3605c0cfdf0c36000769fda3d9180213e4013800cbba334a00c75e687f2368cdb6dea60130073b6),(4,0x906882682282,0x360531c002e8d43d20c03020ff34db6206ae0e503ac29e9800607cd9210db7adb0239b1faa832298008f9ccd8017a0c000f1b446),(4,0x86966926916,0x671d000de9be8d8300180075be86a91b6ec8d93ea973e4169b607949d73151b689b3247f8002cfd835b0408e),(4,0x886686286186,0x9b03ba78e8230daa6e0ed27dac14231fa247416d06e045f5ad895330042bf73c8110d73907583a57ec0a),(4,0x607207107007,0x18040d8ff08d8001377f0446dbf4d0647c00419d1d10466a83c0679f744a6c5b3703ed0c0abba1ea),(4,0x217117017707,0xdb026db8520db236c018858416edb3e4cda3c6d801a05ed5330833fbe86b6c0b8c1edc2),(4,0x127027717617,0x6120460abbd80086e5f2660aa5f20d8d912745d21cd80bc6e8650c180b0308012a036dbf4021cfc000c667d2),(4,0x67727627227,0x8c0010d5fa2da814cc1a2ae84360003ddf366c00636f6a427cd834086350566c02965ec11b6d828345a0a),(4,0x767667267167,0xdb07b5f730458019c7dd39b63d79fbb618257f807c943c9ca0041bd046d93554f686a6dba168ed1da),(4,0x677277177077,0x600b15e819b6037cea0a9b64ec0bf9f21cb604343000a50d40c61c98065e7c815360428f0047af1e6a07eb06fd8a),(1,0x777,0x44624de2)]),(3580552,[(4,0x950920910900,0x6db2907d3a5b300e6b800169e889b06003925f4000cb7c130de2c86e943641945f40091b911b02de8f688e),(4,0x580280180080,0xa18021e3f6621b71c79ba033455b5aed4012806504d82640fd0c00407ffa9a1605de8d93614953a350f5ba396),(4,0x921911901880,0x6db03005f2e000554cc0df0a07c01c4e94d26e7004173404db01a87b0000823ea6006b9fe696068e03267d8400621887442),(4,0x281181081951,0x1360206827c0030be4191046ed396a0019f7502305276c016a4e439860fbdb248602bf11792),(4,0x912902881581,0x27833f770001c5f40236cc91b73d128d07200a21bde0436e1109221b6c526daac1b6dca),(4,0x182082952922,0xc81b3a2a6c1199cf0831280185e8c281804905fdd3625f0e00155f41ad817f3ec421675ec0ebdd0ca064db16),(4,0x905882582282,0x48306b626c0b27490011c1fe31611c00e91f409634430036cd41d4c0029b27aa6db60200491ec42),(4,0x85955925915,0x80636f769b6000c61e69505c00058afc16d9223166df26d45a613cc98001f0fa7a),(4,0x885585285185,0xd000d367ecdb44d802b2ff54e0ddb86347000888bd8d81b3ae0009f4686cd80b19f0000317ff36dbc301fe),(4,0x507207107007,0x9b96d0192afa32200c7576b200c595a3b086102dad42c081b02dbe1a52110798001bdfd26dda),(4,0x217117017707,0x81aa274000243bc1ed800b51e29b6a812b57ed519e5c02bef219ac1e49d149a82fb9aa21b2),(4,0x127027717517,0x506c00054478981c746000655d1ca30487e17d2db02ad7b44d91a15e74b06d3a823236024d9a39b6da2),(4,0x57727527227,0x6c3bfb5c00026ae1682393750566c0369f9061801073a2a200013b6f717b9a1230c008a8fba3582a),(4,0x757557257157,0x1841cfb0365e51d840ce59fcc00163ff847cf00569f00008334b623661847001340cf2736f90809e006658000557a0a),(4,0x577277177077,0x481f3646833306cfd60021e7d9260e0740ded41905f3ac0262c776002d473566db22600947ca046),(1,0x777,0x819ef00591e800c008ce187a2)]),(3195528,[(4,0x940920910900,0x28807d147a349067bb02cb4c4a0db43036df60d9a10c0f24d68a8041f7000214f44a300023337cc5f3ec001667b2),(4,0x480280180080,0x26c00013af89b010015e400986c2a8867f20c00783fdb279400391ba1940d346c5988077900986da2),(4,0x921911901880,0x1820c2c2b011079926de0abed1e26db75420eb31ce5236d808c01f43466),(4,0x281181081941,0x60567c004ebce04a23940d826c00d1217f131bc2dc00382df6680ff0503ce9a18224f5024db0002c7be12013b4bda2),(4,0x912902881481,0x23434d1192e7c020e74348c001af3e0e900184e9bcd36db6cc46010ef6c6269ba8015cf9782),(4,0x182082942922,0x9b60203237200002c47a2659ed804c7fd0e218298ae64c460023b1e8e103df4326002c0fb88d92),(4,0x904882482282,0x80727a8229b466db6cb5024504e68c9b036c06b144fb3981ab27b8586e6e0041f4bd1e),(4,0x84944924914,0x11b78400d2b5faaa1b3eade4b5036a00452d11400fc3dc1b00713b40a92f87bc801838f78e),(4,0x884484284184,0xdb0058597ab6c5a59f1703c61933d1bb0499441c680936e96283d35805742cd156dca),(4,0x407207107007,0x80695fd05c507f300001d57aa9b6000cd9bc546001503f550d99b24da6d85440017e57fc614b4fdda),(4,0x217117017707,0x2301634f60c9836d59b603ac7b68a86cd2a95e0131f3b5a044d7e0004fbfd4db0007bfde4604bcb80023dda0a),(4,0x127027717417,0xc0149e00088bdc9000b3e5f64200411c97d2026afd8b861ff236d80230e880e87d7fa1bb62df4740a),(4,0x47727427227,0x36c29416a00a30002073f136c0eacfd003f5e00bfbee1300776ec216c00e809f8a640c2cc21a308d82),(4,0x747447247147,0x11b203d4701c26108839e39b6da1b6d9b8f36e7263d156003029d129b7eb6db7bbebbdae),(4,0x477277177077,0x12f736cecc9b9f3a02b2ef6c245ce8c4c1a9bbc801a6888c0748e000805987346d9a),(1,0x777,0x2600171f3d8db35577f4c6)]),(3293832,[(4,0x940920910900,0x40294473019b16dfdc000efaf401a1b80ec08f17850026125fc009a1ff58a8cefb76c82f790e7b600a139de),(4,0x480280180080,0x6d8003e63e86db789000c47d9a62170747487f46da130000443fc88db001763fe901c27fa1a),(4,0x921911901880,0x6bbc00af37aad3349b70b03c6f66a4180553c1e244046f134e662fa5f000aa73460abb21ea),(4,0x281181081941,0x9b769287472a801fbee906db6c150de183e7361d10013fb00036ff7c3000bc2fa2),(4,0x912902881481,0x30091da400db0208ac001ceed80494276bfa842c1177395360006fdec89eb9b02cb99bd13101506f03436),(4,0x182082942922,0xdb0021187a060045aff30129b001343f831bfd6c0b90042c8cf85b6c9980d8bd1830629cfe8c6),(4,0x904882482282,0x11718bece8001495bf1ce099186d8a6c03f67800071fb02608cd6001957204cdb6c5db01efbe0002fa6c02),(4,0x84944924914,0x26da9b81ac9dc000222d81560dbf24183a949e8345001e4bdb2d90124604805ffd880aa17c802),(4,0x884484284184,0x1812b247d91a19188f0c0c4c36c4db85a0147a1d2800b3f7f96d905d6123b0366165601177a8188463983ff01fe),(4,0x407207107007,0x86f527670000581f49002b8dc85200b67000a23d931026a0df3604aad60053786d82),(4,0x217117017707,0x210870c1a859b63807b0006b4ec353602ccbdeb6fd920039dd80039cda0341c8086f60c9500c72c8402c0016fec02),(4,0x127027717417,0x9b02255d09306a70c0009ff90762c0011cc5e0183e66e802d56fc46c90372f511d7ca750a205d1f0436613c822),(4,0x47727427227,0x26ccc1486e8d530d3e1ce00193be8936df298042be0003bcec0c30ff0091060003a1e829b6e0329e006e77d822),(4,0x747447247147,0x430000aefc42012e23c86a6d908f530d0db60018bfabcdb72a40d8019c7fae),(4,0x477277177077,0xdb02f3e09e6236088d80037df44c1f32d15186dd982caf6000f9fc530db0fdc6da851b64f2546c336),(1,0x777,0x1000852f604d82)]),(3708040,[(4,0x960920910900,0x14e3ccd686bec50f4148020447d936cd2378f64f435e0000f9fd10f15d40cd9717a5a4a),(4,0x680280180080,0xa30601639d104d89dcfefa114c94608c7ee86e9c180aa5ded8dabbdc8740a2300436bff11a876),(4,0x921911901880,0x183a1e60003aaea0e4fc02d2f1829c3f5e6011b577e26001aa63e930581e00340f4310bb86c005416b05311b30507f856db96),(4,0x281181081961,0x36dca6ddb18dfa00528079101dc6ea0899424e00492c870602eabfbf461b1720daa),(4,0x912902881681,0xe35627000813b4506c1c600ae7cc1f2053346001856e989b6c0003b6f24c05f47a1b9940440aae68de2),(4,0x182082962922,0xc655ff40e607fbb06698f05f8024b93fd6db7c8cc0fa1c34230ecb38ba6a164fa234115805ee60001996c0a),(4,0x906882682282,0x8db6c5b6d8000254f449e2d800b1f90e746c00399bf826d99661bea810538f360986de101cbbfb26),(4,0x86966926916,0x50dc3f1ca0d1aa6188f6b1a31b0011b8bc936ccdb0001fb7ca697f1feda18fb3f2182),(4,0x886686286186,0x36c161f1fa01d046cd20058477b18266f001f67ece600f60ca00173fb2ae9a6d0d10c00aa1f7240118dd82a),(4,0x607207107007,0x1b00801f628751ac000f9dafe59b6013fdbf0c431b4329c2064506ccdd011027c0003cfd0123000117ff16c3e5eb440c6),(4,0x217117017707,0x4dba4c1b72cd8018d9a869b823d4ae989a016088e6086576f60011ffa14b06d9e03186979187a15a872),(4,0x127027717617,0x50d800c157f39e05d80750b4c3170f189f7a8387403b9bd146cd3170e40d317c08ff619921d64da3a),(4,0x67727627227,0x2c1800234f11c0003daf8b4c100a297c8ddbcdbb4a1590f600029ee82c8cd36d8009f0fdd983101697d92),(4,0x767667267167,0x6c49913d0460b165d049b16e17800447308316104fdd26c0c809b6c1b7ebea08204326),(4,0x677277177077,0x621b1305b19d405d2046acd0303da5135074db4367bd5aea048c01dbef6009023a80a),(1,0x777,0x980479361c906d1e2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g10ok : ∀ e ∈ c10g10, c10valid e = true := c10good c10g10
abbrev c10g11 : List ExplicitEntry := [(3576968,[(4,0x950920910900,0x61a320000414f14e041470bf80107cf891b709b4164650b45300827ee19b72721ebc3a12),(4,0x580280180080,0x60ef3db744370900cd37182dc80267f6e9180f15e40110c00087a7ba802440f212a36179db800465da32),(4,0x921911901880,0x6d8a61b545036dc2b8b9bc66c0145f23b03353db566006c6bc0e0db000d777b2),(4,0x281181081951,0xa0da24331abf1a8304c00864c00020df22400b34d211d57b6ecdb6c92300914c00087f4e6420d182),(4,0x912902881581,0x9c02366c8e8d0007c83f9886c0021ddfb88d39a00ebf9e809b011c2d5f04a026f8d4e679b6d840187aa7f2e),(4,0x182082952922,0x39330051bc29018b7478c503006366c182060cc8350a4c0a019f62617c08bba29098f30007928feba30011ff82),(4,0x905882582282,0xc18db600124bb8db6e9cdb68d0db4660989e00139e7ca91d575841681011af206ae82101b94ffb46),(4,0x85955925915,0x4c00217f81b6db789a64cf001d0fa30436124ace869b004307ba273ba0191b0000c0fd14019c9ec4a),(4,0x885585285185,0x6a1abb007621ed98a37506e168310850e96d43601257dec043063d1fdca6c03391bd4db671b6c742a),(4,0x507207107007,0x8c00960fa5180240e80433c6b0004003a97425436ed60eabc0068580005adfc9900af364135680001f0faa),(4,0x217117017707,0x236dba604a99f43437bf02f733d8887f200013afbd48db7413479d22000104fd90992e00883a62),(4,0x127027717517,0xdb4a2ceb983a18718f7a0dc410662cfad86a6c00630ff48db23051f1e0002f9d41511899f1ad43120005e7f92),(4,0x57727527227,0x26698400524b9d1e850000409ee9a0c0022b0fc41f3ea0a410c0ca721aa6db6c007b5fea0a006),(4,0x757557257157,0x1b62274d7412c02a0bdb2d31602d27000d81a6b26087d4e968033cf72cd0360b0d59f436577b002287a812),(4,0x577277177077,0x3d4f00d1ad9e26db34c02991c0002b2e726c5e60f7e3000e98f718bac680e6d82ff56c6b6c014ebda2),(1,0x777,0xa1813b92d404c09997b06)]),(3679368,[(4,0x960920910900,0xd8f34dbd08d0077c5d06939ae6d8901ac98005597354437cb4dab18f5a52c09e7fdaa),(4,0x680280180080,0x1b606c9e95ecd36db6f1a34c97000c2fadc218284fcd104186284341182c4d1c812),(4,0x921911901880,0x9d8a00244f7a1930036cf6662f00e001a869cb206d4c1facd1be4d91f7de00048ee414db86),(4,0x281181081961,0x136e131b73e8fdcd829ae39991800c474c4567d0012b5d0a21b04460103fd1c46c000830f9a),(4,0x912902881681,0x2001e53b961b26081b6cdc128aed19a6c8cb95743231aae9bda6aa11695a8703f1cdb26),(4,0x182082962922,0x10d06ecdb6d9306e24d8636dbc54360a804ae6008dbc84a6059bbe74500050ffa6),(4,0x906882682282,0xdbc18175518011cff282d26ecc283dd0e536d5702e4b61d854d820e3b10b6dbe6),(4,0x86966926916,0x506c000222f836db6cd30abd80497c864720c366dced07326e510dca6c9184b00028374d305596103a),(4,0x886686286186,0x2035ce876464a4cbe2bf62db6027b35024c2bc070004fad28c5f4207ec46fc843040dbf10d92),(4,0x607207107007,0x2c1a072030efdea6dba0986c017ef4031014c746fd61d66c01143d01236076a56c3b6c101429a4a),(4,0x217117017707,0x36005b37f64db6e536b4bcfc821b0128e1d0a886db62808dcb00520790b4d00004a4f136c0014a7b2),(4,0x127027717617,0xc0b2bdb980f0ada53321b1bdebd0cc059fc0024d690220e21b40410d8a463a101e0ebe1041b000552792),(4,0x67727627227,0x1b016d3ccd0266e6f19b68a19111000776f61a21a000e17ea8885b6e086c0de826),(4,0x767667267167,0xa11f545c004e74d38db02834ba5a6cc2fe643f302727c000a2f60598e39f90ed882200a61343600883a32),(4,0x677277177077,0xa37e6840026d8fcd2369c872b6d59366e613e730b1de00254d1b841f43d800216fb6),(1,0x777,0x503600ecc7a114d92)]),(3163272,[(4,0x940920910900,0xd8152573fc36db76443690f46290c03ac7b72e236e02f3e70b6024f7fed9a86c84c7a8356),(4,0x480280180080,0x62c80743626eda0603f0006287fd50db44495d1a246e536c035285e6d0f3a3c6),(4,0x921911901880,0x2060013d3fc72000045de49b682b2b36101b3003a5d2526da330674bb06104b23013d51fec80015ac792),(4,0x281181081941,0x186db12a8cc1e3f9b6008e1d08d9edbb081b76c80a3980074b90ed8803efb6de89b0041593e06433a0c44d6056),(4,0x912902881481,0x180224f4d59a3577f749b080e76da023602f2bd7824dabb040c5ac180878cd18c820079d1ca),(4,0x182082942922,0xc37eb25a801a3fd8060443de868e6c836d698007075a29b0009505e6902ec1e00ee59fdc801ecfdaa),(4,0x904882482282,0x204005c0017a0d2160236aec292842f034db0e9b62901087800ffdd0cd4d800213fa4db010c7ea0428d980480b456),(4,0x84944924914,0x36db72600e3fb5c5177460006d5be8511a000146fda608faf6d4c2b9b001b1686c8d800c79bff26d82),(4,0x884484284184,0x2f2e400cdcafc84b5e000ec3c1e6db1b601c55f2821361af07c000317d146a4b806053a133600f00f7d3b6d8a),(4,0x407207107007,0x13a01be6fec1980afd1d40d30dbd4c1b0012f7b298805b660c18a00107c38402cc0a63e0002357e4460055af46),(4,0x217117017707,0x36db7ced84550f37662da7da08d8b1557800c8e3eae183643e734dbf5838c9ed82),(4,0x127027717417,0x6db56d800c56fe490008617c0713f82767d0f6788603959f6cb819102950d918144870001287406),(4,0x47727427227,0xa0db0005e7e23226c2260bbcfea05980124e8ea6d13c15f2094d0126db68a00e9a4fea),(4,0x747447247147,0x200210bd8943000572ff7886c5bc253987ba185df1e10326db6d9ad99dffccd9b60003fde0202),(4,0x477277177077,0xdb6d8000c31f0801b4ff406936e10e5980d0bd0123064d89216600fd7406),(1,0x777,0x8c002567b1b0010b78a)]),(3589256,[(4,0x400200100000,0x64261ac98030e3424c02edca0e084bc00b1cf5648c2ab8d9e05603b9adc0f4c007b57dba9b46),(4,0x210110010500,0x1b002354f61b1746ed8c0a3134000865fa889038d690a6a34c372cdb6cb6c09d43dc2),(4,0x120020510410,0x27ae8008587e0ec80920dd1b00801d43531712e001f0ea14a86db2603c69e814683d0d9a),(4,0x40520420220,0x186d9788dafb005a6ed50db32300053ff5421ba48ccec00027b9f09c354ab00049aee309efb80033ae98e),(4,0x540440240140,0x36f8d8dabb0028df9046506be96000517a31a80cb600013c7c536c02fc73f730d666d04a6db002d1deea36d8a),(4,0x450250150050,0x10c06fbe43430146f80022c7a5e46e9600d35d19d045dfe000308e8866d800db47ba4029a4e802e67c00fbb8000577a62),(4,0x201101001550,0xe802fb1c006e4da05464dcc94dad1cc60005f0ec10c315a07ca0c530072d7611b6c016668098500d7800051cf64c0179e84e),(4,0x111011501401,0x6d835dd37d106d800257ff936d91b0f6944d1dcd8652dfce490617f50cec0bd3001797c8c081afa83a),(4,0x21511411211,0x4db7a6d8000297f64db7ed8af8ba19270056cd096d80c61ec12b010e99d4148eab801ffba1da),(4,0x521421221121,0x2661dd82d1f8009d17f51d70da06f8db0c21cf5074806d2f9f163995ed5fcc0337ac208048bc00177c7da),(4,0x441241141041,0x1811278000f47f13098f57ee9183000089fd9e8c07a68b6059b786848ca12745263903c002b2c903d6dca),(4,0x251151051541,0x10014c3502151839bc4982db666181d2ea06c9036691b626db00041dfe1e),(4,0x102002551451,0x140dc086f12ba6e8002909fc8c0d08f6a98341d191b61be1f36c538bbde6d1617a5f001598f96),(4,0x12502402202,0x64502e005e979053600d8b414c208f432518a181e000a44698989137001977462364c20a0a6d881c9a3c5a6a),(4,0x512412212112,0x1901b6c6f61e350348dc1b0314575075300c07a31a32585f3a724b7b9b876daa),(4,0x422222122022,0x2400bf580087f452c573164c15d118c427378b6c22d05e92c93b46e0d803e91cf466db0a99bfb90d8874e),(4,0x242142042522,0x9b220001043e136fd90017c0fd9f2737cdc241b609e40404acc00044fd0aa09d5600419a02),(4,0x152052542442,0x6d90113c9f41ad03c2778000685b02a0680e418260500003f1ee9c05c0388b9084c7b031d1488d90b98f0001426a0c4c02a651f66),(4,0x4552452252,0x35a643020eaffa0f3073ae4293243060045a7901a8605d06849b03661800b027709ffc01836c733580000ddffd5308b93da822),(4,0x504404204104,0xc1169e00083ffb1b6fd3027d74713002efcffe90017ffea6d81351ede2e6c04c283ff08669754e389e),(4,0x414214114014,0x480027d7b754ebe8192323cc0002c81f16e81bf13800beb1c2f31acc39b0800e071e09344de7cd8a),(4,0x224124024514,0x1b6d83246cb9934c0b93ce86390eed684c34f7b30298188fb46506000188fe246dfa),(4,0x144044524424,0x1b600f07bf158314dd6064d8008bfe698374886db13cb8f66a06a6c0b11fc86ac2bb76000280878a),(4,0x54544444244,0x102359ed9e80c8fdb664d8260d536db2301acfedea4c001771fbbd10e0d6c003b13219a),(4,0x554454254154,0x2002387b91804b27d83cdb004c1efcd80bc93581591b14c7a6dbf223180885e7ce),(4,0x405205105005,0x1ba08a48718b0362f4c0ee14b412306acb98a46c0410b8000bcfb046c0037ef647a59983b6608273df2c056),(4,0x215115015505,0x60827d0ddb6c97d6380004ebb129b6ed8334bf760003ed6c7a6db626dba403497ccd36019675a852),(4,0x125025515415,0x118020ffb236db14c0903db10812e40000c1be9cc008bbc0002e5f54b0268d9b8bdfc01547400679d06e8b0da86a),(4,0x45525425225,0x1e0f0f8e4352a5f36a8c005fbede26d8b1580e849b6d990093443c136193e667a4024406),(4,0x545445245145,0x2002e25e8128000274de69b60001fb3e4d81f85d0891800094bf43286b360c3c30008b6f4024376),(4,0x455255155055,0x16000074afa30191fb6a9a0268d8191447db04cac2f474ec8c923603d780bd96db600607c782),(1,0x555,0x10f8426076)]),(3704456,[(4,0x300200100000,0x1b6b096c1542f5066ca6cfb1810c0ede0e7d2d905d78ecd4290411f72980d4700169f345b1c1a6c000bdcd846),(4,0x210110010600,0x40667cfec8d80bde0cf84a1b120001597aa66005f1332809215d803dab140000d56f7580bc8b486),(4,0x120020610310,0xd802f32bd4581cc00039c79336c00552ef726e160e35a0006945f05b003a67e4f1536dc0004133f430601c2db611e),(4,0x30620320220,0x200861a78b4322a9875621ba20d037767d0536c000a81f494eb6186130b676c43303f5801f8e414c808fcdba),(4,0x630330230130,0x2001bbe7be322a1780209acf64db6597ff4666c0096ff54d800cb5e420203ec024925e007b77a1021068cd7987be),(4,0x360260160060,0x40c0042d2f74e24960b435849f7500000b33e05000384f74886001c15fa04395b00179bf46da2),(4,0x201101001660,0x13c294d000184bcd4c1c3b7b6da1b13b6e43d13d7d1cd8a9ad034f64406c034bee8c0fef08192),(4,0x111011601301,0xa5f98001e2f82400c31800234d094c0013c7d4800f59b169832a7cd13789a207ebfb12f9924e1012),(4,0x21611311211,0x1b0038c1f6627ee7ec8c0285d05236c02fb61f053061ff8003e7e74d89126c002eef9ab236c1915736d92),(4,0x621321221121,0x402cb3c0cc1b001aabf691b6dde10e5936a30c17ba55d3d36db7ae61bdf7d00a),(4,0x331231131031,0x2af730001ca5fc981c879f73c20034a18f508006f1744a6c050a1ee4b6f8124eb0533015327d805b018f6b07a),(4,0x261161061631,0x136fcc009f5edd080029d7a180323e8b6601c8ef41c4c5814ce8048d800d133f0db6001ab079a),(4,0x102002661361,0x60018989fa20539f800411d421cc36e96d8017b5ffb45036c161c787b62f301863a28c48dec2a),(4,0x12602302202,0xc030bf74367ae8000120ff16c00a2f5015b6d80570b76d03a980489b901303e8ea08f30c77e001bffc8c30004ebf92),(4,0x612312212112,0x36c1470036c0210000402f74846f5b6f549bd58a0563a1fe22372e),(4,0x322222122022,0x6db36db6a8884000427e6981500c002556a081000c47b0f4a0d9088ce8710c0736b835086),(4,0x232132032622,0xc10c1fa1a99a0349bf10179f619a4ad68c000953fcdb649d018a75d02b00ad9ed92),(4,0x162062632332,0x6d8001fefb36c000c47db84c152fd8004c94ff14009e3800fee901a10db036010e3506440008f2799b60b8a334d6),(4,0x3662362262,0x18939ff0004f2bc0b03730aee023a130c1a706e4bb094c00581f890b1c0076fcfc9b6d59b0000ce3ec6024a7000785d11e),(4,0x603303203103,0x603bd18002183580d60c6658001ab6900241a8b330936c0153da0b9b003c43ef0f3ed658005077a2b0dc7a31260bcc9e),(4,0x313213113013,0x10de8600040447926dc2c20dbd190aed90eddb6c002fabc1110c1315d122304db1ff416),(4,0x223123023613,0x61443306aa607c0163f41a7404b90bf61b013e2d39b730305e97bfb10606dfed80e588fd8800061f7ea),(4,0x133033623323,0xa92e6d9b03d0f35511d2804943d31c81346cd6dea3c876002ead83141b058874f9046),(4,0x63633333233,0xe6b980b886c0018f7ca4109190e136f13600e70c000655c610dbb9d014e0de00010b6866c0147bdb2),(4,0x663363263163,0x6e401a75a1c80219f06006bcd250c1b1385f5c37360ff30a9807c3694cc04485e854c0aa1b000293c2026099b218a),(4,0x306206106006,0xa0db0aa327d846d9be980fb0e43a400df7d35201709e000402f510c10e3a7fa6506db7e21b6cde),(4,0x216116016606,0x9805fe7a368c37ed31268b6006cc3dcb0dfbc029cf45360043cff26c0120bde26c017f69f16),(4,0x126026616316,0x13005539e290a46004eba7a81bd4e000aef40360d7b1c84b301916f50010842382e8a9b42a970018d4f40cd98d1f8005adb872),(4,0x36626326226,0xb0361b244304d80190aad08802536808436dbb26c9b3fac2034db6512cf1d1590618a),(4,0x636336236136,0x360018d8f830db5440023fdfd6d46a429e009c35036d880eea2d760d36c915fd3c872),(4,0x366266166066,0x8433ad14c80804ff1a3310007dbcc0cd82064a2098e4f403613af807045fb14c5008a10d41d2),(1,0x666,0x36dbb6d8028abfc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g11ok : ∀ e ∈ c10g11, c10valid e = true := c10good c10g11
abbrev c10g12 : List ExplicitEntry := [(3573384,[(4,0x300200100000,0x1b6c01af7e8b0515b000878cf34c096a1fb336e5231330b3000007ebe4c1c8ba8314dbf1006d9dd836),(4,0x210110010500,0xdb6c6037a6fa0048c68e374636c24086e949e1c72bb080c85928780040a3d14dc36135b98a),(4,0x120020510310,0x201f378016b8f7c332d8003616105b30ef63a4a810f1bd189b0005bb7b89036c04919f414c0cbe7421b2862),(4,0x30520320220,0x9b6ccd88e837212980e85b5020c3f46cd36d4c085d94028b9fa0008687a14f74310e),(4,0x530330230130,0x11802d6584126d94930f4651f8e49f685c86400063abd5cdb3016d8f2d091041460d8038a77e1398cf857436),(4,0x350250150050,0x50600565ef14db74db6d4c56ab639cc0227f649b7a9a624ffcdba6),(4,0x201101001550,0xdb450d404d40308392800115ef248db04db01ef1f3d11ca400233dfb50db6dca),(4,0x111011501301,0x3601ae1ca055936dbc0002dbf92430b00fbbe40e5a75fd0f5a6cc80ffda3148ca26b5e849182),(4,0x21511311211,0x21b248b9fa333600340fd23001dc4344280008843e484a390f4decc90881d108436e54c045997fba),(4,0x521321221121,0x1809136001077d144211e27600073e68ac81e2fa0000903c5db130073f628437a9004a63a19d94c7b004ca7a302182),(4,0x331231131031,0x140860ed813a8fe849b2a81dba2480c320006c0fd52800246fdcdb009851a4029b82af43cccebf601c33ae042),(4,0x251151051531,0x1b63044436cc70006cdf7f8980915f6ca2011b72c4300b1ee67381b0099917aa),(4,0x102002551351,0x610a03d6d40028c4f966c86cc626c72831436c28ba2b6114293f5825db01c135084c3303d11601e2fa6a),(4,0x12502302202,0x611c0018c5f8b9b566c014d6bf8200c3ed500da6a087e809a78a67cc015677e28fc0b0064c7451b2f0e78005fd742a),(4,0x512312212112,0x6c000b67cc4027afd3c1239cc021630835b6dd237a465d524f46b139d80441da080a67b40dd2),(4,0x322222122022,0x409b000ded1f2366deee00427be864815a00e56f80003cef36b057006bff387a6db298c0f76a04a6b48c0464be80e),(4,0x232132032522,0x11e2e60009bdfc20d3600413d09280700b000eedb101800155fe400886c95207b064000a93fe9002627b717cce00805a22),(4,0x152052532332,0x21fe064300075fbf69b671d970f42a61bf17d354db6ddb661ba6293b79c1b581a),(4,0x3552352252,0x4d800293f6586bded8a711bc405bfeed0206f062ff90d9bd302e89afeaa320a),(4,0x503303203103,0x363b02ec00005ade8b06e63c001604d884a1b95834ae60af9b6c00128fc136d1925f9b036c00e387b2),(4,0x313213113013,0x2009f780342e876d0324597496146f36460b7f583d9b6c05e6c27a19955f580064ec30254cca7ca3381dd30a0c0a),(4,0x223123023513,0x493cd4db0864bf683936dd182fdc200001f5bcd9b64284da06e9366b0560065b1e8f30ed9e816),(4,0x133033523323,0x26babf390430168ed0592105c36ef1207759983be6db0193a41f6a36008e9f604e9b600dd869acf8efc00028f78a),(4,0x53533333233,0x1b12279c000df7a3cc02a9390948c9c6c0783f0001f5be5141b20c01881d1d26d86992468c5a67a326),(4,0x553353253153,0x236e56cacf079408b62ccf79be7e8db60047b378a230009d17fc8d80002aef8522a5b800013ffa9316),(4,0x305205105005,0x30059580022af681a7b4629b05f4af4199040bf90694ca04b676001fb5a83c3605f295f6ccdb60004d87cd2300762d792),(4,0x215115015505,0x17326010e0f20c3603d97a15340d8941d0143abd0136002322fc26df2721923840623c6),(4,0x125025515315,0xd8114830001e7692224394db68cd806944f7ecdb1490f6da0a58014b6ec4a78c5a6d811d7590de2),(4,0x35525325225,0x81f21800b33fc067de864d80050dbf03028fbc50159c58e8ce8a10c001279fcf9b60e232349362c8bcc0005e7a852),(4,0x535335235135,0x111c1b602d55d9412880030bd0520d80c4b6000497d0141a0f40a9b648800fc7428c798de0009ffb1e),(4,0x355255155055,0x8671249a1143003b4f7024d8026939814c15c1f800088af94983ba0b0831cc1309ffb000b3fa28a0c01aa07a02),(1,0x555,0x4db150ce1fd721ca)]),(3675784,[(4,0x300200100000,0x5016486002dfe89307c59c0210177b886c000a38f6640381d37fd36a7c47f4626c0028e78a0a2f3062c04997edfa),(4,0x210110010600,0x1014f6f6aa1b7c9366404459ac04cdb000ce63d430038ee7dee8c30bf4e6728188003e1f96),(4,0x120020610310,0x2000779ec602ba5d0c98ae67a3d30c007bbe2e6f6c0c467fb0136ce8029b002c07fa5b03985763e),(4,0x30620320220,0x183b6e60d8600e17ea1893430a3f9004c0043e2f55b6018dc6a086d0bc425d392f99c00e27a14c79a3c8000287fa2),(4,0x630330230130,0x1b7402d391a31501f6e0079d840893226d136fd21dd802c27080510d91888c0002ca7b2),(4,0x360260160060,0x21b1924db3a129814286e1e880173390e36d806711ff644a879c185f0d8e53003b13c9cdc2),(4,0x201101001660,0x6729580101ea81026b330ab6c9cdb70b6000647e6d40fb2df76ec66a4d846),(4,0x111011601301,0xd84c618006ede8740976bd9a21800d13e4bb568d9b306e5ec000bf7a048c03823be80d30054bf766db06),(4,0x21611311211,0x6c12c6e881180140ff94a19101090e88d4370801026c000c25d06d03e65a33ed8a0c6),(4,0x621321221121,0x1043801dffe857ed80055fef74d800b59df83615069d60664db1692e4e7ae4612af8020e75075b031bfc000a5d7da),(4,0x331231131031,0x5023982a575024d81c657b830fb0f800259b444da23933308256d8d04cc0029cfa39236c889ba),(4,0x261161061631,0x1b319335d04db6a9b003b19ff8db8640cb87d0cc080d30306b4226db46),(4,0x102002661361,0x36000bfd7c140005fdf279428c3605fd7800a5cbecca1b9b1d7eb8003d1e502b8c08aa746c1422a),(4,0x12602302202,0xa0936014275eeb6dc979f5076d36846b8c6940f1b46c0060b3d9368e80041a7b10a7d8452039873e),(4,0x612312212112,0x131346d16479be007ca39606a4c8465b3c4ad313746a6dbf351ac8db66f9802777d82),(4,0x322222122022,0xb27460661b289b58c0051368cc81253cda236de054cd183556800142fba50424310bd251e4b982),(4,0x232132032622,0x4e0d808e2fb034d800141ffe486c0293d3da2d8016df00014270bda1c1ef800f14f4033600a7fd02c02a66001347982),(4,0x162062632332,0x829a6f9cac0b3a0d8148c0d00a57ba219b36db136e8a0de160284a),(4,0x3662362262,0xe7eec3624c136b181b000dab69c421f4000ddd7cb118a7eaec3916475c034da4113600133ffa),(4,0x603303203103,0x4336600a23db94a1b15b6441a09d048802af830000e13a96307d8011a68c58982f000713f2a30017d97c2),(4,0x313213113013,0x4c47ccc0039bd2d6db609b6047e44fc76067074f4da87238009a1d0c800acfed508004cf789b6007ecbf56),(4,0x223123023613,0x1b6d81183dca0030db6c99827c5800cd1c206508d14c004d6f97a8360046a7c18206d9b600324f60001de78a),(4,0x133033623323,0x80109f6360d936d01a464c7c27ff002165f06d8034ef609000955b4109b0a883da905072),(4,0x63633333233,0x100b6fa3c26c9b617e8ccf4226e11101a6c9d821b7c8c022a0da0531589d41c2),(4,0x663363263163,0x436c218e96cc001b41c81b301fafb78b008fe68a91b110b5da108d2519d1939b6e606e93fdf2),(4,0x306206106006,0xd96454ba51b0088c74724731c7a287a188d8edbd97d0e82aec027ee8183121ccabd2f3675782e7e64409a12),(4,0x216116016606,0x6d8010f67c962a54b0007d6d50253404293f0000887425693b0d14c01741a809406fad0fd8a4009fffc8c12bd812),(4,0x126026616316,0xb06daa2def4609b12846e68b6c00076af9440126ea7a3f3007386a06c224d00022e5ec527de8daa),(4,0x36626326226,0x26093b48d013dc239406400da7d0136d481ec06dbc00181790344617823fe86601e37326),(4,0x636336236136,0x4de1b04e8ad1dac1801f02ff360320f00010d3c1989f43a01a6d53417457c0022bfd1434fec0003b0fc6),(4,0x366266166066,0x8c032fc3e4db00009abd9cd804ae7ef1e0f800871dce6c05fc5d1c6d804a9a3336000cabc0800728fc2),(1,0x666,0xdb2c20d3732c9c03d1b2)]),(3716744,[(4,0x300200100000,0x100829ded87eef3d48d803a5d1f24601ed17f2361d25c6a049b6c8e02add1416af219a),(4,0x210110010600,0x1031a30016af40bb6a95b00341df9500213d2530d9131f1e28760d3697df3464606f8fa32),(4,0x120020610310,0x36f03b3f906892845818c27680950c01fb6c126db00111dbc9183000694fe662876d19a),(4,0x30620320220,0x14000114be483ce41b3440683e005da7cddb00a9bc000aefdfa6056cd439b07f697b67cd800515f4a901e2),(4,0x630330230130,0x3183046a7e669b000eb979222a030007e3609a6c5b0a433c00021a7d26c2cc13c0013b390e36e80ca5e5a42),(4,0x360260160060,0xd8941f21d903eec6000477e67d3a1837569fb043608356836004135e640b4f007f74d4db6c6015001e0fe),(4,0x201101001660,0x6d802d6c1e66daa1a1f21d2c59f3e00262ae8a5401faf0009c3bc0656f9bb4d814cbb0003b4fa560d9e),(4,0x111011601301,0xc11573b30631283002e1f4131148c86d925098b4f9add18683566d7e287434f609bfc9f432),(4,0x21611311211,0xa1800056cf74c02221610524dab36070d98721291b6dbad8019cff09b26bde0030939de83dfd82),(4,0x621321221121,0x65b94d0d615c060017cf3748d8ccefd2d2d287700c83940ab09add0c8c22ed8628206db436c001ea6fb2),(4,0x331231131031,0x18af807a8b3f984f0f47a6c0612f62602177437483680465cf28319036fd186fcc223b6a08e),(4,0x261161061631,0xc07c06c30504c2674726dba4c00297fb4d81b54fd002120038611a83b30b2eb45304c7f476e),(4,0x102002661361,0x1b6011d65e09801709840c9b30321e8788054f71fa5a6400080ff33760c13dbdfd1e9c5f7a4e107860de2),(4,0x12602302202,0x9b748050a0680cc231d1461c310dbc7c0005e5f849b910db68e),(4,0x612312212112,0x26db05b6000ec3eac389c8003827f60dd3b0d52364cc82d04c1f7d3629986232bf21c21484e00552684e),(4,0x322222122022,0x4083540012c68e9b012b3dab493b0c001657c2218082739f0402cac0042da3c4c04837bb4800cd08782),(4,0x232132032622,0x3feba5bb619fdf0019913a1e6c00424ff9a061ffc668cd36e44ebec00a07dc26d97bf90cd425ccc7394c2016),(4,0x162062632332,0x3288bf433402a07400047edf0db004a6d8d240002d5bfe3c500026a7d98431d8fb4687d12d20036155e97ec0a),(4,0x3662362262,0x8c013a6f56c147bdbf66c00491f07e80edb68254c0c011a6969b6e8b12c0369e836d800194f8a),(4,0x603303203103,0x360161980015e34331706e74b60040fda6db00453f61dc9c10a3414d823c4d14c041fd876),(4,0x313213113013,0x11b1de1af46281da0003f3dee9b601894ea06a832a486c5a62105f45280057d70001596a0e918000ef9feb6df2),(4,0x223123023613,0x2836d8c0b69d8042005e9b904127736d92168d3c4eea04e6db0017cfb85832f13fbec9e),(4,0x133033623323,0x120c001127da8d9ea68dc82336c0008b1f087f599a83087f9062d00064af6e10d8039cc3c92000cf9becc07b2321da),(4,0x63633333233,0x103c10e9042298f3243dff2001077da004c287c5ced1836d805435ed0db00179fb44b676011d3b0d163da12),(4,0x663363263163,0xb001d0b6a1c60a3c7dbaa1b6e4db16681818267b0431107b41736008159e0986dfa),(4,0x306206106006,0x1c185f87c3d18506c94280ee0001b8ff4e039ef5941484364db6ecd824e4bdbac356),(4,0x216116016606,0x36d800a81e86de228324d3da304980e41fff82012f01d82a980329e418db76),(4,0x126026616316,0x28360025df8adb6c1310dc9800ee7d525fbe41b432f3cf37ea86046cfed9145643003bd1fa0a),(4,0x36626326226,0xd9a1b8e741a6c000947fd4c05447e62a1b24c57e7d41a1180f001d413f2941b031893a2542002d95fda),(4,0x636336236136,0x13667abfba0023ff6c111b01031e631221f000defd1e6027f76069b02ae774326db0003fdec810413000229744a),(4,0x366266166066,0x366ba39b6d83f4db3ccc13d1210cd50dbe36f61f694e9c9b6c48184e7b76e),(1,0x666,0x317f3f30479ebdca)]),(3585672,[(4,0x300200100000,0x1b6e170417938f68698a9b180073274111b5720632300105308248dbd48db54062fed8a),(4,0x210110010500,0x653b0d0db66940a0001339bcd6d0cb83000595b9df1836c8218007cc7c136dbd16560443a346),(4,0x120020510310,0x800663f4584c2f002c537b6446db7301db680941b62639bbc0010e37aa42265694a30197ff9046),(4,0x30520320220,0x10c17b3800f59a822db6581873e8898ac70d24db6ed8800dbf46628300037cf82d804ebea1e18f740a),(4,0x530330230130,0x6c217cb6182cf2e8ddc42826d0bdccf0839141930c2d6d42141593d38dc0c7b96c62),(4,0x350250150050,0x407bff000266f9b2334e419073e6c401953bf588601a87b726c0016dff136db6cb6dd2),(4,0x201101001550,0x478b9ca6c1a6cf803be866db7cc85ce015cb9ba2830012079a50db6c22a),(4,0x111011501301,0x9921fd2ea16c80043fec8db60f30fe4293076df6ccc8a90328de00118cff2c10470019e746a),(4,0x21511311211,0x14000d8df89b6c92ede8d4982917672169b009d7dc8800bc6c0005a7a2281e25800ad9d8108df2),(4,0x521321221121,0x2bef4000e13d92836488c0002aefb36c01071fdf2407eb90dc18114fd4358617e02750e811c09900047efc2),(4,0x331231131031,0x80037f78ad0746d1216c8004b27dba137b73649b6dd9161b9ea20633477d8ba1b26),(4,0x251151051531,0xa0c002d2ff4c2cb6721833600a50f6c8d82a89b1899c0d20012f6929b6a60d2bed8a),(4,0x102002551351,0x24bf8001b30fd7b5012ad4e8729b43b1b002c39a50907a00497fb5608310b7ff436c68becd259b6021559d02a031cf604e),(4,0x12502302202,0x1fde6c9601cb3540e46dfe013fec3811b669b6ce7aeffe815b669300c2dfb0b11d2),(4,0x512312212112,0x284e6270238001bff41486d9e353e96934a600f4fcc4761e009feba82a6228b005e7c821b048a8c000c9ba9cd83c05ec63b6406),(4,0x322222122022,0x1b6d1a0217aec13c4000908bea4280ee5c3283526dcda020d14e8e64db93600179ff2),(4,0x232132032522,0xc095e9b046c0590fd20874c0152ff6c6dbb987f43800a99d046dbcfeb710010bfb804436002ad7d2),(4,0x152052532332,0xc221e410db280250d8ac1904dafd8d159b6c4c09c39e33206976e3a04f49593001981a02),(4,0x3552352252,0x185b7d30807a33c000857f364db126d80032f3e09301ef1fa0aee6b0115ff3064600452df536c36230f45a),(4,0x503303203103,0x132679000152bea6da1509aeba252001b1becc5f3fc002ead8a4db6036379e46c2304d74f5436df9b6d2aab56b00a),(4,0x313213113013,0x484100735b408400142df64db626144743248031bf7f0b312ee0024e790f4c01ae7b646de2),(4,0x223123023513,0x1237effc00101e86cc306515cc8056c2e1176809b6c15f026d40d9b6c936005c03f96d3052),(4,0x133033523323,0x19f7c03a13a82360394790c4d9f40fe405811c5e00025ef54d01bfa2001839f3218a6dbb4c00851ed9a),(4,0x53533333233,0x2024ef60604cdcd00d9b7e6c000a78f9b23762a7b00d3b080d362b2898004d67b9e836db2),(4,0x553353253153,0x241b56d85d9cce827360026acfb31722b0034e0e7c982589f66a20268902e8973091be017282bf6e),(4,0x305205105005,0x1202ec13ec1841dfc016b1f7bb36ec88b9b1b3e3dd2130418834230041e682855ed419b30dc2),(4,0x215115015505,0x2836e1b1cb9b264017edec3c402c058fd852040436012a684adbf50cac29636193005e7d425131fc01b3ba7a),(4,0x125025515315,0x10366a021f5ecd84cdf6c009f8cf0361337e000d64f1506aae8736c12c090516f9cdca),(4,0x35525325225,0x69074d92a198e55e896c00b67a099b60fa0048ff4f4c03bb7b6cec101e1052),(4,0x535335235135,0x68000a2350b30751ec001ae1f95024afa71b62c506009a1af858039afb9490000754fd8a13097d61d29e),(4,0x355255155055,0x1b001443d836a2530445a0321f5c0023c1f340c060606f3da0243000149ffc1c61a321aa),(1,0x555,0xe81b680c0db86)]),(3688072,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g12ok : ∀ e ∈ c10g12, c10valid e = true := c10good c10g12
abbrev c10g13 : List ExplicitEntry := [(3229320,[(4,0x300200100000,0x36c000865792d806b0a7b07c99a8236a9b001c27b6423648a0004be1f05059a73d6),(4,0x210110010400,0x207d87f6cc4364898a600cf395e46c1101205fa51b0099a6000369d0d6db01b0d7a1286dd2),(4,0x120020410310,0x1b4e011761022d801391e4d3600146df71517a0023247c5086d4db655b170014c8e869b6db09ebd0e1e),(4,0x30420320220,0x6d807247f612201937fd826db0429a7b0a36028ac90093680d495f41a70f18315b60017453f5e),(4,0x430330230130,0x1b3345f2f43941335065dd0000216fe1018aef000834d1111d780509a8311b005fb87bb34829b6d82),(4,0x340240140040,0x4c0179f804504fa9f21ba72e3ed86ed80f903444c6641e001194f68e4065cfd31a82873fa0c8f6398a),(4,0x201101001440,0x32e156009fc78412e63f5934062020546bfb0e2c189353601ec4cbc5f30e82cdeb9941a20041aba83a),(4,0x111011401301,0x9ab4401ad38d10c04e71feaa6db6db1b61010ab807422401d69800140f4219878a112c70f666043d3db56),(4,0x21411311211,0x110954f33743a86c0c5fb696cc0ce8b7b758439e8fd360a19e64880441d43121c1c823005dded03a),(4,0x421321221121,0x18163f47995ebed00336db000d06ffab6dda66964e0012773a804b03000297b4366c065ba79b00263cf76),(4,0x331231131031,0x1b6d91b648bf2b9c1b6dc39b6d4d80058fedea6470606c3c2016),(4,0x241141041431,0x8d8333b7479ead8a6df801756f90129c7d0c1500a37a0db68e6db07e2376),(4,0x102002441341,0x6db4591f2150bc02f641f4606b90e8d48d8584347d8986de32836d133b3c58007c3b5036),(4,0x12402302202,0x1b0e45ee60c8c0eafe801260407e61001372cf019895b0a2184b3b00185e9e9811cac20a0800274079a),(4,0x412312212112,0x403a3dd870c0f21ba6c019e30002cb69c604c4ba12981aa0d880fef2818e809b39054db6f56197321b2),(4,0x322222122022,0x4db1b608500032f3b08660005343e550df984acf62842246001e7600118f376),(4,0x232132032422,0x138f460a6dd230bd042f624500002d65e4cdb1d8e017470430020e7c536ccb27e4182),(4,0x142042432332,0x4600c9bb0762181493b9f490a5a10c26ea7468046c008bdfd9308077b0e400c1cf78b3051c6881e1800d85a832),(4,0x3442342242,0x10985bd11565c0010b179a6e201e16000308eb36d8020c7cfb730373f80050934e340bb991a4a675c0d180403bb9800704ec62),(4,0x403303203103,0x2001536f4086dba44b73930c507d8230ccd8243f08053500e0e7c000ec3b10ec1a5b00258f2006),(4,0x313213113013,0x43f68868fd688e4008eb6a00e609609c00059fa8691908b2aff45246426642b65d822),(4,0x223123023413,0x24001f19e82401034f66cd80027d1e26db466c037ee8236db34103000db7ec9100260137ea),(4,0x133033423323,0x84ad9dec4d800268fda5000dc5308344c2e6db64437a918045da8026d98800293fb6),(4,0x43433333233,0x3d94bc47d053301086b8e8ce906000d73fcd81814c001dce103246c5d354db63e03c5c4b08ffc00258fc6),(4,0x443343243143,0x26001dc5f846cab47f464d80808fa420ce073066a82bb0e86ad86d612930000d77e4a0c00d558000c31a5a),(4,0x304204104004,0x36b300abb46e6c26a96d8b71a07980402dc013015a6ed049b23a40ba2fdf919cb90d82),(4,0x214114014404,0xc009cd788401ed7f3d69b088f3b69e4dfa6c4248f6000131fd220777001069d86336d8280438dc81a),(4,0x124024414314,0xd821a60064198008d8bcdb600139e782db74980766b1e84080fc01582fbb26e8c4133b00005dbf4e),(4,0x34424324224,0x6c006bffc190deb506ad368b08ad80263e419300215ff06474c30e4671c81182ee800164f8a),(4,0x434334234134,0x419aba3e235028a7404c89eec00231e874c000461fd50009f5ee6dba9810f5b80005e7a1b20db72e),(4,0x344244144044,0x233baa5ca003023caf611210000e27f0d8074fd84aa1b6261fb4fb24c0679d8005030171ceffa),(1,0x444,0x65078c8804e9e3416)]),(3327624,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g13ok : ∀ e ∈ c10g13, c10valid e = true := c10good c10g13
set_option maxRecDepth 50000 in
def c10rows : List ExplicitEntry := (((c10g0 ++ (c10g1 ++ c10g2)) ++ ((c10g3 ++ c10g4) ++ (c10g5 ++ c10g6))) ++ ((c10g7 ++ (c10g8 ++ c10g9)) ++ ((c10g10 ++ c10g11) ++ (c10g12 ++ c10g13))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 19)
    (selected : c10mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1)
    (hrange : 3543010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6140110) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=9) (cut:=7) (depth:=3)
    (prefMode:=c10pref) (by decide) c10rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c10g0ok (goodAppend c10g1ok c10g2ok)) (goodAppend (goodAppend c10g3ok c10g4ok) (goodAppend c10g5ok c10g6ok))) (goodAppend (goodAppend c10g7ok (goodAppend c10g8ok c10g9ok)) (goodAppend (goodAppend c10g10ok c10g11ok) (goodAppend c10g12ok c10g13ok)))) hp hl selected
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
      have hb₁ : 3543010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 6140110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 3543010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 6140110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 3543010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 6140110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 3543010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 6140110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 3543010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 6140110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 3543010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 6140110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 3543010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6140110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 3543010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6140110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 3543010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6140110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 3543010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6140110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using hcount) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H3_R1_H2_R1.H3 := CryptPrime.PacketNew.excluded
