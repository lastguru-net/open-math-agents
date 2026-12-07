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
def c1pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (6140110 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6140110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1)))) : p ∈ ([] : List Nat) := by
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
def c2pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (6140110 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6140110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2)))) : p ∈ ([] : List Nat) := by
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
def c3pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (6140110 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6140110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3)))) : p ∈ ([] : List Nat) := by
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
def c4pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (6140110 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6140110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4)))) : p ∈ ([] : List Nat) := by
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
def c5pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (6140110 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6140110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5)))) : p ∈ ([] : List Nat) := by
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
def c6pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (6140110 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6140110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6)))) : p ∈ ([] : List Nat) := by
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
def c7pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (6140110 ≤ (Nat.ofDigits 10 t)))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(3786240,[]),(3735680,[]),(3833984,[]),(3817600,[]),(3753088,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(3851392,[(1,0x0,0x4d898094bf26)]),(3737216,[]),(3835520,[(1,0x0,0x8080dbcdb6dca)]),(3778176,[]),(3749504,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(3847808,[(1,0x0,0x581ba106e4346)]),(3819136,[(1,0x0,0x60d2dc84ce)]),(3837960,[]),(3850248,[(1,0x0,0x34e252)]),(3834376,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(3719688,[]),(3817992,[]),(3769864,[]),(3839496,[(1,0x0,0xc537de8c0a)]),(3782152,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(3851784,[]),(3833928,[]),(3719240,[]),(3817544,[]),(3835464,[(1,0x0,0x1b74b0b6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(3847752,[(1,0x0,0x208c1aa)]),(3720776,[(1,0x0,0x187421402)]),(3819080,[(1,0x0,0x440162032)]),(3743880,[]),(3842184,[(1,0x0,0x9b14852)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(3740296,[]),(3838600,[(1,0x0,0x6c13eb90e11fa)]),(3752584,[(1,0x0,0x8c5a84812)]),(3850888,[]),(3736712,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(3835016,[(1,0x0,0x26c8d9a)]),(3720328,[(1,0x0,0x8c10df2)]),(3818632,[(1,0x0,0x236a6db56)]),(3774088,[(1,0x0,0xdb4699a)]),(3745416,[(1,0x0,0x476a1a2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(3843720,[]),(3786376,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
set_option maxRecDepth 50000 in
def c7rows : List ExplicitEntry := (((c7g0 ++ c7g1) ++ (c7g2 ++ c7g3)) ++ ((c7g4 ++ c7g5) ++ (c7g6 ++ (c7g7 ++ c7g8))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 13)
    (selected : c7mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1)
    (hrange : 6140110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=6) (cut:=7) (depth:=0)
    (prefMode:=c7pref) (by decide) c7rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c7g0ok c7g1ok) (goodAppend c7g2ok c7g3ok)) (goodAppend (goodAppend c7g4ok c7g5ok) (goodAppend c7g6ok (goodAppend c7g7ok c7g8ok)))) hp hl selected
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
def c8pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (6140110 ≤ (Nat.ofDigits 10 t)))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(3786240,[(1,0x7,0x6038fd8a48300389fc6)]),(3735680,[]),(3833984,[(1,0x7,0x11930010a3d9a)]),(3817600,[(1,0x7,0x618006adfc355743b6)]),(3753088,[(1,0x7,0x60dba59317f21a2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(3851392,[(4,0x5420,0x236021802b31f88433282e44236e118644180a),(1,0x6,0xcf3c0857fb05d0d5b555a32)]),(3737216,[(1,0x7,0x61b7e10dd2)]),(3835520,[(4,0x5320,0x1b6f83b6f2a1787c81d9b7288030c7b84dea1e174689c2),(1,0x6,0x10683bd6a1be6)]),(3778176,[(1,0x7,0x2174bd850ab5f00165782)]),(3749504,[(1,0x7,0x15968d18406d1a73a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(3847808,[(4,0x5320,0x1b0aa21fc89bc66226e68a280012b3f536e2887326d908dd2),(1,0x6,0x361660091b16)]),(3819136,[(4,0x4320,0x606db136688dd7876fce502aa14363600c47f24dc1b600267f46),(1,0x6,0x1b6e8c584f1a)]),(3837960,[(1,0x7,0xd779e3089ff42a)]),(3850248,[(4,0x5410,0x368880883d08c1004c190cd3474d742740a0f7f0a3021b8de36),(1,0x6,0x71c398281306c1a)]),(3834376,[(1,0x7,0xc26cb264a762)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(3719688,[(1,0x7,0x180ae8f01809f17a2)]),(3817992,[(1,0x7,0x40843c0109f318101fa)]),(3769864,[(1,0x7,0x4686d8a)]),(3839496,[(4,0x5310,0x6dba202084fe48c0eb43c4cc7a6d82c849b7c6da2),(1,0x6,0x8d8b6d9a)]),(3782152,[(1,0x7,0x1a230dca)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(3851784,[]),(3833928,[(1,0x7,0x464b6416)]),(3719240,[(1,0x7,0xb0dc870250f47a)]),(3817544,[(1,0x7,0x2300509e86dc2)]),(3835464,[(4,0x5310,0x1b6a91aa4da1ba02663571a093b53f362e),(1,0x6,0x130b4031687e9ae)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(3847752,[(4,0x5310,0x6835690c4502100acf920726d0472a24c47373140b7476),(1,0x6,0x3113ef409816af416)]),(3720776,[(4,0x4310,0x305bfa3a8d8336db61bfd741a66820c203d2108621f8743a),(1,0x6,0x3fd840a82fd6c4a)]),(3819080,[(4,0x4310,0x22855b70c5024dca6e0083d2cab444d8a),(1,0x6,0x3661a8e1042)]),(3743880,[(1,0x7,0x1b601727c94bf6d012)]),(3842184,[(4,0x5210,0x3a067e3876114d1106e8dbb1334d1536de1813ae1072140e2812),(1,0x6,0x506d9101cbb4a6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(3740296,[(1,0x7,0x36cd21a)]),(3838600,[(4,0x5210,0x30edb6c53037ed80286ca7223868f930c00c47f04152ffa22),(1,0x6,0x1b9580560fc2)]),(3752584,[(4,0x4210,0x132062287661b646dc39b27cead256de2283810d92),(1,0x6,0xdb1283061fa62)]),(3850888,[]),(3736712,[(1,0x7,0x1665d1c9726a0022ffba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(3835016,[(4,0x5210,0x1ba0595234131e84740a1949a08ddf5a8426db4544a616668d16c0688fa2),(1,0x6,0x40159c6c32)]),(3720328,[(4,0x4210,0x6c14376621f28c07d1f149b640ee74441b93005e7a1088bd801427ba),(1,0x6,0x1b602f4db00e)]),(3818632,[(4,0x4210,0x8074b9a41b6a906e43736dbd4e406fee872c15640db10a02e),(1,0x6,0x301d18f234822)]),(3774088,[(4,0x3210,0x4db730393bd20e4dd981d79d1536f928001459f8603fcc10bf630c18d6),(1,0x6,0x665a4adca)]),(3745416,[(4,0x3210,0x36860588d390ea3503324a6cc4bee8264e2c0fc8d9a),(1,0x6,0x851c8686d8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(3843720,[]),(3786376,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
set_option maxRecDepth 50000 in
def c8rows : List ExplicitEntry := (((c8g0 ++ c8g1) ++ (c8g2 ++ c8g3)) ++ ((c8g4 ++ c8g5) ++ (c8g6 ++ (c8g7 ++ c8g8))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 15)
    (selected : c8mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1)
    (hrange : 6140110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=7) (cut:=7) (depth:=1)
    (prefMode:=c8pref) (by decide) c8rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c8g0ok c8g1ok) (goodAppend c8g2ok c8g3ok)) (goodAppend (goodAppend c8g4ok c8g5ok) (goodAppend c8g6ok (goodAppend c8g7ok c8g8ok)))) hp hl selected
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
def c9pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (6140110 ≤ (Nat.ofDigits 10 t)))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(3786240,[(4,0x86848380,0xc80004707fdd18127c9d0a8206d89b0007eef832836007b4bf24db64d300227f72c0c3a),(4,0x67473707,0x1860445750058c3400b855f898470f6840158b7f9a1755d80048af2044d8a40134ebd1c5f87219a),(1,0x77,0x37029b01e41db0cec980022ed19e)]),(3735680,[(1,0x87,0x39b56cb5b30b4a000cf1ed9a)]),(3833984,[(4,0x86858280,0xdb003b9f9203aa7000f9f4f763e5dec321fdc86c14db0800294f04479fb6cb6dea),(4,0x67572707,0x40448972ad802d97833055bb000963618d036db0623e36db14c1e9b50604df2),(1,0x77,0x663ffcc0c411583dba)]),(3817600,[(4,0x86848280,0x46d989377b64d321881006fa0b369bba2779b0072ec00152fc91d88e876820001bf792),(4,0x67472707,0x30021c77a8d800295fda306d8036d7c93889697000285e14db6eb6001137e1362c0cfe036db46),(1,0x77,0x303aa9b0c8401157fe8e)]),(3753088,[(4,0x86848280,0x6c0393f4012339b024d7b6236d11b7378024b578185411a22381b0004f1f936d92),(4,0x67472707,0xd80f13e6186d82d92fb049c7d5c49ec280f47f800d4769e9ac0d728c0028dea36cc635f5262519fdb98392f800a31a62),(1,0x77,0x1855b9d20d82bc0e782)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(3851392,[(4,0x50402000,0x9806896f066de268cc5c4df2299a808911b124dbb726c84000053df36),(4,0x42220260,0x15b5807e3475820ec752601b59b1261db73609b01d2e1f80c3004429e0936d89c563b38000fef6a),(4,0x24046252,0x22122d8e7091bb685fbd8022ece816d4314c2457003f4680ec1760e868e6c15ea3dd24c5dc079a6a),(4,0x5645444,0x310d0c83b1c01049f85899f081c9b0c4037d864c226be6aa0afa3000851d2c80167ffda36000ee2fc6),(4,0x65554525,0xc1e197a0cdb60981034cc04db00bd2f5b301788bc19b86400bd87f150d07774f4316),(4,0x56462606,0x6c00b6a7a2430104ff8a0fef43060db94c051dbdc8524d41aa304842c96f3c6),(1,0x66,0x26005bff64d9a)]),(3737216,[(4,0x86838280,0x238b2180024bfc56c000fa1e6c98db23cc3d2665a3b66dbf1d3740660e63fec46088608e000fef6a),(4,0x67372707,0x1347c007d27c0206094c4af469b0136980028e71981427deb10c006b59f26c1953e9f2c8db68602cff42),(1,0x77,0x4602de71fa4ee)]),(3835520,[(4,0x50302000,0x1b0032357a380b36e37ae01ff5c015b5987b40053c67c9cc008eff661816f6fc8846996036e14afdb66),(4,0x32220260,0x4604887dd844dd0001475f288061271249bf80041effe84c2f6e0db7ecc0c9dd00e6db06),(4,0x23036252,0x28087001c36bd944d59002ad7aad8034cbf366d05f36003067d26a00e826d152646d92),(4,0x5635333,0x12768c0d4b18041ce0019e64306506ed0ef3c3c00bbe86f511ac68fc48160497f0a6c22),(4,0x65553525,0x260bc5dd844804a386c4315968017efbf0947d09360b01b0002f3d0cc36c1500c32f11a001b4afb2),(4,0x56362606,0x36d8880ac517c136c94413945ee009180164fb336002883f1736005e1fe11aa),(1,0x66,0x36c08d80606a7f2)]),(3778176,[(4,0x86838280,0x100a637e806051ce6ce6a34200171bf34d8003bb78329a0d19a6cdf61e70cd495a8326),(4,0x67372707,0x26dcb036c1bc5e70a809b6c0054be376c0ebaf4026db7e4d9a4dc2c149174a),(1,0x77,0x94fc83f1402d0b7dea)]),(3749504,[(4,0x86838280,0x8d8d28c67a2498000cf3d9c826700ccaec11a19268e74c25f8e21012931d0e9430327a),(4,0x67372707,0x60103fb768727b0022b70a6c005243f22befb0669b6c5db00159fdb2600ce580032e7721bc712),(1,0x77,0x6d8001337e08c255a7e06)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(3847808,[(4,0x50302000,0x8503fdaf409b022c2bf854294d800a3b7b88199f68ddac180a49edaa596c03ede46),(4,0x32220260,0x40d19b669b607297788730366c0597cfb4debcc4bbfe04800227cf56),(4,0x23036252,0x100ab423fc8c019ec3c1f11807ccbc1144300893a1d31fae6460a04cd41ca63091a37c90c0266ffd2),(4,0x5635333,0x26dbb506d9350c501bcb36fb1e82e68c59b8cf4a0f71b00999178a60d88e4385972f722),(4,0x65553525,0x6836851f4f9bd4c14d487d1000d8decc8c0ebcbd8bb6d9a99f6ece330ce298af9822),(4,0x56362606,0x313b49ca342e6cde468ddb649b01bab8c981b74400013ffcb61e9335037e),(1,0x66,0x2d6d2000051afe0a539a2)]),(3819136,[(4,0x40302000,0x183333002aa73ad820ffb6664255eac004023a8c32938d36daadcb3061a7c0013c7a19c01954f336),(4,0x32220260,0x120dcac1b60e3003c5e86c5320b0ae5edb136284d1f045807782c8816c00545f42),(4,0x23036242,0xc16b5a8375b6cd100a23da9b02c67d93398fe629e9aa86d8b90c9c83158960f99a),(4,0x4634333,0x1c1f66dd09b629a31e889b621863a9880cb030f23601aaa2f048c003bbfc03edf01306bf36),(4,0x64443424,0x1b6c00cc89e22360967e4376646ddb941b099be7233075b2c793186c4c7797005d0b496),(4,0x46362606,0x1b600b87fe06d9a3550150bd46da8809b90069b4275a41dc3f1b0c99b900c7129c6128700c2f2182),(1,0x66,0x1b318473062e681bc6)]),(3837960,[(4,0x86858180,0x9b458be4e64c0a1db00131ec11b2bd5d980a7009ace806d9336003fbf136c06dd3db2),(4,0x67571707,0x5fad1998a07ec42814d5c06db047ebf0010a5f865aaff22a1b177bd3a326),(1,0x77,0x8d99bc33006f7da6a)]),(3850248,[(4,0x50401000,0x107393a0be62fc044f984a605ddf09a0e744c0011268a8442f431746e5cd800f63fc486dfa),(4,0x41110160,0xdb6a6c091bc001c7f5a0802867800cf7c8b60113ebd51ee0e16306e86dda86df880081f605e),(4,0x14046151,0x864f46d130033af926dca4372a422f0e6e8060a63c0e20288be604a0a086),(4,0x5645444,0x8db56d853a8360d18000c41ecb020cc3d7c8942049cfb609b44605cedd12e),(4,0x65554515,0x6c002fabc08027bfdb22416cdb760600022bde2d20003d6fa13f4437c6429d90dca),(4,0x56461606,0x4024cdb04ec1026b0151b150120fb054cf6b1e1633fb9e3a112),(1,0x66,0x2c36319535d23fd940da2)]),(3834376,[(4,0x86858180,0x3602c0e436dba543336906491b762324c11f5cc404e760014bf3a),(4,0x67571707,0x3599b6003f4b8421b541036c940395fb04da30a7f84d189b54800fe9f00b4bd1b2),(1,0x77,0x69f23f2321f2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(3719688,[(4,0x86848180,0x50d29314d801e87c5edb84da4154d80583fb24401f6f7691326),(4,0x67471707,0x608e0e0012ab302510588dbc00d5cf24a001edc7ba202d9828e84e2520d8003bbfbbd2e36000a0378a),(1,0x77,0x321ece89c0406d570a)]),(3817992,[(4,0x86848180,0x5939098436071afde2c7b1de001565f050617587752362d41b020685740db14083bd5f9822),(4,0x67471707,0xc65f9c1967ff4033308b6000463f8ec4b57dcb0a7b80212ed736dea60245878a),(1,0x77,0x14001a03fec8dea)]),(3769864,[(4,0x86838180,0x3a020c11a10d77f9b74c12c2e60e90177e9a334dbd36db6ca05fbac08d805e5f60e),(4,0x67371707,0xc109683ec088d9b18a57000434f0500288f0003c5fe482a06b9e11b05ff8b4a448bcd164dcd9a),(1,0x77,0x445a31303eef4a)]),(3839496,[(4,0x50301000,0xda35b0004fde4a60415260036ffb96011dff36a1bc19c7a15087860ddfc0062cf7a),(4,0x31110160,0x1b7a59fb0e5350b001fde74db6e6999b60400ed92fe6),(4,0x13036151,0x8a03b076703202509b9110c8f160da0d1aa4ccd22408ce1366c66d1da),(4,0x5635333,0xdb153246e04b4601a7b9911b36dbc7341d26daa),(4,0x65553515,0x18862dd414a046fd36c00d9bf8cf6c0409b00e6c014edfe1437ad430317f0f84c018ab7b16),(4,0x56361606,0x41209ea47cab40cc171de614b6daa6d800581f128364579c04d5de6d800769f8a),(1,0x66,0x18c15000d0dfaa)]),(3782152,[(4,0x86838180,0x14300f87901d8732416060110f31b62a0d3bfb5a360a6dd001bd0881d15f486),(4,0x67371707,0x6dd24041ff649b0020edfae708163dccc3068d305378ec4a1988d92),(1,0x77,0x9be511cc066c77a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(3851784,[]),(3833928,[(4,0x86858180,0x231236c88c4a000492f44d8019f7f5436c910c0e52d0c80a37da2),(4,0x67571707,0xd80653c869ba702e4ed06b2376c82cc43f7886f5e8d8bb1ec146e8292062855dcd92),(1,0x77,0xa01c92e805b2822)]),(3719240,[(4,0x86848180,0x604c4ba3162f83d00f10c01fad408c2a36da004a0c921b68c46369076),(4,0x67471707,0x130f2f7610008c9086620152fd8a46d91b00554fa45dde01f77e80060dda),(1,0x77,0x100250fd9b00285fa6)]),(3817544,[(4,0x86848180,0xa01dabc002eaff183340c93649345cdd0868b6e9086004c678206042),(4,0x67471707,0xca80ba0b993d30671f7a4db54c509fb41a5819f8fbd39e6ca0ef401052),(1,0x77,0x183300455cdc2)]),(3835464,[(4,0x50301000,0x64811b7461bb20efc8339b01359f7e409f8ec0a980e99e10098430cf432),(4,0x31110160,0x2300ea39808c24319020cfb67a4ca30eba126c0c91a7b0294e8160fc78039e7c4dbe6),(4,0x13036151,0x3300b6da260549f411006b4d41d452b1b0c868014c7a1d300ecc7a19bc850d0f567a12),(4,0x5635333,0x6d802a0bd820809b7ad1809c33ed2302e134e6a0c7202a6d0c33fd99e98e),(4,0x65553515,0x900cbce88db6499876db609e173acd04c88c429f00d97d85281a),(4,0x56361606,0x6196b6b039005cbb04941b6665888e949a4147e1a3072360681b281a),(1,0x66,0x31a4dcc56d9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(3847752,[(4,0x50301000,0x10a168861d29818b74c36dbf44302209a088d3d0d8a0461b46),(4,0x31110160,0x61a1af214c09816e069b649837ca86f08d9a5ebd8545804a187a843a52),(4,0x13036151,0x1fa5ec188dda600ec6fb092fcb014d00280638f4f66b013062bcda2),(4,0x5635333,0x39e721a1b00f47a2a4fc50008675ea9b02f872146d80bdd1e4881055c00883b026d92),(4,0x65553515,0x6da98a044c4b7b90345649dc1b94d202b0601456b0226c00c99f331e99c006d3a22),(4,0x56361606,0x13b5b6017f3fcab0938979cf206e6ccb37e6040ae7a43901e3780058fec6d92),(1,0x66,0x1b6f1ec36404e)]),(3720776,[(4,0x40301000,0x2000de3cd016ae9c991042c319a840d0fccd100d1fec3421da),(4,0x31110160,0x36d89b7698483c019e698e016e8e8691c3cdb14430792d04c0ef800c57426),(4,0x13036141,0x40219404cc1b264340893ffa36691e2e86271d5dd6106a6d9109b46),(4,0x4634333,0x6db12013d74d4980226ff9b668159b6db02629b646605ca0b314e),(4,0x64443414,0x136d8497f6d95115e42e9260301f60cc47ae6d9482c20e59c13ec32c321a),(4,0x46361606,0x113e809b04d80146f88be9a85a492e6c9b02c09a4246e46c0c03fba3a),(1,0x66,0x4db26db56)]),(3819080,[(4,0x40301000,0x6d806109e24d5a00da0d41da34e400a17d19231444ff6a88ecd803adf8a),(4,0x31110160,0x3250800b9f50c4d807d1e4108c53f2836dd607c98012f6829b0be5d6c2a86dbe6),(4,0x13036141,0x10da82264862fe6a4698213e40592bf90a00d81782e874db54fef4336),(4,0x4634333,0x46390f906012a1b730a19262f51800e27445b78843666dba),(4,0x64443414,0xc1bb3060054a7eba015e7a24434c052fa42db6a8a0f89d2),(4,0x46361606,0x1810ace4089b049b1b285bc518c04e1a36250db2423e3a1340a026),(1,0x66,0x6c85bb9b81200a)]),(3743880,[(4,0x86828180,0xc36f4c283da86a10d89c1b600e57f68882f61860074fe949924db6893327486),(4,0x67271707,0x1017e1750c30dbf414c06dfd00b6434c027ff7862837e60f9e6c5be9d24c04ebd81a),(1,0x77,0x2801072f411a826)]),(3842184,[(4,0x50201000,0x1d063adec5b6df23ceca0120502be7a8bdda3604d511bd4605c0266ec02),(4,0x21110160,0x6d8a46c150db311b60918008077a34d54db666db26),(4,0x12026151,0x14006e9d20a1ea9a1334e04338bb1a61a8c4d82f05800596ea586fe3496),(4,0x5625222,0x6db1b60055af7e903a73c0023a7d9b66986edf001087e8314f21aa80c83581ccc32),(4,0x65552515,0x6dba860e512ea1288cdc01d17200edb7ee58a3840dabc837b5066906f303051bfb46),(4,0x56261606,0x801473d930901aa41bb1e9bc0328b5084db23281b22886db56),(1,0x66,0x309f7d08b0de2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(3740296,[(4,0x86828180,0x260921b444c0296fe69b00110fea51088076a1e9923041b3e81d0e0e9f219a),(4,0x67271707,0xa01c62d096d8a50003eefbb0209482051ed0d9f827d3110db9b00a7a7aa),(1,0x77,0x136c0d83426e806)]),(3838600,[(4,0x50201000,0x2601ce3fe89b04cc18c18041a6102a400665eeb6d550c536da2),(4,0x21110160,0x3073ad5fd7716a5d3c81b3648c7e4305b57deb9044db436059fd41d84362db58445a02),(4,0x12026151,0x10db610c00edbff4a00210bdd181f7bd008d426a0ea250d1d33001ff3b161d9fa6a),(4,0x5625222,0x68d34f458ce8c960c00a23c536f130579c2064860cdb4362e25ba32),(4,0x65552515,0x312b390001493c03000594fe4112600fc6d0018975b0021cf4066dc2c744f6928080c2199168a463680113e7b2),(4,0x56261606,0xaabec00abafe1b005ddffa60418bdb1740db248003257d9b80e6e5e4293d015857d40d4146b7a62),(1,0x66,0x4ecd14db6d82)]),(3752584,[(4,0x40201000,0x60641f706c08a76a1488d184090053d4e6bf33730d6df2124493e8a6),(4,0x21110160,0xd2da288db04db6f1a02d7ed258acff404a34759d9a2a4600917df2c014a6107a),(4,0x12026141,0x6013bbecdfb235779ab9c832d6a2d2ca1805d87d150df9b206d932721c9bd7b43ffb8f462),(4,0x4624222,0x2601523f81b60cdb6df9911920c5306a113129e98ac1b0360a7edc80a),(4,0x64442414,0x4075ce81314d2ea02a600c0b8418326e7e82000c47de1113c3bd18ba86d0bc63002e8d8f6),(4,0x46261606,0x100037cf9050364e6e1b6d8a4831805d63a0d61a57d313604dded8318362bba3b00e),(1,0x66,0x1320ea3db76)]),(3850888,[]),(3736712,[(4,0x86828180,0x209f3645103011c1d35986fcdb64d8152f583d6db04db1236068ab466),(4,0x67271707,0x26dbe13fb010272048436243f5ee002b2da0468bc0cd10200445a4a4dd8d8790d9a),(1,0x77,0x80960f4730c9da82a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(3835016,[(4,0x50201000,0xc22bfa25db669b00e7596061802333e48bb06c4a2384db6d8c8a2361ca),(4,0x21110160,0x26d99801c55e088000ff79181a8fb0468d6a14a32314a02e7db140451aa),(4,0x12026151,0x773cda924bc06797a3198bdfd0564309a3f403300b0de408c4d265072506da2081d3e),(4,0x5625222,0x36d1f62c157d4d051042199a03a864e4d42e9ffed824823152000c23dbb36cdda27e8e6),(4,0x65552515,0x1b64606f5ed05b36042c720498017bbed3643215bf7a19047e7daa0f3ba00802fe1fd2),(4,0x56261606,0x606d84b7b0017d3611843311bb66db976d9390055ef6041190e504a),(1,0x66,0x94036e1668c20b1a862)]),(3720328,[(4,0x40201000,0x131818dd3d592000800c25b12cc1cd7c002177cb605f27b0434af3b086088d8a613abe1052),(4,0x21110160,0x136490f99b043c2e436475855c2f3053ac00813443005a7ee9886c8c36de2),(4,0x12026141,0xc912fdbc3404b600686f91e6c2ac16102143688a024d9a6c02e67429923be5012),(4,0x4624222,0xdb130093b2c074f04b00460e9e220e43764c43062c80c5ce07070ae00617a316),(4,0x64442414,0x2836d89b46d0f9a32c0004a3fd8c01d09f281523e610360257abd8e420eae804da1061934a3061a2),(4,0x46261606,0x400aacffc1030f871a7a6dbe6405b24005008334a1803329e94c53572a608ee),(1,0x66,0x625b7741100155fba)]),(3818632,[(4,0x40201000,0xdb2200d3c68c9860dee4a00dc8c008bfa8026c12953d41c9ab9b66a023b8ec3910004b7faa),(4,0x21110160,0x4000c93d510ddb21408d816f51b1e980293fc8121de64324982800581a852),(4,0x12026141,0x60227e1049941d186dcc2b77c00704f44db6256673609602fcfa4b4c5040104a),(4,0x4624222,0x6da8200451fb7291907387c83110db266c493a5b40e402aeda0b4de9b08e2f486),(4,0x64442414,0x1b01bc7be821861be354064a00364fa839e0d596d21370e3ebd68a193bc01337eaf09e1d1d1903ea034c6),(4,0x46261606,0x61f4bb0a6b06d9e6c065bc8124db7b00227fab13bbc0115b4436dc330482f00115b471192),(1,0x66,0x2300b3a7a3e286a)]),(3774088,[(4,0x30201000,0x1912b6c034376b6289236189b34c07434f106bbcd518603cec0bb7a1ba),(4,0x21110160,0x3032dd2062600960f04c130a180389c20d503246a0c40f6d6c6b064dc0cc85f47a),(4,0x12026131,0x4603872f822b7200028df24db76346d1c81f8db082948000d43f53516cc2aa73b10c1940dc2),(4,0x3623222,0x1b6db436c0232fbc4d06c5988aab001a27494d91464ec498204e82591e3b9b03609a9a1a),(4,0x63332313,0x1800445e86c00723bc5e98027ef336007ed782200097efa408013172f69c6182),(4,0x36261606,0x6db7c5836ea649dab30000b57d19b03eefba7e64c5300186d6c124b6),(1,0x66,0xdbc36d8a)]),(3745416,[(4,0x30201000,0xdb5082461011818f67412619c0ec3523600184782603f1e4109c56312e8290203f9076b01ddbdfa),(4,0x21110160,0x2032636084662189840fb5004c05bb742b6e43ee1d2184c1e8c2f7f21aa),(4,0x12026131,0x80577b4610c00b33c50dfb4002e37911b2601aded1127c6c18325a83a202befd904002e4fca),(4,0x3623222,0x200737fddb370e606c3fa0711b74d800da7fa58203f3749dc390d81032201a),(4,0x63332313,0x36d34515a0b6853333424db73048ed1528086cd4a01e66371a3710c01f6f92),(4,0x36261606,0x304937a851b25b283cf43ea0f0e66fe60af303e56c3985924d1c2306078ba10fa721d2),(1,0x66,0x300060bbf2b2b8c030c7a2a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(3843720,[]),(3786376,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
set_option maxRecDepth 50000 in
def c9rows : List ExplicitEntry := (((c9g0 ++ c9g1) ++ (c9g2 ++ c9g3)) ++ ((c9g4 ++ c9g5) ++ (c9g6 ++ (c9g7 ++ c9g8))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 17)
    (selected : c9mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1)
    (hrange : 6140110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=8) (cut:=7) (depth:=2)
    (prefMode:=c9pref) (by decide) c9rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c9g0ok c9g1ok) (goodAppend c9g2ok c9g3ok)) (goodAppend (goodAppend c9g4ok c9g5ok) (goodAppend c9g6ok (goodAppend c9g7ok c9g8ok)))) hp hl selected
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
def c10pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (6140110 ≤ (Nat.ofDigits 10 t)))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(3786240,[(4,0x960940930900,0x36db34c028c87b171c1b6c6db54da09808b7a42db300c7c4ae814c1786f43c7203e000a5e87aa),(4,0x680480380080,0x1a06d83602693c0003eb7b33600e695ee9812207dba61f8f3000c96690791437be03fcc4331258001bf6a16cdb96),(4,0x943933903880,0x15c5804f1d1c88dea78395f30003648d42c3cff6df2340e804f41fbd44100001503f19b6db150016539c2),(4,0x483383083963,0xa0c0f445db1a4000481e69b6d894df800f6a67d535018db06a126409d31e000e407604e641fa604c0001eeec09b600941cf56),(4,0x934904883683,0x18458a6a1c6cabcb9ce14db60000378fb34a8e00906e42513033f770000f3f4800db60ba8d6d19cd8de1fad1aa6881ace418a),(4,0x384084964944,0x8d96996d0e8c30149e98003871d1aa605db1fbf336a0c1a07fb90c4436c00bcc21eeedb74430595ec0004fffe64d82),(4,0x906884684484,0xf60c036d74330490b800005cfe8cd463d001297f69908cf6478412db09867bec58436ecdb78e),(4,0x86966946936,0x483858798e0006906f048c0676b3dc0c300008f5ea8b1f80a06b506360af530015ccd15edb005281f05008487000e1f7432),(4,0x886686486386,0x49dd0c000dc0fc0202124d939004fbf62988fa5d1bc4d81fb6fba11982b6b61151ba80080e84792),(4,0x607407307007,0x63050632721da821b96201d75cedb8942ce5a329be66d9b2f0004f0ea00e4d802354fc36992),(4,0x437337037707,0x2aed418ada06cfb7e8348066fc3d0c1117436ab7877c29a4126db6c8899e436edb6006d9e7ea),(4,0x347047737637,0x19a9a8f00096fbf0edb56645100020d37eb086daaca1c9bc36c4560000751d024d92),(4,0x67747647447,0xdb00bb8dde6d803b67000e8fb14cdb6008147d911abcdb26c01af6f8b601a8745a46c54eb90de2),(4,0x767667467367,0x300efac000e274411825060001b11f6020007ebfe936dcb6c00067b7c26c002caf026d8a),(4,0x677477377077,0x1870be866a6ed11b726d936c48bab001e00ba70c302df5be502b300bf67901340c2038ebb70000d9be806),(1,0x777,0x980c049afab6c0421740a)]),(3735680,[(4,0x907986982980,0x1b14fc7db176da264530d9ebedbe640e197800aaeefb7310b280001205fd48db87b69b2),(4,0x87977967927,0x2301430f6c6899b6048a059f34db019d903f06605fbdc44dbb46c1c4013c470000917a00c245f038eca7dba),(4,0x887787687287,0x4c0db0a1ece8dda2836a40243fdb336c00009ffd0c9b09f8002737f69b68ec12c7800376fc2)]),(3833984,[(4,0x960950920900,0x78ae01ecfa4892f0b901f4378d8623fb00001f6fb263096c8645030e1241b4000b9bfe9bc6),(4,0x680580280080,0xd0345b60227f0001d1fd930c08617edc8117fc02baafe5cc3f7bc206e21b47e6e001705bad0c0d80001f43fcd80203f00011271a),(4,0x952922902880,0x5fde6000cb27d2c1369cc1905f85c00308e036c0113fff150c66a297b5619ef47ce6180004cff8a3612d6abb83a),(4,0x582282082962,0x171346010c1ff22c006f163ec160d7361911800194ffe66db7a9836c0011587aa6c018fa60001675cce60072f67ca),(4,0x925905882682,0x1402b43f0004ef5ed76c9ecd5e05436cd84a39fac326cc1d2b6980933690d86c006dbfd649bbc01537e0000545f136dba),(4,0x285085965955,0x3601b6e70000696e65c819770cc36407f98d1cdbaa301e77980004d3f3adb6008e7ff51a99d40001eade4a733c882c007bc3b99204300b3f8001956a14e),(4,0x906885685585,0x36dbe36c0ab4cf523f0e60000d3bf110da230d913bbbce960fd1a3248400240cf78ac000646af96),(4,0x86966956926,0x6041fd1c21b62a50dd9830bcc1ba6da04c4c80003fbcfb26c12e5eb3d93097f978000323f16),(4,0x886686586286,0x1b0440a1b00646fd086d1301184c00089f4c444496d1c000947a8a26026dcbe9c9017b9c0a86043ef5a5a),(4,0x607507207007,0x2180813c0138eabdcdb000ebd7c5b0f9cc0078dd615d1c009d799b9a6e8db002ecaf17880012d7c000071fe890058af001dd467b2),(4,0x527227027707,0x28e38016f7ed16c67ae78001f70e566d801021ee5300b4e5bfe4c01951b0005673e448686805de073c5b621b036d8a5ca4c000196f42),(4,0x257057727627,0x6dbb762695f80049287c5233214d800b16741c5e812e74600a7db3da26d800090b7d936c0cfbfc0006fab98db6ae),(4,0x67757657557,0x37017909d012feda3629b506979103b14e60db142e8e00f6dc9fc26d5b800509f14db02ff4d37a8adde0000d1ff6e),(4,0x767667567267,0x36c633f8e4086f1e6c009b6f646024beb0000986e64980005e97a182fd321fba03f6b00160fd26db00175c1fe2),(4,0x677577277077,0x10aec3002463a4081ab20897f95d036c19b6c8827f0051bcc158009767c0003293c4c8d93e),(1,0x777,0xdb730241a7d8a)]),(3817600,[(4,0x960940920900,0xd80cf99be46c92d7bc0001b179a600a2f000409c431836e5b464436e9ed411bde98000b99c0b2002b9b0011eb9c3b0c2ca03dfa),(4,0x680480280080,0x142736c9984c2ba1b46850018604dc174220003a7f686377f4728834b5cc00010bb7cd3600158bf92),(4,0x942922902880,0x16678098f5f90579d0001937bc446de28493a9e248d801d0fc0002cdbc0db166db23600c0b77ea),(4,0x482282082962,0x101ccf26f5362d44ac00073eec4c7fcd8013534783c6de00991b9b26c0b29edba45005528bc68c36de12c031e498001d62f452),(4,0x924904882682,0x605917b768178d80104f810afbe00002147ab200d02f7a9b002e14f23605b154faaa005f3ed81b2188508175a),(4,0x284084964944,0x6db00002147c380dd5800755d8a03fd36b6b1b1bc891fa6c050c9c84bbe6cd4db0778170000b15c8b12cc6c3a6),(4,0x906884684484,0x1827bee000920e54dc62da000160fe49360001befcba01be815fca17979b43069ef3f4400415f3791400be0ec12),(4,0x86966946926,0x26004a5df4ed865b7ff33983f59ec00059d3dc4301acd5ff0cc1676e80000c3ef73689f86000080ff4e9b72e),(4,0x886686486286,0x50203ff3a6d805348f6891804566610203a1a660fd36c01855d1e6c0b7f5ec9cda31ef4b371ac1883237a1a),(4,0x607407207007,0x1b003a3fb62e40120770001336c3a6db6c81a6b800aef91200fc5f4040293160004325b029badfa060033b977ba),(4,0x427227027707,0x1b20365459ce985a7df6fe4c03373d0c90c3e4f3000579e0680025bfdcdb066db0080387a0c009a579862),(4,0x247047727627,0x26da9c921f6000ca750974c1df8b5ef846d924d2431c00727b81b6c015bdf744303a56002a8e520013360001fae26),(4,0x67747647447,0x305c9e6000432b9134f60224e6e130ca7fb353c4551a010337db1131ac86e980e35e00068472080c8818004d1ea6),(4,0x767667467267,0x779a837807ebd23894400acb000887a93002ae3800145f4ac42bf801f8a7bf4db13ade9d34ca746436),(4,0x677477277077,0x46000675f72b6c00049df4d41ae57191980deb635c9cad804b57993600f43ce561fa361fa),(1,0x777,0x1b0032f3455b60005417d2)]),(3753088,[(4,0x960940920900,0x2567000530f15b0017b37c10ebdc022bf88809a3ef508611c31ab9c80b3de3fc9040db5519ee01697a02),(4,0x680480280080,0xf22e6660002dfd01362cdb6db9e82a0798007609f02260afd2e000118f7b36f610005fc3edd01fe42e70128f800101f326a0dd2),(4,0x942922902880,0x1b1d91839c506c126cb8f3e034266ddb280023a7b6407b4fdc129422760eee4b9e7000e4a792),(4,0x482282082962,0x2e4cc180071cf82028f780012b9f17101577b00c21ecfe12bf500001acdf64a007b5f800154733643001e2fb6533eb6678000607711b02437e000421f12),(4,0x924904882682,0x312dc00136af0200cffc0007aedf6936c46dc2468bc00216f74db10f338009df1cae6c0c176e4761b1780093787aa),(4,0x284084964944,0x12002573a0db5044b47c8789180d1541f1743708a355a1314939901ebbbf0ac60c5260002c7f22e85e00adbe0000a81b18e),(4,0x906884684484,0x60077d7bd086c98e35804bd90db260e1137ee936080476df90a2398001c55fe9b2d8aabf7a841145d8e602fe),(4,0x86966946926,0xd89afc79998341e8000052878b388f90002e2bfa984094006000601b49711b6e6c0149177b2c5036c080c0aeae6c3a),(4,0x886686486286,0x6c00810f6e819268dbc443600182cf730560e90a6c969ab00049cec3436d80ebe6f3014db62830035167f2),(4,0x607407207007,0xb89600be7b96dd29b6026119f813b4a0d80000ea3c5840d88b37e0004c7c2a050ff003fe6f03601887712),(4,0x427227027707,0x400af57fc6a0936045f0f68b6c0009b9fd58a99a368680000443ec9b0c41d83d48b00000203f92),(4,0x247047727627,0x789a9ef4736c006397b64436895e8598530445643628436143564799204cdf32501fbce0008a38f836c0003d6f82),(4,0x67747647447,0x18340fa311418a4c0022ef25b0be94e74e4d88d20177599f8d2f9de0642e4d7c9806bffb56),(4,0x767667467267,0x2601e8c784db0c465ef62460fccf474a1b03960f9530320fb930cdae0071173230c00505bf7280027cdf8be),(4,0x677477277077,0x10b9ef8019f37311a02225ef22906d088b3b0e9f7bcc02f831ed5db65afb80007e55e8b6ed31b1d2e15cc08c0210fc000809f72),(1,0x777,0x46f9c0004d29ea9a0404f7a182)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(3851392,[(4,0x500400200000,0x236c0014b9789c104993ce9803be7b64c04a1f00d052ff56602fc3c0002f73f56dcc555a0f7030800713cf536e41180016b772),(4,0x420220020600,0x1004dedd0306c0003b0f34c36000c25bd86000d15ef24db6db0abb8097a56fdb26131e0e00021c740f5990c000099fcde),(4,0x240040620520,0x600722fbd0def80029effbb366e2e1b80270ec00005761e68c02eebe40c0000a7ff441bedb0411b17124db0297b61b16),(4,0x50640540440,0x6d414283cc0004f6680b6d812b1f811ddf98000216ff15cb9cb36da2c06cd7b1c07f8809058035cd43cd8156b476),(4,0x650550450250,0x72aed5900000d67f62016727425b6051cffff46a00233a67a2c389f200001fef62b60313ebd8b286c03bae0f826dea),(4,0x560460260060,0x130015f5f52a0179a66c33cc9133800dece86536e1d3606c143ee8c9a80084fdb26c015ccf66),(4,0x402202002660,0x3651233000cf2e437500092fe69be6f00642b9e140004ecf7e9817d3db61d64760e130db161d7600059bf1b20c20127cb79a12),(4,0x222022602502,0x1b6ecc36ddc436f4c1da78012d1cc8600055ce0fb54308cc97bee1cc81e61df309531f30b97ff678a),(4,0x42622522422,0x1b6ccd80a9c7f6a9a8626db0bbc6380001ab71221668df39b13be51d7aa30c2819980049636c61b0a767f00004e778a),(4,0x642542442242,0x6df8c007d1e74880e7579c321bc69b0496bd800047176220012f2e0001073ee903f6a7b836446),(4,0x552452252052,0xa0079de000d7b7cdd8073d90f8336008e2e5125dd00367e57c9301703cc34400e51f74c80854e1fa609043c2e),(4,0x462262062652,0x10db7861c13edb7ccdb1300531c000c57991b576008d8e4334301be4db00ecf7ff0d8001907a2),(4,0x204004662562,0x3600093a7d875be004323bf3483ee402710c23d880d9348fe39b6011af5fc09878333dd4d84a7e0003a03fa2c9d860000c7bda2),(4,0x24604504404,0x19cb802e357b11b600047fe4e6c006a7f8500054f87c9286000058dfa140c013f6809b00b01580003ede24ecc3b40ede),(4,0x624524424224,0x21b82002087b65308376acfe04300622a4782d80f65d3d9b84307a6db36),(4,0x544444244044,0xc0ec7fd91b6db07341803d9b53c9b04d8be8710004c06fe2804e2f9d6c033b7d9b8acff5a),(4,0x454254054644,0x4000d58f11c7e4303bfedc69b005c67c49b000127bf6426d320014cc1f45a80348f399902947e00c3824fa361c718e000173f0a),(4,0x264064654554,0x36d8000fb0fdad8000be1ec133002f47eb00162c93c13431a39c832480077d7bb64da91b000040ffb2),(4,0x5664564464,0x6264f00710e36d334c09a0ee54c02f0e0008bfa726d807ca3a83a2abf028f23000174be06a10df85b8000493b0adb6d8a),(4,0x605505405205,0x185f03e6fcc058fac00064c7ada227d74372000148df8884351a8766c628c258034f4100019c7fadb60000e40fd6),(4,0x525425225025,0x848cdf4143fb233445f7801ff761423d6a0db68e6db36325a0f0b6db1fbbd5d824db00d6b3a15cdb72e),(4,0x445245045625,0x46c12907b7a60655e00723be68402222c005627844180a9b6d93305fcf0007cdd9a03fcc59816fb319dce0007ebd8a),(4,0x255055645545,0x86c00012c791a06897f6001387124609145800149f42b10006d2ef45386c3965a3182d0bc003effd04fcdb1d95fae251e1b9fd8009a91d0e),(4,0x65655555455,0x1b6de388600376879b9b003592bcca030000c23d7c282b0e7b7299b08980040fb1298014ebc96c0002a67aa),(4,0x665565465265,0xdb0011677fa479361a390003637b190bd0c1d0c93686466c88ea3036cf001a6b3e0c807e02aca67f446039c722),(4,0x506406206006,0xa10ec305d0d48d8000c23fda6dc1b6db6ace0c81ab9f90075bc000e1330949b666256de0045f7d80a),(4,0x426226026606,0xce1bfc0000e21e0b007247f366d8193b5cc25a86c51148cc088c000c2fc5500ee83c0008065f26db0000425e8e),(4,0x246046626526,0x365dacdcd5e6180a267ec43646f9f306906d4a6c0012ddf99811459823d300d47c00019ffd987dee00addc86dc2),(4,0x56646546446,0x567e6c534c999bae8c00019d7e9b481c2e1a7cb95cc139bf70f60c027e69f4a7339ba02ef7a004fb61e0e),(4,0x656556456256,0x4c001f9cfead1a17eaef429280042c77ac1757000310bfd4db611b0571c873210c41d3e26be602d3021dd5e0004ad5cee),(4,0x566466266066,0xdb0b427b476db6cd374312d33b1d66c031678000b27952850c97c72bdb08f6c7374dccd1f6bc031ed8000b36f105c9980001c3bdb2),(1,0x666,0x180eb6b00034c4ef080481dd7f92)]),(3737216,[(4,0x960930920900,0xdc1ed45f719b60000ce3f0843476c18dfe006c52fca70a2ec780210339cb000624f9941c2d8010ff3630011d3da2),(4,0x680380280080,0xd80050ebdea81838f6c510db624091c763cc3600067e3c92a03771bea34000d8bf58a0c560fa79ba),(4,0x932922902880,0x36c04bf9ef45b0055ae000258eb663b1b8016070b6028bf0000409e2cd9108c7b066d1b166db936c13356b3016),(4,0x382282082962,0x40c33aaa1d46c00b8efd5f30579f6a6d8011a2f62a6db0016b7bc200c8f9800023d7531cf9cd8ac11b072fd2),(4,0x923903882682,0x14092b687bfcc00197ab615361603260003509daa30072ee4f54cc209e6cb80f3f5c00099fb30f6730b6952e34011ca3d92),(4,0x283083963933,0x6db6ddb20600d92cc19230001d179bb050652fc14ed6c6d06c3758600576f14d0756e9cc88d1b67e404f00006fda1a),(4,0x906883683383,0x6d9b1dedc000104fa09b70986dc7001546431300fa7c000be5f7660ce5a83a64300d038002cfe894c0763798d89d24b21aa),(4,0x86966936926,0x85dc0000603f96802cbf71330c0287fb78a36000d69f6900065dc0004d1f72c0d1be4c3f316600c8db56),(4,0x886686386286,0x4dd26d8250c8d324d8080366fccdbf4d8233d3c87aa1b000ec6fc2),(4,0x607307207007,0x3cc3f6c878280028c25e08a000ec4de0751900263f0004789e8f34d046e5a67dbb600285f4d260001b67e2),(4,0x327227027707,0x4c15f6f59f29017b3801fb381cde073ac391ca07856c470b36c007e3da130015dfbf56d80240bec980663f00036a37b2),(4,0x237037727627,0xd80bb700131f43636c86a6c00aee03eed02f81cd1373117e6673046c14fca07ea503d68d8000a85a732042e6c001463416),(4,0x67737637337,0x860012207c4432c8ffe8ae129ba1b0440006597d13012c770001262e3650000a243fe8a53b009407a289800856bda2),(4,0x767667367267,0x184d1f6c140002405f848b07e2e66800281be4cdb350dbb4db00624cff01018d1a3000049cfa2),(4,0x677377277077,0x340013a69e099d63fca98affdc001746c3184faf6cb601f77000308d1c9b01239389204ffe001eb70000378f858f563a8366),(1,0x777,0x80481cc4d90000c2a792)]),(3835520,[(4,0x500300200000,0x4cf980002b33ea542e860000e91f54c37b1b5d0f80436da25d2ad41a1181c4af000108395230014bfe8c3600023ff06),(4,0x320220020600,0xd8a0626c00f78f0000212f549a053d63000685b0a33539b054174aba9b0c02a54f629b008c217cc10011b5e86ce),(4,0x230030620520,0x1b0109117a820641fb5c0391302f3fabe028180dbbac0020e721b215cfc0a5530f35b680beeb9cc9b6d9307e3d80013f7a2),(4,0x50630530330,0x5cce6000451f82c03491e60c8879e6000234f1325a3e80001334f2736004be3f6ed3b84302a6d80021668e61fb9e2),(4,0x650550350250,0x1036c45adcc0051ce5f8880a57cdc8dbf7ec34fe4000054dff2980bd49cfab36857f7f94c37df80098fa01e),(4,0x560360260060,0xdb000796578330557be3fd36006123c9b4dbb660948bdbc36c002fd7ba20040bf00013372346042de77aa),(4,0x302202002660,0x5001d1378fd236e5e403ab29f91b60e36dc0010cfb60190002597f2b9405cf3474c00b478000c9bb8c7780d3b9a2),(4,0x222022602502,0x120010399fd986db2e2986cea4d8015f17e3b6c002878f8323004d1bf66d804358ff524017f4b8002fcaee51a87ae),(4,0x32622522322,0x23023e2bd06c2a726b8d3600203f21ebcc207c91b7c6d9b12bec00003ddf54d80bcf90da054712660ce),(4,0x632532332232,0x6c3c1cfa410005abf14c03ae1cc42dd0c2cd5407ec9881238001b253e0b3dd8e8d5186091ba),(4,0x552352252052,0x46e43ff6023868dd29b42d73e50332601b62fff49c8c00141c7c33600007a9f236c001985feee),(4,0x362262062652,0x6cdc83706db002148f7e8c5ba0001cbcf81b6f20001067b04c5702e5c004bdc246da336006d7f7cc40016cf82),(4,0x203003662562,0x260039b0fc26dba66db6405f969e34db6d93085ba4506ab6c034c73a0438fe000bcfdb2),(4,0x23603503303,0x35c0d8000833e08fefb003edbf34db4ecdb000848f379b241469d263f196000f777064d0e74439043063418001e7762),(4,0x623523323223,0x11b011cf23fcd408c92038b1f00051a7e8e03c65b4009b6005cbefcc036173a9b6a50684e655800f220f7a),(4,0x533333233033,0x23af21bb4074bd800003ecfcd26c000270fb11b6d910004367cd60abbdbc4c1096c362807fd7dd2),(4,0x353253053633,0x18013278002166809800ef98000665e2b6c0cac38003246e64db366db624102f6434427ef01293c000805ccd3002052a7da),(4,0x263063653553,0xd049717de880f8005aa60001525f29800abb30310e4d25db619230474b30001529a6ad80009e0fc530db05180117bdfa),(4,0x5663563363,0x27403f3c0cc016d82472bbd6cd80ca8f001001b7fa009665ed9246db8512680289b000308e74dbc5b00aa5e00042ed19a),(4,0x605505305205,0x2884f43851b076fdd19303f1cccd94fccd2536008dbedbb6c579f41a7649f53c100399653ff13d6),(4,0x525325225025,0x6c0032af6c8c1a033f408ec4db66d30000323f77a6dba4001ffbc91c97c00f3b000111732c2a54c003cee76),(4,0x335235035625,0x18600879e73609e6fef716cea0017f2affbd0335e1d49801609d6b660e5e60001ec7dc9b096166e06b6d82),(4,0x255055635535,0x50c86707015a5e7621d0c88b6149d0b6c061a360964899d00085137f4d8f8e20f6098154bf6d046dbf6),(4,0x65655555355,0x6a1b318001337800102b3d536a5ec279be000b31de2cc35c619bc6340003a44fb421b230db003aa9f6e),(4,0x665565365265,0x98083bce791b0019db80002167b336e188a5de43079cb7b55436013e57dea5003173000983e7ee21032427000ba8e604b6dba),(4,0x506306206006,0x1b6287cc761bd48db61a1a0f800016cf6b21811e443a14c043de60000bcfa8db008c7a9286e9e9ba),(4,0x326226026606,0xa1b0000a23d4436fd30da3ce960e3f60d36ca5a2077c060254b800ffbd029b061f4ae2590d33daba366),(4,0x236036626526,0x4a076faf0002bbed0800027e7ed1247ec1a2393d0ee600420f6c1236c8614be0968dd9ee88c0000fa7cd9b68b3922d836),(4,0x56636536336,0x6c0004603f26d823efedca9b06b95800124f4200a65d8266d816cf163c98032e72298a5a6f80004d6f9204c01e000597cfa6),(4,0x656556356256,0x22e3c00dbf4b4436dde6db010617a94ca274915c6c4003bfcf60da06d87b4c9cac46e10099c3d92),(4,0x566366266066,0x61c6b80c2a16800079bfc5141f2db6dde42ed5bdd28000b93d12483900000d0fe49180003cef66),(1,0x666,0x699bc3216e3e272830004f67d2)]),(3778176,[(4,0x960930920900,0x81d8ff80484ea7fd6c123c16988c3048eea39d43601196be69156407cf89abdd6c02df5c00096db91d07beb900000420f236df2),(4,0x680380280080,0x6190814fa11b6c00d4c5e6f26c1a95df63936001da30000560f379b000281feb01fe683c36db66),(4,0x932922902880,0x4001c1dbf6040d8000681f37890542eed1d85ccd0005d479ec946e442e27ae93687d1dbf951000c045f258c1d2),(4,0x382282082962,0x19843f800c9df306ad000185fc923601bf7ff9984163c0022c79096607896001a0e000099ba46000dfbdea42a2a340006fee7ca6000119e7a2),(4,0x923903882682,0xd2da836c4c00865cf9a6c0022b78982f09ec1fa4600002e5f14dca7a02e5e73956c04d171a),(4,0x283083963933,0xc37682f9300665cd1187e48d4d8412be360997d5ede3200264f0000fc66029b038a4d800049e6a00e),(4,0x906883683383,0x4db0860000887fd2f9d180008f5f2d1b83763960000cb750466c03b47b0360265af1fa44a3a3600ca3f7c081d2a9fb7ee),(4,0x86966936926,0x30e4fc0323f0f15608cfaaf12200a23f1e4a01719f0001c9ffa63f0bedb6c90d80010c2f54c2670c0039f6c224078e5800c9bec0a),(4,0x886686386286,0x3166fc8a1c7437288dbf51b61a5f43c2c2e37317b10ed522bf9da98f84447a09fa),(4,0x607307207007,0x9062e63623f00119ff4221b6074060d26c15f6610d89919ad8016cf746b312ea78006a5bb8251c86de2),(4,0x327227027707,0x84438fd1b04c83f9361d869b00738e04d862768e62749a00b3ae0000a36f924a9edb36),(4,0x237037727627,0x18018efcfdcbe55607000871a3aa1b60d1b006497f64e27d2580025af3626c5bfae7a940aaef3b6d8008d1c7ba),(4,0x67737637337,0x50c00964e00017e9ea46001357922dfd400000c77f4a1b6c524360abfd15350ddc700000fc78be),(4,0x767667367267,0x98000911fe4dba432270000acbdf91b000f7ef6cc46e60042ff649b1266d000018f7c20649edc2),(4,0x677377277077,0x300bc6ecfd26da26c0039f7b038f0a1e6ffe3060917de182b4b7000131f6a4014d77b32418001159e0e),(1,0x777,0x11803b10fe486c0032efb2)]),(3749504,[(4,0x960930920900,0x6d9f75a36a1000938f7cce1d029759ec4c5a792031624ed200d93ed15680013f3ec9348e19ff001397de65e6c27600568872a),(4,0x680380280080,0x1b00b88f8cdb7c9b6dc8c7c74f000326e8145597815a04ff46d5d1b6aed82123b5f940abba1bb6),(4,0x932922902880,0x6d801aec379b6da3980acfd0000875fc89801633ec5307374d884905c0423d68d19bb001d75ad29b68837e700007ade26),(4,0x382282082962,0x33c6436c8db7aec19078021ddaf4520d80e68de344cf728188971cc07ca37d9250c000114bf8d80245bdfb2),(4,0x923903882682,0xc1d57801e731e250110a68cd2e4f00f17800b0e07e0e2cffc0a470385365a7e4bb30fe60aa6d8d65bf000263b986a9815e27da1c8e3e81a2),(4,0x283083963933,0x10d809b24f98c044e8d1d2d800bef7d56db6c9819bfc00274dc2db40bc5ce0002a5f1adb6370e9751b00676fb46),(4,0x906883683383,0x21639800db5f6c4306000224f466d80001d2f89b60003a7f14cc01bfd87412da86e9a3446a46bd00c19f3b00071ff30d6),(4,0x86966936926,0xdb001e997a34dda9b786dbc728064ed0001b83fa6d80906c1e4cc03daf6c8d802b882f8be),(4,0x886686386286,0x4c0008222f57c10607edea4c0c68023600006bbc26c0f107d1ca6c6293d29e2f47fa005d31caf3827a1bc10100c3c8316),(4,0x607307207007,0x50c3c35800a63c86043fbcc0d10c176b38003b4bf612cc042478001523ffa33579b75bc18f59ca9b60009a5ffca0c81b715bc732),(4,0x327227027707,0xc00a4fc004bbfe86c005198f5540124f43230641e00e107bd66077d60011c38cda32d938f40000157be51640d009a658be64218a),(4,0x237037727627,0x8d08a1ea619cf8027ff8c8db0000b71f92152ba00017bbcd31d0e700019edeca80c857c00080fcd3600e13d82),(4,0x67737637337,0x1a03980002bb791af411a743130953c06b421fe4db6003ca7b42361ff730c4d8f1ddf904606d183fa02e),(4,0x767667367267,0x86c4d80083b7c26d8c8d17ce4c009b10f6298033ef7ccd864b5e8669027bbafbe36d82),(4,0x677377277077,0xe84e0093d5be66053573f4c1469f21b6890314de22b2320002c7f05016e5e007d259fb76df2),(1,0x777,0x2019dbcfb06db1053380fda)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(3847808,[(4,0x500300200000,0x8028df000379fb2d8002e5f7ccc07f4dd1a9801ec580009cecc3de9b00155f80003a2f009e1c80000f93c5364136b619828c7ec86c9e),(4,0x320220020600,0x1b60629f800188f22400044b7a29b6dcd8002a29f5473cf0031f07ba8d8a71bf0004deed8566d82d436000f5bec43301011fdaa),(4,0x230030620520,0x13666c6cb0fc89982a219af2bb007712fe26d80117dfb64d25ec577b8526e8db61846afa1c2),(4,0x50630530330,0x3b0f6d9876bf80009fff84c36dbd501f47400010e7f8a6c001bc782218006d96000043fe6891be0002a2fc8e522ab2182),(4,0x650550350250,0x286006eae23604ba731f1481583002d5d3db60119a27c111805eb49e4b6da3301847805275d3e96c0c6cc6beee),(4,0x560360260060,0x18226b08f43408e17f0000d91d82428009b73bf074360003e9f76760748b1a1a61b24b0004c7800010970336db53602aa07d82),(4,0x302202002660,0x13012d082f96f10fcbf000097b5066080fd800610fd98024b1f769b6d04c3c3f293e4dd03f3ea43d46d82),(4,0x222022602502,0x140607edb624067bc00a93d28c0000fb1bc4a0c00021a7abc8204760042b3988d097006e9e90c98a436c001e2f9a),(4,0x32622522322,0x2600999bdc3583c04ced9d09b600bd95e0212720007f4fb0646cc79b206ad3659155788d8f2334bd92),(4,0x632532332232,0x628182436d8b380e16ae0000acfb066db26800f93df9b00642a7f94803dafb68532e803c13afaa),(4,0x552352252052,0x1b8ae02e000e35c4245e418b3c196978003a13f32b036c0026ec793c8d8059889f81180076e2f866c016b47e56d8003757fa),(4,0x362262062652,0xf77d00088bcbc4c8000244de8920d800034a3c4800e838f68a6db6eb6c00903bf24c23c9c00265cdf15b0107482ff2),(4,0x203003662562,0x31592e00aa738881aa373240023f3f8db00014578b1004445c86da644311edff00009ffa536d82),(4,0x23603503303,0x480c110466c0834f7b0000cd7faa0f6bc5234b6dfcdb03b8fd3e1b60b8fec53c8d82deefd029b02d7bd3f69820c38002cceb6),(4,0x623523323223,0x306653c38b608ee6701e2bc4cd01eda0d11024bf8007bbed936016ebd6b89d05164344878d1bc72b9740031ebcf16),(4,0x533333233033,0xabb98003ac7ba7b6e56c1000002abf25b10c53040ccd803345f74d8134331f95b601c7f0a),(4,0x353253053633,0x6c047093e2985d71d8769b6da22187000e0005abd6b14e7e018855bec60267ea64600586ffe6064f1a346),(4,0x263063653553,0x1406e93a37c443b00e00dfdd26d80bdccf6660ea0c00851c000131e8291b6cd3009e76000253ec3a6c48345e736d801afbf8a),(4,0x5663563363,0x1180104fa20abdb9fa234140755ceb01357a83c5b400040cefe538680005f3ec8804eae63f956ed81607800479f62),(4,0x605505305205,0x281e6fddb09146e77118252f780009aee75376f4d838127ed088d861def1134a74182df60000260fd6545fedbe6),(4,0x525325225025,0x3eb6800ac1ec1306000fd3e09b6dbd3693605e7796000c46cbc0d800a17fb66f078c939060fb01606c306),(4,0x335235035625,0x16001441a7d9fb6c007163e6f14009471c00095dfb53f1a364e61b00468b99c401be003daae0543335ab21f91803c0f609e),(4,0x255055635535,0x631616dfa140b1802f0f4ba6d80a08f53e5f696ca009c0c00266e9880409ed1f300df7a5f0596f78e),(4,0x65655555355,0x1002c0f6e9169e4001646cf04200a3e180007ebd12db813012f61cf1000169fc2d8fc8b79910881d9f39b6c1e),(4,0x665565365265,0x1b6e5a660ebdc000aff6a029bd8479db80014d070b0329f021cf07a230c025fbd99b60000212fe7185ce800107bf2edb6dc2),(4,0x506306206006,0x6c0a733ff13a120a4bcd834db7eb68d870004f623a0000007fbe1b6c0d427034d800ea5f6cc1411e00155ec3a6),(4,0x326226026606,0x28bd000d1ef3e2a36edc4367aed3fb0064760f3744600c844bd1e81b60033f1e49b60025c600016afba11c2b992),(4,0x236036626526,0x2c1800216f6437f730005faf24826c6e72081b0c2e5e6cce800378ee00017f3c80803f1cf60d9b0c09d00002135faf30d8a),(4,0x56636536336,0x2603d825f84c1bcc2e782329e60e86f9d4edb75b00cc4af95b0231cb0000ff9e3536e6d800aa0e7f2),(4,0x656556356256,0xc010acc0004037e56dc03e9aba18cf780837460a3086e9d0eda48640753be002cfe72a46caec9cb99b6d94c784fd8c301fe),(4,0x566366266066,0xa2398214f0000302ff39b281eb4062f638db84db6cd66350ec461c9c002235be09005e7edb3e),(1,0x666,0x8c0244dd66c085de7ee)]),(3819136,[(4,0x400300200000,0x11d00844833096db002106c5b10d02e7ebda6180ba0f0004c17d53661a2460039c5ff34028af6e09b46),(4,0x320220020600,0x6c013c17fc36ddb36dbb501029c53f5095fc002e60bf65b650e47001790781c43600b478f14b8da386),(4,0x230030620420,0x61143d863158ff4324c00e71c06d8f0af9f626c03d816600a6d53600bc3bee8f83730000b93f66),(4,0x40630430330,0x602cd8f6040005b3ff260b3e1a4b6aafff324185e43000993f51b80d1b6ea418e7a6b74a6db0000aa0ffa),(4,0x640440340240,0x26c0173caf236c05581fb0640001241f6a24d50f79a281be16a0d9b6019204de2a05d4789d809b03460e),(4,0x460360260060,0xa008ab3dc6db649b40e2f4d825b6cd360059b78a86001181f54d88bb3dbb3721f84ba83a6),(4,0x302202002660,0x219011279885d308f6098159cfdb330fb72180004d1fed286c8419f6db678430001ad7e0805177ade),(4,0x222022602402,0x1b10000091bf16622711d3f2690007e1d7d523bec300076a0ff4d800153dfa60944f4374801b55a0a6db0000d8de4e),(4,0x32622422322,0xdb0004fafa1bd06ac32a6c33a5c6d856d8590d9388022ff40fc0800095ff04464567560001ce34336003277aa),(4,0x632432332232,0x984a33f88a1b095d879d36c01e53db35c865ee580062bcec4388016d9d0d860d800389f9331651390c121819cba1e2),(4,0x442342242042,0x436da17ee0577cdd2300a39c26c23a7721a26c00fa757b9a7ec60898be00074af52000033979a),(4,0x362262062642,0xa020e2f67b32c1e336c000c47fd982e7003333000040ad874d983c96602ed800747f6283fda000ae23e821b000012c79a),(4,0x203003662462,0x360125760f3476af0022971b4ec431486380037bd2130982b4688947d825b05caf3a0209ff9801101d1aa),(4,0x23603403303,0xe4073653000d171d26db6536dc56ce666dba0a56000b50f21b6db6ed902f62e000dcda7ac2bb700093b0fb1fe),(4,0x623423323223,0x6c19a7f000275e76062bb0009ebb86b21c5e800113fb94813ab7c00d538fec881f80600646e000067fc4dd008c827a149860085fed421b46),(4,0x433333233033,0x127700990ffd139bf6e532374d939bd81b8d9b342c33472037d1c003707b109b0005e7f1086000805e6e),(4,0x343243043633,0x2963d8786db0016e05fc841009335e00012c749b005000f0660761e78b6d800096afb64d800c1bc59036c00851981a),(4,0x263063643443,0x2308300d7d646c00110f7f598ff87c003577e821abbbc7470a6c80afd99e60694568c5e46000ff4ff993b7df000656eff2),(4,0x4663463363,0xf15341c001597c808007e1e0091a2bf1183000ede3f03fbe70d4418a5d800226e8e61f0dfa1da6c96197169250c1f2b0a73a),(4,0x604404304204,0x100000bb7e06008a19ec536c2edf39c2202412b506c9b6c0538ca9e278532cf80004d5985b9003a03d0a0f23b80041fe26),(4,0x424324224024,0x20065ebf6a9017bfa3e48c00fa7e0002c78fe2e61c80049d8fabcd8a3fcf7b924001741a6a46c0011d1f2f505ae),(4,0x334234034624,0x14005ac384d800ba83c9f3178db0d421b1536d9d56754ee046c00057e5e8c2000a758000b3f99d9011413e000131f3a),(4,0x244044634434,0x21b0000316fa2c098fcc9286dbbb601c4fdc26044560098f8082b4173c736c067858fe343232),(4,0x64644444344,0x14248da4b6093600063f78a3007dde86a21804124c0000dfbcd230185603e66dbb1177bc047b97984013eb0013ae9ae),(4,0x664464364264,0x981dea580009ebf4188f4b0017339ca1004459c0905301606a1c9b6e930323b60001457a16f93018b0e136a057c55800d8047614e),(4,0x406306206006,0x6008bdfb443e84e00195bd8840292f70004cf1d6b6de26e3d07b60001c7f4b430f0b2fb069b612d52c0005fde02012c3f0006b95a62),(4,0x326226026606,0x3726d8002bcf9a218048f67b182ccf60001c4ff4e6c094ded5fb18334d815d716d034500422700013ff32),(4,0x236036626426,0x283003782fe2da117fd13383a01fe10d81b01a46b0001214e64c5df180241ee87c90302770ee24c05873000213e6f040624361a3e),(4,0x46636436336,0x1b0895bc000e17f83cd800cd13f14800482f14483f001ed7d94c6c59cf2183a9746d14d3746d8006137e2),(4,0x646446346246,0x185d3ef13a002be7f933844bfd7b1b60014b1ed136324395d862e9801473ff52ce3a335b602cdec000a8bd826),(4,0x466366266066,0x12060002017cb6db4440a88d400003871e06db1e92c000df7a1303fa6826d884a6d8000805a721ad7c001117b1150660047ce862e),(1,0x666,0x136413813e0023e7ec50d800231f17e2)]),(3837960,[(4,0x960950910900,0x4cdbe41b026d8011557e6ce4ef63b63c480db04da25dec3a3232008f3b66027de00155ec434d92),(4,0x680580180080,0x1432485bcc08db674b0700d43c01fa9ec3246d002c35d835b569cb9000042ff178400a06e000655d8686d9900f4a),(4,0x951911901880,0xdb3633ec00166f983210e1423f7506d44000db9bf1360005cfe06c0595b4669b01f4f621e83abab00061276a),(4,0x581181081961,0x603fbd8020738e7ce28201070ce973064c78dc43f7a1d0b57e41b74d91a194ff71a81229cb9a1a),(4,0x915905881681,0xa5f9b83618e8780010968ed9d0c4e447e2241ba6c1858180019cfce6cae7a3e66219627ff7856c004ffedda),(4,0x185085965955,0x8c17071f32623a0118a9b00918251ce822b6a0db6d8231eb40011a8fb1836c5302cce166d8a),(4,0x906885685585,0x1b6a61c3390cd3104cbe00029bfc08171d7026d7ced6f993280af82a6eb4e07a470b893016a362de),(4,0x86966956916,0x1b6ebce2eee8648500005c9fe36d80022ecf94c298ec336417bce910dbe50db36),(4,0x886686586186,0x47204c55cecdd260059fcdd2400759fe45816bb999b001d0fc8db6d81bfa7f4260234f003847f615cf6800002f2fb2),(4,0x607507107007,0x8c01696bc88dba531851203008e9ba0023d732d0001b55fcc8124df5900b7ba3a6),(4,0x517117017707,0x6113f326c84cb8f61ab36c000e5af43c17811e8a5010a3e00066bfe1980130b3027100054afb151f1e001a0fe2),(4,0x157057717617,0x36009476214d126d8018613ee4c00018479adb0007be7d4460b07d3c6e3c5ee004d4e24d8a),(4,0x67757657557,0x460b8cf7ac283c5a18007def1a9881373d37a1adb10cf76fc6cd800f38f276c00109f926db0001737e84fbd192),(4,0x767667567167,0x6302cf4b68307605aba1a8300603a12f4a618002cf1f963f5ce844d3d1183e103422a605d2e),(4,0x677577177077,0xd98c1b7a9ae23e68da30babd8002b6ff4a3636b58f9838af1809c3000893301241b2),(1,0x777,0xdb936de2)]),(3850248,[(4,0x500400100000,0x300b9e7b5140a7ad7fbb4d8917b8ef5b6df36c09f6e781447304c1656c34582309800947d11e),(4,0x410110010600,0x8c17d1f2bedb6ecdb72fb134fc00010b7ca5000e8d7c1d044c401ad878960782f3046),(4,0x140040610510,0x9b136c90bf0e8d82d00008e1f67900adde6e6d8002377cb4cd3723decd80be1800315e96),(4,0x50640540440,0x36871256ee6604f56a0a9b0580bcfb0a6c02a4b8591981c5655c6576c80599fffd910db2185a5b0061890c0078bf336),(4,0x650550450150,0x506c0069c3d1b60040fb7e3e6d8000783f70bb72001ebd7ab20c34f800b6fd2b6dd30dd57e000696f37e816ffc1f9a),(4,0x560460160060,0xc0a58781301183f7fa6d9468ef60c2183b285a324a00207f686c004f67e29b0041bda6c0734177ba),(4,0x401101001660,0x6cb46698e82f46001c4f826a0786bf208db409e89f3166dd2c1b68c9b6846c01a58afb2),(4,0x111011601501,0x306c1f9a4f7d918480bcc29304485e62612b386033630011807b3672abe00073af6e9b726d866dce0006b4ec6),(4,0x41611511411,0xd8ddefee6094015198e84ce0058007cfd6b725d2f1b982a6f639c59fa96d8009e51f8980869e000181fc90061253df2),(4,0x641541441141,0x4c0cd1e8d4c107538002303c29b729818f857cd36c1ad5ad20f0ea49bb5236dbc1f6bc0217f5a),(4,0x551451151051,0x5002bbf7628103e60010b747a441660c9b7a980427c86c000e2ff0c595643c600f77d9a),(4,0x461161061651,0x6db51147e98dd5fa3d2138dd1ee76a286c19b7250002ede54db00edbd4191b6dc2),(4,0x104004661561,0x6db6e940065c5efd63a6b0068160001faf236c001105e08a0c000ae5ee07ebe4001b506f67236dc211a),(4,0x14604504404,0x6c015b362820606890389f7604c01bfb00020ce349b8311861801175f8dcdbd3436080361da),(4,0x614514414114,0x200eafc000369f04d81a01bfe9280160837b44e001b5d5f26900004443c96d863f9b00019c785a801427b11805a678008f3e06),(4,0x544444144044,0xdb9896342ef5b600b0f7fd8c1b64c655b005b8f615ac13900a6c78d98084370bcc0e5b9c0002fde46),(4,0x454154054644,0x36a021381fe1300593a326dc0aaf8008e11f16610198fce41939800a07c009203e098033ee9e40d47b9ca),(4,0x164064654554,0x6990fc004f7f126e13051bfb727b1a6633853278e00809f28c02d7b00214773308087000e9ba39b46cffa326),(4,0x5664564464,0x41ab07034d5236dcdb2f6c7ee748d80469ec56db6e136db6a6cb019300038be60ee),(4,0x605505405105,0x46228bdbc46f0e99fec4a6dba6118f7d8b308c898002ca74981d39fb17a80abcce82009b2732),(4,0x515415115015,0xa001dd2e00034074ac3619e985ec63404e1edbb54c1c0453f85e30d7ec0059ff60a8000c83f1d886c8a00259bd82),(4,0x445145045615,0x6db14c015df72bc8db9086046cb598024237138fdb08027ccc192167313133f72a),(4,0x155055645545,0x6c02b32fdb16c3badc49b012fe5a01b77c1b954dd3606b1bb1309660c0300c5f836c007593792),(4,0x65655555455,0x301c6bc000f4fcea62d8cbec4ad06dc1b6c924004fe3d8236db64986d918996b9cd800e87fdb3e),(4,0x665565465165,0x50db35b6dabcc0350f95f9d26c00e43be8d3af40012ea5ecf36db211bd6),(4,0x506406106006,0x24bcc7353029c3a394db001e87d832c000db3dea6dbc91d0d8103040743df2616c7f20d8d9faebef4a),(4,0x416116016606,0x1e17dbb0c180026a7e26c946005573dd0c18002c8f9909180fe9c4a661b0360033eff36),(4,0x146046616516,0x3006449e261f90c0d90a9f079b6dea800149f9a6db46db7cc98232d56986db002c13db2),(4,0x56646546446,0x20061fb4969b44d80278700014271934c82caf00798c00099ba0b506c64c9c2c2000179f89b497c399a),(4,0x656556456156,0x10d80509ef4c139fc2f1ba7a009ab30005fdba18db6cd0ea3306ca30004617d9306fda809436d82),(4,0x566466166066,0x81539e230d8767fcf62502cc4e6a4db6dd40b61c00b34e2c1fe22677819b654a55ff6adb057b6d1c2),(1,0x666,0x6d80118f606040daa)]),(3834376,[(4,0x960950910900,0x26f746c88db01e8a96a028436e6609360c0bcd42002d3fe0448df40325289f050d804349f8a),(4,0x680580180080,0x182f77800260f7aedb001bd1fa6643683cfd669b29803357bc80a730f66cc068869ec83dc0212e76),(4,0x951911901880,0x4db686c0939cf7a869d8042dcc48009c9fd894da1eaaf412801eb300033ef3a4686e65fe000155f1ac0f7073a),(4,0x581181081961,0x34e8abeed3005e13df3b6d8007d8df64c000445e4cd8032cf80003f1cc2306140d81b6000a5d7aa),(4,0x915905881681,0xb074b6db000735f952046e9db60008cf3cd363032ba79362e1493c005dbfe360ce774d876),(4,0x185085965955,0x61800e973d19800aed800037bfd501fe46e161529a3c4db37b64930007be7d446276f5773a),(4,0x906885685585,0x30a82e86023a021227800bdb38d3601ffc3fb95b004d2bfcd9600009fbc8c35bddcc530c860cdb16),(4,0x86966956916,0x36dd1b07b6ee544005d62bf26c49a69d6fcdb1b3061f6936f140841d0980a17dba),(4,0x886686586186,0x1180a4bebc96c75c43cacc3055e000fcf3d08db38839d1bf5b02af6b03f73a00002057d9206d22),(4,0x607507107007,0x8ea300fa4e1710cd0ba300b33a1e11b01d071c698023ebd8981896cc3936d80f24c00187f21ab2e31f72),(4,0x517117017707,0x8049356bf140c1be4c2073db45b601741de9b0032315f0511736c8c181831ed1f2),(4,0x157057717617,0x630605d5a4000efffb54d80203f913ca1aeb8001625cc882584bdb1366761e001a9f8d3098cda0000f21de810413b2c56c12),(4,0x67757657557,0x141d3060a6017df4a4d5a36623fe609fad3fc91001693d2200df265f2c816f98004589f146d1d1ba),(4,0x767667567167,0x11b211801667fdd36e0b6695d0a3009fbdb336ed60c9b5800792ba3a4000641e8a50ee9fb000c19f12),(4,0x677577177077,0x4883200129b0002cfe4646ed9b8435ab50c4c0612d8000b9ba0a6940daf7acdb60d00a23885f2e43f6),(1,0x777,0xa13a1b712f781960bdb66)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(3719688,[(4,0x960940910900,0xc30b7537a53399640000adafb568a256008b56e8868043ddc0019e9e24c0173cef4407e78003593c1583286aaebced00a68ba5e),(4,0x680480180080,0x6db11faa2f8cdb60005ade0e60c6598003357a0619bcd86944f6868897683daa6291b6dda),(4,0x941911901880,0xd8cd52f9c1f6ec026d80220bdd1004ad7b24db0061a6be8236ed436d9b04e4f02),(4,0x481181081961,0x72035240f9c8c000917e92004c0bd90d523005b960001ad3600a01fe6048a3fb35b729b9301d47376),(4,0x914904881681,0xdb6c058e17630800c7b000234e4446e4342d18a500074d7818517cc988c00b96aff6053f6f000113ffa),(4,0x184084964944,0x36017077b4284c4844bf43220001085e6b0a037a9b00013af924600d970fb8420886d3359e866e),(4,0x906884684484,0x6d126a6c866d43044f303dd285806d530772039e7c005306fc4362e011b4ffee603c6978001147f8e49dcc007f31feb135afa0dea),(4,0x86966946916,0xc596f4664da26324f740542e6d534002309fc30443e009e3f3f936deb0b760d8a),(4,0x886686486186,0x47adb0000014a789900d1e3b434db6aedb002d5e850616df3318629b6c96db16),(4,0x607407107007,0x176e43943bd7cd923019a98005def2ad813dcc00101f421e0ba3a086d9246c0036aff0460131fbc6),(4,0x417117017707,0xd801e0cfc49800d3b0001757aa4600163f89b6ac906c001205f40fc736d9360d6a5c22615e0024ef16),(4,0x147047717617,0x11bb4b99807cd80033fe4430010af57cd626d16001527b92008bdf52d12ac53cc1184304d92),(4,0x67747647447,0x26f1436cd1c1b46db005dd70000cf3a523f785a6007667d3363076795b21ec42),(4,0x767667467167,0x214bd856f30e079000509f68941800266f76d8002af7da9b4f5c865f54f800146ec4a219fa49c002197d0c808f1955f4e),(4,0x677477177077,0x88dc8400adff0001ab6c53183056f30136e04c16bc82b9b6eca61e012074314d0372b6c0039d278a),(1,0x777,0x347e436f4d800110be4e)]),(3817992,[(4,0x960940910900,0x65d3dcc0c022f7000092fe89b60001ae791b6c12410099a7b77a60263f9fa6db96),(4,0x680480180080,0xc50559d81f126080fc004cddecdb141d9b762d8072ee74306db7cb230662093300058fd0623b802ca650306),(4,0x941911901880,0x293f804e2f4ac3007c19a5311d3c8653ca2780db6d5981306e000ba5f19b00374fe29b6d8001067ec5036007e77da),(4,0x481181081961,0x4db430fe05800b08dcecdb736d8246db0000d0bfd5818035a57e97b6c1ab4d701b303ceec1a),(4,0x914904881681,0x43009311ed0c30041cf9dcb06000573f3341fba18003b0f5bc61b25a000833ad300ddb80217f10a0d80f3de740a),(4,0x184084964944,0xd9606d59c069eb7306780ff4828689836dfa6097b61b94dda9b7a4620f9eec0a),(4,0x906884684484,0x1b6cb2a98794c1bfc6c4adb00607c6edb2458cec011b748c0004faf7043fec0091f78a),(4,0x86966946916,0x9a345669031500a739e768639390fd29b1f07e0025f51e0c03d9fee0ae704f8ab6806d9a),(4,0x886686486186,0x140004d1f68500aeb9e000fcd7f130320e530351e6ac7b068d936f93687cfdbb9991b6ae),(4,0x607407107007,0x185c9ec19006ada5f550fe33005c33c2b600103f92511180204e6021b772e97c012eef32c03f0f0011eef7ae),(4,0x417117017707,0x511a000b67df31003af7de391df0818196d9cfd36005399fcc40285599f2157da8368cc466ed844db0cc92bda1a),(4,0x147047717617,0x506c03eede966cb8f2add4cdb6140d5fce6c0055efd4db000c5bf0c80857b800378e074d900972070bd8366beda2),(4,0x67747647447,0x26e6dbf4d8002507f66c13e98e7db9b6050a3e818b613e87890820270a7f18400443c8356),(4,0x767667467167,0x506c56dda6ddac0310bd9b50c2653cdb05dba0003333f93601c9d36061fdb006e7702),(4,0x677477177077,0x100b1da600f7fed8a203f6fd8126000d293c938360d0c7f6987275d8166db622008267c0001a0ff2),(1,0x777,0x10000927de2d11ab6ab406)]),(3769864,[(4,0x960930910900,0x283000227fe2b64ff5838d211e1bb0f4c14db38001499d4f9d0444bf0016427a821804961fc1cdb6ddb60061f800101e60ae),(4,0x680380180080,0xc01ff3ef099b9800c23edf9820df006e3d3f93000d17fb7200659ff416668dcb363078f50fe0045dc792),(4,0x931911901880,0x419c7bcd802187bcd108d41788f5aa01d7190d9a0b038c0da1b6d826db6848a70051947be6),(4,0x381181081961,0x4061e21f454004818e824dad34f780000dbfe8281bd501fe2004e299fb7400843d0d908be018679849b07d63a3a),(4,0x913903881681,0xa99d0daad81731bce84000481f240da09d09b6db450006457b14c1194f0004e7f136a016934f90f6),(4,0x183083963933,0x300ae8e00028e732ca0d9233002bcd3a4ad809057ffe6a1b6206b3df22d40ab768360d10d8013f74fe778eac8e6fde),(4,0x906883683383,0x43082c1e788ca00be6fd3004a390fc21bb6599c063be76230010907d9a6c1afd8f30c3a1001760035bb712),(4,0x86966936916,0x6db4242886d8017e31e4c406c001867e2a86005effa0c36a760d7a0b50db62607662b8de),(4,0x886686386186,0x6c27201bc0407163c09b78d018009221cab6f043121d3da808a2ed2362afed2e44c0fc0b6252306),(4,0x607307107007,0xdb6c009d92f6286da330219ab3085b81efc1ba118074bd83836db448c000f17dd06803800b3ff52),(4,0x317117017707,0x20018103e222409186db14001b30df0b6013d7b0d9c857db6252f1b2180868aff88c0585e6f56),(4,0x137037717617,0x2f9720006c5f16d402ab8f8000bab9114002a53bd06f9cc000163bf379b0bd1d79b88c136c003985790c1a),(4,0x67737637337,0x78bc05306c000533e21808a473a5800fefadecd06dc220180cb8000449dcb6d9a982364cefc51b64e),(4,0x767667367167,0x4d80017d3c16c09b2b91362ff1d40001180fd1b6c926db17b600253faa60421ea026011d3b036),(4,0x677377177077,0x1805707b16410c9b0013499842208601f87326dbc6506dbc5b60002073c9e82717c004b25e8a86cc9aec6c6036),(1,0x777,0x6c00164fc1b03865800411ef6)]),(3839496,[(4,0x500300100000,0xdb7a23f9d0001330bfd980575fb02caa0c86cd480843e0001ed7e2db6004e2fc190fae0007637c95000f3180030be46),(4,0x310110010600,0x61bc4c02d3be6c91b003a3b7a918008f5ef13644d5ce714cfa192500786b456db96),(4,0x130030610510,0x506cc01d7f1f0e4830002303e4d971b4b0001a8f53900188f0986001ebbfc940001b65e26daa),(4,0x50630530330,0x4d9986f91f2b013073998a4400ec47698366f0101e8bcda6c0002bbf06db64e),(4,0x650550350150,0x6db4307033ec536c5504678bd983a6db83010bec0010799832603c9f0009ffc202040054c2ed6),(4,0x560360160060,0x4c4e860009b37f1cf9f8023fbf9a6dc9b0c853d89360a972dd6863879ab30a313001968e3301488e26),(4,0x301101001660,0x18019b5b146db6460000a23e850000ee07ba50db7e820300024bfbb3a1a3217bd46c0547f0a),(4,0x111011601501,0x360021a7d1b6001ae1fd4d80050efe627bfa303d6d6e066d8000a73fc2306d4a8e979b008686000374e826db26),(4,0x31611511311,0x6c05eb8ea6c0629f23859590c49b44db7a2c37e000641f62c4232433c0040f7c8c0f2980124f12),(4,0x631531331131,0x13090885f62edb618bb5bec6247361fc4e3b1018304795e0004f7e149d3736560730001e87cd301c4cf0000d73dcd9205b80131fe06),(4,0x551351151051,0x100d363bf426018e73fa4dc199becc1a2c0341bde9801d9874345001be989e69821836243061a801bb4c6),(4,0x361161061651,0x50da98738e669b6c008095e8d1b6e5194e049dc0009ecf236073211ea623000207f1300c365cee),(4,0x103003661561,0xe8d720042a9af93601132bf542930c00402d895b604b5df619b3613d83a302802dea660c93000350f762e4ec0008cd7aa),(4,0x13603503303,0x81b56e6e9a4aa1d60040dfd49501b60fd5826c6043a710d8010effccd49a5a0b240042fade84115803adf326),(4,0x613513313113,0x1b6c464e07029ca6158be00110f6b6c00249f669801970ff29b600edbc000a93b1688d546011c3fb06),(4,0x533333133033,0x2209eb61ce6db0000ba3d9202b7b61e46d9e6fddd0982c6e6000bf3f58a0cc498a643d4db031e33dbb8c1d18c003303609e),(4,0x353153053633,0x6c00e13da36c00338fdf210dc18243fdb8610c00103fd360142b97ca6db7289efc0027ebf8be),(4,0x163063653553,0x6041bef08c1b6397bd536dd60655e001a8fca6c87873e27b0dbf4db000311f7586c19311bf66e),(4,0x5663563363,0x861e8ff30a658031b6d18b362b7327d04e980029bfb2620001d1affac169dc003c5ed4804102bbf0c1b7e40003a0df76),(4,0x605505305105,0x60dd277a46000471fe5305938022aec36c0b74ff232000d3de8a6f193606002849982a),(4,0x515315115015,0x266e06a1dc00447ed04905c0046d7c19b68ba6ee6f5ac353c7f002a47e666d804e993c5db7643933074db64a47700193762),(4,0x335135035615,0x81c3bd92d1d3f6d093602765df86e69219ba314d800a1fbf221b65fcc001619c832a18405da23600530c0003fde4e),(4,0x155055635535,0xd819646dfe20002fc3f1360059b7da9b60222f6282c0f6002699f110db6ca6c001026fb364041a97f02),(4,0x65655555355,0x1525cd91805f4ee69b66285f218a236de18027bf6ba6d4c01607c00043fe2e),(4,0x665565365165,0x8c00169fb1760a1adce93604b00a7301836003513c5360469dcc930efbdf9821bffd80ff30d841400285e8c6),(4,0x506306106006,0x407203618c5b139540a5fc008efbc9317d657ee6db6c2c9ee4c237700068fff198f6),(4,0x316116016606,0x4018b9e0100c02abf24db84c115a3e793231d0038ff62163ec36c88b4c03923a22),(4,0x136036616516,0x16afb000263f9140a523c00ce47c088c0042d7f910059b68088002e37ed1d2000285ff54c000c47d4db001f6f2a),(4,0x56636536336,0x362a1bfc000545d10c122f200042e27f999079e00540ef41036db14c5af6cc1ca8d819ce174b9800822ef344a1e26),(4,0x656556356156,0xc793736c89807cbef9272866f7341d1bd0ed343da21ca83c2b6c526c069bb7a2a60981a3e),(4,0x566366166066,0x11168e4c2abf85c2aee7c50066cf852d7736061f9575246dbd6d80c9ebd87a),(1,0x666,0x82bdac0070bd81304e1f45a)]),(3782152,[(4,0x960930910900,0x6c06abbf88d08a6c3cc09e13560212cc1b144f2d90f5e63fe9e001426a06400afe77a5004ffcc95000181f83e),(4,0x680380180080,0x6d8000eb8fa5a0002a7fba24839800916af536c001137f1cdb4a5c5c0021abe672c4b40085a77cb9b0007a6f72011db73066),(4,0x931911901880,0x6db033d91da6db6ed36c000308f1736d8b30adef72801451cff640027affa2410efd75a),(4,0x381181081961,0x27ed00490c7f1402c19afe26d809e07e813098cc009adcf8c07f9b6da29eeb0046ec0006798c009812f7f2182a07b6dda),(4,0x913903881681,0xd801890f1300f2bbdb2603ecf0004e3e6263f3542140d1cce7c268c2e667130200014ebf92800203ffa2),(4,0x183083963933,0xd901abc007217b1050dfb140602d828ede000e2df439b00061bfdc600020e3e291b00329fee605c9ec62),(4,0x906883683383,0x6c00400579b0cc7d169356103f44398578f006a9cfe9b6dd9b6031ff7ceccc52),(4,0x86966936916,0x36dd30ae8fe00011c3c9980eab0019e70b6c0050e3eac41e2b6c728502d2fa736e9b6c32880ed8458eba36c277a0ad826),(4,0x886686386186,0x5416014470000b3fd8aa051763d0091b6151c4cec4282b88e0047bba11d364980017d3d150c04d0f41b6db2),(4,0x607307107007,0x36c000511e09b00023ff609b60017e1ed103e9d1c23b139b6dc36430eb9df5c69902b1646610202bb4722),(4,0x317117017707,0x40dd361be2dd8459759e103646dbc7e68009253f89009f4bd8848020de01a7f804dc47b06),(4,0x137037717617,0x9b66d850a0d19a606c0b6014818011ffb9724783b9d19b98155d7c0886c12b39de1200543a792),(4,0x67737637337,0x4db141b609b043b8c0015f3e336dd3843269894e833645b12d86c1b3c80dd7c399c5e17dd2),(4,0x767667367167,0xf6989747014022739837501536d09d815bff8dcdb6d4db6ed98101ec35486db06),(4,0x677377177077,0x105588ec69b6e536000ff7ca8d80014578a891a3c010eef906379f9d3c4c844f36adb0000ff7fa),(1,0x777,0xdb0001443f5f90847006b399872)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(3851784,[]),(3833928,[(4,0x960950910900,0xe9590e031ee834d90026239a0298f9f2e5804c8b8a1c00455d04d1831546a0e9b60a000aaf5066),(4,0x680580180080,0xc035ce8b5002e97940888c12a89bb02d066901001fd81b6010f8720af4cecedcfa00c36c01ec7a22),(4,0x951911901880,0x28374b06a1e004055f254305c878002016a0c40bb7cc920201b80018bf41100e13da24002ad78886dd2),(4,0x581181081961,0x98337074798455a0001863d9118f3782394c3058b4731bd1c0136db10f0cffc00515a0105012),(4,0x915905881681,0x6003573d9305736102243f180249d813157a74c66c0095ffd5436d99ac10db6ce),(4,0x185085965955,0x5c9eb019b6c92800167fa2d3148e0e0177bac0e783d61f90e44000e27d5d88af58005267472),(4,0x906885685585,0x11b6c56c990de000557b4069b15b66b12543000c9b4b322a811381b1683623800d13b1ce),(4,0x86966956916,0x11b005c57f82841813868d5f36e992bf8008cbec908dbac3ee1ee5330c93600daba1a),(4,0x886686586186,0x15b5a00618efcc429f46681001b6eb9d0e929701743536c01b7aad8e4abfda0920004457ea),(4,0x607507107007,0x480120ba20d4515c80a10c00142fb1912f74304c1accd11b650666c0021b3e0f60362f64e),(4,0x517117017707,0x40068fca0a76d82a35b0830f800192bd51dcf3000ebef50e1dcdfa6c8049104698c80020ede2e),(4,0x157057717617,0x36c0008c3e86db246d4d83ff6680c9bc08a5a37ec8036dbec3dd00fb6f466),(4,0x67757657557,0x2ceb9b3b6c008ab3e6f204289ed9a198e26e000751a23191773a73649c004d3e000989d046db6d92),(4,0x767667567167,0x1b1161bb016db16ca1fd411301187a048c3da7c002c0e101333895f801b893e90a366581e9b72d364e),(4,0x677577177077,0x2a67001f3e9e64bb16929242568c3b7d1136521330007dad056c006bba1b9808d8f3030430b729f40a),(1,0x777,0x8fc328348c01108f8a)]),(3719240,[(4,0x960940910900,0x13002027ec600c7de86a86c080c3ca0436dfb9b74236a8206c15104ba29b4c1ae),(4,0x680480180080,0xa1b9205f805fd6a08a1397f0019a0d60f6db002acfde22ccd304001999e8cc0c0b9402b6192a3643a1de),(4,0x941911901880,0x50120cd2cdb60058faf14c1a178402d832eda8344d05c43db62c806ae6001697a029b6cb602743ef26),(4,0x481181081961,0x9ccb59319a12989d6eba43c4cb7b6c590005821fb2601a1ae842f86c304db6000324f65b0001c9faa),(4,0x914904881681,0x6c03077000231d3db6fd83ac736dd71240d790f66c0155fa09300652079264e6240e80023d9792),(4,0x184084964944,0x360591bee4430001b4fb223c30306488c5130b8002bfde68436d5b62234ed02a),(4,0x906884684484,0x36e8d821283b90279305b607b61ed8a6680474f3d4156c0cec9a5b93f7e88580790bd92),(4,0x86966946916,0x46185c7d210d506a0288d2c0530ca0230329f800b87e849853c700278e9ae217700c2fa4a6068db900499bc830001747aa),(4,0x886686486186,0x3cd7ca06a3062835286c2e075a822c3002bb7da4140f16dba7900a93fb1780389f462),(4,0x607407107007,0x46d993763b2dc836e506000eb1fb48c02043deb21fd00577ad052684d92),(4,0x417117017707,0x4c000813cc306f540833c0021e9ee5060378e4219826b7b6c9b6000cdaf94d8028cf7c0d8029efb26),(4,0x147047717617,0x2836c002653f0b60af4f840891b60895fa8000266faa9b231c29f4446136a0c9b000c1bdf2),(4,0x67747647447,0x1b0013f9e6c65db61d140c20015a80d41cb5b46094ae744b26de3b60eb5bed5cc0a85d306dee0032fa7fa),(4,0x767667467167,0x5003a3180016668a3f78c011b7a3136c0152ba87840a085854f7800b5ef436dc21f5bdb6d83b84d4f5b40ae),(4,0x677477177077,0x6c5e199ac04a628783d1b13609c91c025dec029b849b68a8000306f36),(1,0x777,0x218013d9e08599fc0055ff92)]),(3817544,[(4,0x960940910900,0x22c7e866b6c00041bf4cd81dbf3ed180503fdc2630919408e8009053eccdb7ad0d9a),(4,0x680480180080,0x619de744952f0214f3949b53639e1f6c2269e180260e60e7a6c011033e4f3915f000d8da5a),(4,0x941911901880,0x6003277b46404821c000b3344791b60186040f5fd40136db7230f511b604600025ef66),(4,0x481181081961,0x324a2d1810a5cdb270e748dd84194953d00f241bf5b017c13a0910d80ceebe900d40ce65a62),(4,0x914904881681,0x3e7d8766400f996001f3e8e9b00d53d09447075dc862200010bbc09b94600dfb0810c19c7dfa),(4,0x184084964944,0x1a0001357ea5078a6db2315b9ea0e91b62db66b6c78948e82118a),(4,0x906884684484,0x6121fedbf6418076df6498231d19b40740be80ca045fff0003e8fd8761e86178aba22a1b6088127d3e98e),(4,0x86966946916,0x10005fdf44c0117ab4b4e8784841e9cdb0863b3e8e98002e8f6e400281e874436184bef4453415105a62),(4,0x886686486186,0x4600203f648094bb90866d07a483000560d0547419026c3464d808e9e8821b693df7b0c136c0077d7a1b6d9a),(4,0x607407107007,0xa1b7261df43082bead421f200865ea1e4036df324db03b987a00db6fd4c0773f50448d8a),(4,0x417117017707,0xa1055955d0ce21b6ad01347da180974fd19301a371ef9b6d8a6d800510f46c1752e4192),(4,0x147047717617,0x200294f726581d4083083be01cfb682d9b621f625b40cb6000a6fee9b5804196886db7ee),(4,0x67747647447,0xdb7eb00351344646d025373328083b9d0004a97c530dcdb0d92c03d37210a8004a6c00098f62473790d1e),(4,0x767667467167,0x160d93c8d839191a215350054180252fdb6711802992f80c182fdba5391850521ba29605a13c822),(4,0x677477177077,0x32e3ac1005cd2a4ce804809ee7381fee00949a4a2360fdb46c536ed30030bd8e6),(1,0x777,0x84116cfb0006c3f96)]),(3835464,[(4,0x500300100000,0x39186c7a156c0139bca0d730264bed08042bf5084c0c832c0544366ce28adb800c59e9c6db6dbf6),(4,0x310110010600,0x144ceb42dd10e0c91a5a030fb6f200906e511340122b9090402573d0e9c9a32af3c013ef0c0e6),(4,0x130030610510,0xc1574394dbe73022c78001067bac2b708119b0d6d9d00ec16a75d0a93651896d148c812b1c1d0ee),(4,0x50630530330,0x4c047fe0008e1fe6c84a065ba314206008d0c20b4c193ad811021b64c0246f28048c0a07daa),(4,0x650550350150,0x2802ef2bd99b6d9236e56db269400d5b80014cfd58e91d10d9c8263a32),(4,0x560360160060,0x368402a43434e45501d2510183a1a71b198b328313ce2a4c007ddf44536acc38d7434360fc6dc822),(4,0x301101001660,0x36d926580588fcc6f47a1e3500ae7ed1c3267dc221b0584f1e),(4,0x111011601501,0x6c0534350f309a3c802652786a12b010f3b16cd0039f300118e8adb6f111b4490b6),(4,0x31611511311,0x6c00187fd0dfde929a0de076ce8a8ae36d04936aa0172fb128001157d2),(4,0x631531331131,0x350d8000afcf8b6db7a94363098f5a1b07e1a36421ba0048477b6c08013f5046),(4,0x551351151051,0x4d5e8cccc1261536f646c02a23414c2fcce1049b239646c6d427a09b0588c00963436),(4,0x361161061651,0x83fcdb21bff487a000f6bc5b085dedea40240369630e936c00a5a7e9436d8a),(4,0x103003661561,0x602ccbecd9b3482e0ae8c050300c30026e7d856214e4374db05aa42ec236272300593a72),(4,0x13603503303,0x9b510001353dd360047ef99b05c7ded19c581e0130696d9091193e10045c3496),(4,0x613513313113,0x3026adef0c00cff90f66c03a861e8f3040298638affd05a184707f000ef9a521bfbb06dc8c033af462),(4,0x533333133033,0x13e4d943136c0794fd91b6dc26c83c2477324c2fd6bde2a001066c3a),(4,0x353153053633,0xc9b8002caf445b7d896332b801feda01587aee18089b6d85062a703d70b7905830327e),(4,0x163063653553,0x18a19ed04b283730026f749726da8862507e7488081f5000078de84e536c1cb5479b2),(4,0x5663563363,0x4c03242e8636cd3504b6d4c2f53465362a1b6e9a19534d4dca),(4,0x605505305105,0x181b660035de8c486c00366fe9236c9b00de8f6d1127732300de3dda4dd9a6dc2),(4,0x515315115015,0x241a2e881a2000c07e4c200b40bc879b000636f4660dc98408b0f9bdba523ad104300fc6c72),(4,0x335135035615,0x481e9a66c1936c79072981f1ff2804c6d9ba1108c79e9b000887c91ed7815c2e8e21b62e),(4,0x155055635535,0x989c107d1079bb00a60ea06cc1e5370348001a878a1d99803c96580081855720e98a44cd8c7600aef5016),(4,0x65655555355,0x9b628afc7464c28071195089c000caba29d800aa0d8162836c2451afa1b314b8015de6810e614a688a0d98ba80a),(4,0x665565365165,0x231f232d60b6d9b9dce53201b6d14c000c57d4db0f3318d0123600481940420136dedca),(4,0x506306106006,0xd91da809751ecd110c0019efb0366c204daa052023a34748f3c0407ac02b00253746a),(4,0x316116016606,0x6006917ed60c327b006980b3fdf9b00801f68a1840b98048c12d98d213c258a3a803306e41958f0e876),(4,0x136036616516,0x1301dc5d06a000e5bfa4dbd140991b53009c0d15236c56df2),(4,0x56636536336,0x500767fbd584b707b57296f46c13b0d1b0620a798039390682c201f85c01287444436d96d8a),(4,0x656556356156,0x9c3980099fc900e6bd0082800d979f6210c0857d41136c9f0e7403087ee0040e6507a981d22be8e60f24e7ae),(4,0x566366166066,0x2606db7a8f47c0213d344acec18b36db7c920e9b6c545016),(1,0x666,0x6d80545fe412506d8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(3847752,[(4,0x500300100000,0x500ec3db836dab10153d8006a3a32c017e97e8c8c075505fee51bec23ff9a52600c1b4b451a3a00016ffe2),(4,0x310110010600,0xde32a272835300f603424da1dbd9a326d8b08706cccf16000ef9a4b360717ee405a3098b1a12),(4,0x130030610510,0x320e7900015b4fc2805c070027ff4164601946af076c012d51f8c814b0fa81842cd1da6e824197800284e82a21a),(4,0x50630530330,0x18113acc1fb65e5be70c081b7a66023d069437e21b67184822285d18a),(4,0x650550350150,0x50c05c575ea6db95a084aac8e88542048918f404f528639b182f29a8026c92b6c005857f2),(4,0x560360160060,0x4836060089f283da6da3d110f6206cdb21b948c018bf2182010316236c00419f060258c00481a52),(4,0x301101001660,0xc7c0b21cbb6d1db600596f6362805a8046ecd41d23253600686fc5a6dda),(4,0x111011601501,0x141800917e1602ce1f4149b600072bf35206e150d80093c3f930003ca7dac58f1c000f26f836005a3e6006),(4,0x31611511311,0x51258021073c26ed236daa463450b94029b6df3b2789e00822390c58bc9f20dfbedb013cd3f9a),(4,0x631531331131,0xc083975055b1cfd38006b8e84880419ed4db7e9b006c5b0c6dbd48c12653ee0a029758015574f6),(4,0x551351151051,0x11b7518003f47ba5060047fec0278f9834dcd0de41d825800fefd8a611df618a42836),(4,0x361161061651,0x4dafbde8e7846d936db476db04b01c0fda0b61b9ff6f9e63b339808d8a),(4,0x103003661561,0x208efe000b4fda2410f00957d05300d79a313d7ec21141800101ff190c0022af46618040534836db2),(4,0x13603503303,0xc01379f47496bc000407f06601a17441b00a58d41108003cc2feb6c8fa7dd39c61bc36dda),(4,0x613513313113,0x2c0d004ace10039003ca99e298251cf6878617675004c11525ed50037aba0bb2c6fe8000142fcac3e57a6a),(4,0x533333133033,0x20cdb46cc208216ea06929b6f4d801ac1fc9cc0234ba24c0213ef62e9b000fe47d91817279a052),(4,0x353153053633,0xc41a6865004b3b000a4f5026604a4be8710c002353f6e6166fd0ec8360a3830007f4d01401bfe4f5746da325a807486),(4,0x163063653553,0x1157806df94046c5236002fd0fa50c10022dd761be389f17f7a018b90f00477fa0a6db26),(4,0x5663563363,0xdbdb0014fcec19b0163bc20948058830007e9d2ca1b36601676e8c362e02c0ec314da8736009c7a414e),(4,0x605505305105,0x103646c5042c80287f4008db8736d5c6da83b760757a32548ee09d15dbcb8e85d822),(4,0x515315115015,0x6de04008003d409186e57402354b6c0b30c898020de8f43f1ed8311441b59aaec2016),(4,0x335135035615,0x30098f4338f2ebbb024da402651cba3286c94d81b602e8a6604cbec2045b7201d9e9b12f4dd2),(4,0x155055635535,0x30596c00829a365886a986001f6be8c141b248299080365db90a10c1ee874442000326f6141b06),(4,0x65655555355,0x36e4c100ff2189b01cb3720661c80187afe4028b38f376401ad90f4622017438da0e30428c0083fa83a),(4,0x665565365165,0x1135f5a32db03b9bb0c9bc0b12639031004d3e00100fa1b31645f3602015259400e531057c7cc0aedb56),(4,0x506306106006,0xc81800207fc1bb7800429f94c4ee721c160d1f14468601bd2f3474c08c5f3ec136dbb6d84b496b012),(4,0x316116016606,0x286de1314436017eb414180e9508678a5c20771ce6c00841a2a1ddf9bd6db07e),(4,0x136036616516,0x6032e68e96db94d8333c5edc8d82026be856233e39e798016db14c476300222d2d39478025577e2),(4,0x56636536336,0x100487698b078da2a413417b746019c7a01c910e40020f7f130176fb25003fda5190008fe7b36),(4,0x656556356156,0x36c12b7d048db6c9b606574fd12b0548f8001db694a2366627da750c7320258453a0936dbf6),(4,0x566366166066,0x909d5800c6dc850a5fa1833096279025b30137cd0e84791a01c5d5d05c86dbf5b4f36c102e26c12),(1,0x666,0x98002b2ff4c0469fd02a)]),(3720776,[(4,0x400300100000,0xd60e0db2536000231f16c325b8a0dd02e6e00eaf90664dc4000a37fba),(4,0x310110010600,0x10db681000568ff49b60b014e7cc936db68200127dfed360905e001d379002006e67f16),(4,0x130030610410,0x1b60c3aa1d04c2394f6c85f390008d8f80f5d6829bc177a1e40501247b08a41803246f95b6dc2),(4,0x40630430330,0x26005ad7206a190224dbd1159a3d645ee0003c97b8b5ec0458ea02989a7c019f750f2481a),(4,0x640440340140,0x46074e1a1246da260a6f983636dbd66d80b03f3e8c36dca8507843013c2fdaa),(4,0x460360160060,0x4341a706bdcb4c48018b4dec686dd1f4572800413f7e9337e87ec8dbd2637303f43a),(4,0x301101001660,0x186a9d4b46ee62fa36c536c00457fe629bf80271ee816c9cec093ed418d80317ff166db002caf646dea),(4,0x111011601401,0x22424db001576e8088a0c000b93ecb010bab70466c01d7dbc4e0b9736869a0004a9800106e82306db56),(4,0x31611411311,0x1364cd43e8a6d800260f0736c0034078a400c9da4bf457abe602f4b9bf4db1581481fc809e),(4,0x631431331131,0x86c0468da71300b1f1c80a6c86db21a081a81271888d8006f2d6003c51eb79ab202c7d19991f2),(4,0x441341141041,0x26c00fefba07f7a00032579a6d801e54fe05d1cd82637d2f43f2729c8689b6040b574430abfd1fa),(4,0x361161061641,0x320e7cc8d19b03330e40d60865dcc2e74e23cf008d321a2c1be5208460969ded9e),(4,0x103003661461,0x2cdb8071161022a96798a6c003f0f784c001f3fa261c96b50c50c9f15fc81181037ad8302798a),(4,0x13603403303,0x430302b8b611cc4e71c200236dda64da0014b6f922f2f20d5941b55918006346a0cfd001394fa12),(4,0x613413313113,0x136e0e1c3bd0eec0165698f50d800551ea500045dd85a40bf0e00540d21d8553db1ae200620c000fa747303b866c62),(4,0x433333133033,0xc84e4c001e7743ad88ccde8348436c000488f8a0389c2054a0dbe24003e81e501a682d8dfd18a6db72e),(4,0x343143043633,0x1a0dba36c022c907f3407fa86f0efa6d0d3010c9eed2868b06cc8da0365a299408460d59610336),(4,0x163063643443,0x8beb9b462364a131ddcecc4bc3c8052004bbf60b00b27db6453e98018bf4727164c0061fa62),(4,0x4663463363,0x1c05010d1c22001043a3d361b26f726c75d532815302285c809802ec27cb20239e68690051bd802),(4,0x604404304104,0x31a8bf000a2f6181b6cd9b6c5181b74982043020f39a2200165658126c0742b5076),(4,0x414314114014,0x13000a22f70b9746c0d84bba426d4108003d4ed800851bedb22c460533e80421fe60b304f8b21da),(4,0x334134034614,0x60f03d2c61b74d90c7cf6189c8ee8d198a307b736929a7c8526c000751ee404362d20a6),(4,0x144044634434,0xc025007202792c3bc001b67302326d80038ef826ddb36c24869e809000452f749b60b24a),(4,0x64644444344,0x625e1b0a348b8052bb683d50d8a3f1ec00709eef323a8c8704dd3f30cea7a70103484a),(4,0x664464364164,0x1b0d265ea1a3ffd80251ec0536c00b97a0cc022af6e9e7ec779fa800a75a12602c2ad14c21775006),(4,0x406306106006,0x30028dc004b1c818206d804d96fe2323e86c90db6d52800d9bdb180a25e80d203dbd1a088004e77a2),(4,0x316116016606,0x110191d96c00236f60a70d3ad6848a0002ccd1880054cf14d83ea34b236db04e28df7bc822402b1fd82),(4,0x136036616416,0x3357d684d1b6ae6dbf36c048ff7a82328a0317401b10e808cd60018d9a5a9bf30d93a5da22),(4,0x46636436336,0x403229ec0db7af88e54a09720bcac3283114a6436091b0cf0ee8328360010279a),(4,0x646446346146,0x32c1e6d800411fd4ca006da07f933e9aa6456e9ca0a236c536d4065b16),(4,0x466366166066,0x4836c0ed901f0230267ee96e841efbc202f41f41493707a56a7d1d12bf401a27ee00cb963a7a),(1,0x666,0x23550d402)]),(3819080,[(4,0x400300100000,0xdb53324be00a56da73636b9840f56d8008d2fa4c9db5c006e46502180d07a1ea62820c6443a2a),(4,0x310110010600,0x183605d887e8344325a4341ce809ad802b2d419320113df906361229ed9307c69d02cd1f43741a),(4,0x130030610410,0x619183b00a23a35304965f645f72c009a3a3f6601086d42460468eea0d19b00419d096cc7a),(4,0x40630430330,0x260fcdd2140001f77c120cf6c1f20e91b6c59090e6580081ff68e8d800dd17ba),(4,0x640440340140,0x6d2bedc0057fb4406bce86c9006c3dc2450001ddfd9e6c00e4affaac1b60e810111b1e40246abfe6),(4,0x460360160060,0xc01b7ea126205fb0c5236004dfbf490c09ab405411d14306f9c1a3ac173f800ebdf686c03e236c4a),(4,0x301101001660,0x86da9b611854e5812a01bf74089e1d18b260b2366a1862f7afb6091800d87f66c0c35d5a4a),(4,0x111011601401,0xdb71fd87f5bb084cd0abd0090db7aea0c3f317383a1a6d8b300cd97a52),(4,0x31611411311,0x62605940060090f684cd800823e24002cb69ecd9ce783a0546f136d8a2862),(4,0x631431331131,0xd81b31edf981f8ca04560d800b1fccd07aa01d88f6e91b6e8491e6684d3e008a5a22),(4,0x441341141041,0x69b12c1a26027ff6a2f7d80203e8366dbd36dfb9b0024f3d4600271f42a),(4,0x361161061641,0x182b7734036d11e768dc601cef7314db001c97e56d86114f404428503423018f600204d09e),(4,0x103003661461,0x182136c0e1ca74e5b6f2ce0059dfa18180dd8019c4ad40932f30288b470d80227e8ea6d9a6d9a),(4,0x13603403303,0x189b57202650c470fb80013af8943e626598030e34f368334356c04a9f606a80107635056),(4,0x613413313113,0xc4445b0cdb00ad07000511b40ec90602372cc3600a146c0b2008163000410d81736d8221aa),(4,0x433333133033,0x6d8ead81e480460491c00378ec0130992c193e4af464db64493a334dc04225b437a8008f83a02),(4,0x343143043633,0x2d9f001dc4f120008a2f87302e8d1950282a460084fdc2cab401260344094c40730b29a22),(4,0x163063643443,0x686a2ca6a12c800b800da758353050c58020966d6a8135051f9db00039efe89806c2e401108d2b6189a42),(4,0x4663463363,0x3137bb000f0ba8128602528bf485cfc004c9fb6457b5800b9fa11e434ff7b60b025aec02200143f0805631b3d1ca),(4,0x604404304104,0xc00657da3a67044430c082c960d415980c03e834508424f3c0171bf705b3edca),(4,0x414314114014,0x1023f3d0488006e06fe4d8032f9f30de7802fdf20d4c0bfd7b2741365d868985522e0008f5a434600773a22),(4,0x334134034614,0xa08d81cdf003d377e540903583190dbbe800e7ded8c32f0f4377900179f000483d04db6d1e),(4,0x144044634434,0x26c8462c4487140035932c024c037afdb8c38c021fe824365f00907d1660109da22),(4,0x64644444344,0x3c1af8dc8420031d5eacc0aef0c0221f5b0e5186d88b2b21bd735035100d1d98212),(4,0x664464364164,0xc31ffa3643c6d0d119b4604a7b000e1dd029b0070cfeeb57b8058dec198879e8e185e8d82),(4,0x406306106006,0x504d8bd189b002288f64db61647769a886db06600449fea776c0b2dce9e60ed5d024016079036),(4,0x316116016606,0x136460d9ba1136dba1d0fc8609886d4db32647a82a5801de6c3766d806eaf6ee),(4,0x136036616416,0x86d0da12bcdf50d4c477f0032268e1eb300b7f4f4d7581d0290dabfc7f90f66c030c270804436d8a),(4,0x46636436336,0xc235799bd273f801d96d0126daad81b68c2024d803a434e2414134c04c57d08151f8034ee74e),(4,0x646446346146,0x124e8db511801549e69b6c8c1751ec0b360099e3c0d80a577600e506611423a),(4,0x466366166066,0xc300266e504182bcf3749800d4ffe46c90a06c0437870811b03e3be10430fcee895b25a),(1,0x666,0x4139bf6c6a18a)]),(3743880,[(4,0x960920910900,0x2027aec393123378004ad6889a06da36c048b800837a098eb5bd06c359f4844255c0050fbf8a30001a87ea),(4,0x680280180080,0x120640031dba09830052c1b6e0c4d870047ee949006c6f6e5430011ecbf1db6117ab5e9225090a320c20c6),(4,0x921911901880,0x504f4db003ddcfdb4804a27608d80027c5f0e4667d07ca005e8ef0480571fd0c8016237d2),(4,0x281181081961,0x1001feec24c5961e89650db30bf5c000d1af54d81154fb7aed801884f34c4c5edc7e408db2412a06503a),(4,0x912902881681,0x8f607a83718009c9c0013df90853283d5431f137334a4db366cd364aec092322b9f0d354f25a306),(4,0x182082962922,0x3a2e666097bc0ed2e1fc69b66a013f780152fe136d8b159e61eb60519b9f9660833db68247d8038aba18a),(4,0x906882682282,0xd805bacfe1b6016b83eac8f3e40891f743ac32573528340c897d7e9cc800b5ad82344caf3001283cc11e),(4,0x86966926916,0x2303ec5efc46c067f13d8336db6e8d80cb3ae86421b32559d6a1021936182c91efb0a9021c034216a044033af43a),(4,0x886686286186,0x30b57e00499bd8f2e72407ac9e34e94c004817f450414d1bf9db8937fb6d8000fb5e461319e004bc360de),(4,0x607207107007,0x40069d3b06db74a00d73daa49f68d53c6ce560009532808d804f2bf838802357b8283060002927e2),(4,0x217117017707,0x856fa370a0027dbed9b722004465d8126d2058273c7b6c0040d3f2660abc7387601d52c0009a2cc11e),(4,0x127027717617,0x1b666c038d79416cd8004c1f99c9f400cd5b3d9cc0ba4e000e09cc1e819b9c00320c2004db001acf7e562fd180196f462),(4,0x67727627227,0x1b7c133f324de11984f85a00905a416ce01b4cad144316a77376404216c7a5315a0a),(4,0x767667267167,0x60aef6c0b4c00bc63ed128e8db65817cd6d013350cb04cce760cb6004b1dedb6709c7eb04a),(4,0x677277177077,0x80cb87a0181096eb0126c60e9b600231f148c032daba14dc1b21bb68688601e0ba861396),(1,0x777,0x30203d41021d2)]),(3842184,[(4,0x500200100000,0x1402fa2362cd81d2d3000127688a6d4eb65b0e40860d0132c101797281a25e968fcc1f5fd1aa),(4,0x210110010600,0x26dd11b164022a3a2049b0406cd8028debd1848ae009598000a53464801ab6bd8d80220b406),(4,0x120020610510,0xc0474decc9c22e05e07a81d04dcdca4d187fa1bfb0330475d800304743a10dda829efe0071fba84a),(4,0x50620520220,0x209241d0f082b9c500536c28b6ee8236dca5002954e48006c929b7ac09736c12),(4,0x650550250150,0x1b1411eda08186db32300c91a80b0b1fcc0455599a6bc6120106f7d40936005f3efd30f4853df9b6280341b81e),(4,0x560260160060,0x557cdb8305a32c000b2750466d898184643066db986b2d800af390d5310a0c0120dac160ff7402),(4,0x201101001660,0x10005e97c9b6002b4be4936db2190ed19a798bf3a8513600212af94602808c0c9b9c2),(4,0x111011601501,0x3060196b68046d8054663d1a6f04ef874157468097c8ec1d8436c67c1cd58630f6001127b60941bf6),(4,0x21611511211,0x300ff698604ccb4252000362fb25b60046afba6d8008ade2d8b7287fd822e04e6edb23a),(4,0x621521221121,0x1a27afa300016ce9246ccedeef42a60fe93e00031dfc9b60031f07d26b4e002f73504303d3746208308d2dbb0c8d47200061c7e2),(4,0x551251151051,0x46da0285d0002359f284376600ca7081d36c00098fcd404f5600848e6ca6db76c2dd79a2),(4,0x261161061651,0x180773d6b04afe84c6dfc002e5f6e6f3312b9ab218525061ee1d743738300dcef082c61b09e9807406),(4,0x102002661561,0x4db0325a602c0f6064689301756a0d140581b06983076ec1086c0142ec3a),(4,0x12602502202,0x22bfc00c11c82a6876a609a3548bba18a75717b0a6c08ffd80008b4f27cc030b9e0024b57a9b6cd88db01d759000027af92),(4,0x612512212112,0x617bfa00004e1f872028dc9e101a6a00c85ff802047a0a6db330db0cf160f602d8ef6700187e84db6ede),(4,0x522222122022,0x46d87fa48f50a2022ad3940de5b0f9364b7187ceb98941b6c986008b8fdd506c39365d806),(4,0x252152052622,0x8d86ed47e9c6c0512fa1136db331baff60c9c8c027e7ec36da38c09227e0001b17f9436dba),(4,0x162062652552,0x1b60018233ec690e60e9b60027ff80f3f9b26db70800ef28fa4db6ccc1067ba6),(4,0x5662562262,0x36c0010a5e6a049dcc1286c69829209ac7cedb00c06480109db1eb710ea056c5a),(4,0x605505205105,0x221bce88c81f04cf6199b8054683c02808af186d8ad80b3389f13ff002ad7bb5b6db16),(4,0x515215115015,0x18540f600120fe9b60f6cbe8e6218017a5ecd1b00075e7d9e625cd790d316eb801b4f364d98248001e7bf96),(4,0x225125025615,0x202fab8030615311a34d7301c80343643245e6e437e40be4c00a7ff4188206db2582147dba),(4,0x155055625525,0x267e01c4575a40df3b464e6c0092bfcb29a7d0df281546e000ddb941e8206f9e3048227870ebf9012),(4,0x65655555255,0x28ae862cc01908c3f53604796d82205fabf0bc9800146fa1845ef6cd0d10e44845af40f5be),(4,0x665565265165,0x612f1211e3fb230111bff6dda681823d8c002c41b00182068cc0e804a141fdb43247d80518c00091785e20503730982),(4,0x506206106006,0x4f147a4e00027f746bc60d517f3f00afce3f160d80f5d59e6d2bdb746e5007d1c009c39eb943625a6e7d142366),(4,0x216116016606,0x182cf2fbf583ab7800681d8064000fdbd82cc2d5841c986000f1bf146df26db6050026c77432),(4,0x126026616516,0x1b6f4db07e05ee98930004f57f0518c86e536000b69ff6d868fcf208a10d980b3f800a2f9ca),(4,0x56626526226,0x4001838f11194298a000737c808a0d5312497b1e306000a99eae61b61d06c7fb1b68a9fd7303a),(4,0x656556256156,0x80409e008461fa91b1817cf314d8006dd3ccc073ef6c8a4e700928b50a321ade81f5094d848dc68060949dae),(4,0x566266166066,0xc3827c005716d03188c91e817c9b86db34d8092fe8730c04ae7484de01cc79a0a0997bc000eefa62),(1,0x666,0x673fa40c40041efd2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(3740296,[(4,0x960920910900,0x283629283b423600a3da0a6d800084fe0db7c936c6c02d54d35e61b6460115f8001b7bb5e),(4,0x680280180080,0x6c7cdcc003c9f423004cdd1488ff9c085b46083fabb0e91b6c4d1833a20a82ca9c3d0d26e56c854cb62733e),(4,0x921911901880,0x311efa581038623eb9a2a00239ce40926db87643146017a2262e6b60011df6014007a87ba),(4,0x281181081961,0x36c028e350028c68db569bb1e25e00560e854db78604d3f8000737ec9b0b89c700009f7e412bf8001aefd2),(4,0x912902881681,0x6092bac0250c1b15bb408c81b8390ecd806abbe4019b19637c83d30c012b37c5312b3ed9a7525e822),(4,0x182082962922,0x1100007c3f82801640f6880ff320677b9222e62c807737db16006c6fd024cab078008ab2c0b4800619f43a),(4,0x906882682282,0x605e7e0002d27cdd81204741412a6c0001f43f0d980493ce1d0c9b6db131400a67d7f6c38236d80c47cfea),(4,0x86966926916,0x60333ee54b0de8001c7fb37342941434838db7893d5842ee00557a53118b9f60d43d1000927dc2),(4,0x886686286186,0x1b6c0055bbfd6c01666e0c98040ae036dd38c1b4503ae0129eca08446c6db000532fc2),(4,0x607207107007,0x80003183f18872c429e00bce78da20833d5f280d8576e0001b0fc040a998386621b70b8096ef002a5fa0a),(4,0x217117017707,0x1b63356f21c1b6018958bc13630d51ab6fbf4666466a80164f800240ec1936507305e01d1b2),(4,0x127027717617,0x6c3fa9bf28141f8d1fb02016c3d91800cb7b0c4d802a691e8d816f7c000c157e24008077d280a44f00035574c6),(4,0x67727627227,0x58f2e6482162c001feca004de076baf2066120fc0019e3dd2360082fbbc8600245f6a9b6879beef445808d3da2),(4,0x767667267167,0xd602622a5b50252001c3ba20506d11001ad7b9038e7a25c27bf3b436ee),(4,0x677277177077,0x305ece9e689c079dc001a32be51c1032ab39d184cfa36c9c8dbd180248be000773a8039b0d1dfc0015cdecdb600cd7fbf6),(1,0x777,0xb017321b00412b792)]),(3838600,[(4,0x500200100000,0x10309f6000389e823983b000027ff541caf21b05a35e7f6da0e698fc013a7b6c274d594049e28b43d1023487a),(4,0x210110010600,0x2649b14297c2068db004f7f03c430069c350136d18436cd604b1ed9a),(4,0x120020610510,0xdb09698f47300b9fc00a27fc20c7bcc4a429aa4e844db326888db72cdb033b9ba5a),(4,0x50620520220,0x20c0000c93d4db0795780029bea0888db606dca23001c03bd52002dc390069b03b5f9b4143e6c8005491f4e),(4,0x650550250150,0x80983bcaea000cc03de23000e7e7d9cce5d56002a48e8045faf61089b2f6a0fa25cddc40293f0029ffb04d8023dfdbbe),(4,0x560260160060,0x346595a3a76ae80471c39eb2836e9cd8c3ecc0027db4045fbd802703a09401aa0ca014db136b58be004f63a0a),(4,0x201101001660,0x11884324db00025578a3fbe8e9308dbe00c444fc96433133a026d914002f05a802),(4,0x111011601501,0x18c3fd00014c3e8d21288c0019bd7b9806cdb06e6db030bf5a83669b6c9b6dda),(4,0x21611511211,0x6c02185e41aa01a09f9e49b01a22c001773d3de00a49a8726d804aff70a08e5cc2f3ae408201afb8007eb2182),(4,0x621521221121,0x8f8d9022da1d55e5d0f0db00034a7fd101fe4c006747fd48102112368c9b010cf9bd881257f6d9e),(4,0x551251151051,0x70808b1abd89b60e236cc222f028f43a3936008dab692616de68d188c55ea580344f42a),(4,0x261161061651,0x5033c18022bf4e30236fb14c748be707b11896798a23702b074035023f98023af8d322ba1e),(4,0x102002661561,0xd084f77b00088174418020cf8014663cd36dfb00735c0012f692a6d03997cd4db0661bcfb000ea5ca0a76da2),(4,0x12602502202,0x601a17ed0d800f1b424c8de4000366d7fb3605fcf0835245c8635d433d872da05656000572ec291f0c682cc015de5002),(4,0x612512212112,0xf02a343d491ab918026e4f82d38e00369d0526c538f468db3363cf8b7be32f266003d139ba),(4,0x522222122022,0x6d8c5abc006180d0cdb000a3df08adde74f4f936f521b00075a7fe9b6e50760380099bca016),(4,0x252152052622,0x6daa980356350d4e86687d7c60048870203d0000887c1ce8349e1800555ba0981ab743b3910817d004b65ec00291379a),(4,0x162062652552,0xa1b606c3b7f5c8121000329d2ddb00678c0008d35086351d000ca43e4a002384d782440600695d830833c00010b7aa),(4,0x5662562262,0x9802a52ff03cbf80483e41da221c8002da03e2236c91280e41480298f68ac2016bf60011c3d02d803dad886),(4,0x605505205105,0xd8c5d794023a7e027249f789180495fa0811bf5300054df91b1aa2434d4d903bf0a346c60b5a3a3fb01fe),(4,0x515215115015,0x13466ebf079d8800f7d3440c481468c0008d0f26d96fd9800860d89446d8ea60ff682b001d09f00004d5e0d00ff4c004cb791875c3dfa),(4,0x225125025615,0x101451e7b873503c87686f3e00585ff048c82eaf4e3a33407f91840a9ecc43af9f2a40d1b26001091c83980cab416),(4,0x155055625525,0xd80001027829b79e03fcc0c23fecc2406056ffecdfcc7623d92db14d200604e6fc00080cfe2),(4,0x65655555255,0x3682405fe610788dbb4d8000429f1236d8012b578bcc0e39f8000b1fb0b4d800511f09418015aaf836dfa),(4,0x665565265165,0x6dbc68193b350b443006a9e0002aa696b04a5e0063be83446c8469a3600018f7f3301a93a82ac014c3d404601fe),(4,0x506206106006,0x48256c4368a6d800f17f29ddf4005caef8b927bd1b630ed2c008ddb41a9b425674682300013378a),(4,0x216116016606,0x1079c001935f74817707b62981d13f0002267e2409376007266969b601189fb0119b0c875024d8055b1b0ed41b6039246fc6),(4,0x126026616516,0x4c02522c1018db1248fca024c2dcbe626f03512ba1265003cd4c0149f80007cda329b0b3d660004bf713362cff99fa1e),(4,0x56626526226,0x230002b97b426dc21f0da3f660098fedca6c036ec9edd60944f8000a57f688600134fee46c9e),(4,0x656556256156,0x36d8086c001cc8fb451770055dc86dcbc28c6009aba000017ef824a4e7ed300a6b5a87a10000167f82),(4,0x566266166066,0x307027b87b6c007766fe39b6d46a390d123000f4fed0c09c8af7ac6e4d001cdd3e56c29eda62),(1,0x666,0xc0c6ff00031afc1a0dbd6)]),(3752584,[(4,0x400200100000,0xf62cb015364087ae8349801372bc9a3f9b00146f7f111bc14c746d5100c0b8025c692335b804d6d18a),(4,0x210110010600,0x1b1d78e6a04b7842cd8c20848073ae41a9b61b2e700167c3407240858a34b34c36c000128fa336d9ac1042),(4,0x120020610410,0x1b009c49f86c02a3fdd32007a06d400c31de008ff000213e415360616fee0c0d265d87a6c1d64ed20cb85f0056979d2),(4,0x40620420220,0x4612829fa80b0aaf99260362f0000dfbc4810ed740a6c001f0fb6ecd8000eafd11968d19346c000f0df0e),(4,0x640440240140,0x503beaca070e03e29a6264921fb72c0f36f909443746e0472d708058c37225df006413ca086),(4,0x460260160060,0x1405053a613d4d895e960009ddec0893cf0047fd8426c00909de4118e8db144300c9be0001666c606c8e90316),(4,0x201101001660,0x191bd2045881ffa8727dc0000a17fc90346e5e980a953b5b6dfa21800b237f821ca),(4,0x111011601401,0x4cc188e8db1b6dbc660263f74a00a193424db1500800001eb3e13609637378617d3b047e),(4,0x21611411211,0x3601aeee8b1836db7acd800222fb2301de343c5140db7145f300027b9e89b02dd8bd04a58d419a),(4,0x621421221121,0x1b17ee39b08c010d3d924600eb7a41600010279a83aebd2018c5f886e656c2f370b9360003596f06),(4,0x441241141041,0x36d946d9221825e1f300ed9e004dd1dee9b601d734120a1edca6d9df3646c2bb6c5e),(4,0x261161061641,0x5e7f4146db3446c0029c7cdb5e736d59300284d865839af692c802dbfbe36c0061fa3a),(4,0x102002661461,0x46c0be098001611cc285299000003f5fae03fc8031dea18200a9ae000384da0b4c087ee92b6dbaa1b05400196fbf6),(4,0x12602402202,0x6d80182f7f48ce7f2c00af8b4b490287060f6b281136da9b6e9e6d98260895b0017cba42),(4,0x612412212112,0x180fe7cff34de8c901b60900b70c001f4ea0a6d900739b7d84a58191a165598001491f4560c39b29dda6db0000b4ffd501fe),(4,0x422222122022,0x305647b00021c7fa9b3621b0004061e6e785e02c0f0002bcf2069b6c0a61cfb407fa603c393ca0111ba6),(4,0x242142042622,0x583624c1698fb907660925e000bb378b6dbc501fe6c0267ed8f360025af9a6db836c01600ffc2),(4,0x162062642442,0x36d8000d10f41c1897c70bf7480ff260802a17d8246fd3341ea6db728ad00053feffa),(4,0x4662462262,0x3026d36191b6a90009f6fc303120c00181d9853e6d8b10a024ea069cc800813a2043600cb7d82),(4,0x604404204104,0xc04b59afc24b1600907a8306a180958bff620072fdf8a34b1e8e8a0a18b500dd178001727280136d9a),(4,0x414214114014,0x6143f70010ea6c3ad85413ed99b0091ded4c06bce8463ddd870633936001126a00c807adc0039ae80921ec20002f81e6e),(4,0x224124024614,0x1849af6e58727b300001e71f09b501f73b2682ec15fab00027fe8262d3bc000164fc183fbe007cdd1ac4a3b0c01e32d116c00e9fd9a),(4,0x144044624424,0x200093b3e86d8c75de0007a1c20641dce0196ec36220055dabed36c006c8f81b5b01f768018bf4640006dc3e42703009479abe),(4,0x64644444244,0x6c00aa1d7a2dbf4a000227fe04014281ee184a9b0dd46db142220dbfb79c98100fe84e),(4,0x664464264164,0xc41d3d39b0595d0c9ca133038303a00db103edfb06e4c7a37a542e6e126da2411b2),(4,0x406206106006,0x11b009b0f1330bc87e9a7a9801d370000c93625368711270008bd9843e8307ca7d8843c6d18000c57f08109ac00429742a),(4,0x216116016606,0x1b6c0db007b5fda350ddb6c97d09a812605d1a3c264cd8001ffbc484b9042615af9ca),(4,0x126026616416,0x18134d9a29564324417c658005dbe726e1ea4c7e746af403ea1a726d8cff1b618d816e91fd832),(4,0x46626426226,0x36d8c064750010d825f700030934d47e16a0c5cd9b21b85350e4c0279adf0c564760e949e180213e806),(4,0x646446246146,0x181220f20a58599ec09edab609f943744c0eb13e86e0c3f401338d9ec9430d8f736c0072a37a2560c0463a32),(4,0x466266166066,0x9923887a399804a3de4050fd9a8395b00347fb74d8034d3a7ac227f324a1b6002f06f0620000f29e8e),(1,0x666,0x3600fc3d89805a7ec00010b79a)]),(3850888,[]),(3736712,[(4,0x960920910900,0x8748bc014d775071831438f8012483dc26d8001139f840050c6f348c00dfb90548304ae9bda22366610679ca),(4,0x680280180080,0x18600cf0b2824c60e93159eca07021b7ee41639980040efc830db14812fdec000b5bdaa6002057e2),(4,0x921911901880,0x460be3af08158992e00653cc9102084a1fe9300046d3fee6c038dc8f966ed31d57e90310081ab2fca),(4,0x281181081961,0x6d807a6d1cc8422130027fff62110c118cc70130510043dce03fc8c002f3f75940d5830009c7fa283a6),(4,0x912902881681,0x8092fc00420d2520002ad7b2420f03c4ad0cdb60014f27cd50d800c07ead80dc603e0b6ca7a4c1cd004db03fdb6f69032),(4,0x182082962922,0x306220e8fb766c0001547927a490b80076674b3000d35fd6602eef5014d81d5577fa5b1d7664333602db3c0008887a2),(4,0x906882682282,0x136c88d80009effe4c0c91800ac1841e407fbc0203f3ed183000acbdd191c0fcd8b91b11c45d895b74e),(4,0x86966926916,0x301ed68a657b47374cc22bfc002aa7e8846361b99b404d9a0c3095fd200b28495f95a809b6daa),(4,0x886686286186,0x36005bfb006daaa1816e937b936dd2d000b6d4de4607dcf474c8cc258e6daa),(4,0x607207107007,0x13724606e5ed0d3056dde60e860004df27aa63c7df726db69f58d9e405d02c47b74ec0dc9a84a),(4,0x217117017707,0x808ccf3051b0087e73c539226c6d2047aa6d04360520bd927b50bba19a6d5d1d2),(4,0x127027717617,0x62116d368eb6001727ba50daa80034d7e5c9b2080008c3ec936dbe318680019e792),(4,0x67727627227,0x1b00c57dda8621e6c0052bf4286c8c1b29382b4a5b6090439b74c5630e107a),(4,0x767667267167,0x1b6005975e2a18040b85e4c2000d637d981f63e000793e828206c25e5f64236e109f7c01c523fb4c00767fb2),(4,0x677277177077,0x815eda2e8b50617e729e10628526da3668296a60019a3a6b1d01b3fe5579408b60025279232ee8db219e0d18a),(1,0x777,0x360011d47e2e002507c82a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(3835016,[(4,0x500200100000,0xdb6cb654026163f36c0b2b21b16230468238402bc7da4e000bb750d4c058f6a0a80e17a2a),(4,0x210110010600,0x36c000b57f13266150bc004f7f37c800647eed203e7f6c6042e7e80520055ef669806f0f5f16),(4,0x120020610510,0x3006ceb84088cf39f2635a1cc0001dcfd9b6c4040fd0dd36d0dc0b9c8e84cc05b87401300204bfc2),(4,0x50620520220,0x2a5f3e6ed0e29c00c58ae857204e0119d3434e1346db6537eb1152600220f90233c34cc74b40216d1b2),(4,0x650550250150,0x9b6e6d80062df6736df1b6c0003edf6506a3b00214b5083c2c20d80006fba226c3b71ec00207fe598e5d5743a),(4,0x560260160060,0xe3cde58002f9ec51ceb98b6c0bf9fb005b011b2686c460002043c19b6fd36db720408a7df000665e832),(4,0x201101001660,0x21b60b6d8006825f14db1beccfea4032dec798690854006f2fb0088014b7c8d1b9912c00138f5036),(4,0x111011601501,0x236c92d6e019a767b669b6db0b01b266db6de844df6d930593c00033fbc8436d92),(4,0x21611511211,0x236d17692ef12d80a29eaf764fb7804fb7b03055130008336218559e00f47a636d803fdd1aa60d87e0045a7f91843cf8001fb782),(4,0x621521221121,0x9b60005c9f03605a85dc0691a83fbcc542905d0000204f211b04c302ba261e86d804c9ec62),(4,0x551251151051,0x100118fb32121248fc01ea76281d5736ab6c0a26f6c6c04a8d3e084362837bdd428b0ab995a22),(4,0x261161061651,0x8db886c000acbd528868daa81ec2c00d3da4b98117bc001b55d02281b6c1400e1da3ba06dc2),(4,0x102002661561,0x89805a3609e15f904499b8004b57ec46d8a6de880062fe40cec22ed1b9323f6),(4,0x12602502202,0xa0281fc0060da1a6db3644fcc5081b0750dd9b005027f36a00463edb44c241ba),(4,0x612512212112,0x200019abf6a0257fdb045ad983606c56c1f980dd3001efde661c9f81f8f67b84c0834d4159000bc94fc6),(4,0x522222122022,0x1023e176286001083a2589d67a1b1300abc6907a9a3147998bc0e50600297e7c94cc011b1a68e445900478afd82),(4,0x252152052622,0x160660c1140dd1013dfed1b6c01acb1fbbcd81fa9e101349e5803bb7218928170b38d0cc8d82),(4,0x162062652552,0x8000db7ec5c436e5a6c00cab30a286c1cd8643940f409b005cd7b4008a0017fdef99b842aa580009efa0a),(4,0x5662562262,0x4836047f27410a06c0c5f7f4a48103f43a57efcdba4c004f67f09db68001b47c58c1b76db6c0002f2fb2),(4,0x605505205105,0x41954fb16837886c321f9bb36a2ebdd1ba449096b00039bd09740176a7b6ec817b00465c10153b02fc71ce4d8004d2792),(4,0x515215115015,0x6dc184956d1e26db6c319a65ccf80aa0ea0e913f2000752e7c260db34db10d07b99905059f412),(4,0x225125025615,0xc4ad7305b609032f3c057f30f736dfa6db5148876096159ae00179fa05900bb7dd36d80134bfca),(4,0x155055625525,0x601acfa0b9b00996079a2083399390b280715184049001d1e9f650002343cd26e9400409bda2),(4,0x65655555255,0x1017e7f7646073c474064089d60028873e3607a6fe8e79300a2b47e26d843405d0ce6c00b806fa9b01aa15792),(4,0x665565265165,0x292931b800014479166ce4808a6c74f98002849c864bb7e86cf2d05e004d1d103d6f3649b6c8246bb427e46d82),(4,0x506206106006,0x1b6d1b08c4fc001216f926d40cc9048d1820014b1840eca18c536b90c8db70980b3f47821d0059447b0ce),(4,0x216116016606,0x84de8c1803b16f26500000d07f1b6d8001bcbcd318308000ae5eccdb624b387d8c4a1b120b5f7d82),(4,0x126026616516,0xa000171cf252ac25d0c149a840001d54f94a18307e77f41027fd009a98d2d36000947fc7edba),(4,0x56626526226,0x1b661db6c1086c4db6dd9b03333dabcda01a65d34361747436460893e103a),(4,0x656556256156,0x1b6c07c4ee8a600a2fd8a6c58131e8dcd94020d01d02e4000c47dcdb000704f2488072845f450a0001fdf56),(4,0x566266166066,0x9b8651ff741b008bf8002e7e57901f87800df7d93a0051b9f0885de60edb1fc76bb1490065ac0015574a30f7d38006a7c2036),(1,0x666,0x100217f60a8827a862)]),(3720328,[(4,0x400200100000,0x11568022cc7f410dbe75146cac87460120bd926058c968499864b20005d05e291a2),(4,0x210110010600,0x2200a2b2f80007e9f0360024cbf6f3d1980425a12db6d826db6c8e0dd136c0a4307807a2703db62b021f3032),(4,0x120020610410,0x4011d893fcd875adf0002681e8c800de8ea30247600232f45b9232b4a76a189b16183636c0473ef79a),(4,0x40620420220,0x13600419f4236005468fd10c0813e2ee692903b003504610009e77b258834c00fa74748db6650db16),(4,0x640440240140,0x1b002c15f55835a68dd32600186000df7e14456fc06b21af2480180f00117610026fde02a23282cdb66),(4,0x460260160060,0x3418a066a7b748d61e040028bbe410960089cc018b74e7a6c08e29f7b223626c00059a7ba),(4,0x201101001660,0xdb626c0071e1ea981527a0146c000460f9a4d0261b39a71b00f38da0549bc1a061d3ec7462),(4,0x111011601401,0x38005de27d8a0600b03ec536c0004b37dadb6c0057e7f34c3f9180118798214c00153f7ca2609e36e9cdb0083fa02),(4,0x21611411211,0x186dcc8731e8e43118008a469a15774314a0c02f97db88071560032dd60b684a27d800351ef210d9a),(4,0x621421221121,0xd92995d418d06d786003b79720ac402800a4ff7a91060927443856b1174226868829e4001036dd2),(4,0x441241141041,0x6c01557d81b0001d21e8918c9fe37d89a0004157e1201d037414519a6a00001247ed50d8d0b200d15c3c6e0007aef9a),(4,0x261161061641,0x36d9adb61b11cd589a0a902318cae3466d014d5f6f58482c86e19200025d6f33680ba19c7412),(4,0x102002661461,0xc480ab6d0bd4c3ad0538de39c00500f581c46109b63500421cc274f37c4d436e8f876c364c021cfdaa),(4,0x12602402202,0x6c27dbc00d30ef56c22ed800ff3f40d36c48d800879f3503bbfb76db6d56d81463db7c973e8031eabd8a),(4,0x612412212112,0x1a1971a60006cda2b61cdc7a4740498b6d968c1dd06b6c26ee3cc2c402d800ee80df4e5060049adbf08c0c577ef56),(4,0x422222122022,0x61d0062a5fa08cbe600f9f98018c368a004fdec1111cc86e21b6c918067c19400cd07f57e00383e6c0a),(4,0x242142042622,0x1c11e03b4706c08d01ec1a6d5636acf41a6c0dd6fa1a86e1899eec13407e67c86a),(4,0x162062642442,0x36218246f5c436f480773a3344508d3011274387cdf9b60b43f0006c9741a),(4,0x4662462262,0x82b5982ac288bc08b6fe7b36c1a38bf7ecc3b90979084595a0037c2f02360901ceb00a46089ff316c40981ef1e),(4,0x604404204104,0x4606dcfd809b0069934e7e984eab001097402826cb80199743709b6c0d0304dac390373600db677828810c2df8404e),(4,0x414214114014,0x5842fefd30503a002e7f78981257a1c20551840e96c078161f2601fdf00c93dfec943a0f7721b96),(4,0x224124024614,0x616fcf21c1fad8629805f3ce536e510c180f002f9e7765a80e421280062bdfb376c024147f66),(4,0x144044624424,0x3212be00441e8b20416cc0517a11b6e526c6c0774f00018af900326dcc3600379fc2),(4,0x64644444244,0x1693c836d49b6c00040fef11830b45c5c869b6016b475046a1b8323b5581dcfdc870b16f900a),(4,0x664464264164,0xc36c05cc134d7b6fd1ed6b0000035cf436dd9b2004b72da2330039113e2d436002b2fdab90d8010d18f56),(4,0x406206106006,0x368999b9a81a028afa0f4c36d8000833c9c6047003a3f314610f801e8f28004360183600106ec6a6c048ecd1030d8001fafaa),(4,0x216116016606,0xe4f0258e863035e8c136dbe4430055fe00028ad409300955a80b616574326580075f60005bde886180f7b11f06),(4,0x126026616416,0x13002fb3e69800e46f26306c00ae7eab6d8b9b6c8be7502447810c000284f82),(4,0x46626426226,0xd80a99e0001053d4c2192dc1d36c002617b9b410975b049b026d959fc8d5b9aa4304e4730074dc00833436),(4,0x646446246146,0xd80050be4a37326d8e4e88d60d8003221fb4800781afc48037ef417c801747800a473fa72319525ea12900c8db1782),(4,0x466266166066,0x6117b0067fa841029ad790132c1b1325a6d802eb7d1e61a00fea46a0ed3000e17e4c23af001fad1b56),(1,0x666,0x40589ae80af09a306)]),(3818632,[(4,0x400200100000,0x2400192a4f52830f13375004db6da981bd1a80384314182df6805c6b3f3c4db9a8d9be61031846dd86dfa),(4,0x210110010600,0x44990db52304069817687db1b6f94cf326d000016cfb2db68c477e60002303c898a),(4,0x120020610410,0x3b6de6c410d9c00b57464a0db56db7c9b601bb0f605003f0ca094a2ce00996f6a4c0921a8782),(4,0x40620420220,0x186d8001117828c00072378a55af00aefefec6c002417da20c43681b689b0075f68c9b36),(4,0x640440240140,0x38362600e57b04f3600610f98c14192a5721b00024d7f6ce4eb801e2dd6057481517f80075f7a9b6dd2),(4,0x460260160060,0xa1b02c2ba0d01a9942d21fe860001caff523600fbb8000fc390326e59b6c56daa),(4,0x201101001660,0xd811897b68ec2f8073f790e5163cb9f3400bcf9c06646c0010a17f8c02d65a3310141b74c641ac0fa822),(4,0x111011601401,0x40837467da3898cf0019eff5082056dc18000be1a2937493e4da598c002b9f45248002a18bfa3836c0009d57b2),(4,0x21611411211,0x86db336e90a0000493e66c009eaf6443002b7bea61801a7ba83a124e8003ed27e0db60463cc78a),(4,0x621421221121,0x50cb6025dbfb4736db2303a6da23a80360730240004cb7fa238440001c80f76),(4,0x441241141041,0x605be4fbd5a312a57ad8b5a0db76b6dcb9b6e0d3a7e20cd00659eef036992),(4,0x261161061641,0x1001b3600110f218202fdba81a6c023d97b87c4d41ec19b0a8778003a13f49fb306da389f774689b2),(4,0x102002661461,0x61b66093b40003557e3e551c0083390848140d10d867eaf4d118d94300295e8e10c0002cb7b86d80af8ba72),(4,0x12602402202,0x6d800a6feedc6dc305d816601d5d7464c031fbd8a6db711b753602a2fd831b60fd03750f6),(4,0x612412212112,0x286c13b6746cd93766db7698ffa9b0f09a23939e412cc00aafb092573f7be),(4,0x422222122022,0x28ae8001f2bd080061fe2843a101176a02c7c6f4002e6e000434ee11ac710c06b33cf3532d77e1e896),(4,0x242142042622,0x8785c1779b3662a5ce1269b808fbe92cdb7a942bedb62a0cef08119240816f0e060be95c001a7bd6e),(4,0x162062642442,0x20032e87f221400b61c610626d8ab460019f368e60cf7e003d1fe29803a16ec6d8008317b6091b00c0cb5055b001abef26),(4,0x4662462262,0x1b6e8324601b7e8dd2820159b868c6dcb4c0036b0f85b3bd196000196e80e844cf90746db005ada87a),(4,0x604404204104,0x1b04e51f685c33a18009efbfce61b0480193dd8a64c03ae3df36c002fd7b609b0003f0f6ab600d0b5056),(4,0x414214114014,0x34d3ce5e4368c7002564cf76209f9f005d27b0c6811b7506ab417fcdf6053003b6d244037df800dbda12),(4,0x224124024614,0x30cb05116a028103449805381df43600a6af669b6c002263e8cc048f3dea98177c6d042992),(4,0x144044624424,0x2860010afe24d926065b2ca04536c124e330000aa0f5360327143e5302b973959cff3a6),(4,0x64644444244,0x600ac1ef4c26cac0070df4643001066a08cd8100520850d841051c9962b7619a42db2d800594ba02),(4,0x664464264164,0x1b7adb6001797d5236f49d7f001fed7920c47993c3a3f80084fc9f10e26848a762d6db56),(4,0x406206106006,0x23d743a61e5cfb44c04a1f600eb133e8ca189b6e9c18055ce9e10004dd7e23ab7a02),(4,0x216116016606,0x36c0017a2fb1d2c7a00016cbdde6db02555cd8a180480069a7c8d8a094db0c83a74798dc679a2),(4,0x126026616416,0x360081fdb1b6dfa603a5ec24c0dd5e0017aefb26c00b571f73044298006ceec4230c097cc750d26d92),(4,0x46626426226,0xdb0061a3fe480a93800c1b90a4db6d9da77d0c540618c00a9fa81a6008357cdd06438558a72089900d83861e876),(4,0x646446246146,0x26db654180090ef6e860446d802d467db548c00928aff333cdea1e882c9439c9b0060887ea),(4,0x466266166066,0xc18002c6fd9b629b607b5790268c01498745a5a7d0e48c0bcf001386908810e40001b4fd1863f580080fb08e),(1,0x666,0x43864031ce80e)]),(3774088,[(4,0x300200100000,0x706db223010cbd052d17c025834150c13db6dd6d802e0f8f17937e6a1ba),(4,0x210110010600,0x141891969a575017cd8046c37e09060a212f64c61ab1560ba00003fbf6543004a9ec8d9f47e5a2002),(4,0x120020610310,0x62bc002c87ee4d800e96f8b855f68c9b073260034d3484358d803563400403c5b803383b029b6c0698ab50948db2),(4,0x30620320220,0x26f06fa672128c193d30062fee9b0584b26d1b600d18f40a604061fb74ed437ae),(4,0x630330230130,0x675b0075c68c2181a09f6d5985841b01d8434540c001ee3cca1b2b87715d6e4312d800871fce),(4,0x360260160060,0x180fa789a0181dfa359b6d99001ac630000fdba35f981b47800019e7a9b306234447e844474c086990d950c9f360e),(4,0x201101001660,0x650b36db64823cc0c66a4edb01fe4043e3000455b40463c388fb3710c00d85ead805518004fda2a),(4,0x111011601301,0x603b0e238f4043daa03fcc0b939fb6db249739808d71a2b8c0ce3a300037ce869837ef600dd0c242767d8e),(4,0x21611311211,0x24da916980b5b0829120f9b13602d2fdcb280618bc0032f9b1c61d53b600a6a00ed58b3600c00ef0f16),(4,0x621321221121,0x4de3c6c00432f21cadb60004b47a33603b3300042ce8d50c509800dffb40ecd80125f0001a1711b00de8e94f113e8db0000ab5ee6b573c501fe),(4,0x331231131031,0x42798000f5df3581d9d300015e347596f9f801014d8b10d8006707fd103867c80000853e830002402ffb203fcc0dd17be2481d9e9a3c6),(4,0x261161061631,0x1b6f48814856f381e50d8bb6c0601fed8022ee425b4523e7800520b434d85893964370755d0c5e),(4,0x102002661361,0x6081cdb00871b069b00b57d0ab6db6a9a09058e48002360981773c002af7e260249da0c6),(4,0x12602302202,0xc3eaef40086db24cea7dc6db503432c634074c02c9f841a9b013fe86986f53f00015cbccc2039e00148dd81a),(4,0x612312212112,0x240b0193c06eab35014a0c04ee2e9e600dfbf6d8a4c6e4f61a408cd9804fda0a86c01907d92),(4,0x322222122022,0x6dba330fd98097e0f68a300b547a099983bba18c08a98882d1d886d8a),(4,0x232132032622,0x1b6cdc800245d15d43606041a6000b039076469e6d4e98b24f9790026d8ad20dd1cc549fc00216f57e),(4,0x162062632332,0xd80c3b5d02403dd9f6a8329c86d92c08b4d1fb4db155910dc46081dca2b4601086c000641a0b60429d80017ef208e),(4,0x3662362262,0xda05ffbc198534360007e47fa4d8004a33c18e80f8004d6f7e8c02e0ec009503411105a36c5b6d91b733472060081f98a),(4,0x603303203103,0x80bd09d38db0006929e8c1e2e8c0db0f42be000247684c8db664efb8789506d800896f07ca2b980237f9f5271e8031b4ff92),(4,0x313213113013,0x14362b06db3730c91b9d266cabb9d359020c36d81440ca047e6dbf4d80625f7a2),(4,0x223123023613,0x30d8035227a20866fa1191b60003edf110007a33d536c000f3ff5500f47e82e211b5efce140c0035a1f6e),(4,0x133033623323,0x1b04aabe8236c000cc97839002222f61501807663721a9802c0da0232000c71fca4002540f84a120054c49a84a),(4,0x63633333233,0x70dd2c5d216c22a9c0038d6101330102618046c0bc3800acb4b40800007e3dda36d832016a990dd40adcf9819a),(4,0x663363263163,0x20007d6ff1364d285800336bbde4dbb340098806f8025e37e06c097ec2014db00e84d8a360a6580ae),(4,0x306206106006,0xc3512a118a4ffac00be18408200200748093600263feac22f86001087ccf901f6b60109678e806),(4,0x216116016606,0xd91aaf660fc4479d45d293610a257429b6763ec650026d9992e5733b2354cc222c003a3f50600704f8002727619e),(4,0x126026616316,0x36fcc04c54fbd66db042069f47319ef8884d800e6f4c661b6cf20001d2f82),(4,0x36626326226,0x436e4602849ee54df1d02f37ce866f89402de11a31b3bf91c000a1761d3681875780010a343303c1f402),(4,0x636336236136,0x1000eab41360192b681d121af43936081800011f7f11645cfdd286c8d8046ee07e),(4,0x366266166066,0x303486d19181ad5ef936c00c895ec404687bd460c036eeb60cc10679e2627887000adbfd012218a),(1,0x666,0x4db6e88c04f07f201a)]),(3745416,[(4,0x300200100000,0x6db70280a6d87ce2f980c1a2cf395a7a18b0c017d3436c07fbb5014c0f3475804c0de01549c82a),(4,0x210110010600,0x1081bc61f9061886286b9a00bdfb42301207b6621b00113fd081204b4f4c29137b74dba),(4,0x120020610310,0x120d942d6d8260b57f6d16c00a1d79a4c0c137a87980e27db44ced59800fa3c83860c0001387d2),(4,0x30620320220,0xa06dc1b044de6e8169d1819c7cdb94db704608bbd9a600cf7d10580009217f2),(4,0x630330230130,0x1a17cdb03282a68086c00e430288ca0a5b6d4c0bdd800da7a3528197fe60d4506dc3e),(4,0x360260160060,0x9fd90d8db6c027d7fe2c21a1b6c534a046c35443f1ce92024b4d78a9b76),(4,0x201101001660,0x36c01f81ed31db6c314962e8cb2008e9ea066d8005737ca20009b0f8189f9c0106e848800335bfc20006b01f46),(4,0x111011601301,0xc0e4cec0cd8006a1f926080d1723cdb0467fa0002391fe6db02517f4c4db0022347c5b0c28775a862),(4,0x21611311211,0x180802b3c930016f7e8ea1b000989fa88769b6f13003162bd536d8188f65800481dae),(4,0x621321221121,0x302ce961031801fa30000bf76294c00134ff0205148d856781333be0680491fb0650015e67db07600ed5d12e),(4,0x331231131031,0x21800ab5e8b24c86daa46c055d9a2181a03cdc24cd4305dde7d069a439820323e6c1a),(4,0x261161061631,0x13af0004b03d0d8002011e4d8fe69b4086db648c0375e5f4b0c5b600212e7493d360013079a),(4,0x102002661361,0x201843d006db68e20d30131f8000da2f9a0abde00c998f4446d91b6c258815d8f4706cd61532e62e),(4,0x12602302202,0x1a0c0070d6f9ac2f3c300073d74e66db7c6c00879f66a86006aded8db6ceedb7d3120c4c9a80ac04bdc82a),(4,0x612312212112,0x4281320603358eb06260362e8f11826066b1d2499a66b1c004ebe6049396),(4,0x322222122022,0xd802a8df3201044ef869b0296f000da3b024000e0878a6d88434726000871ec6db2),(4,0x232132032622,0xdb76cdb6d826d92c213c866986edc8d80053dffd36002997e16593d6003833b9d1b0024b5f8a),(4,0x162062632332,0x3600618ff1233e1e676839241b23664a9e0012d7082587dd601463406167fb6c1c2a6686a6da2),(4,0x3662362262,0x100ba41d00741cdb75b128bbdc058cf21b6c5e204a96e1068dbfdb1437dd0048ae17bbef4de4300223f7442),(4,0x603303203103,0xd00469f9019b1ff28c00137bd81310db62c8dba6c00169fc1b000e6bf8a104f5b2812),(4,0x313213113013,0x311b1e00483ee646c029c1d10212361f3b9c0005d5d8108d19b0001bc7da4300a69ed0624dc241b14bcc9e),(4,0x223123023613,0x1b000baf3d8b4f906f149b60d068353286d30010ebe803703f4a9ba0a4c010798fc9b00247746a),(4,0x133033623323,0x6a0000eafc4c0049af04db0068d6969b62b605a8741301f6bdbb4465e86e140041ee0001127c2),(4,0x63633333233,0x61ab1a3f2002c73d9a3967b27f3ee9b0620149f3a7a10c079bbfd8d030d03e506bcdd818597600061269a13139b2),(4,0x663363263163,0x659d8f36000469e49812afd871b729b6d8bd4376208ccd8de031bdaa),(4,0x306206106006,0x866d0018a2ef04800490bdfad8009d7cda823746d80566cec1b4da2797c2600679d812),(4,0x216116016606,0x31391cd1f4db24d400023bef23613a2d0d43d30234b90d30049dedd6db001837d1b007d47412),(4,0x126026616316,0x18f2fe00429e415db6d9086db2db669b60091079330297660001c9e84edb0bb88b3a0a9aa),(4,0x36626326226,0x30690c86c6d808703d814d80d7dc00159688a303f4b4061000cf6efab60d997a0d3290ac006a3b14c8c00487792),(4,0x636336236136,0x4db66d800311f54d803c9fd42562b11ec0536d9320109f40000983fd26c93001008f76),(4,0x366266166066,0x100016a9e6a1b084587414203e666db14db12ccdf1a79b06ca79034db030fd770010a3c862),(1,0x666,0x300e6f46ae80021a7b2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(3843720,[]),(3786376,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
set_option maxRecDepth 50000 in
def c10rows : List ExplicitEntry := (((c10g0 ++ c10g1) ++ (c10g2 ++ c10g3)) ++ ((c10g4 ++ c10g5) ++ (c10g6 ++ (c10g7 ++ c10g8))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 19)
    (selected : c10mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1)
    (hrange : 6140110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=9) (cut:=7) (depth:=3)
    (prefMode:=c10pref) (by decide) c10rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c10g0ok c10g1ok) (goodAppend c10g2ok c10g3ok)) (goodAppend (goodAppend c10g4ok c10g5ok) (goodAppend c10g6ok (goodAppend c10g7ok c10g8ok)))) hp hl selected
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
      have hb₁ : 6140110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6140110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6140110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6140110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6140110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6140110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6140110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6140110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6140110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6140110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using hcount) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H3_R1_H2_R1.H4 := CryptPrime.PacketNew.excluded
