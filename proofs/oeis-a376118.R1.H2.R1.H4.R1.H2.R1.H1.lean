import OMAReductions.R_oeis_a376118_R1_H2_R1_H4_R1_H2_R1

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

def c1mode (k : ℕ) : Bool := decide (6 ≤ k)
def c1pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ ((Nat.ofDigits 10 t) < 2533200))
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
    (hmod : (signature ((Nat.digits 10 p).take 1)).sum % 2 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 2533200) : p ∈ ([] : List Nat) := by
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

def c2mode (k : ℕ) : Bool := decide (6 ≤ k)
def c2pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ ((Nat.ofDigits 10 t) < 2533200))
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
    (hmod : (signature ((Nat.digits 10 p).take 2)).sum % 2 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 2533200) : p ∈ ([] : List Nat) := by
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

def c3mode (k : ℕ) : Bool := decide (6 ≤ k)
def c3pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ ((Nat.ofDigits 10 t) < 2533200))
def c3valid := explicitValid trial [] c3mode 3 0
theorem c3good (xs : List ExplicitEntry) (h : xs.all c3valid = true := by
  simp only [List.all_cons,List.all_nil,c3valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c3valid e = true := List.all_eq_true.mp h
abbrev c3g0 : List ExplicitEntry := [(520,[]),(648,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c3g0ok : ∀ e ∈ c3g0, c3valid e = true := c3good c3g0
set_option maxRecDepth 50000 in
def c3rows : List ExplicitEntry := c3g0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c3cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 5)
    (selected : c3mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 3)).sum % 2 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 2533200) : p ∈ ([] : List Nat) := by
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

def c4mode (k : ℕ) : Bool := decide (6 ≤ k)
def c4pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ ((Nat.ofDigits 10 t) < 2533200))
def c4valid := explicitValid trial [] c4mode 4 0
theorem c4good (xs : List ExplicitEntry) (h : xs.all c4valid = true := by
  simp only [List.all_cons,List.all_nil,c4valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c4valid e = true := List.all_eq_true.mp h
abbrev c4g0 : List ExplicitEntry := [(5632,[]),(5760,[]),(4104,[]),(4680,[]),(5704,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c4g0ok : ∀ e ∈ c4g0, c4valid e = true := c4good c4g0
abbrev c4g1 : List ExplicitEntry := [(4232,[]),(5256,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c4g1ok : ∀ e ∈ c4g1, c4valid e = true := c4good c4g1
set_option maxRecDepth 50000 in
def c4rows : List ExplicitEntry := (c4g0 ++ c4g1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c4cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 7)
    (selected : c4mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 4)).sum % 2 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 2533200) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=3) (cut:=4) (depth:=0)
    (prefMode:=c4pref) (by decide) c4rows (by decide +kernel) (goodAppend c4g0ok c4g1ok) hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 4 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

def c5mode (k : ℕ) : Bool := decide (6 ≤ k)
def c5pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ ((Nat.ofDigits 10 t) < 2533200))
def c5valid := explicitValid trial [] c5mode 5 0
theorem c5good (xs : List ExplicitEntry) (h : xs.all c5valid = true := by
  simp only [List.all_cons,List.all_nil,c5valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c5valid e = true := List.all_eq_true.mp h
abbrev c5g0 : List ExplicitEntry := [(34304,[]),(50688,[]),(34432,[]),(42624,[]),(50816,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g0ok : ∀ e ∈ c5g0, c5valid e = true := c5good c5g0
abbrev c5g1 : List ExplicitEntry := [(32776,[]),(49160,[]),(37384,[]),(38408,[]),(46600,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g1ok : ∀ e ∈ c5g1, c5valid e = true := c5good c5g1
abbrev c5g2 : List ExplicitEntry := [(36936,[]),(33352,[]),(49736,[]),(34376,[]),(50760,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g2ok : ∀ e ∈ c5g2, c5valid e = true := c5good c5g2
abbrev c5g3 : List ExplicitEntry := [(32904,[]),(41096,[]),(49288,[]),(37512,[]),(33928,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g3ok : ∀ e ∈ c5g3, c5valid e = true := c5good c5g3
abbrev c5g4 : List ExplicitEntry := [(42120,[]),(50312,[]),(38536,[]),(46728,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g4ok : ∀ e ∈ c5g4, c5valid e = true := c5good c5g4
set_option maxRecDepth 50000 in
def c5rows : List ExplicitEntry := ((c5g0 ++ c5g1) ++ (c5g2 ++ (c5g3 ++ c5g4)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 9)
    (selected : c5mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 5)).sum % 2 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 2533200) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=4) (cut:=5) (depth:=0)
    (prefMode:=c5pref) (by decide) c5rows (by decide +kernel) (goodAppend (goodAppend c5g0ok c5g1ok) (goodAppend c5g2ok (goodAppend c5g3ok c5g4ok))) hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 5 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

def c6mode (k : ℕ) : Bool := decide (6 ≤ k)
def c6pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ ((Nat.ofDigits 10 t) < 2533200))
def c6valid := explicitValid trial [] c6mode 6 0
theorem c6good (xs : List ExplicitEntry) (h : xs.all c6valid = true := by
  simp only [List.all_cons,List.all_nil,c6valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c6valid e = true := List.all_eq_true.mp h
abbrev c6g0 : List ExplicitEntry := [(425984,[]),(442368,[]),(263680,[]),(374272,[]),(439808,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g0ok : ∀ e ∈ c6g0, c6valid e = true := c6good c6g0
abbrev c6g1 : List ExplicitEntry := [(280064,[]),(411136,[]),(426112,[]),(434304,[]),(442496,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g1ok : ∀ e ∈ c6g1, c6valid e = true := c6good c6g1
abbrev c6g2 : List ExplicitEntry := [(427136,[]),(435328,[]),(443520,[]),(263808,[]),(329344,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g2ok : ∀ e ∈ c6g2, c6valid e = true := c6good c6g2
abbrev c6g3 : List ExplicitEntry := [(272000,[]),(337536,[]),(374400,[]),(439936,[]),(280192,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g3ok : ∀ e ∈ c6g3, c6valid e = true := c6good c6g3
abbrev c6g4 : List ExplicitEntry := [(345728,[]),(411264,[]),(262152,[]),(299016,[]),(430088,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g4ok : ∀ e ∈ c6g4, c6valid e = true := c6good c6g4
abbrev c6g5 : List ExplicitEntry := [(278536,[]),(409608,[]),(295432,[]),(426504,[]),(266760,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g5ok : ∀ e ∈ c6g5, c6valid e = true := c6good c6g5
abbrev c6g6 : List ExplicitEntry := [(311816,[]),(442888,[]),(296456,[]),(361992,[]),(427528,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g6ok : ∀ e ∈ c6g6, c6valid e = true := c6good c6g6
abbrev c6g7 : List ExplicitEntry := [(267784,[]),(275976,[]),(312840,[]),(378376,[]),(443912,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g7ok : ∀ e ∈ c6g7, c6valid e = true := c6good c6g7
abbrev c6g8 : List ExplicitEntry := [(294984,[]),(426056,[]),(266312,[]),(311368,[]),(442440,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g8ok : ∀ e ∈ c6g8, c6valid e = true := c6good c6g8
abbrev c6g9 : List ExplicitEntry := [(262728,[]),(299592,[]),(430664,[]),(279112,[]),(410184,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g9ok : ∀ e ∈ c6g9, c6valid e = true := c6good c6g9
abbrev c6g10 : List ExplicitEntry := [(263752,[]),(300616,[]),(366152,[]),(431688,[]),(308808,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g10ok : ∀ e ∈ c6g10, c6valid e = true := c6good c6g10
abbrev c6g11 : List ExplicitEntry := [(374344,[]),(439880,[]),(280136,[]),(411208,[]),(262280,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g11ok : ∀ e ∈ c6g11, c6valid e = true := c6good c6g11
abbrev c6g12 : List ExplicitEntry := [(327816,[]),(299144,[]),(430216,[]),(270472,[]),(336008,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g12ok : ∀ e ∈ c6g12, c6valid e = true := c6good c6g12
abbrev c6g13 : List ExplicitEntry := [(278664,[]),(344200,[]),(409736,[]),(295560,[]),(426632,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g13ok : ∀ e ∈ c6g13, c6valid e = true := c6good c6g13
abbrev c6g14 : List ExplicitEntry := [(266888,[]),(332424,[]),(303752,[]),(434824,[]),(311944,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g14ok : ∀ e ∈ c6g14, c6valid e = true := c6good c6g14
abbrev c6g15 : List ExplicitEntry := [(443016,[]),(263304,[]),(328840,[]),(300168,[]),(431240,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g15ok : ∀ e ∈ c6g15, c6valid e = true := c6good c6g15
abbrev c6g16 : List ExplicitEntry := [(271496,[]),(337032,[]),(279688,[]),(345224,[]),(410760,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g16ok : ∀ e ∈ c6g16, c6valid e = true := c6good c6g16
abbrev c6g17 : List ExplicitEntry := [(296584,[]),(362120,[]),(427656,[]),(267912,[]),(333448,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g17ok : ∀ e ∈ c6g17, c6valid e = true := c6good c6g17
abbrev c6g18 : List ExplicitEntry := [(304776,[]),(370312,[]),(435848,[]),(276104,[]),(341640,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g18ok : ∀ e ∈ c6g18, c6valid e = true := c6good c6g18
abbrev c6g19 : List ExplicitEntry := [(312968,[]),(378504,[]),(444040,[(1,0x0,0x6c0dd2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g19ok : ∀ e ∈ c6g19, c6valid e = true := c6good c6g19
set_option maxRecDepth 50000 in
def c6rows : List ExplicitEntry := ((((c6g0 ++ c6g1) ++ (c6g2 ++ (c6g3 ++ c6g4))) ++ ((c6g5 ++ c6g6) ++ (c6g7 ++ (c6g8 ++ c6g9)))) ++ (((c6g10 ++ c6g11) ++ (c6g12 ++ (c6g13 ++ c6g14))) ++ ((c6g15 ++ c6g16) ++ (c6g17 ++ (c6g18 ++ c6g19)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 11)
    (selected : c6mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 6)).sum % 2 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 2533200) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=5) (cut:=6) (depth:=0)
    (prefMode:=c6pref) (by decide) c6rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c6g0ok c6g1ok) (goodAppend c6g2ok (goodAppend c6g3ok c6g4ok))) (goodAppend (goodAppend c6g5ok c6g6ok) (goodAppend c6g7ok (goodAppend c6g8ok c6g9ok)))) (goodAppend (goodAppend (goodAppend c6g10ok c6g11ok) (goodAppend c6g12ok (goodAppend c6g13ok c6g14ok))) (goodAppend (goodAppend c6g15ok c6g16ok) (goodAppend c6g17ok (goodAppend c6g18ok c6g19ok))))) hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 6 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

def c7mode (k : ℕ) : Bool := decide (6 ≤ k)
def c7pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ ((Nat.ofDigits 10 t) < 2533200))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(2260992,[]),(2277376,[]),(2098688,[]),(2209280,[]),(2274816,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(2115072,[]),(2246144,[]),(2261120,[]),(2785408,[]),(2269312,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(2793600,[]),(2277504,[]),(2262144,[]),(2786432,[]),(2270336,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(2794624,[]),(2278528,[]),(2098816,[]),(2623104,[]),(2164352,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(2688640,[]),(2107008,[]),(2631296,[]),(2172544,[]),(2696832,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(2209408,[]),(2733696,[]),(2274944,[]),(2115200,[]),(2639488,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(2180736,[]),(2705024,[]),(2246272,[]),(2770560,[]),(2097160,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(2392072,[]),(2523144,[]),(2363400,[]),(2134024,[]),(2265096,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(2113544,[]),(2408456,[]),(2244616,[]),(2539528,[]),(2359816,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List ExplicitEntry := [(2130440,[]),(2261512,[]),(2101768,[]),(2396680,[]),(2527752,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
abbrev c7g10 : List ExplicitEntry := [(2376200,[]),(2146824,[]),(2507272,[]),(2277896,[]),(2360840,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g10ok : ∀ e ∈ c7g10, c7valid e = true := c7good c7g10
abbrev c7g11 : List ExplicitEntry := [(2131464,[]),(2197000,[]),(2262536,[]),(2102792,[]),(2397704,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g11ok : ∀ e ∈ c7g11, c7valid e = true := c7good c7g11
abbrev c7g12 : List ExplicitEntry := [(2463240,[]),(2528776,[]),(2110984,[]),(2405896,[]),(2471432,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g12ok : ∀ e ∈ c7g12, c7valid e = true := c7good c7g12
abbrev c7g13 : List ExplicitEntry := [(2536968,[]),(2377224,[]),(2147848,[]),(2213384,[]),(2508296,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g13ok : ∀ e ∈ c7g13, c7valid e = true := c7good c7g13
abbrev c7g14 : List ExplicitEntry := [(2278920,[]),(2359368,[]),(2129992,[]),(2261064,[]),(2101320,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g14ok : ∀ e ∈ c7g14, c7valid e = true := c7good c7g14
abbrev c7g15 : List ExplicitEntry := [(2396232,[]),(2527304,[]),(2375752,[]),(2146376,[]),(2506824,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g15ok : ∀ e ∈ c7g15, c7valid e = true := c7good c7g15
abbrev c7g16 : List ExplicitEntry := [(2277448,[]),(2097736,[]),(2392648,[]),(2523720,[]),(2363976,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g16ok : ∀ e ∈ c7g16, c7valid e = true := c7good c7g16
abbrev c7g17 : List ExplicitEntry := [(2134600,[]),(2265672,[]),(2114120,[]),(2409032,[]),(2245192,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g17ok : ∀ e ∈ c7g17, c7valid e = true := c7good c7g17
abbrev c7g18 : List ExplicitEntry := [(2540104,[]),(2098760,[]),(2393672,[]),(2459208,[]),(2524744,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g18ok : ∀ e ∈ c7g18, c7valid e = true := c7good c7g18
abbrev c7g19 : List ExplicitEntry := [(2365000,[]),(2135624,[]),(2201160,[]),(2266696,[]),(2373192,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g19ok : ∀ e ∈ c7g19, c7valid e = true := c7good c7g19
abbrev c7g20 : List ExplicitEntry := [(2143816,[]),(2209352,[]),(2274888,[]),(2115144,[]),(2410056,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g20ok : ∀ e ∈ c7g20, c7valid e = true := c7good c7g20
abbrev c7g21 : List ExplicitEntry := [(2475592,[]),(2246216,[]),(2541128,[]),(2097288,[]),(2621576,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g21ok : ∀ e ∈ c7g21, c7valid e = true := c7good c7g21
abbrev c7g22 : List ExplicitEntry := [(2392200,[]),(2162824,[]),(2687112,[]),(2523272,[]),(2363528,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g22ok : ∀ e ∈ c7g22, c7valid e = true := c7good c7g22
abbrev c7g23 : List ExplicitEntry := [(2134152,[]),(2658440,[]),(2429064,[]),(2265224,[]),(2789512,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g23ok : ∀ e ∈ c7g23, c7valid e = true := c7good c7g23
abbrev c7g24 : List ExplicitEntry := [(2105480,[]),(2629768,[]),(2400392,[]),(2171016,[]),(2695304,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g24ok : ∀ e ∈ c7g24, c7valid e = true := c7good c7g24
abbrev c7g25 : List ExplicitEntry := [(2531464,[]),(2113672,[]),(2637960,[]),(2408584,[]),(2179208,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g25ok : ∀ e ∈ c7g25, c7valid e = true := c7good c7g25
abbrev c7g26 : List ExplicitEntry := [(2703496,[]),(2244744,[]),(2769032,[]),(2539656,[]),(2359944,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g26ok : ∀ e ∈ c7g26, c7valid e = true := c7good c7g26
abbrev c7g27 : List ExplicitEntry := [(2130568,[]),(2654856,[]),(2425480,[]),(2261640,[]),(2785928,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g27ok : ∀ e ∈ c7g27, c7valid e = true := c7good c7g27
abbrev c7g28 : List ExplicitEntry := [(2101896,[]),(2626184,[]),(2396808,[]),(2167432,[]),(2691720,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g28ok : ∀ e ∈ c7g28, c7valid e = true := c7good c7g28
abbrev c7g29 : List ExplicitEntry := [(2527880,[]),(2368136,[]),(2138760,[]),(2663048,[]),(2433672,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g29ok : ∀ e ∈ c7g29, c7valid e = true := c7good c7g29
abbrev c7g30 : List ExplicitEntry := [(2269832,[]),(2794120,[]),(2376328,[]),(2146952,[]),(2671240,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g30ok : ∀ e ∈ c7g30, c7valid e = true := c7good c7g30
abbrev c7g31 : List ExplicitEntry := [(2441864,[]),(2507400,[]),(2278024,[]),(2098312,[]),(2622600,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g31ok : ∀ e ∈ c7g31, c7valid e = true := c7good c7g31
abbrev c7g32 : List ExplicitEntry := [(2393224,[]),(2163848,[]),(2688136,[]),(2524296,[]),(2364552,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g32ok : ∀ e ∈ c7g32, c7valid e = true := c7good c7g32
abbrev c7g33 : List ExplicitEntry := [(2135176,[]),(2659464,[]),(2430088,[]),(2266248,[]),(2790536,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g33ok : ∀ e ∈ c7g33, c7valid e = true := c7good c7g33
abbrev c7g34 : List ExplicitEntry := [(2106504,[]),(2630792,[]),(2401416,[]),(2172040,[]),(2696328,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g34ok : ∀ e ∈ c7g34, c7valid e = true := c7good c7g34
abbrev c7g35 : List ExplicitEntry := [(2532488,[]),(2114696,[]),(2638984,[]),(2409608,[]),(2180232,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g35ok : ∀ e ∈ c7g35, c7valid e = true := c7good c7g35
abbrev c7g36 : List ExplicitEntry := [(2704520,[]),(2245768,[]),(2770056,[]),(2540680,[]),(2360968,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g36ok : ∀ e ∈ c7g36, c7valid e = true := c7good c7g36
abbrev c7g37 : List ExplicitEntry := [(2131592,[]),(2655880,[]),(2426504,[]),(2197128,[]),(2721416,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g37ok : ∀ e ∈ c7g37, c7valid e = true := c7good c7g37
abbrev c7g38 : List ExplicitEntry := [(2262664,[]),(2786952,[]),(2102920,[]),(2627208,[]),(2397832,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g38ok : ∀ e ∈ c7g38, c7valid e = true := c7good c7g38
abbrev c7g39 : List ExplicitEntry := [(2168456,[]),(2692744,[]),(2463368,[]),(2528904,[]),(2369160,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g39ok : ∀ e ∈ c7g39, c7valid e = true := c7good c7g39
abbrev c7g40 : List ExplicitEntry := [(2139784,[]),(2664072,[]),(2434696,[]),(2205320,[]),(2729608,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g40ok : ∀ e ∈ c7g40, c7valid e = true := c7good c7g40
abbrev c7g41 : List ExplicitEntry := [(2270856,[]),(2795144,[]),(2111112,[]),(2635400,[]),(2406024,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g41ok : ∀ e ∈ c7g41, c7valid e = true := c7good c7g41
abbrev c7g42 : List ExplicitEntry := [(2176648,[]),(2700936,[]),(2471560,[]),(2537096,[]),(2377352,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g42ok : ∀ e ∈ c7g42, c7valid e = true := c7good c7g42
abbrev c7g43 : List ExplicitEntry := [(2147976,[]),(2672264,[]),(2442888,[]),(2213512,[]),(2737800,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g43ok : ∀ e ∈ c7g43, c7valid e = true := c7good c7g43
abbrev c7g44 : List ExplicitEntry := [(2508424,[]),(2279048,[(1,0x0,0x1960011b2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g44ok : ∀ e ∈ c7g44, c7valid e = true := c7good c7g44
set_option maxRecDepth 50000 in
def c7rows : List ExplicitEntry := (((((c7g0 ++ c7g1) ++ (c7g2 ++ (c7g3 ++ c7g4))) ++ ((c7g5 ++ (c7g6 ++ c7g7)) ++ (c7g8 ++ (c7g9 ++ c7g10)))) ++ (((c7g11 ++ c7g12) ++ (c7g13 ++ (c7g14 ++ c7g15))) ++ ((c7g16 ++ (c7g17 ++ c7g18)) ++ (c7g19 ++ (c7g20 ++ c7g21))))) ++ ((((c7g22 ++ c7g23) ++ (c7g24 ++ (c7g25 ++ c7g26))) ++ ((c7g27 ++ (c7g28 ++ c7g29)) ++ (c7g30 ++ (c7g31 ++ c7g32)))) ++ (((c7g33 ++ (c7g34 ++ c7g35)) ++ (c7g36 ++ (c7g37 ++ c7g38))) ++ ((c7g39 ++ (c7g40 ++ c7g41)) ++ (c7g42 ++ (c7g43 ++ c7g44))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 13)
    (selected : c7mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2533200) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=6) (cut:=7) (depth:=0)
    (prefMode:=c7pref) (by decide) c7rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend c7g0ok c7g1ok) (goodAppend c7g2ok (goodAppend c7g3ok c7g4ok))) (goodAppend (goodAppend c7g5ok (goodAppend c7g6ok c7g7ok)) (goodAppend c7g8ok (goodAppend c7g9ok c7g10ok)))) (goodAppend (goodAppend (goodAppend c7g11ok c7g12ok) (goodAppend c7g13ok (goodAppend c7g14ok c7g15ok))) (goodAppend (goodAppend c7g16ok (goodAppend c7g17ok c7g18ok)) (goodAppend c7g19ok (goodAppend c7g20ok c7g21ok))))) (goodAppend (goodAppend (goodAppend (goodAppend c7g22ok c7g23ok) (goodAppend c7g24ok (goodAppend c7g25ok c7g26ok))) (goodAppend (goodAppend c7g27ok (goodAppend c7g28ok c7g29ok)) (goodAppend c7g30ok (goodAppend c7g31ok c7g32ok)))) (goodAppend (goodAppend (goodAppend c7g33ok (goodAppend c7g34ok c7g35ok)) (goodAppend c7g36ok (goodAppend c7g37ok c7g38ok))) (goodAppend (goodAppend c7g39ok (goodAppend c7g40ok c7g41ok)) (goodAppend c7g42ok (goodAppend c7g43ok c7g44ok)))))) hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 7 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

def c8mode (k : ℕ) : Bool := decide (6 ≤ k)
def c8pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ ((Nat.ofDigits 10 t) < 2533200))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(2260992,[]),(2277376,[]),(2098688,[]),(2209280,[]),(2274816,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(2115072,[]),(2246144,[]),(2261120,[]),(2785408,[]),(2269312,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(2793600,[]),(2277504,[]),(2262144,[]),(2786432,[]),(2270336,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(2794624,[]),(2278528,[]),(2098816,[]),(2623104,[]),(2164352,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(2688640,[]),(2107008,[]),(2631296,[]),(2172544,[]),(2696832,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(2209408,[]),(2733696,[]),(2274944,[]),(2115200,[]),(2639488,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(2180736,[]),(2705024,[]),(2246272,[]),(2770560,[]),(2097160,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(2392072,[]),(2523144,[]),(2363400,[]),(2134024,[]),(2265096,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(2113544,[]),(2408456,[]),(2244616,[]),(2539528,[]),(2359816,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List ExplicitEntry := [(2130440,[]),(2261512,[]),(2101768,[]),(2396680,[]),(2527752,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
abbrev c8g10 : List ExplicitEntry := [(2376200,[]),(2146824,[]),(2507272,[]),(2277896,[]),(2360840,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g10ok : ∀ e ∈ c8g10, c8valid e = true := c8good c8g10
abbrev c8g11 : List ExplicitEntry := [(2131464,[]),(2197000,[]),(2262536,[]),(2102792,[]),(2397704,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g11ok : ∀ e ∈ c8g11, c8valid e = true := c8good c8g11
abbrev c8g12 : List ExplicitEntry := [(2463240,[]),(2528776,[]),(2110984,[]),(2405896,[]),(2471432,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g12ok : ∀ e ∈ c8g12, c8valid e = true := c8good c8g12
abbrev c8g13 : List ExplicitEntry := [(2536968,[]),(2377224,[]),(2147848,[]),(2213384,[]),(2508296,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g13ok : ∀ e ∈ c8g13, c8valid e = true := c8good c8g13
abbrev c8g14 : List ExplicitEntry := [(2278920,[(1,0x7,0x120de1038bf42)]),(2359368,[]),(2129992,[]),(2261064,[]),(2101320,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g14ok : ∀ e ∈ c8g14, c8valid e = true := c8good c8g14
abbrev c8g15 : List ExplicitEntry := [(2396232,[]),(2527304,[]),(2375752,[]),(2146376,[]),(2506824,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g15ok : ∀ e ∈ c8g15, c8valid e = true := c8good c8g15
abbrev c8g16 : List ExplicitEntry := [(2277448,[]),(2097736,[]),(2392648,[]),(2523720,[]),(2363976,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g16ok : ∀ e ∈ c8g16, c8valid e = true := c8good c8g16
abbrev c8g17 : List ExplicitEntry := [(2134600,[]),(2265672,[]),(2114120,[]),(2409032,[]),(2245192,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g17ok : ∀ e ∈ c8g17, c8valid e = true := c8good c8g17
abbrev c8g18 : List ExplicitEntry := [(2540104,[]),(2098760,[]),(2393672,[]),(2459208,[]),(2524744,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g18ok : ∀ e ∈ c8g18, c8valid e = true := c8good c8g18
abbrev c8g19 : List ExplicitEntry := [(2365000,[]),(2135624,[]),(2201160,[]),(2266696,[]),(2373192,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g19ok : ∀ e ∈ c8g19, c8valid e = true := c8good c8g19
abbrev c8g20 : List ExplicitEntry := [(2143816,[]),(2209352,[]),(2274888,[]),(2115144,[]),(2410056,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g20ok : ∀ e ∈ c8g20, c8valid e = true := c8good c8g20
abbrev c8g21 : List ExplicitEntry := [(2475592,[]),(2246216,[]),(2541128,[(1,0x7,0x10d411018af44a)]),(2097288,[]),(2621576,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g21ok : ∀ e ∈ c8g21, c8valid e = true := c8good c8g21
abbrev c8g22 : List ExplicitEntry := [(2392200,[]),(2162824,[]),(2687112,[]),(2523272,[]),(2363528,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g22ok : ∀ e ∈ c8g22, c8valid e = true := c8good c8g22
abbrev c8g23 : List ExplicitEntry := [(2134152,[]),(2658440,[]),(2429064,[]),(2265224,[]),(2789512,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g23ok : ∀ e ∈ c8g23, c8valid e = true := c8good c8g23
abbrev c8g24 : List ExplicitEntry := [(2105480,[]),(2629768,[]),(2400392,[]),(2171016,[]),(2695304,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g24ok : ∀ e ∈ c8g24, c8valid e = true := c8good c8g24
abbrev c8g25 : List ExplicitEntry := [(2531464,[]),(2113672,[]),(2637960,[]),(2408584,[]),(2179208,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g25ok : ∀ e ∈ c8g25, c8valid e = true := c8good c8g25
abbrev c8g26 : List ExplicitEntry := [(2703496,[]),(2244744,[]),(2769032,[]),(2539656,[(1,0x7,0x8db64283d6)]),(2359944,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g26ok : ∀ e ∈ c8g26, c8valid e = true := c8good c8g26
abbrev c8g27 : List ExplicitEntry := [(2130568,[]),(2654856,[]),(2425480,[]),(2261640,[]),(2785928,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g27ok : ∀ e ∈ c8g27, c8valid e = true := c8good c8g27
abbrev c8g28 : List ExplicitEntry := [(2101896,[]),(2626184,[]),(2396808,[]),(2167432,[]),(2691720,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g28ok : ∀ e ∈ c8g28, c8valid e = true := c8good c8g28
abbrev c8g29 : List ExplicitEntry := [(2527880,[]),(2368136,[]),(2138760,[]),(2663048,[]),(2433672,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g29ok : ∀ e ∈ c8g29, c8valid e = true := c8good c8g29
abbrev c8g30 : List ExplicitEntry := [(2269832,[]),(2794120,[]),(2376328,[]),(2146952,[]),(2671240,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g30ok : ∀ e ∈ c8g30, c8valid e = true := c8good c8g30
abbrev c8g31 : List ExplicitEntry := [(2441864,[]),(2507400,[]),(2278024,[(1,0x7,0x21b236df2)]),(2098312,[]),(2622600,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g31ok : ∀ e ∈ c8g31, c8valid e = true := c8good c8g31
abbrev c8g32 : List ExplicitEntry := [(2393224,[]),(2163848,[]),(2688136,[]),(2524296,[]),(2364552,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g32ok : ∀ e ∈ c8g32, c8valid e = true := c8good c8g32
abbrev c8g33 : List ExplicitEntry := [(2135176,[]),(2659464,[]),(2430088,[]),(2266248,[]),(2790536,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g33ok : ∀ e ∈ c8g33, c8valid e = true := c8good c8g33
abbrev c8g34 : List ExplicitEntry := [(2106504,[]),(2630792,[]),(2401416,[]),(2172040,[]),(2696328,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g34ok : ∀ e ∈ c8g34, c8valid e = true := c8good c8g34
abbrev c8g35 : List ExplicitEntry := [(2532488,[]),(2114696,[]),(2638984,[]),(2409608,[]),(2180232,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g35ok : ∀ e ∈ c8g35, c8valid e = true := c8good c8g35
abbrev c8g36 : List ExplicitEntry := [(2704520,[]),(2245768,[]),(2770056,[]),(2540680,[(1,0x7,0x63da3030099be0e)]),(2360968,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g36ok : ∀ e ∈ c8g36, c8valid e = true := c8good c8g36
abbrev c8g37 : List ExplicitEntry := [(2131592,[]),(2655880,[]),(2426504,[]),(2197128,[]),(2721416,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g37ok : ∀ e ∈ c8g37, c8valid e = true := c8good c8g37
abbrev c8g38 : List ExplicitEntry := [(2262664,[(1,0x7,0xb060560f9930374e)]),(2786952,[(1,0x7,0x4c1ceaec2b26a)]),(2102920,[]),(2627208,[]),(2397832,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g38ok : ∀ e ∈ c8g38, c8valid e = true := c8good c8g38
abbrev c8g39 : List ExplicitEntry := [(2168456,[]),(2692744,[]),(2463368,[]),(2528904,[(1,0x7,0x30cd065031100104a)]),(2369160,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g39ok : ∀ e ∈ c8g39, c8valid e = true := c8good c8g39
abbrev c8g40 : List ExplicitEntry := [(2139784,[]),(2664072,[]),(2434696,[]),(2205320,[]),(2729608,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g40ok : ∀ e ∈ c8g40, c8valid e = true := c8good c8g40
abbrev c8g41 : List ExplicitEntry := [(2270856,[(1,0x7,0xc457ba206182)]),(2795144,[(1,0x7,0x50f2069a822)]),(2111112,[]),(2635400,[]),(2406024,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g41ok : ∀ e ∈ c8g41, c8valid e = true := c8good c8g41
abbrev c8g42 : List ExplicitEntry := [(2176648,[]),(2700936,[]),(2471560,[]),(2537096,[(1,0x7,0x136424575066)]),(2377352,[(1,0x7,0x187dcd9c3fba72)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g42ok : ∀ e ∈ c8g42, c8valid e = true := c8good c8g42
abbrev c8g43 : List ExplicitEntry := [(2147976,[(1,0x7,0xc4e6d012218a)]),(2672264,[(1,0x7,0xc20aba58c1b2)]),(2442888,[(1,0x7,0x1363085f6c4a)]),(2213512,[(1,0x7,0x80a6a04906d8a)]),(2737800,[(1,0x7,0x36d8aae9a812)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g43ok : ∀ e ∈ c8g43, c8valid e = true := c8good c8g43
abbrev c8g44 : List ExplicitEntry := [(2508424,[(1,0x7,0x36d9a50ba12)]),(2279048,[(4,0x3210,0xdaa6c5a41badca65047db44c0fc6989c2),(3,0x754,0x60808880cde66252d084a5b029a7d0a9827c2f36)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g44ok : ∀ e ∈ c8g44, c8valid e = true := c8good c8g44
set_option maxRecDepth 50000 in
def c8rows : List ExplicitEntry := (((((c8g0 ++ c8g1) ++ (c8g2 ++ (c8g3 ++ c8g4))) ++ ((c8g5 ++ (c8g6 ++ c8g7)) ++ (c8g8 ++ (c8g9 ++ c8g10)))) ++ (((c8g11 ++ c8g12) ++ (c8g13 ++ (c8g14 ++ c8g15))) ++ ((c8g16 ++ (c8g17 ++ c8g18)) ++ (c8g19 ++ (c8g20 ++ c8g21))))) ++ ((((c8g22 ++ c8g23) ++ (c8g24 ++ (c8g25 ++ c8g26))) ++ ((c8g27 ++ (c8g28 ++ c8g29)) ++ (c8g30 ++ (c8g31 ++ c8g32)))) ++ (((c8g33 ++ (c8g34 ++ c8g35)) ++ (c8g36 ++ (c8g37 ++ c8g38))) ++ ((c8g39 ++ (c8g40 ++ c8g41)) ++ (c8g42 ++ (c8g43 ++ c8g44))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 15)
    (selected : c8mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2533200) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=7) (cut:=7) (depth:=1)
    (prefMode:=c8pref) (by decide) c8rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend c8g0ok c8g1ok) (goodAppend c8g2ok (goodAppend c8g3ok c8g4ok))) (goodAppend (goodAppend c8g5ok (goodAppend c8g6ok c8g7ok)) (goodAppend c8g8ok (goodAppend c8g9ok c8g10ok)))) (goodAppend (goodAppend (goodAppend c8g11ok c8g12ok) (goodAppend c8g13ok (goodAppend c8g14ok c8g15ok))) (goodAppend (goodAppend c8g16ok (goodAppend c8g17ok c8g18ok)) (goodAppend c8g19ok (goodAppend c8g20ok c8g21ok))))) (goodAppend (goodAppend (goodAppend (goodAppend c8g22ok c8g23ok) (goodAppend c8g24ok (goodAppend c8g25ok c8g26ok))) (goodAppend (goodAppend c8g27ok (goodAppend c8g28ok c8g29ok)) (goodAppend c8g30ok (goodAppend c8g31ok c8g32ok)))) (goodAppend (goodAppend (goodAppend c8g33ok (goodAppend c8g34ok c8g35ok)) (goodAppend c8g36ok (goodAppend c8g37ok c8g38ok))) (goodAppend (goodAppend c8g39ok (goodAppend c8g40ok c8g41ok)) (goodAppend c8g42ok (goodAppend c8g43ok c8g44ok)))))) hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 7 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

def c9mode (k : ℕ) : Bool := decide (6 ≤ k)
def c9pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ ((Nat.ofDigits 10 t) < 2533200))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(2260992,[]),(2277376,[]),(2098688,[]),(2209280,[]),(2274816,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(2115072,[]),(2246144,[]),(2261120,[]),(2785408,[]),(2269312,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(2793600,[]),(2277504,[(1,0x87,0x44786c18c71a4a)]),(2262144,[]),(2786432,[]),(2270336,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(2794624,[]),(2278528,[(1,0x87,0x8c8cf8016e3e630dacd1fa)]),(2098816,[]),(2623104,[]),(2164352,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(2688640,[]),(2107008,[]),(2631296,[]),(2172544,[]),(2696832,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(2209408,[]),(2733696,[]),(2274944,[(1,0x87,0xe5784001bbabf336c38a79f22)]),(2115200,[(1,0x87,0x402e09a208f98c0039f79a)]),(2639488,[(1,0x87,0x180efc0f84db2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(2180736,[(1,0x87,0x46dd2cb0306)]),(2705024,[(1,0x87,0xf1f693cc91ee4f60e)]),(2246272,[(1,0x87,0x13013af61490037ebf64e)]),(2770560,[(1,0x87,0x1ebb7200026d5e86df2)]),(2097160,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(2392072,[]),(2523144,[]),(2363400,[]),(2134024,[]),(2265096,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(2113544,[]),(2408456,[]),(2244616,[]),(2539528,[(1,0x87,0x644ef502)]),(2359816,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List ExplicitEntry := [(2130440,[]),(2261512,[]),(2101768,[]),(2396680,[]),(2527752,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
abbrev c9g10 : List ExplicitEntry := [(2376200,[]),(2146824,[]),(2507272,[]),(2277896,[(1,0x87,0x645b6f3391fa)]),(2360840,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g10ok : ∀ e ∈ c9g10, c9valid e = true := c9good c9g10
abbrev c9g11 : List ExplicitEntry := [(2131464,[]),(2197000,[]),(2262536,[(1,0x87,0x1b002dc7ead000368f82)]),(2102792,[]),(2397704,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g11ok : ∀ e ∈ c9g11, c9valid e = true := c9good c9g11
abbrev c9g12 : List ExplicitEntry := [(2463240,[]),(2528776,[(1,0x87,0x509ee4a0db56)]),(2110984,[]),(2405896,[]),(2471432,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g12ok : ∀ e ∈ c9g12, c9valid e = true := c9good c9g12
abbrev c9g13 : List ExplicitEntry := [(2536968,[(1,0x87,0x36dbc5830028e7e2)]),(2377224,[(1,0x87,0x411c01d17613000ab2fe6)]),(2147848,[(1,0x87,0x8d801e9fd44024aaf02)]),(2213384,[(1,0x87,0x2605802106c0887f40071df56)]),(2508296,[(1,0x87,0x9bb301faec0a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g13ok : ∀ e ∈ c9g13, c9valid e = true := c9good c9g13
abbrev c9g14 : List ExplicitEntry := [(2278920,[(4,0x84838180,0x8c26b2fb916c043497e96c1bbe47f96081c24b49b0c442029b6fc9d7e41a2),(4,0x37170785,0x160e06bb4ee021443a9ce001fb39c40036cf346d0d801c5f859b00ffa7824a0648d000f31e0e),(4,0x87775747,0x32d4eb30834c9004b817a3b011c5b168d4eb88801131f84a0d800463ee20025af42a)]),(2359368,[]),(2129992,[]),(2261064,[]),(2101320,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g14ok : ∀ e ∈ c9g14, c9valid e = true := c9good c9g14
abbrev c9g15 : List ExplicitEntry := [(2396232,[]),(2527304,[]),(2375752,[]),(2146376,[]),(2506824,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g15ok : ∀ e ∈ c9g15, c9valid e = true := c9good c9g15
abbrev c9g16 : List ExplicitEntry := [(2277448,[(1,0x87,0xd88e97471633809f6d1001e)]),(2097736,[]),(2392648,[]),(2523720,[]),(2363976,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g16ok : ∀ e ∈ c9g16, c9valid e = true := c9good c9g16
abbrev c9g17 : List ExplicitEntry := [(2134600,[]),(2265672,[]),(2114120,[]),(2409032,[]),(2245192,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g17ok : ∀ e ∈ c9g17, c9valid e = true := c9good c9g17
abbrev c9g18 : List ExplicitEntry := [(2540104,[(1,0x87,0x50dbf36dca)]),(2098760,[]),(2393672,[]),(2459208,[]),(2524744,[(1,0x87,0x202264f205264e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g18ok : ∀ e ∈ c9g18, c9valid e = true := c9good c9g18
abbrev c9g19 : List ExplicitEntry := [(2365000,[]),(2135624,[]),(2201160,[]),(2266696,[(1,0x87,0x44fd199143a)]),(2373192,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g19ok : ∀ e ∈ c9g19, c9valid e = true := c9good c9g19
abbrev c9g20 : List ExplicitEntry := [(2143816,[]),(2209352,[]),(2274888,[(1,0x87,0x22813283a)]),(2115144,[(1,0x87,0x3edf6d0571b472e)]),(2410056,[(1,0x87,0x600216c204454bc04c7e806)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g20ok : ∀ e ∈ c9g20, c9valid e = true := c9good c9g20
abbrev c9g21 : List ExplicitEntry := [(2475592,[(1,0x87,0x6db7621b26)]),(2246216,[(1,0x87,0x1bcf5804c201e0f1c85a)]),(2541128,[(4,0x84838180,0x1803887a1008bbdea4c2c345a118e177464c949b72f263bb40e6c0efada7a),(4,0x37170785,0x6dba8f110db248dea1eb7c00d81a4ac2f1b00389d196836c4469a822),(4,0x87775747,0x608c3ecc294d096c01cfbc45035540d81f9001181131dec633621b3980bc6fa85a)]),(2097288,[]),(2621576,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g21ok : ∀ e ∈ c9g21, c9valid e = true := c9good c9g21
abbrev c9g22 : List ExplicitEntry := [(2392200,[]),(2162824,[]),(2687112,[]),(2523272,[(1,0x87,0x1804f0f9a2812)]),(2363528,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g22ok : ∀ e ∈ c9g22, c9valid e = true := c9good c9g22
abbrev c9g23 : List ExplicitEntry := [(2134152,[]),(2658440,[]),(2429064,[]),(2265224,[(1,0x87,0x1a004eb3d0a6d92)]),(2789512,[(1,0x87,0x58002a1686100117bd9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g23ok : ∀ e ∈ c9g23, c9valid e = true := c9good c9g23
abbrev c9g24 : List ExplicitEntry := [(2105480,[]),(2629768,[]),(2400392,[]),(2171016,[]),(2695304,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g24ok : ∀ e ∈ c9g24, c9valid e = true := c9good c9g24
abbrev c9g25 : List ExplicitEntry := [(2531464,[(1,0x87,0x80fa6b6daa)]),(2113672,[(1,0x87,0xd8add7bd8a66dda)]),(2637960,[(1,0x87,0x696d800beafc98d757422)]),(2408584,[(1,0x87,0x409abdbb3280a)]),(2179208,[(1,0x87,0x86c21b36)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g25ok : ∀ e ∈ c9g25, c9valid e = true := c9good c9g25
abbrev c9g26 : List ExplicitEntry := [(2703496,[(1,0x87,0x18e7fba18206017ecfb2)]),(2244744,[(1,0x87,0x1b6177add05201727a52)]),(2769032,[(1,0x87,0x50db2401669a0a)]),(2539656,[(4,0x84828180,0x836d5696c830228ba152c003d434d4099f503421b730081da324cc191255595a32),(4,0x27170785,0x1b60168fd8736cd28011ef2fd486404d20ad1068bae888866c0388bd9a),(4,0x87775747,0xc3b33fb432b58c00c91a7a201f70f6ca00e38fd022303e6dd432326d81929168ae)]),(2359944,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g26ok : ∀ e ∈ c9g26, c9valid e = true := c9good c9g26
abbrev c9g27 : List ExplicitEntry := [(2130568,[]),(2654856,[]),(2425480,[]),(2261640,[(1,0x87,0x48764000a13ee6db62e)]),(2785928,[(1,0x87,0x8d8adb36)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g27ok : ∀ e ∈ c9g27, c9valid e = true := c9good c9g27
abbrev c9g28 : List ExplicitEntry := [(2101896,[]),(2626184,[]),(2396808,[]),(2167432,[]),(2691720,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g28ok : ∀ e ∈ c9g28, c9valid e = true := c9good c9g28
abbrev c9g29 : List ExplicitEntry := [(2527880,[(1,0x87,0x201597204953f7366)]),(2368136,[]),(2138760,[]),(2663048,[]),(2433672,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g29ok : ∀ e ∈ c9g29, c9valid e = true := c9good c9g29
abbrev c9g30 : List ExplicitEntry := [(2269832,[(1,0x87,0x8c3fe5790412b5a0a)]),(2794120,[(1,0x87,0x1886eb0b32fe103a)]),(2376328,[(1,0x87,0x65590d8a436bc03011f46)]),(2146952,[(1,0x87,0x4c19c04f894336)]),(2671240,[(1,0x87,0x480b3ec6a106db2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g30ok : ∀ e ∈ c9g30, c9valid e = true := c9good c9g30
abbrev c9g31 : List ExplicitEntry := [(2441864,[(1,0x87,0x2304283b6)]),(2507400,[(1,0x87,0x18bf01e36435305e97402)]),(2278024,[(4,0x84828180,0x88e6c30709a40e9b65207fd144600da1fd5256b6014b7d2031fc6737a8593a5a2306),(4,0x27170785,0x61e75600278e90506dbb21059f46a9859a29e415d0d07300192b473605a7bf202442733285a),(4,0x87775747,0x36dd1949a3b2376880d72fe481a6523fea08886005c9f89b582a6dc2802108f82)]),(2098312,[]),(2622600,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g31ok : ∀ e ∈ c9g31, c9valid e = true := c9good c9g31
abbrev c9g32 : List ExplicitEntry := [(2393224,[]),(2163848,[]),(2688136,[]),(2524296,[(1,0x87,0x2616dfa09401b2a65032)]),(2364552,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g32ok : ∀ e ∈ c9g32, c9valid e = true := c9good c9g32
abbrev c9g33 : List ExplicitEntry := [(2135176,[]),(2659464,[]),(2430088,[]),(2266248,[(1,0x87,0x6cba3369cb41ca7ba6)]),(2790536,[(1,0x87,0x62f63ea040837da2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g33ok : ∀ e ∈ c9g33, c9valid e = true := c9good c9g33
abbrev c9g34 : List ExplicitEntry := [(2106504,[]),(2630792,[]),(2401416,[]),(2172040,[]),(2696328,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g34ok : ∀ e ∈ c9g34, c9valid e = true := c9good c9g34
abbrev c9g35 : List ExplicitEntry := [(2532488,[(1,0x87,0x6db7c9b856013f1d6046)]),(2114696,[(1,0x87,0x189931a387b34b8c01471c82a)]),(2638984,[(1,0x87,0x36d4a0d9a)]),(2409608,[(1,0x87,0x8d99b00362f26)]),(2180232,[(1,0x87,0x42e3c837ca135e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g35ok : ∀ e ∈ c9g35, c9valid e = true := c9good c9g35
abbrev c9g36 : List ExplicitEntry := [(2704520,[(1,0x87,0x67614f6060c2399a)]),(2245768,[(1,0x87,0x8db001577c8c326)]),(2770056,[(1,0x87,0x2764d92)]),(2540680,[(4,0x84828180,0x11f35026d9a024306cc46ed99fcd321b24db32e04c01b0fc811cde2),(4,0x27170785,0x580dd4159a094c0a71c00281d20c227d68ca603cf1ef0306898603861fed6dba),(4,0x87775747,0x9b684c19b00903486b2780b03d1930508abe4ed9d315c90218e79e41160dba6)]),(2360968,[(1,0x87,0x401703c2074d82)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g36ok : ∀ e ∈ c9g36, c9valid e = true := c9good c9g36
abbrev c9g37 : List ExplicitEntry := [(2131592,[(1,0x87,0x80128fb6536d9e)]),(2655880,[(1,0x87,0x142363f983e6c68173a6)]),(2426504,[(1,0x87,0xd803a7d01b05145da026)]),(2197128,[(1,0x87,0x20136f1e)]),(2721416,[(1,0x87,0x2800a7eb50436da2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g37ok : ∀ e ∈ c9g37, c9valid e = true := c9good c9g37
abbrev c9g38 : List ExplicitEntry := [(2262664,[(4,0x83828180,0x11fe8001247eca08c9b6a2370986cb4691ec091978e81c9b01d3f210a04b65d1ea),(4,0x27170785,0x1b6d5302c699f8c0ff3604b457a48809b3e6a9b236d826523f60025369adb0040e7d2),(4,0x87775737,0x55190c06829303469c829b6a89018a011180f539408920db0680dfc6b072)]),(2786952,[(4,0x83828180,0x1b04fd90ddec088747443604c91a760800a70c914d1b26dba),(4,0x27170785,0x1b600323f32205d013068be002fee8a21b643f5f41050dda67fbe87c300409c822),(4,0x87775737,0x32821b0640bf00517a08b29b00c46c4db54c0284f409b601b3afea)]),(2102920,[(1,0x87,0xdb04da2d20058846fd826)]),(2627208,[(1,0x87,0xc1804311d96d8d6)]),(2397832,[(1,0x87,0x360b97db6841795eda2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g38ok : ∀ e ∈ c9g38, c9valid e = true := c9good c9g38
abbrev c9g39 : List ExplicitEntry := [(2168456,[(1,0x87,0x4c3a13cc5325a)]),(2692744,[(1,0x87,0x30e09a31143a)]),(2463368,[(1,0x87,0x283149274003a2f06)]),(2528904,[(4,0x83828180,0x30db75b6de36b06d96c1bd974724da9a80480393f7046dc2),(4,0x27170785,0xc25ed0000b9fd08bfe02afba2f81fe9000593a83138bc0281d058808d3b280046d911b42396),(4,0x87775737,0xc1b32f200c8668b439094c27fd2ccbd5ff689b626db709b017d5d18e1306c52)]),(2369160,[(1,0x87,0x186d9be808c2c6e00b5b436)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g39ok : ∀ e ∈ c9g39, c9valid e = true := c9good c9g39
abbrev c9g40 : List ExplicitEntry := [(2139784,[(1,0x87,0x1b6455d90db06)]),(2664072,[(1,0x87,0x983e05800425b0c6043e8fc3e)]),(2434696,[(1,0x87,0xdb74c86d8a)]),(2205320,[(1,0x87,0x1b6c0da2)]),(2729608,[(1,0x87,0x5006f623c1b00eab9076)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g40ok : ∀ e ∈ c9g40, c9valid e = true := c9good c9g40
abbrev c9g41 : List ExplicitEntry := [(2270856,[(4,0x83828180,0x100150ef2237298a187200b004deeb0723c6cc015f7a0328348db13602f81a12),(4,0x27170785,0x622e1ec16d80125fd123000becfc120408bfc7840e27801fe6c864dd013e60779b063771c01741a12),(4,0x87775737,0x1868274669b44306898669a8a236c93749e686de2)]),(2795144,[(4,0x83828180,0x5faf006f2ff542a740851fea02404e96720ccc95db506a236eb0b9f9c8a0051bec32),(4,0x27170785,0x1b01c173605b6011d7f640ff6dbd30a7d1a3a506c821b64d3029b46),(4,0x87775737,0xc47d688201463f43486834d80f87da26c16759404cdb2dbc4d9a)]),(2111112,[(1,0x87,0xc80c1fafa5a9b2)]),(2635400,[(1,0x87,0x307817da0174048f39006)]),(2406024,[(1,0x87,0xd80aefd89b6c00271fba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g41ok : ∀ e ∈ c9g41, c9valid e = true := c9good c9g41
abbrev c9g42 : List ExplicitEntry := [(2176648,[(1,0x87,0x403f9cfd50d9a)]),(2700936,[(1,0x87,0x50c0853e926002497da)]),(2471560,[(1,0x87,0x8d4c5a)]),(2537096,[(4,0x83828180,0xa0c0557a878c304d941ca0a04f66f840ae29a7801e76a1c7992cbe10033db6e3c86c6d8a),(4,0x27170785,0x31400b1b597496809b6ccc16cf61ed36d150ed10cd5f3da809a41c2),(4,0x87775737,0x19049300179f216b12487c84a8121ee66b6fd98245f7830d51a8780533d3ce5382b5086)]),(2377352,[(4,0x83828180,0x21b348c59041b784026da3140036ab9808c06cbe86e6433232),(4,0x27170784,0x2300a48fb9b7e9bc646cd205f2f3021b252283674812),(4,0x87774737,0x8f8961ae23681a4346f5a6c18ca2c0118f3243c2f31118a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g42ok : ∀ e ∈ c9g42, c9valid e = true := c9good c9g42
abbrev c9g43 : List ExplicitEntry := [(2147976,[(4,0x83828180,0xcc32c2a36d41d4009c3b0f4103000647e2cc13a5bb0259159804853c1b007787ca),(4,0x27170784,0xc04cfac0ca40142e72ea0d946dd88401fc85d28d84771a422353601f4fb46),(4,0x87774737,0x1400a5c17cb140031de88c1e7e0196f402c68009b6dd0cb9e4144069fd862b002f2f40a)]),(2672264,[(4,0x83828180,0xdb236db22a36f6ab1217350448c002bb7c2644e86c12009b6fb36de2),(4,0x27170784,0x6d9081f5078cc05bdd28982208e1de8730c05bfed130055d8414203857edaa),(4,0x87774737,0x28376ec030bf6091803fbd1861b666800227fbc48e1d0dc26db8327a)]),(2442888,[(4,0x83828180,0x5006b1f001ddf45500eab60d43dcdd3536d1e6d800671f036d5b15ae884c3b36d82),(4,0x27170784,0x8019d1f93095df5007302cfca0a4d18ed741a6036f6924d106d38d008805da5f26),(4,0x87774737,0x3003a7fd320a80603f746c06785f2d02c2ed424c1a4d9408980e66e5011b44933a802)]),(2213512,[(4,0x83828180,0x4012df9416603a5f6a9b2e32fd34c0fe95c813360dfdf2066d8a0a17db87ed7366),(4,0x27170784,0x26dc1a06ad17a33141b62fa1b766c1368f412803397b469b76),(4,0x87774737,0x1055fe005a7a0b862168dea4db706e6d8e8877d42d986124e63433603182c2024db6aed8ff761a1a)]),(2737800,[(4,0x83828180,0x300f47d250aa3007eb46440d3478c8456f8bfa1511a078cd05a1b6cc362e000949f4b203e),(4,0x27170784,0x346fa139a93a0650d4f761a1180a19e9e9791601c23d3991aa81b0f600d80247782),(4,0x87774737,0x100445a384000ba3e1310dc981d07bf0c601b5091042e26c53320b2e8d5806d3800527a4a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g43ok : ∀ e ∈ c9g43, c9valid e = true := c9good c9g43
abbrev c9g44 : List ExplicitEntry := [(2508424,[(4,0x83828180,0x69012000c8fe93600b67cc9a223eef00131fe2605b97422120351876),(4,0x27170784,0x658004301766d090872d0db779b4319bb06221aa7dd1d36dbe08136182),(4,0x87774737,0xa1b126496d04a800503e69180377ffc76190daa483a443fd0c915e701666504180fe9a52)]),(2279048,[(4,0x30201000,0x36d88c08ccc15767a48fc700aadfe53600149fe1b6088da1827bf406),(4,0x1805040,0x8db6046e136da186c1200114bf4c1d7ae929a96d0821c2),(4,0x41312111,0x403bebd8adb750302889fd80a6da2db7ccc18f68a6c0971a842),(4,0x12028151,0x36ccd44a85808619bc47030081b6d119a301d979a9182387422),(4,0x52423222,0x18468c28007415e2e66810ca168436d914367500302fb66b272),(4,0x23130382,0x46da2654dcce84986273629c4316607fcfa0a9b64990ccec38c3e6),(4,0x83534333,0x8d9221b271002417b14d82418341460e4091b0f9b2351f0078afba),(4,0x34241404,0xd0b2000dab7dadb60d3706d80216f4670018afb043d91e003c9792460b988e41c53579ca),(4,0x5845444,0x7be7003cc688db20a4e4c4367106104f45bec108784109b80e00c6bd1cc1aa4e5062),(4,0x45352515,0x80894ba1181a316c1b1751d00073ef45b00911f85308e53483008e1a433601b0c791b6006cef92),(4,0x17078555,0x40191d7400285f6c13683ccf6f4a760d8b3600254f23485cf40b61d17804127f010db16),(4,0x57473727,0xdb6c8d73d7e40cc403023b400b0decb50c59803661dd2d0d985d5ba2143b6),(2,0x8777,0x4786f5230400c0fbb1a0a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g44ok : ∀ e ∈ c9g44, c9valid e = true := c9good c9g44
set_option maxRecDepth 50000 in
def c9rows : List ExplicitEntry := (((((c9g0 ++ c9g1) ++ (c9g2 ++ (c9g3 ++ c9g4))) ++ ((c9g5 ++ (c9g6 ++ c9g7)) ++ (c9g8 ++ (c9g9 ++ c9g10)))) ++ (((c9g11 ++ c9g12) ++ (c9g13 ++ (c9g14 ++ c9g15))) ++ ((c9g16 ++ (c9g17 ++ c9g18)) ++ (c9g19 ++ (c9g20 ++ c9g21))))) ++ ((((c9g22 ++ c9g23) ++ (c9g24 ++ (c9g25 ++ c9g26))) ++ ((c9g27 ++ (c9g28 ++ c9g29)) ++ (c9g30 ++ (c9g31 ++ c9g32)))) ++ (((c9g33 ++ (c9g34 ++ c9g35)) ++ (c9g36 ++ (c9g37 ++ c9g38))) ++ ((c9g39 ++ (c9g40 ++ c9g41)) ++ (c9g42 ++ (c9g43 ++ c9g44))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 17)
    (selected : c9mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2533200) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=8) (cut:=7) (depth:=2)
    (prefMode:=c9pref) (by decide) c9rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend c9g0ok c9g1ok) (goodAppend c9g2ok (goodAppend c9g3ok c9g4ok))) (goodAppend (goodAppend c9g5ok (goodAppend c9g6ok c9g7ok)) (goodAppend c9g8ok (goodAppend c9g9ok c9g10ok)))) (goodAppend (goodAppend (goodAppend c9g11ok c9g12ok) (goodAppend c9g13ok (goodAppend c9g14ok c9g15ok))) (goodAppend (goodAppend c9g16ok (goodAppend c9g17ok c9g18ok)) (goodAppend c9g19ok (goodAppend c9g20ok c9g21ok))))) (goodAppend (goodAppend (goodAppend (goodAppend c9g22ok c9g23ok) (goodAppend c9g24ok (goodAppend c9g25ok c9g26ok))) (goodAppend (goodAppend c9g27ok (goodAppend c9g28ok c9g29ok)) (goodAppend c9g30ok (goodAppend c9g31ok c9g32ok)))) (goodAppend (goodAppend (goodAppend c9g33ok (goodAppend c9g34ok c9g35ok)) (goodAppend c9g36ok (goodAppend c9g37ok c9g38ok))) (goodAppend (goodAppend c9g39ok (goodAppend c9g40ok c9g41ok)) (goodAppend c9g42ok (goodAppend c9g43ok c9g44ok)))))) hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 7 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

def c10mode (k : ℕ) : Bool := decide (6 ≤ k)
def c10pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ ((Nat.ofDigits 10 t) < 2533200))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(2260992,[]),(2277376,[(1,0x987,0x10d6af2f44685e105118101fa22)]),(2098688,[]),(2209280,[]),(2274816,[(1,0x987,0x1b0c927000e45e880860002c8fa2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(2115072,[(1,0x987,0x4062d5800124f21620009257e8e)]),(2246144,[(1,0x987,0x46054da9fe9806ded182)]),(2261120,[(1,0x987,0x9377b66e80253f5a)]),(2785408,[(1,0x987,0x261922d2cfe2607f126000114b3096)]),(2269312,[(1,0x987,0x809665d66d01a4fa19802)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(2793600,[(1,0x987,0x60af190000b201ec6d801ccd5f2e)]),(2277504,[(4,0x985984982980,0xc06c047fc940c007fef34e28d12e000251ea7b60005b2f0520f1d779660c900101e602e23032002be803d4d8002497da),(4,0x957947927907,0x36d9b7430003dbba4d8855d1a2e6e8d1ad1800aed8fd36c4fdcacc09300fd7801b623c021b2d855fdedb93179270a),(4,0x487287087977,0x50dbc589dcfb7c8a37d14e351b61a2481226fba6a6d1c86d5b04c4c00773ce53641da746ab00608e16),(4,0x987887787587,0x747c0577a34369499d8001e179936000a28ff0da00f4d012297ef36c049587db04e662d4cbbbc8db16)]),(2262144,[(1,0x987,0x1b606d6cfda30407d74f32)]),(2786432,[(1,0x987,0x907b08b022e448c07f3380008cb9802)]),(2270336,[(1,0x987,0x236006c75fe9d0083380047fcbfee)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(2794624,[(1,0x987,0xdb0e4ff1d24419910c0020c2f5a)]),(2278528,[(4,0x985984982980,0x219e56fc0001d47a9b6dcb368cd113de240f602272b5014c0ecab000856f395b157bfdd49b6c00a9ebecc3a2cc1e2),(4,0x957947927907,0xdb0365bfb2301c4580110e96c1faf00006a1fca360002527b3a86d911b6e536c0a53bf3bb600101fe2),(4,0x487287087977,0x6db6e56c01f67c48648c03b9e68a10000346bfd10f63c413cde1b203a337e14c3000224fc1226709a0f22),(4,0x987887787587,0xdb219aec4c9f3a953218025f3afa4c058673e51a12a3ff0000abdbe111b176d66c030000475fca60a00e001e07a31b00043da7ca)]),(2098816,[(1,0x987,0x9b002a4fb028529d5973a)]),(2623104,[(1,0x987,0x84172df0e6370280529981a)]),(2164352,[(1,0x987,0x6db666d804845e06)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(2688640,[(1,0x987,0xda185e3703b07764c0028a3e06)]),(2107008,[(1,0x987,0x34da9b1f6ebb0dde)]),(2631296,[(1,0x987,0x6c1b2cad8c6408a1ad1e3e)]),(2172544,[(1,0x987,0x8c0562dafe5b03acec001d7ee06)]),(2696832,[(1,0x987,0x3181cc08ee21107007791ff56)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(2209408,[(1,0x987,0x6db6d96d8a3959d19a)]),(2733696,[(1,0x987,0x280050b7ec4c27e38021b38000257f32)]),(2274944,[(4,0x985983982980,0x20004b1fea4000f24f5431ee8002e3fe4603a8c8729b64a5a6d20a8269b867d09c00046213e461445cd9a),(4,0x957937927907,0xf35413800240e10805cd83eedc3c6e0009b03ec83c4f8400001ac9ec1936f1a40312d1c9fce600d13e0003a7f5641b0000952f9a),(4,0x387287087977,0x8c9a2ffd414e145d8f2a6db04f011d7b8207b3891ade98cc0488fb130c003513debb0d5978065707fca8c03654782),(4,0x987887787587,0x86db6c127d4bcc42ee0297c800001027826c3e384f5860045e38001623425021f0d1b7461190c0018afba258d1c9b67e7d81e56)]),(2115200,[(4,0x984983982980,0x1909e497b0c40dec9f689b0078cb95311720fb609b6308584fcea0cc26b68ed0ab9d80186d73a),(4,0x947937927907,0xc092bd85fd4c28d9a8354db0001ae7aa86065d9c000966e64298ea0002ef75e89c274b6e628461d1800134c3e041623f001c3da2a),(4,0x387287087977,0x36000a6fe06c000cfb5eea68c302528f411003f4b0002f3ec526d941e7600154732800db6c88016a9b1a6c0026cfdd2),(4,0x987887787487,0xdb407f297686983006139ff30c000aa6be04c0002bf9e2e61806c31edf18005f033eadb6103dab5f06c0063f7b2)]),(2639488,[(4,0x984983982980,0x98017c3ff25af74740002dfff7d36f9d180369f74c40026a7b7736d80000b03e5c408ee7800a037a00cc7ccd3f247984a),(4,0x947937927907,0x80953dd346c01764fde310b380002caf836c00107df546101619cf69c8e512ea460c0005c9f436c31a39aa),(4,0x387287087977,0xc0cf7edc89c3d8000317f663004369c8311032158043d30000d26e6660827ed9b6d84e9d86d8263a7f80095f800089ff22191b76),(4,0x987887787487,0x6c19ff27d84045977b5500a17c0001337d443fc0000482f4646c00d65bf02e5f6003827da29e3d0046158ffd21839aa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(2180736,[(4,0x984983982980,0xb93ca024309cd1e261b61f9f6cdfd6db07e4c70002ee0e07b2061944e37b85180a61344bc136d00dc2303a10c0569fdb2),(4,0x947937927907,0x1803f74d3781b00807780002ead213600552dfbe5003aee7d518bf906f0d805b70ec4d0622d0ff00004ebcc6d803dbb8000bd9e26),(4,0x387287087977,0x1b6002aa792133fb74e081b72a812f96009e774a3062447d779b6c1305bdd87a1a4da83000176ff2),(4,0x987887787487,0x6da91b000833db6ecdb6d039a8ca749436f136001cc97ee2e8bc8000c37f8a809dce0007c9d0410d800f31f9a)]),(2705024,[(4,0x984983982980,0x2027674491b0150bdb14a0c80f65c3ee180016afd8bcdb536d801ab2f676511fe0012068d146009d9edca),(4,0x947937927907,0x500002fdf85b46353b4e7476106f85fbefa7e1b6e530c002c57fca8602ed3bfaa4001e204f324180003b0f26),(4,0x387287087977,0x3731b417f3046923cdfa6c001ab799b609200002fc3e0722325800384c000097b6210a06d146081aa),(4,0x987887787487,0x1b04fe1eee582f37c0018fde085298084bb4ad9a3002aa65ff4d8247fd86180208f3a9001c4f4397600f93d800013f7c2)]),(2246272,[(4,0x984983982980,0x8101860005cfa38c002a5fb045c6e706228f61922197a330015839872da095e3906c9a0c06950e000177bc86db86),(4,0x947937927907,0x201338682b099a9bc2e259000db2f68e6d6180caf17cd1a2ac02127000146f34383d41a721a2),(4,0x387287087977,0x37401eea97526c1243ce5f2cc26c344ec000893f67363aac7002d34b8c9800f2c5bcd50c000b03f82800fa7b782),(4,0x987887787487,0x6d817aebb94da316d92366069b0046ec000c478132f9f3cc2536d92162ea486c23e1ac00c144ef64602ab9dad30015dbdf2)]),(2770560,[(4,0x984983982980,0x103653197799b6d5c1e7e016ff5120c0028e11ea904350f3f25418003617be64600b0b1ea62182),(4,0x947937927907,0xc1b600a72dea30c90cd3f0a4621a36c15bdb8003fa6ec0b3007e350232229b10ce76dbbbd231ed8027bf72),(4,0x387287087977,0x4c0553dd46954d8212cc9f823008a3e266d868a24e211b64d802a97782411b9077a),(4,0x987887787487,0x213df1e1781b702017ac000163f62a1b60000fef83c0f47c0065cc00012071221b6d0ec1b2b7b8eba5251054f870003549d8330bf0e36)]),(2097160,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(2392072,[]),(2523144,[(1,0x987,0x2463c00b1cf68221c80003797a2)]),(2363400,[]),(2134024,[]),(2265096,[(1,0x987,0xc182575ea0dea)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(2113544,[(1,0x987,0xc83a00743cff86dea)]),(2408456,[(1,0x987,0x6db9148de129e9ffc5e)]),(2244616,[(1,0x987,0x7a7e80078b69ee6400064c7f2)]),(2539528,[(4,0x985984981980,0xc01863d818409a80002221f0a86116f38003a51cc90009ece84ddc04e2a346dc46c931023c0129b61cd818197d896),(4,0x957947917907,0x28dd878a36c01a69bfca6d8d8d22f9829b55e0af72545ec362b1ffb0c1cd8007d3f230d0d7002527a3a),(4,0x487187087977,0xb2990e500b33fec5360063bc0004f5f2586c0003f5f3450002303ea6df36c00603f248c000e3fd8a),(4,0x987887787587,0x207a65a35360ae7800acba94c00501ff3080f2000e23f7c26d803b643c436af001ff2bf0d31dc6f8004b0720c77d0003c063c9e)]),(2359816,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List ExplicitEntry := [(2130440,[]),(2261512,[(1,0x987,0x8db330510f005113f82)]),(2101768,[]),(2396680,[]),(2527752,[(1,0x987,0x75ce0054d7c1b61135375a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
abbrev c10g10 : List ExplicitEntry := [(2376200,[(1,0x987,0x26df36d9025f643e61ae)]),(2146824,[(1,0x987,0x2350aff00149fa120b9fc0fd582782)]),(2507272,[(1,0x987,0x80555f001a32de2d983487853399a)]),(2277896,[(4,0x985984981980,0x8d800463efd6c1f70f27e3300ffdc8250c99f3668490037dfb4656e01a1fa58c180406ff81b0f46ec4a),(4,0x957947917907,0x9b0027b21f8906d9a6c0dbef9d8ae0d000048df921f8d182c035207d99a0e0b2b00013ff23682266cdd8e),(4,0x487187087977,0xa00f56f603003dc7a1c228370e9ab507c93b260004c7ed52300037c9f4b6dc2),(4,0x987887787587,0x40c0ed0b0001fde1100a178d43011d1a1394db616facc000596e8763f75c016e198291b668503b2600161bff2)]),(2360840,[(1,0x987,0x1324afa600ef1eb36c01c3bdba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g10ok : ∀ e ∈ c10g10, c10valid e = true := c10good c10g10
abbrev c10g11 : List ExplicitEntry := [(2131464,[(1,0x987,0x6db228a4d182)]),(2197000,[(1,0x987,0x42c2f80273fa1204b77c00751cd9a)]),(2262536,[(4,0x985983981980,0x30918d1b66b6e8e5e0668520025d19f9426af00428c0008bb80db60c9b93a064e),(4,0x957937917907,0x6d800d0bc88194b3bd8b36002911ee46029514f17288dc0026731ecf3060a5a661ae10db751b000196fba),(4,0x387187087977,0x286c0a40f4fa91319d0c104000288600014479276a7c032c7be5841e7b648b69e54c01ebaf66b600371fb2),(4,0x987887787587,0x4dc986c3e649b662186316746a9b6d89dc86fe20800085dedd30c0a4a59ec6141be0056eafd6)]),(2102792,[(1,0x987,0x200768d104152cf000f758fa6)]),(2397704,[(1,0x987,0x436dc10022b0fb6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g11ok : ∀ e ∈ c10g11, c10valid e = true := c10good c10g11
abbrev c10g12 : List ExplicitEntry := [(2463240,[(1,0x987,0x206ce80000da7d940274d8000fef5a)]),(2528776,[(4,0x985983981980,0xc06526616b6d28656b85cdb64e6c618936ce85046603edfe466c2f57b77a),(4,0x957937917907,0x1848c6c21b00443800204d090a8590e5db0002593f69b00f51efda8d464d6002231b06cdb001e17d0d813eb000fd74a),(4,0x387187087977,0x186c00ff09f643843d3524e4da336c0534df33879d80469cf536da0f495ec3b36c004549eae),(4,0x987887787587,0x1b01503000d07b0d36c108dfd49b0192600145f3776d8020ffb049b01410c0019f7914032ce001fee74a01b17b170d79edd2)]),(2110984,[(1,0x987,0x1b6d855cec2e82832ee21e60e)]),(2405896,[(1,0x987,0x2322318f343b00e34be000877722)]),(2471432,[(1,0x987,0x76df802681c6100036a7f86)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g12ok : ∀ e ∈ c10g12, c10valid e = true := c10good c10g12
abbrev c10g13 : List ExplicitEntry := [(2536968,[(4,0x985983981980,0x10c439bd4b7bf822ff2b30c71d537372801977d9265bb6d8d66c1241cd804437a6c2a4cbdaa),(4,0x957937917907,0x1004527c00140f111821e5a8028008717cc4305857327c400aafdf2dbd66dead84b9c9680e),(4,0x387187087977,0x9b06d5e27e268005d787cb9d0dce668c962187b95a60e1e59868430000e27faf141800053ff96d06c7d86a),(4,0x987887787587,0x26c3eaa2b90e5e4278530a1ab001ba7cc62a1d802a879cbe5000b7f84da2d8e6000465ea48a3e001a4cbe4c0fc762)]),(2377224,[(4,0x984983981980,0x73015450c008318e14c303a18fa334c00099fec40823b0e9818dbdb04c8f20004d77c2306038289f04801420ec1a),(4,0x947937917907,0x1b64600e8ebc68e7ce8606c0043e3c5365cf07001c1c7423604c1f9936ada8db74658322bd9a),(4,0x387187087977,0x21b682bce80017ae3cd9b00105dfb1b6002cffe4a60c49db10db6c188dcb6c491a389e),(4,0x987887787487,0xc36c002d5fd8619a3a1d9b08cdb009c907fa6dca6c8eb2e90e76c3c2704380009d760526c00597bf0627c3c008ace86)]),(2147848,[(4,0x984983981980,0x18551747660d8131f7ac893980149fd84587f35bed5346886049e43fc220562bc202236dea),(4,0x947937917907,0xec39b66a0266f60003f0f24f60b333fbcd8281fb0a8709c00037cfb91b05b11bedc336c0a0081ca),(4,0x387187087977,0x2606ea03e7780045ed1136c0007c3e6a180296f9508004d065ecc8981a26db7ae61b46),(4,0x987887787487,0x1b00f87a1c886da22861b04474d00093dffca43c7c8009d1b7b16801cb3dd38d5ee01800c000465e8633efc8000f99782)]),(2213384,[(4,0x984983981980,0x1986d9b09ab74344478b604c3ff4b92f0f400048ef66b6e5e6d802f007ec3a8d1b2),(4,0x947937917907,0x8c22adfa0c0191af24c200f8337394200118dec5275d876601287a15200a37c0002617b246dd2),(4,0x387187087977,0x103623801d7bb1ab6de3bd29c6a6652f77218993c25cd59362a3064db0d9368073c63c2d1b74e),(4,0x987887787487,0x1c21cd5db94d800270f678822523000a5f9d4324d01719465814d3d8d800d5ce94db82670d4009d433f9a)]),(2508296,[(4,0x984983981980,0x2180222cf5581133f6291a39c9c1ba16086ff8c76199b1627139a982a5fb6af294e4598da2794801f20762),(4,0x947937917907,0x36cf122e007a6a7406000118faa6d8225c7e02f9a1b128aea600ae7b0462e07c00469dc8c18016e1ef8db0242b7a4a),(4,0x387187087977,0x353bcc0c00a39d1c9b600376fc38d030533bae38003ac660213afd01b363bd1134c936dea),(4,0x987887787487,0xe5456bce9c10cfbdaa6265ba000102bf66d82a539cc1136095f80109e61c155e0275e62e716e8ac005a05e67b6d803303dc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g13ok : ∀ e ∈ c10g13, c10valid e = true := c10good c10g13
abbrev c10g14 : List ExplicitEntry := [(2278920,[(4,0x940930910900,0x1ab1c27004b097ea46005e2be6b03ac7891877ca0767b236e1e1623269a2),(4,0x380180080950,0x26c002d9df0d04321ba6772b11802baf30436a130977c284034f1a386706da32a50ed2db0345f280005827fea),(4,0x980880580480,0xc0b3ff0007066c494140e640e729b62b6001025ffd30c7b2800000ff78ad8003e1f26402cdbd63423801607fa6),(4,0x941931911901,0x4b3b004f1e68b60f8787a936d8044123e8d929edc901a26d8463e4e60ab60007ecf045ba38013375a281b30845cec32),(4,0x381181081951,0x21fc0fee100003a7f148dd26c2c63e41a9bd00dacdfa5362235ba3836028aa1fc82cff037569fcc41e22b0016533006),(4,0x981881581481,0x24bfa1b336e911832235e269b60005597d3644f9a1b90010ba2fd4d8233a73039421eeb21aa),(4,0x943933913903,0x26fcd83ae75e7640dfc0004a1f408a1863a20ce16a2392dee8cda026a0e76936c016636fa8963a1b2),(4,0x383183083953,0x30ef9390c0db00827edb27b16038002fdcc04c2eefc01ec5fe2cdb0c503730143a9f6002c7b991c70e00ada3f83694079330d6),(4,0x983883583483,0x71ae714f4843000515fa9481fa1a2db789b00d6af6463a0dc00481c2840008028f1231c29460004f5d856),(4,0x944934914904,0xb518041fe0002afbd461b27086d85062963cdb39bc359f013df0c070cd806f661032484b88057c43f0a),(4,0x384184084954,0x43c082f070b649cd9b3ce7deec04de0920bec725fbc0083b66005c0101a29cece46718badf2e3040dc9c13456),(4,0x984884584484,0xdb72b613507364c04a398001efdd846c002ac5fac20503a187ec326501802025634730be4c008bb9aa),(4,0x945935915905,0x6c00f3c7b00860198b3f8261b02c351e226001527d5c960d490034e8b9e2a6db609b6d8a),(4,0x385185085955,0x3345c017f7a4d8024c07b330daa89f200005857ba61207b62e5a8bf896db25b0247709a16),(4,0x985885585485,0x6d800685ed16d8f9c2e41d3a607a598001cafb021814d55a0ad8008317b180785f6cc46e1d8fabb80079f9842),(4,0x407307107007,0x8db706e0f79b25c2b6e5163eee3103fee59b046e51bfaf1949e046fc7fda4e4e430083cbff20c2a6fe8007fde0fb2),(4,0x17907707507,0x1b60057379b014b7a8315b6004e19e86001657306100769f720d5cf010df8fe29b5e6c0008eb792),(4,0x517417317117,0x1b604285dd0a6e8650f2073a126fc5011b752100cfbde8536c1cdb0192287c1878aa2cf402),(4,0x137037917717,0x400318712c52f7b000510f2736df1c1d3fdc000b93e4530055060002e3688100345afb764602107bfe3600c1df6c9e),(4,0x737537437337,0x1863641d1b8274c187f33db02241f6d14db62714d1ed3950dbc240d9a),(4,0x347147047937,0x79005e9af8920dc09c2beef660547e8d8811db5cae6c088fcded1d0007a7f7083e9c8000044fee46c0042efe2),(4,0x947747547447,0x633c39b000833c26db64cdbd0118f211cc2dae95ca9877e70002357c160c8fc0325072261d99e001d53e662a97680007faf9a),(4,0x457357157057,0x2c15c0157b21aa6c05c98ec724ca8908fad36c2e66f8001517c09b6c173657b0151b60105aba11418f12bc9ee41accc00aafec6),(4,0x77957757557,0x284224fc6eb360004c1eec557981002e8c1c4236c54c019144fb218d7f3b443003ae5ee94006ab7b66),(4,0x577477377177,0x86db3b66e9876ee66d3148db72a86d81b3204aec0218db0052fb086dbb6),(4,0x187087977777,0xdb04047a7f6306db04d8c8fe73a306a918003ae70b60989a386d80a957b273097e391308d1b26),(4,0x787587487387,0x399c2d5b0001a76c4b6c0d426723101e40000853e26d7774c0087f7ce12030279b26158d6d8d4c3d1f800eb1e6af614cf9f2),(2,0x987887,0xd8020bdf336d82236236df2)]),(2359368,[]),(2129992,[]),(2261064,[(1,0x987,0x10da1b6dda)]),(2101320,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g14ok : ∀ e ∈ c10g14, c10valid e = true := c10good c10g14
abbrev c10g15 : List ExplicitEntry := [(2396232,[]),(2527304,[(1,0x987,0x414f9e62384e6c004307da)]),(2375752,[(1,0x987,0x11a1c006a17f3582af6d0306)]),(2146376,[(1,0x987,0x1b642adf50236de2)]),(2506824,[(1,0x987,0x18133f21a37de6dc3e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g15ok : ∀ e ∈ c10g15, c10valid e = true := c10good c10g15
abbrev c10g16 : List ExplicitEntry := [(2277448,[(4,0x985984981980,0xc14cdd0d2120488dc80856dcc1684002c77ec584d4f0026bcfb2230026ae8d6083fc000311f16),(4,0x957947917907,0x60ce269edb10600ba34f6604a1c00293d056c05ccdfb0273018b6da08360011bbe5cdb77001fb744a),(4,0x487187087977,0xd61446498016f7c96caee965d12e23d84a67ba1b6db5da0f9686941b9311d1a376),(4,0x987887787587,0x36dead8be1cba40c526cd680e6986928a01f9ed41cdb7299050125fa5a)]),(2097736,[]),(2392648,[]),(2523720,[(1,0x987,0x9311027610e)]),(2363976,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g16ok : ∀ e ∈ c10g16, c10valid e = true := c10good c10g16
abbrev c10g17 : List ExplicitEntry := [(2134600,[]),(2265672,[(1,0x987,0xcadda0a36128cba7a)]),(2114120,[(1,0x987,0x9b514ca00e)]),(2409032,[(1,0x987,0x600e9fdf2821c802)]),(2245192,[(1,0x987,0xd80419d40dcf6be02185c862)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g17ok : ∀ e ∈ c10g17, c10valid e = true := c10good c10g17
abbrev c10g18 : List ExplicitEntry := [(2540104,[(4,0x985984981980,0x322b0953a1bb36ed6db14717d40920074c747686d18866ce7cd8e1107e816),(4,0x957947917907,0x23726c00713c8034db0301469ea109b08b73e80d41a409d721993000b47e8e),(4,0x487187087977,0x357dcdc28961717474d83971d18c0a07de26c2890dd0890c84a048d7dd18d98600607a12),(4,0x987887787587,0xdb0014c7cdd001e42d1d481b1f79f382dcbd3d1004731d303f0d86fd36db29b66)]),(2098760,[(1,0x987,0xc0a04067dca)]),(2393672,[(1,0x987,0x36e5db70e)]),(2459208,[(1,0x987,0x45d3e017ac347405e6e101a)]),(2524744,[(4,0x985983981980,0x1910439f1c7e80196bdab20342fda9a864908086f9186ccdb262),(4,0x957937917907,0x13536d0fbe1742a132df41c9fee6c9b37b9e1d35a05075820cf6cb6002d3f96),(4,0x387187087977,0x4051abd9b2344d9d5e411c4611e8ab486438f402c3b5d012062beda11b62b641155f80641a326),(4,0x987887787587,0x36b0849eb307eb3000e3b8400b00606bfe8f47f6d82dc05a4174664207a5dec72506c29aada02)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g18ok : ∀ e ∈ c10g18, c10valid e = true := c10good c10g18
abbrev c10g19 : List ExplicitEntry := [(2365000,[(1,0x987,0x1a3446dfa025b6d8a)]),(2135624,[(1,0x987,0x3134de41d219e7f61f903a)]),(2201160,[(1,0x987,0x985189ef046dea)]),(2266696,[(4,0x985983981980,0x8d88fea7d87720040259406f9b6c000de3f56db000668fea6d80c57bd24a53ba368990cc08897472),(4,0x957937917907,0x9be3340a98601ceff5063045bed00330cfb804c7d05504028644741391b6ccdb6d92),(4,0x387187087977,0x34000683e246002f87aa740c068d4ec518150b474db6ab6061c7d1ac79bfa084001b7f412),(4,0x987887787587,0x3089fe00441d1cc5d1cdec9303ac4c000bab47712c1edeb41c96af70a2304eb9d25327b1d19a898a)]),(2373192,[(1,0x987,0x205a1ad19240090aaf8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g19ok : ∀ e ∈ c10g19, c10valid e = true := c10good c10g19
abbrev c10g20 : List ExplicitEntry := [(2143816,[(1,0x987,0x1b6c4c122e7452)]),(2209352,[(1,0x987,0x23000a63f26d80101ff4e)]),(2274888,[(4,0x985983981980,0x9030aa4d800205690a6dd1000122fb06861ec01059747a236022df90476022bf60591b04acffe8aca00091dc80a),(4,0x957937917907,0x20a66f21c61b00499f7bb5838e8d679a3684f83fa09309f9fb0230260cc1ba6da8d81e4376),(4,0x387187087977,0x210bee860ab2ec901930a9ed20c6ca7004f66908eab20001835f2282a64d6be0036b390e100513fd92),(4,0x987887787587,0x160c5a67e35013206f1179582069b00256bd910192cd800a0b4cad05c86086052679d86a)]),(2115144,[(4,0x984983981980,0x30c0455e3ec6db62e50602f7d7404c00fdefdfa402ccc9e46db94db606d83218e61002),(4,0x947937917907,0x36026273453040d9422426507840061df50d4c7d039d2d80936bd9a6c161f1f4b3619a90e866),(4,0x387187087977,0x1448e256d420c5d6da226e82f0f2068e8b6047e2bd04d3004cf8fa30f61743a),(4,0x987887787487,0x8ff741230027a4f366cc09b600b9b7ea98600e27c812c1a836506f5b5024d740e8b6)]),(2410056,[(4,0x984983981980,0xa03827c008cdd182db26c3fa738321e7f460cdb6060eedda06640964b618b03d000b24fba),(4,0x947937917907,0x6de044fcf5303c5c0098f4545000351bf0442869b60cda1c35c8749517a12),(4,0x387187087977,0x26058301aa8d1d36c986c98abfa384db00b147a089808b09a6a81a36c004b4682d84a50f212e),(4,0x987887787487,0x100303e8f24336d88e409ea1499ff366c50850609202a29d1dcabb46dca)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g20ok : ∀ e ∈ c10g20, c10valid e = true := c10good c10g20
abbrev c10g21 : List ExplicitEntry := [(2475592,[(4,0x984983981980,0xd80f65f214506dbe65000860f6e90dbb4809753e8118c530b2cf216120dd802),(4,0x947937917907,0x3a6ba18a785d1cbcc0b99300037ed05780da1469c98617585ec4c36dcb9b402ad9fd106d8a),(4,0x387187087977,0x1d87d0810c01b8f6113641a6261b9b26db50914d1e33132cda8719d127003e33a0a),(4,0x987887787487,0x851d0e60f39fdb6ac8c0026af166dd36c480a74157b8e8698368ea162009d83dfa)]),(2246216,[(4,0x984983981980,0x1b13347e60f76db243f3b47e69805f328410392390c90c0f80007c3f260603c2056),(4,0x947937917907,0x702021857a5b26ecdba621b6736fc105a60220de9060026aff6),(4,0x387187087977,0xd89029fc8388162f35054d91018d80a21a85281476c00196f21454018108d844218a6dca),(4,0x987887787487,0x506d800518f936e12300bbd7501360534ba729b271a1d0d8e60f3148c7000757d08149321ba)]),(2541128,[(4,0x940930910900,0x26058cef6a186c0cfcba1d4d8017f7db9b030bf72983cff72575f20e9b08ebe8411efe010d5ec1a),(4,0x380180080950,0x3803015b600681d102d9b27ea3d34c14d5d089b0d8f6509f46a8d80048a7c26185793b90668db26),(4,0x980880580480,0x470d000366fc19827a7dc0cc8d9aef73614da300fdfd8228f863d1a3481e001b7fb34db6228000a7fa2a),(4,0x941931911901,0xa1d9852eb08013600209fe998a4d3012c02f386c2a80eb9da71b039e75016),(4,0x381181081951,0x4000d43c16c00ef3434db6d448018017cf20fd31f5c20a36daa9b66b600c19ec12),(4,0x981881581481,0x140db466c023e7b754300111789c30ebb000578d3d9807e769af3ba0002527fb34e0c1a57fde2),(4,0x943933913903,0x427b83f79e2bd00093b5024d036f0c048bedc262e82f64da094497a1dca0001fafa08dda),(4,0x383183083953,0x13601ee4f7ea203708ea38007db7d599dbe00b3db281510d96db6d526d0db76),(4,0x983883583483,0x48364802d5341536f061ba6024f39d1b0092ef42b300a57a80183f8b800777d827e),(4,0x944934914904,0x4110fb25823eb5062e10d9182a87c000c9bc98800293fc5b608a0db1b68e),(4,0x384184084954,0x30b8b6101bd84a270c0a53000a85f26d9814f06643688ca2f906d82d80581d8448d8a),(4,0x984884584484,0x2a8c86833ce0008dbf8c8c06fdc801823a7b44a6f78012bf507e500b19d4354d9248ba8360e),(4,0x945935915905,0x1b8be90ed4287c3721098193bd8c6d889b94f66c9c39c08e136c3c6c30016dba),(4,0x385185085955,0x136a405957a802622e317b126d130351db40a6c014b97e12002007a18406),(4,0x985885585485,0xdb6cddb60010b7d26d836c23d1c6d8a6db6e8e402f80990ed36c121da11026809c67a02),(4,0x407307107007,0x28230823a40927b681c434115ff366b00cf1a820411ca07c88d061e2),(4,0x17907707507,0x1b6dcdb3446661b60e23e5c02173a00c30001c9fb38e4f9b4360059ff66e),(4,0x517417317117,0x11b726288190de399176600549d351b0b47efb31846c5279580511d879c1b00257fdea),(4,0x137037917717,0x36f508285936f9c30e57d0de1b041ce2184ca9c0036de8acdda46001f6fbd0203222),(4,0x737537437337,0xdb6cc5341801fb69090a701b4f3a7b0c1e6c422000fb798350747d0911409ba06a00b0b9982003e),(4,0x347147047937,0x43d16c8b90f24003c45fd1e983f5d3d6c03d0e889a1df70051b9a11b6d9a62c03668fe),(4,0x947747547447,0x231e05387d409201d4f6a02a6d8b4c7ce109d79f26001b17b970c20f21a2d05201096c52),(4,0x457357157057,0x100cf7940c68fe0408a61dcade83516ec610523abd001b37b8586db94628d8023d740b90d92056),(4,0x77957757557,0x419d0c2872cda51a30698c0e9ccd81e743d04c351e6db3d4300aa5ea1c99411360281e079012de1959da3a6),(4,0x577477377177,0x61ec669a700499798093a11a8fe40c899b88c034691e66d838a21b61b8dc9cc006a3a5a),(4,0x187087977777,0x10deaa160483f59400887f9034966c830830fd0e71cd16d19c460008ff416),(4,0x787587487387,0x965e00853a400f4dd3600a2b482d401fdf72ed2db5a225064e53107abcd14012c7bd6),(2,0x987887,0x50a0d16b68c536edb6dc2)]),(2097288,[(1,0x987,0x1a8408bfa42)]),(2621576,[(1,0x987,0x10c0436df2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g21ok : ∀ e ∈ c10g21, c10valid e = true := c10good c10g21
abbrev c10g22 : List ExplicitEntry := [(2392200,[(1,0x987,0x26cdcc01363782)]),(2162824,[(1,0x987,0xe4fd8f5d58f411b600eb2ef26)]),(2687112,[(1,0x987,0x47cc858006ffcf45392fa3a)]),(2523272,[(4,0x985982981980,0x1436e520d1847e425c600312ded072061239da46002ec1e06009abe8f4977a0017a97818362ff41a),(4,0x957927917907,0x607b3b9054d83e27750850069f7a33173fc00cb5cddcd11660c00494f3a36c193328360da02d841ae),(4,0x287187087977,0x1b66815b00c7b6a129001429fe6a98f002ea47e4895fc006d73cc414c034ed0d1006aa38000a2f4336500113ca65002),(4,0x987887787587,0x2305215bb085314db06d9d182e8d5241c9012aeba0de609aef649a92f26503e6)]),(2363528,[(1,0x987,0xdb6536003c6fe6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g22ok : ∀ e ∈ c10g22, c10valid e = true := c10good c10g22
abbrev c10g23 : List ExplicitEntry := [(2134152,[(1,0x987,0x58ad860f019f7a182)]),(2658440,[(1,0x987,0x286d826c0a48c7a5a)]),(2429064,[(1,0x987,0x1b6012d61d14b6c309ea4e34a6)]),(2265224,[(4,0x985982981980,0x6de0c58ce9241e5747230d8dd07a768114c0017b9e4984707001607422004f7f72888a700254e6c6404595fd862),(4,0x957927917907,0x40278cf20090db0d278f34066d801493d91e381878000213f84436d9a316a59ae6688d8012497fab00ab2e4183e),(4,0x287187087977,0x182ce1e4365e94763001a62682cd9258c73a67bb8146f43608a06d8218a4a4b45447461b0ff4e6501a),(4,0x987887787587,0x1200689c004e1d12b0281e6d54d98c000c9b000323d43141293f0011557a987be70011273b4db6ca004965f26)]),(2789512,[(4,0x985982981980,0x60340743430cce4a6a00b70e1ecdba0160c0df80017cbf49ac045060d8606c5223c00993be4ccc098817600db6d8a),(4,0x957927917907,0x100935d80a86035dcefeb2360211921da1ba0dcd903f69073d45cdd0040dc7f75368d0029e4f8a),(4,0x287187087977,0x31381940c460357fda133682b541b02b6000917c5236004d3e8a9842a4575054c36f0a0da2),(4,0x987887787587,0xfd64396430735c00925d12a10d3080004f11f0588f7e6e1a0356d61001b6ea1905686401b7fb16)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g23ok : ∀ e ∈ c10g23, c10valid e = true := c10good c10g23
abbrev c10g24 : List ExplicitEntry := [(2105480,[(1,0x987,0x6db618d439c2)]),(2629768,[(1,0x987,0x174028f6e790091bc6)]),(2400392,[(1,0x987,0x3badcde0a00014a7ca)]),(2171016,[(1,0x987,0x260e8f23604db010c2c000acfa5a)]),(2695304,[(1,0x987,0x2c1a864605dc7c85a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g24ok : ∀ e ∈ c10g24, c10valid e = true := c10good c10g24
abbrev c10g25 : List ExplicitEntry := [(2531464,[(4,0x985982981980,0xda11a1734e51b6c531fa9e00213d1d3419c66002d6e6ac22f780dd5fd08c2c6f810b647ea886306718001b7f459b00c7bd8603a),(4,0x957927917907,0x40063dc8136907799196cad76a046c000527e8e500003e1f530df3d0f188d8017cfd0136c00b9bfc2),(4,0x287187087977,0x1b6dd143000ba3c5340cdc0140dd396c21317c83550e81a9b6c001633e8cd305b6001424fca),(4,0x987887787587,0x1b00fccdfb436d8b36d9b7bbe0006d5d2cc0cff60018aed1120d936c088dd2603e97c001c77d0474e)]),(2113672,[(4,0x984982981980,0x1874f80266d41db6ce575e60d198c0a70001247dc4064244dc0076df402b609de7d80221808bb760e6d800241faa),(4,0x947927917907,0x236c0ccb1d2920d822401a64ba733217cd8210d91b600f4b650326c9bcfce4c613ec00acf9b08e),(4,0x287187087977,0x26f47daf474a5bd1918297f709b60412079a0510287aa7b0730175760e30da2),(4,0x987887787487,0x150b415a789362128fb6ac43da780c8ea14886db649c21bc5cf161794ba62)]),(2637960,[(4,0x984982981980,0x1b6000493fa61055c004a9840ecdb0322cfa2a50378882879b6e9040066fc0d2cdb262),(4,0x947927917907,0xa1b499587611982c1131357cd5401136fb36c8d4d8a0d640a2f3000565a11b002a2ec4a),(4,0x287187087977,0x13229847ee10374c05c1c7431b002a2f4262368b6cd28574a4d80152ff436018af46a),(4,0x987887787487,0x61517e60c136016a1bf139a823a968010ed1d09e706a2936c14aaea1ca381539ab4f6)]),(2408584,[(4,0x984982981980,0x6d800b09f646da16c436560db00106de8cc83609b6fd469a411e847a11086230809712fe832),(4,0x947927917907,0x361de4b668a6db7085a3c03f5e7ea193c09be401264462805a6d8dac3e684b6d9a),(4,0x287187087977,0x186c18501332427ece0087a9fc930002cff9a86d9cf9cfb4129b6003ac7a11b7f432),(4,0x987887787487,0x105fbdc002773a4241804d5d04f920c59345d0c59804ec1d02b004f7b940e9d052ff7c83c14279f2)]),(2179208,[(4,0x984982981980,0x8000266f06800093bdcb9b62821db0070bfdd2306dc31858046c2dd02980f9b219bb16ced182),(4,0x947927917907,0x5836c02d7b281d36c00045defd36e4c090ece804c1702e50411a264bdd90001ace7934600022b7b2),(4,0x287187087977,0x132e6c1c002441b04dcc9969bd00cd9140c0a480b6fee8d803e02fb39a8784121e60e),(4,0x987887787487,0x437e6db6cb88af4e884464011526f447906007fcafe230db62623e036df327323226b00ad802c147ba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g25ok : ∀ e ∈ c10g25, c10valid e = true := c10good c10g25
abbrev c10g26 : List ExplicitEntry := [(2703496,[(4,0x984982981980,0x40166bdfefa810adb9d199b608aab0e42098156ed092360074e7e6b6db6ac306c45aee4000fa7fdd2),(4,0x947927917907,0x104354c5d92cd2536410d5d245030099d7e89812f7b6a84ebec0102b0001fde868ff1ba38c4b4ed19a),(4,0x287187087977,0x431a265c203486c08516dfc4db812ad6f45adb3d49fe824e0da9b6e931bf36002cb6e0883d2b21ba),(4,0x987887787487,0x9800641e64db0ffa9da322417bd45b14708d79b0815d300b2bd808c111b110004e4ef86)]),(2244744,[(4,0x984982981980,0x4198c7905982ccfd04947c3a096dea23034ed40d360002f87d352fa3a),(4,0x947927917907,0x1a06c0638dbfd28002a73f8cdb0c389e8e9b6e98b58600557a488c027f6a10980341f76a6ce),(4,0x287187087977,0x61d18d41561b3b90c9141d33b4db01990600042fd24c160f800e5db00e40072df4699896),(4,0x987887787487,0xb048094426d033b570d01de913bf0003a8d21410fdd18db6c984a39b14202c467402)]),(2769032,[(4,0x984982981980,0xc1611d218591d0000f6be2cc307ac5df46286c08a83f6fd9a8f42b3ae4314d87f593a3c8da2),(4,0x947927917907,0x6db1872d60009a4fd4d8014d6be936007d4de291b4480bf5a3766db46),(4,0x287187087977,0x1b00314bec50c0e70021a1d0290087c7b5300d35f6cc9810dbabf6100136ebf66db78a00059bfda),(4,0x987887787487,0x1b030fbe480c6d81c09fa8226d43436db6cd266be373f31314677be628007a6c0023bec1102dc7800f95a0a)]),(2539656,[(4,0x940920910900,0x9d005906aca0d1b7e0511a026db95b3db9b800271f40a6c00601bdcdb6c82388f841ce4d0bff11a21b4802),(4,0x280180080950,0x478b47a8275d2130f2ff92009436a9831f06000828d8f27ef38a31eba14d8a),(4,0x980880580480,0x18c32180875269ad1833dc6e829b0230bd0a4c002577f666d80042ff45b0058cfb04c3d0ec3236d801953782),(4,0x941921911901,0x450d8143608d54fd60d4cc401b04c6bbb004d9e88c6000dbf454c21caf45330f298416db621f2c16c1a),(4,0x281181081951,0x301104f606db76204c8001ff7c841804c2467ed8219487385048df8011bb3e1201012),(4,0x981881581481,0x180379f61c9be64db02001c4fed98296f9206249cec003993680926dc27fbb90c6),(4,0x942922912902,0x10d8002a8f76c9ba407e00142fb2c3d1f4c4a19f58590e09a311eed609100fa3a86a),(4,0x282182082952,0x1b6f56db44b08da3a7d083b6bdb26c0a3060007e34311804b1c7ca6a24d8002c6fda),(4,0x982882582482,0x36dcb66029e596e8b493336677a1cc44327b629b6e1980465f0001f27e311b009535e2d8388f800869c85a),(4,0x944924914904,0x862a1d3b022001db7d1a01befc83c583c5f474219983bb78022b0f14c0bcdf6e9b004cfed92),(4,0x284184084954,0xdb6c9b658a38f6265cc0af1d84b237a703d30e00317e90b4e8db6ee),(4,0x984884584484,0x24189133a81ae00963200003b9f84d801546a1ca18a6089f50d43648d1936f9b06008adb06e),(4,0x945925915905,0x136dcc8a9b0009c3dbb6e01e1bbcc02983109ed88d8002357ed1000d67f71182),(4,0x285185085955,0x506c004731f310c8083bce76303fc68000293fa70480b00199684886dc26dd93004eafe298056fa5e0e),(4,0x985885585485,0x10db3982c96e8ce6002573f8d8014be502a21b6c8460377ee7c3d8a0ef003167240b274e),(4,0x407207107007,0x604c4f68b057b6e6c8fccd8406b600ffaec22606847411c1931b1e00055dd0094000204f68609c17a1ba),(4,0x17907707507,0x619e68de986db0723367fda008c6911f9b04a00857e104adbc6d069ed2f0006a7d0460001907f2),(4,0x517417217117,0x6981b6a90dac037ed189a40d98043fed9bd846937db3918001e2fc160224fdd2),(4,0x127027917717,0x1819cb6216c002537e2660439bbba199fe8c003c6f24da5778f9ba4024bf800da0f0446db785145540f402),(4,0x727527427227,0x26c16c76c5e864db726dc2886db00b333682536d80016c3fca182a2e1042),(4,0x247147047927,0x2002a4fbe36a2f4af2074724b005b2d420c5997c013e1fe29845be40003119e06129f9939b0418c68ca01d46c3a),(4,0x947747547447,0xdb70b60030d9f82613fbdb26d92d84181300c3be82cc04d5ec0c0827800443c822),(4,0x457257157057,0xc0005eef536c0ad83720c87eba837861053444d8a8c04fbf6cdb600099a7d2db000daefa2),(4,0x77957757557,0x683916be86c88d4329b166c10e687385a86a94003e4dc08d8451befa25e),(4,0x577477277177,0x36a1f33600322ef3480220fb2740c1f290601dc172166db7ccdb0480009cdf92),(4,0x187087977777,0x474bb0dc11c051763f4029b6c0a052c3ea129b6dc29cf3007bbe50424df8cb9cd80097e782),(4,0x787587487287,0x6014496a10606e47800572f35412cc68dc9a41e220f9c00dfda42a1829bc688c0124e8cd3316fac000815a2a),(2,0x987887,0x4035e780020f3d52360c370c684a6030276011257dc000fcdfe2)]),(2359944,[(1,0x987,0xe8002e0dedddb7ce)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g26ok : ∀ e ∈ c10g26, c10valid e = true := c10good c10g26
abbrev c10g27 : List ExplicitEntry := [(2130568,[(1,0x987,0x18913ac0059c9d1510c0010679a)]),(2654856,[(1,0x987,0x3605567841c6c025ee8e6)]),(2425480,[(1,0x987,0x36c00a93a406b61b19ecfba2a)]),(2261640,[(4,0x985982981980,0xc0e6ee000e70d418dbe64600142fb1480562f8003897a052011c1d00cc0564c1a8426d20260ffde0024d7a2),(4,0x957927917907,0x98105cd18a9b94e09c643a809801837b1e9c1801c1af55029d67304804f8bdd1b0672780035573062),(4,0x287187087977,0x10007685e6a800805ef14c00b387ba400e91d0937059439d14d81c13e00044fd148644f017388bc5b6dc2),(4,0x987887787587,0x6000103dfc6152fc00428f8a9b6d82c390340001d2bf5900f893dfbb00785d0d28600488f9a200176ec12)]),(2785928,[(4,0x985982981980,0x2161c3001caf4a4db3aebfe41936012e15f111c22b73f0031d9f11001067b46812ed18400d20662da12),(4,0x957927917907,0x5004d2fa79b6d8acc04ccd80a5cfefc42cfe02106000b7f681191b0d324f200c641e002735ee30c7df6ff45a),(4,0x287187087977,0x40097b4f47eb2000920fe6ca1e6d80008f5ec98581d1c330326a1b789bc760dda),(4,0x987887787587,0x18905d200ac4cf8d41b3c8000195781a6c536de11b6e9b6ccc0396f496)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g27ok : ∀ e ∈ c10g27, c10valid e = true := c10good c10g27
abbrev c10g28 : List ExplicitEntry := [(2101896,[(1,0x987,0x8747cdc3460bbf98001ef7a02)]),(2626184,[(1,0x987,0x2007e77615b2832)]),(2396808,[(1,0x987,0x4c005183e9100236fb26)]),(2167432,[(1,0x987,0xdb6eb600893d82)]),(2691720,[(1,0x987,0x10dba364241c00518d1a2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g28ok : ∀ e ∈ c10g28, c10valid e = true := c10good c10g28
abbrev c10g29 : List ExplicitEntry := [(2527880,[(4,0x985982981980,0x140436b001726846c35046beddd4314bd5e000213d429a40e98ec026d1cc182c09ef58412a01187c000131fb33455f87422),(4,0x957927917907,0x436db0ca8e4290c18012219f05b2634da8830203f00088b9004c04283d0a6c075a43f16),(4,0x287187087977,0x9b0743478f7b68cc98f20000226f988dea9a0573a4d405329fd000146df4726d89604dca),(4,0x987887787587,0xc439380085b4819b6dd286d5c42b5a22208d0966d1d310d801544f16d8008f17ea)]),(2368136,[(1,0x987,0x1b00bc46e1eb5031ec1d862)]),(2138760,[(1,0x987,0x2336d0325b77a5a)]),(2663048,[(1,0x987,0x3688b5fa6432236d92)]),(2433672,[(1,0x987,0x46db24db16)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g29ok : ∀ e ∈ c10g29, c10valid e = true := c10good c10g29
abbrev c10g30 : List ExplicitEntry := [(2269832,[(4,0x985982981980,0x100263fd20a1809d375f49b600e17a5a602afbc000c8778269a886c0c551df969b00008bde01fecc1ba),(4,0x957927917907,0xd93c9000eef7f8a6db789b649b01fbcd199b6d8bc8a021ea7992),(4,0x287187087977,0x3604566c20e4863f5dbcc00fc26ac0481c861b04020ec1ca22040b80d83263c1a7000b5c7608c529cdb7a4dda),(4,0x987887787587,0x26db666c25eff6e9819ef00174690b0417bb1e8c1b0b5bc5d040ccb464d3012947b412d8306f416)]),(2794120,[(4,0x985982981980,0x6dbb200983fd8e64db051830c15e435cc737f800841b00b60003cff7e98354f0019573d2e4fa1f2),(4,0x957927917907,0x8c00e49ef93611d69eea1acdb16008616100336d8902e0009c7a62683ca1d4d800503ee4d92),(4,0x287187087977,0x901c533f45680a060d2861aa623f4758610fb66c572f9b036db769836a0c054cd6a0221b60e),(4,0x987887787587,0x8db6303941ec1a6a356ce5d89cc1400204bf8db6c926c786b7fe8b343f9ff00078da2a)]),(2376328,[(4,0x984982981980,0xdb45835e7dc26c00af967bba1b0821243b004be96a0d9adb045360d0dd452a9fdd15cdb26),(4,0x947927917907,0x360025997c8c1e9474b664dbc7332600f143d9300ecbfed96c49c0696c9bf3405fb2f982),(4,0x287187087977,0x2650f27475b6dd886c0b2896000a5bd425c8010668d511805cfede821800971f090126fc00168f40486823ecfc832),(4,0x987887787487,0xc18b3f6dc5a8590000c72f4732afc6004f07a01b6dbb543641f0c4cd399b7898243bc0042fef05b9724de5a02)]),(2146952,[(4,0x984982981980,0xa05a1ef6f01f8f7a9b61beaa5e42461b7ecdb97ca9a1e8f66d80328c8fa04005663dfbe),(4,0x947927917907,0x50d6021537cda0235020c58600020fe9ccc0bcdf6f0db692965d8026dd2800049c7ab36ca0a201b17f3042),(4,0x287187087977,0x10db1557fa372ed84c58f6806da0805c6a08941807cae418db000b49be9c59c3d8002d47ca028dc00a139f2),(4,0x987887787487,0x282836e8dfb61009a073404d8035c3a026c15bff8000527a622149e02aebafc2200248e0008d3437cc1665d41ea027f3c00050ff16)]),(2671240,[(4,0x984982981980,0x1b6e750774381800dabe86a864051c431b0a62f6ce74d01907000c2f4b260021ff9620186bc0069a7d072c05117801475a3a),(4,0x947927917907,0xc0c39b081152046b109a329ba00647fe102100ab30efe44cda0017c3a0d21c1cd832330224bf9a28963400683ba0a),(4,0x287187087977,0x581c7860092d6a146c889ac3d6db6e98429f46c8d811ffb629b3108d7467f236ba00019e7aa),(4,0x987887787487,0x180284fb010c17f3f41a58053ce68040051ba2a605dcf000085bd1c372600b51ac02d08425800d8dec5aa0c0102ba12)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g30ok : ∀ e ∈ c10g30, c10valid e = true := c10good c10g30
abbrev c10g31 : List ExplicitEntry := [(2441864,[(4,0x984982981980,0x818003fa7b901aab90d9936c1da157dbf3553001794bfe8f5980434c000aef6829cc4c7ad182d9a1d380064da5a),(4,0x947927917907,0x436c580509a334836002535f65a42f01750b4dbe300dffc8038851c002abf62db6dca),(4,0x287187087977,0x10eded443086040bce5e8eb6db25efab98262c04b000b93b1260309744b36c1c20fe42c60d9cd49d6c22),(4,0x987887787487,0x6d5df53a181b0095f21e89016c4d00c0b699d874c0b3c000181ff1b6c99394d9a)]),(2507400,[(4,0x984982981980,0x9b74306d51286158f97425b1f51f8003bcd0d26802bac9d80a4ecc8003f18bc110c309ee001d54e8230314f000a49a12),(4,0x947927917907,0x101e6d9ed53a01572187422cb2bb4f4d8008fdf94a082e07c3b0336d18a0db160695428f3a83a),(4,0x287187087977,0x613b31154761d4036aef6e148bb368cd9847d600617d14c0c57d832836d8108053444c0496dec0001e37b3e),(4,0x987887787487,0x3066a6a00c8009aacf7480ca2f6080258f6e986127b6ca032cfb0002c33c18ec380989a3b36c00298fd2)]),(2278024,[(4,0x940920910900,0x9803e9b9f06c6c82f8000985b10ca1b0c7241d31a8100e9460742a6c00503e66c0e9459d0ac401f6e600001043d130066a7800042cfa6),(4,0x280180080950,0x286d91ba06440f98250800d7e2bea60298f41a583000641f4182866a860c1ecd76008db0086c9f60e),(4,0x980880580480,0x80a5fc0022dbfee863853fcc50db3461109f1f4936df26c4372e002b986c58c7ee0000fd7e51c13840a6878bbe8df2),(4,0x941921911901,0x4008c8eff5218050e8ffd11be325e0300089f41530148dfa820419c86c93856e16fd0311803fa79042),(4,0x281181081951,0x50d8adb608401cfb0013eb60dedb6c52d09d0003ecbf88fec1607b849b6a6dcbe),(4,0x981881581481,0x60b6fac1a6c0d93780003c6f34c363a60021f1e80a18ddcac00577ad2d50d8118e2cfb5801f0df498099de7e2db6c2f9f5fd852),(4,0x942922912902,0xd8001beaf6320000f95f826d85c663f439b6c1344af649d39368b6c004e47e91800fe9f16),(4,0x282182082952,0x321a169f1ba4044ea0f005dcd6044588db0dc9b6d8a6d924000559bf93158fce0c0badf8001c55e6e),(4,0x982882582482,0x26d9506011f8682cca60ec0023fe7a6d48703a1d040603608b9d04cdba413e60f0dbf4936d80351bf60e),(4,0x944924914904,0x251e001019f5260405563c936c5f5bf3c80d6c035b0b7a2506d9b9b6db0708000384f73604e19a812),(4,0x284184084954,0x60031ac3e86d3b4c2b9bdb6ccc809b6da0222f6d10577cdb0e45f40001703f82),(4,0x984884584484,0x6c149fb36c0e4cc004db74304dba0f4c014dc0f366720bc003e6e840b93b81510c159c60013c268ca477346),(4,0x945925915905,0x4023ff72306d93a7d11d1536d802520f31bc720d94c001de78ad81d87440d4d89bcd1a59b6daa),(4,0x285185085955,0x1b00f5b7f41850c004a90f84dc4787f8ba590c003fbf11c00ff1876040003b9d8a480021ff6e90011c22f56),(4,0x985885585485,0x901bd9b62d46daa484bcd0ec2a22f7802c47800040fe8f9b6430edb285a12da03c7d635014c6d9de974dd0eb007ebd802),(4,0x407207107007,0x6c033eff7ae4011d7ed911b46d8020ac78a6d88d28ae8290d8292c13d1910c24036000a4fc8056db06),(4,0x17907707507,0xb036227ecf431a0fa3bca065046e5ac1a992d994d8d79000badfb320044eb53eeb6db6a21814faccf56),(4,0x517417217117,0x21b724bc9e000f9fdd27b3400315ffc08c4b637e869b1d8a4c0007e3b0d36e5103027007d0e43d400509f72e),(4,0x127027917717,0x411d7694b600ddbed1301eef800121de6500ca43000d03b40ecc36d8a41fe9a851005555fd48ccdb603ad70fa6),(4,0x727527427227,0x40083e7db892ba0a6d800069ef128043d5e8c1cdb2e2b55e4189b6d928300abdc8110062760003fba2a),(4,0x247147047927,0x5012509a832236dfb07cdc002297b37600371fb54100b8974088122fe6881000610e501bb6d800521bf0e),(4,0x947747547447,0x50db24107fd41eb18000582fc88daf1fc600081469c856cc874487082e0033b8e82cc3701f2d1bd044c02d1aa),(4,0x457257157057,0x26023a887d18c98e6696015a8b50746c0b77a9b40499056828a6a164e9360000a5fc080701744016),(4,0x77957757557,0x1b6808180006c2f54232e8d8260e883b0a536c002a35f82453b200063f0f94d807fd7282d306dbb6),(4,0x577477277177,0x85145061d29780011ff4029b6c000403fe9b7a9b6ec8034b77fca30d80236c3f3241fbe),(4,0x187087977777,0x618fc06478740ba7fd1b648db09a2ffd8436db78c900338a8fe6802335a83394000737ea6c23436000a539056),(4,0x787587487287,0x1007895fbe6d800b5b0000963d130c60e876f685e8e3e80944307a3d2463ec16e74f5b6db11837ae),(2,0x987887,0x600a2fdc183f5c8355057d9f42980517edea)]),(2098312,[(1,0x987,0x11b706db2)]),(2622600,[(1,0x987,0x1b68fa6ee853615c423d82)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g31ok : ∀ e ∈ c10g31, c10valid e = true := c10good c10g31
abbrev c10g32 : List ExplicitEntry := [(2393224,[(1,0x987,0x36018e1c20d2f3cc001bb57da2)]),(2163848,[(1,0x987,0xdb000ca37eaa408120f87b4d6)]),(2688136,[(1,0x987,0x10cbc1db58202a6d8001f87ba)]),(2524296,[(4,0x985982981980,0x61b76b6c05883a01230bef45841a6db609082cb46d081dabc00c49fa26db84c006cdfce),(4,0x957927917907,0xdb60001517d0c31d5e1013280063c5e4100f9cbc000331f9a42bf3065357304c0cabdb666d840a1bc83a),(4,0x287187087977,0x23604097743136d90d93c9b64c00d4a9f24438145d8e1059b6b02698167db5055b64e),(4,0x987887787587,0x100483d69cb6ca03dbd14e6db6360119cbb10e90002058f36c08a57deb9b005b2bfc21b6dca)]),(2364552,[(1,0x987,0x906c6d800e25f06)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g32ok : ∀ e ∈ c10g32, c10valid e = true := c10good c10g32
abbrev c10g33 : List ExplicitEntry := [(2135176,[(1,0x987,0x4b041214c040d39aa)]),(2659464,[(1,0x987,0x1c1e5ddba093690ddfe4076)]),(2430088,[(1,0x987,0x30aaf3c001861fb10111643d6)]),(2266248,[(4,0x985982981980,0x406e03dc04d1e80049cbf7ce6c04fb6000b57081c9b64aae98019cb99998000b93f04c30057fab2c074c3003fffbe8e),(4,0x957927917907,0x90117ded0320a4860030c7218e295f01090dc8110145a30002e1f4266c3cb13dfbf605a778001a89a22614e8ba3b10a3440d6),(4,0x287187087977,0x84348e004505d83941b04db00025afb3d0c00557800099bc911b6e48eafccd3040e65debac02e),(4,0x987887787587,0x1400545e84b58032057232c865832810db0eb8fda02822ed1b330101f9a624014c7e60e10d45a)]),(2790536,[(4,0x985982981980,0x16ffd0376db0270ae00012769c9b07c37f604580248000dc1f310000a75ef5310d930000cffde2),(4,0x957927917907,0x4d8449700029d72068021a97bf536d9113acc1d2180006ca9f0b6041b7a1b980fb7b62d6c0085f7ca),(4,0x287187087977,0x21b25b6f1e24820a5586802362cd81079d08131ea0da26c002e5fd30bcde6d82),(4,0x987887787587,0x401caf509396725d8000685a7a237a46ca00908e421b4db0005111f844e75000058679a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g33ok : ∀ e ∈ c10g33, c10valid e = true := c10good c10g33
abbrev c10g34 : List ExplicitEntry := [(2106504,[(1,0x987,0x6c8446db06)]),(2630792,[(1,0x987,0x1b000f753e8d81f51a83be)]),(2401416,[(1,0x987,0xdb6a43fa2816)]),(2172040,[(1,0x987,0x6c0028d0fa6db6ee)]),(2696328,[(1,0x987,0x15db46e46083bd5813496)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g34ok : ∀ e ∈ c10g34, c10valid e = true := c10good c10g34
abbrev c10g35 : List ExplicitEntry := [(2532488,[(4,0x985982981980,0x120b2fc5e60236d8a4836d9ba36d8a6db000483fb6c5a3f73849b1480982e0026879ca),(4,0x957927917907,0x3602ead1810019efdd336d83e8c00676fda63a275fdd2d903549bb45c9d4001eecfca),(4,0x287187087977,0x36db3900208fb68c404e47365b6089ef8001525a02604097bf530025a3f136000a037e26d82),(4,0x987887787587,0x9bc23009f06e8049804c1e003fbfbc36d136602fd5dde9c8862caebeb0126018c23ea4374c01bd97452)]),(2114696,[(4,0x984982981980,0x6289bdb15b6f98a370258e6e500dc8b506a88df1b6001937923979a30019877f991c2),(4,0x947927917907,0x7a3ea569221b61a00dfd2d9b7818ee4d30d810563d830cb5840c63475e0018f6b0226d800207f8304b060043c6c4a),(4,0x287187087977,0x266f26e001fdfb062685c47c74cf20edd0260d4341d19336c8778d61f62022ae6001d3ff08641c800003cefe040f05523ba2a),(4,0x987887787487,0xe59f25d816a0d849198003f5d0e937aa000291bc14c0071df4300e29b3fd2d6e86c3f882ee8432306)]),(2638984,[(4,0x984982981980,0x7323d4b46a163fc346d59e6d0770810c3003663d92311f6cdb6a09ea48d41b27f0b23b0d0db0006367ea),(4,0x947927917907,0x6df9b60fa39a763198c06bc003eead8866824478696c8db600b3362827fe000512fd1cdb1183f3f36de2),(4,0x287187087977,0x36d93401e314fb4d870c1ad404202e7e7280d300fa065009ba00cfa4790841037a6d940d83a22),(4,0x987887787487,0xdb6ccd80a943d1e930001ca3e66c86379e83454804cdf412402d5f44336c10327cfb081183b2192)]),(2409608,[(4,0x984982981980,0x200138fd81b6db24d886c046c0057dffb109d1848a680003ae79b9610a1bc0002edd0cd80f7cf402),(4,0x947927917907,0x110c95ac001207616040032d6500b900bd22ffc6c644af9926c82e828000428f04c1db8c0029eea062862),(4,0x287187087977,0x101befb686d1aa75a384db6cc281b769370b4000515e098ad99c87664187e000d479046),(4,0x987887787487,0x36db642180a140fdaa616474b6db67c6fe8a9b6004d9fbf7706bfd68e14c000172ff04b1a30000751f2e)]),(2180232,[(4,0x984982981980,0x6c005e49e640c1b00947a399b0008efead3ef90146c6b0408101541e82e46b0711b6d8a),(4,0x947927917907,0x6d800449e86c073e5edd249eca8bd0eb6c00776f676c3914e00158e6c3982e8e6e136dbc3c76ba98000ffda5a),(4,0x287187087977,0x1b02b9787f1209eb88602daa7486828118aefd82750fc802860003c9bc136d8344dc2),(4,0x987887787487,0x1003145941a6c2b80c0088af604cc06ede6a4d800124fab230863fb025060027b3ed4db94daa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g35ok : ∀ e ∈ c10g35, c10valid e = true := c10good c10g35
abbrev c10g36 : List ExplicitEntry := [(2704520,[(4,0x984982981980,0x16b7002ea3e4f6c0028f6fd39b3342cf000089fc1a32ba5d84049b67248af432d81e84a8f143076a50f20018b7d8a),(4,0x947927917907,0x202581eda880068ffecf98b33f21f880063b3fc9943c600944f364db839e2cf6166c004bf7da),(4,0x287187087977,0xd052c1b32fba4d84ce3d0cae8f00dba74430b01e9800f17f04db95a8021067c852),(4,0x987887787487,0x20009fff9b145a39a2a001d0f0002a17409b689b6000204f63075eaf60c40817d800521fa5ad800487fa2)]),(2245768,[(4,0x984982981980,0x6db6a0d8da80001b02fd63a4346d9a3662f923a8522b07015b35016d980176f4d01c89aad81d352bfb6),(4,0x947927917907,0x43633d6740587d8b001d176069b74027d67e6421b04219adb6c120fff2008b57c8000584f92),(4,0x287187087977,0x4cc8d1b6aa2028bb1e40519273609bb48f8f0223592fa726ec800b89a0097bb46de2),(4,0x987887787487,0x6d8e7f1600075bec0936d8a4c0abfb3a08c5109c002ead887d34487b90ecdb66a812d8d8b5835a65032)]),(2770056,[(4,0x984982981980,0x8600879694cdba4a011ecf1b6039e8d71ec314a0a0603e469886791801df990c52378c86c007ebdfa),(4,0x947927917907,0x9c7808935804a0d8270bba1bcc857ba36cd80acfa8022203804e7f216608dda6809efb9838a081a7299a32),(4,0x287187087977,0x1b000a63f8040db74e246e9c002394d8a309ba3c69e6e9a0c00104278a6d800953d08023a6000dbf080de),(4,0x987887787487,0x86821b7ac9bb23609300149fee78d7f3c862c85438e003fcdb0cc202819671f1f422)]),(2540680,[(4,0x940920910900,0x6c7c5e3cd414db60a6d80837f48589373a1a46dd1912874394c16568a84c7f9c2),(4,0x280180080950,0xc4a6399a4e06430000565ee88e8f5bd180c0eff6049b09a7fcc0846c13603daec5220000d3de6e),(4,0x980880580480,0x1b03bb8d14d804765bf5c400737c841b6db04c80cea1bd196a1c38400418bcfa368d7f2486a08e),(4,0x941921911901,0x90005df1eaa1b6d5f100007e1e46c00422ff0988e38e6d08db324455fa521000618f6e2a83007cda0a),(4,0x281181081951,0x8c036add0c60c8f46c984d9b50d9280172f3762d46c00009c9f048c001bfbe075c60149f42a),(4,0x981881581481,0xdb6db080000e27ecb1c32e86a602033f6e9b0023e0f9181acf800515a0261b6d0982),(4,0x942922912902,0x518e6c49eaa1ec17f2af409b0081346291418390e45d288017958408980c41a8298ac4f412),(4,0x282182082952,0x11b0ae70e10311939e4790edcc1721e001549c8111a807223f000108345536cc90303e1fc000eafd9f4830055f4faa846ebe8d82),(4,0x982882582482,0x3002c0ec0c20037f1d352608947db1460bdb3a01300155747e30db64981b6a6d8506abc842),(4,0x944924914904,0x1b7ec30002bb7f900d08f6cfacc4e5e8810c5b3d8414ca0016ec6866c165a700090634866c00f1af9250182f439066e),(4,0x284184084954,0xdb666c00d122f9430c68f1f16003399741a2181be29eed0c00011c3d826dbf0c1b16),(4,0x984884584484,0x190366641d3c007d0e41826c7f4e700037a34b52000b118000d47b0179809e1f762017397000604ea0c9b0067aba18a000542faa),(4,0x945925915905,0xdb7e4edb10e8c08d4af66b6772b60020f761cdb00b71740246db636de2),(4,0x285185085955,0x1b606c04498879a6d800090ff55b6ea6dab61053300005513c98c1b236df2),(4,0x985885585485,0x6dbb7d03fcc5204c79b0e1cc054949fa9b00f4cb701580003fa7da6c00306f93a1331cfd817e),(4,0x407207107007,0x160db6dbe32c0e01399f206e50c49985c3015237886e9e6e986c0ac13ec2b36060df20e98805393e3a32),(4,0x17907707507,0xa18061fedc6000393f46c342c01926104ac1b039089f4088200e8eba3b6d812f0bcf14d80024bfc118a006),(4,0x517417217117,0x2681830c5755a80a6da26800002aafca6022c7b074863bb6dd0c9cd2042948600010fe9eb0213d0de),(4,0x127027917717,0x1831525edb0502849c00293e807a86dbf721b00a06e8814e98eb0ee6c37268f9138b805a3c00100b504621b86),(4,0x727527427227,0x186d5a8000eadfb673043a3d404d8019ecbeecd06c1cc0cc2a50dbd1836d82),(4,0x247147047927,0x980e3fda986d9230681c428e3417a3608606d9b6d84c5f5d0111e2db486383f9096),(4,0x947747547447,0x1000022af72603654bc80d4d8047777b63142fb0022f5744b236c00ca94fb9815df326db6d8d8046670001667208e),(4,0x457257157057,0x218000293f1362b43bed5200d2def0c10bb0038fd3136e521b273f7ee0ed36db24d03807e1a12),(4,0x77957757557,0x1b00c857ba3601bd7ee131c5bc013f3a79b01490c0008bda402981716f6e21b000cadfb3986dd13000779e0e),(4,0x577477277177,0x136280b5b99bc203e0019913e69b70a6131f3db1b669836f7b6005db0f336005dbc2056),(4,0x187087977777,0x10c0805ed4d8005f87c130765bfd82c1b0594871a6a401f67ed81b065b2e7e9b6e941ec5f302a),(4,0x787587487287,0x1b19009f410c1a3378c2c3a0ad80e13b002601258bc19b6e1200c2f08110c23809933ff47b6db16),(2,0x987887,0x4370d13362bbd1c9b002fdc00088b4a6)]),(2360968,[(4,0x983982981980,0x26021978000fd688f6cc893c4d31118001727a2d83b177b7e9b403fc07a69858fee120192a790a585d7e7452),(4,0x937927917907,0x2003b61d855b6d8b984cc2c005c2fb026db0002987ea4db055b06ae83d21e7251af720e40aa17a22),(4,0x287187087977,0x31accc2017191b8037ee8f74c4c2bdb108007945faa10db784e910c3fe5c7419b6ce),(4,0x987887787387,0x100510d1d2c0c019fd80010b361de6c472039ec3b617f200413b6c42613f66c0b90d813a87b361f14e789b62e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g36ok : ∀ e ∈ c10g36, c10valid e = true := c10good c10g36
abbrev c10g37 : List ExplicitEntry := [(2131592,[(4,0x983982981980,0x136c00207fdb880178365072719f6d5c851979d738536c48d81ea536949223c9dd834d12229a3a),(4,0x937927917907,0x5adc8004ad9be2411b56003dde749a8232c089b013d1f4e558068ed7464c33ec67000e9f4f5c807588be8c6),(4,0x287187087977,0x592c51e76406cdedb33989bce3841282d16e0007bbd0ed3619541d084600575fdb360b80afa075a00395b940c5e),(4,0x987887787387,0x13003267d8c34e8e1ab629e6d843464d3cc090c9c007ebba424db9582476c0267dc7d421506dca)]),(2655880,[(4,0x983982981980,0xc6c9be000ce7f776dc17cd77402602e7f64f20159a49f49b0110ee0003aad00c0a8180085ba0d23cd0f830003f6b4c6db00653c82a),(4,0x937927917907,0x1607005bf2fd88c80d36031eb480d9b6f136c109711d006c3c5e43166db646da0c6d17d00a),(4,0x287187087977,0x6d909e0cc1a1b000407f93410e4e0026279408e8d800617ee1236dd9b2802f3a180010674f4da76a195e60c20c6),(4,0x987887787387,0x109846932fad1e25062d6efdc3b079273644d338026db6821a006bcf000899ec6261127c864411eaf7d8a)]),(2426504,[(4,0x983982981980,0xc1b6d96dc1ca99d056c006d0799a6f1311ed3000cff90e4a0cd3913da00662684e0027de1003b6d92),(4,0x937927917907,0xc36d9902bc6013b3083190210efbb11800a61f0cc35056002850e846da6c843f36dba),(4,0x287187087977,0xc026343a116d800243de0c44c700ff5d0c4000c83e2ca0d8a436a393021cf61fa146be002ab9e4e),(4,0x987887787387,0x4002358f7cf5007c37a87266398c009aed835a6cc80224fa4a600e45f608f6b2000918fe3637932d411e)]),(2197128,[(4,0x983982981980,0x4687b7aedb40770e19404886c000bb7f4b6deb8a0c003890fe41d25b001ce168ccdb68b0ff069411168012165f26),(4,0x937927917907,0x11b78430dc26681580d10d41d2241c01e4b08096c0134dd864d80e8acd190c182),(4,0x287187087977,0x60f15c00332ca0366450498001b4f44a604b3603d5f741d839a5a608dff1789b07656f7c9b6c4e208b5bc82a),(4,0x987887787387,0x36db340387660dd810000c1b3c13e9e030ff20a48103ac8000727e69b6c22b90fd09436db2)]),(2721416,[(4,0x983982981980,0x24054ab800599fecc82a65a335323a30668084669c4acf38002def4032a3870019b3e40994000bf75091180796df43a),(4,0x937927917907,0x111c98253220b80114bd88c36c98019b3f10ccaf800b57f729e0fe91790713499800726bfa2),(4,0x287187087977,0x4be9c86479c98be8d523fe60fe12e1039b002ed3e29b0569f6216c01741a3228180bcd8f9018428012860f610e),(4,0x987887787387,0xc5e139b6230000947f1ca0416554c003a6b0800d80e2ffa83b30a8b80203d8b40115ee834166643d30ae7b0dc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g37ok : ∀ e ∈ c10g37, c10valid e = true := c10good c10g37
abbrev c10g38 : List ExplicitEntry := [(2262664,[(4,0x930920910900,0x1b612ede469c6d8002dcbd511813ac7d804a0530080bba216d667e692cdb64e4d81b013bf761022),(4,0x280180080950,0x136ed0d02092e4314ccdecff66cf2d3002edd8a4c1c09800923d0421b01dd060002d5d2d26000425f2b00b313dc2),(4,0x980880580380,0x52bd1aad0bbf8031a1d259b000284f25836da31838cc1c3d80558cd11e4a3a8000118fc1b5eb56e5012),(4,0x931921911901,0x4603b0f000ef8f907e3200960ecf57c61b764002fdf7c9003519ff0c00e17d8726d1698600089f90632306),(4,0x281181081951,0x1b0141d3bc4db6446c000f0dec60608e8466296730010ce65002db6d1a60b5dedd13c6),(4,0x981881581381,0x803c03de0329f6df2288e02205ba3934073fc1a33360691a308354ddbc00dd5cdda124e801dfbdfb1192),(4,0x932922912902,0x36425285bb425003f95fb2536d046c128323080ada5edd36c0461e6dca),(4,0x282182082952,0x218009d0bc0206d24ded99b003c1fc930ea6d9d8529b0005cbf225fb00c7b414c2afb30625800134cfba),(4,0x982882582382,0x80635fb158680fc005815a03cdb6a9157b6f1136780455b40891b0396adac0e936004dc3fa9b6c532f9f442),(4,0x933923913903,0x34f680054e0fb10065ffd0d0401cfb9821606147080591036748736a30d92200d547000157b48221e8011ffbd7e),(4,0x283183083953,0x6c0e6f9ba8c1a62b2c0b4db2660d92f74f2112a3a1b77a1b6007d75f4e6db0236c168c5f416),(4,0x983883583383,0x46c00047fe091b644e7e86600aef45536c00044ffe08600b2ba11fcdb14dca),(4,0x935925915905,0x43236c002177d14a1f26fdcc01761f6c1304026d8000edbcd0d5bca0080034e420a000181fe2),(4,0x285185085955,0x4009f5cc0c63acdcf5986b9edea62159cb3fd1d980a4fdc9b6f14de8c2f013fe504a),(4,0x985885585385,0xdb68cc30004defa26c023af46307901a7bc2f4b4b30c0201694f10db6a201f5b9ea),(4,0x307207107007,0x6db64606f9d8148c1b08236974136db54509c000618f686318da5800322b90072362810006816c12),(4,0x17907707507,0x11ab80abde40cd81704f0805180686d5a6362c3a872800c9bdcbca0047b8d248c09dfaf402),(4,0x517317217117,0x6c004032f93600a4dbcd0de3082db603347e8cc9069017a619d2bbe888c4746d8af250098004f7eb002),(4,0x127027917717,0x30586e003b6e8a5b3ac7f475301382fb3304493e84e6185348c000feec61a000a5779a6404a32e6d0631117346),(4,0x727527327227,0x6c0c24c003ae698b01ab7b04864b2c083064bb000d9b46425ed206300583e000266d1549be6d9a),(4,0x237137037927,0x10ff800ed1e8c4b60c0131e698981c7e00709e40246db6d54800641d81303a5f017fdd7e250c19829e9cd00ad56000813446),(4,0x937737537337,0x302ef5f6496bb9a336c0d372a830d1300745ef93635834c0005d1d009abef9820c1cbd02e),(4,0x357257157057,0x46e07e1d000ab7760496bfb8007e350f360019e7eaa083bc28c0008adc80a6db77300de5ee930d99fa87ec72),(4,0x77957757557,0x440386c368051f08d1aa50077b3d85336e9c7e16c325b5ac2ce9af300c9637c19017b99ee826),(4,0x577377277177,0x26c536c9f36db2406593d1ec436c16c130ffa40c8955b0d0610f8054d1a396),(4,0x187087977777,0xc0b5ef6c9b62835262125f008bdc8314c03d9e000565b005bfd0dfa4db57b03a6b4a6),(4,0x787587387287,0x236c001c55f46c18401e60843002e674838476d84c2d400802135800104745461bd3600438c0006f7a72),(2,0x987887,0x9b2d3af6a1a60bb0af800386fec93110dc2)]),(2786952,[(4,0x930920910900,0xca9b1801583d842c24d8c975077268623b070005a3c2004c03a5f6c6c00906f74bf5a002c7e4148ca14e),(4,0x280180080950,0x100102bb086d8002f2bed88df2c059a7b16db000947c0a001ac4ef9635cc09039c9b007cec7ea),(4,0x980880580380,0x21b3affac0012b9b04e800ab5c8126db6064609ce930507b426db003c409f2e4c28c02c60e70ee8001c4ba842),(4,0x931921911901,0x132263ad39d84b2400194e805062bc4e7ba78c0017fcf606c0f2e37d00cda405610ff800779ed8a),(4,0x281181081951,0x86000966f24c05ca8e8e481b3cd9c436484304c0130804200045de68b99cc1b26db86),(4,0x981881581381,0x301069ec0b036c9d8c68d218eeda301e3046c4ac0551e0001127a2530e6c0131980004a3a618acf7b26873f4c00392f21c62bba6107a),(4,0x932922912902,0x858e0040fed4900140fe8f54302d9c91e0cdef0231d4354db80873c013ae929400f8c9ac08d80d8b2182),(4,0x282182082952,0x3195cb4722d6d86000302fe2400f676a1c6075f6000c9363dc8ce9804dc9a58801da3db84a7fcdb931cadc011b1c2026),(4,0x982882582382,0x14042832191829cce835002d287e06838810c000557b0a983ddf989b011975821886d44b4741a),(4,0x933923913903,0x19872981fb2fd9c7d0088c000b3fe46db04db012e7c000a179006c00bf3fca6c92c7eca0c6c8c9e),(4,0x283183083953,0x4d83925cdd150097ef0000bcfd1c41351dcdcc2d636001bbfd1290a0c9b0117ddf950014be886db238472f442),(4,0x983883583383,0x45fd4600207b445a43936d80a0c0090dbc5200985b08b6c4b777b6259a10a26e8dd84336),(4,0x935925915905,0xd84457b68f6c1a03a4336db07605c34bfc246dc1803c4f600040f68ae6c1fe7ef137de6d82),(4,0x285185085955,0x136c23b25e8208600807f669b2323bd8037105f4fda4a48fb0084b62cc243d800b9ba3a60e8e180023a72186de2),(4,0x985885585385,0x143285a52d34018f173cd36c180e99074cb000122e90a4001881d34326e400025af8b36de086d85d3097a02),(4,0x307207107007,0x6db31870a41804969b41e16e1a5a6c5d11f4236db609b64b1c1ea),(4,0x17907707507,0xaef474d183534e39026c8e3023766d825babdb9b001746181ecdb669293841a6c130b61ca),(4,0x517317217117,0x103a4721a26e936f1db6c542eafe003b39a4bb0a2fc00f865e6c8054d72801401027b60e),(4,0x127027917717,0x14340b2911d430db00817b08154805673c002c87b416d0c71a6d2d91b6486005f4bfdcda60336c00149fa2),(4,0x727527327227,0x36001757b184923d43534d820300479032b4573b46e8db6dda100063a3f888c074e8bdfa),(4,0x237137037927,0xc5858c87c30c010ccfaa43801992c7314c299bac0c5cd080ae3000420e43c280db04c6a3de6009383d8364180193bd8a),(4,0x937737537337,0x6232e43436db443aa9a0010cf5f35b62ccd12fa3c34031631a526d87558f20050c7fb63b456),(4,0x357257157057,0x100ac1f080d602bef4a48483cd8c21be5390c98c89a35179bd0ed6db000a94f25802c3dfb6),(4,0x77957757557,0x1a439b03609c9f728850452f94f491c000a1dbc1304c105ef8992236e8d806be1a822),(4,0x577377277177,0xa02936dc11b6c191b6491b6a9b60131fbf32019f39ac0ef31a43f468148d86002),(4,0x187087977777,0x360755f8003bc3a7bdb30fdcdb020419f8ad0300328fbc924ab6009f4690d8a21b00129f30709b60084adfa233006fe89a86a),(4,0x787587387287,0x8db6f143032ed3981510c01139d0690cdc688f41b9812fde000935b402c2f57983948d81f7136826dea),(2,0x987887,0x14370ec1a50e001c67d8866c028d69f00a1321b2)]),(2102920,[(4,0x983982981980,0x6db0004c1fcca1ff0e9e824db60003f0f3381b425d028900003f1e8b8b52f96c0337251ce6d82),(4,0x937927917907,0x186c0b001ffb506c6032774124c0c60da2a1b0400230f838332d41f2c12ecc0059165062),(4,0x287187087977,0xdb325477940cb0e61b000e6b840ccd814cdc00106f20c6c033c1d00cd8002e17f25b6db0644a1801906c01356089f9026),(4,0x987887787387,0x2810c70eca04458de6a98ab2c023079ab18468dd34ca707350258360064f7ecd45761b40f468000308f06)]),(2627208,[(4,0x983982981980,0x6dd07b5d18a6c0007ebf0b6b3800665f0cd8026d8fe4c3d430fe862db66e),(4,0x937927917907,0x6cde48c003f5d14d8001021eecc03e9e007bbc8393000b61f04db00bd2f471807d3c00156b50348401d4918000469a43580020087ba),(4,0x287187087977,0x60fb6f50c5b0064df615236cb0461c0099f4c7283b4bb69072db24816cb390d313afd1da),(4,0x987887787387,0x8c0048bfc6c0c4b7b7489ce6f4400009abd136e81ab6c008e52f466e053483c83241b000b1f5fae)]),(2397832,[(4,0x983982981980,0x2dfc86e16db34200027bfb080811cc0b4ff7890016e9d21c323d4158d03cc1e),(4,0x937927917907,0x2361b49bd196d824149d5a1086028cae9298625b00159f43301fdf6000445e8fcdb2a03ad803fda12),(4,0x287187087977,0xb3a39b05b60cdb7e60728f394a1b1e6f8ca0020ce7aa0d5c39ba6dca),(4,0x987887787387,0x40c19aa0c0129341611273668902c9b9a02a2852007e86b480235af4153006bba0a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g38ok : ∀ e ∈ c10g38, c10valid e = true := c10good c10g38
abbrev c10g39 : List ExplicitEntry := [(2168456,[(4,0x983982981980,0x6d803f8ba800d69edbb45072c400457e809a0cef7d2d2013ddbb0a91b6c60bc78f6ee),(4,0x937927917907,0x1f85d60b32802688e02b000630d2c9b64d8030fda04630001f43c136d4ae5c0020a7da),(4,0x287187087977,0x3600c480f72300475df49805d77b1587656829b7a6044dc002cad82481068b94126dfa),(4,0x987887787387,0x30d643a498c355bf424805c00f7ee60436d826dbe7081bc4436004e3d15b11c7d192)]),(2692744,[(4,0x983982981980,0x180429f424800ba63a2d3020f743761dc5ed9a6c00c491e8e506dd4d84d528e101a805087be6),(4,0x937927917907,0xd9fb0ba828c37c8c3c300457ec491ec4224bd0dd13d780007bbf861b24d98936002b97e2),(4,0x287187087977,0xe1d9dfba1a9b0202a6d81cdda72149b84db70ec012c4f432400713800122e9cfa2a032),(4,0x987887787387,0x8c00aaff2300abda5220118790f4c0263f40a1131a14ba6c1a6db5493b46e9b6ae)]),(2463368,[(4,0x983982981980,0xc5883005f0e8630bf6e001a1696982fdd1a3db6dfb2a8361dad823adedd9e32039cf5a004326500a),(4,0x937927917907,0x9b6ec7a3f60000d1ff14c31bf0055ae8021b76c83200f43b36db54c40001d57da019ed80030ff4b6),(4,0x287187087977,0x81b68988756b05943c7a1bb66dba6d803f65eed236c027afa73430824e7dc39ac39c86c01e89fea),(4,0x987887787387,0x305c9e008625fc141a3922b90db94a060e602cffb7246cb0683a833a0463e00cdb1fbbb60087dafa6)]),(2528904,[(4,0x930920910900,0x306d8b20023ebe805307c9e4450175a3cf12127c018376146314ff60046237fa6db3580e1ffdc2),(4,0x280180080950,0xe0096fd193c807dd600849e8348c035b7a83241800146fd2643593687e8c5b7291b0b69a468c4262af0031f3f618e),(4,0x980880580380,0x1b6c146cc7d6f404781e84d8768c0192b5044dd0d41c69e899bcdb142477b6073a1fd354426),(4,0x931921911901,0x6747506260453f0c0866db7a6c23069e80c83fd0c9197747498176fb53270879ba),(4,0x281181081951,0x261d4d0fba20d80fb3e0003257db33a396c300010ffb15b6d8a6db064184d0160c2010e4154c0db6cb0209e500a),(4,0x981881581381,0x75c390e58497e66ce395c1d1880a5fa219b01cc4fedd7a494d800623a520f9f46fcdbd6),(4,0x932922912902,0xe0db032a813466c086af08096c02b83f6a6c8dd50da821004b1a23a61fd69cc1500b71e8dc74006),(4,0x282182082952,0x60a1346c5a6d5853fe6ea197a300160741aa1b1080197700099b4e49000c71ea12d94f5dd82a),(4,0x982882582382,0x6db7ac8e93a0157abe80a1b00029d7a334d033c68004969f09b6d16c00f29a82a),(4,0x933923913903,0x60b2b74057062e7c000ffde29b0be9f60003fbec2a7b1e92991990fe80198ff7ba21b0480a98205bdb66e),(4,0x283183083953,0x1b0936cf506366ae7643e4d806153c805211684ec21983a20f724c21d79a82a28364a34faf4f240c6),(4,0x983883583383,0x601671e8536d99d0361df24e5000430008dde8c42558036634b2c001ae721688c060b15f20eaf014a7396),(4,0x935925915905,0x6dc12215750548621a80296fdb140191439801349cff20e540600db5d09241bc36dba),(4,0x285185085955,0x25664003c437ccc0257345611a70001c7fab36298bbb0e8936d143455a3723c3c013ef081aa),(4,0x985885585385,0x8640c32df50f6e24794ad3d4c82d818ae8e941b74b6c04e379207a46000675f4222b9ba),(4,0x307207107007,0xd43a483380092d7aa35cca086c581cc8dbc12cbd1bb8d80cdb643051a8fe866),(4,0x17907707507,0x1b6e1b6c019f85ea9b28092baa72164002073e90b0394c0d926c0866ee502a9f2),(4,0x517317217117,0x885e002693d847090393fd05b6c000c83d934190f96e361ca06e11cf200f50c18af78000e2fa848d88e01359c2086),(4,0x127027917717,0x200047dfe440527fdbd61003008d4204008ff406a182a14f281c4301d52e814d8740bfb006c04831a12),(4,0x727527327227,0xd8470000659f3586028e6d053300d79e000f39fed6c5072388f801fae8573ca6029ee102336006f184026da10c840ec22),(4,0x237137037927,0x86420468ca1804c168ef840cb616bd801666436430010bbdcb263e03e1e769b6e8c1c6b219a),(4,0x937737537337,0x9175013783587ad3131411fd0e122f43000573f14300188fb5202987b7621b00078bf482002147d92),(4,0x357257157057,0x860089350536dda6d91b284330db1b05bbd79054a00236fe8b3000fb7dfa),(4,0x77957757557,0x60837db3a2835a3360d3236c750609faf42336c904bf3a05b1ceee68880dc31fba63f5fa356),(4,0x577377277177,0x46007dba3080f4bda863236c482858040efa199b60001b6fe4db7ac8af7432486da2),(4,0x187087977777,0xdb02282e88680e0dc168acd91e7a4837a9a0339cba2cc000cff414d801a5af92603b6ec42),(4,0x787587387287,0x1b00089fdb980ca9f604cc07f7c006347d8100012a742b365af0f4b2415360481ced90d82),(2,0x987887,0x46cc8d8b30469a823511364c5c842)]),(2369160,[(4,0x983982981980,0x2280f0787d001868b73768666b0077874708e53601151e42cca6eeda0179800a17406612f7be8d6),(4,0x937927917907,0x21828360cf6c14810c4741c9b518d98544300817fbf236c005c75e4e),(4,0x287187087977,0x281b74a14ec0064af6c12140431b8bf475b0195bd1a9b6c8b0720b39207340bdcc004fda21b0608e7442),(4,0x987887787387,0x300a896102187f90a0550ec2ae8a6829363c8154db4020b4402bbe74661da)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g39ok : ∀ e ∈ c10g39, c10valid e = true := c10good c10g39
abbrev c10g40 : List ExplicitEntry := [(2139784,[(4,0x983982981980,0x550f8012b3ec160c02cfe88973e43000fb7ede9406b518fa1a9b930c000a13deb86bff300120dfe02366e),(4,0x937927917907,0x140db2ea17d0c611433d934ecd8860ce62d85a5688001837ac8d80213ba20d80737a822),(4,0x287187087977,0x3006c17b06c0ee2c0031b73147d7b8000b70f550dda6044edfbf5008d517da63ac4d414c049deda2),(4,0x987887787387,0xd80d0b600828ac750648c9bb8b281420037b84f25d03930140fc00121fa526db2141e2)]),(2664072,[(4,0x983982981980,0x21b0032e6986d8033167b14c1a070018461018436d536000d8bf1b6e401e079a7a4dbe52a74304c93bf406),(4,0x937927917907,0x288736a6c6c161ea802c46fda300e219a0a60e16c00ab3d6016db566de1b0076df412),(4,0x287187087977,0x3dfbc0154bf7ab6023dc7423980212d0c9b34c1b01760d82e817e14744a6c05f3a22184a9a02),(4,0x987887787387,0x1b6c36322e504321fe6c1cd1966dac68046530101f4b418005ffe580e6dbb141ab6ee0027151a3a)]),(2434696,[(4,0x983982981980,0x6c1c9fe000c234c30db466c026bafbc516033090740336c00aabf060213f6d19102e942c6926c008ddede2),(4,0x937927917907,0x18138cc00a5f9e1b02ec1e3e2e45f5ec001d2ff9b0155ea0c90003cff724c004b5f54d804120fe04c0b6c9382042),(4,0x287187087977,0x213547363600eefedea6c47436d1910003d6ff0e4c8c23ff6000b8cfab30c27da402b024066),(4,0x987887787387,0x60068d6a1ec480d9330b8979c8811e400003fdf2f3650911d3506e9236dd1b6dc2)]),(2205320,[(4,0x983982981980,0x8c01d72fee610f8f62d2209d00001e53d56c0093efca6db1b64cc1807e000bf7dc1819cb21aa),(4,0x937927917907,0x4f4e837a3970c094d01a3001533dbad8069ef4725014b7c01359d096243b006cda226da3900f05c20d6),(4,0x287187087977,0x61b0b570ba607a7c866a64318ff933500580850bd8b30941e88906c2e5d668c991b283b7c6c32),(4,0x987887787387,0x309469a3a05fd64347093bd82226ba2bb62c480068ccd3991b027037a3b31da9c013d9b1ad4003f4fb97e)]),(2729608,[(4,0x983982981980,0x996e6dd2800351ffc936dd6d83281af97280991b0495dc7280dcc0aceb90e3600f9fd82),(4,0x937927917907,0x2141523480a800a63f8a802c9d2006697b8ec308c0008a1fab9360d4001c99fe2),(4,0x287187087977,0x18487f8013febfc9bd53604f0bd08c2148c204480005abf2341e9b6dd0a956504a),(4,0x987887787387,0x13db6d0316c14cfd82635963f66f3000c9bcda0a37f7016568df22303f51ed15251d0019e0f36)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g40ok : ∀ e ∈ c10g40, c10valid e = true := c10good c10g40
abbrev c10g41 : List ExplicitEntry := [(2270856,[(4,0x930920910900,0x40d3fec000208fe86c2e6cda0049f610408598067fcd9b287064b611173000eee1f694192),(4,0x280180080950,0xb89a0075d7a09411b3900049de64065938000f3f4e4d021c254d29c8da22c0d0f207dfa812),(4,0x980880580380,0x601a7f0f928001d6fe94022bd6c3a240e8689401353b4678ea96b0636db136f9e),(4,0x931921911901,0x1b05d5bd08f23c4d82ccb6100886e59b6e232f232e862907f600003f6f568773e3a42),(4,0x281181081951,0x20c3ce08efe800a7ffedc218187825eedd0536df1a769b6c4d803835a4a),(4,0x981881581381,0x149ec34100ad76d439040089ce001d1610624000fd1e6c800844f99030a9b02f580213ef6e0c300ec551ece),(4,0x932922912902,0x34026033485ca3a8b000557e869b00279bfe8121fb9076138736d4db8b65aeb9ab9b003183d8300009b279a),(4,0x282182082952,0x41609a83b7ec08c3edbb4c4cdf6094877dcd8000e87b02f207eee8f8c19afd0d3109f680393cc1ba),(4,0x982882582382,0x6170e6a12925de87e991b56a3950cc49b0c95e18418f58e3b1c001eff9021000550f82),(4,0x933923913903,0xc21fefb0c660bb801336104a4644bfb9b0860213f7088adcc4da1d35d1d3221e057dfb6630dda),(4,0x283183083953,0x20130ac0006b9d823d002e4d834d803fdef96d01a569800848d110800f45b440a06c83f6d8000e16f166c17ae2fa32),(4,0x983883583383,0x8600530d01f46da26db706c000f17e5350ea60ee60000350f479009c2fec42aa6027de104a),(4,0x935925915905,0x110440ad86dc330a2fd8005dbfd3a000032af37283600089d7d0a00054e7c9119a0617ff8047cd192),(4,0x285185085955,0x40e87ec09b283c4db0003e87ec6dc330db6220090dbf649b01f8f6d90a0daa),(4,0x985885585385,0x120d438fdae00102bfe9a2099e684609e81d0a8c36c5b0164fbd089804ffec0d81cb2f41a),(4,0x307207107007,0x91747e20844700681f60d300555d60e0db32000577bd18b93b146d9b183600055f791b600094f78a),(4,0x17907707507,0x80073e37b8483c86e9b6baf8f6026d9388a5807f747efd00821e4029b6827eb686626d8fdaa),(4,0x517317217117,0x4014635004365fd800306fe58ad9a37ee61c34d9a9b0030bf7cc8c11435a43d0160fd832),(4,0x127027917717,0x61b6c001c27b542ec18013b35c0466f1e2e4e6c6c0094ff6c50f255f2001133ca014436de2c7dada22),(4,0x727527327227,0x2866a41b70b6df0abef36ca6e0db0ac8efd03a6c1616f48064a990d92),(4,0x237137037927,0x6c000761f070d7d2bcf10c5721bf181d267004159d12b60104f7456c1d1f003e7e6c9f10db84bf7376),(4,0x937737537337,0x3318914015aa4d1d34d9a21bb10df88621ba48ce0845ee600155fe2),(4,0x357257157057,0x6073c980021f5a0301b4b36259b7a42304da5018a0009cb3f041d73c00a5ef350bd9cc004cf798a),(4,0x77957757557,0x1d70c025ae00044dd42082b1160012d741723004061e8b0a5d9ec98d8ef360266fc500a6c02daf7fd6dc2),(4,0x577377277177,0xcc10803d9f20ec46c50ba83444d8005baf83608ace7688c564f6d292001de6d032),(4,0x187087977777,0x5001ca0f6eb6dbb49071c0dbb446c84020736293656b6b46ab6dfa),(4,0x787587387287,0x60c001257f0460009db7ea618007daf131a1b9ee524000a9fb0480050bee9cc648a4f4408c3edfa),(2,0x987887,0xdb6cb6c0494e8ea4000977d101818096c55b406)]),(2795144,[(4,0x930920910900,0x304b9bc00120f2191b6c9ca1d01960e68802a001e0fd926cce36350d306fbf80031eb46604000188cfc42177416),(4,0x280180080950,0x105d25f6146d031996688980688fb7e20011ff20e8f931a842195610304d80050cffac1b03d182),(4,0x980880580380,0xd80255f4258635f60c1236cc60db6ecdbd7303e023a02401a8f8004625e2e2d6e86dea),(4,0x931921911901,0x800494f421b6dab9817b7c2044d002b30001b1688cda26db980049da2982bb78001968f4794108d80032d7fa),(4,0x281181081951,0x309186ac00788ba29b0c38f6e985e5e000161beab6db78da0c0008c7e8db1a1336949c1a75bd18506007b5c812),(4,0x981881581381,0x43766c0f9cd1d8801f0fee861b142767b60500234e854c83ed800c0efa0269d2),(4,0x932922912902,0x2a57581d0940743729b6c88063f600093ee834db78ec05c26501326036e1d1ea),(4,0x282182082952,0xc00101f841c207191c0036af4526cb001875d7802a2af14db6ed436c9b6577c3608129006813bda2),(4,0x982882582382,0xa0886c95ea06703f3b7417241736e042c1d362b1b1e686c0b2ce000ce3941a886d8081b0bf4a9a42),(4,0x933923913903,0x6cc02254e60032de8172c0006fbe6236c521958039bca0436df226d374062842),(4,0x283183083953,0x60466f301040056f9fb4c010a3421b9fc20000117fc136db658600259dfb4c06a02d2040011a696e),(4,0x983883583383,0x1426c000e57e8584b3525f6a14e6d8000dfff688b022282330c2c043dec6a30202),(4,0x935925915905,0xd4378b0a1fb0f5c45673b146bcf1a8601349ef18004b37aa6044ff68db6dc2),(4,0x285185085955,0x816c3a83a86deaa1a09790610318a73f000fd684982cff6821b6c9b6db25014e061002),(4,0x985885585385,0x60f057db85b7329155760a844fcb02cc14f73dc2236814fb90f453115f6501b120f46a6d105f6504a),(4,0x307207107007,0xd804174becc36619201a6d863b66e90c6409c000a75fce80ee9e0015b5a32c5c1ef36421bb36c010b17ba),(4,0x17907707507,0x164e00fc610217139b166309346d8106a61353581041c3a3001e8f46649d840db34dca),(4,0x517317217117,0x1b6cda060c9d3b000fb27d420a0de400d40fccd80aeda12600208e1001b068c7dba),(4,0x127027917717,0x2626805bf27440e27a404b604f267b76608d9cda815b64c8da8529cdd2),(4,0x727527327227,0x233236c09de05d0911db0837d826c9d575d38c0655c81266008c0982f9a822),(4,0x237137037927,0x8df980c5fa1d3300aafd8236002e1d7822011ebc008c4ef3343be03b109899ada34232ce6816500a),(4,0x937737537337,0x36d0f269ba624b81aee8d934c02a5ffb46c12f6810ff1dade0073ad60027ef9b000250fe18479cf472),(4,0x357257157057,0x402f27a02d803fbe0003edd41591f1d870d81c2b3da2600f25ec688004499400d043a99205268027e60de2),(4,0x77957757557,0x8126bf6d92600001597bbcc9e0b80151760cc064dc85208221c83800542f41299fd90ef60e9b02b8695e0c801649e836),(4,0x577377277177,0x160db7810c000f43f2986001b4f832201f3a9a82250c071f3e9afb6c90d3da836cc8db36),(4,0x187087977777,0x2006aef47213d41b74618139c67a718f403d049e69fd600585db0cc00fffe8a4d85f43b9d829864c6a10e),(4,0x787587387287,0x2018ab720a4d9a23136004b37b37918496bd84788480adb0204780020ce8d1004e0be85a),(2,0x987887,0x4dc36473cc007b5a03208a2d1f28d8a)]),(2111112,[(4,0x983982981980,0x2cce8941399e0067832825e500031c7fcce0002f0f8b11b91b009f7afc2980042ff52600f8eef76),(4,0x937927917907,0x3690e360796b404c026af7ee800284d79b10dd345ed86e122c4e43b370bbea721ba),(4,0x287187087977,0xc1ba208648fc37801055f95819236a0d508a3e605312ee78408910f8d9f4366df2),(4,0x987887787387,0x8602edc8646c04a408f64dd029a90e87065027f9b022e3d102e7e0001ebbe8f348114118e4cf3680e)]),(2635400,[(4,0x983982981980,0x8db61016bee86cc1257db28c0120f4a4c0ea39917cee02be2d19b98469e0070be60a1346),(4,0x937927917907,0x986351ecea0c3796c366e6180b8dc8626dbc66007771e060c26d19a6104576106c002fdfb6),(4,0x287187087977,0x6d83a00f684b6d1263fe01246682402db3000abee8f4db7536f9020008cef7ee40364b90c7e),(4,0x987887787387,0x600e97db640619dec5e18d98035e600024ed24d8236e6fa84a8634fa1bb001657b26233a99bb98204050efd86a)]),(2406024,[(4,0x983982981980,0x23e3605e3c68ea04d7467b325af30001b67926db536079de0005b0fa26dbe310daa),(4,0x937927917907,0x18182e2272818557cc1cd801250fb6d9c1dbd8671f40ec3c34351cfca064d43600060de8a0f301f6f42a),(4,0x287187087977,0xa1a893dc00098f4759740780040e742b36d1a174187d8e613aea10cdb0000d3ff62333643131f36ce),(4,0x987887787387,0x3607da23d414884a3213466246f8011ef2f568d3481941aad9408685372747aa18bbc5f66b045afa316)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g41ok : ∀ e ∈ c10g41, c10valid e = true := c10good c10g41
abbrev c10g42 : List ExplicitEntry := [(2176648,[(4,0x983982981980,0x364db333e80bc7b3f1d00943014065841e467a690e236c530db60cc36fd60532fb16),(4,0x937927917907,0xc1747b704c4dba57d1d0860f8359696619c780010f4f64db42eda5d418c0c579aa389d18080075d78a),(4,0x287187087977,0x80e09f2023037373143cbf8022f721ed18c1cad744a21811c3dba16fe60c94c11e474f2404089b4a6),(4,0x987887787387,0x35d31600263e8c6164e8c5936db9549e00cf7a394545c864b6dab30607730641401c8c8fa812)]),(2700936,[(4,0x983982981980,0x1300d0e6ca0666d853adac2074da1cc3f0001e874d68004f6744a62842fb136dab323550098fdb56),(4,0x937927917907,0xdb60174a2f6825c2814a2df34e536d059d1ec2b6017fbbde29b000c49fb57b6f930297d424c1b70e43f6),(4,0x287187087977,0x6c022b7604179b8035560003dad0911d2911c064db1c8f006004bda33236dbd4655a0053d179adb6d9a),(4,0x987887787387,0x24000115bf2118b7a9fb0a871dd1e191a220b039f6db74db00206dbccc0f881a852)]),(2471560,[(4,0x983982981980,0x8bb801799fe650de26c01aacbd1db000d7b7c9cc0dabee4408421c000e1da0a21b0660cbdb2175bd1ea),(4,0x937927917907,0x1b0c86f3635b6c1719d15370a55eec49b6002b0782980fec7903358539b6da12819729a12),(4,0x287187087977,0x5201e50d1a408ce17c8526dcb6dcada720de87cb404b218d4156d8006afbc0d81fefbac00e),(4,0x987887787387,0x218a84e7d86383f1940ed30a8bd2c8e06cbe7a19e409c2f9fa46a9b6dba3242)]),(2537096,[(4,0x930920910900,0x140d832970d8174003237d5cc84bc01ccd00eedf4026c00629fb1b5651300189cc203637e6c03389d6051192),(4,0x280180080950,0x6c0061fee821bd53218ddef7070dae827a3136db02481e691800810c90219b01bf78005a1fe8b01547412),(4,0x980880580380,0xd80fd1a3e4c1a4ee877d0344ddec055dedd24e8900056e0df0736ca9fac0d18d81ad3b406),(4,0x931921911901,0xdb70b60dcd5edaa61ee0f7c4163d801d1fd9a040dbb0508720c126c999eda000d7ff76),(4,0x281181081951,0x206dcb92a643668794f40003303c90dfb9e22017f748254368fd419aecb50c4800203fc2),(4,0x981881581381,0x30f174000449ec8db64c5802da870b6c2b92760d13600279de8e6db000aeffc4001ccaf56),(4,0x932922912902,0x1b00081fdb2219b81028166c63b53d0288503104364402287a41b60c5e2bc852),(4,0x282182082952,0x140f390f1bdfa0000254fd5360000fefc3b6002a65fae47fc0356390606a04d32f0e88cc008b1f46db64e),(4,0x982882582382,0x3001712d00dbf4d98e48d862ed0abfc5b1cc4666093bd83904114e000c56d42d6db66),(4,0x933923913903,0x9c326f79a3301ba4760d98122f8023f57f1d01d90f0003407db30977e03d72c7a9bb006f679ba0536d8863dc004128792),(4,0x283183083953,0x36045b7282990d0735f218c4001f207dbd8126b21b14c059168098007297aa4da34d8d45d1bd14e),(4,0x983883583383,0x3cfe6ce814077d0c960e607a1f00011b7f47fa400f4de86f61de1b08cd80937fb650c019c0fe2),(4,0x935925915905,0x36e7581cd9adbedec6a60aa9a37afb04e1a32660feb600207ba24d806edd254db62030be504a),(4,0x285185085955,0x46c02728fb330acf9000059ff2663000013f781418082c6948a0009c2beab6dbd4c0ce3c84982011e0003b33d5e),(4,0x985885585385,0x218002b67b88009106948901b030dbd74db843f6e6c9c747b803bada01908ee168e816),(4,0x307207107007,0x8af73d61a7fc005adfc940000985ea281b04cb7e3411319a2a4600017cfc894202d87d84a),(4,0x17907707507,0xc1600e826c007a07e526e4c13efc83111b27c8cbbe0ba82262095bdf13c4f80041f6f16),(4,0x517317217117,0x1ac7e3417a360a8064c7de118006018f07a6db60e46000169f822b9f9034686dc2),(4,0x127027917717,0x36e9181803d91ea9b701e4da72400577ef5c86079b23da21427c1078801fa3416),(4,0x727527327227,0xd9b8057c869b6c0351f78853dd2cd80064dfc526c4db292d8b20180be00074b8406900c0f0010b68c6dbd6),(4,0x237137037927,0x31465e009a6f40221b44491fd126c00c3fd8a465e40ddbceefc000c59f34909b804655d6087941b000209fea),(4,0x937737537337,0x9b00eee692ac0d8000509ee88433cb8e000438d00a001069ecd3022ee3a194830001b03fd200ddd6a026db66),(4,0x357257157057,0x9b609e51fe8210c526dd9b001757926c17b4ad08da5169c0025bda8021b83c029039400b6c015937a2),(4,0x77957757557,0x7a26436e4db648d94f374dbc53000089fc47133a113682a470c2062c0019f7dc2),(4,0x577377277177,0x36dc36d97084f3a119b05b14f6ece0eaead2d4c1f397bc5301158690980985ee5b6001201fa2),(4,0x187087977777,0x61b9530012b5ee9b42e4de390311b24d953766081890db14db136c005a5fea),(4,0x787587387287,0x3008735a49bc062c56506b365838460133c5f053610b4de8823167bcfd1ccdb7aa369cd8bfc872),(2,0x987887,0x9b66a6646e684cdb35b031b9b406)]),(2377352,[(4,0x930920910900,0x27044f98003f86fe68802f7760062670e86d13636565dd0ae9ab201115edab30001a87ca),(4,0x280180080940,0xd867afc0029e9a01ac219b612477b4366d836af1bb0498188c350807d3d0d36df2db46),(4,0x980880480380,0x210136c01b0eeb36380072bf70984015e04d00db74dc168955d85221801bed78b9436f4a0c06d04c2006),(4,0x931921911901,0x5000394dfb360b3edec52381b6d03b1861b44d801832fc4d3248db6e9d1c80306f7a02),(4,0x281181081941,0x9925a3d1928042fbd83303a8e82401337b6e5cc18468e4602dfedc112400011a793a001c9f46a),(4,0x981881481381,0x6d0a7439650334dbb86006837a30c56d0c002016a1cc6bfed04336cd9b4472801603e41ec5e),(4,0x932922912902,0x1a86c68393272d151800234d0d060cbe000b1ee86482a1bd4116c0a95fd11304c7f6c09fb9036),(4,0x282182082942,0xc1f4be004ccaf7709581800509d80a6d1713694a83004d4f66cec0855c1c81ae2396879ba40159c74388ebf2066e),(4,0x982882482382,0xdb6cc531c05bfa0ba6dcbf6c103b50c004067f2a068d390649b6c10d92),(4,0x933923913903,0x2a6dc4776c33726e8b4c73bd80358fce0401ba78002c0f47646034c253c5a01fa1f00024ee40d984d81cc14608a6def1e),(4,0x283183083943,0xc70278021dae8336c058bdb04a06817b0e46000403fbb90007267b44c3695300dca09440e601b7ba11ac0d1817d9ec2086),(4,0x983883483383,0x1b05f62688900fccd800176ea10ca11f64d5365dbdd6866a294c0031ef95b62097bd80a),(4,0x934924914904,0x36de9b5e25799336d8900630d253e80f4d1bd39b000aefdaa46d9a604877402),(4,0x284184084944,0x801c6ad1d40c6de03b8e9f6a9b0149f03d120001337b32600011a7a181f49ccda41b62218a709c00489b50d6),(4,0x984884484384,0xdb0a54d974030ad9a81a4603ed83f926a4e8c00552fdd307caf000df3a725941740a20149abd9b20de2),(4,0x307207107007,0x217f824257a1590d829731e8c986016a98002943453a12b586a0ccd80054ff23666a3c6100281d5ec385e1f0115f3fc2),(4,0x17907707407,0x1b6c00919de22182345d761aa2116b607fb9da6db3650360743ceb06a85bda743336d82c431a02),(4,0x417317217117,0x36540743434e868a6dd9003f423d1100bf0d20800a795eca0413bb0c262ac0215ba3a),(4,0x127027917717,0x8c0ccd6b050206001863e1c801a5b2fc26cd48304f06c72c20da69f41530317f70b25a),(4,0x727427327227,0x309e3edd340b0134728191499cd8001c4fa32fa7b60004a3f927182d35c84998695802861760da6de88818d45a02),(4,0x237137037927,0x10982c27b66db54c57dea0262becf00058dca08460ccdac0702ca024c078dd0c191b36),(4,0x937737437337,0x8df91b000543be138c5bf72041067000e15f9bd2082fa727d08db6d806e9fff2827be009ab4f3435adc1a3a),(4,0x347247147047,0x300079da801b60853ef62136c0dbf4db2597a3db00e16cf3721a7db1e9b003c6bf464c576502a),(4,0x77947747447,0x140907390e8d8043ee7c9cd806cd7492024e9c0016dba0a8c1548ff721e90a0645ccd1ca45dedbf0800f9580038bf422),(4,0x477377277177,0x10236e00b674b5b72a6c0e59de435b60018bfc514000e477d3681bde17412255fc0110ec0080217ff40a),(4,0x187087977777,0x10001cdfe208c3a8374db508318c81e86f00026cfecd80b386a0ecd8032953e6506c1ed11f406),(4,0x787487387287,0xd80031b79136e980517ed4c153fe8258800106fb686c08f45a1b26d4a002921d2de),(2,0x987887,0x1c6b4016b5f90a580216720a985baf3d65004969800533d2036)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g42ok : ∀ e ∈ c10g42, c10valid e = true := c10good c10g42
abbrev c10g43 : List ExplicitEntry := [(2147976,[(4,0x930920910900,0x10cd603277b6e927be4000851f6b0d3f8027ffa074d435372458667a29cc38afda05106f4336),(4,0x280180080940,0x184b7f0000f3be06c47004c4e824c5588d40d780cf44e8748099bcde1b0137ac0010a5a726dba25568daa),(4,0x980880480380,0x6fee0053af6ee9b98a300280ed2d421bb6bb9837685032ca31dd10c273b21b22160e4c12ddf42a),(4,0x931921911901,0xd881f3eb4e820c0010a3000227d21200431c7e8e0e047dc8026c056b1ef922062d636c2b2481c4b5a39b6dc2),(4,0x281181081941,0xa0dd119f7a3f0001577ca185f8098cf08109f26d821eb2d841eb60042fefa615c5a823b15b87dea),(4,0x981881481381,0x230005c9f4a35e0cb002599694c8e1cd801b57604db0856d5b4a66ca1ab0893c0190fdec98bcac860b6d8a),(4,0x932922912902,0x2602d42f6c207851f6cca5fa1b554376c725f00407a408e86d136d92d1adf71e8b6),(4,0x282182082942,0x1b0210dcc5e8c01071f745a3f21810015fbfc2300004b37c2624004db6001367ef9a018c7a842),(4,0x982882482382,0x508e7ce78d36dcb36d8183ed6868a35c0442e92b0187f60acc35a180101fc80a01d5d8001eee105a),(4,0x933923913903,0x14184ec8ee9a88016d197b273cd8e4c00264f2808de1995eca06623db227a26d84324e1b61b679a666dd2),(4,0x283183083943,0x4e2f802fd390836d526d93b6014c300030fd0136d8295368299875b0044e742221ba6),(4,0x983883483383,0x84f8001c4faa1036c59a80e6edf470f3ff0047ce804c0acf7450a063b23539f26c486de000a37a348143b7346),(4,0x934924914904,0x20a9bd0006d34fc0d7b70027aed800e6db1650001e76de4e2008ab081d611c3c026463f543186c36ee61fa34d856),(4,0x284184084944,0x180b1b3b1a6d801058f54a008d3c00471ff1405346fde24c104a51ba525000b57ed8b2635c00cc93f8306c8f316),(4,0x984884484384,0x37845debb07538bcd11e2fe80005733f8da019879ec52829fcf901364e9a1ac20166db84db6ee),(4,0x307207107007,0x1b229b624b1bb83b6605498d4304125db800495e824906c936e19b05b698e414609a2),(4,0x17907707407,0x263f00ceafdeadb007441e49b00228bdda7acde34dbda09b0db8fa2a6ec063c9361a1b284a),(4,0x417317217117,0xe3fc0961039b62cd55b0893a04360056cd1526045517ba3600ad6afd736c380173ec308014ed750c6),(4,0x127027917717,0xd485ba02c206df000311fe5f300b3b9fc264ccf74a730f3dfb74dba47060004b47ca0c3f98a),(4,0x727427327227,0x11ba6db6483df00678e6045b00ab3f6aa6d800a99ed0db6c5e4005343f9b600d81a2a),(4,0x237137037927,0x18302c9d2446a8e15e8d9365062a06b57344c00c09d21309fff424abb9b2),(4,0x937737437337,0x11e42f6f00076269cb6353aed3d26dd6c01d374965a3b9b1217dcc2c82b9ac0e881cc019073054241de),(4,0x347247147047,0x1046ee42d36000aefe1cdb00029abd9660756a9d1c9b6401fea1e82b06c6f003e68fca6d314aec1ad81956004b1a822),(4,0x77947747447,0x3cf0f8c0055069098003cdbe9172f01712e846d8518dcd01900623f3eecc821e981fe0f00016234a66291d1d19a),(4,0x477377277177,0x24606b5d3d8098250ec102d3183535a966849b0594cc1db227d8004c36000288682e6c0f274ba08d9192),(4,0x187087977777,0x181ad5800c42d3c4327a152f2000193bd12964e8002ffa3cdcdb03d7bb0690c391dee59b6002fa7c895321ba),(4,0x787487387287,0x9b65477e015e6ca066200119a7e49030b9a4281be7b4436dd260224f0005e8bd54d82),(2,0x987887,0x3183c00474f68b1bd4f3e4c095ad35e002b3fa2)]),(2672264,[(4,0x930920910900,0x6e80717ef496db0680057b5ecec1469e0017a8d8947accc180402cfc0c83ae97ce52003e4f00009fde6b6c3e2df000293c2036),(4,0x280180080940,0x86dabb02087442605b89d15b1bd434c71b1b803e5e678b799655800a3976354002033f55b0001c55f0e),(4,0x980880480380,0x6d8b236cf10d977f9f4451d03b30ca12c9c7ba00005b3e4981cf5e8622183e0ef7436),(4,0x931921911901,0xa032d6c006d6696b6004e71f34db6ee81b0ec749841a886029ef904a340610a4bd6c4a605ccce968864e),(4,0x281181081941,0x4010e7b4182000511f2cc202266e34936f9341400bd979a29b78e6004d69fea6c0031cfc2),(4,0x981881481381,0x80004517f1941838a04e4db54db65775f7423b00a81ba19cc085de896db68fd32ec7a),(4,0x932922912902,0x807add4016083a7a0b980cf34076c00d79a6a8b000038ef9bb026f77bb4903506f846dca),(4,0x282182082942,0x6008e1ed8336d56db62ed8409f7b979b059b48fb236983fcec7b1424c00f9b46edf90089cc003b6e4804e),(4,0x982882482382,0x422907b70d80bb830c0c4d43736008bbd9a610adf4d10db01fffdd20a5437c6da2),(4,0x933923913903,0x13ff437a21b04fca3466d805b7f6865e3190000d117d3a0006d9f0e8c141387b0dd9b46),(4,0x283183083943,0x4022b78001fafd19b1c84350cc8035a7a43614efd9d0958362400c43bcd400bc8bd4a1846969a872),(4,0x983883483383,0x206fe86f068d7803299a0a6c11b5c0055fea0684c7cdb24bbe0071168c5705d0008a1f210d3374416000193698c2784374026),(4,0x934924914904,0x1820cf0031b7b5580b9e7940a9b62b1a0dc015f3e82482191b00653d7f26d721f4d056c079e3dda),(4,0x284184084944,0x8ad90db6536c19b007ba1f436c060a4fa0920159c6b04a6db24860d10800813daa),(4,0x984884484384,0x36021dc6865873936d89b1207219cb9f284e531e27c01dc4d31d82285e404e),(4,0x307207107007,0x3602fc300067fa03436008633f44d90c25e8d94d826248f3a1da2b9b200024efa540a3e8e60070dd3a82a),(4,0x17907707407,0x1c1d93bb509332ca700011ff934472605adedd60f0b8029d6c48d470294c86e886dbaa50e80092f8792),(4,0x417317217117,0xdb000f475f2fb100a0c91b6d936db54db0016afecc6dd380007e9f16335b80251e408c4084f402),(4,0x127027917717,0x8011c592019843a0cce809b600041becd435049b6c3eceb684ec117f4c66c02ebba00db0dafd67462),(4,0x727427327227,0xc83dac98006f53601b66b54362928002010fa6133f806b3eff287dbb0c868182200da3d2540384f000a2fa2de),(4,0x237137037927,0x4802ee81f70db283261b67485d4ec19182cbdb940a98b6098011af34d1fda814c5867ec3ad80027f792),(4,0x937737437337,0x20218c3a4c4f3b009a7f40086dbc4d8036977e936891c0dab1ba11043d6),(4,0x347247147047,0x8d473bc002d9e40d61a3fc002297f2625f7b0f1609236d0d40fb5e00089ff4c1f9da0a306d2bb3a768008047be000c2fa12),(4,0x77947747447,0x8c22ea1d100c99b32364b6c13df074a74e1b026e7e68c932797a126c68accb413125fdda),(4,0x477377277177,0x4d026cb91b028a49edba4690474c02bb4dfca41b646d9a6db784c06d30b486),(4,0x187087977777,0x6db036360c16501a4604e46b2808c00f4ded14c00428f6afb3009001773f4c43d6),(4,0x787487387287,0x36dbc7f9ba51c8226ffd41b662fde86c54d8025cdf2ed80ec34760ec40270cf7c6681da),(2,0x987887,0x13e5b0220bf7288c0c99a01a0b20dba6)]),(2442888,[(4,0x930920910900,0x4c30eb9cf591df50002bb7bb4800660fdab31062e5b79014c0128cb80021cf62988d8576d18239ade80e),(4,0x280180080940,0x1b40b9b82360034f78a6c0142e946c00ea14f16d876338018e3e60236c035915f4736c0c100a),(4,0x980880480380,0x130d35e3749486c5ca916c629b6001387f46db6cd36135e376108036358001a43611f1424ea800a34413bc86a),(4,0x931921911901,0xc7e8300207d8d36c00017579bcda4308c4087cc089b640d7ab280191b34c40213a1f5012ea3803dad1ba),(4,0x281181081941,0x21239d88e2f4839f3047dd8005e6f336600f46690033332de6278fa56c000ff680c77a321b3686d9a),(4,0x981881481381,0x6509638268d1994b79cdda36db7098370ad192cccc0181dcd936c78778ea0cd06497e),(4,0x932922912902,0x1180833edd11344441c86df9b60071c3cd118012f0fc3601bc71ee988da1b21a),(4,0x282182082942,0x90601201b426c00b8b79a6c0409ee4db04805813495a7098009d7f09800449fba),(4,0x982882482382,0x360089ba11b6c1ad49b454db00c6d2f87909da3250875f000128ff1805cfd0a980e85745a456fc007807a2),(4,0x933923913903,0xd8011fec49889f350258565d1e236891b666dba53035a1ef56c01781f8a),(4,0x283183083943,0x557c01a888f030cf2d29d214c0f006000d47a3960bf762d11b12a03a5002c47b1144720003723daa),(4,0x983883483383,0x9bd36abf5f61e853ae60991debc690c809f3646d9a980047af42360093cbdca),(4,0x934924914904,0x163da8618268f606860ef0006971e850c0e0e2dc85a68300047478a86d8000672f278550ec0024277bd36dba6),(4,0x284184084944,0x2300117fcc5030a7ff000a49a022180332f0000cf3c4c25fb9a3e6870784c901536a19300eb1f0001f4fd0c495c75a12),(4,0x984884484384,0x26db44836c00b0d7ba32460221d895b600152af376c0b29800955a029b72e46db94182cffba6),(4,0x307207107007,0x10981d6c01df3e504a400131ebc13009cf8d0dc906d8da6291b176657a809036d79006),(4,0x17907707407,0xdb6661198170a7a3a6dc01e263a859b03407dba3dfe4364218464ce6a9b000409eeb6c9e),(4,0x417317217117,0x9b78e4001393fa987fdf0227063e9080229e68c9360002d97887fb9b848db6da1401693a6a),(4,0x127027917717,0x30886eeb9920529b6e93631e69e4398a597394db136db6421b05002585f56),(4,0x727427327227,0x503a0bae2ff47a0800278728012361e185e8d259b414455b6a9b0258d8006276a186db46),(4,0x237137037927,0x1c66af30e1079b040ac2b9761858357cdb76e6c01d33ff54401ac1f082cdb0239cfb26),(4,0x937737437337,0x218001f5be0a1a08c384c207662ec3a3113f745336db2d0c9eaf5076cc8daad40c9767a5a),(4,0x347247147047,0x433adce9bd85d9d1db4142ebc00035cf276d198678c1737313bbedaa6176f801f52dfb36cf04d0f9096),(4,0x77947747447,0xca8e600296df35b00b2bb63d109a18868cd98d00804563f6c9360018e7c11400025dfba),(4,0x477377277177,0x86da260d8020f3f67088ad0005747f44db37cda2ae4add1d6c00182af54510e72d8011b4f92),(4,0x187087977777,0x4dbf681a7364dd05a6db7c9801733f9610ebc8669183ec6d1cc0a1d741a),(4,0x787487387287,0x19031ec737edd6db7ce609a1f7480aef435039c0d00c20267da26d8c2c5c7a21b306e),(2,0x987887,0xb5b4c0d5ee00d21a4260ffda301830760fede2)]),(2213512,[(4,0x930920910900,0x30c030b41f2d4362a3713e8022166a0a04c013afb161ff7c0100feec2163d924a1e0018603c1081b01753b7ca),(4,0x280180080940,0x1836ccdb00555c0007f748e07f900491f6e93607026a0e938dbcb89696d0d9b074dc20749ba),(4,0x980880480380,0x1b6e1167f36c5141b804a7c000aa362d2180fc3a09f8500008f87e4c06efe104a613aff6c960c1837f9002),(4,0x931921911901,0x6db686c00d2efc2506006ab47c1c6193e6dc8800c3f6815323e09039d2),(4,0x281181081941,0x40ce5cde2d81b35da05421b070c99cc050712400ff36c48001881f163066c35e0028c760a21800cee7aa),(4,0x981881481381,0x130115fec036c069498406e9b29faf3b01280acd721ea581b350d8008c9f9b36d801083c06003347a1a),(4,0x932922912902,0x1b004fe720410000e27e5119d4b0f45980fc7b6494197c6e684b60f37720c136000b93eed6565ed192),(4,0x282182082942,0x26cd21b6db679b78b6cb0063416a07ba9c832c1e17d821bc68dbe3600097e7ca),(4,0x982882482382,0x8600445d16d06166d0d0936007efbc9040003dd0f92980474978a430113ae4351027ddd1168447b3000e87f422),(4,0x933923913903,0x10c1b2cd43162dead3d1868d81d73d9b1040a552fac089806b4c0029fe86f1280dc31e80b627265edfa),(4,0x283183083943,0x36006e77a92b346c138b021ad3d300725e415a806c8fb6fcd8fba2d8c4600051abc5a1e09d705a02),(4,0x983883483383,0x20859b024c27d116868abba002af7b6dc9b649b0009c3e8281bc69b816e81d4213001a410faa),(4,0x934924914904,0x6405cd0368223066c946d18bf3a0dfcdb8142f000a5cbe8cd8c6b0f4107e8d1b46),(4,0x284184084944,0x36d8265bc38b4748022d5f994192126d02a46fa042000085bd532e43d108481ca),(4,0x984884484384,0x36c1f9dabd884db6d5a8020df70e6d8bd3031907b858112af00013568ab4180f0bba111a03b474c2026),(4,0x307207107007,0x4b2f01307a3a6dba29434048003a1f9220043d57e6b66b627903249fa1036325397426),(4,0x17907707407,0x36dbe36ed36033fe414c0ab0dee12092d7bda26c00028bf66884e425a),(4,0x417317217117,0x610bff46286dd30c00527e09060ca7cf34b72308ffcf6e9898e2f6d54c0285fdc1812e7d1aa),(4,0x127027917717,0x36c1445ce8073225b001b9350d646c00f6eafd36001763e4c9b62293fa334c46079001418a),(4,0x727427327227,0x4dab200129f423617fbb467c46ed281a818f7801313e0d834e38350644bbe6dc8f17446),(4,0x237137037927,0x26e4880db34c0d4ff40430c0cf5aba053700c8ebe8230b53f800361e989ccc909bd60136da2),(4,0x937737437337,0x4db94860ae290e9494003b0afdcdb0085adfa48db730b9f3c004566f448dd010d3fec19b053ae419a),(4,0x347247147047,0x19aef7081d13636181484a390c0db001babc53700ab28e8c601ac63f19b00049b5f0d0d9834add806),(4,0x77947747447,0xc1976d87299ade86e59b6c02d77b076d8003f1e2fb448c8300239ce83762a4e6003143a82b36083174326d9a),(4,0x477377277177,0xc36246db066c019505f15b08300c000c8ad877321729e64364b0613ed1c3236dd46008541792),(4,0x187087977777,0x87ee00b1f4028668436008460f868300bf33a8733008cffdfa8df66e5a842661bbd00350cec02),(4,0x787487387287,0xd80d93b7fae683900351be40109fb21b4710c0775774a730a67fd04db6dbd430600560be0e6bba37ae),(2,0x987887,0x200cd8d3d61c336c50314364e)]),(2737800,[(4,0x930920910900,0x1b6dc36c00b281fa930000963c9a80870dacb1300351790d936e91fdf01d0f4668da7c81b56),(4,0x280180080940,0xd814b2f84ca6f1a839607f90651b0020dd4292017ebc004763c936d8adb6c932db860053e79b449ab981550ae816),(4,0x980880480380,0x1d1604c78007fba2163f8ac009fda129b0004877a860076e6ef83140d8001b0bd120446603821a81a323e6d92),(4,0x931921911901,0x1072fd80204b608c0d943b1282cad1f8a75ced36018d4e8b365af71da057200691dd3c84032269a3a),(4,0x281181081941,0x113c2871d41931bff73248753009336c447003fc8401ed64d83487fd859a23e8ea19e9b4136c4db43f436),(4,0x981881481381,0xc363c607fb0e8527a001a68f83cc27ecd603100641cd884dc627870814d80c576000581b1a8792e60682ccccd8a6),(4,0x932922912902,0x1001a16a026db9798024bfb47e436cd30657dd0a4681cdba90003e9fa0c2015547412),(4,0x282182082942,0x3604142f6a1000c9d7402638334f781024516105b9849ab800b20688daf3c819984f59c002573507410004a586c02),(4,0x982882482382,0xdb6c88c1248fe72e11b0bdbc66e8310c8334208000338ff29b6e5cf63e6f1e),(4,0x933923913903,0x4004f2b49760345f99a10e91f8f600d07db24db729000327cf969029297001bafe8af36003a3fca),(4,0x283183083943,0x1000479fb46203f4347086ccdb7cc436cb4c0761000c0039bf669a6d8db96),(4,0x983883483383,0x685e3479bf36fd9b07c1ffd8b418000e6bea9b6dbb1000d207ebc461c5db740bd804dc2fba),(4,0x934924914904,0x15bb7446295dcdd3152ac20744d82603256000f1758188d80016afc1364b4f8f4330b15e007f13f96),(4,0x284184084944,0x109d3e7b6850344aadb18c9a80ac8e89a02db6d92786d8cf00016fe88427a3a446db914192),(4,0x984884484384,0x50bb002038c3e42d65d31800f17b09443045036e7a97d00c804296001cb3b006782fe55a5310004513e2e),(4,0x307207107007,0x186f1401af3f6d94d908c1284e8db7317e0f925bdcad8202a7f78469c602d57c6c12),(4,0x17907707407,0x180407d818e972001881e844ca804616f7edda11f580549d1be36c0f7156a10901245a7eaec105c4bde2),(4,0x417317217117,0x40171cec1c4769005e0bd92c04defb0664c4c1e8cc006f579a26db44ccec47a12),(4,0x127027917717,0x180a3ac001be79032000ff77a264daf738586dab42a83f00073ee84086d5309062e29d68dca),(4,0x727427327227,0x4a345c7f46d11edd8404f641aaf1d12cd8013b6f57304b549e885325cef9610598109ec32),(4,0x237137037927,0xc8088e60b36c3f22af4a4998330a06f8003835eccc2edeb600437ee6da30b1803b7774579473c034a5a2a),(4,0x937737437337,0x2278ee0051af42b40690d1a246c7c60e0014e1d42d9b600618d20d4823a6c00bd4760823607ab1b7d31f4f36480c38c166d04400602bf82),(4,0x347247147047,0x11cd640006e9f669d73002579dbd11837cf9c3b9ca6d8118774236402db44482312c00429d0de9b56),(4,0x77947747447,0x4600183bf491b6a9806fd8002d5f6c94f12781df07308312c0e93601b30f60cdb2b6f061072),(4,0x477377277177,0xf5475b425b0132c67b230038e4f6ec4011e6693e2e6d5640538abb0291460f801793d01690b6),(4,0x187087977777,0x414d102d3e51d0cb6121c4d4012c0da14300406afcd3643d9d1a3201e2de8c66db7a4af1d192),(4,0x787487387287,0x312ecdba29b1992972189b6e161b3cc20cd31f4000e3bfac80c8a7402c07895a52),(2,0x987887,0xc00929c0041e68e56cf6c2ee8f14db6d4d8005d77c2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g43ok : ∀ e ∈ c10g43, c10valid e = true := c10good c10g43
abbrev c10g44 : List ExplicitEntry := [(2508424,[(4,0x930920910900,0x40db6dd6c08a8304095431f349ac026c002c47b079b06b5170804db6c112768c84b828d10d851dfa872),(4,0x280180080940,0xd80043fe66209260021e362d0b3f2002369e419c40658cb00018ae96cd9296c04cc8c201621b02c48bd18396f21b06),(4,0x980880480380,0xd8b931f6c4f2e92cc0009034449b005f4d201306f2c20663001d1bed4681b14d928eafd3d44862),(4,0x931921911901,0x1042d2d4096c022d6d25363c9306d049b6da2b00438c00893a11e462a23000eb9a32100f4d39a3b09c2f8006b26104a),(4,0x281181081941,0x35801b1fbebb048a040e0cad9a3b2180558bdd3238074335a6b6281a26dbb36004f837c2),(4,0x981881481381,0x3198a643147bd8e669000231bc0d8cd963740330c0007c3e86c03a8d41968300196f208db8cc9d7a1b60e),(4,0x932922912902,0x3a038793b0461a3f5004db4686e808e9a301e8c1347c872bc839eb8af80468bc82a238225edd208807f42bf2016),(4,0x282182082942,0x5030007663e688016eba8233ced9969640accad8b506dfe1eed2fde4180062dbe9301f36f47b6c0028f7f2e),(4,0x982882482382,0x60f044de789b6f4c300ab53dead8263f8011b1f7cd006a260030fb50e440513f0805b6033ff6d5e),(4,0x933923913903,0xdb45b01f7967ed36d800079fe2914084977c2074d80ac8ec0c2acb007eb8000c3f4d4dbc286daa),(4,0x283183083943,0x4c0761f7ea03eee08008bb7801ae4fdac0f8749534575bb0e5db0c953cd59b6660d77219a),(4,0x983883483383,0x1a1509fd873014b7a83a6d436260084b0004078406997a1780033ffc507f13ccd8803727ba364037fa79aa),(4,0x934924914904,0x6db3d9445ca0c30df99800466ba1dca181a9eda2181c19d0fd3039a1eda2c3004a6e41da05c7f7062ec506da89f418e),(4,0x284184084944,0x618ecf431501650c3dd30090a7b70c000a49d108a0d9444e5a838801cf9e41c9b40c404c0005d5b146d9d389ae1002),(4,0x984884484384,0xe97800245f46004ad686cc284f0003aaff430bdcd847980755f40061ce321a26d80f6ab41100ea0d6056),(4,0x307207107007,0x6981a905f9fa2510db78b6c287714d874c068b7b70500452e804c565dec000a10f6040118700851a4a),(4,0x17907707407,0x36aa0c79e86c2c0187e82a0923b022d96a0f910db7a4dbb7086011a2ec18d9402792135056),(4,0x417317217117,0x542e872b4040e0d5f08094db68182300bc3c83a60ecd3307830002a7bfc560db76d80cadf402),(4,0x127027917717,0x1b766dbb4491e8c0300a7c169ab36da9b870d0e8ad36c9b6da2),(4,0x727427327227,0x588e7610db15102fb0025679aa6c1920a2cc36c930c0007f4f84065398001116c02),(4,0x237137037927,0x136c8d81c55cc99b00618e6051b17b60007d27cb361319e103636d19859b600751cc0c80e),(4,0x937737437337,0x852df9011830fac4f6fd6f0bed26c20c30042ded136db05f4f01e6dea04980bdbfb936c010ebf9a),(4,0x347247147047,0x2c0183a658046db0024ee826628099b6c5040d4bc55b086474ba3a36b301159b4082006ba9de2e),(4,0x77947747447,0x218004637b53602e260015e7a18b93d208351800665a3173207905c69a6027ef6d9390083d7edcd85aa7ea1ce),(4,0x477377277177,0x829cc96405d90dba213034c53650287e90cd957f7e9d0ea6c50785e007cfd02e),(4,0x187087977777,0x1b6da8436e984eb5800e04e822028eb000ea3484d33448ed1005c50001d26fcbc1e17a306),(4,0x787487387287,0xa081f6a6a7479b70c46025481e419db6e133062206ae104991bf4d8bfcef682b6d9a),(2,0x987887,0x1b6f440093c2d0936d801b73788c3f0227e87ae)]),(2279048,[(4,0x300200100000,0xd83358f44086003fbf926899b5eba052359e00451f9a2abf00a99a73a1914835d14c408e51800bcbc869b60113d1fca),(4,0x10900500400,0x133ffef00233de8b4db0a5616b474468c41df46c504006d97d03bcc33cd5b034f4d954defbb080009b27ea),(4,0x410310210110,0x501894e004876a1223e70007297a23c6ec0207de414d0db3a917dd83a50db20708d80024d7412347f00c2fd00db0013dbff4e),(4,0x120020910510,0x5406c0002e8f64f6be00f77b02730405541b46866db6ca8781b4158410bca2c2e8ac4104d6c33301c4f456),(4,0x520420320220,0xd800c6cdfed0cf7c5ec0523600d2b3e48c1b6a9b01a2380030bf61a2360f3a79d0d1071e6c4d92),(4,0x230130030920,0x26003cfd3da6c1cc1da6d8a9de7218bb00e98ea0e9140719670d60b5b22a9b005087b722051ab4a6),(4,0x930530430330,0x15db004cfd006c02bbbd11280106eb82018c22448db464db6d46bbf800fee80cdd0e37632811a0c86009e57402),(4,0x340240140040,0x807d0e408c457d800c57a3d901549d0c20f340029c3facda865015317bb6281c800041e799356),(4,0x50940540440,0x113f009d7081130db24db820fcc8001babf910b1a30004b9ffcdb0024287c94db44d98d192),(4,0x450350250150,0x2195e8ebba1b73075db23a739b6000de5ee5d05087e1012306c02823d4052006e28d1d1042442e80040fedca),(4,0x180080950550,0x62bafc0135072122c4bc012bfb0356a37ff431805d5ad0110d8003293d88d8003fffc9f440a0cafb8388e08fb02e806),(4,0x580480380280,0x36052368ecc4cbdf336c194f00008cbf066005a27350a4c810da40f4fb005997a1ca9b6ae6d0010554686e),(4,0x101001980880,0x21b64b6ca83e47423302ff3c000837508240a149808c6d60d11b8736db34820d51ffa42),(4,0x501401301201,0xc0221e40d4041aba3a6c00e2bfe48594d4fb94853cdd95c9b004dab6090ba321a2dba6),(4,0x211111011901,0x1b229b60261bf200a03121a819b6888eb78040a9c84980b27c000c89e288601733dfac2f896507a),(4,0x911511411311,0x40427edf181f8d435c4ebfd42acc3c536a5000baf3f1c603d1f280023d7aa),(4,0x321221121021,0x12075035cfba2890322e26a0000bcafe044a3c9ee41590027afb21867a0a6db40481bd16d182bafa19e),(4,0x31921521421,0x1b1f76fd04617883dd3201a9f4278f44f5015300d7342303ce6f609b016b57681cc0ac098206a),(4,0x431331231131,0xa1808341bdb100e6bd8124d0d8076cad854d825f8c003f23904309b3c902d91b0369ef50336021c7a842),(4,0x141041931531,0x436d8823df007bfd093600dc7a0b06f7e00524f644d0399346cea1b4fab1fe846da4df3cc9e),(4,0x541441341241,0x200120da86118a4dbe20758e00751f402998000306f06d0896e6001d39a7261802a23db0773c003c37ea),(4,0x251151051941,0x86db107acd00005dcf053000ff7990505a694043300012fcfb42001b6f000216ec3113fb8000783f96),(4,0x951551451351,0x36c0494e000647a820f22741151f67cc00f3b3e0d01ccd4c001061fd4db340818822aed00c0abef800146f8a),(4,0x381281181081,0x136cb6dd26c06c37bf427afa000f36fd4342c8004d37bc1db60f919bce56300006a7f16),(4,0x981881581481,0x136cb6d9a081b00371bf04e198241d169f3022a69d60558a0d730109f68a500217dedc2),(4,0x302202102002,0x144700195f7b9720a68c040d3da045433c66be80cc1a57b035361f7d5a1987d27800b50f8a766736461b66),(4,0x12902502402,0x36c005cf9eaabcf3025499a6b236dcda04e856fd03ac26b68e02001ec1ecd9b00a7c2fee404a398396),(4,0x412312212112,0x6da3b632ffc006f2d091b7e8021307799800dbfd58c1b5c83800eb97204b0489b000577a30428183409c9cc1ca),(4,0x122022912512,0xcf79f800b29a41ea004732fba629cfe6044c0cb5a86246c090346dda4d9ad805aba0a),(4,0x522422322222,0x1c81b46869c10db64d8002abf6e9b01aee100b31527c015e321aa9b600114bf9040ce228e6000579f40e1da22),(4,0x232132032922,0x8c039f99ff48c6f480a6c295645c86bd80172f7abc3036dd941bf56126f4ab3076f91b06),(4,0x932532432332,0x182400009a2ff10c02363d129b202b435e84407e60136dbb586c110e5b080126df9b600d3cbf77e),(4,0x342242142042,0x3601322f240536f518009837daa46db6d93073ef62306c14b391a822142f38443005815f92),(4,0x52942542442,0x3023f6c00e08680301ca430006b26c43205cf3c00232e886d83a0e3000113e9088deb6d80892e928c1dc02617357d0a39b64e),(4,0x452352252152,0x1b06bee002a8d205000a23da323000285f132be53002b7fec224006b43d5b02e13a0d843623701ac12e),(4,0x182082952552,0x23d00dfc86c396c083fa813a7a4601b30de4c8c1d25c003b5761c683b74836026b9b6186ad8145ec52),(4,0x582482382282,0x800146bf4b0194fc005c9e82d605934d15c3606c2bc50047ad47f0c3b0f374d0284a780007ebe53010197406),(4,0x103003982882,0x342635f8003c2f40084f9bf4c018e7a18c12c7801a52fc4db60db00075cf5421fb20da2),(4,0x503403303203,0x1b84d30b2d28dbd480e80e0039eba41b05acb4f6c6b85d8f372012192350d4db686c0b65edc2),(4,0x213113013903,0x36c09ec897ca80249d19318bf36f123766c0147fbd56004f568ac2000248ff1b6d9a),(4,0x913513413313,0x11800e27ef51180d2d9680e9b00784fbc119a70c081f3346590ba7db14c35bf8402a00c2e7442),(4,0x323223123023,0x21400c9da2b3512d803dae005e7e8374516f60024af305897ee00004b1f2e60428e000f93426a46d192),(4,0x33923523423,0x4b4603a1f4363627aa9fd8a46005d17ff35063d839821f14282a56f9f40195237002fd39084c12cd800fe9d0ae400c23d82),(4,0x433333233133,0x36dba6860003187a29b111687609295d804607a21203714d10c4394ad732750c034879e42306),(4,0x143043933533,0xcc37a6dd220047d6000267d1480addd0991e33003419ef99b6798cda691ca600751c802),(4,0x543443343243,0x400a8557e2c060234f0c000defa211f9dd86c6099298001726a14900bdd7401b649a3191bd26e00c8003237daa),(4,0x253153053943,0x4004045fe2002aed313191a70cab8061378000a35fe650fc0493a0086d8336403d473905603f0f000266fb2),(4,0x953553453353,0x7dac86c7190b2c862c41ce43810c13c39b04c9b606d00edc1698f2830014a7b30dfbf007a875016),(4,0x383283183083,0x1b649841faaee874a0db40807793d1ea6dba58d2ee00717d19cc028d70001f3e9e6c0056d78a),(4,0x983883583483,0x508ddeff6a1ab4dbf7d06a6c009d7b006e7be01a1f0001a768498040b7a536842680d41df364e6d92),(4,0x304204104004,0x402241c0011c344086dbf49b0876174436002527a26d8002e7f20a92ec35d302f4da869b60a0879b0ae),(4,0x14904504404,0x221798ad0751a5246c002d9f730c19c37c873140c001055fb30d5f5800281d0d2646db6000f99792),(4,0x414314214114,0x236c140822fe513474db03e887bf30194bcbd9f302727ca0627c9c80222c1a18436ae),(4,0x124024914514,0x2801f4f3921916f00135741b236e5d15011d0f3a2dc4376f05207b0669b0686fb081801093a62),(4,0x524424324224,0x6c9ad4c20010f4c01f75a8124c007798402a400fe418000ae5b10e1800a177462d8323762183680ba84a),(4,0x234134034924,0x4c923034a9e74766dfad409b93f600fa600341bf91180b07bf6e9003d001f26d8205a9fa42),(4,0x934534434334,0xdb6ab6004bf3d936db2140100fdccdc1031e887d14ec009e3a1a62fcaf763a7c04ff800445a802),(4,0x344244144044,0x4db1202e60e82cdb01e497900a6048d7da29979a961a09b00216f62ca0d95385eb04b6d82),(4,0x54944544444,0x74038f7e4049a076bde8498856f840ef9187019e6001847900a264fd402cefd3d1d360d25e6829b08e62f6d48d827d5c68ae),(4,0x454354254154,0x50006359f66c730d8013ebd0ce60303f6c84605167bf6608d8246d8b8725c86ee602b929f46),(4,0x184084954554,0x36c0ae62f200cdaaa1a609331bbc011ead0136c00a39ef15b6c994327903001b165032),(4,0x584484384284,0x6036b268ab0ae03a2120c6a980053de40ddb7088db8584ad7354db6c0971cd8a),(4,0x105005984884,0x6db789002ddb0005cba2b9b6f1436c53132afb02619a980133e90960db3746dea),(4,0x505405305205,0x47823419b0a300815221c80007d3f22000da7c5286db13082b18418e4db82c002aae9002),(4,0x215115015905,0x50600a17000234ca042b6de400018c17d2157743844362d141b23e860814920d0c309f5f002caa7b2),(4,0x915515415315,0x8e96d8a6db019ce1743960d813ff19a02490426d9a6070bc205536dc2),(4,0x325225125025,0x6db0001b1bd98e6af9bb94140536ed30266f0061aa3d0dbc4dbc0748eb466205ff41a),(4,0x35925525425,0x270e4001e37b7046017e17a0130275f6fc16b7364e400d350d05436c1ca0097d3dd139f90013187b076),(4,0x435335235135,0xc1ceb21a0c362d402983a82ad8001fd3d83a673efc01f6ff60e46f7ec364db604e0d3d02ce000172ff2),(4,0x145045935535,0x58340b93013ae4000960fe536d85937add04edb6ccdb60d81dc87b842307c02d41be26db06),(4,0x545445345245,0x32000432fc96db95016bdef0dec070f3db14e46c1430004457b26d804527fc5b306e),(4,0x255155055945,0x3c118058264346d8057ded06246ec40164d3df26d8a43005fc4f54400d3c6a164bbd1b2),(4,0x955555455355,0x1a0000d13e28c02815986c9b025978003f4f43a40027f3d1a0230e4334d80446ffd4c4445801387a52),(4,0x385285185085,0x1193ec2e9d800b57b06c4e180fc6106bb0d6de4378ca18764098406a00cab46ce587b80538e86e982),(4,0x985885585485,0x36c08525e9e607e1a83d50d8160058fc861ceb2000537f644c26c3bebedd0136c18ba8ec388dfa),(4,0x307207107007,0x1b569ead852037f39406ba06c046ec002d5d2c402d0a790541ddfa191808c6e8d66c18167f4e615d790f1e),(4,0x907707507407,0x11802b20be2393d1b44dba23020f2ebe53083f90000833fe2324aee0e844c8f9601039d10e),(4,0x317217117017,0xdb6c5b6c53097368fcdaac6ba8224061fb000d1fa20709b0e11046741c09e003ece503b6),(4,0x917717517417,0x3907ded196c5013301865f6218000db23e4ac1b62db6cd4300fec3f6a1ab1801bee5062),(4,0x327227127027,0x2071518002baf410800cd9cbe1227d000a85d189029f46888805390f60c342d1921d46a0deb90286ce),(4,0x927727527427,0xd81e83e0008e9a0086d8b287064467f0007ebfca8f517c87298223c8ba23cc227b92f461a0d1d25ec12),(4,0x337237137037,0x36c1fd7afb311e7f402cd806c0ec1446cd8400928b425a7bcd948230edd43a1b1aef30059b69ce),(4,0x937737537437,0x8c13a57e40046dbf6483019222bd16c00489bdd36f0be9a006df7ec1c2000f9b41770ae995c862),(4,0x347247147047,0x1157360b0db036ecfe43d2c1b6040be32ec256a0cc03967b27cb6780f3abdc3b201373f9c852),(4,0x947747547447,0x36c05735f747414337bf9072d352b35e00150efab91a08a57a31c8015cb00034ed3990b700c93db436406),(4,0x357257157057,0x39b157a27a18559f000101f9b37302b409f4126186fff2006200036d7dcc78bfcd83b6c005f3800089ff192bf35056),(4,0x957757557457,0x182eaf6f1360001fb7a3e2221c83b443051bcff40b50099cf42236c52005f3af24d801ec7792),(4,0x377277177077,0x60080f4736134855a8622375b05cc4bf668400a223a520236f60e9b761001c618792),(4,0x977777577477,0x80fdb136e58206c0a8c9348232e100431e690e6c0fa746c90044a1800549e874a8039197d84bd376),(4,0x387287187087,0x1b6d1b000737a7220481010dbb4e8017e65d24c9a61800a2b444db74cd39824406467c000da3a1a),(4,0x887787587487,0x1002b6b4f5b6bd575cd09a4002ceb4236d5306f7c0003a57c1b2051ad43d0c000599f64e1e),(1,0x987,0xaf3840009e2df8e27778016379d2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g44ok : ∀ e ∈ c10g44, c10valid e = true := c10good c10g44
set_option maxRecDepth 50000 in
def c10rows : List ExplicitEntry := (((((c10g0 ++ c10g1) ++ (c10g2 ++ (c10g3 ++ c10g4))) ++ ((c10g5 ++ (c10g6 ++ c10g7)) ++ (c10g8 ++ (c10g9 ++ c10g10)))) ++ (((c10g11 ++ c10g12) ++ (c10g13 ++ (c10g14 ++ c10g15))) ++ ((c10g16 ++ (c10g17 ++ c10g18)) ++ (c10g19 ++ (c10g20 ++ c10g21))))) ++ ((((c10g22 ++ c10g23) ++ (c10g24 ++ (c10g25 ++ c10g26))) ++ ((c10g27 ++ (c10g28 ++ c10g29)) ++ (c10g30 ++ (c10g31 ++ c10g32)))) ++ (((c10g33 ++ (c10g34 ++ c10g35)) ++ (c10g36 ++ (c10g37 ++ c10g38))) ++ ((c10g39 ++ (c10g40 ++ c10g41)) ++ (c10g42 ++ (c10g43 ++ c10g44))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 19)
    (selected : c10mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2533200) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=9) (cut:=7) (depth:=3)
    (prefMode:=c10pref) (by decide) c10rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend c10g0ok c10g1ok) (goodAppend c10g2ok (goodAppend c10g3ok c10g4ok))) (goodAppend (goodAppend c10g5ok (goodAppend c10g6ok c10g7ok)) (goodAppend c10g8ok (goodAppend c10g9ok c10g10ok)))) (goodAppend (goodAppend (goodAppend c10g11ok c10g12ok) (goodAppend c10g13ok (goodAppend c10g14ok c10g15ok))) (goodAppend (goodAppend c10g16ok (goodAppend c10g17ok c10g18ok)) (goodAppend c10g19ok (goodAppend c10g20ok c10g21ok))))) (goodAppend (goodAppend (goodAppend (goodAppend c10g22ok c10g23ok) (goodAppend c10g24ok (goodAppend c10g25ok c10g26ok))) (goodAppend (goodAppend c10g27ok (goodAppend c10g28ok c10g29ok)) (goodAppend c10g30ok (goodAppend c10g31ok c10g32ok)))) (goodAppend (goodAppend (goodAppend c10g33ok (goodAppend c10g34ok c10g35ok)) (goodAppend c10g36ok (goodAppend c10g37ok c10g38ok))) (goodAppend (goodAppend c10g39ok (goodAppend c10g40ok c10g41ok)) (goodAppend c10g42ok (goodAppend c10g43ok c10g44ok)))))) hp hl selected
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
      have hb₀ : (signature ((Nat.digits 10 p).take 1)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 2533200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 2533200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 2533200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 2533200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 2533200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 2533200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2533200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2533200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2533200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2533200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using hcount) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H4_R1_H2_R1.H1 := CryptPrime.PacketNew.excluded
