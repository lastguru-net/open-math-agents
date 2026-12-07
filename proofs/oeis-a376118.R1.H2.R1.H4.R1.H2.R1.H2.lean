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
def c1pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (2533200 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6000010))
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
    (hrange : 2533200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 6000010) : p ∈ ([] : List Nat) := by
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
def c2pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (2533200 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6000010))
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
    (hmod : (signature ((Nat.digits 10 p).take 2)).sum % 2 = 1)
    (hrange : 2533200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 6000010) : p ∈ ([] : List Nat) := by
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

def c3mode (k : ℕ) : Bool := decide (6 ≤ k)
def c3pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (2533200 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6000010))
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
    (hmod : (signature ((Nat.digits 10 p).take 3)).sum % 2 = 1)
    (hrange : 2533200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 6000010) : p ∈ ([] : List Nat) := by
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

def c4mode (k : ℕ) : Bool := decide (6 ≤ k)
def c4pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (2533200 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6000010))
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
    (hmod : (signature ((Nat.digits 10 p).take 4)).sum % 2 = 1)
    (hrange : 2533200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 6000010) : p ∈ ([] : List Nat) := by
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

def c5mode (k : ℕ) : Bool := decide (6 ≤ k)
def c5pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (2533200 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6000010))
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
    (hmod : (signature ((Nat.digits 10 p).take 5)).sum % 2 = 1)
    (hrange : 2533200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 6000010) : p ∈ ([] : List Nat) := by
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

def c6mode (k : ℕ) : Bool := decide (6 ≤ k)
def c6pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (2533200 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6000010))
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
    (hmod : (signature ((Nat.digits 10 p).take 6)).sum % 2 = 1)
    (hrange : 2533200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 6000010) : p ∈ ([] : List Nat) := by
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

def c7mode (k : ℕ) : Bool := decide (6 ≤ k)
def c7pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (2533200 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6000010))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(3325952,[]),(2983424,[]),(3048960,[]),(3573248,[]),(2897408,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(3163648,[]),(2999808,[]),(3294720,[]),(3065344,[]),(3589632,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(2801792,[]),(3326080,[]),(2802816,[]),(3327104,[]),(2983552,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(3049088,[]),(3573376,[]),(2991744,[]),(3057280,[]),(3581568,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(2897536,[]),(2963072,[]),(2799232,[]),(3163776,[]),(3229312,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(2999936,[]),(3294848,[]),(3065472,[]),(3589760,[]),(3571720,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(3162120,[]),(3293192,[]),(3588104,[]),(3576328,[]),(3195400,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(3326472,[]),(2885128,[]),(2921992,[]),(2987528,[]),(3053064,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(3577352,[]),(2930184,[]),(2995720,[]),(3061256,[]),(3585544,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List ExplicitEntry := [(2901512,[]),(3196424,[]),(3261960,[]),(3032584,[]),(3327496,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
abbrev c7g10 : List ExplicitEntry := [(3575880,[]),(3194952,[]),(3326024,[]),(3572296,[]),(3162696,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g10ok : ∀ e ∈ c7g10, c7valid e = true := c7good c7g10
abbrev c7g11 : List ExplicitEntry := [(3293768,[]),(3588680,[]),(2917960,[]),(2983496,[]),(3049032,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g11ok : ∀ e ∈ c7g11, c7valid e = true := c7good c7g11
abbrev c7g12 : List ExplicitEntry := [(3573320,[]),(2889288,[]),(2897480,[]),(3163720,[]),(2934344,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g12ok : ∀ e ∈ c7g12, c7valid e = true := c7good c7g12
abbrev c7g13 : List ExplicitEntry := [(2999880,[]),(3294792,[]),(3065416,[]),(3589704,[]),(3571848,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g13ok : ∀ e ∈ c7g13, c7valid e = true := c7good c7g13
abbrev c7g14 : List ExplicitEntry := [(3580040,[]),(3162248,[]),(3227784,[]),(3293320,[]),(3588232,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g14ok : ∀ e ∈ c7g14, c7valid e = true := c7good c7g14
abbrev c7g15 : List ExplicitEntry := [(3576456,[]),(3195528,[]),(2802312,[]),(3326600,[]),(3572872,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g15ok : ∀ e ∈ c7g15, c7valid e = true := c7good c7g15
abbrev c7g16 : List ExplicitEntry := [(3581064,[]),(3163272,[]),(3228808,[]),(3294344,[]),(3589256,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g16ok : ∀ e ∈ c7g16, c7valid e = true := c7good c7g16
abbrev c7g17 : List ExplicitEntry := [(2885256,[]),(2950792,[]),(2922120,[]),(2987656,[]),(3053192,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g17ok : ∀ e ∈ c7g17, c7valid e = true := c7good c7g17
abbrev c7g18 : List ExplicitEntry := [(3577480,[]),(2893448,[]),(2958984,[]),(2930312,[]),(2995848,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g18ok : ∀ e ∈ c7g18, c7valid e = true := c7good c7g18
abbrev c7g19 : List ExplicitEntry := [(3061384,[]),(3585672,[]),(2901640,[]),(3196552,[]),(2967176,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g19ok : ∀ e ∈ c7g19, c7valid e = true := c7good c7g19
abbrev c7g20 : List ExplicitEntry := [(3262088,[]),(3032712,[]),(2803336,[(1,0x0,0x6404940a)]),(3327624,[(1,0x0,0x4345402)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g20ok : ∀ e ∈ c7g20, c7valid e = true := c7good c7g20
set_option maxRecDepth 50000 in
def c7rows : List ExplicitEntry := ((((c7g0 ++ c7g1) ++ (c7g2 ++ (c7g3 ++ c7g4))) ++ ((c7g5 ++ c7g6) ++ (c7g7 ++ (c7g8 ++ c7g9)))) ++ (((c7g10 ++ c7g11) ++ (c7g12 ++ (c7g13 ++ c7g14))) ++ ((c7g15 ++ (c7g16 ++ c7g17)) ++ (c7g18 ++ (c7g19 ++ c7g20)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 13)
    (selected : c7mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1)
    (hrange : 2533200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6000010) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=6) (cut:=7) (depth:=0)
    (prefMode:=c7pref) (by decide) c7rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c7g0ok c7g1ok) (goodAppend c7g2ok (goodAppend c7g3ok c7g4ok))) (goodAppend (goodAppend c7g5ok c7g6ok) (goodAppend c7g7ok (goodAppend c7g8ok c7g9ok)))) (goodAppend (goodAppend (goodAppend c7g10ok c7g11ok) (goodAppend c7g12ok (goodAppend c7g13ok c7g14ok))) (goodAppend (goodAppend c7g15ok (goodAppend c7g16ok c7g17ok)) (goodAppend c7g18ok (goodAppend c7g19ok c7g20ok))))) hp hl selected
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
def c8pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (2533200 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6000010))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(3325952,[]),(2983424,[]),(3048960,[]),(3573248,[]),(2897408,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(3163648,[]),(2999808,[]),(3294720,[]),(3065344,[]),(3589632,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(2801792,[]),(3326080,[]),(2802816,[]),(3327104,[]),(2983552,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(3049088,[]),(3573376,[]),(2991744,[]),(3057280,[]),(3581568,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(2897536,[]),(2963072,[]),(2799232,[]),(3163776,[]),(3229312,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(2999936,[]),(3294848,[]),(3065472,[(1,0x7,0x3140d8db2)]),(3589760,[(1,0x7,0x206d81401f265032)]),(3571720,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(3162120,[]),(3293192,[]),(3588104,[]),(3576328,[]),(3195400,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(3326472,[]),(2885128,[]),(2921992,[]),(2987528,[]),(3053064,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(3577352,[]),(2930184,[]),(2995720,[]),(3061256,[]),(3585544,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List ExplicitEntry := [(2901512,[]),(3196424,[]),(3261960,[]),(3032584,[]),(3327496,[(1,0x7,0x903b6a10a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
abbrev c8g10 : List ExplicitEntry := [(3575880,[]),(3194952,[]),(3326024,[]),(3572296,[]),(3162696,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g10ok : ∀ e ∈ c8g10, c8valid e = true := c8good c8g10
abbrev c8g11 : List ExplicitEntry := [(3293768,[]),(3588680,[]),(2917960,[]),(2983496,[]),(3049032,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g11ok : ∀ e ∈ c8g11, c8valid e = true := c8good c8g11
abbrev c8g12 : List ExplicitEntry := [(3573320,[]),(2889288,[]),(2897480,[]),(3163720,[]),(2934344,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g12ok : ∀ e ∈ c8g12, c8valid e = true := c8good c8g12
abbrev c8g13 : List ExplicitEntry := [(2999880,[]),(3294792,[]),(3065416,[(1,0x7,0x307dd6a0c6ca06e)]),(3589704,[(1,0x7,0x2801f474c11da)]),(3571848,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g13ok : ∀ e ∈ c8g13, c8valid e = true := c8good c8g13
abbrev c8g14 : List ExplicitEntry := [(3580040,[]),(3162248,[]),(3227784,[]),(3293320,[]),(3588232,[(1,0x7,0x3a5d08a00487f82)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g14ok : ∀ e ∈ c8g14, c8valid e = true := c8good c8g14
abbrev c8g15 : List ExplicitEntry := [(3576456,[]),(3195528,[]),(2802312,[(1,0x7,0x241cdbb6)]),(3326600,[(1,0x7,0x1b7061686da0a)]),(3572872,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g15ok : ∀ e ∈ c8g15, c8valid e = true := c8good c8g15
abbrev c8g16 : List ExplicitEntry := [(3581064,[]),(3163272,[]),(3228808,[]),(3294344,[]),(3589256,[(1,0x7,0xf7f90ec7738195743a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g16ok : ∀ e ∈ c8g16, c8valid e = true := c8good c8g16
abbrev c8g17 : List ExplicitEntry := [(2885256,[]),(2950792,[]),(2922120,[]),(2987656,[]),(3053192,[(1,0x7,0x1b4320a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g17ok : ∀ e ∈ c8g17, c8valid e = true := c8good c8g17
abbrev c8g18 : List ExplicitEntry := [(3577480,[(1,0x7,0xc2d53620a0da2)]),(2893448,[]),(2958984,[]),(2930312,[]),(2995848,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g18ok : ∀ e ∈ c8g18, c8valid e = true := c8good c8g18
abbrev c8g19 : List ExplicitEntry := [(3061384,[(1,0x7,0x20559fb81ec7a3a)]),(3585672,[(1,0x7,0xc81c60c0199792)]),(2901640,[(1,0x7,0x8213800b8da83a)]),(3196552,[(1,0x7,0x78d390c4c05867ea)]),(2967176,[(1,0x7,0x10da2db72e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g19ok : ∀ e ∈ c8g19, c8valid e = true := c8good c8g19
abbrev c8g20 : List ExplicitEntry := [(3262088,[(1,0x7,0xdb53658ebf9096)]),(3032712,[(1,0x7,0x5002727c0a1c2)]),(2803336,[(4,0x3210,0x21bb6ed583040e9b64e6d8c3b4c527572046daa),(3,0x754,0x142e8fdb09ab6502a9007267ef8e811c955a3990a985f4d6)]),(3327624,[(4,0x3210,0xdb611df982080094724014a0c98dd87a859b769b6f53865a3a),(3,0x754,0x30f0ca0eb6a350808a8a17d812600419fce)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g20ok : ∀ e ∈ c8g20, c8valid e = true := c8good c8g20
set_option maxRecDepth 50000 in
def c8rows : List ExplicitEntry := ((((c8g0 ++ c8g1) ++ (c8g2 ++ (c8g3 ++ c8g4))) ++ ((c8g5 ++ c8g6) ++ (c8g7 ++ (c8g8 ++ c8g9)))) ++ (((c8g10 ++ c8g11) ++ (c8g12 ++ (c8g13 ++ c8g14))) ++ ((c8g15 ++ (c8g16 ++ c8g17)) ++ (c8g18 ++ (c8g19 ++ c8g20)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 15)
    (selected : c8mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1)
    (hrange : 2533200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6000010) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=7) (cut:=7) (depth:=1)
    (prefMode:=c8pref) (by decide) c8rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c8g0ok c8g1ok) (goodAppend c8g2ok (goodAppend c8g3ok c8g4ok))) (goodAppend (goodAppend c8g5ok c8g6ok) (goodAppend c8g7ok (goodAppend c8g8ok c8g9ok)))) (goodAppend (goodAppend (goodAppend c8g10ok c8g11ok) (goodAppend c8g12ok (goodAppend c8g13ok c8g14ok))) (goodAppend (goodAppend c8g15ok (goodAppend c8g16ok c8g17ok)) (goodAppend c8g18ok (goodAppend c8g19ok c8g20ok))))) hp hl selected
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
def c9pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (2533200 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6000010))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(3325952,[]),(2983424,[]),(3048960,[]),(3573248,[]),(2897408,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(3163648,[]),(2999808,[]),(3294720,[]),(3065344,[(1,0x87,0x186c000f29e0ed8003ae782)]),(3589632,[(1,0x87,0x4621364a946bd056)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(2801792,[(1,0x87,0x68ca30c743647df00723762)]),(3326080,[(1,0x87,0x6dc850ba3a)]),(2802816,[(1,0x87,0x6079836fc3fbf00617eee)]),(3327104,[(1,0x87,0x60f43edc9b02e2b179a)]),(2983552,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(3049088,[(1,0x87,0x1c3fa9768183270cba18a)]),(3573376,[(1,0x87,0xc02343ecd800227f66)]),(2991744,[]),(3057280,[(1,0x87,0x36da981e8f9aa)]),(3581568,[(1,0x87,0x41512f6cb60029cff36)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(2897536,[]),(2963072,[]),(2799232,[(1,0x87,0x3015bba10d63f3a)]),(3163776,[(1,0x87,0x1000b3ffe0a0c02e372be)]),(3229312,[(1,0x87,0x281a0abc93d04d356)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(2999936,[(1,0x87,0x21941c0a0c01eef32)]),(3294848,[(1,0x87,0x21b7306bdba6a)]),(3065472,[(4,0x84838280,0xd83ba4afccc60c8a30600eb7ca6db1850dba3dcdb0c9b3f3636cd36d99b001f91f8a),(4,0x37270785,0x31927e6022140419ff70a4db6011c27f635203a4405b4a7b706df2406301fbf183600be23ede),(4,0x87775747,0xd8c935f39204292f126d43b36010f8f34647e906e380002f67fd34a5ce005855a819b6d92)]),(3589760,[(4,0x84838280,0x3030bc00a176106ca1e82543001277b188f37f6d5a86c00e32bf846dd804d978bbc001ae772c07ededba),(4,0x37270785,0x10012affe2d8a58fd926c0d4767b9861961b9842167f3d4802c0f60d1097b7852f740004a3f9a),(4,0x87775747,0x18641c000917d0c75e15ef9102baf46c09ab8047ce41eb36de1314c0316e00080facdb61f9b5a02)]),(3571720,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(3162120,[]),(3293192,[]),(3588104,[(1,0x87,0x8341cd8d206)]),(3576328,[]),(3195400,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(3326472,[(1,0x87,0x10b1cc02573894007bf732)]),(2885128,[]),(2921992,[]),(2987528,[]),(3053064,[(1,0x87,0x1810b7511da)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(3577352,[(1,0x87,0x36d818356e72e)]),(2930184,[]),(2995720,[]),(3061256,[(1,0x87,0x50309376022182)]),(3585544,[(1,0x87,0x100c0bed8460e96cd886)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List ExplicitEntry := [(2901512,[(1,0x87,0xa00d503fc100d1b740a)]),(3196424,[(1,0x87,0x9311803fd7e869a2)]),(3261960,[(1,0x87,0x20005cbf26db2)]),(3032584,[(1,0x87,0x615b3411837b0082380028ae16)]),(3327496,[(4,0x84838180,0x603137002536806dba61b6d4c07d1f60a6d806672f136d8b193643c117fc819a),(4,0x37170785,0x2801553f111b64cc09b0f1a721c51003fcf181c8d842362c9805c07f110029b37ea),(4,0x87775747,0x601af7ec04e81d9514d1550c41435c84a7ee00681fb52a96759808e60a991c1401b31a336)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
abbrev c9g10 : List ExplicitEntry := [(3575880,[]),(3194952,[]),(3326024,[(1,0x87,0x111936db2)]),(3572296,[]),(3162696,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g10ok : ∀ e ∈ c9g10, c9valid e = true := c9good c9g10
abbrev c9g11 : List ExplicitEntry := [(3293768,[]),(3588680,[(1,0x87,0xd82c46d410db86)]),(2917960,[]),(2983496,[]),(3049032,[(1,0x87,0x36d41a41aa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g11ok : ∀ e ∈ c9g11, c9valid e = true := c9good c9g11
abbrev c9g12 : List ExplicitEntry := [(3573320,[(1,0x87,0x1928c124f9022)]),(2889288,[]),(2897480,[]),(3163720,[(1,0x87,0xc319dabc80a86daa)]),(2934344,[(1,0x87,0x36f46182)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g12ok : ∀ e ∈ c9g12, c9valid e = true := c9good c9g12
abbrev c9g13 : List ExplicitEntry := [(2999880,[(1,0x87,0x3681d279d146dfa)]),(3294792,[(1,0x87,0x11c186d82)]),(3065416,[(4,0x84838180,0xda88fd368ac71d003b0ec1110c82f79d02900949ef99403300d8020357436),(4,0x37170785,0x509016768e64448c6f38ea02f6da330db8bdd80a174048f310c8e8536dc2),(4,0x87775747,0x23410222600edba0242ee8649b43600c5f5064289b4211be6)]),(3589704,[(4,0x84838180,0x6382790136deb310c1802086906d9a6e8100482d2d140cd9012),(4,0x37170785,0x3fc3a09505069a8430134dd1926c1296f80298f612e46c604f66c02),(4,0x87775747,0x36c4411591f760080f4a1836cd8a0c16683d09534a17e1a82a)]),(3571848,[(1,0x87,0x9c9e762300f1ef72e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g13ok : ∀ e ∈ c9g13, c9valid e = true := c9good c9g13
abbrev c9g14 : List ExplicitEntry := [(3580040,[(1,0x87,0x6c1003ed91b4802)]),(3162248,[(1,0x87,0x10047bb78bd00172de8f6)]),(3227784,[(1,0x87,0x8c1e760055da11b072f5b08e)]),(3293320,[(1,0x87,0x1b303c0ddd0a30daa)]),(3588232,[(4,0x84828180,0x172f803581e260b6cd82660b0df461876f0607141824df2e454603b16e),(4,0x27170785,0xc071af68a3e4c0ec7f4b36e3b406880075efc1b14029b6c59c2),(4,0x87775747,0x26d998034f7d21831204c2472109b6cb03a4740650fe857e6d92)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g14ok : ∀ e ∈ c9g14, c9valid e = true := c9good c9g14
abbrev c9g15 : List ExplicitEntry := [(3576456,[(1,0x87,0xb0003707fdd8456f001307432)]),(3195528,[(1,0x87,0x9b05784d399a0d4b1cd816)]),(2802312,[(4,0x84828180,0xa0039497614b0145e78223027aa421de7a39ba4dcaf3e7b417003107d2),(4,0x27170785,0x50a0c1b44b12fa14a193c9bc36dd9b0b630d1020082819a7335026),(4,0x87775747,0xd8051ba830549c86ee483606c004acf9620023fdf336d55db9a26c00debf240066079a)]),(3326600,[(4,0x84828180,0x9b68081801083dbad8bcaba10497c0216d2511ba41b6006d73c5286c8436dda),(4,0x27170785,0x2400aafe7586e881fe980879d1860cec34682920006f1ef95ac39da64211843413d35e),(4,0x87775747,0x6080d64e5f90c59b64389c0581a3b984146a0d1b6c9a4000a17cd316)]),(3572872,[(1,0x87,0xd9991167b82a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g15ok : ∀ e ∈ c9g15, c9valid e = true := c9good c9g15
abbrev c9g16 : List ExplicitEntry := [(3581064,[(1,0x87,0x26fcd87987f43a)]),(3163272,[(1,0x87,0x3666791e6a4de2)]),(3228808,[(1,0x87,0x6d0e58be41969036)]),(3294344,[(1,0x87,0x89ce846d9a)]),(3589256,[(4,0x84828180,0x36635b56a026c01a16b01a6c229ded0db0304e3d5c440709ff421b6098210b00155ea0ac276da2be),(4,0x27170785,0x2e364351bf7860226ce693ec4ae326a5a530b7f283c6b578052ebf8886dc88d92),(4,0x87775747,0x401b6fdabdb4c0288e076268c5301b67b6186c94002877fb36d8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g16ok : ∀ e ∈ c9g16, c9valid e = true := c9good c9g16
abbrev c9g17 : List ExplicitEntry := [(2885256,[(1,0x87,0x43166db06)]),(2950792,[(1,0x87,0x18a03780021ffa54396)]),(2922120,[(1,0x87,0x21f98443a22)]),(2987656,[(1,0x87,0x19804c07c802)]),(3053192,[(4,0x83828180,0x108cf4656db01cdb27994346000d5cf0429fe0250e80d86b6f9094c9eeb001f4f37040b036),(4,0x27170785,0x138f630a0d9a611a780131f6181d3e8ed0abda3274304b096103a6de183e03486),(4,0x87775737,0x278b01da7b418cc8346446db6c92dac6437861b609b01e8f4825b277f3b18e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g17ok : ∀ e ∈ c9g17, c9valid e = true := c9good c9g17
abbrev c9g18 : List ExplicitEntry := [(3577480,[(4,0x83828180,0x6c0ca0332dc8508a0d0af0009d7476db06aa3a3e66c1979a21954af00142ec5310c013b9f148325c1a72),(4,0x27170785,0x10345140d192db648013ebc0c3bb692cbd2d41ba30c63d4159877a6f66d412),(4,0x87775737,0x26e98f5eec2b36cc1981f430805b0c3f507699f8e60648c00a21e221a)]),(2893448,[(1,0x87,0x4146025ae9029875bd1b2)]),(2958984,[(1,0x87,0x1315d007f35696e)]),(2930312,[(1,0x87,0x8da14336)]),(2995848,[(1,0x87,0x708cd89d0101d41d832)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g18ok : ∀ e ∈ c9g18, c9valid e = true := c9good c9g18
abbrev c9g19 : List ExplicitEntry := [(3061384,[(4,0x83828180,0x13255b05a49004a33e93015c1ee4d83ce99ac04a6f4c080ccc08a1af510c00a81ece),(4,0x27170785,0x1383605027b181fe21b0032cbf81830dbe9bb0899b576b079003fbe4099ae05283201f3326c5a),(4,0x87775737,0x136e05c9ed926c0a24b500242af736a0c9360619b3e8d661a1816cb436)]),(3585672,[(4,0x83828180,0xa283cfd6282950037969cb6c141043d9b21b2169afa1218372ec338e88e),(4,0x27170785,0x6db6270323374e5306c6b00099f4523019d7404d2049824b06d358a06dbb6d9a),(4,0x87775737,0xa36e00dbda8327bba304d8095f841a21b6db24d81b47d40821ab30db0583ad3dba)]),(2901640,[(4,0x83828180,0x87f2000cdafcadbf69b6cb6c0f12d4010800203f2118a6d91b6dfa),(4,0x27170784,0x6d803abf62b62801280203fbc308958d4313100fd00f6ed141a261318745a),(4,0x87774737,0x1b016b6d001b6e19354c02b2d8a4db76a03be690232016b49fc212a3a9da1a)]),(3196552,[(4,0x83828180,0x4832424db002875e050dd10da1b6cd8200d58c00b5b4923075d746a),(4,0x27170784,0x3614311f301039a07f93036105e3b0c9b081469811a7b72e6c43d57a25607fb21fa),(4,0x87774737,0x2809efedda36fd360abed1899b468e8106890981eee926de2)]),(2967176,[(4,0x83828180,0x212360880107bf29870664361193c0332762dcd90ccf746d40140dc67631c46c203d217b86),(4,0x27170784,0x236d89b749b6dd0eab21bd660fc3426d8340fa3a6d409a1ef7496),(4,0x87774737,0x1b0734fa149ca9b0304f09a3a460028f7a980d0b405203c29c8341da7d802)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g19ok : ∀ e ∈ c9g19, c9valid e = true := c9good c9g19
abbrev c9g20 : List ExplicitEntry := [(3262088,[(4,0x83828180,0xdb0c039bb0160d8b802e6f2149823768e4da24e8850876c165d68ca03a15a02),(4,0x27170784,0xc3b2ff7103871ce581fe2b9e030bd40cdb62982b8b4e3015e7000abb43661904201258fba6),(4,0x87774737,0x256735646f1236d901f4e006fdb400893c3628a1d250dd18159fdaa)]),(3032712,[(4,0x83828180,0x6b0436f10c0a1c281d1b34c045dedd62c77e4029b6fd41227bdea),(4,0x27170784,0x4871436cd1f11d393749843005dbd3843cba09180f0800a0dda),(4,0x87774737,0x4c089fa10d9834c07d627a08a094c0853ce118b87415114dbde977350a6)]),(2803336,[(4,0x30201000,0x6c01fdd343f6cc1c336c35febe89609d5f6393203a35fd43d906d98d050887443604ffec32),(4,0x1805040,0x140a8046d8362804dd02210f16c0278e82e1babc04511e2db6dfa),(4,0x41312111,0x86d8a800232f83287060097bdca142e92e4001c7fca40324d20200d108ffa),(4,0x12028151,0x8db7c202f3f7a210cf1d0d5a04343c8193a07a21b045b2c0588d8d6c03952fba),(4,0x52423222,0xdbe040dda62354c8666142e92e6c00c41e26c1f34ce83614cbd822b679f2),(4,0x23130382,0x200495d1461806a81f432616af464a06df24c0073af2241b04d0def98c20064004b7ec6a),(4,0x83534333,0x1b0014279988163a011c9fe0047fcc91097b76506db95360c445ce4cd02a),(4,0x34241404,0x13113f29a499a0f6601fd3c83246c1301a9dd0903447476690f3018bfd82),(4,0x5845444,0x88e606c5a0bf9e0e64bd1968c31013a85adb749c9c0452d0d36ae044fcd91b6d82),(4,0x45352515,0x60b6cf646db6289737376d04e37800fc3404a04348f204618078010fe101a5022ac5afba02),(4,0x17078555,0x4d88f02834da919bd066603d4c3e9a9b6099e9efcc9984c6600369d04db46),(4,0x57473727,0xda7486db14436c143902edba8726d93c1f6d00ca1acdb001b17ccd805507b26),(2,0x8777,0x50db0c368d368effa84aa146a)]),(3327624,[(4,0x30201000,0x226780224d1b60800a3da5b2866434e800208fcb03fc988e0af47ac0c383c8621257306fd0a88fa4a),(4,0x1805040,0x6c01983f341a279a25a3e6d4a1b34db92864484350664093b21b1a1f27c682e),(4,0x41312111,0x4374200b3f484400878d8169b6a9815897f336dc703fc219930078ded82),(4,0x12028151,0x6d91b6f96c0276de0e6dd26a0560064aff646f08db76),(4,0x52423222,0x1157d052377f4149d980c2fa047a1e6d5100120bf66d90510096391b60035fff081fe),(4,0x23130382,0x36db94b681fe6db336dca6de26f2e649b6e82087900a),(4,0x83534333,0x411b8202046602a4e8a6db14c8885ece6c4b247cf44b6db2),(4,0x34241404,0xa2c619f20093d324bb700069dd940ff4c0042cf12240134c19800294fd6),(4,0x5845444,0x74056dc3a056088efd40127f64000b93ea883987b369001fa7403019a6e88e400f5bf640bcf54036),(4,0x45352515,0x21b43600579f5482c94f50d486c940679ec8d829b07c85b03fc8020cd4293003653c80a),(4,0x17078555,0x10311a07d844402b81720eb6d9336d0f8dc03fdcc93601b35d1b2),(4,0x57473727,0x194198434d090206284423edd36cc8d822331026a00284e000be746e401fe),(2,0x8777,0x3650a30eaed092004e1e060491ca056)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g20ok : ∀ e ∈ c9g20, c9valid e = true := c9good c9g20
set_option maxRecDepth 50000 in
def c9rows : List ExplicitEntry := ((((c9g0 ++ c9g1) ++ (c9g2 ++ (c9g3 ++ c9g4))) ++ ((c9g5 ++ c9g6) ++ (c9g7 ++ (c9g8 ++ c9g9)))) ++ (((c9g10 ++ c9g11) ++ (c9g12 ++ (c9g13 ++ c9g14))) ++ ((c9g15 ++ (c9g16 ++ c9g17)) ++ (c9g18 ++ (c9g19 ++ c9g20)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 17)
    (selected : c9mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1)
    (hrange : 2533200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6000010) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=8) (cut:=7) (depth:=2)
    (prefMode:=c9pref) (by decide) c9rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c9g0ok c9g1ok) (goodAppend c9g2ok (goodAppend c9g3ok c9g4ok))) (goodAppend (goodAppend c9g5ok c9g6ok) (goodAppend c9g7ok (goodAppend c9g8ok c9g9ok)))) (goodAppend (goodAppend (goodAppend c9g10ok c9g11ok) (goodAppend c9g12ok (goodAppend c9g13ok c9g14ok))) (goodAppend (goodAppend c9g15ok (goodAppend c9g16ok c9g17ok)) (goodAppend c9g18ok (goodAppend c9g19ok c9g20ok))))) hp hl selected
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
def c10pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (2533200 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6000010))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(3325952,[(1,0x987,0x203663c002c9e43136ede)]),(2983424,[]),(3048960,[(1,0x987,0x6db9200b9799a)]),(3573248,[(1,0x987,0x3650c57b0c20004acff96)]),(2897408,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(3163648,[(1,0x987,0x487a4d19c011698ec1adb66)]),(2999808,[(1,0x987,0x6c81422cc001459a32db63599e694e)]),(3294720,[(1,0x987,0x1b6a492d1b0000665f8a)]),(3065344,[(4,0x985984983980,0x130420f00026cfdd08013c26fb6183a0b2b6d1ea16696dde6dd89324d90dc000096350632603d0001265f933742b11c39b1b6000372782),(4,0x957947937907,0x602c819eed6c00a99ec9302ccf0062a337b0bab20000709fc9b6dbf3610377c003a451f89406a3b9e336de2),(4,0x487387087977,0x1d0a54f7800583ed835b0071ec7cb4c0b0d2c008fde60218002fd7b26d80a4970003277a02db6e1cdb096089fe030404aaa5da1a),(4,0x987887787587,0xc3639bdcda39b006c5f40991b0062689fd9b60a0c73c8423800df3abbf428194005c340e826981e8ff6d925ee736dda)]),(3589632,[(4,0x985984983980,0x21876246000a50e833206725f0006f2d39411fbe0341ffbeee2000159bf09b0a239fdf994002c6fb64c0690c0016060000529c85b5aba822),(4,0x957947937907,0xa18b71b9fa0f5b6000ee7d9a252be6c0005539f64c0795d8000947a25cc9b72c0067974a5b609b0014fffd96000da79da),(4,0x487387087977,0xdb6c3ab5e1d40d21934a0f001154878a4c003ac67d0db6002547f97e228405d8c005226e438c05c1da87366f89c86cc4000383cf56),(4,0x987887787587,0xcf1a0175cf87b183d0ae6c943000769bf04da01f8744d8d4db724361e6630d8009ccfddb36c000c3efe2300115ff82)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(2801792,[(4,0x985984982980,0x88614394b00003c6e03509908574736a803f1e006832bc51181b5e9600003f1b066c185d77b566048c7e0003d0dcc6f1c037a32),(4,0x957947927907,0x61ddbcc001721bea440d3e78f29d580402d86cb003bbfb8443001ed7b15b6d591b001b7f1886cde),(4,0x487287087977,0x724abb800dabec19811087d8b4db72b03f7decd36ab10141c2b616cb4aaf74430019cc7b618600b57446),(4,0x987887787587,0x905837a740bcf4060000419c88500010f07ee366180146ec365360099d1be867b0c800003e7f14a1bb3030ab0011df7026)]),(3326080,[(4,0x985984982980,0x180abec00246f90136ed36000128cf248027ef001191fc508600be957e090023e7b649b40c747c00089330010df2),(4,0x957947927907,0x6f3e95026c0164e8290022af0000271fc1b6005dbee9360065f19f8720c00085fe8e6cd9b5f0002c0f231003cff0002e4e7b2),(4,0x487287087977,0x189665ffb7cdb0495fd862fc9803534fc8c245300bf93ca48004ab1f926c0018271eec0bffe6f1e),(4,0x987887787587,0x1b027f60016af5bb2e1d6004e2e8dd4026930003b9e6236da2040c008bb3f72627d1cdbb20069ef766d800d25fba)]),(2802816,[(4,0x985984982980,0x30062feccdc0aeff5983b310f1c477c86d9138782f567353602602d8000155f03c9f081752ec182),(4,0x957947927907,0x1c27805bfa31363d58f000e3172b31bd4e95000b1bfe5d30015e6f60803ff6c00123b913236d8696d1b66e),(4,0x487287087977,0x80c6a733586db34c0eb1700135dcf56c49926002e64e679059dcc5cd5ab021dfb1c794e0c005498f06),(4,0x987887787587,0x11b5530934f34f86408cb80378e87eb6c001bc60000903c9cdb61a852339d36d8a78f8faf600003cc7e66900010a5febe)]),(3327104,[(4,0x985984982980,0x1b6c00011ff99b40b21e0003682fa336c0067bfe62e7e6f1300b67b0001acfd29b6c1304118c001105c8463c937c4e),(4,0x957947927907,0x70ce5e3cc10d8808a105dd4d360023e1f736db0003d67b26db6ac6ada00001757abc557fb6f4d900f7ba9a0a),(4,0x487287087977,0x1009a6e000515b022ead00107d1f2cdb6fd3434f30018edd3d4c058091e44db04d8009f6f028dd00d68780006e478a),(4,0x987887787587,0x8401ce005227b08cdb000127df291802f99c0001ab6886d80004a1f2420a0f0c05fb7a15cc32e9e000915fc2300028c7da)]),(2983552,[(1,0x987,0x36db276c00de4b7a2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(3049088,[(4,0x985983982980,0x230c35e7d028871a37ccdba36c00ca8ec5b0035de87b681f83fb9503fbec0045c7fc6db20ad59474a),(4,0x957937927907,0x621295c4e5236c59630700076dc000118fa288cb9a46005908b4c4d8001737c01806a297800a741f8a128721b07b60000ff7b641fe),(4,0x387287087977,0x4eab46d195bcf42a6c0a049e8080071bbdb544283236036f74314c8ab5a36c6c00023b1ece),(4,0x987887787587,0xd98a14c004fa59821b02090e00020a7029c0e23bc00cb03ce401127b000b08afd261b6c901abe5e0001dcfba990ca8b89002457d82)]),(3573376,[(4,0x985983982980,0xd9d726fd0a36c14c0323f0000676fa8222f699f03d66fbd0517a40ce7da00009ffe1b6dc1003797b16),(4,0x957937927907,0x1b014e43ed82c0647a40c9985c27b68e6db84581f00849e85b0ba629f6aea0035dcb01f0a000bc4afa2),(4,0x387287087977,0x1b4084929c8edb6c9183d58e000427de98309ad576fe4c03d2bd9060c0001931e0918aca5780006fdf30c3000e2679a),(4,0x987887787587,0xdb0b64407a046c027bf2a9b6ccdb0016b56fba9b60041ce0001a17f9880056eb37c26db6e4163d8000dfc7aa)]),(2991744,[(1,0x987,0x6c05e7ecc8047d7bc6)]),(3057280,[(4,0x985983982980,0x13604c7f5fe246db0000acfece1313a0005c73e4a0d80889fbbd912f64312b21af942002af6000b67b56d800eb0ef176d6f971bec42),(4,0x957937927907,0x98002ff5fee40d82906c56db6f918f70007337c96db00215bf82a18916127b0e8eedcdda),(4,0x387287087977,0x175702aade64941b62919c5f3bb136fd36005b0fb056073748001751cf3585af700038627a2),(4,0x987887787587,0x136cb5109d8366d801583b10ce3bd11e0002d6bc04062db001907431430a0ee3a41ccec18964c780003f5de9b6013f9b7a39005b3e00025378a)]),(3581568,[(4,0x985983982980,0x4d8048bdf95b0260580032ef0b25278083160005a7f53786e9475a562fd0b60000f93dd36c5d2f7000d2bfeb5b41fb0616c62),(4,0x957937927907,0xcd32fa1ea50033c2f6aca1b7e500133f8000100be99b006e3700009c7a428cd3b6b34b4903600a81ccb1ff80469cc5e),(4,0x387287087977,0x4c0002527ea6db462368c6054137714043d78b77f00d52e07b8953403a913bf8a6c00ccbbd129d13e0001019f46),(4,0x987887787587,0x12000735c000b65d830002cb79b9b0224fad43489b6c06e0be180f9b06d992a3f0029daf988dbc8302c1f757f2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(2897536,[(1,0x987,0xa190ad1dbf445b0005df1f0e)]),(2963072,[(1,0x987,0x4002483a1546d9e)]),(2799232,[(4,0x985983982980,0x6db6ec20007fafea2036d2fda3982051fbce84495f6c4cab6bc001f8da06288016a553e4d80bcdc001ea73036),(4,0x957937927907,0x436d80505016b7c272250005dbf6a9b6c93600420f93077d60052f60000c0bce9816ffb6063382e8ce),(4,0x387287087977,0xc0a5be706dab4c00b238000a21d621803a5cd3536db95025aba3e4e4067459d0698a),(4,0x987887787587,0x136db66c00297fe4c36c0000e4fcd4020629b60025f7f2b6ed36402a8b78000407c250000d6aff7e)]),(3163776,[(4,0x984983982980,0x36f060006207c932740738660da2a009eff0000babed600355600013ff9a6c00146fcb54cc8001febfd2),(4,0x947937927907,0x8d4c038ab00044574a9b646c0d0ff7454881f357f108c0002b8df2903cecc0078b7a4c058cf02),(4,0x387287087977,0x230039e97c120001dc0f2736d872ebe0003fdcc61d18e72fcdb017ddfb426c1106189b6057782f26),(4,0x987887787487,0x4d823374739ac0793717362862bf01a453b0040059b7b664100161c85f26f147add86288dbb6dba)]),(3229312,[(4,0x984983982980,0x9800176fc977b3803b330000f3f894806f1b0027db88de39d07ce5a7ab01f5bdea50c2037be1e6c01ed7472),(4,0x947937927907,0x37df80293e7661f39a00001117b7461b6a735a7a880ec74c0663f000028f7830441e7af305fa73b695f811979b66),(4,0x387287087977,0x1b11097977aa80481e7b2446000cf1e8249f606c26c0004d5cab602177c0000a37c121a08cb8cc001e243a930311f6086ebec00193732),(4,0x987887787487,0x286dbb3600413e34db11bb5871860db48283cde048005a7e2b6d8b859fc00012e3c1b6c3b1a39f1a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(2999936,[(4,0x984983982980,0x6819932b81260000595f6c200210ff70403647000e8b95100459777ad80432b0f0736038ef8ff4996b92c2732),(4,0x947937927907,0xc25de4375b15d087079a2180cbd7ecdb6c0009a2fa78c1b082711f2981c6b001463bd30c039dd84046d80599980014a073a),(4,0x387287087977,0x30b03801fae860b1819b238000a8bf626d80907d3ea20086d6000bcbc6a6db646db6d54c01295fb866d807d7a71a),(4,0x987887787487,0x36d818171300188e84ca000146ff4c43600023f7d936c0e70160000773dae9000396be4cdb744410456f12)]),(3294848,[(4,0x984983982980,0x4013cbbed4806ab7126ccb125c46c6c31b4669806f93906a8597bcdc2218c841bc00018bf19b608c8fb7e4e),(4,0x947937927907,0x993b1dd20400207f62c21b55868334749b601e78ec20c000a41e5e49180fe17e43030eccd80010f51e6e),(4,0x387287087977,0x46c511bb61b6458fcc009677fc28000aa77b5715a3e40006befc9364900fa003c17c64c01814e0000b274d6),(4,0x987887787487,0xc39301ca4bdaadb6c8c06b33dfbc8034439064fabc8b000fef9938693600d038000b1f63da600010ff9a)]),(3065472,[(4,0x940930920900,0x3601c896000379742c05a3f001c6b3054c0053af76b2247b8005b679d307290f666d806d06978b6d80f60389886000dc07dc2),(4,0x380280080950,0x6d802e7f6fc4c2062d14d18000a08bcc35638002fc63c536dc2b00b4da77629b20d2b1ae5140003b6ff06),(4,0x980880580480,0x1b6000134ff210c854e6dfa90bc3803e7e7a3f1a30448e92fda9b186b22e12c0c003afbdbb23023a3db0a0df2),(4,0x942932922902,0x260030ff642368d9b64e29fb5360055afc074f900003adfb26d8000823e440081fd296cacb5d41fb43675ee5722),(4,0x382282082952,0x230055a9fd1b6071985741a461321b2e3d22573290b228980027e8f1118010db6f9a7200b5279800012070ada0ae48b9da),(4,0x982882582482,0x30709887e496e4736c37df312a00df32c8f7190e9e6db60001a87b1a8038b44eb7d405f5600529ce52360002e25fc6),(4,0x943933923903,0x11b6a640cd79e8d99b614fc27441b026b277f26123bdb66e9800d0a3ec9b06e458007a678d4100c2bdfe06),(4,0x383283083953,0x7317005b7d1f9b608db400112727c246dc08c132376db6c532ef6f7ac2ef8c00b686c52),(4,0x983883583483,0x100113b785b6a12360137c7f65b60020ac7f2200008f33f0e1f9d76000722f426c001eb9f630788ac002b1fe86),(4,0x944934924904,0x36e22baf3b703729afd801f8bf62605b978002f3f21a26f9cc003303cc25a00222f66811c7c005166e069b6db836d2da4d72192),(4,0x384284084954,0xd81958407b1b088827000153f301536d836c05abb0deb36d8002bedfa88c0018e7f96c12a7c00457f02c0c61ede2),(4,0x984884584484,0x1b603505de60683ce98680029003d08fbe8003d13c53604857e27b480e4480643f48c60f8906d92),(4,0x945935925905,0x1a37d8115e7ec5146fc4637fbd11d8e50395ba8377367571bec0880002a83c53051f5ce612b61b2),(4,0x385285085955,0xc0c7721ec413b8014473c607f9001d47b55867a7a1b0697689c003bf87810f3c0006ebfef9311f3380016dc5f6ba12de8f581c2),(4,0x985885585485,0xd80246bef520c24b1643c4600373b8cc780ec0037969e9b65b0f98f270bf81300c76fef9450000573f666117ef98a),(4,0x407307207007,0x218304c9e5f1cd1230063be8301b4f1230c00263f664dc624b1c6ac1802a8e0200e8b21e2),(4,0x27907707507,0x60db00e4c7ce6db4788d898ebd9f3709187509801e9bac0003c17a5ed21d0d125d46021eef018c0000409fce),(4,0x527427327227,0x197301137506c6c00515f098176b38000807e07426d930429d80067d7814cd36045ef78d82dd8ba18a),(4,0x237037927727,0x1a0002256f20d3ec0187f36cb6044e600173748183c803a5702618051ef646db06338f31c1b6d131238f412),(4,0x737537437337,0x2004c7ffe0a36d5283604fdfbc86c711aee64d2b6d7600e000f17b04943602967d4f330414d1b16),(4,0x347247047937,0x480130bdb71a0000139de2c8c0d1e0701ecc99311f62db6c04abc87e26db06478b3a9e21b02434d80002a8e8436d9a),(4,0x947747547447,0xd018a7e978000ccbf288006a3ed930286b74a6db566c008cf7d9350dcb282306c43c6),(4,0x457357257057,0x8c00c83d80860009d6bc105abda61b60004fdfc5f300fb7b8436ee117f00a1790e480001eefa2),(4,0x77957757557,0x19139b236d83ac0345bdbc310ef600344e8d5364a17d789210295acc000347f81c46c00c8a37abb6015dc8f86),(4,0x577477377277,0x60557e032c90fe22368e6d801202c00011a78a981b689a81fe3ce820a23c05b49c2980c89ee56db00004e2fa2),(4,0x287087977777,0x1b6c56a0066e6781f36031b087f55827ae0047fc00002b2fc4401ccafb21000bfaf0000400f8b0c11019b4cc088db56),(4,0x787587487387,0x18a2f002b1fc5b6d8a30c0d30354db0014287a260004883c9854bf62b66aee6081800028bfc6),(2,0x987887,0x2602e48aff582ef5c0010bbb53043787dc90236f80146860000455eefe)]),(3589760,[(4,0x940930920900,0x8c1dcc3ee960581fdc211c3c03f5fec8d804316f82236c0001843ee610acff0000a9bf4651304464b8000458ec188d8006edfe6),(4,0x380280080950,0x177060085b9eac054f7d0e91a698065ac000813a0d87f3de2461c6013070001a17ec66611c00e6469ecc64ad83002d61b9cd130643400020b3fe2),(4,0x980880580480,0x6171bc005d1c0000c4dfd186ccb77bc000230f432d0600364e5e2080f6000032e7cb186d99b34db23428611c2000001927aa),(4,0x942932922902,0x18ede685ccd0013e15fb4db626c6cba47b845036fca18002c3f7c15803c5d183301b2a3d82),(4,0x382282082952,0x186de28c7b68002bdb07e89b45bf3200000c5feea6dca2001e6ef0000103fb0608c02bb71ad060086e5f9501557f4a6),(4,0x982882582482,0x1b546258004bb3b08d805b9503ed32114fdb4330146e860005e174848d8072e13f8527f9b0618346c364e),(4,0x943933923903,0x660001273f0816f27b62cd802b07800018af90400c3ff000329ffa26c50364994ce1d8d360b6766efa68793fe0008527ba50d8000181fca),(4,0x383283083953,0x36c001c32f75b600f07be93603d476f27699a61800a98bcd000088b8536d936d402),(4,0x983883583483,0x4c028f600092fa31c02f0de6091b002d5fc1c6497e001349fd9260045c7f2b1800001b03e59b6daba040000f227b2),(4,0x944934924904,0x4ccda4f0003c5f21b0fee1e929b02a7299f536428b4230005cdbe24c3912c00347e61699636a0ddbc4c1bb81c0b01447b000037bf46),(4,0x384284084954,0x1b00aa3c003570f53ca1fb700039bee4db005323800039f78a241fb0003f4febc90600d8a2f031429fed1640001b17e0c1b526b95a1a),(4,0x984884584484,0x3604dc473e06c012cff728a0602507affb6db64c660079da60f6bfc0001937f360eaa7442402eb1b849b00049e782),(4,0x945935925905,0xd80eaf5c4b61e4e580045cb484a0000eb8fc230013c91e0a6db804d50ff23c3fbc6c9b0000216f476db6daa),(4,0x385285085955,0x230546f73b6ded03fc400e13c000193790469f81877cbe285b2f609fac3cacc00a343f769b0033640f83b0a415c002225e836),(4,0x985885585485,0x33582d1b345030004b3fc59852fcdaa867a349c000c51b99300a17a461400c3e73b9300b27db328300315e36),(4,0x407307207007,0x4db13612d5f6ed1a0000939f83600947a1824007eb9f8200274de4730212d1b776c01ce3dd2),(4,0x27907707507,0x460720d92d7dc0411d1800010b3e54db60e045ef6db6287e1809fb46cc455e00eafdcb0f87618003e57e2b011a2f2a),(4,0x527427327227,0x120ae8497191b00039bcfbb36d8000b403fd306c2d38fe8c536c0430c347b000243a7ba236490c004da7b2),(4,0x237037927727,0x985a13800a49d4506c1dd377983a21b60001b37b258d2bf3176d8146fcc29400869fdf2100004980f50b1f0145e50346),(4,0x737537437337,0x6c06f53c4b6d92dbe490028d0c00145740a401fd3000bf7a921830e52e00003ff7a33000135dfee),(4,0x347247047937,0x3072780258ec1db6c5797f80023fe74399401dcb86000135b894d8bf040c8820243cc003d4e0000593d8880149b7ead80419ee1e),(4,0x947747547447,0xd8382121ef1301be000acbff4d8004a6c000118ffa809b030031c3cd54c96d4633e000f0da8422003e237c2db0f0b7d80003e1ef6),(4,0x457357257057,0x1b2bedee1399a0258e767412b5868c0308e64cc1e3fe3f64d1800487fca9b6c8d800d98f46),(4,0x77957757557,0x3697726c3e3701c1e1e94602890e886d8002969e29861bfa1b02fb6e00e033b94c34affa1c1b20672241a1a),(4,0x577477377277,0x98002567f1b6da3886c20bb39e8204fcff02711e6b580007667288c9e60baf320005e7efbb9805fbedca),(4,0x287087977777,0x136a58184b49d0db653600112dec6c018c9dfce3d670004f07e4a00234f6ce726e69b9e90056db87d2),(4,0x787587487387,0x401c2ded4d800b27e130382bc000b03d8b009d7d81629d13f533042dd0e0005bae8cec0cc7ef13184e65037ca60d180b762c0001bdeb012),(2,0x987887,0x8da0a16de8c6c01c7b1fc95830019efda346d8a)]),(3571720,[(1,0x987,0x5010fd840c8db74e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(3162120,[(1,0x987,0x6c02774bf630c0008a1782)]),(3293192,[(1,0x987,0xc0225171b61c4168dca)]),(3588104,[(4,0x985984981980,0x136d0db01068dcccc06903d830b27200012a7b24c02875edc08071838004db1d0cdb63606f6a752),(4,0x957947917907,0xc0444b8001c2ba22401bd87334c0301ea0096b6c0002f879b91800e92f818504330f543400caf4181a51a376),(4,0x487187087977,0x60d8092684fc5829c5b4629b61e17bc2379f30d6cb073a6180f407df330679c68818d07325804b5f7ce),(4,0x987887787587,0x348000792fdd203ae661ecd0001fdfa36001e17f6a8600518f6e4f240cbcc15cc06d9e000181fcac0800273cf86)]),(3576328,[(1,0x987,0x506c002913780813d81800322b99a)]),(3195400,[(1,0x987,0x1b6db136dda)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(3326472,[(4,0x985984981980,0x1b6051798003095a0b6c463c374336376774436d602452f43c26a68fc287e013064364d6b1000016afaa),(4,0x957947917907,0xda86430d914f7c0894dd86c0d75e76230c5604e9ba18a6c03276749b245c170a),(4,0x487187087977,0x8db15b6f1c46c1f4eafce400b0ce44c2088b29c26c0093cfb4dace6dcc364b9a2),(4,0x987887787587,0x42c1aa84b98237f53a58c000c5ffc140b363906e1a180a436c110c677e643736dda)]),(2885128,[(1,0x987,0x13058fe000de3c16d16fad1d2)]),(2921992,[(1,0x987,0x13009e17fe06cc04210b0003eb71a)]),(2987528,[(1,0x987,0x8049caf6cdea81cc0051be6e)]),(3053064,[(4,0x985983981980,0x50005b1b7f8664e022ff0000b4fcda188cc015c6eb086cdad597bd2360044f9e2534790cd10003b9f53600e0d742),(4,0x957937917907,0x2300c5bc46c045deda26c03065f47ae01ff9da1a6da136db60c1d2f39b6dea),(4,0x387187087977,0xc150ee05b6693d7a23336b9c01ae1f62d07237f1b301c5770880162bdb348209db0007fbb9d66192),(4,0x987887787587,0x23001287c90900000a17dc350c606c39f2d41b608ffdd0d20d804d183c9cd800060de86d8001d8df16)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(3577352,[(4,0x985983981980,0x36005c9cf320068acbd132839361bbdb3e94806c0f62b607aac38536cb4ab89cea86c291f41f1a),(4,0x957937917907,0x221cc3dd45f3000529e2cc33478029e9a010195233f49b03740f980483de8004b060002def12180016af436c0655987a),(4,0x387187087977,0x137bcdba4c046a377da6db5585956c0000249f34db4a6adcc1300428f733c3929f00078f73980080fdba),(4,0x987887787587,0x4d1d846c3c39b8d301953e06a0c0059fe0cdc125b5c00050fe4360bc27000680e44dbe20c1d2)]),(2930184,[(1,0x987,0x1ce6d76000d77a0200055f79a)]),(2995720,[(1,0x987,0x49b1b60e)]),(3061256,[(4,0x985983981980,0x1b6dd9065bfd980087c5d28745c48500ccb1f6a936a10dabe4a8700e04c000ae7d10a3fd19be),(4,0x957937917907,0x1826621807749b0000fef1228203773bb08f6d8154e389382bfbed0840f7d000b22dbcd11b1e22370a222bdb6175d90f476),(4,0x387187087977,0xdb700c83dba4c098c9b029861bd293811206deb99f0a19b819b6000addfe4d9a),(4,0x987887787587,0x46c4c01f872b20222f38cdb05d7dbd0ca0046403cd95cdec006863ecc8c3b94bb8c00e5bef6)]),(3585544,[(4,0x985983981980,0x100950f61120c082f8cc2d236dd60b74f4f7c88c0009dcfc3a0db06090f85360545e0023cfa2146c7366798a),(4,0x957937917907,0x34438fbf30c0084efe66d8a1d32c603236e9364fc98dca46c031072a982232f9cd836b9f47a),(4,0x387187087977,0xa003e8e9afae4d8001cafd5a1a306f953c8983b1be0007a7d80086dfadb645a7e8c0009317ca),(4,0x987887787587,0x82376db60c964e03c03d07250016ffb6acd802a1661cccc57be0460db6e6028bd800142f6a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List ExplicitEntry := [(2901512,[(4,0x984983981980,0x36e16c0037f7b148b6e43536d8388b7d49b6fd6500000469e2f9c262b7b9e916de00051d792),(4,0x947937917907,0x3a3e8c98226cf61a88192ae8e014a7033043cf800aefbc904d970016a3bd9b6001327fe901e80048e5f2e),(4,0x387187087977,0x6d800232fb9b0f2d7790e487f8103bd40c4013ed87c26a051afdf6004003447dcb10d8168f80fb236d92),(4,0x987887787487,0x1b6002849e66ab54c029a178d180102bedb2d918330db68720356398001c7f126c0150bdc1c813b90ec6)]),(3196424,[(4,0x984983981980,0x30179fb1541b2ae89800fb2dde88100479f1c259abb12904227719816bb99b361f21f77bb01430ee6),(4,0x947937917907,0x6df1b08018ab072a6db6dc4095b7218a6411f4cc002c566149b6490020087b18336b0013af1a),(4,0x387187087977,0x6c113ebad60149f3765082c020f5682b0377f811c000482fed2a55b00002bb7ca63df8e00004fdf4306c5e),(4,0x987887787487,0x186db95dcf394c179ba831674157f2600184b73986d8a0de7e35380fa28f2adb0005cdf36462453b660d440a409f78e)]),(3261960,[(4,0x984983981980,0x6c6f6c446000869fe9943000085df210d8001137dbe69b07b9bf40c4db94503cc004e4bf6646003a1fba),(4,0x947937917907,0x6c04b45fcce2e68da30499180963da1312687edaeba16f06605f3a44300388719d05460300183a75a),(4,0x387187087977,0xd8067f27ec018028c73aa00043ff4a2f7000b5af94468058ff9c8293766c1b47f6dcc0e70f000583f92),(4,0x987887787487,0x18064abc83c24900b2730a73584a9b6e10f03e6e0281800beaf3587e9600653b0d89b089edc001147c822)]),(3032584,[(4,0x984983981980,0x23051c672ac3618c47f4364645c80000c91f0a60b1f92d01860316400aff782a1b25c51f21b009c3d92),(4,0x947937917907,0x8e9a009b9fad6c1110b8000cb5c6cdb6cd30182177ec9301895bda10db348c00106fcb30227e002d5c0002aeee6),(4,0x387187087977,0x36db668db6ee21b6e6d8056c73f14c20dfc002e8e823079fcdb6667028e5beba046de2),(4,0x987887787487,0x260e14cba180e9efc80bc436c001ba4f44a97e40cd230004e1ee3800c42dc49b6c0138c7f8b00dc1f4a)]),(3327496,[(4,0x940930910900,0x86001a22fc16b74009177ff261181b327cc00c3f7799b519e443d1b1b60870ff669b64450bb6191b0025dfbc6),(4,0x380180080950,0x86009809e4a0254d60003dde94c6871a4e00c91be6673b33c7000120fbd360016bbe0d808cf700029d742040c01e42f74374ad18a),(4,0x980880580480,0x6c008d2f836cd8804ffed4713d0c0003e57c24c3fe57941030010b9f066db33667b701a5a),(4,0x941931911901,0x60c41a3e36f5a86d89436dd58105bf219982d7bfd9b984693bdb13600110fd2),(4,0x381181081951,0xdb65196b789b03a8c0084fad9b602b886ea0a2f403ccfc7ee9b6e94d5cd8a4003f5f64900293adfaa),(4,0x981881581481,0x80016d9f320db3afb3709d98042cc00107f30879800389f83236c3737574410e627fdd3c0e63e4760024fb90511ec0075d1f6e),(4,0x943933913903,0x90666c14ee30c04f87c6886d8049f7d1c303024b73b8930d3b0061fc2d0609edeec0be6069ed1cad336),(4,0x383183083953,0x1cc3bd57f8590d1d901ee44989b8cf3db61909a1f0009abe9400487e0005aba7a6c0124fb136404d3439d2),(4,0x983883583483,0x360b69fc04022af6db979b687e874f813635cd8000596f36340dbc51b609355801a2defde),(4,0x944934914904,0x6a4072b07a56002bb70398049dd0046071af000a4ff942005fbecdb0218580027af2b200fd15faac3001305f86),(4,0x384184084954,0x480005087f03200005cffca00848e06d7ff853836dcc08134729b00a78fb836daa),(4,0x984884584484,0x2033cd94005add09b00e6553c8cedf5800fd9d891b600102ffb581c80d113b427fb008233f3b46dd2),(4,0x945935915905,0x46c00131ff93030c9c001aabd0cdb12e70e646db0002ad7f1b601f40d188cd92f1f026d9af7bc00109e8810d8eda72f1a),(4,0x385185085955,0x4db1f47c709834a399246c003353ddbdb00247decd36cd36000f3fc5200051af9a58ab90da2),(4,0x985885585485,0x33b1468816e4bef467370bdcab000435f445b6dd63347cc5a5646c1ed32),(4,0x407307107007,0x6462b01241d0a982388506c9b02241c00099bb16801682cd807200fb47a5b471988adc8e),(4,0x17907707507,0x11b6275c86de2460088dfedae049bc39db10db451147801f6de42d340029fdfc99800ee9f4a),(4,0x517417317117,0x409d36001ebb984286fd100a0ffb430282b7000515a23843034057a136d8028017c966c48e6de2823a),(4,0x137037917717,0x1000709e0605fd0f629b6c92095fbbbdbb300df7610a1b248db7c50c03cee3fd2),(4,0x737537437337,0x62d3f5fdb9b0333399a6db1b6f536c73733e2460c00070ef24c224d1898148dc2e),(4,0x347147047937,0x36c802cfd1d6db0017e9be1cd800c95ee07b2e02056c626db625e1de6dbc79410a8c0341e16),(4,0x947747547447,0x36dcac25370002936fd4c960f004023b9783a187a726d80e3f3f3b6175bc00481ce530c2fea3f746d81633b72a),(4,0x457357157057,0xa06dba6ded41908c0b913701b00c2b3edd480a89600672d1d2008d460004cdb1cd117b700194e00012f700611cdaa),(4,0x77957757557,0x506dd1a6484537610391000e681e2e62030e60a1f391b8386841d41823fc8000078dfae),(4,0x577477377177,0x401ae7799968c138e0f0390005adf06db709a000761ee4d80f42b1f04900a318711001916be8e),(4,0x187087977777,0x3807cdef60463e8374db08fa203e450daa201814f6860124bd9336405475ce43480338a17f2),(4,0x787587487387,0x6dba432a755d09b000320f536030cd1d69430047ad25c606a3c3ce136c3073dc441ceed8f6),(2,0x987887,0x186e8d800c941fa79b6dd0a13e06ac4fb56)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
abbrev c10g10 : List ExplicitEntry := [(3575880,[(1,0x987,0x286c4d8049247ca)]),(3194952,[(1,0x987,0x40f689ee8d06d82)]),(3326024,[(4,0x985984981980,0x2376601e77800fe33f1869dccd4303aad4091101a8808e69940c936a983adeb02a),(4,0x957947917907,0x8db31ceb013f6b0024db53045dfe948801231840c2a00028c1fd538ea006bb16d80131fda3e),(4,0x487187087977,0x100093ba0d00ab93d829438300224f6ae6068339065b21b139b04d8000de3f4d87c9dd1c2),(4,0x987887787587,0x300bcfa25cd5a9021e8df620db711cf35a82b10db604045cd9e6d828e45f480141024bc5fa52)]),(3572296,[(1,0x987,0xd806265b026dca)]),(3162696,[(1,0x987,0x4d204402ee6b436)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g10ok : ∀ e ∈ c10g10, c10valid e = true := c10good c10g10
abbrev c10g11 : List ExplicitEntry := [(3293768,[(1,0x987,0x36d4747a680d910192)]),(3588680,[(4,0x985984981980,0xd089dc8315b685a21b2b93d86adbe6603a37424436f54c1b9f168a4d92),(4,0x957947917907,0x8c91d180f80d1b29808f7f6819a41d26c226f323140088624fbea0c6c0853f46a),(4,0x487187087977,0x4d76926d960166466b00409a0b1277304a2b3b0162abf0083b9a6a610e4e00208688da07c601a862),(4,0x987887787587,0x141a0402014d901810360c2cff616b333d087304d8ed09366b927477fb02d97b86)]),(2917960,[(1,0x987,0x3a06ff674366985b940e806)]),(2983496,[(1,0x987,0x237a6d472)]),(3049032,[(4,0x985983981980,0xc80005f3f221854fed01c281b036dfa4d769ca6db00c0f61bac8180065df6aa65c95ad20a6),(4,0x957937917907,0x4800642b506500285d40d36d80030bf924003c97bc6600757a8626dda237230c01157903a),(4,0x387187087977,0xc00266f6ea209d7568088c4e79d214db6e71e2afba0d36d58410ec1b2),(4,0x987887787587,0x4401c00d03c87186d5b00191e98a6c86adb8324c201eff1a83436e11000145fd0c0030be866)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g11ok : ∀ e ∈ c10g11, c10valid e = true := c10good c10g11
abbrev c10g12 : List ExplicitEntry := [(3573320,[(4,0x985983981980,0x24199b6ef36dd060db952000806e8e808e0ea806c407f201735f386),(4,0x957937917907,0x6d83d9dedd9b6d5c4fae41c20427e00222f44db15939269347e6c62bdf20ae),(4,0x387187087977,0x11216906daba600da7d8a581ab302f9de8344eeea128cc9b004327380c182),(4,0x987887787587,0x8c15448e9c6d4a13ec2a500949edbac36d925ffe10436a0930362f210d0042dc862)]),(2889288,[(1,0x987,0x36daa21b66)]),(2897480,[(1,0x987,0x1b6d9b9c4ba62)]),(3163720,[(4,0x984983981980,0xb15809ab4866cd8860197ce8ceda045aa3a0d21014b218ac36007a3fed34e520c0050bed5e),(4,0x947937917907,0x31d70d1014479e0207f081d36c021060009ff4536c8034b00d054d80102a78b69873736d59b2d917940d89b18f11cec15e),(4,0x387187087977,0x35ddc1d9b01444fb8126dba5b0083fcf766da297c734f68005c87e8980021469ab6d82),(4,0x987887787487,0x2476400317d10c0e6fd9a6db0460440579804db7be48c0d253b0f540951f0022fed01a6008cba02)]),(2934344,[(4,0x984983981980,0x9ab611d09f4012f7412501b17e0024eca08361cc13b1ce237850003d2decf9b6f5b097bc018d9e83a),(4,0x947937917907,0x2ebb46201ca5b1291b6ddb6daa418c9becdae13426500079ded4d82c506c2a),(4,0x387187087977,0x136ee240a661607e8b798039f9d40136f1461979903a0be4837669a2),(4,0x987887787487,0x8c88db04c480cb6d800469ec9b009b6fa7aa21b0048ed42dcc0ec3dba680582bd0ae)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g12ok : ∀ e ∈ c10g12, c10valid e = true := c10good c10g12
abbrev c10g13 : List ExplicitEntry := [(2999880,[(4,0x984983981980,0xd800834fb6a09054db6ccd955867a252001aefb832472c01cdfd8e71096b6dca),(4,0x947937917907,0x236a14d45a4419fac350848012774026c00425e6d915a6c884f1a62),(4,0x387187087977,0xc31a595d04db6d82283036cd11b60b021a6c22b06edd400e66fba6),(4,0x987887787487,0x619eab5033600a43be69803dde8f0a004db384e473630480aea0499727762940586fa1a)]),(3294792,[(4,0x984983981980,0x1b005917ef558021d7eda230d818f06b000db3494c0641c8036c20a526c0b441341ea),(4,0x947937917907,0x6405ae0045ef4111b348d4118056cd8266c8699d09736a00cd824a1b40a6d801746106a),(4,0x387187087977,0x2051cf0f6646e40446802102d30c10324c001b0fc19036dda643b01e86cdca),(4,0x987887787487,0x360224a1ea381883b4ec0d81009b6c9a1731ba30d0903d8fa35300994e8e918040eef8a)]),(3065416,[(4,0x940930910900,0xc02fabb0b3668216b940c92101fb647456db9730aebd191b6c5982011800509a28c0c12),(4,0x380180080950,0x6db88020a1a0210d8a60c2728fb87283a03e0cf619605a93dbf43000917db4569e680dea),(4,0x980880580480,0xfbdf6df944a108068a7fb1a615fcf649b6d16dbb512c2fb4298bf003d1fa62),(4,0x941931911901,0x2d71a1ec10300026ddee96c0549d414369d18a21091d0159b6daad834a84d31e),(4,0x381181081951,0x86d4c0c1dbb0cda6c52305bcdea16cdb236db54db908222),(4,0x981881581481,0x40f47cb0049034db02593d0291d05a50abafad434db05b07fd30008f5ac086c00ef87ea),(4,0x943933913903,0x36d827227d01c802c2af7ad3040c4690356000089fd0db6267c7db1090006fbea6db66),(4,0x383183083953,0xd9917180028aec254db76e60227f380683aa02b36c000b33ed1619a0b360fe60f788b008ce),(4,0x983883583483,0x800d79ec9262980601e8a9b78b6d9a61a45f0014ee7888007ecbd1d36014e7a19b6d8a),(4,0x944934914904,0x206dbc7e6684364635646a0488d92db00c5af46665003165f8fdca),(4,0x384184084954,0xc2f3fdba2011f5a52266f820848e10608fbb0054a72069180082cbfcdb00027ff0650f09b46),(4,0x984884584484,0x300dc7a59820e73601b17479b768d55c04146c11b6e13058a9a120c2997db2),(4,0x945935915905,0x1100389e8da39a18fdf80090590d0d03d51054032268291df20009f5a11cab04ec2056),(4,0x385185085955,0x30885c20658368930113fbc236cdf4db7368724f08c302ed00a),(4,0x985885585485,0x2690c6a0dc30485869ae00f29a0a61800e8bd4c30052c9f0ccf10b001d869210d8a),(4,0x407307107007,0x6d863706f4507cf80607d0d126cc4000813f1403431c9018c2a530028ad21360036df8186cded92),(4,0x17907707507,0x10c0044df64c6190dd36f09b573041e4a152646d82),(4,0x517417317117,0x1879bf4648df26c06d3ee5d0690042e6e0103ea0f50e6fd800713fe99079f08350d36db2),(4,0x137037917717,0xa192096fc051ec00173e8a8e35cdd21f3f803593414db6c0c106f7b34c1071817f3580042fe411e),(4,0x737537437337,0xc1f24bf6e8ca18e5001633a4a706d14d8c2929a821814468ed014275005807797001c4fa6a),(4,0x347147047937,0x6c0b45f2820c276720d99b063b3e8020010a2783d140001b8fdda6a291088026c040c7476),(4,0x947747547447,0x20094068c9a1be6ab0d91c00b9750136dab31af860058b39050203009b0520cfa134d2741a),(4,0x457357157057,0x21b710006ebbcd8c424600968fe6f9900c3baf083dcbd358013c7a0cc58af001117462),(4,0x77957757557,0x802843e50615e7a1b4445ded91362cc06f7e0009abe4d806a91f0490df800f9ba1546c04283dea),(4,0x577477377177,0xdb7a417dfbd8726cd6d9311918427a83210fc468601ae7472),(4,0x187087977777,0x6db6823608be180a37411865403ed3560c7b9bc30a805d0d188e0493a83180acff402),(4,0x787587487387,0x3adf430290a73590c536cd60db34506476affa2cd214e40c38fa2848fb21ba),(2,0x987887,0x1b1df4274336e13a09b67dd822c074fc80a)]),(3589704,[(4,0x940930910900,0x1b600187dfa581d87b6c84fec0320d88205b4ff344306d8c31f7a02d00e91d41e0801d39a81a),(4,0x380180080950,0x4033aec2b36c5a6c79bca015140244536c009a0bf126002a6becb68cc0bc842),(4,0x980880580480,0xa1b6470f12c0209f206980530c00103e8863aece864db311a2200827ef0d000150ef26),(4,0x941931911901,0x1010a3a04d800dbf5084c2d1e8db345cdc2054c42bf420c7b582136da994bff902be),(4,0x381181081951,0x98adb0bfe074b78436c6db7484b8c0332e8b2300fcbe824c0aedd830c180360bd9a),(4,0x981881581481,0xc1981e000407e0900326e8a66c028a8bf5301851d158808101a2a000391dfa2396),(4,0x943933913903,0x64baed20d606986e1615af3a3a6c9210c0113fb04c287fb7e6d80253e5042),(4,0x383183083953,0xc03e8e006bbb02f6021e3d8283bf9d09d8027197b36d800497feba09185ec130971c8366fd180d967422),(4,0x983883583483,0x46b8116d844322d4111007019a8188c005fffcb36deb6c101a18003a6deeda419be),(4,0x944934914904,0x26c05de7b4430492d4210f9f474ac0d948715d1cac1b62b10380c346969436c4c002dffe6),(4,0x384184084954,0xc029efbc48663928301b83f601194050db9c0166688a86c59b60a4cd1aa87f40029abe0e),(4,0x984884584484,0x30442008bdee10bb9a36640126d74139827efa087cfcc9cdb011fe503002d47422),(4,0x945935915905,0xffda800675d8536db24d80e33ba1221307244802d80e4cc00145680c40865059867808339f2),(4,0x385185085955,0x2c180d7dca0d20053ad405e62c0f0081cd2db6d826db648821e24c20e4a26fa0f5a886),(4,0x985885585485,0x6159ae8022eec2130175937a0400064af27186c022d7fd0d805d55a82a6db376dc2),(4,0x407307107007,0x410e17eec99ffc3ac1294018bf40586dbbf9b6110c55d15605300762d9062b5e6c6dbc6),(4,0x17907707507,0x81b6c9b6c212e5682b6001923cc43404c518d04d820944209484e4311000a175056),(4,0x517417317117,0x203167a388f9c00227f25b6c0033af9be40615e2684f36f5b6002d5ff22098ff9bb6dd05a),(4,0x137037917717,0x4d98860d9b035dec1a8fdef61eb99250f000f3b0c04236c9640da186012bfa0e1fe),(4,0x737537437337,0x13162ff7a09b0008abc910bf46e1f4242dd3b0214049b6e089b700ae37422),(4,0x347147047937,0x4db166014eaf6ac9ba300bfcfa0550db6001fdf37b6a1140c3fc005d5fab680441dfd02e),(4,0x947747547447,0x2fa780207b4436010b3daa236818120b79b01db3f79a285c87aa6d911b96),(4,0x457357157057,0x6507ab6c19b00517b405b6dd241a78e00520b50031c3a3611c80ee7e8246db36),(4,0x77957757557,0x3bb73b710e930080b7411842b74b79b01184d411cdb37502d53081a2218002d5fd2),(4,0x577477377177,0x601faea0ac80023d7b9498253b363d601ead840882023088af800ea9f7487d6b018d9bd0000a13c9e),(4,0x187087977777,0x634566c52c1349a1a4607d47ba162ba00067bfc6818e5ce063141693b0c19a876),(4,0x787587487387,0x360b816d405a01e368cd36f8f176f0d81623636d8a6d8021cbf82803186107a),(2,0x987887,0x6141bef0c0e13d92604667d8360138d7b66)]),(3571848,[(4,0x985982981980,0x1e38e629b789d05f7cbd43021b68a6c0101fa842db00853ac04985c7d940a5818001907a2),(4,0x957927917907,0x306c39d8c5b668c19a0b30c1a8ee41d109803b9e41b649b6db904d4d29e),(4,0x287187087977,0x143047976902003227fe66182dd3837dd1ba2002c57b211b76cd976abe835b6d9a),(4,0x987887787587,0x5b198099e79818d867f68cd10c3e3d9bb0d10c01a4a7e3e202ddfa0980f6bef936cddcc1c90048daa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g13ok : ∀ e ∈ c10g13, c10valid e = true := c10good c10g13
abbrev c10g14 : List ExplicitEntry := [(3580040,[(4,0x985982981980,0xde02d8d5d149541803e9c8629b6c1d2297d16203e6c936001a0f843fb0ae5e889375826c0c0096ba12),(4,0x957927917907,0x3c5f0014eafd0c68d3300002c7fb483d2e6eedb0004e6fe514f6e01151d400b06c001e44f1662cb7e018629fd331ff6c336),(4,0x287187087977,0x820ce9033ed825ecc00490b9047100c3f80003f0f3240005f380009c3cdcd06d80014a7d2300008eff68d47c09abc0016ff20cb614ef175016),(4,0x987887787587,0x314126db26d8330500f000e3f6111868a600094fe8e504576db2)]),(3162248,[(4,0x984982981980,0x1b6db119223646d98e4081460a6fc00369f866c2683eca00124b46dda),(4,0x947927917907,0x6db036e11752c00fee8661b14a6ed7980ee4037234f36c80a03357b0836dea),(4,0x287187087977,0x4db958097cf7d34d9059206c9b000bcfe061b6d9a6d8a212da539c7c93ec87ce),(4,0x987887787487,0x26dc937ac8db6f13630311cd254c0009abc8dba66806b93e6a4677957f402)]),(3227784,[(4,0x984982981980,0x40edd8dcbef60919af8bf08316c05a5fb170868c862445a813594d1b72982282c00188358207aa58026cf5076),(4,0x947927917907,0x906c01276c19b6e9b06333da38d8bcd9246daa60d2e3d85222ee408d8118f7b16),(4,0x287187087977,0x6c005abf3230188f8003b0f8a60429d0db023fdca065318a4fa0bed9415cdb5584747462),(4,0x987887787487,0xc000b3ff2db00270fdb24b062b68129ed02b10032cd6826c065dd42988d8000469e2400a3aa7c2)]),(3293320,[(4,0x984982981980,0x8dca8b00a6c11fb800b11a6180add8e41d1e634808c0aaf0013fe9c91b015b6f60b287a),(4,0x947927917907,0xdb6df200089fd530463dec860080111b05d19414cd80247feeb6db000f48782),(4,0x287187087977,0x1010fdd8136d826a0ccfd5c7a813e6dc241544f8001a8e8a6603242fd8689302a83fa5860d92),(4,0x987887787487,0x87450c00ebefc4d819dbec5180075bc00093b6393233392e922d21a6061e88bb477004b27476)]),(3588232,[(4,0x940920910900,0x260f52af471001b577932341b7041c10259b6c10860004f7fcb21b14c2de57433327e574f6),(4,0x280180080950,0x236d42d5e001657b24db832124aeb601c9a1b1071ea70698f240066581f676da2),(4,0x980880580480,0x36d4c26b600fc34466db64b6dbb61337db70306dcb8e17e00a2fde886dba),(4,0x941921911901,0x141408d86fe3c001e8fa1a6c000758f8360134ced04b500e8f8012a68852039446db136c00d479076),(4,0x281181081951,0x3204c4cfcc0404df0e0003a5d350c18005a87dc46c00c4d3e093b361da7d9a03a6d0181e7f940c2195a32),(4,0x981881581481,0x6d80384e40cd800580fe291b00bc169e6d800402bf498059b6a049c0280a6c92edb26),(4,0x942922912902,0x6cb2577cccf35d8f84108200263f40ab047802a93d4154c0025ef784177cdda608efa7a9bf6),(4,0x282182082952,0x1b2815e3e7a2181247dcb1cf5c030ef081c801f37800210be55a17df801da6f48509e43769b000443fe4e1f396),(4,0x982882582482,0x4036c8e504a080034234c78a0de142239bc087f9c9861a7c001b4f44a991fe0fb1e600e0cca0a6),(4,0x944924914904,0x30c0533d18a0c007a07dea50d91b6db218000c1be1b6d830d67404653990c9b6d810fafb36),(4,0x284184084954,0x16b0f6db56c016d9da02421674007b479f87203eb5be8a7e60a9938010fda236013fe80918019f790651b6c1c426da32),(4,0x984884584484,0x3fe1e419919d9cfc0025d9a722300953c0007d3e46db566c1c60fa5bb01a74e86a8430bc00a9fa30f8746ce),(4,0x945925915905,0x3837626c22133d05202ce96a1822174006b70792980430b2839690d4d81cac0e6f4bfa7e),(4,0x285185085955,0x210d989cad3c221b000167fed81fe280021ff6d89a41d10dba5b004afe43d26001159ea665c014ffdc2),(4,0x985885585485,0x10d80015f7f43a7d003899d4194d81b6c00027ff14c103ec90202180016ffcb4dc0e6e5e8d36dca),(4,0x407207107007,0x1872ec20c431ecd4093208cf3b3018b6ea0a964e8dcbc437ce100800d8ad39f44a),(4,0x17907707507,0x30b64b9b1b622181ec4a20a680035e7bf6c975b992233400b6c31e0ba02675f6c20029a3c018d9a32),(4,0x517417217117,0x1b0d7e7d41db600713e8454303c6f00199f7d9004dd57e9e831b3dc131646c0c99b9f8586b4f024710fc2),(4,0x127027917717,0xb03882fd81a9d60003f0d0111b20a170110eb042a06941c004b7e846dda608abd91010ace866),(4,0x727527427227,0x1b3238e7a0a60e476001176c7b4d8001db7a9b00bbe3625a00ec0e1029814b4744046506d8ada8ce8e41e2),(4,0x247147047927,0x10cf2875841c4d8b2d6b980823865002efef744c007cf7faac1366d8c941dc10e),(4,0x947747547447,0x197fe7001e768692f7b6d5300419c000b7f28018206002fdfd62000326fa2300c587b0610c6f9ddd1186ec3d41b2),(4,0x457257157057,0x3051f0c87eb0221f789b02583d8b149ce00d2dd089816ebc8336d324b07b02162fd154284c0063dd00e),(4,0x77957757557,0x6c0542e000f53cc00edcc46282fd088a9ce10366a1b6ae685f4b3681995df70001337e530369e8644009c3db2),(4,0x577477277177,0x1801db7b0718639b146ae18039039e287c9a6dc183fd7f00020e7c9e411e6a61b60e),(4,0x187087977777,0x6df10a4e7e98448f800c76f317203f00dcd80022f7413985ccd050437ae8b4762300649e41281dab04026),(4,0x787587487287,0x6998d22c20266deb1345803e9d04db68a600533e40cc0177b5fe8bc390c5db000dd87aa),(2,0x987887,0x4746dc2236c1d00429d9412e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g14ok : ∀ e ∈ c10g14, c10valid e = true := c10good c10g14
abbrev c10g15 : List ExplicitEntry := [(3576456,[(4,0x985982981980,0x8db42717a80098aedfd4f02548da094183fd6ec5240f65bb106da22836611318282b9036),(4,0x957927917907,0x8dc1a0660c174217e828d2d80c8fa40b7711d4ce0008afd102136022e3b494c007b43feb241a6eacd184004a03df2),(4,0x287187087977,0x4d922fbbc019fed2d9b60024cefa100680350648048bd801b6010429fea4389e475015b04ce47452),(4,0x987887787587,0x2310f49e8d189cc023d68e918a86f9883e56c36dde48381287768af2c003657c001769d15141144c7747ac00b97dea)]),(3195528,[(4,0x984982981980,0x6ca1aa3455d321d3ac0bd3580141bd04e406467e0013f6fc2981d0609f45011c7fa0c4200124f479b00099bfba),(4,0x947927917907,0x18917ba8509400f623d8b460014afa199001db7d92a1b02331ed09821f8c862c8981b6df2),(4,0x287187087977,0xc36a2810f2dd18000aefa053114aec49b6dfa6c76e2fdf9e060482e6c991926553b3f9036),(4,0x987887787487,0x50099be00138682db37a349da094c5e0ee602d1dd09a609b13d80536680baa721a9b0eb8d7b0a6c006a67cde)]),(2802312,[(4,0x940920910900,0xdb6db0000da7d1cc020575831972746e46d45c745d16cc50f1c002b8b4a150014db0044123eca6dea),(4,0x280180080950,0x1b60ec190f604db04810e3c00c289f260d49790f70800ec3dc3450649b00045e3e66cbd693c0003cc792),(4,0x980880580480,0xd80e5b34839203fb6e41111b47b6d126254650b609a869d0c5e8c73608ab3b0d5d819cf800829c84a),(4,0x941921911901,0xc514af000acf7f4db60000b7ff130268e84db68a401bcfc00103fb0365f91d8001b9bb08498003d25f476daa),(4,0x281181081951,0x4c00044df136f53013ffb15d020fdfe60548c0377de8036c0029b2793309d8eaec8005d5c83a),(4,0x981881581481,0x10c007d38000a07a0d436df26c09ff9b9280ef19b240b504ebc0001a0fb221bc7c22801ae7dfa0010c000d9b7b2),(4,0x942922912902,0x36000757fe6d91b57237d60128e6c59b628dff81ad39a88d346000cd8fb4341d0841182),(4,0x282182082952,0xc5d3a24db669828878045ffbc0400d51f3e0d36c0015dfc2db06d0bcfa2541516bdb5202f67daa),(4,0x982882582482,0x361de5c303cdb0000a2bc59b00184bdb0985c006137fe99000f6bc56b054c27ab6158f12e836),(4,0x944924914904,0x6d808f2bf6ab600c5e3be518002d65e6204d0004c1e8984b60d20666dc2407cc0037e6f532802),(4,0x284184084954,0x36d9980b2ce909806307b548db04db00006f1ec4002d1f834c044cdd202b1fa19a),(4,0x984884584484,0xdb766c095cfb64c04b1edc9003903e4391c9e06b9c8390142ef60cdb038452748288c0493edaa),(4,0x945925915905,0x40004177fee3b45c0100ae8cd236e1da18c8e7364c3010f1e0001e9bcdec164db0002dfd4012e8d1b0022d3da2a0c005c6fd6),(4,0x285185085955,0x4e2f000f647b7748006e4c0014c7a1523002562f924187ead3800076ad23a801fe42c0cb6fd088bcc62c48978011df4e6),(4,0x985885585485,0x36005efbd17019dd2c2014db6c0db6091933a4c0011c3a084e4e800203fed18639e2afb06663c0595a6a),(4,0x407207107007,0x308de4c000905841ca18024f7c85a6ce4a4e001800e860e40d1aba31d07d812b360008f2af8a6c001b93d50565ec000fd7d06be),(4,0x17907707507,0x36d8005dcfc4d8045f7ec1a600e9cfd8b613253611c44590daa0c7eb0017d5a8434db520cae380012007aa),(4,0x517417217117,0xc0b82dd12a193d1bd1ca906db5712d1efd84003ae1a1984da24c388426826c0092bfca),(4,0x127027917717,0x185d63000b9f63da0b9b0023978f1656ee43034ad7a311b8650040c8d91b506c2b91800419fc457c600d58ba2a),(4,0x727527427227,0x36c7e3be001293b0336db0530005dcfb4c64fd5d0a98600cb3edb83fba3453604f03f431b0176687ba),(4,0x247147047927,0x460c36bfec162f75cda26c1b5c4b45760b2799a9c197bdcc546004297f261cbbe001d2f44240008e579a),(4,0x947747547447,0x6d85f38eda0e36c2949f4e4d960ddca024db6c5fbf4e690887d74305b4d93c460004c7f410d96343fed002),(4,0x457257157057,0x180fee4365206dfa63990ca0d5305b260742a10db6c88c0042ef768600b8b6c000389d2c8d85ffc0033de504a),(4,0x77957757557,0xa135c16000226e88b687a31fc0002abd8e4db230d6bc00ae7ced374186dc11131fd06a4074f7c000b5b638c3004eeff82),(4,0x577477277177,0x236ce181b8640129e5ee043016c0747a63d660dd6c79a0e62901e8082b3d438809e8180006cda02),(4,0x187087977777,0xe6f9d26dda2140985980d40c804b7bc0002bb7fb236da26994578001a35a6a6da6ea07957cdba),(4,0x787587487287,0x8c9045e3340936033c600156b4266c00e9fdd2c04b668fc73709dfa574318b889c0023769285037e230c066da82a),(2,0x987887,0x119a30600181fb24c36c0de38008137da)]),(3326600,[(4,0x940920910900,0x1b6db230c05387ff762205e6dc34336c0001177f391ca30039c732186dc250f4da38271d02e),(4,0x280180080950,0x100170a61008600003abf0646c0fec16c2025180902f60c13109ef5081361d114c00704fa76c08314e1012),(4,0x980880580480,0x6c2b545692cd801c13fcd36d400419ff90230378ba0110004fef6c8103600296ff93602ebd57cb6476e),(4,0x941921911901,0xc1ea7470a6d5360248f20f5200434f7ee6c4d25f00032a3495b6c02e0a9f34404c2180037dd8f200a2f742a),(4,0x281181081951,0xca04ca0e0e7c009216c236d800ec4f62307002d1114043fcc421815b0bf400930003aaf5309a1c01115e87a),(4,0x981881581481,0x3608395001369d16980227ea12b182b60058ce84c2d47431360960e3fe9086262eb0bdca),(4,0x942922912902,0x10902a4d925abcc04460c014db766009ff47e9849bbdb776d82),(4,0x282182082952,0x8dab47490dab5064d7c00409a853db60006287c94c009d9a838c1b6f19d0c37c396c09b0092efb76),(4,0x982882582482,0x6d983197a1060051d7ca035401f70c000f1b9a24003ae6909b02beafba1ed76193319a57b646128cd0000133fda),(4,0x944924914904,0x6de398628782300a876c02db6646006f8ff846db6e9b6c093e5790076dba),(4,0x284184084954,0x6db56db0358f1fb04481f4a300031b3614802952e8253663fa800e3fd93360002aa7991a2),(4,0x984884584484,0x309ab321f1a1763f300016af424a32f21f12000268bd8a4c00612bcd90a940721b84c892f8006d5f436ca08f58000ae5a52),(4,0x945925915905,0x406a3e003b0f99b6c5940001ba7dd980212d31a609052e60f0080010c9b404e40157b68240b18dd19a),(4,0x285185085955,0x800e5dee4d9cbbee43c4800091df46d814f93f44f003fcd8000813c0db689834e9d823602995f7d2),(4,0x985885585485,0xc002edf76428334dbe768001c85fb74d806ef91fa36171cc00857d292007e14feab6db2),(4,0x407207107007,0x3604acfb80860001d57f3b41b6f852378023a7403260160a1f526d593434dd2),(4,0x17907707507,0xdb3afa568e236ec813c3edbac4a8bd18246002ccd28bf7600c3f4628c1b626dbf7e),(4,0x517417217117,0x1b6000149fc2860c99da03c8db266818000315fa4db00020e7dd483adc5d06cc17c9800953a10476e),(4,0x127027917717,0x6c00284fe48c1350d98779a335411aa64ee60d41216e0044fe42c80e3fdca),(4,0x727527427227,0x26d80085bc0001a8fabe0043e3631c1596c0908a6007eb466c63da0004a3f2b6dd39b001ecf0000887f4c300011a7da),(4,0x247147047927,0x1400949840268360008ffe12360039697ca6bcc046dc0017cf610cba380dd3f20606db5461b06105eba336c004a3fd2),(4,0x947747547447,0xe80104181fa5800a57a3a6db26c8bf8600133790466da2d812d17c2084c1f07d84258930091f1a62),(4,0x457257157057,0xd9115a45ce600236050e69a0260818e000f87610d8001fdfa4419d1f002526b031b00326f6d9891d808375068a002295fb6),(4,0x77957757557,0x10db66c08137b25300369fdcd800a61ec13500cd848d251001733a81b400aaff6291be6),(4,0x577477277177,0x1b10a8bc20e48425e974d40d36c00bcff8429301337cde26d803b377e98b52b681aa6d03d88334636de2),(4,0x187087977777,0x136cd6027d7c0002c6fba4d49bb16fe5036420314fbed19b6d932001842f36),(4,0x787587487287,0x2300a161bec6c88e9fd013010acf5e2c80df6b00130ac20366c02a94af92db74db000b67cc51db2001b2227fa),(2,0x987887,0xea3c012c37a895aca0e6860738008875054db0008ade0e)]),(3572872,[(4,0x985982981980,0x10c100b401c73d0d1e66582d19006d5e4091b4702b9600131ec489cfc049e72149b00216f68605737374e),(4,0x957927917907,0x36dd885149817bfa360a32c1cf26de14080b614530c0f69b6e332700b9746d9e),(4,0x287187087977,0x619cc643b6822c7e400004b7fa34cce462f485825ae002edca0b44015df8000531f036daa100097cbdf360133c3a12),(4,0x987887787587,0xc800ba37236ae68f4ba83136db64cdbc0ed5c001a77ea6db609ca)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g15ok : ∀ e ∈ c10g15, c10valid e = true := c10good c10g15
abbrev c10g16 : List ExplicitEntry := [(3581064,[(4,0x985982981980,0x800876bc5332e629b6f96db014d8cd2d2c0039c6000e13d81b6dea6db6e122f8059b7442),(4,0x957927917907,0x6db0036cbdba4c37b00051f5fc9b006c391f04602e0874526d83e512650036a403660254e62b0dd2),(4,0x287187087977,0xa539d843004c57f4d30973bf76a07c0600518e41dcd802c2b000213b4076d8008f99fea604a8740135346c2cd374fa0d6),(4,0x987887787587,0x6d8d83bec209b6dfa155fbdb13862fe9030004cfd069187b397b1c2344db337018c9bc822)]),(3163272,[(4,0x984982981980,0x28bd041f525b362d34ed3c6c86a8280d8009c3b0f4d0661b0b506e88c005753f9fb6001997a2),(4,0x947927917907,0x4f91801276866db431cf77a0a4f080ab0780005bfa13303593e40d6428d04fd054d812efa2d5d7724015fa4a6c72),(4,0x287187087977,0x469f30003087e88a1b84c0671fb236009e49f658410c902143eb00bcf000427d04a86db624d80e89b6fd6),(4,0x987887787487,0x1b7421809e5740b940128d30008a574c6db0667d9a1a60e963a32321bed7790d56db27231357b1a52)]),(3228808,[(4,0x984982981980,0x9b6de3f11ff813a126f848dbc583367e82c4020af6a14e418832c750b46f16c236d9a),(4,0x947927917907,0x36c5a245d201077ce62d3c126bae6021759f0000ca7d9110118fb5cfd31fd37081a2350e005e83d82),(4,0x287187087977,0xd80067ff8a0010cbf34981ed39da85adb55233d153687c2aff4511ba6981b6ec36639f2),(4,0x987887787487,0x33a3808f7696ec0e5eb479a6d1993c00a7f7a15db6c1260005b3f24081926de183a03e1062)]),(3294344,[(4,0x984982981980,0x1b005967dd180227f78cc2211e886836f92ca5c00bb700011ff409b6c1d01034fdaa46c0002c57a2),(4,0x947927917907,0x4836d31d8e7335b0003a5f071181b0c00029d7b1b09860f6393600025fbedcc01558be91800826fe0a0f798016dfdaa),(4,0x287187087977,0x26000362f998441ee6d988270874930812b4bf43b28830a4ed80088eba0336c8d9a8c7998396),(4,0x987887787487,0x34ed90017d58a01a6c00d43be6e6c350b368cc9b60010b3e5edb64c0a7f7001083a390f769a3b6)]),(3589256,[(4,0x940920910900,0x461d400428cf2046db629b18e338009ba1a305cba00024b9f148c06407be2e860001c5fc91800036ff11000adaf86),(4,0x280180080950,0x436e0d9354eb0001bfb4564001fa3c5988fada3220008e9ee05f6740005bfe2cd80611ec4d8029b3f82),(4,0x980880580480,0x200adbec29b3816ee00041469e980cbbcf48c0d1aa1d87a104005f37d05260f43a7080d10c00ea1cfca),(4,0x941921911901,0x183936078078000cf7ee8eb7c800020e7ec90602d3f0000f3bc9200d9bf6db36c0046b97a204000052fee0db36),(4,0x281181081951,0x1b4630fe873465b0089f00084fa40b49b6fd6db771835a36246053374e4d80010a3e2203f0011139f46),(4,0x981881581481,0x1a2798dca0fd0c4a0a0b78e806d0c5d903e64db6f5360737800df7411a21a004e177c136029e8bf06d92),(4,0x942922912902,0x4c0c6ef0002c9e88304a56ea1a9bdb30733b455b011c3800288684982497b46c4430001565fc9b007d1f6ddb6009ecfba),(4,0x282182082952,0xd4032f39c0187ee60e4e65004d68ab6810eccb484a0d8b6ce65061b6ecd804b9bd9a27b300a1f8000dbf5006),(4,0x982882582482,0x430041a78000240fb0ea0c86ad3004e3d4081fed8001449bd5ac18088700103e90b0db12f743a82a52f90db3506dca),(4,0x944924914904,0x611cf9b005f0d25b6db82300019c7e19b614579c00036cd01463a72de804c86e8d1b6537ba4a),(4,0x284184084954,0x12001ffacf411b5536f9cd823bf4d1126dba600c7ad41911b371dd1fa11b015e7db66),(4,0x984884584484,0x4ca1cb60c937d0cca13073505026232280094c3f6936008189ee0bcfc004cfa3a),(4,0x945925915905,0x23602d5e41b96400250f80005b7f24c20f746bfb18581800bd17580d3600ad37d144047a1b425ba04131f9084306ee),(4,0x285185085955,0x860d870500faf745a4000203f6a4c000284f834c949df600b6db64d801b3f7b2867a1738003e29a4a),(4,0x985885585485,0xf939801188fb00046ef04506e02723901281f2000324f609b4196a4b90d0c0f9eb36c5423b6943000b0d2f26),(4,0x407207107007,0x98018bfe8446143527b009b336cf002770ea12c95b7c022affc5c8a3d1019e007a872c362c6004b436181aa18001b4f8a),(4,0x17907707507,0x6d807c07b7640c01c775004d800f6bd89809c7ee10f5e6008c3800083fa23079f80216d415e805857b71098a),(4,0x517417217117,0x26c01047dc260cc12402e4fdb16dc77991c00065ad11301013f6c6c05bfec9988729313c80021fbf4e),(4,0x127027917717,0x80f63b506c8d807d03900446c8d85e01d4350ac1c0018bffb9b6174619840294360a183a37c0028a0f9a),(4,0x727527427227,0x60fa4f76d0370c6a0ac46ca1b62a87317669ec0a8c02a8e40d0c000a93fbaf3d07721c2),(4,0x247147047927,0x20083e1dc01b00cbd184089b243001f7bec532024c23e8d6db14149b990e67dd05404a87a0a),(4,0x947747547447,0xc02615d12647ec20002a157f185103509660bff7000533d116023574c721fb460007f4ff36cba83df9ba),(4,0x457257157057,0x822600fe98a023a07b3bc006e7179a268721b60506dbf4906d0db6cd8e316106b60374f80010d0f16),(4,0x77957757557,0x14d939e1a03bd4fb16cd80b8f0b2c0336c05847f7f3c8104f07d9ac6cc61e0000defd1f36ddad801c32cf36),(4,0x577477277177,0x9b05801553dcb8804758f64230c9cebcc00cc355b0808e32b04e928f25a13cdc2),(4,0x187087977777,0xa003677a1db70553b2f20ac646b5800db7e987d2e007a6e8a0dbd80445c86b321717003431d04d8004b8f56),(4,0x787587487287,0x2600577ef0200004fde2c4a3e01b9b46c80ddc7d9398e7fba835100001b37cb4c0fff6b022344e4300231bfd2),(2,0x987887,0xc203f0015dbcd21803a31ed5cdb6025389fdd3001127c2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g16ok : ∀ e ∈ c10g16, c10valid e = true := c10good c10g16
abbrev c10g17 : List ExplicitEntry := [(2885256,[(4,0x983982981980,0x6db68c88ae013dfb024c8309c7e5042007a7d405960000493fe6500d60057aed01236009c0c000297d296d413e),(4,0x937927917907,0x1006597d891807bba3a543260871ec003833c926dd362900bff418000c9b4c48010b8fc183a5f66e),(4,0x287187087977,0x4c0d8461059b60032d979b239b1f60cf7469e3aa1f280984001a1680a012afccd08600399cbc5945f3002),(4,0x987887787387,0x9638001cc5f0530801591e7304bb1ad0c005cba69b00588ef7422b6437e6c8c120002777d5000b36f06)]),(2950792,[(4,0x983982981980,0x21674794240136d936001c4fca4d5c30329fb64607247906884005a0af45a4000dd178a),(4,0x937927917907,0x130aa4dcc1c9001c6bf66cc0934c6f81c7aead68edd364c1023dfcc1a2238581feca016),(4,0x287187087977,0x137610cc033603fef20a9b966dd9b00113f7c9321780754ee0818db40002e278a),(4,0x987887787387,0x1b03b0ee3c08d8051be000224fc7e30da886db164dd32c7d68c1080000963cd406fafcdea)]),(2922120,[(4,0x983982981980,0x460b37ec29b6d53a06f0c0293f90e6180002357c5c8008e0ed00331d6734a258d1a2),(4,0x937927917907,0x306c0b506a3d91c004707d130dc06c3c6800557e08c005103b02236018e7a19230003f1f2d00475df8a),(4,0x287187087977,0x20544bd9118058ddbf936cdaa14fa22d80098abd165764f30582c7da03530686ce),(4,0x987887787387,0x100c227540310dba6001d7da02db64e6da3925d7a404c9b276da2)]),(2987656,[(4,0x983982981980,0x43017ef6d040c00138b3e6c8856714d42163345f6c9236d99b04d299e9ae1203198a5fd5005fac0ca4ef743a),(4,0x937927917907,0x30861ec00089fa08a0c01cb5f72893b50002106c7bb00356c000595a03186036fdea18400b2fde0920bafa40d09100801c00b15a7a),(4,0x287187087977,0xe81b6421847ae8628a0003de77b9b040e4744a470009a7d41510019cb48086000167fb2),(4,0x987887787387,0x400c69fe56c41eb08d8866c007c47f4e03901ad1130ba0f6e8da80efb0000d0b4573032cf410267d1e2)]),(3053192,[(4,0x930920910900,0xd879145e8d3285b0dd3a37360093ef20a4c8a1c37f0824a00b15cc53d06b1b64bd026db96),(4,0x280180080950,0x307a3e00188e8228333dff3a6a60babc00529fe23eb9b6dd236dc1b00ac1f789b666d800e3f5076),(4,0x980880580380,0xe0c84a202f606e8c4db5ec5b8602a6c0040d3f9ce80344a39065b6c02a57414d804fdefc46227fe7a1a),(4,0x931921911901,0x1f7ba49bab6800078be29811d6e8236ed84cf90d89b600054cf4724168c014a4bf85856b7e000493a12),(4,0x281181081951,0x182047f1b4f36dba61628ec343026146c4b30dfbda06d421b001468f932800078979ad800ff7a2),(4,0x981881581381,0x15968c0c55a3495b602ee7d84a2001d003fc806014f6c9301258ea0e1280009ebe09870cb9c1b6ae),(4,0x932922912902,0x740f1a95fb609eaab50b621873a4c003637a31946e7003dabd029803f5d8f090321b26609154def93046798a),(4,0x282182082952,0x605cfa8310234b00374e82ca28064579b12ca839d864fe2848064146c7080006b4f8430004becf360130539076),(4,0x982882582382,0xdb600027ff0200d73dbf4460f430236dc3307980923d38c45db9000041efab30db8736efb7ce826),(4,0x933923913903,0x1015197d024404ce406828303c80024137fcd800b03db72820681426c2990314c5fa2e881498046c790a6),(4,0x283183083953,0x26006c97bc310e936d602b6c0f2c4d11304c66c31360839d894d800927dccc12),(4,0x983883583383,0x360b6fa136481b3a02544f646d81017b4149b7aa00c4b745a6db6d8a600b2b4c6),(4,0x935925915905,0x6c0028d5ea6a00002cb7cb82c56502336fd90015e3a0586d1d0910d8003f3df6ce80b55be92e),(4,0x285185085955,0x36f8c4db260012ef903471c398390c5379ba11923fe00302fb34d774b4db6da302f9e6d012),(4,0x985885585385,0x61ba68c1f8ae103b312d8c0090390706d872175f20090b0315436db24de339768dd2),(4,0x307207107007,0xc006bffb786dc0dd825a80a51a31ef6c00265bc10c0006b5efc40245d419e9891f5c001a17d858a000fc7b64e),(4,0x17907707507,0x306b4c00bfba618245c8769809f7a7f82a179017c3a8d3d36090068b60036de4315b00b9fdb076dba),(4,0x517317217117,0x1ad7805dbd0c0200277bfd9c9cb30065dd7e26c1cfbaeec09cb00a62084c00434ec09d9610f003085a52),(4,0x127027917717,0x137cb1cc0f608cc0aec5a4102b31b069089d285ece8dda4018e5d08b60032aca056),(4,0x727527327227,0x6db2602486f6c9818bfde1a4c1b434943e819b8d5d0f604cdbd5b6d8a),(4,0x237137037927,0x939e00287fc186015c817aa601c2e57b9b6c5900122fb54493edf2601e0bb04b03c8768ae),(4,0x937737537337,0x12822ea26c091ac3185857b0309e1c01345a81a2024fd07b05b68c436c481380142f45a),(4,0x357257157057,0x1b6dd108c39a3220003f1ec8db000cc9bfd40641f000a0ff99001bf9f2610db63811252d409e),(4,0x77957757557,0x286007673f7100042ded8251aa62cdb003b2bdc46002caf9a07f980ddf3da918a1e71d2de),(4,0x577377277177,0x500004887e880b7f9cf03fcab3c09c5d8336ca00a86cbfb40d08a001df9d0a8551cfcc1052),(4,0x187087977777,0xd803d3ec53124e80003e4f6ac8d80449a0a080009a5fc1223bbb62cc2e39800eb1a426d9287079ed6d032),(4,0x787587387287,0x8810873e84201262d43920986b8016e9ca0636dca6064da7a3fbfa3b4c0b936388d1054e8000267f06),(2,0x987887,0x1c1e1b60cee4e884c097ba01a3634797a1b2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g17ok : ∀ e ∈ c10g17, c10valid e = true := c10good c10g17
abbrev c10g18 : List ExplicitEntry := [(3577480,[(4,0x930920910900,0x17468c0869af6aa836002a5fbb49b6533e9afa38d82b5b58412d360097b58356c0378f6f5cd908a1aa),(4,0x280180080950,0x24051d3801387a29808616003e7d1d23483b4a000ee6f47b14be8da9b72d014eaf21660dbfdca),(4,0x980880580380,0xd8009fde20800191ba8424006d9bfcdb6a88c000a4fd1e8db6cd30047fa402621839e3e),(4,0x931921911901,0x100527fd304300a8ff66cdb17ffdec2004a024e674c68e681cc9450229b5f436650096e5c809b584a),(4,0x281181081951,0xa1b74a0029eed06388de918071815e402c906c1a3768d00d0002b97a2100012e3c4c093bdda),(4,0x981881581381,0xdb6eb6db34db06009b8148dd7412985256e9000dec14cbc3a5247aa683b0c0a18045a688e),(4,0x932922912902,0x4dba62da003843e60676c59cd5316c4d2063625b87f2046316de00b2ce888d00a),(4,0x282182082952,0x48000eab5814437401a7bd350166c0081c7e0d4346681cc09f93e7b0851a64361273669cc82e603ea350350d810203bdaa),(4,0x982882582382,0x72d721ca180216e814db6fd6c000cc0f16b06dba009898002557403118e1978686b016ffbd6),(4,0x933923913903,0x4c00131af410dba7902affec0118384b10d9a65a7a2946c005507c5100f233ecd6db26),(4,0x283183083953,0x600456ca05760c02e81e80e2933a34727a004f73db210db6297bba1c21fde8dd086de2),(4,0x983883583383,0x1b001027a22019086000be1a2a6db75b6db04d800084fe5b6f5201775d08a0503a),(4,0x935925915905,0x6d80eb13ec22db5630001dcdfb4263f6e532dea60096db50a3d015780e4313a038fa34236025aa5eee),(4,0x285185085955,0xe81822485e82486001b4fcb4c402dd04f4376c021f1a2a9a6555db4936d8a314fd02793e9a29a6c4f003a51cdba),(4,0x985885585385,0xdb6cd192f30027d19408a0ce380217e94906dbf66400024d791b00f54af9b28280c42c60003fbd24a1800668ffa),(4,0x307207107007,0x3a6f000fa3f86c0058a3e49911b3edbbc4e5fd0f5307b5ca0b140103337809218e8aec006f7a4a),(4,0x17907707507,0x6db682653c872224046a40d2cdb56a00f24d04d80644d29308e53e6650d9a),(4,0x517317217117,0xdc5220d8000c23a1d6c09ab48501028fa11b6cd43b2d800947a2ca1b04200cfee6f82d6cc18a),(4,0x127027917717,0x6de2507a996f97001fdf4e096bc8026c062f80097b465b8eeecab61540106780007cdea4d92),(4,0x727527327227,0x36d83400c5cd40d28ad1b5200147350461387941d6c0078fef74d01e6c00955a21b0550ff43a),(4,0x237137037927,0xc32efb6486e42d60344014cf0008ff4d6dbe66c0e71a83940522293dba601f876046457fc85a),(4,0x937737537337,0x64b68c00cf4e9c906c15022bd8012a69e6d803df5fd7049dedc30b07f6f1280041bde0918a),(4,0x357257157057,0x305dcf6d48db60054e7d52f3e88075f0f50c760a43bcd1cd0301214c000e04d0d82000024affecc055f69c6db4709dba5a),(4,0x77957757557,0xc3666047178001387c261b6c0d802803eec6182011e8050c334d52740bc40478b0010d34730d56c00bdda52),(4,0x577377277177,0x801bee00179e8a6d81303c6c0b26da330600511a8526278cc002f9da06733fd184a3b38d35cc0e71d0c5043e7ef1e),(4,0x187087977777,0x300685c8082eae6d920049c7ba345ffc00b8dd12a069fc00581d823661089f9720ac46dc198de3a19a),(4,0x787587387287,0x5c9941ef6db5736f8d83a7fa0264f4f01855c8408f760084f47e96069b26),(2,0x987887,0x36d8980f4ff410c436c098047acf7ee)]),(2893448,[(4,0x983982981980,0xc04df9840023510cc093ba2dc31a321ab61fa39ead8001fef9520fa77f20136daa),(4,0x937927917907,0x3681d746fa19b03fe9ec12300171ff436003443e588034b7b038369b21c974000b5c7e24601b3bd80a),(4,0x287187087977,0x1b6e94301a3d1d189b66d655e8000639f176db6a200b03ed53098fed924309163fa4a),(4,0x987887787387,0x617c0410e8448c191b00636f3e1b804483a82a6d940b95f435530305a79ea086cc0a)]),(2958984,[(4,0x983982981980,0x813d26a0030da26c31553d006c89efda5a36e3b126034afb466dbd30244dc000bf4d1de),(4,0x937927917907,0x800a9d3e1b6c05016fc930d0b30008c750a3602298dc1d34073dc9a722d6e86d925b3cc08833df02296c3000665f92),(4,0x287187087977,0x62ea864c01983a97507623df9b42004d5a3b43dc980120dcc02140cc990b6ce60a6),(4,0x987887787387,0x1000661de8a02972d3536d804034c373b9b436d8a6d88f47cdbc6)]),(2930312,[(4,0x983982981980,0x37be6f0842753a1a2a20004227f96c8c1e51cc0837468920303c39c6a06e28000a2fe9ca06c0059d7a2),(4,0x937927917907,0x10d812cc1b50128002b97e2886d82663eff86cabb760005add1e8204f6c002a29f1200207f6a9815b1da11b6187cc174f6),(4,0x287187087977,0x60920ca0b486d05ec00044fa2336f18a06c9351698301b29ffd93603299a12c80f954d886),(4,0x987887787387,0x8c024ef9f913d7b07888630db669850fd3548c01105d80330dc39800d9234536dda)]),(2995848,[(4,0x983982981980,0x42fa5f435b6f13600b791ec989305e0007eda2012613057b60fb068b73db26407b0db6d8a),(4,0x937927917907,0x1b2410c6db1cdba9b0027d7b64cc364986db211b6666a07a693600d783ece),(4,0x287187087977,0x60168f50636a050a0a48dfb9b007e34f36db26021f6c2095b27a),(4,0x987887787387,0x17eb9b16529cc000aaff166c90407f60e91b6df9b00a383902644390cca192)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g18ok : ∀ e ∈ c10g18, c10valid e = true := c10good c10g18
abbrev c10g19 : List ExplicitEntry := [(3061384,[(4,0x930920910900,0xd06000be9f210ed3600249f03619a63000356e4192301186b3f4c436798b9436dd6115680009817d2),(4,0x280180080950,0x1b6040c76ad173f4a1b136de26165be41e98258f002c7d7eb1ab9c029627fd3105c8b47c87a),(4,0x980880580380,0xd80228ba3961947350c4cc23f02b00010b346104a1fc86ed9b6260035df7490b6c0224fd82),(4,0x931921911901,0x13ff3b118a6466a83002197e8f30467ba3666c0761e000925a8026d421d0fe7302a6f0187b7c86a),(4,0x281181081951,0x21801bfbf136f1340d80633afb81800c918004bda80b88c005e1be26dbb4c3000c8ff561e3da5a),(4,0x981881581381,0x21b94e0e80008d3f148218265170097d9a8326c05527d071b23c6606a4f8001241f8261b21c2),(4,0x932922912902,0x6a0d041ea3014f58688d14f300f2bb4e4d8024af409b6b7db00089f4042003f23437600c91a6a),(4,0x282182082952,0x5003469a203266c2000a31cc069b0303e0d42d9553e01964d09207db7a5b20072d9d1c6db1254797436),(4,0x982882582382,0xc070660062fa325b618cab001c4ce8ae60273a68020153fdaa6c0190750c7b207f554d2136053ff6e8c003797ea),(4,0x933923913903,0xc49700350d8c510c2fd2ff940c936a4d9302864e82181807bea3b0954635168d5b6017dcfd92),(4,0x283183083953,0x1b007a6e8a1002bcda7261801189fe3221f4001f938f1440008adee9e819a047b6d409c2e7800059fa008603d95f6ee),(4,0x983883583383,0xdb6c918a7803fbf472605dcf4e26c54fa61d05408d4e001c2f436400f4aacf547dde606c17e1d18a),(4,0x935925915905,0x1b6c1a00139d9410d32c18605d8fb54d8333dfe8d9a1ba6201a437b06dbe6),(4,0x285185085955,0x6d80644fec500642f0819a5030955c8628d801e4af9a30c5c5a7000196eb0036054f7b7460c9b1b5fd8094188d0300113ec42),(4,0x985885585385,0x30016c4e6056d806b9f7f10c1b4008efbd8a468601fb39034b06c0001457ab603082b444c0b03ecc9b070e86f406),(4,0x307207107007,0xdb6461b14d181e70075063600a75740210dbc2418a230002a07b9b00162f7a2),(4,0x17907707507,0x141bd50c7f618e9a98429c86c421d5bed1cc02abf766115269c9b00b501d006c008bda0a),(4,0x517317217117,0x218c78026b760e4d3f2182609467b70351d1b7a9860374ffdb3e2439b46fd8400056ef9b6241b9da),(4,0x127027917717,0xd809fbe43c104b4d96027db18a182d883ea0aa4400c7f39b08a18a1e5d312601446100b120b218a),(4,0x727527327227,0x71fb0002102f820241980034ef41192c7b0089dba37302d49da033179e801f39c7e0c036cb4f6205c789ef0a0db2),(4,0x237137037927,0x1b0101fa8008334006a4be09894068f8704c0542d1f3901872e40dcd355df99a609dde1079b286a),(4,0x937737537337,0x8004ffec1277804a5e82cc056fbe9adb028bda0b216f40cd92bd672109808f5edd6992),(4,0x357257157057,0x449ea736582fc3a02429f4260528690a07b3b4370a07e43548daa6000208fba),(4,0x77957757557,0x2388b4bfb4f4db2726a64a54e8f3283a4dd25edf003bcd1c24307cf92802e139da),(4,0x577377277177,0x63960109f3a101baef6e987a7e86000240f751829131fba7e6900974d9416b600c972e814f1870dcfc8d8a),(4,0x187087977777,0x3602a87457b603c5fb64900835db004069ec88044d8edddc001e8f46303067edd30342fd8000411f366da866),(4,0x787587387287,0x140c1a6010afa3a69b45b035c4f083d3618dccf336db001e53d8a0963c02185a01b000270f76),(2,0x987887,0xc83a00300f474aa9a3366c007d3ff763064e)]),(3585672,[(4,0x930920910900,0xd917b59ce4745a837a953d940016af3f910048ae8c96070ad34326f59b6db2d805689a52),(4,0x280180080950,0x8015c18000c834c36c6b66f474c40e66000d7390908740c9b00ef041ead01951d87b1181ef0ed30081b2),(4,0x980880580380,0x136dd30418e20052fef520a0ca8602cff3d36d111564376978af90e5e),(4,0x931921911901,0x4db6061457d818c0251d67b846dd3400109dfc9641698000e5de030138cf001ea1ec21309059d3468002d19782),(4,0x281181081951,0x86dd0b51a00002f9fa7309856002c57218601b6ba40e920daac8897db3b41ac1946003e5792),(4,0x981881581381,0xc01737494612643a646000dbfd098a6c0917c00028df119a9a324681842ff30001756846d8190f7a02),(4,0x932922912902,0x205c81d34c7c0b507c98549e4253408938bd854c1a6b800a49a40c30595f1e4806a6008a1fa9a833efbfd04e),(4,0x282182082952,0x6a674030c1f3eba85a3831ff3073621cc1b6fd360295ea0463373dbd81a50020ce41a8a7b68d8a),(4,0x982882582382,0x61b91600353bc80a9800279bee840113fff6c9a51dee8f1a403867d20c9d6bd1822f3f00fa7a851cbea2b47ae),(4,0x933923913903,0x303cc66000369d086c9f00d34ec159b64d0db60e60ce4f0005c9a3a582084c3841d82981d7da83a),(4,0x283183083953,0x46324fda400356e6c00f950f5621e5a353025bfd834836d8015317f22fc2f800d207a258301248b9418980ed41c812),(4,0x983883583383,0x136dbb6c80ea77d354c9b6998000da74450d9a01444fc01a7b8001427a08d9f8d0578ad6680e6d80d2cc7208a1b6001155782),(4,0x935925915905,0x10b730050a7bcd8258f6f150c32de572166d418962b1fa3a6df8984a9e750f4c15dec3866c00defda2),(4,0x285185085955,0x30db6c48c000e45f441e2e01d3e4315bb0170167204cd3013d9f04d855816d8d8402cdb6618b7c00dc9a2a),(4,0x985885585385,0x984817a35215addf90849b6d0db6ee4f568c420047fed536c05c5a5f9a081b46),(4,0x307207107007,0x180712ec36586f9d3d202d1df3536f950098fe000fee104b68000427ecc432380af6264273cd9a),(4,0x17907707507,0x727b15e6cda76d20c05b3b4b36da399419b6db20806ae3001c2741a60db06),(4,0x517317217117,0x36f561b2f80153f4449f9c03f5a63b2822236a913035809a604fe7a0cd901c3000e6f496),(4,0x127027917717,0xca79804fd7fa76dc2d800dc51ee6032af609b443f2d4d1ce03f0ddd1511b3300917dfa),(4,0x727527327227,0x400c19bf0db668599d16ba00075ef4726d8002a2fb26c0500d6100bcd82008e106a9a2),(4,0x237137037927,0x62809b27a6c0b5173db1030ebfef1a86d96db0002d9fb4c9a30d8001ae7b2),(4,0x937737537337,0x60db75b62f3604921f20cb6103ed800155361d88c74150ea065645d19212318053fca0076db2),(4,0x357257157057,0xc36dc9067f2ed1d88d9b2b2d1ac35f1e1ac04d1f21b1a16b7bd60d4880f438da0adb98b5c000e27982),(4,0x77957757557,0x18434c86de85abf60009377a22000d5b5ea4db6a9801157b9300a1fd08e5b3f1428593c092414fca),(4,0x577377277177,0xa0008743fe08db374c7656bf68db00087e3d92830fcab600045a682af93016b5a307141b6652eb9ea),(4,0x187087977777,0x182fa7d010801a93f408cd101a68d822802d9175054c0927629d8086971e0e617b380142744a80043e8f9a),(4,0x787587387287,0xc510b80090590d56c011727cd98e6474636d8001503c96081b95b6e910c01645a8188003a40f92),(2,0x987887,0x6d800b837f28600d0c7c99cc0e795e9030600169f9a)]),(2901640,[(4,0x930920910900,0x99f4921d0aedb64c800ad78f153479be4c3282a006253fcf3600598afb9e639e2),(4,0x280180080940,0x4c0541688886dbbea1b0b50d8005071a1a22afb006b9bed299a81f5c1800943a09b6d9a081b0918cfa1e9b3e174f43a),(4,0x980880480380,0x185a7fb0e8c0fd374064dba23285230fc84848072d600196e506a08181d9c3a6a),(4,0x931921911901,0x340058fa8428605d13a421806bdf0037fe000101e90fb625d4f081930c150ee60f54c122c4d21f3402a2bbd8236d82),(4,0x281181081941,0x1a8d140003fbe0a6dc9b02e0afbc66dd39230be809362f99ff4f3202),(4,0x981881481381,0x13f68010ad7bc30136376189b6692a66e831a001a89edb3e202136f4135188cf340013fbd4c0a087462),(4,0x932922912902,0x1b6c00394bc16c02589d2d6d9929fd860488003c2fd5cd050288d35282128828e8a989b07003d7594100d774e6),(4,0x282182082942,0x30254d418adb6c510dbb6c0de7800d07621413d8ded530fd10019397c088976c00beced00a),(4,0x982882482382,0x8785e6e400807f4c74c00abb9e26db242bbd1b2507ea55a122362edb6005f54f86),(4,0x933923913903,0x6c2cd1739435de868cd884e0e86c0ec3a3d498a86daa99091fc00229da29018bf406),(4,0x283183083943,0x1b1dbbbc81bb0c48361a33016493442300f17983cc328b0061f6a18ec1800d3c78b1807d1dc829b6cd5f2e0023a5d846),(4,0x983883483383,0xda835c268aba5260871cc1440d483da72608f26001d4743766db8722c0488727005956500a),(4,0x934924914904,0x486281db23603843ec14d8022a8f8bd4001fbafc8a5f08198d3ee6e56e039c13a872),(4,0x284184084944,0x281fc04aefa09b6c93933a0001f37c2f13821e80430002536000284d18c9f48c009953a4ac4a3f816c3cefd7e61afca001cc327402),(4,0x984884484384,0x26f4c35109b6692c3ba3188753d8008b1fd994180452340443a096db6cc27ef005ecfb86),(4,0x307207107007,0x181973c000306f704001847b171279cccc173fb6c9ba0a4a0000c5ffeb1000073ef9360100bd1a822),(4,0x17907707407,0x31849cccd8bfb8da1b886d882fd5cd9480083e74448db55300012a78bf301c6ec001b6ba790025f9a6a),(4,0x417317217117,0x36da9b900398374e4801c3b000255680608114db76db981ec04da126ec0564657a0db6002bcf82),(4,0x127027917717,0x22258fd67403aca80ccd8095d1de6493a36c932219e002eae40d43149b700bb700aaf4b6),(4,0x727427327227,0x6c0190680b605b2f60a61a4a7a2180bb9a3b3670f8db106154bcc18a6db93825e23a02),(4,0x237137037927,0x2600cd06a166cf0f9580009174244015fa7e8136d8021fbd93301bde7906b060de8edc2001a0cd40cc0240d25e),(4,0x937737437337,0x337a36f664c21ac4cd0d30aa0fd081018b48c0dbad3f436c005bfa226c16ea86a0ecc0c336),(4,0x347247147047,0x4600028b3d160e93b800169e504a6cc09c662ca0932823a600bfb8000ff684d81d76f4f48db6462be2c01339e103a),(4,0x77947747447,0x1a24fbf346ab6c04de71f744006b9d1a80e57a0a421967748ba34dd023627f41d281723e00098fe4f85a14e0010bf426),(4,0x477377277177,0xd980781bb9a2c344058b3a73141b6e605a3ba2d36db736dc285c39a0000abdf691a2),(4,0x187087977777,0x28012cfe7cb0c86ba2204000ba2f50d66c0dc667216987a69a31b00b456d09204734c0060ada41b603b192fba),(4,0x787487387287,0x3d779b436db644cf820001b8df44db07240d80026cfe4c35a7b74c4e1cf20e9400567e846),(2,0x987887,0x6901788379800216f147e3a1b7461aa)]),(3196552,[(4,0x930920910900,0x4d93d9b800064da12d80842cfb1710da880960f70c8563d0410db76234d0034a3080cdb76),(4,0x280180080940,0x61f4efb77b03f5d0dea506dbf09000164dbd99336436046c002b979a10c00c778406324e000801f16),(4,0x980880480380,0x21b6ddad826c240e9d16db6ed3140c1e25ed0001457826dfba000e8c7402),(4,0x931921911901,0x8c3385b0825fc62178007cfd813936cd3dad86002e5d292da1d83d6430007b5f44e3320744200df607fa),(4,0x281181081941,0x1b6f8c3609c180013f7f0200210da3169908db000ed2f24c042dda43609b9f456),(4,0x981881481381,0xc24b5cd89b6000ea5f5440049587fd4da2233fbf5fa718601b34ef4520a7662f401002bbd826),(4,0x932922912902,0x6d8002f7de66da22300361af1586db24200761e00149ffeeda4098a000c11ed4992),(4,0x282182082942,0x11b7860607799a643099f500027fd0550db110db000edbf642180fe4bd08411ff30021f8da016),(4,0x982882482382,0xd80d1a6c7a87b0620d6b4779107e8e5e64c200263fd0629b64ce7a53d1832000751f46c07f48bdb36),(4,0x933923913903,0xc1b9768324d256175d8d4c0db358407f6c13cdb1f5020c320c640268e58c42ec2cdb6d9a),(4,0x283183083943,0x4cae0de000f3f484833a3a41e77b6460080f601b6a28c4e6b80019fde898078f68423000195782),(4,0x983883483383,0xe717b8335b46e4597d0232024f3e86460d83a058f79000e9fdb62a6d186da8700016fec29816283466),(4,0x934924914904,0x6db5680be77001d13d0d36d8a542d1510085e41fc6d8221e05c68b472304457b36),(4,0x284184084944,0x101c134626011a9f78842da00018c3f1b204aea5a23118188157dc9b02b83db3235821005527a5a),(4,0x984884484384,0x159f307e606dcfc87a601541e41cbc16e86d25c8015d7ec4d800f6bc530f95ccd4002346fa6),(4,0x307207107007,0x180446308209b0621ba0030433c23dd25a860078be893039f3c0007eb50648bb21811df1e948c1a2),(4,0x17907707407,0x23a6d800084fc0db134b974a73653f3abb0412058187a2936db35b002118ff132a031197a18a),(4,0x417317217117,0x100048effb8a0368db0722d3474b6d8003be3f2c5dcc04f5e8811b6ccd813f3a3c4db76),(4,0x127027917717,0x10c026058000bcfa2cdb54db6209909ea0c11fe436ae6c00366f24d92183a322a),(4,0x727427327227,0x6c47df0fa00d8218d2f78a6d9b401befb24cc128db14d90573ea06506d9a),(4,0x237137037927,0x1846a9c82a6c161c34a79b0675bd81369ba28337db6c3e813f454601253a82bd18031a3db16),(4,0x937737437337,0x30db2c8742e3f90e98ba32190822a281bb0de1b07b718002c7e824460b6d82),(4,0x347247147047,0x18db01aeea1861a8d4927800bddf066951c0112c7a3d364549fd0d9cdbf48d9418d046303a832),(4,0x77947747447,0xc21c7b6c4bcad1c231d5a360958346688c012d97d928cde09c00d8d686e6df9001af3a822),(4,0x477377277177,0xc10cc26bbd8a9b80c56c0179eb00a6c03fd37bd6d80857f668850bc048d41f83600d998f86),(4,0x187087977777,0x6727fb021c7fec21cd13a052830037dfd99bd610c2c4aecd29741fb01800c32ec2a6db15b0007ce7ea),(4,0x787487387287,0x23003e4f6e21b76986974f726a01ecc7b02989591f6c6db6cd0866b08cde80002fefe2),(2,0x987887,0x36b0f36fd26022163dbad3022)]),(2967176,[(4,0x930920910900,0xdb0f51fbfa2d384c841096e3d874800b4fd3d2186510a0e14e761907200021fbe88c3f6007eb4c3600c77df16),(4,0x280180080940,0x981298c0021fba394d3a2befd18c436c9b0c10049d128206002bbdf24c19b6e0db07cbd7437e),(4,0x980880480380,0x9aee60001f0fc936cdc80470e8d136c0007fbd9c7d75d00011cffcd0833280991b7821805c75d85a),(4,0x931921911901,0x3df3a3b637a8680e56db01221c2081eeec36000f56fb4db60003bbfc08bdec0257b1a1a80240ee9e6c0d6433a0a),(4,0x281181081941,0x428e0000649f4f6dbe630000e937dd919f04b1e4364cac4fa334ddbcde152d4ee083ff602eaca006),(4,0x981881481381,0x10d800620fd1cd74600180fc99b00e334f936de250dd9362b0ff0c009a9a812860062fa12),(4,0x932922912902,0x36d81b9a3ec53b00ebaf2045201726803b0e400117679a21815d360006a9e82a801f9733fcfc807cc177f3a1b6dc2),(4,0x282182082942,0x36c001097e9128b219209abb06d5c7295800a37404c06c3e8244bb5c001a03f0a86d80a08b9ea),(4,0x982882482382,0x120dbc36db7ed3005fa7b073005883fe4d89556dd129db64362c6e9e0009ffc44301472879a),(4,0x933923913903,0x2b970021fe8f610285698fd43c868906db25436027c5a61a33b5bbdd2510c007dbe44d00383df5066),(4,0x283183083943,0x12875941b250db089d07748400eb3fe0a41b625a9c7a093001d87e291b601d3df402327d1f46ae),(4,0x983883483383,0x4031eb4f3628154d403819c1cc06b0e82b464f36d8b201bb7000d47a058a75cddb3adc0927e87b2),(4,0x934924914904,0xdb6e0db000165bcd8a00482fde9c8256740d01086e02d3e6ea4d824304e71c000bb9a5a),(4,0x284184084944,0xd8023f3b0e40055ed8066d8002b67e100315d1d36f0914e7891a4388104a),(4,0x984884484384,0x1b038e7ed072a01602b9926d9adbf48580160124cfe6a000b93f6dcc0de7a5a),(4,0x307207107007,0x23584918016bb4c420a80414029934af21b036d800595f08b476c3f10e7c014517d92),(4,0x17907707407,0x13650e82ea1ac283fed9a10153f60014a7202b43459af43336dbd201cb7c84b810104db6238c25a2a),(4,0x417317217117,0x51823672d1860d8000b1fd940b7f98a6c06549d40d18364580dba5b64788400d07680c99a),(4,0x127027917717,0x3c07ff0f46a1ce6d866cc375d800b5b9da94106a3e86cccc208600fb66fe5450c68cf000491d04d800449f2e),(4,0x727427327227,0x642550180076ac2022000be7d9f4981460c04681ed930e0344fdd3474ab840888f5c0093b6834128f402),(4,0x237137037927,0x36e26dbb001be6a3e588009fb27e56db010de37e99b600cff6d0626c5002cf4226440b3202),(4,0x937737437337,0x181bd5c002a4ba18c33c1f33660248fbc36db729b007ecf6a6c2831ad0d50c01aefb12846),(4,0x347247147047,0xd800f6becb602a73d1c9b6e51b2fa3269b007a57e690d81f827f76ba014186c00b51a7a),(4,0x77947747447,0x1903024bc9b18b06c7cb876580288c002a2fe02004a1d42d30254d04463679da8728cee8fdb510d836e137303a),(4,0x477377277177,0x1040286c530234f600204be4d61ce6c049836b038b43d8012ab4766d0287fce400400066a7f2),(4,0x187087977777,0x559e8dd1807eb68118c41c96f7905283000469e29b70fdb02cefef1c43283060396c4a),(4,0x787487387287,0x11991b6c8bc3a36421801931d16c401066105a6db34c0768bd8243cfa0a),(2,0x987887,0x6d00e74bd308e310ef8e88ea40d7e3a21b6005b3f41a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g19ok : ∀ e ∈ c10g19, c10valid e = true := c10good c10g19
abbrev c10g20 : List ExplicitEntry := [(3262088,[(4,0x930920910900,0x110898000c57c9097b98396db16270398293c83a207e8c301b24db0000e3ff1031cf4376),(4,0x280180080940,0x232da7fac507ec0ff3438bab840a626526a18986daa667deb3e855349bb2f5ca085b6c69faf2692e),(4,0x980880480380,0xc0610ea0c56c0585f447231aebdce5b6921ead411873ad41e8aa4e0001da3d1c8052da09301327ed92),(4,0x931921911901,0x829900192bbefda0c354f004c36c6b36c0cfcb0002f974f4fa1ce11410aabd6d19a22e00e61bcc108605c02556a0290600fec74b6),(4,0x281181081941,0x3a7f60b20ec758019b0002ccf6300483e8d2007fa88fbb2ba299b000320f54d800c03bec6dda),(4,0x981881481381,0x236f030bec0b05336c389b5b482006e4af823dbba8411129b1e5b18c900b1649ee950dbc6),(4,0x932922912902,0x36034267b61361d86d83230003663e81d164374d942db6047ee8f1c2180f687c000d4fd10b6dca),(4,0x282182082942,0x26de1b6c042a15ea9b6c005abfb2c109e1042203ab7ea0cc6e9e8d9360002463dc4300149fff6),(4,0x982882482382,0xa0db236c53601ee0d14436f13604eab48196a0250c1d8949b226049e0ef9be),(4,0x933923913903,0xb1f4603310de8c60ecbfe412e6c0134e8f25857af800409b189b8263dd750d543f449db408b16bbf9f2),(4,0x283183083943,0xe9ac0245c876c40208640203da013600497d0d1a000152a7bb173ec00b0b1a0b9b06467d8b3686587cdbd6),(4,0x983883483383,0x1603041ec0cbbcdd36dd2db6d6bc16dd21360084b90405f3a314d9e12cd2098a),(4,0x934924914904,0x419ed8000366f06c2aef00bc77e8022376c364402c0551cdb24db769809377d4258c7380bddcf427bf000769feae),(4,0x284184084944,0x1000c1ff3a2262089d0e136d92736cffc053e9ea803fdec0087b4f84db666c3621d7436),(4,0x984884484384,0x1a0236ff000596f428033de0032ee507a5315cccc3c5d2076e0c8f61c1b6c53600194ff9b0075d61002),(4,0x307207107007,0x60529a588f7e6db171775c03d7746f4e81d336eff39d82a50cd1828766c106a),(4,0x17907707407,0xc37c50001fdfddc2191b036173d829ab9c38006a4e5041867ce3dea6d85fa4dd1cb5822),(4,0x417317217117,0xb03430113fd8144c0919af44a900058af7a9c37bd1d29650335bd51c30013013869ccdb2),(4,0x127027917717,0x4008b96a00a0807462eec3928308e124f646d88dbc9d1fb9392300f69fdb346adcd820c63da0e36b047fa802),(4,0x727427327227,0x6c005975f4281b054e0f72f7a1e86ccdbe53744600aac7283d305778414ca28b801085a62),(4,0x237137037927,0x9030001027904304d800240f06db202100049117e26d1086a60925a8376),(4,0x937737437337,0x30c003ddf56ca18b6159d6436a55e36809a6c592b2e8e1180596f76992d98d5d830c0f6),(4,0x347247147047,0x8a193d04c43a4c3aeb481aada3df07c7682dcc23f74e3c5e3bf615300666b422300e75a02),(4,0x77947747447,0x36d82b07507ca0a829b109b64d360821a233609ebe001bffa016d97607dd87b6d9111a2),(4,0x477377277177,0x1e4da3c760301ea00ac1b689060001ae7eb36c8a0dea6d8000d8bf8a0635fa5a),(4,0x187087977777,0x603f5e606c0463e00170cf76228626d801890ff62397a003ca17e136f098001117b2),(4,0x787487387287,0x9bc10c02e8f769805dd7407e86c43298fb5f4a69cce8a00f6815906784873e5201f741ed4c4f5fc00261b9e2),(2,0x987887,0x10072bc002ccec2d6db76980afce00395fc80c9182)]),(3032712,[(4,0x930920910900,0xa1b001942fdadb7e9b6fcc83b779800ee0b49543643053f0fd28c694fa035010d330746d938ab9c2),(4,0x280180080940,0x1b00463ee56db6f59c206b97307adbf41d47803983d00720414904b4172876986c650fb7a0a),(4,0x980880480380,0x992db000a6af0582c57801535f36d80a146000839d8b4829d5e8f4db048db64600829a832),(4,0x931921911901,0x60b67d801092be4d90d1a4a161062701b0683a50240d814c3028a560002496c59b025a8694cc8da2c4d3ff20cde),(4,0x281181081941,0x136220038ff64f26ced818fa69ae9b6df10a77384c3e0b68aa336077002b26e43de),(4,0x981881481381,0x6d28ba35c05585873a52db6d9875ef4227a4d7580051cda0c313df30011efb410d303509bdd60236d8a),(4,0x932922912902,0x1b6c734b1d6c72d9207460d8000de3c4d8021d17f54db0743656363ce9236d1ec18007d6f16),(4,0x282182082942,0x180306f6a4c2f60c6d099b611bfacd86480146cd8d48d803364f99860fb2819215bb80524e60b6000e6bfba),(4,0x982882482382,0xa004922d7e9b64825c4001097b840306d09118112ecda82ac8226005d1b400cc1b83cc94112c01ec06c22),(4,0x933923913903,0x9d3ed8a8e2ee415900143e1e296f7db579b5803bf9f5b4024db22020fe00b57000240e896cdb4bc0092b9a2a),(4,0x283183083943,0x60db0018293ecb6002a17c1cdb6113b7f909086cd9b600c07eed1d5780e23e9a881c6b6884652fe7a42),(4,0x983883483383,0x32836371161d1d60279a31ce8e7a0a6db6e8de3400bf6ba811b6c9805f27bd240104b4ca016),(4,0x934924914904,0x9eba3066004c7d20c482806b993601197454d808278003f5edcdb0575f760136c1c0dfe9c506da2),(4,0x284184084944,0x21b57c02267c86b4fd49405420011bb3a1d305dbf6f4989f2935a131085efe234834c11a2),(4,0x984884484384,0xc0af6dc83136291b5364bcc2ec3d8c3631c6e4f41222b6800042ff64db4e94df414c006c3f26),(4,0x307207107007,0xc45c7800b2b44686d8361025494c001aee8ea66f023030005aba639b03c6be94f6db6610007959f92301795a62),(4,0x17907707407,0x1184f51dc86043600584e8ed0e1cb00178dc82b00f83ec3246010823e8db6dab88f99000a5b5bf90fd728000486ffb6),(4,0x417317217117,0x236c4a8be878cc2335efcd80c75d8349800a6c7f5601ddf90c4aa9cc9ed40a),(4,0x127027917717,0xc0128f907b11052611741231a006fe47401915098004cfa429004a38e000366d3060db6e12800c26f74a1c680066e7ee81fe),(4,0x727427327227,0x4e1ce0d8000aefe59194350001a21f2996ecded440115eb6809317d1bc0041227fa80060df8a),(4,0x237137037927,0x6c02c8b2c065c86b6e504a62218606b9b64ae040ea02f20191e5049b6c010afb169b0073eca0c30d8a),(4,0x937737437337,0x677380023befc3782f501e823c92fd116d9246c821b14db000ff7cb410a4c013f3a83a),(4,0x347247147047,0x97b99a7ca9d0f5a33f7d7680d31a33390706c00ffc7ec1cd80be9ede28dbb531ed85800339f49283023e7d00a),(4,0x77947747447,0x3501fee4d0482e07ec59a8f255643171007d3d400d82bfd3a8039b600049affd6d8a),(4,0x477377277177,0x46d0db44c0118fbe36cfe93c01f1d7a7a717c81e78b056ce66ac1bf6867ed2ba681fe),(4,0x187087977777,0x66808611321f8f00ef19bd0c1334c00260d118820bc8376e605abba7b02c8e008efa4a),(4,0x787487387287,0x181653000d7348085006b24ee104330b41ed18c5b19e43e72d50c016234330c2ea03cc1100d3834211818b77432),(2,0x987887,0x6db4533f70048bf50862324066c14035a0a)]),(2803336,[(4,0x300200100000,0x3237e207d7300234d834c0b67c038d47f25b29abcf20e98666db44306089da698e410214c0004ffa52),(4,0x10900500400,0x4a5e023e600100b483608fdd824601f9980163ed0211425f30b69761cde09cf479034c19b5800cf1a80b46c0a031e107a),(4,0x410310210110,0x48090a6005f4d8f4ba0c03fbd2035402b3fc859b70c990511b54d8014eecfd5b131885a22),(4,0x120020910510,0x6c02f663d89813bc2fb47230043eb441b43e43609b7eb4077e6690d0471f001276c302801202fb78e),(4,0x520420320220,0x268280a03199dbb108a0db64db6e14d800213bddc251d43930347f401b6000bc9fc2),(4,0x230130030920,0x36df2401fef00895bfa4c4005c008c874e520004b7fa298279bd85201a36e83543003726c19c81d6bb9aa),(4,0x930530430330,0x18524cc1ba2fd6800026af1478be8c5986088de241b6a941bee8ab60b5c6002fd65032d80dd3fb36),(4,0x340240140040,0x25ecc1f2c01c4f45a0fa7c006fdf44210494d39304f73db010018be80cd801c06790929e6dc2),(4,0x50940540440,0x639e82180491f001e6ff86602eb6ec0120c764d23a0df9806187a4066ca4654e8042aaf905b6db2),(4,0x450350250150,0x6dcdd1ab29d86c51f35d0d11bb30b657d83f412efc01cb29ff10db6a880795d800179e96469690336),(4,0x180080950550,0x6c9e4611d10d36f184104eadd747843600227f866102643e0a63d000f7c4f0682033b0f8460188abdea),(4,0x580480380280,0x20044f9a624065e609b6c96c00d69a2a50c006a3d859b6d9bcdb6e84364115ad23446),(4,0x101001980880,0x36d908878fc5d1ad003aad01d0db66e61cafa256c00457fbb3703c951c000887b005b6dba),(4,0x501401301201,0x619b8a7a3c50d84a23ed8e66d81d06673ba1d260213f00040ffca697c01fd3d08a40006457e26716eda2a),(4,0x211111011901,0x207c5f50626c0a3227dc260985800fb7a01236003903e99801e21fe10dcb2360b00ab37bb6),(4,0x911511411311,0x10169c70003a5e822300b6d7b76a181b74c20002033f1762705c20e536d42100bec40e886),(4,0x321221121021,0x807eeed04281e1b4744a7b00ed3d1d403358f40336dc0d01868f861568e9b00368bee29d740009a7f8a),(4,0x31921521421,0x1b60009b6f0103401c00379688cde0fd34d1c191e013f7703a6c015e75014dbf646db26c0fa7dd2),(4,0x431331231131,0x179f401b94cbec393f604f14ba392028e350031c20c00b034649652e00b57800080f4411e29804638de8c94044a968ae),(4,0x141041931531,0x26d4400fd1ed924c027b3f6298009fbc13601310f680c46000565fda6c00be5f7525380da74dfe),(4,0x541441341241,0xc2e3f800e974336d826d82eec4fd0014007f7db26ae3c800043ff06d800fa7eaa6da2280a),(4,0x251151051941,0x4d808ef93f8a00329f6099215600e5bd2421b648a1fcd892b3900028dfe2c2087c0c16d5b02940007adf06),(4,0x951551451351,0x1191bf5f2199b6c119a9809a1e746015fa5f77360115fa710d0e0039a37e3636cb9c2608957219a),(4,0x381281181081,0x274b60004cdeecd8a052012381fc45cf8118f47918005cbe89b6d9980e09a22),(4,0x981881581481,0x1e17980596cfe6f64302957fd39a6c003fdee4c09053d02b1e07cdf1b6f14db2303407dd2),(4,0x302202102002,0x36d88436a886c0288694480019baf8a60163defdb140c936dd6ccd0c681800428fe2),(4,0x12902502402,0xdb6af6dbd45236b031b400fc3a334db0de0be608046db4060feb4864210a0c019177c2),(4,0x412312212112,0x4603be1edcd3e4db022ebcd8836474906d0a000a398000c2f2819e0dbf61b0086da2),(4,0x122022912512,0x181906df626db44c1e1ac20b0e6bd83f4db767740003cff730230ed0434c806a831a1941b2a247a7496),(4,0x522422322222,0x182f9d180840cab9b840cd982e7f5869807ab67e49860adc45d026d8d171bf4821a6c829ff8c01b738418e),(4,0x232132032922,0x61862fcef20c6d83234ae9ed60967fe8ab6dd246c32c5b94026563e416024db64619b0587432),(4,0x932532432332,0x2086c161b0001b1bc1302a078007713c0081bb4601a52d09889f9076e6c1517c808a0dd2),(4,0x342242142042,0x6d52de2e507180393e8a461b47a0131ec0aa1b000a39f6d98e59cdb2d00455e011243f35a0c0a01a4a),(4,0x52942542442,0x6db362170c585a7b36db64b9747a918135600427cc1146f8033574c4db6cd02036),(4,0x452352252152,0x358300012d7c840c66600c5868295cf013568ea043d45fa6c3150db336db04000510f46),(4,0x182082952552,0x2004dbb6053448db036d80400e8e9b003de3f90c11b14db7278fe29eb052),(4,0x582482382282,0x436ed234d1b84a005c3fbed96d83c04ec20387fa8a0e16ef46c4c05aa9d029e1ba13ea109b6da2),(4,0x103003982882,0x26000dc9ed9604eef6168e17700559e50118be8c526f1d8b4c14b6ec4a88d720eca0550690c0191e8ae800113f92),(4,0x503403303203,0x10006c2d0ca61cfd9b501ee89a08c1b6094cf90150c3d01460384f50b4c81b464300e27dd2),(4,0x213113013903,0x6170fb4166d8a46c002ba5e86523fe0031bbd353602ae768eb0120cca0566c003353e1c8d80d21fa80a),(4,0x913513413313,0x980ecdfb08321888237a4a6d80325da11a000fa1a3218364208acdb00049de6a210ff9ff301a),(4,0x323223123023,0x61bd486d826dbe7906d9a706e8db00051aff263bf0d1818f94f800427a42),(4,0x33923523423,0x6b9f40c1d2a3d082e368ae403b4b6090172ea16eb0207aca348212ca062c3062a011ea16e),(4,0x433333233133,0xa08fb65d20df7026ae729878b721a9a0004862f050227f3666083e79922e8e001f5ef54ec004dc89a82a),(4,0x143043933533,0xdb0b35974c760df3bdb76183000a5fdd601b03da0c469a737240011c5f9b36cc96efae9014500033977e8e),(4,0x543443343243,0x193bd70022d3608db6000757ecea8609c17f283061aa23702aaf3e4859a370803d13d9a),(4,0x253153053943,0x1431f57344cc831c00899ba226db6e603e098000a13404c0b49c87e2c0f521fde8861f86f000ba4e94e),(4,0x953553453353,0x1871e4d4149e26dbd73000761f744019269c6123bc001cb3d534f546c7458d1a62),(4,0x383283183083,0x6db1230ad5b98116db7c0e1780303d1d389d8d55a879823afb0d4c0595bdb635038e4fe419a),(4,0x983883583483,0xc33e40042837f936fd101c12bdab4469ab2d4013601db700032ae40d6c1ed7983131597b000fe9cd8db6d8a),(4,0x304204104004,0x4011beba11c2cfd1aa6d80994bbc0430557e60e528609a9dbe843131144d6346484836c0019e792),(4,0x14904504404,0x4004ebb126d8c6abcd11f35060b1ac3d80a8c00d04ffb3c1eb5f800117f454032e6a0488221b013bb8003bbec62),(4,0x414314214114,0x3117c350736c5cd80693b083d90674603f78ef9b3060407d041b6c5941b1fa20fa498392fb80a),(4,0x124024914514,0x6db02376cca0c96015334c4c6341800b4f40201fec20b42001302d287eb4600203fc5e),(4,0x524424324224,0x1000903bc960c013eb5084c1597940d99800717f8480449a6c624180035bafc730da181fad1fa),(4,0x234134034924,0x21871796fb0930871e00af7278331d423c000cd5f54c180cf1800b47a6a618092ba4accea300285e429311e4e666dd2),(4,0x934534434334,0x2c0c0364bd60736869ccf58259b00899bec165ae97c000e40f053034ee7fd4a80674b9dc06869361071b6a516475060e),(4,0x344244144044,0x5123d1b831ff3840dca84ca3f68840dda4648ff4668e62ce8ac906e8c0f393db2),(4,0x54944544444,0x1802cddf92b9bec1a613e47474a0db878a85c0222e6cc8d16013d7a09982309ec04801ab7612e),(4,0x454354254154,0x191ac73b36c00164fd26c0001ae7cb4600294f050ce6fb024f43cd9212c73336c63af2ba62),(4,0x184084954554,0x2476e00d7dd4384f4f004c7d14cdb00024d7d317ee346d9336c7886f992a6d5cdb1530003e03c8c28b3da2),(4,0x584484384284,0x1b64896f0002b2d20365f9fa30c000c25e470c1a16929b32b74b4d3600d8ee90c80064f7c58ab36a0dfa),(4,0x105005984884,0x38268f046dd10c0131fc000167fc3a00db3c0005eef64c19779888c00030bf14d8073af428d87f65bc852),(4,0x505405305205,0x20011a5fe90a35a19604a6db68159fdb6d930206c19711d840c21b34963c0594f6610034f1edba),(4,0x215115015905,0x527ab4b0000fd74663229a2a6c026647b52b31c001b37b25204a02b3b2f6ed4300185fc4430d55cd8a),(4,0x915515415315,0x5037646084b28000083ff8cc20d399141800758fda61db7806f0cbe4040d92503840d1d836dbf6),(4,0x325225125025,0x6d84968fa290649fa324430670f698b0225b000df7631360053077e980debc00106f43a6db0002e5f25b6daa),(4,0x35925525425,0x1936801296bd88c16d9800983484906001885e241470034061042506c53eeed0d36019a5fb60ca1c1844f9fdca),(4,0x435335235135,0x1b646a0ae6a9b149a900aee9840acdac30e06f662e834d0638f321d9b000955e2e),(4,0x145045935535,0xe75ba03f23004b07e8f852df80919aff06d8556639d1ce6c058bcd8636dbc440006bbbe9300932ec6a),(4,0x545445345245,0x43510d80062dbe13092ba3972a0003bdcbe12364e281e8c20053b7d3130c8d77b83232),(4,0x255155055945,0x84f306d1b0178e78002717e11955e100986e06c102d900062dfa36f1918006bcff3605caf4c6),(4,0x955555455355,0x480f40be8754364c353f355328101b84048653a8300c1b629b76cc76b4b21b2),(4,0x385285185085,0x4cfcdb241a6990c111a991b566025fbdc099f4202308f400003b9f46d88fdeba5a),(4,0x985885585485,0x36c01126681a4c0157fa80a6db74dc384304860004417922188bcd9d0f5f6dbd6),(4,0x307207107007,0xc101a1030000acbf1e46708b4f4e6c170ce8cd4e03a2575025a9b39800b477204965321bf4db7a20306),(4,0x907707507407,0x1848190dd4309317f4d4c116f3d18b007edee5886ecd9415cb1f472b6c00777f46),(4,0x317217117017,0x3090e9ed9237a980db9f62db60788e6a129b03d758002edc30212180917bd8432d89a8374918a),(4,0x917717517417,0x26005e7eda9b6c9360076cfbb36db6661a8236734f3d054db03187b530148da02),(4,0x327227127027,0x6d800374ff2b6c1685fd8064025daf4e14000ac9f83940012ee7e4500170bb78260051be00022efc309a9ec119831a72),(4,0x927727527427,0x18118fb64e436002d3bf8c203f6c4d803b23ecd31be4c009c3d401de1d5d16501a640d0a1b26),(4,0x337237137037,0xa198da260005dcd18db00346bd1191d7b000c83f821b6c53b1bf3c3013ff43268417d0000393f1318376),(4,0x937737537437,0x24024dfed0a0d8311bdfa2228360092faf21229cc162192402044d8026b0fdba00bff38003e8f610e),(4,0x347247147047,0x2004fbf786d848f38fa42604dab470583aa25718da095279932ac5c00058fecd49ac86001277e2),(4,0x947747547447,0xc0a93a52d3a50819d801366eb011b5455c74545236800a8be5022352700469940ab290f3581c8a0d8063cbf92),(4,0x357257157057,0xc21e721b764607e28e84cc097ec864b60118e8ea600ebf7a216008d3ddb0a63c000b07f930529a386),(4,0x957757557457,0x43000f9fcc60012321f178d13cd82403ad340446083c4f800b9790972303a92f7880159f406),(4,0x377277177077,0x633e6c00792d202a67b609824bf2126c00837dda6450d5926b031918313cddc1cadb00429c0008c79016),(4,0x977777577477,0x360a51f44b9a221905965d20b47e3a00248dbde26c053c67db26c0358b68c86a1c0014c3f2408192),(4,0x387287187087,0x805263ef4664071d2cf447265087e4e806d9230002b9680909024c52f78011ee3f55001583ef0d807771a72),(4,0x887787587487,0x361dde32819b602abab982923132a6674f260115b90d460158b190e852f60275f0001a0e869b6899909eda12),(1,0x987,0x10ca92737417480468b800c2fa32)]),(3327624,[(4,0x300200100000,0x22408df2236090e04ba5f68cc372328286a13009ffc0002c0d11cd8095fedbe581979a12),(4,0x10900500400,0xc21cfc009acfa143a6602d33e82443769b081579f6ec83fe03001240f403c8a196407ada7a6a),(4,0x410310210110,0xf4d90c000302fda86d41379e84cc361881b80009834e36039f60011ff70329801763ec8c0917e88cd3b241e2),(4,0x120020910510,0x2003fded0d817d5d02f9b6d0c3d9bec09362c849d408563f000f25e09b0015b3e94034dac00229f9400e),(4,0x520420320220,0x9b000833e29b48be59d1d2228ff5076f8b23a428a3d9e60a08c8813db009d01bec1136ede),(4,0x230130030920,0xc04ccb601e6db47ca5321b6cb5257ea0cc3c71801d8643130c0529a80a603bff802975cd103cdfa2a),(4,0x930530430330,0xdb23601e4b9056100003e4f318601db6ff40a88c5dd1cfd0e30468cd8001dbdf5507f300011fabeae),(4,0x340240140040,0x202bce00617d0460b6fdc04a6878a8d1c436dbd443fa0017ce9e406e33b0c9b64d45a),(4,0x50940540440,0x2376031b906e897b0063dd0fdf36b53370007d2e82e6025f26d1d360072b7dcdb6d8221b01c998004e7e50298503e00e02e1062),(4,0x450350250150,0x265066b6ce9c3721ba600cc0e42561aa6b47e9b6dcc1c436811936e021b26),(4,0x180080950550,0x18251f004b1af8964e4002b8bdbe66c00abcfd9b0806f306511d80241a22065801fae946ca91e6501a),(4,0x580480380280,0x402694d4342bc7432560d41b49cc0b7431b6015af1b41c880fcc17051ec5a4a604a6d3df3010edda0a),(4,0x101001980880,0x36fcc9d9ec00a6e7a12217f418c1174af6808680e00ffda4186dca2304a0c9e),(4,0x501401301201,0x36f8af3814739c26c691960010f2e40191b68c8cdbbc584026c0560f78e6084fdbc36dea),(4,0x211111011901,0x2dd3d0c4c5022ce9e86536ac9fffe8548d81959360938000245f44db0005ecfa10afcdaa),(4,0x911511411311,0x40d9239078d5ebe026b2d15363ccefc00052fa0080503ed90206001393fcb20853002b1fe411f50db0005abff9a860006b3fb2),(4,0x321221121021,0xdb6436ff7098536cf3450060047dea283019ac7451030bfe9acc0347ea0c9013d674b6),(4,0x31921521421,0x110348438f435b002b367cdca0c08d3c0033ff4300576e8966c03e7ec00db624c1e5d86a6d452103614324ea02e),(4,0x431331231131,0xe411ff509940064629b711f9fde8b5002aec00455a80b4c0444d7b536a199b6050aaa7cdf6c1a3d1d83a),(4,0x141041931531,0x306d92db083e95362930b23a83786db6cd10dba609c9e649b6c120db16),(4,0x541441341241,0xdb60a0167f61f322d13b004586d156d8027ed7a4a100025de0000fc7988de33682300e73d309d7ec0a),(4,0x251151051941,0x36001decf8a106f43047b76027ab4b30240d60166c0a8e7dec4609b291efc20130805a0a),(4,0x951551451351,0x40040fb6010e9fc01892f8a4091f5f7c21177f801e89f61a9010bba1a10eab9cd8b286dead0121417a5a),(4,0x381281181081,0x4973807bbf21cb6c00bc6fa48cd007f480650c1275f9a30403bdb34906891b46),(4,0x981881581481,0x48360d0c436e536e4d82504f20cd2362de9b4d430d802605a87a529a3000362f11800660f4a6),(4,0x302202102002,0x9b6034af80220f208a40e4b72e404436260be69c9b24029fb34003a7d41530c0a2fc000ef3dcd805ce8f7ce),(4,0x12902502402,0x603863d2d6d8008b0de4901f3736cd410000a13f4882743b6197204db6804080fa19b6000529f8e),(4,0x412312212112,0x182abf6d4402a6fa1d4ca959ba8632005e7a87a27fe0043eb49155fb0c0002caf64d8001d41fa5060001427aa),(4,0x122022912512,0x1860002d1fc1807d3d86be60a38f600013fff1b0010978a6c0011579086db4421b0104131898f50a6),(4,0x522422322222,0x218069dc802db25637fd0e9808776100ad81ddb8006f5f45260373de6e64e4900061d27828c0099b4a6),(4,0x232132032922,0x1b001647e8d80010a3ec9b6d520db148db04e6adfe21e9ea687cb15d20d85beb3daa),(4,0x932532432332,0x1000a53db86c1b629033ebb0ec710e60f32e761c8d9668040beb790101a6c060b2682918e8d92),(4,0x342242142042,0x180de2d86e91b94881351ac8620cb5d85a2002fb9792a0869b6cc4f1da076),(4,0x52942542442,0x100a1d7b713868fde604c668ab0d207d3fb7a0b88c001b47fe6ca029b00818a7f6b014b1a22),(4,0x452352252152,0x80b0be8e200c7b4648f80e87e46c57758f906bd3009f5dc0089815a6d88db42d2005b6004529fd2),(4,0x182082952552,0x618e700565d12b623783d14cc04deec3092fd151098ce2bfdb8481f4786c00578f16),(4,0x582482382282,0xda00c8bd34e536e979f016bf6964d826a6bcc00c8434671d2b9ba663f0d800d434140e69fb16),(4,0x103003982882,0x14008beb50e580551ec98901b010c73b085b271587681118300581d102cdbcc189970192800041be4e),(4,0x503403303203,0x194e80119769a85b3f80e9eb6f379100436dba7321abd8000575f9a218743e68a6c055ec5ff48296f80217e000133e8ad2c7c80d92),(4,0x213113013903,0x62018e72600ebeb000227e66e6d988d65c20d3600212f6ae200e79dc2c43020a1682a6cefb1e3a828841a168e6056),(4,0x913513413313,0x2836513a10e845a02f6c326402e7e6b00b60279d8402880225b080da3749b0551a3a3c8d9a),(4,0x323223123023,0x118a3b47d15ed98083c002ff98416e6c0585a68c4cde40017afdea97d6f9b1002e6688f9809fbd91435802),(4,0x33923523423,0x4183f1945a00127c9ee9b666a0348f3a1cb30a9bc00a37423678f3c00992ec0a740a00e988d19ad801136f93e),(4,0x433333233133,0xdb66b80074247fd0ae5805e7a036c1233c0039e74728663c04afe43121b6c9a504a9b9012211c87ee),(4,0x143043933533,0x108cdc019c7a1cc304c5c5b002ad69a6db330f4ce003c5d41193a5400953de1366),(4,0x543443343243,0x1833ad493494c0c6a6edd0af01002e4da7b3303e9f000878f643f5f042683a20c3ef60099056d8a),(4,0x253153053943,0x306c002affeca180020f3f2798014bf4388d8dc22fa822db05fb61a01ee592c00671f204650e08c000fefaa),(4,0x953553453353,0xd8a05200d3ad7c24000685f6617c36019b001482fb0e59c001eecfaa9900c317ca974356),(4,0x383283183083,0x9b6ccc2f5dd018d7fe001efdecd20001c9ffa12770081c71f491b67302f1ab4d480b9638004ae7416),(4,0x983883583483,0x4601297610409b26c397368150f9ea86d93014699ec0a0a2d11b649aa),(4,0x304204104004,0x60c0027ef93481280214e806c001ce3f1e6c089fa83940813dcb36c0007dbf24dd2),(4,0x14904504404,0x91b1b3e329a2120d5d1407db67e4314300dabba190f9f5062406f3dc0536df0200557ce00041a69ee),(4,0x414314214114,0xd801763a11b0041cfb34c74c7a30935f3c66c000584fb2c2db7003a7e42936c003047b4364f6),(4,0x124024914514,0xc1337396c0f9bdb44c03a47581d2002314fbaa8119a53e866c03077680150c025e5d348c0745a3f6),(4,0x524424324224,0x4d3287e0004497f536100cfb447c98002d65e0c806f66001511a23204ec4743148707280ed802c99053b6daa),(4,0x234134034924,0x3600653c81aa001287a154db232387d36db130618da015301871a01b6de2),(4,0x934534434334,0x1b78ac8db9c88037cfb066c00210cf43c260406a1cc804f5d0cda0bfce0007dba6271e4de70001606846c067aba12),(4,0x344244144044,0x136c00051ef24c7b91850c9a01b710622e845300e5da6a84c5768c511b662800c0bed9a),(4,0x54944544444,0x4817af6dc831b6060da233080a60054bd00501e920f78e9883b73114180205dad0128027af3966dd2),(4,0x454354254154,0x286dbb66fc3024db48960d74a69808f9fa79b19ccefa2906ad9000424fb087c7387186dcd0340223d9d862),(4,0x184084954554,0x58004d3e7e8b22a30600028f7c010001d987d9b100f4970006c6d8a5d03469802cad24da095bcdba7a),(4,0x584484384284,0x2860128274b26d930477cb00d6d8fd527444d57d38006f1a0340005a87dd91c2a3aa6e8c520d501fa72),(4,0x105005984884,0x130360073cbd010305e373ee51800044df236db9446ada6262e82440187e8c0da7bc57412),(4,0x505405305205,0x1b6c1b60917c6fc26d918b3b721c26508736db32746df2),(4,0x215115015905,0x9c0071c036004c7d1b24daadb00038e7d93a19553f08348098af6115cfcdb72b6004a1d19e),(4,0x915515415315,0xd9945cb4d141b080924f6099191e1b04351b609983f02e410618a09c3681bd36cc47139fa),(4,0x325225125025,0x3182518003b9d0dfb2346440330bf6196d801849eed30eb43db221d246c037960009f5a01b006886792),(4,0x35925525425,0x303d33940c201a22d09c8c007eb4c4d8a61824c83d102001e9bd439e1e9b464d0db86),(4,0x435335235135,0x308291cedd6045801795ed5f60905800ff68f0c10ae9ee1c2180a86fdbadb768a0c040a35f8401b1643d6),(4,0x145045935535,0x1810e39015b0ac1b84149418ef237395b3bbb35d0c84002209a02ca149004d75e9051a00a7ac6e1ee),(4,0x545445345245,0xdb311e250d8ac364653650848c12c0d89b005873a22),(4,0x255155055945,0x195d8600b87d824d886357d109b6db4460d9b08009a67082046d91d7b51d1dc8c9fac57c84180a8ba7a),(4,0x955555455355,0x1424e989d205209920c000c23454d802177402d8098ffb70981a03a11236000e49793f0c000e9b5f74c0f2fed00a),(4,0x385285185085,0xa0db2208e980234d814db600ebe5ff4454988fe8da82b9802903ec1880030ff6236002d9fd9a),(4,0x985885585485,0xd804fad312c16c98f69a5d8a5b76901800c0047fb0694000e2abf28923d41ea),(4,0x307207107007,0x10c01cb794046051bd802647f76001a1fa296040af62ca0d800369f548da26e801d36acd2c81ecf3dd2),(4,0x907707507407,0x6c7f053631c2bafdb479b65965da813b9b2e07c7a310c01d386902b6c2458650031fde86dcc0fd9cd82),(4,0x317217117017,0xc180d4aba11b6d8007ea7e69b6c880234d6057a41b72b74146e7e8d9a20257f40000927dc8c07a077096),(4,0x917717517417,0x50f0db7a8a0600117bf613910c0184be815a36f110c6eb47ce8a30704e1052),(4,0x327227127027,0x1b011f3db64237c9b6e5b7e88f23629b60263f21ab06db6e9400455ed9b037578001547b2),(4,0x927727527427,0x79003ed79a21366c8bbd83bd9e9a78aebd0019bb3d136da0549f0016ffca6da380a13d9a),(4,0x337237137037,0x2836cc4009d9efc1905689a365b689007697b976c1620e874d1864891ba05500022f1f56),(4,0x937737537437,0x5820ac1d20002ead8248001bf791b03977d29936265cd6d0001493dda0d415a411941c2),(4,0x347247147047,0x998e92680db6f50dab802d3e41d607e9e629300b5abe6b6cdf36900686d82),(4,0x947747547447,0xdb000e7de82c00060a4fa26c0126af8983ba0e6acd95f1e5d04b2255e6ac9801e1bda980e1ef60e),(4,0x357257157057,0xf6b628019a89c858c3f730127694c84e1cd8196edc859c5cb9b000557a7ba1fe6c022b5af436de2),(4,0x957757557457,0x9a9c8347060d60081cc2004a0077e1d026c5f275d088a0c10e6b5824dad39ba87b36dc1b00033ff76),(4,0x377277177077,0xc029d6a146db7ec8004eba3b640db5a68c8d21cd9136dd3640028e8a277701463b0e6),(4,0x977777577477,0x1f8d1be36c0d4ef7d114db030e1b7bd8003edd0d268b03127a0a200c1559eac868c8271bf306),(4,0x387287187087,0x23321a0342defb01f64168c6c01993a5a6db85b6c13183b1de6437ae),(4,0x887787587487,0xb0ae6c6c5dd41e834d0ba1add3cdb3333173044361ca15d04e3ca6b0001f2c1f0981a878408b0db36),(1,0x987,0x36c002bd4f050d83523c7472)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g20ok : ∀ e ∈ c10g20, c10valid e = true := c10good c10g20
set_option maxRecDepth 50000 in
def c10rows : List ExplicitEntry := ((((c10g0 ++ c10g1) ++ (c10g2 ++ (c10g3 ++ c10g4))) ++ ((c10g5 ++ c10g6) ++ (c10g7 ++ (c10g8 ++ c10g9)))) ++ (((c10g10 ++ c10g11) ++ (c10g12 ++ (c10g13 ++ c10g14))) ++ ((c10g15 ++ (c10g16 ++ c10g17)) ++ (c10g18 ++ (c10g19 ++ c10g20)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 19)
    (selected : c10mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1)
    (hrange : 2533200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6000010) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=9) (cut:=7) (depth:=3)
    (prefMode:=c10pref) (by decide) c10rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c10g0ok c10g1ok) (goodAppend c10g2ok (goodAppend c10g3ok c10g4ok))) (goodAppend (goodAppend c10g5ok c10g6ok) (goodAppend c10g7ok (goodAppend c10g8ok c10g9ok)))) (goodAppend (goodAppend (goodAppend c10g10ok c10g11ok) (goodAppend c10g12ok (goodAppend c10g13ok c10g14ok))) (goodAppend (goodAppend c10g15ok (goodAppend c10g16ok c10g17ok)) (goodAppend c10g18ok (goodAppend c10g19ok c10g20ok))))) hp hl selected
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
      have hb₁ : 2533200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 6000010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2533200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 6000010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2533200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 6000010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2533200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 6000010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2533200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 6000010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2533200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 6000010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2533200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6000010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2533200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6000010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2533200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6000010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2533200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6000010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using hcount) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H4_R1_H2_R1.H2 := CryptPrime.PacketNew.excluded
