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
def c1pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (6000010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6500000))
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
    (hrange : 6000010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 6500000) : p ∈ ([] : List Nat) := by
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
def c2pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (6000010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6500000))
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
    (hrange : 6000010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 6500000) : p ∈ ([] : List Nat) := by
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
def c3pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (6000010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6500000))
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
    (hrange : 6000010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 6500000) : p ∈ ([] : List Nat) := by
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
def c4pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (6000010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6500000))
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
    (hrange : 6000010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 6500000) : p ∈ ([] : List Nat) := by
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
def c5pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (6000010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6500000))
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
    (hrange : 6000010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 6500000) : p ∈ ([] : List Nat) := by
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
def c6pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (6000010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6500000))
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
    (hrange : 6000010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 6500000) : p ∈ ([] : List Nat) := by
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
def c7pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (6000010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6500000))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(3671552,[]),(3782144,[]),(3687936,[]),(3819008,[]),(3671680,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(3737216,[]),(3679872,[]),(3745408,[]),(3782272,[]),(3688064,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(3753600,[]),(3819136,[]),(3670024,[]),(3706888,[]),(3686408,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(3817480,[]),(3703304,[]),(3674632,[]),(3719688,[]),(3704328,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(3769864,[]),(3675656,[]),(3683848,[]),(3720712,[]),(3786248,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(3702856,[]),(3674184,[]),(3719240,[]),(3670600,[]),(3707464,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(3686984,[]),(3818056,[]),(3671624,[]),(3708488,[]),(3774024,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(3716680,[]),(3782216,[]),(3688008,[]),(3819080,[]),(3670152,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(3735688,[]),(3707016,[]),(3678344,[]),(3743880,[]),(3686536,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List ExplicitEntry := [(3752072,[]),(3817608,[]),(3703432,[]),(3674760,[]),(3740296,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
abbrev c7g10 : List ExplicitEntry := [(3711624,[]),(3719816,[]),(3671176,[]),(3736712,[]),(3708040,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g10ok : ∀ e ∈ c7g10, c7valid e = true := c7good c7g10
abbrev c7g11 : List ExplicitEntry := [(3679368,[]),(3744904,[]),(3687560,[]),(3753096,[]),(3818632,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g11ok : ∀ e ∈ c7g11, c7valid e = true := c7good c7g11
abbrev c7g12 : List ExplicitEntry := [(3704456,[]),(3769992,[]),(3675784,[]),(3741320,[]),(3712648,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g12ok : ∀ e ∈ c7g12, c7valid e = true := c7good c7g12
abbrev c7g13 : List ExplicitEntry := [(3778184,[]),(3683976,[]),(3749512,[]),(3720840,[(1,0x0,0x46dd23a)]),(3786376,[(1,0x0,0x1360db16)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g13ok : ∀ e ∈ c7g13, c7valid e = true := c7good c7g13
set_option maxRecDepth 50000 in
def c7rows : List ExplicitEntry := (((c7g0 ++ (c7g1 ++ c7g2)) ++ ((c7g3 ++ c7g4) ++ (c7g5 ++ c7g6))) ++ ((c7g7 ++ (c7g8 ++ c7g9)) ++ ((c7g10 ++ c7g11) ++ (c7g12 ++ c7g13))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 13)
    (selected : c7mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1)
    (hrange : 6000010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6500000) : p ∈ ([] : List Nat) := by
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

def c8mode (k : ℕ) : Bool := decide (6 ≤ k)
def c8pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (6000010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6500000))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(3671552,[]),(3782144,[]),(3687936,[]),(3819008,[]),(3671680,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(3737216,[]),(3679872,[]),(3745408,[]),(3782272,[]),(3688064,[(1,0x7,0x1364a41b66)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(3753600,[(1,0x7,0x8a5d00048c7c322a)]),(3819136,[(1,0x7,0x69d43607a575a)]),(3670024,[]),(3706888,[]),(3686408,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(3817480,[]),(3703304,[]),(3674632,[]),(3719688,[]),(3704328,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(3769864,[]),(3675656,[]),(3683848,[]),(3720712,[(1,0x7,0x4c4d804d3fea)]),(3786248,[(1,0x7,0x2807cfb81983b3a702)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(3702856,[]),(3674184,[]),(3719240,[]),(3670600,[]),(3707464,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(3686984,[]),(3818056,[]),(3671624,[]),(3708488,[]),(3774024,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(3716680,[]),(3782216,[]),(3688008,[(1,0x7,0xd3df984106192)]),(3819080,[(1,0x7,0x8db76a0387b5006)]),(3670152,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(3735688,[]),(3707016,[]),(3678344,[]),(3743880,[]),(3686536,[(1,0x7,0x21b330ac4e1012)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List ExplicitEntry := [(3752072,[(1,0x7,0xdba407faec5a)]),(3817608,[(1,0x7,0x647f47a18db16)]),(3703432,[]),(3674760,[]),(3740296,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
abbrev c8g10 : List ExplicitEntry := [(3711624,[]),(3719816,[(1,0x7,0xc353e503069ed1da)]),(3671176,[]),(3736712,[]),(3708040,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g10ok : ∀ e ∈ c8g10, c8valid e = true := c8good c8g10
abbrev c8g11 : List ExplicitEntry := [(3679368,[]),(3744904,[]),(3687560,[(1,0x7,0x6c373dd04b01a)]),(3753096,[(1,0x7,0x487609e80600425a80a)]),(3818632,[(1,0x7,0x40c6016ffc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g11ok : ∀ e ∈ c8g11, c8valid e = true := c8good c8g11
abbrev c8g12 : List ExplicitEntry := [(3704456,[(1,0x7,0x302040dea)]),(3769992,[(1,0x7,0x240d18c1f39a72)]),(3675784,[(1,0x7,0x6d926d92)]),(3741320,[(1,0x7,0x32810b3fa62)]),(3712648,[(1,0x7,0x36e0425a02)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g12ok : ∀ e ∈ c8g12, c8valid e = true := c8good c8g12
abbrev c8g13 : List ExplicitEntry := [(3778184,[(1,0x7,0x36a3562fdc68ce)]),(3683976,[(1,0x7,0x2601bcbe56408ee1022)]),(3749512,[(1,0x7,0x69c0c4ed182)]),(3720840,[(4,0x3210,0x62e7f8400705028983d4010df3a82220886d9c280d9980be4f26),(3,0x764,0x60576d41050b4dbd4d925a3c09834435802)]),(3786376,[(4,0x3210,0x6d891b2536283029480675bdb82011ccbd112c00ff4289d34c3608efa6a),(3,0x764,0xdb6c622dde8948dd9b7291b7640b056)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g13ok : ∀ e ∈ c8g13, c8valid e = true := c8good c8g13
set_option maxRecDepth 50000 in
def c8rows : List ExplicitEntry := (((c8g0 ++ (c8g1 ++ c8g2)) ++ ((c8g3 ++ c8g4) ++ (c8g5 ++ c8g6))) ++ ((c8g7 ++ (c8g8 ++ c8g9)) ++ ((c8g10 ++ c8g11) ++ (c8g12 ++ c8g13))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 15)
    (selected : c8mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1)
    (hrange : 6000010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6500000) : p ∈ ([] : List Nat) := by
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

def c9mode (k : ℕ) : Bool := decide (6 ≤ k)
def c9pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (6000010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6500000))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(3671552,[]),(3782144,[]),(3687936,[(1,0x87,0x182aafb6a46dda)]),(3819008,[(1,0x87,0x4600d58f66c7f7d1a2)]),(3671680,[(1,0x87,0x9801ae7b336daa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(3737216,[(1,0x87,0x60289ad1818268f8006d3ee08e)]),(3679872,[(1,0x87,0x303605d04b13db6003cfe06)]),(3745408,[(1,0x87,0x1b00088be16db56)]),(3782272,[(1,0x87,0xdb62df1af30841a72)]),(3688064,[(4,0x84838280,0x6dd10b1ab0031cf0334831805c8fa227bea0e080025dfc30eb9806b9cdbc215073cdb06),(4,0x37270786,0x43b257f3749a0ff80c00113f51b00216f069b566aa01a27b146de2),(4,0x87776747,0x5074d192059e94cdb00047cf40e8de68c403ff749b76f26cc612e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(3753600,[(4,0x84838280,0x30da26df2a1b00018f7933637a626c19dd7ee531444dea66c6351ef8960a1b2),(4,0x37270786,0xc1226fbc4824690100edc09141aa9b00dd87f2cc09ab8936fca0cc473ec02),(4,0x87776747,0x2806789be240017a5e2e6db910532f7db07236e9d81a026000727cce6c0ecc27ebb0d1a42)]),(3819136,[(4,0x84838280,0x200081ff85036001be4fd66d800c5afddd836001061f378324c0294e6a918bc9b70a338e0572eb1bef808e2d419a),(4,0x37270786,0x1c0da69e036c034afff536db5286f111b0800419f2e828eb467360015979a),(4,0x87776747,0x1862db001f67624d801443d5316efe626c083539e0a6fd6ca0cb6001fb5dc936ccd462)]),(3670024,[]),(3706888,[]),(3686408,[(1,0x87,0x12070092d33026db86)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(3817480,[(1,0x87,0x8c421aa)]),(3703304,[]),(3674632,[]),(3719688,[(1,0x87,0x1806947e460776f00059fc0e)]),(3704328,[(1,0x87,0x5033adf0b1f70e62e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(3769864,[(1,0x87,0x5d5f40d443c7400310ef76)]),(3675656,[(1,0x87,0x58303e307db272d762)]),(3683848,[(1,0x87,0x46deb6c01a87bb6)]),(3720712,[(4,0x84838180,0xdb76c103e460da30d56f5c282a8bc29b6e04031ef7231418086d92),(4,0x37170786,0x30c4db00187faa9b6000b7fc0c187fed8256917773c360076dee136d1edca),(4,0x87776747,0x31e467bcc07eb3fa46efb90000c1bd8d831e6dd2c400051bec41f99f7a80def5ff11a2)]),(3786248,[(4,0x84838180,0xcc10c316e77d0da43aa035d0661701f894c05179e01a3f8143066006f5fda),(4,0x37170786,0x50d802177b15b749b6d898935dac97cb84db769b6d8016ffba4c1316),(4,0x87776747,0x50d92bbb390a0dbb4d80300fddbd86dce00c47e14436440139d84009ac156dc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(3702856,[]),(3674184,[]),(3719240,[(1,0x87,0x10d89b08557680e)]),(3670600,[]),(3707464,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(3686984,[(1,0x87,0x13236daa)]),(3818056,[(1,0x87,0xdb336d92)]),(3671624,[(1,0x87,0x6d90a1ce)]),(3708488,[(1,0x87,0x16cf36efe2383c862)]),(3774024,[(1,0x87,0xc623e4355b011f5a812)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(3716680,[(1,0x87,0x980d08f626db06)]),(3782216,[(1,0x87,0x321a0fec56946500a)]),(3688008,[(4,0x84838180,0x8620cb7840a6283532481e6e84142510debcdba81013d3d47fc486),(4,0x37170786,0x6e053feb50830203db4178cd13d81a0b4d6690f50db218005fba0a209c30c6c1a),(4,0x87776747,0x1b6f9b0446a181fd8f40a6c7e436100228be8e36da26db3cc03841a842)]),(3819080,[(4,0x84838180,0x19049ff9d040acba0136055dd0c30dc26a10402c8e889b60c4717b46),(4,0x37170786,0xc0f400a374525de0755ce913ff9205981a769490255f50011b260384d8b6d8a),(4,0x87776747,0x82131f46c4adbc4e64fa4ba008d920c01fc4ea0cb0abffa00646dd982a8790d6)]),(3670152,[(1,0x87,0xdb710db06)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(3735688,[(1,0x87,0x20023a7eb43029b47456)]),(3707016,[(1,0x87,0x3086c9c206640037ffaa)]),(3678344,[(1,0x87,0x6c028be8c36da2)]),(3743880,[(1,0x87,0x10a34d1dcf3b6)]),(3686536,[(4,0x84828180,0xdb036c9120b2818323e8366c00245f632011ac1f21ae23d241ca),(4,0x27170786,0x3449868a6b88e8d4db523008cbfaa236416ce43148c0092fe2b6db16),(4,0x87776747,0x60f87615b609f2350a5b251413c46d4a0c0323626181ee2eb03a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List ExplicitEntry := [(3752072,[(4,0x84828180,0x270e002e4fa28466937cb6ed918eb10e8a10dda4c5436d92),(4,0x27170786,0x36dc0c7ac9029303bcd1130045cbf11199b6d531385fecc808a835096),(4,0x87776747,0x36dc2c05aa6105a3f190006e0fb9040dba472986fda6df1524601633c86a)]),(3817608,[(4,0x84828180,0x286de198648c36d8d3442189c576a064c54c1e467a1d8b586c02),(4,0x27170786,0x132818792d864c989b002acfcd6306e528148dbe36dfa),(4,0x87776747,0x6259909ca40e8e9b7733dde6c613654301267de26472e)]),(3703432,[(1,0x87,0xd803903f358508ce80e)]),(3674760,[(1,0x87,0x1606814c505a)]),(3740296,[(1,0x87,0x80605dc2095822bf406)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
abbrev c9g10 : List ExplicitEntry := [(3711624,[(1,0x87,0x1826b6481c61025a32)]),(3719816,[(4,0x84828180,0x2001117b08daa6c00758f36d8268b2cd60e264c3e4f0061278a86d2865de88e),(4,0x27170786,0x6c08ab4a413cdc0131fd0d1387983110555f741260f4dc831281411837bc0275e4249da),(4,0x87776747,0x449cdf9b1bba8ec2d1e36800140f8a400b1f5054d8116bba14c2383800ca750a61000c893d9a4aed032)]),(3671176,[(1,0x87,0x18352803263a82a)]),(3736712,[(1,0x87,0x6dcb3002b69eae)]),(3708040,[(1,0x87,0x1a8136de2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g10ok : ∀ e ∈ c9g10, c9valid e = true := c9good c9g10
abbrev c9g11 : List ExplicitEntry := [(3679368,[(1,0x87,0xc0929d18301e080dca)]),(3744904,[(1,0x87,0x2052a41ed569006)]),(3687560,[(4,0x84828180,0xdb2202c13444d9a7b9e843601f1ba1a80034ef70b4cd9b726da2),(4,0x27170786,0x30968da2d8d0bda0260071ce82a00b1fd8a4d025b001547ea6c0356d1855d811a65042),(4,0x87776747,0x1300c06de29862cdbc30f56c0092741720c9be00a71e853201973a4d887ac1d5fbc6)]),(3753096,[(4,0x84828180,0xc360027d7dcd60e8801968f85b013ccdea9810afefcc5f9f003bcca054c13b3741aca00e),(4,0x27170786,0x6d99b60c806e8c4db60908d6104246db9806dafb249c1b002693fde),(4,0x87776747,0x6db0643708500022e1e26db649d0159f2f60e6098ff21e8c3a36d8a)]),(3818632,[(4,0x84828180,0x6ce963ea086db066681880aa47d8226d8b6c12ead1804cb3c0d8097bc0011a7a2),(4,0x27170786,0x4f1d6926dbb441206300230348104d4d815b6ca09500049de89b6dfb200086cfc2),(4,0x87776747,0x9b56db6ec2c9d153e48d80813c01a4274099a269031818bf800ce5f6e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g11ok : ∀ e ∈ c9g11, c9valid e = true := c9good c9g11
abbrev c9g12 : List ExplicitEntry := [(3704456,[(4,0x83828180,0xa0faaad25607eb98a6c813caa7a33271df90a42181b6234ecea0ce81157b04dca),(4,0x27170786,0x86dc4025f83b0e49f33e7da06d5501eae5c842986b416889808c3a0a802ee6c2a),(4,0x87776737,0x81d0568e506dd2b2e6f8db7cb600443f86dd26c107ba518aae600469a3a)]),(3769992,[(4,0x83828180,0x7bba304103649b64ec4ecded8a6803cc00425d82b302e1cd4050c1b035872),(4,0x27170786,0x1b000c6de4b506886d0a19396836c0d801a7fe9286dc404db600935c832),(4,0x87776737,0x18135e7575e874db92ef6f304306e798e59c8129b03a1b9ee606d07b36)]),(3675784,[(4,0x83828180,0x136c58c07a10f1170368acdb6dc2601b7fb6289ced40d1012972e435306fed2cd80c9bde2),(4,0x27170786,0x143830e7cc0143ba122364a7de80982fe7a3553663e77cdfb4600226f9a),(4,0x87776737,0x60955ed8a40735f60998306b413012474c47297366cce8b004e2ea0ef13af3526de2)]),(3741320,[(4,0x83828180,0x80db00b99a13100221f762d468dd90586e43f70e6ce84c43100821a6a),(4,0x27170786,0xc3565a851bc5648f90d4200f0f7a12281d0a1fec4500c28fb54db66cf67edba),(4,0x87776737,0x420a8c1e8010d9a409c0834c9665eed140c0284d24a0d9b2724872)]),(3712648,[(4,0x83828180,0x65777ec4adb244014dfdc36dda6d987745d169ba727fae43211ca),(4,0x27170786,0x8c761b09ff3070ea1801d5f933423219a6db810679f2982db66e),(4,0x87776737,0x1b6cddb14d800d8bda9b6d932829894fbd82646a6dba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g12ok : ∀ e ∈ c9g12, c9valid e = true := c9good c9g12
abbrev c9g13 : List ExplicitEntry := [(3778184,[(4,0x83828180,0x36d1308c05e7cdcb36c8bb0e8488dbf328726da3941a),(4,0x27170786,0xc5c33a72185e8ee69a11894c4098d38d0107f7d2d94006f7d1c604cd3d9a),(4,0x87776737,0x362333a868c239b209fb9c91828aa7462434d6084836e110e96006ada851b76e)]),(3683976,[(4,0x83828180,0x6c001127a28dbb4db52222609848d6014ac1c02926849b78603087fb6),(4,0x27170786,0x464d1b0d5f3da6a6db8ad56016edd089867a27b61863c02fff50d63f5dd40d6dbd6),(4,0x87776737,0x858661042d89320d01341f019750f686db4421b6010f92351470fa05740a)]),(3749512,[(4,0x83828180,0x101cf3d14af9e015db404c082f1ac1660d69a726db24091b8331001577b04316),(4,0x27170786,0x554e418920d9246dba36d8319fd808bfa8318cd6ec131419039bfd15e),(4,0x87776737,0x10001cf9e0506d106f1ed8b3de068ea0420c0097b90766c0474d8a681f80618006db1390c7432)]),(3720840,[(4,0x30201000,0x3b1bcdf1a81c591ba04b34019f36a08602416929b72f4de7c201530042ef689b01e97fa2),(4,0x1806040,0x1808d360d12d11908c2b27a2a60a2ee9000c18d0ed7a39b04bded0dd2),(4,0x41312111,0x36ccc1f7b80099ba3a23000c5bfc481240356d016c1f4b7d9a8404f9f36dd2),(4,0x12028161,0x1b6d92d06bbce101a081b702081de75e8e8100941065b081136dfa4dd7a02),(4,0x62423222,0x80abcfcc4a0361ea5812084c536d8020b2f02370e1e0f476b01157b56),(4,0x23130382,0x40174ed04c683f8006bbe400cc04ffc869315042ef001d17e0949a6a6d20c4d8a),(4,0x83634333,0x1880aabcc1980b27609b0cb2688a8600101f8a1059600389d291836a62b9b9da),(4,0x34241404,0x31492e88b730b75cf5074db80bf79b24dc9b6093880cde6c2a),(4,0x6846444,0x31ec07fb61c40e2c9a87223005af780685a000b67d9be2016149f136d14a03066695e2a1b500e),(4,0x46362616,0xc2226b483310f941ca2787db2614116926db164dc886446),(4,0x17078666,0x1418fa7f3475868be505a78cda37080cd805e1d094daaa0db148db646d801091f4e),(4,0x67473727,0xd8084b4976c00d43d99364378d90c195a7c0179e94a16e801896d29e9b702c0222),(2,0x8777,0xd8070b6901950b98b3036f680c6db1a306)]),(3786376,[(4,0x30201000,0x30db136da28209d8266c588cd1b2c12e4b9004c4f7cd1461b62a14fee00216d4088db2),(4,0x1806040,0x720194c4d2560b57ed9391b6ed231e144f4849b27408ccfb35b6d446db2),(4,0x41312111,0x183b6f7c6dbd669b1b7e9941e28c8688dcac71abf2086),(4,0x12028161,0x83e2ce922d9f2430a06e4db709b62d81dc93a0196af43730159ee8f6),(4,0x62423222,0x1e6886742902177454dbc5384d89b6d9986da260a11ba42),(4,0x23130382,0x467402506643006fda3b231b9aad193e574324508187c900a561d0e39b38048765002),(4,0x83634333,0xac8d05b6c5c9b649b2661233b50b560da336db75818ada832),(4,0x34241404,0x1941ded81421b6c91b00173fb90023bf926d82db06611f60d200704fa3083bfb1a22),(4,0x6846444,0x236ec41bd0c123600176fa102225b1e91a8926df34d802309e06c313bdc2),(4,0x46362616,0x3b0f20cd3016ecda03a0dd16002e4e884542c2086203c4f68618cfd2dc84607d81b3276b21b2),(4,0x17078666,0x6db1306bb90c1f28005e7f9886d8265073008c7d9b2c0dba410b16506a),(4,0x67473727,0xa003a7f66a1804e05fa9a404c95b1fb86822c790e582901f414db6496016),(2,0x8777,0xc74e73436c005c9f14c1c27b8317a5e411e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g13ok : ∀ e ∈ c9g13, c9valid e = true := c9good c9g13
set_option maxRecDepth 50000 in
def c9rows : List ExplicitEntry := (((c9g0 ++ (c9g1 ++ c9g2)) ++ ((c9g3 ++ c9g4) ++ (c9g5 ++ c9g6))) ++ ((c9g7 ++ (c9g8 ++ c9g9)) ++ ((c9g10 ++ c9g11) ++ (c9g12 ++ c9g13))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 17)
    (selected : c9mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1)
    (hrange : 6000010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6500000) : p ∈ ([] : List Nat) := by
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

def c10mode (k : ℕ) : Bool := decide (6 ≤ k)
def c10pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (6000010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6500000))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(3671552,[(1,0x987,0x6c042cd4f78da80003be7ba)]),(3782144,[(1,0x987,0xa001a27683db00ad30fc2)]),(3687936,[(4,0x986984983980,0x20008759ec218081bbb04cd061fff80027acf412d80575fecd26d4d98032da8d40530173fb15e441f5e80a),(4,0x967947937907,0x6c8613092a73a27898be5dd8408051de74026404a85f47821801257c00015cbdd241800c346000059ff850000f3fd8a),(4,0x487387087977,0x306fe3001d75940c2800006a1f8261bb3c9d043a2930d8000ba9fd420446b41df284316df3c0019b9d1c9b66),(4,0x987887787687,0x309abd8397ab6a146c000757ec900996c0019e3a0c45046edce0002a6f454c91fe00511cd51fb5e1e4775ff966de866590dc2)]),(3819008,[(4,0x986984983980,0x6406dedb059866cdb6fd97d2c02d3f50c646004a8ff085c9ec180843e405360930b80021a740360050bf92),(4,0x967947937907,0x182feb00343ec21b000dc1f924e100366d79a6c9e2003437ec515d7b40dfad8fd7aba4adf452),(4,0x487387087977,0x6d8022517b526c0001fb7ba6db82bd0c04807d16e6c09fbd80000c8fd89b8646000565efc2abd182),(4,0x987887787687,0x2c9e6d8c36e90d07800c8d07b040058d34f66005fdd191b60351b72f16404e4dfddbb6de2)]),(3671680,[(4,0x986983982980,0x306de1b0001c4fcd040c02e7f00052bbf14914c0212d864c58f7ec16c4f5c2cf6338000263fd50004cfe048300479cf8a),(4,0x967937927907,0xd803f1e00002fdf076d9214155b3054db64d06d807c2f3f648db331ff3c83d446d888db16),(4,0x387287087977,0x9bc34a4e418000288f565b9ac00e35deb608563a6a6d80919fbd5905c88d874b54f136c604e2d866),(4,0x987887787687,0x21019503c000873ea36c0130743667a1445801919f848d8cf087618345b76f00a98b57a136651527ce9436d56c3a0787d92)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(3737216,[(4,0x986983982980,0x186db5093b46dfb36022c7cc24db002ccc101d3cc4bb801723b00d8178dcac8c2156f8003035d431219bf15fa18a),(4,0x967937927907,0x281b0227627e28d8b2b5c3fc19e298f78006123adb6e137201aec7f0000786eb0a85e055f7fd829ba23002c9297aa),(4,0x387287087977,0x30d8001169e66e38f3d5d08c180013f7fa186c9180002aafd34fe700f266ff54c565ae103a6db6000925800017ef8a),(4,0x987887787687,0x1b6c4455380122f2b9f64c07c3bb0e813023c874900ea5c5e2646ca870128adda1ae63adc573a)]),(3679872,[(4,0x986983982980,0x1b001be7d8181041b9842a0a651800ed9e036c0000b57c536dcdb00276f3c9303e9f002f7f00008eff618014bb321e2),(4,0x967937927907,0x4c16626f626cc01c48f570340617f6e0c02bf3ed54c00093cf0341b844fee800477e8606c1e54ed41e2),(4,0x387287087977,0x6346380195696cd82edb403c510000a07c99800028df86795d6ee3640531400000adaf1646e9a0c034958f56),(4,0x987887787687,0x10db436c02693ddf6c506dfb6db319060425c002287af62343403d691f321b7cb0e9464366)]),(3745408,[(4,0x986983982980,0x26c00088be550002727f68943706d9a165739646ed9b60ba5ef382003b1180001c4f82),(4,0x967937927907,0x402c0224d1828c474170008243bd16ae803a67a4903db5a0003608f826c016c7fb1008c9fb14dbd300712e0001996c02),(4,0x387287087977,0x143e58571f800c2e72a50027df80082acfbb2e03048205700474d1018a89f9b80fd99b60da03e0ab5e48af3a7a),(4,0x987887787687,0x320beba189b68047d83b536e983f4e40001f6f78330356c009030c0e74629760024a7953009d7d99b010a117a2)]),(3782272,[(4,0x986983982980,0x13105dec87cd80a5be0007b3d1ca2836c5b001a043c936db10800cd0600027ee64c43706c02bbbc0002b0752),(4,0x967937927907,0xb06d9160dfa605008721b60d966fbb61021a0c5f80f624c2921c00317e24404b0595f84603759fdaa),(4,0x387287087977,0x284d8005ee2cf99b206387763e4090168c0db05327a76a6d8034e0f736da34c0b2587d92db60024e5fa2),(4,0x987887787687,0x18300e1d800301f3b30008717e8a6c00b57000297d80207a3cfdb230d806ff27c56132d80299e8c88c42a37f20d4c868e67bdc6e)]),(3688064,[(4,0x940930920900,0xda3135fc372296fe60000ebef1461b62dd19d4cc600187abb10d0b83b900002cedf2232334201b0db01ecd819d6fc0002c2bdde),(4,0x380280080960,0x1b13379c002312d804ab3cb01cb03fd3651212300003fbb811862cf959b09bb9f42a9b46671d18055ea7bc72586c00be79da),(4,0x980880680480,0xd94543b800098571183703ed9ba6003156ff35b60006139eacc1f6327b7ab00947ffa33732db337c0000bcf61d2c9fe02b2d1f56),(4,0x942932922902,0x30ca699000003f0f636d924d8032ef1f93c80163aff54e809aa69efe1d041037433055c79a39e20f2182),(4,0x382282082962,0x8003463f4d0f1d480e44672d0005db800081fd888c00012b9e4203fd22891be000263e8a2cff105727cdf3a5dbcc02f10781b606a6a8fa2),(4,0x982882682482,0x4c051dbde84372e6c1fa5800db79811438446c47d91e0000b97819b00222f609c1f2f6e94c0430b00256741a),(4,0x943933923903,0xdb0004ad7b186bbb219b186f988409d0c66129b6c00117fd56c2b6f817ba21b000032df630bc439f2),(4,0x383283083963,0x4116f5800bf9f30831c5be000263f9320800004b1f8e60764001751ff2d844e7b6e5b60fd22fb9530201f70c5b60007f7f86),(4,0x983883683483,0x1b600289e3f536c397fbbf46250016af805ac55e44d8a7030b7768eb676d017526dd3edb46),(4,0x944934924904,0x634efc00527e4316801b80ec7140013d9ed9210491bf73a10c01625d8283006d1700012dee27252f98524373fc4c5082c003eef1a),(4,0x384284084964,0x9803641c0054a729b621073cc900963db08013ba3ed191b40006241ee184b8007c5fed9436cc4300011d3d9a),(4,0x984884684484,0x3600152af230c0145743e500003707f89b54da1b9940600004cfb0e4d91e8843bd9b4e500128f2a),(4,0x946936926906,0x191891022927f5268d1ba33001c99aef4c0701907fc1383000246f78aa5d68c9a80492097ec46d8a),(4,0x386286086966,0x313dd700011b7c8d430481d90c00ac1ee6c0270fc0001f3f926c0149f09b60a60a3a5f8000159743c69fe0002c47e2),(4,0x986886686486,0x1008c788c02e1fa1a33003c6f764400222e770d4d808296fbd518082e7800008c7c920076b63c446dea),(4,0x407307207007,0x2b77a18a34da60020de8a62366db281577000144fcc0d5850afda18005a29c6fa51d800953db33605f4c3f03607fed800001fb792),(4,0x27907707607,0xd82256300056e1cc30a193b558b856dbc1409923000410f64836e11d63b0003c71e2200452f000019e7aa),(4,0x627427327227,0xda09b7d0ec8dbe66c06ebfee04301eeea9fe9c2f0131e00120713900097b46446e0d800f87dfa),(4,0x237037927727,0x6d8004e7fbe4a08a442b80008c7859b6c1404fce45b1f2e95a3d7e35af012318000e1390db601c0dabd910d019e8c3842b7700469c8e),(4,0x737637437337,0x311c4b000829800015df1a920cc96c6dc4c5bdf3626db649b0212cc6f730fbdf0022853f826db6e1fa06001147e8fe),(4,0x347247047937,0x360495f00020df7aedb103728102d8c4506cd9438e80001093e6fb6c012b179321009279f85cd8de4dcc4db6dd2),(4,0x947747647447,0x6c047927f92007e9e06d80e4ad479260298787c3280000d9bd910275f000aefc19b407b461800030fef75020c3802ee72a),(4,0x467367267067,0x9801cf27c24a4f6d8a61b8a07b6a6462cc57d79a9b0ae6effadd886dc2a00fb1780015df9a),(4,0x77967767667,0x36de2dd0c3dc378003d8be54d80bb07b436db24c36c004965f63c50e0001977dda140c25b5fd8f58503fc00133f82),(4,0x677477377277,0x1b001067b636c043cfdff49b60003a5be25fafc00773c0000d55f648db602ef7fe6a0868cd80017efb46181f8138eb7dd2),(4,0x287087977777,0x1a81f38253cccc8cd9b0428f29a30a30015279c29bb63cff6daa6c514bf7d66db46),(4,0x787687487387,0x11b08e7dce3541a862e60a4870b727b4580163570a600c1b81220e39ad35227e012c4e8c5b0b71da83a6),(2,0x987887,0x8c0213c7b9b6a3a38e8491bdb42d47a6f21b6d9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(3753600,[(4,0x940930920900,0x1b000631ffaa6d852e578d303139eec8c000887c59c4acdaf439186c92035c9c002033da6db86),(4,0x380280080960,0x120c00b0e60000b11fc21b64c3139a523ced8002526000191f8ba860010b1ec46db62986d0233f07996c1fe0f0001bdf3a),(4,0x980880680480,0x200953c0297f1df06e496d5d0c1201b778bf49b5736e8da0c2dc7800072be6630c00009ebeaed919f7f61ea),(4,0x942932922902,0x8c0a5ca60000a37a9360d17e7000048ee8447c9b019ae63f29b000defd09060026af74f1000263f36c108e92ff2),(4,0x382282082962,0x4c00a049f45b01d47b9e07f9b6ccd801ab1b1c9b64224174b08ba120001eeffe68003660bf06),(4,0x982882682482,0x8d875480ddcb6db749869e3981b00f2c79f64980591610395b6000f17fd36c06975b9118000849f56),(4,0x943933923903,0x42367c01e686181d0560019326c221000f6ab81ed806006be130c045ef884032327fa24df904ca86000d85b822),(4,0x383283083963,0x6db926e9109b410ca0c591800f09c000143fd882f180165b8920b27e00579c86aa86087743fb36),(4,0x983883683483,0x8009be2f1581f6f802c46fc54c3bd0f21a043122054cf9a44d9d1ab60028e3dbb3218fe6fe002e4d5c6b0926bedc2),(4,0x944934924904,0x1181f77fd08c179fc00424e0000a67fc9b6dbd4db54c03a5f6ab6c0a7aabdaa468d6203cf73986bbfa72),(4,0x384284084964,0x6176cb80027879c4a9d0f5cc830f4000664bcd6c00b4be34da3deeb000100bb1127de1af43c3fc4610117803a2cc873067b46),(4,0x984884684484,0x6dbe12c9e000e16f5530001b67814004053db0490600103def150fd576003f40750878401a5e543c94c00216f06),(4,0x946936926906,0x1a0db76c099c5af660ce5cccdb027bf7a6c007e1efcd8060ef8000093be9c3001d056e0cdb625dd2e000292702),(4,0x386286086966,0x10db6e54000b8efdd36b845d8002073bc8c5c8dd0136074436bf436d01ac85c71b9b0076f35f436d9a),(4,0x986886686486,0xa1802e3cde030049f7c0000f43e88a23906057d10d3c2616c374c6ce01bec008cda048373d44300009f5f26),(4,0x407307207007,0x26c88ca9541dcc8d82db78d3600fdaff65b00fa041f973003a5f0001168fc8c1a896),(4,0x27907707607,0xc000b17ff81b60abe4ffc1e6023a71b5002432785118000b93ee1d0c13eace0000c73b0c986c000fa13d5b0529e003f337c2),(4,0x627427327227,0x1b60003303d0906f1118f5b6f2ac0fa7e0057ebef34db6cc59c63a2d361132afbd316a6c009d980008bfd80ba181ff1b8000888772),(4,0x237037927727,0x13afb01a87e1f26dd39b60002e5fe5aee8d92114b40723f28ff1b00903b813016fe8ccc531ee0f52),(4,0x737637437337,0x1b453def30000943c6434bc68c50c00045a7e820157273f666b07e0000ec0fbad800808bd1307e1ccc3036d82),(4,0x347247047937,0x30a279c4de9b0173e4364e4a9cd81ca227ee87e3d80d2fbeb7245d184b2f2cbf04002f84f773500f4e67430581ec2544adc8e),(4,0x947747647447,0x236274d13a4a00026e3df89b78a012768d8bc9fa71bb6eda374c0133f63b0b66fe0001253eae),(4,0x467367267067,0x4300100be06012b380157b466a61ac33cc964b630dc28db3990076ef3000062bd26d8a),(4,0x77967767667,0xf125f176b47e7218a6d98d0a1c0000eab98a16051ae44d800a06df136000acbf588400152ffe0420d6bf3df2),(4,0x677477377277,0x20012e2be13184250c05c1b7bed98554f00f8fc3d518604dbdfda6db34ce35b6f443467c7123ec12),(4,0x287087977777,0xc1d168d824001495be991b01d67d9f89b62941b003e9fdb6013b360002057b0a49060261c33025b4d58f0032afe26),(4,0x787687487387,0x1364604d9e001fdf033d8a8fe83c66c2bbbd86e84000c77ee443608b33de83a6c4428bc00030bf50801a178005acbde2),(2,0x987887,0x1302193f30f4a37a0019e51fb500947c000f80bfa60e2198316)]),(3819136,[(4,0x940930920900,0x13600085a7d1d81a2ac0011ff4a6800112afe0c03066e24c8f9b72b02a93c000d0b95c20001e243e1295e40030acf9a),(4,0x380280080960,0x1b76301758f00560cff49b0044ffc0000805e4d060db6000281e24c300617c4815dfb6888003b2c7fb3595bc0195b90d5e),(4,0x980880680480,0x67980ff7378b280c0de300178f1a5336cd7e5fc000267d816200214fb000052ff4983b7b800a9ee930385f800bd1742210c049dfaf624ae809f50d1da),(4,0x942932922902,0x860a705b4136daa6db6690bff8960bf721b67286002451efc5b6e12007ede778181cb32192),(4,0x382282082962,0x308d5de36c180274d3ed3082c60058cf09b629b9034dab3d108c0b4fa00000a39e8981967f000365ff0430fcbf000d75782),(4,0x982882682482,0x1b002794789a801e8433a16c060df31360d7fdc3e934057396437250c29a23c0003a7fa510ced697311830e8a5772),(4,0x943933923903,0x1b4cb6dd236c019e75a4301aa33fc110c5dd005b860d8d48063fcc000688728332d418a),(4,0x383283083963,0x6080fedf1368e600cf3dbb180098c34f698e73be000adae26db043932cc090947b074b6c00eb7e4e),(4,0x983883683483,0x46000b57c8d0e828300037ee448006779fc440bd6460002b2e466d8bb730be191bc4941819e67da18300cd67fa6),(4,0x944934924904,0x26003f834f15b00021778390027870001a9f94c193aec0150d8002f4bed5e07cfdcd0df426000ab5ce4841517c75d886),(4,0x384284084964,0x1b07f62bf68806df800abbc0000c83fec0ff36a0547fdaf99b0277fe7ba10d803fa69e8b6db6c51214819ea615f47464e),(4,0x984884684484,0x1c13d03003167f436d9a620a18039c3000084bb423d61037a9b01536d295747bd10cc4fad41f26bbcdaa),(4,0x946936926906,0xdb00005aa7ba8c052a58000c61d1ac761d86c000949f00802d1e007eb21b15a0d8004a4f786c010478d2399534a70003455d0cb65da85c000649c83a),(4,0x386286086966,0x1b6008097f7a605cdfda3cdd01c00be64988729b12509800266d244aae6db14756f61a0584fa8228478df72),(4,0x986886686486,0x49bf60000173fc988629d930001104e148db06ea61ca30c2ff81c00039be844280d3981a4286d8010463cd8c301763abc991d3f00209fb2),(4,0x407307207007,0x1b0005027c89b348db6d891a350ea2f2bc200018dffe2c2b77dfa6c009d6bd0527e4000150bdf2),(4,0x27907707607,0x2001effdc180833dab9b6001d87b40301b84c07ce6000a75c86db7acc06773485b6db16),(4,0x627427327227,0x13010207820661c4050e219e49b5c864f3a4dab3b82e98a86077ebc001070ff0e2180cceabf6a88c2b7891ce6a0645bf800128e8cde),(4,0x237037927727,0x6da2179f3c4db6640002eefcd36a0f21b8e90edb648a0df136dda),(4,0x737637437337,0x6c5286b800092fde30005dbd4e2003503c0002b2f914100002557827ad3eb800567d1de8db6f191b6c6da1db821aec72),(4,0x347247047937,0xb063c4dfb06c61b270f1b98a6000411f366d80107d1fea867a010dd529e6cd803106e022c0dba),(4,0x947747647447,0x2ed6e70642205199c6f986001c727e181ca3c08c101786dfa1c8032c9e16460794fdbe36d9a),(4,0x467367267067,0x727a0075b6dff1c0fa73000939d0136c00051c78b6180694d4f566c00577ea6dd246181f4e8682007d73da2),(4,0x77967767667,0x6c06697d10b601131f6084a3f34660b03eddb36c0051b5bd832065b9d0f1205f73c001257956c003c2eff2),(4,0x677477377277,0x13008830fa98d01fd0980a85e00124a7f520035bfe4925f80a1746c4db001d49cfe4db56d376),(4,0x287087977777,0x4011a8f6d046cdcc0afcb001dcf7ac1e0f218a69c90a351803074e97cc05cbeda1b60000461f26),(4,0x787687487387,0x1737c025371adb74941b9183009e138530ea023ed8b4bfbc011bb98a63a0bafbc5003b7b8000a486c12),(2,0x987887,0x1b600113fead811506000663d8e49b00fa1d0a6d8a)]),(3670024,[(1,0x987,0x36c0384f3c5b600022b7ea)]),(3706888,[(1,0x987,0x1900733e389b6c0004ebfb2)]),(3686408,[(4,0x986984981980,0x99c017d41f1cad257396681b009fbf59b603b1d2a660ca8300ac926c12db6d9a6d8001e7f8a8c012e57dc2),(4,0x967947917907,0x9b621ccd7ce46d86af729b12901127a357e50600d16cfd390ce7011e2ecf135835490618bcbcc1046da2),(4,0x487187087977,0x1fad1c1b60187c5f66982fef368609bd6001bcf95cda4344fa2982d7b9ba9800c587c1b87d5ffad816),(4,0x987887787687,0x4600080fe920db0196c97c51800461cf718110fe8db07e6c2de6b80007fba08c3bebdd34c49ca)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(3817480,[(4,0x986984981980,0x133026019f700085dc4a8623e25f43810db00007fbcd360faa65eccf06d0572210c002c0faaa0d50f3e68e),(4,0x967947917907,0x6801087b0cec378db8327986bdfc0013d9fa7047f83dacd4f84000065df674813a23ec3a2008f2733230054d7db2),(4,0x487187087977,0x881b4ed43a161cde7dea2089ce49b161541ed888600573f6898062778000342f7241b2),(4,0x987887787687,0xc4eff506a90c0c055fce9b005989ee17cf368937eb600287f92a02f00f59000ec8f82)]),(3703304,[(1,0x987,0x6020dd8f686dd2)]),(3674632,[(1,0x987,0x6453651413fe86)]),(3719688,[(4,0x986984981980,0x20174600953a28db00019edf0b06bba3a6c2812ed1f0a30c373c6f0bb0475b9530db6dc11b26),(4,0x967947917907,0x910e0364bb5a0656f43769321008d41c89b6c35d1c6e84a0153362d3405076507aaf58000757a02),(4,0x487187087977,0x6c595bf6da361d0aed4c05fa1f088b7c02fa7435610db64d91f5b003d79cf526cc026170e1edf2),(4,0x987887787687,0x4e470188dcc6d8015a6fcb2282e005e7c80b3005cbffea6db983db2fb728c1b74b0c00f56be4e)]),(3704328,[(4,0x986983981980,0xd011fc6e0185e8000a78fab32367cf60002fffc0436c9db65e073defe41b246002e14f6680031ef96),(4,0x967937917907,0xc0837db6aa13d80027debe69853116000c1bea5000c03f44d817e9b009409c00cab639c80873fc00025ee405661a4c00c6a72a),(4,0x387187087977,0x60affd800854fa222180e10bea4db766807f00e00012a76b3609a9d06edb6aa6c8698001f5ef16),(4,0x987887787687,0x1001868e91803993da26c14f74608029e73d5236d87883f53621826c0d46ddcac50368e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(3769864,[(4,0x986983981980,0x8db0436ec5c4d8027e79860c035a33dda4db6438fca06d1740dba309209d1b56),(4,0x967937917907,0x13600676bf72001077f76cc4be5edd92000120fd930215f30530573742618001c9ffa37dc80001849f2e),(4,0x387187087977,0x23d9b94ca6ef7d0025cae94cd8040d3630e3c8eb46c5c40008a93c8c194f807f3ffb311528c00929f86),(4,0x987887787687,0x72aebf6000b99d86646f5368d408bca205b2ee000ce5d8a241370006a3a204000443fce61b30874e)]),(3675656,[(4,0x986983981980,0x236d1e8dbc48e6507ca74393010cbcf548d8034224f236c148203e4d85569e0893306ae),(4,0x967937917907,0x360014a6bd5500193ac001377e661800150b0001463c5ba06d9f98052fdcc248009b0fe26c02fff3fc99a),(4,0x387187087977,0x600cf3816dca467893390e3935a9761aa6d89ba50901c2218d34db00010673a),(4,0x987887787687,0x9800448ff446c000220fca219585f6c208602b9c72b020003bbf5860db14c36c000603f06d8001b37ea)]),(3683848,[(4,0x986983981980,0xc36db941f53bc0003fde2c21c28007472f94d834a1d86a6d80055d7f248dfa02f0e00179ec12),(4,0x967937917907,0x14006fbcec801ca3edd10129787b2511a63083600635fda9b40aefdbe6),(4,0x387187087977,0x8c43cdbd82201a48c206ab032f3000def46acd800224f12321c07800eb77a992a7f6067d11d881ddf9ba),(4,0x987887787687,0x1d0000407f26103bd1b74db66c00263d8f6469f4323602933390466c00a2b98218001bf782)]),(3720712,[(4,0x940930910900,0x36da9ff987e27cdc26d901a000b89efd302289c001a5788c706ac0066d7adcdb000389ff9b094ded83e),(4,0x380180080960,0x547fd0366b2000254f649800323f662a2e10000032af6732162917e4006180519bdf066c003fbf420538ad1d2),(4,0x980880680480,0x1b6f0463a3749b6f94020c5d488159d73000c002c39c000212e359024054cae321a3b6031cc702),(4,0x941931911901,0x42ff627e25eed1241d837537ab6c470d91cea41b6c7090dd78532df4b9ebc1aef80079c7e2),(4,0x381181081961,0xa000535deeb6c0ee52ec1a2800070ef64d9766bb303499fb282e14c30b8fd8326db626db70e),(4,0x981881681481,0x11905433deedb600020ffcb360cec4fd806c6e6c1224d120c45c1b01440ef4c658d90c0a004341ef36),(4,0x943933913903,0x6c00eebc0002e7d21501104da0b28314db00072f5ecd0088136256d8001eb3d1360127bc000b57cc1c8022a4cc25e),(4,0x383183083963,0x2800c2e60020b9cc0833c0b5ae8f15a17a38e6dde6c0a557d92400284f120800012a5f6e88601868ff45b08293f0a),(4,0x983883683483,0x3600b619bd48c000315f1503ee1ed9380e325680b601631e90edb76f886d8004937f063326e16),(4,0x944934914904,0x18b75d1e9b07261e008aece8149d9a346024169aa6d810118dc8985c9f8129473b0e40527e001896f66),(4,0x384184084964,0x8004367f960dfbc02837f6a6198775b1a8263f6d530220f2a4f5d41a24602a7be5100047687aa),(4,0x984884684484,0x236dab9512f6c0e03a7ded87e8f001ddfdc0821b0005507e69b0425158c0e70e7e54f2048a21d4d19ad93760173a),(4,0x946936916906,0x8000c83e13917893051a7da201857b3036600cbb9feb6006adef9201d88c0033c1983b460146b982a),(4,0x386186086966,0x36db25811c3da320008105f846da08d42e24951780373fda64269af7a4336dc1b60001b4f82),(4,0x986886686486,0x8db9303cee6f93660d9c0fa39de46e936dda6c00199782347e8d5b652673001b43ec02),(4,0x407307107007,0xc3699bd9010361c304fa013600e1f1bc1a011e5bc000113f8a6d823dfdb1cd909b5c79deb6c0267b9fd1d1700649e0002bc79a),(4,0x17907707607,0x6da33508c0fb81e9b6da2221bb1d80041ef02400766fedd1836cd08e51b0e33ce000b36fb2),(4,0x617417317117,0xd80db27000179f01802a64fca61b669b6c536c029eaa7a9b6000abbcd4da90092ede96),(4,0x137037917717,0xc304dde3b168ce2479b84168436f0d81211f3c13601c124f9b4b5c21b6a68602c5f752),(4,0x737637437337,0x6390be6246d3c00a17bd1800ea4ba151000529edbb9194199b6d320794d8d48002617983e1d1c2),(4,0x347147047937,0x306f0c37a9ec5116d8f1b2c1e380017f3f898023c9e6a60c31dfb86816cb30c36e5e),(4,0x947747647447,0xa1ba7d36a8804a00f60900161bd4a6c1919457990e448c02d763ecdb6c001457f2),(4,0x467367167067,0x12c73058007c3e6e8b873d157b37f1c6f6a40f9de8c5231d80031ef72ac00ea960011c5c821a44e0b9aa),(4,0x77967767667,0x3d4e00e13b94272c801d843d81436d510c0094bc0002d3f63046accf047802d05e9a35f0c01a99e96),(4,0x677477377177,0x198e423fff000996e1480fcdb6adb0011a7ea8f17db66f04cdedb6440902e00d7de8306e958003c977be),(4,0x187087977777,0x300007e3d46606a0e5a86db636d811287b145fbcd1e30600dfb6393031cb711b6dbe6),(4,0x787687487387,0xdb6e581b59800d77a590e7cf8db24db86419d0db74db6cbef23000424f200ce317462),(2,0x987887,0x236000270f350ff43000378de4988cb5e626d8001253e0e)]),(3786248,[(4,0x940930910900,0x1b69288d7985ade02545fc2a86c0192a4f726182687619101caeb000776e2744590c4c3979c8cda0304055c005099812),(4,0x380180080960,0x60a8019907daed3c607f9812f1bf68400e5dff10d69d24239501fae12c1ac050a7a3e66),(4,0x980880680480,0xdb6446db467411151d419140002867e9980449edd23125c2062940078db02985f4f3000131f52),(4,0x941931911901,0x6dad6c60006f7c46c01505920324103dccb6000a5fdcadb007a5ef7ad091100af18010fe8ec4376),(4,0x381181081961,0x1147e00e8dc0006ffe82630c502060003df3ee2c9c8981acb1ed0453003fc60d8a86e0a9c07a53607835e4046c08c6c0024974a),(4,0x981881681481,0xc001c97b1a18ed2d78c128c05d3b800048ef66d801cbb990be1e400045377d361f7b80169f39650009016c40430758879b2),(4,0x943933913903,0x3611327de468d9f5c35d824db21883800457ff261439f800675bc8d1b0022dff99b30440d5800145f3940009abc0001b7f8a),(4,0x383183083963,0x30b237a1b1b649659d191b6ed1253a366c6052327b14202bdf3b0b6),(4,0x983883683483,0xdb66f2bd4e60640a63ed9a352dcc5601c2f9926db330251c008bb28252a0c0a078000cebc240042de782),(4,0x944934914904,0x600851ed880c6fec48f7e8760f3bc0411107e2906039f3000a61b1cc8607da54d111140cc25f8001279c0ac001d9387a2),(4,0x384184084964,0x10c26191fc40804000cb7bf46183067083281ab9b48b24333c000a134949ba32001cbd60005e3712),(4,0x984884684484,0x187ece0005573dbb448324db6c000c23ecc0bcfe64d3600f3f0004d5c811b08c1c0058198239b600d64e7580389c001096c12),(4,0x946936916906,0x236d1ea0536056badd0497b8000b91fa4c0ee9f19b62cf218c6ee5b6c12898de26),(4,0x386186086966,0x6d91a540ce411d26d18d754a6e15833ff00cc6bf824002e627b08904610a76191b0717dc1e2),(4,0x986886686486,0x14c7a1b146c076d04c7ed8ba0270e6d19b009fb856dbb421815ebff326c0051997e2),(4,0x407307107007,0x1b003bd1e02180520efe06236ecdb76900468eff2d80527cd51213f27ddaba19a0ddcf22),(4,0x17907707607,0x6d8004496f05b600440cf542df39cd80ae8e0003b9d31e630626c0b01a8f064830004963e262fd1e2),(4,0x617417317117,0x6c0cedfdbd538f8020572a6297b800272efca85fb66c126c00696f658241bdaa2000527e4a800028c7ea),(4,0x137037917717,0x6db25332e01378dfaa60b993b084288f000eabf126001ca6ff0889732408e5600402e27a6da2),(4,0x737637437337,0x10c000be0f81b6daa23b1a3624e198ad48e70a602d3c7b89045de035939f23600815a84a),(4,0x347147047937,0x78c52ef0002f4b999001fe6ec4c0134380031ee40553fd1bb4c9813ee360151fe000737fe520a6fe600b600e3ba4a),(4,0x947747647447,0x1b6c457173e499346004642fb368005733e126014a95f475b2a6899d0fcc93de005d1ce5e),(4,0x467367167067,0x1cde7a56c0549d19182de6df1a0f36646c0001c278a553bdd26c1d33d5e236c0001f378a),(4,0x77967767667,0x1905b3f9800421b9482c2ac00510e479b00e37bfccd00037b73f6e4800d49f7265ab7d0001835fcca0000649ee6c02015f64e),(4,0x677477377177,0x400a07403038fec1d261fd30400005f87cb366b6db62cdb847973a00047efa8cae3003daf1a),(4,0x187087977777,0x3301815cbbc4c86d9336e921b60012b9f94db60641afe0e000d6ae6449430059990d8db003dfafa2),(4,0x787687487387,0x50600046efc76ce5550e9018b4500015677f04333974a6c012d7ac506c9204f2fe84a004f37fb86),(2,0x987887,0x2360a828dcfe2628002f05de1e07803e9f4a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(3702856,[(1,0x987,0x46c0e44af425074953a32)]),(3674184,[(1,0x987,0xd80405b90235064415fa4a)]),(3719240,[(4,0x986984981980,0xc15f3c001d46a0a6e29e1f704015b054e0ec20c0752e00085b50948db686dba788600811f83400bf477ca),(4,0x967947917907,0xdb62c63ffa026c53146f3858076a7dfb9011fffd822445b0c930449840691a09d4fa62),(4,0x487187087977,0x1180dc95d30d80a4279a0125135d00007f7fa4fce43689b6d8d8f4f44b4a4c00d0ba0d20c5292f000203e866),(4,0x987887787687,0x180983db130c218d804c03f47b126dba4cc08a4e0d20a9bc03f6d886444f7e6f110b66160041bda1a)]),(3670600,[(1,0x987,0x4128cd862200429f7ce)]),(3707464,[(1,0x987,0x481845452)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(3686984,[(4,0x986984981980,0x353b968640734fda26d83302a2ad8162f4b008bdae05a01669ed532821b21a),(4,0x967947917907,0x6d8acc0bc201194fda90245f6ed36dc1b6eca084c023d8732812),(4,0x487187087977,0x369002837a9050314000a37c536c512b9a2a824802d1fb62c800c1be8d6),(4,0x987887787687,0x46d0db64936dd6c801987cda594347120c0cb5a2a)]),(3818056,[(4,0x986984981980,0x20fce300754b47450a455da84133e93f00115b6392255e8d52f27840488e60564ef7ee),(4,0x967947917907,0x18092594049b7b283936c035b7a59d036005223fd11b4100b46cc991b6da2),(4,0x487187087977,0x1b60a6e12037f6501a1a0fb0621810b77451806c86dbb2450d2480145e1002),(4,0x987887787687,0x45065913466d1206918089dbd00c01639ee14d826debc46c4a0a827ba5a)]),(3671624,[(4,0x986983981980,0xd3636c50cf9e84e9b04466c46044b28e004707494257e8dfa60c96600273f416),(4,0x967937917907,0x23c264e6c23469f483039c0e85440732bd0dc8cc3330dd274036de2),(4,0x387187087977,0x42160e6360cdb6c5e66341a2136e19b64cdbdfa0916014d333655e13a42),(4,0x987887787687,0x136c8d3a64092b2d28c36046f39b12886d800c93c8ce0c700216d0d30c036c03f100859edca)]),(3708488,[(4,0x986983981980,0x224fa09b6cd1c81a376a03ce4ba4a30db2300221d502520953c3da336daa),(4,0x967937917907,0x36d316c568e80603c00324da094db6e0db68329b02451f40286d926c89bf6),(4,0x387187087977,0x31b71c007e3c829454044d818eba4180776d2132802db666d8001923f8db0cefa3f1a5a),(4,0x987887787687,0x18a00230df23fa11c257f20a6d90536a78170005aed24d9004da3bd35c80a068f7060e917ed92)]),(3774024,[(4,0x986983981980,0x160da8800837d926c01a57624822658f7ac400675bfcdb0666049811713a2a),(4,0x967937917907,0x140fc7afd0228037dd199b161ff98406c810c203ffb04521fa94f467893b4140ad30003bcf01b9321b86),(4,0x387187087977,0x6da2600ad9b0e59b6db868227d374130a3dd0d9a80399be80a86f1b6da2),(4,0x987887787687,0x50904188361b34081b5128033fdde8e914ab3b0c6c208efe8e719ef99221b0a26cda82a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(3716680,[(4,0x986983981980,0xde3db626a211011a1b00047ad8036db466dbd5b6c910f3f202c80041a7da),(4,0x967937917907,0x30d7dfda081b1f70003b6d0d36c00815f88754e00623d029b6568afcc96db70cdb6069c59b402a16d1a2),(4,0x387187087977,0x36ab31e00254fb146c195f2e9091b744810c51b903421d261b60cc0b93ce9a1b06),(4,0x987887787687,0x8786a19a6c6c0d01b0d920dbd6411a7edb0286027b3d8b300bd468a64629c00438e4182)]),(3782216,[(4,0x986983981980,0xdb2087ce312dcc000fc7c378a817ea0fd8a09b284b63adba1d3a0213ead86668020c3a32),(4,0x967937917907,0x14001dcdca05100737c8230ac180a978001f0e884db2a1bc367bba209f26c02bf9a188c0159b3eae),(4,0x387187087977,0x21419b01266d0936dd33001df3cd9010328600d85a87a6b082c0179334018441e627c832),(4,0x987887787687,0xa1b785261c022216a1a91a64368a01096b053cc12f692a18a076a1b7591de)]),(3688008,[(4,0x940930910900,0x1004f0e0025a3681c8c91b79a324da3db00101fa26c44da3a1a4c90c91a0a98a),(4,0x380180080960,0x7094e000ae7e09b5650daa0abc5a81a0818027ddf808002b23c19b624c51ee7a62),(4,0x980880680480,0x6d92421eae59a002d811821c8618266f6dbb0a060bd33696260f80092e7c59367a567992),(4,0x941931911901,0x1accd8766db0026a0f54db7610db149904079fced2b9e4301df5ed1b68051fa32),(4,0x381181081961,0x8513460db15bcafd0ea07f8588f4180228d79982b06101b4261af40bcc03f5a426d8a6c15a126c3a),(4,0x981881681481,0xaadf00320d82080125cfb54a283e4046d80ab5e72009d07e47fa3c4606246da87a35ce6dd286785e3a3a),(4,0x943933913903,0x40bcaf0007157ea82c04c800d47000306d0440145df76e6140f5f9e000b1f90c32231cdf80f40f430c3003846f36),(4,0x383183083963,0x36c1d42af424c6c14f000497f049091d957336610ebf41d1bcb34d4d9974040a37de2),(4,0x983883683483,0x1b60b702bf516a089b285aa82f5cb34c76dabcfee428c5caf70f4d81620d4156db56),(4,0x944934914904,0x302009b6c5943a3605ae27cc18876dc86c16d800878f7e88dbb372e),(4,0x384184084964,0x8c5c9aaf21260648d192836085f9a2a3402980605ac20e4a0601e9481b02c414016dba),(4,0x984884684484,0x207b016af5024695c860e218164ed00181e89d00ca0d8ef237900ad80093bdd303bb7208a36dd2),(4,0x946936916906,0x61861fb648101db21d1e9a5015a6c93600a21a11b6e19846d4ebe4ba314e4f0010475006),(4,0x386186086966,0x6c0625b90b3600827c87a6db702002c8f210d00121e7a0755d0e91b60999718c0012c7402),(4,0x986886686486,0xff73705e47d40110d0cad13e836db00054cf466a1b036d8db707b00a6d9b462192),(4,0x407307107007,0x30c826d803d4e969860993c00947d420c1288f3674ce15eea1ab0d2a843a81a28be8002673f53480a),(4,0x17907707607,0x18070ef201122e8cd93150db353005689f0b7853cf32811cdb331a30181700063da02),(4,0x617417317117,0x272bc4a87f4166c86a300497d15c43686d800709e48abbd0e0d21a3be),(4,0x137037917717,0x363706aec2a8b0364da0cb7b06a36c991ac600abb492008c54f043b218036830810f02da25a5a),(4,0x737637437337,0xd9c24c28f68812f91b03707a49831865053300c007b6c506159b413280cc5a5ba02),(4,0x347147047937,0x5802ae33dc28dba2022d3c801404b7fb85b00231f7eed82c7d6889b6e137ee),(4,0x947747647447,0x1b2798a397a1336077ebdcaa0d9290185580188e8c530faefb581d9b4a0320725300358fa2a),(4,0x467367167067,0xc2bc60098fc808d81d6c75034c0532e0045da19b000203ff5b6d90533e729b6dc61ca),(4,0x77967767667,0x46ed1b6d9a8204c303830002e3bfd48012aebc025ee6cc29bf20000857fb481a056),(4,0x677477377177,0x1b00c6cf4536f53600feec1069f6019ed940a9b66626e4e41926cc007eba1ba),(4,0x187087977777,0x250d89828ad42dcdb6c9935e5ec536d8983d03720e9820d36daa),(4,0x787687487387,0x400032af520e757db06460149fb76fb6c98874104466c7f700fd0f30407a12),(2,0x987887,0x64349c98002c7e8645dcd1982042f5edb4110bfc05c4ba62)]),(3819080,[(4,0x940930910900,0x6da90200573553003d3f305b6d9be21c6436200c1b5044db1e58ad196db56),(4,0x380180080960,0x204489eb0512806481b68412a1d1bd705cfcc5604cdedbb918017ee9e081800cd6f92),(4,0x980880680480,0x6c000e8bdd9860a80b601e7664289800ff73054301613ef140263e629b669800f3779a),(4,0x941931911901,0x61b642372ba19b07a7f6e530c6dcd82b0ad800295fbe4c8c0c75da001b3f3fb4db70a1c2),(4,0x381181081961,0x6db2647c9b69033eac3d0558005f5bf749b6c4a0dbe72301b93f6196dca),(4,0x981881681481,0x28000452f63879b8e180acdb74606365d411b2366a6dd9b6c05f3c00449fca),(4,0x943933913903,0xa185e4b5d1946c066e5e9288db13604e19c69e8297d183301426b9821050548f5a000aa9e6e),(4,0x383183083963,0x4001b7fb96002f769efc411c067fcd8a899ec325b426433fd41c673e028eb7406898099f481c906dd2),(4,0x983883683483,0x4db70b6cf6610b494db646d6ede6000b7f4648dbc11eb361ccc7b848804d76d01a),(4,0x944934914904,0x6db1c34468c6247dc836440200dec14c48598021d7d419d300fd337aa140dfb98842c00df74f5200c9d7b76),(4,0x384184084964,0x1c7380815a0310c5236d48dea6db6e6c0478bdb2240db0c30d3c8bd80a),(4,0x984884684484,0x1b600dbda613000536d6a089a804014d31d0cc25bf21836c0093ef84d81db6c29400cc839066),(4,0x946936916906,0x5007115e875b6dba7086db2406adcd059a046d86b0ebb4a79a0ec62684b60317f45a),(4,0x386186086966,0x2834066dbe4c8cdb0b415e827304d6c008134a30be1e001177c208003e03421177810b9b426),(4,0x986886686486,0x8046ae181ea3d5c00576d09900028bf74621d6f431750c038e8bfc9fa81047001546a1e91a2),(4,0x407307107007,0x8d90c68001c770200508603668eba11303f6dab9b00410d2061b6db76600813628db6001ce3c1e),(4,0x17907707607,0x219a821be4d800de3e90251b7906221b00bd2e8126f9fa848786001fb7216fb8963f5a72),(4,0x617417317117,0x863b3d5e1051437ea04106836c58860c837af6162b21c1180c5b27e2),(4,0x137037917717,0x10d934f574a591ea46ca1e46cd288454afe00411361d36db332802),(4,0x737637437337,0x36d9d400120fe9302e5f7c4601c4fb14e09a83c480823d80332e4eb00268fa29b72012),(4,0x347147047937,0x1b004417b6cf8a5321e31c1ac01bab619a8c01f07d258cab625d606404d40531d8687915ad6c22),(4,0x947747647447,0x143726c98a805287b532128841ff3cd9222e180306c874d0d46a),(4,0x467367167067,0x1b6004defd0431cd37d804131e8c461ae99a72650430c5fd0e9b601752d389c2),(4,0x77967767667,0x600813df1b6079799e8523aeb00fd9a00c374805e37ba5b6d98800e30fa3861da),(4,0x677477377177,0x50df24041efa1a2407eecec0221826c096f7b12b6f803b9d41536004c2bf1b603947de2),(4,0x187087977777,0x20ca4ba1a60d014d8109e50518848d1aa1838360024a1f4a86da36db16),(4,0x787687487387,0x10203e8323014827707b284f3000b9bfedb7ecd80859efc80d9df7c936c4c88e),(2,0x987887,0x4db3efccfd05902304d409b00281f6de1fe)]),(3670152,[(4,0x986982981980,0x50db836c10526c0817e9850632ed343464534000109782671e01fa746a9b13a43e414c11aa),(4,0x967927917907,0x19048600a486c1988729360029d5f4464666765cc0108be88940078711f54c0bc570016fe8ca483600164fbb6),(4,0x287187087977,0xc16678023201ec6c032dca0c628000639f357fcc0217f432f325a70013c1e84cde9ba1b35b038ffee08d8d48921a12),(4,0x987887787687,0x8d82c1b4f804658f9646dc86740416ae8000135680a2a06ba38d8be78f3b5b64f8ccba289cbf80329f9607a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(3735688,[(4,0x986982981980,0x60c99e8e581936002fdfa0b4cd0136c070c7a3a4de0434537e8625b2182),(4,0x967927917907,0x1e18b9fb408236ed9b781a597a008d9a32cec000173f8bd03000ec3fb4c17f6fa0e4cb2c1e001f4ba53e),(4,0x287187087977,0x3054fdd04a1b6c123608cf53a8403cfe64c600016cfb46db006bfea00e4c02777000420d20081801456c2a),(4,0x987887787687,0x11bd328a0f4f6999213ed05ac136d800b2da6b26c0079cde63a13e20526c017273e5dccb33a3f5056)]),(3707016,[(4,0x986982981980,0x6214a0773760e279b24665700ba4fd0112d0f304990c5ca547d04605b0f608886d80030bfe99030036369ae),(4,0x967927917907,0x18bfa1801b286902950369e58e8d4db6f49832003b8ba0d26c9200ced63d9c50be01a7f5050c1fa),(4,0x287187087977,0x80742b00109ad40548fbb054d85fa6008d5e404db33c3e7740b36d92db5630d9a6d92),(4,0x987887787687,0x3001e7ea0ab2199d8d48c00560f832a4bb01699d5416c3442729da075a0c5c4d80079fa7a6080db800169f422)]),(3678344,[(4,0x986982981980,0x1b00094df060fcfb90c92abd1807f9fba3201de00675b8404cc8f0801a468f84a000581fe70a4a2ba02),(4,0x967927917907,0x23611121da336d8074d47208a10b474123b4db6e60fee8da3900713e60fd6df2),(4,0x287187087977,0x5036096dbdc13e650602e0da088d830833cd91b7088605feb6b0511802ff9c85a),(4,0x987887787687,0x36047e1e8a6c035ec694ce26c4aec2081c09cb2368462919400d031589a822)]),(3743880,[(4,0x986982981980,0x102357413600e77bd8345014d031db943820234c0a2f9e84b5cc1b311885c9e503d6),(4,0x967927917907,0x360116e7ff3b00b3c74947eb21891b07e59b601fde6037230003f5fd910c1190ea0e6db6ae),(4,0x287187087977,0xce1f7c86b2191ff07d8c4899b6db26131e4006a73e81486db3661bfc618066d9a),(4,0x987887787687,0xd0069ff61cc6e33801c70d0d960018472146d802721bd9e4f4db6c1105873cdc8f5c08fbef78e)]),(3686536,[(4,0x940920910900,0x110ec35367840784069a0c009c34236dbf4d800d163c0db74983257600003877da30001325fa6),(4,0x280180080960,0xdac1e768c0017077df03fcf6d331ea04820d4db7cb283b6300cc2ba5043002a35fda),(4,0x980880680480,0xc5d5fc007323404bcf88e9a0d01030fd7fe80886d89b987e5708018400de29a19b6dc2),(4,0x941921911901,0x1009e53d126d9281377ca0a5b2c16810000d713e5966643069b6a6039f7b06),(4,0x281181081961,0x18203f280165f693000275d05361f7223300585f46c00201744f003fcd407e0668adb6d8ac61cda3a6db16),(4,0x981881681481,0x1824ed60758267e709003b4f4834c1892b38084f464a7403478e360d36db7a6c14239688e),(4,0x942922912902,0x53dc8004495793b502cd8465d5e438600ba968e986bbcc026c0095b9f6cc850e53456db56),(4,0x282182082962,0x1402c98741141ba6d840095a5f50d5b41dcf5044c0fcfb618a0949b60d847c3d85a),(4,0x982882682482,0xa1b6e1f4008afbdb32804f67b030ac4f402a297cdb126da29ea760e9b7262839e),(4,0x944924914904,0x11b99dba8386236d99b0c9a67b400f8c1b30e69f84044600ddcffc48a1f4315a01f7e1a3a),(4,0x284184084964,0x461dff3a6201f31bfc26db00085be9b6c03afba0d306e9f451b6004717f34050b90f486ff8c003f1d872),(4,0x984884684484,0x805d71f706c00e25f5446dc3b6dde2849004f97e864c0375ec204102b2182),(4,0x946926916906,0x6c08796000a07a28db7440412d80dfefdb762029a26db6030c504a),(4,0x286186086966,0xc23f9a59ba421b336db7762ed3a3e360173fd4012010434714192),(4,0x986886686486,0x811173aa022e139bc5d12ca1c0c00cb05ed92607b5ede8572e70c455a386c009287a2),(4,0x407207107007,0x1a8e43410c04173b0866c08b55da0a304109b6cb6c536c15f17b60220fc872),(4,0x17907707607,0x792ad0c0031fb412008b217aa6c9ce407401ef43f302b4e0845a5c81a284d74354db66928d7800ddba842),(4,0x617417217117,0xd80051bf828dd02246454c0b7fb348646db152ba833200947e844adcf40003ecfb2),(4,0x127027917717,0x580005abf6c600edb5014c60c960b4fdca9807e17b83667268ad192625c876a0002a17ca),(4,0x727627427227,0xfd643080105ae684980c32cd2007286db0486c93183344024057404db6a4482a),(4,0x247147047927,0x264cd93a8329000cfbedab2836c82c9807c07ed920037e8fd16df80058af549b62100054dfc2),(4,0x947747647447,0x46416c039f7b349538030e0cfa4802930d1536c00477f50938e6e11ab9cc4185e4366),(4,0x467267167067,0xc00fd7f7cec8ed36db64218012069eda0f5600531d2143001cfbf9399688bfa80a253f3052),(4,0x77967767667,0x3008d41e246024e3d926c04e1e5069b601d1f424d31726c58955c00576e8436c1111a35026),(4,0x677477277177,0x1b015f4aff8460082affa50db1001d1f43474acc1b980f816502a46da98a3e1a32),(4,0x187087977777,0x9b811b6c980887480400aa37464d80648d2143060130e06ec20003b6f9a),(4,0x787687487287,0x186db131406d05b4fb46400869800284c2074db14b2ce00d3dd099a816dd2),(2,0x987887,0x362809a207a4ac68c986944b9a7982f86004a9a4a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List ExplicitEntry := [(3752072,[(4,0x940920910900,0x233acf8bfa010867791fd21e62e8a6c350de346d536dfb4d19b00167ffc94b7e2c14e),(4,0x280180080960,0x3186438304b5ca0b69b72ca07fa6c00c5abf5360c0d4c1849b50b580bcd18003bbe8ce),(4,0x980880680480,0x236dc2800062d7ee9240c008c99f710c164ed940498064c7ee56c03046000ae78418b6cb0a713433600c91f79a),(4,0x941921911901,0x50dd225ef608454b4142d1e430001b0bd99b7c8823710668dba49b34c00278ffa),(4,0x281181081961,0x11b639b9b2db70840085d4d2025163ccd886c1036e00059fa588da3200ec3800281d31e08877a1da),(4,0x981881681481,0x2c00517b0d59836d9b9b01896c000a53d8270566f5a0330064da3a0425e0010c1e49b60178da79a80647a42),(4,0x942922912902,0x85a4da1a861e8c0142a7080936003f5f20c00a7dfa05832570006defd8430bd360033fca0e4a0d810ce07ec60851c8336),(4,0x282182082962,0x905db65721b6e381fe460a0fefe8b5012eefc82a2830003a83ec8db263005b87b236187501a0a),(4,0x982882682482,0x2820cece1a52da01db79c8526db0000eabc08033f2d15266e40001faf164300ee4fc85b4dd8014b08e428c047e26903a),(4,0x944924914904,0x211e34639002972d8166dbb11b04da3b12fa852683814a74374db0072afbe8a4c012d26c42),(4,0x284184084964,0x506db786c02813ac18cc70c790e8d887a56d05406fdec31b08fe97464d80140ea0e601079a5a),(4,0x984884684484,0x324c87ef10424d804d73be0104c0af21ad8053009a2c0014ffa39d2063b0266db3613af00027d7a2),(4,0x946926916906,0xd81197a1cc51f2c00534f0811222b9b12c19a410980389ed032d801726a18942680aec685012),(4,0x286186086966,0x603a2f2055b6c99b6e0db6dfb36001e0bfa69b36660a15b600187e906db00021c792),(4,0x986886686486,0xdb26d2147406db64e604e2ec31b6498164f8002f4bf04000271fda486be003dac20c21dac01666b022),(4,0x407207107007,0x44b7914dba4cc123c30192c675074a0db74c36298274574694009f93e886),(4,0x17907707607,0x20ce6a8101f3e4c34859810bba09a6dbbc24ed86ed20617e0105f1e870c8e65ca096),(4,0x617417217117,0xa50c03f660004c2d8436c06bc0e98e35ce6250d92a01543ec1811c3ec1649af0039bd1d36d8a),(4,0x127027917717,0x4d445ff2046da8717dce1a61c55f50638196bd720acdb786c0080fa7336c6a3816a1cb27a),(4,0x727627427227,0x180bae3841c9004fda3a400039d7e186f9c9036dc1b740db26c0096ffa10dda),(4,0x247147047927,0x260034d7de186cd44807b0e1cd800c0bfe893b50b6836ed6d8109ae6823003877a2),(4,0x947747647447,0x740d8011acf84c002864f74d93061b6ec5faf6e8d8020cf6aa0db5c2081180086cfa2),(4,0x467267167067,0x1b002f7ef1301fa5c83a10c9a9b048d012a7fbd0850003797939b0086d2fe4c02934df6e),(4,0x77967767667,0x6d93236f30003407c118f07431841570010b73b62b2c206e96da260843c003fbc831b60077a3f436),(4,0x677477277177,0x14e3f3626c0033aded934185f0062fb10db68ffb9b509664164629b2210179ab4a6),(4,0x187087977777,0x187c5bc20630883cd5086c1040dbd485453e00348bcdc4302822ca0f446f5d0c080f5a0a),(4,0x787687487287,0x18bcede86486434d88f937b0b5b0877180041df4b4db686581519a3cc008a5efcf20612198001c4f336),(2,0x987887,0x368fa851877a36446a4601bc6001836105a)]),(3817608,[(4,0x940920910900,0x1b401e9d4d40c4280001b37c398006c0b4236ed920dea229600b679b842d27506362b6df96002),(4,0x280180080960,0x1410370b1a50d0000a37c54d8a4077e600b09d8d4989f6162002556808db9c023fd867506d82),(4,0x980880680480,0x9b006607ee316e43d66c00296ff48dda4c1cc8d66e19402a6da2cc12),(4,0x941921911901,0x634ec68f08d34eefe86286e6cb014400b763a0d26db08075a600203d395b2b0758c87c8b4c1800779a4a),(4,0x281181081961,0x483e43cdb04593469698b61d1b7100ba1bc4db6f4c11f86c2b34dcc1a7bdaa),(4,0x981881681481,0x54327bf4f501125e8742b9737cc800134994088f4ce43145c6f00bb0743a50c56db06),(4,0x942922912902,0x1b001d63dcd885369a2a46d8361b60b05dbe008cb1e660dd5e006e8bc5675fb803235c809b0103dc82a),(4,0x282182082962,0xa1b604ac47a03a028225b3f360c611dec054739d721bbd24056daa4808050c1b919c852),(4,0x982882682482,0x1b6e99004c1fba79b604cb6688b0c21b134f5d0300263fc2c08109b009241f93f004d5a812),(4,0x944924914904,0x286041db0814c323e3d390d424ef606d28f4291b040ccdb731b9f7edd30c0147341560d82),(4,0x284184084964,0x61b6460ad9d1c0ff0e15ca074941b629b12011b00f77581950dbf58147bd92),(4,0x984884684484,0x36c001b3781b6c94db22360da0d9032600f368a868e6c005497f1b004d6c000cff446),(4,0x946926916906,0x130008ffdb100cab476b403c6360008ffa008041f9a4a412906d00880020e7edc4b190cdb6df2),(4,0x286186086966,0x10a0ec4336c0006c5e28665cfcc09016a188f62d1b251800b9be69b3c8970021b3a132853e),(4,0x986886686486,0x1411c936c54318d6c21b6a152232a45f8fa062836d59b61d51bcc04edb003bd17f2),(4,0x407207107007,0x46c790536db54d8176ea0272619ba83689b374736c48b5dc82a6d0390d06907952b8bb062e),(4,0x17907707607,0x4db00495f7a2db1e0f60d8366c04829d183e9c04ffb0da2a563ab0017ff820018410fc00131e506a5003534d10c2f61ba6),(4,0x617417217117,0x14345b022ed1136dc900064de2cd899bc7b02310fe6e049b68f6db56),(4,0x127027917717,0x1402477b646104361b32051f7a31001f3e8c845dcdb88c0086d3c936db750320ac003dae501a),(4,0x727627427227,0x218028dcf011d3743a2d61a8366690271a3fc0013c7e4db248c0311f50d1f01cc0116b7aa),(4,0x247147047927,0x1a833c2a343360301dcfb48c3110268636ab4b66dbc30c301a8326c00eef8416b09036),(4,0x947747647447,0xfdf72815901a7103a1a18011b55ef8db000c52bf1c800365fdd4102c6a0898194fb6660d079036),(4,0x467267167067,0x981b1b029fa7221823fff630801bdeb02b5998dae8c300b97dca0e27a0000b1ef76a1d03a),(4,0x77967767667,0x138a18fd065b4b4c11dfdcb139d840ab6008d5c0003f5a2982e7d878f2001ddba00c0065dd29e),(4,0x677477277177,0xa0101b16626a066d806feebe5409cfd18b4f1e860c0c0de2f729b6030005f44627a37afe),(4,0x187087977777,0x7065a274b24c536980d4f11830124fb94836499240780236b6a1e60407ca016),(4,0x787687487287,0x157f80509a42c02f9724074db6cd6538790e50a076b6dc27434b3bcfe8c362d181b9adf422),(2,0x987887,0x17efd058436d1a8600044df2581d99800cc7a62)]),(3703432,[(4,0x986982981980,0x30c0041e793db00848c20070419cda9430050cf4324830011d6f55360c0953d82a6c0417bec56047f39ca),(4,0x967927917907,0x1b68b6db6a93036d8228f74210da643e43adf000402f0798081d7c016803782),(4,0x287187087977,0x34c000098e7c8c02fd0d1930391700081f082081181ce5a0404e775b21d2210e808468460430bd92),(4,0x987887787687,0xcb061812c3fdbb3603b5dfa334000bc73f136037f17d836363800a8becd30013a6bee6328da842)]),(3674760,[(4,0x986982981980,0xef347ca0003f6f173600612ef5301c3ec001525a81a6c04185c2024c0117b440149001752c0010e39e886dc2),(4,0x967927917907,0x30a400fa0f4c811986022038001979d0a6db6145215b4b446adb00b2aca0b520c16c5af6c0b0a2fc02e2f6c52),(4,0x287187087977,0x360005fdf6400ddfc000303d19233dc01b9b5060e805dbd3950e80362d6610314181bec12f84a0c0e1d801b7b50b4515ed800d35fd6),(4,0x987887787687,0x3005c734136d8b229b9d0d4807bbcc001b9b90236011b4d3f9341bf3d99520fd0c56836d9c53ff1a86b8577ec006523f82)]),(3740296,[(4,0x986982981980,0x21bd1181f6efda0e7d380740f5a439b60f1319a36a306d9ba6da118018ecfda),(4,0x967927917907,0x7404818db00419c0008d3080930506fc0011c1d098e95a002383960226d88babda72d8ca1dc001d21d04a6005ccfa3600c5fd8a),(4,0x287187087977,0x11813430d0454cb0065de86d91c99860199b8467b60e6d87a68ad0992b730077f3a23310c03c9f21b06),(4,0x987887787687,0x6d80045dfc6db7a8436a186090c4e8ac9b9822ee6f92301956d408c23fe47d82)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
abbrev c10g10 : List ExplicitEntry := [(3711624,[(4,0x986982981980,0x1b012efc003583fd39b70e906071647b26d80cabdba6c0258d8000823a4260003347c1981e731eecd804aa17b2),(4,0x967927917907,0x1c10e64f558b00b89a031f97b8376db04e9696102260afbb8001cdf44b6020256c026c003c379a61f5cc003fba3a),(4,0x287187087977,0x1040984776804906c880210ec224a23a836a6d85ce19d0a860813b15e78b61424d6b00a6005fbf400a6ede),(4,0x987887787687,0x360f193e0001503c88487b084d2181f2680006dbf96460baf304044554c032dd42561d176001dcf381d3f0005c05f8e)]),(3719816,[(4,0x940920910900,0x41bcd80003abf1722cf098416b2d1966818cdb789b663a600c1a0e4149b001b83ee9b654d81e9288c72180004ffe6e),(4,0x280180080960,0x605bfcda08600ec8f5103fcc3fd380149fe87c61b789b6d99b0fdb2f78cc3476da036c06d182fd6),(4,0x980880680480,0x2803161d0869fb4c862c8c24ed58400646cd300e79ca03110983c6d8b640b780263c2033341ee),(4,0x941921911901,0x6dba258010d7c10096c862ccf20000356fc73610030ff5f60c60538005c6f72e40145379005b0002aef769b41e49d0dd28008771a12),(4,0x281181081961,0xd800feed06adb272236ddb6dc49003fc400ff5c000b7fa014adcc01381a40e8c2590002c67db95b6e038cf3bf452),(4,0x981881681481,0x23000f93f56c01337ff8b36df2600442f9a451e80bc1b0003a2e8d791bf18cfd1c2),(4,0x942922912902,0x104ede47b53a0606d456c4bcd8016a5fe28c18001f51e282050062d9390f23614c6ad2de4d4e6d18905fa0db2),(4,0x282182082962,0x19a055e3e9979a26c0186bfa350d518c0c1a76c3320c97e4f43749b003d37eced800a9ef06),(4,0x982882682482,0x200aab6c7d9b729b203301f4d40c1bf68e53037ebf209100786180028e3b0e494f900aeced41d45d90d9a),(4,0x944924914904,0x36d81a74987621ce146c09872748621808a2c0018bf204300003bc3dd23617c9ad1d9b60bf19b9046),(4,0x284184084964,0x1c2208bad424816d9e83a30004ecf6230c911bc421b74801f018000755a1a2c13005a8c0005d5a822),(4,0x984884684484,0x158fcf9436c510d80e8a9a098afa79b243fbcc29bc97d404d0b929f8000ad9b02e236a60d79c008a5a22),(4,0x946926916906,0x2112134f186db6ca0242db50110c020cfbc4d8053db4a5b000a13c936db2204b9bfa0a6),(4,0x286186086966,0x361fbcc002f3d40d9b266334ac010b2f413b617536b9801f35000209f3c4879bec39936e6d8007b2fe2),(4,0x986886686486,0x4045deedb069a7000cb3c8384c01e286c29143c0188f61ea6c001e8fd804c9f60e936f5a8001e17c5e),(4,0x407207107007,0x2002eb1941e6003737e26df24008abc0002cb7da662170a91b74542d1e60d921832ee7412),(4,0x17907707607,0x21b12bca34c24afea003113f49530008bbc5a3283b4d9941b00d43466e14568c000545f9240306c20000a8ff36),(4,0x617417217117,0x6c000eabecdbd4d82b6ba2040bc66f6acd8063bec3590020dd60144001967db20002eaf86),(4,0x127027917717,0x6c00953440c36092072811882a0364db61916dddd0ae10dba59c24b8002d87fb48d801fef6246dbe6),(4,0x727627427227,0x301c06b000081f4220fba36a810000350f92600078be89b60b600593c81aa1b0002d9789b689c2e0001a16c52),(4,0x247147047927,0xdb6c5b6010abb4462d43801fb7431b0013567c242ce6c000dfc7c20a2f78001503fd141b035b426a1c6df2),(4,0x947747647447,0x9a0b28d8686188cc012fbd2044db00eaef70810d8d3a2b281d300e3870007fce10526001a58fd51836e1b0549c00f3f61fa),(4,0x467267167067,0xd03904fd0830018bb43c1301d3fb16d22f860023c4c90013600aa2682c704c0268e9ec8d85ed25fa016c089f327ea),(4,0x77967767667,0x4c01d7afc1b3376b800283f79a6035e600146f2046c556443a3dcdb6ec8db6cd2364aaf9634536dea),(4,0x677477277177,0x8d0c323f004ac5ee16325d8025674c3140c1936c1208122ff35044411f6cb51be0692b06c2971ff41a),(4,0x187087977777,0x7431d5afe80a800298fb94c0133fb0310c9a600c157b820061dfc510566713802011a52),(4,0x787687487287,0x4dca9b05fc3f3502668195629c8372777f004cf390c19b00326e834db7cc977ca2b433e46e39053222),(2,0x987887,0x401bb130000fef464460a6236f73d35b603e4e350b6)]),(3671176,[(4,0x986982981980,0x36c3022afa859002693f55302abba40c0400e11b4448001597bc617383a324d80b85360d05281a812),(4,0x967927917907,0x46000301fd992046200452fe6027d8560f0160b77e536f8c21cff683db6c4893d89303b01bcf000567ca0b6),(4,0x287187087977,0x98001181f558144534248d8ad80ad9a1a40000947c44601750c7926462d84945a832),(4,0x987887787687,0x6c00267f740d7c300080a6103a799b23a2b506de22a5f80308dd0154c1285bf414c0adddd018c600a07d73f6)]),(3736712,[(4,0x986982981980,0x13d721b648862a8eb684d465d7d7a056db3791a80141a8091b6093710fe4007ebf0000eaf4a6),(4,0x967927917907,0x601dd3c000320d248d98ce0b78404980361e8adb610ec2c0002abd211000fe9bf462147c0b377e7831546982b963d00d027e7dba6),(4,0x287187087977,0x86100620bd0b5001a27fcb120183365f2de8c998617f47a6c0111887a391b0b47022b68de2),(4,0x987887787687,0x6801b1df6002f3d1fb9b6642bae7d01b936a6cfae8f21a983f5e005e5c00055ad0824076)]),(3708040,[(4,0x986982981980,0x180883d80b46c8612f8000883b0ce4db14d8000204f56da062790c040059a742b2300c935f910008d67ea),(4,0x967927917907,0x3b6e41be4400ddff6698b01d29b54da721b766c0006fbead36db251000a13fd8a),(4,0x287187087977,0xc18000c0fccdb6d98a0db011b6a98b0db002a874f31c098031bf3072c43f90c2900f5a691ed8d98bee103a),(4,0x987887787687,0x412983d1c684b26980018c3900536613b6f6820db398b067a234db74db54e313434d804a239410b6db2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g10ok : ∀ e ∈ c10g10, c10valid e = true := c10good c10g10
abbrev c10g11 : List ExplicitEntry := [(3679368,[(4,0x986982981980,0x4013bbf6661b6ac9b766111643e440002285f4886cd3400bdfe87a9b6000c49f9a),(4,0x967927917907,0x1b72f303c16b0f625901accd2db00860d090823e0239e8691929b622f45807b2f41a),(4,0x287187087977,0x136dfb43008bbd7fa9ab092d2972008ac0360923698320e93aafe82600944f8a18af00457b905633fd1aa),(4,0x987887787687,0x36dca800a4984008806de5d1d21b0000c47d9cdb6daa46acc1959e88520c00c6427b2)]),(3744904,[(4,0x986982981980,0x1b0996c0102bd86181856e00350e8c4d8120f90c10c03e6e8e5b6e540155fb6c9b0016b7402f0dde7e50356),(4,0x967927917907,0x187ebe8cdcd8003ef7d13600a0447a8810e8f282136c29be16c31b05d68e0002e8c20a4db607ac62e502941b101677d80a),(4,0x287187087977,0x9000cb3a12dc1e0177873d130c68d1fa542746ce6dc16d470b413060d692980c2f44266e),(4,0x987887787687,0x36c9b0605a4601b91696987e9b6009698ff0db5774f9000076e3c930b6d3c00197cd244bd811ff360e)]),(3687560,[(4,0x940920910900,0x1b000e7dec4d8003ed7e6d2074021a2a60db0c5646d0510e7b0da0b57900098fec127b1712e5688b6db66),(4,0x280180080960,0x5dde40024af400880f436450724dab4c716dc39998601d71edbd48009e93f885a590e5e),(4,0x980880680480,0x3093ccc188acfa003f29fb348d159edaea084012975fe98b0384dbe66dba3601817daa),(4,0x941921911901,0x1a9a600f876c010063090f365800b8196ff36d96c02c1fd7f91b6dd340f99fe666134ce00478b4b6),(4,0x281181081961,0x1a0003c5f57b040def03fd400aadf0001b0b63c93ef80220e00017ee82a42d393e41d664bcd2066e6c061fbde2606a9e9042),(4,0x981881681481,0x13600012f7c2db00ee975e4925bbd0ec51b6c1a875728213800d1ae85600ccba1bb8e0e0103684ab17c832),(4,0x942922912902,0x1a6d449da360003303f19401f0863df2497f000329f709b24305800612b4831b6c1e5118684cdb520397218a36c137d89a22),(4,0x282182082962,0x8d81b17a23c001c80d2135000082f7cc61b266c0b59730188001ea6bc136db6c300145d8f82),(4,0x982882682482,0x6d8ae1ed7d046d83b645e855308455b6809b08277a2d4c001c3be9349b00a49cc137044365d10a07454c003fc39ca),(4,0x944924914904,0x4c546c0012bfec84013ede0004e769ad01f97801d39cdab6dc0d14b5730288289e68dd261220d40c679c00013578a),(4,0x284184084964,0xd804679f5206217841af114332015b4b60510d82c4142c003daf47a60065bd81b65df6d1e2),(4,0x984884684484,0x1b010f3eda2872b801a17316611eae6c610bf5066e6c00c8537a118013d7c96c028593dc21b02dfa3a812),(4,0x946926916906,0xdb510618db21b62886014cba705c9808ab9b4660b9b800b270804db6db37365061a453f7463604e91a84a),(4,0x286186086966,0x362a5b7ba436c3070ec42d813cb7b7059df00679cc0e91a634a1a129ab9bb8f0b940db862f9d192),(4,0x986886686486,0x1b6e0481946a0cd884c16d630824b015800aaf474777c03b6f2000e87804b1800234e749b01b9d600028f68614cfc00b27f26),(4,0x407207107007,0xc082def7b936d8c63cbfd14a6120e9e9c9b014db16100250c045ba801442b7fedd0e98f4673e6db6da2),(4,0x17907707607,0x187597d1e6c06e675e08fc6a0d00800034bbe4848000195cbdc9efe669436a4c5590008d9fda2),(4,0x617417217117,0x8140d65033b6d9a21b6c9f183001657ab36d9321ecd13a2136c000831783cdb86),(4,0x127027917717,0x36d88a0d9a60d479041cc8d87736d93066e74648e2790d92803de9d816),(4,0x727627427227,0x1808c87280c128e012068ccc0cd5bd12a0121deda2317e60d4dac0e5f8c9e6004555f3008400fafe000261698e),(4,0x247147047927,0x31b31a000a417ba10c9e6c0d8dbf7099d67a7412169f00120decb6012c87d199b00342d2cdb016353d8c6),(4,0x947747647447,0x6c01a544f268000c1bcde2aee64063e6c86cd330e1b6ed100894ba00db11317eba0a),(4,0x467267167067,0xdb003d77457db788b61e8033012bfc05a5b8206c3389ab768a89c8e804d35302c37dda),(4,0x77967767667,0x14449326c000419d153600546df0d304910c000b09d04c083bee82798453b422340e82536c264485a8088dda),(4,0x677477277177,0x350218bf61cb880060abc4db748859d0009f9c2005b020570009c34e4d800a23d4c2c7b7000458e1032),(4,0x187087977777,0x4c0cccb3dc9b011501841ce7b4883fd419351a90062de805834b6004cfd1a8fcef3a20093bdb2),(4,0x787687487287,0x6ca33b78000c0fa286037716b01b91b415560bb4183f1cc9230040d7fc06fd80623a2bc3ed600b2b4624217304addda22),(2,0x987887,0x36c070d827b1841e7b72d0154e721260cabf416)]),(3753096,[(4,0x940920910900,0xc3b78f3d768d0c885d87a6c01b57f6dcdb07a6437b04f1003c438408906c19d9bda333006cc600032268a3fadd0c00011778a),(4,0x280180080960,0x30d08ec000078aff246ec0833c83aa07f90081f0809cc0055eff4d82378e68488007ae74e540b63300228b402c182),(4,0x980880680480,0xc1a77b7650bec3945a4ec3e4606c000d85ec9aa32f000fa7a1cc1ad18b986d92567d1b26),(4,0x941921911901,0x1ed747221800761f7622d6d000f680fe9b6daa601adff6d58aaff005a1fee130960c0124b0000b2b4e5b3e5d465012),(4,0x281181081961,0x30451fb4186002c55f244048a7b66b6db8a6007f8829d0e09b7e9b6db366d9a),(4,0x981881681481,0x183527000b2750436005d83d198090367a1304debbd2d1181b1e0e7d894245f61a600fa1a7deec000028af46),(4,0x942922912902,0x100b74e00062fd40570340b5d00c200b92b6f136c16cb11e809b6f8900434daff69b6c0107fa2cd833151a400e),(4,0x282182082962,0x1051d064335b0042bf4e44318633d4105000d8b81e899783b9f88db3f36c00eeda851281c7d1da00a),(4,0x982882682482,0x6db6c21b00036ff4490603ee8b5037b604b1e0000d0bc9141f8c1d26c00dd3f66db86),(4,0x944924914904,0x86e4d80067ffecd80075bf674de2461865c005236106b2017ff1d8245406cc8dc2),(4,0x284184084964,0x463ec17c4ff90a140d85107e8d25180480bd8e66084d702d8e4d8f43f68262767b1663c95c007ebc832db0008af79a),(4,0x984884684484,0xc1de78a6c60fabbe86661b6c09188fb1360ee321d048a75d8001d0e7b3cc017098000751a3230db01bcf600ba761022),(4,0x946926916906,0x36c1893ab50f644c799a20327364b048f34650c16e5801367a122301cceed08db7a9b6e16da814e),(4,0x286186086966,0x36db6a28486ac9bcd50a046d812ddf00010ff41a646f046d80fc77ea14c60da96001d5f8000b8de4e),(4,0x986886686486,0x1360b419d85c0009a4d8b568435308348db7498232f38236daa6c005cbec560ef30050ba72),(4,0x407207107007,0x61517e43cd904a46000593a5a630b8e002aff63c41897a623687b0d992a068d931801e707ffe6000d777ba),(4,0x17907707607,0x36caca827e98b620a4fa8126c966ee001e85682db02bbdd0352418968f0d08c1e4afdaa6da2db6d9a),(4,0x617417217117,0xdb7062a5762d93314568000f9bcd987e8e6e0d85c29801312f43a46e0019919cc1a6c0005baf9a),(4,0x127027917717,0x46418428e8d824a705a86b3647215b10db0022ffbb1c70e60ce44d74d23679b4c3c75011838d4000aef78a),(4,0x727627427227,0x6db0415ad295800d77db54d875dbc00191f90708c01773a0d2c1984607b30a06a0909c3801861fb3606ec39aa),(4,0x247147047927,0xc115bc00214fec6c08937efc3e30051bec00027ffa1277400060df838c0f1e7a37ad0c26e58c000204d158856600e5bd11469cdf2),(4,0x947747647447,0x8c00082e7ba6000ddf3e94db03200001653cde6db22610c02c730000927414c02ad6d0588c00b7d7d82),(4,0x467267167067,0x3017bbd81b023a3456812abd9081091b800e70da5a6da1194259b019b4610510003381f26),(4,0x77967767667,0x6a0716e9d046059980145ea80cd300e57940210b7b0bf84dd018a0e4d8de466e1ca06a390cd430c99d8004c7d2de),(4,0x677477277177,0x503609838b000214e1021b3920ab9eb125b7000062be08fefd91e224f601f0801782f78a82c75bb06a86cfba32e92ec81ef0041a742a),(4,0x187087977777,0x2c1b21893243da830411c9005381c826d20db7881f8f62a7af47906b36c526db15b0580f800240ca056),(4,0x787687487287,0x80a9eed7926c503dbe104ab06d44fee3060defc46a189b00142fec080bb7d46310c095744f3360384c0064da62),(2,0x987887,0x1184ac21a69b6c1e53dca0c481d71d822)]),(3818632,[(4,0x940920910900,0x18577ed81b317df001a51f403360114d37cd02064c630dce13036c53603b9d60330532f40a),(4,0x280180080960,0x3040c9bc620037ee8766ad53b0007c0742bcdb6df2d952123e8049bf79d33458ffa5a),(4,0x980880680480,0x11b001723f810c000f1be9c436f59b0deed53a1223a7804afe4314193c7b7ec460090b7d54300293fdea),(4,0x941921911901,0x4764056cf7e8867be2b000a49b0260694600142f3d460c078a95f73008a83f04c04a81a872d9e065c001a03d84a),(4,0x281181081961,0x10db6009d6bd04010bfc0002cff8b3435d41742703242c00207b4b4d9810cafe8c5b0663aad1d4c02500688ed80871e5808e),(4,0x981881681481,0x36927bfa32100010e3c9ce42bb3799a0025ed399b2593000c047d9342fb5706826898cc72182),(4,0x942922912902,0x1b001777ec4dd9888bcd77c7ae8664da100efc479418e6c000509fc6d93f0fcf902a6c01b37b458716f61ca),(4,0x282182082962,0x6db3e86000b9bf83f90d03bb00a1934266c05ea27ec3631a00009c5f1465581176c49083e0f6e15d86a),(4,0x982882682482,0x1ab9ce0db70d300f0ef5825db68fcc36f146d9b387ac2e000813a10c1675edaa),(4,0x944924914904,0xc0468d80094fa803d4007c65ef048c837f003b4f040836db24c298f800b2750e4860219cf66860c80b05d00c863f00281d411e),(4,0x284184084964,0x7ce6a0cd9801067b36c8d17007a27421b982161df98013b00505c8d43cd805e537aa6db180e9bcd82),(4,0x984884684484,0x1887cfc0034d3df1365fbcc73013a86d5403cee860e6dbd3cc0eff3709b006c5fea475f41a),(4,0x946926916906,0xd043efb328041035698092e7b60228c169e8a9b0859c0fd8308ff6081595da6b03a2300027df9ad800d4f7dda),(4,0x286186086966,0x31645f3009d9d0f1c8002bbc000213f35b6dbe4c32df006265fca32971a3a3127c10dca),(4,0x986886686486,0x87085d979d943000595e8cd8351da2b4d926db03609dee3424e6fe105ba13597747a),(4,0x407207107007,0x1b098ee00213d825860c046fe989b6c0143efdadb78cc30ab4ae8f94026cac000ff69488c75ebdd8574db2),(4,0x17907707607,0x11a3251800aa9a0b183000326f34c1782f6aa1b64cae6bd4255ee60368f43a12a6800117bf162123c00c91c7fa),(4,0x617417217117,0xdb0ba8cfa092000851d1de10d82242c74131f4273948db45832379d23d4f43a300a6657b76),(4,0x127027917717,0xdb6011543f7ec86cb99379014d80507ed0cc50326d842666920eaf494db03a849b12641bf6607d052),(4,0x727627427227,0x1820b7ab870829601c91c0008f3d2d10c0008fff9200c239ffcc8c033f194066119178000d47ed98be8028deb483232),(4,0x247147047927,0x6db6d05002c8b4c4e06d045a00f1b400880bfdd9b080ca20d7cec89f21b64e6dd08f43034666d9a),(4,0x947747647447,0x48687a3d086c269300217ea1091c82edcda09b6daa6c03c2f080590db00008efe08c0005abfb08690307a4a),(4,0x467267167067,0x157781328e3eaa1b248db6327c16c3a64dbb205172600066c6c2ad2eed90c11e475edc2),(4,0x77967767667,0xc1de5e6ccc700d5f20ecdad030db6078b8f40a2030bf80081350d3603b15f040e4c80860e9b04b6020ad6101a),(4,0x677477277177,0x6d8452f76000288d40dc8740a1221d1cf100212d833619a09c00037ed2dcdb004fa87b8c0356f6046ffafd536dcd8d7b26000994ec02),(4,0x187087977777,0x31ef20268a00555f002172bf53604583c0005dbd2cc3635e0004fde6cd8286de58006d3b74f4344c13364374c3583a),(4,0x787687487287,0x1b615987f2818792d86d59854bcf21cb60c758f9014c0ceb6e080fd72089b3e06b68a60e1cb629e),(2,0x987887,0x61f5168ca8603823f3012300084fbc0d81493dc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g11ok : ∀ e ∈ c10g11, c10valid e = true := c10good c10g11
abbrev c10g12 : List ExplicitEntry := [(3704456,[(4,0x930920910900,0x36db60f460afa721d2618d002777deb303314e854a0000ce7f4600fd9745b11a191b3e5002),(4,0x280180080960,0x61b6030289b146574df00024a7c53703cead940a6c00527eddb100474f606dba40604fb64d4312141da0a),(4,0x980880680380,0x365e38b0d4317065706da0f630123e7dda6dab900101edee98069fdde69b600016cf8b1665d182),(4,0x931921911901,0x46db64c2b26e8d78a806436d43ece8cd36d9b6002b4fea9b2782fee070fed98153018da02),(4,0x281181081961,0x38965bad435ed8002d87d194372b04a6e411102267cc822ae6d5b62f57f36cf30c050a53446),(4,0x981881681381,0x1b1e84bd839a80001757a39b41015c600028bd43550038e1c000761a62863b7001e2e9090d93835cd1b66ed1c22cc1d2),(4,0x932922912902,0x600c53f706dbf66d801a7afea81193300041eec02613567b0000917d8db000545f832026db5825005cc9a80a),(4,0x282182082962,0x172e8f8506c00062ff461836c874fa836c9187d95f419300618c0012efa01901b168ccc3f77a1b2),(4,0x982882682382,0xdb6d8436f9340c002383e263244c7da054db64682e6c3a8426db7423c6),(4,0x933923913903,0x186c5e8000204fa28630debd06c532fb012040ce1a6c1b4003fefb1a8148da7805297a8091802c87c872),(4,0x283183083963,0x11b6c560acfea1ca62ee9f480d6db6ecd8004e77992007738744a6d81295bb0e6d800393fb6),(4,0x983883683383,0xc1384761cd9009d0f502426af600091df24cd0860302b7d7704b85030002c9ff4d0364e),(4,0x936926916906,0xc566bb100ee7682d36003107b730db0012a4fc926c3268aec39605eef6c91ff33a9130f45a80d47bda2),(4,0x286186086966,0x14a682c82133660000149fa3261d530e9ce803a8c8649b62b95e6ac830188fb6c9a6c07a9b80131f402),(4,0x986886686386,0x48a6801288ea0c6db236a339b34c3024cafbc8d8047ce41d100936bdfa609b6c1a03048bcba12),(4,0x307207107007,0x1d5e800146f91b48a739bb362c1b0c0004d5a187ffe0069dd86a6db814000ee7bec9b6f046001bf78a),(4,0x17907707607,0x340af96600027fd20c024634366d44b31686b003204ec0d31391b83e29c78013d580010a74953a007a06f0805b0129bdca),(4,0x617317217117,0x223c3bedb0d1506da220321d90e0906a9b64c17ce856027ff62d1337000700fe66dbb6),(4,0x127027917717,0x60a7fe000ca9f9182592ba252836c16c804d59874131418001457c92000595686881031bbf45a0b9b000527e2e),(4,0x727627327227,0x26c4591c8000e46f344600344ff030dde7000f17a626c3d931b0a9002745ba2d236e4846d82),(4,0x237137037927,0x61b641f5bc819aa11c635a2ac113fb061ad5d0c8da03ea03d05186d1a6d8a),(4,0x937737637337,0x8ab68008433a113b0ea0d839b2c7e3b129db70135da81b50d0bbfd34e4c0279be8ccd8e140dc8236c02395a1a),(4,0x367267167067,0xc8db70868e100190ad855b0041ff689b475d4dd04b0d837cd9341b9b9a3836c0012c7b46),(4,0x77967767667,0x1887f7b41678f9e7c00557308294d8eb0ed1490607506fa294407fb0f6c2881160fdab4dabf7c8662fa7306),(4,0x677377277177,0x36dbe360a06b4948c273c52000b33dd3102897ef4d864bd847b0247b770004cfea981a006568742a),(4,0x187087977777,0x6dae1f58ba332364c0407c001f873e63108436c8a80669bf303b6db000727be4db16),(4,0x787687387287,0x14180c6b3b166c010530003fbe43536000be9fe64000b597cac20d342340f7b4e80a6d84f10639030d01803f1a5a),(2,0x987887,0x852ca0b620dd001a36e8150710d1b0304eafbdb16)]),(3769992,[(4,0x930920910900,0x3003d80f15842cf6e54dfa466e4022a03de26c0097b4c4da403cc271d026d8a),(4,0x280180080960,0x6db6edb6c002b2ffe07f8a7ba60967a9a1885380cf3a1b8726de1b014e09b402c9a2db99840821067b2358408e),(4,0x980880680380,0x6e1b7337701b2a9ce749b00542fbd241b64cdce8d1605d1e0008d8feb365d81f7b53032036f82),(4,0x931921911901,0xa00506fb7eb600557f926db607204a3d0c208623019d547ccd801d22fed36c19c17478a5872),(4,0x281181081961,0x1cbed41a1135902c17cab9236ae0008133088a007f980c1bf9054401c2e3b094c83adb9b4136c0024e9f06),(4,0x981881681381,0x1b6c018d3e92140c016705f0cc9338d431e464cc0f9e9d102307e9f360da860013b37d983e65edc2),(4,0x932922912902,0x1b07116f608b8990e9cd801639f221802557be4a8031dd32820737f801b03b094c10338b89b0023875036),(4,0x282182082962,0x1809557edcc4afe8d82a18022179804db68886ddb6c0ee67a4a6c003f5e07051763a80a),(4,0x982882682382,0x1b0a21b000cb3c81986338778002c8b46789b055ed7d82b36043cc4f92683b9634a3604413de223f3005d5e005722fc2),(4,0x933923913903,0xc06b7bdd24005c7ffda870613aff406987caf0027aba09817795a203a6c0c48ae78b900228fd82),(4,0x283183083963,0x605f03a1b3304acc008c7a019b07c23c000d5cd3c61b0004ad7ab36003413fc1bee01fee729b208180009fe77f2),(4,0x983883683383,0x9bc336fae003d0ee0a9b8260275a830400225efc4d20cec167f681d6db610bcf682622e4eb062),(4,0x936926916906,0x2722c0000631fbb14c740018f7b230857c01797a31236dd2c06fe3db22fd68db411b26),(4,0x286186086966,0xc7c0b46d82c50726db6c8c58660098f28099b6e6cdd9de87661d75a53a73ba0011040f86),(4,0x986886686386,0x1b001010f81b016e3a7fa6c004ebeedb6c2f5a6d3536f0c1e87004c4d0d36007e17ed4686ebc18001a43456),(4,0x307207107007,0xa0dba48019bd74026d82881cb597e8d620e84d23dd0ca8e00191bfa900c11800e4f41605733dbb6),(4,0x17907707607,0x86e0db6f5300963a29b6d5c846210015659ec9b002bebec6db226e53a832),(4,0x617317217117,0x3d53ffe644077d6004b068d99b6f5d300075f7a298041ce806c0287ea0a9b02ad07281c8db62e),(4,0x127027917717,0x6d9b4e3dba04821acf344430cbff0c0f1bf7a3d6200f3ba088c00543bd9e3ba7a00037ef7141800d5bda2),(4,0x727627327227,0x16000b57ec88d90d9b6db14c48c401d06981d5fb530986c00fe9a812681bf36d82),(4,0x237137037927,0x14194346000048efd4cd0364b0ffd000584fc235e700366f626caecca9b148a1403bf10d40db6d92),(4,0x937737637337,0x36c005c66f52018a8af9b9b000e3bec98055ebf7ae6c5bcb5ec1ae02387e4344c0c75741a013afb56),(4,0x367267167067,0x46065e8d99b6d91305458fb12266c080f2818a236e4dd26c1de370830d80098fed82),(4,0x77967767667,0x61881c87ec801677c0006d3a3a0c576834cc2221b000559bd16c08a57db21d573c30c003d379a),(4,0x677377277177,0x13002949fe0d8a085400172f792d900a62c8bf003c11ff3b092b9a026c04a38740aacb48046535a82a),(4,0x187087977777,0x23003361bf4db052be5b4642015265d81a606c000fbdfe7b1565803d0e809008eff612cdb664003ac7a2),(4,0x787687387287,0x36003f89f8294d8600019e7a2a1b010f9f20c467e459e8b4c058ef903135984773cb015ec2361b000260fa046),(2,0x987887,0x201ff7da2d8175dd169b6d8400ec0008c27ba)]),(3675784,[(4,0x930920910900,0x6c502a3bf6e92900254f642a9cd60b4a0dbd660044dbf2990c6182),(4,0x280180080960,0x28001fe7e8d8943b00207b4c4d8412ffbe5bad300131e849400099bf260131ffb04c243b30002ede8a4dacfe1fd02a),(4,0x980880680380,0x21991807d76f7c9002f872063029b479ca60792d2024317c203623c36db182863a6a),(4,0x931921911901,0x13400ebf3269e90c012a3ff332526db26db9305c9ec1ba9061919f906efb26a8f6000aefde2),(4,0x281181081961,0xc7781800bfbb0c0bcfdb6668c5b5fe8054190150d88492fda0e646dab36f002906d720298552d9a02),(4,0x981881681381,0x31619746009a361021cc136dd63f204f66cdb626c03bb742310107ba41b272),(4,0x932922912902,0x3681f0b000469b10c8235d800d0536cd4b13a1c34609e57d25300222f40046e90fa8f002a7ea046c0027678a),(4,0x282182082962,0x1c4f8013ae806281136026a8c0003fba711b749b6648095060ec019b646c0066c78a),(4,0x982882682382,0x40004d1fb263fd99d18ac1b00bb9a429b548dbcc0ffa39a43a00aedeed36dc0a0de2),(4,0x933923913903,0xdb6db2c1b6c5c639e800015b3f8db6265f5ee9ac9c9e8786c1c999837a85f4d08d396),(4,0x283183083963,0x660d43cc4ba05b6000455ed5181f0012543f19800996e86730414738301a02bf6c58565cc000ae37c190839d7e96e),(4,0x983883683383,0x2029ffb220b5680e1b36800169ff8f527cd13024eced01bb419defd12c40e7800c2ffdb6dba),(4,0x936926916906,0x6d9182091247d0d413803240959737dcc5886001e2fccdb071c6ec1a1957406e93ba4317872183e),(4,0x286186086966,0x1b7e9b6dd236e9d5c8ea0c136fcd80b46cd834c926da2),(4,0x986886686386,0x142f43c306fdedbe4c0ff7801170f136466e8e41558360808dcc559163a84b180d6367ba2002b2ef56),(4,0x307207107007,0x10dc983a9762dc49af6f9eda4ab5d0fd98000706bf9a00025dfba50a2d61d6300326c000425a1a),(4,0x17907707607,0x100908a9f33600b14deacc006b5e000503b41e36c5e8da2da0d6a00d404db74cdb64b2007d39d34d6),(4,0x617317217117,0x44f9000abbb7c0f17281531e8cc00d6ae42440acc1826c014dadf96d80f88fb9726c840167fec02),(4,0x127027917717,0x36cc60e9f606c4c2d311e86cdb6ccc43c7c82a6c024af9061b48c629e40588619acd2f46b300353fa2),(4,0x727627327227,0x4c016797f503a2c00a4fa1926f08089fd069b173f1600007043c530076af78a04a6b8005bfc80a),(4,0x237137037927,0xb0e73c4c27d17db39000179fb26847378904393edc2db44c302e1f8003c973049843f7304a),(4,0x937737637337,0xc14b7f41a8c0081efd828310b9f98f43737a9182547d400c3bb744a683646c09d893d8a),(4,0x367267167067,0x230003edf968c9ec394da154421a28c1b6f9300463f40a49a01afdd41998164dba1550056efb46),(4,0x77967767667,0x59b7c00599e2c8059ff61d884809880fa842200329e8b185ab4c49dfe014735074c00c5b7a2),(4,0x677377277177,0x182436e873051beed8849020009d7daa6dc8b6cf70049e180af1e00021a792),(4,0x187087977777,0x40e5eb99119c2cee00059fd0ee2186747d800356fc4c016a1cf87cdb75947423005135e498dfa7002141d046c08c81a3a),(4,0x787687387287,0x8002df4fa14000392ff89b00062178880c0f31a0099909430050d8f8a23150d8000cb7d92),(2,0x987887,0x23a301c3de0001dcffa6db9360e)]),(3741320,[(4,0x930920910900,0x233fdb58006341a324484aa10b79d0e1363b39d3404f622dbb08a03d816103260200afce370a5b242),(4,0x280180080960,0x827086db15405f873826e136da1b672d76d894a20c4c5686e1443d92),(4,0x980880680380,0x1b1893cd1cc08d3dca6c1c5464301eece0065390c93004fbd824da3c47878020f747cb6dda),(4,0x931921911901,0x60b780034ef7360a217d8261681b426d820b450686db34e4d436e78b07bf744a),(4,0x281181081961,0x360546bd424769e01ab74039002376841002c0e876a18c59fc00124e9410d8000a53ddc9b6d0503c83a),(4,0x981881681381,0x4898d7e82b0168bf42b8d55b0005236a006a0000214f8bcc30087527abb83a0f6ea0c9b00b9bec30812e870009fda32),(4,0x932922912902,0x1008c437c08c7b2633a126c05ca66a02cd8260e8b90f3286a633ebcd8db000103f9a),(4,0x282182082962,0xc000da0cf30f037806d6b0f67307017900080029cf5ecfe982015b6984326a000109fe26d815671f20e4ff90dbd6),(4,0x982882682382,0x3a730127da4180947d0766d815d57e101918c6a98009a7e9c86dcf814cb83d0d44b6d9ebc6c0020f3608db1849b1a02),(4,0x933923913903,0x11a7b6e8c045b67cde6d81a9706b013404f7c00caba05311eaf0005abe6e819dffed59b6ed82802),(4,0x283183083963,0x436d9adb08cccd318800056cf1310db3343ddda6a146136fbbec1c433c579fd425b6dd2),(4,0x983883683383,0x46cd30317f80079c69ca60f54de9a64adb80332f494c36f0838f364cbd51c006c6b47515fa0002edfaa),(4,0x936926916906,0x46006e9fe22183156d051826e10c06b27ec1a1c3970020ac74422180085f7a3236b02f202249c80008dafb2),(4,0x286186086966,0xdb00028df63014af0007fb406630c084f9004515d006fe74febcc10d0d420d82a83f6fd128f34330dfa),(4,0x986886686386,0x101207373483b458968cca0d010eb3c001ae74724e546000e3be69829fdf6cf6d376),(4,0x307207107007,0x593d1cd807cdc84a26d3009258400466aee7cd0d36dbd74ad700106e86cc1353c001b9de0616685a872),(4,0x17907707607,0x36db45b0361f4e844d050526b475b6c0a0c37427c2c56106bb6d824005a3fec4366e),(4,0x617317217117,0xc113f200004ecf94db846008c0fb858300af1ae804db66e06db24d8ec605d80b6c28747a12),(4,0x127027917717,0x28600167fb7a0d5b8002e85fdb9b0bcf9a070761c0254e89536a34c0e1ada0a80e16cc1cb6dda),(4,0x727627327227,0x6c059cdfde393cee862c85cf4303023a2341488a1831941a6c001a4dfc9b00a38f20d22e1a306),(4,0x237137037927,0x1a004f67001206c0bf20357390b4c5772ec003bbf9041a9cde9ec8c038dbfed89ab61aa6445b004a7d846),(4,0x937737637337,0x26f4524e000947dd9b302c81b6c940ad05800be7a15f4097b9f261b5cd28d404b66cd409e),(4,0x367267167067,0x860438d05024474168001c2fc96013e97ecda6001087fa18322a811a743476c0ba7fa7a),(4,0x77967767667,0x40ebf7b040e4f8008cbecdcdb6dc46c00360be98a000700bf44006a7d43502066461620c00356cc192),(4,0x677377277177,0xa0c2242743982094db6ed4306985e830011168ae8903b285e86c436da9b72e),(4,0x187087977777,0x3658004a7da336081b6dc4456c362cdb66281d0815171be9e9001c13083501d513d82),(4,0x787687387287,0x1b502675eac01fed760c820018b3a2b6081d4d8053f5b1c880f1d4f60c9b6d0ca04e),(2,0x987887,0xcd923c003e9f784643264f4c68ca8600565d086dfa)]),(3712648,[(4,0x930920910900,0xa00dfab8d0048c1802c437ea8dfdf3000340bd5b233687bcd0000511eab12cee00543b4366c0193cef04c1800302fa2),(4,0x280180080960,0x8000ea3f1810000089fe92147400016bbd8da1a32ba1a426d9328024610ccbe8168004bf7ca),(4,0x980880680380,0x6c0550750345f4c86c50833c04d87a0420002103f4416fe929b6038763bc9cdb6d161393ede2),(4,0x931921911901,0x2800062a5e8d304c204346242813cc2f6ce8c4024dc8793136d9000309bfc2020e179a2),(4,0x281181081961,0x6c7f31a3130dca675c0a97a8090478069b5a23e413e2c00cf7a8594318e45d18e69c0206d9a),(4,0x981881681381,0x61273a000246fd0c3001f43fa4d920c3d13f20c43c9b00949941a0803a73d01901ed7f20e22039bb66c7a),(4,0x932922912902,0x609c11c00045fd199b7ccdb036db609b436089d6001f5b4b690646a6835b31a356),(4,0x282182082962,0xc28df980c362f4021817a039b60000953d9407bde43749b6de043649b7061412),(4,0x982882682382,0x436ca801c7d409c8296e4354c33ca9efec1f08f90862409a3f510a460091e72106c004db7e2),(4,0x933923913903,0x9b74636cee80cc3637dd35d1d2633507a88621f3e629603000c5cf04d034ac12bf4118aa379ca),(4,0x283183083963,0x6024e7db1a034eb35064c155e8d8c0c1ad19246db6cc51c7462878858020b1a608c6f367a42),(4,0x983883683383,0x1b009413fca836c14a08c40d2745212dfe000fc7e2d803b6e80860001a7fc120dea),(4,0x936926916906,0xd908c4291800c934149b74b6be367d1688007bba849946e6db84c06b99400b02022),(4,0x286186086966,0x906012a7b64b6000798f750071af90c51800eb57a310002f99f136d80c291bc1200c731b1069f2),(4,0x986886686386,0xc37ab60001bef926da9182fd7800296fe9300b7fff208587336dd2a75700341c00045da6a),(4,0x307207107007,0x2830854aba183f66437e84392360949e0010d3981136d8000813f1402eadbf86500297b0009a3a09a030564b466),(4,0x17907707607,0x36c037c2fc0503d8e5d3d680995025a1824d98205a618f615a7a58c35446c0749eea146d80349b90a6),(4,0x617317217117,0x9b05d1efdb1b0048dfb72982343c001937c02abc022ee86a867b78018997b25025cc9086d818056abdaa),(4,0x127027917717,0x7eda228055f73471003277a498e3e1941691805f3d820c57a1aa4001447b6622a),(4,0x727627327227,0x120e80db513608203f009d1762910c06af7000342f465b68aaeefca07467bd2df40a328f6e98f6eec3834d1e),(4,0x237137037927,0x800de2c0008bda018870cdb0001e4bf99b093b5696980b04f606d800676f9a0887c013107db2c604c2cf73012),(4,0x937737637337,0x6deadc0ac05b436793169d18487f820d46007b98d3c4609b624c9e80003c97da),(4,0x367267167067,0x32e7b7446378fda3b302127082881114e002376929b002987b4362fad1a8425818a027b035f75006),(4,0x77967767667,0x360183d7b736507493b9b92007186fe8cc3011a1ee0d8000d5bddcc027d37c16dfa),(4,0x677377277177,0x383001b5df13601dad7d054a000106fb8591f26d8002087a2db0001d17e24001d8799b60151c87b2),(4,0x187087977777,0xc804db600df27792600b61ca0532d4ac01c3ee87441405f7ea30c05711b15085dc84adb6ddb900ed378007c0b466),(4,0x787687387287,0x805da9a40c2e76e4313224460040ad082ff590cd30932f001a8be8e19e736253409e844d800f8df868de2),(2,0x987887,0x286e49b94b3cb8012c7208a1b462287726c4a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g12ok : ∀ e ∈ c10g12, c10valid e = true := c10good c10g12
abbrev c10g13 : List ExplicitEntry := [(3778184,[(4,0x930920910900,0x6401bfd3d18a374a7b04699dd405104c4cc01b59bc7a81a6c00469fb7503a9761ea),(4,0x280180080960,0x8224f61061d703fcabc5cc443601b8f50d6a1b00710d208a2c86c926db6cd3000932fb2),(4,0x980880680380,0x170ce6d92db67086c08460930002933fd6da80eceb361d26d8844e65012),(4,0x931921911901,0x818a1341202bdd680c804d89f45a46d184302783de8e26d82600b5b481191ba),(4,0x281181081961,0x11814bfb6c6c3a8bf47a618d1802217b0351874f2c7a42801fe183629cc1b565650522841efece8c600c89a52),(4,0x981881681381,0x6dbb802813a8029802a06f03600f36f7a984c618017a0e865094b5d0d150db6d4d821ee7df2),(4,0x932922912902,0x4055bb60850769855ee000042dfeb6d130d60faa02105d68e8e14db0280060da812),(4,0x282182082962,0x26c000fa7e6d812fcf7a90008c7d82db07245b4066da04e907ea06a10e28ffd059b165c483500203e8a83f2e),(4,0x982882682382,0x218ff65d6986669ec00985b14987bf7b000497f04dfce00581d0ae6d411b6dd1697a234fce041e7396),(4,0x933923913903,0x30a4fc00b0361b850da4023258ca0678839f7a6dbf4c356f600052bf83018d0ec02602678d1c21da),(4,0x283183083963,0x21b50ecb7b06a86db664561c0018edf7eb030a9d8233206ccdb02925d42132d4ff3786005647e2),(4,0x983883683383,0x4c007a3ff9b60f113ad8b3637cab80022b690983e0fefc4304590e43d983b330031b3a2518306),(4,0x936926916906,0xdb668a060004fef84407edb336e5236db10973a4219d663173166dba6),(4,0x286186086966,0x1b4861b586a46b064cc534d54174c35023026a46d0024e4da000021ffc6),(4,0x986886686386,0x5068657b160028d5a0b086f46c3e6dea310b35c974f30e75ed94a3d46d80223cffa),(4,0x307207107007,0x54bd000106fc987203001517456601a57ec1c593cc02ac26e8085fbcc08d8004fef14906dbb4dba),(4,0x17907707607,0xa1bd302aafb55b621c3e750111b74d901233cd30db6020d8f424a1c0389c5a8434a0f8070f741a),(4,0x617317217117,0x1b00eccc000a0de865b04f97d88536e4c0002ead80730c3087403600101feb4db232802),(4,0x127027917717,0x3600085bd5980207f476800a7ebfd2c7d3150c05b82ae8206d3b0d53600429c000607d12da401e),(4,0x727627327227,0x209a6c1334002300a88d814445e0140e0012761002c15b3340842c0ec3746d84ce22f42a),(4,0x237137037927,0x6d9a0b4836acdb6c8c094f1d192830031dd79941802bbd405305ad1d01b00fd3c812),(4,0x937737637337,0x21c1b01035afd3d20c82625d886ca188e79660ecc01107a11095fcd0dc4d96eba25e),(4,0x367267167067,0x6b0f8037a3a61cd6017d7407936d4227e0016ede09b6000425f24837a94060e421b2),(4,0x77967767667,0x114408dda60067f9408db25a84d42d0206d8267c8789b68b6db2),(4,0x677377277177,0x401a2af9b06c04d3f903661c140007d0fc99b604e385b00b17f6f2066201537a8086a1e011efa02),(4,0x187087977777,0x1b91a00011ffbaa0c807c13168a880120b464810cd9a7623603ea47434c86d643f14001a4bf303a),(4,0x787687387287,0x5bde0539e000b7ba7ad80586cf8a601053b0a5b600761d83543681cb78408930001f3ffad8031c6f8a),(2,0x987887,0x9e101b6df40b982bbc87220037ced00a)]),(3683976,[(4,0x930920910900,0x419f00761d424db0a699a43286d0dbf49b236d80031b3e511b3fc46742482802),(4,0x280180080960,0x540992464316a18b6368f9aa52fa3002a53dd30eb98033cca0209534001a6f7c9a600147dfdada81a66bdf43a),(4,0x980880680380,0x4eadc007f7615080360bc00101faa60b3fc01a2af60a00a01e0007e1ac16991c086e540d43bd16db14b7d5a32),(4,0x931921911901,0x26e18234f46e99b6cd6debc43002c0f40aa0501d83b3484d804dfefb3113072),(4,0x281181081961,0x1300305bec1a600432fed3066afa000022c7c1b0187fbe44001bbfe6d3749100d8084360004ebd812),(4,0x981881681381,0x2312f3b4b493063968edc80d70e94ec03f65e402b6c80d34de7acc1a96b98418d091f6431100059fa1a),(4,0x932922912902,0x1b272401209fa2910d9bba01551cd259b63f47ce745581e25ee936c0039cde4a3e5e000a04f8a),(4,0x282182082962,0x1a147fc7e866dbe4c2c0fa40136db308023a4761eed855ea6501bc8252fb4f36dd2),(4,0x982882682382,0x4d9b6061dfa11140023a798186db68c980e11b3d947ab60014321e69b057cd7b828dc8608a51f7d2),(4,0x933923913903,0x31ed0000da7c56db14db6c8c18154a07f130509af7e6506ea0a143000b9f503200c72da32),(4,0x283183083963,0x2013c018400a47c7346232e3808b404506992272181b768668e0084b4f40593a02),(4,0x983883683383,0x4008bdedc56ee02fd6a02cd804b035012020f7d0b71e8f50537b38e849f20c8914c86269e2),(4,0x936926916906,0x21b000a687a99648740000d8be8cd842778002d6f04db69f10ba39ca0001c2fc8e60101e8c000fd7a2d236da27fb40164fa62),(4,0x286186086966,0xdc7cdb8489024463cd89000b84e834408b5bdb77b044aba7333002f5ecd60a6dbb6),(4,0x986886686386,0x1fad015f47000434d4016c0a92e8a4dbb0a61803f5a6a6a0c5b00f7507e6db6a9b004d95e8f6db96),(4,0x307207107007,0x4004488f709470818002447cd4224734923000edbc934f0d80287e240026d8002ad7c33be6a02e),(4,0x17907707607,0xa01d5390d443c9cfbe0020e7d04a238800ff650426907a08180ee3fbc1c2147283d288e000a81e8e),(4,0x617317217117,0x260159dcf83b6080911832001195ef048034e26fc36d8330646ad2ca00257e00098f446),(4,0x127027917717,0x1b000eaff88c185ffe8646800d9d3b0ad87c7cd0943659cc14064eca097cd802b9b402600cdf6fd2),(4,0x727627327227,0x1400683ec5340275b1a83b8d18e0097ee8a5418033cf6e8600e7fafb34837087099800300bfd18a5c0113e9ae),(4,0x237137037927,0x217a8e68b4dda60168bfb15b0581edd010d8dcdb82836d94d81866c72026d80ec8ce9072),(4,0x937737637337,0x4c120d4e8a302803d1cd00148ebc04011768c91836c000f0bf3401a4b3a15237e409e56004383b016),(4,0x367267167067,0x336bd0d8c88069b00016a9e46c9ec844f9801d5720d4db64c0e16dc831300fada80a),(4,0x77967767667,0x22801886a9850ca1b629b2fbb5c001369d802dbd6601e89a11316),(4,0x677377277177,0x6d8cec47a3c5a1b5a2e62880669fc000557b1a60904dda0149800378ff9467de6c99862500690600c2f456),(4,0x187087977777,0x1e34897a821b00092d3dda098350b508ed3e749cb3025deb00a78dcd874e07fa1220066f300013368c201dc01c892fba),(4,0x787687387287,0xdd0c309f8bba053137bc813a61545d80027bf40ae465d73a82a9b00fdbf90711b6c99bed6a0d4474e60268e8e836),(2,0x987887,0x10a50d4000209af0118146ba80a22d300be1d02a000ca70001757fa)]),(3749512,[(4,0x930920910900,0x32bed7a1136da24001aef898bc639e312b3cd90b1bce5304cfa80b680234321f2),(4,0x280180080960,0x1825b6e00054abe9b180d93ef98a0010df5f4d81737d2130d3ec00fa3d0eb30016006d5f340064d6e004a1f7e60c7f67dea),(4,0x980880680380,0xc02867d9a231d19cc1b9dac084657944d192409473001087a83bca0dab4e121f05e418c6e9f61b2),(4,0x931921911901,0x506009a77f52005403b024db050dbe814dd5808339b24d800503ec861ca1d3e8f0c144bd1b36),(4,0x281181081961,0x183001e121e0cc806902f4374c0fefaa0088690061f91c0013e479888b99a200026c9ee08d9a),(4,0x981881681381,0x103003f2d7e900d3ec00174741336005f2b7f9847e721b748735804395e882c0c18d4a5fba0280f2afc0007acf5360023afdaa),(4,0x932922912902,0xda6ee33eba7b30f2f98007d9ea02cd1d2cd353022e3ba01a234e003fbb0494ee68dca8d8479afdc2),(4,0x282182082962,0xd807206d06190364953a01d300023d78ad06cc6a64d20a4db6d5a0a1e3ce13642ad3a418125d7a72),(4,0x982882682382,0xd800bc43ecdb426b06d60c520016b47406649bcb4d62818000de3e05001d43d43d36c0621d694906de2),(4,0x933923913903,0xd8341ff6c4d0000a7be091b24cdff53da0573600a291fe5abce550c024a2d194b3f6182),(4,0x283183083963,0x600b1fda18a416e0e19b6044b0bf24b0048002693f5b000761d0990c980e8fa37cde75e460032c9a802),(4,0x983883683383,0x4d09037000588e825426c526c8c30028fc7db3602f25bd913609c51e15d166d8614b06c7a),(4,0x936926916906,0xc13efa15b807582e9488c8dc76252f41284109a83c443629411361fce8136db2),(4,0x286186086966,0xdb036c004b57d5cd0600973f47160d404642e1841ca60102b507774170bbd40988004623f4141b0a17376100a),(4,0x986886686386,0x1a182e5c003c53a429397804e35d0c8a0da9b6c57e8a984188c1471b6daa202196f0001d2e80906db36),(4,0x307207107007,0x6474228052bb0fa2b48193d18936d8a14019cc9ec4db6000f2ffc26c0187dc821b070b8ba12),(4,0x17907707607,0xa1400023a3cc8ca0898fb9799a436000b03f92d904665fd2499d6b0b08196d805af57c8c00cb3a52),(4,0x617317217117,0x1b06629800389e8e781ec8d19be6d81cae4e8a6c0011d7e093000593fd9189a47f000124e98a9406a96c38c1806ea3dfee),(4,0x127027917717,0x9b7660b8ded8336f88db6cd600c6ff00092c7edf0044d9d81426af00e7da81b3600480dfba),(4,0x727627327227,0x50c01237b414e8009c7a524d8b9058c012f7907a1a5b0107f9d1b6e92e5e00126bdc81509f6000495f76),(4,0x237137037927,0x50d817e464fa5b7e9180414c20048e9e00c4761fb233b0878000212fd4c6c73c4c754dedb9b005f43792),(4,0x937737637337,0x8040237f1ac068c30004b8f430ddb36d81a7d1d1a6c01a72af04db6dbe36c37db9a81a),(4,0x367267167067,0x6c9bf74f43b6d8f06679a1b3607798018ae000169e88f90db745706020070001fec2036113f9d39b000813dc102f61002),(4,0x77967767667,0x82a31b5025a7a91b646c100a9b005d2ff8360021d7fc650636ab97e8e6db06),(4,0x677377277177,0x6d811a5940af36db663e73080007ecff84ca1e9a0db520138ffda26c032d0e60a580704f472),(4,0x187087977777,0xd8e8abfd026c02729f62f9861915ed811b0011a600022af64c439582646d0136c3dbdda691ab139c00179ec7a),(4,0x787687387287,0x6618c23d7800545ff19b6d085bb0600142ea029b04c05e8e36c16fe668a9b6e0356c0449a0a),(2,0x987887,0xdb6dd009b016e32fa34d803593da880d94f4f7ee)]),(3720840,[(4,0x300200100000,0x100024ef26db036d0b62188c446d1211cc7c7d401014273a6602a4bdd9b602419a02),(4,0x10900600400,0x86c4d8045a6888aafa1ab6c1655cfd36de8a060280db0ef9b6db7a9808e0b615e),(4,0x410310210110,0x6c57008ae86340d10b674674c6c68de6aa203a9f1a1a9b08f56de80c0114b494c35b1e0008c7080cd0001c9f82),(4,0x120020910610,0x26003dbbe69b01abdd6a16982a9da3110d80bab280984fac8003f77dc3617e67635260055eef17b6de2),(4,0x620420320220,0x62acf80007577ca4e1cdfa80da94f622497b709b600029ffc1b6db8483761b2849908eba7be),(4,0x230130030920,0x1b6f44c09a707902736013b3500100bfbedd1ab64002f531fc64048b676436202807ec5e),(4,0x930630430330,0xc7c50c009733a0bb6c00122f9a9061fb56be40a6d80401befdcdb6d44e46a0c8a2f0828064b034120137d67e2),(4,0x340240140040,0x6dba4df22b5770001069ee6d3a005a5a60297fc20250c146f0ba2b10d903cad30d1130010817ba),(4,0x60940640440,0x36002417f0a000d77d18906d1ba0600100bdbe53640c0f009d7282536c000e5dfa623ada2a),(4,0x460360260160,0x100050bf8400081fcd88504260012437c2081b62b0ae6600470e9298838e966d8371359a7a),(4,0x180080960660,0x260061fbe9b26a6db6a9bb60818070bd101cd80f7677dd8e0006020fcd6dbe6),(4,0x680480380280,0x60da8fbac8000221fa4db76f9800d73c9f32d7574126c55481b00cd0fdc439b1230610fec5a),(4,0x101001980880,0x1bc6fa6730590f3e002d6d4059b6db6761678ed0324c1218300033cd249a2c0663c86aa0c466b07b929ed1aa),(4,0x601401301201,0x6df8867b0f7324c1b4416311f416d3f74803ce00d19b27e7d874c3fc3dba440010a0f9a),(4,0x211111011901,0x186c00758bfea343f9a26dbb5813873a526d06dc867dc16464f480543582022db6ce),(4,0x911611411311,0x6c02046692f6db04513d7f99b16fa8f41981787dc3cdb0a86b000b2b483da36e9b74c81813d27d012),(4,0x321221121021,0x6c2b76f387a001307f7ac2bbe800569ff6240b29d1e84a9a36660281f7c986e563d2be80003397aa),(4,0x31921621421,0x11813921f4208cc2e79d8c72503c6664e90b6cd36e16870bc007e4720ae613596b039867cafe001a3f406),(4,0x431331231131,0x10f1f4330858c86691800c9dee4428e4314c3b61c00aa4f0804c210bdb7730070cfbc486db36),(4,0x141041931631,0x26d91843fa37a9b6dc106e8da3308c7db15a0005ecfdb203f3606c015f9ff6),(4,0x641441341241,0xbf5cc5a68968d530c18bb0ccc221d86acdb003f16799b6db74d80042efdac2195a01a12),(4,0x261161061941,0x6c500ac031b3d92407cb064d286ef419b10850ec0d30c006887eaae9b800085de6e6d86e863ba11a8300635ec2a),(4,0x961661461361,0x808e7fa8529abc06b9a803402b8bdf9181047dbd4d900a04468430601623000511a026d055b680c5cade001457402),(4,0x381281181081,0x833c0288ba21811dff90542d3f9b706d810f5ba7a42325f583ca094c0349b506159fe41a2),(4,0x981881681481,0x36c00091dec81d2c6000acb4b4db1a5e3e410d800dffee9c76de017eba1d9028b168dca6c73b2e68e96dda),(4,0x302202102002,0x18d10f001bff506315493b02d36623e73032df0035f9fe0e82678d110861ff463a21b6daa),(4,0x12902602402,0x1b617483bc802d80f9fdee10c00783fdebb60186cbddb90007e8f5362081950fa1260a7f749698579dff41a),(4,0x412312212112,0xc08ab21f1801116c5a6db436d81408c7a095836db3f875ef384c0cb5e000aefc0daa),(4,0x122022912612,0x8664348f16c34780fa8d2136db06c1810b6de9b6ca3513a32),(4,0x622422322222,0x90506298f36c1118000aaff96db62cc06f7d8000893a14d801e53c1ca00013afd9b60337a6f86),(4,0x232132032922,0x23768f1746c54120cc00617a288602056580e9b00b36bbf0db669b013537a308db86),(4,0x932632432332,0x4007a1d0c2e5d1fa61790119c7b01020000293fa661b000428f95823039f222c28d9866),(4,0x342242142042,0x6c00b2af68b601b03454d828c1a3150cfa13fd0d2786444c0b627b2076d86002),(4,0x62942642442,0x140002abe8536db6711b1361cf7e1072654003098ce896236ccdb06c41e742a),(4,0x462362262162,0x16fe60d8c0a1d6100b3616b3db435b7e843665fbcdabc8a09c083a6502281321b66),(4,0x182082962662,0x1b6c9a8449f11905c7ec025836d1300843ba0246d81d022841e502a),(4,0x682482382282,0xc29f3e402b038fca0a4c2195a833304abe1052db20779d7a1a809276183c103f3b10184e60012c69ce),(4,0x103003982882,0x661922000ba33c511b7423d501e9fc0006bbf862463464203dc1b50c1ca),(4,0x603403303203,0x1b6ccdb60900e4be0011fbb0d961022a88660e5360d7d1c83c4f3b9c09f2cde42948376a0dfcc19a),(4,0x213113013903,0xda320e300014274b55005d9b61d2d801d47be23688919e800afbbfa9258fb7298f03f6d8222f1c00fa1b00e),(4,0x913613413313,0xc32afd008db22bb78040fefc43a1855bfbf6010800d8bf5820c01d25f68c818dfa335b192a9fa22),(4,0x323223123023,0x6c007a578982fdf0103b3f94c01156902ac23eba0936db07a013b0674002a1b74416c3b0d8a),(4,0x33923623423,0x1849cef7b4183024a2dd009b0005cdf60604681ecda6c0a587d418db64d800f5beec9239800290ff66e),(4,0x433333233133,0x4d8007fcfb2d8092bfb54c4e71d1a1b32b0db8222075eb800b274432132836d8db56),(4,0x143043933633,0x36c50511b6d19b000a2fda1b02693a39c75a6a0c421ca654e9f602786900dcc0ae),(4,0x643443343243,0x8bb470db6db629b175853505620006fefc6db649191f4868300b7f97826d4fdeb8000623a40f1b40027d7a05e),(4,0x263163063943,0x4db1b00a94ca03633ce425b6d8002c9fc53005c03083cdb7ed4307b3f6dbb4252),(4,0x963663463363,0x206f1fef140c4c56c0a23624def942d270ce786d4334c0245f6469ca),(4,0x383283183083,0x6c1333dd0e58300e42f639100058fb1a6c2527b7ec81571f68c82812c801607001156081aa04c07edaa),(4,0x983883683483,0x455a01bed344602bff7b2663fa5c013a568c610ac093ea14c89146d0001445e06c00792fe505d6780078be852361102ec4a),(4,0x304204104004,0x2400857e439015856a129b002febddd303da72d2057183006beea02b96912e100266429d4084a017aea720ee),(4,0x14904604404,0x13af00118f7d9adcc264b7ed0d8a66f36666974d051fdc88262daec0da54e0441ae102330539f382801129df06),(4,0x414314214114,0x200425f4089079306a02860db430180f00080f464d80090ff331874af70e6db436058fedb2),(4,0x124024914614,0x20048ffdc1808afd058433453d8e85641b7ee61b6007a6ef92d8647d93484c0ba96a126db86),(4,0x624424324224,0x31669b4126db15308016d428d80409ef9a8404b487a7ac00abff146e9e01181f960010029d7b26),(4,0x234134034924,0x41dfcf9048d92c024ae43c480c88dec94001607c5370116227e40cb6db366dbe36d818d1fa3a),(4,0x934634434334,0x60cebee5427e5601302b40480284f402c286d360000a5bfa7400d8ef403236c531674781bf74326),(4,0x344244144044,0xdb026e1dd430db669b815589b411965e6024c0a3ac002dbe502bd43789b001863dc618b13ef4366),(4,0x64944644444,0x1b60843f5054804fde0120a762104000ac39ecb6c13231810a4780031b7be660196f4324007ebd82),(4,0x464364264164,0x500025ae00042db40a634004db0117dfbe140dea6b015000397de09810fda80000a07c0db63868816c4a),(4,0x184084964664,0x30db76604c03f443e6184736f9340a83b9d0a98069dee1db1527ed093211874c0035e69ce9046),(4,0x684484384284,0x4d56db648fd76c0000883fc88f7682cc0cebcda981457b04d8082d07c0218abf35a5a),(4,0x106006984884,0x80005137be50d8056bc7bb08000419ee6151798b200a23dc2a0001427a3328d1d60250d8a),(4,0x606406306206,0x286379d47a0991cb30903c03573d1947b648c32463401b862fd0003ca7fbb46aeb40000df7e5c7e1c00807d018c1c02b3cda62),(4,0x216116016906,0x180d09b001a5b4f4811da46d836004276ea0098ba63005d0b90f1b6020d3f7cb504986643c59602ee896),(4,0x916616416316,0x617f7d8000d3be04341b84db00427b0c81d86c3a4d8aed180027fec09b6d1a8084bda1b6db46),(4,0x326226126026,0xb51a14002574194042182b4874c4401e2c47c1b143639d1d36db6690c02d54d43d36cc734f0077390dfa),(4,0x36926626426,0x2206ffa0fd02d1b34db01625e90a800099be4cc04a9ef0c0659fa01305d1d1ab212),(4,0x436336236136,0xb97906d4c20639cc11d1e91b00324d400c196e8a9b06bfe8cd64751d02985166d82),(4,0x146046936636,0x82fb3edc2da4211140a5d9f20e400d6bbf44d800aefde82b23306d1983d3e0031ed40c200612d8204a),(4,0x646446346246,0x102d6e6c4016509fb50131dda62dbb4e247135a13f36c58eb9c2c0f5b009ffdaa),(4,0x266166066946,0xc3040a53ec88c3eb13de3360030d7f861589c009abe42136db0c31cc175b2347461564372411d18a),(4,0x966666466366,0x1e6723746adb6dda62727f001e7568a46003d77c530599eda1b00084bc5c47c6d8a),(4,0x386286186086,0x9b6001535fb0c1a804400df6b5054c695ffd05362e18868c8c0000216f076088bc001afbf66c0ce8fb86),(4,0x986886686486,0x6285be00269ffc91b78db04122406c936e830c041b803f5c82a9b6513d6),(4,0x307207107007,0x18323184f7dd8066dc10016fe106a20dd1db4db7402681811f35001125c01d1f462e),(4,0x907707607407,0x6db6e083b8980178750543fbc001b17b94a050d929919a21b366d8236f3d169b93802495e8e6),(4,0x317217117017,0x6c001e63d08d80347f502480fa7d836042fed605660cf6f6a341898b23af6c0db68e),(4,0x917717617417,0x1b00f874136012b9d0523879a9941e33064c1036deba180e2ad351196032301977dca),(4,0x327227127027,0x51cd40d906d801733fee60761c00445d0e90268dc009f5da024404b7fb6e2e67b689883dc01cd7508303f95e00028dd886),(4,0x927727627427,0x8dbd585a366e06d0a0b595f575034d814e7a81982024d824dba1e6b6d8a),(4,0x337237137037,0x1bb004bbd6d6043092a1800c166105b3636d1ae7846295d3c83aa0019369e820001117f2641bfe359a30c00517b410e),(4,0x937737637437,0x11bd585bfd800d4b6c6a21b5ef2d8669d4730a9c968c9b6c54ab8002bafd1f061fa836d8285f01a37b5006),(4,0x347247147047,0xdb666c09cd9a1a6c8828cd3130704e0039f6c2a6015330004c4d00c1d9f8017f3a7a606b5e101221ca),(4,0x947747647447,0x8d32000ed5a3a2180eaa3e101a600747d0905e11c001f0e80986cdd173b126099efb609383131fd860e),(4,0x367267167067,0xd813f7be5b60989b1bdb7245a317000103dece8023ff001445fc50865e007eba813304457429b66e),(4,0x967767667467,0x1b00240d42cd82097194cc02159cde160d8aa2682e7668c1007c19a3a6084b7000a97e80266f804b06a00e),(4,0x377277177077,0xc1379fa04e8084a8698b4c4d800d77da336c0c2c6dd0140046c9e6e47df00611a29b0a2e7f61c2),(4,0x977777677477,0x8db6f4c1e07e000fa7fd321188e4ec396db3c26ab4a4810367c800c8e7cc0070cb47520d1fb1e8236c01301f82),(4,0x387287187087,0x1b08eab9408b600f4da7a9b35b24069b6027597682081b7a9801e2fb751b16),(4,0x887787687487,0x4089fe40c8e6ee4354d8009f8f81b001fdfdf33012d274436132dee53617fd1790e6cf780c2f9da),(1,0x987,0x2376db3c16d3e8c6)]),(3786376,[(4,0x300200100000,0x1805cddc088055e7d06a900f63c3b8200a29300050a3a681fe6c0fdad002b0601d5721ae0f3fd80cc0cec2d42a75f9076),(4,0x10900600400,0x8db600044b792a180087fdb221b6ee500f9ca30d813643ec61843d6e003a979ab3600d77be06dc2),(4,0x410310210110,0x7dbec96c0001a17d391829cf7dc393373609a0301cf9b0000b3fa2f81fe41fd600002d5f036cbc184d409e),(4,0x120020910610,0x18dee0f6af612dee866e4014e5684b6c00833000204d41522c70124e4352370d847fd80096c600903219a),(4,0x620420320220,0x1d73012bf503080258f680a05454c00102b472b576013057a0498fc01a11b019327b94362e6610c00053df0101fe),(4,0x230130030920,0xdb6c618005403ec81fe3ff7300052df9991826d801d7fdf2adee0332e649b6e540c395ed92),(4,0x930630430330,0x141b70619ef0055ae6f52090eb0293000270fdda581e86ed3afd1499468e40002c2bcc5d190001b31e6e),(4,0x340240140040,0x1b001091e050df21d218021fc000813600c016ff4d03fcc3001499fa5003827484a0c1b7bb9402581824bce105a),(4,0x60940640440,0x8c58af4742be8052239819980785e0002e5d853682f33f45210d81b000fd3ea9b69b9db000a21b5043631ad838402e),(4,0x460360260160,0x286c04ed87e26da26db6c6c015c79ee980104fdab6dba207f87d3cdb2541bd6),(4,0x180080960660,0x8001577918593f4726d822367e88a60e461c68e9430009cdff9b601700fa05304000653e661925a875016),(4,0x680480380280,0x60a6fcdc9b6000169f9221ec194dbd0d2024af8008af1fc94c3280047cf786c00184782515a0033f63c5b0809ec37dc01fe),(4,0x101001980880,0x36157235cedb013963fc49003fca140a6c7ca68ab60558bd938b3fa8324445d81a60d2efb20e2198336),(4,0x601401301201,0x236d9b240f6ed5800883d10b06c7966f3a53a40107cf0820db749b0007207f0206dabe),(4,0x211111011901,0x12a70000a17d58800042ff44b5dc007e1b086c27b276221801fe708251961050c838102b427360588e6e6ec1ac835a69ce),(4,0x911611411311,0x10378b0029c790158402968ccc0359fd92c02b96809b21b20db0535b67cae806059c3456),(4,0x321221121021,0x609e5ad191917378003abe7cc431535fe00032469289bdc80001727d26db7860dea70013bbd1c4b003fcc17f5840db2d802ca7206e),(4,0x31921621421,0xc142f8029a5f836db05414114009563e9071fe01ffc7f919407134390e70ef3e02d915d428c0cf79b86a),(4,0x431331231131,0x142760f1b01e76101a472b50666c18adf5024db20fa9c000b4fd356dba4d80195ccf37a2f7808d5d86e2d801fe),(4,0x141041931631,0x5060246b8002a57b4db6020157bf12c00ff31f1cfb745c9e0076da8238800311ff1b00c07a85ad801c33ef96d8007ecf46),(4,0x641441341241,0x50d804bf07be36c1d438303636003a2d1110db236db949b2b006),(4,0x261161061941,0x31976d304369b16edd405280003fdf0356f92038aa007f9b043598d34d801c957d2207c3bc800059c7e098fd0ce0004ecd8c6),(4,0x961661461361,0x20b263d04e40001f6f82650203a6350269ca6c00a3ae8c5b6c9302933000dab8408a1200005ddfba),(4,0x381281181081,0x4800284ff4367ab07e4256db530c00e6f4f5405ad90fd302c1474ee4003fc652f804e05d06204c21e002ed2fe2),(4,0x981881681481,0x801f0dc8428d8260164c7cd400102b444485300815cd5b032fa739461be2000e09f06),(4,0x302202102002,0x8dba30cbcd1ea2031dffb83202a617d2d88818942b41317edc86c983485f64db6dba),(4,0x12902602402,0xa00e7d4feedb007e5ea06cdb17e6cda860c03c003f5d1a60493d12e3c5d411b6f6b6165ec2a),(4,0x412312212112,0x6c005bdfaac02c7b906668a3f3edb14d803e6dd8248c012fbc206283026033483d3580b4014b7a12),(4,0x122022912612,0xdb6c96cd1a634628a0c14b0ad15430706aec19310adf00102194086c8126e4390a66c014e1fa1b62227b7a10e),(4,0x622422322222,0x10db0580edc74133127dc01de1ac0ae4a007baa5a8232803476d8862e28d1b5461b5308a761002),(4,0x232132032922,0x6db7090600b89c87a12068d8986024fbdaa4600110bee283671c01c47d1b2c1d474346),(4,0x932632432332,0x6a1e1b00be18fb5730c7b3001f91d1e500a31fef93601f7b9789b60024f3d833600487f2082c0c8cc15a6a),(4,0x342242142042,0xd000045dee9d8098ff30429b01e726d8330552f081548360103877d9b000425ea9007fbc00722fa1b6d9e),(4,0x62942642442,0x1b618471d7451a00b111e000081fedcdc80649203a246015ad3fef11000dfbd81345a3148001105eac8087eedee5e),(4,0x462362262162,0xd926ee69e1207e0dca73631384d494e864c28c027e7ee024db100aa90a68a9b5736ee43d4db0007e47b747bfd41ca),(4,0x182082962662,0xc704aec1421b364cf5050f3830c3e990e136c98506c1660ad0149aac0611ecde),(4,0x682482382282,0x1f4f4366240dc2901197d1f1820a600527d04e65066c4d65cf1224e04b171fc5401dd4dfc2),(4,0x103003982882,0x4c1aabf7a3d3008b617c1b605268e885b00d66fb149b6cb68024785d1ccdb13602b516d062),(4,0x603403303203,0x36d82dbd66c00eedfe3db28124026a95ecd200c5fc82b286dba249e00124fda),(4,0x213113013903,0x76ae6c50c27157a80a402e06679a4c7a000b27c53606221a8228d80067bf248f53a59840edbcc00096ba1a),(4,0x913613413313,0x9b2268f4306c260d1d1003f239074db2620d02b5000e9b82053880043717d2),(4,0x323223123023,0x1005079da01020007e1ec19805856e0e620b5c0041fd059b0b65fef4a0c1886010b9e438402043c001bdfa2),(4,0x33923623423,0x2f9ca00030953c8d8104268c90003f23d920026ad11360a5bf7a3631f4000fc59f4d00117b00020ce8c79c703c80a),(4,0x433333233133,0x3600989e82b80114bc00c7e1e69b2818c36dbb4c056dba196c00426be595aae4284306119ec22),(4,0x143043933633,0x708144e8f5832178006bbb0d53227d6a0d4db00371e000410d151805c5667b1640050c7bc93600b83686d1b0fd732eb02a),(4,0x643443343243,0x13507801a4bd40021b66cc009e38000e3f4a270828ac8000c0a7d1b1116bd8947a7d1b068029e3a12),(4,0x263163063943,0xd2086d19689a1bca37c800419a82184ebe010db6f8b30db00edecbf4609ebd82b11817035bc54daa),(4,0x963663463363,0x616c4c009c0ec2cde2d2911c39800d097c884829e8566db7061b661449b581d7432e53a1e1981074c79062),(4,0x383283183083,0x36cbb4d087b5a803c8608252e002f93a24c6b3700434d6074ca86b001f8d00281db26ee801e967402),(4,0x983883683483,0x800285e8371ed3700109f608a6003f23e8e0d801a8bf549a42d808379eb4db26209f3000584f82),(4,0x304204104004,0x60af8bd07483601367d12fc7fcf3b30d8009f9fb650d8020a7b2360faf600396ba01285e8601072e507962b985310be103a),(4,0x14904604404,0x36c03227e43080f9b482130466fb440826f8001623494db66b7d48680d386688e111733446d1e),(4,0x414314214114,0x8dba67a54c00a9677036900c42e00042ef706003fba0260c1bdbbb5833e4d8261b00159ffc6),(4,0x124024914614,0x18360643d5821a232051673d6220bd733ac0085036d8db006b4dbd533766ea00b074bedb86),(4,0x624424324224,0xdb6d42eac0515983c66d8402cfd19db0046dc2004dbc322250001097d1430b666e2ca036),(4,0x234134034924,0x1b6d99038afd1b375811a8341e0014a87c12836e1a02d00c0074dd1169d2db66),(4,0x934634434334,0x800b4efd18463d0ae73859c786005166c12809ad800b4f5024218023973d49b68943636001aefa2),(4,0x344244144044,0x2008c7da1b6005ee79a484963b0001fee80210c43003a63a0aa1c064c1aec25185c7240b4c1097b70923bb039d61a80a),(4,0x64944644444,0x5090f4d802d0bfe6c9b20206ccdb2a9fe75043073439a3a42a0f45118001117ca),(4,0x464364264164,0x6c146004cb7b54d36c4649ba0119673a0446db76f36c1c62de888c1c2),(4,0x184084964664,0x28002a6f416c0285f6093626db003925ee531f0ee6c3877314dc0b072750e5b23a6),(4,0x684484384284,0x12bf2400000837d92180017fff49b6de10000e5de2a86c0021e3fb6db6dd183280494c28d103000dbb7456),(4,0x106006984884,0x182922e4155066005abbba1d2332537000a236809db613425d2994189647f302005e5c3001c201739364bb7b9e2),(4,0x606406306206,0x80e963b0d0db00cafe3d5122bec00665ee88c00493e4c3000a37281060d90dfa6d80949a336b0b6),(4,0x216116016906,0x18c3a1bc3014ff280dc81cb7cc16e2db26ad359b6000351f030b84c009830001276c4a0fef302376),(4,0x916616416316,0xca0d543600cc780013c7474a30b125e8a21b6c628f0ad1136048e580014cba7936c188c00885f818004acec3a),(4,0x326226126026,0xc34ae00b9990d56c579e390073481e6001f269847a1e888410d1b926d926db70a3c1d953a72),(4,0x36926626426,0x1b6d02713c5d203886a00cd810f9f1fc6b0c4d800837e85036498083fe000653a5b40002caf16),(4,0x436336236136,0x1007ebdbd6db005aa9f89b6db936e92800281beac31b7b7e8b9f8029ede43c80e96e5062),(4,0x146046936636,0x6a0cd03709b60005753f5900b03d826a02f8e639005011f0078d76358600038abc5b012b3d92),(4,0x646446346246,0x36dba6d5230b6e37204a0407d1d3c8d9ac2225edd263a53ec00c12778001f4faa),(4,0x266166066946,0x39a59d3361916b5d0e588e5153346e9b0084534b180036fc0017ee92a600452c20e36019306c12),(4,0x966666466366,0x8c120d803d0b5f69180a6bbdb182ef5d42536db05a4dcea062328039819ed840669b06),(4,0x386286186086,0x236edb001d17ba6e02afbee8043060e161de80730c04f00684c8000e5bf466c00407ee8f1324bd182),(4,0x986886686486,0x6499203b4e629d9aae886647ee6db64c43f6bb7c2825101117208915f80859a3f6),(4,0x307207107007,0xc27ee870681814fe7b08a146fed57062149cc930425a098611d62d1b39b0024bfc36c011f87e2),(4,0x907707607407,0x60b3fa335b0136ad0936da18024a1e402cd80b495edd36088d34004567b032402f9d2),(4,0x317217117017,0xc595b4152000554c00044fa2b36c000ac1e2ed9110200024ee815b00bf674e536db54d82),(4,0x917717617417,0x90f30800c2c20b000217e868529cecd0001f6e8ca6db5234accf00103da813c2affa0014c59f8e436db2),(4,0x327227127027,0x8019857f119b17394c8d643c7b04547474c15c1fac1089d700fd68fd36002359e0200923b14e),(4,0x927727627427,0xdb6a30c22d739926d85c0b8004bda639007bba3a48d9b4073075064c16073635200a),(4,0x337237137037,0x304b5e6d99b6097993a0a6dc3b2025ed0b61914131c486da5a50606f0eea0a9808e74e8c307e8d1b76),(4,0x937737637437,0xd82e60982c06b2e1b4088436e0c0421994129b60f43419326002c47a1b00ae92f46),(4,0x347247147047,0x90b3738cd25439803f3e29d02ca0f035f96d82202f93002463a3d23f3cfc4427b2c5d15cc06439ec05fff376),(4,0x947747647447,0x1000743f6c9801696e9c937e6c102a501a74e003ff68a6c1814f43a4db002ed6f9a66d79e2),(4,0x367267167067,0x3608ddd1c6de3980d7a18600083380b0380029dcf14af3a395804a3e000630f05b7021fa),(4,0x967767667467,0xa1802497be086f1206997a2ad83b13c000f4dedd236c92753e696fc400ba4fbc66c0edbd0d0c4cebdb2),(4,0x377277177077,0x60393d35980389f76ca0a05906a005231fb0a9a0022add009127640001713f1994bae01463ea086e222cbb7442),(4,0x977777677477,0x70029ff3250746dc0035cdc0522809b026112fdd1341b0e2f15741500ce291ee88c0019e3c04304d5bdd2),(4,0x387287187087,0x36db560c3c7a85a6037f38000bcf445b6d9268807bcd219ec32b47f5064a1802dc5ec5b6c0709a5a),(4,0x887787687487,0x218011e4f67842cc874e46c96c01d570f04c8073356b01110e6070f4db000203f829a415e),(1,0x987,0x61b6e4d847be00bf5a12)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g13ok : ∀ e ∈ c10g13, c10valid e = true := c10good c10g13
set_option maxRecDepth 50000 in
def c10rows : List ExplicitEntry := (((c10g0 ++ (c10g1 ++ c10g2)) ++ ((c10g3 ++ c10g4) ++ (c10g5 ++ c10g6))) ++ ((c10g7 ++ (c10g8 ++ c10g9)) ++ ((c10g10 ++ c10g11) ++ (c10g12 ++ c10g13))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 19)
    (selected : c10mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1)
    (hrange : 6000010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6500000) : p ∈ ([] : List Nat) := by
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
      have hb₁ : 6000010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 6500000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6000010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 6500000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6000010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 6500000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6000010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 6500000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6000010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 6500000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6000010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 6500000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6000010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6500000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6000010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6500000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6000010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6500000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6000010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6500000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using hcount) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H4_R1_H2_R1.H3 := CryptPrime.PacketNew.excluded
