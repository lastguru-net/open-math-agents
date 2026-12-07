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
def c1pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (6500000 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6500000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1)))) : p ∈ ([] : List Nat) := by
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
def c2pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (6500000 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6500000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2)))) : p ∈ ([] : List Nat) := by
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
def c3pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (6500000 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6500000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3)))) : p ∈ ([] : List Nat) := by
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
def c4pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (6500000 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6500000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4)))) : p ∈ ([] : List Nat) := by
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
def c5pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (6500000 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6500000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5)))) : p ∈ ([] : List Nat) := by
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
def c6pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (6500000 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6500000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6)))) : p ∈ ([] : List Nat) := by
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
def c7pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (6500000 ≤ (Nat.ofDigits 10 t)))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(3833856,[]),(3850240,[]),(3847680,[]),(3833984,[]),(3842176,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(3850368,[]),(3835008,[]),(3843200,[]),(3851392,[]),(3847808,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(3837960,[]),(3834376,[]),(3850760,[]),(3835400,[]),(3851784,[(1,0x0,0x5c3f61440184792)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(3833928,[]),(3850312,[]),(3838536,[]),(3839560,[]),(3847752,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(3838088,[]),(3834504,[]),(3842696,[]),(3850888,[(1,0x0,0x2211e2)]),(3839112,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(3835528,[(1,0x0,0x6d5282a)]),(3843720,[(1,0x0,0x26e199a)]),(3851912,[(1,0x0,0x10fdd062273a3a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
set_option maxRecDepth 50000 in
def c7rows : List ExplicitEntry := ((c7g0 ++ (c7g1 ++ c7g2)) ++ (c7g3 ++ (c7g4 ++ c7g5)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 13)
    (selected : c7mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1)
    (hrange : 6500000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=6) (cut:=7) (depth:=0)
    (prefMode:=c7pref) (by decide) c7rows (by decide +kernel) (goodAppend (goodAppend c7g0ok (goodAppend c7g1ok c7g2ok)) (goodAppend c7g3ok (goodAppend c7g4ok c7g5ok))) hp hl selected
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
def c8pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (6500000 ≤ (Nat.ofDigits 10 t)))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(3833856,[]),(3850240,[]),(3847680,[]),(3833984,[]),(3842176,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(3850368,[(1,0x7,0x1b6dc30c6)]),(3835008,[]),(3843200,[]),(3851392,[(1,0x7,0x6dfba00378f16)]),(3847808,[(1,0x7,0x302f0e6086d8014a78a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(3837960,[]),(3834376,[]),(3850760,[(1,0x7,0x1014e6e9418031dfc2)]),(3835400,[(1,0x7,0x136a6dfa)]),(3851784,[(4,0x4310,0x20b747b1c8841e033e747e834c58c35086c51307d4980aa0f451070b770a),(3,0x765,0x504220e91870931305c9dfe44300267fb583d3ec62)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(3833928,[]),(3850312,[(1,0x7,0x4c393fe4148dda)]),(3838536,[]),(3839560,[(1,0x7,0x160d99b0214ec2a)]),(3847752,[(1,0x7,0xde18449a1a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(3838088,[(1,0x7,0x30c3eec39b018beb022)]),(3834504,[(1,0x7,0x2040a35af54046)]),(3842696,[(1,0x7,0x30317ec106c9603647406)]),(3850888,[(4,0x4210,0x50e60a457e28a060a07323a1111f88d936d918273bdfa),(3,0x765,0x11d362080acb4864db3307ddd059b213c3d8311da)]),(3839112,[(1,0x7,0x35821b21a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(3835528,[(4,0x3210,0x829cf5808a002febdd287c28398f4ac86eb601313c19a066f08188c1da),(3,0x765,0x143f466ed20cc6b269646c130100a2316)]),(3843720,[(4,0x3210,0x18021078b6505427db28308509443d36c10ec4d20c4356),(3,0x765,0x50186c5b08901d46b030249e8c66da1b16)]),(3851912,[(4,0x3210,0xd6126d8a0dbda1180356f0460d84f7c20971fe6e6cdb06),(4,0x7654,0x30727d0650dea6db036d936d0c041bfe886a24db9ca9a2a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
set_option maxRecDepth 50000 in
def c8rows : List ExplicitEntry := ((c8g0 ++ (c8g1 ++ c8g2)) ++ (c8g3 ++ (c8g4 ++ c8g5)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 15)
    (selected : c8mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1)
    (hrange : 6500000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=7) (cut:=7) (depth:=1)
    (prefMode:=c8pref) (by decide) c8rows (by decide +kernel) (goodAppend (goodAppend c8g0ok (goodAppend c8g1ok c8g2ok)) (goodAppend c8g3ok (goodAppend c8g4ok c8g5ok))) hp hl selected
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
def c9pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (6500000 ≤ (Nat.ofDigits 10 t)))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(3833856,[]),(3850240,[(1,0x87,0x21a02300c217ca)]),(3847680,[(1,0x87,0x36c0638efea6d92)]),(3833984,[(1,0x87,0x46001473f055ed1b0003fef9a)]),(3842176,[(1,0x87,0x9086372d8d0860003c6fb6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(3850368,[(4,0x85848280,0x122e8ab6db8408129b067cdc288a0ed30d1d9a372626c2ea0c86ce),(4,0x47270786,0x36c00231f62c8005bf940c1c46e0db6091b6dc902236000549f3306901a02),(4,0x87776757,0x2105a409ce601d1f60d98024ee170849f7698215ac0029ab4b2836ac80222bc8a07800f9bdda)]),(3835008,[(1,0x87,0x30227f62886d9a)]),(3843200,[(1,0x87,0x9b09eae7ef641192)]),(3851392,[(4,0x85848280,0x4cdc005417d1b03e186f92612bf21911b729b6d82c005a7efd36f8a18cef6cf32),(4,0x47270786,0x286d96c0879743949e0b9d67737b66539cf99e4165f780042c7418dbb9c28663f001207a043006b9eae),(4,0x87776757,0xd3150dbf4224eb1400afbe41136f56c30b29de28c0235bbfd2000685f8e)]),(3847808,[(4,0x85838280,0x21b01979a02b013d9f70e80ec8e0058cea04a618c35800181ec69801f0fd3101ae1e8766d10fd6277a),(4,0x37270786,0x2362ffa15e76d385370506d8a29334000b687db8cf92e86194f3000d34f89b066931fda),(4,0x87776757,0x344f3037f6c364c3038e5f7e60953c002217c19b02d72f6d0db6fd323a0fc6a0001a8f8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(3837960,[(1,0x87,0x141b63010bdbf26)]),(3834376,[(1,0x87,0x1830004a7fe30681d5019a)]),(3850760,[(4,0x85848180,0x1766c86c448980f5a1f80814916c7330db47b60cdab26c120cd801ac7ee6),(4,0x47170786,0x169f43e0b15ed9a28001ccdf8308c862a6004b2fd5e6000e75f48a06249aa),(4,0x87776757,0x1b613ae8d15a334c809de70599a334424647434d2db149b122cc6cc0474cf008e0f72)]),(3835400,[(4,0x85838180,0x19234853199c4e8f4dbe1015d85a1282450c005ad752806d9c0cb0141c9b002a2f9a),(4,0x37170786,0x1b6f0da062027424e88d8c8bdf89a6da988bd0bef10a060460021679a),(4,0x87776757,0x304a0361d6006a77954cacff7c42c7b9d204bf7b536c111800c8df75419a)]),(3851784,[(4,0x40301000,0x254d1b4c948be120447e6196876a21ba36510aaf6c136005abfa5591700818f316),(4,0x1806050,0x431a36aed5865483fa19cc3497b0223153014b4e13d0acce942141b006f5fc2),(4,0x51413111,0x6c805a9bfac436eb68ce8ca3c6cc1874ddee11a11d0c533e8000813f5a13283000d13c0b677c8df1a),(4,0x13038161,0x60188f39a01f5d3c89b0452c00527cd08dea201fa4c36f6010438d30044fea36fed6),(4,0x63534333,0x8db1102474bb083f5f99a6db47b6dab237eb6d8a),(4,0x34140483,0x4bf3507adb00ab9de08b29c00871f06818246c378336c1b6dd3300332fc6a01d23a12),(4,0x84645444,0x20485b800402d016c005bbffd3685a3000a5efc4d874a2cd80280457b000f6bcc9b6f4c2072fd9f72),(4,0x45351505,0x14362f6c0540c00295f5b41241b0ebc61ede000a4f81f30887298d18f364c46c4cbd05d1a2),(4,0x6856555,0x69d3bc6f3a6db3313dfa0a9803db5ee6c41abd6c3b36013df85605c9a1a),(4,0x56463616,0x1b60e1c71d872981386bfc4ed2097de00452e8f0858900124becc3051af3ec5a),(4,0x17078666,0x260002cc4fa70acb9ea204fe3e723629436a1f372a10c034e6fedc92e),(4,0x67574737,0x1437308fbe8e536004ffeae6dda30181d5d081ebcd8a4ddb811172b1e2fc01a1a7b2),(2,0x8777,0x30065a3a056c14c76849b014901f9360941fb26)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(3833928,[(1,0x87,0x9c7ce0c0128ffa)]),(3850312,[(4,0x85848180,0x18014a7a865ba72b078885cba2421bc446e0db76813af60f9381e3ada4a),(4,0x47170786,0x92b810fe866db95201206b030c366b10f3d06fb7ac6c2e800bb37988d92),(4,0x87776757,0x1834d3509399d1ae8d1984adbb00a86e936c8820dc00851b029b6dc1280de2)]),(3838536,[(1,0x87,0x1a840551a22)]),(3839560,[(4,0x85838180,0xd84654b2808c301f67d009e4683b6805234b494c338f9a0572d354080454a6c12),(4,0x37170786,0x21bf3018fdb04cd80315f25935f4789815de102209a2d401311c1d40543268277452),(4,0x87776757,0x86dd1b60d240080ed5a3448e5f98b2354c9d1fca0a30735d8c6)]),(3847752,[(4,0x85838180,0x109376005bfc85880638ce425c89210082d360963ba59901ef37e80cdb3186dea),(4,0x37170786,0x36ddb36dca60c68e7890db679b646db6dd4d9141856ee5072),(4,0x87776757,0x8131f208602e5f7e890ecb00d37093000e71a4260d8b600db0271f902a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(3838088,[(4,0x85828180,0x10faea0c6db14dc9b017d1bc9a601b0f50c11a26c03fbf421b6c5e),(4,0x27170786,0x86014987f26daa6de31546504270f384d84046c00c6df48ffb8092ba62809bbf46a),(4,0x87776757,0x4db302d71b109a40c8c022fea1cd0bdce8510534644707009f5d21b6c0254879a)]),(3834504,[(4,0x85828180,0x61bb6c04601ee88fdb6f5a64a145336e94637b080a91a02),(4,0x27170786,0x8df0800e3be0a093d6003bb680618d1e003fcfcdc8e8c17bcf531e86c01766d296c02aa3782),(4,0x87776757,0xc96d1940c6d9336d83b0c1cadc2801421b63bd36347707c3d0e50a080d07a18a)]),(3842696,[(4,0x85828180,0xdb6d1c0579d1d25003e7c0050bdc104cfc8226c008fffdb0074df65305fdc0088b4036030bc00515a852),(4,0x27170786,0x80087ef03a1929ae5d31368f269d60031069e8c00527fbb6d304cb199e80585f3d83e6),(4,0x87776757,0x36ec9a26db9b04d6ec311833566c70804c196b2c044d804613d099cf9000149fca)]),(3850888,[(4,0x40201000,0xba3281bb4c006101f466d99000a7bfc88e4d97051d1d6c085bb064600a17d8a),(4,0x1806050,0x2007a85f5086cd3140c30daa2813346262ba5a6d39421ba),(4,0x51412111,0xc49b34832239b41020042c7ba7280010d3e9db0040afb84400d55800905b003e118041ee505a),(4,0x12028161,0x9802c0d8836011a5d008fd7200ffa7b736fda686db7291b626c980751a02),(4,0x62524222,0x35fee003e4d35cdc0f413cd413a64f2025b0402e60e640da9b0042c7aa6d800207f630db4b7a62),(4,0x24140482,0x61b624e58d059b4833314357991807377c1302d5da0330f56d806),(4,0x84645444,0x11808ab504240018af2088800117788876f90d34a746d920dfb638d8048ba22),(4,0x45251505,0x4c00c73e843f610364d80fe7b4536c0700f7fa6191c48183304346df3fa2906157ec5a),(4,0x6856555,0x26480281d05c4626c0aafdeac113e92b180002a8f17400c0becc5f95c832),(4,0x56462616,0x4d83182300d3b4d4d8024ef64464133c81a8026db4214c63a126c00818f836a6a0c00ba0d8d6),(4,0x17078666,0x18604b063fd30440107d097e50c8db6c00607e69820f74736df334838350336123a35e),(4,0x67574727,0xd819be8b9096c8df3d0d20604f21c30d90983f6db05000376fca6d0b62ea0046ce),(2,0x8777,0x2c04d80e69ea1098617ee48dca)]),(3839112,[(4,0x85828180,0x50b2e9dd04b60980a7c246c0380be03063eddfb1c8402fdaf60898242cd2dce2f0e6e88db00d17f26),(4,0x27170786,0xc1b0113fa20c114b728351836ed82146c4aa1800d55f86c01d3fbe482ce9c83036d82),(4,0x87776757,0x2c0fb6d99b021fec2936d9bb05a5e92b6db547cad1826d91812b6e008cbe82e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(3835528,[(4,0x30201000,0x64ae009c9f330418e6d83639ef90f131d31d381010221b2747336289f87439795805c9a02),(4,0x1806050,0x1060cce9e7840c91b064d15b00237e900138781bb4224f6d998326c016b7366),(4,0x51312111,0xd831eda2118230300159f4442db79898f4cf2029919b6db649317401c20f36),(4,0x12028161,0x11800d82ff087e9b8556a7638db94dbd730ba54fd1191b01192),(4,0x62523222,0x301701721290c449a5a22db0d74d0368450edc83c6482bb921dde4095836c4de2),(4,0x23130382,0x69d94003333c950df2d80734fede6187b57a39b6c54000887e8a0db36),(4,0x83635333,0x415156a1e0b97008ffc805928e8c4c4056f6ed3234581229edd361072f431b605803a2a),(4,0x35251505,0x18410e8a2392a756a12c3a01146d18c5b807f79b181e7fbe4db4187ed03f6),(4,0x6856555,0xa18087f2814c31f875c8688b5969e4e132c18200fcedfd7101ca6c00557d0c10021e3fd2),(4,0x56362616,0x366237a9011ff42943a6d9980b50afc69b64b03a3e500a),(4,0x17078666,0x1b0070b7c1459ce9141c27cfcedcdb81401bd2beed4c008ffd8982),(4,0x67573727,0xd036dd36ed6c01d5fb1590811a8720a88041ea70886dcac68d25b812),(2,0x8777,0x1b003fbfa36dcb9c13e011c1d43cdb36)]),(3843720,[(4,0x30201000,0x26f1653b5d604736ddac0b1f60d141b756cb800b65fab60c83ed0f42d6790b6),(4,0x1806050,0x2b1f47668132eebe83b518cc9842226795ee6c5cd588c7402),(4,0x51312111,0xdb6c98d8169a9982232067e01d81a340cb6d91bcbe8f56d92),(4,0x12028161,0x36df18030fd0d50d88d67fa1b6dc268351aab98016ebe8a86c0caf75a2a),(4,0x62523222,0x8002497b0a06d150db70b1fdb76c8db7ed804d58418a86e0c0641e62e),(4,0x23130382,0xdf3b0fcd80a331e29b005d07c043023827b4d7c409e02af69c4838536c8c01bdf903a),(4,0x83635333,0x1822b7b5541bf736cc0960d930f07d029b454065bb06c07e8c007e1a12),(4,0x35251505,0x3019497cc949e8d8a6d82002834e9179fb26c8c02297f250f161609fa12),(4,0x6856555,0x81337a86980314ff6a8e23e00b674d6c1ae3a62a1a40164ff45d189006cefb04dea),(4,0x56362616,0x100378b60990005fbd1c98c4b68461b6ca02d9d1498a61a5770030dc2),(4,0x17078666,0x1b6d92800487bd99b6c8db7722b62b493669859a6c09085f557a4a),(4,0x67573727,0x8379b776a07376f46c8649d1810002b2f14db6060630d31203966004a3d146d5234f456),(2,0x8777,0x160cbfae3c81110b8083fe40d910df181559fb86)]),(3851912,[(4,0x30201000,0x1977683541836c3f3ba30ce2fb1898227e8c61819c7a83246017a8fc14306bfb6c72),(4,0x80605040,0x509054d056494db1746d9086d94364c02ad618044d92),(4,0x31211101,0x60db88db321f590db9b000779f2cd208481c906646005e53c59b36),(4,0x81615141,0xcd030401814f41a6db6a8167f454f317e7b0f5e567466886d831a07a),(4,0x32221202,0x9938680d6d202ec00e27dd0c0da241940124bf333603bb7b56),(4,0x82625242,0xc0006dfeee21c3a2f15c00cfbd1ae4263674a48ca2e3f41ba06dc23a979aba0900a),(4,0x33231303,0x21ba59a05e86e20de70a024ee81717f5983b224b804c1a8139b029abed89fa),(4,0x83635343,0x61b9201bcb3ed36834082741262e6d0d436098958fb0c65ecdf6d92),(4,0x34241404,0x62c73003f5ca0230da26db3281801677f47cda27dc4d00c09174f4c1fed288df2),(4,0x84645444,0x6d3e0148678a8dbf4672d86d9a1811d39044492d308db350201662cac004a3a3a),(4,0x35251505,0x3340ec4f3b424cd9f7a8705e36c0a6db364408460055d74336d801387a2),(4,0x85655545,0x8dbf72428316ad401b0c8b78406a2038ba3c035c3e49005b8f4d36d8a),(4,0x36261606,0xdf39418d8ad5745a6d8192f9da336deb200560f14808051283d424d40d7d17a842),(4,0x86665646,0x9b6446da3301be4e410c5ce8b6409a9ec560207d2d4dc1b01044782),(4,0x37271707,0x13605e5f7843014e7b353686068afb054594d1b18749b00871ea6dba),(4,0x77675747,0x30c4310d835334842d4f9ac08580d8a85c04fe721eb6fd1000263f27c751900256df8a),(1,0x87,0x3690569c66d002)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
set_option maxRecDepth 50000 in
def c9rows : List ExplicitEntry := ((c9g0 ++ (c9g1 ++ c9g2)) ++ (c9g3 ++ (c9g4 ++ c9g5)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 17)
    (selected : c9mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1)
    (hrange : 6500000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=8) (cut:=7) (depth:=2)
    (prefMode:=c9pref) (by decide) c9rows (by decide +kernel) (goodAppend (goodAppend c9g0ok (goodAppend c9g1ok c9g2ok)) (goodAppend c9g3ok (goodAppend c9g4ok c9g5ok))) hp hl selected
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
def c10pref (t : List ℕ) : Bool := decide (t.sum % 2 = 1 ∧ (6500000 ≤ (Nat.ofDigits 10 t)))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(3833856,[(1,0x987,0x506ddb32dcc0001337ea)]),(3850240,[(4,0x986985984980,0x40274076144603745600014f74f630044b3e101341002f4b5bcd2332345e906dea40061ffd02ec3d6),(4,0x967957947907,0x8600a58f00008d0f32c1b24b36c027a7eda8204000713f348d80b91b4f330a4fd19a200c5b7b000208c7eadb6daa),(4,0x587487087977,0x60be7f80039ae90b40ec6260007603b4009b000728fd264bb6001cf91eacc40000907f84c2741f1de488231008e5fde2),(4,0x987887787687,0xd80727f800047af42d1111021830f5ba300019007cb991728bd9b36f14db6a6db2)]),(3847680,[(4,0x986985983980,0x14096b61f7ab6d4347e0e71c80ad98b46155c009bcbbfb6d9e62ba304c0049dec16d40a),(4,0x967957937907,0x4002b37de1b60001bc6f3484ab9b786462982dd8c002683b404283007ae447826dd9a0600c1747e2),(4,0x587387087977,0x8c060de00048fbfd50c4544f000fe75d87aa18004a6fc7b5168860099bde118016f7db848c27e334a3010b79ed9a),(4,0x987887787687,0x40552ec00139dd06cc2a2113a000382781e80c9163800169df44a6d8a44245a6436628b398000ab37808c7401dda832)]),(3833984,[(4,0x986985982980,0xe49700001733c0300008bffec9b3274f74324c2051fd9280a7be009c5e809b60bb0fe0000fef61811ef8004a3a0a),(4,0x967957927907,0x1529c008bdacf9141c1b7a82e1536d836c0d5b60000185f9221b62580019fe000249e74600005527fada0158b0001c6ba5e),(4,0x587287087977,0x36c16029bea06e3d02c02fe2e16d87ca013bd136dc66c09a0ef6c99b3353c7000308de826000106f92),(4,0x987887787687,0x11a78c1c21b002e19ef9085198339b729b600bfe7f360f09c00bf9e6a9b01accc001016cc294010a700099ba1c2)]),(3842176,[(4,0x986985982980,0x26d8001756f89b0006837d936db11b000181dee90266f800ba2fd91b60008153e508e8e626db00dab47d9a),(4,0x967957927907,0x2076a7d8361e9ff0005a7e49b6032489f736ed350de060000573792a1b6314b85a4a),(4,0x587287087977,0x2195817696fd0000bb4f92460104f0003fbd4a60076d7fd9110d7f68b42180c0000862fea8ef980b65cc136c007cb7f82),(4,0x987887787687,0x700114baaf91b600713a42236d8181a178000755f09b6c016fa778305ff1c00190773c8c006eaf74462c792f983a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(3850368,[(4,0x950940920900,0x190521a0d409b60064f83fe72353b000040ddfd76d80007b9ff99b6000696f1445168d80016678aa0a06ec86dc3209a2),(4,0x480280080960,0xc4368827bd7bc490323c46661e465d4cf80449f0fe10807e21d1c1806ae330747fa7a1aa86dda),(4,0x980880680580,0x2601d237b736ed36db72a44cc0a9fd00000419f634d5a86d80d0ba0064dfabece),(4,0x952942922902,0x624d9c83d6db6f94c34baa47ee6c004a57fed304b0c55fc21b000038efc34c1a5fb80c3e2ce003c36762),(4,0x482282082962,0x36520c3e00026b7023757364e6d03f8de8c8c033ff7685cb80aef000a1761b8810e5f002666e16802be53d8b400510e26),(4,0x982882682582,0x8004fe7b14d81dc0bed8a6c8992de0000acbf5200395ff2213e000dbfc1880088ad884d80bbbb61e26b3740107482fb2),(4,0x954944924904,0x1809c3db1541b00ece7ffa60cbd58001af3a8245e60301ed7f74c086c5a333fd9703cd8011a7f2506d82),(4,0x484284084964,0x84783801835800020ff6332f0b7c00527fe3561225807464b6de26c00ca997e9b6006239f44db2329f19fb98e56e4f580002c6f3a),(4,0x984884684584,0x20016560002b2e46db0037bc000a23bd360d12241ee6103f3279806edf78f200f38c7e1a1d7ab50f040c0121cdfae),(4,0x955945925905,0x236db6cdb04485e87838c1802f9d790a0c26da39cecdb0002b3e7d886c7fb0468c10c1bf22eec00067fedca),(4,0x485285085965,0xc81b96c6000441ee5b6db24981fe53983b4d4c8000939f8ea007f98534f21ba2001f622f84501fabdf6dd54d1a1a),(4,0x985885685585,0x60a03bd6cc00299a38046c9982db8b814dba4da1b60e1e872005d2274336dea),(4,0x956946926906,0x1b02519f618180101fe09e0a5e8f0b0231b42467e346cc430300195f069b6c002165fd946dd2),(4,0x486286086966,0x1b662a8ce479808727999b0091ded4880c888c001dacd15e6052eba1c3a86d988b04ab6e30001656eb64fbf6c0030e3d92),(4,0x986886686586,0x27403d7e7ea126a0003d6fe891b030427e006d73f6c204380145d8f91b3b2df8004fa3893613cdac8628d733000d76b80004a5ec6a),(4,0x507407207007,0x11b05857fb0034b72258182f04bdc9b019f65d1136db040ebb701b709b4805f002c46ba0d3000042bfda),(4,0x27907707607,0x367491d80027d7856c003e68faa40064f3bf4800226fba24d736e1ae8e6c00061ffcd0c166a000023bf8ad600001907d2),(4,0x627527427227,0x92b9010efa1ffe30dc3c4bbf6c8604d7fc009a0741a6218ac52ffe001499cc90027e7c0007317d1301df5a02),(4,0x247047927727,0x23315a560004fb7194082ef004a330000ac1e0660aa307dc182947cca6e018ed16c1b909b45430255f4348dc2),(4,0x747647547447,0x1b61c4365b16b91d0ec00bfc7a59142e1c02e4a53f514000504ef370b03c000bf0fcbb8360a987b30369b6c6c5526b982),(4,0x457257057947,0xdb06477739c66fab001a8bf853014cf9c80716fb59b000fc781b12ba7e000a129c0865ce860d8317ee001411f6a),(4,0x957757657557,0x140d8ce394c3b4db0c2d2e800004a6f879b0053070001247a09b0801ac70c000a5ffa514193693b00011f389cc1b68986c1166b752c5d17a000110ff9a),(4,0x567467267067,0xdbc66270afb6898c14dbd66db04560f6d136d928004f5ec6),(4,0x77967767667,0x1836c8dd81d95ee730d663b23cdba140f0004113ff1020008dfee130a02cdec110da9c2e1788460001447b2),(4,0x677577477277,0x6d800b37f6e93663300001d3fba4821cc0dca42076b5a60000757cc9b60001a17d1b891b936e045002394f7216cbc26b655ffa),(4,0x287087977777,0x2015b3c00725abe12f2b9b64c60000839f6cb4d824017a9743e360e988c971b302619e411a83124763a2a),(4,0x787687587487,0x403c438001d172893b460092fadf491c3a00032af7428c1d0dd26019060011a6862e260203e41926d8130a72970000abba1de),(2,0x987887,0x400a97ed4db042c7edeeca1b0000b36f236400003e8fda)]),(3835008,[(4,0x986985982980,0x1b01c5bcc159008a83000883f3261c3da0002fccf848c9236c96c00f726f9461bb76d8007a1fc6),(4,0x967957927907,0x283006ff1bc54003e73db3412afe0026d8fb1b0004f57a336db76ed8b7adcf6d92306e9e004b3741b6d82),(4,0x587287087977,0x136d898134f35eac430007991ec601314e04e4908cb30830128f800f707ff9080145afbffac1c12ba1ba),(4,0x987887787687,0x30497e001a16616db60002f87abcc0da5dd25967b02b049d4cdb6d09b44d20d86b1b00d58d192)]),(3843200,[(4,0x986985982980,0x430043ceef82a0c01d3f800241ef68cc02ad70002caea362d038f3b4c3209d00002b7ff919c0e8f59b00a83efb0500028bbe6e),(4,0x967957927907,0x141801fcb2ff7b6c00f1d97f520635361d34c31baedcde336004691f646c016a3a99329d1b158afb7801722762),(4,0x587287087977,0x241b006c08f07b0230f6b3600fefed81b0009a0bdd363fd3f800bfadb04b035af46cb2061bc5274650c7f00013267da),(4,0x987887787687,0xdb94a73fa1c216ff00133c9be04c1e80109dbec18d434018adca40763f840e19401896e0000604fb260001937c2)]),(3851392,[(4,0x950940920900,0x6c1931c005b678dcd8003a13db84ca84dcc3094da8015c19ec526c03cf95ed4c117bc0018c3d58c939bf10db96),(4,0x480280080960,0x1410a59f51d1c18812e6ce300002867e8ec16b5e0009f4bdd0206ed36003f0f64cdb66a6c0000517e8e),(4,0x980880680580,0x21b351b6d9a6db726c92d36a9782c000c857bd8c0023196dfa9b6000de8f15b6c9ba9f23406),(4,0x952942922902,0x430159ecf64b262df001d35dc9184e2c7d783af9c86884009920dc2d601a77b07361a14b93f960527edf2),(4,0x482282082962,0x236d926d924dca61b57f0009cb7f169a03855e381b6c000a93f2f3019a57b118001cdfb66),(4,0x982882682582,0x3001de6846c07f26dbd984000911cfb3c97817a11104321e43430426b002d6c0004e1d12c3c1e012d788d8000fef82),(4,0x954944924904,0xd8341fc00124e8860882d41da10dbe0c0d800144ff34c002cfe886c166eb8de6f10db1533b3985adb200766f9b00e),(4,0x484284084964,0x14360001d1fe8db00086bf9b3603dc057b16d0af00518e84db78c8da336c0d80b309a0a),(4,0x984884684584,0x170eb00227e14c0aae4d1ee9b5803dd4c730817f43f4db60643007a154736035c4f4566184bb3983b60ee738006b61ea6),(4,0x955945925905,0x1b000095cf866414c0139af959b344361e07620e7c043f47f47a0256b307109e40007083fd34a1c00e4f21920438d182),(4,0x485285085965,0x8067b7b37100646533cd230013f7d31493c0092be0000f43ee943649b02485a3e79015a0d8000ffa7211a9b1bf412),(4,0x985885685585,0x36db161b41c69839dfe0037f6c4936d1308137b6ab6daa488d3f35cc6d8466657300001b17aa),(4,0x956946926906,0x304018e8fb081a03506d99012d746e040017689feadb66179d47b16c146f8038502f2684c6eeb3283e6),(4,0x486286086966,0x3613c336000293fdcc86c1623ee78a50d91b600a31984b20836cc8686c1565c6fb44802b41c00042eee020000207fb6),(4,0x986886686586,0x21b874600034f2f64d8cdcbe740f98761e8c219f8d0778d056c3b21a808fa330003807e34d918df00401bd1aa1800acffd2),(4,0x507407207007,0x999167ec1f88074bedb765007e7b68466e6ae8788200d0af4b48015e7db24c4276e10373680001177d2),(4,0x27907707607,0x640a4c0bfc6a017f30f6c9b60001298f044308f1e580005ccf222a036760c06048ec4c1c270000cbe7fb5e7dc00079fdf86),(4,0x627527427227,0x4d8aa00277770242d1f36650018993a05086005e2deee40009c0f549b04ec39732792e6ae),(4,0x247047927727,0x2bbe016aeee08a30bd337ba63ae64378a80034af3b259b90000bcfdca200207cbdba6db6c8860033c7a2),(4,0x747647547447,0x302117e24d80004e3f647b5d0008dbfd0c01f8f7a9b62ca4c37426ca0d59b01c4e907d9400a7a6000cb5a42),(4,0x457257057947,0x36dba10f0332ff00017e9a33f9b3167f3097a02c753ee136d83297b800072df12c124780089f466583006e99ff5d1617d0dda),(4,0x957757657557,0x360002e13db0f12f00719f95301102f12013eb98a6db000b5bef99805ccc00081fa950c7eee3e846d80468d3f6e),(4,0x567467267067,0x600aa0f00005dcf041030000329f07e76038a99388d813fbf000568fa726c161fdc0003d9e60861e0f711d6068f9b006661e0cdb00131f82),(4,0x77967767667,0x1b46020e1d823037ec9018a6d8260d80f107eb64c007e58f89b6e950eb88ef29198320aebc2e16),(4,0x677577477277,0x1b6c6c187187039941810044ff0001493dd30463a0002e1d7f0864d00028e7b60f303a9dc00188fd0b0253ec12),(4,0x287087977777,0x6db6c4400216e86c7efb21a1b6000c181ecd85bfec003def7ba256730000830be4c98021a9fc90407ae56),(4,0x787687587487,0x50c0205f9801b2a263a3649b029cac000b93b4c11576b20172bed581087d800093ee772497308fcd0d3ca88e6dfa),(2,0x987887,0x6db6d16db74db7a4cde)]),(3847808,[(4,0x950930920900,0x2308f9980048771be8007eb9d36c03db247e986b6d7f660883c2fb00380d78370600051d7da400a75c4fd580c9dcde2),(4,0x380280080960,0xc004870750c05355c001733813901d87fd1b1a6c136c00060e9ee500105fbfb44c800004f5fe143fa0080bc7daa),(4,0x980880680580,0x86dbe36db000080fe93219a060e1586c14c1cefc114000b11dea6c0017bfeccd35c59800020a79b3502e2fa2702),(4,0x952932922902,0x2814b6e8d89b0ef67c001cc87b779b601542f4710c01607d0d936ca2f9340000d1b7f93133571f6aa180d22f4886d8a),(4,0x382282082962,0x63276d3efd6de03bcdbb136a01cd48f000044fe0453ff6d110c2f1b419e6c4d0f0001ae3ec98c64f800830f70a06016728792),(4,0x982882682582,0xdb004438fc1a0a4de0c0000cb7894836061645800011577900fd0dc291b6ccdb709b06a6ed1b9b0070c3fca),(4,0x953933923903,0x10c886db0005adecd231592fe0004aff44186c00239b7da2a1c820be785906ca2e2b0002febbdcc782f90649419a),(4,0x383283083963,0x6c002694f0660d85972f3094c3edb8012b346260b5de0044d73eee10d984378e9b009e76000567e93095ac80004f1ffa2),(4,0x983883683583,0x183605a725d8528600009ebe698fe8fa368100179fdaa6d9a80008bbdbf13f730650068d38963b4db001ff3f5a),(4,0x955935925905,0x1ac99a0332d9cc00411c1e6c618c04afe000093bdd3b60000c57f1d300009f5e040064a57c13056bae43516474602a6161e6e),(4,0x385285085965,0x192b73002c2700005abb8418a66fb6c6c07fa809c174407e6c00d3dec52002c0f01b6dbe4e32923ccc9954ae5e86ce),(4,0x985885685585,0x981b5df6c56c017f2df94c361381be8606c004b47926d8036330f12500287c1ec05e60f077800176f959279fb84a),(4,0x956936926906,0x9b6cb6504a3df8941970fde10009d6bd528600635e0001d87e20162d75be6c00e6b8000b3345587116c370fe),(4,0x386286086966,0x4d8299a7790c4100200da3460006ca7b18d199802697ec0c46dca6db00018f7e98099960003f5c28800047dfc1b646ca7c67ef452),(4,0x986886686586,0x5b60f104f00007d1e95b6c591b1b269e60ec300f13f124db286c67dd7b9984faca00005381e2a1807027b46),(4,0x507307207007,0xdb1d03d0db026c007e55e4c4600028e0f130c3d3bd7468cd803d8fa0db001da3df220004243e6340e013ff36ce),(4,0x27907707607,0x3c207bbd83d3604d66e0001fe1b128e35dc6d80019e07ba5d0b21984013b917ff1a600937600018af8ad90e83d0ee6),(4,0x627527327227,0x4d1a9515c08d3b9b3e6c080bb77d520c017cfbd617ffa36d94db26a124c6700009538146c8bd958004f72742),(4,0x237037927727,0x6d8090daffa2db142f2e9410314051f3a10c068237f5503a2bd0d8db003af15c4f36c2ff5c0f9a862adaf0008fcf02),(4,0x737637537337,0x1185218e000ebf700860717cc213603d91cffe9d7b8055dce536db26db0090d13fa8800079fecfcd79f4a),(4,0x357257057937,0x360079e77e08c1151c002fe7a0536db376d9b57da3218a62f81983c6c92a19830000523792a1b56d800d3ef76),(4,0x957757657557,0xc01bf702c0918e649b6c001307a36c16d0336613dfa31153f800a13aff6a1408c00300023d68dab200215bedd2),(4,0x567367267067,0x131e8c004e2fe06a7e001701f7500d8bd8008399fe13008f3fa62600b8d98436d801f0efb4d80274d8000925b0e9803cebfda),(4,0x77967767667,0x6db600006c5e261924e0016df0000285e64c1d29f8000cfbf86f2bbc9c0083c6f639e403e6c8649807d460006aad0d36c0420ee6db00132a978a),(4,0x677577377277,0x282edeb0018bfc20f41a7ff01abf4af17020000712278a88000266f8a46d1e7b722db631b6575c6c460fe665dfe6db2),(4,0x287087977777,0x433430c688db60209187e9bcedff7353041c936798138c1b6e8d801220f348c200ff5efcdb005b6a3dea),(4,0x787687587387,0x8c4e90f000a9ef61460033719f690b2e436dd3000e0cf768443c00004d6f850d8001c6bd5db0060ee00038d7385fde00ece7d782),(2,0x987887,0x430dbb7400e4ef00027e7e54d86bbf8005a3e62b0cade0002f78fba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(3837960,[(4,0x986985981980,0x50c04f91ef180003055f88606dab60f9f20000903c51e93346a880080fc000443ecd0c41e600b8f6ee034d9a),(4,0x967957917907,0xc0172fe000f00d196180137e1fc650007d3dc6da329d360047acc1804346c2bc883f4a218019d19fb4c18a295f1a),(4,0x587187087977,0x3bbf3236c324623b17435a33984002394f7536db915bec1b366db279b0abb77336),(4,0x987887787687,0xa0dbb4dbb4d8079383dd8a0c01b0a7c326001de7ba20040afbd44600a4edf26d8af121d0e)]),(3834376,[(4,0x986985981980,0x3ed600c5f302301600fbc73720d56532cf08727c001fa5fa9b001ad11fedb000c4efc4d8057a9bccc1b1bcc1ea),(4,0x967957917907,0xcb74000b33c136c96c04c79cae8061fe001a05f8a46db7084061c0e66040fed800194f2118c1a2),(4,0x587187087977,0x1986ecd846ec00d7395cc17ee43436c00016ffca6011458002bb75b40014cb2f349bd200903df2),(4,0x987887787687,0x18129eeb582af180092feb4d85675d189b60199a73d5020009ff9c46dca060008c3e0db64d406044459802)]),(3850760,[(4,0x950940910900,0x217e4000323fe12e6d0000a31e4cc1d57e0023ddc849b000887cda6db236c2ee0370ba8200038e5fc6db6d8564251e16),(4,0x480180080960,0x617ff802afb5064600529ee59b074123d10840d48ecd1aa6c1190e97b886d8b9a0c002f0f8b099ba306),(4,0x980880680580,0x6d89b08cdc0092fd4c61b95c0921f7530860012c7f811b600051bed59806a2b8000425a1b6c08f17f02),(4,0x951941911901,0xc80001b4fa1a06c886df00098ffa15a06191983886d8a6db318c7a3688409e0038ef820d7cb940d92),(4,0x481181081961,0x20abb0420b33f900000d3bf526c001027802cfe74906deb640005107e284019653b0d81e01e000d16ed6),(4,0x981881681581,0x3483250c08bd6f749b6f8db000582fc525e5d41c1b011076e55480c012930002a8cc088dc20cc7722),(4,0x954944914904,0x1b01375c7fac4be3fb74600465f46186da3e32db049b6d918062bb3035301241840f9e80234f0356ecfb16),(4,0x484184084964,0x93a7131980216d8e7114bb076f6db68a398473685001073e000794fe9cdb7ecdb96),(4,0x984884684584,0x6804f1638d181a044db531fbae00368f4a40d11f6a6d800133f926c057efca6db36),(4,0x955945915905,0x4618d9f56b3c85323003c2b7c9b001265f83982cac50189b6c96d8882ddb16282c0e901ca),(4,0x485185085965,0xa0002043c910964fee72f98609c8fec428c001efdf19400ff104ed2780031bfd8db007f583e2a0cc978001c3bc14dea),(4,0x985885685585,0x134de0006fbbe2200d4fa423437c842db7ae4644c02071f43e803a37000798e64c80523e395d004cd90d8a),(4,0x956946916906,0x3089f3c000de3d0a486010e33064c3146e886db0205ff2b20b95180080cf328c48482fc69cca4a570d8334040003c5fe2),(4,0x486186086966,0xc61cc00fcd4f630635e00369e7502c570181a7f9f260fa3cfc34fea0dda48b06413821fe),(4,0x986886686586,0x1436cd3e9e0004a45e2a6d58d557b8c36985dee000155f5a1b4e8ccd9cff29f81370da92b9074d80f7ede000539f42),(4,0x507407107007,0x6ca0c62de27810dd5c015edb84267d19b3418c07a3766186178f6968860b5cb6ef5a001bc6c0004c2eb6),(4,0x17907707607,0x46c11bd24f91180b43fde28c3148487816c0026957ca0bab94405f00f3d66da0c7587e0084466bc9ed6),(4,0x617517417117,0x320f43000308f17d42de8000da4fe184360073279ac0dd3800c57605980b15e0001737c8518d866901167780005b3c240af3a1a),(4,0x147047917717,0x801251b90d8003aaf4461036dbe3a0c074b9c8cc274db0e4c1ec76c4b36c1ce0b46a88604f6177a2),(4,0x747647547447,0x1436c046d10755e40d69d63a8da40508ebf4c66d80860ce448c000275f6750d8180c1b9b2302d87a1f2),(4,0x457157057947,0x1ba145720fb1ea0134398020bc3a8320a44f629360079d5f213708a0db000815e8db0013237b2),(4,0x957757657557,0x1b00be73086d8111a3ed926168372b61b19bb136e58a31346a9b6c4db26),(4,0x567467167067,0x8e808b4dcf30b7200dabcc11e21d1b148600027ffc548300032f9e2a60029677ca608abdb726c7ffdf02),(4,0x77967767667,0xe169e9751b00035df466208c761228190a0ce769c28bb1ec6c04f57b072058d36356d8a),(4,0x677577477177,0xd18c0287a4d852c9bc000b1bdc913e286001d7bf0a86349bb0004ff9813b603fa6001473bdc9a2e6644fc8cbb00a577a),(4,0x187087977777,0x6d8000222ff5b6501b6e44426cb601172fee9864ee86e21b72a00883ecd43585dac000cf7d0e),(4,0x787687587487,0x1803e8fb9660d329b9e0047c7a3cc360274d5d6c544b0123ce6ea180039f7824c0580d730376db26),(2,0x987887,0xc32e5e7b4781002159c28c5f80727d46c024e7cf27e)]),(3835400,[(4,0x950930910900,0x360634507bb6db6d11401aa6c97c9112db7ea72ac1b7030d2a),(4,0x380180080960,0xe5f6a0d804001e2e000320f66cc36082099d0698bcdb26fa28709b8110007ad10db2007ffcfa2),(4,0x980880680580,0x13746c01fdf66cdb6660f7df61926d8acacfc8623c3024db60002297d310dea),(4,0x951931911901,0x12000089fc520d474dfd890836303608806920cfc230f930047d17c1c4303173000a3794c01b37bc6),(4,0x381181081961,0x1436e89b05ecd9cc8b4f4008dae000428e35013ad71a6c01493d80fd390dbb650c016a57891b3c7b2e000775f0a),(4,0x981881681581,0x2808fd5c001c13a08eb602197c85257b5cdbb31831ac0026e7e863068c0e99873061599d000be23d9236662f1939066e),(4,0x953933913903,0xc3c5f6dea907c83244021a6b00014bf206ba0a24df444c155fb0cdb01d3761d88000c3fc920068698000709dae),(4,0x383183083963,0x6db6ef36001391e0e6db6c9d1b13ac7e566dba2286d9c68180273afcab6aa6e573a),(4,0x983883683583,0x136d9ac03d9fb6488c000a9b7c1b003ff83cd9409c11d1e327bf9b25b600128fda064ef6dba),(4,0x955935915905,0x6db6ddb9bd8c827bdb1c8ca7e610983001620bddc404707db15430ee49340474b7802f4b62130014c303c1e),(4,0x385185085965,0x6374580165760882fbd100b00f3f88c3876008bb893600d47628809025d09b17490d8150dbf6),(4,0x985885685585,0x6c02ce73dca8dda61bc3074de76d36ca136f30668d801dacf65b6db1469ef6000188f82),(4,0x956936916906,0x86c00039f7f1b6e937042e8dd0900d4fcc91019dbb000a65e6c9d809f3ed806407407db36c0009a6fda),(4,0x386186086966,0x60c02c0e4309e3e000d8bc59b60032f3e2173e400084fdf31006f8fdc08c0181fbc4cf02bcc60f5bedaa),(4,0x986886686586,0x1b00266f9e230600923dbc1d1810910bb9989f77f0008fe79a61035927fd060261780030fdea9364b6d92),(4,0x507307107007,0x86626d218439736d807b3bd92400131df14081b37b6c00d70fea4c0f0ce3e810a75cdea),(4,0x17907707607,0x11a803e60cd15360fb2dcc053601e17c0b093d75b3601f887ef12010379a2fc0c61f90c82d3f474e),(4,0x617517317117,0x421332ec003d1fd87981bf37b84600608d864e080daaa181167dec9b036abde221e0814fbb06a4181a),(4,0x137037917717,0x580096ae000611c29406049600f233a82b36452140b9d0c09100267d884837c24e008a0bc2930004fa3c89b039ca),(4,0x737637537337,0x36daa8031df0330b0ab0017c990c51000795abe530ab7731303fa8bd6d361ccc1bfb030e1dedea),(4,0x357157057937,0x310b17000037ef4640469e01323fd1086000347fed23008bc76018e0dbd340c3513466c4301a9449f2a001187dfa),(4,0x957757657557,0x1830f93dc91a83911002dc2d3dd30dd240d5975a9b68980949ea0a6d800303fe6),(4,0x567367167067,0xd12716141f76186009a643c54d9bb624639c0005bde34c36f92304a5a71facd81894fb2319ad60026b744a),(4,0x77967767667,0x234d570e0286db38450106b91da621c1801503416236dbe36d8009e00f14dbe1860013267aa),(4,0x677577377177,0x301eddd06c3200a68a98e00580085fa48860e847e04db76a180253f7e69b62600ce8f52),(4,0x187087977777,0x24180054cf55009317b66c458e0106700020de6128fb83609bc03a80ba42000080a7b210000d953e961b6daa),(4,0x787687587387,0x6c02c0fb745037888ed36c530084bc0010e97aacc4b36db68602aed866),(2,0x987887,0x18492f602a52dcc6db74959c600b9980010a7625b60240e8f6)]),(3851784,[(4,0x400300100000,0x6c0005137d880099b0004b1c2e60f67eda328180239cfb75903000737f2f6d8000578f44b49d80388ae1760fa518005585a32),(4,0x10900600500,0x182497b6d8db6095f64e143b9f6db8302a8e670860006f1eca16e6d8a6c04e91800098f98c04437281aa),(4,0x510410310110,0x10d9c7e5b000461784db1ff3b5d01983132c003d19d22185dcf3981b26db66b600783fc5172e40021a43ecc3609ca9e000149f7a),(4,0x130030910610,0xdb40310b470721a26db600011f3f94dc3294e631b216d8350d8a98161cf60bd9b73d8742),(4,0x630530430330,0x50c1fcce9c814e1e000e8bb1258d40024193f2b60050bfbe4b0005a7d4da2730801f00110ffb2c0191fb86),(4,0x340140040930,0x1820ddc7cf303409d679a28257fada36006f7af74c05b6bc00022af73c6eb13a128ae6ec6002dbf800037ef76),(4,0x940640540440,0xe04c59b68a4381985a400b89c240a698cc219b550ecc001dffee6d5a46801f26bc206a4047e6df82),(4,0x450350150050,0x31156313db129060f455d0d136003eb9e44c000fa7e29b063a6fb5641800404fdd10da1e3f390960445dee),(4,0x60950650550,0xd80014a7f1b7c88034f3a3c1900074af64db076eb5ff6201411f1a15cb9b6a61f1b983a),(4,0x560460360160,0x389f00871a80994075d818002ad6c226027ee72b61a80dc6e60d9fb90c686db46503b7858000665d4d1402178ce41b2),(4,0x180080960660,0x26db137033f256a1a9b6db664eef8536c0037277d9b7ea304708b6c220fae69ee),(4,0x680580480380,0x1450c4427a5f6bb8241bb2a8d86d4dbd4da6c451be0133f000058dfe66c013c36f8320013ff12),(4,0x101001980880,0x817ed70005abb122340053e474d480243b0006e3e44db6a9b60458ab85301b9d4e44db70a0268e8d9a),(4,0x601501401301,0x50000887e89f24c004bbf136d9b23603f1aafe2054df800d06ec02db0004a87e2b6db66),(4,0x311111011901,0x5413a31087fa1828a69be7362a1b8e6009800fef1a86ac43026b678cdb0005137d2),(4,0x911611511411,0x8d8038587f1807b9fdaa86a6ec00320e7823066d8052fcc6168fc01b81d8a48c2701ad8414cf2000e177e5e),(4,0x431331131031,0x1836f56c00397ef1621839ddcc47930092bc0ac002b31fdc43601cd6778a10c0012afe42bce01b7f12),(4,0x41931631531,0x3232b60084533085b02afb85324256435689b74649191c4b6181b641041d3fc4941800095fea4dabe),(4,0x541441341141,0x4c0cea89cc5308e1d0c9b601c4f000581982a460018efccdb60138aef06103f80489b9d6dc2),(4,0x151051941641,0x1811d7ec4944ba3749b1e723fb4b0669b0d033800910e841527c013263d18e5df460db6dea),(4,0x651551451351,0x6d991800443e8c8d9f1cd11d499c798220820371a9d1080649980336c00b27b8d8037a98000419c0e),(4,0x361161061951,0x36c000430791b44ab6bfa251277436a236a90181eee00509a8029800101f8286d9a),(4,0x961661561461,0x1d73d801229cf33405016405c837dfbb40db84d0011a47610d947737000142f1a50342d780c47e7218a),(4,0x481381181081,0x7d46c3f450709822e5d0d59b2483bc6840001f8f218005e17dd2500013f3f418fd90db66),(4,0x981881681581,0x180629f488612fcc00384cc05fc21b03601e71efd36e8092e7e0006bee806294278d10001067c1d0111468dca),(4,0x403303103003,0x6c00d777dd03f90006f1ef136d9343159293f3a25ee600b261fc094de01104f7c841ff6009369bc140975a),(4,0x13903603503,0x63692c006fda291b038e5f71a6e147cc5d633ccc1aa30db6028e0f6df26db70bc4600ccbe46),(4,0x513413313113,0x1823c58004b5ea32ce96007d7b95500062fb06b0caafda2403eee8e821b01d9abd8856005417b076de2),(4,0x133033913613,0x283000c31faba5bca0768f678084b8000777ff236a04402c7e14db0000577f26ce096e000d8b9d0c1818575ee07d0f6db26),(4,0x633533433333,0xdcc1b726bc2cdb6c9b4ff278007b93604db0102a9fa26c0013af91b6ed9402e58f800065be0cc00815c84a),(4,0x343143043933,0xd9177f4d01ac8e03a7e72c980191cbed48db8788003fb67c4d8044fed1828001633940d4572d182),(4,0x943643543443,0x980258f7ba46cf17b7bb1688602d5b77cdcf40d1059c28b18f00dba7220e98f98524800024a2fa43fbec001457a2),(4,0x453353153053,0xa603cd5029c7daa6e6d8497c0fd0140d82640c600c00128f11b10689f9ba4e8212f01bfa6600e),(4,0x63953653553,0xd8015a0fb35436e94d8005fbe69805c65bf349215b0cda3becc1826d800482f2180492bef6),(4,0x563463363163,0x12430285f60d60db62605f0f668c006557ee5a007d3e143c5c800085e1e26d800f9fdece),(4,0x183083963663,0x19f700acb9f937012f94f3b980786f648c1801c99ec9b6c8436c0012f7ea6c017efb163186f000362fa6),(4,0x683583483383,0x3501923001cbee462160df24111bfa354afe7326c87e3753eb586ae78002abff3a0ac016a39b36),(4,0x104004983883,0x11b910e61eb82b8d4db7883ec5b02b6c00e34df42f39d0000133fea10c00052bf331e4a6f00011a7e6e),(4,0x604504404304,0x1169ec05f063a18823436e669b0000823e210c2ee4af8536025d980032379046ce93e63c49b0a395371aa0b91a3a356),(4,0x314114014904,0x698086c2a6b5f7a21b2022b8f980a23be43669b6a100063b57ca40cdc9f7c4991b800896f36),(4,0x914614514414,0xc3058325a78f54db00bd377a1b667816b3bdcd8010dbaf362e3781c3bf6f64c17d3005a3ee60aef40001a0fd2),(4,0x434334134034,0x36c27764d05b6a071f00064dcacd880e522fe37e9f774006e0c9e8db025b1984886005e8efbbc72ee60e4000807782),(4,0x44934634534,0x10c057f83de1800bb7d12451600bd2ec108f3d1be4db6db850d1388d884c2cb2b842180a156faa),(4,0x544444344144,0xac0a37df1b6a9b00b91ef1086010e8fd536c0002cffc286404cb05f30466cbbdcf800125f621c5b6f801a5bd82),(4,0x154054944644,0x36de1b024e7de22caec007e39560701f8002ccfc4d075ee00993ec626b7376e4a0d243d3fc0246bc000179f8a),(4,0x654554454354,0x1805519819319f0042276210c1b7e6076df6dbad80c75c001e639c2001dd07b966db31263ee236c17a5e742),(4,0x364164064954,0x800d58c00075ce010d8c21360468ef1100374fdda1f36028ad18000617e691d3283006cc5f25b071a56fe6e),(4,0x964664564464,0xd00097a04f90206004bfb3f1db60065de24c012f9bc1186f0de109e06a0d96c1843f376ab2dc0180bf7a),(4,0x484384184084,0xdb926c2ac6f373b1eddd0000253fd086c0ae9600129ecc1de6d801397fe1cc0249f78a2408920e00012f72886c0002087c2),(4,0x984884684584,0x1822f6a0d5322ea1c866a232c70a6002b3c2f07860c6039c394c24f400160bf60e640b391721e5c687002797eb04a),(4,0x405305105005,0x6b05383620420b04e254024d68ec402a97b0e936d536df2620370173761e2),(4,0x15905605505,0xc33c1801493bd344ef7000bf9e044602a07b7e1b001387b3e506f9b6c001d9cf8281471800ad9c486ab78010518000617f4e),(4,0x515415315115,0x36c0002f77a8c180b23c852de1e324de0f7db6d98861a7637388600139b3cd88080fb0236db2),(4,0x135035915615,0x130124bc0017bfe280559b0007d2f2310008357d83fb019cfed1a60316cbb5606887c0ca0173fc86e4051b7dfb2),(4,0x635535435335,0x30d83449b8f44d8009df7cd1832b4ccbbdcae2670af3c4d826b63dec176ea0d937897eee000ed4f7bd01fad192),(4,0x345145045935,0x1411f1bc072be74bcd81afbedbbb68d0557ec0e6427a590603ae5fdbb36db35d899a0b1007ff1fa1a),(4,0x945645545445,0x10231ec0059fd89b72c7d3817ee002d9d8e12b3c06f3d8000fc385e690f76170f80165b0000a2b81c43001364fb26d92),(4,0x455355155055,0x429e002ebc782a046488db0041f7e0803345e049003918ff726db68ca0dd1b0046b97ba),(4,0x65955655555,0x62a2a6a0c56c64260076f2eb7986d8aea147efc2fe79d36c0de1abf89b0012fbf609b1607f79f1829119832),(4,0x565465365165,0x565ee04db27308acc0052fb0d1f36dbe4ae6e86cc84b506000e22f062300b5ae35b601536afb2),(4,0x185085965665,0x482e860b6c03aaf3800064dc489efe029e587cdb660aa30002d9d814332e6f84611a5abc09863ef0012f74bca0c019ef7ca),(4,0x685585485385,0x6d8017adf9b268015857ec4d9a5ad60004fdce400030ff7663c1ee6f9c98235b18000551a626d8164edeb300220f92),(4,0x106006985885,0x887c18bc0006cd9811810bf4266b0668206c1c779c98c12fd70009337120dbf21ca7c3a0001c27c2),(4,0x606506406306,0x36dead4033ca7e54c032607d93ed0a57469c2e6c2016386c000baba930ed920dd36c010ea7ba),(4,0x316116016906,0x360018f6f971b05c0000927f134075e27441c1b6a04635e7a123135073136025117b44d80594f6e080223eefa2),(4,0x916616516416,0x64775c00477ec25600131e503a6681200555d1d91b6e846762770003f6e472300a398002a8d11b7007210ec5be),(4,0x436336136036,0x68045673d500024efb49b6ec2000e2ae85a0d80026af564306d2e59f8f236042fa40d20530748f12),(4,0x46936636536,0xdb03d3d5c6b056d0e04d800d015eca80287eec226d880f15ad1c2180d335fc58436cd864d34210daa),(4,0x546446346146,0x37f680006da3f08c1204b4e4c049dcab6db15016b74396993540187bce221c6800308f76),(4,0x156056946646,0x481801ff3e610c1b3987e752afa70015e38c830fb80157b8dcdb7c400326e553608e7f5fb8a23a0010d21f82),(4,0x656556456356,0x1b008f66fe1b000494fab36c03263db39c02a341d8744601a5463ccc8cd20001f43f8c0635ec1a),(4,0x366166066956,0x62fed802a4e9c9b94406c2bec9d12c96f8136c2c63e9a4260258f0001cebe54c001f8fe5b6daa),(4,0x966666566466,0x8d92db002c927fd36c00786fa582c8e503766d59842297f64b401cf39800c1b62ed2a6f72),(4,0x486386186086,0xd036c874223d8a846852895ce9827fd19240f1a700616fc0cdb6000317faa900012bb78a44d94c57840d82),(4,0x986886686586,0xe3a80ebd2233334ba90a2f2180035a780441c02d5e462180e62fb80fc35014c300014a7a1b6dbc6),(4,0x407307107007,0x6d405b4d1c4db00040af6cc8db68b12fa68f98a000d283e0644fbe003bbf60cf360003aaf54db96),(4,0x907707607507,0x200011278a8c00be1f29181241de110014572b4400040f799b6003210f864db1200adc871a),(4,0x417317117017,0x80b5d0d7b2d4387982b9780194bfaa68285586c1a68309012478846e8a61cd8a2020689e7d2),(4,0x917717617517,0x3809467800b2cf21a6d924259000425bea4000a53c52303531a9f6b119e1c09b03a6e001f0f01b04148f0a),(4,0x437337137037,0x183608ec32366a5bfb92003fffbcc051a3c2c881f200c00115fb006e125882e8b50385e0052fc446db86),(4,0x937737637537,0x1b19a19c0019dbd8db6c9b192fee00050fe336c0c68d72a50db6a61212b61d9af36f5e),(4,0x447347147047,0x23702f86400181dfe88012d700085b85d80e91eb65002cabd4186ae790f9186c9886a06ed3aeea6),(4,0x947747647547,0x46c0022dfc4d961311c8cd852cb7c010df2906093bdbf3007b5ccc80fc95800220fc6d06db76),(4,0x457357157057,0x1b4b9bcfed8d8000e6bfce4d809046f1186db64998000375dfc9cc21782fa0998263e6c9a62e1493406),(4,0x957757657557,0xdb7c31c9b00a4ad7d9b6c000407e488070a25fa1240892afa3e6402f70ba0d0fce9f6e46),(4,0x467367167067,0x14223d2b906a3f6d1b6fde6d80077adeadb6000c0becd400eb9c6892f80577c8337040c0002caf9565176a),(4,0x967767667567,0x14ff0104f47220d0a2600100af3a408d2ac001327c8cdd2624fb800fef3bdb6dd880b04180024639d9b0250ec52),(4,0x477377177077,0x1b6d0d8478c8d886314f240689623400c4b60002cfd401431546002a0b4036c91e374312edd80946af5e8e),(4,0x977777677577,0xf29c007dbff99418036e10f24d91c917fc4b6d826d800102be6ed822f743f730257e8d5c800217fba),(4,0x487387187087,0x4ce7806af760080abff68901f873d4c0033a3e89b01341e24163dbcaf9c3bff3ca61759702),(4,0x887787687587,0x4092bed80037b3d0405d5272a7a2650c00b27ae5434bb98524db9402a8789cc056dfb1013dfed9a),(1,0x987,0x2006b76f3284268abf42)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(3833928,[(4,0x986985981980,0x36db884b21b64c076ad05db6c59b6ab4f936d83601ce6e886),(4,0x967957917907,0x310ca9ed4d8ba70474c4db47608330d11c4500984980761ce93007e77a2d84ebcc002dc5f8e),(4,0x587187087977,0x26c00309bc19b2732105e43a04e3eaa7a1aa906152630004cdc207240005ebbe09b304b6df2),(4,0x987887787687,0x11bc2414424ed6c00d87a3a504001e9cc0675fb0198c36c1b0dd380234d3035e)]),(3850312,[(4,0x950940910900,0xc02dfc900521b63640dde8972301002ef80400299e86e31401e4d3d34db64a860057cfe4a1ba),(4,0x480180080960,0xc0593cf0a0021329fe936000907f26c008c99fa982a6f9836d1e6b035b6d9a),(4,0x980880680580,0x1896f7313601105ef91f4e02cae6f930253fbb4810e86c6dbb4d200db5f78f466),(4,0x951941911901,0x6c034a4d30db6cfbab9f323f721b6f133649fd10cdb0002a4fb1803b0d8e4db6ccd800671fd2),(4,0x481181081961,0x305caf9096d80099bdb2601d39800113e9e60249f00055f7bb04ebec041d6b43104613b10880003daf7236df2),(4,0x981881681581,0x32b276e0c30db348da0adced82e3600a3dd0d110c015873dcdb20511c000e6f4b6db002583e488670b16b022),(4,0x954944914904,0x1b00183ef70864c2094cc307b5e00f3f70344004a5ea006dbb4404cf840e5ec0d3c7d8a),(4,0x484184084964,0x9b783140396547462c55bb0086ce8ad2b39b67330644b68004e77ba60b57d0a218989e43e6),(4,0x984884684584,0x6d800db479911468db24d941498000babcd3641df28a686d0db3e61fb35033010b6b04a),(4,0x955945915905,0x10e195c8e866c01b0b90b498055272106c0960dfee8649a00036ff3760588ca0364629cf6e803d6f30019a27c2),(4,0x485185085965,0xd5bd81c2bde8b74db9e07f983701a80b4300120de288c00d937b26787dbcf9e6c116fd82881031c010b1a02),(4,0x985885685585,0x294d1561079e006350f74da785a6f4750005c9ee5f30a2b9a08f9235f7ccfc87c7362f575036),(4,0x956946916906,0x36db0002e3792d801be760d50dac1942ee0231d431360f6096000e178408b6dda60098ff889aed1bc6),(4,0x486186086966,0x500320f80011c3d8c0bb53444db000623fe10221f0025efa08661184d1cc0be7c000581e0cc51f0e4284afe5002),(4,0x986886686586,0xf65e788c00273f506c90116f8008bb60c53dc09c7c82b50c00dc6ffc6db84d9ad63e7660430f69052),(4,0x507407107007,0x1813cb5c869860006d9e09b59300a001b189011eec208641373f8003fde86db7a9964db0013065012c00bd5f82),(4,0x17907707607,0x36de186005ada81261fbbcdb3a8364ed803a16f008ff9b666d801da3540d360212e4182),(4,0x617517417117,0x2836f5681804f91a43500557e001bff464dabd515b404c10e6b98114c0a44de929b00fd3ed93e05b2d1c2),(4,0x147047917717,0xb01b002f3c860c43d520c16a9fa2ae26602a65cc1a25143b0635005cf6f4a4c37c9801b6ba7391073334ed01a),(4,0x747647547447,0xc21c0221e40443602d61940ac436c8d9c4ea345484530046dd0140786e40922626c028efd806),(4,0x457157057947,0x6021772020d8bc00a92fe4503e017f58406600abafa26075f7375b6e51820c75a68fc8c034afc84a),(4,0x957757657557,0x36df1b62c801693ffeb8318e5c8339b6ce431a961b4574db1186d8a),(4,0x567467167067,0xd86632e003e868cd0dfa0808e8800424fa2db2412a36c00407ff66db0676de6d4c64a7b10e),(4,0x77967767667,0x6d1407800953a00db6d5230a1971a51897e0c0043bb6396462ee8f600aef481f07f9b6fc60006bbeee),(4,0x677577477177,0x185969c000df7a0907787a0128be87aa6dd36c8523601116102b36c560b93ed92),(4,0x187087977777,0x6da1500ab6c0ec3931071f68016c044098501cc20098e3c87221d0522180075d788436002649f16),(4,0x787687587487,0xf174608d31fa123661cc9200166fecdb6d523686d8242afa014a016a4d208c01f4f402),(2,0x987887,0x36ca0a6088bc007cdea9b0012c7e94301857779a)]),(3838536,[(4,0x986985981980,0x8c54322a12ef468db16c36099a0b160040c020102046),(4,0x967957917907,0x324983f1a0a6db6db70887ee421201a7d941efb1412cc6e75a021577bf6),(4,0x587187087977,0xd82893b614840ba18a6da2306c424a6a15187301bf7bd6),(4,0x987887787687,0x16fe883811d020626d8b1746d039089fc84222ee6c366301511a0a)]),(3839560,[(4,0x950930910900,0x466002bab9a871b6621475055436d0a1f90002f88f14db538c74e4045000027efb4a00d08e6698050bb486),(4,0x380180080960,0x4f8300c75fa07344ecc37d16cc17c1f6adb038193b0d7f2c2dd31f9b6dba4823d4774094a004ac5ed9a),(4,0x980880680580,0x40d218a0822600ac1e7ec506e49b7601edd8404e6db910da2081b1782af60060da842),(4,0x951931911901,0x23004a984182001c43fd9437c23f537a6dbe6681fd5fa80a65016),(4,0x381181081961,0x30db900189de08455d000260fe2b602573983598091ff602601da32801986f96dc2),(4,0x981881681581,0x1b25cd0e8e61be3e9cd280174b0f4b360048c7ba7b33a145ac08ec40ef004c668a98671d421f18316),(4,0x953933913903,0x400617a31362c435fc82b50d25c15d166189ba3754360a6e5b600d23ff354209c33b5086),(4,0x383183083963,0x2688a007304334fb2657e7e6e9982d2f482031ed8000567f843feba3426daa),(4,0x983883683583,0x421d3a6c56c403f07bc4d0c700601ec394c60d73d10001777e68d772001424e816db06),(4,0x955935915905,0x4601a07dba5b6cd6d80c06f620dd0d8c82f5b494324c87c1800131ff94c0dcd800da3c80ac36e3f40a),(4,0x385185085965,0x80c61cd89815a69a7268cf60c8ec01395362a385bb2182464036887a6a860eee3de2),(4,0x985885685585,0x207e726c01d2dfb22376b68cb6e3fe8484d1f0017a6fd5000d9b78336d83c11a64356),(4,0x956936916906,0x200bc634d4e03940750c586f7edbc36daa9b1be84fec08c0738d19a600a91fd82180531d7b2),(4,0x386186086966,0x21b769b19a7d7908708011ee5f04c059d34f61aabb0746002567926cd93f0db106dc04b2ab4f6),(4,0x986886686586,0x8173cc20764001e36948806efba0a4912ea1cce0c0a85ed9ed8009f4be931069f9a041b2822),(4,0x507307107007,0xdb636ccfb2e98e6da086db17c8334af20f721a7e709b05111f9014020e7da2),(4,0x17907707607,0x30804140784189b7f90dbb2816475c802c056dbb077e203e40d01300d71f7a9b00530e4216d8745dcc2046),(4,0x617517317117,0xacb9bc236dfa10a244d26400366ba624306034ae9a20e1bba5b11812a41b4310da2),(4,0x137037917717,0xd82086a0024ddb169809ab638c63af00065d3d511b02d0ebe8685a787b56295f35040d868b63e104a),(4,0x737637537337,0xcc395c9f283936028dca09443401a5c3a40888b7c04f5ec11f60344f20c9183600126bc8c1eef901e),(4,0x357157057937,0x180a8d7db9300e09a1bca096512b602640b9021180e45e824d03606dd2),(4,0x957757657557,0x9bb30cdff42b10c0067f789bf8e41926dc84fa1e26c0596c003e6d016d871ef1a22),(4,0x567367167067,0x61ad3bdf0f837b074db174adda0d146350a4db924b9e6d99c59a77000812d01986d92),(4,0x77967767667,0x1c45313a4898fe00a235077307d3e74656bb643f536dd8c1b00678347481d70c00696d25a34812),(4,0x677577377177,0x1360004a3e26db0680261720a69034c0f95ed90dcd80679cf588dd8947a1aa),(4,0x187087977777,0x101005b3b3a0da6054c03546d4308db6cd4db000947d121801447ba446c09d999b08f403a47c00101f92),(4,0x787687587387,0xdb530df26c0709ed56c01cf8be19b6c0db6291919425840680c5b60009efa1a),(2,0x987887,0x130005b0fea701b0003bbf9328008cdc001b7e1000864de44bdc2)]),(3847752,[(4,0x950930910900,0x528f982b0377454c03af15b0a87dbc0005abf226e58820b3e3b1a4086da223142fafd128d00a),(4,0x380180080960,0x30db51a07ecc36cc527c06e45efdc78599400b0067dd194835b8e65940269b2),(4,0x980880680580,0x362597f0004f7d01ec1ff3746336ddaa0746c007c3fec4000a07e4da3085e8566013868cc350d1c2),(4,0x951931911901,0x6c333b27bf0887d81ab6bfa024c0b0be000d1fa0b80284d41530a3b2d299986cc9b136dba),(4,0x381181081961,0x10a186c020fe000ccb0c0b476ae000a5d782c086bfb553281a219034668206d136ce),(4,0x981881681581,0xd83d52bb12232fa0011ca3c510018b7506581283f21a88c0100eff30010fe80a00636d05b6dba),(4,0x953933913903,0x8600949b40c8b127c20d4c0421f42980bb7c00207fc4db6e8856601a43424db666db2),(4,0x383183083963,0x1b6eb6c004443fdc402c7c86e504d8210d886ba76a184de2ca094db78b1ed7df64e),(4,0x983883683583,0x2647f09d409a0040af212cc6d8ed18889929a129586824460d0a27282588707ffa4ba196da2),(4,0x955935915905,0xcc374801bc18f34581b211b6f90eab5064a80975b98bc8050efb93018bf40a),(4,0x385185085965,0xbb1d1ea103000302fa29b12e9eda71b500b60c2176146138eb8402d30056d1fa100b57a1b76),(4,0x985885685585,0x1842e6095b72e98002bbf55b10cadee8e90479b76a78f309c0afa03350d81980addeba6a),(4,0x956936916906,0x141863662924000aa3df32c06ed36c56d82ddcbca004b00220eb0488600192792),(4,0x386186086966,0x80fd073910a02910461f0d4016dba74c0e4c7e9630cf5f3c0023a6c7a5e17509301b91a822),(4,0x986886686586,0x2024e3dd96c4c204730c7d127455b01a0e506a2d9d3d88009d9b4d4a3df30501607e62e),(4,0x507307107007,0x18005abec7860d8a620ec736edb78a5822800617b089807d9d8e51805d2750e6),(4,0x17907707607,0xc311fc9e8618600085bc9901ce4f21ea36c00414f8647df01979a5020de000560ff30aabe8090bccd01600477d840ae),(4,0x617517317117,0xd8030a9cc0af6422a4dea029b6002c23ef0c0b741ec3936c560240f708773ed8060dea),(4,0x137037917717,0x13600159fd8a4001607b04dbd7a3007ecd42512d7804d87614db003af2f04d432d806607c862),(4,0x737637537337,0x3bd7a36e0d9f52af9034c6449cd120146ba2260e83f7b54d80039bf14c0ab1760cdd1805bfedea),(4,0x357157057937,0x23011fe8fd8eabba2b38eec77434c11826929b03f10e84a11a797b00ba014ecfd0ac40003a1f82),(4,0x957757657557,0x408fe4e76ec043d3da299e2c7d3d6c4d12f6e144766c63bebc204461c1c0bded1d6d92),(4,0x567367167067,0x464b458891fa8387b4098e825a1e854c014e7efcaf6b4600142efd6413dcf62b63ed9b61b2),(4,0x77967767667,0x99c415800f8dd404a0019fe000b3f50b4453b6000492bfaba032c029b655757a11004d9f618820dd1a086d82),(4,0x677577377177,0x30181da5bb6df326d8c13bee8688600f36e834d04477000254d21f9260e450001427bb6),(4,0x187087977777,0x1007f7ec5159f4728b03840f8d0661246a10900d0bc002e8fb4db349802327d0c9000041bf4e),(4,0x787687587387,0x3400014d779a8607169d35984d51d14b6d00f8d29b06a0308e7a0a4f6819e587192066),(2,0x987887,0x646e963de41e9b6db44c101a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(3838088,[(4,0x950920910900,0x6c2870ea0dc65ce8008223a25cdb041a6141c7431664000065beacc04b0bfb60c80105cf66781dc5dc84a),(4,0x280180080960,0xb33ec364b44690ffa6265e13801e1b4631be178005b67fa5060160fa802e4033ae18000e4f6013604082d104b6dd0daa),(4,0x980880680580,0x1a0d80102bc9b0011e1faa60110e4810c869dbe44fa00019e3e0db6088648093dae27a),(4,0x951921911901,0x2418057e03e82877db689306a00356f6c9602e01e80a6db6a294d1b166c6f813d14745a40d82),(4,0x281181081961,0x52efd000303becc43a62f764000126bed3506cd8038ee50126d264cfa6238000905ed8db0002b3fea),(4,0x981881681581,0x1b6db1ad3b009373b1a88db84db0682e03800a2321c10d03749b00e82b50571c03b000d47b096),(4,0x952922912902,0x3002b91a7f1b62362ce888802d7780086b7f442dcdf336db636066896f054048c60092394103000230fbf6),(4,0x282182082962,0x236e146cd36555486438368158ef18414f36d1df9b50136d8b9009ab464430008f3f96),(4,0x982882682582,0x36db61b83776809b63da0a0d41936340f7412800cae34f4c3000f53ed48f168cb7e897b6dc2),(4,0x955925915905,0x47acc1889832903a0d949f30001503c0801025c8022af6ec1f8868037166d42d169e0565800833a39c2d3d1d2),(4,0x285185085965,0x236f8430204ba02407fa14347a0340bf0ba1a4175a3a3461177801a5c3fcc9b686031065012),(4,0x985885685585,0x2c8ea044097bdb3736db6a9040307409b1c9372218a38e700013f688840002d9f01002183dba),(4,0x956926916906,0xd80a0c37ba6bf9f7000d11696d9036c4db00e29eff5941b000f47f8a1800113ffb30c14b01a81a40053aefaa),(4,0x286186086966,0xb93c0249d2021180022af548011f9f74c8c15b0350a43333006f2f20736d5103655e00052fa73407939b0dca),(4,0x986886686586,0x6c06126ffc518ffd9800761d19362001c368c4d51800385c7b295581c264384db003173fdb6545af2182),(4,0x507207107007,0xdb6c1a68304400905f600400188feac33ee43e10ca0ea6c036de8c604eadc0004e1a02),(4,0x17907707607,0x68c63d01f50deb9e3175b46a6d43b31c53b000d3f8402438346ae427d0c00025ef13005d1c872),(4,0x617517217117,0x713e80130e77e446d8243aeb625236c47fb993360066bfc8db001fd6fa334d9db2056),(4,0x127027917717,0x11800f63bf5200ff551e8980e90f6c1f28000abde094001a5bfc9921025f2d7b92007356f06),(4,0x727627527227,0x136001e3678ba1b40ca5826080e9b56e7f840fcdb6d8298016f7ddb60025dffd4436d9bd0c244db40ae),(4,0x257157057927,0x6829144dc1d63494c8000ca67aa6dbd66d801b0f90166c193cc728050022f7b7a8a6ac02e5d40485ce0196f396),(4,0x957757657557,0x16009d6b000db5ec2d485b90daa406fbb800142763530154abef136c5b222340d82d3b6),(4,0x567267167067,0x69a840037c1f729a10846ea087423ff9f44736068b694e4180109f4326c206570003c1ec0321ba),(4,0x77967767667,0x36dce672847dd8626d800f0a7e18033fd252836a2a4b8001b6f41283600b3ebe99b0d3913e6094c00722ec2a),(4,0x677577277177,0x6c10c7f202d021fbd40142dc001156c0b8cccd41f26013f6c4a86f14d81b01bbfa83a),(4,0x187087977777,0x30fb5ac08506c000393f34db211de42546c8da4e43848c03009effa03449e7000413f266196721b57b61b5fe86e),(4,0x787687587287,0x1815468e457af324b00119c7280c50007830fc518000f47f71085ccbbd016306060890700065ba2a),(2,0x987887,0x26db05b6c151cf2d39c8080936d92)]),(3834504,[(4,0x950920910900,0x36dbe7b6c908033efc001271940250d1c7b5ec0027df7e8c000221f24f17323f413606c17b26),(4,0x280180080960,0x91dcc004f5ffd26000234bc508011d3614f4021c60d60265802ccf80259fa8391b012a1ed812cc0e09f60e0871e0023d4faa),(4,0x980880680580,0x30dfbc00c6dd18b01d4bedb54db05b0299e00231e6dd36d95c090ba851b0dba5d4194836002c8fb9304d146c32),(4,0x951921911901,0x6d807df03c8e39005dd05e9b00183a9ec61b60bfc146180c9b6deb9307b0048775fba6c03b670002416101ba41fa),(4,0x281181081961,0x19a25f21b8261cff19d0a96c5c25f69260742600226eb04213578028df4c5b003daf30126c00a73f7200704d05e),(4,0x981881681581,0xd94625d878601b7e8aa2c7964345b616973e844100481dfb68a36494016a30016073450d0d1f60009d9a3a),(4,0x952922912902,0x6da287fd1c3f3dc0013ffb6ec35cc860002c9fc390615f57625286d150027893fc4c088d380009635023212),(4,0x282182082962,0x1b6c001427bb6c02518e9c886dbf70b2bbe835138bc800152fda1808b1f60933201b0f9a2),(4,0x982882682582,0x8db727145d8f21af30414e41b0606e119baeb029b6c9224248037e8ec0a),(4,0x955925915905,0x228b21fb4304a36c000655d1af9b60010e2fd8c36dcb4c3afb6000959d0ccd80c1ffc83a60383580012a692b6d92),(4,0x285185085965,0x26db83639119e8e4db18ffb91430678c871e400ff4d800ce878181e42d884c0311f50a30ed5d86a),(4,0x985885685585,0x6155e7fdd0430016e5ee9606440d723609400db9ec04267f6000cf4faa603edf0001337b410d41b13c96f7a1a),(4,0x956926916906,0x36db2662801da9f5700159f464db4606a60749419cb9be3009ff4066377d6001606c210011d3000112741a),(4,0x286186086966,0x3836dca6d81c5668a9004de87b908046f9e103262aebe001126a0250a09e9f2ea00e28015d05bcdb6002b3fb2),(4,0x986886686586,0x46088f4f61c402b33800757a0a3003d43db8400644d3110d874511b6106731d0c14c0c9350636013afb96),(4,0x507207107007,0x3694df8690c864e186c00030bd4352005eebf8d99f6af21a9b8187b7368a21b34501bc04fe70fa88dd2),(4,0x17907707607,0x7c80132e64720eb05d57610123623e02520f90136d59b200b5471a03db0021cfdd362ca39c000323d0ddc157eaaf432),(4,0x617517217117,0x92fb00036dfa1b01229a1b2086d7800b4ee8a1797a19c80f863000c03e6c4e536d4c00a26f96),(4,0x127027917717,0x10094377f4db6ed2302ff03fc4c146fef930c003fdfcd811227ecd301a878402629333000ae0b4c6),(4,0x727627527227,0x30d80b001ae1e1001368cc011a2f66b30249e4c000c2ad3d1034c0172f21e6db166d8412d939021836df2),(4,0x257157057927,0x1301f1ffe843311dec0130742dd0635e73449060c85dd8f48e536c001b67ba2000f0da872),(4,0x957757657557,0xd80c25d8000409a41b14591ea12cc6347b66b0db07ca182175c59402b13019759a32481f346883a60fb26),(4,0x567267167067,0x2000f63bd5db600044fe088e0400e44b0001c4344730054de88c8dba4c106ad843b23466),(4,0x77967767667,0x755d0e963d25e80010159e2a0f4ff3f5b6dda6131980203e8dcc041cf540971006ac5c2037360014eb3d9e),(4,0x677577277177,0x78dc000f50fe2ebcc02383a3310001441f80ce7f002d5fa075042ded994362f32b44d580e4c00b04e8d6),(4,0x187087977777,0x195eb790cdd0dbd549478380021a1b02683e79804d0f408c31150d87a1dac1b04b3e764806a05022),(4,0x787687587287,0x36deb41b066db11b47300fd680983b28fca0e511d4600a85d429d811877426),(2,0x987887,0x456c088b46e969f2a0a1a30d92)]),(3842696,[(4,0x950920910900,0x4d8001ff7fc506db24dba21b320361e00188ec5188bef9b231600722b9a869860abdb16),(4,0x280180080960,0x578c01dcea0cd4010181e28892e011698406b6db649b002a2fcd46db0638e4c014eb0000cab486a1e2),(4,0x980880680580,0x20bfbb0df062cf8026c9f29b0003e8ffb376f36c000449fcb9b0009c3ec9c263e638022b34c4dc2),(4,0x951921911901,0x650d34c148364602a0720ecdb014cddd02db602f4b68092800af37b6046019cf27b2),(4,0x281181081961,0xdb01d423614ac1c80000e9ffd36db6660610b472a8600a7cf99b011eb90148005cfee96090ab000c25a42),(4,0x981881681581,0x1b370e5ce88071af444306dd3a63df2cd7464da0d59a118065bb14c404bb58004b2fc8002192),(4,0x952922912902,0x36db285e0660050baec1d30b1580482db008c52eb50048d80087f7e44503144c2fa726c257f46d9c81b003376792),(4,0x282182082962,0x60b8afa344831741dc0011a9d193506c8e61ce103180b04d834db6690db6ae4df1d00c8da3a1a),(4,0x982882682582,0xd825fb00114b4036f10206c05062b14c79a93729b00856e0002aecd0219f7ef316),(4,0x955925915905,0x10f96c5016f0002f9e8849b9400d9bc20448c17a000097bf0d9a7ecf00014434c543160a8790619078002aafaa),(4,0x285185085965,0x40107e60006d56c3ac11916180fd36d800550af627ed1b1dfe5abe8b6007f8c5ab003e4e418da023c598009829a1a69f9b6c000167fa2),(4,0x985885685585,0x97373810db04b1fa1cc26000810fd58dceb466b6b064983e0002767f9b6c0001937b2),(4,0x956926916906,0x50d80ffdb46202a7ae0001427a189b00881afd44342ad9b0e530423c3dca6071bbd05940a042200f84e74f6),(4,0x286186086966,0x30db78140027ccbe4c41755b4f7e506811e773f4d45dbc02b9217ab236c98bdb3a4a637f7f8004855a12),(4,0x986886686586,0x36c5831a7bddaa029972199b609ed95029ba86240088ac203543305d2c001271d1c3039d00020df36),(4,0x507207107007,0x4884beb00079e346622ff800841f89b0059c3080c40ae689b000243de6e601ecb80012b5b10e6db6a30df2),(4,0x17907707607,0x1385ea006d934c0231bfb34d80013dfc5936862a7bc013417200b6110798b611d4da2a),(4,0x617517217117,0x36de8529edbd65060002177ed40c1db840a9b008dab4d73056ffe41691ba5014356102a),(4,0x127027917717,0x13010730f0300d43ddb330b5600623347739f39c3200420fbeeb02fd1801027307a584f395816cfa4a),(4,0x727627527227,0xa1817060c000893427b418789c0014b7d3130c271a8bb04330da3118001d89fa3850039c8f60d2ede61057ad0410087ae),(4,0x257157057927,0x1b60b674bb03313bb38007b2ea049b6d8db0012fdfab92007a3fd40cd817597904246c686019c2092b3d804e061012),(4,0x957757657557,0x11df9b72a1b6d8000777f650207fd8a6dc24000a07d8adb0009e27e4e66320c86210a0022951a5a),(4,0x567267167067,0xdd0c26accd434c185eb07a4d8db608daac8000c3bf067e3460005e5f25048ff000fa74531eba34b6),(4,0x77967767667,0x6836c840001b93d54056c28bdd9e12156361d8201313c010917c843600c63d0130a3dd0cd9907f0ba86a),(4,0x677577277177,0xd2725a366b6005dcfd5100a8bef0943a3348cfd24e001620e6043280cc2ffa3a50038af6bc0c1b0b003a2d1c2),(4,0x187087977777,0xc2c5643250deb3a18563e52d08d8018024f34db36c290bb000837b404980098ff031e2c00f9f9ebe),(4,0x787687587287,0x1b002952f749800b388fb79b03de9d2032ef60c589cfd800037df218300159becd500071cbe8b02ecf78005bafca),(2,0x987887,0x9d31e01725cfc8578c280e461b6c61a56ffa42)]),(3850888,[(4,0x400200100000,0x22c4230075d8d216d8330b45bd0c2476b03336196de56a0241eefccd3670497b0244000a84fe2),(4,0x10900600500,0xe2a14ee906077358003fd3a426032eed0318095ac0016068c885b80005f57b987fd7c002ccf7c98ca9ec36d0d80420178a),(4,0x510410210110,0xc44dc013ff4390188fb4646fcdb00bf477fb0801298ca04376f4304c800027df82b76c04f1e816),(4,0x120020910610,0x404553a4a46055fe0c20662acf21b6dc98198f9b17cd80ae0f44611a7b0001d3ffe82000018bffd1ac99001c3b0792),(4,0x620520420220,0x26c20370720640263b8001d3e829b64a1bd829b00e143a129b6a983600d66279224004cfcd80075d7bb6),(4,0x240140040920,0x306c000a67ee627cbf43a9820b2608655ef0123c0d08db176d8020683e6d0001205f16),(4,0x940640540440,0x230346dcc9768000fc7824001083e02000c3bd7d32114c01d0f5838240f00bc635076642c180c0022bf406280026969f82),(4,0x450250150050,0x3019d4b4c12c4e90992e41cd9b362b6004229e64df3c30002463c9cdb6dbb7e),(4,0x60950650550,0x10d8936d526a040681d1f0815320d5e002d5e72606ebfee9260153468e46069de001e727e2),(4,0x560460260160,0x81af3c0042bf9012000e91fb660158c350330ab54e66db032d745ad80633f50843bc39b1b6dea),(4,0x180080960660,0x11b1486c000a82f74805f584fb286c06d3e0003dfbdd13d99000164f90c50721b95b663414066e60ba822),(4,0x680580480280,0x6c0166cdf46d8e0b2684a86c4436e9186002e82f311b605c8efe81590317d40c4009ab7b46),(4,0x101001980880,0x4db140b27ec3a4c01a279091127d01bcd804c2b4628601c538ff4db64a003e7fbd9be),(4,0x601501401201,0x5865e000481fae860767f8000275fa44041c7000c47a104fda83a6db532991c0107ba7280aedc81b460316ae826),(4,0x211111011901,0x6d13ffc002c6f41aa0db27080005e8bc8802416c5262fedc8428002fe7d536c856bfd893605b8fdc2),(4,0x911611511411,0x1600004a9fe99b60bf7a4f616ca0806b4b4ca0e11903cf6720c9300a1b78404c4ffce9e6c023338000eb7a12dc8024ba5e80e),(4,0x421221121021,0x601b1969c10cde9ccfca074db002d2a5f0a7e9000e4b8000971a79a803b39700014434d4618360ead1538d5ec00021ff07e),(4,0x41921621521,0xc3edf6001763a0280b71fb7ac2b9f315b601147e00011ffbb26d16582593d3c0506e0004eee88b0c008adfc2),(4,0x541441241141,0xa002644a3d8a397a000175dfa8c36dd90032a6d419c8db12802c9da0b79b03f5e404c2527801ba7a22),(4,0x151051941641,0x6dd28702a65ba626c005043c5208700006e9fb4c0538f9a008200080fc000812f443aa79b56d87bc0fd82),(4,0x651551451251,0x4c13056e626c1341c97ba64664179d20238303ebf9a62a1b520001fa5f48801bbac000294d35b481a),(4,0x261161061951,0x11b094a275c8126004a22fe4abb4736dbc536e0db6e530247be8132326),(4,0x961661561461,0x603fbf0025ca5e42017c1afb44d8057780055dd1edb8446e433fd418003dd4fd421811cb4cf076dd2),(4,0x481281181081,0xa00befdd20b062b8a03a48c91bdba1d436c26c3f2692c60506460a23d82005eba094db01006ab49792),(4,0x981881681581,0x200204de6a8661f5d7a2a6c057bfe60d7a3076a23a13981459802d1e0001e2e906db0732a7a7326d48062573dfa),(4,0x402202102002,0x1b4094b63e865b6d936001e17ccf25885800203ec05212f39060d0001b25eace2ce52d0942cf40afdc74a6),(4,0x12902602502,0x103e436d8401945a2a237e8c1bc0115b00017cfd02261b64c2c0f001e367b240bf4618531e15d39616263d82),(4,0x512412212112,0x2c00176fdd28603900d7c19805b3a823442065bc0015c6d89481a00e8000080fe2230022e1e48416081061ca),(4,0x122022912612,0x200a37619940098bdd39ac1800cdffb8200152ff14c4adbe6fcdb00090ff54db06ac14d421b15f160020dd409e),(4,0x622522422222,0x1364a06ee7218b025dfb34c4fc0e000c8ad4152705d81480afbf6f0d094fc3a81b30c142a70809b0135ae1002),(4,0x242142042922,0x6012874e30099bc0013aff86100020393e08d865f2d8000445b0cc900141b7a119b3c437c8626264ba79b6db76),(4,0x942642542442,0x98348333d2c2a237094d4363006b9d80bc4320d0ae0e64cd06680033c7b260001eefba),(4,0x452252152052,0x1b000b33cd300020dff76cef43c0027bec6b6d8fef21a522005a5fe8223003fffed26d91a200f99604a),(4,0x62952652552,0xd80378d34cc4f192031543626db24c8cdb6dd26c000edbea607d03df2),(4,0x562462262162,0x1b01b1b77e1fa2981d4f6b03282209d0db88dbe42d9e42946db61ac8c694dcd902c018a3760d00506fb86),(4,0x182082962662,0x1038e8e62b6d926207f5063107ca7a7840e99016063600fc2d1130048ec20d48446df81d802),(4,0x682582482282,0x36c56564dec1c46da26d846de7a19210307fafb609b03a3c74138e041692f430c1e0078b7421c05d40002702f26),(4,0x104004982882,0x73231dddd04d80603d0d0b93460c436f59b6db1a006c04694a860002d9fd58085061002),(4,0x604504404204,0x1188b307b81018eaec19b4c56069ec4898b3664a9cea06f506d54f0580bb50a30306ba1ba),(4,0x214114014904,0x1e8de006368fd5ed83132e8165b3cc9cc00f56d0598a38e6eded800f933f866d838b4fc86ce),(4,0x914614514414,0x17abe6cb6d126ddb36000966f649a3c017a2ea0450600f6bed520012a7d183f5ec192),(4,0x424224124024,0x6d8043c60006078406b60007daff430000b1fc4c02587eb07a23763be7e0711b742446c00044fe2a8a0ec3b6),(4,0x44924624524,0x402357629900ce0e9e88001fef64468d832cf9f46a20029b7fd16de214004e91b41c62b277dca),(4,0x544444244144,0x608d0d18ba0357d8001b66c62603d3fb7846d92a09c639918032cba1a2000263f93d862e9edea),(4,0x154054944644,0x100683eef434e1e50a0674a68621b6000306fd5300f5a8f123d6600b09f50253600070bfe30f53e0033c782),(4,0x654554454254,0x230f3682301f99be4054db34137b600142e8ac8c3c79b449b4c866b600833d92),(4,0x264164064954,0x26e4e057ace505a50013f7b7340c00d4c5fce6da36dba4a0049c680203e035ce816),(4,0x964664564464,0x1806bbc0005cffd0db6000cabdfa6409e249a1086c5c2a556c43c20043e77f06016ae3a429915ad4ad156d072d85de826),(4,0x484284184084,0x426c6d826456d1d4d079bd9f6043000d907444982c8037b350266024af412db76),(4,0x984884684584,0x3600011ebd94c030e5cc0ac8c04fad2c80601dda06769bb132d90df2406123410c98e80001667ca),(4,0x405205105005,0x28001097bd300ddffba78dbfe00071df2366119d32b00268f2370cf00bb11bc00ff50033c7b78652bbd00001f6fb2),(4,0x15905605505,0x640924d8d1d30c7b00c7ec00071f84048e8fd10b107fe002de6bf6a004a1d429b00227f7c9b199ddd1fb50da2),(4,0x515415215115,0x30165330686d8005b3be936dbf5017f578000be1eae6db20870402ab6821a60009513e540293fc0007b5fe32801fe),(4,0x125025915615,0x60e8a98003cdb4e30baed871a400ff28364e9b0c0fe88be826db0c50d60030adc20036483d88005dcf6c14eb21fa),(4,0x625525425225,0x4c0054cfa30a699a026d814ddda09400f77c40b64c00112affa648e97f414ac7f00910e1012e143c00161bfa2),(4,0x245145045925,0xabfd1d143600015979a13ebd801d6c7c9db710c00ff2415c40000565feccd04a21ca),(4,0x945645545445,0xd9f72df000101f608882a5238005315a2b94336706000ca7d9411cd30007627402600db7ee926143c6e5010a0dea),(4,0x455255155055,0x31aef6006d66986d80041dfe910c187dfde186c00a413c5350cd6c2aae5a38a6007f9e2e430000b2bd0d8215b8004a3c84a),(4,0x65955655555,0x12570231ec04414d81dc87bc20089fa1536dd11807538d35c6016f7f402840023d6500a),(4,0x565465265165,0x7eb61b33091f4ff608696e868e7cccba0d9b6d99800b76f74db72b02588fee25801fe),(4,0x185085965665,0x236da91811bba78a001fe27670004613f8db6001997bb4db6f8c113f0016b7202cd8845300122e8e6c53e1164316),(4,0x685585485285,0x602b8fe410c8635973ed11200a21a71406c80027b9f688d8008e9eda986db0f75ced405301277bc36c0f9d1f90b6),(4,0x106006985885,0x1270618253f3e41036ed40a97e0016069a898102a5b4a5b0519641a3b6506035099ee57de8dba),(4,0x606506406206,0x6a931ca0076ca543b9c224000ad13deac8027fb6898607a6c006a3a29b4320da3f4d8196fb000da2fcb60ef300623a842),(4,0x216116016906,0x8c0254f00027f3c060db279b6e9414c7b00095350645f67007f7a31541b566d980aeb8b36082019e461042),(4,0x916616516416,0x34180052fe6b609f0300078bfd00330738f001fc5f4341b2c00e46d1021a095cf801b8b2fa4a015d74d58054dbe36d9a),(4,0x426226126026,0x3b6e40003d83ecec104a63000289b40484d41e001447aadb52b6f0045ebb4446d3c004f09f88c3973605256684900acceff76),(4,0x46926626526,0x8c01092f7400c1801b6690e5001b17b7010c00bfff34d802395f662304d3597b2b4766c09fa69a3a),(4,0x546446246146,0x18476fc81983c43ef66990cc05ac3000331f600880011bbd9043689b004f6d5e0858baffb66),(4,0x156056946646,0x9074b0f363619280e643c006217ff2c05cdfc8193cd802589f7500e16d2de6db3832dd875b41331e3744a),(4,0x656556456256,0xd98866e72a1b000709f2b6c002d6bf8b0dea744a62f81e400006dff21090c6040eda36149f9561012),(4,0x266166066956,0xc0179d7b6740135ae96a601e72696918002463d5118012e34f6e1f581c000c5f941c8a61807e1800384ca0d36c32d24e3c83a),(4,0x966666566466,0x1b6dd1b26a55800ebc1a0268b4ac0151fb4336c9ca1b536010fd9ff640430b4809486fd0000dabf8a),(4,0x486286186086,0x2600091df0db01d0af6688085a38003c65a19bad3004d65c83a469a3c3e7822b48276c39a3432e9cdd2401087799a),(4,0x986886686586,0x6db572002687f1610d8136000bf7d5cdb0042b77fcb6047b05792a0016cfb134f72846),(4,0x407207107007,0x26db6200adbfb74b274d1d984a3e02537d79b200f93a1d79990dcd1303993000a678406cc03f5ed92),(4,0x907707607507,0x60693b9c2a21b00acfe82e60e978000434f315cb40022327e09b6a62a65cf188c0005bb7832846),(4,0x417217117017,0x1814b78006d9a021003a8d8729b6c5db0001369e68b8de0137ba3050ff6f96c33a7b780031de8861805f9ff82),(4,0x917717617517,0xa04d61d8120183eaf6ab6c2665980006fda4188af5800463d0ee2324a4a600020869468363bea2ef404c0551ce866c1977d92),(4,0x427227127027,0x488404f800124b08281ed720000755f29800f3f083ded8001fef7699a58f00103e8cc980019078282369c0027df214081807daafb86),(4,0x927727627527,0x6db6377807a0b1bff9b609b1733ce00047ee8046dd34c00a36b79bd080191a0da0366c013a6fbb3601ff17456),(4,0x447247147047,0x141b690558ca4d1d3086e560493e001615e09829278004086f23051cf6e9b6df098f46d9a),(4,0x947747647547,0xa11b805aa1cc8808e8d41ba48120c8c74a5c0c212b38000dfda3a20a887d1ea41b6f1c167fb0395cbe9e6da2),(4,0x457257157057,0x1609b40e461b6088746c184e66e40126d4c51e3d0cde6db00217de0db1a80bb81f2),(4,0x957757657557,0x79ca218004a6ca0654000084ef94a07500000ef9f2cd802a0743350173fc0042ed40c800030ff94c62e60099b90330d106deec326),(4,0x467267167067,0xdb678df37d15c8365ea59698982016c63f0258b87b8630c120e9f43bb6d9a681bd204dcfeda2),(4,0x967767667567,0x1b6e4219c00102bc930829edb136f110b70003cefa76dbe7362066e0012765039b83442fba1c2),(4,0x477277177077,0x3600cbffec93053886c56ec78000b93681584eba36a9b0d0cbe6ad1b0ca9bba6210f1dbf6),(4,0x977777677577,0xc07cf4d8a004c0bf6b840650c0053df54d804642f8941a0d646005fb8400f2d6d800854ba5a),(4,0x487287187087,0x100324f0004a9fc94c1d3a8ee86a86c039d6000827b1a230005345f294079d5803199a59b66885b240636db26),(4,0x887787687587,0x60e90e88640101f3452a095bed0c0bb7db1621b04204610024304086b02aa0042cf7a27ed1a2),(1,0x987,0xc1b0001fafb14182)]),(3839112,[(4,0x950920910900,0x33d6361037e233610d8a0d80131af34d8094fbf000087f630430040af6c12607c00b33000145f42ac36da2),(4,0x280180080960,0x160e05f717728184303648d9a02b936092c01494cd419cdb60146c6f328301dec74b468001ce3a28db00767e1042),(4,0x980880680580,0x4dba1b37eb5770809edb649b6ccc0297e864d3028ff6a024bcf856a503d06960db13082f35f50a6),(4,0x951921911901,0x34efc00b89d0a2000efcf24c03e869460c41e004118f47a6c000551ee9a86007a6ebc136db629411375e5052),(4,0x281181081961,0x6115b05d3d0028180028f78a280380950e8826f7081b262cf8e00180f4736dd26db62630c5c004cda336),(4,0x981881681581,0x2689b0449817a09960026005e49b72c987c723a80adb6288f0c36dca),(4,0x952922912902,0x807eda4122fd3d0000bdde8888fed1b00033db45328d4b4831a6dab6000b0dbd926db066db66),(4,0x282182082962,0x11b6ccdb244ce1a03942f328945b4836cdfd20db6a9b6db39b07267315419d11df412),(4,0x982882682582,0x14360016b0f15846f000289af54db746c152a5b404a860018d1fedb60004707e536dc3f410fd1a2),(4,0x955925915905,0x61b04307ee1ecc374e16ae43039dc5ba148c0f004ca7540d4d9bb3bd0c4db6175c1f3a0136c0b0d9d0446c00301fda),(4,0x285185085965,0x6b01e5a0e8374362b4189182da6c6c6a6db46c017d0b8000871a3a2362661f2),(4,0x985885685585,0x803f5e000586fa1860030bc0003f5ea9847cf6e96dba50600530f6e8b04a0d07c068f3fec40d0bb21bb7e),(4,0x956926916906,0x13000d9bdc8c0b8db06cd80378f20e6600805ec1260dc80008c7d83a80079cde81b36dab4fc006827424c294a36b062),(4,0x286186086966,0xc4746ec24e0db74db00072979324b5804456c2223112d87e400100046dc000294fe64601367a1993057360003e6f86),(4,0x986886686586,0xe835d18db2819db502ec50bc20e450360b6f1183a0f200216f6d19b6001097c87a3c02d6ca056),(4,0x507207107007,0x827afcc99525c0036e7f0736dbe5b008441fe68438c0326d389b32602b7d6c13d0012a6102a),(4,0x17907707607,0x801e35d1d321b004ae7d8a4e3c07ebb0aa1290600bb0f210f30dffa3c2000fb5ea9b305389f203a60256df41a),(4,0x617517217117,0x78c2e1f21890d808bc7d8a6c154ec006b568448c187741a4031c01b947ecb01056600263fc80a6d8069876d002a0db2),(4,0x127027917717,0x18e675e001cc3bf4c10e749c1d0c19b60003c27e0d8182cc000b9f4a450052fcf43676607c410de829004d66ff18601a34bc862),(4,0x727627527227,0x527d0007303f260d1fc81261d9ce70c2e8f6da26db00876042b184d8266c084227fa26077dde103a),(4,0x257157057927,0x9b94d8f60ef46acda015890d421f43024dd80036169298d709a383040c52807361e000b84f0226f87e000482f76),(4,0x957757657557,0xdb7e1343d0003ceffd59b60001137c59efdb12e403b42f00014bfb9b6d8832a88d210918e7862192),(4,0x567267167067,0x6d80182af53144dc8726323ad419ad83768f3464c33d6a3446ca31f4164db72b6c3cfdbf456),(4,0x77967767667,0x8d800096ff60989802d6ca0748c00a6ff9082b0ac20729436d9496b8000532f9a10004a33dd6d92),(4,0x677577277177,0x136e46db230001359fdd3708800f6ed34982485800511d069b6e3f6ae86ab69b2),(4,0x187087977777,0x8d80187fb766c001bb0f679b6f0d735000be7a2998605b76f6e6c0362fb44478a04c93a81a),(4,0x787687587287,0x30003fd7a35401b47b0258d93f000b38f9b62e7ab000710d419a63da32677b9cf523052a5a2a6c8563f8000685a0a),(2,0x987887,0x5834b83ff40aa836d82a1820874364801b4f46a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(3835528,[(4,0x300200100000,0x60da2f3609e278f6daee1423669003a787c96046990d59931f39b03212),(4,0x10900600500,0xe80035de41dc43600260fc66d82c164688b0d67f6d110db0022b47f955302496001b6720a9301a3bda31667d0006607b26),(4,0x510310210110,0x1b00cb1fd89b0258f6d1307a9d41f36025ee0009467b26c8c536c06d4bdfac2cb6a0446c586cfa5a),(4,0x120020910610,0x437a101e436a982cb3a39bff21b1621b3119fe8db64dbf36c5e),(4,0x620520320220,0x202349e5e0401c782fc62194b781f210466cfe35406ce405dcfd06240bd697b14d90d2a8c7b4169951cdea),(4,0x230130030920,0xa0c00345bc8d800a04fb6443625b69b41661fb305bdc008d3981860d80010a7f1309efa316db96),(4,0x930630530330,0x6c06fadcf4660029ef826d84b546000768d250c3a7800b0cd21e40a220ec00468ab81f404d8124180045ed43d434496ba5a),(4,0x350250150050,0x379f4000adcfdc9001fffa0bcd8002e4fd8db000e3fcd980737e0002b07c2c2096dc876a6c0101e8e6db6d82),(4,0x60950650550,0xc9467e6cb6085477d089900d80a053d8a40490ba191d0006521a02db00838e846ae5cc0068ff41a),(4,0x560360260160,0x428dfb812d9db9a3a1ca1130facabb403005c97f24403167d0c1b6d01c3c35d2d43641c2040b4fdb66),(4,0x180080960660,0x24ee007a1fbdcc013578001a69ecc61a9001606889c1cfa3d02a8600023a7db140d9b85fd7218183c939aa),(4,0x680580380280,0x40d7cbce56013afb24e0defd60002cfd109b003882bd58c98c04fbd1898000026af24c12017d004d8a),(4,0x101001980880,0x8d80d0a574a085fed8001e53c132759e6e6cc88fd0c110c004bdef0d909ef7016401577b62c440d6),(4,0x601501301201,0x6c03431f20c5b2d29f0d874b80fa300011a790dd380c0fb036604c7ed0c9a98179b16040dc2),(4,0x211111011901,0xc1b340a0fb6022042ef6c1040dcb6c00223afa3c2b9f803b963c56c0caeb1fa4c328416f7cd8a),(4,0x911611511311,0x1b744dc9802ca73f4851e80966af20640675c00a37080150c00084ef636d19b002f57fd8d4346),(4,0x321221121021,0x8129300221ca02119479b1690b0425e00118de6c817d9c0127dcc11433c004de1ea9141adfbc003085a526d89b009c08c9031e),(4,0x31921621521,0xa4000266fb0586db310005fa3db8e00cd0692c983d88eb50d36c433e7ff40e9b6b260da61301da7da3a),(4,0x531331231131,0x6c83ea7a20db000b477d936db74e4006f786022460c5a1a0a6aae000173fe38802854e8298008f63c5e),(4,0x151051931631,0x60828db006a69fc832ad0003320f91830008e9bf1040cebd9e8d9506e88c00b687f2b01212adfce),(4,0x651551351251,0x8003a57c8dd3e000081fe91298e6850c164fdd0136c57144d434360b99326c4c08f46fd92),(4,0x261161061951,0x101427db1360cedda3666620c0c4c9c82a98017f7083d3610379fd00258364705ce47982),(4,0x961661561361,0x2180438d013f7990e53407d33e871400026f7e11418003ae78a10364cc063eada0b3094af000e9ba72),(4,0x381281181081,0x802703b071753f80d166fe09b01162e78843d46034d36fb662303293fa1a223666dd2),(4,0x981881681581,0x128034bfcd29db369ef99a9b05f293ba05367527cc000779a624e4db6cef9f83a85a10ff436fc61b86),(4,0x302202102002,0x1c8c0d68edec071ffd806601e726826da326d0cc3e4da1b97ba83a6c90ebec0a),(4,0x12902602502,0xd8336a66a0ae80bd07b04200bffe8967f746db34906e5c860789ef629378600edbca076),(4,0x512312212112,0x6a1c3aaf01da83dea6db78db03fda3b4a1889cbdf6819201523e8a98410f00a94afd480a68dea),(4,0x122022912612,0x36c0304a3fc61b60c21b72db0f3d7574526042bf003f6d4055046694eb4d2187519000309781b60027fd782),(4,0x622522322222,0xdb0a301f400cf3681800471fed36c028cd3d0971a8368a60a87dc80310004abfbf66db05b00217ec62),(4,0x232132032922,0x3122390eccc37088db74231da9ba3436605fb8698a0576e6a98e3b7c83d64020d0000725f56),(4,0x932632532332,0x14140a82029d00a836da26cc49b1dbadab50a736c029268ad86db72e9b000374fe946dda),(4,0x352252152052,0x6a19a608e80ff437ccd9103cec20a4db6e6c3ce37219a63604bc0016e1fe6e22543a2a),(4,0x62952652552,0x6011f1f60781a0b2ca0f4d96e26e7890404db6000b67e041cf00833a32400345b480d6da2),(4,0x562362262162,0x4c002c37db980bd95c81210c0be35cf03613d7ee8649b25b00231efeb23013ba1fbb68dbc6),(4,0x182082962662,0x11b6861804b37b74600d45fb34c3d710849c9d34d202051da0b66db330167b0a08286a),(4,0x682582382282,0x1b6d8b59e8ba20c1c1c534ee8179b6db1b60cf63ba126dbe4826e99416b460913c6),(4,0x103003982882,0x3622ac700171474036db0642c660e0c0c119f6c19a0002e679b64080e23a013c2c03fa42d88e57e5052),(4,0x603503303203,0x360045d1f24008f5ee1340014ebda0581e01365d2d30991b10d9483054cbdaa6dfa),(4,0x213113013903,0xdb00539f431b6d80027ff6ed10c0f281a01b6d14c00f31ee840a60e007dae42d303dde6e6dc2),(4,0x913613513313,0x230652aad1104c53082dc4361415bef94046efd31360032d7c9ed962fecfa1d12402d001c849436007f83f56),(4,0x323223123023,0x3805664b618c0c33f6e9286db64db749b10563963fa39a80fc4834966c82f9d84d8322329339aa),(4,0x33923623523,0xc043f7bd5b61021ee897274780c966745a90663a9fd066180732600062fd0540953e43145c9f1308ff6c52),(4,0x533333233133,0x1309951b50468d2a326b02a61804bbf00006d3ecdb6e110084ca4f726d67437c98796b9b62a3008cf4f46),(4,0x153053933633,0x10d80077e788c36c9a603af5cf3500301effc0026cbeae23530c319402c82e81e4361419a),(4,0x653553353253,0x24000257fb0145e43a640984089c064d66ca0c4506c9237098159ba37200ea4e7fa),(4,0x263163063953,0x838f34644a5dcfa0e6690e36d52005e97b0251b000edbf54da173c96e4088daa),(4,0x963663563363,0xd81ab2300018f6846cefa13a4a6099be002c32fc8421736e910c085cafa0f2376a0f52d5c093b9b058864e),(4,0x383283183083,0x60800041ff748623dabf60136023fbef062001789f9b25ab983218181230010e360130fd4f4670032e9a72),(4,0x983883683583,0xd80a13c01c505fe7e7a1f6a0e980d207b0317d1b648a00083f3505518000b33da3a6ecd4386),(4,0x305205105005,0xdb000a397ddedb23973db15b600f05f669830a2c684c8db62500425d686cd37a6d84ac7f427e),(4,0x15905605505,0x18600e66ff04d23f68f902244cf8069f83f34edb02e4ca087e6d8001f2bc8361e8d824d21460ab89a4a),(4,0x515315215115,0x23000257f8184e333068cdb436d9384003085a2a7cfa001aabdba3f1c15ad9a6b6db013e3ef41a),(4,0x125025915615,0x6008efa7b413e800079a3e510db20c00018bfc510c01cd79082600103fb28a135f41a4783baef9d2),(4,0x625525325225,0xdb000b7bf07b6775e8e9b6d4c36fd276b600b47f8a535d8043f74308c3219f54086),(4,0x235135035925,0x14cf506c94004a1f7acc400027afbd607a93cc1344f1af472f552ecc0000813d9886c002b07b211bf6),(4,0x935635535335,0x1ab790000aebf6aa0dec1cafdd019931b3c8239808433000172ec726800704f64b6da2210640002063e2807c9ed82),(4,0x355255155055,0x360253e2f7446d19300245e8751c3a001120f82100018a7fab22261b37054f74356),(4,0x65955655555,0x36406710346cc8003bdcfd1cc16f7a80ad8055af214c804cd330606cc1240059b7a3028009932c2086),(4,0x565365265165,0xd99369600051ba8386436c526d945e3a36461aad80540f7c8407e6d1436001fefa6),(4,0x185085965665,0x2868e35a61050c5742461b410d5bc5da1b30ddc7c0003f5e06c0038bfda806450d2093012bfa12),(4,0x685585385285,0x1b001a17f09800264fd5cdb728c000474f60a81605600491e8936c00a7d6f54c0655a28afdf2192),(4,0x106006985885,0x6ce2dbf335005c23fba4c91fcc85000ed1fec910dc9002087e8098c40e8890df2),(4,0x606506306206,0x1b25390e8866032c00ab3e6c98631af78610a33ed111b0005461e4db6832475c87a231da23e94c5a17edca),(4,0x216116016906,0x20301f90385b000be7c936c01a3b746334615ecc3a126daa4281a42bcdb74960102d69b0826a7b6dda),(4,0x916616516316,0x365041981a82323013afa3751b6c5406d3ec860081fd9392066f6f17a04414e007fce505a),(4,0x326226126026,0x436155a0668ab6c0008d3d136d9100ca7c001b8fc1c818b9c8368b600b2f7da2431fe0000d43e0c0b33c0003daf06),(4,0x36926626526,0x1b00c156a00650766c00492fc68002a7fb04d8016637e67414208c004717a0b3050bcd0992),(4,0x536336236136,0x281b6ea36c024917db953000126be1813df0020869e9a8c66008f7ffc4430038ddee995019e),(4,0x156056936636,0x223b7c8daa98af9179d9957f73a48c002ccf64b6001decfaa3cc6800599ec0d800bb9e6e),(4,0x656556356256,0xccd81801d63a819b6d5c436c8db70986db0017e8f734c12fc436c058abcf4c9d76f74e),(4,0x266166066956,0x6c00cf3db36d3a0ff21c2906171d6682b3061a8a77d84bcdb6c2ebefd698b0566341443002b23d06a190000110f82),(4,0x966666566366,0x396f400008bbc1301d0fa1590c9e436c1a36000275fb480042ff26d8005803e6d430fd74e896978bc00bf0f3012),(4,0x386286186086,0x1b000469efdb6c18786cc1b40fd728549b836db1723016bf1b8198214f442),(4,0x986886686586,0x2a2e4353113ff21b0460d80a2ec7fdda1937fbd0c8293ca0d1a773669860007edef0b89b010086a08e),(4,0x307207107007,0x1e2e01fdd42471390000647e69309db6bc20836d84641c7b24999b047dd7682593e779a2801c1d7a2),(4,0x907707607507,0x83665c0102a65012c0946da426c0110bde42801546f3a4801adf5f4b49ce6003c5c86a9b66cb00a),(4,0x317217117017,0x8004c4fdc26028a3c00074fb08c8d8065b1d1143586a6dbd5a6ec474781741da20549c048ec00107f4c6),(4,0x917717617517,0x36268dd30404cd8e0008f7d0936dca8c0d9fdd4151805f48fba6a000be1e49b3696f0042ece906dbf6),(4,0x327227127027,0x310d7c0120f50e3272f780007d1fe7301f9af41b400d907cd30a5cb8004b2750c7b6aa1bc1e8d79b26221fa526c119ceec5a),(4,0x927727627527,0xc56edc00a1db47367d112cd219b6003c5fa18244d80071ce8cdc4000d3ff421b004316fc12309a9ec000b2bf51009cbdd876),(4,0x337237137037,0x18203f9834e3013a5b507663653802b3ea0084607a3d086cca9f90d82402a7f7200306d8007ebd8a),(4,0x937737637537,0xc0da721c9b01e6de40a9b007e62fd2d8000623fc8c36a6313b00798ca074218661c6c488d8008af1f0e),(4,0x357257157057,0x36c225489f5073621b350140fd7005b60b2e7b47446dd183f66c129b7a617fcd1b46),(4,0x957757657557,0x167e8cddb28724445803a1ea16a05092f3b66c8099082f8011b7f90225001d1e8fa2d0318e),(4,0x367267167067,0x6db110db7c886d7b6ed603e1f64c8c0bd0e74436e5287a6dea),(4,0x967767667567,0x8ff805aea6a18604a390d19b441e0c0008d3905236c5976e600bdd90c56d8004e2fe9987dd580067f742943247aefa12),(4,0x377277177077,0x86dd84b1ed8d5454b08058a7bc000689f336165850ed894d80059c7dca340fa0000295faa863ff464d940762846c3a),(4,0x977777677577,0xc1df0f6ec46da210000b8b789b05711ec3930db200f98a1a858a23306e536db2300e8bdfbe),(4,0x387287187087,0x22ad8721a52e8048df8736721cb36d932836a981c09d0d96db66),(4,0x887787687587,0xdb6e6cc5c283424db73600474defd502491a790222fa1b61bc484278c00b5fb402364e),(1,0x987,0x60da1e16ea6742a)]),(3843720,[(4,0x300200100000,0x36dc08dd23501a131800173e966dd3122bcf536e930d7001f0ea16941452),(4,0x10900600500,0x20138cc0009abd2c5d6f9b17370137ecf451360c3dbf635303e97001349c84a3daf43689b6d9953db000208f92),(4,0x510310210110,0x483000b8b7ecb07ededb851064bbf502584c15a521830158f8002f9e72609b10d011418065423cd60f774f6),(4,0x120020910610,0x86e6c8c9b649997b6095c06e8098603ed3698600c57da2613a3f90c4d4473800c91cda2),(4,0x620520320220,0x46000683ee351e6ddcc014a798046c80c9c3263e6d550e09fa),(4,0x230130030920,0x6c0368fa50eab46f120013a57a36d8b4c70403ca0250d800b5af779994eb002b23a089ece6dfa),(4,0x930630530330,0x86cc134e1b000c6cc20148002737f26db728308d0000ae2f73680aab70d3d1d25d0c886ce86b032),(4,0x350250150050,0x13722003b6d8a4218001823c89b94c36007385ef128354504e45d4b2000501be9e),(4,0x60950650550,0xc026ad2025b6d9260ac1801f4f60260d73456908603db9d88daa30d8094ff024ee36904a),(4,0x560360260160,0x447e3600213c87c61b6dcb3555bf00117abd99cd91cb936104a500618fdd2db0318934253604b7f80009b4fd6422a),(4,0x180080960660,0x37998b0d8623402f733ec01cb9981527800187df26db5421b46583ae8568118d9416c8c0340b0002526c02096ff6dca),(4,0x680580380280,0x13af3a13e8c86e9864efc002627a598205194009b704628252027dba1d26c2d902f96042),(4,0x101001980880,0x6d802f4bda0c01bee43c4a010435020a076c80295fbb51822f0dfb4480fd770004e1b40810004e647aa),(4,0x601501301201,0x3c70a3e43a640257e0040fb048251d18b2006c0f00014c7903750e08648f481ed00474ba426db632f7fde9850eb21ba),(4,0x211111011901,0x1b6e821d2c0047468898761ca013601e6ef62e6db321977300403fc82b9b76a74e),(4,0x911611511311,0x30d5cc014df50251b629b6f0b06f136d92db6cd3600f0a7c5a2bf40008a77b2),(4,0x321221121021,0x906004bbf011b04d826cf4408283604f673b480f43721c900e8f940891800419f64dd2),(4,0x31921621521,0x4820a9ab7a1e720199f77a11313263000e71a235001907b241c4e50516bd90d123d2c86d5b62dac8fda2),(4,0x531331231131,0xd93195ac005d2f9b044b5cc18980b1becd30475b0015e74266c2e20a6de26dba),(4,0x151051931631,0x369897b9b368db4711ad053096321a18839f00102bd99b6c8d80ed9f7a9b13650fdf186cb39aa),(4,0x651551351251,0x1941d3a80391c688a6c001e9bf058051ba82a20022ec20c36009c9ec09283000947f1413e16004a3a32),(4,0x261161061951,0x1b013acb79181a23a8033601e9b487012d2da0210db25b6fd1d41cd8b200172fb66),(4,0x961661561361,0x36024f3d156456038bea0a9b08ade0028bd39602a16ba099b6dd9363dfc7fd15364d1fdb0113627f2),(4,0x381281181081,0x36c63b1ba2591808c2eb01ae49b7d90dcadb24db6dc98877784068e00ac9760530044daf8a),(4,0x981881681581,0xc774b941630c0c39974126c00b74fc1b00ce63611e400767f4311829fec2a6181700815b412b6db2),(4,0x302202102002,0xc0704344518152750346ee380110ec32582f097a3d186c96d8002573c5cc1126a02b600a487d2),(4,0x12902602502,0x62a3f00518e42c46000837c51a22e8686c6e0ef9400a6c019ab80009534b36017e8ca0279938c049ded9a),(4,0x512312212112,0x118560b800284d04c09fbdb6498602e43c0005a8d876793f384d8033c1ed536c1941bc5b00d9a8f8a),(4,0x122022912612,0x28602c0600566f8a6d8287dfd606643ce012073a66c624e23d026dbf5580b1f06000565ec22d8a026),(4,0x622522322222,0xbc27000234f036148a1fa212868b691adb6093601adbc3ccdc0d74ed35c460008e8f76d80569cfc9e),(4,0x232132032922,0x30de9b0011f59414b6c000e97d5086cf6dba4db2869a0087ecd3136dd9a01205a),(4,0x932632532332,0x221e8607cba569c3425c0177ba1a2573007f74d36dfa407c3d0a6c04ffed136c00722fa9814076b052),(4,0x352252152052,0xe826460690d1b6f1cdb265f08e62b0495f7ca143ae42cc300037bf0661156bc000176f93b6da2),(4,0x62952652552,0x1002ccf6a4d9bcd809e3ee0c430490000a2fc04508d366cc673f212a80112f7bb6),(4,0x562362262162,0x106e80091e0bd49801909ffafd600187f459886aca2f506c04f643c83084471a9e000213e429e6d87604ec23602eeeb792),(4,0x182082962662,0xf5ba0068274328007c0bd821f51cdc9063571e3d39f0c185c10cba304aad000c9edf24c4c2b3074b002aaf9a),(4,0x682582382282,0xa023b51b0461c3370cdb80c180368f464400843f6f9a06965a3e6),(4,0x103003982882,0xa0000f7bf23699a6fb97b0acdb6c2015d4cfbb4d9fa42fcd503f0b001e2e80c880bb04ee1048c362e),(4,0x603503303203,0x61b0052317c0d802a66c026c00fc69ec21a68eb10fcd805a0fdc26468b600cdc8f56),(4,0x213113013903,0x9c38d0536c022cb3c59b017cba38807d1db0e1d300117bdd6db44c1218b4f3009630041ba80a),(4,0x913613513313,0x4186e040db2a18004d5e04695f6ec355b6c9b02b0e37f3e706d91b72dbf2192),(4,0x323223123023,0x120224f935801c86dc250c9db6dbf4c048afb96c0112da6b986c5c01dce9e603f4600118ec0a),(4,0x33923623523,0x802c9f281160623fd02b10c4614f1a228db24db6000f647f398336880cb53e88900fe63581f2),(4,0x533333233133,0x1b60aec334910c02427fe1201730e000533d108f678d55a326cd069b001878fe94079ef000cfba63f400dfdf41a),(4,0x153053933633,0x610b07185a7211c178005ee68a9b00097bd1c22b6d000029bffae2334200a087b35232b643710c003ea3de2),(4,0x653553353253,0x6c05e7d07c9b6c5cd800146fe6623c0114335074c0fc57615980061c78b3636246ec0118316),(4,0x263163063953,0x7404cd89941c326e41b346bce9260d73fcede6dd9801ec2f15b12018581c001c27ba6),(4,0x963663563363,0x3600848d409433ea2a69e9b0c295b50430e25c00ed1a6a100012dfbe5d803175f9b36f0d80016cbd9a),(4,0x383283183083,0xd809bf3e8156db6cc8c13f6dda6c20086a05ea142120d54080fb0f1b30ce),(4,0x983883683583,0x4963ce0d940fb48f6adf602e60528600273fe804241f80acebe41a8a062509ba1bdd149b6d80010a5e0231eea92f70e),(4,0x305205105005,0x1b0006d67c1b66cc6443800a5f2800ccbdd8017d2e8948db0581bbb4058332f0815286db983157ec356),(4,0x15905605505,0xd800503fe08800156befde6050be000f31ed5a40730ce8cf236c36688ec3382ca7800248f83294d7430c0039d6c42),(4,0x515315215115,0x2366190ec7fdb24c113ffa148139815926ee8686018ae8ca0620d1ba582727daa),(4,0x125025915615,0x40a9973310c87ea60011e7b10a04089bc42abe000e8df228a091add81b0e97c02008e86db08c2a7406),(4,0x625525325225,0x6c6354b615b43a868d35c6cda304f318e886133de60a606c3580020fba236d9a1b2fa3728074fe000109fea),(4,0x235135035925,0x4c17cb800aaf50d7819a0f6c13140e082674688e7cb506e0c13c2600139fc80288dd2e0011c34e6),(4,0x935635535335,0x36db030c6b9a3be809b2e0011eae8248000ad5bfd9898cd24800245f066db6a98001427da),(4,0x355255155055,0x198682000d474d4db00f71e856db6003c0a7ddc710e001657b260f87e8d1b630daa),(4,0x65955655555,0xa75ce5b0c853ce198f6ee0045fc878f604a7c00443a1aa8474d984084004307f25326028b41086d92),(4,0x565365265165,0x10db64941eda0e736d1f6d8d731650033016cbdbbb6c07e1a364d8f9b9cccd07adaf402),(4,0x185085965665,0xd9c3e37394d204908f4b005da746c6daa6db8186c53d872365b049b0006c5f76),(4,0x685585385285,0x6c090dfd1efb3051679a80a50004ebb006064af689813b3dd04b06000281f76621b3080543cbdea),(4,0x106006985885,0x142e400749efc18316de000ba17e1cdb6a6ddb24ec103f43b6c02841c300da63e70b08296c000f17dba),(4,0x606506306206,0x8014c07e860138761e982635d0c5436e13018fd69ab02a0600234d6034c41fd1cb6c013d3d8b6),(4,0x216116016906,0x305d4b0818240eb1300110f301a6c017f9fb1043a29c61841f57a18c001058f44d8002e4f436d8a),(4,0x916616516316,0x36628507811291ed02b483009fb50076c00303bcd36db29b7c93534802),(4,0x326226126026,0x1849c56a04465d000727a80a6d8162f73042db565069044d8f16e19a7221b0002befdc30001225f9a),(4,0x36926626526,0x31169ec00037bf050da0f557aa0231c00029fdfa64601045bf729306800b57a28d801846a12f886007fed153187402),(4,0x536336236136,0x4c0013ffd086058c9bde223766db258a683466466947e9e9a9b251b307ead96072),(4,0x156056936636,0xc84eae3001491d836195bc301536000f5df13601f127e6a8600c28af81b6c013cb5ea8a0603be2e600361935f9b2),(4,0x656556356256,0xd82584b280d8b1b3cdbb300db9c001169a18c397364db6480301530b2990cdf6408fe2da7a),(4,0x266166066956,0x4613762b6359b65024c03a79c82114113a0d1930400ae7e71f218b4a619f7013df9f14354332f9d2),(4,0x966666566366,0x5034436d1e6c0173fd0d26d3a211af3800351f35940d30c9580212ca043242),(4,0x386286186086,0x1b0214b000a37435b6288e0ca02c89078051d2df68a129cc5c59ae5802b6df2),(4,0x986886686586,0x1b6dea9b00043ffe9920c8ee603293467400352bbc9302b678011173fc60947c0063da22),(4,0x307207107007,0x50002beff16d86fdce000351d2126da0d5ee8c00035df0660ad3e9a506d83a86001db79a9a2),(4,0x907707607507,0xd803c6f64cc91a236969b6f461d3374046c002c73d188c00149fea0fb3c01c73d1ee),(4,0x317217117017,0x9d08db64e6db8803982686f30f1ed1eb432364db76c17de7db2),(4,0x917717617517,0x21e1600907b0218015ec6fd8bc80002e67a88600231f34c500b344094af982936dd9838e3c872),(4,0x327227127027,0xa0d808056d5e8c9b7c6dae352750042000581ed546d189018589c4ca0258e2d3081b26),(4,0x927727627527,0x5036dc46cd3600895bc0db6cd0f9f8000234f06dba21b62cd019213a3a),(4,0x337237137037,0x609cfd7b15a804db036d8a615039030ff64001a45f9b36e9460002c9f16),(4,0x937737637537,0x30cc234ba0986c014bb6f179b2038e5af20a0f9b007eb21f26c002850f136dbbc300125b7b7364a6),(4,0x357257157057,0x2396d9ac70be909b000865fbf7906deb4db761a8ec378cd82232f64a0044fa4a),(4,0x957757657557,0x13000407ff88b7f0123bfed9a600e7d8001b8f4e7b62fbb0f7ae405dbe00c517b70cb003823e503bc800c157d204dd3d8b6),(4,0x367267167067,0x36a0577d046d801197404d91563064cd803c007f940031bf62df680075bfb021719b7dcda2),(4,0x967767667567,0x385e016a3081c0c00093b90c7186000285f540353e848181807aa5e8eb6027030004f7d43512c1e01258e94da30a0b97a0a),(4,0x377277177077,0x130a75c3e1049b36cbf9b34d831ff80069aea026d800284f448031de0009174719a9a836c988dc0c002eeba02dbf6),(4,0x977777677577,0x8ddc000ff789b00c710f9240252f2fa9b0082896b01a283603413800107f4c36d90d92c0145e92a1b0007f7eae),(4,0x387287187087,0xdb3d354de41d6d04ba61a0b300737a801b4c1342fe4be98eca0af8ef321a314182),(4,0x887787687587,0x6c76b5e000f0bd89100feb7c000294f64983700483d09e08020023ce8ec158c36a602e4790562001faf402537f031996c12),(1,0x987,0x1303b6f6cc40c156d072)]),(3851912,[(4,0x300200100000,0x60810138660dfb8a001328a7d1b6dd2380bcdc1860185580015db4249b64d809767452),(4,0x900600500400,0x101f81028801ffef7c9004da680d4004acc1019a6d82e4917b5480f7068c5cdb600289fe4e6d82),(4,0x310210110010,0xd2ba301519dd0858573166406bd1cd9421ca5d7003abd38460126ba054dba6026b682e),(4,0x910610510410,0x302c332189b60029ffb94d832c83c851b00213f6eca0c07b3fca063601777688853df6d828dd2),(4,0x320220120020,0x283645182441de8948c00cbcf66e6d804ef27ddc20033ae5011b000ae5f9389add0000dc6fc36208435076),(4,0x920620520420,0x126840030aaf64c2bc68edb692f8650529b6e1bc0020d3a1c21bb66d800dc9ee500665f301a),(4,0x330230130030,0x2600debe882c9c8601b84f082136192ce845b249f1ecd980623e001c94f358138bd193046ef6e8ce5a83005a77416),(4,0x930630530430,0x3fbcc3020d80a4df7e6e4d298018af216c4354a003cc9bec61b066db6fc6000953d8a),(4,0x340240140040,0x40db0360739b00054cd15236cd36c5201633800957d8236d91002c7d60776c0059178a),(4,0x940640540440,0x10d56c00a2cf0440278ea0eeda7e9b001fdf6dc4e9b0078974127a3ffba4a86d83b5c799a),(4,0x350250150050,0x65b90004037d0db600037bfa6a1960026f5260e05a5b800118e105ad4030cf1a0a164e400028bf72300d698003fbe8a6),(4,0x950650550450,0xd911a04806e600813db2362be17a0d8443cde18600afb609b901c982),(4,0x360260160060,0xdb076032b26869a10d94f9a336c00373df0651cc80021097c2db004917f84cb011b00d945c80a),(4,0x960660560460,0xc085bdb34c1546e001f77d219007e16001597d06b01bbcec3260359f00094df4166097cbd8a400fd7980255f700773c872),(4,0x380280180080,0x580009d0be0c07e460049ae8047476c003f5d868411e00908dfed6da02665da6136db3748105218a),(4,0x880680580480,0x1b6c04301039d3c9245b29d61010301bb661802d3ffa034800f4af728c1b64b6dd2),(4,0x201101001980,0xc5e19d870cc1f31cfa110b4f400e783452608cdf6809b0001747b2db001b47e0e68655e3bb01486dba),(4,0x601501401301,0x30de20532e00224d81536cd041337240049b0698004413ed40972ba29b6ce),(4,0x211111011901,0x1280e8f4dba21d26db666db6db1a418023a0d09c081b6a404bef50a6),(4,0x611511411311,0x28002d1fa16cd9844d800cd4f6580cd5c303598018f7b6e150db250052b1c82a905b3607462),(4,0x221121021911,0xdb6a8c13860c20c4422700617a1ad8006f7eed886ca635341280dd18a7b4c5a66c1b100048eff8a),(4,0x621521421321,0x8d801130cea026db0001277e3360d08aad41136062f82d1536c68916da6040fe601140d81b6001d17e2),(4,0x231131031921,0x23006a3ffa186219a50d0d80456f90244607e796a083f3ee7e8436c6dbc6),(4,0x631531431331,0x611ff34126a603f1b089b6072e935017306c33f2014d8046968a2355035b78005e6e924791829c0019fe9ce),(4,0x241141041931,0x1b43eb2f346d801271fa89d76818981025ed8a6db000e9bf461b70c250fb6c4db2),(4,0x641541441341,0x47868672e35075314046367de0027df2009c88fc2e78610d4fa1984372d8115b466),(4,0x251151051941,0x36e1c4e9b00420e41d36cfb8a27d1a612e93306e98ba0c87e2b97942524b1da0f4d800196f92),(4,0x651551451351,0x8c000dffe22c000fefec5360f788ce40472f30024ee401cd80a58e6eb60e401d129861e18006b990ed6035bfa802),(4,0x261161061951,0x46001f73f45b62bdf4f21b3360e967d87287c9b1635dbf626deb1004ebefd6c01144782),(4,0x661561461361,0x182645f9028a074600e356c1bc860d1ee39b2dd00a17c3501710d8adb84c376ffd021b15965f40a),(4,0x281181081961,0x13a1400179fb44c10fea0000302f9bb6e12860050c9fe9fdea0dbb365571e584066181dcdb2),(4,0x681581481381,0x109190d82180b61d41136ce59f134336d1b967900536d198008bdedc2a18204dcc4491d1906a),(4,0x102002981881,0x4059cbfb10c18000f47e6e512f2180022efc5818c190d536007c13f036d9a46db06405006),(4,0x502402302202,0x1b6d982060002297ca40f6c0030cfa11a1b6c99b6c01fd3000554da0a58792ce06e9b0056d7b14c9668db2),(4,0x112012902602,0x6d8094f9bc092089810d9f6c609d7f60a4212fd2c00116fa28c9b4269c47d87608d8102b800427a22),(4,0x512412312212,0x186c8c800109f7a328360822c5d0c6da66857a0263631e00109fc11b000864f948000b5deaf300052df92),(4,0x122022912612,0xde324530003a2d43446dfa61f6eb4b230ef5732825306fbe0005b3e06dc39b0134aba0098a),(4,0x522422322222,0x1862828c364a1e2436000dc9eae20000b2bf4c5939ea0ad430ca0f4e98cc04d537b26),(4,0x132032922622,0x1b6db41006dd300077d696d920001088fc461eb3007ebd813002087f24096ff00070eff36c00c35f8a),(4,0x532432332232,0xdb6465062981ddbc00142e84906d96863e6094141c9e1e6078943649b60e),(4,0x142042932632,0x1b50252a7fa719b8a361d3941b6c0c016afec91186435a720669834c0009d7f53050298002ca6901a),(4,0x542442342242,0x60b2b46e80abee8ea08707be24d603e1c2004c36f2f438f5ce01a8ed11919ee01e0bc20536da2),(4,0x152052942642,0xdb036000cb7c99b6066e5e105a061479da4a33981e64757b0a9865dc01d3e0002ccd24db3e50f1a32),(4,0x552452352252,0x3012c7b60ec0761f20c9b6c3cc0d8d10c8c9808a5ec9d2c0d909b2fce8c3833d18e),(4,0x162062952652,0x110fb40091068d31340b05792061032300ab3d1525ecc1839005856001eef2169180171bfc36dea),(4,0x562462362262,0x11f9c03bb7a1d43014fd0f6cd01024db6ed8a0007eba111004c0aff4610c001083c9a1472),(4,0x182082962662,0x9b32384b057ba0b3425a25ed00800429f36a1c5e916f469b6dbb36db9b6ddbe),(4,0x582482382282,0x18735e6d0800a35bf54db6c586336db6dd18f9f9f2408acc20211a7362e),(4,0x3982882682,0x308beff76b3435c00acba253608a4cf307b94de3435436082783a1946a425c002f45eadb0281f800389f432),(4,0x403303203103,0x234616e30bd60676a2f9c20ba38002f4de64b36030bd010ae7e0107df763d32e76941b6732a9e8861e1e79052),(4,0x13903603503,0x3000b9b4fe8580d8000eabc136db6ab10001107f97304c15a3d320d9c2e844db012846f136024d65002),(4,0x413313213113,0x18767085f7ad6064d81682f4479b0f61bd79b6c0c17cf3f4d8fdea37608b85256da80a),(4,0x23913613513,0x8db836c033b3761936b000a6b06c3a600023affddb0015dbd8bec203bb3daaca16f283cc42fc5da7a),(4,0x423323223123,0x1c4f80ed3f6cb6c59809966a002282c33a3454a0d8101d8b600087f4565a2f80a63b4a306937d002),(4,0x33923623523,0x4836c1e507b5007a1079f90354c7fbfe408362e60067bd864c75d600aafd0c9b666d855073ec4a8052f644022),(4,0x433333233133,0x8c6286afa872c75cec8689b011953a823404a0ce7d24a0cc5934e689b262c980101cf4030c0085cde0e),(4,0x43933633533,0x1b0007daf564c55d0e13686e527b14d02eb073c7207a9f00306fd8db0191c7282d981d0f5001f91b802),(4,0x443343243143,0x40fb081d60d1a2864314400088bd920cea2d399a611278019674214b7e60e3006b23a0820c762579ea),(4,0x53943643543,0xb61e6e4d90696c028873c4b054c103f8005ba7ccdba66d8c527bfb0c4c7cdbc6),(4,0x453353253153,0x6234f50818304c04d0b698b60b24f2149206d9a880eb4cd43136c09ace000f31d02a30007a7f64e),(4,0x63953653553,0x180d85ee1a004acc00050bb06c696d000adcfd99b65d88ee41df186cdc802db750c4d84ccb9b665cba011f237b26),(4,0x463363263163,0x36a9047a08c03d75ee92360010fdfaca0c005a2fe29b64731836e936ed00977a12),(4,0x83963663563,0x183cf1ee4c0495d41130483643621cb17001a0748436cb740a100156bcfa68221f009f567d88c546f7422),(4,0x483383283183,0x6323be82dc2af52e1012d800ed6793db6e13600644f20f0dd0e191b6c9bd6),(4,0x983883683583,0x314307dbc7f2141000ff7b04c208e60c0dd03e0c5b690cc00567f636c85582b4466db2220e800b93a86a),(4,0x304204104004,0x1a833cc92e660b97424c15077280cc0535da426dabd81c6fb50643a5f6c1eb3fe824838b11f4e6),(4,0x904604504404,0x46c002089f261b966d877867b00207e46006c5c300136da2d82687c20249b7298331cda22),(4,0x314214114014,0xc29874317b0b74f44337016f89d18b4f7860039b6d920d80455e1e08429f2790651b46ee),(4,0x914614514414,0x38b4c6da40246db31b93401532728196dba8093ba1884b31cdb26c10fa3f666c1b69ce8e6),(4,0x324224124024,0xda47617454da7e726e709206c0571b456d800216f60e20a6033cd4299bff01b16431501115c0016569ae84b20002d47da),(4,0x924624524424,0x6171d67f6a64153007a2682607b1fbdb0621b004aede0e2180122fb17c60d81426a0eed88acda86a),(4,0x334234134034,0x50c3b446a0098b7a1b04c18e39fb250021c600181f42b9b78b600cb5bd011836c0d00d78c7618e),(4,0x934634534434,0x50600a17f7281143c20264c1f4a5e84477180294d312003693f20a21a22c2cb68e0da06c29e83a6),(4,0x344244144044,0x1b11bd6f4c36c047cd7d02e9b94d80073ef7488003ebdef89060db714d152878a8ecfd861b351eba356),(4,0x944644544444,0x61b6a68825a68e93006a3da0ac30034dcff9e60419ed8186c003573f9660142746268e),(4,0x354254154054,0xa08c88c00d81d10c2004ddf4831cdbe7301775e6c536d924b01ee11cc5c86812256fa62),(4,0x954654554454,0x1b000bc63f090000bf7cdc2376504a60072e3f09800595fc4808296f20e9824286002617b46),(4,0x364264164064,0xc1044d10c2104686a0246f4030d829807b01a0a2186d766d01348316c2653c83a),(4,0x964664564464,0xdb6dc4a3b00024e3c5040001f0fa11d07b26ecdb001137cd3301b13469d47744a),(4,0x384284184084,0x134c3186d02ba6c1142ca018eae7cc80f6ef74791c87e6888ad9800049df062d4135016),(4,0x884684584484,0x184aabfb868463cec19d39186000acbdd219cc600275d0923002a93e9a70e25a9801727f44600ea0f4b6),(4,0x205105005984,0xdfa8cde8b5364506d126d928c00685f0a606eaf000209f8a8040dc2),(4,0x605505405305,0xa0000a35fb62364db66d939bfc86dea403b57208fc1093800ee79926c4412ba61b02c2c7462),(4,0x215115015905,0x40a089101c861b6c3696590d136da20ab7682f36c801d8579f7e8c06dcd8019a9d04688ff47a3a),(4,0x615515415315,0x8180130de6cc1a10dfc0006fdfccb06dc8019026a0ccf14c9ae8644daaca0ed2201a),(4,0x225125025915,0xce3b0e5ca0d9a00010ffc246124bdb62b036fe84520de3ccb05a5a6db27487df356),(4,0x625525425325,0x1b64042b11bc820db1af066f6051347800128fd1b40a3203f42446c019ef63d61b25b6d821565b50e3484a),(4,0x235135035925,0x36173f3f21ab08f3c86c9236d9a600474f680108000f07ea040d9360c2f9f240009c8f66),(4,0x635535435335,0x6c001fb79a803dac2014d811eac00107fb005b3ebbb4629b679539e408e0452d9d0d1949d0f4db74e),(4,0x245145045935,0xc46cdd10d84e06869b6e4801f43dcb6d806190bddc8602159800415748620b3630040d360528300425a02),(4,0x645545445345,0x18828190d8ba18034f7a1550dba218062ff408e622e3f706d4092c45eb01a6db6c242f5fa4b6db06),(4,0x255155055945,0x11bd6dba6c26f8f8006c5e83204e62a6901303aafc00081f904736d9a419425e),(4,0x655555455355,0x140445b6001e38d00509f0ab2f7d92854d7446600456e6c90915e8e36c273d3a43f200475e9ec42ec0221d29e),(4,0x265165065955,0x8280843c4db0005abec94d858a1bd01f3601675d809b023e648129ac10d8001fafba),(4,0x665565465365,0x36da2db062f7e6a9401533003fbd1911773c44600a421f0655e5e00110e8c98862404645a42),(4,0x285185085965,0xd80aedef9b6c114008673d90436c1940a0d3601546102336d98a0d82),(4,0x685585485385,0x36c8506d93015e42fea700027d7b07f1ce1730000b67dda1ab9c1cbb00fa7dba),(4,0x106006985885,0xc3f469ec0840004793c9cc31eb0091b000b88fc926deadb668402394c004b2790e69b16),(4,0x506406306206,0x6d8001241e4b09c86e6e980a1d60005fdd01602567bb4a72b9b050dbc421823ee7618886dd2),(4,0x116016906606,0xa06446c61e65e4029b6d99b000268fa2d305cd4790b94109366ac000d47dc2),(4,0x516416316216,0x4a990c58807116f72c7be700413e8522ff30022ae4399b426147634436051b3a0da6d93db01490c00060da02),(4,0x126026916616,0x36da2804b5ce06ac200637fa0b302026db2086d1b6db3241e6e65a84a),(4,0x526426326226,0x3503fdc9800222c2077e90e66db64c8251407002282d15306b3f4341756c304251d0000c0fecd8002ce1e6e),(4,0x136036926626,0x6d888d834af07a0d9c12c496ec23a1b60986c9bc803b6cd36c80d30da2),(4,0x536436336236,0x4c2f6db030593f494db40d09f66a0c2001241eecd31e41419cbfa03b61465e001456c0b4c8027e43430cd7e002f9ca057e),(4,0x146046936636,0x1b05a340606000103f9a6df96ebc8002c57e2a807c93c8126269c00d7dd3d36db036885e3a3b6),(4,0x546446346246,0x102b90ccdb729b02057e000351d19236c931ec760019273848004a1c0012a68698944f8019913f0cf1e),(4,0x156056946646,0x20028eb4d21401203beb6b03143001be4f54c3164c77b1060475bdc261500f6c14c00c2fedba),(4,0x556456356256,0xc0358f800a13d81b8dfd5801ff8e814300b9398001b4e8eb4040e10690126db43601a2d763911401ce3f3433283a),(4,0x166066956656,0x2d1f31150b400b63f444d8a0b330cd0641ce5601276105bfa41b6665323cdde),(4,0x566466366266,0x60d77470e6005716000b51a326d808a357dc2600fd99402e60074ad0991b976281bc4dba),(4,0x186086966666,0x2005cafdb36066af6029b03fbcd1562c41a33241bd4db6ecdb9643e340009bd78a),(4,0x586486386286,0x1336a0d58237bfdebd36d54350dab000af1a2a46ddc026097daa6d843bb4746db01091ba12),(4,0x7986886686,0x2f076005cfc849188709b00ab6f2834982dc47b4089804e3e8d590639ac035521c8211d7c009bfef9a),(4,0x407307207107,0x6158ff4378e6018ccd01d3000c3fe0db34c0902e00ce7d156800396682c8d9bb600b1adf56),(4,0x907707607507,0x6605161b504440008c6ff4c0d636909b6904540681f00159bcc0e6db6dca6948745b0cb0837a1e2),(4,0x317217117017,0x34801851378008aabd9b900779c8029ba320e62a06b374a5036de803a3721888452b416),(4,0x717617517417,0x61b6e901a99a7b66936eb6c9778b698d840ac86c8c2807941a980f62c00b2b5065815cdd812),(4,0x227127027917,0x90b9473a6b618b3031edc803400683d02fe98001927bc10c07870b446147b61dba83002327fa2),(4,0x627527427327,0x1a05ef3cf418cf0b4446b0f80467fa8738871e8a9b730bfe4af465b602d89cc18c4363085b46ee),(4,0x137037927727,0x542f0442c8fc5d8503ad294d93b063ffc0008c7502505babe8aa02a543dc2201339f2106f5458fd812),(4,0x537437337237,0xc14d0d1d22f6033fd1936d834fc66880e5e79c01d98e88f36f527acc92252f800236fd2),(4,0x47937737637,0xc0d074b5004c17000183680b6c02a834a5b6c930e13a31904c0e9b20e543003491f8a),(4,0x447347247147,0x206415d85b1f9d803b6f501614e7ed81a00045efcd16d9806ead41c8d8027fd7938a12990ec0166c4a),(4,0x947747647547,0x36dd189a67a31360407f478bdcd1458fa0262db3c2012058573260dc9d0c86826155bb5a0a),(4,0x357257157057,0x6c01bff4f6db606d05b4649ebb11dfc00e04ff13017f3a3123b99302064950b8402c4fefc901aa),(4,0x757657557457,0x1009a53d89303477b485003877a1ec8df2735b2d61058e8780a93d02986fe7219a82cd3580de),(4,0x267167067957,0x40048ef6aa40841d5a81bc103601007cf89b6d1394ddf3d1630ed260c05dbc20e6),(4,0x667567467367,0x6c0090ef92208dc11f615312095800248f4736208a4f90664603b04a8300010bbc53088b9b304fdec000fccfb6),(4,0x177077967767,0x6d4498091db0ea2035ef7c6007e1d049302691ee480ab6de323606c7bee75026),(4,0x577477377277,0xc009efa823a03a3ec36e9a8304c69d831b72f983e1c3039b6012b3a19cc46868c890485a),(4,0x87977777677,0x71ad0007e362d2055e2d43d0883d020fef400083dfe4a1b9500ecb78007087e6840145df7a306004a3f8a),(4,0x487387287187,0x80dd1360d6db027c2be101211c38003e0fe26c176e60011f5d0698a0448dc336c033b9c3a02db20a),(4,0x887787687587,0xc1806491fa3a1823b3fb6288f980a2b500686df2623598041cf4620a04f384db035e074411a2),(1,0x987,0x1402071e8e6db22a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
set_option maxRecDepth 50000 in
def c10rows : List ExplicitEntry := ((c10g0 ++ (c10g1 ++ c10g2)) ++ (c10g3 ++ (c10g4 ++ c10g5)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 19)
    (selected : c10mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1)
    (hrange : 6500000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=9) (cut:=7) (depth:=3)
    (prefMode:=c10pref) (by decide) c10rows (by decide +kernel) (goodAppend (goodAppend c10g0ok (goodAppend c10g1ok c10g2ok)) (goodAppend c10g3ok (goodAppend c10g4ok c10g5ok))) hp hl selected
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
      have hb₁ : 6500000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6500000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6500000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6500000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6500000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6500000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6500000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6500000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6500000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6500000 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using hcount) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H4_R1_H2_R1.H4 := CryptPrime.PacketNew.excluded
