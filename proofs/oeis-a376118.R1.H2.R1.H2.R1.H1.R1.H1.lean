import OMAReductions.R_oeis_a376118_R1_H2_R1_H2_R1_H1_R1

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
def c1pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ ((Nat.ofDigits 10 t) < 1001010))
def c1valid := explicitValid trial [] c1mode 1 0
theorem c1good (xs : List ExplicitEntry) (h : xs.all c1valid = true := by
  simp only [List.all_cons,List.all_nil,c1valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c1valid e = true := List.all_eq_true.mp h
abbrev c1g0 : List ExplicitEntry := [(8,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c1g0ok : ∀ e ∈ c1g0, c1valid e = true := c1good c1g0
set_option maxRecDepth 50000 in
def c1rows : List ExplicitEntry := c1g0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c1cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 1)
    (selected : c1mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 1)).sum % 3 = 0)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 1001010) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=0) (cut:=1) (depth:=0)
    (prefMode:=c1pref) (by decide) c1rows (by decide +kernel) c1g0ok hp hl selected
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
def c2pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ ((Nat.ofDigits 10 t) < 1001010))
def c2valid := explicitValid trial [] c2mode 2 0
theorem c2good (xs : List ExplicitEntry) (h : xs.all c2valid = true := by
  simp only [List.all_cons,List.all_nil,c2valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c2valid e = true := List.all_eq_true.mp h
abbrev c2g0 : List ExplicitEntry := [(64,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c2g0ok : ∀ e ∈ c2g0, c2valid e = true := c2good c2g0
set_option maxRecDepth 50000 in
def c2rows : List ExplicitEntry := c2g0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c2cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 3)
    (selected : c2mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 0)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 1001010) : p ∈ ([] : List Nat) := by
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

def c3mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c3pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ ((Nat.ofDigits 10 t) < 1001010))
def c3valid := explicitValid trial [] c3mode 3 0
theorem c3good (xs : List ExplicitEntry) (h : xs.all c3valid = true := by
  simp only [List.all_cons,List.all_nil,c3valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c3valid e = true := List.all_eq_true.mp h
abbrev c3g0 : List ExplicitEntry := [(512,[]),(648,[(1,0x0,0x10a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c3g0ok : ∀ e ∈ c3g0, c3valid e = true := c3good c3g0
set_option maxRecDepth 50000 in
def c3rows : List ExplicitEntry := c3g0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c3cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 5)
    (selected : c3mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 0)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 1001010) : p ∈ ([] : List Nat) := by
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

def c4mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c4pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ ((Nat.ofDigits 10 t) < 1001010))
def c4valid := explicitValid trial [] c4mode 4 0
theorem c4good (xs : List ExplicitEntry) (h : xs.all c4valid = true := by
  simp only [List.all_cons,List.all_nil,c4valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c4valid e = true := List.all_eq_true.mp h
abbrev c4g0 : List ExplicitEntry := [(4096,[]),(5632,[]),(4680,[]),(4232,[(1,0x0,0xd542)]),(5768,[(1,0x0,0x1e0322a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c4g0ok : ∀ e ∈ c4g0, c4valid e = true := c4good c4g0
set_option maxRecDepth 50000 in
def c4rows : List ExplicitEntry := c4g0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c4cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 7)
    (selected : c4mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 0)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 1001010) : p ∈ ([] : List Nat) := by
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

def c5mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c5pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ ((Nat.ofDigits 10 t) < 1001010))
def c5valid := explicitValid trial [] c5mode 5 0
theorem c5good (xs : List ExplicitEntry) (h : xs.all c5valid = true := by
  simp only [List.all_cons,List.all_nil,c5valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c5valid e = true := List.all_eq_true.mp h
abbrev c5g0 : List ExplicitEntry := [(32768,[]),(34304,[]),(46592,[]),(49280,[(1,0x0,0xd80c1e2)]),(42112,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g0ok : ∀ e ∈ c5g0, c5valid e = true := c5good c5g0
abbrev c5g1 : List ExplicitEntry := [(50816,[(1,0x0,0x140902)]),(37384,[]),(49672,[(1,0x0,0x8c8d8a)]),(36936,[]),(49224,[(1,0x0,0x14118a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g1ok : ∀ e ∈ c5g1, c5valid e = true := c5good c5g1
abbrev c5g2 : List ExplicitEntry := [(33352,[]),(38472,[(1,0x0,0x645812)]),(50760,[(1,0x0,0x1ba8f6)]),(32904,[(1,0x0,0xc4d012)]),(41608,[(1,0x0,0x1b62212)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g2ok : ∀ e ∈ c5g2, c5valid e = true := c5good c5g2
abbrev c5g3 : List ExplicitEntry := [(38024,[(1,0x0,0x218182)]),(50312,[(1,0x0,0xc3316002)]),(34440,[(1,0x0,0x120c12)]),(46728,[(1,0x0,0x191da)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g3ok : ∀ e ∈ c5g3, c5valid e = true := c5good c5g3
set_option maxRecDepth 50000 in
def c5rows : List ExplicitEntry := ((c5g0 ++ c5g1) ++ (c5g2 ++ c5g3))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 9)
    (selected : c5mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 0)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 1001010) : p ∈ ([] : List Nat) := by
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

def c6mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c6pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ ((Nat.ofDigits 10 t) < 1001010))
def c6valid := explicitValid trial [] c6mode 6 0
theorem c6good (xs : List ExplicitEntry) (h : xs.all c6valid = true := by
  simp only [List.all_cons,List.all_nil,c6valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c6valid e = true := List.all_eq_true.mp h
abbrev c6g0 : List ExplicitEntry := [(262144,[]),(442368,[(1,0x0,0x920d30d82)]),(263680,[]),(361984,[]),(275968,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g0ok : ∀ e ∈ c6g0, c6valid e = true := c6good c6g0
abbrev c6g1 : List ExplicitEntry := [(374272,[]),(443904,[(1,0x0,0x470202)]),(336000,[]),(434304,[(1,0x0,0x36c9412)]),(278656,[(1,0x0,0x8ffacd82)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g1ok : ∀ e ∈ c6g1, c6valid e = true := c6good c6g1
abbrev c6g2 : List ExplicitEntry := [(328832,[]),(427136,[(1,0x0,0x30d8c36d92)]),(271488,[]),(410752,[(1,0x0,0x36d1c3277a2)]),(337536,[(1,0x0,0xdb94316)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g2ok : ∀ e ∈ c6g2, c6valid e = true := c6good c6g2
abbrev c6g3 : List ExplicitEntry := [(435840,[(1,0x0,0x11ff3414182)]),(280192,[(1,0x0,0x6c572)]),(378496,[(1,0x0,0x18253799b86)]),(425992,[(1,0x0,0xcf36050a)]),(299016,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g3ok : ∀ e ∈ c6g3, c6valid e = true := c6good c6g3
abbrev c6g4 : List ExplicitEntry := [(311304,[(1,0x0,0x1647471192)]),(409608,[(1,0x0,0x118944a)]),(295432,[]),(266760,[]),(279048,[(1,0x0,0x130d04a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g4ok : ∀ e ∈ c6g4, c6valid e = true := c6good c6g4
abbrev c6g5 : List ExplicitEntry := [(427528,[(1,0x0,0x5a21f2)]),(300552,[(1,0x0,0x42580a)]),(439816,[(1,0x0,0x215b56)]),(312840,[(1,0x0,0x1188c0a)]),(411144,[(1,0x0,0x5b3cdcda2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g5ok : ∀ e ∈ c6g5, c6valid e = true := c6good c6g5
abbrev c6g6 : List ExplicitEntry := [(294984,[]),(266312,[]),(278600,[(1,0x0,0x618f6d8d8a)]),(262728,[]),(430664,[(1,0x0,0x43281a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g6ok : ∀ e ∈ c6g6, c6valid e = true := c6good c6g6
abbrev c6g7 : List ExplicitEntry := [(442952,[(1,0x0,0x47212)]),(296520,[(1,0x0,0x2837240e16)]),(267848,[(1,0x0,0x1b02316)]),(366152,[(1,0x0,0x36221a)]),(308808,[(1,0x0,0x20141a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g7ok : ∀ e ∈ c6g7, c6valid e = true := c6good c6g7
abbrev c6g8 : List ExplicitEntry := [(280136,[(1,0x0,0x31225a)]),(378440,[(1,0x0,0x503202)]),(262280,[(1,0x0,0x5022822)]),(331912,[(1,0x0,0x214c0a)]),(430216,[(1,0x0,0x300992)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g8ok : ∀ e ∈ c6g8, c6valid e = true := c6good c6g8
abbrev c6g9 : List ExplicitEntry := [(303240,[(1,0x0,0x310c1da21ca)]),(344200,[(1,0x0,0x1401806)]),(442504,[]),(328328,[(1,0x0,0x604dba6)]),(426632,[(1,0x0,0xa1cdea)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g9ok : ∀ e ∈ c6g9, c6valid e = true := c6good c6g9
abbrev c6g10 : List ExplicitEntry := [(299656,[(1,0x0,0x18284f210dc2)]),(270984,[(1,0x0,0x21b40a016)]),(311944,[(1,0x0,0x4666f1e)]),(410248,[(1,0x0,0x141942)]),(296072,[(1,0x0,0x565e40a281e2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g10ok : ∀ e ∈ c6g10, c6valid e = true := c6good c6g10
abbrev c6g11 : List ExplicitEntry := [(267400,[(1,0x0,0x2012a)]),(337032,[(1,0x0,0x46c11a)]),(435336,[(1,0x0,0x6c173229ff6a)]),(279688,[(1,0x0,0x36ecd82)]),(263816,[(1,0x0,0x286e6daa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g11ok : ∀ e ∈ c6g11, c6valid e = true := c6good c6g11
abbrev c6g12 : List ExplicitEntry := [(362120,[(1,0x0,0x80486)]),(333448,[(1,0x0,0x6e0da2)]),(431752,[]),(304776,[(1,0x0,0x1a06f44d6)]),(276104,[(1,0x0,0x115472)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g12ok : ∀ e ∈ c6g12, c6valid e = true := c6good c6g12
abbrev c6g13 : List ExplicitEntry := [(374408,[(1,0x0,0x36620a)]),(345736,[]),(444040,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g13ok : ∀ e ∈ c6g13, c6valid e = true := c6good c6g13
set_option maxRecDepth 50000 in
def c6rows : List ExplicitEntry := (((c6g0 ++ (c6g1 ++ c6g2)) ++ ((c6g3 ++ c6g4) ++ (c6g5 ++ c6g6))) ++ ((c6g7 ++ (c6g8 ++ c6g9)) ++ ((c6g10 ++ c6g11) ++ (c6g12 ++ c6g13))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 11)
    (selected : c6mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 0)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 1001010) : p ∈ ([] : List Nat) := by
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

def c7mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c7pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ ((Nat.ofDigits 10 t) < 1001010))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(2097152,[]),(2277376,[(1,0x0,0x4d59ca)]),(2098688,[]),(2196992,[]),(2110976,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(2209280,[]),(2278912,[(1,0x0,0x4e7e4381182)]),(2171008,[]),(2269312,[(1,0x0,0x3085bdb9c1b2)]),(2113664,[(1,0x0,0x1f99b0ab202)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(2163840,[]),(2262144,[(1,0x0,0x26d8984d9fb16)]),(2106496,[]),(2245760,[(1,0x0,0x33ae886d8a)]),(2172544,[(1,0x0,0x9b95b66e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(2270848,[(1,0x0,0x14215a)]),(2115200,[(1,0x0,0x306e20c0c9c0732)]),(2213504,[(1,0x0,0x8e4f7d182)]),(2261000,[(1,0x0,0x8d9366)]),(2134024,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(2146312,[(1,0x0,0x50c8d0a)]),(2244616,[(1,0x0,0x2e36608460e505a)]),(2130440,[]),(2101768,[]),(2114056,[(1,0x0,0x2072a102)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(2262536,[(1,0x0,0x68891e71a)]),(2135560,[(1,0x0,0x6db920d65b95e)]),(2274824,[(1,0x0,0x6883fd79ea)]),(2147848,[(1,0x0,0x4a9aa)]),(2246152,[(1,0x0,0x1b62db26)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(2359368,[]),(2129992,[]),(2101320,[]),(2113608,[(1,0x0,0x1493e83c478e)]),(2097736,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(2265672,[(1,0x0,0x36e8101a)]),(2277960,[(1,0x0,0x6dc1401002)]),(2131528,[(1,0x0,0x6a0d24a)]),(2102856,[(1,0x0,0xc2941b46)]),(2201160,[(1,0x0,0x31821613dce)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(2143816,[(1,0x0,0x20255fe8d9a)]),(2115144,[(1,0x0,0x3a6e889aa)]),(2213448,[(1,0x0,0x4ccdc2)]),(2097288,[(1,0x0,0x12a66ebb02e)]),(2166920,[(1,0x0,0xa1a2222)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List ExplicitEntry := [(2265224,[(1,0x0,0x51e60aeda22)]),(2138248,[(1,0x0,0x9ab7019002)]),(2179208,[(1,0x0,0x6dd42c5a81a)]),(2277512,[]),(2163336,[(1,0x0,0x436065006)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
abbrev c7g10 : List ExplicitEntry := [(2261640,[(1,0x0,0x4a1d6dc2)]),(2134664,[(1,0x0,0x9064db36)]),(2105992,[(1,0x0,0x1412b6496)]),(2146952,[(1,0x0,0x302e5d1cde2)]),(2245256,[(1,0x0,0x30deaf1b6d82)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g10ok : ∀ e ∈ c7g10, c7valid e = true := c7good c7g10
abbrev c7g11 : List ExplicitEntry := [(2131080,[(1,0x0,0x23f304877a2)]),(2102408,[(1,0x0,0xb4fe3276)]),(2172040,[(1,0x0,0x60813b4d9002)]),(2270344,[(1,0x0,0x13f68c940a)]),(2114696,[(1,0x0,0xb93608daa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g11ok : ∀ e ∈ c7g11, c7valid e = true := c7good c7g11
abbrev c7g12 : List ExplicitEntry := [(2098824,[(1,0x0,0x260e64982)]),(2197128,[(1,0x0,0x34e6daa)]),(2168456,[(1,0x0,0x120ab035cf66)]),(2266760,[]),(2139784,[(1,0x0,0x2872b6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g12ok : ∀ e ∈ c7g12, c7valid e = true := c7good c7g12
abbrev c7g13 : List ExplicitEntry := [(2111112,[(1,0x0,0x500f53ee08d8a)]),(2209416,[(1,0x0,0x14205002)]),(2180744,[]),(2279048,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g13ok : ∀ e ∈ c7g13, c7valid e = true := c7good c7g13
set_option maxRecDepth 50000 in
def c7rows : List ExplicitEntry := (((c7g0 ++ (c7g1 ++ c7g2)) ++ ((c7g3 ++ c7g4) ++ (c7g5 ++ c7g6))) ++ ((c7g7 ++ (c7g8 ++ c7g9)) ++ ((c7g10 ++ c7g11) ++ (c7g12 ++ c7g13))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 13)
    (selected : c7mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1001010) : p ∈ ([] : List Nat) := by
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

def c8mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c8pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ ((Nat.ofDigits 10 t) < 1001010))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(2097152,[]),(2277376,[(4,0x7540,0x60c1b505618db9c20e8bd929ff5d06c281d40014c7f16171fd0542df5e87837127326)]),(2098688,[(1,0x7,0x505073606f53fb6)]),(2196992,[(1,0x7,0x332c20223083f7f26)]),(2110976,[(1,0x7,0x30a38cc1aa454700557ac0ce)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(2209280,[(1,0x7,0x4d80376fb9b0297dfda)]),(2278912,[(4,0x5430,0x36d5618a902bf92600cabc87e3484c2185ce0468a88d8bda85a80551b84a)]),(2171008,[(1,0x7,0x6db6464ed1a02)]),(2269312,[(4,0x7520,0xbb7d0d9317fcf6ee6c0102be2618209e929b005bb7e93d43f59839481962f61aa)]),(2113664,[(4,0x7420,0x3014bf311834db130064cfe230c1360c60dc4b70e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(2163840,[(1,0x7,0x436a1001a0f8a)]),(2262144,[(4,0x7520,0x6c861cb44b36dd98d07f2188266f6f936da1b00d667d2)]),(2106496,[(1,0x7,0x306053ca1e2f5066)]),(2245760,[(4,0x7420,0x801367f46d8246dfab0649b0920ee98801427aa6d926dea)]),(2172544,[(4,0x7320,0x1b6620008e1e88294cc1b146df804e1a1a6c02991f11401dc2bf96)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(2270848,[(4,0x5320,0x312dfc0366c08ab91c81de5c0059fb0618368f36dd258e76c4e3e60606e9ec6)]),(2115200,[(4,0x4320,0x160e8c346618114eff360014a7a3142e8d8182cfb7ea616bcf802192)]),(2213504,[(4,0x4320,0x30a07081ba80de381305633ce9ec8d31363891380db00b107ba200121dec6daa)]),(2261000,[(4,0x7510,0xda88d83236fdb65341b6214c0421bc102a5f436db6461481e76)]),(2134024,[(1,0x7,0x183742102)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(2146312,[(4,0x7410,0x22201177ca6c910dbe423413bd83e42469b94dc2)]),(2244616,[(4,0x7410,0x14374d1a603f33d44300a7bfc84108c30708f99372460726702)]),(2130440,[(1,0x7,0x13643f2f00fb5c85a)]),(2101768,[(1,0x7,0xd800e4bec6db36)]),(2114056,[(4,0x7410,0x4226ada6a187fb27b0d85802e5e8f4c1faf528d80efff8a6db88daa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(2262536,[(4,0x5310,0x23111b37140db11b14a0d0a136005fbe8081b2764ae16)]),(2135560,[(4,0x7310,0x1b66b41fa0ae5cd4992ec02991737a5102)]),(2274824,[(4,0x5310,0x26524ada32c26adc6985293ec0093d72a46dbaa09128105c065da16df98a)]),(2147848,[(4,0x4310,0xc16712cc5336cc4446001c6bd8a99b74d84fa5981a)]),(2246152,[(4,0x4310,0x4f7d04db608e5c7604db94270e7e8862921b60e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(2359368,[(1,0x7,0x9ba36044e6c5a)]),(2129992,[(1,0x7,0xc2831d0d5299ed01a)]),(2101320,[(1,0x7,0x803ddfd36d8a)]),(2113608,[(4,0x7410,0x1b37828f03f0f63080f904b18064648d99a8744336dd21b2)]),(2097736,[(1,0x7,0x11f261ba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(2265672,[(4,0x7510,0xd5ee8e421a6004f0fa391f246d4db21000efaf7560222)]),(2277960,[(4,0x5410,0xc80472f9400913800cd41a88e82aaea1c8b0188041ba0a)]),(2131528,[(4,0x7310,0x8da945a1b6c4402d61b1a894db4045822)]),(2102856,[(4,0x7310,0x437160360fdb506d442129b726de2)]),(2201160,[(4,0x7310,0x14418880fb143fdcc8585ba1a46dc8267e7498c8e7982224a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(2143816,[(4,0x7310,0x6c1277200b0829a8324d3419c7506f927c45489009b6d8a)]),(2115144,[(4,0x4310,0xc902298221b6ae020129fa6e123746df2)]),(2213448,[(4,0x4310,0xc0419e046c1c4c200c95f29b00a31e809ff0089f625e500517a11b64e)]),(2097288,[(4,0x7210,0x23a36436407a11d66dbb4c8befa8d860dee84434b360d1011ffb06)]),(2166920,[(4,0x7210,0x30ccbcc0d0b8e742a6db62a3097b7d087a3f2182b17f0450136df2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List ExplicitEntry := [(2265224,[(4,0x5210,0x23a8469e1400934610036ae84c60d8ac2c0d46088dba)]),(2138248,[(4,0x7210,0x36c48db230fbde1b60983151fb11800c3fe1317161d1e196f2a)]),(2179208,[(4,0x4210,0xdb0084ffc9b04506e0a01569bb12368d8a0c66dbf36dba)]),(2277512,[]),(2163336,[(4,0x7210,0x30679cc6cd012623f613cc67fd4fa0295e90a0904a6db1020356)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
abbrev c8g10 : List ExplicitEntry := [(2261640,[(4,0x5210,0x5800655b0aa00452f2500f67ceb2024dbb31400a8013f6822051ae61022)]),(2134664,[(4,0x7210,0x106643536c342af41250840ac8e1440f7437e6e9906899ec4dda)]),(2105992,[(4,0x7210,0xa189b72b418a6d9369136098046cff86d8a)]),(2146952,[(4,0x4210,0x80738e230128e888c00dd3a210558ba1ca6e2bb9f686040f1e50604157e9b024d6102a)]),(2245256,[(4,0x4210,0x43afcf99409e6d8021c791d02e663a0a9b920769b46d92)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g10ok : ∀ e ∈ c8g10, c8valid e = true := c8good c8g10
abbrev c8g11 : List ExplicitEntry := [(2131080,[(4,0x7210,0xc30e380c42da3240793fa7084a2fa476094f6743f4db2325a)]),(2102408,[(4,0x7210,0x1b66b6c5972f4f66d359fd870953681b26205e10e8c46c01473d59a408dd2)]),(2172040,[(4,0x7210,0x25086d822d1fa83348026db46c07acf7c9b766df2)]),(2270344,[(4,0x5210,0xc0461e550d9a6d89b0ccd720a9b6a790eadd3936ed61b37007a80a)]),(2114696,[(4,0x4210,0x3604bbd404c0671c20e474a3b09416fa391c2c0369bc48da141b26)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g11ok : ∀ e ∈ c8g11, c8valid e = true := c8good c8g11
abbrev c8g12 : List ExplicitEntry := [(2098824,[(4,0x3210,0x1b6dda7f761b95430e71bdb193d9e82c84c0c47dc26607f78ec085002)]),(2197128,[(4,0x3210,0x304fdc62c004423f09b6cccbe77a18a300be5e8206fba83d799b46007f744321a)]),(2168456,[(4,0x3210,0x2211bc4341e843105cd1d202536600a013efa511a050356)]),(2266760,[]),(2139784,[(4,0x3210,0xb06d118233d2886db67249e749140295361bd7cd83020dd2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g12ok : ∀ e ∈ c8g12, c8valid e = true := c8good c8g12
abbrev c8g13 : List ExplicitEntry := [(2111112,[(4,0x3210,0x141b668c1b64db875cfcdd9b626414db7301ad3dda)]),(2209416,[(4,0x3210,0xc10dae8666d99d01994399b6c09bb7980b036814df2)]),(2180744,[]),(2279048,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g13ok : ∀ e ∈ c8g13, c8valid e = true := c8good c8g13
set_option maxRecDepth 50000 in
def c8rows : List ExplicitEntry := (((c8g0 ++ (c8g1 ++ c8g2)) ++ ((c8g3 ++ c8g4) ++ (c8g5 ++ c8g6))) ++ ((c8g7 ++ (c8g8 ++ c8g9)) ++ ((c8g10 ++ c8g11) ++ (c8g12 ++ c8g13))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 15)
    (selected : c8mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1001010) : p ∈ ([] : List Nat) := by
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

def c9mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c9pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ ((Nat.ofDigits 10 t) < 1001010))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(2097152,[(1,0x87,0x30ba0de00056cfa10c01b1f782)]),(2277376,[(4,0x80504000,0x26c04607da2c05b7e894c498ba052004fda5a646fcd8d85e8f72cd06c4c477f61c2),(4,0x84544404,0xc59674736098fb0749b6003bbffa6611082832403dbbf41d507821e41499aa404f40a),(4,0x85554505,0x601253ee18360074a3d527e7802ee7bd6d9052a89804b1c00069efd36c08b47000227e8d66c59fe1941250dea),(4,0x77574707,0x1b6cc873d87cc411b988ce0093ef9b4de2d82a31dee1936c08375036)]),(2098688,[(4,0x37078380,0x8afd0d9804da600079dfa98bcedfbf366b185d009976970801e81805b2f72e6db47301f987b66),(2,0x8777,0x3600ec16f963f69c00ec4d4319b010afca0b141fa)]),(2196992,[(4,0x37078380,0x1b60ba88ba21b0759da524c2421dd18ca001446c12a04879b18704f587a09980b1fdf88c0023a7eee),(2,0x8777,0xa0cb634be834d4000c7b3d5283000a53f4da096646c32)]),(2110976,[(4,0x37078380,0xdbf318304c1027b01999979101e10139980ae8e9cb420090d401c9f182a55a5a),(2,0x8777,0xd86b11a20891c017600986c140c3d81443000275f66)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(2209280,[(4,0x37078380,0x4f118336c000737e6d1b6f5cd823f26c09b6c52069e361c373601a774306),(2,0x8777,0x1b000f9bdd36478a23031a48f41fa)]),(2278912,[(4,0x50403000,0x6c4081f688688b47758c46a14cdb00058e7c88c58dffa326c0f02dd886d80093bd931233d1b6091b557c05c842),(4,0x53433303,0xe0d556c000c3f90f040f5236d8c0843c002c0cc19a9800c90bc5340d5160730002d778328936c32),(4,0x54443404,0x4d7ecebd04db04402c0f600048beacdb849b1486db241bd1d1b208175cdb7c2),(4,0x55453505,0x86c3e86c7618d80429690724db150064af60cc2db51ef8d8016ffb74843646e057baf46dca)]),(2171008,[(4,0x27078280,0x2024aff21ca1b763bb721ab650566db66c015f4f9a238b70f203853a62),(2,0x8777,0x1b600d98fd550c9c8db6e0d82)]),(2269312,[(4,0x80502000,0xe3f8cdb31829e6948a65d404728f32504d4f00284f7c4cd98088b95e2d3ba12),(4,0x82522202,0x1864226e5a60aabe012e48f0452b4e0097a5c6983991c661cc379076880379f420e80e00204da026),(4,0x85552505,0x9ea0dca980023774a69e64d1e34d13f09ef421b9b479570014c3a19c83721b91b0b012768cde),(4,0x77572707,0x1b6c8500018b9e2cd6b36da2716fbaaed586db6c5f4d92db16)]),(2113664,[(4,0x80402000,0x241c9b6f132053f5990e56c267ee9450636c00a17fc73202ae00284f41b82de20f1a),(4,0x82422202,0xd9a907ff9136f530123b73c14836e943331862f50d4d95364ec4141ca),(4,0x84442404,0x50db3541b749b00326bf4d080d011e84c24a1d08db6dd26c9cdaf13132d80271f3a),(4,0x77472707,0x401021cab65598cd25241b06400227ffb3141d90296f3d826022a1df86dd2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(2163840,[(4,0x27078280,0xd94580235730c264e6c06b6f454c2165f0001907db31b47c01598e2241b35409efd0a93fe800a1278a),(2,0x8777,0xc5af73348dd384003ba7bedb06bbd800c40f02)]),(2262144,[(4,0x80502000,0x61d2b005cdd1b3455c81116a6c1a60017bbe936f58c1a2b6c63a84360cd83bb318004fce92836af9842),(4,0x82522202,0xa00099bf926c59b00013c7d96162b80034f7e98def4001319ff9a54d800977ecb6d92),(4,0x85552505,0x7002f6ce0181a81f3f7300d9df7846f136c26b43d85520fdba06d99b03094f42),(4,0x77572707,0xc1a043f620078bec92db7800bc6fb49dbdb01391af279b0066ffc5608f56000fc732)]),(2106496,[(4,0x27078280,0xa85cdd11870818021ea5eecd80147bcc409b0dea46d97843a19b2886d1ba6d80132a7d8c2a8c8001e6afea),(2,0x8777,0x900016edf46db94d88b2fbb006c0322702)]),(2245760,[(4,0x80402000,0x196403c2d84a4f02c6bdfa28d3a761c180b53fe4c24ed41c1b6d1986d94300713fa6),(4,0x82422202,0x2810499a6ad106082e841c69b601529e66e824ccd9c49b7a60a1f80099f280d90097cb0003ed742888a71ee001edaed6),(4,0x84442404,0x5060041ef92c0a1a5dcc455b8392abb80545ca0366c0506300029bec626df24800c24f6e1460127dd802),(4,0x77472707,0x26002abf43cb333e001d21b0296001ba01e4246300ba395141b61575c009ab813604fff221030a13a37e2)]),(2172544,[(4,0x80302000,0x130000fd7d043f623122c3390c0b09e86731595fda9b023462ff325732008456fa36dd2),(4,0x82322202,0x8d20af3c80ee191e8d826c05a7ee1a07080d31300b3fc0004a4f94dda605be741b267ed19a),(4,0x83332303,0xc25ede949005aa7fb953746e6e000169f8260837982db66cc0c6da6a88ae6d92),(4,0x77372707,0xdb6c8cbdf5e2440063d9e49b6e130db06c0f10e0006a3d2fa68c8e3858146f6a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(2270848,[(4,0x50302000,0x1b62d40102fd09a015a397e0d217a1136dc9403257f63c906dcdb2050de26),(4,0x52322202,0x36000903d82d83c9a6809645c83628ae8012827dd30648d4158ab5e002e4fe1f9b4eb88d00db66),(4,0x53332303,0x1027015ddabe4dd01a3809cae609677b8141ca040e56db70f086d561ba),(4,0x55352505,0x6db6ecd0030cf9936c0024eff581224db02e9b63560e8e726dabf9180565fa8a0dd2)]),(2115200,[(4,0x40302000,0x405671c4c430004d5faa600465f6498baf5e0004c7b8026c3c5eec3134db74c083ff588da2),(4,0x42322202,0x205b8b001acfb14600f09f26625f2f1e646c01f37b34400230fb5541b16480ba000e087bd205fe8001aa8f16),(4,0x43332303,0x9b021ab8fab2f4b9ea600897fdca6d5d183360a0b91f44cda8000278fdb3041439c8001ce1f8e),(4,0x44342404,0xc202568cd6800067fece6d82646a9b60b01b8d4fa214c3307cd800ce7f46)]),(2213504,[(4,0x40302000,0x2058f6005286c13a0068d39d30224e87464244600347fd93e33418023bf5a9b0360580055ff72d83c27001a0f22),(4,0x42322202,0x761d00005a7e440196760d20021c1f0a6e9413955e60dc26dca610328d35e),(4,0x43332303,0x60203fb68238743c79b00444bd4306002255f366db436f1a86d8b6df2),(4,0x44342404,0x1908a600758e4694257569c2a6020c3800155f3101013e0421801e2fc1ca06db2495db9b67d001b6fdea)]),(2261000,[(4,0x80501000,0x36dfa601883819b00df9bcd90c09bbf61a860d0929c86cf236d8637e013f740a),(4,0x81511101,0x6db37056cd8a682210f1102f886fe5a6d89b6c0798c3eb79b6c03a15940acdb76),(4,0x85551505,0x206d9ed58009c7ec55836316de79885cfa0d19a2350c60008dddcb6866f6f43f66d99d87d8511d2),(4,0x77571707,0x1b008646f2319cfe8c93611630d14c135b8d280c03d9f56a00b2e85fa14f10a1d4c9f12)]),(2134024,[(4,0x17078180,0xdb6d9483248c001d37c8a180a8bc48765600905d8138505a37ab80213cc2c9fb47ee),(2,0x8777,0x30f62d1d361a8f8005d1e89b6271afdf73a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(2146312,[(4,0x80401000,0xd80b1c37b8a06c930df1a4c0064def8b8859d1ee6dac33cf4815a05027001f77911307c01446d000c000167fba),(4,0x81411101,0x304eef9010c31a324802a1712600a0e5e68b2d90049fa6f14cab9b76a0c2734a486d92),(4,0x84441404,0x6c0075cf82d480dbe93dd1b3cf95a84a60bfba3606db2a367c69b00014278ac2057d9a),(4,0x77471707,0x1b00f43d18e40dbb484222f7886c2924fcc9b6084fbbc303f6c279f5ea4d81046efa8c000133faa)]),(2244616,[(4,0x80401000,0x301a5df624c00759bd59b6dc24b190d1d40109fb26c11db79130bb1d60710c001b91e2e),(4,0x81411101,0x13a6db6d910dadd7801ca576ac8bdf39136915538480216d3914048dca),(4,0x84441404,0x181653d8060aa80070cff21f8d1be7d302adeefcdb6003d6ffca602eef495bc81b8744a),(4,0x77471707,0x275f8044138936c9266c3e4eb440e7cb9027d0073f3ea88690a22cc1e85f0c0324ee6)]),(2130440,[(4,0x17078180,0x67fb5802329d0906dab361678bd09080021ff1730c0837c000d3de69b682bafdce9b2a80139136dfa),(2,0x8777,0x699b62e1ffa5b6db516025a)]),(2101768,[(4,0x17078180,0x1812599a872dbe4c433c993efb52abb84001cf07fab100204f6c0800d596c3298052e5fe507a0af742a),(2,0x8777,0x460780389b6db24c3180cb218ba00b168e66)]),(2114056,[(4,0x80401000,0x60959cead9859c46101a9b7627db00ca730e207d1ba4db000a87799b408227f3a),(4,0x81411101,0x136a2140f564e772c0dc36db04c04ae7be581a81578a10d8c067d7d9a),(4,0x84441404,0x6dd2c36c18443cc846007baff2a0a0fada09302ef760131b6d7b40406c00149fc2),(4,0x77471707,0x286c8db7299b1b40eca0c122c9b12c4043745f6b67c5879a230dc8362c01f8e16)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(2262536,[(4,0x50301000,0x1b02ddbc7c4c08a69d0d300c72e112eee00923d182801607da63b49eea04f884aa19d75eec7a),(4,0x51311101,0x18037cf47b17ef6c0b34e59006e9c007b5dce65590c4c082c7b17c7e6fb96077afdb2),(4,0x53331303,0x36cc28b774f7b6d9a6d99df5dec62d92c004ebc891b0175e3de108a0b8016af5007e69cd22),(4,0x55351505,0xdb60565cdb4499909467c0020de24e10488b4020ce04e1cf5e61b6dc0c1ac0371f72)]),(2135560,[(4,0x80301000,0x100bc6eb36daa284e02cce8830248861023939301a2180131f2a6c00480bea6dda),(4,0x81311101,0x2066d1801b6bb1e60155ec1a60b71710b04f70cda534979021b0cc126d60e4a0002defb0e0dca),(4,0x83331303,0x53998036aed03b3004b5f37e6db6c9d1a020790cd302029650436c020c3e49b000b6ff2300d70e80e),(4,0x77371707,0x50c121e3306cca7b700d5f73237dc86fd9b6007c3edc8c0469984a40238fa803db02c9b73a)]),(2274824,[(4,0x50301000,0x6c001ed7e981ab7b74c13dfe000581f24ddf61b441037e6db3131f36410d800344fb2),(4,0x51311101,0x1093ef80054f690ee2fd74ae14c3491c8115b46ac460a18050ebc1981069c0b0a06f4a),(4,0x53331303,0x26dcc1fee88798157fed91aff67813185b6051d6c3448c612b6dfa),(4,0x55351505,0x8484982070f36006c0bd0db242a8f20ce60a23a1aadb06261a680851cd1a3436dc2)]),(2147848,[(4,0x40301000,0x23606445937b5736c99b2ca5ad826e81804a61ff36db9761d879c9b6009967c3e),(4,0x41311101,0x1327cc0c458a1ec58800164f8adb33cb3ec3a9904d802c13c1315976002986c7ace43bede2),(4,0x43331303,0xcb468e901a57e6460db64c001e0fc5a6d3bfbf198910f5a25f780254e6a46da2),(4,0x44341404,0x2a03621f91fd4a36cd20cd57940cb08f0dd094dc3b6bd360005cbe4ed42)]),(2246152,[(4,0x40301000,0x9802e2de454cc02b6bd91b6dd0b5dcdd26004261eecd869327da9206736cde),(4,0x41311101,0x906d89d0d2ac9dcc80283cf8a602e8c1e4929f200ce1bfe50d8008c0fa26808c8bd92),(4,0x43331303,0x204a9c44601247d8a2182038e7f971321e2549e6dc545e6c111b150216d1aa),(4,0x44341404,0x250e8dc6e30c00e84d88480496d3c0610289db8412f36da9b001e9bf06506da231ee96)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(2359368,[(4,0x17078180,0x36cda01241edd145fb0efda75074830019379b1006351bfc49ada80008c0f571837063b6de8c6),(2,0x8777,0x719f906a6dfa6c06597982005fb3eee)]),(2129992,[(4,0x17078180,0xcaa35801da7a02db1050cb4148dc0c120d9b99a09746e5002b660027ee97cd8068d47d8d831ffea08e),(2,0x8777,0x3007b5c87a862ebf618029826ef600036fd86461ca)]),(2101320,[(4,0x17078180,0x109d805bfa691b207842d8f446d800073afb66df39b76c8f53089b94044b2f98a),(2,0x8777,0x860d6c2bb6db75436dd21b7657a0a)]),(2113608,[(4,0x80401000,0x1812f0d40441807300773a2323b611178081ff7d9e36e5b680526f042b39c2),(4,0x81411101,0x20e69f4499354da30425ec1180404de2cc7594344d6073511e826d82),(4,0x84441404,0xa0db94c06a55fd4aabb0c4a0d5262680001fdff92010dda),(4,0x77471707,0x3239282d030d411986c4581804a63f1d43001afffe3270e002ad7fa5008ad7b024019e7432)]),(2097736,[(4,0x17078180,0x344ae27a09b6a986da198541f2b0062fa12c47f30400531209f942004ac57eae),(2,0x8777,0xd036dc3064959bccc21ea)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(2265672,[(4,0x80501000,0x410d11b04a7db1891b6d548000a39ef14db6c469cc014567f911810097403d0c005dbf06),(4,0x81511101,0x21921437acc1f37118166afc2cdb724d9b48340d346),(4,0x85551505,0x1b50cb6fd2706dfbcc886c429bba9c4cdb729b2832),(4,0x77571707,0x99bca0a66eda481a400eab61d3600d18fc18293e17e21b78a18229e763e)]),(2277960,[(4,0x50401000,0x69082e19d0993663798737091a1a0dd3581192e00a),(4,0x51411101,0x301d6deb5000d777b1b6de3d870bd2c60464a05405d414c502a),(4,0x54441404,0xc22ff8003f1ed0507789d434054374a86db036d83f4368bed12356),(4,0x55451505,0x18356e8136c550db43099fdb8536e060a09424015606daa)]),(2131528,[(4,0x80301000,0x50c8d82bc4f64901d69e000ef0f430530c00935b0a8612d1b97a6891b7c30dd2),(4,0x81311101,0x101ea0d81b6ed886d93107a5cfd9e221a8040818391fa),(4,0x83331303,0x848390f94364c43640e203d21bd9b300841800251ec04da0be53e66235111762),(4,0x77371707,0x1302430a068867266b68116daa18f73a44a9c8629b010afd8a64300dbfd9a)]),(2102856,[(4,0x80301000,0xa1800779eab50ee09d7a1a0bd1684980d8575076db6f5b3d6df4adb26),(4,0x81311101,0xd95cc5d050a37c0219cf747e4601f39b02662530158fa335b601637dfd74d8e90abd06dc2),(4,0x83331303,0x304ebec298a069d5da5b1090231862ea0088a0c37a9801147ce133120f604adba80a),(4,0x77371707,0x30624db689079e014d3d35072ed183180021a7b1b0257e90f4348ba588202)]),(2201160,[(4,0x80301000,0x194054c936016ff108a173b736c121b18ab9c2067213cc30ff406),(4,0x81311101,0x6807a05e845800157ff0960046397a119df77d82226813cb7f09b70a504481a),(4,0x83331303,0xb9f21b646055f2f45711a181b6dfba4db662ad6c37ac306e0db2),(4,0x77371707,0x3641ca3bb0e9a0285a6c846d8086b7e095316009f7c290c63e6db984832)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(2143816,[(4,0x80301000,0x607ba1840a200293fe53626c00905e09a6890049bb404c02a8ca0610db86),(4,0x81311101,0x301bd1c014e3dad8266e41da63a49bcc6c29f99c84246db39809067bc4c85f9cdca031ec00565a22),(4,0x83331303,0xc1637002abec7f6094db12db00062be461aa27bd0c1802b523f520da24020b1a01b601fa6f8a),(4,0x77371707,0x61bd9a861828dd3d11ab338eeb3605cc02edcb0151844549c1014f64e3a0f452)]),(2115144,[(4,0x40301000,0x286f4c01aef9b30ef01473219b641efa3166e28259c868a047c80b316bbe9019b212),(4,0x41311101,0x1ac044024af4026db0445eddac40ae00827b1c236c5886c505acd9b5a832),(4,0x43331303,0x160d8005e8be0c069eec78c11394e1960311b6348c7745a21a028fb5a49b6c53963ec3cdd2),(4,0x44341404,0x2182e0ed816c18527daa893cb41303f3ef4394d8b3a36c521f360133698959660d5b604088f0be)]),(2213448,[(4,0x40301000,0xdb6c90d8261db3d8226dba340e5004d3f47a46dfadb16),(4,0x41311101,0xc9063171fe62cd801039e465060981f5b54046a65d86a981307b62504802),(4,0x43331303,0x4002ee781b6d9303fd0680e58040eaf46e993c87d006d9419383ecdb90b30455c85a),(4,0x44341404,0x61b00012779360024a7f5e6815878e805b6c944606c01a07d12a7e8d898382743a)]),(2097288,[(4,0x80201000,0x2419adbb66c1a0c2fb31400c0a7a92c26a1c92db02a028e1e616c61ba12bfdb76),(4,0x81211101,0xdb0023aefa240809b6d1b6dbd64c4a18a3b468c04e863ccc0edb002cfe68e),(4,0x82221202,0x8d8b39238037fe43144001157991b6f150887bbfa30360bb9f7b36c00b84f9360a7ba22),(4,0x77271707,0x1362df96f946e9c06d1e74981b593d02606d5fad99825366c40715da3610f9e8e5e)]),(2166920,[(4,0x80201000,0x1b706635a6d881dab7476e605182ed1d2633b6169c60119fff22feb9b00c1c2),(4,0x81211101,0xdb6a2812163d80465c87c204780792684a6c00036cfe384464ba09113e8c9a0e6a5b75a86a),(4,0x82221202,0x10f098176946c010ef7aa464db6dca41b7804853bd206500c20d4dbe1025a812),(4,0x77271707,0x6db836dfa6cc6143879b2a08ba3907f9b60843f10c5d131a86a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List ExplicitEntry := [(2265224,[(4,0x50201000,0x50c440f76259062fd35a4ac1eff80181b8640f980b30034ef84db71a21f4a),(4,0x51211101,0xdb74c46139b6cf886ab04a4eb4d9339674b36dcadb0049e7f134a9e721ba),(4,0x52221202,0x1368d1b466c0d0afa0c2fd3db248207bd824a113624d0da50800204f46),(4,0x55251505,0x10f4d1b1b6acc6a85d425600c98f36502066f47cc7069d6ec6336e86ae6c356)]),(2138248,[(4,0x80201000,0x108d41a615ccc05507b1300193798c33e6e8a050aa1b6cd3236d82),(4,0x81211101,0x326243648644f003899e42003dc7ed851ec018be92230b6f9f45a2166c3b69b76),(4,0x82221202,0x13afb684c19c819f501b08b1069b0d53a0ddfe9c224eec5011e7a7be5b3a802),(4,0x77271707,0xd80051bf060ac80d1911b6238b21924f96d84414b99f11b7620a)]),(2179208,[(4,0x40201000,0x36f8dbc7cd815633dbd58281ea449cf20e4006e3f64c24108d80801e846),(4,0x41211101,0x18743c01637a30a13fc0da1a0f9facd81767b5004800b3fe0906ed84018b9af976c9e),(4,0x42221202,0x40d800109fc10113e3a813e6c000be7ccdb60302728114db76a1954b66a049b007f23d96dfa),(4,0x44241404,0x30ea5e03400833c00fc37b336d0907ce9a0283609e1ebee9b6001edaf63600409ee1e)]),(2277512,[]),(2163336,[(4,0x80201000,0x286db236db06233664264db136da240a8bb0d1f6c62e4fa4a),(4,0x81211101,0x6037488dd36c789b85f76f5800169f92581b1361349ec038687d00085cfa8ebec0133f40a),(4,0x82221202,0x1406ecd8012c1f9b9a1cf9fa03c841cf5a41b7488000d0be530408740ad41a),(4,0x77271707,0x360483609c3614d6c71b950f5cea0a8304b3098fe846d8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
abbrev c9g10 : List ExplicitEntry := [(2261640,[(4,0x50201000,0xc261bb043601fdfba4d800a69fb2184743b66db68d806bcfc22006f1fe49877367db2),(4,0x51211101,0x30ccc129f5004c162bdb260db570a060389fb0362ac0395a6cdf5acec10821a),(4,0x52221202,0xd779f91865a3324f5060d16eb4dba205cce8688007cfe42007edc812),(4,0x55251505,0x581f6d8390c1a2a10da140002d9fb48024c93d4431b5867ee1f9b6ae2dd7a9e)]),(2134664,[(4,0x80201000,0x10c00439f936dfb48923d5376e8d9ad11e62c61bd0de3406),(4,0x81211101,0x1b00216f56401d564384808d5d041034acca697006f57436601979f74f1180058ff2d81b323a19e),(4,0x82221202,0x6daa9e1d059011aab7b0e35e809397d80eee688088c3e59ccc70030e3436),(4,0x77271707,0x6c0911ec289b56122f3410db78c284300529a111b3481181b06287a)]),(2105992,[(4,0x80201000,0xa000827e4500a8b90dba6db6d9706d1278d81d5fbe44066f3c000b47d0db6ee),(4,0x81211101,0x34cd58126507a6c0aefdb362000651791b6dda4c06014b2742),(4,0x82221202,0x86fc2a2e8dd30028f7e1b2ed4afc2e6dbf5b72c3f5e7c2010f3982a),(4,0x77271707,0x20e98fec51810534eddb340c98641cd1711e86d0000557f8f8878d0dd2)]),(2146952,[(4,0x40201000,0x19f0c78966192600713ec8d81ec8f66f36cda8649b007297b8d1fa32),(4,0x41211101,0x3620cabd800fb3e491809663c1986e9b6e1369d91c3404dbc6c4945a87a),(4,0x42221202,0x6dba686464ff28359b0309600578ed1818370841d0060007d3f44801a27d098faa21a6a),(4,0x44241404,0x2c0d918288f6c9912b79811c4cc8af13cd007a3763c2002463629300d6ff6a8db96)]),(2245256,[(4,0x40201000,0x216e3240c08d23a233603b6e7513243d1e018bf13218155c3e691b626db2),(4,0x41211101,0x300326f936d9331a15f800207f731c95bf62c21e8f057505421b050db46),(4,0x42221202,0x622553b03b56013068e93614f21d1e21aeae2b6399868a058abb1a8c19022006f5fea),(4,0x44241404,0x1a1306ff11826af64e60e16e404d3144c00022b2fe2deb3211827a8f4e6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g10ok : ∀ e ∈ c9g10, c9valid e = true := c9good c9g10
abbrev c9g11 : List ExplicitEntry := [(2131080,[(4,0x80201000,0x3607bdf45136ce600407f83050507b744b8c86442726d91b01197dfa),(4,0x81211101,0x11094366602e0af3336ae605e5ce409506a643bc69192b825c26d80055ffaa),(4,0x82221202,0x422eee00130741b6002351f89803a5ff0d58d415323234a330e489281bdeb032),(4,0x77271707,0x55ae42cc21e39a24ffce461629b7e1bef90e136d919d43c6)]),(2102408,[(4,0x80201000,0xcf55a30c1b6cc281800ad48fa0800491fe8fc2416c0005247e0200098fe95090748d82),(4,0x81211101,0xc1147d044002387c2180168cf50f7366a1b1de95b30ff2e306c790166c0f4317742c6993a21e),(4,0x82221202,0x6db000db3793a06f1d0ab090347e46dba7a30210c00140f9b8ff5e8001cb3f0c1656d032),(4,0x77271707,0x26db6c4d9ef3dd0c1300683a4080124f42a00c61c2b70e23354001bffc9e)]),(2172040,[(4,0x80201000,0x81797c004367d1581801dad7e1f211247c002d71f821bd4e049d2b00017c3a94f9e4228fa74d6),(4,0x81211101,0xa179bad81993740650b8275d0001427d90001623cd8d074762c4b21f318706db76),(4,0x82221202,0x46db636c52c0d704ac101f80097e3e54de1b02d9d352f45f539828b61da),(4,0x77271707,0xaef4626e092ed5983a997daebd247a6e6e5236009407d1ec02795e4f9b6c20a)]),(2270344,[(4,0x50201000,0x10db98df7ec79009d4cf730b57e00b051f6a02a7eef5b6e5e4d05c2133752),(4,0x51211101,0x8db811a61008fef3249ece622556c52681431bc78e5dd8113b6),(4,0x52221202,0x11b28715d8631bbeb506a8db87003abd430a009497a1250261bfb3301c9f5bc895010d3da2),(4,0x55251505,0x1436e80095cff29b602efecc111a86848801c25f3720098bfd0f202ebb50125de8d9a)]),(2114696,[(4,0x40201000,0x4c067b69c8ceb6101a60245c208473e6b02a6db6ad411766c34248600e3aab614c09839c2),(4,0x41211101,0x236c840226dd090c000472bc461800c93e52307294e9edb0306cdfc9b6db25a209aca762),(4,0x42221202,0x19e301096c224307bf8d415f1811c03b0e6d8a30e8db364002d47b100599a2a),(4,0x44241404,0x20df60603ae69c9026e862618009fde288d88ec0fb569a02e8021e5d24019c7dda)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g11ok : ∀ e ∈ c9g11, c9valid e = true := c9good c9g11
abbrev c9g12 : List ExplicitEntry := [(2098824,[(4,0x30201000,0x6c018ecfb1b04db00094fea60576c003f1d6cc09839d1b037d96fc4d87a9172ba0da2),(4,0x31211101,0x8dcb607206001f2b474d934c6443a3f4cd07ac1ea876aa066f5b046c62f49e86),(4,0x32221202,0xf7721a8bfae6a8805d27505537088d811b6d5100172694db6d9a),(4,0x33231303,0x4207398b3e99c00c239d221b000222f676d804c53dea424739b03481a2a6d189c8e5e40080295f402)]),(2197128,[(4,0x30201000,0x69000d7fd418a567d0010bbf25060b27f6e5e60fa7cf520628dc82285a874668dfda22),(4,0x31211101,0x1bd89a90cf6ac02c59fccc53a6c87a21b94da1b6f926003fa7e499a),(4,0x32221202,0x2758336f3f4361e9f6000122fe9e13fb8e439310086c72daa6e80464790d92),(4,0x33231303,0x106af3e710c810d600500d8dde6dbc790a321b23149f80253e43f4611301206c32)]),(2168456,[(4,0x30201000,0xdb1251cba3136498f42ba346db26602e2dde64620c8ee75b60032b7f96192),(4,0x31211101,0x9a0e8d8987ac9006a3a3f2886dd36c061b9446473c3841660b8d801726c12),(4,0x32221202,0x6dc13066d800b0af7200c38d3110023ebde181c38c874e6aaf436c6c15c4ec42),(4,0x33231303,0x118005527a26c924c2e74c006dffc63f2346698486fd88086025d6ff0991c65cd1b2)]),(2266760,[]),(2139784,[(4,0x30201000,0xd315b688e09d20306c886c946dba7cda33044fa4a),(4,0x31211101,0x10da9823ad8003f1ce982190be082ed5b4046046e1edb72f10db6c10dda),(4,0x32221202,0x1000d28f2318526c1529801137b00216e6d14db2460e5e907e6dc2),(4,0x33231303,0x26013069e260a9ef1809e6d8194099804a6f6c50740344a330e79126c218517a822)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g12ok : ∀ e ∈ c9g12, c9valid e = true := c9good c9g12
abbrev c9g13 : List ExplicitEntry := [(2111112,[(4,0x30201000,0x6da996ab1cd9d24a8600c8574628360841c6869b0018bfb85867b1536d14bfef74a),(4,0x31211101,0x150ed6096f49a33b0ef3c2dc55c8a007a11eaa4c82c47424607efba2b8800312efe3e),(4,0x32221202,0x294f4eb99fa2dd0107eb581a914b080035f0f474c115af21e9b6c9382429dc2006),(4,0x33231303,0x661b4236d18b0188de3c9dae0101fa00d805e784029b010f58f59b650d3b982)]),(2209416,[(4,0x30201000,0x11b04031b2ec224db9b88083dd0f36d9010366c7eb21b83212),(4,0x31211101,0x400d85f2801411f82645aecc04ba8fa1079f90ccdb609b000b5bd8a1c2),(4,0x32221202,0x463cdb436dab6db43623891d0d23551a401cdbd3300e),(4,0x33231303,0x384ea10db24db6f9b60ec09cc11c84e086698368561079001b67b46)]),(2180744,[]),(2279048,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g13ok : ∀ e ∈ c9g13, c9valid e = true := c9good c9g13
set_option maxRecDepth 50000 in
def c9rows : List ExplicitEntry := (((c9g0 ++ (c9g1 ++ c9g2)) ++ ((c9g3 ++ c9g4) ++ (c9g5 ++ c9g6))) ++ ((c9g7 ++ (c9g8 ++ c9g9)) ++ ((c9g10 ++ c9g11) ++ (c9g12 ++ c9g13))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 17)
    (selected : c9mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1001010) : p ∈ ([] : List Nat) := by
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

def c10mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c10pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ ((Nat.ofDigits 10 t) < 1001010))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(2097152,[(4,0x87977907980,0xc300dc7ee846000377df170b19c0236f41187e8f0101adf9ada06a96fce0c03bf580007e3474f07b66f9041007f4efbd6),(3,0x987887787,0x21801665f5401517e00006b9e8e1082e7835e400d80a92f6c926339800031ef86f59f8700080fa2022)]),(2277376,[(4,0x900500400000,0x4a0321d18150bdf00010817d3306bbb47c493ccb8ffde8c1886db6a4743132486743a6e044a29d24a0dca),(4,0x940540440040,0x136c0001357929c336cd61b6dd2607f7f000099bf4da041d3e3434c0b72c00567c000104350c1a06d82),(4,0x950550450050,0x69926005d63d510431fdc08828e3d8013d67daa4a0ffcd868e5618e2d33507ae280002598f236af0000f4878a),(4,0x880580480080,0x3318d000573c0000c7bf91460d18409b4000dccfed536c0172cdf45202882fc000f13ec626c54234c00052d39044841cdba),(4,0x904504404004,0x1b60009abdc1005455ed925df3271b91a37c96005a79ec01ea68bf0006d1e8c926d16012efdb46),(4,0x944544444044,0x11b6d4a002eaaff84c030abf0002c8bf0480026d3000055dea98aff6004d6e853600212f15b0e22bcc4a2b21827d156c2a),(4,0x954554454054,0x30021f415ecd61d4ee00118f3279b0026b7b287f1027b003a283f444002567f08b2cc01f1ff9aad800a93e446da2),(4,0x884584484084,0x9b6000fedbc4987c9218000ca372069b6062f27c81984d4e41abcd80000ff7badb6e936005d6e5ea98015f28faa),(4,0x905505405005,0x1360551e3d04a1803309ef57e50c025094343641054b3c3d013600248fda989a1b800f6aec2b6db0534f1a800bbbe0029bec5a),(4,0x945545445045,0x36007b6b0000bb1fe5d00002787f98aa32182009a35036c00813d8282047e43ff411a0d184fbf6d44300250ec02),(4,0x955555455055,0x1a1798002314f8982d2fe000607cc9c8d800ef9ea6c1c739a0a6cbfe4e692906003ca60001d6fe936db9c29601701e846),(4,0x885585485085,0x1436001f37ead8fb5f8d435919783b00207b080cd96dee7903e4d8002d08f24c1e70000986fa7d302c2ce6f0310017200001e71eae),(4,0x707507407007,0x26c0dc0c7f836d86362e000a9fa326c184b2199b6c50fee4003f3f3d450600413edfb4436c001337dcdb26f2ed1b2),(4,0x747547447047,0x1d03069876e049b44557cdb0000a36fa8b574db3a4cf5ea16e4609f547fa983b3fa1111e186005e97c2),(4,0x757557457057,0xcc315914cbf6d19b6c005c27b536dfb23085fcdc33cc8002a4ffa99800008faf56040dea),(4,0x777577477077,0x360bd2efefc4828964348219b611b743460fdb068c26fe4c46dfa40001b7fe6a323e6c636dd2)]),(2098688,[(4,0x380080930900,0x374196a64db810400b5a3a126c018f600083341536c988d8260197321d3cc00903d8830000ab8fe2),(4,0x933903980880,0xa0c111b1fd41cd8099d4b7d9300968d843004b1c83a6c0118f60000ac1f46c0008d2f766149c30005b2e846836c01848e816),(4,0x983883383083,0x120dbe6db0dd6d1ba1cb50c0617c0000212f536c000b0aff62a2f8001667936d800aae6000060deac830f30000539fcac12fd801159a5a),(4,0x907707307007,0x5037e6db76b00240f609809d9b001926c344c305723ed49b441a8721890c24e030001c4e1072),(4,0x937737337037,0xc36ff0030fd1a990132000559e984007378001bc6a1a9b6d804dc17b6340002b35f566dcc49a2236986d8a),(4,0x977777377077,0x14301457b6d54db948c055d7d830603906072a4fd82a6d800039bf736c00126ef6ccdb0006c2f6c450007f5b0000c95a3a),(4,0x887787387087,0x6c20f3800012a781b88bc82c862c9b0035d17cb6013c59fa650020f2f450c1b0027ef6dfa6c034b8c000250e86db010f7a7a2)]),(2196992,[(4,0x380080930900,0x8c022b6c00026af1615dfc653f6db600e060dfbb065312aaf800826b4326db64db64601386c02),(4,0x933903980880,0x32438ebec00d5b21e213eb980003ce3c123014483dc0914002c47ef836782ce0042fb60d9b024f9c7824021e16b05a),(4,0x983883383083,0x9800578f12004c7e8e4d8004443e49ab26c120db66b06c01c4cf64c1cddc003f190e9e),(4,0x907707307007,0x1b6057b974e303a5c00b97a1a2200abbd8b4300907d04e533c089f61fa6000c9efb26db006f81d78a2e8f60f9ed180001307432),(4,0x937737337037,0xe3ff0009e81ec8d80236fbb48db02084c013b3d0a4c09a9ede11a8a4aaf200074b9e6202295c0013af422),(4,0x977777377077,0xddb2e558032c338400607f878000f93c536c0070b6f662e9dd0001d31fe19d0d0eca7c000299e102298000c3c3c936d1ebc8f50d3630f83fa32),(4,0x887787387087,0x1b60000572f3300dfbdb04db3ac57a5a828a0c000369fa4081832c0a741141a51d1802677b6112649b06)]),(2110976,[(4,0x380080930900,0xa1b0000629f92db61e5f35cd53600253f9a306c02358beccd81b3b800c4ee824167580167f360b6c00018dbdc30600087fd8a),(4,0x933903980880,0x602c9c206e10c526c481283c004c7f42dcc30f4af9f9b001fed013219c3650f507360d844d8a6),(4,0x983883383083,0xcb5a0000c2ffcdb60000761f06682c24ba2900453cf24c1b35f0002d5f918100013febd8a801bf157b9b001297edfa),(4,0x907707307007,0x141543600378e74e6da26422b3f46a0061ff1f460ea101fc41bfe5f01717e7b8520d89dec003736c79b0022b7ba6),(4,0x937737337037,0xa1981038ffae9cb6d801e49e6943604c010ff452611f7f000591be62359c83d48801545e000b10c7a98d1af0019a3b812),(4,0x977777377077,0x800405ef5736c5308bbdb721883080000d55e2895fa36c4a080acdc82a64331d1bb301b30d1d2),(4,0x887787387087,0x10c005546f436d8000434f54db0fe57ad8048007ebdaa6d800a46879185083800683b149b6c0004cff0ee18182d1fa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(2209280,[(4,0x380080930900,0x4a3a000027f7908003e4f62cc00ba3de1000a5ad7c19066721b16c55d178002d31ffb9b002165f5760184d80157745a),(4,0x933903980880,0x100952780013374776d20c136c1270f6019e68c1c3c2e01fb72086c07506a0ed902120e002e9da0184f5d18a),(4,0x983883383083,0x2077c7415b603d732bd598fa3b9c246c536d936da33646140c0000a5fe9e),(4,0x907707307007,0x36c01aff983730445cd910c02e943e26d8a6c0c8345f26c000366f70e6db140ae377b6ae),(4,0x937737337037,0x987700c6fddb0a7f7000581d14941b45d798016268e47e83604d81ec99d0b6be600524dc8d3051be021d1a783e21b6c12315325ec02),(4,0x977777377077,0xc36db19804430045839fa92c2e8c56836e05030000c5fdb26c4e8b469f46400002e4f82),(4,0x887787387087,0xdb6181ae04e000041ba8588003857e0cc1443083d236f00007157dad82a6eee10c100036cfb7c56800dec3905263e73058017e886)]),(2278912,[(4,0x500400300000,0x6c169a32be9660000281f6c130268a3000e5b3082cdb009d8df79336c616bfe68d000b9cd7db9b0542f0006f67a2db6dea),(4,0x530430330030,0x400023ff20ecfd86c92836000aa94fd241a060d1cb9b5024d80215f0002a5ec106178600008e2fe92606c00f5027f2),(4,0x540440340040,0x1b00fa3ed1402c36cfd3cc53e4c00262600005d1c811223a30098c3ed8250600f9be81c436c0860e6ff294a53500000debfa50d81fb9e579a),(4,0x550450350050,0x150576b41e88edb6c009fbdbb3001027800033dfca983c0353a13fca1b740203059ed9c2034db6f52016ab1a0a),(4,0x503403303003,0x260712445f96c424cf8000509ec986db436085fb8324c01656000a2f9a2db6c143f39ec1d236dba1b63bdaa),(4,0x533433333033,0x30e143b40c4a0dd26c00a0c9f0901956c0153f414db2a38fec1eb60407e002a13fe918014e517f9851bfb00008ffd92),(4,0x543443343043,0x40c3fd0961e22b000438d42137360fff7669a6c010a3ff14c36360055dcc00000acfe6a302f52f6493b1180ffd4e0015871a802),(4,0x553453353053,0x1b0691e53ed6db44c5e53800212bfa1b6db336d00384034c541b20fcdba29613f3d0c0c1f5b506d82),(4,0x504404304004,0x300735f404d83b6cc1b7cca43b90dc480bb4ab4a4675e6e49809f743c9362183947fe838d8039c41f66),(4,0x534434334034,0x30c0222f00004417b2db61dd5a00000df7e9199f70001b03d56db6db1489fd0d4801fe6c00023bec4336d8001c397f5b01607b06),(4,0x544444344044,0x196cc7c0549281eaa01357b6c1086169a9adeeb0e25f0033207ed36db8801154e0002b69c80298110002943dba),(4,0x554454354054,0x2645236000f9b9e0c43433154fdc2db001a533e888b4e6eb007e05800028f78a24e79b842f13f001b36bf82),(4,0x505405305005,0x1c076fd6f206237ec8d809a61a49a17348c001ed6c02506db087f9b000145fc33c4a91b000782e9c6c3326e001347fa026),(4,0x535435335035,0x4c053ac002c0d04d8008f9e6c436e8a0db6a9a606c48647d089b6c0001823d4db60013f7c2),(4,0x545445345045,0xb03603ef57b841b6000141ff26a0650be001490fead8031fb5014db42c0d8003e73c9940184b44280169a95782),(4,0x555455355055,0xd8054bc001f3e94c494d8185fd836028a68fc211041425a83d10c0167d7b06621e180093bdaa)]),(2171008,[(4,0x280080920900,0x370209c1e86a20232f8002c507a26db0593ed9263220fedd9830028df6d53601c83bfd36c05631e836),(4,0x922902980880,0x2000215ff830c7224000c7bc1d80248e0005a7d8989b1bc0022b792db37e6d80001127808da2),(4,0x982882282082,0x1801967c4db6f50b27e6d18011d8f00002bbf54d80646bd8980d4d32f865060052e17c960db86),(4,0x907707207007,0xe903800b67a88c269b800cb9a37a9b6000241fe1190a97600001c13cd1c5f9b98af94e7ac10607b8f30000abee251b0000a877e2),(4,0x927727227027,0x86006367b6e5c5b0092bca88cd6f7e11a5b20007913e99b60cf3c600053dba821b64d885d00000e3ff59b06cc6003f4f0346d800b25f7c2),(4,0x977777277077,0x80c4578000f6bd260179f00083fb8326e2990036cc5f70d80f00c001a8ee04cd408cae73b4db04b1187ed901a17a3764c02d80c0004b36580ae),(4,0x887787287087,0x1b21e9678cd40269943b1886c001702fcad8097cbd050c19c59e38522d7d05833ef4003a156789013d9e50346)]),(2269312,[(4,0x900500200000,0x4ecf6d03e334fd46e1da91b60507e3db055c3cec4b10004fae0001117e26d8001343edd1b6dbf536019237b01034c9cdb2),(4,0x920520220020,0xc369f6d0db4d517fac026bb8450047dcd4f64d0da9bbba09400d10f0000680f04dbd8536d214c50a707452),(4,0x950550250050,0xdb6002319f6263d01a0670004e1790d136003a1d7b2db06cbf9e04d81c6db5fc36ce4b31c0006cdb6093006ad801456000227d20c30e22f60001ab76a),(4,0x880580280080,0x880a0b95ec13980c473d2ac01e7e8000ad9e24d8260c2cc27da1b6c00098fe53603be4f88db137efc75a),(4,0x902502202002,0xda00004147b9b6017f16c1b3600a3df90b5ed4119c23b1bb06a18ac245c000196ee00c55268c00c972cd028263cc00061f7aa),(4,0x922522222022,0x1b6de3040c330a6cfb6c6a980608f6f8db6288014e57a1a6005bdc000551b0ea61dd86ec18b6d92),(4,0x952552252052,0xa1b00001f87e086000ae03e936c012397818295b30001b373a6c008c8e3e8460000849fe660ac4e8d13121555800047d702),(4,0x882582282082,0x60250ec00627718a81c800d923bc1a6c08d3217326e865d3cf93b526c430001ca3eac60db65608f5e94d948777ea00e),(4,0x905505205005,0x4c0075c78a180d4131973ef6159b6005e4f7f8d8029d78000e15c20c7988fdb8000207fed2aaf378a86013eef0000bcdd8e199ac0142747a),(4,0x925525225025,0x1814a7b749b02a22ba0d50d6ef5d1d4a5f36acc300696efd59bd4436a73b97de604c4e80000294fd6),(4,0x955555255055,0x5004bc4e00021a719180b6a580004d4d3111ff3000493ea33fd1b04d20dabb00188300014ebc19b601569b856d80023bfda),(4,0x885585285085,0xa8be40000aeff5f82f96ee80c93830c000aa2ff246c0cca2cc018b0321b07c64ee01151e8236c0017cf82),(4,0x707507207007,0x1b0759ab435b70984877393682bcbc8d8e4342c806b4ea0f25b008566604e401f87b646018858001ed72a),(4,0x727527227027,0x2107e60ee0002ec3d65800b9c5bd5c61b74b4da318000066d7eb29438004bdec54c7cbd6c36d0d80685da1a),(4,0x757557257057,0x60887d800288f70c1031aaf7cc92013c2cf68b6c0d106f229b6e88d8145befc99b00169dfd9b600235c782),(4,0x777577277077,0x2340cebcfc8c047e49f06622b0eb51a98cf3a98014b47c85c3e0234fa192236d89b16b629e78a)]),(2113664,[(4,0x900400200000,0x9f77a1b6e96d807457609317a5c80001393fd881800000f87cd88000833c4d8003b81f061d9f9400025c2f2362625eed6),(4,0x920420220020,0xda4247582f0007aabfc510d800c5ffc6db0e7fbc00015175077311a967b000027bf91b010c03d169b000ba25e0b607b230008b7d1bbe),(4,0x940440240040,0x98101ea33d21fd006b987fcd30049dc66c33c59cd50665ec011d3eff96201bdcf11b6edd801ec77e2),(4,0x880480280080,0x1b6dc46c30be8ef8dcc164746f96c3a1270003edd018eefccc449c012dec000542ef7ea362c292f0000727ccd81561b0005f7b8200a),(4,0x902402202002,0x10002e837e1b6dfa4027dcf498ba25800ccaf7a23012434fcd72577ee6c91b6e8400a58f00003c1f9a),(4,0x922422222022,0x100002557c35900e003183a911800410f3650789b400146e87b00fefb047b9f80002def1a981087e000681ff1236dd2),(4,0x942442242042,0x401122f8fd57268db249802e61f9460c61dbc5e7520db0001bd4f7301428f60e20054f33d81000145d8fca),(4,0x882482282082,0x1b6d9985d6e967e59b41f9f0015b5d421aa9dceea48c00224f643e887800c93e7e53663d2779828df0035e6c22),(4,0x904404204004,0x262ff9a3e55000284cc1936c12ff5c000207e40120c1bb430002ca71246d80001f47c8a1b7688cc33360ba30f0000356d8e6),(4,0x924424224024,0xc073873a2034f7001e2fa96d8006afbd8990510a1b33600851ee1fcdb01116377a886db16),(4,0x944444244044,0x508e96e000c3ef21400841edd2281b336c030fdc29436d91418002760f960a0798004eac7d4982),(4,0x884484284084,0x37123e2bada6d9b086dd3623a7edb172600b72f78506d8000653e491800b9cbeac665ec00c61f7ea),(4,0x707407207007,0x8d8248b90d94c1a46b4136db66c748e02163a04db68d30047fd849f68020689f82),(4,0x727427227027,0x4600776f7a2384d80159f000185fb7305c7fdb36256b21ba0c42f002a17df2207af9b0c0004bd9f44807de619812),(4,0x747447247047,0x9b00032efe98134e52f06506d52df660fddb172080b8984360b6c00601bc5f26db1b3fc5bf1a),(4,0x777477277077,0x800b1bb0cf6c38256000a2f914e023487721b7a9b68187da0000963cd1401cef792f726000a91dfa6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(2163840,[(4,0x280080920900,0x1b74cc20f3ad30b83be514bf360000aa0f764105ae8d4c301254780003cee14db60021317d1610aff6d82),(4,0x922902980880,0x1400e33c7fd8401092f7caa01b8a6000ecfe404db000c253ea8e17a00217fb73600e31bf64d3003cb3f532316),(4,0x982882282082,0x6db00078d57826db6c50864460f8c2e0003853e408cd8046c7c000539fe6b0cd4d1a26006fde0000fd6c2a6daa),(4,0x907707207007,0x315d4f000f07a36e99311279ea4db3302210e004513980a4027bf000a97b0ab011d47328103fb0000a5fc5b01362577ba),(4,0x927727227027,0x1342b6dbaa1b13700b5d2f42b30db0011d037fa86d800f6d53fd304649667d182),(4,0x977777277077,0x182b2f62b041ee809810847dea60094fc2a6c04e1ff2a41b0007d7bcd36dbd280000f95f82),(4,0x887787287087,0xdffc014973da9c141257a1ead6ba1cdb636c04e4403ed3053dbdb1444081fd68d54db6c49860841c7000069fe46)]),(2262144,[(4,0x900500200000,0x6dba204de5e86a031c7c00005dcf01000c49ef84668f43003dd7fa206fe7d8005ed77fa28af6dda8d1dde40ba3a),(4,0x920520220020,0x589f1273a86d2ee46c000293cc0936022f573a868c5f7a81a2830000fd7fb981aabc0002c73c18c1b6dcd8034d83e6e),(4,0x950550250050,0x1b001fb3de981fe360033ce7e9a2342c51cc0a002163281b26d891a179f800524cc09368c4c418f41274dd1a2),(4,0x880580280080,0x1b0195be000148de26c025efbfcc401459800438e81181551ae000051bd898377a6000d7fec20dc0e00a46cc1db10c02ec7e00017bfd462192),(4,0x902502202002,0x1b39b8b000de78000103f79b6069eceef64a0e158a6968a6c02892f729400238b484818d0e0027df31620057efc830018138001156c22),(4,0x922522222022,0x18300c9311e660ff8721aad061f6a4e784c001db7d934c0298780060bdfc5601247fbd6a1b6c821b19046afd836),(4,0x952552252052,0x81b74b465cc7f000051bcd936c3aac9e000190ee74d8607184f00005fba53edb7c617d238002affa05e4f0d97f8798000e7eec72),(4,0x882582282082,0xcbebb002ede9cd0c0b54b8000917a50a06d88061f6001279cc9ac05007a0cc045a7b072c1b62b60031b7b2),(4,0x905505205005,0x68c23201c00061dfa052f720dda45fd1b0001742f91824b5d498602fdefc3247000b86078a403e9fc0002d9e8236000909ff46),(4,0x925525225025,0xcd343801145d0f9cc15d2e6c9b6e56c86d8732c5ec43981befedbba8361b544de048d800f80f771966b0023c5982a),(4,0x955555255055,0x1b0042c7b011800bf5fea843d183001b5effbcdb38de4b6216c062fcdeb3505c9acec36d1fba580021b0f5a),(4,0x885585285085,0x6c004e3ff46d8004ea1ea98709e43031443780bc997bc50a93c0084f1e4b6d942f5b814d042619ff3360b821edc2),(4,0x707507207007,0x23436dbb13b30109ea0d920c0d8d43521044508d2990df240027f7f2ca05bffe68dc2),(4,0x727527227027,0x6c4fbabeb1005095ef264a5f6e16b60fe4ba3b371fac7bd0228000c047f512c0b94336c300802b1dfbd83e),(4,0x757557257057,0x2217d5aa5d30c9829b00000ce7f85303009a1ffc1b0078bf6d540299fb7c6d824a27688fa4db532006732702),(4,0x777577277077,0xc654b8029fad00db14c2008f498abb4bd82614279f9b6dab1300caf4e536c36a5bf02)]),(2106496,[(4,0x280080920900,0xd77b00529d189b09055fb4460d800172e00005b3ee4004f621e8c460006e9fc7602477b709a773004e44fa88161d7a336),(4,0x922902980880,0x9a3a001467ffcd99fc34700014eb9d360101e4febb6dbb66d8000f143d0c0c9df00000a2bcd8d0014e7e61cb6c00af37ea),(4,0x982882282082,0x36d918021a7bc4d8026bbd80002c1fd9cdb547001517ee08e3ea0c52830536160013153c81021b56),(4,0x907707207007,0x23049390c4db348c0774bcc40350c8668a06010a74220009c5fe28800579c000679b0c6d81e290ec6),(4,0x927727227027,0x46dd13000a99e0fcc2def1f70d86db04c1242b60971b9d4700049e5a2b231b141e336db66),(4,0x977777277077,0x40793fd0d44601c6a3000041fed4d8076bfdb41193984c9a193000e612d42821b000369cf947d1cc1803148a3d461aa),(4,0x887787287087,0x185e36180c96dda4d56c1744e0013f3a0a60133f800a39ee102e2de0003242fa4d801e2fb958a55ba3a)]),(2245760,[(4,0x900400200000,0x9b4519d0f98016a8e608d401b1bc0016df4e710dda30a3a8000316fb6c2173ce1c8c0009ffc4db002bbd7fa),(4,0x920420220020,0x332ca00025a79f20da7c0111736d11898213857305184ed1cde26c00e21a73c555f003e7e94db600fa48bdddb0364f800427732),(4,0x940440240040,0x1737db0008878f9a9922cbde4000018f7ab400171bdfb89003edfe8e300311860004459b0a9817ffeed6dda),(4,0x880480280080,0x1011df001b17411b626e55e1a126db6d120980bb00006363d1260000a13ea306c005c9ed824c113bde8586dba),(4,0x902402202002,0x11c1194e6098074db30e369a5a5b5d8c6866b1c00260e3360cd63c89007d3cccda96),(4,0x922422222022,0x185f304360adf9c0000342fc52c199b3cd2db048617e904236f087cc31bc5c9c146e4304e347000081f3096),(4,0x942442242042,0x360000b27f0a100a2dc28ab3c01fac872b40037f7b66986d492b60005fbde6cdd09e000234f729b64b6c02773edb2),(4,0x882482282082,0x24c753ed41c0a0005d5cfd330226f0a612a4ce729a8339be8f0002418e136db1460023cb3be814268dd2),(4,0x904404204004,0x2830007adf56e412c9db000783f810829806f1c00005dbe07205d3546a0dd400207f000060eff845de80bc051ca9b0009507ff7601597b86),(4,0x924424224024,0x50c3962bb1a6db54c1676e000b29940ab6c0004eeff3260014fcff2d800258f679b07496d10d808bb9b2),(4,0x944444244044,0x4e08df5b78d382c05503d4dc21980b65800517800022ecc192384db6411642ba48400266f0000a23e9988beb0031b39f11b201cd2ebd846),(4,0x884484284084,0xc18000ea3c84305dbde47e3c4c124d0c00058afa96d80082e782a18011247ffd41b607adee71340aaefedc843000a5fdba),(4,0x707407207007,0x6c007497c184fd990e930142fec8c048b985a6da0c016e0029fe1c8a00ddfe542001db7bf480051d7ba),(4,0x727427227027,0x360f8384df34db649c1801c4cf23800e0d600040ad884d02decbca6048dfb34a05d51d0000191f9318004c817ca),(4,0x747447247047,0x360242fcf1080182765e2f93729804afce74d80013f7b27006a7e366c1a52dbd81c81e691800649a32),(4,0x777477277077,0x60533e8608c5fa0024b81fe9a06d80110a6f6075790000419e2e100877bdb66b6e172478ec7b36d824ac1c02b4bd0da2)]),(2172544,[(4,0x900300200000,0x20489b21896a321ae74836e4c6a93a36ee5830763973c5a0694c9d8003bd1d80b360004c1e04a93e001ae04fca),(4,0x920320220020,0x140062d3c000252f600db78d03afb892f73801b407eab6c8c436000611d44d935834d3f9e614b0b6d6001aee84e),(4,0x930330230030,0x6c0003eefa3a41b26da92c232f1a86d314a082ad698cc10c9a3162949e86edb6dea),(4,0x880380280080,0xb6d1192fe0000d81c80e3fd00660ae000187db109b504c4a39a360070afbc7360e4ab600cba63081939b682c0e001ac47b2),(4,0x902302202002,0xdb6d56194f3629b1895f800756fd050b679b37e6110fb6c200983c00350f063588c00e15d000003f1f4c10fdc0000618fa6),(4,0x922322222022,0x3097b5072b50df2646d190011e67b7736c00099bec6d8564dded5740c021a8bbe88dfb821e4de7d2),(4,0x932332232032,0xc2911c000204bc09b769b006c1bf8601c97c00134fa3266186320001faa3d1a36c0003c89f2d3000d283f6db003fbf42),(4,0x882382282082,0xd804512bcd460493700066c72aa199f49c00a7cae3236001287d5991bd5b6f98ccba1b188002f13603d79cd5e),(4,0x903303203003,0x1af3402e37efb2202cdb4d7c5005bf27cfa2db8221d8e849b7033747000396f888800e15c206ea03d91800155f090ff43b6),(4,0x923323223023,0x632b3d0d90021978000dd3ef4803480d30d8027263e9b6c0075efa1b0582e0a7b230020e7800583f20462af177a),(4,0x933333233033,0x21b000386ffbbe43709b00096bec4d15b88f00077eba5e62f4eff66a6de2644263e0147c9bf46),(4,0x883383283083,0x61b668a06898c40e00a416c3a64f694e1ba00054bfd0201012d8000617c69b6001dd7fb27027a2a),(4,0x707307207007,0x18d868ea1e11789e009f07426db8316cec00d8bd08bdce430eebb00119bd6991b56800550f9a),(4,0x727327227027,0x1b0176fc000214be520c133f6001231b1c904064ee1293801cbf75a24005b04a3f55b61cbe8e00031d78136d8002c67e16c9847f80047796c02),(4,0x737337237037,0xc4307c008c2e61a4037dd856245750001449ef88436d9316c0600267d8623408458d5d0536c920db0097d2e7a2),(4,0x777377277077,0x400013efdda4132d97b343abb619a75d1803d1ec4398601b42bcc16b70261b0001bf7fad807c0a4f86)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(2270848,[(4,0x500300200000,0x144a6a7b851ab8600bce7605086c0003659ec9b729436028529a5181fef6dbb36dd12006b2bd7c2),(4,0x520320220020,0x6d13b6d8002f5bf266403d007a2b30746bce9640dc9b006bee00021cfdd34631c8017e75bf56),(4,0x530330230030,0x223626c00607f0880960e0001bb8feb886acdc2081c77497c9d0e15806c0b0025a384db00117783e),(4,0x550350250050,0x136c4d3b2b904004aa9dea9181527dbb36dd210c07456edc495d1e0014ab3f4421800dd5e26ca2ba0aad56b9c8e),(4,0x502302202002,0xa18cb1be62236e5300e179871b192cc007f721d238339da833a2920004a91bc8db00329f68e),(4,0x522322222022,0x6c009095f8363b15f3065048cfc016adefd580a22fee9875cd1d9b020052fc99b058d3cc6db26),(4,0x532332232032,0x36d83e65ae01d5189e29c1b0a0c45b30b6c111762980a0dc00259b4036a0b9fa07026c000343f98c00072cf96),(4,0x552352252052,0x236d82af8f7853026b3cc167760e0007ce789b6d54c08caba79b6088f8e8c00267eff307fbdba6),(4,0x503303203003,0x8d3d8910b63b80875c7000509e28807627b70a06ed6c0054aff9e4ce23b93c06e53b95b02f66fb66),(4,0x523323223023,0x483602c277789b010535f926da26d33d149802a13e2ca1d086d810a4bd11305dd3e00119c1fc68c2008412722),(4,0x533333233033,0x6d8aae59001f8a9e8fc9362e6ced81360125a1e29009c9cc01a69fa1ba401434bb046d92),(4,0x553353253053,0x36d800e098000a7fe43615d400002aef34800655ea46d8268bc8e86c13d8f6000c64fe8c80e612f6ee68fe017c35060e),(4,0x505305205005,0x55dc22b79fe791ff8906c6c0153f30466db431421cc00192d3e8e47ce70206dea500ea113ee921b0016218f66),(4,0x525325225025,0x1b14fd79c410c1d8c81fe6f30204e300016c4e976c0013f19fc87a7e6ec3fa68c000152bf29b405b2929ca30000064cf82),(4,0x535335235035,0x8b124c0037368a6d8003bb7ec918e334dc08269f0044fe84da10125e128600127df28eb7cc0004333e4b02e7070001af3c80a),(4,0x555355255055,0x36de1b6034af3464db0003e93e48c013afb979bda860360003b6e0581c99cdd9b0022c87934001a03d92)]),(2115200,[(4,0x400300200000,0x1c1b0516cdda6d80278e00047fa026c00010b79a11d67900000e6bfecd80b3af00024f7fef4180312bbe69c2d6f3b70320f70209f02),(4,0x420320220020,0x86c000a3efd44344043002e64ec0ad06d53623bc370000915e74316e8da382eb1983280b57800a9390c0a0e80b7120e36),(4,0x430330230030,0x9b0026d8af6260688fb0730e19fc005b3d7c121b766dba4a060155342663025b000509f56),(4,0x440340240040,0xde030dc3ca6c0080dbdb0440015f1f7a0825cce80004437c1c40652dc003b89c8504d9fc61cb902236700023fe46),(4,0x402302202002,0x506073ae7c1883db0000d4ff6cdb6f828860129f46c941b7333b3bd08e43607080ee944ebec271a3a3f5b000157792),(4,0x422322222022,0x460d6dbf66db280061ac3c5230294c86ab223360010bef510c0459d87ca),(4,0x432332232032,0x10434ff0980e8b000c47404a1800d0fe44d80490af15305af1fa345940000c347eacd8e6de4d18ac0cef30004da772),(4,0x442342242042,0x980117bfb6d89a23ee148c0122d13f4b65c09d29886db900cb2f03f1a00020abff31ddba13a),(4,0x403303203003,0x725d65a300c1b94da7f14c001a7fadb6d136db28567097118772c9fef136d7c21b800062fd86d0088c6742),(4,0x423323223023,0x23005623ecd0c006fe9e69b6db3600772afbe428f78563981f918601423de69605b8160031eba34982daa2772),(4,0x433333233033,0x4026b6001387bb36c00643bf911b7421b000a9c7f769200723231f436c15823c3f0cd8cef193456c2496d00001547da),(4,0x443343243043,0x36dbba025c2c00419e544306a8a78000950fec469a8000d0bd8a7adc89c001dd7a4b6e0044b57b10f98326f80073cf470860361f02),(4,0x404304204004,0x1b09d5dd1f9243fa1b3530028dcf608001fb7dbcc661767000e1dcedb0e516f029b600001fdf514939800102a7e2),(4,0x424324224024,0x130076deda2c0545fb7a937aedca1800618f666c00122f8b4c01cace0000b67904480005827a3e),(4,0x434334234034,0x1423500b616d419260a85ec10301e004c7d297aee80a06f9bfd30c83f86fdaf205fc3e2140d82),(4,0x444344244044,0xd8004113c9e6dea6d80d99de00004eba81be506f58eefcd8000cf3db9b30d59f0001557ede6db000019ffe8d8b200004c2f96)]),(2213504,[(4,0x400300200000,0x1206d839800283fafd536e936d9a6cb7af1e6e4db697fcd3fa43c60c2638e000e35a38a0d82),(4,0x420320220020,0x63ae8008319df0d3003f1a12714f85da43698a65faa72a780846bf33f3674d0b001401c2054d800196f9a),(4,0x430330230030,0x1b093a9380003246c51002baf3ef53407e6007bd3c6616e1a40dd39362e567f8000d547b3e6db62d3c6),(4,0x440340240040,0x9b6ecdb6c88c00af363f2e9807ab16fa4db0ea1ed8764002177dbbf9b05b8afb2140001b7fb56),(4,0x402302202002,0xd488000cf300004cdeac80c70e86b71c62de0054275c29b50f0506006847b60cdb6d8a0d800402f62e),(4,0x422322222022,0x30721abdb84d8000d73cd900b5064bf0a9da03db6d9a401ce344309e7f000a4fbdca0464db61affe06c3a),(4,0x432332232032,0x387601aab0002cb72327be7300000d713edf102246f000364798c0b1b9a6260b993b0472020ac0c001289f85270db6007ea67e4e),(4,0x442342242042,0x809ff400358097f16938103da37536000cb5ecca1c2600254f001dbccfb102e13002e2702236ec6800fd0607f4e),(4,0x403303203003,0x168f4606c0405b00023770a608b91800167f10c938806cc7fd49032f55f60a1b6e19b60f3d7e20860002bb78a),(4,0x423323223023,0x203ac7000b1f9e1b60000bfff878f934000222fb24fb2006aef4c4c63d7a0c51583db629b0afcde6830d0d47702),(4,0x433333233033,0x618065f38000653ce6e804528b0819b30db6c000191fb2d806cc07fecdb008ca9cc2d600b334e3e69b0a817f800049c71930000c28f9a),(4,0x443343243043,0xcc173042f69b676c8164387302e37b6c60438f6003a077e130c00efc3c5b6851e014b7bb18884190011ccff29c7a9e7800e9a5e66),(4,0x404304204004,0x30a6bb983360059d60001907aa30601290b7c461d33603543e709802e86fd99b6c00015c1f6cdb46),(4,0x424324224024,0x23055ff20f4c2a75d000008f9e0e6175610327f106e4334479e8b8d8446b1ef9223013ab1c0000abbb1698a),(4,0x434334234034,0x26000df7ff5e7af7c1cb8c6fe2a1a014584e9ed4a70064f7dab3600fd798d0300125fe498577ec00040e7fb36002def0000443f2e),(4,0x444344244044,0x364b4d3c000fb3cc29b6000479fda2802bb3813c4251ec1f26c010b600081fa184002d6bc593001b6799b0010b7ba)]),(2261000,[(4,0x900500100000,0x1363dea7bc08230003c6fa4c493a7db4273275bce1f330c1b7e6c0155913e99b0c1d0c002345d3dc247702),(4,0x910510110010,0x755cdbf0801ab7385a6060ccae00122f49b6b416c726c23de3c000474d14081809c8c00179f2acde61800a7fcf4db6df2),(4,0x950550150050,0x1000368ffab20000324f65a02d9f00655cc101e2e8ed30a17db6d0c1d95edb32ec746a46c003e18ff2),(4,0x880580180080,0x6d954b21d3cd9ad89a8334db0002a8f21ce3980d092fcc11273b0142ec3e204aafd8c507393800923dc20251cc007897326),(4,0x901501101001,0x1b00133dfd32023da98406e200173278040008bcdf8b9829e3e00ad545f430dda6c002943c9436dea),(4,0x911511111011,0x50db6a64043cf7f13983e4e0000324f64c50bef0003fe750c4219044382fe8a1547437686fff6c043421fccf21ba),(4,0x951551151051,0x46002dbfc0297f6057b3ce5660f4fc0005bdfd3b40982f322f6e6e03062dcc29e60340e86c8da2),(4,0x881581181081,0x4c00b3fa2c300085fee91400f70f8001a11985a880b5cc0d36c01865f7e980d87c6cdb6cd0af370004122f06),(4,0x905505105005,0x4ac43636962e55013dcf6a602351a5a46ee025115fb93600d3bdb166c09687000216e94b00018e5e0e),(4,0x915515115015,0x1360180234f0161c87d1020058013cf12611b43c001e9a7233075bd099806273854d24cac001d3f0a800a97f8a),(4,0x955555155055,0x41532cc1bb36c083bf3311b67b128ee2c80156e46989932a7001b3680a8025f1e34c092d780005eef4320000234f56),(4,0x885585185085,0x3600737b04a0001d79f84655cc00345fed2100957abb14174fba566d61fec910106a57d82c611fd31e),(4,0x707507107007,0x14300122e90ca0c0149c3d9ccfbb7b126da26cf07bf00055c79d6114b9e285900e6450dca),(4,0x717517117017,0x503e5868cc98004cde48805927c001207e930e9303d8a6c84aad4180068abc19040c798b6c24e4b0002e6f52),(4,0x757557157057,0xdb7e245e00b00763de5000071cff9441b296f13234e85d6e35b41459800b6cf63536002222f7140015873dc2),(4,0x777577177077,0x2006fb5f05836c540a69790334366dced31f9b600fec63dc46002fabd930095361b1b086d7a12)]),(2134024,[(4,0x180080910900,0x4c03e9fe7ca06bee00326e60e4da4c99c008934e226c5139dcdc8842e6c536de217d9f0017bf782),(4,0x911901980880,0x1a1033d98000a07e98b03e87dcd430001ec5ec960c010adfd66db05b6c00179faa6c0079ff26d801f4f00026a702),(4,0x981881181081,0xa18000853fe470f0526660002abe148ac180388b88c2956e00069dcc5360278fb0008c57f8886002e07eacdb67e22237c0b042fe68e),(4,0x907707107007,0x86c1e1abb04605d1d336c0017eef15360cc509cc168840643253c8e43c36a00093257f2e46018df80018ef414768bcdba),(4,0x917717117017,0xd8010ffb3301287480539919b801a706e044001cd3f876d800cb58000527fa6d126c26a04e886421017865032),(4,0x977777177077,0x305a3f0001fdfe36c000a39f6e81f0e009039a2436dba6d30420f60920f4e00f68aeb6),(4,0x887787187087,0xc19ad8d7b3743369b0057d33eea001cdf1a2975c0001733d0db0a697000b67e54c13b5e8c9601750712)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(2146312,[(4,0x900400100000,0x1b6c003b2dece7d2e00c47ad36d8006408f420074002573db95321266ea0c527cdb54d00000fc7d88da2),(4,0x910410110010,0x1036d904c2e64c9b609b7a86080ad39bc4429fa053506376e0bd18c6077a18a),(4,0x940440140040,0x8cbe010a35060840db78f8906c03b6fa1e6d8b1036f4000022f79a408c6d1b74c052278001297c05002f8600109f41a),(4,0x880480180080,0x6c002b9bd4db6006d7fe688c0487ea0ca1b00018bf9a602bafdb84809452fb66c430fcd8a2eda772),(4,0x901401101001,0x1b6edb6044c98f93300541380023afa0c07e3c000b547d586bbec0c67c600008ddc246dbc7987d0c0111680000a13f9218002e8f06),(4,0x911411111011,0x42e4760042dda3adb648757a00001c62f768c1f7bcdcbf8bceb46630015f9c000c0f8523af6180eb2768eb6cc4fae0001f4fe2),(4,0x941441141041,0x53878005e45fe2a83460980acbfc0000445fc6c0005abea9b1daab2e102b20357bb0cd36c051041b0ea1b6db2),(4,0x881481181081,0x33c64304836006bbdeef36098980201745a6a0c5c9d73a853e6a087387d4115d1a36adb07740e936db26),(4,0x904404104004,0x306e6e7893cdd1aa4d89b012ece507281a40e14d8959d7841c9400560f8001aaba18a06004cdcfb2),(4,0x914414114014,0x102f4bc83646d8274a580007d3da9b60f8dd29a36000c6bfd138808a5a1081716e629b6c0000923ea6e80a1f71a5a),(4,0x944444144044,0x46009e3a7a4bdc0089ce74807e1cc0827cd98060d68e669b000b215ec1d170e180070990db33506c66fb08313000540f86),(4,0x884484184084,0x6c017f51fb9c1dd16e60a8f3ba02006d1edd2240e754600502dd854d00033fe036c0077a7e486b9b000b069eab033dfb0001307ece),(4,0x707407107007,0x30887c11e744fd1011c3de26c003995e8906d124008e577e2ac03c0f45715c8e00f80ca062f4417a40747a),(4,0x717417117017,0x1873873b60d2a7d29a04b791c692a264001dac2f34d9f9ccf90d8da031f2e344536c0001997d0c42702),(4,0x747447147047,0x1b05b2ce336001b31e6918000683e8db0205b5c894181ba7db736f9301e2860004c3684a180b9bed82),(4,0x777477177077,0xdb65907834ec000de2e064603dad832836f5cd7886c00c635ea9003b6d2f44cb761a2)]),(2244616,[(4,0x900400100000,0x15766010a3a873605349d419e90131990cda089cf6a98509edbb300bb97ca918106f8037b53db902cd3de2),(4,0x910410110010,0xdb6cb6c0001f6ffa3f5c0187fb9200216f66c6806146041bec00031dfaa200cd63c663358e1062),(4,0x940440140040,0x313743002e02eb6da82ddf8166ff580143fb0034c5c436000436bf9124720007f57fea6da2629fa3bd365658d6000117722),(4,0x880480180080,0x281b650a55972b6db7c9a34dbedde436c53069fc8742180603c00103f62d801ecbeccdb006cef432),(4,0x901401101001,0x88013a1bf928c04147fedda410a40204ea10a1817118000b93cc9940001e90f6a60527840f120205610208204a6a83ec52),(4,0x911411111011,0x2168853ed48c004277f34d8005fdfe36c00343f8a48015046c091b76c3818004bb5ed8db0c72529a72),(4,0x941441141041,0x1a800014bdea2360ad887c47ef4126c00c0ac793a6df1b20fe0fc4a603d19ec94300315f62e),(4,0x881481181081,0xd80d5a1fc0d863e24ec4c03c5700035dec08db024cdb0a900fefc000665e40f07c0004e4f82202cade0013a2f1331c78cf306),(4,0x904404104004,0x6c0103dede3081b34db6d0c23df9a310c30b5cfb184db6dd33731e31bfd75982bd8bda2),(4,0x914414114014,0x8d82c506f7bd9221b6d16db8540623e8df88c00034b79221803915cf76db6dd2),(4,0x944444144044,0xd803f1ed9db2968bd354438be1800bfab81432120cc3914dac01cbd9cd09277000fa8bdbb186d82d93c9060009d564356),(4,0x884484184084,0x34773d0000833ea5e0ed0000680f829053debd463e77e00c3677c9cd1018c6000c0bd0e08db44d92d1c7d0990ffc3345adb10e),(4,0x707407107007,0x180c0ec0012f6a1a604f1e64f9b6da4bef0ba386816024fb219be607c3f4b60cb7d929a092ade748c1da71f52),(4,0x717417117017,0x5bfe6048bdf21d39b01df9a51b6033b45dad30573c00a9fb1a88008797b6097ee43001112fc26009b0fc2),(4,0x747447147047,0x20000fd7ba601cd607d5101e7ce002a1ae236d83a41b0196a73075400051d3f09ac1f3cd42),(4,0x777477177077,0xd8398cedf75b64c47fe0847780014be618401471d4cc18132314c0971c81180fc3631e)]),(2130440,[(4,0x180080910900,0xd807d120fa7d91bb236fc809d8ee44d804c1edbf5b6da33002bd5fb63601f907be6),(4,0x911901980880,0xc41a36021b66f1836c534074300003be7a3c906fd243bb523046e37a81b6db76),(4,0x981881181081,0x6cf1f6ec38873cc0000db9fc4db030f0fd860f8037a3c4935bacdb6c19bc19a3ac0002e4ea08918218afe16),(4,0x907707107007,0x3047fedb7661c4f80172732040ecc110cfdc32320e41d65d46e01f03de4169b14f897419b60288f0025001e6e),(4,0x917717117017,0x48bcbfdb0e276de017db3db4421b7221b66c227e74a6c18992f36666035419c87a),(4,0x977777177077,0xbbbd80000ff799828af60901cafd00000de2f3583014e0b674013e6d8a4b978000524f0202fdf002ca5f608ca97455919a),(4,0x887787187087,0xc8c4c808261174a248300f4fc0005e97ca6da260dfba80aa1cc32b873a11b00062fee930747e87890dba)]),(2101768,[(4,0x180080910900,0xd80c8f9b821b6c25a22d05cd97ff93e834c001884f944f5e0005b2f7540088bd80001db7f302000072dfc9b202),(4,0x911901980880,0x1b0a9ce49ca50180a642292ebc0098f868692072cc12b69ec9a00b0300551a404b2111fb0400c779802),(4,0x981881181081,0x320481b3981d2db649b64a093e0003e57dc1e2f8000a63e49b0005cffe230e022ac20b710d818060d9a5a),(4,0x907707107007,0x2831b553e000342e409a1fd1b279a021605d0a1007aee0017978d1d1f40010833f76c187a51e8d012035cc0154643136003c37c2),(4,0x917717117017,0xa0011a7b1eb0a0df788aa768ddadb74c415b29a32500860fd824c5820c00aa0f4f6c8837f02),(4,0x977777177077,0x9040ab55f2201aeef6e98b6a247b158497e00641c4c5000fc4c7f986d97b648dad7c0c0f098151780077980001fae96),(4,0x887787187087,0x286000d43c0e8553d4600024174a6c041beef27f4e1941b6ca50371d878db0001637da33208e4130002ead1c93a)]),(2114056,[(4,0x900400100000,0x4606cffd98611b66c401fb5c8ec1ba7002b068e54d8023eb7bb6dad5b943083d35011acd98404de0387d3840ae),(4,0x910410110010,0xd800daafd34e9206d31800f65ca053600805cc12981c4b80065de636c02ca061e6cdb000193df911bd6),(4,0x940440140040,0x508d8c57a7f08c18000623eec800c8a60001027b1200058ac0001027a33601abdf0000aabdc803103ed1d36003a13e4a600038bfc2),(4,0x880480180080,0xc094f80092795201c7fb7d8a900b81e007eeea0e469d90c0fcd79c69b02433dfba446033773a73cdb0022a17a9b6daa),(4,0x901401101001,0x9c38802872b958c3330556fd80a50db66506c4046bc639017d436db610c12),(4,0x911411111011,0x18bf40007b5ee98145643a2b9f7a25e60b22e14c64600ef38936003ef7d9a4002693f463255c01b6ba83236db2),(4,0x941441141041,0x36c00060df0480642d8f669839487b686db649839e700128e43b4c000224f7661562300074bd14218004f0f92),(4,0x881481181081,0x2191b00807a74726c1173d27a3db002f75f49b6c25d90f22c11c1743f4c97f4c00db33996c00cc3bd9a),(4,0x904404104004,0x26d137c98159f906230aa127503736d429742901e4012470012f72a581bf040040d3da2),(4,0x914414114014,0x26c02113f8197429800443cca6db125f532d0536dba60016cfb466da26462464c98ba02),(4,0x944444144044,0x36c0578e4210dc47c0743928e60d82d8088fcdeee6d806b4f6cc5d060084f414c0281f8001b41d00896321ea),(4,0x884484184084,0x8c050039e6941f3399aaafcde846081b60cc170cd30dc0a2ec7819b6c000fd7fa6621b3cf422),(4,0x707407107007,0xdb6db0368b0d3999b000bb9e49b0c5a360003bbe9c996ee3b166dea46829521d38d6e6cf62cff7a),(4,0x717417117017,0xb06c567edba33370987a6e6cda8dcf000058fe294f2747c237c981b91b1f23e81803ea39c2),(4,0x747447147047,0x6dbc76c6129006806bf0608f838005997859b6f4d8fa9ff426db6d16c03b6e866),(4,0x777477177077,0x181e0113f58400065bfa8401411f80001f3f932041f7999b41002c93ed51181b15bb1661709e0051f8f76)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(2262536,[(4,0x500300100000,0x402defb89a6e0184b8d3023ff7eecb38172e30129b6060b2dd0d1886dbf36c0dd07479a),(4,0x510310110010,0x102282d419a6db6774018b89360a3030d4c0157f80010f3984b23628206c1e4463c46c0b54c002fd75a),(4,0x530330130030,0x260012f2feb6303e3a10c0cd80008acf04db60e0b1a700270bec5002cab94806d775006),(4,0x550350150050,0x9a51b7c2066d800cdd7c99b685000896d21260024c7fb3cc43e45068049b119404d20da2),(4,0x501301101001,0x140052cc1ee6dea545c074f90dd960693606cc00df7a7cecd8e307c000fc75180fc6c12),(4,0x511311111011,0x608dd800d730000bcf85b6565cc7a536d800074dfb72060783a6a10886aae57f42dba421b726099f180053b9a2a),(4,0x531331131031,0x6bef83a51c7fa5b604fda3550a8d7ed0db6e136e9b6c136c3898a3d091fa),(4,0x551351151051,0x608c47b0c68bebf97772081871a0b0003f239d68001c06de6c8004cdee083ef3cfb14c344f326c01af3cf8a),(4,0x503303103003,0x6d8000679e061801bd7facc04cf75026832067c8da41ddba802515cc96ba80f223186c2043600011b5fb6),(4,0x513313113013,0x360f2048e66d40017f6f764c632339e886db00919bdaa4022c873935af40280926fb6e6c01a3ef782),(4,0x533333133033,0x46d8e8475dc9400782e0028870a69b3603407b64db2b50a7408673490f81cd82399f00017d350e6db6de2),(4,0x553353153053,0x680d8248fb53600b915eec080db6f523666db26641f33de000b99e54daa),(4,0x505305105005,0xc7169ef94de210db348c0001357a26cc49b6c022738000c9dd69b600019d7dca003cc752),(4,0x515315115015,0x46db662c73db9621b70860014b9792602a73ee1867dd89630c12a2db7c1b6d9a),(4,0x535335135035,0x1a86e430183848e145d8f2043003434fa66c0311ee3611dd8b90f661800fb3f26c00cacfda),(4,0x555355155055,0x101ea870955df89a6123be8dc986ad66ce8ca93e283c210c0001e77ea5004230682cd8060da80a)]),(2135560,[(4,0x900300100000,0x36c09aadf9c6142b30db0001517d94001353e54400085079086da208007669e0000ddffd10e139c5712),(4,0x910310110010,0x81fc02d3f61136dd9019ac781983358e000452cc3d908000a85ec46d832821da3430733865a39e2),(4,0x930330130030,0x860436b00069dc061d39a3863002abafda1a8096daf507e9b0b5df0011b5e97e601760c000665d6c8016f92f221404bcbf000e02f12),(4,0x880380180080,0xa1800168fc9c8603e3bdff26da166d9ef7e05ed66da8612e00009fdf498faa746c1b6c035b83db2),(4,0x901301101001,0x180565d8b6001d0fd113068c00371be2906029616000377fb0cd30201f4336005d1c89026a68c8a0d82),(4,0x911311111011,0x1001324fa1c8968dbb23409c4b9e35843c60060da83c640033cbe430c41090edeacc0c8fc0060eefe2d80c9dd0da2),(4,0x931331131031,0x61810ceb859ecff9004482604b800061fa3a62bb00e79c0005cfb008858c03e573431719e04d8006b63fc4d8001387ba),(4,0x881381181081,0x2630bb19832de91eb9d0e199606db076db94a0c00c59e7f1418001a45f1621b68cda2),(4,0x903303103003,0xc1125f6f8c1c246c1a6d83d8800046c7c188c42e7a79eac680f00bac16fcbe882e01580023fe8636dbb19d19a),(4,0x913313113013,0x20a6bb800925da440c6e29c4c110fc051763d006dbc6a1b00089bf2b6c024be868a5be0055190d8c023bfec4a),(4,0x933333133033,0xdb25360005d27e5360b603c000843f427cca002bb2178189c5fd0db788c1b00011d3c4e66bef0a),(4,0x883383183083,0x4014eacc056323b6001657324585b80130643b5a06c00a78faa6c0243def5d0d8298039127b7520018d9bc5e),(4,0x707307107007,0x906b1ff3e636087192be920145f80141c3f53640421cf9db6cd7e33f3f4caa5ac0090d7b0f4c6bc86dde),(4,0x717317117017,0x9b6dda8097e60126ce142001fde00062fc28c0006cd983a2193218002107b030e136e95cdc01a87376),(4,0x737337137037,0x1180131dcf67230009f7eed40ab18eea223fdb9ca30dcc83d4fa57819b60009063cc288f6db6ae),(4,0x777377177077,0x43007ecd7c1c8001797d910c0010b3c56c0342f0003f47626c008287988db063407db62618eb800983a19a)]),(2274824,[(4,0x500300100000,0x191828631a980140f526d8970b60009d9c0a30844673e48db55b606a4387d126d538ab982),(4,0x510310110010,0x2601bff7d83d4aaf9bb66c000455f223d4c1182f996db66980251f000129f916db66),(4,0x530330130030,0x40011d7e02378c578c0409c838304f767240b4db056392769002c0c6807e88dcbed8bfc2cf5a),(4,0x550350150050,0x1007edbd05d180b18df748436045932fc36dde4c00084bd0db7440031860005aed20227b25627be16),(4,0x501301101001,0x2300039af9a698959ec53982757ec082181ff4af62136c70a2cf600f430a1a5c001697b06d401c72e612717a365a376),(4,0x511311111011,0x13364f2c000481b006c0067aaff4d80cb53d06401dbbceb61606a0001eef8a600b7de7ba981c577b85d069d5db1ae),(4,0x531331131031,0x1b0028c4f61000b7bf57d021639bd3009da3dc22511c030a9d87acc339b60053ffe863c9fa192),(4,0x551351151051,0x10e9200503fdb221b1544a703500103f37430618a7ba5a6d8264ae06480e961247dfdaa),(4,0x503303103003,0x50001127e0fb002edfb07188f0ac0a3a7a11180165f9f1401edded1a602372ea18f2800a51f42),(4,0x513313113013,0x1b66e9b57a010155fb00023e5fd7980010c2fe160596c00469d6cc36c0c26dba4f44cd350b6),(4,0x533333133033,0x680660f3072d83991800537e26236cb0085b90d73630548284a68186203763c8dba),(4,0x553353153053,0x300a0f6000285d4308d8000b27c1cc3018103b0a081b00012bfe56c0341d04db67500157bd81a0d82),(4,0x505305105005,0x262370fbfb0c318e92702dc5a05568cc819ab7000829a6a500033cbe86d009ad0000b0df266042fecc2536dba),(4,0x515315115015,0x9b24d400cd4ffa54c00b889c86ef60395bce9b6d88a92300221e571b74e401b09ee3f6a),(4,0x535335135035,0x36d99854441bdc25002a29e532ee608c7af9d1cc83612c95c0c10300a4f0f26c0ba5e000d21a86a),(4,0x555355155055,0x8a4e816ab7d8160c57f01fe53c0a3008ffc0093bcf148d804ffdb08cc01843eda22001ddcf4305e37bf6)]),(2147848,[(4,0x400300100000,0x1003632e84a0c001105e49819d935016db70d03485f6460a2f7a80a219130232c7c8e),(4,0x410310110010,0xd8b8e8e4364a16c86c0a3e378406c21822df5d1280678e88421b73615ef5a7202b3600024ee958aa2f3a),(4,0x430330130030,0x36c000c31f69b16f2a6281b1b36cab850800c124dfc23b4a0c9de3f9cc36001747ca),(4,0x440340140040,0x30fef3a337ec02387601d30024d4fed12e698602b302419d0e4d1b26f16a3a129886679e04bf600e4f98a),(4,0x401301101001,0x2606c004468f89400be7a1cbe0a2fc00e4fdb90074b7cccd80139de46c425ff4224c7c52fe76320c016b71a),(4,0x411311111011,0x6c009f0fd8880b9f4000175de4cd80d2be7328177aec2a44e7c010c980004c7d106c39a4bec329060038e7dd207720c70a),(4,0x431331131031,0x8020c2fb34401213fc89b0207d1c30404b46bcd876c9cd7a366984497002357b8802bc7b26),(4,0x441341141041,0x4001de6ef932317746d9b6dab862768dda6dc08441a9c7a364a8bd862cd93bd5600177c702),(4,0x403303103003,0x6c012a780002a8fb4f173000ef0f60986dc3c246092db00049390e1153f506da3edbb4436d8c2e3ec0050bec0a),(4,0x413313113013,0x36c00b63fdc800239afb613fe8c0850d7d112960045dc8832a3506f93c1051de885418a),(4,0x433333133033,0x98cd872901ccdd1dbd04fa3b4c0df1a6d103130001d16432165b4649c26c5380027d7a08d801a02bff6),(4,0x443343143043,0x6539a000d260fa3180000a2bc1b23c30113f000ee7415374009ba0721256230267e001d87f2),(4,0x404304104004,0x13036db84800294f769909db801b8ef02601286df54db643af29788cc0000cd4f2489ce02007000297d00800636c00044fdce),(4,0x414314114014,0x4e800f9d8d89300ca23d9270ffc42d01b66d99cf03936c9b0e0eb46df2201a7f4645b8ae8001193f26),(4,0x434334134034,0x2054d1a91d39070842da3a5a04db689811aafca9b00c3ee000615761c1941ee36),(4,0x444344144044,0x28360e82a3d6643356400007d3f44465fb66a5a41800d77c1f3001d5e8c1609f5e04db05761af093600019978a)]),(2246152,[(4,0x400300100000,0x10056eec6286c0cab8e782306d920dd261024811a0000687fc36001493d940456d1a1b6de2),(4,0x410310110010,0x18306906e8c00bdf7ba4c0cd63800529d26a335c019ac781100581d06f684f6838ef4c268e008d3635a024178023b3f82),(4,0x430330130030,0x22f60407ac1ec260fdb74e18b9a83a36db148c001dabccdb00c117bc9a0f18db80a6002f6cfba),(4,0x440340140040,0xc01fde700017cf306180572e41926d8013f7b623469801fdc6095b79c50bd0f520029feff983be4e0005779812),(4,0x401301101001,0x1d2b9b33604bb5f22440d6824e7a6267ef001289f996c00fefdc1b608d018000d77a590004db7b9b6db86),(4,0x411311111011,0x286db766db6c8c4750000509ec4dda2922d1b886db2b000356e25b0009505e0e),(4,0x431331131031,0x82e61c004abe606fb3d01302d0bf62a40002d2fd109ab50000e57ec96db662301db8da06420024e5ff2),(4,0x441341141041,0xd07a6db00303cf166d80374e80cc25a517fe1e6d80002d6f064ad5c0c602605d0e4db56),(4,0x403303103003,0x36d5900133f026c000cabfc20023cbbe59b80e41ae236db94d80608f6c8a0018e7c0014bafe2),(4,0x413313113013,0x266635c4c0041bc69b6d57bd8d7020ac5f8d6c01d79f686d7a50607ab6001c4ec28c18277b5cce),(4,0x433333133033,0x30c62c56001079c0b62135e8000031ef144441c2b0024bcf896c1f4a30001a0f4a618000c5cf75b61066afe4430092e7984a99a),(4,0x443343143043,0x6c00bcfdf1826ad1b571085c83689b03f9eede0cdb0625b0006f1d4400dca73cd0e8b40001319ec19ef21c2),(4,0x404304104004,0x303c97b6e404d5cd1ea02bef001fde000164e882400011bebf540545f0000b3fe0d3a49b670203ff0001206c32),(4,0x414314114014,0xc3ea9c004067804370322d7a126d5b060935467d3c821d7ed8001169e043069822ac0109643428334faf9aa),(4,0x434334134034,0xdb208211c90156db0f0ae5f216f325d6c00af380004ff980106b55fd9b20a5ec0256b0001ad3466802f2fb66cdb6c1b9adf89030d1cc5e),(4,0x444344144044,0xc4316432026304e854449cc11a408c203369dbca48b00d9373f7637fee8f661d7346d8a8dbf6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(2359368,[(4,0x180080910900,0x104045f13c86c00762df6840fedd1b009275da8a001f43f0002383e2b400366d3e8c800fc7ba4093a7df2),(4,0x911901980880,0x81ea1c302cdb43cb46b1e166db6014ecff8b60d0858003406849b00155fc3db0001bc7ea6dc2c0008aff36),(4,0x981881181081,0x23220c890fef1995fd3c861b81ae36ee26081b61852bce0103e03d8414f91fc221b0014bfb9b687ebae1002),(4,0x907707107007,0x3686e4e35a233026f366900594e70860d37bc76394163f780020a74185577a111fed8001fde51f2720dca),(4,0x917717117017,0x4f84316f54e84902d27d80018b3e4b6db563596db0dd9b001473eddb011c3c001c953fd0a2f981e26492e16),(4,0x977777177077,0x47fed80a34b79064321dcc130c090c1ce235750db62f037f000078d9859b6d8002ac17d26d8033df790ebdd000095ff36),(4,0x887787187087,0x27c6db0660eaf492600269ff493aac01fae27d81f4f40b2019c2dbc8db74e)]),(2129992,[(4,0x180080910900,0xd9b89f8013d9ec32c926a02980e979d13c125f16480a886d8001353c0db689b6066cb7a155064193f80020575a),(4,0x911901980880,0x1b6f1c86d8020d5fd1341b57040deb2102bf99982877dba736c018527e0232c03b77006),(4,0x981881181081,0x6db6f0db01ae3665062d0004894f9a60038abcd330001bbd5ed9ed8aa68ec0000b67a9c5e1d00037e5f120e790001ab7b66),(4,0x907707107007,0x500a36374382c2dd0d9b6cf46e4f9402d021769af769a7173686d800023ffc6630bf80178788db1a6bf752),(4,0x917717117017,0x4a9a51edb62736b4a4d8003c9bcdb018aea0d51d8730001e63c0434000de59fa76830178ae0004443a0c304144b2182),(4,0x977777177077,0x800655ee9941eb634fb0031ed313601e64affa6cc09b0023f7dd30db120002537da),(4,0x887787187087,0x114021607b10f871fec002135eaf310de240109eb02b88acf00b0df6adb6000203f449b726c04a9a12)]),(2101320,[(4,0x180080910900,0x6fec05d1a80183e1f30669866b1c002e97c26040ff375000407f7294003badb4028400051c7b35b410f9800442e9012),(4,0x911901980880,0x903801d1ce280001547be7020001472f81b62841990da32766c33668069d668e2010e3762),(4,0x981881181081,0x21fb608658f2b93d6a83828dbaf602e6181bc007add845bd78074ba00007ebc150d1c84700022174536d93236000531f136d9a),(4,0x907707107007,0x142049ccbb0f301c7e506aa1b6050e99401e08f0000a1df95b0d01d8e43084620360001d41c66db06),(4,0x917717117017,0x234c860b2baaf5017200986c000db7dcb06d12016eb8afc9b02a73d0a941800d5bfd391547460000e9ff56),(4,0x977777177077,0x4cdcd8c120cc00432736efcdb6c6dc26d80002d9fe36012cbf6f110218fc008ace408d804c763ede),(4,0x887787187087,0x61842587c0001bf713a816f9f8003e7d2d340f400101fdb1b00c5b76169b2290183cda6b1004f63760011eb6192)]),(2113608,[(4,0x900400100000,0x6fd8181e826905bb6d1e9ecdb1fae6e000df0761860c53a2f000203f279b0cfcbd8826c98702255c5cc6842fc00443a32),(4,0x910410110010,0x1b01ed01d288ada36d510c0109fb66610a3d08936c6f4584684b015c7fbe4db00abb21aadb00fd9d812),(4,0x940440140040,0x6c1194e57d2d803ced602730c849433d0002d97ba9b6f432a3db648c005997a5b6d402),(4,0x880480180080,0x36df87f7900010a7e9281dbeb4466012f6988665cc92003cecfa4907461800d9b476),(4,0x901401101001,0x981b64c436c0403f97f6029b02474f9d6cdb60e65afe666c01a7f00025ed81322012),(4,0x911411111011,0x17cb80266e424da1584e000a99d1a8803baafec8db186adf80004877130a0008c3bd4254d41a39b6c8db026cfd9a),(4,0x941441141041,0x6000c36be8ba61801546829b6f8611a66d2e8470685a40000853bec5ee680991875f4646018a37bf300b553dea),(4,0x881481181081,0x36d824c76b624c266980087fe80d9199fddd04c1239650226500344b8e819e17003c4b000067fcefcdba180300574a6),(4,0x904404104004,0x2600a3c7f0c8137436ce9a2a8a9d151b7380285d191890032281a01c2b37b8001096a029372720c57762),(4,0x914414114014,0x18746d888eaad019828c268e4a93ca0085a57ec356c72102ebe01127b66f086da10bb2643c4982de),(4,0x944444144044,0xc3000793f908c3bd73e86982cff6000c323dd2511f002a55ec59801f8d8330008c1d09300e09cd1583d6),(4,0x884484184084,0x360227f6a100031dfb34c391dcc4c01915d81240060dcc14980afcdd42136c004031e0a4000a1df36),(4,0x707407107007,0x80a387ee4db769002813b8130e9ae418349d336445ea94c03d1950e8dbd6),(4,0x717417117017,0xa0681c091ef004f0e9023309377304043fc81a5a5e04e7e866c0206f9f48dbdcfcd800428faa),(4,0x747447147047,0x218878dd68464478b6cf60460ea0ca0a73211eb00181db1ec436c000e21fa9b2dc75d8b300b97de2),(4,0x777477177077,0x13009a3b1a10c02a927c9303dbb94106c2e1bfb0098004d6d8c0800992708152a173c5b6b332b6c7a)]),(2097736,[(4,0x180080910900,0x1b60003899f454eb803ece8da332344de30db3000449a226db9851f2d40531adbf0065a01ec9000bcf426),(4,0x911901980880,0x11812ed700045de09b6000e3ff4436dcb10dfa8d412618b9e803059f86002),(4,0x981881181081,0x20430486c00aef9044db7c218006f1f2c9334b31780002f3f2b3485d8689b694ff3948379aa),(4,0x907707107007,0x6011b97ba486815368074daf218531e844659fd800acfe490c039930811109e101adb00ffaffca),(4,0x917717117017,0xc1886f9064216d0930553f684631f3688639e86c4c12b561012db6d8000cee7c921b7bf60004fff462),(4,0x977777177077,0x7b590db6f0c68b1a85b36da801b3b7f9d211fbd3a15f09a9b0c1320648d801b31ecdb0c03774d18be),(4,0x887787187087,0x6d804233791b6f7f98a051319b107d1d080f32818e3bd00e60fc8d20b015e86c356)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(2265672,[(4,0x900500100000,0x30397ec301111effb4660037df6d89812e73c000181fc33013360022af43cacebb83566c4c43c0029ee9446a00e11a73016),(4,0x910510110010,0x8c014eb0c0e1d69b0002a178b306da3506010e536db62b0a19a50dba8002027f2e),(4,0x950550150050,0x1841ddec1200554d834c26efd000060fbd5283e48e6c900953ec581ab7b7ce9804c1a3e36c0190627e2),(4,0x880580180080,0x6c02f9d0960b5a3a8333078bd101836020cc903136de2d81250d8844666db2),(4,0x901501101001,0x6d99156801af6ec7b9223d000e04fd9b30aea600544ba928360015a51ed5b6015f468a8c30435cb8dac002c0366f67e),(4,0x911511111011,0x6c03cd1ef4d82024db726d8952f526c03b8bd91a081cf956c63205324c00120b9c4637b60e),(4,0x951551151051,0x80079b610632009d376092b6736ddac11c1cd01d0815a36a40221f0001089f94400193b604db6dba),(4,0x881581181081,0x3060dd0a10c926c4bc6d15236d1a360adcbe989b47d46b465b0607a),(4,0x905505105005,0x11b936d5347015e9ba2a48011401c0a7000581e2237c8b67982281bd08d807b5f6fca),(4,0x915515115015,0x9b66c8af5d1c8b158124746479dd0cd367ee75f418629ba0b984015a80e662c7e80014bfea),(4,0x955555155055,0x800f5d6c3991439fa6c026bbd8000138ff9b600246bf2d116ad8007acef6662fbe0033b7582d301a0390136da2),(4,0x885585185085,0x3280ac10c7ec2399880b23e7e8cc800a318000b5b5086045ef001247a83a0ff310bbfd086c501a),(4,0x707507107007,0x9e49056690a64d6728096c882004219a7a50c16db76),(4,0x717517117017,0x300557a18803b0d19987a3348108a9b6c50f29a83044650f236002f87d2),(4,0x757557157057,0x1b00124fa1804cdf9042400fa392028fb3c87a8805c0750032226de9b621121ec52),(4,0x777577177077,0x108196928ce3d0cc2d6d8236218a46f498336dbb5cce0169f422)]),(2277960,[(4,0x500400100000,0x1105304ed4d884b2da30192bbed8d81973f282136049c69624e300f53c85a500959dd3d180c0ae5a65002),(4,0x510410110010,0x28007fed3c600ce86a00a41800cffd1b768aef4e16bb02086a0ad436ab649e77c81a),(4,0x540440140040,0x46701221012bd0550db60825340f6b4a643578030d7b00c60db0015f7feb8fe9ada62),(4,0x550450150050,0x1b03157e82f6daa601ca3a210100b003e6d80660549d41cda023321a8023c5b803486846d82),(4,0x501401101001,0x18745c84a13d15b1c95038a0ca00c61a8726db6690c77a35748450000ccbd10166d9200a),(4,0x511411111011,0x1b60529ae60930b90017e87428559e014c761590880e00ddbd83108c99600387d056c22),(4,0x541441141041,0x1a0c0f5959c25e1e205f7da9d1afe58002dd5ffdb601f1bd08982def4021d2e019964315b005743df6dc6f126ec01e),(4,0x551451151051,0x1b6c8921a9181bcfdf181ccf690a00aa9d0e602b85f7aa86c8c01117ba6),(4,0x504404104004,0x211d919be30fd0d26c4db09bedf6801360c072023fe8966c002cb7e0cdb47e),(4,0x514414114014,0x18a7d7c0000a5fe56d8ef028743cd81206fc000742bed90f8c0102b5096615113b1ab2972c00871f414c4360071c1f928008a57d8be),(4,0x544444144044,0x328b00783da0211860e1d401275e86db91b00e17b1e941b62608358798c015968241182600351e826),(4,0x554454154054,0x3504ab73d0cd80250e902a6db7c188346cc1010963e4106cec46ba2a16b7436f880f30be80a),(4,0x505405105005,0x50d8087c5d0c44abc00bc3a12080176e82b0288be884ca84278002f38799b6d8be3e7c0503cdca400e13df2),(4,0x515415115015,0x4d991b048c48cb940f54600004cdecdb61c35c4ffcfcd8396680576e846),(4,0x545445145045,0x131ae745d18c007dbea986d3fb54c014c3484821c008c1af9141b01a6cb7eef8389f00fde3b0d0c1d2),(4,0x555455155055,0x6d93b41ed90720490089f5002b97cc52c1b2285e6c002c87fdbf360bb5cd3c71ae64e)]),(2131528,[(4,0x900300100000,0x6c05306f70e8a16f243d1ae0410a2ec700016f790b728bb1c003921e42d936dca1830d0b980003ddfdc3f590c1fae6f42),(4,0x910310110010,0xd8041b8402b6d53600623ec0c0f1ed012800000515fcec01ba7ee5300227e079039d56bdc2),(4,0x930330130030,0x86dd60fe2e001116949b60ca0043ed8001653bd098fa00c02d22ed032d00dd3f0b8a73cf336),(4,0x880380180080,0x111bad000b7fde336d8a31ee86d82db6c020000b8e78a6171369e6dba6),(4,0x901301101001,0x1e6383f9016c039bbf47b286000bdff0059fe00f47e88a6d801ec21f81008b4fe57a41b236d82),(4,0x911311111011,0xb27981b8140435a3b88c46f915645360f019c2d8000456f429e4d8db6cdf11d286d82),(4,0x931331131031,0x26c53006073e09b6c377023c0d079d5c831621b01a70f66b40c09ec73056340c0014730000324f77c8f9ce60e),(4,0x881381181081,0x6d88e5773455400e1a43c588d88000b61f2664e300b09c0014734b428f7438200392ec3a),(4,0x903303103003,0x100a893b4db6c002887d3d60c0381d57b0360089f3db57cf17cd89b01c80c00093b601d31a9aaeea26d82),(4,0x913313113013,0xd81ba7edfa306db17983e9e005ada03b603d6360001ffba212300425dac82dfd68083fbd0c510005597da),(4,0x933333133033,0x230150369eb600476fe28c0025dfe05b61745f20c936da920000483f945cce0013f7f325df402),(4,0x883383183083,0xdb1228609401b01dfd2fda87538e420d8997cdf43621c047a25b0e4625feb98a),(4,0x707307107007,0x472b2424012b5b00db6ddb3651fe3800a256e1300aa330b7a0ce590e846390db16),(4,0x717317117017,0xd846016074336010fb69c9180113fdfa85fd0de2500511a3636d829b602b4ba59360187ec02),(4,0x737337137037,0x21904306001957a246007a06f20e27d1b549b01df30122f60e8da3f802969a31b2812),(4,0x777377177077,0x38ed9ee8686c908600ff5d04503001da9ff6d9031518d0d8c1800b33cd319a3e72b42def09a1a)]),(2102856,[(4,0x900300100000,0xc114f34d24e5f8009ecf04c380a2ec7424d4a33c00444341728016dfd800057379ac1fb6869845fe87290008847e1e),(4,0x910310110010,0x6db6c2d17c01b4745461b766c00b2af550ecc79ba3600028bfd61836e6c0540da802),(4,0x930330130030,0x46c1a486d2d4de26c000a07d16060cfdab120301837b64a860037d7f666c00378abcc9639b56),(4,0x880380180080,0x6d81ec1b0000fc686b610960fd0ce6c0dbf8f62880acb635310ecda8853508a22cc01df5a81a),(4,0x901301101001,0x1b006adceec0aa30825cc02d51c00076f7bc8163bd0926d9f10049dd35024a1d037ad157ce6d82),(4,0x911311111011,0xdb000278f91850fd254c0003d83c9c0a230831990b5fd00d80e2f8007cfa6331565c6b6dbc6),(4,0x931331131031,0x460042d3ec10db542c9c028ac206a6db6c910c0d15723a00545f000034ef96909245f660d11457000188cf26),(4,0x881381181081,0x20164fd3046d928c4d3ec00007ebed8103e7b373600d4342720625bf16c5a9b031cbda87ddf202),(4,0x903303103003,0x1d0c3f9e6ec2b035b6680cdb000879f70713edaa21421d997a3db689b300edb436008db06613f42a),(4,0x913313113013,0x1301cc7f90e30203d8666cc11b04d1d7db2149f00009ffcca1b64687e41870b5cbc0c800581c83a),(4,0x933333133033,0x191ecf107604a836d10f7ec02ef70000cab896d81f57e6868400ac42679900245f0003e9f17204ddca7f4602e14c00080fe36),(4,0x883383183083,0x9b6c85a4ea1c9a01330fb00d0b6436c9860ee00b979814c8ca1087e9617e9a800041e7ea),(4,0x707307107007,0x6c278a5d08483d4d9c706e9e6dd00a6db53101f00679960426dcac201b800e59c802),(4,0x717317117017,0x21b7e79efc1800cb3c833020140c6d82b339b50c4c00ed1ed16c003827aa50d8b3001a0f82),(4,0x737337137037,0x18216ca062d4183c35a0a6c058557a0cc84880ce47b0460c1b404db77506da826),(4,0x777377177077,0x1c63491168ec46d8bc179ec3336c518267906dc2567334c160fedc983a18fa42)]),(2201160,[(4,0x900300100000,0x60d8b9b6f540284f0000b8de0b8cd5976b865bedb04845b9821b6da26db2583202),(4,0x910310110010,0x4dd321334c2af5e000a37500314c1b002e018c10a6c240b800c57b56d800042dfae400a69fb611879ba),(4,0x930330130030,0x6c00bc17ea6e50820ce944684306000410fa7cdb0ff06e3505596565800d93f5a48003677dca402c130008339ea),(4,0x880380180080,0xe0c01504fbb6db629313022ed3d0bb7a00260f4002229d419a12c2ea0d96db6c9e),(4,0x901301101001,0x919d80113e8e48dc2640ed721840260173fbf61a87b30b5145d016dbd4600709180030019408840d29a0b9c2),(4,0x911311111011,0x1b0474da2984a9bdef910c03f02e438c36db33001f378000bd4791b00014dff12085df00b9d26f73061558002766c62),(4,0x931331131031,0x21b0480c0c486ca0049000fa3fd8d822ed1ca1400125af7022ed1b18ede9fe843f5d0c14812da82b21f5e46),(4,0x881381181081,0x204336a0c12701aa06a6c54649b1023869b6f0dba798ce65a3128336),(4,0x903303103003,0x1014916cbc9fa02fee80046cdfe3c40bf71983f5b00685e00008a5e6f36000aafdd6dbe6602327f90310007bf79a),(4,0x913313113013,0x30be56e62200abfd8b4d801d2c7ca50000aa5fba4a00d098fa004c002307c1101ae3801fb6d05080007b3f46),(4,0x933333133033,0x312750f786c81b7081e81a818af4020c07b406862b8087f50786d95dfca00a4000dfb0000647ec6c00919faa),(4,0x883383183083,0x369a0cc0c047cc680b446ef00c95a80b6c00109fbadb62167f016d0b7f1301b56c004f5d20c00216f26),(4,0x707307107007,0x10005e7e060e2fdec53049c684819e30036cd059b60e568dc8398089f90f6283c40a48f412),(4,0x717317117017,0x6c028c1d00cf110d898207da803200218bf8ac07d87d8f4a0ecc1b678009bd7b2),(4,0x737337137037,0x6c03f1edca1ea09c3db826dcb1757108c083f3d2550c040a3e868d1f90d9a),(4,0x777377177077,0x6c98eefa28c8fd2650150374f9c348080002a2fb0080c3d4783a039a0d94dcfc008efa80a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(2143816,[(4,0x900300100000,0x11b33600581f6ca80a8a7f000349ff9b629f4dc1136c00c83c3fa601a8739448cf9e260618008c4f7f2),(4,0x910310110010,0x36d9343769b6e10f3479b334859b6032dab8591b686cc35d5a12),(4,0x930330130030,0x6dbbb6fe1a8cb015ca001c5f281898ae8dd31e60b6f3c000224f15a1bbd3f4b4db000abdefcc01fae000709c83a),(4,0x880380180080,0x6008c9fb17a06d1fb5447fa0b60858f0005737aa80dd5d809b011fd1c83a281b037dcf4c6c9052),(4,0x901301101001,0x6c906c06bded319b6000022ef56907ac806252c0002cfd8f4b603496613a178000e09f330aef61e2),(4,0x911311111011,0x2301c04cf430c9e8a0db308140a60c5cfb60f6c0f29e000ca8f548a0008851e4c560ec22),(4,0x931331131031,0x4c9b2424c00852fc56c013fbc0002c73e1c31bfc02843f2ad800ef0f76c4390019097800060d750e09d1aa),(4,0x881381181081,0x1331b36004e37a802db274d803d9e9a6c0265d3f588cd0805fbfe102a0cf3d8002cff66e9373cdaa),(4,0x903303103003,0xc50c220135a4ac5583e6e9b803f27b61c61b372633b70c001492e9a88900131d0c201736e467fa80019c67bd6),(4,0x913313113013,0x1b6ed301b7cda85b36c0330774136cc095ce7e8828cc1f30883fd03284f0e007b5cd4dbc2f7004103d816),(4,0x933333133033,0x100a707de26000a0e3ed9b023ba15fddbe8d80145d8f8be2fc3b121d5fb0d42c2e60c693b003fdd006819857d18a),(4,0x883383183083,0x31f41b282cdb04530c86c9ad3e41b2715e799b64000ec1b36001e3979a40311e78e),(4,0x707307107007,0x839efd0cc0062bec936de0a0daa2138402015b10f14816026),(4,0x717317117017,0x1360000a85fe6c8d5e60a57e0108c89f6edb01cc505f37c6138bd1c00320ad8f44347b6c30027a1d36e8084a87442),(4,0x737337137037,0x4db313af36c98ddfc032261029b009450f165f99801b37129479a0013614e97e93b1e4af9042),(4,0x777377177077,0x236d794547d46819327ec7b98022ee894c020b07ed36d926c59937ac0127dcc14d803b6e41b2)]),(2115144,[(4,0x400300100000,0x601c27401b538656c12702335b200a1f1f5004db6d4436deb307ddfda855ed192),(4,0x410310110010,0x3109ae8d4869ed80189a7dd23a374000584fc89abd88e0f26a06a8602a763e4600d81ec5361aeec00aa76826c003b0fb2),(4,0x430330130030,0x46274c779053678d4e6800a6db88c4b9fbcb02122dd0700109e9c58004c4da0e4460019bff52818e6),(4,0x440340140040,0x1003b0e84300350ec3d36db103effed1984d9ec84ba0616853e40c8c03dc1a7a),(4,0x401301101001,0x10ba3341301553dca502128c03fcb7dfa5706800087fc1460303bf43b9b6c4c61e1a2a),(4,0x411311111011,0x36895624e86237e9857a9a859b6dd196f01172747124dc01f6b9005b67014c013b078a),(4,0x431331131031,0x20a46cc1fad8049c698e6c00c5878a17e1e000c9de8c61b8260cc687f5ba08c479b64e),(4,0x441341141041,0x436003e4f40b33c01fb6000813a3d9b024ee70b6dd3982279f6805608194c0732ba024084a0b3d14e),(4,0x403303103003,0x1901ccd58002fd6c01b45d037d0c88645b45f66a6df29068e406db04dc21ceb686941a2),(4,0x413313113013,0x18646f41131c3996a00c46d0db600341fc4c389f3f6dbc4a0dba10193d7416),(4,0x433333133033,0x136000169fe470655d5c2f9b7c6c1172da0c4406a6ec0031a36253b9ad1120948bd82db4aec6ed002),(4,0x443343143043,0x8029439835a0100b36d8a44056929b2da7cda096213e729b6c08aff4a536dfa),(4,0x404304104004,0x36cd60821ec52204c01bcf21b64db344582a6007bb1f94515c00483df0e60ab004f1c2006),(4,0x414314114014,0x4419955a6900cc59840690138dfbb36e531e567683cc15536801201491d10486932edb0ce),(4,0x434334134034,0x304cfe003563c4c84c9c001dcf1283f3b37304b3d3e88d3606ffdd066db6e91b6ad0d8a),(4,0x444344144044,0xc00e3fdd3b01967a2d3643180a423c6aa8c800ccd3f8be6c01021a698069dedb3101e4006ee7ec1cd8004f0f9a)]),(2213448,[(4,0x400300100000,0x180afe74221000392f905b21016d8b330e6d1b62d05716a0ed4837c6dca),(4,0x410310110010,0xdb646d40d66cfb4c736d05b7368c16c0024e7f1906b07ca000e9cc0266f4306040008f9a793ffa22),(4,0x430330130030,0x18c99f000a39fca0a380119be0006949f0f36dbb141b872135965048e9fe689b00287f4008db56),(4,0x440340140040,0x46e60059a7bb87e1f2029c5e7a7a418d9ecc00129b4f518706c0a20f404c80603967b06),(4,0x401301101001,0x8000aabe26d824228eb86016c3a5a6c03110cc0c3c5e00051efc79b7e4648a3da0a),(4,0x411311111011,0x813078287ab47a1007eda3d7a6a0105181d180600012fa79a400285f6e6d862515b85f9020e7416629dd1d802),(4,0x431331131031,0x18096630828483e002c0f826c3440fca42e476006bcf33eda83113d962d861209c0d5ee7ed805a7ed92073800c59f26),(4,0x441341141041,0x342ffc011c5b046db72cd007f00f5ac8f9c436321d3800b1e4d05214990ddf40b61f4606c002387e2),(4,0x403303103003,0x36c007c23de1a0c0012a7b70f4d800704c0001ab7dbb0e218031cea02e6c3bf4b80c33fdd6fcc008c3d0a652bb802a65a4a),(4,0x413313113013,0x200abd800d0708013b02d06dfb16918299e4ec35365aa99c802c39e0c00593f482930d44162d09cd66ddbb026),(4,0x433333133033,0x36c5601c55ef591b6dc1b6a9a705fc5d0294b83a181b009c67f8a),(4,0x443343143043,0x6c0056dbc89b64db67500252ec20d4c16cf80aacb7c086db77c773cde280040afb16),(4,0x404304104004,0x608ebc3000382660008043c126e8db366db60b62695f47a9f18143ba5a),(4,0x414314114014,0x30d807ce60008e1d3da466887bde10c0029c7f0400810f436720c8d5aaf409b74e613658307feb032),(4,0x434334134034,0xd8009513d0ca0085036d08045ff6a9c0051bed908c106d7f283d6c002bc7be6c1d579846),(4,0x444344144044,0x2666c00c3f63ca1b60cc24afbf1821b136760e981d3cc00373b8dedb00738dc87336db6a6c16efce8b6)]),(2097288,[(4,0x900200100000,0x8c6220ee00000f0de691b7ae9800ded1e446db666caeafd7a1d391b9b866d80683300040374c11b56),(4,0x910210110010,0x187e43420f5c33f66a6db076db38bedfd49b23f4cb4745bebce136a006f900d833020a60028ae6dd2),(4,0x920220120020,0x136f09803a868f72f9b0087775301d15f00046b1a1b305c0bede1804325ca94012c7762cd803a63a12),(4,0x880280180080,0x48321175c4b99d4657d41991b639ebfb6501a801657626c6d40dc000254d856852bbc006b9ce920012769812a7b5061a42b1b02e),(4,0x901201101001,0x16001e39bfa220b9b263430694b079c7396344cfa06f9458e05e7c866c7fb909abd10cc08d80015dfa2),(4,0x911211111011,0x320e726c0168ff848f15267c000a13b093186bc3011260a094d1c920c0009e9fba5364a6daa),(4,0x921221121021,0xa0db784c001ae3e893002288d783a1b0000240fd669905bfc0037973f29b6004fa9f660bc460012070a),(4,0x881281181081,0x647bfe0017370400306e6f7081fed1a181d06f5262023e45dea007401c369b1ef26c000163fc1b00b76ea6),(4,0x902202102002,0x30b74f8006572f510c047be8698154bba2d30a50bf61af3600819cf54b09e0005b7fd69be360713c70fb6),(4,0x912212112012,0xdc063e561033f6d33e770dc876a6d72016ba52db6105f29c29b6db70a34b619266b1c007ebd1060cd63a3a),(4,0x922222122022,0x360f3107a22db6dda6869b2661c424107001139b12d20db001280f711419193f5fcaa60081721e06d83e),(4,0x882282182082,0x3602f45c8f40c0109f8001127ec19b000751fc6db348173970006f7c8a184369cc0a9b62bcfe71a8dbe6),(4,0x707207107007,0x36a0cc02535ec090ab5ec000859e6b6d80e02ad83720193bf6dcd80ef71b18a86e474fc403e33fa872),(4,0x717217117017,0x4d5696b0001de70a46e115b5d0de91b6e8c003ba5cf276b3f4230f7b74648db6cb6c000c0f3e9e),(4,0x727227127027,0x32460117610374409e33001cc1dd031a600ff6c72d8018e5e09b601dde9f62db56899c7a8014187a58da2a),(4,0x777277177077,0x30304f7ac000bbbd2881517d1b11a58bbce88c04eccbf0510ee0089350f5300f12d8a141900931189d498d94fa394a0dfa)]),(2166920,[(4,0x900200100000,0xdb0dc5c9e853206dda8607797000c6468099a26a068436f1040c0012d27aaa01147ed02016c316),(4,0x910210110010,0x130001dc5ec600c18bfecc3436dc39b4c481a89cdba543000a50f75b6000fd7b96),(4,0x920220120020,0x26015d477818434e824a7fa36cd3650048071afdaac177346e8c691a3682386),(4,0x880280180080,0x1863be000212f6414734000043ff09841bd0fd800c60e8f4c19b7dee8a1b6f532c066d9252b89a02),(4,0x901201101001,0x136df886d8260925e0049867f490db0006adf0c8e5941b688801686ba16c9d47f0005956a0ae),(4,0x911211111011,0x4dc40475b4669b6c59ce62769b61f6630746661527e6c8c1b7f800f170000aafd9900250f02db6dfa),(4,0x921221121021,0x9c9b6d9328057acea024641818fc7a026c2363f6000079dfc60d49f6ed0200028bb1fe41b05801a861012),(4,0x881281181081,0x3005c6ffd9241b0008f0fcdc8db3249aec3a50601834df4236891c8013e1e1d6140d8a),(4,0x902202102002,0xc2b7700510c0002edd086f578004ebe2d43647191030035e7d06620005eef84db78091795264ea15b424115ed1da),(4,0x912212112012,0x1b171de00a8ab4a30a37d884c2a9cf6d1e86c274b8fa5c3c960131f0b9014ebb8003174e0730037be8914f7681c2),(4,0x922222122022,0x3ddd18000572f024000516783100311c20531015bd80002abf864c02be1bf87432eca9a12680c3abe06c0e6bb832),(4,0x882282182082,0x6dc120417d3026c9e0008433446c0227f6ccd80735f60081117800c37fda9b09077fa1b42da7321ca),(4,0x707207107007,0x18021ff62a00d3c6a0a9b6c00097bcd65141e62a6181c5851d869b0008d3f24c079feece81b36),(4,0x717217117017,0x18009db60005ccd4096c011033c530eed900032cefe0b8de8d536dcdb35e70e4118c0f9b510c21eafd8a),(4,0x727227127027,0x3600025a3dd739b200004b8fa78477d002a2a3d56034a3081c33600134fe262acb8001af3f47c50365c0cc5d18ce59700188ec72),(4,0x777277177077,0x2c002db617c88c536df2618001d5df09180021a7bac0da1ba1541884be849bc60297ea6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List ExplicitEntry := [(2265224,[(4,0x500200100000,0x1b017e7d0160245e845036de8c13a6dc101d25d87498d46a0bdd9941c2),(4,0x510210110010,0xdb6002c3fbe4b4192d7341788003ee1fa200258e84536c0c02bb688981a8d38cdb000f10faa),(4,0x520220120020,0x6c0b69c3fbb4c00d973fa9886c5f00ddfbd69000323f136000a38f048c02051a7ad9eb3dba1a),(4,0x550250150050,0x306d198f0d69ac1698028967f09b0218e760060f1780180fa1b260c0bf9a1c83222c16000306e8468654ec013c4f9d610a2ec75006),(4,0x501201101001,0x20875f4211f35431f18d744224f280536e046c9286ab680d5847a12),(4,0x511211111011,0x1b0cd255d8207e398000482f36d8688760e6018bee8288464adcd0940623e002b3f80a0018a2c00091bcc11e),(4,0x521221121021,0x4c05fad741b7c8ce8720d82180031d9f4661a0097906a049b14da096410e96178700294d11e),(4,0x551251151051,0xa80165340486d824005f4d806d800084fd10b2dcdb72cd17f6ddd4350830d82),(4,0x502202102002,0x1181d95b426c016bb62d8def30000503f0c0c98e80c85c7003ddcc1ea682127de0000ff72b9a68ce77b00bdd747a),(4,0x512212112012,0x1b00268f81bdb61d369ce8088d8db609b0262c7b036001f5b3f94c0da7bde660d963da3a),(4,0x522222122022,0x8da586b578427fe6dd3cd3972fec3629110e137750726d933608ab46250db16),(4,0x552252152052,0x118704fc044e1a60115bdb43002f87b74d91ac7fa4bb606809a82a409736083dcfba00a),(4,0x505205105005,0x36c538a38000f95c24053dfc60472c1b6e306ad36ce51a04e808cb5c000823e8ca0010530808833980a6a5f41a),(4,0x515215115015,0x1b03c71800308e60f6c00c5b8003fdb02cd80030c7911b6cf36001a9f0000c95e0fb500bca9ce4733de1f400018b3e86db01ce3daa),(4,0x525225125025,0x1b6d91b9b8007e3404bb61d0e0c79abd1e9436440083ddf091ae36192db36),(4,0x555255155055,0x8b0296bdd0ea76db60b10d4e9ecdb02fcf8004b36c308db87936d4a18770ba3621ede02dcefa02d83de474a)]),(2138248,[(4,0x900200100000,0x4c00cbcef808c0481a17b0ce4bade6f8c330275cdd87543601067d0611caa1b41f45301c43d979a2),(4,0x910210110010,0x26de8a374600188fb3900d28380008e1e636d8a2086997216ec491a6503f42001e44f64d6fe8d82),(4,0x920220120020,0x40fa7884018ffea4c1131f0002aafbb30f02068da539b6d9b6db444300d52e7f14802b496fda),(4,0x880280180080,0x60005c4cc108db80c53ef33c8185fdb7ef9b0011eff498916ac001276c0a8db007c9edda9b0028e0df06c0c9bdba),(4,0x901201101001,0x1a02829469e99ff1a06505dbe6c2190036f54ca0063187307eb98036170a393301607a023036ba119d6e),(4,0x911211111011,0x4d9030bd01141bf3641433001b1f698d8206ccdb7a8b037646d80f36c0010fea18fe),(4,0x921221121021,0x6123b00455a39b003a67eae6d81b023a8e9f49b680b905e00014cf0818c0287eb05b43358e001d1690866b1c00285ed6),(4,0x881281181081,0xc10bf300075ee846c0fd90b218a9812c6c001e0f6016c11b11e74c004cdc871b00212ffd83241b12003e3bf92),(4,0x902202102002,0x309725800790b4b200428f62cda8127c1c4eb30529d0d8b1079a082435bbfdd428632bb8b7959ab83346e9b6dea),(4,0x912212112012,0x186c0078bd0894f6e0001737e536c002c9c00022af2621ba4db0032a87f86db61bc1e5b129bb0038a6ce0301310f001189f3a),(4,0x922222122022,0x60378f742a37cf60027f744298029561e2b1d06ffb729360894add02d1f8700015e7d9a01c067b9683319d5a02),(4,0x882282182082,0x108ad980f726c05956c1bf08071c380030778017ee8dc21ddb907640b1fc00b15e4a00b93b4a1d3e),(4,0x707207107007,0x26c0121da31b6001443dd865ba0000c5ff510c002aa7f8450003edf64a0fbcc19b609045e405d0d804f07a32),(4,0x717217117017,0x106c0b28012000e3e1e4b6d8002cb7a1909205f27a4ac19356ed1dbc9803c9f0003bf3b561865f26000879e96),(4,0x727227127027,0x1b640a7f40fdc0c43007c3733e2ede6cf0f2b2d01a1238a062087d4e9cc8dfb480be6aa044c7000c9ba199b61a5b0a6c2a),(4,0x777277177077,0x173ec000477f05b6db2a1b78b602c47b872654157ae846d801247ecd30c0004d5f4b0ccf4c70002edd876)]),(2179208,[(4,0x400200100000,0x306db6c0d803a31bf2a6679477035b6dea6db43027618ff14067918002923d86003358f402),(4,0x410210110010,0x86001fa0f544334620d002c74fc2c13947000f3ff4d536c8d06d80ef5ee56a2c00d4dc7208b60263fb76e),(4,0x420220120020,0x21cb5e8c9a0c96a643766161be0013c3a80b218190ae000b1ed8b4d8ac4fd4056deb30a63a394e61129de000232f42),(4,0x440240140040,0x6c0118dbee6c76dbe4800a861f3fb464db601a68fb24a04a530046ec0007f7181d2300065af97012a7b56),(4,0x401201101001,0x712e01a173b3001a9fdfa4e15f21dce62e3df42a23786dc24c00073af23602cabde2),(4,0x411211111011,0xc0002897e06c030e83e291b72301fc9768013199980376e8e126a7001e167e09b0293f00097b601e81801222ff4e),(4,0x421221121021,0x8dc141b00fcd7000283dd2f365526c009c0e6e604d9e809856eeb022e2ff801647b13014ed7473016bdaa032),(4,0x441241141041,0x6c44dcab411801aad3f8a61b6ae41b7c993a63a182d800d5bdd10125f90dd1be81da348cc192),(4,0x402202102002,0xc962fedd36c006c9fed6c321cc00408f4758146f8006def56401dc58001356a1c404361d0d31512ef36dba),(4,0x412212112012,0x4006c943ec9b6db6fde4c00493de0b61bae5e8ce81769e6f421b7ccc06ee91fa201379d7ca),(4,0x422222122022,0x1b01ccb2fe58f7ee689b80be50ba486d1e011d348517761c0047939faec1d37c00174792817e9800cab9170600e15c0004818a072),(4,0x442242142042,0x53efa42991d66d7a9b6fd2e3720004ae67bb9b0da2ff3923998f29f31470ce80006e6f63621c5f6da2),(4,0x404204104004,0x374f808706a1a35f7218164c0d409941b02b611d08a30990c936d91b3406a6c1f565e000159f8d824e3621e),(4,0x414214114014,0x1b00bc55be920c0091f7da3002bbd981aca905c006def61ba99812a38336114363e5c23959a6a23a6),(4,0x424224124024,0x304ee5780112a5e8140491d8c360986d8f80cb8d09603e29ecd846801cf08e96d89a0d5a0a),(4,0x444244144044,0x30edbe0007e3c1cc013536098a00338cd42db01d89800173e86d00eefef9906403f813f615040c0146fd1a4021c0001fef46)]),(2277512,[]),(2163336,[(4,0x900200100000,0x709fc319d935d6317d1b7ae2e5d008d6eafd323a4c0c24780001287d536c0298ce1f6e65a1ef6db936d8cf473f3a),(4,0x910210110010,0x22c0284a3b60024d80e6c9cf7830db6dd10db706c02f0a5eca0c3fd00043345e4b6db66),(4,0x920220120020,0x120c052e87f630671c00e27a4024d81b7f6f7ba6011b4fb44462b604451a024698930000409eae),(4,0x880280180080,0x1b65507f840060c00740a6069a7b46606df7e0001effd16c1772f9b9b602607d0927fec03aeb80003fdd2b600b807f2),(4,0x901201101001,0x30b477800871746300124fca6db6db39374f28019230018172189b6000378f14a0dbd4e2780058f782),(4,0x911211111011,0x1af0bf746aa055fd80032de8223079ba6501055c8000e0f3f94001604fe69bd919a0db0000193b91e320f00042eaf46),(4,0x921221121021,0x23000617ff086c1392f5d0d9804f7f6cea00004b1e4886c9b054c20640406253600ebd7c536d92),(4,0x881281181081,0x4d5c2b374494264003445a226c91686ee41cc885ef6d188011ed3de903263d8966c00bc93c8656f9b76),(4,0x902202102002,0x4000aa21f2320230660bdf002cc0e886c004d6a7cb100ab3c87261df327bf630db5c183f080c53e9802ff9c2e),(4,0x912212112012,0xd8793a5a3b6c122e500a201d654bfa1068d68f9cd998cabbef4c9ef5802dd3b1a8c002a97d001f3e1002),(4,0x922222122022,0x219512368e669ef9f72c081800069ef03602fdb9feb2376802a92e7fdb06d800127dfca6000afe7f91b66),(4,0x882282182082,0x46ee675e0ac696b161b8032d76bc8a386001787407308bb3413602256b3f0f30b77fb6d0201002),(4,0x707207107007,0xdb60002a93c1885f802c7d1b246d48db263bbbea4c2ed5b46165b8005733d90fc61050a0008657b66),(4,0x717217117017,0x1b0001657f1b00039fbe08b0345b6d255f7454c60446e53600e70bd0d82f8127b26),(4,0x727227127027,0x8d910025dbde6f98473c1012dcb61d4280af000a7a708641f60cf3a1f3b120c104f9ba),(4,0x777277177077,0x1b401879bf37306f5ec744a04000311fc9b0204f7ca6015343f26db6e9b6531ebeb4051804f23fdfa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
abbrev c10g10 : List ExplicitEntry := [(2261640,[(4,0x500200100000,0x186c000612f25b27137e8691918c8db04c6557800d1fa8118afab80089fd02840000284f459b47f9ea),(4,0x510210110010,0x1b0ad25f000041beeb601c2fdc26040fb046db2736c00256af16803f4bfda330c068be43636c00a59782),(4,0x520220120020,0x3233303e4cc2d9b0028dfdc1b4f6b5a0a237ed801197c91801915a3776db00323bfb2),(4,0x550250150050,0x6929804511b0ecd80187fb465001766d1c4047a5d0f1414dfa1b366e6d61ebfb901446c00a8467a8e4ef0070ae82e),(4,0x501201101001,0x46db626d83cb1a27d29b6ad83d97940e91e2f36a4c594034ff8037e13e86100ef9e2),(4,0x511211111011,0x1801597b6dcdb6c8d8b9d982c46d09918008c6f631b25a2a60713ec580c89a32),(4,0x521221121021,0x30e90d86f9fa800ba65ed198010d3d81830a770000c1b4544329c0f7630db629b03b1bd0498063d7412),(4,0x551251151051,0x602f4b63c403fb6d93374e6432121db800025df8a61b6f200048f9f050a0c9b002172be9183000f5be0e),(4,0x502202102002,0x46a6c4f861ed540d0fce1b24c4600543b481a3932798001bf2fd36d931028b321b7220b9c2),(4,0x512212112012,0xd801937ffebb602727a01981390dec9b004a7f6a908f71a61b6006136000117686876b320007356fa5830ab9ba),(4,0x522222122022,0x18303e3e13cc9bf78800c9f389b6dca80102adf01000a503d8b9b5cfa8c0008dbd108effe00757a4a),(4,0x552252152052,0xdb724c5236da0a82790e736db021b4e6495016d7ceb32391fe),(4,0x505205105005,0x340868c70246a0968e86ec8db130656f983e0c1bc015f57db330a079d0d1f36db436db2),(4,0x515215115015,0x4c074577dfbb6c5e60b14d800210f614c42969ec60078ded8b609fbd80019d17bbe8263be000c2af748c001c657b2),(4,0x525225125025,0x4c000469ea6db04436c55d05cd1653e9cfc8c0947dcbf91b7027afc8e),(4,0x555255155055,0x6db6fd2194c7f698e81de07b62cdb60fca81983536604a204ad0df9034f68dc2200083ff9a)]),(2134664,[(4,0x900200100000,0x517b00f17d8900176fa911b720097b8d9820cc80000960f536db68a00ffda29878e30020e79da),(4,0x910210110010,0xc176fb0002aafb343500cd8c88add1fb6200011d7bfd2800ee430000c5f98116c0caaf4b48ee0623e79d0e736db62e),(4,0x920220120020,0x6c0122fb2303a1e0031de869b0000c31fe1b00335bea84011f73c000424fdbdb1d0ad1d2e6c51002e20e46d41ca),(4,0x880280180080,0x1189de08d04cc9e0002fd3fd117643f36f1100892e8c923029f80be5236a11b6002c33fd2),(4,0x901201101001,0x6093bda18191399cc013c7a38cb107800ffdd484a4fb001fa40d425281804c08bd98d0000070e3d844fedb3d5191bdce),(4,0x911211111011,0x46000407eed367df18e00023a733a4101680c8e404c82aa9874126d11a4268750c51800cf7ee1a86ec06f1218752c3da2),(4,0x921221121021,0x820d30021fd41da8da362be1ce3424db6c9db08efe480ed39261dc014485a4adb57c8c3b0fbd6c097c7a1ca),(4,0x881281181081,0x4021ff6a6c0196dbf9a600816ffc8d9b36db1193be6af98263f43a3600337c7f2),(4,0x902202102002,0x8007caf97b0b64b4749b17e7e00850db0cc618086ddb91b6c0c0372d70a),(4,0x912212112012,0x1b00a3e79414c8c0130c1e89b666d82c9b05f62f983358e610666b1e5440030ef8000419f44c5be8cc41a7dd18e),(4,0x922222122022,0x19b5c02147000135b4b24180460610231800d3bc00283c7bf734001b8f494407c800309cf70be1d87a183619fa1d759b0042c7b16),(4,0x882282182082,0x136ed99afc014a7438431e06c6c2024015c6e814c2e24e8e72ef22e94982802df3000b03426),(4,0x707207107007,0x6800184b28006c2c48014a6fb06420669965ec3d9412a730023dfa0d3007ddc000ae7ec1c40005c3fd9805518004ff9200a),(4,0x717217117017,0xbd4fcc96d800a23dda01f47000b9f80c09b370006d1f4953635a846e22350c3b4b006d9a09b2aebf42),(4,0x727227127027,0x36db60b007f7c001c4fe2980e0cfb7c6de1b0bfd867669a3802391e0100f93b800176f446c37df00bce1b129b36),(4,0x777277177077,0x8018faf44323601b74be6890318306cc64000883ffa6c150ab0002aa720864609402ff3e90d00755da022)]),(2105992,[(4,0x900200100000,0x42e1f80187f38202ee736899542bdb72c2ef79b04293fd82b1d59b0c2043b5c0023436358c30aefbff3544a1f001cdfea),(4,0x910210110010,0x9b600c922fb848e536d9e5683a8488d800042ef748a00023afd4c372e6d802cbdf70a0600018f79a),(4,0x920220120020,0x6db7ab6c0126aaff48c001cebd5d13578005cfcd9b36c0089fdb036cd67d19330871a3d6c008d5c00045a7d2),(4,0x880280180080,0x4617da9da3a46c002b13fba6db3662c9f5b02aa117cc6000a37502486c10694c7d1fc39c602d46c7b2fab00647c822),(4,0x901201101001,0x10b720003c5fa9b988839bbd0511e2d1826c00492f6e8a06c01be97fd0e5db06930000f60f365000051ef56),(4,0x911211111011,0x4c00e8e2f13612388744046630436807a98e90c8c7e91f8001863e45b0fa5ae0008963d0cc212e0361f25ff118004d07c0000be7fde),(4,0x921221121021,0x3bfcc01806ec443b48d80708c7f9b01e6838d0864497300108776356c72ca700032dd8d650d4506d82),(4,0x881281181081,0x16b7b6d0c80a86c03a31800103fa096060004e1e2f985de560005e7d0ac61df3769b693cd99831b6daa),(4,0x902202102002,0x17008255f03506ab0acb466c737d00002653feb006cdc69a16610d41c311b34db60000607f0c0fc01a5a),(4,0x912212112012,0xc5abe8c1b40c226f422219f7d5a18613700047e7c930da91a4eefe3682f11800390af916517000276bf26),(4,0x922222122022,0x690e3615735e62e100158c38cdaa1c98012443a16c1d01d108c03596e864c125fcc5206576fc00024d78be),(4,0x882282182082,0x817c4fa8db7af94191d06c002b3fc8b480b9b018526fc0758ec6246350e1800207b30450c01177b06),(4,0x707207107007,0x146eb009b1416e200120df09b6daa6d803b6f626db64c3407e00304ee8310147d60016d0eb6),(4,0x717217117017,0x309f7a3b5932c4660edb6dbb3600c0f4464600b71788c2e600a8fd8748f079a1876ac00bab21e2),(4,0x727227127027,0x36d8002a1df66d803b0d1bbe50c00fb5b00e96c60098346543013d9a51b007e8e8566d86be6dbd1a6d802cfb7ba),(4,0x777277177077,0xc5d50c86c5b6e5a001b4bfd96da2fd9fa015a984ce8768b80a88ff906e150dd2)]),(2146952,[(4,0x400200100000,0x6d80ce087f8230874b9a32364b6c000b3fdea60852e6fcd9751cd18a60833e0002127fd6d80ea3d82),(4,0x410210110010,0x1b60236d98d1ae86daa8d807aad8f850588e8668097d3992306e0db66e),(4,0x420220120020,0x78dd0008cd7bf480000893c5fa50c1e80b4fe6fd300c49e8a60639680b601a0347e622b3d8a),(4,0x440240140040,0x84d902a8f00da732801300a1780000fefba9cb3749cd88da721a26d9aa0014bec72),(4,0x401201101001,0x18f20f460b67f746a0a981044e7a10d800e257f0e10009be0bf48044a960005e9bb1e6a0c8df8f9b0d1d0ce21b6a18e),(4,0x411211111011,0x11b789cfee41d6601b193f5210d8d8ab837e66403627fbec9b57d3000260fe3782ac7da0a),(4,0x421221121021,0x4464b0ae47000cb742620941f0062e70ac11dfdbf621b20060c007f93f08a0d049cedce1e106f001797deb9083b00002b0792),(4,0x441241141041,0x36021ff626d802ec1e4029b6db68db003f0f60a62acbbb0d8b02b7c83912ec1f8a0d92),(4,0x402202102002,0x183027db628ea3993307eb507c6db6e93606476cc12f7e8e554d7680005563e2e),(4,0x412212112012,0x1360a833f4f05add0e18000492fb086d1152fe8181b006079ef1880a37c009f7c840a0000342f26),(4,0x422222122022,0x40074fed8d8027fef74543b00c5cd10406719e00021c7fb880013dfc4db047363ec0d3811c1b608aaace100a),(4,0x442242142042,0x1b6c1d00d01801c4e00017ce88993636012d2737e98817aedee8091c145d8f39b0478a3609100060d60000c93e1d38a7ce1e),(4,0x404204104004,0x60ab48dee9ef61ab615d0490102dfb510d8566d1b544133247b310c01b474f668134369c862c05fffb06),(4,0x414214114014,0x130dba3600030471860c0030979a6db36db6ed22074455791033fd800555d835b601f944f3581e6da2a),(4,0x424224124024,0xa79590c9d81a87800099bf136c00163fa246cd36c146713df46fd10db6a420bbb528752),(4,0x444244144044,0x26d0c01637ddb1a06da36db03f1bbb14843c6012e30001fb7118088ae000542d19982eac01097429b6dea)]),(2245256,[(4,0x400200100000,0x3605285ec0983e196d00b3009b6c0009ffc8316084ed1fbd400792f7a9b729b03a7135021c13a802),(4,0x410210110010,0xd81b41c8588db24011fc30804408c27b048d032c2bb7e824a012bbed1121b4e726d9a),(4,0x420220120020,0x4dc09aaead24db000196fb2630000204bd5b65064db21931a3649b6007c9d26d01b18f5a),(4,0x440240140040,0x36c0e9b96c23ae9060055ed81421824d69b6347f41b47f0035abe8c79855af6da330126bc00028af24d8000551e4605ea3dd2),(4,0x401201101001,0x600f917dc32050418b0e804a61e40a9d14c180db47d300123dbd0d800129fcdc802b2ef62b68c285e39e86),(4,0x411211111011,0x18315f6c000227feac2354c003c5e869b6cd4500ef10e762002d9e7340d839b681da353a189b00128cf64e),(4,0x421221121021,0xd84833001e8faddb0018db000081fc51307d4199b0241069c93666091d90c18aa9cf5a8001b4fb36),(4,0x441241141041,0x360488fb000045de462204e6cd0d87cdcd8a7d5c0039bbc812401043c003e72f1080f98001f43d5306d57366c13df761ea),(4,0x402202102002,0x11be362a828740a61b36c00742684b6c536c26356749b60011bbed11568c026a3779a828c61ed8a),(4,0x412212112012,0x1b806dc5b30a76c0a1aba3f7cda432364145f60ab358e00671c20066c86cb18000f77b0711b00a9f7fabe),(4,0x422222122022,0x1b6c9300007cfe4a81963e2f609b4ccb6000263d3d236d8040432ccfd9a65020b03ec0100af82),(4,0x442242142042,0xdb86391b80001e779bcdb75b00bab4e736c0043f7ea6e18df8ba72d85c9f80047478886d92),(4,0x404204104004,0x360154696b6c01ca59400b2007f00142fceb6000851faf95000c91800e132c0130f298026ae6fde28374c8465c86a),(4,0x414214114014,0xa1801643f230c0e22bf404a600685fe08c4ff0eca06461802446bd4800059fecf8a0da0400467980008d5d31e),(4,0x424224124024,0x9b6021430660c42d8004383882cce68840060d7bd7b8721fed05f36047f330737435c7ba9d182),(4,0x444244144044,0x125b601ccad855437ac200004fafb6d800c019ea3fc7060741af759b6e1f20215cefb254069cbc00365f90a6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g10ok : ∀ e ∈ c10g10, c10valid e = true := c10good c10g10
abbrev c10g11 : List ExplicitEntry := [(2131080,[(4,0x900200100000,0x603aa6e629801e8fa39200f93a1a202d5fb00004e77f38c474000024efa582030f0003dfbdd6dbf4d82),(4,0x910210110010,0x9200320a38d61ad7a344400166279b6c383f5ba118a0d82a0f17619899964314dc1a953c09192),(4,0x920220120020,0xc143bb16ca044a4ebd6c500384078000093bcd460d81e0027774d7c8db150c034e1fb875020b1edbb66c4aff3a3d6),(4,0x880280180080,0x136db45360006453f18800207de6306c08f737fa230044dd82301e99c000d56d15205588f218f2337e),(4,0x901201101001,0x180da1f0012b9a2ad804479cc25903714c0039e700001727127b5e0199780003a6be1f303cf1ed8c867cf0690326d9d1b5e000898e90cce5ed81ba5772a),(4,0x911211111011,0x400b96e600b6116fba2ba6038e3800103ea086dbc48e99000fc10feab6c00c5f7f566015468e48ccd1ccf422),(4,0x921221121021,0xc35c3e004ab53c1c95feca04cc8fe1c2845de006c2c000bf5ee595acb804df897b88601b286c03db6001c77d8d418550b3d8f6),(4,0x881281181081,0x86d89829abed99a74c402f7b3b0c4d9aef9f37302217bdd3e21b68a15f992),(4,0x902202102002,0xdb6ed7eb7f4058b048044e81c260e0c7a95801d698004c7d0eb0b61e6098058fe0002c35eca181345a386),(4,0x912212112012,0x2008d17a10d8c7aac202620307a897e8cd12da00016cfda604bc03dd3659d2d1ea4d8003623f8407f7cc1a),(4,0x922222122022,0x1c07d6db819977db9726198d4a684ec2ec7f3a502dea7a818d900d3f8330345a3e6008a49fc6c0106fb76),(4,0x882282182082,0x6294ae000bcfa540ebdd35ec406004c0fee90010feb003e99a0ac1a29a247f001313619cc1fde4000342af88cf3800b8e79a),(4,0x707207107007,0x13000641f8b05cf7ec113042da3ee9f2180f1393a812805cccc1d9b6db26db536d9a),(4,0x717217117017,0x846d1c61bf600db44d801055c00032278bb6dd336db720cd51800216eb4884f2235ea08f9b6ae),(4,0x727227127027,0x1b051ed0fdcd816dd98f93e6d91bdc38202a4300070f7da6036cd816db0658ae0003d1e82b6daba0b3e5c00567f4c6),(4,0x777277177077,0x10b780475ba1ce59817309646c0001fdf538de39cd001168a60125dd4356c0449b008c4cb40011bf1e0cdfa)]),(2102408,[(4,0x900200100000,0x270ca001ee13d8a98336c0193b4b761c8022e9180005b2e76601357800b99bfa36d8018af8001712f9646c000c8fe4d8e035c84a),(4,0x910210110010,0x6f1c016d95fb0c1b0021e3c16d8004d67000014a793b6058a634866db6d1e97b980dd89b12ca0c07bb1b4f77b06185d360002c33426),(4,0x920220120020,0x1402d53001a8729368cd80b71e6026055978418e680009271ece337980606f4c736c00591bf461c5f21f2),(4,0x880280180080,0x4c0ea1ed604520d8351631d0c840055278000713f734004129ef54648d000fe9a30803ea1ccc60213b2000318bf543fd9600255f21c2),(4,0x901201101001,0xd8056f74740c0ed8b66ca06b2559789da14cccd11200a2fc005705e6627edc00425cec5d3dec000466fb9c731c771a),(4,0x911211111011,0x300948b000094742587ce7623e1e606db5461bc5b00f447605c20036e16c12c1e83f45a),(4,0x921221121021,0x1b00599ec4c3397000bdd1f748ca7804aedc8f4d8000f93d52325159800249e16f53e2790f1941b035d35c26dd2),(4,0x881281181081,0x40048ba098216383f0e21801890ff593b98b471d1d4c9b06d89a14c008666d1940ccbe62b021e79aa),(4,0x902202102002,0x136e8db371aaad865b412488e1d0aa800fd53bfd36dbe0f50c00ff70a6980400f86a0f86),(4,0x912212112012,0x2356cff2cc0028dd0930bf4dede1027ab404c02dcb08058206f93124830037a9d4085001da7f52),(4,0x922222122022,0xd842279eb40077e1ed8a6d94ebf3da0c3607e1e0010d7f867812d6de1002db4210b2347730c4290d6a068737a316),(4,0x882282182082,0x6c02ccfc000414d2cdb6d8be62c9fdb00056d7bc36ddb270c80050fe803231488046c002bbe806db56),(4,0x707207107007,0x308617b5f2a400008a5eecdbf1fda40001aabfe936ccc65b9e4068430a6c6b4c4d9a),(4,0x717217117017,0x30e5de002077e2646488dfb6c00a138000ef35016168fa00db018dc7d0126a64013e8b80005cbdca0c3a6),(4,0x727227127027,0xd0000d07dc908000615bf8f300ccd6e808a043e7e0009ab7f2f28004560f16d8091ded1086c00df6f7b186d87745a812),(4,0x777277177077,0xd9096255e9fbb48c02f93a5904067fe839d937e6c2b58c007af3505520d801047f56db000b9bfd2)]),(2172040,[(4,0x900200100000,0x6d02808e3994300653a13200b909fb6a20200a91a180003fef439182298b4e7db112d98fb1e901ecba1aa017fe7a3e9e),(4,0x910210110010,0x136e8c0ea3e5ec9f91b00922bbd5601dab081c262b3fce0db61c493d4f28001b8ffcc268a3d82),(4,0x920220120020,0x3650d868b0d92cb87e9ec29ab4600003cef950002cfaf5460008e8c000344ff8389cc000bf199f67e6c00fd1d1461927800849f76),(4,0x880280180080,0x36db218502981846e000511c801b64aa8273c726001b85fa90117304d803e287b1b950d36002219e82e),(4,0x901201101001,0x64da004a5d3d889d4e600062a9fdd435bdd0cb1ad7e002983e8e64669b0000ccbc1c506d1207d806),(4,0x911211111011,0x2180052fed46297c03f33fd561c33cdc7fed419326002d7cdee984717ec1980b6700135760060500798a),(4,0x921221121021,0x28300340e9063023a1250c1098e38de6001f08e77ca18006e9fec6d95fd32c00034ff425f33b0c932802),(4,0x881281181081,0x5006949d66c6115f75250071de6c6c131b4c00147b4546180006e9f626000109fe3cc03d0fb2480135b9f2),(4,0x902202102002,0x43cb9a9028f7800665d8a672ff47a244022ae870982fffc005d08fdb8483da3566d3495740402224f40a),(4,0x912212112012,0x10c52546722db24c66b1c00173e507a4dee009d75064303002e3ad660eb0268f8002011fc223018b700114b4711b0007c3fca),(4,0x922222122022,0x228056553a08db6698742600738c000216d1c436dd236c011d3d9988c85ca064c2d33c0028aec08d81e76de8b6),(4,0x882282182082,0x83df6005265bfd55267001d5f23a6ba1fe0069c9e911b04c07a6f0004fef426560f0c000ff0e74109f43766db297d866),(4,0x707207107007,0x480c4852bbe864930723201f755d431900b5b9a8804acc579a61014bdc360e2d980039b3a4a),(4,0x717217117017,0x1b00cb24f66db609a02ce11ed5b6cd84353600468bed11a06ecdb11373d8a),(4,0x727227127027,0x41159e00368fb13288bfafa14db7286c001026f14c4c61d24297c046990d536021380fba6c4ceb99a),(4,0x777277177077,0x1b01b4ff79b6e522b6af001d8743234d136c2fa49e806c068e5beac8c000eb1ec6c000b74faa)]),(2270344,[(4,0x500200100000,0x1606b17e886006a9ffa400051abdd6db6a9b7ae86db3ec7bf3c01769743208af5d41a2),(4,0x510210110010,0x62aa7c80000213f0180150fbfe9e6c8a834d1c8003a7f843fda0067e89fe20146fb2446d89a0dfa),(4,0x520220120020,0x430a9860900410bb003c374370a60508ed694d07ecdc708cd69e41139e2),(4,0x550250150050,0x34873686166da223000df7f726d8000c26f743f1a003f0d0cc492afb1496b812c7324bab95a),(4,0x501201101001,0x26c00062bbe8a001c81c803e6644c007eb60d6c86a86df91804a90c20544035ef7bf343de79002),(4,0x511211111011,0xc436c6dbc4c2c134000110f99865b62dd82b9395b68ccc8cfc008766bf56d5a),(4,0x521221121021,0x12c70010867b98226e4335301187d924e990d89fff2e82b6b2e0f4646133cae2b7474dda),(4,0x551251151051,0x1b72404fc7c000413d096d0147327414860a6fed922180346de41c4602692f40282a5ec736db86),(4,0x502202102002,0x40641f626d82b00eaec00837b0b1f9d90cd8c36125933a3b48117d8d1b230007c2cf16b060010ffd2),(4,0x512212112012,0x67bd192c13f19c8354db936003991f28800b22d34468a860020efe6740710c4e8e6),(4,0x522222122022,0xd805fdb4036c62ecfa7251cc094730606db94c303e9ef204321b6e8a001357dd4c9735d1da),(4,0x552252152052,0x1300228fd5366c200046df44db709b2130d79a3d4430023eebf0596e76),(4,0x505205105005,0xdbb3475939c86e52802b3dad002a5eca076d60d8d6147a31b00493ef74c26b6c366f6d8433ff47a),(4,0x515215115015,0xc5001024f5a6330169e8e08075f74264024737e94a0d1cd80186cfc4d82),(4,0x525225125025,0x142fb086ba4f8d485300b57a822236000c9bfeba2af5300176fa118443ec0154fbf636cdf9105db6003d7aff6),(4,0x555255155055,0x86c4c15c8e8d94de0dd28e8d36c00d8adf0646db20284eb90349b436d82)]),(2114696,[(4,0x400200100000,0x60aef9bbc81f281b74d800fe67ccdb05d4dba62609d7db4402169f689321f941a248f21ba6),(4,0x410210110010,0x36d969aa25a321f843366d90eb17280136c44247e4660258b87f2),(4,0x420220120020,0x23629804ee76019a85040ca8c68c000452e5708000221f6081fc028e97524dc8dc2),(4,0x440240140040,0x3006dcfcd590e83df8500146e7a24400021afea918e9c4c00727bb160c0d7df393014c23e8a8841ec00afafda),(4,0x401201101001,0xc012ab8c7a9fd29379f46dd433be8639fa80043fee56db04c3b1300369f9920a1fa),(4,0x411211111011,0x1507685fe45b68c1f5411682a60a9ae001e63460da6d59382169e00812cf609002f2784106038efb46),(4,0x421221121021,0x1b6c0004b1bcc200ac4e001047a9e0cffa1d1066b1d0188006dee1300aa37180dcdb6fd20020a30001a86c6a),(4,0x441241141041,0x13019f96c22d821bda6c4a81dc59dec03fda384d93fafca036612300594d1936008437db650d6),(4,0x402202102002,0x3607c13e236d936c22ea02ca0040588f6d526cdb05e07b069941920b2448d856),(4,0x412212112012,0x1c31b6bccd201c16fdf3e402615a1221b0461b8206da2402d95f5089f6ade86),(4,0x422222122022,0xd804d6d86420577ae0004cf1eae220fb7461f0da3f640426b0008e8e27306e53600048bf810d80ea946c52),(4,0x442242142042,0x37a1ce0c00e0556618e1184c01381d4d058efdc19601f7251c81250d9f21474741008e3f8001727d8d818a57b26),(4,0x404204104004,0x18141be0010345f4b6d93985d63464a0cd63ce88c0a66a6f418303f59e829b6d80407d192),(4,0x414214114014,0x190618d2c3a16c85ce83683d23000a4fd96c005e7f0cc0c09e2268e6c0cce7e16db36),(4,0x424224124024,0x21b726cacddf00024773b20474f001af3900486c01ec22f9a6db128035778014a3e8561c6bdb6369886721c2),(4,0x444244144044,0x683a3c86fc430736de22001088bf2b6db7736c045b74036c084b09a2a6d8adfa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g11ok : ∀ e ∈ c10g11, c10valid e = true := c10good c10g11
abbrev c10g12 : List ExplicitEntry := [(2098824,[(4,0x300200100000,0xa0da2db040f69e9c981a8e9002d816b0f4969805204e92c664ea0c16d83fbd41e36c08aff6dde),(4,0x310210110010,0xd0bdb60c86015e7635c506d9186c1935a184008432587ecb50669a16a0cc0070a5a6186dd2),(4,0x320220120020,0x40eb23000b99c6db2d27da1b2600092c5e6d137640920e860301365417f136dcb80f17c802),(4,0x330230130030,0x7031b15c2034c0142e809810503680d61dc5a0002ad7826c00443f6903908e0027fd864411d91b1006cda2a),(4,0x301201101001,0x1b60049d940c3003e03c0002d5fa7cc1eef4000115bc1fa6db64d817f226fa6a0054a6809b003b0f609802cdef96),(4,0x311211111011,0x740c7cec003edba43d41b6f135029ca1fd1468000531f641000b11b0ad0f911b0101b6c6001126c3a),(4,0x321221121021,0x8c01a2ad409b00ea5c00578e9509cafef160db6db388c48c1d8b6c5a10de18c21d418a),(4,0x331231131031,0xa04025801183a376d800443ee915bbc004f71ff0d82c59d0e918000ef47b36c1cba990d1cc81d541a6c5241b86),(4,0x302202102002,0x2001ad7e05000df7e94c28610012afed99b8410315c2e8328dbe6000782f3a4467c00cb5982981ad7a12),(4,0x312212112012,0x48ddc01169a2ac19ac79d36dda6c0041be8902ca7ba34c39af384401525edc61806398f3a),(4,0x322222122022,0x6d3f99374036db6dfa2c370110b8418203fd81e1dd3b06503def907ea36fc03745b00913b89800da390e9d05f3fe56),(4,0x332232132032,0x2809e1f4191366a41b00a5bf0180b75e479b01619d0a99a004d8037bcfc25df3003f77dba),(4,0x303203103003,0xdb785b9ed8e6d8173b4e3711b636644bc6600306e9019280409e6602403204600012774214000d140bfeea1e2),(4,0x313213113013,0x6db00963a18000725f064800017efe8c1b566c0006ade4906f633b0c4d092039a7800509a42e0440de6d82),(4,0x323223123023,0x51d68008f4bdc564f007b3d20e4c9efbd0dd64d66c01945ee16cb3556b01a6c022d7e4443fcd82),(4,0x333233133033,0x36c041da77a80718380034ee97980963600085f6c31b60df18e0001ed742443089b800d531d8d20726ae8d19400abf2ec05301b4e65002)]),(2197128,[(4,0x300200100000,0x20000b93fb36c105ff8f05098ff000d9b8936dd21e3740068117d4daa4da8336ced3f20e36d6a),(4,0x310210110010,0x4ca08168cdb6cd8d779b16200258d10159b60000e27e8e46d510db999bb7e9cc09b36),(4,0x320220120020,0x1b6dd6db326e6db264c045590db25c6750732686b426),(4,0x330230130030,0x1b6c374bbec31401293b0f460d8018ae00047fd02d60600a53dfa6d80c24600089ce4017140db7dd0fc8016f7e4088c182),(4,0x301201101001,0x6100fc861019f30231271ed80008d3e16d82881e5a326db5437a9a3d79b04121b06b6d40280f9a802),(4,0x311211111011,0x1812143a6904cf43748333a0006b9ff4508e8f470011583308720366be0009ac3f49b6001a0adf4f200b8a67c0d8ba61800fce3b026),(4,0x321221121021,0x2fffa00002caf4300f4f84029b7843a937b6e5326baf4669b76f236a7013949ea6),(4,0x331231131031,0x26cf4463841e6c508f98ca03421b1aafa86d316db18c28aba73e20000ac8f467223f60005eefc79b6cd2361030df986a),(4,0x302202102002,0x300edbdf1b5002d5ac7432227346e600fefb6ab66e7768c161e0bd23f40a6d800aa9fc6d82),(4,0x312212112012,0xc9539c011a4ddc6d3a38264383037d9fb6e9b3026d9219b6000293f6102dc780120f5036),(4,0x322222122022,0x19a1ff200004abfcbb10e98f65d1b001c15f80d3cb46d936db111b0009b6ff89eb029e00110e8e60f53f0005e7a81a),(4,0x332232132032,0x4001dafd3450281660443ed88e9f01d2f44b68774ff900040fe00378e8166d801016fd4b1180fef9ca),(4,0x303203103003,0x1665f28211b0dad768c5d8880453edfc05000266d8058c6ce01001f4700036fe84d0ebf9e502ac0425ba82a),(4,0x313213113013,0x42be430500b97c000122ffac437686d800b186fb3f201481c0028eb8d21b353013868c0d5a),(4,0x323223123023,0x1806d1fb543a6780138762807e9c0024eca03140c8012000db3ccf4622f800f12b404db0001c6bc5600e64c00060d8402e),(4,0x333233133033,0x1831ebdb15b1a705c82b50db72b6d8001bf7eba0aa00c000679a598b58be47980a0998005c2701b00c38c0004ffa32)]),(2168456,[(4,0x300200100000,0x1430001a51ea46c54c5b6de05b6d11b01b002c7ca0f4802b2cfa0d17c1c200003b5ff8db6d9a),(4,0x310210110010,0xdb66587af9e8148d9fcb07c118f000b7e3ed26db92d5340003e9fcac8c8d803fa7000162bb9e),(4,0x320220120020,0xd8d4214d79918003187abe4467d1b0000443f8d18205bf434db59541d86ef34e5e00696ba8722cf6d1b8367c8f7402),(4,0x330230130030,0x1131cc00031afd914000f6be2880005e7f6940c0009b77fa0818e6c587b7640a28fc00285f5024451646d92),(4,0x301201101001,0x1f17d1ab608d0ed1936cc1bf8dfda82a1bde743789854f5d4201cb3c00da0f7684368e07e3c05a5dbdba),(4,0x311211111011,0x1013ebd9bb0001f3fbf4d80064f7c186066cc94db62a0df1f50d32802),(4,0x321221121021,0x28a2ec7b444145d8f62212c07d9ef5b681075c00058fd1ae606a83906c6b574726d802114df931001700139fa1a),(4,0x331231131031,0x807a3f46ac1ac9ed1360143db444802ba3a5a23021619fba601871cffd3041c7000b93b0f5b6c628087c832),(4,0x302202102002,0x6123ec006c5a62db60001e37a3edb00324e330e13e8462a0b423653b2d7341408188385a7a21b934e1ba72),(4,0x312212112012,0x1b6c1a1b037ed41c240d7000fe54005596fd26dd1b001b675b36c000ef3e96d8006c0fb6),(4,0x322222122022,0x400410ef3609b0346a9b0165fb000100b463001f67c148c31a7d3d06e9bc79b000648df06c1092bc00040878a),(4,0x332232132032,0x40146de8136dd2601a8ec000493d00db6010da3c930db60e031ef431359c028c600041990e1156ed1924005f9fd92),(4,0x303203103003,0x36c3930ae94db0078a9de6986dd1180e16f7884cfb0dbe360036f7aa580005dcf7061a45ec12),(4,0x313213113013,0x4c0057dbff48153e5cddc84f980d2677c0de072886a1ac9346055f7608200029ef9b9b36aea77ac018b6f76),(4,0x323223123023,0xc1178f41aa1b729b6c03b9bfea82025283ec1d941b6c5cfc13d812536c37693d9e8017fdef8a4642ec07446),(4,0x333233133033,0x6db77b6c26321e688873d18024b9fc2806c3c866a650243607876b6c055ac0027d7626f843000284fc6)]),(2266760,[]),(2139784,[(4,0x300200100000,0x4183b00451f2069b6eb6c24ff99e854c55c4c00221ef3620293800368ba2a46b0966c01872d876),(4,0x310210110010,0x6d802abba23b07623c00125df869b6c3586afc6f230cf48ed747b0840447b3462e8036b8b79be3000a23c0006fff5360007a3fdde),(4,0x320220120020,0x6c044b13e6d8026f93dcbcd801413bdddb135cba7432292f761d2abe800022bdf68c0055347f15000e23f42a),(4,0x330230130030,0xbab01f8e6f846f1340fe7fc0012cfd353990cc19a4c0004fdeaec045de004c7df60a6db74a18590cfa2a),(4,0x301201101001,0x3600461f6a46cc23986e9e60e300001207fa9a8e7a12790f69060193709e06e60596be6a0e9e),(4,0x311211111011,0x280449a8001187cfbb4d8326c0c01f6bd218606db0490cafa09509916b801bf8d429f301fef0000c83c4605f41b2),(4,0x321221121021,0x10cd63801433e443358e101a281b06d67360d6c00713ec59b649398c000481d10283000bf47db11aa80018af8a),(4,0x331231131031,0x6065beda2c1df9ce9b00b8df000104f4564433e15d0c13683fe54e8a113fa0d92100012f7ea8059fe76),(4,0x302202102002,0x180806e0040e68e44376f230425e000ba3cd330ee506052ffe96201da33711803315fc0989cc49a2a),(4,0x312212112012,0x286d465ba36c8e9f980012fde6c805c9f4a4c03dd27a0cc81d2a9f6bc40207cc0008a5da60898f442),(4,0x322222122022,0x6d92d8c18dedbb446dc4360afb8f2b2600833af536048ac23c5e980098fde100017cfc2),(4,0x332232132032,0x182708e1011402f9082fc4d8c3d1debc00d77959b6100bccc0198212129f7434d87fda3cc0c6d9b00870684e),(4,0x303203103003,0x4001fb6c4330082b9fb6400a3cebc9a8036af6002007218b36265a56000118e9e6d8b3503d192c0fff77b46),(4,0x313213113013,0xd81a848fe6fc3347a1b25845da0000b3fea46c836e10364d02dfc0101f42b372f9002295ff5b0373b000c11a0a),(4,0x323223123023,0x1000960c00030c79bd3672801d8771faf61ac8e006a3da7a84376d80400fb4481ebcc006e9ca0248d82),(4,0x333233133033,0x31665e706307c9b6c4bd4b2e559010b298047fa0b401877800210ba3991b6d8db60022f7b76)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g12ok : ∀ e ∈ c10g12, c10valid e = true := c10good c10g12
abbrev c10g13 : List ExplicitEntry := [(2111112,[(4,0x300200100000,0xc36ada8624000690f64db6b50f3e0001b7b99218089723ed1cdb74a40047dd4fda7a33fbd8b6db46),(4,0x310210110010,0x802caf36244001b23e0cc684590fc9cfe001ce7faa6c136c68e300e0eb0012d5e5660cdaec303012a79032),(4,0x320220120020,0x6c05f1aea0437ee668436d1db60665bec928164034666c05c2f8000acba0d0c0cac1c700047e79cd80f0becde),(4,0x330230130030,0x1011cff000e4f6c60bb79060ceecf3b236893227e8fcdb6acdb622b89c009ffad36c01d87421b00316e9002),(4,0x301201101001,0x6c0011a7a9b23dcddd40594a0768a08ba4a8bb53035abc0002087d1b74c8c00888bdc0c00747c20e6),(4,0x311211111011,0x6c009c9f232832301e947639b6898d846800046d7f5600adefbb48d8003a57a2c390cf7ae),(4,0x321221121021,0x22051763a86910ce5a0d896300011dfdccd0362e630758020ff907a6c02b97a7a6d8a),(4,0x331231131031,0x2c0d800fa7c8c36000e8ff298009c8c000173ff88db0004ebef5e440a6883ff7800bc3e6edb39a879a1a),(4,0x302202102002,0xd80215bec6c00685fb64d818dff80006a1f80e6f1811c21b9827ec3414c3039b6d82),(4,0x312212112012,0x1a81da00c00128fb089b6c526259cd8007703d8b64f0738007087d8a60138f000315f20e76db179b00cd36f991b06),(4,0x322222122022,0x1cb5cc1b1b6488a048db6cd36011ae7f24c1be4c0aa39a24317461f47a),(4,0x332232132032,0x2057af800ea362d403fde000fd7ed42e6fb6831a41ab36082ecb42040db149800713e2a2188427426),(4,0x303203103003,0x323d0009fba08809ad761cb48300d44c000dbf9b0e80d8b3426eda4f608a1b7e88c5db006fda812),(4,0x313213113013,0x6dbd3003c97606c8f249a18003f468a6d836e1cefc3f8f8708204bfc5c8436c19847000492e8762b3700a4f9830b72f002dd578a),(4,0x323223123023,0x18206fa3b608b0ce87cc906db66906a88018fd800249692fa8ae411ddbc00091dcedf91b00200dfe5b6d800a4fdca),(4,0x333233133033,0xc0b5bdbc58903321ab9024e3db70fbb80b1bf402fe60156b4b2a0434c70002bcea069b62b302e494da036)]),(2209416,[(4,0x300200100000,0xc02a01ec585abe60dfa101169580014ff89980213ed3d300cbcc005c9d19b886c00208fa386a5b21b1301257d9a),(4,0x310210110010,0xc01ed7f7e4602b55b0ce665c800696b80005e5d2cdb6e5e280002a93f840c63ab7b769b7a6c3c0dfd00e),(4,0x320220120020,0x874b601c974c4da435cc020b736c03e7a6c1120db3936a4c6180232f3a),(4,0x330230130030,0xc806d8b306207c004e473fce6528996a14e66e49e7a608d8fb6f136c008ffa2cdb04f153c822),(4,0x301201101001,0x1b60005507924387817bd8930000fc2f3183602965ed1f20066ed7a9b00d9f7fa78bb1c05b9741b01356c02),(4,0x311211111011,0x2c0d8000636f267ad3001d5bf16cfba2c0046dc300d500089f4964300b27db37f36c00adcfe89b36),(4,0x321221121021,0x2004d03a354d536003299e040f3fa1b6461eb6d08483ade79312ee400738d18a),(4,0x331231131031,0xa0c278f4c208317d9d01093b61b6a8c2f60000cc9f466c2628b0fc4db0001ae7cbe198fd800e3fc829d86e7ba82a),(4,0x302202102002,0x6d802ddb7b04300048bf091800a93e46ca98c3b809100768fe8311be446d89b600010b7ca),(4,0x312212112012,0x603358e96619ac7484a1800245f96a026cbec920096773f06c00a113f3788d4378c86d82),(4,0x322222122022,0x64584c004ace15b0052dec4b8bb781083412323573234a77200518f789a8000dc39f4506d83ce4474a),(4,0x332232132032,0x8c0abfc8621463c9c886db4540003f5f148d8001fafeea002a8e6c13c407075d801180c486c12),(4,0x303203103003,0x2dee04a9cd8dbe4c3a97003fbe626db24808ebf6cc271fb6e18481b8368d02e01700092d740a),(4,0x313213113013,0x1b00a06ba08c0f2fe0010c2d1961c5f00449c62e4d00d015c81a28300074df15836d8a1830278093e46d80624fdd2),(4,0x323223123023,0x90168d489fcd9519b6ba8426012b6f4e36de311b55801bf7ec51280ad6ffdc66ff7a374e),(4,0x333233133033,0x6c00687fb3159cfa258effe01b3bd1023b4a1047cab0000a174c5b60551cf4366db268e80802ce0002aeea6)]),(2180744,[]),(2279048,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g13ok : ∀ e ∈ c10g13, c10valid e = true := c10good c10g13
set_option maxRecDepth 50000 in
def c10rows : List ExplicitEntry := (((c10g0 ++ (c10g1 ++ c10g2)) ++ ((c10g3 ++ c10g4) ++ (c10g5 ++ c10g6))) ++ ((c10g7 ++ (c10g8 ++ c10g9)) ++ ((c10g10 ++ c10g11) ++ (c10g12 ++ c10g13))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 19)
    (selected : c10mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1001010) : p ∈ ([] : List Nat) := by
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
      have hb₀ : (signature ((Nat.digits 10 p).take 1)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 1001010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 1001010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 1001010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 1001010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 1001010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 1001010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1001010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1001010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1001010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1001010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H2_R1_H1_R1.H1 := CryptPrime.PacketNew.excluded
