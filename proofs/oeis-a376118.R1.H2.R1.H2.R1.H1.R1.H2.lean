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
def c1pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (1001010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2211210))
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
    (hmod : (signature ((Nat.digits 10 p).take 1)).sum % 3 = 0)
    (hrange : 1001010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 2211210) : p ∈ ([] : List Nat) := by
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
def c2pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (1001010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2211210))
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
    (hmod : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 0)
    (hrange : 1001010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 2211210) : p ∈ ([] : List Nat) := by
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
def c3pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (1001010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2211210))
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
    (hmod : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 0)
    (hrange : 1001010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 2211210) : p ∈ ([] : List Nat) := by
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
def c4pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (1001010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2211210))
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
    (hmod : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 0)
    (hrange : 1001010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 2211210) : p ∈ ([] : List Nat) := by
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
def c5pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (1001010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2211210))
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
    (hmod : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 0)
    (hrange : 1001010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 2211210) : p ∈ ([] : List Nat) := by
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
def c6pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (1001010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2211210))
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
    (hmod : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 0)
    (hrange : 1001010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 2211210) : p ∈ ([] : List Nat) := by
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
def c7pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (1001010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2211210))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(2687104,[]),(2629760,[]),(2622592,[]),(2688640,[(1,0x0,0x30209faa6daa)]),(2631296,[(1,0x0,0x470a80368f9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(2392072,[]),(2363400,[]),(2375688,[(1,0x0,0x403b0fc961773dba)]),(2359816,[]),(2527752,[(1,0x0,0xa1aa9da)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(2540040,[(1,0x0,0xbfbc66d82)]),(2393608,[(1,0x0,0xdf112)]),(2364936,[(1,0x0,0x201b62e)]),(2463240,[(1,0x0,0x274f262)]),(2405896,[(1,0x0,0x11bb0c0de)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(2377224,[(1,0x0,0x10da098f08182)]),(2475528,[(1,0x0,0x4b4db76)]),(2527304,[(1,0x0,0x13a5800f17f2e)]),(2539592,[(1,0x0,0x31410325dd852)]),(2523720,[(1,0x0,0x10c0db2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(2396744,[]),(2409032,[(1,0x0,0xdb68614d07c2)]),(2507336,[(1,0x0,0x21013002)]),(2360904,[(1,0x0,0x2764802)]),(2459208,[(1,0x0,0x2c36dc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(2528840,[(1,0x0,0x1216b585a)]),(2373192,[(1,0x0,0x1411da)]),(2471496,[(1,0x0,0xd83b6d2c43e6)]),(2541128,[]),(2654344,[(1,0x0,0x2b2e8589ab742)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(2424968,[(1,0x0,0xabd9812c8cbaf72e)]),(2523272,[(1,0x0,0x351065026)]),(2625672,[(1,0x0,0x28187a25a)]),(2396296,[(1,0x0,0xc68066182)]),(2367624,[(1,0x0,0x36d1cdb2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(2637960,[(1,0x0,0x808dda)]),(2408584,[(1,0x0,0x36823d6)]),(2506888,[(1,0x0,0x13c981b06)]),(2622088,[(1,0x0,0x136ec16b2e886)]),(2392712,[(1,0x0,0x8cd941d2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(2364040,[(1,0x0,0x176fa4d4336)]),(2663048,[(1,0x0,0x1b336dca)]),(2433672,[(1,0x0,0xdb018d6)]),(2531976,[(1,0x0,0x13f2806)]),(2376328,[(1,0x0,0x62824da2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List ExplicitEntry := [(2360456,[(1,0x0,0x2120dbf09aa)]),(2688136,[(1,0x0,0x14187a46dba)]),(2659464,[(1,0x0,0xda1e9aec091404e)]),(2430088,[(1,0x0,0xc29c79e18ca7f1a)]),(2528392,[(1,0x0,0x870e80a19f6a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
abbrev c7g10 : List ExplicitEntry := [(2630792,[(1,0x0,0x1b330dabc80a)]),(2401416,[(1,0x0,0xd911a)]),(2671752,[(1,0x0,0x6d885042)]),(2442376,[(1,0x0,0x3684280a)]),(2540680,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g10ok : ∀ e ∈ c7g10, c7valid e = true := c7good c7g10
abbrev c7g11 : List ExplicitEntry := [(2655880,[(1,0x0,0x275d00c09ab6c6a)]),(2426504,[(1,0x0,0x30f461fa)]),(2524808,[]),(2627208,[(1,0x0,0x1831852)]),(2397832,[(1,0x0,0x1b74ab839f2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g11ok : ∀ e ∈ c7g11, c7valid e = true := c7good c7g11
abbrev c7g12 : List ExplicitEntry := [(2369160,[(1,0x0,0x6df9b16)]),(2467464,[(1,0x0,0x1647a3fd1d2)]),(2668168,[(1,0x0,0x3606daa)]),(2438792,[(1,0x0,0xd9878bf52)]),(2537096,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g12ok : ∀ e ∈ c7g12, c7valid e = true := c7good c7g12
abbrev c7g13 : List ExplicitEntry := [(2639496,[]),(2410120,[]),(2508424,[])]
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
    (hrange : 1001010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2211210) : p ∈ ([] : List Nat) := by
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
def c8pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (1001010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2211210))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(2687104,[(1,0x7,0x50ce15d0e2139aec1e2)]),(2629760,[(1,0x7,0x3fd90001f0ff9e61eaf3a)]),(2622592,[(1,0x7,0x35022fba709b76)]),(2688640,[(4,0x7320,0x61ae7ba686049e3f8430248fd0c67b2f33510c9d7a1c2)]),(2631296,[(4,0x7320,0x3509825739913002497c9bc530bb1e230d6f61022)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(2392072,[(1,0x7,0x237cd06dda)]),(2363400,[(1,0x7,0xa26d188a0025af43a)]),(2375688,[(4,0x7410,0x27af088c3cc92007f7a2060424c8ca00251f8623003b9f93a0dabcee96)]),(2359816,[(1,0x7,0x1c547fb468a1472)]),(2527752,[(4,0x7510,0x1b94683a026013573736c0b2bdfc843530db06a03b2b00458f41809c3f06)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(2540040,[(4,0x5410,0x281956d8634c9b5404a9cc9b003daf376db061ce39b54dda)]),(2393608,[(4,0x7310,0x1391206c51b609395b08b035de34c1b66a0ac103f1a)]),(2364936,[(4,0x7310,0x214e0369e41d6601af1a0b74e00679a1a0596e55430203d01b180a)]),(2463240,[(4,0x7310,0x805847d4c1a0f2a614f7852344a0141ade66050defc31410c2db5a4a)]),(2405896,[(4,0x7310,0x1a0dd1b248de1b04ca0ff4da11d6f2192407fb5fa6d80d98782)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(2377224,[(4,0x4310,0xe4fa060d9272996708094db2480307de49b2601aef02)]),(2475528,[(4,0x4310,0x3a0cf75cc31a284e62372e76233351e6d83e594c868c805027dc2)]),(2527304,[(4,0x7510,0x4da1b6aa86465b4fd1c266108919086cdd2)]),(2539592,[(4,0x5410,0x1b023609bb73ea390353486a810668e87506c08b042)]),(2523720,[(4,0x7510,0x15cda429054982db6c8e21cd9980b62fe2cdb7423a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(2396744,[(1,0x7,0x1941a9229a4a)]),(2409032,[(4,0x7410,0x868d418145f60e8378f6cc31cb4249b530911f7484a7d10c8182)]),(2507336,[(4,0x7410,0x6c9cd940d36cc62f80b2b63930048ef675e12e82886d87e39e2)]),(2360904,[(4,0x7310,0x8c0146f998374f20683a433071607b048f1ee624070e3dca)]),(2459208,[(4,0x7310,0x6dc2d80515e2cdba60529ed96c009c5f566dd9d04a6efb0eb222)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(2528840,[(4,0x5310,0xc13fe90394180ea3484c2dc34774026f7a052826cc3b6813d4346cb484a)]),(2373192,[(4,0x7310,0x304223a12db46626ec291b04d0301de07b8486d1a048be41220a)]),(2471496,[(4,0x7310,0x63675d4289068db7cb6a9f306ef3a2b437e8)]),(2541128,[]),(2654344,[(4,0x7210,0x51a302629b310c90bb76192c0c89a8121517dd362712752)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(2424968,[(4,0x7210,0xb3f30450093b083d304b1a82a8131a1d88c5a306c878ea160cd023856c3a)]),(2523272,[(4,0x5210,0x133126c59887c6c11a270344420cf22338e8a989b24f622c7e96)]),(2625672,[(4,0x7210,0x6d1604b1ed0136d986715c8293788a0e88dc246c0d8131f0a)]),(2396296,[(4,0x7210,0x318295e8099410d8ada4081c9e431500da79081810ee3d92)]),(2367624,[(4,0x7210,0x11845b79936a8e2fa01b709b6019cc79982d870016b69ce6297fe40161ec1980a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(2637960,[(4,0x4210,0x136311da7d8b1eceea0d9b628758400933283d788420a)]),(2408584,[(4,0x4210,0xdb00c03215cec602147b642181e83fd21c0d83127a024c0d88515edc2)]),(2506888,[(4,0x4210,0x10d4185c9e80b6d4c32222b55c2a1da81c9dea144822)]),(2622088,[(4,0x7210,0xdb2361a84d011337c0184744adb6cd08d0d0046c591b7302c8f452)]),(2392712,[(4,0x7210,0x8600a757c313379590c009b26d1b159dba391802c5688ba0e6fd0e856)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(2364040,[(4,0x7210,0x10df8803f3dec866580a23502191ba83143cee007f4ff10003e9f466da9a06dba)]),(2663048,[(4,0x7210,0x144350d4480d9a0c786fbcc03f5f34cd2f18006c5c061e32f6cf8)]),(2433672,[(4,0x7210,0xc4c05d087003af3e2c558b008a3d2cd6068f7fe40062aebd48)]),(2531976,[(4,0x5210,0xdb626db74c075a7ba323b3603091e46db544c8994394c245fa1a)]),(2376328,[(4,0x4210,0x11e8c52ec529bc120f44262836db0480563fb150dc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List ExplicitEntry := [(2360456,[(4,0x7210,0x46da9b09587435441d1fbd048a1805337ad91bb0cb3dce40742b9480be9980a)]),(2688136,[(4,0x7210,0x32ee9a4c73d8121005577f14dda2051edc241b666500283049e752)]),(2659464,[(4,0x7210,0x44ac2e6fb566d0c1fec586d9a1b25a392015f7ec8)]),(2430088,[(4,0x7210,0xd9b6f0d14c31ced0726dbe2e4f906dd40776f62400b6ff08)]),(2528392,[(4,0x5210,0x6844d59d2941b7a28314db50d3b982db64edca)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
abbrev c8g10 : List ExplicitEntry := [(2630792,[(4,0x7210,0x6dc9a6723010dc29823a36c51bc648395d876192)]),(2401416,[(4,0x7210,0x8192b953007d9f74a3132b86bd2534465825e8608)]),(2671752,[(4,0x4210,0x1b604768c03a1b24c37052cd4293f6)]),(2442376,[(4,0x4210,0x3022ee73010163bbe8891acd30c0fc79a6b2429d1846853f90ff74bcd4268e01f6f412)]),(2540680,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g10ok : ∀ e ∈ c8g10, c8valid e = true := c8good c8g10
abbrev c8g11 : List ExplicitEntry := [(2655880,[(4,0x3210,0x122998324801c50824113623cfe82b74a6c500154ed1ea)]),(2426504,[(4,0x3210,0xfdba1c62128390d79ee1b47c174399429a821ad484f82072)]),(2524808,[]),(2627208,[(4,0x3210,0x36db413ef61ca401533464830ec3b364c99779828bf00275f94da3a0098fa2a)]),(2397832,[(4,0x3210,0x1407f87ac0c1343ee531c9ee803016afc150c502147a2120501a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g11ok : ∀ e ∈ c8g11, c8valid e = true := c8good c8g11
abbrev c8g12 : List ExplicitEntry := [(2369160,[(4,0x3210,0x4db70404c17a53073b3e230c239d33d8ee86808d3444a19180445b82a)]),(2467464,[(4,0x3210,0x18c40e88d8183ef6ae4e200de1bf50a6fa326db37cdb7491e2)]),(2668168,[(4,0x3210,0x1b6ed9419986c05014dcb6c88820626d82)]),(2438792,[(4,0x3210,0xd801b7f90fb3d824dd0555d8969b705cfd4a840a0c32)]),(2537096,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g12ok : ∀ e ∈ c8g12, c8valid e = true := c8good c8g12
abbrev c8g13 : List ExplicitEntry := [(2639496,[]),(2410120,[]),(2508424,[])]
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
    (hrange : 1001010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2211210) : p ∈ ([] : List Nat) := by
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
def c9pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (1001010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2211210))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(2687104,[(4,0x27078280,0x1b24ee747b14005c5bda26db6c40905fb34d903b62e530052e9f14c05bf17cd40bacf004cfda62),(2,0x8777,0x19fb939d46001facf748c05971f81b0027bf92)]),(2629760,[(4,0x27078280,0x141b253600078de29b049872f046ada32621a74406b27c69b6e1c782f98a),(2,0x8777,0x26c0242bfa98503ec000d3de2915fe60c834c9eda2)]),(2622592,[(4,0x27078280,0x1096ddc0038d5a51a012ca3a7bdb6c00d1e3f493cde001757cb6c14bf7982010017db64c98a7cdc88dc2),(2,0x8777,0x36124561e0b0d800ce0fa20f3190e0db0e20f9792)]),(2688640,[(4,0x80302000,0x143001faf78980003637aa401b28bc4c063dedd1674c8000841e643e3801279fccdb60001157fb508c379d981a),(4,0x82322202,0x2003daf9a6000bdff462d43803d1f08500016ffe218300489bc080b16c8fd660419e2350d8a),(4,0x83332303,0x1200385fd4ed376846780118605b980baa87ea6c0019e7c2d818aa30001e63b1fca61c00d259ee20072407ea),(4,0x77372707,0x1840fe654e10cd4d8774c16db966d800a92f724007a6f6c930bcfe536d8a)]),(2631296,[(4,0x80302000,0x302273dae8006fba84b4d8001067d8d8004eef82100598ef726673b0ddb6c2adbcd14db000159782),(4,0x82322202,0x1b6f1c410f6003d0f8a23d4dfaa0dc9c37bd41107c000c6de6cd8208f7b04006cabf16),(4,0x83332303,0x1b6745c7798c48cde43046061cd7278a1a1e8c4db061a36f04c226afdaa6464ebe74e),(4,0x77372707,0xdbf123eb5b011fe3f6e6c01675ea98084d87aa6c006427f6625a3005dcef4c15aeeffe9336)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(2392072,[(4,0x17078180,0x1b6f041469347cc7006abd4fa1f4e8c00b5dfc931a980629f6060eeda53882d2dc0142dd8f4e279a2),(2,0x8777,0x26e0db72a66257e43023612dc4dfa6)]),(2363400,[(4,0x17078180,0x80dbc26c104b4fdcb1163ed1a553000131fd28db76a86daad044fcbed04a),(2,0x8777,0x28042fcd823040ef625141b0300ac1a02)]),(2375688,[(4,0x80401000,0x2803a4bc8a86f9301bb784db5d6625c6c8d8018c3ccd8416d38136db602001fffdf87e),(4,0x81411101,0x1225b0761b72029802377f89fb48536c1e61e089a3b44e35a832b11a003e6f6ae),(4,0x84441404,0x97190dd6c12ed7f9a6d800bcbed8db001737f448da1b66e0802bc2710c029d6702),(4,0x77471707,0x1324569ee455af0047fee97d36000c13bc52011a780125f85300fd7fc2a000138fc56c4d7d709b6d82)]),(2359816,[(4,0x17078180,0xd8007ebedd36e5893ee0123190dd37a986aad1b35001a5afc3236c00275fee61b65cd92),(2,0x8777,0x24a9b68c46c1740cfa5c5a4a)]),(2527752,[(4,0x80501000,0x1433176f906e98cc89c83158fae8c9cd213d4c2e47b0dd2),(4,0x81511101,0x9b60d98d4c5821e00076da6926a8be990c001eade2230024afbb6406e76103d36038273a),(4,0x85551505,0x8cb03030425c8cd8037bd792c5b6cb919b72017550ec51b6e9986d191370118f1a),(4,0x77571707,0x340db5283004f7f04843f66da330d17f7eb03f37800167e94f8963b004df2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(2540040,[(4,0x50401000,0x3644e9ad0130061f793330c5e41b2a0be3113a5a6dc1334224e6ab21a),(4,0x51411101,0x58fc13297c86db8530426c2edd0217736692a1f29b6ca6d91812),(4,0x54441404,0x1b6cd40357b8003f5ce983c5fb646d8a9804d5f918234bdba64de7d821b4973d6),(4,0x55451505,0x202a97c02aec86cd1d6301fae30691b84db410d8001fdf54d804c7b14b6dca)]),(2393608,[(4,0x80301000,0x6000acffa11b76600f8d3c4430357a5885fce8c143fdb0646e48dda),(4,0x81311101,0x8c049dee161801a6db66a00362e8a530002c6f92a18280746e000dfda30c0a),(4,0x83331303,0x6db15b6acdb3c66b0039b569cca01a2c741b98c5ff4736ce6615204103e8c6),(4,0x77371707,0x36cc86e4c05d4bb054c5f07c0023a7b0d3b9b7c88dc88f13600813c8d93a591f4a)]),(2364936,[(4,0x80301000,0x9bbb60c756f62f984d0aedb46000cf7e4a0538e8f136d1cdb6002264f87912a),(4,0x81311101,0x36031bfa5400abdec8100338be000bc6ea689e261be5280764d5d856231c8706d9a),(4,0x83331303,0x21805867faa81d87b1ccc270f00052fe46c0f56e8748d03806cdcc23002eafc441853600b37f46),(4,0x77371707,0x8003509f221b545cb981120c936db076c243f5a43c8563006)]),(2463240,[(4,0x80301000,0x40b47ec30167ea0a98946bd102bcfb62e619886b906d0d93bde9b437c61567076),(4,0x81311101,0x36d8a30f993b111a75b49841a9b014bce7a11b4a5d87430800ccb3012367d418a),(4,0x83331303,0x400cab70399fff45713502b2300420c8686d800301fea60e9b801bee43d0805e018a7f83168472134dd182),(4,0x77371707,0x2314c0448df1732009320d20e7a026af002d77026dba219cfb0009fb49798159fbd830d7a12)]),(2405896,[(4,0x80301000,0xd80c9b5a10a0db049b8286000ecafa4c5d658016e3d08c06e0fd9a6d8183f5edc89bdfe),(4,0x81311101,0x1b6000e6be06db14db736d8a10de9913dddac7ece005b7c000829f85022217d9a),(4,0x83331303,0x104ae79b98600097bf5981ff8e40821bc4da6083042ec32df7b36dc8b27d41ea),(4,0x77371707,0x286db0035cf6846c00463f686b9b0e16db762370b628a0d486e7702)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(2377224,[(4,0x40301000,0xd49747c610cc789920d8007e3c8db0016f7e1900648f6a0fa1e00755ea960c4c92f61dc89e1df4a),(4,0x41311101,0x7dbd83131f91e00298760893031e2eb9da210f4376c04f85ec111b0660022927d2),(4,0x43331303,0x99a731680a88f72cd01ddd3e8088019ffb64801814f46c4467e34906e88661dcd92),(4,0x44341404,0x1001fdfe5886a84000dffe4b6474d000c57c0d426dbbb60042c7c2)]),(2475528,[(4,0x40301000,0x4daadb6ae6db83416b16be8168452dc00204e8d402cc47b24c5bda7043b9d2),(4,0x41311101,0xc00963a08821fba14cdbfb37901021451ec0419800407d49a24506003947c938227ad6c1a),(4,0x43331303,0x1a7f221264a3c04dca981dacb474c75e002e5f15403f239c8865e8f768e9a90bb00173330336d46d456c22),(4,0x44341404,0x2180bcf800366e66dd213878042977ad2e3b0c92807b9f404210172bcdb6d59e2)]),(2527304,[(4,0x80501000,0x6c2d24a802429c83f44e1a36d981000179bf488c001337e1364d86ac684b6881e3f52),(4,0x81511101,0x61b0ea2bb4a30b57db6cd3011912f2300481a3566df9b6ec2120e03e7d1b68e),(4,0x85551505,0x1b7c9b24a075780cfc79b766c00b69f34a6fe00d53e7630c002ef7d49ba),(4,0x77571707,0x11b7086cd36f821e31803b0fbf106015017f3ce42997436)]),(2539592,[(4,0x50401000,0x11b7850c936e565094c3cbfd850d9bc8db26db26),(4,0x51411101,0x61881d41d4ffe02fde6e91e80333468409c0120b47421b9500ed3d15cdb62b0c02107705a),(4,0x54441404,0x50e25ee876166688c10140d434d80e70e88118b4c00fd1ee78b73d61072),(4,0x55451505,0x5076443c80a6d930e4ec0b981fde42921634002c47b1b01b22c0da8293c20f6)]),(2523720,[(4,0x80501000,0x4db6c23c46bbd0000893e8d80b27e8d543407878007fff3ac25af35661a041003541a02),(4,0x81511101,0x4c83cef6c927a4d5270ce86d99a7a9b4f59d8006d5fa19d821fbedf2),(4,0x85551505,0x100120fd446a110d019241ffc81b2d8343f60a60b2da3f4576e359002),(4,0x77571707,0x30d8b6158ada4b22231e0d09a7aa600bb741365b025a3a6c04d5a41905f34d6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(2396744,[(4,0x17078180,0x82119054d061fc0025ed6085a40130ce430c0030c6606ec140d36f0c103a),(2,0x8777,0x190d284b241805d5cdb36)]),(2409032,[(4,0x80401000,0x15d17a1b0433623120127f1fd66c1536f6cd457fb87b1340d92db02f78efda),(4,0x81411101,0x402020a48ea089b68a01b7068c917b50666c0f9affb56d001a0ec33415a),(4,0x84441404,0x6d913c7286c4c186ff72a86d442804c00b6ff26dc2),(4,0x77471707,0x300b3f90a5b6e53240a4db869b36c3480e8566db23284a)]),(2507336,[(4,0x80401000,0x1b6cc98f91ae40542c23600768ba21e2e849d149b72ca830c0029fec03a502ac18a),(4,0x81411101,0x9b7463152e7c9807897b464008abdf365dfbc01700e8b7368cdb0015cfc96d92),(4,0x84441404,0x40642bd93061568ccdb6e6c0334f5f466d8b6dba4c60f98010fe80e),(4,0x77471707,0x10cd619a9ecd3285931660270e8b50db2480929d1c9b36)]),(2360904,[(4,0x80301000,0x100a5ef646ca802f3609007a1140146ba22841a6f786db540fc6430730113fdaa),(4,0x81311101,0x30df11b7e9875530013af3311da6da2c1813db1c943c0c5fa1a2),(4,0x83331303,0x880ae906e8146404d4b6c31d9ed01a1df380014eafa26ca000acff46c30e72cf52),(4,0x77371707,0x3194fe9c081ac1136d44b31a0a6d8900d71c2035b26bae82506c013ebe6e)]),(2459208,[(4,0x80301000,0x141895843d0511931885fb7622ff36acc1ec1b41c68372998448339c2),(4,0x81311101,0x11b72c1c21a05a18865045307853de658105de00441e827b41861f6680d0012a79002),(4,0x83331303,0x46dca0d01ad0606d39d8281b5501a27db34325f2af40a306db71430d192),(4,0x77371707,0x20d46a00e16afa8621103d5a2e469bf664c36dd50da1b000fd7aa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(2528840,[(4,0x50301000,0x16086c0124e82a20a6f132325159000db3e598641d0d5203c86ce),(4,0x51311101,0xd80792d8050db8433c6010668c8b54e845436a60612ec0936db183ca680e),(4,0x53331303,0x18290efb4442fec1bb48d2d00003f1eaec1e76504b8800bd2f03030ff74e6cdf6f73536cc3779d1b57e),(4,0x55351505,0x207b47020160994049b6edb012a6c1ad06db938cc05af6c13109f820600675f16)]),(2373192,[(4,0x80301000,0x1b6e8577a4a402d71b0e9436f93694236000e2750938305896c7255db0c96d92),(4,0x81311101,0xc366a3da2cfdd43912a1c03b8bb022845b629ac35a19b600bcfaf373034cbf6e0c618e),(4,0x83331303,0x1b78b2326600672f64fbad18336c002887822d876809301223a026977006ae744a),(4,0x77371707,0x190c6727c85a6d80e93ba20d73b014db40abdd0c99b68b0a03fa2a)]),(2471496,[(4,0x80301000,0x80131e50404344c36ffc0218cffde42462b816ae8a9801206a089b6c8db9a4ba32),(4,0x81311101,0x1b6e4c406de8f66db470a53474d800f27f90eab60989a059c1f1caf402725ec62),(4,0x83331303,0x36d89b6daa4425bc8e8300213f149a090009f6d1d3012c7b710db96),(4,0x77371707,0x346a9bcba4a8daa6d21ad03a6de00266fea46860c3444704583a)]),(2541128,[]),(2654344,[(4,0x80201000,0x155f0565375b106dee5b0e9b002927e28c79b44d8089fbf26c0a93d49b516a202),(4,0x81211101,0x14001257e991c26c2955e361d61525d0cc2002e4e25852f60065bdcb6c102234fe43a6),(4,0x82221202,0xd801c81e0682b019b1088dbe005b3e86c007ddf04c2c9cfd88c621d7ef003322fbb4007597f6e),(4,0x77271707,0x36e072bd18012c7b220306b9ea6e136e9b6c00b7fc1201b36c49b64e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(2424968,[(4,0x80201000,0x18103e9830414d89c55e849b14d87ea8b8c61d260eec026df2),(4,0x81211101,0x8184ce7e410b185cbd02c400040fe493f9a374b6c008c0ff7302f51e00034f79b40e2cdc862090f6006),(4,0x82221202,0x260cebae80b088cb424c48478bde187e0234d0d20738e76c870a86c0d8d9402502802),(4,0x77271707,0x21833553000b33c160c3a2036ab90010c19e517f26d80036079b4dea)]),(2523272,[(4,0x50201000,0xdb00576f26125721b162836c44d1d36dd9b185a61b600bcff0d4a),(4,0x51211101,0x52bba383184ebf40a91b6c4c05c33e48206c0c8da33680de21cc204321a),(4,0x52221202,0x644131fc14e58e829b6d8930deaed894da9f8a3624d913f9ec4a6db7651d3a0a),(4,0x55251505,0x136d96c2b35bd0546126c306c1a1fdda5064611c3186c8dba6)]),(2625672,[(4,0x80201000,0x36029e0af230577d2f9b4832142fb002ed6f74d9c682c0035f7a49b002933d136000ba3d590d9a),(4,0x81211101,0x60123dbd4d80a3f9e84c1b0f46d4ca98b80139ae6ac903702256e36d0908c09680d00a07a),(4,0x82221202,0x1313d800a9cf8840007ebd50ffda00011ffc917b4017278002a4f42201a0fb02bd399b01147dee801a0f82),(4,0x77271707,0xc70df443609b699a35008aa9cda0fc3400ae8fba6c21fe6c42800105affa)]),(2396296,[(4,0x80201000,0x6c3fb1e71899a9b55d052809c21e14776d41b849e1b20b4d9814bb8ad884c5b8f170a),(4,0x81211101,0x6d9182877ddb2349daba009204ca49360536406d879a02d9b4d22e84670a3cdb6886d92),(4,0x82221202,0x141be5b6402a8ced84d109b62b10c4c6d738001817c99829be0046390daa862124ee76),(4,0x77271707,0x4025fba1460e39aa4cdf3000135bc4b3fd16e10d92604cfcc08b6de9b0012fdfee)]),(2367624,[(4,0x80201000,0x4d20197bc400581a1b36058f7b6211110c09c33a04fb643166db038d8fa62e40942639e2),(4,0x81211101,0x4c00e073e0e97803b56808441d12bc84186db5646ec695e41ab36fcdb86),(4,0x82221202,0x1fdc868627ab9ab10db7c60491d419240ab2c013f3b122edc80032dfb6460bde82f45cd53e53f0a),(4,0x77271707,0x61b37841850001427b26d3b000d7df6460062fe08e25c862d0db649e6ea04a192)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(2637960,[(4,0x40201000,0x1b630e08033846fa421b6262a4001f04ff36d9a62166a0001533c50172762),(4,0x41211101,0x8db9834ae8c991800685e4e6a1c30cccc0329361d21b00243de6da050568363efa1762),(4,0x42221202,0x436dd46c1f36098f3424ef388092c1b9ea72046061c6501240105af82c16759201a),(4,0x44241404,0x42067ce694fb01daff6ceb1cd4c6a0460cfaf20689e932838db67e799a47cacd8a)]),(2408584,[(4,0x40201000,0x1b62607643a5a6036af7834300207f24917d06ecc04d27443236007ebe49422),(4,0x41211101,0x4609ee0d1e290062bac0a20181dc20043087db236d8221802573f464e53ea80e5e),(4,0x42221202,0x28617416001ae721419f1be6c3a6c06aa6e84e803477ed480f4709b94c0727ed834054bf4d6),(4,0x44241404,0x1b00373bdd617b3a80a2173a3176d820400276690800c50fd26db10e6f992)]),(2506888,[(4,0x40201000,0x13573336e99b003f0bf2c809b2b959003f1c80886db26d43136df2),(4,0x41211101,0x181e1e350e2804361e81421b6c8506c13812c95cc8c01a5bf5c9161c5f426),(4,0x42221202,0x6dbb30168474ad80cccc2074b27fb74cdb7322700474d05fa0461f60918a),(4,0x44241404,0x43623c8cea0a21dd801fed013660c8c10e4de4069b6a62be9e6a98c7571180c93dca)]),(2622088,[(4,0x80201000,0xd8092ee3001b0c185ca064d807133000146ea0260bf746c5e618050e9feed9e3016668ed1832591a),(4,0x81211101,0x9d9cdbb6080911b6c96db21a173706c030dc7eb0c8dc01e37214b40fb6c3a),(4,0x82221202,0x310cebb450022a0fdd36d4db6d5101737003c6e84101f7ffee920836f8006bbd0e6018dff41ae),(4,0x77271707,0x344aa600248f22315d013078be834dc336d13001f43e585000cfcdee4403c965012)]),(2392712,[(4,0x80201000,0xc0b27d8c23e440098fa490ffa7cfd12efb4517c6ca24b0042ed04c1189f422),(4,0x81211101,0x343cce3504115a404362bf61000306f65006863ea9b37a7a6db50c1f2),(4,0x82221202,0x9b244327360627aff9136c19b6f5b110ee005a5e8ed4342f9da2a86dea),(4,0x77271707,0x236cca0d9261631fb64b6c5c61b60500413b981bf82a8d1c9924b1c82a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(2364040,[(4,0x80201000,0x147b21bb53c4c8c880e00b574a2301a8a0f6736c1637390e300e951ffa),(4,0x81211101,0x2819b63f7d799cc08fcfbb36c9b6974fe61ea08f20d130227e83112a),(4,0x82221202,0x30819bf0e8519064344b22c047fd0f0c2e27372860da280ad90e11281613e9d1aa1b86),(4,0x77271707,0x95fb069a6f866849ac152c072f674a9aa60bea0d18844ec374c36db52300e351e0e)]),(2663048,[(4,0x80201000,0x10026a742a4008a1fe39b6c8c2bb746210da88938d983bcd08d8203baf8a),(4,0x81211101,0xc1b6f08405364845eeb4d80a88af7c9b600024ef148045179eada0033ef73401775ec72),(4,0x82221202,0x1129a1ec09b981d20059417928c53662c9bb4a1bf5880e7800f03d8b6),(4,0x77271707,0xa1b6c6c04fbc00245f4093802353a12a1d33014c791436c81028030d8a)]),(2433672,[(4,0x80201000,0xa030211b8622968d921c39bd806a21a11da2bd036c13634b2ba51b60008c7dfa),(4,0x81211101,0x26cd4c98e7e98349b9b6acacb8039f71b0bab801674f436c00517bc5241b60d41b63dfa4391e),(4,0x82221202,0x89bbdb18a0428cc11cd80fcccbe0734f9b326c6c2064de26510d11086e8ca4ccc003b9e36),(4,0x77271707,0x1b64f7567318b8676116d9029360936002cb3f691ead1da4d91b6d8a)]),(2531976,[(4,0x50201000,0x9bd7b64810247b62c434009b0a0e5da81036891412306c8c0686c315a),(4,0x51211101,0x405d80336b88d880f03d0c2261ecdbbcac8d27e9c903d30184b6a0e46af36cdc8d81b70e),(4,0x52221202,0x32576d34830e01257414d8366b8005e1e40801894ec2a3eef8039d749803eacfb66d8340700236eb0011b222),(4,0x55251505,0xd95f00498ba048009c9fe69b002f99f84c3789a71693b0d107ebc00aedf691aa)]),(2376328,[(4,0x40201000,0x11b85b0044fff5315fa2dc85cfa003c97934db70c181f76fb0ccdb6a616e58027af6a),(4,0x41211101,0xabd90c0157fe210dd10d8001fafc20b1fcd6064801be7de98410ca0c741eff6c305b70e),(4,0x42221202,0x1802e7f33005297f2909ab3002f3ec4211ffb6e5a106700509a1080acfe00aa0e82985293c8698126bd82),(4,0x44241404,0x19855b3080e8c820065bf4166280d1104c5b5ca4f59b94c36daa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List ExplicitEntry := [(2360456,[(4,0x80201000,0xcf86f9c9b62d5e7a13960824f9b8000d55c04221f20016a3ccd803e4e8d48df3202),(4,0x81211101,0x6c0cd733073016afb04880c005267c2515a360980bdb324055834cbcc1b2481886daa),(4,0x82221202,0x1b6db111b674545b769b01a34d8266a01c47db0028aca0b53036f9dc1b86),(4,0x77271707,0xc41cf80041bee8c00883d6cdb66236d1f9b6d891b6dca411abd0cca1aa)]),(2688136,[(4,0x80201000,0xd9bb56bb162c6fc00f7268e98241e00617a82a769ed884801787df0aafdb6d9140c062bb40060055ac003aad806),(4,0x81211101,0x18125a7402c254384048803ddc00469b08b0dcd80231cc0d8483d1a8801273a02d004113b1d0301e3d8772),(4,0x82221202,0x8e0d8060cfd536d08ddb50c1095f8936a980295deca19816),(4,0x77271707,0x4a6f045141f4361efd5d827d98366005dbe4581cf39402c436de8861991a6c3b236d45bbf007e8e76)]),(2659464,[(4,0x80201000,0x21d980c95ec1cc3263801163c803312126bce94395b24dc0894ef102c9f6d92),(4,0x81211101,0x1017cbedf9b0020b1e0980b579818d807cd5ec991446d9b37ab6c03adf42),(4,0x82221202,0x1b6e4db1926b4266d85a41fe5104966db76886768409c2ada267c9deb60032df62e),(4,0x77271707,0xd804707c9893ee41d26db7460dfde00439f9ba6c0c0270f30a4db236da2)]),(2430088,[(4,0x80201000,0x6c0284f6840843fa588094bc005a8e836c1880707d089b00842cf921d578051bcf44523680005bfedc8400287fb2),(4,0x81211101,0x11b6eb278d3b10301b74963e68cda7070a75e5dc8866b6dbe6),(4,0x82221202,0x360b58223fba005fa7b3231b89decc0538cd48b44274e354f00a53239ed8399bc85a),(4,0x77271707,0x54ab46465cb1d2530221fd2040ef99e21b6db02002c87e2c40169e60adae036)]),(2528392,[(4,0x50201000,0xc3302642135ad09a86db1b0010279336014c7886000dae7a221802557b1484ce3df432),(4,0x51211101,0x30091be710c418b99a6054db624dbd66c1c080a7ba4d7361165f5cec4a),(4,0x52221202,0x79da0acc026299ce9260a17a0d8d0355b6d8ab418c0ce814a00004bdeae),(4,0x55251505,0x181c26c332364c47aec10d9bc68ee0f4580466d75000042de0cdb35820fb762)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
abbrev c9g10 : List ExplicitEntry := [(2630792,[(4,0x80201000,0x40aa379590c01549fc9b0d2f2f4e3487a10db362122a4f803f468418db982),(4,0x81211101,0x6db3364c53f28096157b9b85b6000e4fd1370620ab4c580ba34f4923d00004e3fa5b61d36c2046),(4,0x82221202,0x1324919e881b9180254d6006401159ed480a71c00293e34d81c4868a9ec6df6dcea0c9d600234e7a602fa7d002),(4,0x77271707,0x136d80955a8394c552f9cdbd45e8bb0934822604e0fbccc3191c83a6)]),(2401416,[(4,0x80201000,0x275c800212ff30833dea6c06834d843032d6107a6c008f4bd0a210d3c0e8ec4004e1a879356),(4,0x81211101,0x6fde8a9a5d613a536db327fd1b044320e8abb74688c475abd0cc602abbdfe448386),(4,0x82221202,0x369d481a3c49abe8220306297c1e40450f30f5b05ff71e89b6e8c2a7ec1a),(4,0x77271707,0x2f9e530d3f8014573a42eb3e8476c09d57443360228e3c47d4300eee7422407449e4266e)]),(2671752,[(4,0x40201000,0x13436c0362c9009193743476d925025f3600275e4401bc53c930d90b16da79326),(4,0x41211101,0x36eddb600411f14c23f5760e6c0e7bea1c9809e1ec30c327000bc3d491b7046dba),(4,0x42221202,0x497f3669180298fd26d815c93a420067b0f04c1d46924c00683ed13584086d82),(4,0x44241404,0x9b68400671f65376a6d936dba861332f6a9b00a7bc4b8c5127992)]),(2442376,[(4,0x40201000,0xcb387cd8466cd89d85e336277e4742a6db001091ead8983bdaa10dd6db2),(4,0x41211101,0x64054001946f24c010a3e8b6c19b72b67e9ddc822827c0e4289fb0d92),(4,0x42221202,0x30bf804deb84db0b0193ea4c67e5d14f0ea38de46e1b6d110001443f93001bf792),(4,0x44241404,0xc5fbba4c13eb404c22ecf628071fedd26db048c588c4db600a19fca)]),(2540680,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g10ok : ∀ e ∈ c9g10, c9valid e = true := c9good c9g10
abbrev c9g11 : List ExplicitEntry := [(2655880,[(4,0x30201000,0x6db56db3afa63a2265033defdb9461b5490013c7d891bf4da6360216dfaa),(4,0x31211101,0x400fefea61bbfef5b0a3dcdf8ffaf375b6246c98caba1bd687795742),(4,0x32221202,0xe6c3575a8188c930017d3f8db7a91b6c0db6531822c5e23004a3f422),(4,0x33231303,0x98c4b57850c83300002bbf776560bed44360c393b53601927b7461bf7820308918a)]),(2426504,[(4,0x30201000,0xdb2260cdb64b0db70c8db6461b157b866dd320de2),(4,0x31211101,0x6cd81dd181ad5b0188f3f9ba362ca69e96a02e58f01b6e5a00b9fd8a85990d82),(4,0x32221202,0x189b58ec2109faf840a9804560fa4860055ef14d036d88820bff9f3a45039903a54023d740a),(4,0x33231303,0x6db66231a09dea4db6e46d8210c66350388db68e6152ad868a364e)]),(2524808,[]),(2627208,[(4,0x30201000,0x118ce65b8d0acf7423303b30f6981481f7890b728536d9b11b036d8a),(4,0x31211101,0x1024c7f1246da3a6e8d31430766c302b9b6e6219a),(4,0x32221202,0x8c488bb0808c172ff473103d91800eaf41365025045ff00041be4fb602211ec4da80bb443a391000124f8a),(4,0x33231303,0x3615ee7e9e61a3be4314c152def8275a1a3a66db9736a9940946dca)]),(2397832,[(4,0x30201000,0x20dd41d1b2026c03440f91191d13eb802cce436904446dd1a809c271a22),(4,0x31211101,0x4014fbea0cb30095a33b0066087f638c3709400773b0c6db60d81de88918c307b17a386),(4,0x32221202,0x2251f3f41a60eb1c866439496c35793044a2ba62e3c1d9d4010a06fd90007716c32),(4,0x33231303,0x30b5ab94024d0d4e3d351674c028eb5034e923003701ee4abe035568f9fe68ba7068c21402)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g11ok : ∀ e ∈ c9g11, c9valid e = true := c9good c9g11
abbrev c9g12 : List ExplicitEntry := [(2369160,[(4,0x30201000,0x1b60fe6c1f030603f72f248a065a3001fde5610d8120dda6dbc236d92),(4,0x31211101,0x6d91b03947a01f1191b603899d0291bf22222180118fc1b2dbfba12),(4,0x32221202,0x130477d8210dd93656437697279cb1018bf61a1b0632cd86a89a3cc94dbb6),(4,0x33231303,0x20026b3ea68180a93ef11606d548126df1b709860008ffc1a013ebb41ce)]),(2467464,[(4,0x30201000,0x36db136c93102b30623643028408c0016cfaad80c8fd908007ebd8a),(4,0x31211101,0x3bffd859b025e73e49b6010da7a43fa600150bc936d81a8042002603f148d82),(4,0x32221202,0x8dbaa0d829b724604cdc0022ed405c46d5404cdfdb64d8828b6e80480458ec5a),(4,0x33231303,0x10097bb412a8ec47ecbc0104cf118079fdfc2293fa355803d75ce8880b909399040019487a2)]),(2668168,[(4,0x30201000,0x483f40017e7fc6c0263f6ecd868087d15300084bf53103fca6424470e9b86),(4,0x31211101,0x6c200dfa20c374e00c93454db136da7f47cacb9203d11084c0c7b5046),(4,0x32221202,0x46dc982cd340536f5b5009b60af123ee6c0798c2054db65501721aa),(4,0x33231303,0x401ffbbcd8107f000fd747388dbd600d7ff68d20023eb5024a06dc30405f95cc8d80f07a1a)]),(2438792,[(4,0x30201000,0x36c00e9fdc401403e82446de8986e7091b7446f9f0eefa12a0d3564f52),(4,0x31211101,0x182a95e82a6000837ed3604f67236d4808a6a60577e00224fd120103f8000c83c08d83e),(4,0x32221202,0x137cb06a1cdea69da23fe866c69e5d8388c17f57d194d808d8a),(4,0x33231303,0x3600b3fec93003797ea60188e302ad9afe07680588d999419201c7e9e0b4fdba6)]),(2537096,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g12ok : ∀ e ∈ c9g12, c9valid e = true := c9good c9g12
abbrev c9g13 : List ExplicitEntry := [(2639496,[]),(2410120,[]),(2508424,[])]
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
    (hrange : 1001010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2211210) : p ∈ ([] : List Nat) := by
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
def c10pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (1001010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2211210))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(2687104,[(4,0x280080920900,0x6db3601387c89080dee6098574b462990c4a9285a30313186005e5c00027bec0b8423321020fc879826e975036),(4,0x922902980880,0x1b00da07be66d809a281f04d82884fb072180001d63d536c1b701c002653cd9411ecb0036afa5bcc0b21f4314801aa27426),(4,0x982882282082,0x6c04e633fc71bff8001ec7ee8389c86d1120f8001747b9661b0002177836c02aafb5736c001c54780b3f6000a23a1de),(4,0x907707207007,0x4c1b6fdbd484bf50e00109713280e196c3126d804f91d05260000a2bd1e8d9a6c000df70000258ff308780c0723dd2),(4,0x927727227027,0x3604d6f6a6dba46db6610c002405f3669bd7a04cde6001091d0c5167fa1b96d326),(4,0x977777277077,0x36cc8704818003d67ea233ed11168cdb45035a0000328bc1d36c005c41fe846c00640f1e6e6db724080abfb000059579a),(4,0x887787287087,0x984a1e3c4a177028f5bec18801d89b00007bfe90f77db6000270fa4c069deecdcc277787c2987377a01cc01c31f83e)]),(2629760,[(4,0x280080920900,0xcb05b007d9346440039bea4d36c561800daaf26686e866004dbba2570909ee00233c347698004109f8a4fb0191f30366),(4,0x922902980880,0xc29d7b0004327a030bf6000c47dc280387bfb00300804584cee4c3067900000227f630c315802dfa15e9aa661fa),(4,0x982882282082,0x206d96c0045dbd9246c00ae4fdf0b2366cda81adc624d8350036bc3c536001cf08fd30422cf02),(4,0x907707207007,0x1b6a192e0c4c5640000101fedf22c3846530001e9fdd20aaff00b7fd1e0869ee0133790000048eff18027779fba),(4,0x927727227027,0x3008dbe00bf2c3f260250ec001fee649c099136000201bc664648d8b98064f1f43602f3572a0c8f219a873233efedec12),(4,0x977777277077,0x155346ed1860a64806afa87d0048002bbd8000581f408d286dd2db04da4086002d9f96),(4,0x887787287087,0x860001a0f91a41b1730120f762431c0bcea54362eea36846c011b5dc151b4e10000642bdb32836d9a)]),(2622592,[(4,0x280080920900,0x6015cf00074bd8ed80001653d988da3833ee005e7983f44302182b3000158fa801b0c512390c1cdb66b0394ae96),(4,0x922902980880,0x1b0bf0ad840a2f2009aac3ff12360412f795606c2b90dc24d201e600088ba93010c980042cd1510d602199783a08da2),(4,0x982882282082,0xdb6dcc150b800d9ba998a367b6810a004c4a3281824c0016ebe0284e6de24c0cce67317fc2026),(4,0x907707207007,0x8db00008d3e4db76c727d0ddb40037ec00196ea0a8d10f90f36022b2f0aa1828d91cfd4db0017917d2),(4,0x927727227027,0x21801fdd21edb0004f5f553744d8031acfc39832e7b0040281f05b50024918e8579404001edf7fe4807c80002286792),(4,0x977777277077,0xd18e8f9836044c9c4600022b7f930000e017fadb6c0c2bd75ef9fa8321ae4321812170d8012a13a19e),(4,0x887787287087,0x215f4626c001115fe4993c80180e45e8b6f9d02b6d34064043bba1101a3de7daa8000203ffa)]),(2688640,[(4,0x900300200000,0x72be80004d1fa5b600141bed531d6c7d800d93f7d8206c85412b80218aced44001337f8a6e188018c3c0001645eccc00012c7ea),(4,0x920320220020,0x50d8156d26f036d8009927f108c72000c203e04607303840d1118000d13fd0c9af3cc000106fb3728669b0085bc0039a37aa),(4,0x930330230030,0x36c41ab30002cae34000f9fcd4f07111e0002e4e24db103cb600074e7d8a1487f00006fff2360212de87a99a07bd92e0985a5800037cf32),(4,0x880380280080,0xdb6a4ab07281ea430a3076e7fb34001700c0005b43b4db6000893dbf4db6d80043c7f0a0045a380014b1b81260859c0004963e6afd64004ee75f16),(4,0x902302202002,0x22351832dfb26dd288d80015b3df2481804ae67a3631af2003f6eafc5a041cfc002a41fe28f6b9b76e8619ed7e86),(4,0x922322222022,0x60c000a01fb9b04fa1e766af74cc051367edb00025c7c26db6008190086e69b04881b83efb25b015273dbf6),(4,0x932332232032,0x61b44f418bdafcf5b4c039958000b65c262fdc30002c7d2518000565fe1b60bd16c36a8436c43b6f20c00068bf92),(4,0x882382282082,0x3632d95800192385160746088da46b69cd13a5bc8374103613f0d800179f1990b760086be98cd96707c009b55ea6c0afc46fb2),(4,0x903303203003,0x410d836db749a6dc420e64c980346c73ec9025c001a40f845da74002b2437d984c1f8003c1f92),(4,0x923323223023,0x36dc930382ab80002376c6210dbf11800078bfe246c1a579d793d6ce8cd9b4801031a34a315c068000a16fe2),(4,0x933333233033,0x1b6db2d8822afee530729640000569fe860c00629be0a62483fb8f566c03933eb53d895b07a2c318f401bfeefba),(4,0x883383283083,0x61500bc0009a25e64db14503cc47e1e0113e00110f7a40298ac000f38cc10d801931c0001747cb3016cb9c1b6c001019f8a),(4,0x707307207007,0x3688d8e180099f1f12d8005f3e0e8132a1dad41b2ec25eda7b93000a3dfb981b1f75085b01899e3e44aad000f7d6fba),(4,0x727327227027,0x6099be606db00017d3d11079a800092b9f0db60004e1fc9b4265f54732921de7bd086001b65edd8fb1b9ea),(4,0x737337237037,0xc494fb0031e47ee90607ccc3c6e6c2377ba6d034504078859c0a6c0589f730536007047fe67126df7325436dba),(4,0x777377277077,0x30019d7db1730dba440d7084f8146db14c0de3c0009fff636d4dea3001be25ec4db6c00983e0000e7de2db0002d43f6e)]),(2631296,[(4,0x900300200000,0x20395f378f6db08dd17601c40641d1e2db6cd0861895c0afb54000e067d9939202cd8c00195752),(4,0x920320220020,0x87ab1c0052f684a3600167fa2531590c8e67b8d1768119b0aa57c0000342f069b58e0006ddbe2b605358fbf4b6c00bc9fe2),(4,0x930330230030,0x2800001277f36c6e54c87894547da5e71a0b601081e0001709cea01706e8f58254c78d31854dc26194182),(4,0x880380280080,0x3b6e020a60008ff999b60030486fb481ab2f6f4dd00353430000557a73146f368cdb6093bdbde98600049e7bb4c43ea75026),(4,0x902302202002,0x136e990d1010c00194e8c536c56c427e82b2076e44c097f3ef436d926db15b031bf1fda),(4,0x922322222022,0xe62f5dbe8a3fb6db6cb400d4700204e400acb4615e9fc000d40f902726cc2180000e97ed36aa06300070ee1486c001d730000315f86),(4,0x932332232032,0x6db000b72fdf080124b2ffa0406fd3f5e618d9f95d0167dd8c0054fc000190749b6c0003235e6d04973800ac7e41ca260f61f5faf9822),(4,0x882382282082,0x31f62c0143acc1046d82db6d9b23000288c0000927d10c91ec012ba6fd310dba680177bce5583314965a0a),(4,0x903303203003,0x50d8000fb97fccb5a7002aa7334db015a7c8746c1d38afba54a21f60039bfa2241ddf30001442fa2a00cf3b800326dea5b3fedf000eefcd92),(4,0x923323223023,0x123ba0015e7a7e46c5266d8003565f0210c04e067eda997b2b001529b14d20d82097bff922cfe600035dfa4c4deb2000091dea208ebb0060ef4a),(4,0x933333233033,0x36d9bb6fce3364f36779d1081669e1b0c6c0009f17f2618557f800d1e8f56d5da980090330789b6000275f73283a),(4,0x883383283083,0x802883c0007fa78db60035cafb749b16006269c0010c9cab600385fda04eba00004c7e88cfff0663b76108d8c36e577a),(4,0x707307207007,0x4178e729501050ce8eea50e9bb000c8f8886d1b80a87b6fe2350a400065be89b66),(4,0x727327227027,0x1181142e82362c4bf8003b45c8c98f46c16e49b949e2480007c9f0f81eefb6c10f778013b1de8612e69a366),(4,0x737337237037,0x6d818de7d830368e59db049a06d08c043649fe9b00684f1e40cf321b769003a200000fa7d5b74338449b0002099e16),(4,0x777377277077,0x36236d83ed6c5447ed72d9c4dd1ee044601d3fc2a60007fbd06008ff50789b04fae669832a11e0000d79fe6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(2392072,[(4,0x180080910900,0x130131fb6f4db6cd18330361eafd166a1b4635cd1804116ef601babb00012877c26c0e1618000e57a38c10855c766506a),(4,0x911901980880,0x36e0db003cd6fb64d819488ef6c63b4f643e4cb50fd80b89467800ffbe091b1051742180bd5f42a),(4,0x981881181081,0xc191f39912000503ff4d00107fa936db164012e3a1f9807b93dea898380002557b84347d82cec1a),(4,0x907707107007,0x13000bfd7d368025001d08f677212617346c0a6db6898dfdfe8c941b0000b7fd92771601066d052),(4,0x917717117017,0x6c396e7476900317fca9437cf60d7b1f7c910c02c2c68421b60001eb7e53622a2ee12032fa702),(4,0x977777177077,0x6e819729d813906000227fb711b64e1b05341143ee007fde5540376e60ed30361f3668ee6f36fd68be3bb362de),(4,0x887787187087,0x30e91bb044df3086da08a0c8b1635b02a800709e00028ae4248e40008ade8e6db176c000b6cf86)]),(2363400,[(4,0x180080910900,0x6cc58ee6c0d830e453fd4c00893d800001fef67300145df3734e29e80009217da75a720ed680219790f8db01537e000460732),(4,0x911901980880,0xdb646c1db007b0091b0001ec5f460407d0edf14040056006b2ae611f1c86d938a40daf19b00aa3d9a),(4,0x981881181081,0x6187015b001640d1444ea600c114bfe450fd80595754f679301cfeae8c609a4f80043bdb1083dac03b0e0200133792),(4,0x907707107007,0x8daa8670731581d0f99a4d940a3c7c0019f7d54d81126f87f934781500111780000dfbed2366e),(4,0x917717117017,0x9004dee004fae6280313b95236c001bfffc4378ca139bf74018e700067fc49b60039e5ec10d92),(4,0x977777177077,0x23304081c8f24c7601301fdd316c2fd1800e3f47088d99920f60059fa3d543001a87b9366dfaf8003707a5a),(4,0x887787187087,0xb1f800411f2580e97c00a861f8bca93b800113fddf3745a300074f3e936c0045df7b33b536e8c1b9ca)]),(2375688,[(4,0x900400100000,0x8cbd489e876b6de6c12ae3c83764fd50d9229297c0c1667f769b0804b7472236df2),(4,0x910410110010,0x6c97a29800150b49343476e761cf36d81180d87a83d4a08c927170e84980009adee1f3601278721ecc043670005bde106a),(4,0x940440140040,0x431300d0fb04e50d812a58ee08606d398001a278536db62341ba809d9e0000947d1603b538001f2722),(4,0x880480180080,0x1896cba35cdaa3001c6b306f1fb60704edb0ccc048478001253ceb6dba6ccfe12e06200456fd8a),(4,0x901401101001,0x48a4ca1e924026598007ebf32342e3849b6e536dbf36e1b6018e79c180506dfa),(4,0x911411111011,0xd80227f64cbe5c01f871361ddfc019cfe0001565de6045dec54db0000231f7a88001067d336015dafee0c03b458000d2dc84a),(4,0x941441141041,0x4db78603357a050840aed739924017ce7f45430015317b53660d252b5dd2936c00c83000204e1300c2fa1a),(4,0x881481181081,0xc89f5800b4f9be36c998177b800653a698049dedea46007e77ccdb0004bdfaf11b681287982),(4,0x904404104004,0x483022d1d1a2d8079d5b1a84013726000665b0ab6008cbce980b807b76d8003b4fd588000cebe26db70e),(4,0x914414114014,0x36c08e685f4b42b8f7b6c3330393afb26600898fca10c81113a01807edc8624c0028f87a8c1b00021a782),(4,0x944444144044,0x2180069a7ecd8304ffd18901e436861014b3db14a51f3022de5e5596d7ba22600a23c000a383e19000237dfbe6),(4,0x884484184084,0x300040d3dd92801b3ab3b1236640a3cef7a924bb663ca4f60d6c16ebedd3360ba7600165b4336002394f68e),(4,0x707407107007,0x400576e15b6e13318c1a6d7354db6001913c5251e86dd2600510f25876ccb000142f42),(4,0x717417117017,0x4c027c9ffa36db0f1aebdd84a6c00469f6b600a5fa5906b2ad7ba50c8448d4e3a90fd68dbbb6001cbefa6),(4,0x747447147047,0x1b003a83d5300296de34cb03564064ee001e71fe29806d61eed400dd3cc9b6dbb300e66f1a),(4,0x777477177077,0x36db6e42ce6c59b6a50d9a0b27218b241aa540300dd3c000b76e56a19a)]),(2359816,[(4,0x180080910900,0x18378abdb536c290df0005b17fd4696d1b65a78f63eb23006d67b4534dbd5ed98a922fb0ac257e4364b302d061800204e36),(4,0x911901980880,0x497e000991beca0006a3940ae6d8b4300039c7ba460165efb1e340d92400123be88c25bf60008dd9812),(4,0x981881181081,0x1b0142e842300e90fbf4918080d7c2040da2281812be3d8018636d80100c694e6c009a0efc28076dd1da),(4,0x907707107007,0xc60ad8011dfcc053fc3e000859e09b620f8afb15b0015cfe56478b6da26c01d9ffe46a1d2),(4,0x917717117017,0x4005a2fe84d031819801013bc486004712ec36d533e6768000284fbaa061fa10db168013262ffa),(4,0x977777177077,0xd80166dfadb6edc822700087c3c85b6722500917f09376c834d1b6dc8d8b45b0ec5a),(4,0x887787187087,0x36d82d8e957990f1341c5f8c00159ed1d6c5652be748800249f7c37360294e439e4dbe50c09e0f7d82)]),(2527752,[(4,0x900500100000,0x11b82c0c3f6e14c020fe000963415407e4fdd8c80c1bde0802b1c3457e6c0207d420a0c6d92d19a),(4,0x910510110010,0x204a579862db0295b9c2034569fa192a1b7cc3000d013da2d800765cfc4270d86d9181336),(4,0x950550150050,0x46d21098163c1df348d8000198fd5da6460d9b60050bfb64936a5c07d1c2),(4,0x880580180080,0x1b6a6d84eba2ee5b601539c000425cc6d99c5a5399cd88e75a50fa1cd5879f90cda80d293081ba),(4,0x901501101001,0x1a4000155bfd27d0e00492e14c2476c0010ab9ee6c00966a7e58c1b090dbba08d9b0002d9f0365654ff02),(4,0x911511111011,0x4601319ec8409d0c43432e71a4837eb44eb69b0ca0f05d1b96c0c443d9a6dbe500a9be41a2),(4,0x951551151051,0x8006323c84047070015476a3fbe436cdf38fdc80000e52f066c16ba1ed8d86bb5b605301f49b08608a8e43d6),(4,0x881581181081,0xc001d767c9b01bd4ce14c69b5a3830d89bf6f321e25c004bfbf6360059d8fb2a180083f3d184c7ec0032df16),(4,0x905505105005,0x2784e6db636dc3e8dbc0ab817b15b0032a9f048d417b2d1d7626c1041398b261401b000678e8e68604cb7800056efca),(4,0x915515115015,0xa0083ef90324c1b236dde436cd372009cf7ba3d400e09800687d401cd81c19a3536010bbda2),(4,0x955555155055,0x62892c8746c271bc004d9799280106780032278180511b02886e56dcd9be0008a5d1098915f00129bd81372e),(4,0x885585185085,0x90600065df42c0003b9af946000cf2ff11b000b36fb330248e8ed36c5fb12cde8364a06003d94f9a),(4,0x707507107007,0x6c0b95df6023009ae179a46a0032c89a1bb6000216f7aec8c56dbf6618e6c0e56dba23db6000332f06),(4,0x717517117017,0x1a06c46f19001bc47b24681b7221c9e000685f2a86014e7ae2361d68b60001357026d8007247fdc60da2),(4,0x757557157057,0x61b6c941119660e12930e000a7cfc137296afa3759a00007741fec6008954d4115c8f32),(4,0x777577177077,0x2300ee70008ff88db6c9b6dfac0261696900118fb17381405cf4390c21b0033c7ba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(2540040,[(4,0x500400100000,0x100c0ef0001bc5f46d931860000d73f4db669900f5ecb844283e53075ec43a8c0203ec3a),(4,0x510410110010,0x49d306dab227c803a97000e8fcc50ddac10a3db32420fa4dbad4db0004bf3d8ad800e88f7c3e),(4,0x540440140040,0x1860a4f398686666009c3414db6e880edbb0d9404abe001d37b0833cc005284ff26d81b23938461d2),(4,0x550450150050,0x509cc5a43f80001907d30c26c0271e000414c8706cc8a7e9684a4180a99ec4db6d8554e26ec6618003722f508015c557d2),(4,0x501401101001,0x7c3790c4c02fdf7ae841eec0073174729b46439c83b30203fb63c1b52ed3d4085bc00497f02600b6bcfea),(4,0x511411111011,0xd9becb6001112e349b3583c5f6e0db047ccf454db6c8dccf2338671a50c0b153ef8b341858430818a),(4,0x541441141041,0xc52d3c001fae03600fc79e2e6db86c340f1a6003b0fd181f7fe87e9825f0ec375b98c9a73ee6),(4,0x551451151051,0xdb6f061e21e77346a0e80260b9d493c1700334746f89801abf7cd9b6dd8a0dca),(4,0x504404104004,0x11b65333bbe4159a0b3b4bea0cf9b1205c01bc5d6218001bc7ca46db02346cc9c49a3750a18a),(4,0x514414114014,0x6c01d4722db7aa600acfde9b00513a782609f03c0007667a9b00a87bf9660d26d1b1b602c38879a),(4,0x544444144044,0xdb814c7c01463a112836d0db78cdb551b64893ce78a300b47a396),(4,0x554454154054,0x11773a84be9e96429e600097dfb95b6002603f8490004cde6126c00907e28e878099bc00032b7c130000964fb17e),(4,0x505405105005,0x218023a7e8581809ab330348d84eef760938c09837a14db20ca2e81a4914376f340390db8f666c04fc9772),(4,0x515415115015,0xd82cbb3c00089384db5859fb5c0f10db73603581b009b00a2b456c1b6dd3e6c04805f3aa192),(4,0x545445145045,0x6d97476bfe16c09a7e0024dfc4840060b3df9002b92bc9186027ed390a36c1e7af80010f1840cfcc101e43236d82),(4,0x555455155055,0x2830c2cce742c0857c0020de5476de8d81602fccec66dbd5b6cf9a8e8db0959c01c7f42)]),(2393608,[(4,0x900300100000,0x23686d0d4b6a9d0cd8098fd8050bb0d9246d8675981d8e1aad80bb1d1d842c737c4031c52f06),(4,0x910310110010,0x34630db6aa403c1f80161ae86653f5a003c3cbeec8c4b295afb5360011d37ba6a1809527a2118ff945732),(4,0x930330130030,0x46000216f846fff81370c3daa80236f4321713400441720ad300222f6ddadb0099d35783361a6ce00101f5b0419a000095af16),(4,0x880380180080,0x21b6c1907405c8b43a43d360077b4fd1181b16432621990a3800de8e6c0400293e27232189b9586e40acdd41fa),(4,0x901301101001,0x36db6c2b998a720e6c008e5cf47a603ae17848c004a7bc536db7c205e2ed854ec1b083f00030bf6124010ff12),(4,0x911311111011,0x6db166af687e00012c74a6d63e4349b1dfed5170c860e88399ab9ba506dbc4430001427e8db080125d6702),(4,0x931331131031,0x573780407ec1bb6d9210dd9b600298ff29b008433dabd86004bf03000188f41b4c1337db0306b4f6dda),(4,0x881381181081,0x500098f2fb398027db859bc480cb00036074ad3c64db631c847b24c291cf0005c9ec5adb02bbd600063073a),(4,0x903303103003,0x46c1f1039d893011d3bd89b6ac7bbce936c050d2ec7980df1f0000d8b4d4a180bc45a7d98266572a),(4,0x913313113013,0xc061fe000413be0b6db3c8d93cdbc4db6db2240d4000743fd61c13db00011a7da6037f7b56),(4,0x933333133033,0x180d7fe0360583271310dd221824aad3437cc04e06828004fafb4db05b3bcdaa),(4,0x883383183083,0xe1ee000891be4d8539f800461e866d80240f60edb62e60ad574354c8481b940edcc04146deccdb6f5e),(4,0x707307107007,0x46fd1000067fe2c7acd1b75c70b0dc29846e36f6eb6dc26054afb782d7740001097da),(4,0x717317117017,0x610334d55579546992e002851a853880017ae3d8403e015cb9cb0c1be30c0639e804c884be79b0aa18005abfea),(4,0x737337137037,0x64136032af6d8a6d84f04e6b03af4c45d800612361d36c4d8051bc3f118d7ea0e56db6dd2),(4,0x777377177077,0xa0db644c99b42be747cfe587300655cc5cc4376f815bab812000823ef0812c0527a32)]),(2364936,[(4,0x900300100000,0x6cd2bdf743a7025aa6001684702d808285d0461b226b036505a6c3993db62a64564f7c85a1027b0da286bd8f111bc6),(4,0x910310110010,0x236ecc0140d7ea9a8b9be136434a0102ff6c0400ed56cfc4db0010073fc28dd00c4d3a85a),(4,0x930330130030,0x1dffec405d1a3048049f7b6c9880490e03494c3503c00a3734736000a9af9b20124b000bb79b3b6d92),(4,0x880380180080,0xc01aeed34db1660b23eec4086cd08000cf6f26dd03246be00011a743a694d80775b000142741a),(4,0x901301101001,0x9a89278006a272086c14f7abd93a8053af00016ebfe040c00361fb5483dc98022e1800043c7708e136c154567dc311f992),(4,0x911311111011,0xc1811cf9a793004819ee9b1657b2219111891c874fdcdfaab46e46631ae002b31cef34db210d805252fba),(4,0x931331131031,0x607a4bc8367430006a27ca30c001a4cbd877d6c3368b633231d01949e0007fbd8b08600bb7a4986c0d1aa),(4,0x881381181081,0x6d80bfbc01244be09b00389f5b360008887ab246525c5e4086dab94308b41fa1a2fa008489f32),(4,0x903303103003,0x18603facec12c01fafcc09981a1fb0db6dba6d86e5638000727da6e52ce58015d01e83736c5888cd00d12),(4,0x913313113013,0x36000665ec50dbb50b1a7003419c8b6d7b8b3ccd306b55fd910062760007e3a2926dd2d88dd730001f373a),(4,0x933333133033,0xd81a21d08b41801d87c8b6c028d63ec9811b31c8f26095d6f30236b1a140661206c32),(4,0x883383183083,0xdd0316ebec1279c00012efd9350214ec026c00b873ed450985c13d80302225c8e),(4,0x707307107007,0x2180381cf0055de0019cbe11f3f02206fb68ccd67c0000c9bd1ca31a312eec6c384db911b16),(4,0x717317117017,0x1302e6d5900303c6c3b261e5eecc08d1221b431768f43a506d30e4f8000d5b30c36d9a),(4,0x737337137037,0x40d8b363f462002a2e000281d1025f36dd0c00f47de9b7c6c000331fc220371f3576d8a),(4,0x777377177077,0x3006641e269aa461edc68e9a601a1fdf2280173e005a7d06c082b75f04805cce6446d9a)]),(2463240,[(4,0x900300100000,0x6c003b6f366d802de12fdbcc19ac57dc189a7200028e3dd88000299fb1300103de69b6dcc353ac00594e6ae),(4,0x910310110010,0x36db536db68c806efbb0d4c38e1e8c506a4bedb7eb6df261b0013604fe9010fa33dba),(4,0x930330130030,0x2306500213bda26db3cca25fd05ad8db027c876e6db86d8004320f9536e16da41a8fec0a),(4,0x880380180080,0x28dc8009eaf7a6d801593792172e80045ed381de7a778a0d811b6db64d81301799419c8000295f92),(4,0x901301101001,0x26cca1b866c003f2fe08c1a58f611cd80dc44d3e0fd3e7503aa2c8f66385f8b9dea3d8a),(4,0x911311111011,0x50c01117b72203c84780003f1ca886007eda336d8a79bb081d6c05d55ff06de2202fd1800d13a803529d8041ce00036165042),(4,0x931331131031,0x13a10e81de60a6d8221800ab3f420b9dd8007eda4a4600486df6b6c04549a412a6c06180b9a18000449a12),(4,0x881381181081,0x86e9305bfe000b9ff59b3f031e60eb6f93901e079ce891aa1158000959d8c7c8d814819bf26dc800e549f3033e),(4,0x903303103003,0x136c5360b7d968acc0ecb73ff5e00fb9740481037e002f77363600c07ee9862be00cabb0750c93340702),(4,0x913313113013,0xd802e7f6e422af2068cc3526006887e2860c04b1ca203389f6299156d80004b8f86),(4,0x933333133033,0x1803d1fd9060c01ab7f76a68036881c4283003def6219008b1f6edecc3a218011c71f0db6c0005c6f76),(4,0x883383183083,0x5802b99800cdae76140c12c7c901d22e7e0034b79320007f4f147b8fa3057a41703365076b1415180c00b04fe46),(4,0x707307107007,0x607a3666db000745e4c8c001a69f0601a0f1a24f3d86c62ce2300036ff2014db28d178002ad742a46015ea74a),(4,0x717317117017,0x21bd4800a35d8749d36434361b1b7a83c66c060ded93601206fdd24600b5721818410e56),(4,0x737337137037,0x601727ad4c936c0039bf376db6c51fec872b606f1660d5364836da2),(4,0x777377177077,0xd801080bcc602e7c7000a757a39e4dbb400925cacd83bc3b0d805c6ec018436d5cc10e39b2)]),(2405896,[(4,0x900300100000,0x6e9f6003b9beaa36013834fa3cc0a71f00018c1e6db00005c9f29436002d9f00006e6f524e5e007d3d421e506d9a8865ba822c300b47e0002252f16),(4,0x910310110010,0x6c405a4107b960043d4741252eb80949e884db230db60f52fc048c7126dba103980655a62),(4,0x930330130030,0x2a5347030c0003ecff288ab0e89e8f530c09d7b1e6b83d967087d393802fe86a126d84b557ec22),(4,0x880380180080,0x23e4b030004f85fae465e23fc0039fefa91dfc0275e895042ef800385f988db34800e547c821b76),(4,0x901301101001,0xdf79b0b1462d38c04c4e4318800cb58408258e6cd36c0264303f8430d91b800c595d149a3f400b61e419d0d82cbbbec42),(4,0x911311111011,0x1b001567ea9eb3603609efe2e3ddabbcc981aa36001211f0228c7400011dfd1301043b0536d82),(4,0x931331131031,0x136c000097bf1db606a26c5ba6db634000ba55f8330d02c008bb8134a27fa1130a63e000e75e261f4b80142f0a),(4,0x881381181081,0x36c06d5da873a59b46f911b000b207c9073d17ec98c3077bff7e4cdb0015bbf8c4362a5e7c66177bedb2),(4,0x903303103003,0x36c019a88fa36dd36c0074c478260062d5e48f5ee01357c8309f6e6e19b8074e56944c07e97f3a),(4,0x913313113013,0x4d8002217c4d802ec70407747cb6e64604d9ec0a46003097b26dd26da308101da01830a3e001745f12),(4,0x933333133033,0x46007b174111b6d5e6c032c6e430db6da26c1321b00066af3a0baede8b440000379f92d8db9b004679a22),(4,0x883383183083,0x10db6a30063adfbe4c10e7800e71d2886f5a27ee130d4add12db781ba4fe362045685edd98465cc19e),(4,0x707307107007,0x13aea0d080f2cf6099b027587441b030cf8d232010560f620a0db60e3e4c80001b57d188000fcbf96),(4,0x717317117017,0xc432791be4db948004a4ffd66c122ea0dcc1044e21f53180134df6842021bd4f2a),(4,0x737337137037,0x1b6da8815287b1118002a62fc30189cc000b2dd8b1184c00dd39871801741800063dece4416039ae8ec42801a7ddf1a),(4,0x777377177077,0x6d41c0f91f9439be878983e39fb028003fbc7f59b700dae0ec41b00e1e7fa4c35af0023a661a10d8001a9dfd6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(2377224,[(4,0x400300100000,0x132189e5249a014000a75ed530022ecc0149efa19a6d80c75df0192321ab99b93f2192040348ba7cce),(4,0x410310110010,0x18dcf7001f4362d6c068a55f6885b423623435e0001f371a6c0ae039d36710d9cc1536c0164700042ce72036f3702),(4,0x430330130030,0xd0a6fa0004b99f810037141eedb0149970000d0b9cdb004271fe671cc4d1b90c0857f609b0002043c9b5c7f39ca),(4,0x440340140040,0x1000a3af830057fed11160000249f34c01bb7c004e4ffa9b10b7f48938cc14718008efc29b6cc8d85e5bf0001e7702),(4,0x401301101001,0x38fc9fb000ebeb80c14dffc00024afeb3903bccfa1eac0808b40001d99fce9803b9d886c19cb001666c121463600070afc2a0daa),(4,0x411311111011,0x200027ffa36c801aa57e4480b36f5137bcc0f430f44223706d9163a75eb4b066093031187c0000e6fe1e),(4,0x431331131031,0x14b1ce54c000837c99b6021b11ed723c0e69e23c9f082536db62941b76),(4,0x441341141041,0x7852dad800059fc8712004bbd286dc8fe3fbd0d86f408fea660a31f00096bc221b0677f477a46001b17c9db0197cf02),(4,0x403303103003,0x220107f7e0194e40002a07c280addcea360208b17aa20247b300022ee233c92c00ab5a83a7360102bce6c01f28f8a),(4,0x413313113013,0xe21c852a81d802897d6e21b05b6565453c0940338fe0207bb4e8768576f074c833ea50c00ec6f8a),(4,0x433333133033,0xe51d000324ff5189ba3e7d436c03bcbbf9300f83fb7cc506c5b206b706001bd9c89b6deadb00011ffaa),(4,0x443343143043,0x1b6004d8ff9060dcb205bef6db002008f8a906215e6760771b2804d86e71a3d50c009c3983b3300792d1c2),(4,0x404304104004,0x6c00b03ec8d814741ed52836de1b00188e86986c229cac00022ee53017ee60e8103001927b136dca),(4,0x414314114014,0x506d5cacefa11866959f4600062fe85002eb1cf19b0012cde8b00ff7b1450666d92),(4,0x434334134034,0x46c00aa36fd29bb66c319d17b24c0b7cf6cc2e5ba5bf8eaefc028cc3eaa407a43003f5e6300a75980a),(4,0x444344144044,0xc005cdc000438f54c0005f0f7c8c0057560f9204a4fc000515a4bd304d53ae1740dbe58821ed85cf2bbe24c18009d7d92)]),(2475528,[(4,0x400300100000,0x48013860048b9811a824d9b155800c807a5b007d6d7d246db6eb6b064c743cf6dc800bb7ee1e),(4,0x410310110010,0x1fee6dd21b0008e5fcd8e8b801131f74b0c41a3564dc39b753a111638ae3236d8a),(4,0x430330130030,0x6d9e1e16e94a3461a2967621e996c7e750e278f36001471ec46cbfd5cc000410e966c0005fafc6601451f52),(4,0x440340140040,0x36d9b6db97313dcc010518416980c3adff89b001703f6585d8bec374c2ca6a0d940182fe0005c2712),(4,0x401301101001,0xda68eeb5e12648323c8002ff23f6debd3f39d2000ef87b274010afd06f9b6dac332f696e5036daa),(4,0x411311111011,0x36db33634c3b681eb1a38743076d8303f6e5fc8077f927b036dc8ff10e22692c0008bb95f4306e),(4,0x431331131031,0x40153df4006d80035579a6d83822239d3007fad9fc58b19e0004c1ee6c1e973ce9f21847f000fc6503706d8a),(4,0x441341141041,0x230dbae00042ded1a05b01a374124b007458001926c2a1830688299beba03f3617fabe8c6db096dfb61d2),(4,0x403303103003,0xc030a98400001177a9cd0902af74d79b6dba95fb00001e9fc14d803fa7b34a003b7e7dc23186900002773ecd5623a12),(4,0x413313113013,0x3206f1b0474c005ab981a601327edd1a00227f31560dc9915c4a807729e522b3000a20763360003a1fd2),(4,0x433333133033,0x30106d99810811a738001d6fa9a601fde00133ea0ac86ddb23600a6323d4c06e17ed8a68315b153df0b3016),(4,0x443343143043,0x100b386000469da500833460873ad800e1a8bf86c00108bfc270a8616000aa4ed0595ccc706dc4c19001a43dba),(4,0x404304104004,0x30503e00cb407a0ff6401dde30001457626d900bf30361d230e23f71a13ef9b14c0570b3f82583600009c3c0d8090b7d8a),(4,0x414314114014,0x98002a2ffeb6daa9b00152fd49b86c0ff7802090f43040c000917faa60442f703a2e86dea),(4,0x434334134034,0x40013ff9328003e6dfe4d8076e30001756c594ff46888d2f00281d8264000e3bd49b00879f9880002b3f9a),(4,0x444344144044,0x309a2db904c5e9e366d8adba0e60e61800903db662833183286250600222f7500a2e3000212ed6)]),(2527304,[(4,0x900500100000,0xc2cd3dd2420d4180009abd18d26e001981fb70717d0007d357a326d081320069cc2fa4db000649fc6038dd8002f2ec12),(4,0x910510110010,0x200db2c0017ee866db669b4899a5e34436c1c2000e4bdab6000989fe91b1881bd04c0006ade2e),(4,0x950550150050,0x30d8dc5437423028b6f404c42ee00b7f2182d80b0ebc00034f69c9824b1b000fa4d60636df26db136367e78001b1b9e2),(4,0x880580180080,0x507358c31bec09b3872998e91ee064837edb002cb7a0a0e5c40179fb66430041a682e),(4,0x901501101001,0x20594d802aa7c87810df24014a7690db6fd2d9d18ab6b0e5321b37a000025affa46c5ca1560000e17c4b060302fb06),(4,0x911511111011,0xe59a8395b6c111b5340005357bb10003c8c3e0de0a8b3e94ca0db53602adc7412),(4,0x951551151051,0x5efb8003a3ff880603a4f62b696e1001b00010ffb247cc87c60070ef78980b89820353206c00ecad7ca),(4,0x881581181081,0x14348012fdcdd1000833d804f1e86499a0676053b5690cdc77961e418081a2),(4,0x905505105005,0xa0165d65022801159ac0a8b97a1ba100e2c1d6941800341ff67035e6b692cdb6e8cc7839b56),(4,0x915515115015,0x28163d9cd4194fb005428faa6dd2ca49ba63232e4000384f13642cd70009acb609982693d8060282781b0078de001601cf06),(4,0x955555155055,0x34822407c8314a1b6e65437e00392ae568722f8034efcc1d6676cea0c983a8d41b36c0d296002615a2a),(4,0x885585185085,0x300596d8330773efd234803d56d5024dc087dcea06c60db66c8d550c8b867204465b96d8601a),(4,0x707507107007,0x3675c2f480246da2203307df606db1483ce6f1618c7edc230dea436d9a),(4,0x717517117017,0x10c15b87740410a0e9b0007b1fda538e0269fc83530b763000e4cda0f1a43480d9b78300551ed92),(4,0x757557157057,0x1b000593fb8d770342e41fbe27d7cc1b9a40550ce4f95d0880d07debb20600222f73690b6),(4,0x777577177077,0x6886981c861b7ee28000748af810d93e601459800250e8a193b9b24db1305f3e011a76c2a)]),(2539592,[(4,0x500400100000,0x180a4f38001193e376db84db0240de9a1facc00e974341036de13600610f453421a1e0047ccf030326de8b6),(4,0x510410110010,0x436dd362239a3066c01aefbb360d00374448005167b3cb2b0224c2064d8013361043b6dea),(4,0x540440140040,0xba3e0c8a43cca18007cfee1f1032d199b6ccc1247003fbd1836db844605cce3a484a1f0137527ba),(4,0x550450150050,0x30ca024ab3ba19b00022f7daa181523f20021b74c54274642360880fd199b6073f4fa32),(4,0x501401101001,0x13a02266900013efe48502b1003f8cd1ce0d69cf20ea86d0463b04f6da2),(4,0x511411111011,0x6050008729b6a49d9c00cc7d00a86d804cbabfc25a3a354c511fe00085dc8120959a376),(4,0x541441141041,0x6c00140f8180329c303987fae4356d9b26db992510001c33eab603f4c7402),(4,0x551451151051,0x305818015de9019b608af1c00131fb43041498068160005f3a51b6a98fb861070565f805fe3a52),(4,0x504404104004,0xe639dd67d0898a2e070fef3045d8eea04d8636c00b6774075b1ee5b5f612c30282221fa),(4,0x514414114014,0x18070cf8000551ec9980c0593e9e1000731cf65207020e4db6cb00737ed536d900b56fee8210dbd6),(4,0x544444144044,0x8c00cd97f0481d80316eb04a58299023dcd8d31040c0e601f7e6cb1368e8a58df3b682c959e41ea),(4,0x554454154054,0xa0014261001b6c102fa1a0a6c09b49bf46c03a52ea1a9b00065bec8c4362fa86d91b017f7281a2),(4,0x505405105005,0xc190ef6c0c797f416203f46d85f09840000270f74db010018047bb1000813db2307b6b00081f436),(4,0x515415115015,0x6d3e042961072db6d8336db0b68fa391b62cd95475bda1b40d9a26909a0c686f3507eb6de2),(4,0x545445145045,0xc0e9ad10c113fb6d1360c7aac86e61901e28004a163f8c4db1a126c00c091ec6d82),(4,0x555455155055,0xdb6c6db6683d0eb03558e0fbfbf41c43c01438fa2222f00e3bb00821ff0031afcd46dea)]),(2523720,[(4,0x900500100000,0x9bac1706d2936dda80062dd1934870008fdf00901bc4db78a350ce),(4,0x910510110010,0x6d800410f6c9004cf841ce1001f1617faa63d800def90a64c04476d248007b77dab3600098ff44407d812803ec02),(4,0x950550150050,0x11804db67887fc069ee5360055f7de26c00199789b00529d2e6341c9ef4a192),(4,0x880580180080,0xad4580366b92029aa35342638374b6084bff688c26cdba673756006fe728199b36016e8293f8300288740a),(4,0x901501101001,0x1210e305747207f7eacfa7cc149c001847b03611e2b8008db7e845033adf580048768e60dcbda726db64b6da2),(4,0x911511111011,0x2eac090346690db242c08b00241f900a81e6f17fe021b62b6c085db800145de43ca002d773fb46),(4,0x951551151051,0x1b6452fa77a8706e77b469830aa7000101ec00400575f8000b80773902fc9f0003fbe4362407484400000668fb9001ca417e2),(4,0x881581181081,0x40a07e000e6f4c35148860d868503296f210c21b236c00b05f8a6c005b0fda01596d02a),(4,0x905505105005,0x6da2400e21a02631f36000384ff6007cfef245d8e02777620db020b1f982b360109eff49b06),(4,0x915515115015,0x360d43c0013079198c300488790d420013c1f8b404fffd0dea88c876000113fb88001b1f7c3f118543287226d9a),(4,0x955555155055,0x26e9c0e87801f874526118e01156c3729800949e8cf42b600015e7da939810f88f63530e507b64db6da3e),(4,0x885585185085,0x36d89b05041ed019b66c8f5367001a2dbd06f6801617f001bfe7e1e601bc7b45b6d9a),(4,0x707507107007,0x6d80011a7f250dbe7cc29c1f0001c33fc8b2b21b5736db0744313439094c38873d5b486a),(4,0x717517117017,0x1b00232ea80423fe000530f64506c4db6deb36c450ff14064436081011d6daa),(4,0x757557157057,0x1b60c37fb02a4d684cc8457c00303e886d800dbfde26c0d2198371db69ea09c339d086980649a2a),(4,0x777577177077,0x1a5b800a82d825b84a77b747210a750752db68d19b600648fe365e32b4b64406dda6daa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(2396744,[(4,0x180080910900,0xa0d82e1dec0001db68a30d136007794bf0cc07d3bee872934750003dae8144d30e8000038bf9be6c1dac48749821a),(4,0x911901980880,0x304c7c00089bea9064c5349c009395a83adb76e13af36e135813cd00a81b001d872886dfa),(4,0x981881181081,0x11bb60100a6581d360216bf00006c5d046d9b803d727feba86803ed8cca073146130013d9b18c430a392af3002db600003e6f56),(4,0x907707107007,0x101b03d82db5443060bbb309141936c1e6e97e77200c014641e005e2ec00012e3f4cc697800d4fd0ee),(4,0x917717117017,0x21b0010007fccd023cca04a573c004f2474a9bc650022edc4c9024db00006d5f636cc2a),(4,0x977777177077,0x4dc18657abd60f66c008209e0bca2c2e8288bb8007457c965034c278e10302836dd2),(4,0x887787187087,0xa0269fdb35306203565a6b28222004eba40a6db55304b31a1984fa5c83a)]),(2409032,[(4,0x900400100000,0xc0a0fe80a36c03333740b63060644af72c3fbe7093d721b053788c36c0d8033daffd2),(4,0x910410110010,0x6da1815b4f6691df5808db629040371dd9d144d3ac023f6d219b6c91b2a74356),(4,0x940440140040,0x1b0452eea1e21ea6128fb628ddfd80007cffee6c53353ce949b2d9dc0194372b6000eebbf06),(4,0x880480180080,0xc1ae73230dbb66d9980d0700138692a658df7a0cdb00123cf9500fb2682200d70ea08e),(4,0x901401101001,0x2986c4021ca3d1e210d98203f364ca9843841a9814d0bb0c50c0010a3e930c001d603cd20da2),(4,0x911411111011,0x1450d4bdff51b603461fb5e1a7b00a9f8001b1743ac16b7800599eaa62025a13c74a21b60cc2cff800887505086007cac0004a3ec9e),(4,0x941441141041,0x72048b7304051e4be41926ad18007dac0001657d08c009bf1f68cd400044897c336aed96fd49b566d80058a8fd2),(4,0x881481181081,0x11a74328204370886bf1d5d424c2141a139b4818c00050bbedf274200a57a7a),(4,0x904404104004,0x6013873022432b87db00e60927c001bb7cd36dfb1418000cffe573ae86c536c053c9e4313279842),(4,0x914414114014,0x302abe6460259b50042286d3e6d8ff4a36c0f851ed532c07b800254d24e822681c2db06fb9ea241b2),(4,0x944444144044,0x304523a4096406c47002fde74c8d80366f43348028405ded8adb54009c00121573336d87d63f00039a7e402a03074c860e),(4,0x884484184084,0x640d300915e40d344fe6ccdb6e0c60daa61b6e9b6c926d0d800eb1fe6),(4,0x707407107007,0x36029274236d4624009a9a588dd36db45b66cd940098a),(4,0x717417117017,0x50015d7ec0405419ee111832005c2694983683280869f6a049b052e2d1d36d82),(4,0x747447147047,0x11b6d01004343e415280d7cbaa03101b5e387dbcc4f5fc002477a1235c02d6ca004e616fc5b610902a00a),(4,0x777477177077,0x218e5595a636daa6dba0a0dc0230308093040621a6ac801a23b04882e)]),(2507336,[(4,0x900400100000,0xdb60810bb28092001d5e0001997b53044a968a9b6001c25f536c000231f66c981c34476947596022),(4,0x910410110010,0x136a6df221879511c801b6c84383743381f66c860c829f7d0d87e1e0056ef82),(4,0x940440140040,0x98bd01763a020f72811b6c846c0dd746c126d800abef92616751c00078bea4c3094fcf4f45031f578004f50fd6),(4,0x880480180080,0x86010b6f421cd1f507e9b6d91e091ea6c4a6806b95cc158f90c59b64a180649fa2a),(4,0x901401101001,0x62db01868e816c78239b062002395ef5d0004fa5f8d36e1859daba1936ed36006d9ee14343ff3b2f306),(4,0x911411111011,0x36d8ad801116888821b1300126b7024511d0c00018fde0cd807b168c91fe8dba63358e8e35cfc20d6),(4,0x941441141041,0x36d81b6d52027af8010c3dfe30c7b6d1c8d9e891c0016cb508590d20408780028df530cbff9c2),(4,0x881481181081,0x1b6cd00735f6f184001c53f850b043d391007c1f61151d960045fe401cd800792f11801e4e61022),(4,0x904404104004,0x455d0ecc6e6ff6fd3a084a87a1c6dbb36000badf81b02cebe1fb4a060856c09b500417efa22),(4,0x914414114014,0x1b06bd96c21374991c9a6ea6010c45fcb90092e7db70c281b036010337dd2),(4,0x944444144044,0x1b2d27ce34ce8e8f1c8846074af00040fe691f8e64d12ae9a4924e8db26506c00a207a06000c70f72),(4,0x884484184084,0x102bd674d3447ed1f2608afb415325a2c7582d4db7ab0d8055f4fd3e6d851a0dd056daa),(4,0x707407107007,0xc9060a1dbe839940001fef14430304006c320b2750d36de26d913c638000285e806436ce),(4,0x717417117017,0x46d818be9fd0c936b1b70e3000a97c811b6acc0204ef200ac40f19a42),(4,0x747447147047,0x4836c074de74027084000893fdb606ac6001d6fa351c18112aec5adb62940043fa3189383d826),(4,0x777477177077,0x130010bfdca000310bd5cc1eef801723a8113000c23e52361a2937be8c10d9303e9d0540517e2c046)]),(2360904,[(4,0x900300100000,0x207976f6e8c0db84db00f347a2c20054007b066dba364cadfb00004acee7214eb3003a2ed8651b00090a78a),(4,0x910310110010,0x9b34d83d1376c6a6cdb7c1f907540004da7a26db64a013ebe014df9beacdb2226be60cde2),(4,0x930330130030,0xd809a4ca06582fc300183643762002ba867c1b000133fe26c005fb7d96dbd4db6a08182),(4,0x880380180080,0x4c0db68a367c016fe9ec8004c7f4308537ee1a813183012a2dac126c28ebe82970768d0c0159ba81a),(4,0x901301101001,0x6c25daf0005c6d00d600a1b44c2094807b234150464a03aaf004501fd1025c7800323f7475ab4626cae731f402),(4,0x911311111011,0x1006c39c001b4c7733034a9e9ecdb60c5e9790c4dd33866557a0aec107a5d02c51db61a2d8022e1ed9a),(4,0x931331131031,0x21800c83f546027dfb17086c002895dfc48d4ac88741ad408a0098b9eed9b600131ff8a6000149fe2),(4,0x881381181081,0x20491d38c0f478006c5a80a4601e4be80c61983b21ca0d7109808605213d11c436d904306),(4,0x903303103003,0x600768c20341ec7a726d80679dcd95c0d800dc0f3bc82c5bfdaa80982b4149bd307176f8fb6),(4,0x913313113013,0x2a008c8268041bf4e001b4f42a6c020dd3d283649b6c015c3bfb85000a17c0001e37ab2af5e4374b6c00167fba),(4,0x933333133033,0x7091cd4cecf580160fd8426c0001a03d96dd246c02570dbc0dbb4c011bba10906d8a),(4,0x883383183083,0x27bf0002f3fd9b0227fd0cb606db660d4346d1c2c33007dbcd0c0fa9b004e334e42abf605406c56da026),(4,0x707307107007,0x260493edb02eef80021e5ecf11c983c2e900a46d87b2cba18874992d400725d816),(4,0x717317117017,0x21b10e3bc83061a2d8060ee43d26cdc8c000a9fe8a1b6488da94395a0a4fe7336),(4,0x737337137037,0x3a5d000581fe9b6d929b5879b6035d1efb480f2d330605c0000cffdd2645c9fda0b4021d7da056),(4,0x777377177077,0xc806d0d1b300032ad11936c150e809b617d2e86e574d805c3ec62284ea0c6d9636fec1a)]),(2459208,[(4,0x900300100000,0x3977000c0fed9182300043d3cdb1350600169f2327ee6e0db6e91b10dd6d8001cb37f2),(4,0x910310110010,0x280173ff8000e79ec60f0b840cde23649b768683dcd813c7800fdfafed886a7d760031d770d4c301ba2f64e),(4,0x930330130030,0x816a4e86c2345f005a2a500040e7b336400efeb389a8044d7c82000eaa7b84c1ab1d086d8a),(4,0x880380180080,0x5426b57a1880dbb7906eed80d7ff4b36c137c6c50253013fbc8158402300340f3649b0476a21f27ed403c1e1a62),(4,0x901301101001,0x14366a862cd801ee93f250dab6d89748f75086c5f675f47698044eb0000b57424100a),(4,0x911311111011,0x182ad78004c53c4c1c0f7001a5b4b4d9bacf90dc4007138006add0d19b601089c7804f7f6004497f9231a1ed76249240f360000833466),(4,0x931331131031,0xdb340ed8202b69098477f6000623f81797200596e67d1969dc8011b4fa0b7f430083eaaea4e48dbb000a3da3263d9dca086),(4,0x881381181081,0x6424805b3e034e36f16ca0288c1801239391d8065cfd60e4a022c79fb234681e6946006ff93a5f843005697a3c982),(4,0x903303103003,0x1b6d16db94347e4006305fd2c3af7d0609b6da26000181b3fd1c8d840d4c013a17a82a),(4,0x913313113013,0x126a100f1969691816d9cdab940000a71f64e6c029d7a4181387da9b01e367be1e6c026d02ff6),(4,0x933333133033,0xd8a096d81c2680cda62a6af22a390e53600ed4b3f910c015ab7bad804985f6e4db6d8000232fc2),(4,0x883383183083,0x81a606efe40a6dbac8355e30009d7a20e05a0da2263ff007eda41c30074fc8028155750648801a05f40a),(4,0x707307107007,0x4fcdba646d065d2f4060ab934f4c902b04d5840293a4e02e299e876),(4,0x717317117017,0x10f4c5efe8d18a0aa0167a6102230d80007157eb0c00009adf8c4789b00071cfda),(4,0x737337137037,0x201d37a0559fc07f7cd92400470ddec6ccab97d04e301fb004633fd1864ba0d26415c0a66c02d8028cc782),(4,0x777377177077,0x436399b3a08c31e10122002e9ef436036603d804d80893deba30e4e360de4211afbd6083055db741a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(2528840,[(4,0x500300100000,0x301e63000a0730d5b6d5c992c1012440dc00e40d400c00e21ef5c7edb0f827f7b01fb5cfba),(4,0x510310110010,0xd8262a1e8c482f5de60629a99375093609f6d4219b6d16d8007e97f2212064003f1a0a),(4,0x530330130030,0x6cee48e92980139df49b0175c7da28d20ce1757218b60194e79054d8011074c492b83cba842),(4,0x550350150050,0x120c0ad4a7a018effe003f0d2d880102ffe421d2d84a578009b2f3c78276ba5a6023793083cc3d7b9a07a),(4,0x501301101001,0x3074ad1a2830a8a7580c7b454c047488db228c118dad41136dba4c005897f2),(4,0x511311111011,0x4005318f986e3e001a51fc250602cffb1a6097d344736015cda3119806420d42402c609fe4026d0384e0009a3a2a),(4,0x531331131031,0x106d188bdf2d806651e83505c5bbdd380883b089401027da85a6e9243b506cd6db06),(4,0x551351151051,0x10d806f53c801719beac87e981b11f7aa830706744736c530607b363aea1d1430019413dda),(4,0x503303103003,0x46c41991e404405019c001307218cc1307b033137fb9c2caf0051cd0d11b036009d9ed943fcc10208d9a),(4,0x513313113013,0x4c77d8004b1f49187477bd01da0db2501e27ba0910001a7be8db38f3f4241fad301f894610026001447da),(4,0x533333133033,0x36db075ad76826c38a89a1a21a27339a71093a7ed9a6dba4c09677b44c1365f436601c1300043fd82a),(4,0x553353153053,0x32246fbf36df3280341adfc28689368131fa1d2836cbc2f70002ccd00400184792),(4,0x505305105005,0x9c72c2b90d8c074e4fb74db60555bfbf4a0098252800713a5a10dbac8114fa016),(4,0x515315115015,0xa180c8b7a49c346eaf20d141d9a6c31b68cf034a03a24401e0780069fd2932598407eb01a),(4,0x535335135035,0xe84e87821b6c12021c00d074210d8010a3dba8490b0055268c0bb7007f768312ad7362c1ba6),(4,0x555355155055,0x221888199e4188c055d800a534266043268c4291802b9ea12c4366e135d094287a50429390c00147b443681c0c0686e)]),(2373192,[(4,0x900300100000,0x813082da1b2618399ad230d855b6e520052d3444d80050aefdb26f47d3cdea),(4,0x910310110010,0x343128321899218d1b1c83c4d0368591a2a6d8066a38f56db6ed2619e000124f90e4f68d92),(4,0x930330130030,0x50b780226e88008a27d802141a7b1132200689fc6cc616fa300002d3f97362051ac000f2175280ebaca062075b9c802),(4,0x880380180080,0xa00cabfd9886c132e9f7802aa7fdc8dbf620043f941af3ce3f3629b68b660281fa1a3a),(4,0x901301101001,0x8c638fa77b919faa2baa02a443840cd6d80363760c900039bf6d04609b6c0c642bd8a),(4,0x911311111011,0x470d1bf301757b273009996a0a8c3f6230002297b2612b9802d46616992a0fce9b6da2),(4,0x931331131031,0x160d8008bff23543e6fd36d8051790f09aa65024657e831c1ba4c0b279a2db0006dbfa6),(4,0x881381181081,0x1820b770008a77c0f37a98308c013f6a18506007d0d199801fbef8646dcb1ca3ea0450024e9e14072),(4,0x903303103003,0x1002edd2511a210000366df46c04157999b6fc8425a27fe536d91b001ca0f36),(4,0x913313113013,0x800421bbcd2000bf3f83cdb6242b1cd09086db8ccba0130680c872c665a812),(4,0x933333133033,0x60e0ad8c9703a003ac7204e8149fb7a3e9cc200420f3507614939f2605e97502587266c326),(4,0x883383183083,0x800757c811847c3a813202f88c3021b6d844aa6692b2d256902ad8f81bd3111b231b31397a02),(4,0x707307107007,0x4201b497a19b60c7637906750c019b5a6986936c374c244bd30d800843f3460db786d800361faa),(4,0x717317117017,0x1b6001083d0436b4789b016fff940a50430998e40d9b6db97810159b6da9b6d82),(4,0x737337137037,0xd033b5c70c082241891b6c16d8004617c52308fbac2007035ff5064436dd30f4eda02),(4,0x777377177077,0x11b8803e8e002297453a6c8d80152f90249b120072bfff3e500b3b4d8436426ed434d6)]),(2471496,[(4,0x900300100000,0x332fdb000369fc8c227f437afcca04518b11d24c22761d862e6c01d2b21da006ac694f103d8cc0047fc490d8a),(4,0x910310110010,0xd833539ca76660106610326c5bc079a94160a985db983746263e6002c73635207e7ded56d835ab88fe6),(4,0x930330130030,0x436c8a0264c68c1307ab6a00610344a8f4018517cdb086c002b457e6cdb33e06bf19b6c0c46aba22),(4,0x880380180080,0x341b649000b1f9026603674be8a020187861a7a6d8001ab7b11800eb77e54c045ff6021b004208f66),(4,0x901301101001,0x18c0e6e86c11825aba85b180004c7f646c08fb7e0000a53fd2609618fa0c1247daa600b7e7a28a1de6d9e),(4,0x911311111011,0x143f4b4d8016d3ed1cdb6b025ba327db68e30c04e96e521fe74e6c02c8b682540659f0012bf0000425a52),(4,0x931331131031,0x1b37f2eec05ba0297fbd0910c00d8fbd920032e7b366c9c0c0c000301ec68d000155657ba762ef7c006a27db600551a12),(4,0x881381181081,0x408887b0264c0eda354804cde000b4ffd328432a185fc3a5e6541b5fe2ccfc862b4d53600226f336),(4,0x903303103003,0x4fee686c0aa59c82b36054fee873644004b06c45248c00028be05180e6b7434c4b99d2ca1de6000318bf06),(4,0x913313113013,0x1b600358fe4b604e3d940e9b01b2a5a09879738007fce80936c00aeec7e10206c511df500006e69f836daa),(4,0x933333133033,0x6c1012d8fb157b0944b8cc0003a7f000089cff9b62122e5a3a6d84cddcfa216c01a3bfa26dc323d6),(4,0x883383183083,0x6d803b881fd2814831a139816bbf604281b689810f8740b327745a2304bc1b7b57b242),(4,0x707307107007,0x662cae8d230396e75084d436d83b5c61e77ca49a374d981c88a740b48001fdd30c828651a02),(4,0x717317117017,0x1d0130d411652c008bef4b5b1c8bf2046d806385ba21ca0018bfbb42048f76c4001503dd80b99a22),(4,0x737337137037,0xdb6c3b48f84d10063e00061fd4f330ecd855ae00443a5b4dc1b0051aea0a92c36a0446c0945661032),(4,0x777377177077,0x6fde0062fe84903f25e80903042c1028c6e5ed19c8907580fc7412230c09a368832ef20532b1e5022)]),(2541128,[]),(2654344,[(4,0x900200100000,0x183607af3c0004877ba4025c7802068feacd812fdb83744301cf9fe9a8a0c066b1e60f87d816f29be2a41800067bf23687f9d3466),(4,0x910210110010,0x46ac5159000bb22fca5f0c863a004f7e6075cf807cf5b0801860001e4fef8c05245800639ec1e29b7e6c0665e000e52fd6),(4,0x920220120020,0x421b616cfb7e9802597a80ada836400841841023235257610033043f6003ece43074100e1a4a),(4,0x880280180080,0xc5019c860000cabf599866981a439b28022af629880004cfe8d0c0fa13e28069b6fcc2e67b16),(4,0x901201101001,0xa0c060cf611b600e4a9e092000453be1c8d8035ee9f14d80a6889f4586da246c0040b11e2ec18a0e1012),(4,0x911211111011,0x863d949ed1632fdc86dda1f6e100002147e9436c8808c0bbdbaa04b446c1685fe8ef6c2ffb9f2a),(4,0x921221121021,0xdb18590fd34d81f90ad854d6a09ce5a361683916c0b8e56f8034ac3c0db214017ee4436a0368085361170360031c67ca),(4,0x881281181081,0x1b00572c0008c3d06b6c07794680a0ce93c06c004cfead3606deecd384690445b43800689f336daa),(4,0x902202102002,0x623a63000618c87c8c001b3a7c93022ef6d163e7c0231cc000115ba019b601c6247b629b0008bfecd9b6fc308e6dea),(4,0x912212112012,0x30c0230bb0c86e7cd41a221b002719ed9190003cd1f69b6011bc7ea41007f000449a4a400949ecc42b3d8a),(4,0x922222122022,0x4b27440d68002383e6d30055de00083e7c098237e5a725cf341360a17ca09458268455a1a8df8ef854d8a),(4,0x882282182082,0x60c00217fd20493edb878fd730005c9e898006aaf95300b67e8610c0ac1b0e9b7011faa76148db66),(4,0x707207107007,0x36012f0e8351b603926761d982cbe70b6c005517d53600602fe2953df8035d1fe6cdb036d9a),(4,0x717217117017,0x200943ef540551a2a24ed1b70b518054fe834c09aee8455172005b089fb78903306a2378e),(4,0x727227127027,0x8d80069de0000463e4b099be00299f4bcd828498fb5236001a2d3d9cdb0002c9fb4d1b9b0048aea0818003fc77e2),(4,0x777277177077,0x9a1f041e46015b39044db76c0317fa7ba66047022c000530e036006577fda5002119dea6d6a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(2424968,[(4,0x900200100000,0x6404ccec69009847fe60915530131e000fee60dd6d901aab0f4066049370007d0d874c2c9655753db600bdbfbc260020fa7e2),(4,0x910210110010,0x4a00d80c466616cc0493b06cd887cee000949cda39b02167b3132d900000fb3f09374b6c056ef7fd2),(4,0x920220120020,0x300fadedb05401e2fb009b6da88c87820939ea21b746c006053fb218029944df8167f40001800f6ce),(4,0x880280180080,0x6d92c258ff2025302f70b4a583e39f8000a10f579c82377a10a000c317f936483cc3307378ddebc0011eb2c0c6),(4,0x901201101001,0x193a2b005dcfa4450b21e2640001e7f92d8e809f7494d94748f21b3761801c23f04d8331d3dab61bf7c00053a2f36),(4,0x911211111011,0xaf1e01ee1fda28da009cb87331001e07ceb6db550227d01b607578f7cbcb658129f610a192),(4,0x921221121021,0x1301a7f6182af73066d82904e8a669ad878d300542f7d08d8003f39fc63836210606ed655a832),(4,0x881281181081,0x173e43376d804707080d9837458004ebdad8086d90800527ee56125f00324ec113831e7759829b604b1fa346),(4,0x902202102002,0x400d2ff7b9164f354db7420dd18a6c001847b6510d95adaf90966d928fb2d18886db07e),(4,0x912212112012,0x98362805340001b4fdb6c10136e84cdb000f50fb18b0e00de5b8000293d8f61c7e4002103f7203e800022f792),(4,0x922222122022,0x1b6eb6c0321edf94d809ccfd05ea039800ee78dc9c350db01afbc6c1298147cf24004c02699ffd2),(4,0x882282182082,0x36c062c9ec4330032df6ef903397335b6c1cd8bf15b7020d547a1c240aa7b0014c7988dbb0d92),(4,0x707207107007,0x6c03f826929014439a26c168be000b5da304dbd4c128f47984327901a501451e88a180babfa1a),(4,0x717217117017,0xd8001447be286269a9c86acd8199c4d20d8764ab4166c01e9a9ec4081b466c00c59ff918003d4f92),(4,0x727227127027,0xd809d7e606236dd3cc10321408019cc9b06c8c6908c0062879cd80007ecf26460000a23d05036d858e6473a),(4,0x777277177077,0x131e88ba0dfb6047aa6fe38402cb799f85b6005c8fda6160735237cc87db9b2600983f422)]),(2523272,[(4,0x500200100000,0x9b6298689b107341a40a0db6cda6db9740d807b813f9ca05696f3ad803a5f6df2),(4,0x510210110010,0x1471cc003da6f92268ea0006c7df07317d2bc4b00204f6e13112c79c9c6ec776a6cc1b4aa7b4336c0001e2fda),(4,0x520220120020,0x1001b1740086cd10d88e57e6d14ca2dbd41c2231acb7800be4f082cdb85c631684e11b750761b7f30386),(4,0x550250150050,0xd8077ce6680545d39050001a2893c56c05b893f778a0dd281eddf31750c0432600078d94086131ff00042778a),(4,0x501201101001,0x2309c0476225ecdb62a61ee405b60be9e0025b37f8b083ce6df3cc309693000abdc46da39a66715f8ad846),(4,0x511211111011,0x36d88db00018e7da32531804ae7355804cb6000b57c80b9b6c08207fc00216f165058298797f9a2),(4,0x521221121021,0x205a3bcc8a0da864a874d27b0374d80266f78d4382ea86de8f6c071dd0da63376b0015fbe8260860f000b93d856),(4,0x551251151051,0x233f0e5c678db53e8a9888fed216d800208fc39000607788949cdca66c8fd0c44614f7937402),(4,0x502202102002,0x86d56c75259d0c9b19effc000ff5e885a4c7e0072375bcc089399b03c6e87688007f17a016e374270031aeb406),(4,0x512212112012,0x21b6c0db2480342f0009e0bf06dda6d1414c00a587bc82df8c00a35d198ea0c0258cc35b99fda5c5a22),(4,0x522222122022,0x1b501d4107a21101dffcc000389e614f248ea0dcb2802728fb666cf062cc1fb600ffafb44db6daac75d182),(4,0x552252152052,0x331e0316e61057efd6c8025c73008c300babe7e2c88028000076578b405d57d0d30a39f800249d28a1b56),(4,0x505205105005,0x60045bfe1b15d04d83669eb84d5cd59b00a43bde236e01d5e40002183d5307a260043c743a47f361c2),(4,0x515215115015,0x8dba37c6c69bf3eb4e20f077229fbea1b3455bbf9c803c89b4069b600116df530c00e26792),(4,0x525225125025,0x36c002f0fa1b01bd5dd86246d8562e2c30201dcf20dd3600b67ec1c905ec048de8093002057e02800300675a),(4,0x555255155055,0x1000842f418017bad059010360da6e5f31d81f0057461f2ec82b5c00285e83443000081fcc40d81600c76ec22)]),(2625672,[(4,0x900200100000,0xc0e8de6641f7462986d9201ab69a9b6cc981883bca990c138779d83300f4b65002),(4,0x910210110010,0x89e88c00d1faea5b92ad6ec305b00794f62882106dfe85399141c3c0c851a9790ede),(4,0x920220120020,0x1b05e7c00fb74c423b9e8e526d8db002519f9a624c5b0d91b00611cc1302a1600270e86109b96),(4,0x880280180080,0x621a88ddb40a2cd112008518003fda7b9b033eba3a403a15800213d82648cc083350f6),(4,0x901201101001,0x1b6437800f40c065a346d136db004b68f548f13625b5b8003345d875b001fdff1cdb00671e1586c0010b7b16),(4,0x911211111011,0x36000329fe3023ff6ed18f68c1ce1acadc6a41e1953d38404167ea59f986002e4d3cc10a7c0056cd1a2),(4,0x921221121021,0xc9b4763e8e0295f30620244dc002b1f2808c1c4590cd9d053c3732838d8a197bd48c1b6d48c154f597c2),(4,0x881281181081,0x7ebd8006947eca6fd40960f7ab014bfb04db6dcd804973f27e400088bf56da2),(4,0x902202102002,0x683dc02cb446c04ffef111b68db13efb21ca6c06a91d104026dd800593980a21b168ec51c43f6b306dda),(4,0x912212112012,0x6d832bc1f32249e862f3c9f62e000fd1cdd50d511812e7c002b23435859d30028c7437ec806c23482943d0672192),(4,0x922222122022,0x530e6c9d0c00f059fa3486d5699b305790d80a943a7a6021c6a1072b2b3c0001dcfb22190a8bd0cf631d840080dcfa1d2),(4,0x882282182082,0x30dc94000eb8f8791801feef6680559b000e57dcf28bd18080e79f66c82519ff47af980b97b000163e886c5002),(4,0x707207107007,0x1b781ab31d08db6c001847e365c9de6fda3002483d56c905360c317ecd360324cb001619352932182),(4,0x717217117017,0x1b067d743316b2d093167c3896c60102d39936c200047cff4db0049349f06c150b800d47496),(4,0x727227127027,0x8084c3704145760427c460001c279221b36f8800aa69f44c214789b06c0b59741a),(4,0x777277177077,0x1b6019c4e00040ef81e8011886f4624ed1938abfb4a0194da30afac1e03619b613d088036f73736dfa)]),(2396296,[(4,0x900200100000,0x180f0c5b1e2cdf0084f4266c0128a1eeb68511800f176fe546000a17dc336031936bd543062e60033aec1a),(4,0x910210110010,0xd807f5bdb036df210db3300015def85a021779c1840ad1b862836555ac5721e6200001bdfb2),(4,0x920220120020,0x6d80218ff428077af9591802a83ed32212761aa4daad80421dffd4c10e2f88a0dbe6),(4,0x880280180080,0xc0549e68d02acba01e4048a66166c1f2718010a468fdcc1306008bb474cc0574befe874db7a60621dcd82),(4,0x901201101001,0x6db6299d444c901fa6d80009d9ea9b4730001459800042efa4a02691b0002ede94100066cfc9cd80249afe1881a453a80a),(4,0x911211111011,0xf1870d80064aba51361e5bd6d41536006731e019db804c7c0006bbc8129002f0f362706bb0dd168905e009fb4f10001757aa),(4,0x921221121021,0x1b2062d4bcd00c0d02fa054dbb6d8059ff6d99b0066d7b7586c2924bb02981fcce50028440c7d46c1a),(4,0x881281181081,0xdb01862f4012d5f0080faf54db1b27d1c3186db9845c9da014c01139a8428226bf002892f56),(4,0x902202102002,0x223bed2cdb6418bf3151800231f66940006e6ff06128e6800098a7e4c82afb90cd98029e4e0008f9983a),(4,0x912212112012,0x141814568fc6002737a80a6c33e4f000867db18b600e46d1936c063d26000085b61cc0407b0c1c300008a77a8e27982),(4,0x922222122022,0xd0234ec01e32e43010adc000d0750648db18bc7afc0404acf60000869fe5f260029fdf46470860d884343c680075778a),(4,0x882282182082,0x21804c23bfe10d8b8a0c0168fca0310c0545f60002f778260acbb00109869069a064e169a6336c12f17c6682c4f83426),(4,0x707207107007,0x21bd371581ee3d16e6c07f7f000544779b72983993dbd660204d8010fe501a66ae3da081c4f478e),(4,0x717217117017,0xaa4c86de3191e8e52300785fb45a804d8001bc780a63b00098d686998836daa),(4,0x727227127027,0x610af801b6fc80146de262193002a8d18380bb7300054a7436d80606d7faa611cba1e97363876b9b1335ace806),(4,0x777277177077,0x30d4a20f4b3129dd80063bd012669bd4436de3f6d803d2ff60878dd02c41990005df7792)]),(2367624,[(4,0x900200100000,0x1400bac60011d7a6843001110f06608ee780016ffa040aa3c0171df83cc1d32b218adb183ad8056c8fe387e3c67e11fd8a),(4,0x910210110010,0x30468f6db000373ff4936ca8022c7000f4d98307580a6c0de00007ebc82180dea74448c002010f74a0c1c620c0094e7a02),(4,0x920220120020,0x276def960b61f0002843cd4c00339ef813c4800088c7f91803e72da09661a0dc00695d8966c000294fb6),(4,0x880280180080,0x26ed88769037720006415bd0d800abdeaf3600187ff8b030ea4c9a2a600df3b1ea1b6d82),(4,0x901201101001,0x188706025606948436c01b497edc9fa983ae8c00243f41501376f21fa415b4bdba081f6182),(4,0x911211111011,0x2868b855a2310ed1000906c000258f34c4c26345e9ae6db686d82dd65fb93600db7a6886c0f6336792),(4,0x921221121021,0x600e27db21180578ffd9318be80005183c0d800395fea6c119280bf150604a6f7dca10c46bbdd0140013ff9a),(4,0x881281181081,0x36001eec7e56db066db82000a81ef13400006fe3e86de43fcc23cbb88c36dba),(4,0x902202102002,0x21843e3dd0c19297bc005e70d059b006871edd1ae732736011b23f0db68980469a50803757b6ce),(4,0x912212112012,0x1420d9f9aea0c08183480e41da50db9b0022f71b9b645d0c4fa52daea458781c501077516bb02a13d6),(4,0x922222122022,0x46b0f6e00168fe81c87356c00859d09b6c0001773c56369cc005b2c000128ec4a7bcca9df00205c1d410a22300bd2e8079b746db2),(4,0x882282182082,0x26f82180113d77d3cd809710cf927bde68986d61b16609665ef94836d8d8e187c0015973a),(4,0x707207107007,0x803d1ffb72db12175eec056c1bb747a60678f629b6e062b600aa34248874008a2e426c26d67c822),(4,0x717217117017,0x90ab424db349b7a902603e566d800214f988abdb70c6c5f801f5bb06ab602a809fa2),(4,0x727227127027,0x181545dbdaa801343b02f923180fd79cc0893e9736c01535e82580668fdd336d1f6e4f31b00c839ffa),(4,0x777277177077,0x10bb6000baf978b6d8015625f285000cadc4f432071509a226d89f8f9a53200f87e95013079f6ec86023a3a192)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(2637960,[(4,0x400200100000,0xc061cb00056634730581ea4490720db15b600c38fb550c0a38c0018bf7a60517ba51a11a37e44dc2),(4,0x410210110010,0xc11e7800fd9c08b36e002a343f298b0e790d6d8001a6be2d36c476001303335800573d8a36d9a),(4,0x420220120020,0x6cb071f3264db1f344580019d6f34d403914a06c1329301544f608c34202b3180038ef412),(4,0x440240140040,0x863005b17027db544300409ecc61807ecb000155ea02ca00c2330634452c1fa0136010adf6c506dda),(4,0x401201101001,0x1b00cd6f3181c81b4089cc22dd5ea0c9b6087ed1d49b63f5051cc20747c03e7e8f7e608f3c00565a7048364316),(4,0x411211111011,0xb4f30010f403e1d5bbc0035c7e1c8ab9bc3600b51edc26c07316ea0020167a6000f43d04f9001417bfa1990720d8a),(4,0x421221121021,0x2786d41d2dd4df6bdb00d263fa1347c015db98052300ab37442cff7327cdb7eb680026897ca),(4,0x441241141041,0x36c88db000fdb7e6db014cfc5eea86dbc503863d31688c52d1d2f36219cd87440588ee56),(4,0x402202102002,0x36db9b01d70b9d9b6f56db04649fce448184aed3000221744623336da2),(4,0x412212112012,0x18283cf3a6830883b7000591bfe83fc785c041bf414194f42223153b2180002566a02cd13f9b6e0db68e),(4,0x422222122022,0x3600222f94860042d840088730051bd97c220f94180062fd29b6d5b6d74502001f256fdd3306521833c2602a2fdb96),(4,0x442242142042,0x1b6d821c9fb7c91800059fe44d9a6078be8c969e3362ad33d166084ed2016),(4,0x404204104004,0x180ff9f64cc1a70f609008a930003167a5ac3cd7c005ee7200f90a16b0344378c0293d40d262736340b23dcca0c102a),(4,0x414214114014,0x36000b403d0c06500d19278a60cf3d3c8e21813601d58b95c4000a2e3f2583a4bd0db3e),(4,0x424224124024,0x98062bcec406626e864ca9b7000890bfc6580f801913b0544310d433e63667eae8a936fcc26a7800e837e1e),(4,0x444244144044,0x40066a69e2b011fe809e8551ea002334c0037ff92466b48098c3004a3d08d3600340ff2)]),(2408584,[(4,0x400200100000,0x4db0240e9ed80a000013878b36c015275f9281e9334b6200957e2486c0172f7a26da02adc0e8860d8de1002),(4,0x410210110010,0xc10364605ad90d9cdb6c6c0121efe621812d1a1086c0abed091a5b991b6676d1643c6),(4,0x420220120020,0x1b034458003cee26c2ee736cdcd81835800b61ea23047757ad3601877f6ce004d5b4089b6f5bc56d1d2),(4,0x440240140040,0x2c0c00df7b093600093bd1cc01bffa04db6f9a6c6b57e001163caf9b6c82d3d1b6eb6c0322bd82),(4,0x401201101001,0x36d116d10e6440e27e004a03fd18724002393bf09a6c30d9e847478044f17e2b6c170f0bd822),(4,0x411211111011,0xa02355fda2389e0003edfb4d81315fbb20322bc001faf70c430079da8536cca9860013eb9a250dda44ec288c0065c3f76),(4,0x421221121021,0x147bc030e1bc0d8011dfe54db682300a5d7f9336d99b403831f3a0536004fa5f982060256b7f4e),(4,0x441241141041,0x6c000858f050013199f6f88dd6c32132e98e0804352300101c3c99b000912fccd40a),(4,0x402202102002,0x6db55b6c53127dc86adb001eb7c987d6c0419e000265bd96db44436dfb6d8002f87d2),(4,0x412212112012,0x180786f0007205fa6c01642fe2cc047bb816166fb0005e7b0ec61b00126d79ad801a540d8d530ed8fc000ed5a8297c36003ee3ec12),(4,0x422222122022,0x26e4db61f98b800144743087cccb02a601f4e00128f284366b6db360a99cfb66),(4,0x442242142042,0x6da1b6002017bf4c022d7e3304bd8d864cc2d5c7680cdb6edf8b3a3306c604a63dba),(4,0x404204104004,0x1bc31992d04506540a757b03606809ed1316fa798cd535a0001f2bf46308313157a3d6da699c8f412),(4,0x414214114014,0x13001837e09b276c0052abe4d82c9fa94c825ea860002c7e86283000683f68653e035147d82801fef6000878f16),(4,0x424224124024,0xdb0004e9bdd80210527ba6098d0d0cdb24a09a36ff8019e5e806418365b054ab9a2),(4,0x444244144044,0x1004df9ecd2013afb2446d9a8b047a79ff606c46205ab8001b4742360254e609bc80b584274221fa)]),(2506888,[(4,0x400200100000,0x236dd9b6dd8c7b9f9b6d9a6c0bcdd1c9e440130004ffd87a417bce1fb600194fb2),(4,0x410210110010,0x1d2f3626db40808bcf58099b6005efff91a5c0134274c4d80254f706306084301e683be86df2),(4,0x420220120020,0xd8015f3f62a37c9b65d5035743200d0b6fb4c88c1d191b60002bc7c31833c777e80000e9ff97e779b73d6),(4,0x440240140040,0x6daa55ce985409c1834449bb020001b6bf6f36d81b4483f90d11831c1a9ca06a20a),(4,0x401201101001,0x205507b6263094203f80109684a8601aeec000577d4cc3023358001beec31b046caf414c3e45c00f3574d36daa),(4,0x411211111011,0x36c0327af6140002c4be51043f83dda980494b8f269b005573604d80209df849b87b6d8a),(4,0x421221121021,0x241b0138a7d04d83c95d20f64003a5bedaad8011a6809b68dc573a1d90dea4cf9102666b80002edd8e75c060aadd4e86),(4,0x441241141041,0x8c2d93340118001345e4c1f6fb66b6468ff63083d9b0124fb66fb6db949bf6cc10b002b3721ca),(4,0x402202102002,0x17bb61b6236d130615f3d891b6df26e050697b503236c0002fdfb44646c03278e806),(4,0x412212112012,0x1066b1e25b60ee41da81224b4d87e3dd4e824c5ea3800192bfc0db074d3f9017f36002aef336dca),(4,0x422222122022,0xd8777c1a3040069fd854081b46c00950fa326a606a1fbb4c3f30c0033de8090d95dc3661012),(4,0x442242142042,0xc2057001c9e0001bf76a637f356c5223a160c8538002ea5a7b9c003187b05362cc39e4e86ab6c5201a6902a),(4,0x404204104004,0x1030018c7fe4d0fe80065cf62b62d02fb168368c62901a5bf262a35ed980a86c001c27b366d06c200854ba1a),(4,0x414214114014,0x3603406e7a986090457f800647eccc676fd29b6027ddf60068cb79a4c053e3e9e61ed5bb062e),(4,0x424224124024,0xc033cd35280816ca71b049043bb20000425e8b6c4c95d5eb4e2ba6db468d4001d66f6f13609af52fb53600046a7cde),(4,0x444244144044,0x86d44edb004a1c000833a1a980ae59d8008d5a00d17de66d91708bcf15000584e000140fd8c31abb83476)]),(2622088,[(4,0x900200100000,0xc3601da9e8858600a3c8f7736c9d32bbc6a00f1ef6c986db6c9e6c004d363f1086d91b6dca),(4,0x910210110010,0x191888c00477ff64dd11b00c87eec4b04c0aa1e000f9dafb983f9d6000c40f47a6d8ae40683fe000cebc2e),(4,0x920220120020,0x46db1810bf30001306a0484cfec001023f152a1e00833d0dd36d80000ca7f0299e43b647fc80002987b72b010ffbb6),(4,0x880280180080,0x360091762cdb74919541ce6cd834878003baff44d8004b078b155e503c7900a074266c0003877da),(4,0x901201101001,0x46d4db0eb1fc001835d2cdb835319d00db6ecc064ae84286dcb91b0020d4f9bda03f32e71a),(4,0x911211111011,0x8a1b123f380d67c204646119d87dd9b6fd982a9cc00cc9d0d6053af000204f54427e0b2e3c0010e3d40480e4b5a4a),(4,0x921221121021,0xd800df7fccd8264fa053011a5b0d96c00e6fdf26d81b6d1c8a80223879a2),(4,0x881281181081,0x1180268df734f936c00db4bddb46d807e525f24da021658f4339f7b7305b6c00120bc8081ba),(4,0x902202102002,0x60feb7608c33001f1cad804985840dc1b6000e09f3535b756600064d7496a0c0027ef669b6cd6217379d2),(4,0x912212112012,0xc053171e8980065401f29000214bed86b9dace404e7bd8000e51e050a4c04276800016f7f136c0cd2f6a04900961bdb2),(4,0x922222122022,0x30c620fbe8c980d7758010641e00df260000fefa0450300d41bff071003e658002a174130be9e4129807daf6cc4301acf800293d886),(4,0x882282182082,0x36c30abef2784cc2e3b0dc3cdbc2147a1bb513776ada0928a0240cfc68894018fff00016234148137bbdd2),(4,0x707207107007,0x3036d7000b9fb004db6c910268dd216fcf34727489ab46c000303f048a162336),(4,0x717217117017,0x36cdcd8003abf54436e07a560225b2801e616a97db8a93cdc2600b5b63c894b009db6502a),(4,0x727227127027,0x1833a1e0014225ea8153398b03fc980207300012a6a06b684d84cf4429b689e81e70294f81dcec00034a3e120db39bec82167911e),(4,0x777277177077,0x61b343b4600b679da6db0044bdf446f9413fbc003f4fd9a5cd700152f4044001d131e283087c003a43f92)]),(2392712,[(4,0x900200100000,0x36e37250379e8430018f07b766db9670f400043defe2db600194e0000a17e560833afa0254481a20230000c9380db120e6e6c5a),(4,0x910210110010,0x1b25c393f1aa1b6ee620000946de8ec0425edd27400df986a06da61e3800565a32530074d8bec5ab97a00e261bece),(4,0x920220120020,0xdc2ae75de3301f9c6a0a90064d80047fb1891b000dfff2896363015d52c00007eb90048006effd5280063cd1fc1b21a3b5763b5026),(4,0x880280180080,0x8d5612b9a3363fba0ef330f6a3701c01367d0e1141be36d8531ab98b881e05447b133f5b743be),(4,0x901201101001,0x6d8055254fc6c8db079b6002aa3df06d80518d5fdb2c0024f973bb0c21fa0945060581b6dea),(4,0x911211111011,0x1e8ffef3f26008e61fd230d118e73f9a26c60c0005c29ea6dbb4db0d4e857f64d9282e002fadf0a),(4,0x921221121021,0x860b9ed582962f3b4dac849d14d8036df800099bec5886de90098a7bb53023968fe4c6ac7803edf78a),(4,0x881281181081,0x38edc80018d67fcc1177b64c30348f87ddb345ef001539f2460c00c6bc0002f0f12c1ad074bd8f4bf9c210da2),(4,0x902202102002,0x243125d7a0a4037f68d51400025bfd0c044b6a12a01c1983fb109be1f001241dfa4de1b52fa01b4df2),(4,0x912212112012,0x2300723befca1b2736c0033e67c910c6fd1cf9d36d910c10159d2022308185b8f0000783c90002eae8000155ffa),(4,0x922222122022,0x36d9a84d8263c97800f1789e8c08ccb3bf596064151f38069463e11d89b812637dc86186c6d19a),(4,0x882282182082,0x6db00bb368e1001b414fc4db108007f7de222726c54d80187deea848eb9b0005dba12),(4,0x707207107007,0xdb500520cdf2086db17bfb7ba050860001c4fb859b5e86d530790b9ea6009cec20c66c820780afa16033feb6),(4,0x717217117017,0xc26d5ca6dba4c0c8c1995401a33204290600058ce80886d82d800b9fda2),(4,0x727227127027,0x4600091aff3308ca96ceee7447c90076da8032003b2b852001996000463ce864dd0dba596d1b2),(4,0x777277177077,0x50694c13c2a168e5a016c315468ddf722d85c0e9e86db2218f71f20c000b4f611e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(2364040,[(4,0x900200100000,0x6df2906007ff8ba139b0006153fd5b000b28bd1a6df9b0123367d262a68e8ab6d92),(4,0x910210110010,0x3a2780281e1232348fb1b74464dbd236dcb23017d8fb873004929ffd3601edaf6a52373a),(4,0x920220120020,0x191321b1c3eead39b6017f7a153065af6e56dae55875decc0044feed82a7fb6c59b6000a39e86e06c4e05d0e),(4,0x880280180080,0x60cbcc3e722461eceeae86cc74abc000c5bf8a1b60e4d92db6e9e4206d28a06846c089399a),(4,0x901201101001,0x26c000b96fab6dda6e8618992fe829b67c6a02f452a180005867a350c01b7e60c9ea044a1a370b6009e7d78a),(4,0x911211111011,0x1b00c1e7636151c600143f90d62001511ed0c1e87002e8e84584eba00106bbfca800ddba026164fcf0384f01fe6c000a63a86a),(4,0x921221121021,0x11954dcf5984707003ea3ad11b05757123c20e10247db0c5cdc2a6fbac0022b7b0000d8beddcd8e45dc862eda28e994f42),(4,0x881281181081,0x10d8183f9ed1aa6c0187fbe583744c002887623325b1e6d8d9854f474c9d31b4021bcbdb001189fea),(4,0x902202102002,0x213b8bedb036c8423710fa3999292fc0000515ee6401bafed834436db3db6db3c9185bfed096),(4,0x912212112012,0x430335f580018b74559803d6fb280da6c000df7f636db2586599fa3b186e1304343a082c0f364e),(4,0x922222122022,0x800075cfd361a8da9d1da30e9903101bbc001021c29183ecb700019e390720296330753601a0f436daa),(4,0x882282182082,0x3400059c9fa10042dec000689f753f68c0082c7b14000d2d80006dff29a000204f2500889688980149f0a21c2),(4,0x707207107007,0x4c000a97eea01f3653c1994fc02c0e60c6db24db509d70109e8c5d30007b8fb904adee000883a32),(4,0x717217117017,0xc10193f1c02091430052f68dd9b699be3ea06b165ee008cf79801427faea80c1e1781487effba71e97b7a802511d63c576a),(4,0x727227127027,0x2eae6fd20dad99b9e471c27b616a8f1f11b6016f27433d9c439347323aa7906f136c760a7360458dc08a5a81a),(4,0x777277177077,0xdb6c20031547b2781c2838000665c661b6da26d989793a3c6d84028e9af9b000142fe06dca)]),(2663048,[(4,0x900200100000,0x240e7a3d9ec0014f57dd98114b9ef5d475c00ba6ebf6e61025e000b37f1236c5c5ad4f44336cc59b60227f9012),(4,0x910210110010,0x1201b19f35301307caf2005dbb0ca0059fd0919b466e6c784324810111b6c00463b7b36),(4,0x920220120020,0x397601d3e8e8c364cd8004813f26502171fa0000be7e1100aa2e001b25a810845c38fb6d0226c00b664efc388600079cfe8e),(4,0x880280180080,0x308f627ee1d04048709841e9800a94f836db948c8860fa183236c4db6e5e),(4,0x901201101001,0x137e4040387b570c938000254f00c0d81cfd3b02984118d86190740023a7faa1b0603263f40c002ef7af86),(4,0x911211111011,0x1180a5e66f6086cd236c0001ef1f93b6777bfa198c303522d4f6acdb01c6255b0acc01b03e815ec3fda0fa72),(4,0x921221121021,0x6c03124df44400961b9831a032264366bc0d993f3a201120f1fd2a0d03e2b7a4a43000008e1eea0ffef800eaa772),(4,0x881281181081,0x68036bc9a12c0d0afdda441b370674418453f00275f4553686dbb791b6e0ac1b06e),(4,0x902202102002,0x616239063a479807fb8ea16f25cda3a01765ca7f412a860258f6ab66f1539da6c1341e511b14b211fbde),(4,0x912212112012,0x628dfb0a36da26c5260ad88520dbe57fb048583f807cfebc0f20fb7f206296000a0df7421402),(4,0x922222122022,0x9b036db6698000495f6118a46002e67b6ab6cd36dba7a1ab6),(4,0x882282182082,0x1e558b6c0009f9e65b0003e87e4ea1b05cb470001051a236db00164fdb9a3152296f1a401036fb6736741c73336d92),(4,0x707207107007,0xc10190146ad4099b2217b0dea0e924afa804a421ca1b4026c0c17beed980224f00015834213ebcd9a),(4,0x717217117017,0x1b069043a00b3be009e38000989a0a6d814f1fe8636c003f8cfb4c0dde7dd1b30021649a026dc919746da2),(4,0x727227127027,0x1b6d9db62544f034b48c9061ecbd1bb4da8328761ef433618137c83d2803325e0003fa7833201ce15741a),(4,0x777277177077,0xad07bd6db6d136c035a1b0c6cf8af5d0e221e40000a53d084000364be1886de886d92)]),(2433672,[(4,0x900200100000,0x617ec2df986a986010b762db6c295ccfe80a06dfa000023d78992c4980050390f9980887c00fc927c4db004359f56),(4,0x910210110010,0x1865076db6cd260000fefccdb14ad529ca8d0368b6000efabed1f91980013b79ed5405cbe07ad18ff26),(4,0x920220120020,0x506a32ee80000b2be1c6e0f460a3010d5ec306700208780094e1e8100be8f0007d0c864f200b31da819a14bc9ee06e),(4,0x880280180080,0x362927eba08800022ef048bb50d36db44d821e3000c8fb0749b74c36dba301053c00032ef82),(4,0x901201101001,0xc03cbfa8626d93845cd844c3273f580042fba8a000dba600018d1e4c64eb005d1b086db6a8800b57eefa3211330c005ceda32),(4,0x911211111011,0xc300f74b7d18083fc8126c01b7bd895000163bfd5b99a8e9c6c120841a1a6c00340e0000927e56004747800054cf86),(4,0x921221121021,0x2188327e086a1eb6c10e1f7b1100109487d496bd0dd86000062ffc880059b7d26db5501f67d00001027b66),(4,0x881281181081,0x12f68db26d9a6c001727c49b000ae6f34bbdd000958bc84368a0d34d0136db44a0d92),(4,0x902202102002,0xd637380815edb240818003d1fe6306d82680657b9b0410c05873d02c8d8000630f17e8d800493ef26),(4,0x912212112012,0x1036e4c1fb760f59b673d2d9f01364cdb6ccc1127b60c80cd63a2903358ec42),(4,0x922222122022,0x307f44fdbadb100130135b4640d2f1a81262bae7c0030177db9370982d5e6d5f3008d23a02),(4,0x882282182082,0xd879e43a830a06007e56fe5321b9f6c6820f1ba0561c4be002723c9400091dedfbdb6f400abc07526005d2fd82),(4,0x707207107007,0x308f98037de72506a1bfe701a87264117cf2a658000576f7e46000bcfe69182eaffb0e165b2001189ef16),(4,0x717217117017,0x606343800160748236db84402dff011d440f858b1df801289fcdcc158380129395b6db34db6133780834e96),(4,0x727227127027,0x7f7c8cd02c7d6001981f3a2004acc000fd7b336c01add7a26d5e471a1187ccef0001353c188db23600eeb64816e),(4,0x777277177077,0xd8023a1bf4d80260f6e598a71f505360d86b00073ad8c4d93b0887a14d801dfd3dd262d5e6003bd6e650003a55fc6)]),(2531976,[(4,0x500200100000,0x36db55a854db60023e791442d7b761002a188f83a8382360981262b8001ae73ad8188fbd6),(4,0x510210110010,0x26c02d995fdca18248db0001f2713cd822673000125f94db34d8047e1d81180c98f6ecc1b7bda886001097b06),(4,0x520220120020,0x405b14d191b077174a6d632e63a3d64ef3fa027350060518c003fda8139b00d933b0660120b89e),(4,0x550250150050,0x32316db00675bf741e9fc0308a3c8db062e436182980c9af44acaadfa126061edafee360114ee76),(4,0x501201101001,0x1850e86181f612791e200344cf2303fde0040fec150b05286da2a1c0b60374162f77801067d9a),(4,0x511211111011,0x2886d8766c0e9c77b14c0e9ae6a2023fbe8804a800449b0246c1a2000093cf25b2f60a6c13e),(4,0x521221121021,0x6c03596d823025c819e69b7c6018d4f7c8fd98098f08188a0212feb3fa23102905b0000101fb886d8a),(4,0x551251151051,0x229743002d533fe23ff6cb322db9ab84000284f86836286b1a34661131c00263cb00144e482fdff21b06d80243fdda),(4,0x502202102002,0x13dfa000b477e6641cd82d1aa400717c000608e462081704c23b11a0000963df9b0004b7bcd9081d74be610c0014a79a),(4,0x512212112012,0x6c1674b4436df24d9619b24478001381f8f14af434d90f52ec1d43194fc0119ae96),(4,0x522222122022,0x23003ebbf658183d4460213247b336dd9b30d5b06059e2d0d9b05bb5bedcb40712c9fe2),(4,0x552252152052,0x1b6c56e6b4243f98260518fee48007ebdb2306c0c966ba40a21b6ccdb000b9be480123b8de),(4,0x505205105005,0x436e840004ebf926a91d83102708f4e726013244f98c1858c6e0004b8e97cdb0000a13fc605e860009d37ca),(4,0x515215115015,0x21b14c146a23ecd0dc1c012c64368db024fa7a9390021861cc15d0debcd82daa798c08495a02),(4,0x525225125025,0x136d950db68cdbf34c5e28007740f60a300f96040f87f1b81d0600533f26),(4,0x555255155055,0x30b15e005323f44600463edea6d8002087908024298003c374a54305f67feb6600b3b7000fa5d8b7900d0bd800072ee6036c20b1f470e)]),(2376328,[(4,0x400200100000,0x1b600a9b1e0280340d3f788432b3adda06305efdfdab8808f57320f0be00cd9fba79d8114606c2360b15e001c7f62),(4,0x410210110010,0x20a4bed1e1b013efdf26d84f04fa34a1800cadf36690706db62f983cdb47078310179ba),(4,0x420220120020,0x403d2a600098d68050c01d1f000456d804c343f8009b3f64b60025007a39b0188f1fc838e700537e879b60002c73dcbf590c00b7bcf8a),(4,0x440240140040,0x1c510fb282d2d77803edd415cc339fd000008e9fc6db1799016a2e6600b0509edc3cdb6db9b6db2),(4,0x401201101001,0x2816b8c0091d94084c0b99c39004c0d6980071fc4b6cea4a2761d360005bdf89b6275fdbb10d047a5c841981af52),(4,0x411211111011,0x30524c01197bdb6002ef4fc9236417946f391b6f530de7ed4986486f9d85efe0129f452193600d3276a),(4,0x421221121021,0x622c830007d3ccdb00135e7cde6db600438de46d804e95a3a6c3de1ea18118190d53358f391b00cd63c802),(4,0x441241141041,0x10c045a96a1c6db2b85c3d435a802598c000e5da021d3e80033cbe29805154e8c6218035e70f04a4cd0013655fd1376),(4,0x402202102002,0x3039a57459b2226c01d307c9a9af3001ceba099b038b4e8265ce62cc0eaf6291b05968da3a600142fb46),(4,0x412212112012,0x60001157b45b0072f37bbb6bda0e43e72834924d5a134d075b689b6c9cc180952f402),(4,0x422222122022,0xdb6210db66a145eda36061807fa94cc1ca40a9803c5e4308c1073c003dae501a4000d34fc140d8001e2f82),(4,0x442242142042,0x250d4c26dcb6051bfd68c0c00ccbdabd36ecc80015c4f8b40b5b21c184dd7cede),(4,0x404204104004,0xa060025cfe2ec88cfa12236002d68fe1b6dc26c009cff34053575006a1811e260008e1e40860a8a960001eef42),(4,0x414214114014,0xc137e7c2b6d136000089fecdb46609b0e00254ba51b07ba5bd9b2360000463f4b01e77218e),(4,0x424224124024,0x46c0008ffec4600a4247c5360266ec364e47e8ec08d191d10ec002fdf60e624c7ee02918a),(4,0x444244144044,0x4020fce236a91c9ec04ed76194db04462d80c7b30a481c38300026b7026c000ee07c2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List ExplicitEntry := [(2360456,[(4,0x900200100000,0x8598dbef8c1c55800b579dc21b6afeaedb475b6da221801e3de6aedd1b6e8c18d00dfcc0a461ca),(4,0x910210110010,0xbc6d0057edff6360557f40c99b0503aef586dbb4db6d56db0006584f366c8112ff3c290b190dda),(4,0x920220120020,0x46a8dbf5360211daef9209860062fdc059b007771c246c511800410f0236dc2),(4,0x880280180080,0x4c16050743330004a3fab11b32300959b0cf30aacf4821a0d809f5edaa605cfedb6e6ca810742),(4,0x901201101001,0x2887b6dd87fde401241ba640149e84cdb014b3bc00008939810871a0063ffbfd40244746ab6d82),(4,0x911211111011,0x2005a29a842db6d1a4c6d800395fe22cadcd5b6c13606556f9859c0de65ba12),(4,0x921221121021,0x4600ba5fb23600617d688005dea6f74a0d800181fb24d8f45f55700810000aa0f728860030bfe6a0058e72a),(4,0x881281181081,0x36da04b72d400db001eeffe90018bfdcc4757c00203e081ec604c6ec00acbe46a1ba10cf1463e8a36dba),(4,0x902202102002,0x26c0969d7334c181e2e8e4d04ccdce4108c006bbffea0439f801c1ccff4500002727cd3018d9e00075a6606e4d9e),(4,0x912212112012,0xa00c8dbda9d83f426da02512190c150025573573661e360258ca0e67860eb762d32b862e836),(4,0x922222122022,0x64213d83000118f0b608c1f6d120002a8f60a5f9b7cc50366e23073600b05bed3bcd000a970f06),(4,0x882282182082,0x137114736260cb1f081a3f3650c086dba6d070adfb0c60c5b721c9802ad746236dca),(4,0x707207107007,0x6e1216a74366007bcffe136db1310acf0082ddfd4d806ac8da0f5b768864654e00120b457169f47a),(4,0x717217117017,0x7f4f00a39c789b3ecf9800332f200660103f8001047846a4e01e9b000318690322bef4646c0695c001f8d8342282a2bfee8836dca),(4,0x727227127027,0x1b280e449efee4db879b2c2426829b44ca42dc0033fee2c003d82bf68200d85edb7c580239fe1032),(4,0x777277177077,0xcb88fc011d45f130082ae00021fe6621b02c7a9f19b580139bb4c04dacd791d066fafa1a366e74a507804ecd192)]),(2688136,[(4,0x900200100000,0x3904f03980066cfa2df27ab20008fcf926c7893b000bc5750248cd360146fa19028d8548c00a5b7f4c0567f000549680e),(4,0x910210110010,0x36000c26f25b0dc64f41a6c0260adc2b600671d2d10004c7fdd1b6db317eb466d83a4570a),(4,0x920220120020,0xd809a5fa422322ccf3b66d833b5700012bf89506dbe49800164f80000a13e2c802627368f32577b9b6ee84e9d1ba12),(4,0x880280180080,0x3e9460087768ab615767a030eab081a982217b0005c9d8a087973011178078da0b303c86a5806e9465022),(4,0x901201101001,0x26d92c07fb983086da371d343db0f92800601b2818c4a36c00dac362d180052bf666dd2),(4,0x911211111011,0x1287850000c41ef9100098574294120ecc33d19b36c02acb0001d2f44192b1f000f779ea6c565a3506ab8302b38000ec3474e),(4,0x921221121021,0xdb6d9182fa9300036ab91cc15e70016b720023600e53879a4836d130de220153fa18361b0f40004187dba),(4,0x881281181081,0x8dd9b009319e0936408140786be0014bda03300234e84533e11164000f10ff942846),(4,0x902202102002,0x36da18709fb80d8c0f47cc804b9b9084f80013e07b3246fa192006ff679b360818426ce),(4,0x912212112012,0x64137f6c000eedfc081e4bf6192402719ec020002f3f82d8c1e9084e626c04f09ca9b6c0142e5041b6db2),(4,0x922222122022,0x46c0014dffcdb466c0273f1e4cbb9e40027c63de223649b6a9180024af81b6d800015dfb16),(4,0x882282182082,0x1437e1067619336e45f5b4029b76c800309791300384ffd9817ef8004969e460381c0f26),(4,0x707207107007,0x23600011a7ee79ce86c002a57635f086f19817ee0e824da3053663981ac5c0d72b366299142b630f52),(4,0x717217117017,0x9fb4d89b0abe3201443dab3047518004deb50b680254f6d9200083d2f22900ef9b5d254828051f49d830dc2),(4,0x727227127027,0x36011dd9fb2db2f1c95d12a6c3c2033916017c0c2044808267dbf586b6f611300815436dd2),(4,0x777277177077,0x26db6458268e91c1b6c218688fb9939b008f83a13418145fb562300e423b0d80bcbee5e)]),(2659464,[(4,0x900200100000,0xfc6d0000fa97f66049d8f4732600c6067d11b0000a31e09b002ed53e26d1ef18db14cc0513fc0003e7f6460e5479b16),(4,0x910210110010,0x46194fe214013479b866c41ae3c780004f1d42968467f26849810d0c011b750248d8042b3d936c0fe17f2a),(4,0x920220120020,0x906c003aebd04002a8d435886c001346faa81bcfc006aacfe4436d8181757b60902130f6a607dc3d92),(4,0x880280180080,0x127dc02d473e1108c78350e541864b00133fd02ac1b76c6615d4019cf270002aafbc6603bc0e400c020df6c9e),(4,0x901201101001,0x19010137452f7130b4c8e98e4dbf20389980041bcc991b626367af2024c284ff0004d97956c00249af8a),(4,0x911211111011,0x480001bb7d860df29803137c00055e3c4da33b390ddc4600c451fe3436c526001187e10813a6),(4,0x921221121021,0xd00091afbc4f5e600a8b8000a4f4566db05b01591a0260865d7e00796b8c4362232c1ff08804c2c7ede98241b000db39bf6),(4,0x881281181081,0x36c001117b75825ee84bacb462edb18a166f61c90102ff414ca780dbed27ede50dfa04d3e1012),(4,0x902202102002,0x1e277198002921a52d98238e0005b2eb5001541f6042575b90446002297528a009d2c330e421810b51f0000611ce6c5d3e774356),(4,0x912212112012,0x1b6002aafb1b00d7027d3360020a7b016afb000332f629a2288dc0031375003655dc7400015c5e2983358eb020c1a),(4,0x922222122022,0xf02825de850947982493ae0005fa6fb10c084361ee5236d4420a4065e889b09164e702304863c65012),(4,0x882282182082,0xc04037956027b9efd3600303bd9b60472b30609b6d9083c7dc00e59a82a201427c012f8f8130007ce7b2),(4,0x707207107007,0x61b6a4f7bd0a86db14c0079dfaedb7c42dc00322bed9400c2643d941ba02),(4,0x717217117017,0xdb6e484425e007626d95fc27a096db54c43636db7688506b54525d1ee800b87ff8a),(4,0x727227127027,0x9b646db6e8a0006dbf76442c6a0d930410549dc00207f765a00dfc8e44dba),(4,0x777277177077,0x8023838005736c20704c8005c8f42336d3c6fb43190ac0365f21d26c04e7e000d0fcc5309d65cf6e92360171777c88c017fe5792)]),(2430088,[(4,0x900200100000,0x6d9983ae3680536d800089bfc306877cc99744066640f980215bc862632b00141c6928824a1384218a),(4,0x910210110010,0x3605903d9991b26db6a6892ec0054bc6014db08028ba81886db04c3000b8477e9000cb580004a7fb6),(4,0x920220120020,0x3601bb730113ff60c19b56f4078773b0df8659d18a08030958009c9e666c01ba7000155e80c8ca60150b9c402ef7000f93426),(4,0x880280180080,0x9b136c184018451ee42008076c526c800008d3cd30fe6f52829a2e74b10c04061e84e),(4,0x901201101001,0x1806886000842d18db00065df5730312b9ed0803b9c2044db7ca18015977236ce6ed8315fc05d1d75096),(4,0x911211111011,0x4349cd9c853b05a7edba506ca008f50830824b2b50004319fbb9b6000095ff630fe00ad9e0000d0bdcb9840cbdb6ecb60300203d1d2),(4,0x921221121021,0x6c003da7f740c3f00b939cb100b1a1d8d76ce4bae75300836abd0d803f4e0006bbc0e40151007ea275f841b1bb5026),(4,0x881281181081,0x6db63127ae86dba980b334e130b8536199b16ec5c001051a290008261eef9b0099c7c0d9b191c00217f396),(4,0x902202102002,0x10c04e15007298578c017ce80e64573f2086c67238d4196db3b502d6f72681b04af3d0d1d80c83db56),(4,0x912212112012,0x874a7802a7bea58090ed43d9086e6f96a18261887f7bd483105bdca753cc41ff400096c3fb2d9c86df2),(4,0x922222122022,0x30c1623b90e30bd1818905d0e140002c2dfa4c0161580005cba6246634c366931671a4db901bfb00185f52),(4,0x882282182082,0x1b0004c7af57a12000010b3e535836f8a26a1a227a0261803e7d00802e2643d480421e000a2b9d46c32474f9d816),(4,0x707207107007,0x6db6c022f6c21b648963306f039c688936d4c034ecc2923001ee89f06db46),(4,0x717217117017,0xd80246300017eb88d88b20c0018aec2a475f43710133890f74988eeb800879d40c800196f825048100047ce792),(4,0x727227127027,0x13646c4c469d1fa21825bf0020ff5043000284f04db6df1b6d118001ba7f80d8ba3b6),(4,0x777277177077,0x18176f4336c4c5efb7e980596fd81814d07b0444ccc96003029c4b027bf324685b12006677f80001206a16f6db7ae)]),(2528392,[(4,0x500200100000,0x50483f66de391a2056a81c430db552c294360013263d9280c1b30037a3a8091b6d81492674f6),(4,0x510210110010,0x6c06cee001885c8db67c0b39d115680009efeeb0607e00237c3c12000997bf23600b09dc05200157b620c089fedea),(4,0x520220120020,0x6dc9b60027d7f126034cf13d9b2fbe6c526c00ee74f18f68a999187fe0008657930885d1c2),(4,0x550250150050,0x30d800281f7580421e000773c812906d809b80bff7b677e6001b1686940ecd7802870f136db6cff35106c061ffb36),(4,0x501201101001,0x3074ae62b65836dfe9c9180bc9380db00125feccc5ea7d1badb94c0359f00040ff629801d5f432),(4,0x511211111011,0x4d93ec03b60fc53601e2b4ff1d03fd6e001d87905480204d4316dbe543626cb59f3983a),(4,0x521221121021,0xb6590048605fc520d8027ef8000709d6983701b404080047d741a6db03a6e5000a72980005e7d498891fdb7694000135792),(4,0x551251151051,0x60cd31b10a4afa0cc01c3e93b526d884367cdb2809a623bd5d34444306df67b5389e00269579a),(4,0x502202102002,0x36c09abee88500d3bc0012a79a6c60a180009d7fba3e57d84328000530f54b028694c32000aef000249c2026),(4,0x512212112012,0x60dc886d8a3836dd2d93f0001fdfcd8a877000d3de260fa25cd98400edbedb9680099fbece),(4,0x522222122022,0x6a001473619b4c1cdb7010da26cae924e1582b6676214c0267b8000f4fc246f07a2e61032),(4,0x552252152052,0x4006d99a137284296fd00a6c06cf5a869b0186e1fe4db21042b19c4b826723600091e7b07a22b58002cfbe7ba),(4,0x505205105005,0x30105ce8301ffe3444e67b313ec22b19e6c136db684406c1930d4a933638a00ad180f8a),(4,0x515215115015,0x6ca7a3f9c3cc00037f7c38c1b75b467678a6f4b9804c1b7a3a0c3b7360e2ab68a50274d7001be1762),(4,0x525225125025,0x36d9a800c930c045363378a3c450604cf761d50020df00013d7dc9b000b11ea990e66ac003fbd801005717b26),(4,0x555255155055,0x86db866013afb44c5e0b47823f4cc0b09c8e566da402c9bb8fa09d8075be56)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
abbrev c10g10 : List ExplicitEntry := [(2630792,[(4,0x900200100000,0xc3611aa3f604378e60f9db00096ba2a3e1f00812390b63000a8e1ff15d2e6c93687dab0e7ab6dda),(4,0x910210110010,0xdb33600012eff110c0042de2630fbe00236fda6db748217868fd360445c60002bb6c70d000110f0a),(4,0x920220120020,0x120000c0fd58224f6e1315eff60002592bd96d9a210e321afd38436e9580733de000306f6e9e08c2000053e8f06),(4,0x880280180080,0x18000ce38000517eab50f95086ac06008fabd80281674c00b93a132c1838d276a0646d802c578000477f253006f53f4d34979ca),(4,0x901201101001,0x181607c0013f7b30581c0089fa7a2300050e2f03604ffcf536db436d87948cfbe4401862fdcbcbddb000813600019f74c6),(4,0x911211111011,0x80009dcf9be027afb64cc0365f0001fae8b30530cc054db0000109fb11c17005752db6dd9b6004f421e8e),(4,0x921221121021,0x3604b2577042ce005040bd19b6dc03151d0c7c07370e2f7dce9b23e0117f90445c9c9d300827a22),(4,0x881281181081,0x69818d70b8010c3ec0a60266ed26e9654fdb0f8c060c5d826506d89e108d7c0003fbd0e),(4,0x902202102002,0x3200034ffb8a63b40c05b6d77822ad6824027b3ee5480a69700155390736c4532f0005286c2a21b00092bfa38300333e7f06),(4,0x912212112012,0x44b67600149e8e460d806f707a29b66b400087ef1736d99b6c0098ffb548142239a9b612355ec1a),(4,0x922222122022,0x6d073b0cf4b36db22ddfe019bdded9c2067975b00293d39530261780053fff5b6c9100003e09e40aef2000b183db06),(4,0x882282182082,0x8e83cef9801dd61ca21b62e3003860fb610db64c3183db54c003f65e89b6d0d8012d97c2),(4,0x707207107007,0x6a5b4371c9f0016517db30b37d394201ed81f2003364245f000d077412013579201a620000bc3f4040c0058579a),(4,0x717217117017,0x60c09c00b15b0082a68f314c5eae733499bc8000f24ff4db62b04f5f000983b50903dbc5918a),(4,0x727227127027,0x20b8c1a01b002ccd059347c028e68c615f7ee1a6c012c0e569fa38e1a310c19a),(4,0x777277177077,0xdb005fecf9ada9b19800a88d09989d40e75881b38007e1a802260ac015dbb063602a87c000a367b221b600491a7c04c67316)]),(2401416,[(4,0x900200100000,0x1806ab600071fc2203d1ba646adb0dc75ec3261a4c5e0000529f8a360367df5831b0b03e007219e26dca),(4,0x910210110010,0x335398139ced8128e9544da408d36c78e6f43222b97421454f7f5026140f8c079feda336c0037fbdf6cde83a32),(4,0x920220120020,0x2860028e3dcd8058927b30801577bb36cd360045a7a336cd0b5ac86c18af8b00131e000122f62),(4,0x880280180080,0x40021a7d286001463c936019f7f200db00084bd8b4d93607af3dbab81c617c7db046cd0b8399a),(4,0x901201101001,0x2012e1f000141bd4608f2bd8d78400918fc20531168f3c4c23afc002bbf036dda6039d5ec2174fc01cea2f06),(4,0x911211111011,0x2004cd36804d80158cff26db6cb6d829b746ca5834c86e830181610d6790b334005c6fcfa6),(4,0x921221121021,0x16df21b564c2c860001a17a223e601eef42d80413fa126d443967373011c30009839d9400254d400990974c004fafa812),(4,0x881281181081,0xa2055a7bc0b7033463b0891b78b6d03468c8b76a2004f5fbc49b14853cd99b6b0a6),(4,0x902202102002,0x183478e000853d1c6d800773e69185d06c00109f6989fe6c0009fb08351b7e80813ca1d2745a1206437ac20005d5b7a1180188afdd2),(4,0x912212112012,0x6d804b7fb6ea808d8fb7bc47aa18016aec28c36ac603011800e695a43232354c5e13001fb762),(4,0x922222122022,0xc36df2c161ce1511a000d7bdee6c05b3d97e19b0128ddd46db0003f5e2840013bb1fc521af15b800678d419e),(4,0x882282182082,0x36dbe100fbdc862c1f87b1f7772b638db000041be0891dc002e83cc0801c897800042ef44b037a21bc6),(4,0x707207107007,0x4da86368f1cb9d040179f9b24469a224c3b235e247fb98071b6f3a6c1ec11e64222d152),(4,0x717217117017,0x224f02aa719b6daa6df8803137db223000b89eddd306658976a24060030bfe6603e9e56),(4,0x727227127027,0x100049dee88dcbc4610cc384d8631af42c29135f62a6d01c54070a8116bf44a),(4,0x777277177077,0x286c91407634c8aa1c002d9608029b001835e058026db6f1619cba1b24c200f3d9984acd8f6)]),(2671752,[(4,0x400200100000,0x4c005e1e788be7d06053edfea79b6001053cc9200ee4175a2002c7dffa88a004985741460c003f1faa6db36),(4,0x410210110010,0x6180260f90620d321b74ca0baebb90d8007aefb74db648c189738206cc0d0d8c7de01b4fa4adb46),(4,0x420220120020,0x369c977000919f413149ca8243cc0072ed40d36021ccd7f270625b5a0bce61d291e88b6c211f53476),(4,0x440240140040,0x306001433e221829c27db16ac05f8e39a27420151d1aa50042fbdaa8c0cfe4e6004c9df801b6f8cdb3e2217e501a),(4,0x401201101001,0x2188fa36d82db62703a9fc80a91a6a1aa00247de8941b04a71b905066cc1f6761d920433dc11dda32),(4,0x411211111011,0xd80175dec48245ce6cd0d6f64303025ae7dba736c00f93a7a0ac8e6000be078a621839b6ccd42),(4,0x421221121021,0x20dcf71809382701591e404c4000917d0c2502ba01c98a61aa2183994277d8c10991fe9ae),(4,0x441241141041,0x1b6007710f136c0346f3e4cd9fefef0001ed69a10c002e67c136008386fc1b663a38f4e7307cf80227e410fec00ab6f2c026),(4,0x402202102002,0xc81f8493e0358f800115ba9360fb56b000f1cbad36c1360308700032aee6c04c1b12cd5b9bf6d800033ffd6),(4,0x412212112012,0x6da155c1940e980042c7ba621c9eb76804c1b4180084f5014cc317b2837088412ca499a01b630722b73a),(4,0x422222122022,0x1ad000024a1f2cd826c002187f93601021eda26079b7b75b002003f92100409e178a40128dda80a),(4,0x442242142042,0x37b06eac5c06d802e39d2c9b651c791c002f7db1ea1c61e8d89003b0ed4da2037e6c1c4386),(4,0x404204104004,0x182caf3b066db0007297db9818d4d4084531a80a641dfa9e6c72df92bd0c9a811182),(4,0x414214114014,0x120df9b0037f7e29b001e847f917b61b018bfcfc33058af6c08dca601d6fdb3685268da2),(4,0x424224124024,0x9b43d8f7707d019d09a7a969881f47540066ec30084bb5200735bc000146e8cf9b6fd4c0021bbf8a),(4,0x444244144044,0x1b003a47d9b02d6c009ab0001177331924e909110b170e834db6002169f5321b173648221f01509ba588016eba23e)]),(2442376,[(4,0x400200100000,0x3637b6d8a6db7ef36d86c82a3c840bc87e74737b00a3439a26010a7d9aa32abc0085dd836),(4,0x410210110010,0x1b11c49f9110db24c214f7411fa5d2005e0b0d3d9b600693bd8a0876bb9d0d936f16de8cdc8480a),(4,0x420220120020,0x4627e7c574336c5bbf000f1f7414db76829776000eeda030e6fd12c15a6e8c5cc1097350cb7d8000ffbe0e),(4,0x440240140040,0x179f01596882737cd826db005ff35066860002aa7da6d802f9f6d48c10cafa01620800f800aefa01901012),(4,0x401201101001,0x8c0ce4a6a046d8240265f7bc6d80ec4f7aca18002909ff76db0000240fd79d8055cda7032983a346),(4,0x411211111011,0xd800d0bc5703593bb02980c8934226ad1d39b0049b63c8c1ed7805584bd9f30dc9e003b81ea80eb873be),(4,0x421221121021,0x6c6168c658106c007a7dee510db73607ff7d8349b6079f67b04b6411c7e4f30b79ed022870005b97226000d07dba),(4,0x441241141041,0xd89d4e003f6ec6f0724074426d86469d73023698f2c61fea42c060035fefbb6dc3ce57a103d2900ad4197ca),(4,0x402202102002,0xdb62797ac7434c8c920054160005dcd116daa21800769bf47b00dea70000c234c5300680d41c8b79c8002065de4e),(4,0x412212112012,0xd803469b0ab6c0087f7ef5181dc0059bfe36c4e1af800087fa11236ab17f4bc4f327286daa),(4,0x422222122022,0xb03db68a180120de09640e017a8f500c534f200042e0f8a6db2239b000663f54480007e7bf48007274f07e),(4,0x442242142042,0x4083279e361373e40800220f2086db0640e03f9928de000896f264db150281f0020e5ff6),(4,0x404204104004,0xd8030ed7d9240d21729e84978dcc002da5fcda001b23e4e3aacc34472b0074d75264e36daa),(4,0x414214114014,0xa1b0054a34f86c80acca00705cfa3706125aba3d9362a3bb728436ea6db6c1200059d3da2),(4,0x424224124024,0x61dda7e000135bed6db6c550fcbdc001b4f3b6db9536d81b085d90c591b0ddd46c19b00301f3a),(4,0x444244144044,0x9806b56000288eb76db609b6240db238602adb00248fdbe36d8b36d8007982f81b66aea0e0003e37b5e)]),(2540680,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g10ok : ∀ e ∈ c10g10, c10valid e = true := c10good c10g10
abbrev c10g11 : List ExplicitEntry := [(2655880,[(4,0x300200100000,0x200607a87a3d673c49b6a474f61a398afe721b46b0b50066d8a6db76),(4,0x310210110010,0x3059d30007fb620b0000d4ff4d3602300081efe1360181a75025ec993e8bade6d929d5bd0dd2),(4,0x320220120020,0x360017ee1eeb6000963fd1f040dd3b069ff66d303f3edbc450439d36db510c013374a),(4,0x330230130030,0x42c1a886c6d187f580531ec6f0004a3c2b28326d19003607b47a04fd9d8218b843e76),(4,0x301201101001,0x1182ea9cfb4144cbddace689b0014afd911b00b3e1fc92003917f2201faf60c133ff4004fce1a09b2c64d80013364326),(4,0x311211111011,0xdb0159cfd90224e70900c95801287d818ca699ecd360a4ef60001c2f4b52117001f26a0af9a806b8f9a71b00266b7da),(4,0x321221121021,0x1c0926687a1dc8c00577eddd303617d58f9011b63d49fd3d3011178004d97c46c77a1d214a68dc0830f3b6),(4,0x331231131031,0x36002463dcc432f00176ea04b0cf2e0063f747843350b536006a3a3c79b064da985bfa336),(4,0x302202102002,0x4c19a26001865d1553c74600362f3a9e830a3a229bb4389f314c40be00e7670744ae500185183d80020bdf06),(4,0x312212112012,0xa0db00048d7d0d8011b7d138d7001c2751b7891568014473f0267e800136bcf87cc0d06e0008ddcc90c15eb3cee),(4,0x322222122022,0x4003c1fef4d90062ccfa13d6e8d99b001071f6443000c8df16234e866c6180c433694db6000f727c2),(4,0x332232132032,0x11b6e4db16603c8003fda71a05d380d2d36c20af5e9278c477e604616e5803f6713619a6fb56),(4,0x303203103003,0x360042dee436ce005e41f64c146cd4288dc24331e86c846026825f24a8bcc00227fa9b6d92),(4,0x313213113013,0xd0ffa94c200040c2fc0734c6640022c7da91b0ca7fa0336db6c0600027a7ecf9a86c830b006e219f402),(4,0x323223123023,0xd80214bbda82400006e9f244fce8005395e06dba585d5a3622000b8b7bb48d010ab478921806917466),(4,0x333233133033,0xd03630d309d98028bd896807803a10460014437d3204e003a2a7c29bb4436d92c0c17ba81a)]),(2426504,[(4,0x300200100000,0x1631f0010c2fa66c8e8db1536e159602abe7e8a002f09c002682d098806c5ff748a060414c0049db0c6d82),(4,0x310210110010,0x1000acffe4c0010a7f44db006bef451b6dba1667b1c6fc1e846093b9b342cd3506260270f6e1e),(4,0x320220120020,0x200191fd28015fbe000147b30b7936f8b27c04b5d1c3080033b59ec4025cdd69b0e75b6826db16),(4,0x330230130030,0x10db36a0608f4fa190022dfa08d816be9ff69069a307c206c1cd860218042e7437e),(4,0x301201101001,0x596c872b6c5981a16004698410c8a9405fb3800e52d3c2002e4fb7cc80055decd20685ee56),(4,0x311211111011,0x1b30c913138004db1fe53686c007fbdea21803aa6f610c0941cec093b062f8c7f424cc12),(4,0x321221121021,0xd818527916db24a0cc9bce6e96c005827fca90784baf200b01b8a762615df802e09fc09f8e8d8a),(4,0x331231131031,0xd80303d1d3945640066b750879b00562df85307d0a9057a7d8336db566c201cb306000245e85b6dd2),(4,0x302202102002,0x4c00082effdf6dbe7e4d82701de138f3daec05c25ed1ba5b213300be7c00099fc48062874f6),(4,0x312212112012,0x3601319ecc3eeb46fd227e802da1edcc739a6245c0c8c2e97cacd800455ecd3c65a1a),(4,0x322222122022,0x1b005c6f6d9ba5a30092721b158f65e34c1445d0c59b179e1c811858d3d803360208f1b4c5dd2ba0a),(4,0x332232132032,0x136c918000843f24103002ed97e191509b0e936006bd97939ea21b1407d8bc420146b7a83a),(4,0x303203103003,0x236d56c07fef6c5310e94003d0fbe4d800cf350e30ffbd1cc649980006b9ec21336),(4,0x313213113013,0x1b000bcff80c001653468cc19e5f78809bdefddaa0384f002a17fcdb0064615d00c400086eff2fa6000d547e2),(4,0x323223123023,0x1b6c0a2f443ae95868a98052860002e4ca007c7bfd0005938000577ea96033767381b6730005281f69868fd1c286daa),(4,0x333233133033,0x6350568cca1b966047898001726886c0146ba0a6c001fe7fefb62d6738000abb62536421408e9a430163f3a6)]),(2524808,[]),(2627208,[(4,0x300200100000,0x100380d818001b7f61e640005363f8c7cf810968e99847300070b7a336c02d52e98cdc4db0379aa6c01247a83055ae86),(4,0x310210110010,0x103497ef900b1e5ed136cc0b729a136ca060a2617d0930da111b64a0007f750351b96),(4,0x320220120020,0x28000f4af84d058fd87ef10db33703225b43615cfd801b0a27c9b1c14c2f240f786f9e8583b4dd2),(4,0x330230130030,0x683027140e1043a1ac013ec632811cdb1d62fc70a2d1f36e528304026d8006037e0a1fcafc001af3de1b452270054186c12),(4,0x301201101001,0x1b0103e68ab602c9e5fc51f43801b57000295f47ac14eb61be736c0017efbb36db448d3eeef8406a6dca),(4,0x311211111011,0x200da507c5401e216c526d8001527d8d80133fb572056178002ede4366540e4096dbc2600018f7da),(4,0x321221121021,0x6506d8506c19a90f422022af6c8d8050f2fd26e1bc5eb85db600253f8210c8d805424747a),(4,0x331231131031,0x3600cd8c0002f3d0520005997f536c18177d9183af380058ae40998b4f3c0013aec091b60000df7f994355d0b85de4306),(4,0x302202102002,0x2823462fa1a398108eb8001440e67cd8084c34e4004a7f74c8cd6f304d28c3001b6bed8b9b18a67ef41300e7e7dfa),(4,0x312212112012,0x4ccd9035773cee10d050011b7daa10218979eac1733dbf4a0c6842e41b88786cd0f52),(4,0x322222122022,0x411e7410e936d800374fb183967b7e9b6001e81fb70f3b3218000725f5736db26db035cd1b0ee),(4,0x332232132032,0xb38736006e03d466c58055079201a9803e9cfc20045ecf44c36a20441ee40120776527b626d9a),(4,0x303203103003,0x610d5e8f93c10c48750466db013906bf4db70cc193ad1b34201139b0c0001eefba46342cb0003e9eb1098a),(4,0x313213113013,0x6db530e7bf41540254e6c9c8000579f6688c0d5ec87808db444536dd2),(4,0x323223123023,0x45dd0f4384c800aa441eea61e5654349204185fdd26c1a9d6c3453008039fda4602ab7362c85c8e6c02),(4,0x333233133033,0xdb7062ed6e0020a321b548c24f77b34c033fd1926d94dba40129fd898029d740a)]),(2397832,[(4,0x300200100000,0x681b163b4088196bdb15d001120e0122ba0ac80f600047d7ca6d80aaee0005f3a3843000601f8a),(4,0x310210110010,0x108e0db0085db06a6d80fd7efe862466f002530fd0526d800833c5b008c1ea440030dff92c188137b9ea),(4,0x320220120020,0xd90cacfaa2e110db6e9b1245c5d41ddb486641cd309b776d06b8c00666721292f004b9f3056),(4,0x330230130030,0x5068adb346d12210800340fcb9433a13bcc900b5bdd2db06d3230000e17a63617ab3c001749f46),(4,0x301201101001,0x1b6c0b00025d4fd108686c10b60f6a9e4c9e30006ded1d6da21003793bfe0a0c03294ef8a),(4,0x311211111011,0x1b04e7e8ab08d2f6e92f2790000872fee10c02018cf67902643436dcb4c0d565d0c190d42),(4,0x321221121021,0x9bc36dea34ae0298e00087f466ee4008dbd1b12e59bec025d7709005cde85022ddf6cde6c1fd14e5022),(4,0x331231131031,0x1b004df7de06d3bb0e5ac008e9a003f5a1a0249b9906b8b0e64c46db100e5af3a),(4,0x302202102002,0x1b60a5dded0db7c919a5788e430c1ac00b339d36003c1bbf0b60223eef68e3000331d7e8992),(4,0x312212112012,0x632a6e72d012d7005bfb12db6c08f19bf148c00376f8a918aa7afd1851c8c3000bc6f530080fd82),(4,0x322222122022,0x80034997c9ae0170010e7a2a320c301b240542fb8543600027ff10cf38004883ed30d71f6d84018b7db96),(4,0x332232132032,0x40a13dbb6c0e23e0015d1ed4c4fbc60019a9c02053e4c004255b08f364c4947736c0016f7dc3918056fefa26d82),(4,0x303203103003,0x6db2210004cb37a3c81965d43861b04d0005d96f94db04c2ef3f20423c6),(4,0x313213113013,0x500c3e3cab6368ebb538611cebc87e60243bdb26423119b90fd50838bdb800257fd02986d82),(4,0x323223123023,0x18afa3452313295c004132f53cdb4271c98055d746ea4843260be00213e963000ec07d5b303824cefa1a),(4,0x333233133033,0x3077cd1ba9b2780210761e88d8000f67ec9804443dbaa020df00137be284f87cf136c000140fea6da2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g11ok : ∀ e ∈ c10g11, c10valid e = true := c10good c10g11
abbrev c10g12 : List ExplicitEntry := [(2369160,[(4,0x300200100000,0x100e9ba0a3dae00c4f1da9a8428000786fa4db0011b4fdc798ca00020047e4d36038214f066000331fb06),(4,0x310210110010,0x2469c835a10a0d926c2687da998bf799860c3edd7000278e886d827b2cfc80a6d8adaac713527cdb46),(4,0x320220120020,0x6d8021b06fc7f37cf260a27d0be43a2e654bdab0000823d6f4c3fbfedcd8051f2dfb46ae700076cf8880018c3d9a),(4,0x330230130030,0x58f506c004acfd1c20258fe5f9b995e13a1f93368cd4d8cab44d8f6600176b74b66d83f6cb30b369da),(4,0x301201101001,0xc16e01117200628dcc009357a0d95b346c9f7942d3c00128ea00980a07a3cdb6d8a50de34daa),(4,0x311211111011,0xd815baa9b066c0893e7ab6007697fac36f680012d67bc43be6a0fd8a2f200030478ba00234d30a0007ac1f06),(4,0x321221121021,0xd480dcd9eb4dbd8c420167976821360000f6bd18414d411f621a3906a7999801096c02),(4,0x331231131031,0x818275c700010672124099b075d9f7fe88003d2ded920de6c0718ffb402980a580e439360bdb3d1a23272),(4,0x302202102002,0x140792f0046458000402fd460184c23a1c3d304977e7c9b0095cfe89a807c1a39095b03aae73a60b201800142702c08fac0035a73a),(4,0x312212112012,0x1180374fdc1016bb9014db6f0c04e7e88a6d1c221d39201c8bb0821809d360006c3ee026),(4,0x322222122022,0x10727bb4d82e3380075ce7a8758fb036c1281c7626c03d76f460c00070e3c1a281195e0e41843032f71752),(4,0x332232132032,0xf17d0d8c02a87b004460001fdfdadb44d96f4b7c866e41b6298e423800b67d1b1b6d9a),(4,0x303203103003,0x32060c23a1b9b600093ef04a0f4b92e53659c3b7414c0b03c838810fdc008ff4c4c00fb7f91c408836e1022),(4,0x313213113013,0x4d8ac94790860e3be030b823d1840016037c860039af752151763cdb0028b93c191b68b0daf42efa22),(4,0x323223123023,0xc901ed93e7d861f32f6c130dbf086284322082f6768d9a6472981412),(4,0x333233133033,0x8a0d4db7a9800d87ed0c094da3748c3af34e8a6c0231f78980e57ed44327e069a80a)]),(2467464,[(4,0x300200100000,0x6c13392f6661a8446f4c2ad7c00d5f5f29b6db669803a476801c4007fb140936006ac7a2),(4,0x310210110010,0x8a0179ae70000fefceedb6084f25a233001fef6a54e0c00813b0a66c0d94e437183603efbdd1e900a8e5ec4d805d3da22),(4,0x320220120020,0x6d40524670800886d0ba8f00106f4214374984421f000078dee1bc80404acc000393e573509192),(4,0x330230130030,0xd80542fbc36c00028dfd4c17f72189b0001f3fe3878dd0db036018db63d2368b0d4009a49f422),(4,0x301201101001,0x6c0095dbd4419c86dba9b7ee8051ef608f779b6360102631ecf9914ef0015cf6254017f7d8a),(4,0x311211111011,0x13766f0323abd092836d9b9bbcf661290d821ed0fa1f36d80012c7e9e1d27cd897f0f6bc0380437c1860003e57fa),(4,0x321221121021,0x792601db60009ff98d4049231a0b308cffe814411cd3a59b508ff60004793902000c644ff7ce0db6c94d92),(4,0x331231131031,0x8da2b000115bd5c581f000c807d16c0944bee513613ae55ca010907e01283f46bcd124dbfa808567d41f2),(4,0x302202102002,0x11ff322203e7370191d7c86e60f312db4544a9f00822731b6c3d216dd1ac572d0002457d448be37b8004005d25e),(4,0x312212112012,0x603b6f606db6f9e50db6661b00c8fdbb5836c546c00815fe698134dc001f3701b6c014eba73a),(4,0x322222122022,0xb001358fde2c40efc00363bf2c400b27d800224f1315623d0c9fd3038ff8006d06a0a92da3f6e528048a73d5b601f43d82),(4,0x332232132032,0x1b690a5ed877db6002b37c93a0e646dccc46ea1620b00128fa4086c35fef1a2aac025ee4c0003a7d1cdb0046d7db3e),(4,0x303203103003,0xd49e000a9bf736c0da78d0923001d0fe08869887db001637a191b80b20975a88d8867fc01cc46f66),(4,0x313213113013,0x1b7c3004b0b800735d8c4d8019259feb603976c7cb8c1b60a33bef7c000ea3a1184736c940c003ed792),(4,0x323223123023,0xf0e5e3c000d8b4536001795fbab0601aabc801335309ff36c0a05f03c0006527fa60869c0004113c8c0085b63de),(4,0x333233133033,0x1c1b3c36e0dc9824dc1b7ae64c6566e4305047d33db70ab5d0001475e2e)]),(2668168,[(4,0x300200100000,0x18bd4600710e13ce7aec00362e74393cc010bbccffa6605937067ebcc916e4af4a609f8fb81181fd1975a),(4,0x310210110010,0x8107dbeed6d8027dbf9661364f689838543a0d0a6fd0dc902426d058fd8819570010ffbc6),(4,0x320220120020,0xd810eff000234b63c8db04f4024788c20777e34000030ffa78bcf800a4fd990002c47f34db669b6034f7d9be),(4,0x330230130030,0x6c0929d4348db24dc067f89e803643b7da80399ac7004d87a5886000316fea4c8d8052f752db44362e7402),(4,0x301201101001,0x8e2cc1b78a02b3700254ec09c748743a51b1c4124c2057c400305ffe1b9168dd311930c5bb21f2),(4,0x311211111011,0x1005981af1504d2ad182421e8004bbd857601152de28907810bb4f36c524297a8026d800035df12aae43009f34fba),(4,0x321221121021,0x4c1d0d8330d21d1bd19141b1341b766d81b904770206d936db0000a85f26db26),(4,0x331231131031,0x4d800414f218086da250604ecbd41d43002e17fc530000813dd6dbb3648e1ee4285dba015589a32),(4,0x302202102002,0x6c005117e943003264f74c309ee0005c98402a6c536c0017efcbdb62cc00f87f313af07b209fb6ce),(4,0x312212112012,0xac1900277af03604aad19118cd475b0c6ddb14180315b35011408d39acb71cbed52046e42abc20000110fa2),(4,0x322222122022,0x6db6c6d631bd9da82064230dbf99a04082a3953614db6c0004a9f2f843b301fae0013ff62),(4,0x332232132032,0xdb15a0827b384ed4c36ca830045decd1e13a3629ba01f9e06c0a2006325ff186db0017d3fe9e),(4,0x303203103003,0x26dbe4d9b30c91a3b30aa9a02665ca2c983aa6b684c21800db3dba10e37412),(4,0x313213113013,0x6c00037ef5444287c25b414db000848f2484333bf70000d8bb53501ae3e7300100047c6e7440015d1f3305667982),(4,0x323223123023,0x26c73d3c7acc2c78d41e2b12573c0019cba8c07d3e000443ec526e4c129300461d40511e9b6006f660001d6ff5e),(4,0x333233133033,0x401211bef4486dc0c9df3ccf36c00384be890c058cec1b346c54f3e8536dc382014aee00405b98c30cce7dfa)]),(2438792,[(4,0x300200100000,0xb5ed86000f997d261b2218592700336b996c02fd87c5a0b387b74980231bd8b1ce3400426679aa1b36),(4,0x310210110010,0x4d80008fdfe5634f0035b27ea9b00f17ee96c001557cd6c210de0027ddfc4a99c813f36d48c002d5fe2),(4,0x320220120020,0x46ab4030548d153001f64f62b604c9fbd62300321afb1300623ee1320dfe4ba1a24600d13e414e),(4,0x330230130030,0xdb726164db0007a3d3d3005b2f782360058fd481030033b9e69b6c1cc1ae3c809b0027e8f82),(4,0x301201101001,0x19b933506c30f588d56c021e5da9b29a5e60002a4e866d807dbc80a19cb00a1fcf072cc06edc00107f99a),(4,0x311211111011,0x8379ef007fa7fcd436db662800ae24fc1b6dd3a1aa93615b00d34750265052049b73093dbef3a),(4,0x321221121021,0x136ad63e0963681839301191fa21412b3c0316cbcd1111b000a49ee532282e0082d799c14f6d836),(4,0x331231131031,0x61123fb6c1ed803923ce89b7779765039b6694533eb4436da2db3c108eec4d8008eff6c6dec0533c000fc32182),(4,0x302202102002,0x6dd050bd83019d06e41936db178febd40d944398000a93f68b5b804b3bed9b606fdbf64f8a0c74da86729b6c03757f3a),(4,0x312212112012,0x1018bf681c9070c436ce2180005abe88555c86ccc011ff60488d80eb170002056c42418020bdf7ae),(4,0x322222122022,0x10401b4293a096dba64001f50fe5023eb004d6e60d32258944ba01b6aaedd2cd8473a6ef2821a1932e836),(4,0x332232132032,0x20d5c016af3f21b38043fcc128301013fe9cc43cf43649ac07f503370b11b0001a57c1341e042dc61177b036fec3a5e),(4,0x303203103003,0x4dbe1002a4ec0b1836d804c1cc00056cf444320d7b21be05ba05067c686c802c327e820d01a),(4,0x313213113013,0x11b6c940f467432a182956e000f50e855b6c19143136560db5811201b4e6000425b838fed80e8a5a32),(4,0x323223123023,0xfd96016f7cc0a13a021a660008a5d2b1683e002436bf29a278b39004d80066b7ccd81ffb4648c6cf281b7a8200371b9a03e),(4,0x333233133033,0x2606da1b0bd3bfdaa48372d001a23eed310c0c01aff8000a63a2a4d0d802baff16)]),(2537096,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g12ok : ∀ e ∈ c10g12, c10valid e = true := c10good c10g12
abbrev c10g13 : List ExplicitEntry := [(2639496,[]),(2410120,[]),(2508424,[])]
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
    (hrange : 1001010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2211210) : p ∈ ([] : List Nat) := by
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
      have hb₁ : 1001010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 2211210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1001010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 2211210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1001010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 2211210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1001010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 2211210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1001010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 2211210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1001010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 2211210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1001010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2211210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1001010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2211210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1001010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2211210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1001010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2211210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H2_R1_H1_R1.H2 := CryptPrime.PacketNew.excluded
