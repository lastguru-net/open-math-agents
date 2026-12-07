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
def c1pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (2211210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4540200))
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
    (hrange : 2211210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 4540200) : p ∈ ([] : List Nat) := by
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
def c2pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (2211210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4540200))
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
    (hrange : 2211210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 4540200) : p ∈ ([] : List Nat) := by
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
def c3pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (2211210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4540200))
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
    (hrange : 2211210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 4540200) : p ∈ ([] : List Nat) := by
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
def c4pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (2211210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4540200))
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
    (hrange : 2211210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 4540200) : p ∈ ([] : List Nat) := by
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
def c5pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (2211210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4540200))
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
    (hrange : 2211210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 4540200) : p ∈ ([] : List Nat) := by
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
def c6pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (2211210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4540200))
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
    (hrange : 2211210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 4540200) : p ∈ ([] : List Nat) := by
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
def c7pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (2211210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4540200))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(3293184,[]),(2885120,[]),(2983424,[]),(2897408,[]),(2995712,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(3294720,[(1,0x0,0x4311801fd3f8e)]),(3065344,[(1,0x0,0x1b6c082ab9a82a)]),(2785408,[(1,0x0,0x1b00a63e864686ea6)]),(3227776,[(1,0x0,0x2b1db76a)]),(2769024,[(1,0x0,0x283a1fdf32)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(3163264,[(1,0x0,0x3605e1ff1008b97da)]),(2704512,[(1,0x0,0x6dd260da2)]),(2802816,[(1,0x0,0x25c68f9101f02)]),(2786944,[(1,0x0,0xc7b01c24029879a)]),(2958976,[(1,0x0,0x1a0640fbb9822)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(2729600,[(1,0x0,0x50d89be761aa)]),(3057280,[(1,0x0,0x6c96dba)]),(2700928,[(1,0x0,0x182d5e535ffa1ca)]),(2799232,[(1,0x0,0x8bdca9b16)]),(2901632,[(1,0x0,0x45dc8406)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(3229312,[(1,0x0,0x6d90c1a)]),(2999936,[(1,0x0,0x60755c4428d1d2)]),(2770560,[(1,0x0,0x60e2c7e16daa)]),(3162120,[(1,0x0,0x431360a8bf46)]),(3048968,[(1,0x0,0x185340dc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(2921992,[(1,0x0,0x19028e8351a2)]),(3061256,[(1,0x0,0x11b2d0a)]),(3163656,[(1,0x0,0x6c16191bc822)]),(2934280,[(1,0x0,0x2364a1d2)]),(3261960,[(1,0x0,0x36ddcdda)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(3032584,[(1,0x0,0x6da298a)]),(3326024,[(1,0x0,0x286605452)]),(3195464,[(1,0x0,0x1b62212)]),(3293768,[(1,0x0,0x2686240d6)]),(2917960,[(1,0x0,0x1b7c23bf43a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(2889288,[(1,0x0,0xe9f46072022)]),(2987592,[(1,0x0,0x8dd21a2)]),(2930248,[(1,0x0,0x264cde2)]),(2901576,[(1,0x0,0x437c6d82)]),(2999880,[(1,0x0,0x2039012)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(2695304,[(1,0x0,0x8765027a)]),(2793608,[(1,0x0,0x241721366)]),(3195016,[(1,0x0,0x5abe07212)]),(3293320,[(1,0x0,0x2c15db96)]),(2691720,[(1,0x0,0x595a80986db76e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List ExplicitEntry := [(2790024,[(1,0x0,0x4364219a)]),(3162760,[(1,0x0,0x1b76cc02)]),(2704008,[(1,0x0,0xdc15a)]),(2802312,[]),(2786440,[(1,0x0,0xa0c1ec1a0982a00a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
abbrev c7g10 : List ExplicitEntry := [(3228808,[(1,0x0,0xdb626d82)]),(2770056,[(1,0x0,0x101426c496a)]),(2885256,[(1,0x0,0x6d19866)]),(2983560,[(1,0x0,0x3741f0da1a)]),(2954888,[(1,0x0,0x264482a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g10ok : ∀ e ∈ c7g10, c7valid e = true := c7good c7g10
abbrev c7g11 : List ExplicitEntry := [(2725512,[(1,0x0,0xc1039e42182)]),(3053192,[]),(2926216,[(1,0x0,0x6de33b6)]),(2696840,[(1,0x0,0x6d0dda)]),(2795144,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g11ok : ∀ e ∈ c7g11, c7valid e = true := c7good c7g11
abbrev c7g12 : List ExplicitEntry := [(2897544,[(1,0x0,0x36e06fb8131f43a)]),(2995848,[(1,0x0,0x2836a21ca)]),(3196552,[]),(2967176,[]),(2737800,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g12ok : ∀ e ∈ c7g12, c7valid e = true := c7good c7g12
abbrev c7g13 : List ExplicitEntry := [(3294856,[]),(3065480,[])]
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
    (hrange : 2211210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4540200) : p ∈ ([] : List Nat) := by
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
def c8pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (2211210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4540200))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(3293184,[(1,0x7,0x1b6861aab436)]),(2885120,[(1,0x7,0x3604c7eccc02e25a3a)]),(2983424,[(1,0x7,0x36f0a18a)]),(2897408,[(1,0x7,0x20ffa2ac019e79a)]),(2995712,[(1,0x7,0x4db6a20cd1e2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(3294720,[(4,0x7430,0x46de0a0a900605d415b6cd0d41142a)]),(3065344,[(4,0x5430,0xc3005c8f8187d10d8866611b007f83f54338e8421939c9e0c0a)]),(2785408,[(4,0x7520,0x4db6c526addae2178c01503a1921bc47696d00b6062bcc51250d245026)]),(3227776,[(4,0x7420,0x61bf0069ee22224a1c1b6e122b0cc0ccdcd5a42d822ad8538300374fd2)]),(2769024,[(4,0x7420,0x3601f4be420cf394d802467eae4d530c4c1fb69e8404122dee9b06)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(3163264,[(4,0x7420,0x86db1a050e43609b00fb1fd0d810193c13600443ec6db26e4da2)]),(2704512,[(4,0x7420,0x28229b660891b6483ef2898baf1b44540874b6c130e8cb81f00439f52)]),(2802816,[(4,0x5420,0x826ada309ab6c1a311e686c031a7f2430706c06251e2943421c1a306)]),(2786944,[(4,0x5320,0x404b8e9020002f3faa6c65d59a026e111b646db55b6c84396)]),(2958976,[(4,0x7320,0xd80089fe0627839f06100e6e9c047fcc08bbef64c1fb5ce88e8e6ce5c42d28c0aa3db2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(2729600,[(4,0x7320,0x13005497ab20e4080431a0a583c1b3640058f9ec985fb3dc46c19b6240f203d0e6)]),(3057280,[(4,0x5320,0x205702d80997de0cd800f47e8b6db2128746228324dba6cbc1b6182)]),(2700928,[(4,0x7320,0x1a361a08f40985a7985ad060893fb1200085be59020b9a3b36ed1e870179f43136cc9ad0ea6)]),(2799232,[(4,0x5320,0x8d96016b7f26c014baf136dba4c1d1ef09b648fc0b00324e23114bd82)]),(2901632,[(4,0x4320,0x1b217c3e60070975977a6db32804271f5420094d801047b480828f60e3bf300eedcc9c84ff7452)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(3229312,[(4,0x4320,0x21b6ad0db144008b4f036c588f54d926de2da2)]),(2999936,[(4,0x4320,0x962fd497e8e04801fb3dda86e88076b4792c0e02f8250c1c61dfb76)]),(2770560,[(4,0x4320,0x184d5b98478982bf2f74b6d82613d8dfa10e13706cc8263d80a)]),(3162120,[(4,0x7410,0xfa7b126de246f1db70ca19119d2b91c8f36066bff446d9a)]),(3048968,[(4,0x5310,0x18222bd026d9be32b7906a618049f7926da9b0ceebec054836c13006c5f16)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(2921992,[(4,0x7310,0x850acf46f226a05f03fa08a090c4db6c82217a353626da2)]),(3061256,[(4,0x5310,0x11b722324da321bc536c92180458fba801583f0abaf02)]),(3163656,[(4,0x4310,0x9b646085b89a20938c032ef538d079a1828de62a6dbc26d82)]),(2934280,[(4,0x4310,0x10385e015e3a1591b68e6db7ec86d99b28313649b743023a86a)]),(3261960,[(4,0x4310,0x3212c5ff7a8010bbc59b54403b89dab0b93c00a9ffc6db6e1e1541cd0dea)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(3032584,[(4,0x4310,0x10d49bf49ca6159b3e6e601cebd4db84c0adb79118020cf82)]),(3326024,[(4,0x5410,0x100d01c812db7699418a0d9415f474436f12011c5f2982)]),(3195464,[(4,0x7410,0x110191600a64444320c86c0c110f42340f9d42a)]),(3293768,[(4,0x7410,0x9d248124d8332c06b6600c868)]),(2917960,[(4,0x7310,0x1b6e91bb51067c873116280a88e7490180449e0cc038efd942)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(2889288,[(4,0x7310,0x9b6236afd1a8d81c801b669b784601027da6da0ef9f9a2)]),(2987592,[(4,0x7310,0x284859b6c136a200128fcb30db30be79938)]),(2930248,[(4,0x7310,0x36dca6905431a39015655dcb6da0a005cfb0e8)]),(2901576,[(4,0x4310,0x62db760cc2bbbd431069fe8030087fc14803796886b0a42e4f9bc52c73b6)]),(2999880,[(4,0x4310,0x19892324db3a0c4324db7213ae92f305b3cfcc4806e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(2695304,[(4,0x7210,0x6dd2db2495361a18118f4523f5e6070990f68c88ddb23a)]),(2793608,[(4,0x5210,0x21b68603f1d4f30249d1c6052646d48e66c12615b5b146153dc802)]),(3195016,[(4,0x4210,0x36ccc02b3fb048df336edb4180374fa143e4c114478cc98dda2a)]),(3293320,[(4,0x4210,0x44306cd9872d1e8437aa08bffa088db5664e15ed68d34e6)]),(2691720,[(4,0x7210,0x201356f24501736da0800acbf1e40099fdcdb6c8)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List ExplicitEntry := [(2790024,[(4,0x5210,0x46b3a6561032650436dbf4c08047f1b64581a869356c02176c32)]),(3162760,[(4,0x4210,0xb0311bc4680c81229d0885082021ce3281984396)]),(2704008,[(4,0x4210,0x4026ade038268d11605433547426da190d175db82986de2)]),(2802312,[]),(2786440,[(4,0x5210,0x2810dbc4a1e931444fd006c03c5f366db211370818a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
abbrev c8g10 : List ExplicitEntry := [(3228808,[(4,0x4210,0xa48c0425fa8439088750044686178edd4f351a6dda)]),(2770056,[(4,0x4210,0x583920dbf42c068481c07d7344520c6024d9973f4304c0388fa12)]),(2885256,[(4,0x3210,0x1b6dc801d57ca202146e04990940268fb3d4424d0180c0407ff2)]),(2983560,[(4,0x3210,0x190525ca420e8249b311a26023d2f436e1e6a1ca1d2)]),(2954888,[(4,0x3210,0xc1d86f3d4014d18653a3979b782314863cd702a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g10ok : ∀ e ∈ c8g10, c8valid e = true := c8good c8g10
abbrev c8g11 : List ExplicitEntry := [(2725512,[(4,0x3210,0x19408d9929bd00a21106c126c94de20424f44bc40860d4398cdffb56)]),(3053192,[]),(2926216,[(4,0x3210,0x196f322efde101b3220639faf3564d983fbe4068c69316)]),(2696840,[(4,0x3210,0xdb60509826add621b964c1a80070f7c26a0da0d9a)]),(2795144,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g11ok : ∀ e ∈ c8g11, c8valid e = true := c8good c8g11
abbrev c8g12 : List ExplicitEntry := [(2897544,[(4,0x3210,0x134366cc3aaef419a8e5321080886c0dfa)]),(2995848,[(4,0x3210,0x40329f689051c9b706615cdba3641189d0f360a1aa)]),(3196552,[]),(2967176,[]),(2737800,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g12ok : ∀ e ∈ c8g12, c8valid e = true := c8good c8g12
abbrev c8g13 : List ExplicitEntry := [(3294856,[]),(3065480,[])]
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
    (hrange : 2211210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4540200) : p ∈ ([] : List Nat) := by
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
def c9pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (2211210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4540200))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(3293184,[(4,0x47078480,0x118e6c3288c00173e580ec34b69a2004f7d415407a86c39683003c71e2a61ec227441180188cf76),(2,0x8777,0x800672f836ddbcacfe0122f21260098ff8a)]),(2885120,[(4,0x37078380,0xaf180a6380024ae804611aea3a0130a06e501a6c010327ece61801443c0c2b57e8898172f36eb284a),(2,0x8777,0x11b0bcf6ae8a6c2000220faa4f04d94041721ba)]),(2983424,[(4,0x37078380,0x10db1b72fc24a700659d4288005857b24d801b6780a806c3260576d41565089600955f840ae),(2,0x8777,0x10dc6c8f80234fa09cc1e057c83560b3fe0016065032)]),(2897408,[(4,0x37078380,0x1815391e022059d87982d1fac86f4212c86ae4db820023878a4c443d6),(2,0x8777,0x2d768d8b301bab505461b7621ba)]),(2995712,[(4,0x37078380,0xc0fd9cc8c245abddb38907a384186db4730443edba26012cf0f2732c04a0003187a2),(2,0x8777,0x6daba800c091fe983df8d8236c006137d2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(3294720,[(4,0x80403000,0x40002bbfe341536c061b34992619e1da3364dbadb006b5fca),(4,0x83433303,0x514b600915f14c29ee507ad9a07ca011f67c4843055ec1d3629b36),(4,0x84443404,0x9abc05297e0618030bf66843005247fcdb6f92800047ff2b0121fec598190af414c3a),(4,0x77473707,0x3115cfeddadb78f20014e57911b664e23f4448c0061fecc4060b3a25f91b7aa08cf0ca046)]),(3065344,[(4,0x50403000,0x9818139c79025b08a4e97e24d918032dd40d23000959eac836e9309e85c7c9407e73a83b6),(4,0x53433303,0x1f8d80032cfe4221720196f75fe91b0ee62e807a6e5369f01600185f5016c0a4ff6e9b006421d0a6db00018bfea),(4,0x54443404,0x36da100addd058b97f9d9a0de21e85446d0200b91f00050bfb26e82c043665019b26a),(4,0x55453505,0xa1800362f83042b1d43d36c01349e2b6db5e10d1742a50c1ad6cbe86028efc8789b6e4826b3801e0ba842)]),(2785408,[(4,0x80502000,0x22080316720201e96c00f9b99b36030bf6e94bdcc00927c936dd1b6db2637f1c0007a9fb36d92),(4,0x82522202,0x141891d80f411b44c0d6453e44203b03f00062de053646a06d82302b7fe6298a0611979da),(4,0x85552505,0x63161ec000935e2790bc8f30c4c32285bcc09b000c517f20c7bc02e25fe6d0f76b790fd886cd87e3dfa),(4,0x77572707,0x503003833d9182f4d80040fc2d005fbef4308d8769b6eca0dbb48d800366f03600487faa)]),(3227776,[(4,0x80402000,0x19a064d91c369fe1c80b6800e4097fa97b1802457621cd0005663d940092d793c801169d7f100532f92),(4,0x82422202,0x360099b621b6c00eab3ecd300138fc96dbb735b18e8f59b78c6359f50d1a2),(4,0x84442404,0x3072d7b4705574d05095fa0000557ee506dd310db069b07920084b800027ff93027a7d8e),(4,0x77472707,0x9c790fc5647b6d9a603170ff981af36ed36da868b78cc36da240d22f11b00ed178a)]),(2769024,[(4,0x80402000,0x180f07f00a43721b29b1b6ed34628c9f18573c03b6c000b1f81230044e7d99ba2c01e775a),(4,0x82422202,0x30626d94427cd8351064e43a5904ce00547e92c1030030bf43370c600671ec62080013fea0ea6c279ea),(4,0x84442404,0x656f3c8f08abc0782e1f68a001335fc89b2f3841ab68000577f491eb10c026f5e0d8a32be00024ef56),(4,0x77472707,0x8dbd360c827c298961bd897c1cc0d300ee7b0c07ece6446dd90078f76a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(3163264,[(4,0x80402000,0x1b2442d1fa9400b22f74b6db6a681e00785ffa616b0e930d80320f6c18690cc1a934ad22ff42),(4,0x82422202,0x60445c7fb8a13edc3360531dd00d3b539d26c0227e00099bbd737c0091bf86716c06ec1a439ad9671d1ca),(4,0x84442404,0x1b7a620037b10808901c7d24418d71a6e14c907e91d32017376000288e4088d889c2b7a1ae),(4,0x77472707,0x101607bd181fb101090faa0ef320006f53d021b0460c00dbdec90d830d9dc86ab6de2)]),(2704512,[(4,0x80402000,0x99bc06bbb9cd90f55d814d80046a9e290c0b1d37dea6db4305c3f396d050aa3416707c6a04e),(4,0x82422202,0x4225b0025ce7826db40828f0127e5f8650cf0139d80013ff206d9a314e8371a29f120843f9da),(4,0x84442404,0x85c236acdba07434be030353f801230bc13204fdf9d42cdb6dc298474e7446506d5e),(4,0x77472707,0x1b120622789a061c33cc150c000d1ff49000678f2446c860d969ccee44dbc296)]),(2802816,[(4,0x50402000,0x1cd79a8ed3c86f927a60760f801bc3661ec60fc96fc089b800389e8648d43b30db2),(4,0x52422202,0x10c0282f7e663facf1a39d73100865f46b0660600929e64c0f107d06c0224f749b6db26c51b398a),(4,0x54442404,0x209d40c0037af90c13f7b020cfff9b8427cc8db62a8690080057372a50c01704fdd38231d4182),(4,0x55452505,0xfa00d998e25981ed9dc004a9781282ae00306d196db7ab0923c000b57f65a81a6b838dc80046a7c9b60b093e46)]),(2786944,[(4,0x50302000,0x46d16dea6de87bfc03cc73b4f10cb9cc2121418ab06d988db86),(4,0x52322202,0x5297a3024f3401206fc9301ed13e51000fabbee9b6032e3bf750db04db6d7909d688ca00353f1a),(4,0x53332303,0x58000409ed95d1a36ccd85c127083883e70080fe664093ef6e12384980297fa081b9dc4fba),(4,0x55352505,0x60635e80b6dba200367d3ec85db0dba6db72ca145ec6812cdd8cc07f39f9a)]),(2958976,[(4,0x80302000,0x15579066c1f8f001619e0e61d3613817bb530284e00172f21b6e53137298002fa7a1e60ac1c003fda3a),(4,0x82322202,0xc2f61c989acf2ac5539cf09b6479c7371356c000a26fd486ef91f6e4602a4f981a),(4,0x83332303,0x6c02c423d86dfc0276a7a260f8790000469f0483729b623a47d815b16abf80020cf22200dfdeda286dfa),(4,0x77372707,0xc16dfaddb6d19fff626c00738f83279d7a50805fb5e72028bd1b55b69fcef6001b9bd8007e77ede)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(2729600,[(4,0x80302000,0x6d80bf6bfa6da0345e78d3202f600582da036a936000d207e9b03ab2e8ab419d69b8d0dd001f6b7006),(4,0x82322202,0xd8af5dd3d88d8a9064801f9f9ca4cd90060cde66c0339fdfb9b7270bda9da02),(4,0x83332303,0xdb6846fd307283000a63c6edfb286daaa553d2c649c267f9ff4232fa5b800eb5712),(4,0x77372707,0x10d9886dfa608bd800fefbdc18f6e0eda01b1b46830008e9e4c1d2ec37660649c832)]),(3057280,[(4,0x50302000,0x4dfac1f067b34d10b1c73210c171dfd2b483211ff00009fbc192a7e8000d6df89844ffd6026),(4,0x52322202,0x1d75c06068d743e540a1df89d0d9336d9a8184a6de0d0f80b8d9802),(4,0x53332303,0x2017a97b2301319a1262f6fb0dbb840db7ea058fe0051d2f710002a6fdd363e0eae610023ec8f76),(4,0x55352505,0x6db6edb2f796ba1f4d8718f788da07f57e000655b169180082f7d4db6d9c60db7a6c00713fea)]),(2700928,[(4,0x80302000,0x1a02192d880003407da6d900dba3615b6dda6d0853968d0c06d5d864e20ce0227e6ca2150208f0a),(4,0x82322202,0x286d8011c5fd1804ecf7088c21d617d91b6ce62d6dc052836061d15e94807e39b344ef6e806),(4,0x83332303,0x2317aefc2601de1ed998442fb5086dd941800ea77d0978643629b000883fa0800a39800172f9a),(4,0x77372707,0xdb76a600099be5360c7281f2721b447ebe0130738a92c8000807f148d81a06ae)]),(2799232,[(4,0x50302000,0xd80c7fef331413fc8c002717a058848d0006fbea6c0293fdb298003e03cc58b34f536dd204d07d816),(4,0x52322202,0x4be5a324605cebb4a49805f4e030757c69b6c6011f5ed5360087a7fb6dea),(4,0x53332303,0xd9ba0780063da008062174314c584720000b03fe6a3521e1d3003df8e730addec192601fc57d1b001fdfa2),(4,0x55352505,0x1005c4f64d0d684bfa5f26a6d92403dfcaf6100189cbe0c23d7000125fecd8306fdb2)]),(2901632,[(4,0x40302000,0xc36cc98a6d80b1b0fdd64648b03ce8c2fa5ca90002c39ee2366),(4,0x42322202,0x16d980599d0ec408a0dff9a6c005abea604697b25b00fa7dd24200071179a4b5c809148b7b041fd1aa),(4,0x43332303,0x50022b74fc98e15700163e94f360166dfe10dd10d800231f736001f02f2685c0f998da78001577d2),(4,0x44342404,0x8023bafe1bcb897370c446e0c361ad46610a6002c0f99b06629781e6dbf36c2ea1d722)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(3229312,[(4,0x40302000,0x396643036db26c03c0bfdb6c00d91f60e6c8cbd6ed3283148507ab606438bd92),(4,0x42322202,0x31de4345a878a6c4c15067432620296fca82c4bf609b6e84319ee5dc822),(4,0x43332303,0xca7464109e8de2990841668e4a0d9146b78d8860315d419b0362f6c510c005c39ee46dd2),(4,0x44342404,0x1001b03f20fd7eb7360020f3c02d5f354ca21ad19986c28801de68c77e01637d8981aeec4a)]),(2999936,[(4,0x40302000,0x26c0daba15ae67cd8008453c5436d934a228780428390541000185fe9e710e68db2),(4,0x42322202,0x6db154000b8dfe124832149d106db4488a72cfa3b623072fb54a1b74c0a64d782),(4,0x43332303,0x30aa0e00240e62618ebbf6498487fb111d6e6d1a0883f327e4015438015e3b531127e646d12418ec0a),(4,0x44342404,0x6c029f3fea00434e04c010b1ec4c8d59814d337094436d19805cafd1b4628ec3b6)]),(2770560,[(4,0x40302000,0x8cba000958bc16dbf650fd6db5728020fe103058045d98721c9ea0c56a5e),(4,0x42322202,0xa069c1b6f55805f6ce650db6294180b01bdb9b68b6a494e3500f5d60008ddd44dfa),(4,0x43332303,0x9bb600c254f9498089bc46384b9f76c62077c6f71b69808273844f67007bfe551a760c005f4f96),(4,0x44342404,0x43646d8035a77c1cd8007c3e6614a720c53601337cf036c114000e29de868bc9bc75a)]),(3162120,[(4,0x80401000,0xd80264a798c344c5082d0918374b603dcb788400da7d01c60db3152fed6),(4,0x81411101,0x1c1af6c8729590cd1800510f458c1931b9320064323d4a180fcaa7d9d37e65b8eec6),(4,0x84441404,0x4d81a0f33447268d941b6f9331091b689b96),(4,0x77471707,0x6013dcfe486d822186a96f38477c80025effd410312e00e8a6c1c8b860818f40102bf45d0b99a)]),(3048968,[(4,0x50301000,0x5dbd0000d0fe8581d3588011dfdba13c7c027abf9242980409a3a8db54c161a5a83111a2),(4,0x51311101,0x304343000fd9c840a6048bc8d91337ad100e57c2667cec00c3bf32236c9301aa46002e6f12),(4,0x53331303,0x800f875034433680f940ef848ee7e945dd1ca6d9425b0d804c99eecc46d73042400076df36),(4,0x55351505,0x2380c18be404529ec318358ded1a60227cc08d806887ea9b6c09e6b7a2d72)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(2921992,[(4,0x80301000,0x40001d47d8819f37bc4d9a433e8e28600193bf5c30020d300087f8446003ab7e08bd9e6da9b153daf22),(4,0x81311101,0x6cd452e350019907f32417cc00d8be46d9341f2ffca0210c2d40000f9fd54468306d8a),(4,0x83331303,0x436c8c18be610a86dbc360781f4439b33873889800ebef348c0827e000452f05b67ae0373a),(4,0x77371707,0x9ff46ab6004a3f29b4f46f46618b7008d35819a6dda4315209b980c41981a)]),(3061256,[(4,0x50301000,0x2002fdc206220300285f78f28328081c03941033bb7ef721f868c035437911b76fe6d8160dba6),(4,0x51311101,0x180e8bde1b62a63db0b9d8db85d83166d80184de8b6001c4fcbdb68cf2fcaa1c702),(4,0x53331303,0x9904374886db15f743d10581c00835dfcb6dfa6d83a6293e9e6d88707306),(4,0x55351505,0x1b6646db649c061025ee001091e0c5ea346010050c2ea1ef27c2359a32)]),(3163656,[(4,0x40301000,0x202a8bb0821d26539f801f01da601115ec90b7fd00e9fb741b63175e001999b10f3318438a770a),(4,0x41311101,0x1a4305e0bddb4d8f8d25ce82a064314581ccc8dc3c999047017ef32),(4,0x43331303,0x7a2becd08c011fbc698126bd35436c550cc41814237417c8ca18c03e4d8d6),(4,0x44341404,0x361d1afb85b70c8dbe2606d93e10fcc360fc4124eec182)]),(2934280,[(4,0x40301000,0x50db04c1831e0e149c94300c4d0f549b559894323e0002f3f3186daa),(4,0x41311101,0x17ceac0320878d374a87b60031ec20629b0404dcf43e6c86dbb26dc36180011ffaa),(4,0x43331303,0xa1b6c1200230360d36d0c288d8564cc1a6ce036003ef7d936c88db46),(4,0x44341404,0x260076de480e9a23dd85b6742141b4098a27fb6c20284f600268f8a21b6da880b71a)]),(3261960,[(4,0x40301000,0x26dd9a6ed9b6c9601f87b70980a04f400f12c042bea0cf8959840c4777d836),(4,0x41311101,0x1129b6c52363876dd14a01f0dd4cd8227f8007ddec30d8145e7453e60bf93a6b602aed886),(4,0x43331303,0x100551a1bb0c77e968dd3036ae506936d9e1d53c002843c03f6601d3f41bfb40f499d26dba),(4,0x44341404,0x13661eff80023d7ead0680fa546c40d7fd18a200beaeb0026c0d1b1d18f36c0992)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(3032584,[(4,0x40301000,0xd8001207b2083553d8a6037df7aedb78c80f07c2265ba1aa4d9880d3c7422),(4,0x41311101,0x50e4c102b894d5e9c39f986deb88d99e3e972eb4344f63389f5b722),(4,0x43331303,0x4db00c1b273164fee4c15156680c1cdb0df79e82709cfc0098f9da40dc9a836236daa),(4,0x44341404,0xc02da1f1361b1bbd301f082f35b688103f36fd483617a529c4480090e27c2)]),(3326024,[(4,0x50401000,0x2050074758a8bc017ee84987a7fe82448480ffc006c5a53b015317cd36d800129bdd01800d19be),(4,0x51411101,0x1186aaff629001443c988d98c464483684d4008934436da260afe7b34300089fdf2),(4,0x54441404,0xc1443bc832d905a6f03ca2b42542035d6b4144345a8a4db6c94dc2),(4,0x55451505,0x436d04b8f582a233728088d4523daea0ec8c90981ce97ee59b76e)]),(3195464,[(4,0x80401000,0x2803737602200a13424c083fed021b6e130f6d68e8c5fd0f0001607eb2003b3a7e034002),(4,0x81411101,0x4004d03f1da82665c7bd185d19a3a6c8370e07598043fd18cc047ee000607d00a02d19e000833a7a),(4,0x84441404,0x13620e3f4a4c04c67fb5011c1ec1d300b1f70720008df3c193af20d0c03fc34b6),(4,0x77471707,0xd01b9b02dd1f4310872cb70fd0146ada0986d9a28304e09076)]),(3293768,[(4,0x80401000,0x8a5a2029d036ed32a019b00264fd1b3c12c0099ba09b70c5002b85c00204b461bfb40027ef76),(4,0x81411101,0x1824d72069b166e1043ab94db6891b74f6060f3464c2aff00297e78214e8dea),(4,0x84441404,0x206e5e60060df88a0001eea7e28db326004b27d94300ebf7e1cc141ec002a2f50c5a369d1c802),(4,0x77471707,0x36cdb5011652d1d3668116d9a5010e4e9e460305bc85aa16160b1f50a6)]),(2917960,[(4,0x80301000,0xd80098fc8d8044cfc1346a63e00e73ddac113fc87a973e80278e807b36a0ff42a6990e16d1fa),(4,0x81311101,0x28e0b2b0818a6db000bb7dcc00e27e550d908dd36db20989cdd2),(4,0x83331303,0x266e800858d0923769b6c1accca014d83cbfe000560f336002b07d58738d20784212),(4,0x77371707,0x6d4659ec0ac006dbf16600b51edd6d8017bbe19b686dd264630985a366)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(2889288,[(4,0x80301000,0x1b78237ccd80147bc5b0a51f3264005efbf4c09b12d01040dc61e2),(4,0x81311101,0x46dcac8c1980ec5bc08ceb345a328099bdc2c2b9cb5076506a4881bbc802),(4,0x83331303,0x36c99b44db6a8a0006527ba200601fb354045a86a0a98627989b10573a1a),(4,0x77371707,0x1b6635ce401ca0db7c17ef326430dcda1f3bd1a986edd056dda)]),(2987592,[(4,0x80301000,0x301a86d0304c7c030fe8d4c07ebdf66b0c2c23b9045080fc00c5f500104806ac0045fe7ab6dda),(4,0x81311101,0xca0823fd804db6d1d82177001657210c9b2db24493c00573f010dba6),(4,0x83331303,0x6c005b3eab0289fa83b36da0a0c9254c4dd7190e1310c2c00d8b8d40d4116c72),(4,0x77371707,0xbfb80221d25b6f531400db2646fd436d8a60b629b4046dca)]),(2930248,[(4,0x80301000,0x4818c1bdea0698680d8012a7c26cc8c1e40110c000843f018630062e06),(4,0x81311101,0x30c5a07ed18c14930016ae8c91b00e5bc201142e400100fe88a0d8a6c98803fa79e1b6dda),(4,0x83331303,0x300d8d9202808129b008147f9b001eb7e1118001043c08c0e213fb46601e36c29b66e),(4,0x77371707,0x1400298e8e28315231943a1d36c132666d3443348db28222)]),(2901576,[(4,0x40301000,0x1e5ae805445b0001e7f8a61032e9235064c4407deba84c54672246106221b74581c005e6f8a),(4,0x41311101,0x127ab800449a2320a2f7412988d1c7208a8011c17b3a093dbca0262010d81f26d9a),(4,0x43331303,0x9ebcfcdb04c5873c6ec331f306a4025a4e86424064d80138bf00d734b6),(4,0x44341404,0x6c068275023585168294463610424f36650c8db02630f6d8be1005e7eecdb06)]),(2999880,[(4,0x40301000,0x36c3b06bc82904f5fdaa14bfb913f730037ef746d7ba18d18f46b4db6c89442),(4,0x41311101,0x465ff83e829c72732500a3ad8437422f0865002634d9d1a342a0221d8748586daa),(4,0x43331303,0xa0c03d73e8a41204cd80fee96986d8a6db22766c3c7e6dbf4de2),(4,0x44341404,0x6db2e931a3a8db60876de8c12c73c4c2e26c86adb6f94db746d8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(2695304,[(4,0x80201000,0x4db15a6ea00a8bee160593fd93900406df660783e89646fcc28bcf2182),(4,0x81211101,0x60491e909bd9b40a980ec1cf1214114df2c03b572028a06d9878b809aba1f2),(4,0x82221202,0xd43c02cb742d98d4db25297f442a18003b33ddc2e8e64306db94d80985800445d808aa3400b37ea6),(4,0x77271707,0x6b8799be78a7ec1a30d9843a4db46c3f4f46b30c00ab5e41bc660d8a)]),(2793608,[(4,0x50201000,0x63edbd0605063000b5d841af4d81b15cd3f5a6d89b50a994b8346c623df21ca),(4,0x51211101,0x3182b736350c9b6d0474cd803b5fe021b6aa6de29a2eb6),(4,0x52221202,0x48361ad3bd00d801e6ef34c3a83a3cd98d4812fd7a09841da98101fddb3001f4fc2),(4,0x55251505,0xdb6000c2ff8db6db3e6db7423058eab30a46fee6f821c260d7bec2281852)]),(3195016,[(4,0x40201000,0x21b949a36198c36fc93a2180e3a3a35686c52e8298088af31b232),(4,0x41211101,0xba3c046f9e26130ffb408943b5b7aa6db7e4d6d1831766c0475b610d064e),(4,0x42221202,0x3602436f73244bc00de5cfd09000970fa12a0669be61a98384920db76920cd8812f7000b0df96),(4,0x44241404,0xc2502b8c8db26059c730c30d9c480582161800c3fd130c0783d1910dca)]),(3293320,[(4,0x40201000,0xd8a6006dfe89b92c0047460016cb631e6176e60e1cd40a6db06dd2),(4,0x41211101,0x6c047a6ff0db66142f80263fd3280e6821d8a028c76068757cdd2983c6ed1d313b9c2),(4,0x42221202,0x119019f85b14b6e9c80fcc90c1d6db6c6c9abaee8f66c086573900ae7a81a),(4,0x44241404,0x6de1020a500853ec0dbd42e36a14db7ac4325b7ee660cd5c0097b21ea)]),(2691720,[(4,0x80201000,0x1e768dd9ac1ea3434d418db95436000e8bcd4c00c71fba6c0de7800a9fa390113ac00532f3a),(4,0x81211101,0x6c6813e780200044b7cad8266f0012bf9cd901c34b4c0a086806db0065bec530c4ec00c41a83b60504a),(4,0x82221202,0x3eb98408d0dba602e7ffd83002f93dea6c12effe80136d8a2184eff000f3f481c1b054824fd6),(4,0x77271707,0x186dd25000ff77824db430193720c88d800329fa40fdbda26c19c750245857472)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List ExplicitEntry := [(2790024,[(4,0x50201000,0x46c002e67d0d3479c220274d8004bda38a0da76a3072c9750e8b992612077414c8ad19a),(4,0x51211101,0x558b9e306f1d29b2c9cde80715574066fc93b6001e1bd96d80103fa8862be9e7436),(4,0x52221202,0xc480c828001c5478a9b41870cd93492136a1d19360e3183e666a02d1ba),(4,0x55251505,0x1880b4bd000537f7a8ca7906f0dbf4db606c109ea16c99990dcf8cd29fd92)]),(3162760,[(4,0x40201000,0x4dbc236d526c16c0690363940777e43288be00207e864d1a644761b03d4f42),(4,0x41211101,0x2307a81f6417e8c00ccb9d3622ee7c00441fd44364db64986e5e46dd2),(4,0x42221202,0x1418544a5bc4241e02106c53d20c08fbdfe5b6deb3483f3040283cff007737d891b06c97bb6),(4,0x44241404,0x4005fdf748601b4f4034102bda0f92761d2002c59ee80e7da40291b526df2)]),(2704008,[(4,0x40201000,0x10db036dd100075d7c8c0203f4a6db133402c480c007a6f309c7edda),(4,0x41211101,0x110a1ffe866dd26db6494c70128798158a2f2000baa1e6d182950fb666c2e87ec2021f43e806),(4,0x42221202,0xdb6c4941336001713fdb6c110d800f7bf1300c57d922818a0b141bf6),(4,0x44241404,0x40a06236dbb53726184ded5cc007298124b00145f3a9b68b01d0fd92)]),(2802312,[]),(2786440,[(4,0x50201000,0xdb60263e02e8c870f366b6038d37a26e9e6e5b0802e127984a4606b3f3adb06),(4,0x51211101,0xe0c75174088d8336db1093a36d5662a3e6d89b610b3a7216e6c072cf78601d87621e),(4,0x52221202,0x6c09d61ca6162a3c4f36db18a034ca10402a9db1498193ba00209f306),(4,0x55251505,0x1b6423fcc1ab201d5680230700c3f500661b62081b2736dc29ff8011a2fb2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
abbrev c9g10 : List ExplicitEntry := [(3228808,[(4,0x40201000,0x50c03bd178a6b0344606740e4c85eb97e80080d36031af40305b25ba072),(4,0x41211101,0x40bcae75b1495b43496f7430155e047f98432309fce12315ac3ec233600557fb9142),(4,0x42221202,0x953d80016cffbb6e59b6c08d5b497d759bcf0224d1cb9b60214743651369ee),(4,0x44241404,0x436f44308d29bb0c93d2708afbc86d882e07803c7ba51a21b0860e4fa1bbe)]),(2770056,[(4,0x40201000,0x4051624fdddb68e9b30e95ce9936c1898fe00a38d88660f13fb961066c32),(4,0x41211101,0x180833a0921b6691b53668098af1b0fca99b6f042400e),(4,0x42221202,0x316a9d04039ebc8126a0cdb00617d29a736060b1f42503077d89b6d8a),(4,0x44241404,0x36c080c5ba360f4836f99a5135004db6f49861fc12743543643b8ecc2de)]),(2885256,[(4,0x30201000,0x865fe36fd87bb60ad37414c3fcdb60311401669873a23a30c77801fae8466dbb11a2),(4,0x31211101,0xea0cc114c1236666278e41c38d42601578d08d84ac38008a3ec443f6a003a37d92),(4,0x32221202,0x1f479c88dca1eb3307890cf658d840698212d812d8d0d286d1d80e13f60e),(4,0x33231303,0xc1b7a9b15b69041800f9fddbcc36d82c511fea048bbdf6d89b4daa)]),(2983560,[(4,0x30201000,0x6da90015dbcd94334cc121ec5bd303536d5b6dcc228ffd82),(4,0x31211101,0x180216f2586cbd05e80986280cdb04b09595edb9c26c9adb64ac90f42),(4,0x32221202,0x280711f42086003ae7f22aa736c87e3c07d09ccc2e7cc1bac0efcea4a0dbb49022),(4,0x33231303,0x18508a74d8018a37ab8ebee00288bd1a659d55ac049b6d8a4c0015cbe0c1e2ba22)]),(2954888,[(4,0x30201000,0x617f7d818919b60536dcac80e82cd1926d4d80783f6f5f1189b00de3da2),(4,0x31211101,0xd80382792c01307bb536ddb16cf2b30793ea0d120d06d12800d769f16c45ef800cf1c81be),(4,0x32221202,0x506024ef6a50c46e5cd084b506dd271ec624011e1f4a444da2),(4,0x33231303,0xa37506c23344800085fef16db74491e41ea6deb3406db0010e7ece)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g10ok : ∀ e ∈ c9g10, c9valid e = true := c9good c9g10
abbrev c9g11 : List ExplicitEntry := [(2725512,[(4,0x30201000,0x1368ec809236011e278ad9016213ef6f88d80084bc9305f4e6c6c107fdb2),(4,0x31211101,0x11d09dff5a38773136deb11a68c9311b1c3e80d68039e4d42da09046),(4,0x32221202,0xc0617c8a05db5e100a49e60254c866407f7ccd36d83c9cbc80990d360b36022),(4,0x33231303,0x1007f7413075bec4987f030f014000acbdca401e6af9a02c6e8dd36032af601427218a)]),(3053192,[]),(2926216,[(4,0x30201000,0x1b6dcc1503d8a236040449e00324e4099b6221c0eac474250156b0013568a3f5a22),(4,0x31211101,0x32735e845060010bbc908025d0fb9b0bbf5b4d483f3ee2100f807a7d11362766d398409edba),(4,0x32221202,0x10283058d34f4806ede511939b00599ed5465054d80342f6cb0d92),(4,0x33231303,0x6187a467a40ed1b6510ce830ef8dd0dbe4c1369800b23d82b6c053fca054db461bf7b00b597b2)]),(2696840,[(4,0x30201000,0x40e421bd4c50008001067f1b404409800983a28bb7803c36c1336e8c1e0ba812),(4,0x31211101,0x6f1258b6c0ac0b054fb1730704f207580e2ad118204802e80e2a3e107a90099bea5821c7402),(4,0x32221202,0x260006fbf03c0f50149b7500355ba11043476282e9483b66dd6015b5a80a),(4,0x33231303,0x1801157b7540024bea0a9b01547b430326d894db22f370180fa059bc9297ba181002)]),(2795144,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g11ok : ∀ e ∈ c9g11, c9valid e = true := c9good c9g11
abbrev c9g12 : List ExplicitEntry := [(2897544,[(4,0x30201000,0xdb4158b5a130893c0390bfc4d88d2e7718a0faf76f36db9586229faf62b60c68e4301337d92),(4,0x31211101,0x1b0a3853bd2ebb466c275e66d81b41b169b60ecc6e4048d8a2345f6fd301c4fb06),(4,0x32221202,0x19bbcf0019c70821300567f44c0d7de30dd28914f90cd601307b066d0c29dc2b0e3c9a42),(4,0x33231303,0x51efb0b5b14200063de81e9f50271b7e43000563fc391a2db603a2ec1823c57a52)]),(2995848,[(4,0x30201000,0x651643d502ab87f147475d41cd810a5caca0e4183212f9810fb5e00be76192086dde66ccb4d6),(4,0x31211101,0x4010115f37b6f9855ed1898020ce0019ff3330216368016dfa42bcb3b0230b7ce7ae),(4,0x32221202,0x30598089ce43b5b24539c812694df3202a08d20141a9c790e4dbe0bb9eda2),(4,0x33231303,0xd9428d91123031c7ff2201427b749808ea0f1980c72c201618354c0b230f8a)]),(3196552,[]),(2967176,[]),(2737800,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g12ok : ∀ e ∈ c9g12, c9valid e = true := c9good c9g12
abbrev c9g13 : List ExplicitEntry := [(3294856,[]),(3065480,[])]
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
    (hrange : 2211210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4540200) : p ∈ ([] : List Nat) := by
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
def c10pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (2211210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4540200))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(3293184,[(4,0x480080940900,0x8011e67a0411df8003fcf0000311fd4c3c3e7ebe6280000bf750865004f1f0164eda7c9b009199f4e74023eaffb83b21b002e473dda),(4,0x944904980880,0x9b6ed607b06c3eb601026502180b9bc837439c70356995bc96500d8bd30009a95c20049807cda59b22387fb842),(4,0x984884484084,0xc1ad363c2000fb58000fd74962000a6f4fc99b102efa6a04a005d1efd300038567fa5b6b4622e1f218002969fb2),(4,0x907707407007,0x374313442cfd049b075013b3200014b7ec9b61ecc85b812660154dee9a46c110e225aac0033b7d0c800022ffca),(4,0x947747447047,0x4030fcc79366a8afedd36003b45e61832db0d3280d930019bcf07c0851f000296fda26880263c0000af1e01000474f00003a7f56),(4,0x977777477077,0xd8059ed3f05b6db4f2be5ed1911834c13c874234708bb2180003eebf0db0105660003606c62c5c6fa86346002861ff2),(4,0x887787487087,0xc36001f7def35a0b5d1f800008f5fa9b4259fd20649337db1507be7001606103310c00a6d89e29286c4b1bd7c82044ff6008c2f9c832)]),(2885120,[(4,0x380080930900,0x6957ff42c8c3487013ea998a183669b001f341799b0f789c0017f7d80926006a3ed89b6d8a),(4,0x933903980880,0x1015276f3dd61b02ef79db3c1e240dc1db6009ebfbd5368a9890fd40d0da7300209f90426d8017d3fed28ae60001dcfca),(4,0x983883383083,0x60b8dde872602ac88f82a05b139bc4db0098def9a6d809234720aa1b688d1a300413c0003dde82186d92),(4,0x907707307007,0x430a69c68c8db6004e6dffc9b07bbfcf471b61784616907a45f780610ec0936186a1ef4326d00d8629d02d300013657ba),(4,0x937737337037,0x86715aad1046acc0411f0000b0df20801ae743f05368ed2bda07580efc3a5a981148d00db1efc6bf40a),(4,0x977777377077,0x1fa74000955ed9a0c001c9fb364bf1a3226022c8ba2d360222b000798c2035b6d8364e58000bfad051183501b68d836),(4,0x887787387087,0x1b422fcef0001f11e42c5002652cbf27304065c001ff4e8044000245fece2008c6d399b6dc388c010ffb68c195b80210b681ea)]),(2983424,[(4,0x380080930900,0x529b0dbb2606000ea77fa4761a38109d2de8434302e0680000323f749ea8e000e4cf52c002967600006bbeab225370004331f45b0019cf80003eb782),(4,0x933903980880,0x36db348c000407e095e38109dd19e6740c3b470000365fe136c00231b7dd84d5bd800d3a9faa40a08680317300d8da0a),(4,0x983883383083,0x1b6d92c046d799262cd300672e77b6d83d02398b0003903e8168c361a639e8a986c04dea3fd0db6c0014bfb16),(4,0x907707307007,0x45ec027fd4114c001af3f6cc157bb00063ab4533f7ce00a8c350270bdcd1b0000565f6db6dbc6680a0b2004135800029ef8a),(4,0x937737337037,0xd8075b0f6c2d7b9b24803dc9d04c4005f791eea8206a7cf50776d9261801beaf70a4001aed6f9a),(4,0x977777377077,0xd8db6769230177d38009b1b2c0671616f8010f2c0001eb3f450600044e8f4628374c070a5d029b6cd9dcd1c346417eb8002a57456),(4,0x887787387087,0x6c054389f258006e9f6c9b6c57f56742660020a7b96210b006cda13b0021e9ed531b5cf9c9b6003d865f46)]),(2897408,[(4,0x380080930900,0xdb646d800d420fa29b6461801607ed1300c930007eba39a003b11b0286d5e6d9a0309580098f9b2),(4,0x933903980880,0x147be876b0c02402fe8843c262d3a3171000e5c11f245050143dc1ac0896090022e91d169b80e870ea1e23a68006903db2),(4,0x983883383083,0x9bd8c7a865d420db729b1c624660c9b107152226a0e862fcdba400a78fbd69801cdec7b460000c9bd9a),(4,0x907707307007,0x192e2b40001e77c940882d141c81b36c03abcda3a48759b0e8c1283000c53f3200023ebcde61b6d04e71f431fa33506d8a),(4,0x937737337037,0x1433e657e8a4206c00d523de246c13446d41dadb00f05d7b3101b05e04e9d3782d81fe9a6a02980c8fdb42336),(4,0x977777377077,0x1002a766d0490365bfb00005a7eca41b6e90015db0002fdd1aa11168004d6c000311fa3601e4fee536c00577ed8250307b1cec12),(4,0x887787387087,0xdb000d5b9fa60ed6b63911d3474db6c51000110bf66c59e08d2d4d8004ad7c26de2)]),(2995712,[(4,0x380080930900,0x6d809d8d97d32a0367f36c02127db339d2740027725f6b6037df470d82ad7b669906d7d6ff68156c0283960000e2f8408e),(4,0x933903980880,0x2800bf7b90636c0025cdecd3018bfe77d82e0f7c00006d9ee9300092b80001aefc3009a7cfe591b3795cc000f77d18ba690064fc8743f6),(4,0x983883383083,0x46d89b6000983f16300170e60001eeea001a7bc03586be13c1f36dabc003e6f658a1de6ca5fa0001667a2),(4,0x907707307007,0xd200007667c9817ef80023cfd9260305df6246000449f83340382fc6a0e80fe970002ee6a1ecc34f73662d126008353a81a),(4,0x937737337037,0x3703652b0000d77740f36c00161cf6e880141fc000f60e7c42347307236005e1c00027f720ed00506fb64c071390de180e2f800527a386),(4,0x977777377077,0x120019d27e460748e8f10802418d1b21221c008334d66db00327e3f482a48f000bf9e854c172fe00090350427b3406),(4,0x887787387087,0xe807e0246846c05abd3d8a23002d753ec46d839b0ba3ff0001e68c20f5081e87a01e60bacb90731395d8002e7d1d2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(3294720,[(4,0x900400300000,0x4c08197b94d8079ffbe193000cd63e6b6046dbb1fc9b6dd36500009d47f25b6193e98ab3502360905d16e),(4,0x930430330030,0x5009ff306f4d8032103ff5b18371180725ac0001666c3362247e6e92180112740a4606b879a9b0290cc0009ab4f6),(4,0x940440340040,0x40c1547b32002c13dab101f61b612719c750221674006c5fc0002d2f0811325603cfe86d9b6619bb56613a2136a804a65b848c002af1e4e),(4,0x880480380080,0x36c001639fe198fc0aab807aa602d1fb73640a4b11b505670c2acb00032d6e4087dd69ee6d8000cd8f3236c000495f36),(4,0x903403303003,0x120955f34f6d4c005abfa534d9303600027ef044029eca77d941e060145a63354003320f0000b33414b5b0285e00012fa7e2),(4,0x933433333033,0x6c0d34c87d2da00c465b49660578da055040b78019235066d202427745adb11276f98b986c0d992d07b02e),(4,0x943443343043,0x9802a575033615deefb346180001a0fe3b62da6721e3c179f004d0de3c9360001f47ed040d806d56ef812574023f377bd6),(4,0x883483383083,0x120c017e5c7b28db04c6337433e6d81dc1cd842802fe26c3a23600ec48f6446d94ce0007a052014f6e7b736c00028c1ece),(4,0x904404304004,0x30595aec13c342e40002a7f7eb36003877b336dd3381f9cdc00058b35024a06db6a88c0545f0004fa1fb30d9a),(4,0x934434334034,0x604d3e0024e3424d80005ade68c07a001da5a124000c91bf133cb9c01cade8f1801337801e495bd53076dc00ad9d0d8a1bf6),(4,0x944444344044,0x236464290cc980003a2e884da0460b181a28a000fc517926d884006e4379a10bb802e8e600001e7f8bc432862),(4,0x884484384084,0x18600d90acfa50c0509bef3440071fa09b66c801b7e0f83085d76de2d01ac9e001b4ff828e85210f98a),(4,0x707407307007,0x3605f8700065dec3cda1726dc93900530769f330a2f9b6c9805ee7b608081edc000abda813cdb0001d28f636d8006227e6e),(4,0x737437337037,0x460c7d6c0007cfcccc331e00837240b7a04948cbda9b6d83c80e51c002d9c00011769c150300923c82b9c825bc0c001f75e8408e190dfa),(4,0x747447347047,0x1b6d16c160bc00298f208d3003fd7d12d27506e1e2003247fb0641a7cb7f20542001561ffa9034a4e8003e76779a),(4,0x777477377077,0x1800285bf510db6d54da86002f878002e44f34da314def79926da246c001183e6d827a)]),(3065344,[(4,0x500400300000,0x32075c0125ac000260fa2cd87afb1f72b6c00078d7dc43fcd92283848d9b360370f98000131f21eb4dc2),(4,0x530430330030,0x430033397a1b610af33a724803564c00671fd12a204a1e9b0288009471f704500263cbd088d206a164d9a),(4,0x540440340040,0xd8016b6a02c208fb6d5ed80ed5e0017147d18019d7615186d8ad90304d3609b25d06e),(4,0x550450350050,0x505b14c00e15c00016a350426001febe8d32f2cae0008ab5d1c6c05202d8000a3665002283a3076de00170fe8cb2b46fcc491f80087f486),(4,0x503403303003,0x4c08f8da30370aead70003156e8c6211284e9cd1368094b800b211742398870b08897b7688600002fdf23002369f16),(4,0x533433333033,0x1b64b00b5fdd10e267f06630f6ec8c002065ee9b00227d257b1dd77e42998aa1fc000f934a6c248cd18a),(4,0x543443343043,0x1b6126a9834e36c0045cdf8210c1a329fa81ca1b001b47c94c04285bde1a8669b0091f87fc9b6c001f0fd2),(4,0x553453353053,0xc3a2f008dcb60d30268e8c91537cf530f19b61f9f7a4ac360041dcf466d802125f7e0618060e5e7aa),(4,0x504404304004,0x285e64b6000ab5fb70800221f6e02000e2c1fa71006063ff786db04db530013efdca),(4,0x534434334034,0x4aae6d8c062bbc000524d8067a91c0d1b0319b3c014b1a326db01194ee7a1b00664bed8430050bbdeab8e700011ffa2),(4,0x544444344044,0x157b9b236c412b2d40e425e6011471f69c06a00005315f0cdb0037cd77c2004b57c9120485e4ea1a50d82),(4,0x554454354054,0x400cc7a0fb4c021fb080136db6628013aabdda6d805affc000153fa2421b6db76d9514fd0c0496),(4,0x505405305005,0xc2d1f90dcbb600c53af74a02e08643f74fda860060d7ba76c3606cbd8122c0e60796260002b6b0804dcc061ecd8001606d022),(4,0x535435335035,0x6db6f4c36ddb86800151a3f03085bc003fbf15a001cf380014a68021900b211f00003e4e8f44045309efa1d172002e4f30000779a12),(4,0x545445345045,0x6c6186203e8b231442d90dba6898b84e002312d21b1435b00460ed400d83997c1fb4880c560db415013b1fa80a),(4,0x555455355055,0x62002ea0e61d2de503aa18611027e75023632101e0002173d18f305b2f786025670004d6dc091a00141bd16b07d9e0043c6a1ce)]),(2785408,[(4,0x900500200000,0x827e0091f9e42f8380389e00037bd84720172f4392012383dcb2300315e030c01f8060000ad9e498d82e6fc8dea),(4,0x920520220020,0x4c013a9e776e01f5e3a81336956ca34677074c80262c180003dadc012c15e60cdb6dc812383c00044df46),(4,0x950550250050,0x2001956f508602d8d7b8339b6001a35ed889016237a6c00656fca606ddbef4e843d84bc00c05f35046),(4,0x880580280080,0x206157eb80200768fd05c8d804acf000298ef508680f415e853fe054360003cc7ba80f881e0001131f74d84a5a9800071de026d8a),(4,0x902502202002,0x100c8278000577ceb00aafd9bd20c004fff64d126c0000e75f021e0a8d0e0001b0f85080121dedc9b019cfbb026),(4,0x922522222022,0x311e0061b3f64d932cce62e42df79b6e59806ceba2b607a3f6f10809edceef8b6c80ad0edf72),(4,0x952552252052,0x23000d32ffa591a2c2660032353b028c36d0463198b000560d86e9b041c7c0167339fc607016c000e9e6104246df85030075cbdaa),(4,0x882582282082,0x300007187e422ee6042485f85360f377a356581a21ab4d8a4d84071f87dc8ddc0387dd5e49b67ef0e3000095ceb08022fdf4a),(4,0x905505205005,0x81a5209941d83074db310f04564780001bc6c1a46489d6002f3e882137e913f2189f7914703928721e2),(4,0x925525225025,0x86db330f65c004e1a6221b0001c99fd27eb30c09a0ce00017b9d89537ccc4d0ec0088b85fc251b90009b6c000ce5d46c19542d9e2e),(4,0x955555255055,0x6d80017bbc4d3609a6cb64ef96ed78c8d60097b21d34158be6cfcc0097ba05a1bf6),(4,0x885585285085,0x10cacd6f8001d6d730c5f21d33612cecc7e4a18002a1df14d8019c7ef1400f77d8be42c69c0051790c8c37f366e),(4,0x707507207007,0x6c1bc6f0002f0fea506000288f70c200044f1fdd4325436d1917ac00066ffa591171dc90c2060dc2),(4,0x727527227027,0x43027f7f0a600036fff13601337b40737e00c3bf00012d67fa6db848c00133df54d809bf789605144f2a),(4,0x757557257057,0xc020b1d09acdc876f073ed24da0750d82fb75e3d133ca4f00601af423ef4e70b03ddf6d82),(4,0x777577277077,0xc8f600077c3c56c32bbf424c0887c829b731f5a764e887f3701a636e736c00529afd4802b2ff6d82e370004c67ba)]),(3227776,[(4,0x900400200000,0x249d64012f4e0f0342960c002e1fe4c655fb0000eb879a20cf00285f00016669a94022a3a00003d8fe1236d0436d8a),(4,0x920420220020,0x13a1720dd1b1f644e800004cb7ea4e3e008598002c7e85364a609f47ee236c44000be15e8cdb0aae931fa8a6fed8003107ea),(4,0x940440240040,0x1202a6fd86db2230871da3c4db108a09a10456c01dce0004cfa6b6c059f2f11b500237efd8cdb0fb8efe8c10de2),(4,0x880480280080,0x18db1df4d3a5b608ada3344600a0073e440011f3c1918014af00013eb635ec9638d1c247e46002b3fb2),(4,0x902402202002,0x6c099475fbadb6cc30bc045d90dbb6c0185fb266c8e00a63a394db0013b61fa4becc8000eb8679a),(4,0x922422222022,0x101d71c800015d37f0d80f8dc00122e8a9b6d0506ac5040314630001c37d421097b476e6a0000103ffef6da2),(4,0x942442242042,0x11b6e1a6da22016d0f54054f5100110f0ad801a5763130050ce986d00a291f62),(4,0x882482282082,0x1b60d10d62e4dec1a21bf4d80138477c93600021ff5230010e49f8f36d501d573a),(4,0x904404204004,0x136debb69825060071c7c060e028bb1cc0140617ed8040035c78d302a29fdf9c56f5b9da),(4,0x924424224024,0x184a9b0dcd8057b99fa2122e40017ffe46db64886e1b0144d9203d4c04c2f6c4aef6192),(4,0x944444244044,0x39773250d8000ac1fb44600f9b9dac4b5d1b77a708c07580016d27409b68e6c3a5796de421900001aa7f2e),(4,0x884484284084,0x1000017a5f4a97e6d8be614e3e0010a763907e7b002c0e00012d730f4a0016534130c6be74ca000327bfed069a003edf000524df16),(4,0x707407207007,0x34393b3906ccb72c8628a0072e077d9a050784668e86ed3600021e7d420016f7daf307f4e4350402678f028428bfda),(4,0x727427227027,0x180d8659f02860998bee44460000de3e123646820e7cc84001ac3ffad0483408977f426c0061e1ee9b000d247d2),(4,0x747447247047,0x1ebb60072cec302f7fbde6200007853e26c6ef38ae64db000575fc8860003fdf0a09857d036044daa),(4,0x777477277077,0x303da63d9086d8001a9fc58c1aa1a00e1800daee86cc06b5fb56601775e000169f0b36d90180a192)]),(2769024,[(4,0x900400200000,0xd806199b001b4f5a46d8000103fd2d8268f90ed0c53f6c56cf8bc1dc97f573613b46c30000fe47d2),(4,0x920420220020,0x5b6be64a03f21826009ac7ec6d80165b0002106604b6044dcdf92c165bc000dcef64c25017a159856),(4,0x940440240040,0x93d600a2f0001fdc868f3601537d049b05492f61846f13404602380c4f14f3b80a36ab9e29436d8ad18a3f80215bf6a),(4,0x880480280080,0x323030038ab0000a13a930e4ab9d9004a9cee4c130cf8001143d208dcba19281befcdb36800124f82),(4,0x902402202002,0xb06dccd72e47b144000427e810f53339f6c00014f6f90c3066db67b4fd8be21016c8015947d79a),(4,0x922422222022,0xaa3c03a6b0002106a00a830f1a662f075000003fbf221b0067f8f5421ff60006dfe47125a6b8d3605158dd26c0010a8fe0e),(4,0x942442242042,0x6c0d9be70b6de21febc0002a6ffcd80c06f0000fd74b1830000a07dda6c00285fc4436cb17fbb9ca),(4,0x882482282082,0x1b69b086c17f2fe8ee6c0071c7da24600394879311b646c12a1e09ece20203f3c1983766081bc6),(4,0x904404204004,0xdb2136af0013df00012bff1985ee7b6c6d8050e837fa604d1f9d721756d864c59fd019779c000171388460002d47c2),(4,0x924424224024,0x6dacc4cba36330c9c01af7c0000fd7615a86c88c0f0f1b169362a61564248f946818000463f048bacb9c00042770a),(4,0x944444244044,0x4c2cfdf0016169dc6165360001f77e536826618001e1721828077e2c0012c0d1e326fd002a4fc0fcc16517000207dc153f7700cf6d1da),(4,0x884484284084,0x63c7de0000d70fc100a8fc00379f3be900b7b2ec41b1057f70001a89de8c00bacfffc5b6dbf79b6c0004adbfa5800c9aec2a),(4,0x707407207007,0x13001913f94002c8fb7af4cc11b004abffd261c6b006ffd0869fc04ffa3350b1fbe25b84270b0005af742),(4,0x727427227027,0x6282190e1180127ded8b324c0ba0000d9f7e0e480d800579bd5c8db0021abf5730c4e002cfd1ca6d81e58fd810dba),(4,0x747447247047,0x5830e01f5c00007f760d6c168e2deede6130c1c2a6c536fcc05247b158302af5567b1b00192bdf2),(4,0x777477277077,0x36045febbf26db674f477ec0241295f801541f807e9e6698040fd00a672e6e001f4760126020ef97abc481a3039a68d425e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(3163264,[(4,0x900400200000,0x4c3613b88d12110e4300005fcf92c0ea9f0000362fd69b6001b91ff4bd419c5cc0146c7d419e20018f6602680001ab78a),(4,0x920420220020,0x1b6ec218c9b9ab21ebe2028cadbf132c1ee1030000b6fee9e8dd4f000683e83bb0d9af400002307c19498600e3bd22006fbe0002a1df36),(4,0x940440240040,0x320e24c3ff253df4878d98300033c8f810031747f6c8cb902588780fa74d80000a53dd31e07802d3f2000007c3e69b000fcbf64e),(4,0x880480280080,0x6db00001d3fb1b3967ff2a20052238840008c7ef466c0232a3fd5a80070f7ea4db6c46c3e7ea9742),(4,0x902402202002,0x36dbf36043efdef5e408f87db836d800016f7d14d88e0ce002227da8336348d600417cea47eb201082721d26db00002617da),(4,0x922422222022,0x6d8215042f61833e8eae000630e1660fddf6dd6d8009627c9c60051a5efab2fde80c39a55ff336c01ca5edd603173081be6),(4,0x942442242042,0x99b1e6d09b74c25c68dc930009ecf47c9b203afc0038967507558039f330003bb8d8e4d06000311f8371b66da3a),(4,0x882482282082,0x2466600e91b9c1b0077cff65436d800d9df12838f96d1990041ffa4b06dfa23611f775e2186001120fa2),(4,0x904404204004,0x62063b0e48e9d0736bb0000ff68a9b0002fdf532af2f000b3f800014a70a740ec1ce7c840db6d19b183026946c736c38df2d862e),(4,0x924424224024,0x36c04aaf6da9b6f14d1105880ba861b683ae3f00008e2e653001b99bfd304553537f26f2cc35cc601537b80a),(4,0x944444244044,0x378dd28e878db6c0001ae7e3360018d7fe81f75e0007b1fea69c2db000917f198395e434043fed804f23478a),(4,0x884484284084,0x2321b28373b16c21f6e0000611fcf3181e73214c39800a5bf689b428084fd6dc80119a039d28008075ff9886dd2),(4,0x707407207007,0xc43f1801877b0841ef300007387ba1a8e4002bb6f32002f446f8388d9b600e801e0e6c019dccc1592fdcd8a),(4,0x727427227027,0x1447b0002d5f904003604bc5880011c5e810003f47b34804b748f9a6d84f7afc000133688cc0cb7d8ad0ab67e84e),(4,0x747447247047,0x6d800044ebd0c361d2dc3b04f9834fb281a1b0259bd8001115f94d80445edc88189cc00713d09b01bd9d27051763a802),(4,0x777477277077,0x30bbbc86d4c00c25edb26db0017370000883ee9ed704ee2327f3368e7400ce929a48336d151025ede0072e3a377406b5f12)]),(2704512,[(4,0x900400200000,0x2911c000b36df82303c5f0001eb3d136027778001be78846491b026437ce03b2007801353c0007edff898dc8f6db2d80266f1a),(4,0x920420220020,0x1300fcc36009b66e6c4b32f302306b566000919ba591b00e51c001741d0a6c00e29fe24600a95f7a41bcdd2),(4,0x940440240040,0x2003876c000103f9b6f744d18012f0cd151532c01156c00001b4fa843729bcb9bf7b6f9cd160c4e6e2300246f7b96),(4,0x880480280080,0x4c8c136ac002e5e41c3982c6f8024d34f3740003303ed6834726c8f191b0d362bfa5e3000de5c3ccdb6db2),(4,0x902402202002,0x280177afb4286c0d66eb000022aef524b1b00583dd29a284c100af80006363c164000bfb0fd30d3de01425f608d802f99f16),(4,0x922422222022,0x8f0f2dfc000f7fb0a4c00582ff5a6d888020a3000b1fa93601656bec5850bd834647010ce773b6db005bbfdb06),(4,0x942442242042,0x3e9300515a83c2da7465c2267b60930ac1d1ab600a4c350148d98201f37b4795fc7a833e40000848f2236dea),(4,0x882482282082,0x10db64b600566fb3f941b6000285fccdb6000d9bff548c096cba09ed8013a1793d3006f5f2126c07d8bdaa),(4,0x904404204004,0x1b019a9e0007487b0a0044dc8769b08fa6f73314fce8000713e49b043afa1a847af00ed11b0087e1b60050489df73d6),(4,0x924424224024,0xd83563814c001d2cfe4b662a7600bb3dce1b686c3cf6a20a39bc580c9863ee59b218954660044043609b0d8a),(4,0x944444244044,0x18018f9fb8db65eab3c7999b311f38005f6798c1fa5d0d51ed730000bf7c54830100359fb4db60280dbdf6a002ea9578a),(4,0x884484284084,0x361200dc7fc536db748db7e6db6dca52bd0de2801c01073c0002dc3850cb3980006a3ded8a179f000031dfda),(4,0x707407207007,0x4db6dda2ad7372cc3fe0c96a8c7aba0c30000babdd84300204e6236e9c43a362c0fc003bfa388700003c34f82),(4,0x727427227027,0x2226faf98e66c360008af7b26c00081fc4db6e918004f1f6c603244702da33b3f81fe551a876),(4,0x747447247047,0xc1b60900f0bc80018f15fc4db6da3176e90bb4db44a0c10199d00000e21e26418a39e0015d86c7b084f2182c1a1ef1b0002c6795e),(4,0x777477277077,0x40149fedb04d873a87f7c5cca8edc0022ae86d5b60205b7f9a6ca00bfff4e33607bbf8004e78fa661cddf6c4db469eb5613d0ee)]),(2802816,[(4,0x500400200000,0x600511caa3601f39bfd9cc037887c0004283e01823676723de6ecaa1c0859ca6c247b4b9136509573cccc1819fd3a32),(4,0x520420220020,0x82ea7f000c46781b6c00006ade2fc61b746c2b83f00084e3d894cb3266be036dbb4d036d8b2060006bb8000181fba),(4,0x540440240040,0x440b1813e8444a38085ba1f501067580039f3a0144700004d67fd20073e6c1a6c19af3c7f12cfe4000c6bdfe5b024dfed92),(4,0x550450250050,0x906767d600693ce85314d0643471000072cf666d800b93c0000d43f9241b748206e1100ad658000a97c49b86),(4,0x502402202002,0x9b6d8a00045bcffa5007af7d90281d00000e5df69b1d920d8000407ef10c17f4abad31b27c02aeb800068b743cd84b3b30004f16e26),(4,0x522422222022,0xc2239ca6002edf1794609679f43b37090ef3e8374c04d0fb00155b7fd9b6c198295e0085180007b5ca20008c7dea),(4,0x542442242042,0x2600eee7b626c0009d7dd4db53a5ffbd4b6db66cd82f09d1e1b6005be8f26205d54fc000144df46c02108e0001003c4e),(4,0x552452252052,0xdb01fcbcbd5b0064f15e0a6e864532977356e85b7688e3520042bf474983648c010300002a5fe9b65f8336000263f3a),(4,0x504404204004,0x140039f737cf2463a1e38342f0083978cdb6490410f6c000306f21000ae678a9b0036267c88c003b0f92),(4,0x524424224024,0x6e0f2d3dd83514a73004f7cc2936c0014a798c0005f67c111817b463fae6005c933d1cc924080fec0000983df2),(4,0x544444244044,0x117f21b019d87e88660001c6bd114473a26491b6c201fed600120b891002422ec20c180893c00102742),(4,0x554454254054,0x801842d43cdb0005534f8b9b0030c41f34901600ff6c724644eeaed198a07817b5ff000025c7ebcdb000021a7c1b004e1d80004087f2),(4,0x505405205005,0x8000297f47900f25237aa640a1ffe0005b2e1264a6c2e20ba0982d9f6df278635efde6d80e90b80010ef732),(4,0x525425225025,0xcd4b18014a5f3ac0ebdf00041f9fca6d82bd0e0004a1e423864618f6d8002c9fda6092fe70a1104e00039f792a0c0707327e2),(4,0x545445245045,0xdb0000b15e46c0fc2e6f136d8181c4bf421b1b127e000fc37c09c0020627abe60db7cd60db4304f9b68f5e),(4,0x555455255055,0x1b6dfa2001152f7b330b95e8dca001ce9a7c54c007eccfd2c0c162bb17e536d493a)]),(2786944,[(4,0x500300200000,0x6db10f548be300cab7084c4300005d1e2b60001befb34c01d3860000fd1b02e802ee713346d12187000c54ed806c1cd6f12),(4,0x520320220020,0x2823ede8f96a3cdb000d1fee936de90399007d8ed7a20ff7b6e30c91000172fba40324df4a),(4,0x530330230030,0x206ff8c002f7f9041ba3609b65396995c2e9b600ad013c52024ffb8076570020d3cf2460002d5fba6db2),(4,0x550350250050,0x81a28aec001dcf2b409acba1b14db0c874f49843eb00243ba093659252cea31422d6d6760c99c188debdc862208db2),(4,0x502302202002,0x1223b8270001c5be13601b37b0ed5003db2e0001c9f4a8c02d1f5a2360000cabc9b8036075221cc4ed3d790c14a2f7de2),(4,0x522322222022,0x1b01424fb6a230000503e6c2306a0d580001bdf32d91b7ec8db53283cf00000b57d5216e60b0bdf9062d1b801d694f30b7e),(4,0x532332232032,0x4f1e0c12e10f228600b2a23e2c986cda03ed36c9995b3d09b6cd011fe8f9c4900f5f46000222ec6dec719bfabb08e),(4,0x552352252052,0x6c0323f419d000c70f9a6045a600120b46446ee86c19e637b68d0437ccda81ede6c4401511fb7da),(4,0x503303203003,0x36d80008ddee6d8260839e212cfc8628901b6e621356827987336681a7a6c1991a2),(4,0x523323223023,0x18238746ae4000711fd188604ae314e708000468bf191b1bab9677990752d39c336c00122be26ce39fd0d92),(4,0x533333233033,0x9c830e78ab000172de43db51c6a6f1be3425c00ee740380ed647a19a6db3fdc8ee08001d7af8a6db41802a9d8f7aa),(4,0x553353253053,0xc48a7b70c317fb04a15ac0058fa2b4301b0c600028dd0130ebb3000aef991b8272938000d55a0b36df9b823d4af0a),(4,0x505305205005,0x3606afff40afaf306400a9f1f0586dba4d9fda5e000fb3e7260f488fdfa6db5236d9a),(4,0x525325225025,0x200010957a0441ef4c304221af6004aea5c292115b580905cd16db21a6c7856db6c133c27c446d81209d702),(4,0x535335235035,0x4000410f9102440f364db000027ef41180074fff250c000517bed440040fa8387a800074fe46178e6001356a0dd2),(4,0x555355255055,0x1b6000ccbcc8c165c7a3d9a4c00741be86c000234f47cdbf36d82406d808cd7323686172c000224e96)]),(2958976,[(4,0x900300200000,0x1b0532e00217660460303f64e20120cf0002dff92dbf03118dcfe99241cc000080fd9d30002a25f49400016afb16c01adeeb6),(4,0x920320220020,0x50207c43ed1ed030071487c5936000b93fa0fa7cc0001127da60b7fdbf360ae32e34d800052c7912000018f7c2),(4,0x930330230030,0x1b6cbd12fbc86c1495fb7e48aae6a0de98380becd30167cf218b002f93c000103ff488d8003f1eca1b202),(4,0x880380280080,0x3600250d7d0c14c300297d18b118accf99c423e7360980f98fb812073662a36e626daa),(4,0x902302202002,0xdb00cd6e00051bfb5601058f0000434f86405af3d0040011b7d929b6d548cfee8b93c088f7c0149f403b603358f7a),(4,0x922322222022,0x11b0236d13600761e3283ff19b4a71a06000567f836915f0a45b18903c0be002b1cea10c01023d0de),(4,0x932332232032,0x7145d8f22c067bf78e7036af75a4bcdaa784008cc4e026a73a6d9037c6f3a46daa),(4,0x882382282082,0x36d8000d32fe5230cd817855d6f50d07c6a8c7108c0049af6cd981fca73bdc75a601c4f0b36db6648037ddc002511d826),(4,0x903303203003,0x1836662dbe0000449f8b6c09885ff95283003a11ff9081b6c9903f384acde0138c97c2688089fb7d86cd80f95cff92),(4,0x923323223023,0x367345fc00003abf753568c002e6bff5288d70b0001576602640950bf43c5337956c000c60e130d8a08965d0c4600b3fe0001c9791e983806320c0004c0b9016),(4,0x933333233033,0x1faf376b0757cc9b2fcbecd2cdb0005855fa9185eed7d104511801f8ea4a807430003257b44c027378001433a12),(4,0x883383283083,0x8c06b5fbc36018dffb748026a2af9492e770a661115800a2344581bbfed90a03020d39027d7b60009a1f26),(4,0x707307207007,0xf40579df800592873321810e27c00025739936165fcc000c666906c0181fb72fcd81184e44c4447fa0a425580332d208c0cf7eda2),(4,0x727327227027,0x1b600326f336c00715ffc996501801a70f84d8000142fd22016e8f00046fad824c00676fe26514ac86dcc8233a8ce26),(4,0x737337237037,0x3340c0c0672f000055efa610003152f04cfbc0bae735f14c10a3a0000560f811b1fba8c19853900a80780087967f2d1ccb76f6a),(4,0x777377277077,0x50160630bf9f00004bbd8651b6c6038b7a94d97b157788d9b020028a460002fef01b609505c0f920d9182273d9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(2729600,[(4,0x900300200000,0xd802af600038fe051b6e929c380c18a5c0032569cf38145bec00053ad208443001bf7ee9367e97738307bfd600001f37d2),(4,0x920320220020,0x86ec9b7e9b001028fd48041e14fcd3600aafdb748ff40109849f2cdb0009bbfbd36c0028df46),(4,0x930330230030,0x3a0f2eaf80012f0d04d8118fb566dbb293e6e9307ba1dacdf0700785f3d4e81112fd008118180190682e),(4,0x880380280080,0x319de60032dcc1fa60545fb6cd4db950c0aa2e000f6bd2e6d9a82ef3253ab8018be616f9b7a8cf78021be1b1c6db077ab9fb852),(4,0x902302202002,0x1832e1f3a32148f8c005a5f326375f68f82da74942bbd80177830f74456d400013c4fdaa6d93788f46dcdb0191113fc2),(4,0x922322222022,0x3075ce85444e7b00a8c07ea6db626d8b88d121b1ca42c00313eb8910014c7e8636ab9af366),(4,0x932332232032,0xc4f43c0063dbadb6000217fd263f704fd98983d0000555be8ea1b07661558014274148db44800aafc0002a0792),(4,0x882382282082,0x6d85410780006c5e22301d37381f8d8efc005a3f6e1f20c18ea2de6468bf80aa570002173cec03f6bd9230d90664f60d92),(4,0x903303203003,0x9c0eba2f23cda2600c5b800192721419f3bee653358d9800351e010057f5f63245e30c8004d6fb6),(4,0x923323223023,0x280802f3973a2c4d0ea00bcd03bf14d80092be264bbfe401c40c1cc5b873541fae800717e3dd0c8fc01b3af82),(4,0x933333233033,0x209ffc00b7fdaa0298ed15e6dbf36026838001bf68e8400be9c861b004c61ed12360b1a2591edb00ccbc3f9e),(4,0x883383283083,0xc80b78d06e00695981cd9d8e23042c4bed63867e016a89dfa9973460141c736ca8014abff662177200109537da),(4,0x707307207007,0xa218089f61d6db00093b0000813cd8a0c9f10643d48411174c00268de8566c02d1e0009a3d460fb5f8008137bd911bc300c37f22),(4,0x727327227027,0x11800b8cff2506007195bc9e1a7ba3b2008d0dfd26c015016de4183173109f600563e00006dfceb6db1084796f92),(4,0x737337237037,0x36db130209f44a6c0163da2adb6dd36009f530000579f608012076000268f3a291b40010c1eab60057dcef66),(4,0x777377277077,0x906d8000612fb536c52600144dee10043b35ec1086c94087973149179b726cc037674a)]),(3057280,[(4,0x500300200000,0x50ed1001f5bf8d4c0c1fc3bb548325b61b7bbd0986da6d9b5bba926004f3b00009c0f3530167477a),(4,0x520320220020,0x4d826039e8bf366d8001b6d7cd9001f22a7aaa1bc23c3d1c38000c8f8d283600214f7f948009f7ed92),(4,0x530330230030,0x34297d1800794f97f9c8af01600045a3dcf9b0000240f66d87570ba1c261ed8554a4dcc400231bd110c63eb67d0e110f4000469faa),(4,0x550350250050,0x2b99a0000729bdd315b9bb504b8f6001682cfc591e2627fdb00164b7948c9688dc1b6002d127aa),(4,0x502302202002,0x6c22dda99e4b00555f0011bc3e09418001473d4d8667b25f826807d09c8609b66c405ef17dc0c21600a2b21a2),(4,0x522322222022,0x8cd3623e4dec661b6000515e86c004e2fdd31d31b3db74d80070bf24d8007c6bf63089ba00011a7f2),(4,0x532332232032,0x1b02bef9f1060000483f049b36d88d4f69ae61595c7dd9b7499ecc30024bbb086d89f65c4e),(4,0x552352252052,0x4d80de2fec31b0cf86fbd733db720d0d800ccbdf2419900010adf6183000c5b80003f0f979b646c031d7a19a),(4,0x503303203003,0x1a302789b65074f26dd6c9ba211d6a872f7a2c0095df6826150a0b2f67920e746d8de070877a02),(4,0x523323223023,0x6253ec00482c000163f41a8258fa1a324db6ddac8af5a80007dfcfea640003f5fde9258d1896f7cf6a12fcc092bedf1b02935f6e00e),(4,0x533333233033,0xc6cdaabe0009c38080fa189823ca3c96db091df9b0ae04f67239b877961e7461b6deb1324e400000df7dcdb6d5e),(4,0x553353253053,0xcfd9980093b0000837b845a6011568d50b0ccc0000679fe2361711aff5044d8000455ec42987b6d10565a36c49b000030bfd2),(4,0x505305205005,0x4db00362ee0a1836ca60f63b7ef9201281c7ba6db15b6dc246c07b254f836c318889722),(4,0x525325225025,0x1a600028d9e46180317ea14980abbc017120be2c8049ac0099f30b7368fd07deb009ffe44cad63db6a80664dc0003cfed6),(4,0x535335235035,0x21b12295dd6b1398044de6dd10c82be2a7454581b38abef00139f8f6e4db1646c0124b8510dca),(4,0x555355255055,0x286c1e35b3b30436c0f579c00092e795360efabc0010c81f44d9e8c048d9bb52ecad80013f67c84003982afc9900889afb458089fdb2)]),(2700928,[(4,0x900300200000,0x1837cdb60003357f52800ebad438db00004b07c3107fc3802dc7a03081b06dded80003046c6a24a2c022d7e86a48190075d1982a),(4,0x920320220020,0x4dcadb073623ddecc320f6e536031487706621b1b6cec86e64aafc00af380004fdcca0254f6d9a7457c0076d983a),(4,0x930330230030,0x906d8b0aaf8e45ae3d0c922000315f77b6c02c115fb4c297bc001712fa58078dd0c5c8c000abbd03d8f005298000fd70a),(4,0x880380280080,0x6c09216c0005f5780c01effa198a06dbd23036cf6cd11bf4d3ef00483c0002d3e14c0f68bfb71051e012c7e00019077a),(4,0x902302202002,0x6d8033fb84db6db34808e25e000e405ff7cdb85200c293b080babc01c008fe70c1b6cd604ce18002aaf0a),(4,0x922322222022,0x841d00161321f050004f0fcb8775e800332479285b9b374eeb8d202e0ae0009fcd00db6e1f897b8016f17fb76db2),(4,0x932332232032,0x506d1b6c00029d7a2460000d8bc19b00056dfd8a6c348717b5013eb00196f02623f400585fe8f36d82),(4,0x882382282082,0x32051fa00012be9e010dfa6db0717c95a0282bf9a00008acf2661b44d801d1f455b14fbf408004e1fb56),(4,0x903303203003,0x607cde06f7e59ec306c043620f570b2dc00369fc50002387f26d804e3e45b6c0002afbf29003237000311e736db16),(4,0x923323223023,0x3037dacc21b836cfb3004a49edf6a0db1b6c00a50c3dd4159ef988c68e54d10b4ff0001814fa44000f12bdde),(4,0x933333233033,0x6c0036adee0818008a63d9ea1b008992bd388c0653fd1d1547001306ffb46c000680f37240420c77401b60021958000124fa2),(4,0x883383283083,0x365f21b6487d28c00792fbd6d800f547e2cdaa4c0db788c240a169251dcca06c012bd3db2),(4,0x707307207007,0x11b66a9ef3f53000ee7db854012299cfd9200356c000b5788d01174c68898602b55d12f61997400008657aa),(4,0x727327227027,0x11b1583cfd29364f7478001e63916c084bdb35010573cea8019dbec536c00413f9089fd82fc95a802),(4,0x737337237037,0x1000f5bf6236059b04c2094c1e53003b0ec6904e4b7b171002625d3e86c0500d60000871c0ca1bf36c35e56c000456f30b6),(4,0x777377277077,0x43005228f91b0b674fc4ba0606f1edd323003c17e49905ef4362363be35ba9e4bbe00112c8f50200700b982)]),(2799232,[(4,0x500300200000,0x23640a45e445ee7432802ddb4770954cc86a98183708725e009e1b3cd118007377ed702862),(4,0x520320220020,0xb61ee3d8398e0ec0a46d810fbec0001c779c3ca7436c10801766e32a6c73044157f9ccfa3b415d78e84e),(4,0x530330230030,0x460636c1ec8d4357db600b24e92d80c11983669805bf86fe63c9361b6d536db7101d447fec9e),(4,0x550350250050,0x6c004b07b73605dbf000a92f04db726db74909b5546000071fc28363bec0007ea7ecd3601b49d8000176f0303f598000034afa2),(4,0x502302202002,0x136c0a1a3e04cd67b5b00001f8e34c8000081fd9b28354f360e6cc1d20ac61e68886c0000fc7ea0052de0004eef22),(4,0x522322222022,0x40b898011773a61c8dc0012d97e5363da8bbb1c4600041cfe5314bcc071ed79c392380322b9136d8000907ec6b1e),(4,0x532332232032,0x1826818007a1cc3162135d0edcdb68e6ac4a9f46c534dc4aaee4db15def9bb5531c08bf8007bb940dda),(4,0x552352252052,0x503084c00d8bb83be602f29802ccf8000253f53c8110c0affdb1c67e74c28c68d99b600062d3fd790968e45979bd73360b2750006158a78a),(4,0x503303203003,0xdb665fc4c01667f60d5f128cc86fc86488c00a8bc00017d38d36dd1436d593587001f268c48934ef6),(4,0x523323223023,0x86c071fa5e4c8c9207589d6db201f039cc528a40c7bd0d0001ddbdea30918017ee0002d5e92615cdfa),(4,0x533333233033,0x32520d0c6000c2f00028dd844db6e4d801ce9cfe567b378009539f1b6c51ad321e260315af6a),(4,0x553353253053,0xd80301c6bd143043a260006c19c0c46de1832b390c5360e06eaf686d806f0cfe9f90017278d0a664d4192),(4,0x505305205005,0x1b60018fbf47661b0617461002159aabf1a6dd0813ece7af811901ec5fd098b3a60059d60001583c4281b0002036f92),(4,0x525325225025,0x50db83616473c001c91fb136c0018f7c941b0004736f9b0a000bff7db26000eadff4b11aba83a36dba),(4,0x535335235035,0x40a50e41bb30001a5dfec9b600489bd8d98f6da1b3600083e7c4db64cc0a293d8b6c04d6b80018c1a72),(4,0x555355255055,0xb06c026fbbfe841836c006caafea943000761ec536000905fd246c005945eac100000545f06538f30072095f65822b780024afa2)]),(2901632,[(4,0x400300200000,0x50c006a9e0000c77f4bad3c01773a1d26045ed00000be1f69b24104ea00cd8018db619059bf0000f3dfaa81f273d28c730242d0af92),(4,0x420320220020,0x80297b6811b69eaddc0013b5e8aa8400024dffe68003daf60cd82344cff91b600295f9a300038be0001097dac3af76182),(4,0x430330230030,0x403cc6a0e480af77e4446000695f6620a851e64c60db46d80224b9e2c7eb46001c98dfc88023b6ebf4e),(4,0x440340240040,0x1002f938942bdd1bd64690fc39be36d8de14f000460ee5640016f7ccc5827ef9360045ee8134fc0000428f86),(4,0x402302202002,0x460143797e46c3422c006547026d89ba0a11ab8de480db6ae4c03a39bbc0c00815edc2),(4,0x422322222022,0xdb403922fe9e1836d9a4056e13f81b0051cc0009c7c4903f69c00145e8dc1b005615178336d81b0859c6762),(4,0x432332232032,0x9b736dbd786f2c025ee6cda000683e69b0054243f028bd0049f51fc262864c005f3c2d1ca3006e0f5046),(4,0x442342242042,0x222bcdb9b604bde6bf98c010cac0016af12c14304db66a36d813397ad30a7abec000492f330c009d7dda),(4,0x403303203003,0xc00ca7a8927483de78bdc889350000e35e2cc12f05cc9b00617ed0c0107ba0a100012c7e10a5d3802fcae36),(4,0x423323223023,0x1b604dfd3fc0d8029077abe236c03636f888db64d809a1b80009c670b6004a3edbbdb0d7bea0c49b16),(4,0x433333233033,0x8cc4fe693634399d0e266c1efc4bbfc90cff2b1e0000eb7c29b079e3000b2784db6e880145f800010b789b008699872),(4,0x443343243043,0x10069b3a09cc52b1bf952eebc0093b464249d1b94c31ee8744207bcbd395a86001490f9200ed1f800038770a),(4,0x404304204004,0x868d01090fbc7982c7f003a623c5040c38008e5e4cde0f78be234fe401a797be7a6c0004d5f4a1da),(4,0x424324224024,0x8c1cb47a1b3d366cda066c000a37d11c0d810dd30003843d821a060fb23d800012771a60cc0c00384ca06f8c019fed0376),(4,0x434334234034,0x1bb7460a96dceb26dd9b6c0b05867ea6404cf50d8b6696c05bfc86a289e74d949a02e000056598314301445a326),(4,0x444344244044,0x6d8100c1c0b6087f40009debf2986723c16c1385527cd53600dad1e9a6c00859eda26c89dbfa3386b7b61d2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(3229312,[(4,0x400300200000,0x1c18ec4fba31381806d9b00000ae6f44d80025fbc15090843da354b000a004f7092570131f3173088e660e5741273e6001753f22),(4,0x420320220020,0xa1b0004173f080032d1f6980023a7b66c032d6000529ec5c8db6db98860a03a87c061e34e000fd712),(4,0x430330230030,0x6005168e34c0ab3339076a180003f4bd16c9564460000859d822608023a83000167fe3b2023219fcacc3389c0049cf0930010668f76),(4,0x440340240040,0x9804e33c0000d3bd4a1b6ce6818bf88b9d0800447f79bf2286d8e0ffd560006e75de9000a6ac00018bfbb906dea),(4,0x402302202002,0x130387fc000f3ba289279b6e900b2ac00389f30fe9c005362bc9920c010affe06c4387100d8b9d8860332772ea6),(4,0x422322222022,0x585f1819343000f25ee550dc11ff980177b983b9b00a7a5f90a0401f799f43366db60605627da2),(4,0x432332232032,0x98058319f84600cb1bd9228dcc191bc40f2b09c9d00007bff2710d90d94b05f8f690010d7f244c97a0001067b81f4f0043938000659e26),(4,0x442342242042,0x8000741ef9ac103873183d300dfbc0008bb7074dbc48c014ec0fe28551c800008ac3cc8c5f2ad3dc2),(4,0x403303203003,0x21b210d8068d78000428d05983ceda06621cf919600085de0013971f2201303f4304460a577e778be060075c722),(4,0x423323223023,0x71ceae5b126d4037cf9b0f5e4d307e27cc921b000649800018bf83c436da1b6dc26c0a267e0000833c28e7cc0236f0a),(4,0x433333233033,0x611283b60017f9f4053366f20275d0000326fe86c00afac5f09960602c9e000869ecd26d89b64169f00170273a),(4,0x443343243043,0x236004e8a5f14d4360011e7a82b313cde62281b609b05357db7c20c1724a6436aea1b60009203fa6dd2),(4,0x404304204004,0x98598000146f91b6c0000ee7ed36e048d78f0adb0a2d6b61cbcdb0060e9c621ccacae2e609b80bacab886000208fb2),(4,0x424324224024,0xdb6db6aed8278d7ec11fc4e43741956c362eab541d898d297600000c73e6900484ae9496088bd0ce000045ff23264bcf0000d3ef16),(4,0x434334234034,0x102c270055eec3a00b5b0643769b00d773f72ed80002caf662027f5f941937360000641f08860e40010523ff6a60005eff0a),(4,0x444344244044,0xc431f800fa3cd8d900b4bd70a4db07346f000130ae21c1b24d80709e00073ee826c31e13b8d2c18005ee60000445f64604d3f12)]),(2999936,[(4,0x400300200000,0x26f0a1bf4a1800080a7b9b6c000557fce65f99d0000145fd2c05fcfb979b0351d800b03e43d46b9e0591d7442),(4,0x420320220020,0x120c01273efd6db7cf18300051b7c9308696f6d9a6c09e1bafd240000dfcfebcc04a33e17a31c898e86d82),(4,0x430330230030,0x5836db9a07cc2fa0191b6001bd1ff58a07fdb708a0dd91b00044cff5e60017f5dfe49b2),(4,0x440340240040,0x285cc0071f957d898a60288b959840bf991024c0600079fa126a38500009317b97a6d92c2e37452),(4,0x402302202002,0x61b00018d3fb0808d4e0027fe47c28004d48d0ca00193bc0003c0fed086dbd7ed8202449dedf18c192),(4,0x422322222022,0xdb1221197b839b601722661ec366d803605d08a1b608d53f000094be76683376c1c4641b137272b10c02c5e60000713e0f6197a39da),(4,0x432332232032,0x801177b20bcfb00007d1f343f5e70daadb3c008a96cc3d36c29fa77b4a21a0001353be534401f30006fb800017571a4606012a736ce),(4,0x442342242042,0xc1b05994ba5330331fb72ac1b000743f136001f32f074e6081047eb4834079c943a92002c6e8660c3e361aa),(4,0x403303203003,0x36c000069de6703b566b60dcd801878fe1306dc385c6c86470a7881b45d5f959b6d80013c97bb6db08e3f980001fdec3a),(4,0x423323223023,0x60c005f78fd48014cb800097b8d24c23b427b0d920c00a95effecc3000745e261b3d00dd1e29b6e9460b34cc1ea),(4,0x433333233033,0x472008ebe5ce6c1855847cde30ccc028999fc9b664089f61aa040c00acb891febc002377b56),(4,0x443343243043,0x11b0161af6e80123b00027fe814a3573b31d627362cf11ae3ea360a758011ff436a9b0904470000cff84a000392af76),(4,0x404304204004,0x160db251800a147b366434488ff464fe4003dbbc9886c4a020917b6c936000c41f010400001457c2),(4,0x424324224024,0x461650d7996db18f8c1d19236d04000ae97b5646097f1fdd91803d32fb65836ccd8073bbdaa),(4,0x434334234034,0x36c0002501e0d143d4c2aecf000472bcd0840bd41839b0009107ea462a05cea7cdb623abe80080243d5e),(4,0x444344244044,0xc4ae7003a1ec364c000a13db44800941fda0c6fe848c014f4c000559e606298780853ac0002016e188b9ba36d9875a680018907e2)]),(2770560,[(4,0x400300200000,0x4db02d362da077b63882b0016dafb508e9c83551bc48c0a1acbfb120fef3aaf926d830b13c8686096760027aba1b2),(4,0x420320220020,0x1b0069791f8a86d9a1a5bc81f26d2de53f41460db036021c75a4000298fe22e4f30006e00f82),(4,0x430330230030,0x1363aed0bd1cd068cf70007c0b50149ab9b4661eba7b1ec4031ff1bf91b9069bdc2fa0fd0a139b55b62d18bf72),(4,0x440340240040,0x1b07f31c0022bfe85b003d3efe460179e369e610031f57b70f6d5b75fa002626808dc0cde49b6db036c0c1cded82),(4,0x402302202002,0xc37c226f000dfdf891809d7f6c160b64bdb24e29b75600043cf009000e4b90cd9b0968f002b7dfd5d0c002c6fea),(4,0x422322222022,0x8c05b23e1560d80016f97c1360741b90ed31ce6f74326db7c61503d8001ec17cd981bde76a5fbc0078b984a),(4,0x432332232032,0x302ba380036df3b36da3112c8ffdef1b38c4600c10b990827a3e508ef002c0c00027ee887f13bff50045a93b91001043d8a),(4,0x442342242042,0x36df985d756001b19e8a8a0d9a61b22009fce860b600fd7c000089fe8b17a8d101aac097674a),(4,0x403303203003,0x2c9f0047cdc156c409278000607984a3000896abc0db98584aef3a10020b049e46d801c8be8e400424f8ad86e7fa3f8a),(4,0x423323223023,0x181adfc001996864c5cd80eb5bc00021cf621635c740027794fa4db6d9b6c274a5b9926045676000f31a71b00320ec6a),(4,0x433333233033,0x4d99838330023870000893ec4802170f7d1b60004e779246d800251fc0981ba4d0301b3fa73a85f730008193fc6),(4,0x443343243043,0x34cfc06f000e6f4ec302ad7b7a9e519b5c0b6c07cad844d8004d58000445e8c0905800fd7726c0019cfed4db956f004dc2f02),(4,0x404304204004,0x213f6e00212e894dd001e9bbcca418023b083f510c33582cc6c4bc460064eff432003e0038d6600960c00377b7c2c097b681a2),(4,0x424324224024,0x30028318001be7b5a85190dbe4a00a9835fe89b140f5c1cc313661c49c4b182930008f5da9807cdd0a621cf0069ed1e2),(4,0x434334234034,0x80145a3d91b0069a6c2336c0a9f076900095fdccc9249ef6664320724bf4a9bd52336c0000145f82),(4,0x444344244044,0x4cfcde9267f6db65d9bfe66186c02ab274a980036df81599e8007ce5a7826db00006a1e4110bcdea)]),(3162120,[(4,0x900400100000,0x204523c00117bf88f218ab800227d18b3600016bdfaed800407e0e90f06613a7a43600dde13cd4c05772cc00d803df9fa2),(4,0x910410110010,0xb06c01843ffc4681ddb9e002907660a9876698016aef5981be4f769b006f79819b00228bc50d3fc00527879bb6a0c84805dc832),(4,0x940440140040,0x604fdf6ff49b67c8011037c0d800fa79d483446d1e40e84cc0e5780087f23443600047ef9be),(4,0x880480180080,0x2fa6028ae80014aafbf650304b4eef7336db20761dfdaa001d573d4221ca08b50871427b6d1d4014437408bb8003827b56),(4,0x901401101001,0x9ada36d19b566c000213f64db668801ba7db148021b279ca6c165518bfe6c05bc93fa2),(4,0x911411111011,0x204f00339720420382600833a93019a3f641006fb8016fec3a4c7057800b4fbcd93fb979cf0674f7118000549fa76c00107e79a),(4,0x941441141041,0x6ede6e1b005eed09c30b0e9f4747c390c0041f6f26db0692e95fe7320180b57d1d2),(4,0x881481181081,0x286000c6efd4c30ab005fde86e88c007c37b081201e002c9e3623830fe2fd07be6df993d9f72),(4,0x904404104004,0x2065840e097970103dea0d936003967a1b6d1135b0130b98e40092fdf8168360013fbc00004cffa6c0387bc0001b67a2),(4,0x914414114014,0x620312767d42ded8004ebe09901bf18c000407c26183092f40a28300004aaf74b75e60034403f4640011c3cd20149f43a6),(4,0x944444144044,0x1c33fc2ea36dba50da11b70e6d8018c34e0800027f7b46603bcc006d3ce96db0000294fc6),(4,0x884484184084,0xda4109b000374fa4d8005d5800042de8c40088223c53007e0dbed14c30131f02c73cb003e56000103f1a6061fe00310bf5200321dece),(4,0x707407107007,0x300f1ec00164fd0eed8042ef7291b6dd36c002457cd6250fe00103f302800edd61f89b642800018afaa),(4,0x717417117017,0xd000216f6040d0ff8002e7ec0169282c01bff6904216a0002229fa6401b0b85090ff008b41fed6da3d496278da3032ad800424f02),(4,0x747447147047,0x130000bfbe670bea0e000a7bb1ff251803bb7d4943253f67000147bc590016343e846dda),(4,0x777477177077,0x81cafd891b06b39d009b459cf004f60e966603986580011bb4a793ba7428d44c024ec0010266069803fda2ad801c54782)]),(3048968,[(4,0x500300100000,0x6021b168c236fdf36c081de0fa1a878062ba30000611f89909111f38ccc6a500420ef099b9b2),(4,0x510310110010,0x34000c41e294b3602970fa01117720c000449e8b6ac2180b122f3261981a3848300c9d60003dff42),(4,0x530330130030,0x28035930009cee7200407af858def321b93734e2bf13994d81b007b721f498578d189400911ae76),(4,0x550350150050,0x217fb60023b1ea2374930300d8bdcb36c4e148b98d93325bee0060b7454804733fb57e),(4,0x501301101001,0xbade8ccdb6d826c0004b1e06c0009fbc5201d5e00469b1a6d1dbfdc0002c0d293611acc20310c0011ffda),(4,0x511311111011,0x60565ed96db87cdb00277c1e43127c001f9ef16236c8d7bcfccd080047857e1809ab3b056),(4,0x531331131031,0x1b01edac001e78d208735b0af923d19740004bf3dd30f1e81d844c4000ac5fd96d4f60c015bdbdc8600d2dedb41000535cfaa),(4,0x551351151051,0x10099bdbf4c5349c00503f8dcc386d7206a002db5e89180011c3e4b6c000445eaf9402877c015e15f436dbd6),(4,0x503303103003,0x1027030014bf60436461b7c3b4f009ff21f33604e1e00196b85104e7f6d5cd80a877b1360340a3fba),(4,0x513313113013,0x11b642337cc437131fb00bd35eed9b0083dbf37602b7fe94c00743fd66809f3d72a),(4,0x533333133033,0x13600b57800164f206600f603407e6039f30003fdd2100133e001066c4a2001401f62a36c9943be011e1f59b64e),(4,0x553353153053,0xa1b6e980056dfc536c069fb9d18c2d6c01fafa057e407ccb1f347d2a01f92b000438d0189c6f005b8731a16),(4,0x505305105005,0xc0a0c6c2a37bd86000263fc26db2360fd43c0007c3d29b6f8c6607e000869f290004f1f6207a5742),(4,0x515315115015,0x341b72a36e94300685f08b000035c4ff6481c0087c7b953241011d8f0031dbc0b65036),(4,0x535335135035,0x603c23efb980122fbe621b001463c18583f0001f11f86424edb9a93649820af74234011b7fb96),(4,0x555355155055,0x36064dedc206a02e415f90c9a000b03e6506c19b2cef980022ee50a1780009d7c59825ef02435afd510c7bb9b74a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(2921992,[(4,0x900300100000,0xc805d0be000d0bdbad8c145e0002297a240042b6f036d80177af93cd80260d156c2357468db201417bce0c1fd8225bc02e4fffda),(4,0x910310110010,0x3071830427dee18497f6c0016d0f02002eb1e4854ff60047bffa8713cdb54456f004acdc1119318061fe9ae),(4,0x930330130030,0x324d1b46db037a49d8c70ebac031d750e10479be62008f6b1e8300107be00023df305788d811018005ee7a2),(4,0x880380180080,0x9b0c4c02578dc16afc002a7f8a236324647c26db2236a62eec7b3652003fbe7ed36c47bedfa0a),(4,0x901301101001,0x1436d8269f6c2325065eb350826c1301eef80042c6a0ca830176a65052603476c0015a3e8c204306),(4,0x911311111011,0x18639be4cef5cda2613236d8a506c08d0d197fca0b44003b8bc4db00103e6f96),(4,0x931331131031,0x65e8be40e58610cc10a39c361788b982d30fe93ce909fb609360283de1c48b6780292e722),(4,0x881381181081,0x2181488f0001073e86d80037b3d1c8001e37d90006018ff64c8d0080039cdbf25b6d136df2),(4,0x903303103003,0x283746827101a1b0c001b123dd21809a7fe3661287db6621b6e928323082cbd82),(4,0x913313113013,0x1b6e56d8004f0ffa30db9b04c4bd0acd804d9ba83b640f5f2733014d802089c05011e78031ed192),(4,0x933333133033,0xdb789804b50fd9a20021ec0f06db0006b9e08955981142e4304c253dc87843000428fd6),(4,0x883383183083,0x86604a9403ee54394c1e7f45302bcf32424020c7f818000cebcc68089720e36140d99401973a182),(4,0x707307107007,0xda404201c087dfc3edb6e4c0864f6e136c8db00007ebd1e9b000234f62b02acb000a93a812),(4,0x717317117017,0x22a3983230288ba10b51ec01e89ee0c1884c002ee71b101505ef44141faa06efde236db2b53127402),(4,0x737337137037,0x61b8c3000c5ff59b6da2c4def36c8d0b2f730002f3d11843120b90d38d80642b6192307e5178002737cc6c226b40f9a),(4,0x777377177077,0xda0ed6f4721b6c35fe7e24a1b60cd800501be90529e00555e2723445060048bec8280d1802ce429e)]),(3061256,[(4,0x500300100000,0xd92300991b85b6c48eaba2a2fff9d180204f0001637ed1005c347ff886dbb6a06d05c00294e686d92),(4,0x510310110010,0x21e2c0284c7fdea192054bc00773c29bef805d1841810d8000216f67cc847281ca952f982),(4,0x530330130030,0x218d9bd178d3000653e4d4064ef001fb5c8594300003a7fd79b6dda6d9336012602f5104194e41b2),(4,0x550350150050,0xa0056d3c000419ed4db6c536dbc66c0009d378b98601adbe03602a8d779330515d81286b561e16),(4,0x501301101001,0x6db000250fb1b042523a7bf1302e86e254e00744f30966c0495d3e24d9b3603358f428681f2),(4,0x511311111011,0x32dc1600936701b6cd42877d80034e9f9274cdb7ace61b460983afdc001583d851b6d82),(4,0x531331131031,0x10c35ff7a50833c00db7ecd36c1339b8e311b344d831397a0980fb3e44d80be6b00020cec41bc08228f42),(4,0x551351151051,0x2009138f64b6d80006f1e4980f44c00233785196b460000ea3e11fee600858d5005d8a910e84800c803eaa8040e46000e6ef32),(4,0x503303103003,0x605c2e07b11b8790e749801c09dcb0d4dd8003dfe889042f97b62b609e626fc3200502780db000e84fea),(4,0x513313113013,0x1b6c8dc03109dc899847f478a180063de69b0c29cad1b2db4448190db43041e6c2a),(4,0x533333133033,0x18155938010873d2200746dca08180297bc00020cf9860c0837a1d0cdb137edd3dcac02c0167db9d3180c14c072ed4192),(4,0x553353153053,0x10ed601c8ba71180007c9c4e6c80f2dc000428e63741d65433e966c0104d791364e30056fac00094da8210103bc002df3417e),(4,0x505305105005,0x13000985ec50b5cdb002886bd4c317006dbd8561818198000eadfb629b4e9fad1fa),(4,0x515315115015,0x1b60002bbf686092780008f3f162001645eef20000222f8541004ced8d802866815fcdb8347c9ee26149b6f6a),(4,0x535335135035,0x146fc8003a7f72d803917adcd1b001cf3b10cc026cf0001f8e2200e0aa9f68436e84297a346),(4,0x555355155055,0x4db6059c8f21b24a99800142703a0a5bf600119be83005a9b001acfb1691b0760625180021e7813604c14ed30daa)]),(3163656,[(4,0x400300100000,0xd49c018ae829ae73079b8ae86440a0f7604749b0bdda5183551800a9ce600c980018b3f294152),(4,0x410310110010,0xd80444bd06d60d12cdb472616f2b994d045d6f8000e59d02018f6a0c53610010824e2360217f5a),(4,0x430330130030,0x150373600032af336d9890180059bdee620e2b000cc1f0a6043698003bd79416f6d8b3b8e761d36da99b76e0090ee56),(4,0x440340140040,0x126b4748e71a00a0723eed500cd37e6060872700127ad011803ce300159718f423005287374801677e74400019579a),(4,0x401301101001,0x2806db14466dcec557a4c55e27be54830dc08e76cc1517f6f0d82b3fb6e9802431799188333a22),(4,0x411311111011,0xdb6d160735f00548ffdd30a8a2e8786de26f1aa11c090c801afc5d69970bea0dc50033e57fda),(4,0x431331131031,0x43744c0044579a64f73e003a479120c099e700069c39d2026e4f70941b5684283e0009279e0400052878a),(4,0x441341141041,0x18245f000407e46c01d63c6900531d8748939b67c8c00dd00f14c00718b9004659e62260fc0eb15f4a),(4,0x403303103003,0xdb7e6054bf6c99804ffe000267e8c3600135bfd68056e1e86e6db6443601440d8911acd1aa),(4,0x413313113013,0x200d1f6ffc2031ee0001253fcb6dfa8b8643729b3df22e726428024fd088610eae9fd56c28a3c001dcec22),(4,0x433333133033,0x589680c28affc046337827a1d0b2b401365bda61110c00db5e64c0a509f76fe407feefde219c7e00266f71014cbb0004fcec7a),(4,0x443343143043,0x304e1dd06c07ce877826d91b60012a5f629862db6000593ff9f6db00a17d850711986a),(4,0x404304104004,0x8c00dc49f72c0e840d8f543666d9b86e77e14a0db148c1054e0f169806fcdb1e3008d46c2a),(4,0x414314114014,0x300df3bd8180e0f3e80131511fdbb26e9e104f008ffb53c22009b08a60fe2b460b6df3e),(4,0x434334134034,0xda1a3a3fbdb060396f615426ef73636016e027fd301659c000aeda19378fa60009c9fe48073c980090177a),(4,0x444344144044,0x46da9b994a2e0012c1c09b023cc67d16d8013b5f448c67d0e004f2bf41303f36009e327c921f0ea50a)]),(2934280,[(4,0x400300100000,0x4c0014627bb2343478c20076db8ff5010a47b44db3184cd302163a1a19101471a),(4,0x410310110010,0xdb02665600034af3a806667026c04ffce9c8042da853c80b1a739b6001c4bf0936ea40cc1ea),(4,0x430330130030,0x190e3d0000edbf14891bd1b3edb0071e4f35231a2d800ee09c6981e71740750c54517269ca1125b9b2),(4,0x440340140040,0x36d0d95b5d86346026ae8b66db348002e4f609833166000882d056c14972ec1dc230e013f6c00004db7faf217374e),(4,0x401301101001,0x18042c3f436db4726072fd1c65040fc17a0d280e3eb00291b9c7a43d00105e47ec9854d1c6d0c013f2a),(4,0x411311111011,0x207033802a0ccc156dea6018125b18a020f6f5ec9b68b65bcb5f226db036002b660001a0f92),(4,0x431331131031,0x36d8ee179bb066d800573f769980460da2412c47edb3a0114b0019ff126d80013aafd6db013f7316),(4,0x441341141041,0x30c5cf022136fe8db00163bf74802eabec49b619786730b4218059be00052f9822634b15c000ca2d3d3602a0b608d8816f001116c32),(4,0x403303103003,0x200918d308db7af20076274286c1304ee9af6254fc062fce9024923b16c2a0e39802),(4,0x413313113013,0x302c27db90b93ccc010c0001f75ec8000469e49b0115b000d43956823887983a6db6e6c63f5ffb66),(4,0x433333133033,0x40c148378a072ed874d41aacfbf78436d188003c29fb54300006a1e69b6000246fd164b47c0108a76a),(4,0x443343143043,0x1b6c03df3c443c1c76b9b000d07dca6c00644fe0db004aefe460b4fc01df67ed9867be7a6c070cf3a),(4,0x404304104004,0x408163b02646c52637eefcc113602260df66c4001d587f0306000e35e4fa6380ab61b64c05c7be06),(4,0x414314114014,0x36db326c0de2b3a53db39cffd90d06f43a49988f57602982d4d800275d18c1039ee1e),(4,0x434334134034,0x207fb20000a99fa619026001313959125d1b7af6db0001ec5f8f19ef600630ed36d87e2d5c6a30661b6099e857aa),(4,0x444344144044,0x1b05d9fbc846c004f2be92003f77b5542c0985c82b18bf346836e510e57609a4ff9aa)]),(3261960,[(4,0x400300100000,0x1079f08206c01f311f8536c46f6639641a6bc26268d82db38037e60cc0dfb00254d18b8308471a),(4,0x410310110010,0x28300f7a7a0906ed8103a5b6321b23d29b6e0844b60005fcf49400012abdc2a1b7046d8000fd7b96),(4,0x430330130030,0x1437e6db3943606c367fe0025f4cc059b60016ffb6e6493a80002a97eec8db157658ec3140008317fa),(4,0x440340140040,0x1b72300000927f1360535de130c0ed1f2420d3d95a3034029df9b8dc10270602d1ec346),(4,0x401301101001,0x6d800e749e09802d057cd3600899e60261019f8c1c9cc32348708087e38001a1793e461a5e3000648e930d8a),(4,0x411311111011,0x36db6cc408ac321ca6d8f6653000238bb128360000837d9640d80034efa36003707c5f0c0f016cf217404b9f673a),(4,0x431331131031,0x6a0d601b31ed927027e2ad60463e33a3b5b6f1201c863da3f200f0b8002c7e27a0600bf3a7aa),(4,0x441341141041,0xae6e615254de736c0176fdc26db70607a93a33475f70005b63789b2d1523a53cd121a857202601101e66),(4,0x403303103003,0x3100ec00fb70000ea3452485bcd602468516f9f3086dd8800a69e000203f12607fb500001da3c930813cd4f219a),(4,0x413313113013,0x360db86e6074163be6acdb810113af629060ccd86c6eee05e074bbe3c00530e91181a0002a4f82),(4,0x433333133033,0x6d843d8fa870c2069c29c81b8400105e9f290db842000c827ef83fdb83661253cde1376),(4,0x443343143043,0x60c2008b31d3630d8debcd1a24d8000869e0a6000122fe29b31e5411c8a643622d6fe41418247209f31fe),(4,0x404304104004,0x180618f00020ff08a0c018a2d0136d83a7117ac685c89b6da11b164c10e154305a45fa0506dca),(4,0x414314114014,0x11b6fda01f806f64a6c0d4b83b082005e4f8d180f121a303647ef8ef6981ad300140e8f96c001257dda),(4,0x434334134034,0x1400ea9f62cec438d11b64f46ce630b303675e44c1039e001330bc840459072a),(4,0x444344144044,0x860e9333608c029d78004e67ee88000b03d480d2dac06cf0279c5e85b000a2cf448d8ad0ca4c35dce)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(3032584,[(4,0x400300100000,0x120d029561ccc46000350f74a022d5789345f20c000a2b61111274286037b23d2cdb002bbbf33635cede),(4,0x410310110010,0x1b01413b956d800f773e2c4cfda000085dfc607ed7800c40df46706d00db50e336dba6203358f30545d806),(4,0x430330130030,0x360083a0be56d8b212bce9681b7f3038809ada3049b36c01277b266c10f4eb85b0d82),(4,0x440340140040,0xe66b8e7f451874a8cc35c8d1b67c721b0660044fe24476340005f87f1a00641d4c434807bef17191f321d2),(4,0x401301101001,0xd86a5ed6c2bb6c5a2eed8629b000617fcb02f42d1e252ecc02205d8a2600fefbb79a0217f1800059fcc9b600027ef96),(4,0x411311111011,0x26c009ddf84949e00c41a397e6097c5bd89a6468bf36274884f4c25b3cd08d09ee660041a2ec2be),(4,0x431331131031,0xc227300555d83304408bd926c0063dec561b6c007b01faa9b40790c7363c37b65c8889e3605cd7800118f02),(4,0x441341141041,0x350e5141b54d805b3e00025278bb61359be44c010d5fc2c8dd4830079cdca240d8b78ec32),(4,0x403303103003,0x5830001027cadb4233a72ba604f2b000428d40861b879b6a602c41d4d360001067ca58dd18a),(4,0x413313113013,0xd800612788ba168c00203f68c4600bf1f761a9800173f92080093ef69187d85b0003b4ba58e48f0000281f4168fe66),(4,0x433333133033,0x4daad82bba71a6c0d2f1b0210dda6c0d63e604b64db7fa1926c63bfe786007fef6d9be),(4,0x443343143043,0x31851e41ca98006125f26482e115a354db7ecc11c5b0ce4036adc0030e9fa262d42e6cd78186d9a12),(4,0x404304104004,0x30c003107b8800064dbeef984e78f6cc50bc08373d7ab183cd1b2430b9980003fa79aa098dd80217568e624aac00843d8f6),(4,0x414314114014,0x69b1705f638003dddc211000752f92c30801dbd0908003d937e540730ae827140044238001999ca6c00108bfba),(4,0x434334134034,0x4f7d1c1b76d30102ff80c0af38009fb95c8704fb493d2db4e3589dca0cb9cd89a2),(4,0x444344144044,0x2815f317a046abe002297303a61f68db68b6c0059ffa91568e8804021c2db786d806e298000812d25e)]),(3326024,[(4,0x500400100000,0x18a97600a30d2b3a3a21b00fc517b901a52c870982027a3186f80c0017cf63cc06306000f0ba811b009fb5fc2),(4,0x510410110010,0x9b636dbe53000d45f9aa00694721ed36d4db03ccf7a326c00fada28e3f80fc95a0a),(4,0x540440140040,0x43600db63503680a4fc0030bfd790316dcf4d80f2c4d011001cacfb0134761c25e6990c1603d36c12),(4,0x550450150050,0x200777e43701b476d8b7f23c1c0150b4323400909da00a1e5d148c218d300022ad8c45065181952e0006a3a12),(4,0x501401101001,0x3600eddefe5b6e5d1181860fb03e4190206c64066cc6f8e812860009c9ff6),(4,0x511411111011,0x1b2fba474290024e350c66c766ee874463e189e100a46c0005fbf0cd8658fb0003ec5c8f94001216fb476dda),(4,0x541441141041,0x2b82d00001c6becb036e5e681869fe8230a61a0000927fd36c04aad05410f0cb7d40111d05eda36d0410326a),(4,0x551451151051,0x1800202ef4585207a35ca1b9661f730000ee7f1eb060005c6f1233a6007f7e648b93d941463d65002),(4,0x504404104004,0xb0681ac7c17e118300739dfc9fcc300527b0ab6db0736c0000ccbf446fdcdb3a162fa68641d8a6),(4,0x514414114014,0x6c0018c3ccdb2075ef61002906c03f5ed9b0e84c00f3f0815e2e6e80071fa29b7ce46dbe36dfa),(4,0x544444144044,0x10d052c02d7ba319b000610f99b0008d3d530db76213767b09724750f36c62d65a6a),(4,0x554454154054,0x200186bf21190026dbe3600380be89b6e4d89111698e50c100b3f4f2023bf3b6),(4,0x505405105005,0x8012bbe0008bfd166484400221d8d301db64806cdb44807e8f6e5c4335a30338d3600f07e00014f7631e),(4,0x515415115015,0x9034741ad60244011d3d409e5060193cafdd39014577a2950c0ae5e002429a1980589740a646f5737a6d2216684e),(4,0x545445145045,0x51be0173fbb502d887daa4da36efcf4294d3c01a0f906ad83da1f2192474994182c806e71df402),(4,0x555455155055,0xd00a54ac001493b0730579f60010acf242003f5b69ca37893006b5780002d6f7103f3279b6c0099bccc7fb8a791f5d1ae)]),(3195464,[(4,0x900400100000,0x1b6095ba9a0b403e86001eee869721f20f0d87948720c98109f236db24d80021197c886d92),(4,0x910410110010,0x3a3e020ff304d9b36d99b306a4285d5a5280b1f9fadb6e1086c190db2),(4,0x940440140040,0x366012193d054db6c0fa031ce30c0747bdf3f2665d009b6d52800295da32),(4,0x880480180080,0x1a0d8983290f768505b1527d1bb3642281118461e6c6cb92c73032),(4,0x901401101001,0x62fbbc20626067ab841a9b6dd103c2bfbdf221800c71e7eade0ab6cf50773905ea0246da2),(4,0x911411111011,0x360169e986dba4c09ee6c3210d191f5805abca80c18d800532eed5b604849682fe821a),(4,0x941441141041,0x8db60400394bd9cc3f10e0017a5d1c11b74e6d8255c97409b6d78d800822ba299b6dca6d886a4f800065dc807e),(4,0x881481181081,0xc4d3fdc2502368fb9b21c26da2802168f4733641e835780005b7e031c81f3978655cd0404d59a32),(4,0x904404104004,0x9053802193a1d6db04d8038f17a247e84309978ce7141514d768e960b153618a),(4,0x914414114014,0xdb35b6c936c00c2388b00004cdfea602d61a801015a260013f7ca0966c04bd9800145ee855b00585f000084bde2),(4,0x944444144044,0x1a058084f4d36c0022b7a3936db22300187de49817ce43c74479f3a0936e5224f22a),(4,0x884484184084,0x40cf4e00bdd69849a6256c394db62b10f8e41bb693011855deda330d1322171bbde),(4,0x707407107007,0x30308d04d1a5fcc19b70829bfb72881000202ef672003d8f4f4c01c9eb0036c002cffaa),(4,0x717417117017,0x421261e6c73609d9a3a6d21c6c003fbea9341f97805b7d153c0ae8000685edcbe15464306),(4,0x747447147047,0x223a4382a482d885d1060a008436dd1000858bfd2703800a57a8308c0aeb1f20a6),(4,0x777477177077,0x1a65b16003c46dca4084cd80a86fb4dbd7880d6660059b7456891f7cb4b6)]),(3293768,[(4,0x900400100000,0x30d3de6890660930269fdb28b48160018e5a33f3082a9affc29b6dca9b6e098002417c2),(4,0x910410110010,0xcadffa598276b8008e2d2d50e63dc00e5cfd1cb60d7ff45459169009b6d1330446d9a),(4,0x940440140040,0x80193068ad31e8dc24d0092d9b4736c000493f88decc0284e8551b000084bdb3900074ffe4c0003abff6),(4,0x880480180080,0x60ab76a0ab67dd29a81a53ae004a9eec6000599a0a6d90570040cc2001289f64e88001727b2),(4,0x901401101001,0xdb360002eaf72ec08feee88660470f00015a37abc8000e9cfc19b6d0a0c066c4df421e0fc00983db069ba),(4,0x911411111011,0x50da9b002a8d8048001667fdd300c33f30013638b7f0009a3a1a46404bd50c000126b919b00109fbb733d860020ce8c6),(4,0x941441141041,0x206de08038e7000a99a6a61881c272804db6001d8dfa640212ac00139fb049b001ddbee1cc2b3c7df115e3a182),(4,0x881481181081,0x235746ccc4bc5e829900980374c3160034c0001a43edcc00cbcf264282cc4f67a84a),(4,0x904404104004,0x1b618e8d3a50b0304401e283791a748c090db980055ddfb30248fb62cdb683c579800072cf56),(4,0x914414114014,0x1849c72024fd303fda343602af1a121b9ba0000260fc4c240c8000103f834dab29d84026d9a),(4,0x944444144044,0x3029aba2980a97a83a625f9cdb76d0000ef5fabe9b258da2f801af8fe2c906000394df076c00320f82),(4,0x884484184084,0x360c3bd0118f6223ddd6d15b0ad636013601f98ff15b74fc8da0252ad3422805b5f3b026),(4,0x707407107007,0x1b6ccc4d4c720acc5615a374b106c9800284d25300fd6d00b6d96004d80a01f2086dd2),(4,0x717417117017,0x180a3760cd03741468ac3e8601337422d2fa18003b9f24982db66a40104ac2ce3ed92),(4,0x747447147047,0xd81c13ed12c0c1918407f6f8560d1e39400389e60810c004567bb1525e012e23e26dca),(4,0x777477177077,0x2370b646ecb280990051c694d80860d1116cec01a7f4228362009531f668237740a)]),(2917960,[(4,0x900300100000,0x203236ebdab6de35033a9720d89b4e1995a0b99010304d90268e17b0d1db6b5586d87ae),(4,0x910310110010,0x10076dedb90006003e52301ad44be0300043fa5f09b0145b7a598c35f43266c4f2b42308ab2192),(4,0x930330130030,0x1b66b028bd6062b073ae6c1fb68f9214e8c0fe1d6806d1993a51cf5a4c0002767829889a2e0008cbf42),(4,0x880380180080,0x1b0039afbf350d99004e6f6108db6ac9b630c1151f729b6cc7a7d806adf416),(4,0x901301101001,0x1378b01ce1b0ae236d89877ded72301d22f00007b5b188fb390c0014e1fd1c400021478b3601c97c0036867f56400dedaf4a),(4,0x911311111011,0x8c9a118321f26db600160ff66d83500986c003e4d435b062d38be6a5fbb082044285b7c2),(4,0x931331131031,0x4360ed2fd83108005e8ef6483bb7002f9e836cdbbc6bd1299fd90c58b693c00598dfea6c900ccd2df452db6d82),(4,0x881381181081,0xdb0004c2bcdc2d9f6004b180010269ea0004d9afd6ca56ec00271f46a59f5cdb5646fd36009030003f1a79b61f9499a2a),(4,0x903303103003,0xc102aa01756bd8a6c029c5ffcb67f841728359b6349a169cc43769011f1e8939893efca752),(4,0x913313113013,0x4014568eb600f8b1d6064449a836d0db6db178881eefcc000d426c20843610334981b6d82),(4,0x933333133033,0x180095ae6c8d8599c0e8cf3641f4b0805460421c5fa461bb080119763914004ebd72965b9d2),(4,0x883383183083,0x143603173993300ee2e8d3040a321fa60cd8c00a13ac00c9fb3002ee6c2a900f0e9d460dc49cd5e),(4,0x707307107007,0x16eafcd8000e25f74460285180024b5d6fc8c03249d04cd387d04c773f906c609abc0120f5e0cd800fb5fb9b06c22b416),(4,0x717317117017,0x25051b1f2809895df4768cebc001e0ff8c5b37e66ca0c0451fbf2649b002d3d25699a),(4,0x737337137037,0x50d80c803c201305136103247b35a2336ea167cbc0b68050909d02f9914474606db86),(4,0x777377177077,0x187400dd1cc0002a072ac0c23da39b6e91195b000e275056a2402d289941a6c01b23a12232ed00000edbde288296e001af3d39e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(2889288,[(4,0x900300100000,0x26c0064aff6dc0a2ec7b026a1b00097bdde80b2bc008657d3513012f2186d800070afc1b6ca4a9dd06e6d92),(4,0x910310110010,0x136a23173100dd20c76d9d297cc136d11587e5010800efd7b04c1ed79000003821fec4000a99f4e),(4,0x930330130030,0x2ceb8087a8efc16ca2f23000bd774805f30d0d321d36dc80da616002fe51b06d3545e70839437e9b600c9e3c43f5a30001fafe6),(4,0x880380180080,0x8d8000886fda5826c36f5cc0881dd0cc026a3bf1a6f446ed306c5e002753e0a0596fd8a),(4,0x901301101001,0x3095cd1924010a3417275af0025b1b0e6db64c4e1c03977e7587d47b0005e5c0000c7bd9e63966e61a7b61a2),(4,0x911311111011,0x28600384d1510dd26044518005fb7b0a1800409e0001bc5f0c55dcecd80560f1342e25e43d10c001a0cfd6),(4,0x931331131031,0x6280597d3010674026d80004e2fd5301334c000fd1a83b98131f00004e1ff341b6e936a61816b00065ae26),(4,0x881381181081,0x1b1420ecd10460146e6a148480d4e1ffeb051003cef70cc9ba1d0de5c000ef3e53231b65ad05f2036),(4,0x903303103003,0x2009fdec488a90676181b2d837c0017c1c87ae6c04306000d0790e1187c047a536d39b0008a1fc2),(4,0x913313113013,0x3ed780408fa34db77086000cfa4fcb98ef21b60c172e60000b65e6b626a1ad201484649b06406da0a),(4,0x933333133033,0x10019c7d9e9b4c06e6d8e4400346dec98300432f3a299b601f6536f95b6d183b6f005e8ec0000ccbe9297d00232b7b56),(4,0x883383183083,0xdb6e88d80317e409360752be84040002346f44db002135e066068a060018db4569b067156942326),(4,0x707307107007,0x4e1a381d7d80de7c87215179abb283976d823687c83985261c0011c3081d304e37a518660f001a05a22),(4,0x717317117017,0x36403cfcdab615a0e8cd9b00a1d478a5bc9a3d4db661b4e929b6000ae6f71933c81a),(4,0x737337137037,0xf00600f0ba8708002557db1a000511cd1f0404cc00ffd84066d05f0981a83b90275d1ca6d9a),(4,0x777377177077,0x36e885f85741210d8a8000cb9e0c307c6db74f30d03a3176e80a691c862)]),(2987592,[(4,0x900300100000,0xa1b766d9b3603299800222bb4c0423bc00187ec1a60f29a879018b9edb84db4118a),(4,0x910310110010,0x10080b6b051b001fdfb2621fce2350172e33c8769b27623435b6f14c0608d9ab8c6000a63a0a),(4,0x930330130030,0xdb2a0f91b1d70f6e998109fb427fe825097b180063060000362c8a6c06ae780001d0fddf1400091e6000088bd88c00187fbd6),(4,0x880380180080,0x1b6cc40902e007e9e8846e6f6d82db011ffcd252029cb6a02d8f1d5cdf2450c9b600172fa2),(4,0x901301101001,0x118a56dea02196e0224d1a2400788580001da3d5a8603ceac207736db6c0460008bbdab0dffb0d81a18fec1a),(4,0x911311111011,0xc07adf60ce9b90000d07f1202490befc967e4344a5dfe031ad0bdc60c000113f8b48063ef002fc3a16d800a9bf96),(4,0x931331131031,0x1436246c157cd9e8126dbd1836dabe9b158a3b4726deb103fe013e1fa10603a58e307a),(4,0x881381181081,0xd801976fc310dd1ba79924c922a0c86f460d83e207e6c41eefb03b93ff44a),(4,0x903303103003,0x4e7e01d87683d20c00608f266db7a6d005c347f4126db3e4360007bff05300a85e736dea),(4,0x913313113013,0x6db6eaee74368a007dc7f333c18072be649b000d597936d40c7bc17e4698477178000ca8e84200901eefc6),(4,0x933333133033,0x6c008b97920853b400985145c000fb75066b6d802dfb3c536d89616f743766db0003617e26d831ec0bccf41b6db2),(4,0x883383183083,0x10096bd0038d66001a468f2720187fb124660119d6d1ba13c39404a81083a1b6acdb16),(4,0x707307107007,0xc08ebc9024c01737a113018f6d24db66eb21ba159b600135bfd49990e2ea1ac82930f6006dbd6),(4,0x717317117017,0x3013b3c01cd97dea21b54c5d87476c02b33a139300df3da83183bb60051bcc02982d9da0c23242),(4,0x737337137037,0x6d88f6ba426004d3e000971c4ec0196fbb4d80a92d05816f57b3730d63f6046c022ff432),(4,0x777377177077,0x10cb392761c4d926279343440acf640001e9fd4e0010d5fa2640e5a4d088046219e09b002e66b00b3032b58d8a6)]),(2930248,[(4,0x900300100000,0x141b6dd9b6c926ddadb0015b3c9262ac017ce431203c9cd4299b21a35ba09d887d6d02a),(4,0x910310110010,0x1405b37e415b0203e804c8cd6f056e2fa359026c67a00c1c9fb249b00009d7f09b00069f7b06),(4,0x930330130030,0x5d4fedb9b04a4d19261b6c8db689906905f80000917dc341e7ac4066b1e88686da2),(4,0x880380180080,0x136421b33a25e6498559bc83d4044fb90f532002e0d80028be77b0bab70012ef90a4c1ff0e9e10db2),(4,0x901301101001,0x6c05a2a7a40c65004fd646a1acd804cdf3f9edb000301f8a6d8309115a2a6cdfcc1eb721860001937f126db7ae),(4,0x911311111011,0x325a3fbc640c000cf3fd235026da862ac18000b02bc090b042b9ddcc9f226be6dfa46d1e),(4,0x931331131031,0x61b000717ff3019a13455b602b647000027fd08c20064080e9750d8f411b4220164fb688400fc084ff99b0005d12f86),(4,0x881381181081,0x26f5a8395342068e90a41b0006dcffa8c010d3db340fc3d8002aa7aba014f4e8074db642360e),(4,0x903303103003,0x302383ef0c076db80043fb00a86d00d5be60000813a8d41a706d302b60047bf8b323a5837af0025af6a),(4,0x913313113013,0x2005c9ed59c7d740b4d9a945e0000639f736c0ee0a7adc6184c97fd06dba0fc344186436),(4,0x933333133033,0x2a117cee8426f536d803166fe010000101fb60d00653ed9900698387e260251b60002d8790836dbd6),(4,0x883383183083,0xdecbe9b5740236e930225b000b93a4181fdfbf5000d0bd960762ef202480f31f376f6c01cb3446),(4,0x707307107007,0x861a17742964e901f555d0493013e4cbdb3f51b9c00f86c100936d930b0df00216df926002cff609b00069379a),(4,0x717317117017,0x330c85fb90df26db70c8c0020ffe49b2a3c616c11b6cd48052a5a87a60e818a),(4,0x737337137037,0x1ba03c555d409a1b0662188815012f708a00080fed96dbd5401a89800503d0029d6c2a),(4,0x777377177077,0x280937380052fa0a50ae6298ad1f0c1804a9d83a6c111e0f468ecfc06d069e90bbc8192b9c04dee5022)]),(2901576,[(4,0x400300100000,0x143203fd43e405403967b6e909c6600aede6079b0b8416889b7e9b608656001b0f62911800245f4502ed3edda),(4,0x410310110010,0x181f20d8217bbc03310e8ccd802d257e29ba236c8618b32d36011926580e6dea),(4,0x430330130030,0x80133fb250d80153f7d3cd98426434c4b7e60c099bd0024bb7d11805ac30015574b11f2),(4,0x440340140040,0x8fc3cd18010fe8091b6018dd5fb3b6d8a449d0c00354ff9a86ae314bd06a480a),(4,0x401301101001,0x6cdc00b33e806c186d1a126d92c0665dc04cc17b3800fdba0db482261b6d89a856),(4,0x411311111011,0x863ba7b61832c9803226a16a209339a3d0002eafa4db783848e415203accd9ed5cdb36),(4,0x431331131031,0x180922fd086c07c53a1d301445edc85da308bcedb0ea6119eef744d9aa180e59790953a096),(4,0x441341141041,0x3100b004cdb026c005a4f93a0905d82380bde37dc2616b2c00947d256db7ea070cbc00130b4e6222),(4,0x403303103003,0x28300df7c0018dfc046dcbd4507b11e8d16193ec96000599b069b63004bda82b9870fbcc0b2287a),(4,0x413313113013,0xc7f9bc00103fb983513a25409e5b45201d39a0a9b320c5cec4a1a031141b2),(4,0x433333133033,0x2ec7a1c09039bd4c04bd940a4de336dbb0800094de0c402bbf66200aff740a),(4,0x443343143043,0x36df99133c01f99b408cc0d01ec4800146f83843034a3a74a61b07210b47e1ea7400679df9a),(4,0x404304104004,0x8230ba3551b1036add0136c5cc5beb90dba9b00016678ac10ff902b33a038400a58d2016),(4,0x414314114014,0x1b646da3309a9e000ed1e0b600ee7740d6982806785ab7e61848d4042a2f4000892fa2),(4,0x434334134034,0x20331e886d819649a5326c5427ca18b6155ea0685cbe200260603ec045000696bfba),(4,0x444344144044,0x452c02d6c00110ea046800439e100a6c1572d721490cc344db1a649d1ca46ddcc0ffda2b60b9af0005d5a62)]),(2999880,[(4,0x400300100000,0x800997f791b682aa1980047bba1e6dbd37865221a7350c0603c00253e881ce86010a7a094836e6f6c5a3d07a2a),(4,0x410310110010,0x4dc1960f4d80145e78b0007657eba20d49fd86428001276a0693686c08215a1a),(4,0x430330130030,0x1b604f857c3014d9eb234d31c5005e06698d1b00432b9a3a989da3471851fa01a24f580106f3d239cc023ef9408e),(4,0x440340140040,0x1860019865e4f600a5fd827208a772106c188f3eb072600c91800253690db12ed43ac1a94360b00bdda02),(4,0x401301101001,0x381309f7a18994313004d0f419b0085bdca6c785c39db202d5c7000b215d4f9b6c000617e210dc2),(4,0x411311111011,0xc8050c136e054236d6004c3002222f24c60dd2d86160fb0c9f36db0323e6),(4,0x431331131031,0x200281c86aa0f18d8010434a4c893e00c6fd82368a543ba02600e6f0005cfb126122c35074f8c0011a7f4d200008d5fe6),(4,0x441341141041,0x1835de868a00572f6c9b0f5fc3da9b00156bc14db35b622a7b9d84bea1b930896d1a2),(4,0x403303103003,0x50c43a582146c6be6c18e5d0ed6db74a64b2a036cda00a6ae8f08c3a22),(4,0x413313113013,0xa1df08009b5601d17367301293d8536dbc7236db1234268e7e1810981727b036dba),(4,0x433333133033,0x21430d0f92a7a4a1836df2d800683ec54db00234d30d87e2def6a9c02cccbb04202ec02627e85a),(4,0x443343143043,0x1b1fff7a027b17a8424501811d7b02c0851ed92406641a1918044fc00169f40a10d801e7ee086023ff68e),(4,0x404304104004,0x4db172002c0f0004307ba143f46d8db84db6cc21fe0002aef64d1c1b6c1bb700ef3000409a32),(4,0x414314114014,0x36df1b70993d3982ec57790944d8fc4c9760c4004cfa32201d801f86b0308d8a),(4,0x434334134034,0x6c805fde4d1163853a32530145e8e63cd8c00dd76a0e99a17120ffa7080540160bd098710e64c1002),(4,0x444344144044,0x430008e9f2b6c19b6060ae174b42188c181c94d68c984d07954364b435a7a2be)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(2695304,[(4,0x900200100000,0x136e1300e3ebb136d92d805675c20966e0362d9b6159800b486fe2306c06542ffcdb6241589a12),(4,0x910210110010,0x204aac00d8bb0126de26c00b12f26400b04f635186c56234ecf6cd36dbf36db36),(4,0x920220120020,0x601cc37476800131af342b0700a85d813503096563f7b3601596c2a515c68ab5f20ee8c3c68e4d8000b41fe2),(4,0x880280180080,0x800403f588c0adc4d3d4db336df269151ab8000bab631d0996b57f9d307acc012060004098412791cdfb5036),(4,0x901201101001,0xd8808f7391a58c018b0f60e40146807f6a0d340039eff749b050d4b000eaef600059590005fc29f8cc80025e93c4430c92a60008943446),(4,0x911211111011,0x61c2f9c28154bb002b58c2024da0ecb47b681098021a6681e9b28195bb19bcea16d0173f3b1c9b86942f969e9b0062b67412),(4,0x921221121021,0xdb60001fb7c3360410e76a6cbc6564350b4fc01a43850861a61daf76601337216936db523001092be8e),(4,0x881281181081,0x36c5a90bfa216175839d28c860053ae3302a3fa5365932e8e8e284099524d2015b40be5587616e98d0d41a2),(4,0x902202102002,0x6c022ee8a6c8df5a324c02edf66433ac0084f9aa6c059af07fe5836c12d22cfe58572e000088afa50002c6f92),(4,0x912212112012,0x632b380122e60a20001c4be4918004813f8d854bcf3e4d68ef802c3ef38c1802497b44d803385e78ad007972f0a),(4,0x922222122022,0xc1073f6050d826d828cf5c03b9330260655b0006d1d81450600012a78346db0037973a),(4,0x882282182082,0x249c10968dcc1785c86e9305e9b95b6de26d8074dd0c836abdbd4c3006b89ea61305c006a1a2a),(4,0x707207107007,0x6167f5010d01f40688e8d2b361a985643c36c1d15957c2380000b03ed6db86),(4,0x717217117017,0xd80c93dda8c009238000ba36194c3c9ae2e886d82401f4a4000635fdb4f123375ab4790224e8598356),(4,0x727227127027,0x440a1007f20c36e01f9fce80f8206db5056fbb624c3dc7982a1b000606fdc4000b7fdab8806018ec34c0452e56),(4,0x777277177077,0x3602118694b60288f00023ebcd9b0e67b001c31e8e52374f119ab74ca078ec4623ed42106f8fae1f7bd6c018582f16)]),(2793608,[(4,0x500200100000,0x11b13100f801eeea00001640fff901be8f034db6aca18004d97fe36c5545ee6c1360126b1f63005f0c0055ed0de),(4,0x510210110010,0xdbb0802997688fa10e901f2643648121f8010bb5085803667f4338c73cdcd8019076a),(4,0x520220120020,0x183b4729b6006d67b461fa75012830416befd880045f6fe8d364773a3051698ff66024a7d82),(4,0x550250150050,0x94da30003f35fc7003e7f7c8893c5bd7736c00be7a096098fd81001ed6a08ac2803d1703886010000012c7b3e),(4,0x501201101001,0x100ff314146e7000920ec7cdb0010f3e82315016bb0f44280346af3005b980073759a132000b93f448010b160027f6c2a),(4,0x511211111011,0x1b15bab80047eeb01ad80270cc39e90202c1a31b54cd80a37e9e6d80351ee804db6000338fc4d800abafc2),(4,0x521221121021,0x3600038efa181708fa0219e7b6dd46de250c175f5d408db002fd3d8a6d8007475fd30d790daa),(4,0x551251151051,0x1b7a9b648c1300bb616910e61698496bc002e4f809b0921ab6c5be712c45e3362d383e66),(4,0x502202102002,0x10e5ef4f00526374d36db3480c457b4149bc68c37904d1111b16b0006316bd5204c36c346c335bb0d8a),(4,0x512212112012,0x469a9b001904fd58b88f451004ccfdf6480eb86000ec362c2180899cf6c840002acfdd4002eaf16),(4,0x522222122022,0xc0007e1ecccc360fd0374f42360079da020400000fd7c8c04cb300027bf62404c7e6c50d9a),(4,0x552252152052,0x4013ccaaff76c5e1db00052eb4c4c0a72b61d36102bdb17cc09cd7b936ddba6c16da2),(4,0x505205105005,0x10db479b06b5176250b5bd8054bb3eecdbc536173d9c000bc3c2b03a70d21cdb60f07a0a),(4,0x515215115015,0x803599d186c001883c1918001169eab00323f70a860778ec7b98593e00a19e3791e04d2ef8560629d979a),(4,0x525225125025,0x1b000b49f808000aeff5483626dc26d808cf3423244ce8cd101f016576181403e76),(4,0x555255155055,0xd808285800036fe91b16800149fe2f88d58b2740001a07db3623646db6ad36da1b6152663a0a)]),(3195016,[(4,0x400200100000,0x8000fd7b6a6c4a123eb7a04cde70822cb30004c1f4316e3d1c32314d9024e3d4312d3d1b16),(4,0x410210110010,0x2000ef30000c93d0db6f110d102046d08d800560f24d8048afba3618752d052f896c6a80b94f00161ba812),(4,0x420220120020,0x402befda180e1e5ce9b4036337c0c10334c00e97db6236c00dd69ea9372368e),(4,0x440240140040,0x89ba1800f00e881001d0ebdd101c3da305800fcf99bf2f4d8df27e0004db69a4d5360001067e0d99700cc039e2),(4,0x401201101001,0x1b00374e000245fa0a584df9800671e973835963cc182b44e000c3bf369b4915a3220069deed300c83d9299a),(4,0x411211111011,0x10064af62b60473e680886db9476dc864cd8af65b84046099b9064a86dc4010773da2),(4,0x421221121021,0x4c322e308012633416183c26ae6c02cb72240c7454104807901cfd16661b2),(4,0x441241141041,0x800b504f62e800099fd9986023a38536dcb217cb7800c6da0ad8023f0fb668004eab98148002ca7d2),(4,0x402202102002,0x6d8003047d24032dfc7f09ba094c03497c20466c0d8c7800107bee4600243fcd36c69e630f64e8c58cb17a6be),(4,0x412212112012,0x11ec600eedc4b84e01bfa98f47e6c7823d1b150c3ad7fd826c0e7ee8c60edb004a3ce950c02e0ec00048ee425cf179ba),(4,0x422222122022,0x803534d0cd80b92e7fe843526e007b5a2a601b0b08293237aac6b06cd00db0017aefaa),(4,0x442242142042,0xb078a18f643a36c000bb9e2fba01231b0a6c01021ed51aabcc0209c3f010099c3000673f3979b0681e25b31cdd7432),(4,0x404204104004,0x30c02f3d8716003a97df246762438002fdbd8237af040902306ab3f66993b8700104f60c20001457a2),(4,0x414214114014,0x1b02c0f9106babd06698646c6c77997a1123c49b49d84b2015da8e8488055456c6b207bf3c014b0f52),(4,0x424224124024,0x60e417d06240ade56612c61ac14c504f6002282d0536db64a0ba95c878c9b111c2),(4,0x444244144044,0x1900e004b1a19b5bd6ce808a13a10240300cdf1d8860c01b785ff902e9fe96c80111a7ec8d51996c0a)]),(3293320,[(4,0x400200100000,0x217ad3ce8d802c7300016ae84e6db6e962a7ec006cda314430077c760960024d1fc5a683b1fbba5a860074fa822),(4,0x410210110010,0x9b0003ce3f1b6be1bc5d1136210704d1d220001a40f979499a37460f95b14c8315be430505579a396),(4,0x420220120020,0x513643b58892f421000581f12d898eb680c436c4db60085f678a236c810300b1a6c52),(4,0x440240140040,0x1800037c1fd3d89fc67d80a6d8000bfbe4601a9fd9b8a5f081b336c000540fa660ca794d826aeba1a),(4,0x401201101001,0x800e8bdd36d3538a008b9d411f2000827800043feac014be60f1e6c01023bf4c1c97906ad0076f70001de70320001f27ba6),(4,0x411211111011,0x8dd8c8360011e99f48d253a092801c8ea35014db6c90a17f00c3a0fa25c57d8110db12fad274c6),(4,0x421221121021,0x9c11b0daba73a9accb21da0a4e2df33442fd1b9b6c0004cdfc4db20a36d86891e2),(4,0x441241141041,0x241a414c112fef6cc506001107f16d25ce7432604ffcc428031533400012dfe421a30a0accf52),(4,0x402202102002,0x286000203f37436c93a8a3a026dbb337266102268191b6cd3600ef21fd9403c4fe0002b9fda),(4,0x412212112012,0x506dd990ad41b15b503142b14c01a0a1d5da20e0db94d8b713ec0054df7d96c0037cafabe),(4,0x422222122022,0x33df3ebdbad80de2f30d48db0001a11ec6a08292bf413b6db5680690c0046ecc1d100ee97001079f0ac13d5a1a),(4,0x442242142042,0x3072ec069ec0025ecc1cbf3077a780024d75186c000463e282065416db1e6fbf00dbdcf14c000d5bcc8c1072),(4,0x404204104004,0x12037052f4adb7e9806a9fb5712c1cdc2710ba5af21846db64d031b78001c09fe1ae7b00954ab9036),(4,0x414214114014,0x1b6dbc0bab9b176163fb00d025fc0c8aa1c010799c823260013b6ff445045b4168c8436c0d80c2321ea),(4,0x424224124024,0x47ae6de930d31bb4261d2e01fad1a9825d6f748c3536000f05f4430601b29c000bdfe2680cce9a12),(4,0x444244144044,0x305ece688918014277fc44004cdf6841769740000acbddcc016a6bf2602cdbdb30206c510021c4f7d2)]),(2691720,[(4,0x900200100000,0x236c95b76b68ab05bfb168a0001d2fbc4d98a4537b93600042dee9a5cdd80cc58661886b3e8dbb1a48e36),(4,0x910210110010,0x6d81e496a04d1b709804c6b340610000833e890ff32d10679aa814a5f4322167b12e373e050db2),(4,0x920220120020,0x13004f5fdc1fdc87c92897002b3e8d4c6c35edb7451bf3003a0c7a1a07df818000b0ae76507838ec7000180f60168cb4a6d473a),(4,0x880280180080,0x36013acfd05983602d50019b0009f23f4760c62a68c5302af7005cbb0c000b5af771289c02a0b8c800046af93e),(4,0x901201101001,0x30dfd90001c8ef2360064cf4311837e10c79180d206004d16929b36f9fcc14c30f4f8804a6dd239c7b72e),(4,0x911211111011,0x21b7460ca10f6c9b60b5edec5200000b33dd980ad2e0003abd1a1b6c10800dfd66fa36dfa),(4,0x921221121021,0x1b66f754a7a1628cd721e2304831304a9edbb36db72b6003455f29b003ceef1a7b49010913471a),(4,0x881281181081,0x80f5e64366dbe48da0d04372045026c7790022029bfc660d43f6c98c333606237a7aa),(4,0x902202102002,0x6db0008db5fe69060f20008dbed8d2a6c0098b4fb3b0ab58044de0001a64f06db354ff6c39b43afb7486),(4,0x912212112012,0x1713016479b850300a52168498f17f50f10137e6849b0010ebf330c61779c000e61ba019003e81a0820609cebfd07a),(4,0x922222122022,0x1801677e96d012070f6a46000d9bc94600431cf7488c09a0d5c871a1dc3876b303b45edda30707f39b36),(4,0x882282182082,0xc36c5096000c23de1a10219c7b044d9389cf88d050bacba53cc021fb80014b7c060821801116c3a),(4,0x707207107007,0x60e120dfa706f4368f9e650247cfb0c006dbf07d81d3ea009a805e3830000bcf6825cc9d2e3d896),(4,0x717217117017,0x655cd8a2103ad00b3f4003aaf669b004bb3c0db084bab464a6dc9c14bc37446605faf68b03eca5c872),(4,0x727227127027,0x1b6009e0bfac10000515f29804b3b9081d09d1c2a08c58a0004bfd7aa2370801ab1d802),(4,0x777277177077,0x9b6f5235736055661ec5f6296980131e9c99171e98d0c0b6d31fc901f2818a4204ea5ba72)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List ExplicitEntry := [(2790024,[(4,0x500200100000,0x6db131406e7c8c36c9b6d8246c28aa03739361991a975b244c7fdc0007f4e650c020b9c82a),(4,0x510210110010,0x18b72dc87c90dca61ab7c5b0c960187f80022ffd26d898c215e824c20c9c00308e8a79830fdfa2a),(4,0x520220120020,0x18735ca064a1b01eb7a39107f80495f6966d80723600046dc20546191b005eefa016626111ee560260fa822),(4,0x550250150050,0x1b607c1874336dbd520f500c001c4f11b045372d2026236e6d07a8c1a828975e711942b580212c7466e),(4,0x501201101001,0x4d8001d41e246c0a21bf6099b0017f6f236c5867bcc9c19739085b031b60bc59b02c5b3addb00927dda),(4,0x511211111011,0x11b65973a39d2db02278afe8403a6e00308d390f6ed1bb6d8002b67b3c9806aaf298401aa918001cb3406),(4,0x521221121021,0x146fc0265b400001fdf91b001541fb7bfd300023a7b8e9f027fe769b68db6cd040000d0bfcc1867800a373056),(4,0x551251151051,0x1900008abd89837b8e000f6eeb4d8bc3ce86a21b6c194476506340055d800101fb609e24c90e4f008c7081c2),(4,0x502202102002,0x6c666d774003041c9cbcbfd9811b60164d3bdd36c4d0507628435787b99a9b099c21f896dc2),(4,0x512212112012,0x28443ff23719b003278f54d145bb7e41c0430001127d33622fe5800214760c580e545cdbb471fa355b00101f8a),(4,0x522222122022,0x40019c7c8c300027d1faa86c01b71e12dc7c0013b3cde68002dff7e9b0ff1dc00089fd0a93c8f002c0c0002a8d05280048a27e2),(4,0x552252152052,0x5b8f8009bbf913629842efbe36695af9a26c16427d8198c4d4356db00142fa2),(4,0x505205105005,0x100599edbf08000ddcbe8e3002759d1065b9a003701bf69b00729baf350005bfe6f840002d3f110d945045800043fa22),(4,0x515215115015,0x10001d69e84c3adc6fa41cd36c4d81dfd30001c7742442015efbe9069b6c1227bd3de237670642c85a82a),(4,0x525225125025,0xd8072fbdb1b001968f466c164db0002e372042002ed53e69023ba00005af7b1b00492f72f0402a443614db36),(4,0x555255155055,0x1801997ee443001e17cd1d2f36e1302c0eb4e1b36efa0e698000f847dbca18003001e86d9936ebcae)]),(3162760,[(4,0x400200100000,0x110536c918014b3a9ec408074046c1a63ac1e001cafa8581e3d36db0002a3fc4da76),(4,0x410210110010,0xa2f818d9fb22013f7b94d968d847d08b2841692960000f3fc8c361041efd21e306de99045121a812),(4,0x420220120020,0x506c10030407b8728003cb9f2691dfe7ccc300d44bc881bc600b5b0805f9a700800c5f416),(4,0x440240140040,0x201befc000c1b0829441e002a01e0900179e4304c001693eaf987ec011fe0003f1ce446794b7c000a01e9af937cb0ba5ec0a),(4,0x401201101001,0x36c750983d12483061a934709974e6c004cdfd6807a94d39310c4db94d809ffdc9b02822c000c77a72),(4,0x411211111011,0xb00009a4f444301f782f6cc8a14618102e76503221a986cf2a19ba1c21ba58084d73a),(4,0x421221121021,0x2010a7ff1362a4e969e9b115a6e15180089fcdd023fc9015602f27d0e1124ee0d4c5a67eda2),(4,0x441241141041,0x1e7710bfb950e464321a368300c8f0808d8af2ff683930f779b620194e98e21027ec0734d36c2c2dc00681f5016),(4,0x402202102002,0xfd38185f9f1863ffda2236c480f0be0000f3fe52301a884bc520d93045dc80a8587e3694e),(4,0x412212112012,0x305c03d9adb60093d4f14dbd329e7300313c7526e867c3e575a31b6a0a10dd1f6831f1001e6eca00308afeb6),(4,0x422222122022,0x603a7dca016db04c0c93fb0336fd36c6e9f3609940c05831fda221b6821d0103adce56),(4,0x442242142042,0xd800085df531142c00ed5aa05bf180bb38c00209f2026c1dfa58c02f16dbec15839fd2130001337839b60003ddf6306fd18a),(4,0x404204104004,0x26e0c1855b1ec608683874000360cfa086dbf794573004e3c2005b03c41eb669550d09e8182cc0171b000163f6a),(4,0x414214114014,0x11f3081b6e413327fbe66280120dd330457fccd6db2420cd000c841f92d81149300011eb4e6),(4,0x424224124024,0xdb7ecc2fe06c50c0003b6d824103010001ec5460365367cd3608081277400004cff8c173e8e0d800133792),(4,0x444244144044,0x4dc2b93d004087a0a46c008a0be88cf700596e834d8031af00027f3b5460996d1cb3a3e045dd0c1361e879cd806)]),(2704008,[(4,0x400200100000,0x50655e32fc03f3b90e1f360222e8e360231b60115dbdb76395f39683a6fb331a1161032),(4,0x410210110010,0xc1d10047a934000bb53c58ca3780074bea9439087490006e4782a0c0022c1fb2),(4,0x420220120020,0x2360005b0f92a08533039d36c233ffc46db12f3f936291180d0fa10043627a026db0213f6fd110d92),(4,0x440240140040,0x1eca47e872cdff90001233f75b0301023d9e42801414e000b0391cc4343002c56c6b0bbae008b4c86c9814a73a364344a259e81a),(4,0x401201101001,0xdb026756d5362536c0001997a29b6c01a1afd263a158036e79025001eadf88866b4a3a51857f300170fa822),(4,0x411211111011,0x1360348bc09a68f3689365902bbb1090a3400b3f3be48803835eccdb0161ef413086c4db36),(4,0x421221121021,0x36db42067972046d8002481fb4919bd8007a7fd561bb370018063434a00261ddf75c010b9f68c6043be514ca0036c004c6cfaa),(4,0x441241141041,0x14156d88c083a7a101f29843f9a0a4ef8c005bfa1b80bbbe8a4d8075d1ef9db6db76),(4,0x402202102002,0xdb01071ffe74d801e0afbac015c07d24609c83c36c13d2bc000685e96f31a18e00567e420db0018c1e8e),(4,0x412212112012,0x118b37574c0c1bf5b6c00074beca6dbb6da017765be9046db6000565e8f9b2342006b7bdfa),(4,0x422222122022,0x8831d4ce805316d4d7d02a201cedaafc2d53601941b1d4b2d8000578e13601ebe37d9f9b3404d816837bc6),(4,0x442242142042,0xd831ff9a0501033620cfb6003166fc2dd021c5ff464c10d11ce10db0f9685b4b7e4c00d53c000281f064b1a00375a7b2),(4,0x404204104004,0x186de0a060e35e5ec034d81b7cda19b15f9680002a93ed11b0000c33fe5b0004a7be592b9d801bb6),(4,0x414214114014,0x1d03604da8e0510d6d3300033db61930103e001fee6660b3321b24649360372c53cd1ecef32582047f6398a),(4,0x424224124024,0xe0d80007fbd55575e0023bea00e583000d55e45c06d83366717e8336d80150aafd514084aad00196f62),(4,0x444244144044,0x4c13b557586008912fb94d80006d3e02581e039e0cf246f1730000ce5e26d8000db3f59b137a8c000e70e60b01fc67400005b3fdbe)]),(2802312,[]),(2786440,[(4,0x500200100000,0x264da97b161df3800e2027ba1e018047d6000207d8059000228bd5cdb9303cc780028f7b27276602a17b26),(4,0x510210110010,0x264f88346d0d061876cc87dcf4c00ac1ed9a6cd701406c860c55f601b03e81c91938d1e766059f5b40c130c921f9046),(4,0x520220120020,0x581e07a9b7a900894dee59c3b4dde4236002e8f56da149323a1adb6db66607b93000413d439408945aa00a),(4,0x550250150050,0x503010103f90bfba0000917e10c00cd9f41b0044a1e48e4a731584bd90000b93f4c6e460156b99a464e),(4,0x501201101001,0x36db1180006bcf62fca018b6f76d8a39fa1a6009c3dc260001bc7fb9b6060107500326ff7436),(4,0x511211111011,0x300a503a0cd8004c1e4991b99a65e011e0f906b9bef2001093bf6660aa4d1b64d802eb7a11b202),(4,0x521221121021,0x6d92ed3c004428d80200160fec94c5dc598000b3f2814db6c120ce8c001bf9f86c0dfbc004b32f449b0624aff3095df406),(4,0x551251151051,0xd9adf53f4811d242da836d5cda7fa258a8026d933060e3000de7c87a6db2),(4,0x502202102002,0x46c0800f3f2626ddf0002485f6f27270113ec5981faf80058b5eed300ea9d8530d8cda8326d80234d24d81ef1f8003d8395e),(4,0x512212112012,0xce5a3d0f5283d520d001c201a31b6e54c00411f62000109af57231d8b53e84c194c1160009066c0a),(4,0x522222122022,0x1b6c03fda001b27fd66db12689a8000ba7789b0f1e6f2027309c7ed06031e507dda),(4,0x552252152052,0x330d426cf9b7491b29580078bb14a37b02eefef41a980047fe264e454fe646c002a0bd9be),(4,0x505205105005,0x600829a820b08e010b1cec9b31002cb7b769b4898ae64d80b63ee900a4c001e90fe53402452da42),(4,0x515215115015,0x47080176ea026db0005c9f6ccc0f319c66d8880c744036442e60008028f3118cc905bd0ee6db033be7d0219816),(4,0x525225125025,0x198c34000130bf078da370ec194f306c0f3fdb688c007d3bafc53560f3bd9186c7cfae0046ff752),(4,0x555255155055,0xa084321b0d41fa6dab9006b2780024f7c28036fe67363a6b0f9804db68980696c00131f8140c1d2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
abbrev c10g10 : List ExplicitEntry := [(3228808,[(4,0x400200100000,0x3601af25f27360f3f47cce600f346506a21bc4c0240f6cd66c6bd1536d816fa7de1b195d1ec52),(4,0x410210110010,0x200442e0037be823c27ba7d81a2073005aba85082a30f6ecdb6da36635203c45cd0110184e7a872),(4,0x420220120020,0x120613ce00255fa14307115cf52646c332edc000258d8d7cdb64400d6587cd36db886008a94fca),(4,0x440240140040,0x36c4e493d08a02891e106b6c4ee9ed811b6b435e7395cc0271ed424431b77b800260cc1d30d87f2db9e3e0f527000fef8de),(4,0x401201101001,0x26c1d80074df54c1d41ec4db6ad0002fdbf240094d800163ec53cc1039ed8c25b9ba),(4,0x411211111011,0x4db636c590c10c1ec661eed8b8000feb7d2643409e27e8c26c0018f7b87a6dd6c0011dbf92),(4,0x421221121021,0x11265f0339e63dd8c1824f5fb029821eaf000bd9d018bb7e01302d292361fa78fe435092edc003406a00f937c606c9f00072df402),(4,0x441241141041,0x305774e03051bd08cdb600072dfcba836c9c681b2df7ac000104f9013028bbeffe6236fc00665b12eda17fe8eec0be),(4,0x402202102002,0x26005abbe06800abb8f9a6dbb10d808d0a7cd323436d91003eb58fe9b0981b9e2),(4,0x412212112012,0x181e369240062cfea802aafbe37405f744e974c08a556a16f6624f39062e6c01f06f791b6d8a),(4,0x422222122022,0x1b00326c000b0385b02b5776fa78aa3a000231ef818009abda2283726c00258fe4816c3eccc926f46ae),(4,0x442242142042,0x808cd600830ed011b78cd800455eccdb0001a23e0a8f49db80007bbb009800d097c5c80c5bd024ab1804457412),(4,0x404204104004,0x308fa06420098fec590002178f75b60cdba30c52f4a351300a5f400b9fcc05b37587422),(4,0x414214114014,0x360e2eef646db94a4168d926c07b0ef42a46c0063b9f7360048ec000477d1930680e4376d038b0fcfde),(4,0x424224124024,0xda86000b5df2cd808e1a4a86f136001d6fd99b6000529f08326e40c4118a),(4,0x444244144044,0x10048f3a1885002d3bf00011bb60536c25d287716000c730fb232d602766000c3f80db6e943d94f356db96)]),(2770056,[(4,0x400200100000,0x600fdb90036d8a601f3fb03078598002aee40594f7b06d1583002a89ee947cb200005ae3d5b6409ac257426),(4,0x410210110010,0x6c0364d800144dc88139f800e979d11b84db648f09e6c1a03fd373d646da350431202fff446),(4,0x420220120020,0x8b7e800f4cfbe448a7c007b5d0998170d47b72d85aa780009c3d5e33e6c0240b98312017645a1a6db62236452f21e76),(4,0x440240140040,0xa0db320046f9f9340264d1f6520000241fda4d91b6e83d3fb686d9a),(4,0x401201101001,0x8d80179bf86c00042dec1109ca60520750148e1f2199986c140469e001653a19179ab982),(4,0x411211111011,0xc0b2379d8800205ff839a8230960d41c3646da984836ea84bb0bd0c50bedc2),(4,0x421221121021,0xc1409e6f96c0023778a1a579965db98012874166c0033f379360dfa241b466404c1e00266eb6),(4,0x441241141041,0x980490b49361465f433600aa4f6ab6264d780024c5a7b32191801e2e869900002c9f745009ecf8004f4b79be),(4,0x402202102002,0x80009cffe180003bd7ee941810fc70ad802301cf446180030bf416ff80e9e7bd61836e50000941ff1e),(4,0x412212112012,0x858213a536d83a1e3ad5761d118005315e89b6da20a37e818298f4a),(4,0x422222122022,0xda5a467498254c87c94184b3722426600b67a019806f9d394167fc87840659a5f16),(4,0x442242142042,0x20529e005fa3df9525cd8002bebeacdb64db0383c8f5a9805fc6f236fd36040abebecdb76),(4,0x404204104004,0x2894698b9b11b432ec7083d518c0d06000690e410506dda46e0d179f7600613d740010a9ff58a97cd90a04311a60b98a),(4,0x414214114014,0x834b1f000711fd98317e6c19b2064806330154c1de29fc2034c12b17b04d8a68b960634030914f6f9e),(4,0x424224124024,0x12b1600737a3476c0cdd4cf74db09e60b1a01a80df08d83502a2f281460001e7fbc44601647cbcad0d9a),(4,0x444244144044,0x30c26f000eb1f16d808c27ed94da7fb8de24db84d8068d684d1b22e76f3844370b64e6)]),(2885256,[(4,0x300200100000,0x40579b445b183a20115a3db1c033dd5a421801c81d146c00b6df7088c0066cdf8680d42fd3426),(4,0x310210110010,0x1008f98010b721b6d5a00ca7df29a9d3000cbacd0150db03a5a76ad4232837421bb6),(4,0x320220120020,0x6c0cb4bda33637001e2f5a403093474681b034fa3483d368083013416db8053f9fdd0541a78d8210041be00064ef26),(4,0x330230130030,0xda725de836a1e2100563a9fecc01999a026c9a470580573c00063d8408c401d6efb2623098014565002),(4,0x301201101001,0x808b46fbd0a5780428e8e618005b87b236db6536d01bc6f8e064fce01dab000224e84420028e7fa98899f432),(4,0x311211111011,0x3000120deeed81d13efad618c321dbed08caa43a0528ed90dd28afb005e7e94db6ca5c9600b8075a),(4,0x321221121021,0x305be7458a06d9a2cb3a000ec7bece103005a77d9a3bff809db73945a7940db6c980cb3f2109002a3fda2),(4,0x331231131031,0x621be6db6ef2506745e8ebc0e510c20a79b0468b001183a4006c033c0c2004c00983db036d07e4590d8a),(4,0x302202102002,0xc0356c2054ee21ce19b66c676e010e7b0ee4283007f74746d803fa7b78a86c88c3cc4727ef43e),(4,0x312212112012,0xd1fc01846c31d033d398001837626d86ec3506490b2dbf239007403f99001bc85f0c419ac78c250e1022),(4,0x322222122022,0x323d18004639ea4033137530400458ed0636c021b4f6e88c13052eef748399400046d7dc600504c1f9a),(4,0x332232132032,0x83b9ef4376d826dbc2a02f35446c5ec8c9fe5730061c7429306e51fbc6),(4,0x303203103003,0x1436480059fec936db036cb5a0e00842e73a6db188d3f6806047ae9790112968c110d82),(4,0x313213113013,0x2002d49b04642c4f43320000d81f9080021e3ddbc801b66000a1360d376e40062d0da05440000d3bcd6d8001f0fb2),(4,0x323223123023,0x10000b93ec0d8172fb566da18443ed58dfd900340bdb1541b408a473a1989b78f6c168c92e5052),(4,0x333233133033,0x2002af2fc5436074d46c4320ff3060fd7c00ccd78a6db66c843b800fadd0c99600052fb1a4049bf61f2)]),(2983560,[(4,0x300200100000,0x180743fd0e21b002d474226c0066f5e66d70c43a5980ea39e25064e72a07d800bcdd004457416),(4,0x310210110010,0x2181b775801e9534710db1b2b56e948d91c8017445270f1c439b128629b60bec37b0c2e4e00ce8e94e),(4,0x320220120020,0x147b014574314c003e81ed9086000d16f55b00a7cf23a86c000e15f44881b790747261b000109f9b94152),(4,0x330230130030,0xc412e2fdb95b6d9b6baf5d410c30006f2fe4c814831f21a930105cdd2886d25a8380024dae5080312d37c9e),(4,0x301201101001,0x20005247de28d802aa37f3302ead86646dcbe5001de1a0ad8007ecffd79b059fe001cfbd934c03c96c4a),(4,0x311211111011,0x120c0156b8001421ca60850b000617d812280000917d5602177de26dbb1193f26da1b6c0007f9fba),(4,0x321221121021,0x320c70ec00d2bfa2283951c006fbd18e10c44240000421f8a4d77368db64fa86de061fcdc2),(4,0x331231131031,0x1b6d93880001907dd9b003908f836c717b168f1303d1879fa3c0001db759b0b5df5ce1f36c02555e000182389db6c0000fefd2),(4,0x302202102002,0x10005dbed16db6d1f88db70280010c1f8b2080db0019f788dcc5d2316c1bb418085417a2602292a7c2),(4,0x312212112012,0x6d804e93d8e5b041acf411479043121b1d0cd815db410801a9c740670b70030efdb20013f6f82),(4,0x322222122022,0xdb05808243d80260a17a0921803486fa4da148780242eba821c32cc9f49b0027aec02),(4,0x332232132032,0xd8f105ba636052fec000ac8f68d43699a17634b4c02a8de8579618243ced4801a116a1e8f5ba80be),(4,0x303203103003,0xc2dc3680d405647b8663b137036c0568734448dbc101c62dc86c8c146bedb2),(4,0x313213113013,0x603e1968a610bb982d862838017abf098079fc82320100c1c269998f9179bc4db2b9e6ee76),(4,0x323223123023,0x26d8a405e2da3748c1b0084f472904c5c1c9e800b8eb3e88008c07d15808c8f800639cc14218003d8fd83e),(4,0x333233133033,0xd8306707d80499e3b062980887d889b6f405080098fdb1643045e3ed9040010a0f1a6004e3e6016)]),(2954888,[(4,0x300200100000,0x9b6036cadd24854efc0074dcc2534277df0d08c064bb4166db230113e869b686c03f5a2a),(4,0x310210110010,0x18603a48761842019c3ef183531e34e801bef8014be48048773cd8d80103fb67cd800e171e08edb21b2),(4,0x320220120020,0x3684b9207e536000275f34c25bf00285c000407c26ded819d66fa1302b2f610198bb823df3104672f210604ba96608e),(4,0x330230130030,0x1bcb906db8a0fd10c866d186165de80986c8027917d1d444b476918010d0f962281001774a),(4,0x301201101001,0x9b23602047efd6e085eade8b6c1a9ef339b62d015b21c262737801fa700007f74650007fbe9e),(4,0x311211111011,0x36ccd801727bc7933f37291ab10c0094d8000b9f493850091d894376f80156b427368e),(4,0x321221121021,0x236d046e10c0d80af7a608066dc3236c8d9f28fe74a237491808910ff1e),(4,0x331231131031,0x100a36ec0180b2d3a3b3a028dcfd8130bc27da393220051bf21ee6a1b1228f80045bec02),(4,0x302202102002,0x450647736598333789b608baed86c9200a3b57f1736dbb73600e3fd83605ad7602e),(4,0x312212112012,0x8002221e040b91c00fefa833446c7c818ab5b402e44f0000e97e536d89b6d8000b61fd4c18fbc00227ef36063f6a0daa),(4,0x322222122022,0x8db30cf39b148e01d5e5d1014cf800305df6613ff36dd300317fba48c8e438d7d032),(4,0x332232132032,0x21b1ce00344e501bdb04e37d0f1363f37b992db60033efaa20a0d5304c97d826db6000df3e680c51d80024f3d21e),(4,0x303203103003,0x10d1906c0336b454836c768de1b03a873ee531073647cd9d65022c176fc00241ff336912802),(4,0x313213113013,0x5864f87410187a328010860065adee816f4d8b303f5eda9402477437460022eee155e8c035bfa32),(4,0x323223123023,0x6d8025277fc237284acc02a8e5300be9ec5286001e0fdb1b64f83ba1a619e6c0016acaf31e0190f9e),(4,0x333233133033,0x136c66e8375011181289d401281114e00c60c86a3726436e919d79b125feb9c2816c03925a32)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g10ok : ∀ e ∈ c10g10, c10valid e = true := c10good c10g10
abbrev c10g11 : List ExplicitEntry := [(2725512,[(4,0x300200100000,0x136c776bf1e9e6d800a2cff70803ca15df09b644a94e74734db10faf7364d87e9f006b531fa200094078a),(4,0x310210110010,0xc17e7ee11d32e0864354c15c23ce9205c4f01f4bf3eadb6f59b069478000e6fcd36c374fffe76),(4,0x320220120020,0x60225e17d8c00202f7c3f6c09238408b6005b67f5311e790db43c1e8fcd439cdb00026cfec65ad87ae),(4,0x330230130030,0x61906d58d7a618858b0025e1d08936f8d8e4ba73a9c04131dd69032670054a73aa1336d82),(4,0x301201101001,0x413e000617ee5408bc37a7a6d811432e83022af00a9a2fd39b0117b992db375222da1bf36c01a23df6604f7e76),(4,0x311211111011,0x6c096f5f6a91b649a06502360167fe815b06c5c0100b9c1b60012fa7e9f10db9486dbc6),(4,0x321221121021,0x26c5360001e2fb336912eb80070fecc15d0024e7de398b0e7001f4e8c9b032101f4bcc09c7b8114326),(4,0x331231131031,0x11f2800c647b94c4943c0053fe6448bf9ba4db0115ab9fc983011dbf3b7c61b6e99002c7bda2),(4,0x302202102002,0x2c9f00a03703a6db9829b7eb0293e7e9b6023a600106f09b0703f4f60c9b606c006cdfb2),(4,0x312212112012,0x30d8ed7673068ed5a62dbcab02669e400920003f98f9241a046b14e67cdb0070ce78ac092efa14e),(4,0x322222122022,0x180a75a861b22220028a407da80137af7acd81300610236dba430000659f26db2832),(4,0x332232132032,0xdb000209f81b6f56c0c957477ac7c86db6ec9f181bde849851677363055f60037360000eafb5e),(4,0x303203103003,0x11840eb300015574c1192902822e35d85a609c3db36c001837c26dba4432698b7a3a),(4,0x313213113013,0x36c03bccffa360444477d4099051d0c0005ad78985f0f6dca183000b11f2b60e829bdc2906a048d13f45519cbb76000675e66),(4,0x323223123023,0xd91d1675064cc02f52e8664f7ac00a5be60e236f5300f5ba82a6c4c1e5e743fcf007a6e05a0c661af33e),(4,0x333233133033,0x2006e0fb36823769006b9b4186f0c4187b402d301505d8228010a64f34db72b0129fdba)]),(3053192,[]),(2926216,[(4,0x300200100000,0x4db646d9a6c0545f6c0801337a8026d30353600d623c926074de7434836004faf8a),(4,0x310210110010,0x26587a95d0a0071dc000acb85e6d939a02ec418ab3e6a90041fe536d9263ce3fb330c05a7a326),(4,0x320220120020,0x36da9b001147eccc4000ddc5e22007d0eb4c75eb8021c7b1890c0605d8144002a1fbf821f2),(4,0x330230130030,0x8600150fbc591833387d8d7e46edb012d74048002f0e000099fc4b00058e6c33c9efc000503e0600871a42),(4,0x301201101001,0x186198a640000329f16a0010a35024d181804b49c0906c393b43a2936dd3176f0159f99261b14330a36dea),(4,0x311211111011,0x3063fd27f43c2600069dee126c0044dfc51e07c053504461bf20001525f8c436dab9b175caec41180260fd92),(4,0x321221121021,0x88010001e0f99a1566e6624778494cf1fd4580012d700031ed8a7b0c037efdba70c0066b1e85319ac7000e9bcce),(4,0x331231131031,0x270c0d6ad1a991a261801171dfab0a53b46e98129ae0004d4d419b606d3f6089b6df22187bd21e9ee),(4,0x302202102002,0x30014d7efe301733ed926d9432eef40764014184d092301226c0011d3504362dd5f001e15b414c5ac76000b3fc621366),(4,0x312212112012,0x36de141cc0e3af9d01086c9c75e5cc9b78c1800db7801443505300b6d600115b4a4db2c992da22c3000c4df36),(4,0x322222122022,0x6d9059b61ea43350548db6c460e197841eca00671f6d9902b9b14db6f09801fd3dda),(4,0x332232132032,0x136205bbd1828037f7b74ca7c7c86e8c01cad907ca21868efa3f10016b8ec4436c11d5d900042bfe5e),(4,0x303203103003,0x6836c06f9cef8b6d80006fefb4d017786343374366264513414d36e58cf0015067c214f7c012deec016d8312ab00020a34e6),(4,0x313213113013,0x100b77ec29ae1d41b64c275568d59b676260b8efb034836d8a6c01b68f5581247001eee5072),(4,0x323223123023,0x2184899ba82180e70f20e41030069f5fd207e30c004ad8d350860d9399b000e95eed2822595086d2de),(4,0x333233133033,0xc3870690836ffc002f67e5934ec6b9b72629e9d0001f7a7aa60240ce3350c9e6134f17ed9300332f6e1e)]),(2696840,[(4,0x300200100000,0x22258ed16013cde824c1247d9241c114c4663dd06a30323f6cc41df9a207486b072),(4,0x310210110010,0x9b126c1cdb136c01a8a0f466281c3e00024a7e9a009ee78000815f944664cde4000267ef06),(4,0x320220120020,0xcef03a00016cf818600853b02f0f4664305b6c9e420ec71b36c53600260f268296f20000259bf1e),(4,0x330230130030,0xa1800648dfa981ba4d334e6f618b28647245f01e9b9b2688790dc42798001a45f26),(4,0x301201101001,0x111740014b1ed4106ec026db6da2db78cc05ffbc8600ee2f64c24ed0000f17c4db60e),(4,0x311211111011,0x3641486db1d7861b08019b001c13edeb4dba4e65f134b851fb7005cbb3e5c68be01d2e502b1906a0005416000236f42),(4,0x321221121021,0xd805caf3d5b1bbd4fba7a6c003663f536006978f2480369f5075b6d90c1887dbb00125707e2),(4,0x331231131031,0x4c037f8e23a08263e43848db82302d6d8a6a2b0dbd6edb6006a1ef531784bb1c50334df41ca),(4,0x302202102002,0x280007927bbb6c19d00495bfcc354018df7a80e9412d1edd91b789b6d9022edf240a31f06f41a),(4,0x312212112012,0x36d16c133cf421003badeed982777ba226db0ac7cf78d65092e00113e080c97374000a53d16c1675ede2),(4,0x322222122022,0x298740010f6bf25b600c273d83385e911d119000fc30002c9eb66c602ec017c3da28129300231ec2c3e4c80007f87b76),(4,0x332232132032,0x36db62002199fb736021418001553486c366d91ce8147fb602140edff04003ac8fc9f3d85d72d750858239ce816),(4,0x303203103003,0x23c29137a71b07eccbcc98430045decd6db342001d47b74992a181493a18c26b5ea6),(4,0x313213113013,0x6d91b6f93650051b0646992189d2dce94c803aa6d41046d8a),(4,0x323223123023,0x3601773b4c37042fcf001e8ccc0de6d8121f7efc4300281ec0526db07b648a6005f65b81b402c6e0010fe90b6d92),(4,0x333233133033,0x80a4f9d86c50832c92aea66c024dd57b9e3467721db36c3db593d212eef200018afca6e048e8ad3880879a2)]),(2795144,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g11ok : ∀ e ∈ c10g11, c10valid e = true := c10good c10g11
abbrev c10g12 : List ExplicitEntry := [(2897544,[(4,0x300200100000,0x1b0003f1e6b098b8802e26d20c175cfffcaa1800344f91b6000779facdb6ae6d82),(4,0x310210110010,0x224e02e473b014c1b7cc9b64081b78f36db736ddb0a0003df8f7618280329299a02),(4,0x320220120020,0xd8446b708116c1b19fb729b6c000edbc89b70d20db2141c328eba0a4325721803c6f62e),(4,0x330230130030,0x1b60035ecfd31d3e43548078b7db24d86931e000b0de855b6d9b2184def80427ffe698e7e7c0026caf6eb8077a174a),(4,0x301201101001,0x30c0cc0f00053378130396ba1100afcfed1b6da3e4002ff5e230d1b6d536daa),(4,0x311211111011,0x1b6601721f95691a3d66c003d3fa2db62cdb606d8bfdd7d2cdb2510dc001139d004a9a336),(4,0x321221121021,0xc300503ec536f98a06da2d8022f679a66b8ac00593a802a1bc5282da68c0017d39ca099a),(4,0x331231131031,0x3221c700140fd088d898fde4d814db7260cf1b0e9101366ea00c5a3b8010afa130860650ab88ee009378742a),(4,0x302202102002,0x11b742836c13b6f0139fa3b4db60414334e7cdb001f98bc5635d5a36898000bfcfd16dba),(4,0x312212112012,0x1b41612edf016014111d148f98f36cc6fba300b0bc3e68ccb9806d5ffc808001b55985262fe605c89fc84982eaf9bee9e),(4,0x322222122022,0x884f5598000c3f9102c67b00788db95a06d80035d5f89b66f55f97611803c487b05469c0768d91c1eb0ba812),(4,0x332232132032,0xaa9f981b0079b69e88da26003222fd926005c79f88d63f3a4600044b7a180feec5a),(4,0x303203103003,0xa41300a69ea006db04a008786cfe980905ec194b780985cc0c0a46fc00028be844648c003a6e1072),(4,0x313213113013,0x7c3ccce49654761cb36492098ee8d9186dd80815a314da60030051cf72e),(4,0x323223123023,0x6d89b6001da3e91823b58a60002abe53600088dfcd26c0012b3e0d7dd0000113f8a188f200a7b7385d600245f000570782),(4,0x333233133033,0x8c02adcfb351b6dd11b2740c001482fa4c0681f00036e7fb216346e1f20011dfdb1b0012a792)]),(2995848,[(4,0x300200100000,0x36db25b00420e8549b136db0648361f205c000cbce0040dba37618022ad3d3ebdcd8a),(4,0x310210110010,0x3206e4db668c3be6c14c0002c7f471283e686c0162af900a13efdb140fe69a72),(4,0x320220120020,0x8606173cf91066fecf728cfbd0d91b16de5dfbc660f8153db23237293000e5f78346e),(4,0x330230130030,0x303036afb6afa3000b67ddb60028e3fdcdb8e009c3a2d984343e710c69044d2d9b6d8184cda396),(4,0x301201101001,0x9b6397731e8030081fdb26192ec24d8564002b835004db6450c000510f87c8c001287cd698f580160fa52),(4,0x311211111011,0x46558cd2e826613e173269808057db0860278f4425c5b61b0301a57c80000249f17c40c035f0000de2f536c000fc3d9e),(4,0x321221121021,0x24c05030342dfcac46c06bc974838c486ba3166c57ed0f7870a3d3580012c9d31e6c090abe4212c3efb66),(4,0x331231131031,0x36ba32f5a099d78002aed0536af3b41e86328042f19d14c4075e5a30400283ff8f98224e6dba36005e9af46),(4,0x302202102002,0x136f00e0a5d8130982e003ddf9d1100b5667704be98a236d8109380b51b029813547be360017d3dcbe),(4,0x312212112012,0x11b6a255736cd3605897b626c0118bbfe9b60129d57a1b0034b2fcd1e99fa044cd63983a),(4,0x322222122022,0x36c002e7f6027f78027b300021934e66db017497c2180007aebd91fe7cdc08f99a15b71e43936f9e),(4,0x332232132032,0x6b0604015c95f2f484557b7001a5c712db6ee4d8004cf8f6304069e4201b98400234f60e),(4,0x303203103003,0xb5bd801da5d066d91d44c007a23b009b0b27f1dc843aac5806fee709001aaf1ee200e09f6ed360170fa412c11f3c005c9d7aa),(4,0x313213113013,0x1b61c56d69032601f5707f530188fb26478c405646180260aa7bdbd5b4c93fb0c022aae816),(4,0x323223123023,0x438c848b60245ab45509a073432c926c1260294d606e160345304820d40184e7600b3f8000883a1a),(4,0x333233133033,0x1141b88d8ac2e4d19932660155fa22532e80005d1e46c2a1739ba4c01097b166002e57f2e)]),(3196552,[]),(2967176,[]),(2737800,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g12ok : ∀ e ∈ c10g12, c10valid e = true := c10good c10g12
abbrev c10g13 : List ExplicitEntry := [(3294856,[]),(3065480,[])]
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
    (hrange : 2211210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4540200) : p ∈ ([] : List Nat) := by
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
      have hb₁ : 2211210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 4540200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2211210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 4540200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2211210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 4540200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2211210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 4540200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2211210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 4540200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2211210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 4540200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2211210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4540200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2211210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4540200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2211210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4540200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2211210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4540200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H2_R1_H1_R1.H3 := CryptPrime.PacketNew.excluded
