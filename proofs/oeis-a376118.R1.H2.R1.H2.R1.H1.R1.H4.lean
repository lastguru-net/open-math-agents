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
def c1pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (4540200 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 4540200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1)))) : p ∈ ([] : List Nat) := by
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
def c2pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (4540200 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 4540200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2)))) : p ∈ ([] : List Nat) := by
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
def c3pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (4540200 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 4540200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3)))) : p ∈ ([] : List Nat) := by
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
def c4pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (4540200 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 4540200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4)))) : p ∈ ([] : List Nat) := by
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
def c5pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (4540200 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 4540200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5)))) : p ∈ ([] : List Nat) := by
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
def c6pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (4540200 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 4540200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6)))) : p ∈ ([] : List Nat) := by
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
def c7pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (4540200 ≤ (Nat.ofDigits 10 t)))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(3670016,[]),(3850240,[(1,0x0,0x136c2326)]),(3671552,[(1,0x0,0x2706d92)]),(3769856,[(1,0x0,0x32001547b012f6c42)]),(3683840,[(1,0x0,0x3829b76)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(3782144,[(1,0x0,0x14c7d04c0163f82)]),(3851776,[]),(3571840,[(1,0x0,0x400469f66db2)]),(3743872,[(1,0x0,0xc59dbc66d92)]),(3842176,[(1,0x0,0x6c0236f92db66)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(3686528,[(1,0x0,0x60cc9aa)]),(3326080,[(1,0x0,0x4d892a)]),(3736704,[(1,0x0,0x134141f2)]),(3835008,[(1,0x0,0xc5667a298aefd9a)]),(3679360,[(1,0x0,0x6de0206c0128fb2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(3818624,[(1,0x0,0xc28eee772)]),(3589248,[(1,0x0,0x2d2d6)]),(3573376,[(1,0x0,0x1ff78cdf2)]),(3745408,[(1,0x0,0x237240011a782)]),(3843712,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(3585664,[(1,0x0,0xd06e8dba)]),(3688064,[]),(3786368,[]),(3327616,[]),(3833864,[(1,0x0,0x1437048e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(3706888,[(1,0x0,0x46d4dda)]),(3575816,[(1,0x0,0x187d350d2386)]),(3719176,[(1,0x0,0xdb36d81b375a)]),(3817480,[(1,0x0,0x18609ba)]),(3588104,[(1,0x0,0x2326d02)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(3703304,[(1,0x0,0x36c840af9fa5a)]),(3572232,[(1,0x0,0x1b74d8d8fba52)]),(3674632,[(1,0x0,0x2015396)]),(3686920,[(1,0x0,0x557a02db2)]),(3326472,[(1,0x0,0x98a41aa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(3835400,[]),(3708424,[(1,0x0,0xdb6a6d92)]),(3577352,[(1,0x0,0x4db33b6)]),(3847688,[]),(3720712,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(3819016,[]),(3589640,[]),(3702856,[(1,0x0,0x680499a)]),(3571784,[(1,0x0,0x3785014a5f72)]),(3674184,[(1,0x0,0xa1c8c011ffb36)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List ExplicitEntry := [(3686472,[(1,0x0,0xd412d82)]),(3670600,[(1,0x0,0x351cc10daa)]),(3838536,[(1,0x0,0x1010500a)]),(3850824,[]),(3704392,[(1,0x0,0x8044812)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
abbrev c7g10 : List ExplicitEntry := [(3573320,[(1,0x0,0x283919a)]),(3675720,[(1,0x0,0x128d82)]),(3774024,[(1,0x0,0x51c6dca)]),(3716680,[(1,0x0,0x23835802)]),(3585608,[(1,0x0,0xdb3242)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g10ok : ∀ e ∈ c7g10, c7valid e = true := c7good c7g10
abbrev c7g11 : List ExplicitEntry := [(3688008,[]),(3786312,[]),(3327560,[]),(3670152,[(1,0x0,0x104250d92)]),(3739784,[(1,0x0,0x1859900a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g11ok : ∀ e ∈ c7g11, c7valid e = true := c7good c7g11
abbrev c7g12 : List ExplicitEntry := [(3838088,[]),(3711112,[(1,0x0,0x1a015ba6)]),(3580040,[(1,0x0,0x140d89be6)]),(3752072,[]),(3850376,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g12ok : ∀ e ∈ c7g12, c7valid e = true := c7good c7g12
abbrev c7g13 : List ExplicitEntry := [(3736200,[(1,0x0,0x40a85d8a3212)]),(3834504,[]),(3707528,[(1,0x0,0x81d11b26)]),(3576456,[(1,0x0,0x6d91d072)]),(3678856,[(1,0x0,0x30daad52)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g13ok : ∀ e ∈ c7g13, c7valid e = true := c7good c7g13
abbrev c7g14 : List ExplicitEntry := [(3719816,[]),(3818120,[]),(3588744,[]),(3703944,[(1,0x0,0xd8a6d5b446)]),(3572872,[(1,0x0,0x27484707426)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g14ok : ∀ e ∈ c7g14, c7valid e = true := c7good c7g14
abbrev c7g15 : List ExplicitEntry := [(3675272,[(1,0x0,0x60dfdc287f721c2)]),(3744904,[(1,0x0,0x776e92b78e)]),(3843208,[]),(3687560,[]),(3327112,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g15ok : ∀ e ∈ c7g15, c7valid e = true := c7good c7g15
abbrev c7g16 : List ExplicitEntry := [(3671688,[]),(3769992,[]),(3741320,[]),(3839624,[]),(3712648,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g16ok : ∀ e ∈ c7g16, c7valid e = true := c7good c7g16
abbrev c7g17 : List ExplicitEntry := [(3581576,[]),(3683976,[]),(3782280,[]),(3753608,[]),(3851912,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g17ok : ∀ e ∈ c7g17, c7valid e = true := c7good c7g17
set_option maxRecDepth 50000 in
def c7rows : List ExplicitEntry := ((((c7g0 ++ c7g1) ++ (c7g2 ++ c7g3)) ++ ((c7g4 ++ c7g5) ++ (c7g6 ++ (c7g7 ++ c7g8)))) ++ (((c7g9 ++ c7g10) ++ (c7g11 ++ c7g12)) ++ ((c7g13 ++ c7g14) ++ (c7g15 ++ (c7g16 ++ c7g17)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 13)
    (selected : c7mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0)
    (hrange : 4540200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=6) (cut:=7) (depth:=0)
    (prefMode:=c7pref) (by decide) c7rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c7g0ok c7g1ok) (goodAppend c7g2ok c7g3ok)) (goodAppend (goodAppend c7g4ok c7g5ok) (goodAppend c7g6ok (goodAppend c7g7ok c7g8ok)))) (goodAppend (goodAppend (goodAppend c7g9ok c7g10ok) (goodAppend c7g11ok c7g12ok)) (goodAppend (goodAppend c7g13ok c7g14ok) (goodAppend c7g15ok (goodAppend c7g16ok c7g17ok))))) hp hl selected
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
def c8pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (4540200 ≤ (Nat.ofDigits 10 t)))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(3670016,[(1,0x7,0xc3606398f320023e7c2)]),(3850240,[(4,0x6540,0x6dc189336011d6d42110167ff7a0dfb906fd23fd86260241ff31294802)]),(3671552,[(4,0x7630,0x364f80455a8038267d29480d077a0847fb0c9b6fcc36c96fe0a2f21a241192)]),(3769856,[(4,0x7630,0x6dd18421d55d12b0848e410c03bcf15007d9f4361563ef9b9b78621ea)]),(3683840,[(4,0x7630,0xdbc302600f7a98240f002a7f918768c011df9064c147b00249d87502e47d0a6661dad876601c84792)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(3782144,[(4,0x7630,0x2004c7a86ac37f7cc50d80110f818c1560055da0b30511ec5e6df2)]),(3851776,[]),(3571840,[(4,0x7520,0x136d0c231b00341e758231f00097bdd0d0ba1d985d5ee9378b0630f000ec3cca0d92)]),(3743872,[(4,0x7620,0x30f42e5cc39040557323d601d597e9e2629cf0da9f54f43a)]),(3842176,[(4,0x6520,0x1031cdfe0c020b5f0610db462d773a6db320727af6682005abe24db66)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(3686528,[(4,0x6420,0x3004a6fe34203207707a6c03aaf68583866336346e6c0041be49b62f638b4f7a)]),(3326080,[(4,0x5420,0x421bbf3b6dfa60966f76941890d0ba0d36ecc0362ec49b2502562078a)]),(3736704,[(4,0x7620,0x2c188da47dd0185f30410d24cd4d8336d5884090105bf9da)]),(3835008,[(4,0x6520,0xc0878e509fce87c8f3b9a9b62982dd83e1042fce0446db8a000eb1f06)]),(3679360,[(4,0x7620,0x1aa307a4bd28c1fde4366daa6db82a0742)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(3818624,[(4,0x6420,0x10245380ca0f92370c7bdb44c50364ec361b2498022f7e66084d772)]),(3589248,[(4,0x5420,0x36016af8988361d36f4db3461a102b9b049888ab21ba)]),(3573376,[(4,0x5320,0x1847cd3821ca23c344cc6f5300207d091c2d50307a91d2)]),(3745408,[(4,0x6320,0x19438e8d8b06c9b003c2fc96b12383502a090ee68b6db16)]),(3843712,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(3585664,[(4,0x5320,0x8726d92232db0288cfd94da18852c00e6f81f080fd026d8a)]),(3688064,[]),(3786368,[]),(3327616,[]),(3833864,[(4,0x6510,0x19d50b908dd228de00491f7541cba936d87861d49038da6610982)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(3706888,[(4,0x7610,0x1837cc5afc7b444c07eb7f02c4468e19b6a218a)]),(3575816,[(4,0x7510,0x3400d55c46db6e512ce830c18e34db2b4b5ee21b5c49b52112746a)]),(3719176,[(4,0x6410,0x9810a5f891f26189e10c1b2446d163074c1447b836d8a)]),(3817480,[(4,0x6410,0xdb7102c0f98036db1302e8d198413d41fac03a7fcd28003f5f436daa)]),(3588104,[(4,0x5410,0x11f022ee54801c60136e52836032d70a8602359ee9b536d92)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(3703304,[(4,0x7610,0x23b302f7ef4414474335047298600c11f49241a72)]),(3572232,[(4,0x7510,0x1b60601f40fa15286c8cfb1bc8526d8005c9e21f373f4c865ae6e236d92)]),(3674632,[(4,0x7610,0x80049f7ccd81fa3910db4119b0e5bc01f3f7122)]),(3686920,[(4,0x6410,0x60c25a126054d8100b4258600869f0e630833069b32279c298a)]),(3326472,[(4,0x5410,0x303e62500683d28a0747e3400e449e0a41bf7b00414f97843166d0ea5b20ff3e26)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(3835400,[]),(3708424,[(4,0x6310,0x60116feaa4f3999a0685a304cc01b6090028f7c1809967a2)]),(3577352,[(4,0x5310,0x1b004c2fd3038777b9885a3cc5e7a3449b03601547eaa1b6c8a1fa)]),(3847688,[]),(3720712,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(3819016,[]),(3589640,[]),(3702856,[(4,0x7610,0xdb21bcba390db6d8c5945c2064d845519f88dc2)]),(3571784,[(4,0x7510,0x14360b6d510db08a9039a1190d3012b32188858e06)]),(3674184,[(4,0x7610,0x4296a68685cfa400c3cad3b7425180087fd9334d8c41f39862)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List ExplicitEntry := [(3686472,[(4,0x6410,0x22cbb2819a46aa41189a1940c6581593662009247e70ff61871f4006c055f79a)]),(3670600,[(4,0x7610,0x50d8a4728306d928c00abefb736dcacc62)]),(3838536,[(4,0x6510,0x4022e2682e6d08980511172041402d1a046cd002)]),(3850824,[]),(3704392,[(4,0x6310,0xe8290510d012810e37411b6cd42bf3ec211103537a20c0a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
abbrev c8g10 : List ExplicitEntry := [(3573320,[(4,0x5310,0x136ad04ae2d41d1836c8db34db746089f4b48ebd1c992)]),(3675720,[(4,0x6310,0x1a852018b3b12d3623fba626e05045017f3a42436)]),(3774024,[(4,0x6310,0x1d70d87241826c5011ab73e446d990077878be20a0821a2)]),(3716680,[(4,0x6310,0x1b00853e6634fba1510445020c5d168a0d0d41ad0666dc2)]),(3585608,[(4,0x5310,0x24ee6dcd0de106c23f186cc9ca606c6d30da834813a0d8a49ba02)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g10ok : ∀ e ∈ c8g10, c8valid e = true := c8good c8g10
abbrev c8g11 : List ExplicitEntry := [(3688008,[]),(3786312,[]),(3327560,[]),(3670152,[(4,0x6210,0x20cc8766da320196ec42986e8444682f4b9b77cd92032812e87a12)]),(3739784,[(4,0x6210,0x260124fa0b03ca0173004b1a0a6c1888ae686c936010a3ec2832)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g11ok : ∀ e ∈ c8g11, c8valid e = true := c8good c8g11
abbrev c8g12 : List ExplicitEntry := [(3838088,[]),(3711112,[(4,0x6210,0x686ae0f8160c4b11fa9321c8fb0866e5098f21a180b9ba82a5819b212)]),(3580040,[(4,0x5210,0x18b701926480046db62cd80801fb4849c0245c876f40f29ed4db54db78d81307472)]),(3752072,[]),(3850376,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g12ok : ∀ e ∈ c8g12, c8valid e = true := c8good c8g12
abbrev c8g13 : List ExplicitEntry := [(3736200,[(4,0x6210,0x1191c78e86cdbf4c1038249e6c50acb956a75cae650d10d92)]),(3834504,[]),(3707528,[(4,0x6210,0x4132f773c68c3348c1296f802d6e22300648fb7b2036d3480b7ba81a)]),(3576456,[(4,0x5210,0x18084bd9ad822a9e8f4599c8c8046cff0c040608872cdb2203e9f432)]),(3678856,[(4,0x6210,0xd8069ef215f7c842411e42c4050efb748c3a49280d1dce743cf1d086dda)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g13ok : ∀ e ∈ c8g13, c8valid e = true := c8good c8g13
abbrev c8g14 : List ExplicitEntry := [(3719816,[]),(3818120,[]),(3588744,[]),(3703944,[(4,0x6210,0x6c0c306ba1ca08a44693f628a759a60f77a0950dfa419a)]),(3572872,[(4,0x5210,0x506a58394308f6f9b769187c3c710c1b749996f71b6e9e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g14ok : ∀ e ∈ c8g14, c8valid e = true := c8good c8g14
abbrev c8g15 : List ExplicitEntry := [(3675272,[(4,0x6210,0x1941afa49a74db84c50866617aef4b9b648c1c2)]),(3744904,[(4,0x6210,0x1b6f22c7c680e9fd1d36e0dbd4db603404e68fca1b98192cd2026)]),(3843208,[]),(3687560,[]),(3327112,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g15ok : ∀ e ∈ c8g15, c8valid e = true := c8good c8g15
abbrev c8g16 : List ExplicitEntry := [(3671688,[]),(3769992,[]),(3741320,[]),(3839624,[]),(3712648,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g16ok : ∀ e ∈ c8g16, c8valid e = true := c8good c8g16
abbrev c8g17 : List ExplicitEntry := [(3581576,[]),(3683976,[]),(3782280,[]),(3753608,[]),(3851912,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g17ok : ∀ e ∈ c8g17, c8valid e = true := c8good c8g17
set_option maxRecDepth 50000 in
def c8rows : List ExplicitEntry := ((((c8g0 ++ c8g1) ++ (c8g2 ++ c8g3)) ++ ((c8g4 ++ c8g5) ++ (c8g6 ++ (c8g7 ++ c8g8)))) ++ (((c8g9 ++ c8g10) ++ (c8g11 ++ c8g12)) ++ ((c8g13 ++ c8g14) ++ (c8g15 ++ (c8g16 ++ c8g17)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 15)
    (selected : c8mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0)
    (hrange : 4540200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=7) (cut:=7) (depth:=1)
    (prefMode:=c8pref) (by decide) c8rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c8g0ok c8g1ok) (goodAppend c8g2ok c8g3ok)) (goodAppend (goodAppend c8g4ok c8g5ok) (goodAppend c8g6ok (goodAppend c8g7ok c8g8ok)))) (goodAppend (goodAppend (goodAppend c8g9ok c8g10ok) (goodAppend c8g11ok c8g12ok)) (goodAppend (goodAppend c8g13ok c8g14ok) (goodAppend c8g15ok (goodAppend c8g16ok c8g17ok))))) hp hl selected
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
def c9pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (4540200 ≤ (Nat.ofDigits 10 t)))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(3670016,[(4,0x67078680,0x12e1f989c1800761e2c360b009a1c86e6d800a99ef47fa00477f836c9d436e0436ae),(2,0x8777,0xa007deffa280a9ebaf666c538fe40f5903012775fe2)]),(3850240,[(4,0x60504000,0x1899b90dc1b6dea6c00735f2582400c0019068687f78001c55e69b63218e69acd80770cf15306),(4,0x64544404,0x7fb906ccce9d790ed34c08db6cd150b62890602436bf27323034adefb6cde),(4,0x65554505,0x48466ee5e81307e39bb66c000c2fc962a5a0000e6fc5179ea0dbf5807c3800384e40d1830002b07a1b6da2),(4,0x66564606,0x98004293f89b00a6127fa103fb68b09b0f41a617ae9940010c001b03c51c07e012dde68006dc2)]),(3671552,[(4,0x80603000,0x20654a37ecc080fec14c006243cd9b6e136d0a010bef4059b6e96dbd6),(4,0x83633303,0xd0025c6a06b17eec01223d1c9b6df8d47a1926c29f4ef4296c474174708fc36109a2),(4,0x86663606,0x3600d1dbe0db1b569a3066c002007e8db959a36347c6405a409e40a8a0c56dd2),(4,0x77673707,0x36031a30008d0e84300fe7bd8a376f441848b98011c1743a218061fdfca98a4e3da3a306d3edaa)]),(3769856,[(4,0x80603000,0x50c066eb7b46d815bbd7d5a6003adf82600b38f60e9986c195467c0db72a614bbb000e7ce82236c11d65e7422),(4,0x83633303,0x80849180010668443129b2021776002aed1b78c1db7800cb7cd6d8a885e32000067fe8c806e018fe6),(4,0x86663606,0x90fd800246efbb6d81eeffa62c80436821b244000b1cf26db64d801e49e0b6d82),(4,0x77673707,0x19987438186f198316ed0c40039c6ff736db458193b00106e80e6180c88dd0c20c192)]),(3683840,[(4,0x80603000,0x900597e2f8982627cf98f77d00360a7b2492580c93a3d9032c02e5c201541b4485f90002f13f40443edda),(4,0x83633303,0x25c7371800704f78880345bd066284a8a0d9d80a91fc536c00276de8606e807aa),(4,0x86663606,0x4009affec4001927c33007faf93a1a3283e3e4111fecc199b6f536c89432),(4,0x77673707,0x47a477d0588003d1fca407c37800b3fcd11b8580debd2998021c7b5232328bd19a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(3782144,[(4,0x80603000,0x286001193fe369136ead409122f3641052584009b0047fb7da860e7cc4300210792f1b61f2),(4,0x83633303,0x699991b23478cb79346cc4360006f2f866c46009de8a1b05740c7aa87ef9f7488304d86206a00e),(4,0x86663606,0x101955ec3941b609b20b85e662acb50d630ef0102b8001bf7d0618251f6c88db6e96c0fbba0a),(4,0x77673707,0x9817fa17f98aea600577a4336dfba09cb64766d59a6ddb004ffa83a)]),(3851776,[]),(3571840,[(4,0x80502000,0x1321365a6f96d0520134bfb450da3980b03d0209e8c536c0e3d79e640a99e0113e7b2),(4,0x82522202,0x19089e9dd833600d03e0886c0e107b55b05a88f907310c00b721f03212e538741b20007ddf10def9b36),(4,0x85552505,0x35ee0aef21f246e5084f46090c3e8009050fc1076b38001a87c2421205b3a42),(4,0x77572707,0x86c00815f86b000ba50f14d325b09eb80179f12818e780d52805625fe9b40da2)]),(3743872,[(4,0x80602000,0x1b6c00761f1236d58c1804a7bc9462697dc49b009c8f6644d1180444b000d6990d420070c0f82),(4,0x82622202,0x1b000366f510c011c5ecdcc6036e6a3dabd1289c7c006839f69ab9441f97bc04dca),(4,0x86662606,0xc1c846c2b140d5363c922741b6db249b1361aba18ce80480012e7f33607d76d806),(4,0x77672707,0x186c0dc7845b000d6be7736db7c6d85ef7bfb47984f6ce4305886098584772958fcdea)]),(3842176,[(4,0x60502000,0x3059234f6e6c001667b94db76db0020b1f0a6db44d30e7efad10c152563fe4037a98002d5f2a),(4,0x62522202,0x46c8d12db78a412f00c009c6fa150c63ee210002ca7b29b359401e),(4,0x65552505,0x64af4e15b40bf557026c155fc26474db6860aa5fb74db6899ff5df6a),(4,0x66562606,0x30c63d18d986d66000617de919d91ae438501019e41bb3034a580052c720807e5e60da263033016cf12)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(3686528,[(4,0x60402000,0x6da26db664800016dfd0db3edb009ec1ec5400eefed0d81b206fd9cd4381ceee00012c78a),(4,0x62422202,0x364407bc66db6e843e6c375a600085fd0b2001598f64c300a762930713ca10daa),(4,0x64442404,0x86002099f4405396e866574dc00b89660210003f8be4980c3c34436d9100100f8000ff72a00ebcdf9a),(4,0x66462606,0xc030bfb0200938c002043a050860af71f8530ea766c1a6d891b0004a7ff4c2978018df7d336d9a)]),(3326080,[(4,0x50402000,0x36db76db669ab36d8a50d446001c80f04a02277b94d8013dd7c2),(4,0x52422202,0x18c34d85ac238126dc318736e904a777bf23018be3eed408ba3801e68ec22c319b3e606ee),(4,0x54442404,0x20142f52600124f8000833c1f6d80a4f7f176c7103e0009d9d0f5e138063f74636131dc00947cc1123fe85ca96202e06),(4,0x55452505,0x61bf8ca0358c7ce7b66901457785db04a1b3fcd36001a7fc8398b8022ff1a60064ef25c7f396)]),(3736704,[(4,0x80602000,0x67a8be7230800af64cd20beede050d8000f9fe536fd31806be00027ffb4d3b360a6c1f2a),(4,0x82622202,0x140004b4790d69cc8a06db036003b8be9e6d92004879ee5cc2eb1a8718901bc002147396),(4,0x86662606,0x800ed1ea305903e001bf77326000a0ff8b6d8ba86d803d49f96506000beaf34a01279690a07f7f004bb39fa),(4,0x77672707,0x10001583e05a9370053248809a2d501da6d20ccdb769436c96cc02)]),(3835008,[(4,0x60502000,0x141b6dcd01e60178a0f46617a0e4241ea81307a0fcdd00dd1cd8d4d85ac7b4c3c9679f4a),(4,0x62522202,0x9b8302d8b07b64db1a6e4781d80ca43db3d9000080fe4c04db1f6cdebb018d5efea),(4,0x65552505,0x18c38002a2fe4b60041ff066daa743e86d92801c46478a9f8f80117fb1102d8076358a06c6800570a),(4,0x66562606,0xc0b47800cb73075b6ccc1597f1918542b47fdd200b634ef4541b366c315567b4136d9a)]),(3679360,[(4,0x80602000,0x9800bc3e4369e6c001159e29a19499d0fcde1bb90ea0ccd80296179ad5b580185f9d30811250c0049d3d1acc00a5fdea),(4,0x82622202,0x601c7f5b4069ff000fc68688600cb3a84b258d803aa74b4c3d1f80130b4326c98437079ccb2cc182),(4,0x86662606,0xc5fe82a016bdc09436f9240081aa918010e0e64db40322c3904a847c98b9b2d9829b184a),(4,0x77672707,0x2093df013609891d9801d9a76a02ad700150b8998650648aaf2009fd97e49418016bbed6c01067d2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(3818624,[(4,0x60402000,0x527cda36c15276002d9dc89b0ebb9f4440ccb9b66980163feb403b6f6c528642c9d41a2),(4,0x62422202,0xc1b201779afe10174ff8194df02f9e30c1043cd874b1082d05fe8a01788f648802e577e88db86),(4,0x64442404,0x263890cc11366ccc3e6db6f5416036002db3c2d91a5cfb55300c1b6048ab41842),(4,0x66462606,0x22036c0430180f85cc22b6436846c14db50a58e76f36dbc301a7702)]),(3589248,[(4,0x50402000,0x50bce52001117aa6d85f22f8c801058f74c366c581fa83b0f60c04c4fa1aa),(4,0x52422202,0x36a19b66f3a1b14db74d836d8261b6d8c03c4b62d27ed1b6610daa),(4,0x54442404,0x6daa4002c8be5283600445ec4604e02693000555e34c0837c032e49f64c0ac9df7ef20b1de91a),(4,0x55452505,0x1b1f23cc0017739095e4d8919aa1b6ca0ae59eda230766c852a97ec6)]),(3573376,[(4,0x50302000,0x61808f3e82971a75a12a02708f4a861d26d9d270f99aa0002d6fd49aa800757d0e),(4,0x52322202,0x1b6c1d436e94360a00ae0e5643a3c01f19d1cc60cd3600362faabdfb6800010ffd2),(4,0x53332303,0xc28a0f018b72cc0000557ec9b6da20b6d527ba6053df6c9b2df2a7126d433080baae97da),(4,0x55352505,0x102ad5ddf86472ba1b366c02de5bc9909731e8c9f2062fe33017a8d0928498075f692a0029ffb2)]),(3745408,[(4,0x60302000,0x18603954bc8d933d72cc054836da9a06c014f5de2a8600d6bbf05b6e536dc986df2),(4,0x62322202,0x4302506c096c25e69a3300eaf8d368252394c185590cd36004c4f1080ed72afea),(4,0x63332303,0x60cab643536d43bd9003c5f00257fc4425c0005f3e8b6dcd83c1487aa4001e9fe043006a3eae),(4,0x66362606,0x36058c1ed88c071de26281b68460a057b9935146e00275e03339fd400014dfc936db9802aafea)]),(3843712,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(3585664,[(4,0x50302000,0x36a08c94bfa1d6c020acfdde4de1b6dfa20982b1ec9a86c0511dfd3398f146cc862188f42),(4,0x52322202,0x6d800084fc9e6a8391b6d80422fe84b8d00fe435f0ac0125fc00710f236d8006213e1e46b3bc2cc2100460f9a),(4,0x53332303,0x22b7b766c11126f43a40610b4130023bfd39b7e4057c5b1690f8600b27810cbe70021f1dae),(4,0x55352505,0x240a006fea6a146c00ca37f09110c037bd000052fe66c002d5f826d5c587000306d8636d8be66032c3b8001f372344edf3a)]),(3688064,[]),(3786368,[]),(3327616,[]),(3833864,[(4,0x60501000,0x100859ecc9c9d41b44dd9c6517b958b97db15004f75a4089800ab45f16172f22),(4,0x61511101,0x276db006180fb48001f6fc880be1c0b6df1b6005bb1f4a4c4c234e41aa),(4,0x65551505,0x251f483989adcecdb601001ba7f8ad804ddfc4d8e5466d80500823979ac079004e196303a),(4,0x66561606,0x236c00545fa500f98f354a0d893a21b45058c96c63a6c375e8745660c2cba86c72)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(3706888,[(4,0x80601000,0x1139e8c6607aff3dda2411e974047f7fa0846c92011d47d18175da52),(4,0x81611101,0x1b6d5a83056e971a281b6c5601061ff64233c321badb76918053c7ccc82f4c00188f1a),(4,0x86661606,0x36d936010047d5236f94d9091de044de1f9520d9a2a4ea0e88dfa),(4,0x77671707,0x2e4c027fe326acc001aefeb6a3130419f6cd8c1d306899c06dca)]),(3575816,[(4,0x80501000,0x6d88529ce900263d7dbf6db7290083390c9c901173865d1c02b8dc872),(4,0x81511101,0x10db036dd300827f04600cdaf926d925b6014563ec820221b02023f442),(4,0x85551505,0x64629b7461804f73d9d0010b72a21246011a6f00113fe866c0f8dd43cd00258d182),(4,0x77571707,0x8c78f8ff954dcb3600977ea460495f72f30db7082726c0018dbd08c122f12)]),(3719176,[(4,0x60401000,0x3600cfbfd96a099b60309cfc844fd1dbcdb536c0009d7f5101531afe8a2b9bc6),(4,0x61411101,0x18c5ff363600b1fc59b011447b250d833605683dcb6c11002987088001b378a),(4,0x64441404,0x2801c0121dce49b4461800edbcc854a1e834c374906db6da26db6c91aa),(4,0x66461606,0x50302d932f6161ac0109f42a1b6c8c300241783086890c08d96be52093cc015de6024c1019c00183702)]),(3817480,[(4,0x60401000,0x184eb8047fcaac013236fe605400215bb12e6db258303ccc0130c0249be49806fb0f9a),(4,0x61411101,0x841203e56002d6ed7301c556f979dcfc045239991a7007769f89b6c5880a7ff457085de74e),(4,0x64441404,0x403dbbe8c34e5e2183b0fa2da012ef484c5b67b666d840e55d8c82fe790706171f682e),(4,0x66461606,0x201039ccc8e0f226808e06992f32a1858d3d02606fde000bf78d1fa79800207f550a)]),(3588104,[(4,0x50401000,0xc01e7fd96000989e8cc7385d0b00341fa460d81a0600080fd1083fcd4c07c6f442),(4,0x51411101,0xc0e143c64dd318d2f000a21c881785f7c9b05407dc80fc3906d902064a18073cf02),(4,0x54441404,0x2301dc0e45b6e8c42f42900b9bc89b023e6104901be700323e7413afb62a103c0145712),(4,0x55451505,0x30193dfe9385321b48e686c505bf2954e004ffc250da39b09e0f60046dc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(3703304,[(4,0x80601000,0x1917ab89937ee4326416c3700030bd8432ea8e8a9b6dd341f01d7d90f928022d7749b600248fda),(4,0x81611101,0x34bebf28c367360326f6d5f6dbb991e33016411ecccc0a6476),(4,0x86661606,0x1b7028ae6f136c19d9bf3b4d800b09fd44002a55f0854cd1ea8dd2),(4,0x77671707,0x6c0ee07b4a1b68a6dd4d803132fe4db7c9a139ed874c60ba01f6a619a)]),(3572232,[(4,0x80501000,0x3035de830713e7c9b6e900b778d09c46dd88d1201cc2faab5a42),(4,0x81511101,0x6cc5ac2225ced6db04a2bd80324e24c0263e9c23054042de6a1879fc108cdd10e),(4,0x85551505,0xda8c180011a7aa46dc182db3d9a6c0045ef011aba824bb6db2),(4,0x77571707,0x6064198313600d607b8720c1523fc86fd30e0cd803d85d9e362496436e70a34c5b84a)]),(3674632,[(4,0x80601000,0x27de0203e629354c275f402800acebf5086dda46d10f12e68ba03f603416),(4,0x81611101,0x200c9afb2c6089b29765d0c8c01e243cdcdb01cc8ec1926d822d6c00358fd86060da4a),(4,0x86661606,0x8906c168f218b2013e97206edb6c59b005647b1ec4c4ccfd04e85857354fdb7a6a),(4,0x77671707,0xca213b06b6d11feb840cccac3cacd3f90ccdb6daa4036fc008aba10d8030dffba)]),(3686920,[(4,0x60401000,0x12b9d1b57205650000c3fdd0e0cd04906e16db6a10d51edd8042ce536dfa),(4,0x61411101,0x50426d9700e6608cd800455ec6011fcfc666216ab0fc00776f422029c1f6446dba),(4,0x64441404,0x9001327a03300010f3f4cbe5e05a1421275a240e00285f324378b1eb4445736a46c1193f68e),(4,0x66461606,0x802547fb499a0406df980c8dd0d87c074439b6fd10db110d9a)]),(3326472,[(4,0x50401000,0x28006dbf72c9a3fb76cdb23018739b65185c9e94f30373bb86192),(4,0x51411101,0x1866214091759d1ece0c0016986660ee37740c00cf3c1642fb462fe12f7461b6db2),(4,0x54441404,0x436da100122fb26c01996e124630a502f4d80078bda0a086cf8b11d9811266),(4,0x55451505,0x14181f67eb90ca0d568364609c64df09b00821a3b30641d817e6db6c401f2702)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(3835400,[]),(3708424,[(4,0x60301000,0x42088dfadb6e56c44eeee854a19b31ee00340f82992080fedb2),(4,0x61311101,0x600181f8ac632133014dd8fb780d89979acc7ffe40080bf73034db726c0f0ff7da),(4,0x63331303,0x101bbfc00135701b00095cff4c05b3840dcd900b3646a1492d43a1939b789b025694f3780c8300173f2a),(4,0x66361606,0x30169fc4629fb60029438d20b1bf60446015babe888c3e47b90c0fb5800833ad363dad239d8427762)]),(3577352,[(4,0x50301000,0x101b83800807e5320fb72a647c66c19a0aff1300f25ed16dca801d17b74d92),(4,0x51311101,0x26db3a1824bf3145bde4366db5ccd800d28f7311dbe7ba69b568075c6c0a),(4,0x53331303,0x3a2ea309a1d11c98003f4f9b947347a981f35399a180329cf8b36c8db76fe),(4,0x55351505,0x43666d926c0455b0a64629b03e939cc11447da22046c7d660f98f3d6)]),(3847688,[]),(3720712,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(3819016,[]),(3589640,[]),(3702856,[(4,0x80601000,0x60fb0e9a947b50d800ccbd0c2e60e000a2f958ff68d9b61f8c63a130332e231872),(4,0x81611101,0x6db9b6195c9d42dd36f1887a9a6058011c9be49b6c875790d9a),(4,0x86661606,0xc351dd0ea3708a000e6bf8b809f6f0001dcfd240c11cf0c427268c9b78b61b1f680e),(4,0x77671707,0x8680805c6924da260581ec0356300511a87b50db982eaf6db314006c23582cc2250d1ba)]),(3571784,[(4,0x80501000,0x46dd40103efa50523f68a6c1b10f841ea0dc06004e7740aa9e00bf5f4b6019774836a2cbf4a),(4,0x81511101,0x50426cd3016f79a3603565ed5c8e40565afc868868fd98e663f5b7d02181ab1a12),(4,0x85551505,0x1387605029a6221b646d800f25e69187a26ed3c848c04d4d894436c909dc80a),(4,0x77571707,0xc3600b4ef90fc6c00176f8260b07ca0c581c4fb84c0c37fc81221b474c001fa74d36013dd7ca)]),(3674184,[(4,0x80601000,0x80a3eb50148dd9b3a5fff600db44dbf210d9f001882723106fb2a8ab5a2049abdc02c1fb0b6),(4,0x81611101,0x502d001b17a3363c82ad83140027c1f28a06001ab1e882004800c9bc81c74ae6c00f6c2f16),(4,0x86661606,0x36c93250472b00191f385abc0001f8fa4db006f7ed48f7c866b1525d0cb06d8a),(4,0x77671707,0x1b6db269004c1276944db36a208b5d1cc608ce8049b6e0d8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List ExplicitEntry := [(3686472,[(4,0x60401000,0x30285e42c194e90920db9a418242c603606a06698b2860b2802),(4,0x61411101,0xa031d639bb9818ec7a0821bb490786db24a00611800a5363d30304bf8374b6),(4,0x64441404,0xdb20f87dbd7086c6c82cdb8322acfb34d80122fca86d92),(4,0x66461606,0x511a801b685326d8b6daa6c055eef80bd2ed05a23d4d92)]),(3670600,[(4,0x80601000,0x8c0dbc4c82641425ee6246dfb99c1aa22ae36),(4,0x81611101,0x236c661ca203e6dcac5fe7edcb36db618e74669b6c01960f983ac1f3fb06),(4,0x86661606,0x99bde5c001b0f8db6dbd78d4f9d051dbed58fb7f61f8800773ea880332df626dba),(4,0x77671707,0x748643b709cdf20889279b08d926861ec00b34e6087ef308acd1cd40a)]),(3838536,[(4,0x60501000,0x1b6dccc026d21c43406cc047d686b41b3985cff50d2306),(4,0x61511101,0x160f5a3974de98130b434506c037ff4b4e9e9b7326897216e),(4,0x65551505,0x150ba5209cfda02528226085960550c9484378c84b5076),(4,0x66561606,0x20a18467230b5ffb006de2721cead08dbf70acfd045802)]),(3850824,[]),(3704392,[(4,0x60301000,0xdb310dbf508bb341214092ca61018816a1ba4223036d82),(4,0x61311101,0x237e6c1731b9412980b15ec54db77314043ffda8033374ad4396df2),(4,0x63331303,0x500a175014c82d11b76d806e07e96c032807a2eab40010adf77e42e7988101a),(4,0x66361606,0x222981906809b014d5d40d6da26dba6e136da14376)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
abbrev c9g10 : List ExplicitEntry := [(3573320,[(4,0x50301000,0x60a1669034507e3129915b0366c00aef4148444db2),(4,0x51311101,0x18a75e96a64cc11e6684b6f54d07f2a4d80307014b6c049da83303fda2a),(4,0x53331303,0x9b666b7f478cdb21471805e1e82443feb014b25a422aa0d8a),(4,0x55351505,0x306ed80a2f58093602927409b28726c0187fb7ed80402e894ca069b6002e37da)]),(3675720,[(4,0x60301000,0xd8041bb18512cd83020c102a6db0141bb6404106d8a),(4,0x61311101,0x48378d1c7d8d768a941b62669b6c88bda3350db6d926dd2),(4,0x63331303,0x1c55d91d40143003d9ffb08000fd7d1b0176e106a6db6c446deb11d1b0169ec12),(4,0x66361606,0x1b4383fb42304e474304444d782671bf44c10400f2b1a80902d72d0130642b840446db1b0daed04a)]),(3774024,[(4,0x60301000,0x36cd709cc9c7e7db0aa02c9c20069b60d80751a0b350344a0c868f6dda),(4,0x61311101,0x1b0818f614c8657b04d078f906c5304437001231a63d0db25300f603c417468d8a),(4,0x63331303,0xd92561ba0b608e0fbb66db45b05435d009b005897b14000e9fc5300fd7b22bb61012),(4,0x66361606,0xa19a0b64300e4abc930cf4030c3455ec511b6c4d90100e94a02ede96d80a187412)]),(3716680,[(4,0x60301000,0x413735940446c2574b3ede650a202d54d6076460664b3fd453982217b9023882885a81a),(4,0x61311101,0x26d818606d5da5221230819b90dbd71000547fe3ac006ca2d1542093e96895300fef43a),(4,0x63331303,0x1400c036c0b0f00d825832ad4308034d7a199ac01b00b5dc85a604a63501270e),(4,0x66361606,0x2002357c0db70f254d414d83be7304a6404fa1a12807029da222362b005b98d19a7cf5e)]),(3585608,[(4,0x50301000,0x286df88004f0fba6e94001277d23ae8d000187ff45883a1fbe6db985381a52),(4,0x51311101,0x100edbec04a6ae43e4d14307d3146d536f4db4421b666db86),(4,0x53331303,0x31202df7ad09da3f4db136ddb2846f20d8c1199b689c00311d1de),(4,0x55351505,0x58364b092774064a19300443d006dbd43a79d0dcdb0cae8f4d5b11f51a10800c8fd9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g10ok : ∀ e ∈ c9g10, c9valid e = true := c9good c9g10
abbrev c9g11 : List ExplicitEntry := [(3688008,[]),(3786312,[]),(3327560,[]),(3670152,[(4,0x60201000,0x6db35b041ffdaa30dbd3608bdb048437a400b11bc14dfac1b300d6876a),(4,0x61211101,0x6c001faf032826742a18a0860c0093bb01440309cfd0db7d24e94980989e019f7bf0608bb60017878de),(4,0x62221202,0x264953348dda0bdaa033d1c2b98a6d93466e530d631cacc3336c5022),(4,0x66261606,0x8db666d8b23c980ca2d1b8600090ef94d90801e17db62cc18f78011d1e4611a779032)]),(3739784,[(4,0x60201000,0x1836f6a0040a2fdbf4c40c784a1a32c000213fe6401280f426fc5a9321ca),(4,0x61211101,0x466f533000709ceb04325802c59b18f2395b60c46cf40a4e8c2d86e00093ba56d89b02b3f432),(4,0x62221202,0x62801db62860e440023ff6e87f9e018c398d800c0fd518662fd7376),(4,0x66261606,0x1300735f336c0328de2a6dcdb09c39e562355402d7b6000a7fdcf6da181472f4a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g11ok : ∀ e ∈ c9g11, c9valid e = true := c9good c9g11
abbrev c9g12 : List ExplicitEntry := [(3838088,[]),(3711112,[(4,0x60201000,0x8d82ab634050c829b00d0e3e4c15161a0b4d89b614f57f307a538700757c29c91e56),(4,0x61211101,0xa18084c3c0c441600a49d128fd7820366004f0fca8196ea0438fe0140fca0a6ccb35cf5c52990dea),(4,0x62221202,0x1143085c7002c9e8f64836dc1036d8a61306c3236c936db936cb800133f9a),(4,0x66261606,0x6c3c106f704a7c874986c00d55f636d801562fb62820c0a746b086a3041edf402)]),(3580040,[(4,0x50201000,0x100025278242c68d9c8017c0f12f2f6189831b73220018f79ab001b8f4a640077d792),(4,0x51211101,0x236c1b6d12684d802058f04f17da4e850d3c03ca6c7a6098f9e36dba),(4,0x52221202,0x16a9cc4d53607ce600162b48301712d0936c1db00217f829030480784e104a),(4,0x55251505,0x6db60a05a8a0db2d8391900c0aaf218b4db04362e41b2)]),(3752072,[]),(3850376,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g12ok : ∀ e ∈ c9g12, c9valid e = true := c9good c9g12
abbrev c9g13 : List ExplicitEntry := [(3736200,[(4,0x60201000,0xcfcb466842e3a0a3800414e936d926db0025fbc080a67a326c06439a2060c4a48bf52),(4,0x61211101,0x4b1a36d81437a91b230469b8024c013f6c098ac37a7a62808c1b23f6a),(4,0x62221202,0x201127ed80bab9ba6c034e1fe3641f6c9990300068d3e9971b9abe61b66500e),(4,0x66261606,0x8c7db46e2d725d81223610034a3d2d886d498bea35d08936c4dca)]),(3834504,[]),(3707528,[(4,0x60201000,0x1b009137c4c4c1a6c122023f750a02002ee77e52807cdb336e5483375dbe885b000fc78a),(4,0x61211101,0xc300999bd5a140ac133a55836d8306001a93e8e6db208a57a297d768e1280037dff201e21e56),(4,0x62221202,0xc304707b00301a3fdaa601b171310d8a0d0ba09e274007b77c131f9d9605118b8739a2),(4,0x66261606,0x20168c9000fd2fb4db6df2506a943048372cdb688027e7d8a)]),(3576456,[(4,0x50201000,0x1000a07f0c1320c3c6aad214013f7b436db2632c9802e1fa249068ae6f52),(4,0x51211101,0xc41dcc870b00204f448de9183f5d846250f39b3d44edd3542b6fb022000869ef1e),(4,0x52221202,0x6cc473ec226800806c9867fade04810c11e966c008bdf6b6d82420dbf6c48a7e102a),(4,0x55251505,0x280876da3241906c3625427342bd824d81779f491027825aa742336db01192)]),(3678856,[(4,0x60201000,0xc312da35543366c41b3db0260124ec3a601c71f436d934567600c919ccedb16),(4,0x61211101,0x82a6fe6ac803998fdbc1000d97d29b6cc98006bbee614b6e8c9b6ce505d0546c10a3165002),(4,0x62221202,0x210da141b6c4b2d4013a099cc7434250a2f7af4f62180217fa1a029567140166c0635fa6ae48673a822),(4,0x66261606,0x621d66c3a39b7e98277fa7adb0421e8675e41926db4362665a376)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g13ok : ∀ e ∈ c9g13, c9valid e = true := c9good c9g13
abbrev c9g14 : List ExplicitEntry := [(3719816,[]),(3818120,[]),(3588744,[]),(3703944,[(4,0x60201000,0x207361b900fce3db2404cded91830128ceea00826af00dabbc9b6f92800577a829b0908ba62),(4,0x61211101,0x1940d04a84d435936cb0087dbdb14c27afb930015e6f74a1b12c1da),(4,0x62221202,0x263fa43c8054ed186c000947e960d9433f893001af7fd300e57b0af9bf5b27a),(4,0x66261606,0x13ff7434536c93600a707c8c4f8346c136c448392642b6752)]),(3572872,[(4,0x50201000,0x827ccc281e261637ea0c60c0a07ee9b6d0c05e7820122362261fd813091f6c7a),(4,0x51211101,0x1b673836c01843f8aa1b229c3c007f74e73160420ec05fb54a000173f93d0311bdbf52),(4,0x52221202,0x25f668e0e45f4668639f017357f26c1d41a7336c014cdf642180833d00f2000ff782600d9b00048bcee),(4,0x55251505,0x403aa7d81804c4d118515a8345036d743498a8c099e6d0d87ebb0002fa7cac0122f900a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g14ok : ∀ e ∈ c9g14, c9valid e = true := c9good c9g14
abbrev c9g15 : List ExplicitEntry := [(3675272,[(4,0x60201000,0xdb65b60c6dcf80c137f4300e3f63d30d73db086415a374066c05707fea86c0039d78a),(4,0x61211101,0x5020106b060812ec80aaa61ce873ef6e0d801db7c111bc30c00a6ff89828f7f90d82527800923a2a),(4,0x62221202,0x4c020df68b0d9a404ca873900903db54d81b644247e78cdc36d82),(4,0x66261606,0x80098fa11296622b7eccc09b0ea14e9b6e4db600215ff4f3200a37d1b26)]),(3744904,[(4,0x60201000,0x1f9bd014354cc8f43cc620feb36c097757e509479bf36d9a6d940c7dd68dea),(4,0x61211101,0x36db7a8a08d401c4cec011816d8e536c4991b1480012e3ec2ad7b56),(4,0x62221202,0x6a3c00994fa2c01faec139b56ae9c4a29736e5251fdbb4e0c7183b1a6db65062da02),(4,0x66261606,0x1b6e9b64901265f2034c19cdf626db2360012c7a3286000ff5f636db61ef77fa5e)]),(3843208,[]),(3687560,[]),(3327112,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g15ok : ∀ e ∈ c9g15, c9valid e = true := c9good c9g15
abbrev c9g16 : List ExplicitEntry := [(3671688,[]),(3769992,[]),(3741320,[]),(3839624,[]),(3712648,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g16ok : ∀ e ∈ c9g16, c9valid e = true := c9good c9g16
abbrev c9g17 : List ExplicitEntry := [(3581576,[]),(3683976,[]),(3782280,[]),(3753608,[]),(3851912,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g17ok : ∀ e ∈ c9g17, c9valid e = true := c9good c9g17
set_option maxRecDepth 50000 in
def c9rows : List ExplicitEntry := ((((c9g0 ++ c9g1) ++ (c9g2 ++ c9g3)) ++ ((c9g4 ++ c9g5) ++ (c9g6 ++ (c9g7 ++ c9g8)))) ++ (((c9g9 ++ c9g10) ++ (c9g11 ++ c9g12)) ++ ((c9g13 ++ c9g14) ++ (c9g15 ++ (c9g16 ++ c9g17)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 17)
    (selected : c9mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0)
    (hrange : 4540200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=8) (cut:=7) (depth:=2)
    (prefMode:=c9pref) (by decide) c9rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c9g0ok c9g1ok) (goodAppend c9g2ok c9g3ok)) (goodAppend (goodAppend c9g4ok c9g5ok) (goodAppend c9g6ok (goodAppend c9g7ok c9g8ok)))) (goodAppend (goodAppend (goodAppend c9g9ok c9g10ok) (goodAppend c9g11ok c9g12ok)) (goodAppend (goodAppend c9g13ok c9g14ok) (goodAppend c9g15ok (goodAppend c9g16ok c9g17ok))))) hp hl selected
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
def c10pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (4540200 ≤ (Nat.ofDigits 10 t)))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(3670016,[(4,0x680080960900,0x30efdb706c00260f78943e30a207000a3697f9203093506f16c4e94501f4e6c4269fbd8b6da4df27c0000329f26),(4,0x966906980880,0x30626e8cd3556600077bd1f162008f33450b9be00e80fbe6b06032621f7360012a7b7ac411b4f005ae5a4204bde008eed2f16),(4,0x986886686086,0x3004c770000d10f748602def00098cd41d4dd9b1f7e660002f9e8e48a3446110f1d0d9b008fe600031068060400000e35fea),(4,0x907707607007,0x343e02d3507485199fa15840000a1c7c8581b248db626c01337b0000407fd6509b0000b76bf33018138f16),(4,0x967767667067,0x9b6f08c0f0006f3f74db0011147811a86da2640fe894d8179adc7d985e179b310b300b579a9e090ab1a822),(4,0x977777677077,0x140005d5ee1629937282d9237b991b000098ff890010b7b6d84406c0006d0ffca06a3e02f6c478b20731b856bb5026),(4,0x887787687087,0x403229b042301e2613c98d8ef000617c0000c7bed61a5dc0073ed817288e6dc298003fbfeed2360edb0c0022d670821b6d8404a90b8000b5bb066)]),(3850240,[(4,0x600500400000,0x20e1be006e0e00008874f1800a5bf45b9b6edb6c007247dd36db830c0585ba3254458be3800169e8dc9a2),(4,0x640540440040,0x1433772660004f7f41ab01aeb6ce8a718bee8d0db1970b1a83a61438bc000663f01c00581f8003213f3536d07279800af89d7fa),(4,0x650550450050,0x136024d59f34080de26c81c2980055bef20ca300c10cf8bc7dbc0018dbd96424c0c3180080fc85ac184d693c00006dffae),(4,0x660560460060,0x136070000ca8f786db0001d73d826304ec00527b1e980ae7b0c9b6150825b08053f53e6d936db08c00265bd5e),(4,0x604504404004,0x6d80a2f6e877d802177bf62005766c3c4436c2281ffd189b01e78b3fafb6017ba3e2a425979ae000133721060055dedaa),(4,0x644544444044,0xa80a18981ad43ec19b6000690f54da06e99538410cd844f473f8b21b1e9ee435535943b000cbbb00600cce7db2),(4,0x654554454054,0xc03527b0072394e40266977d00bc86c14b37c0004143281d9b60002b77d12180b24aefb3141b9b6dba),(4,0x664564464064,0x36000449edb52b96055db0dda050ef801ffaffa11b862225cdc11816147ed16c35707ecd40120fdda),(4,0x605505405005,0x469cc002033fa61fa3200003407a336cd4c00131fbe73603afdf000016af908dba7b61000cd58f5075b6d82),(4,0x645545445045,0x2600122f808051cf6298194fb336c001e4de2c218002c9fa36c0507fa01f230d38a6d033987ef2c005c77a316),(4,0x655555455055,0x506c1f8672e8b5b6c0155db9e0a6c593791e84d84818047fa033643d0a18d00db6ede9b6db1907683ba7a12),(4,0x665565465065,0x280030f93c8d80680e80cdb708000c61e89b6ccaddb000efd2ec30db646b3ec00237aba2de6560ae826810dda),(4,0x606506406006,0x61e6d900011b57bbed80004fde4c8563803c6bb0d8d344c287e0044990c8d800637fc310bfa00061c7e340041bede2),(4,0x646546446046,0x1b602e519fe13294eabca0d66db382f8e8736c039d3dff6202b516002669a4a604f16761d10964370699b20dae2bec5a),(4,0x656556456056,0xc1499e000ece7d49800d5cf649a18c719940a50208e73bbd119b60013bff83600cacfc3c430f9ef3e8230015c877fa),(4,0x666566466066,0x8d8000860f2580e8730000c57a098c3090ae180003e56a105836db6794e62933444b6a00001677fb536002e4ffc428e86d92)]),(3671552,[(4,0x900600300000,0x43bb464dc517638001f3e8ec9a384d3f80002777ec9b0081ec3e2a400af3800a37a21ba00b00665e41b17cc204317a812),(4,0x930630330030,0x6db6117311f42ac86cdad4e0001083484c0c28bc00054cba20d80546b8000768d398fc6437100037fffb203fa7001f0f433283002a61fba),(4,0x960660360060,0x236db726c00294bf6e98477c86c6d926c008ffd8346d8000378bd9db00758c0007e361cd77a05e),(4,0x880680380080,0x182ad8c00100b21c88c0b3860fe2cdcc8eab05d41130005873e0cd80aaa5b7c59060002bafc930dcdcc0000821e0c86c1f523b86a),(4,0x903603303003,0x85b9803b81a871cd0485b000b70fa01209797001a03a15502bf74e72900d56d7fe53a739402ad3f7e4153068d1e0000837dcd80224f00001fdf9a),(4,0x933633333033,0x41224f001025c802db40912402fe5180031afd8c5b01193f00008a5a322b3fa36a90a00007ecf74db6c9f365d6230026725a52),(4,0x963663363063,0x628670026ad1eb300740c7f769a1c3319d6a06b0a0a0ec1b164db574600bab37d11182c8dc2),(4,0x883683383083,0xd8043e18000ee7f2002010668f5cdbe7b6dbb884da2c5a77e001db3e8900a8bb0f0591601e368da2),(4,0x906606306006,0x182d53001a3f50226c10860004aafc305fa78005712fc999449da00098471ec4459000cb4bdd3e40c1e6c001d7fba316c0025c78a),(4,0x936636336036,0x20671e007a1d189b6c0002a89f690063aba04d8001e0f7eb2815967800e0a350132003721afd9e6db64d01f6fe400007a1f46),(4,0x966666366066,0x14100043b6ffcdb0036cc1e28573d418a43029f9f76cd8e33eec20a0c001028f24dc94e0f0040deda43400135bdbc6),(4,0x886686386086,0xc59bc8107f7ede26ccfb7ed1aa86013a0fafb668b55a18001b8fa3c430483910fe26db76200019537b2),(4,0x707607307007,0x6db20e27a1b34d800819bea90c2358f6000103fd168bc6d419249dcdc2600fbdc00076ad43590010cddf62e),(4,0x737637337037,0x6c32199bbba3d208fc4f76960c608beb43360520cb3f372f4180ab1680280024a07d9b206002381ffa4c09ff9c2),(4,0x767667367067,0x183d0e0052bc207e61be7c02a33bfa936c00232a7e046d8d0c8a7e889135300126bd4253621087c000b3a7a32d472000341c00027efb6),(4,0x777677377077,0x640980490b5081836d826c0d7c2b9076d80196743483941800ca74869800033ff66a16789800a8fe8567311a3760ee)]),(3769856,[(4,0x900600300000,0x5036c4cc08ba869811ff80082c78337814d66c000101e9a60eab46fd36ce41b41ec3cdb005fdf7e9b01af640f76db16),(4,0x930630330030,0x1e6dcdbd36d8000afcbe1362c16c007e168ca303c9fdab280000b23f2466f64e9c91ff300cbb980003ac61019b608ad4c00095f8400e),(4,0x960660360060,0x309a9e00f100ffac000653e0cd40c58f18400b9a0cda1e6095c6e0001e2fbf0887d8979603b00c43017279a1ba00a5a8da42),(4,0x880680380080,0xf25807c9d00000b7cf5720c00215fe56131fb6d89af34600a62e9ecc435f8003b61f534021e8380002fa7204f884ba0056aaea14db007e3db96),(4,0x903603303003,0x503481ecac343fd82b603c29a136d800641f236c01e079f8a6d80006277918a2ecd1b14c300e90fec060c003727ba),(4,0x933633333033,0xdb004e0684b1541a0b260003f0f0732ce8c0006731e8c803c9b0003c9660e96003dae8f621c28bb1d1cc135780145d8f82),(4,0x963663363063,0x60c00092bec48094c7314db6264a9cc00badb70a49bb681894f314460011b97f982d6f4192),(4,0x883683383083,0xdb6e446cbfcebc00032dd41d1010afeda1d0cb94916c0a506c7a12e000dd3d0a20493d8014b1a873fcc0549f0001172f872c57b2c37505a85a),(4,0x906606306006,0x3600da2e000350f7095b00072efc74db68edb60c4800005e83e505aed8150251f00205bfc9500012efda2),(4,0x936636336036,0x1b6c000ce99e89b6dca4cd346d4db00eba45fe9b6db868b1e1f3076f3440362f0000907a591b96),(4,0x966666366066,0x60baa1ec480ab3c005b3a3a6d0269c869025d9c0244da32d4f45a000016af8bec281f74815302296a0c961183b0008f7745a),(4,0x886686386086,0x1c09e82a90282a21c062b4dd855b6dc26c00ee27b1b000dc8f36637c7d28d8586956c22),(4,0x707607307007,0xc109ce00201ba1221807cef00027b370b4c400011ebe560460881fc07bf7b00006077c0861014cccf80010ce7216e6d85b7cf0005a5fe4045060005a13f4e),(4,0x737637337037,0x6c021c4fe0628a8b0006946e10e2fabedf9e2197da1350009c0bf1840db8764bb380135ba21b6003daf46),(4,0x767667367067,0x46c452641b02a0719fd8000f3bc9204b11e000253e5022c049de003c063f9423df002d3e868440c037e000ebfdd0a8c2e600a17905521434810c5f982),(4,0x777677377077,0xd805c4f6e898fa30000112793cdca5d6b0009ebe10126002c777f04ca0d120ce024ee868e6099bc012034ffb8408928600128ec5a)]),(3683840,[(4,0x900600300000,0x241800032af7581937b0000f4df8b3203b027c000b97f50436f98a04c30b2de0019568de331b4ae0077afa056d80443a316),(4,0x930630330030,0x30d409a0600dcae7b3f10c9a80f609a374030348c00014bec323f19017aefcc53060697345fa832101cc7300052fb04d81951bd92),(4,0x960660360060,0x6db6c646e1cd855dcf00013d9e2983002f73bf144000aedeec65bcdb3c400914e8344100bbc13e806),(4,0x880680380080,0x4db9187407abd4e8054360000e13f126f11831fe1dcdd836cd1a28861d8c8f000083cc2014430001337d8a),(4,0x903603303003,0x1805b6f41980ebf74126d16013ee803600b4fda270d0eebd0282010f0001c7fa308501bb81f20cc21936817462),(4,0x933633333033,0x891f003dfe1069b6f1241b6d56db6ca6c6b7b07a05b6db7a9b6da9b60145d8f82),(4,0x963663363063,0x80040c70001773a11906d85b9e400000da7f936114db800007e1e4617d9d405360c53ac80001cafd136c7d681c00030fd4216225fc00a20696e),(4,0x883683383083,0x237ea41009c8c300001fde41d6227fb6046c1fa66ca034db68cdb5610c0856fb851b000293f46),(4,0x906606306006,0x199bcb40008357f76800a4637f550c00070dfe4d00001727f49b6d080299274133603001a808e5d81053600012eb78a),(4,0x936636336036,0x340db0000c73f86046d70004eba629b0004c5cf86c2dbe8000cbe7d3935a7d730000c8ae8b2285a36cf32300004f7f908c429f2838473f472),(4,0x966666366066,0x5011a77b0000bf9f47147c30017d3b034a18a4306c00ee989802343c0028d5e66d80000a17c536d8000ec3f4f34eaff452),(4,0x886686386086,0x800e80fff319c7e04e110e8c9b0074c1c00009abc8d86572ae57403f305fdf000c61e46db84db6640851f400008b6fe2),(4,0x707607307007,0x18a1df4662e27001ea823c928176f3800a8fd8366023f3df24d80ad1b000155e86edb6d933625dd336c71127983000abd4fe6),(4,0x737637337037,0xc4302604bf0600040cb63d310b32747ba2db2ea57005b85e101bd3004937425806d77a3536db0013b37ba57dfc0ab45ba32),(4,0x767667367067,0x86005fa7800028ebcc9b3443259378008f7f9830e59edbd4b647b0d92db669b01115e8b5002de73da2),(4,0x777677377077,0x10009a6fb936c1cc4541fb60ee2e9b5800559f20c982b9b9ba43119a5800732ba29236dc98143a608ca229389a80a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(3782144,[(4,0x900600300000,0x4113c02d97fa281d5b5f6cd8430003a1f89b00a82ff926c8031cd4e62b6d890faaf45250066f3001997d103bcd86c8a481dc83a),(4,0x930630330030,0x30373dd8410b32003113d1dc807075a80983b6f00326700006edd405248f36c10a2bc0131dc0004607c9e6c027dba24a1db0133f68df2),(4,0x960660360060,0x130400afb2186cd41b30c002dfc876e810a4e788a00633b47f98366e000055de0c430001d75f060f31e001ea7456),(4,0x880680380080,0x1856eaf3411bc661b6003821f663dbbc00768e00001067ea2f81a000089cf63616fd93daff36d802093fe26d82),(4,0x903603303003,0x1005a5f8000429f2620174368e50c00062ff136d801b1ac000256bcd9b84353d8003fe1dc10d0619ddcb5007305e8bc003f14d1041c0de),(4,0x933633333033,0x3682b3b44118017e180005abecb6c0060fcbe66490ae862e606c5580016536156c0779d7e2cd803c2e1042600122eef6ae),(4,0x963663363063,0x980729cfc8c8284a54fa05498075d73e845ff00320e864d8607d3a18a3c1f00010ed7c59b6dc16cf30001fbaf92),(4,0x883683383083,0x572f00509983236d802a8578a85a7f3550c98ef7425941a286d92202962f433580c31800545e8c6),(4,0x906606306006,0xc0653ce0374e018e7000293d804103005e86f0646cfe4913f61e9b6da26cd362ce7317206ca0d92),(4,0x936636336036,0x541780a24ae425c9ba1a3b4c528f2189841a744a236a90dbb64c7e00583e000222e17138aec13e),(4,0x966666366066,0x500483f74ea9fb00cf2e90122c0f8009ca7f1a3049ea700019bce4392a03000943f450011ef800284c000083350673986bf75b0621800e97d92),(4,0x886686386086,0x8c0d22b1fc5a0078fb80001a77926d02215bba319b6cd436490c0e033c00041efe0982d6d1918085147ba),(4,0x707607307007,0x186822d63300003c6e401b66916720000422fe6c4300e8b0009179d84000c25bed07f72828432181f5d5f484d8380ba80aa192),(4,0x737637337037,0xa19afb47000aeb4e8e4d80017d5fb336db130600c5d04941811478df046003d77c5a600457df0886219d3f1a22),(4,0x767667367067,0x1b005d760005896a0410a3a80000968f043f1ce1b6083ce6e8ec0b80298fd12db62d36ce383fbd14d884bb780017076d022),(4,0x777677377077,0xc60d5d0c87d7be00007bbc82a6029609fc9b6db6d1086001426000133f8196e3b470c8d815b027e491b26)]),(3851776,[]),(3571840,[(4,0x900500200000,0x8026ea57fcc2a678013f13c9370955ce00108a6a04e41b00032b7f6a60600af3b809813b3c001afbf6986c228c0adec608bbd8a),(4,0x920520220020,0x8706d8336013578000b03f8db60003b6fa736101cba61a591167364fa80392a5ed936dd2),(4,0x950550250050,0x12437a69cc193698c056a0ccc47cb6000b6ce8c303f33001c81ca9b6000366fc4c00cdce000903bd2146c00567b998206d82),(4,0x880580280080,0x33559e00a35718606d80005b4fc246c089a253ea6d809ca727334d408419e001319a823704e905e2ca2e4726d88c002ed0ff66),(4,0x902502202002,0x6db94800013c7c1cc13068d9c59c9c0022ac000103f0a288e600126bf16db6c510db80d3985a1a6b03431a7f5bdee),(4,0x922522222022,0x6c01564ffa538f90c000493e8ac19400eebd872106c02513dc0ecc8256e6d818866cda536456),(4,0x952552252052,0x28371dba2600247a3c6089fe8038749e84a3335cc0007927fa6d81464a7ec9b1d746788c300013afe084c2c86c0cac9d8021c5d41ba6),(4,0x882582282082,0x3781a85d800072d6c0b4180f8632406e9b60003c03dd0800663a5f962aa700adfffdba5b14bb08e84db0001201fa2c101f8001727da),(4,0x905505205005,0x23600391cef9356bc643b66811851e0001c8bc8d0d8f87cefa881f4a4c5a0e9d8336dda6c1364629e092000915180004b070a),(4,0x925525225025,0x2801fdf8007acf665001eea3b523789b6dd360aaf377feb6db366f13f2cc0043ade82686dda),(4,0x955555255055,0x299e0222c86dab6d80009ffdd91b000368fb74b000b4a44f244022769ed92c0ab5e0004bf7ca60f4927b450c507593a02),(4,0x885585285085,0x3447c00eaef52af7016811ed822010062d7e2d436c9b009073800028e790c826016d0e6cf8c369a26916b00b103056),(4,0x707507207007,0x427cc84300040fff26d116a572e8ea1d0364506d3b922df78c09c0294ec628000018afaa84300a1800645742),(4,0x727527227027,0x201058f666d839c5733004529a36c15000142f9243a5c69804edadf64d01c54cfa40afb03527a193e),(4,0x757557257057,0x69fd800340cfe20eb56005446000107bb009947a1a18d3ec86c99886dd1a8266134fc00ab2c00011dfb53549c0096321f2),(4,0x777577277077,0xd00056da7eac8c9f80074f8000260ed7a6504bae139f1bdb1b2deacc25460d4127dcdc80207ed79b000b2dfba820dd79ba)]),(3743872,[(4,0x900600200000,0xc001d4dbc8db6ed847fa30330c3d1b6498003694be48001b8fc1886d80009ef7d8436024f10792),(4,0x920620220020,0x25c730a827647a9b1a6b37cd12005cb800221d1523a700399b3fd9b00260dc10c04a1e7a9b60058ae1236d82),(4,0x960660260060,0x104654963e03263a003828bc991a7828dcf00017f5fa49a49817204981079e000b57d2c22f68da310db736530c3000704d5011e),(4,0x880680280080,0x1982486002589fb48c0c37e0006fdc48896f6db84d8047513d1a6069cbf00002a5fea6c0110935e06dba),(4,0x902602202002,0x98ddc573666c00518f95b60043b679a3feb801b7bad941b6c599ac7001533a137023df580018fbf32d801b85f9a),(4,0x922622222022,0x1d4742396d17521f434001f50afe26cc5a373e620006c77dd21185646d80014e06612a1b0074317793180031b9fecf626c609f6076),(4,0x962662262062,0x367cf31c46d81be8fd0d941615801f37449ca2ec760d9b6db6d16ca0e3f000254ee69b00e5e60006f3e8223a03e6),(4,0x882682282082,0x4828000b39af6364081c4c1b08e50be01f8e6c6c002a2fda6db74d81f3720e5e4c005713f29ab6),(4,0x906606206006,0x6da666c0862d3ef928502c77783d1eb8d60704d87a9826c0c0036bb941a9b6e1c257e80003187a88600466fb36),(4,0x926626226026,0x8087fc0007cfec54002234f93301931e003b59cf1b6db662236ed9c005c2fe9ed8350071ff471a1fe6e6e8db000428b7ca),(4,0x966666266066,0x266f4002c0c07fc7f46000b4dde88263e6001110f30c18011f5ec9362d03b000eede41b8a50f6c00294eff6418ba1cb6d12),(4,0x886686286086,0x3660dbd80010975ac035c7000204e166c00049af92d47001372600005a7f08a0006b27ccc4807e7e68dd16a9a130b025f6dfa),(4,0x707607207007,0x1e1b9ede16d8238c05ff4d800249f53600a355e0986129e6ae8315b446407eee004b7f3ae240fd800428f12),(4,0x727627227027,0x6c084aa03e121b666df8843848a46849b567a1cd99b60091adf67cdb78ce27e6000f4878a),(4,0x767667267067,0x69800049afe10cd8d9ce0000cc7c29b807a0cf1a1b15b9b3115ee60000216f2344f3f0e000c7fdc6b6039a56000222bc49b001a7eff8be),(4,0x777677277077,0x14626c36e2802d7ba3d9337c86d2029f63d6db42d0baee8536e1214b9f24041a780033247d0685f12)]),(3842176,[(4,0x600500200000,0x4003247bb811b7f326d8000578f73235069ab280061be9fd11828a2e000ac1dc88d82c0285e816),(4,0x620520220020,0x1b60907cbacc0c018c1b7040717f00080fd839000c31800079ff0db5491408802313df82),(4,0x650550250050,0x30c9f69d7f886036524fe260ac1800be7b9cc4079636000201f3054d800118fb91b0dd09c0017fad8a650d94a41fc0000f17b8a00d03f0a),(4,0x660560260060,0x6c0690bc00056ce62303c000c5f7fa438ff6dcb6d80085fe69b62c815d7e006c0e54581c8000347fc092019f757c842),(4,0x602502202002,0x186959c00991fb1257d180303b0000f6b61de9b0a188fd91b001c7479a607a7fda2d99a8130002f0e96a235361e3b6f12),(4,0x622522222022,0xda80d098c0012b5cea814d00001003f0e6c0ca421d62bc7b000f4ffc8a009f7edb9b6c1571a89e8c8822c35eed26da2),(4,0x652552252052,0x208d3f00210fc08c0012ed7a2c25ee60a7b3cdd11393cd24e6001cb7d0ed3075227c28d1fb0dea),(4,0x662562262062,0x802f0ee06183000a1947926158390c046c0006c3f1443533d3000905d450c826f82c0084753b111801168af8adb3012471c000c5f9802),(4,0x605505205005,0x6c09008e7cd99ada1c003e037014281b3201f8d8629b0075bf64b6001863d83e8c10fd4dc460129af0a),(4,0x625525225025,0x36df2416116f913007fef6418f73864621609dca0a00054bf000946743c8c04e44a5e86cab6be8f6),(4,0x655555255055,0x2050bf00006a67eca001e18bde3c1faf00c32fb22800c8e67cb26667fa5d10a300251d1df2275a80001c19e46d92),(4,0x665565265065,0xdb7a6c0039c3d950d812567e448db3456db94c00045dee5e6e821ecbe0001fad2185b860070ed1d2),(4,0x606506206006,0x1082667fd60d48db1b72baa76b360033b57c08001329fc4d007eb3c002f7d90dd601d16602c50001abebc910db06),(4,0x626526226026,0xd8093ef7c61d6639bb48c0c4fb3fe10c0066fef2661b25b5847cc001fbce14d80262600045ded96c02b3fb70e),(4,0x656556256056,0x6d7840116de74d80c4430001c6b8cc25c8f000254e689b61f59f8d80183602e225fda6c00594f336011d7800106f6a),(4,0x666566266066,0x4600ddc5ee980129eff446027e106f54fb1bc0001277b27ca0c00d1fc42300e748df8b360dab4c0010a9791c555d1b66)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(3686528,[(4,0x600400200000,0x30468cd43c70005c279a40082cbd56c11964efa26e302209de050d70a4760df230c3bf60000491f31709cdb2),(4,0x620420220020,0x99ca4ee79501d564314d801e919f9a807237b74db00009c9f35d8980f31cddf10c5664d9fecb6d92),(4,0x640440240040,0xa1b034f4bf60228e7b03773f0001dd7c2e6a05b5780e8d29ff366814d9e04db65904fee6046d8002b6ff4f24080af47626c00a75f9a),(4,0x660460260060,0x6c01073f6dcc041069f65b021ab27fa26db68a4801f111b0024ed864f984d6f6000517ecdb607a18af64e),(4,0x602402202002,0x1b601997e86260773e004759f8a203a8abafe8d69815cf000493b0ddf986d7599e00358c6c3bdb6edd089efc4b6c02118afea),(4,0x622422222022,0xa00e327ed1e409739ccd8867bca5d743300a3d5800f67781309932c0007f7281a8a0c002df3dbb30c08e0031bf60d982ba3ed82),(4,0x642442242042,0x3745cf98a07218000595ea99911b30f28c2600bd2e43a7301781e00074872201b30cc1eb236c4138fddfc86c012a07b96),(4,0x662462262062,0x6079ef0006cdd08db68284700066d71b08024a970001d33e02001397dfc4c1d87d1a46db148c0260d8836048859c0e),(4,0x604404204004,0x4d1a0875d3d8550dbd4d862c9e8fcdb00d5ee7e5232898d772d800676fbd4c1c000027bff21ecaf72),(4,0x624424224024,0xdb542060001d4be0a6db666c00637e00006c5f2ca0d8006e4f01400b7d70009f4b9536c001e7fa32fcfcda2),(4,0x644444244044,0x2885b36d800118db064dba906d96e93b0008693cc08db6db74e46dbbcc012289e29b6000313bd04c7edb6e1e),(4,0x664464264064,0x1001e34d7c8423619681e430530001c13dcdb0067a6f97304aaf000128fe08c140e22c00604f353606723f446),(4,0x606406206006,0x6d8034b2f6ce407c360072ee60a6d807960e60c713f05b0005989d6c4005141f74c21a8c283982a46c16945dec8400bac47ba),(4,0x626426226026,0x26db00005aef318360000d5bc526d9a6f536c0433315e46d343e5f8990054e37f36a95bd1e2),(4,0x646446246046,0x1e034b2f9d59fcc00e2679a10c4dbd30003afbac40007e778a140dcc0166f8000ac1c6cc142bb8601a0746b8002c4b91e),(4,0x666466266066,0x1b6d941697c000fdafa48c00a0df236db04dcd89d3b756a1498004cfe0000a85fd66c331293f724283402e89a07fa)]),(3326080,[(4,0x500400200000,0x6d872f56d89215ad1b959c2446f19b0010670000963dc46072c715fac9816f73fefde397d8031739da),(4,0x520420220020,0x46d80001977c8bb07006e827aa6c017a8bec56c8d5369dde7b0c8d801e6be00004b1e49b600971ffd8c0327742),(4,0x540440240040,0x36c02e1665f2a15b06dd874db60001981e4c8600dd3ee150db00007fcf9234f7374a6010b1800109f29b001be9d78a),(4,0x550450250050,0x533f41b336019c9bd9300a05bde46d83476fc00018be82c1a1780092f80005ade6d1860947526c095b1ec16c003b9af66),(4,0x502402202002,0x9b05eb0e5d04b020df6e59300188fab6063dedb248dba5b0071321fa9b601b59edc3000c1573a),(4,0x522422222022,0xdb0000b93e5ed2a6250ec006edc000142784800949ec9904313047fefd3600f87db748a9e51e16),(4,0x542442242042,0x87718021d7b0840195007cbc27be4370801588f337c6c5d180073f7e4d807a0e7d10e09f00f9a570a805387a02),(4,0x552452252052,0x6db10ba628e44a372180060dfb74db68a002db7d8a46be64ce00018dfc06a089d073260709edbbb6d8d1627fa1c2),(4,0x504404204004,0x9b070e53d1bfcd9948ed6c2220041efb3086db264deecc1b2821b85b9191a0026f70e26c3e370022fe00016af4a),(4,0x524424224024,0x26c013469ff260670de0002f4bc8f960c00cac1f436c392204eb788c30cee73017a013ebdb448003307f88bfbedd2),(4,0x544444244044,0x60db3360017b9eccdb131636d8002166a049891ed800842c20682000855cfd1c294d1b010d82),(4,0x554454254054,0x10c0092fff66db36d826ad1b9320d39cdf416a01556e0008935057b00241b8de45dedb00000fefe2d366),(4,0x505405205005,0x18ece68d96c095cdcbd926db20258f6011e10cf5492bc0001e99f907eba8317c9b6e6a0f9173ef6),(4,0x525425225025,0xe3f80ce3cabcc565a0010d0fe0941cf16dcc1828be009a49f8a2d3c87ab088740005c6ff1e9b64c064064fda2),(4,0x545445245045,0x1b6c000052fe09b6e9b00117678182aa7800a9bbec59808b4c001647d82400a46f6f5fb20006eb13c9d40001c8de4e),(4,0x555455255055,0x1b0001eade02019e178005e57eacc0b97daaa0147abda21756c36230e9f4d8007ba9ece2316)]),(3736704,[(4,0x900600200000,0xc00dd3ec000102be86db7086ef30b4c42a8c117e032304800b334436c052cec000a03b081de906db74a618b40b71d14e),(4,0x920620220020,0x8017f6e74300050e0bf24c298601473000131f4798110f70000d77991001c7fb0506e400906fc0001c4f9007c46c564d96f7032),(4,0x960660260060,0x601a160019e702606d826402e5c0e86220018f70faa4cb80bc1c0886dd242800253b37f258df40cba6a732),(4,0x880680280080,0x608da1b70880105873f1db6f539b6bfedf34926d5f300cb380059fe736017ce0012774a),(4,0x902602202002,0x303a12f360c1b4600040d7f266d802b5da7d591b001fbd579a6dbf0955a8326443d0c00047e1e846c001fbcf56),(4,0x922622222022,0x30da125a72000b7eff2b6002dff0000e8c799372930250e80b0067bf1e4c000b705f8f16b0e0001907d2),(4,0x962662262062,0x101ea9759b68c8c0c1d3464981f31aeaa2cd0108609725e7e923dd80315b0000b036399b4030edf000146fd40d2f76a000412b7e2),(4,0x882682282082,0x200b4ff000207d2096db002d893c530293560011bb0000203d8f23a610ffa00000bddfa6c023e742280000ccbc8c1a4370a),(4,0x906606206006,0x6c1400f42ffb6004ea7bec8a0c046c0003f7df2880d9f680fe61f35737661817a2f00003617e3b51c0b279d2),(4,0x926626226026,0x8180b4ce3ff08c4ef2db00002c9e866dcc8e2a03fb14d3d7c8018b375f926d43b5b600b694f64cc161c300028ad8511f2),(4,0x966666266066,0x860101b70000b84e4501a7aded11180001527c8d8e4dbfad201997c20b36004cc07c323600abae96b605b91cf06),(4,0x886686286086,0xcd7e40001d1600004a3e21002a96bd82284e6dbb60768c00449b10986e07d0c8208f06d01cc949f0384a36bd0d07073379d2),(4,0x707607207007,0x240b53560001aa7dc6c001faf674d800e13f85b6ae565db80873ec02bbd409cd8150b9b86606136c7ba),(4,0x727627227027,0x460538fa3e4db00bebb9511be36099a4e8f679b4480c7ec002e4f5034800202b7f02e5f600152479a),(4,0x767667267067,0x6d82c50c741520be0024fa7c936c001047c5f98003b857fab404cda58436688790455b918010a42ec236c37abed92),(4,0x777677277077,0x50d802c0f95f9409f6e564889d60666c00449fb14db00004cde86c908f0061f7000046de14db0bdd6f8000363769b0eee1a2a)]),(3835008,[(4,0x600500200000,0x3180002307c946806f80300004ece34d80467abd8840042b37027f9b4d8930006ca7fc723600049078360818a),(4,0x620520220020,0x980076dfe402271e7dd3e308f6f5d8b483565f3be0b4f800b53bc8d8031dfb6af100833d8008acf6a6db000131f9a),(4,0x650550250050,0x800122fe9b789b0c2b13000275e85b6d5360665e01b820fb36d983b92dd6a22e2f9ee83580142fbb6),(4,0x660560260060,0xc03416fe0a329c00419f68930089070001742d84300c95ee19a6660faff8000cc7eaf0469ecb1a4b93b00617cf3dc2),(4,0x602502202002,0x8c19f49d1c900019edee93ebad19a400227e000683981bcc2f1ce769364f006c19e2cdb319a4e385b6d88ee1be86),(4,0x622522222022,0x30087a600049f660091b349b6d88afda00007a9f7446dfada01a0b9a83b52b118a),(4,0x652552252052,0x360c08e00110e8dd2503605fa1e0ff71293466220005150fb2446d48c00b3b0f824f0600882f9aa),(4,0x662562262062,0x86d9762d3a31e04b3ff9823000a1d7b466db76812d43bd1065b333980336004227d4da00770872a),(4,0x605505205005,0x3a06fc4e002fe372a6c207e59a43280929e706db6acdba5a718f001c2f000069eed4436fc89f9b25fe733f2be),(4,0x625525225025,0x18000ff3f7a6d0721c74304d9a8eff0001bdf736a1d41cc5e86c4c1f000284f443f1a00001733f902d5d1d2),(4,0x655555255055,0x9b6226f436de3c309735410d15f62886c004cdec1836ad36c00166ffab6c0000623fae),(4,0x665565265065,0x6c01578bc8c1bf2e000d55c29386bd0c8506851c7fe84815d20c60c9086c003d2ffa36d92),(4,0x606506206006,0x991ba5c9e6000241bfd0800f25a1b28000ca2f62e6217f67bc8325b6e92779e826a1a2),(4,0x626526226026,0x12049c130003ea1d06db26581b03b98da84159180aedd0c94f05733b800019974a6c321701ce980cf7c831308b1f070849dfb2),(4,0x656556256056,0x6b27b60b177b3a8364a1973e2c5c819b298bf3506e8436c988008278001b66b05a46d80e609d208017bb406),(4,0x666566266066,0xa000b4efc260032df0002b97f2081a32d5600077d6610c836008b40fc1f9b4ec430591c3e26a04d4cc0d8191fb000aef7ea)]),(3679360,[(4,0x900600200000,0x11b087cebc051f5983249b000062df64c3669b7e6db16d0fc7e44c1247d81b6d8a),(4,0x920620220020,0x9b780801e0780190721aa483089c01e7374073c81ccd945dc01c26c35480045cb0000cb5e4cdb666c0145d8fc2),(4,0x960660260060,0x8c0011278a618251a0c0000df7a9109ea0031e0e86cca18a10037ddde6b032273669b6f9400a5960001da3426),(4,0x880680280080,0x3c0f80024a7ccc89d78006cdfccc30334f90fd9803c2e829b64899e3005caf00004c1a12228d203890c002a1be16),(4,0x902602202002,0x360073bdbf823631390aec44100008c0f073001902793c1e370001457bb0b67800152cf8a2180128ea006c00013ff92),(4,0x922622222022,0x37400bcd977b436ddcf10ae5c853bbf0027d8bf4fcc880f44600043c7e282617720612c0105321bd6),(4,0x962662262062,0x36843b7f06c10d770270e000159fe532783e6f8d03808c73741b36fc592746d5340d800070dfe56c01517dc2),(4,0x882682282082,0x50d800030bf8582a668000163fb466db25c612692a14137800a93dccd8014a9799a666c652f68dc60218a),(4,0x906606206006,0x80911f70987d98aebf530738734086db45436ecc300477f70e5836de11801cb5f82),(4,0x926626226026,0x261349cd88edc7001e5057f191355b6c852fe0179f8002687a13000fa87aa3060db7434726222ce00003737aa),(4,0x966666266066,0x236c3588f61846d9bb30f5436cdc736700748743db005c9eb4200836bfe8a180193df06),(4,0x886686286086,0x1b68fe0e006df068c44bdc0042479336db886001768f9a981b0000bddf26d82758eb494d80905e0002693fd3081ff6d8a),(4,0x707607207007,0x8c087ac7807add002dd4d7f6980bec7c005ec49e26db709910079e9b6ed36db13294567700043e5ea6),(4,0x727627227027,0x900026b7b96db1ae04ce4364d801bd45e260041cfbf7367d8bcc002488b619b21336773ce002e3660e4f53ff7481e2),(4,0x767667267067,0xdb65830bea0c931489e8000085de260a0d51fec8000088bd140049ef79a6db6dddb00028e5fca),(4,0x777677277077,0x3035cf6c4145ec326236c860c03080cf268a87ec0043f79943729000d8bc00020d3e9db000da52f26)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(3818624,[(4,0x600400200000,0x3132dcdcb60782f800dc42bf131347f00229180001e37a360a42700075bea5360004f4af3511780ea346ae6269f90000599e430602550fdca),(4,0x620420220020,0xd81d41e0000a13d5600529ec001dc878a636848f76300d63f23504bac7b60000623fec1fdcc054821a37a000768e3ec832e2f0004286fa6),(4,0x640440240040,0x11a73644d80001da3f1e613aad40000060de46c2b3e9ef7900b24f80148db7d9a1875d1800947ee4db10c416c334fee6db2),(4,0x660460260060,0x742f0d068c961b60db19d47323600939d01882377d86c93071380204e6c4d71b2058f45dec12),(4,0x602402202002,0x36c557fcede230c03e9460000f4fcacc3c081eee0000b15c4401d54e24c056db000267e61860edaa27f2cdb60063530000abff15b6068ab00037dea6),(4,0x622422222022,0xc4240e0020f3ef36c030ff9bf2e46daac1b6dab9810eec003e1b88c2ccfc00709785c999b0033bdc792),(4,0x642442242042,0x3007e3db6a6c0881fedd14bf00468a1e26dbd65012caac0001a7fb55000566beccdb33b4685f50531e86db2),(4,0x662462262062,0x365ba6e000d73000020ce9518247600757a1260083760dcddb805d1d000009ffd522606e946008efd83b4d8307d0004e2eef468c022b300017473a),(4,0x604404204004,0x362dc34e00028c1d14b6c03039c000a893bde230000823ea6c4d558f4a980261c53f5b02af870001b25a2a219bc438e336025caf1a),(4,0x624424224024,0x482e7863074d84ce3ef50497390e9982987ce08813600ba76df8cc005facc18a),(4,0x644444244044,0x3a17d389fd06c00aeeffd41036c960d5e6a234094e89da9b6db67d40009575f2c82007005fae7818d990f5e),(4,0x664464264064,0x1811e9739122f3669b6d91d8fae62b21bfd3cdda61afbd16ed80313b95e2ba3c023e1e036df2),(4,0x606406206006,0xdbd360000d98f366072312f7cb6112f980018b7b12370f0fd6c11d0afc8700140ee7fa6c09498007e1ce8c0266d1a2),(4,0x626426226026,0xdb0003ddf668c001ff04be2e4d030081f9b987a063f6a9b6c1e800341cf6ef9b00c1ac0006a1dc6c19c1507ea),(4,0x646446246046,0x46004783f81002f66300007d9e8736000678f95006cde00073ed1a26c077eb6fb28003fbed4a12f5aaba38487e013d79b46),(4,0x666466266066,0x13fbdb606d234d148baae846c0bedbc88c1832f070001ddf30070b07c015038000260be4cc1c13e0016f9c06d81fe40e7b2)]),(3589248,[(4,0x500400200000,0xc1b0745cb46c9cc1b6fd8b2878f3464c00191f9280369f763284e86010015f4f65c62e0010b6c0a),(4,0x520420220020,0x1305803a5f6e91a1a200741b60550a3ce940036adef090018f997e6c80364b0406ac8daa),(4,0x540440240040,0x11b01049300008a5983a168dd8009c7b8df4c00b852fee2ddfa8300072adf8a50cb5db17eb10d800673f9a71afa5ce0c0275f6da2),(4,0x550450250050,0x613eed1fb641967004c2e7ec75b9b14109e60dba7a10229a000031cfb283f142e3d1265643766082140f5ab3c860000308f76),(4,0x502402202002,0x4c530db64935018a8213b06360032cfe89b02992fb7581f36000becf8b36006925f3bdb143a52f42),(4,0x522422222022,0x50c000419ee6db6ca56cc3d65bfbe88eb1a028d289789436cd10029c39859b0002fbe7aa),(4,0x542442242042,0xc22ef64406d8027de000221d8764077cf41c027ee6c9991b84c02dee000a2f9136009cec0006e9d8b200a3547a2),(4,0x552452252052,0xc27fe400002387d2d001af247c1913fafa0188204cc39102d05e43b20c5cf80ad6dcf148022c8bd88a39c00009c9fd6),(4,0x504404204004,0x6f2f6024151c46306fc131da4fd1987b598336db769800076dfb2643923d41ca9b6c04e4c6846c0011ce7a3e),(4,0x524424224024,0x1061e6d4400094ba7a248018595edc1019f37000314fa1538696bbc446e9e60fef801446824a1a2),(4,0x544444244044,0x51326836d9f420451ec0000201fdd3608a05c0013a038cc4db1c001d57226c575a3000221e604000db7fac430c8b7da6c006527bb6),(4,0x554454254054,0x2b6fa3d30068ab63d300ad98002edd1451ab00603c000425b0c9b6d8b5805491ccda6d800833af5628d5ed8a),(4,0x505405205005,0x402359a3436d801957bc446dc9cbc8c00fa78d60e81c19e7c2c7fed1806757cf810099b9f3e),(4,0x525425225025,0x1b6db64cc36db8503be7b0014eaf91b64981f36e00045a66001f3f302df9a72a696e8629000a88c00020cff2),(4,0x545445245045,0x36db769e161ace8e4a00a7e3ce6038d78005061bc936db7eb60a347000329e9498000320fd1b6c102c0fa1e),(4,0x555455255055,0x18916ae6d89b600021b4f5610db7c2c099b900051cf55b6c01093c4cd80006a2789b600016ffb36)]),(3573376,[(4,0x500300200000,0x47d736e4d813fcbf3e510d91822e5980b36056ffce144dea231e874304053833f4a),(4,0x520320220020,0x1181416b0004c7ae726008d2af3084c28067a1814181b7bf0000d35f248db66db6d8a6045db1818a8044fec18e2c873a),(4,0x530330230030,0x1880e7a3336c985098000b5b8998185f433301bd7b0daa3b81b0000c95f498025eb7f5e6c2b673154000d73db2),(4,0x550350250050,0xdb00067d4f15a15451e43a66c0eac7b0e8ab7dc005813a936000493e261d7570016cf77299e27470001ab68c9b02cd3a18a),(4,0x502302202002,0x36020a7386b00e969a0b308c67c00145df6100d1fc00216d154db4eccc5ec036d801db8be531e807002afb90dc89da),(4,0x522322222022,0x319fa3d8004159e0e86c00f3a7fca201583a1b0300eab907091b019ad17b081a1a60065468c515bfe00bf7743f0200046c700017b9b82be),(4,0x532332232032,0x28000c89ec6db62843008b1a0fc30db0b3246e969bf24ef6bdf46b424a0c0ef4f948d918ecc77a),(4,0x552352252052,0xa0db6703b89a35761a33bd0c53600135b0000384f0522f3693582c3a1e260be0083dee2c18e1e7aee24db136b5fc0000b5b851127b05d8f380002f3ee6),(4,0x503303203003,0x182d3fc004b9b9c5aee60007c02f244364a418003c9078a453cd8001f40f124ec80006cdea233173f000623d4e),(4,0x523323223023,0x330061607380097ebde8aef40011ea3e6202a83002a2f1b303104e50aa321b224d85d95e7c6a00017578a),(4,0x533333233033,0x1d2b200002887b0901b6cd9c09c800047abc5074dd1b64d8007075f29801ef89f8aa866ac0c6ae35b6c8083a3ce86),(4,0x553353253053,0xd824e7b8000c26e874409a3166d8a804e3e049801533bea4600a2f00048ba87a1067332064ed41da),(4,0x505305205005,0x1b60b2a88cc04db6ec9bb12060c68d77adb00256bf4c0c55b000792661e9931873650057b16f6ee),(4,0x525325225025,0x445e471b10dd020000f93c54d8be61118ef400c3fe2448b47b58001d7674240080a7f82),(4,0x535335235035,0x10987ff00933b3f994497a316849300008bbf99802edf60c8000914fd186c3c6b0760136c11d0355d6f3d823720240dfe75a),(4,0x555355255055,0x8c6edfbf00a4fe25005b2c86a4652edb9c26db012a781280f6aca00e3328de0b01ab743a)]),(3745408,[(4,0x600300200000,0xd800384f64f601883d80000ec3f9e9800a63e000058ff09e59993002b837c298cb268d1b0fe616f0dd1536c9d3b6),(4,0x620320220020,0x800a5fbcc0659fdb5540047fe00035e7e0902077536fdc9831ed882360cd78f1261ea18036f7408a37e005a7a306),(4,0x630330230030,0x1b00fdaf0000509f578861f66bd80001427126009c3fc0003c3682c430bea06e101a6de08c508005b003feb6016fdfdbbe),(4,0x660360260060,0x8600aed4f321394f38440d7564350ad990c936c2996a7b0441d88d41a3301a52c0009ab9c8d80271ec72),(4,0x602302202002,0xd819ac78d43657bcf899b00885f00015ddfbbb6d9d3666066b1c0003cfe848c2a946b70adc066df74a),(4,0x622322222022,0x8c0015a0fead0034f7b44d8003a0f7f0db633ae787de9b52a370c2002a8ec7e42ebb00fb7218a),(4,0x632332232032,0x137afbc5a96f000439e9a88c8a0c00326f27369b4fb307464001133b78a3c86e0093de00008e9c22805f8c60044ac702),(4,0x662362262062,0x36ecd8d9a9330641597c28ee24f2b604919e00014a7839b427b85bc8cc04a9d0cd360011dfda1b011d397ba),(4,0x603303203003,0x30006bbedfa6db12914f61aa5dba8000cd07a8800a50ef649b0273cd8936d910070ae61a6dbf6),(4,0x623323223023,0x36e4c36013a5bdb4660a82f0150806fa9b0017efb04981773f5ee8d8003e4f77918169360004cdf3a219a),(4,0x633333233033,0x3626a9b9858de5980000b9fe11836e503fcfdba4db000a6fe03abb46a9a165147e92600c06f0000a9ed816),(4,0x663363263063,0x311213000c31a2ad801837ed126ae430dd15800b79321ea23666016e5391360cd3fe00059cdf0201f202f82),(4,0x606306206006,0xa1b004e19ee6d1124b00123934866043e78003fe9b004c001288bc1c46dbb680024ea1f688da2db0010aa9f56),(4,0x626326226026,0x50db04320a660c6c36a530002ede062181c81e00058fda88000020cf27918008cbedeb403b541bf6730542f804a7f27e117568dca),(4,0x636336236036,0xd800f25fd190d4f8a321ca50049ded91324d9d7bf79bb31e8bd80077168ef905b8c07df06c4188d722),(4,0x666366266066,0x120084f61c400c22ea782506c12893c0005b8711c0ac696000084b21ba6e109a82d8a10c023dfb54c2e33e0002bb7da0c072c00129fa1c2)]),(3843712,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(3585664,[(4,0x500300200000,0xa181d92793f0436c00cfb43e1438f0c00959d181b219a7a36c5cda0650998000dbfea12f7300222bd5f30982b4646d813a6fff16),(4,0x520320220020,0x62aadc008bfcfd405db1e0f14980094d80004ebeaca5cba001a9b3bd91e2ba368ed13d3c002b2e729b004c2d80002fdf728002ce79f92),(4,0x530330230030,0x8dd1e28dff80022fe60ad0e2d3c00006a1f26db00244f3ee8f179b6611268c536c003209e6b656cddf22),(4,0x550350250050,0xa0e56c000babc58b5f79a98199781c25a57c184300002e8f836c74e315cc9ac20531e0be8e),(4,0x502302202002,0x4013cef64e41800d70f8b0859ed81b6156033d39200d282fe18034f6002ede4346200179f00018bf4060c000b80faa),(4,0x522322222022,0xa04181f28c3230034f73f4db0005f33ee466885f00119175a4600a51fb3110185a15ed31e85e11f60db0070970000e35983a),(4,0x532332232032,0x1300582c789889fe00879e827981197db6e96c7962b61c391442db6001d7be89b6001d47d2802a98d7f2),(4,0x552352252052,0x8d800ffa780c1b023f53de88d8f1ebc7f30159c18e008d172a61062f0003acdf84d1cc1e89ec8c050b7d8a),(4,0x503303203003,0x36c0697c3e8604511800273fa59b6dcdb001d13f609be740800a067f8c4628527cdb1b6da2),(4,0x523323223023,0xc89b0f0460000cb3e8e21b600023bfc936883fdc000927e96db8646c1d7bb1982b506daa),(4,0x533333233033,0x66c56d8686c01997228130ce825200ffccc002f51761136011731e6500557b00008bdbfef26000725fa2c04000551b792),(4,0x553353253053,0x1198115dcdc0000ec3896c00c7ec0003c1fea6d8050f437808db6dd360a413001b74d0d300b015cc88006387da1b086d3f6000022af16),(4,0x505305205005,0xdb2805acd1fa61819ed800bf4e74d2b0df7004b1dc84009549bef8c22a2d5300046e2e14727cda98864e),(4,0x525325225025,0x4d8f6cd7cc04c96a8c0080a69c981837b6861f6761ab30c0774b800225ed35f344380010afe4c1aeea0f83006d077dea),(4,0x535335235035,0x4679d0dcc4edb21d26c00250e0000b3fd01bc7b0602dbd109817d2f6e30449b00681e5f6b6dbb6),(4,0x555355255055,0x833c24eab800986befd918060cfc00068b7b1b00572ffe1918058a9ee4d8377ee8ddbcc3bbfb510d92)]),(3688064,[]),(3786368,[]),(3327616,[]),(3833864,[(4,0x600500100000,0x6db0086c5305fe3a190145ec001d2b912462374c0f6bda1b6c4297673a),(4,0x610510110010,0x36c00019e7e1b6011ce7c1d054d1800ed3d821d41983348c13fb7d0a18002d979b10c84665fed4d8a),(4,0x650550150050,0x10006dff89b640e88005726fc641c57326c0d9bc003c17c93001a5b9d36c02def6801ed803af7dc2),(4,0x660560160060,0x1001ef7edb610020dd01405eef001de0782db6cd3487373646c15f62d8d66cf80dbc860121f800b333046),(4,0x601501101001,0x2836020170cc0013d730c446c8528f9d2656c76000fa7a01f6108168dd1a5b0113e8e9a30203f8004c67ea),(4,0x611511111011,0x5bdf36c8d8019ff5a2583eb5b01adff0002c9fc50c00094f80009fbc8da0b4e24e54438eba24784c14f7f0003b47432),(4,0x651551151051,0x5e6f3761597397c40015579d62734649b784d9843306d3a8386),(4,0x661561161061,0x3600340fe4a4181724cda087a211cfa60038e4e894db24c30ff00143be651b20f42776a6e4074d43f1950b8079f9862),(4,0x605505105005,0xd80317d01981ef9c004b279c3f1860029ae3f0d98e4db0001337fa46026e3a7fd902f5d70003edd824d9a),(4,0x615515115015,0x6c0344300024ed41a043000257fd9103b1bed4800aaffe4c80db5a600025573a5dba354b0dcae6826dc3e),(4,0x655555155055,0x1b1e0e0c001751e5086e5368410c03a89b2f8cfeddaa08d9f417e4000d73c1c4661d1b60d4e18001d46c72),(4,0x665565165065,0x371734e8f21e21b34d84a98ec6b281b1819aeba534805106a9840440220ec02506f820000b9bf82),(4,0x606506106006,0x36000a61f821b44c8a1e348455b0cf17d9f457361c19a73ac01ba47c9a00785f6cd91bd6),(4,0x616516116016,0x6c0d5e09e46c000341f466c1b25e000ca79067619b1ca9916f5800a10e8072f3f5330204f0001ffbd96e039dd3984a),(4,0x656556156056,0x9b6002280fe58b3af00080fc1369a8861cd7c00a6aec3b11bd202beff8d9b00903db9386f7a3985a),(4,0x666566166066,0xd514203593300013af2310c0b48d67a8b9ba0043e8f92a02405800f56e864306c0009f17ea44a66003e6e865a435e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(3706888,[(4,0x900600100000,0xdbfe6c96d8045a72bc9b60627a87306a6d8a6823c0000fee61eb2ca7b9bc66c6f2ce964859e21b17fdf76),(4,0x910610110010,0x173fb6cb0417ba3a62923a3036c001d097e99b088c8321d11b0009017a2501a94c590e297c080f4f7e),(4,0x960660160060,0x360e57e0005cfec9b019974029b64a054ff72b086000d38be1b6002b56f348136ac80000e27d5f36006456302a),(4,0x880680180080,0x722fbd74b2019d1c00125fc0d0022ffb726cd3600346bc08274b688f8a22f00176fc09d9a42),(4,0x901601101001,0x814705edc8c013a9c000326e24d8002ad4fa7300701b6fab36e99002a06f6c99b6dd900001357aa),(4,0x911611111011,0x107f80020ff924004879ec5640d44e0bd86c00d21a5a6608345f00aa9d81a6142df000c8ebecdb81851663ea6),(4,0x961661161061,0x1802557b326e136db72cf0d935c001197994c02b1bdf0d00001f4fb56db1ada96a0cc4f5d18a),(4,0x881681181081,0xb5b460000a4fc56da323015d7da6c03b5fd6810360004a3e42d7dc018c1b18a6c191e2),(4,0x906606106006,0x32195da9a77182f93c001ee879ba6006db1f41836ae6db6dd9b005873dea3837650daa),(4,0x916616116016,0x8db9372a6c00102be8891c9c6cdb0001585fe3db600467fec9b0419f600010bfd8d803ed7b26),(4,0x966666166066,0x1b0080d5f64e0fc4f800d481a2a6d82256c00122ec53ed92f08d010b27600574909e0d2c399b001076f56db000844f82),(4,0x886686186086,0x989b0005d87c59b008b7e8a6da7e9b00562bf25b6c11836009bde5312bbe00586762),(4,0x707607107007,0x18faa721a9b0009167f08960c8024743f92c128700179e60c53a0013427611b055bb63d3181ab800be0f3a4360df846c4a),(4,0x717617117017,0x430cec39dcc21b428ed7f3b209311c4960c60ab6c00528fd59b6c4d8e69e6000bcf980a),(4,0x767667167067,0x356300b03c03089118b601f55d782306df8a85cc000690f06615f3fa46192),(4,0x777677177077,0x80083ded5b6ed26076433064ca1801263fc4c310e21682e966f479bc5a62e30010971a)]),(3575816,[(4,0x900500100000,0x36db281e5ac01833e366c83b1b9e0007e83b8db00057cfed26d8f57983d106400008abdbb4d822391b0a3f8ad41a2),(4,0x910510110010,0xd0004a63f9a589b6c0003e8fcaa0856acf8938b7a001105f9ac07b5f00064c6b07a1005865c0014847a128084c19c86a),(4,0x950550150050,0x234178b9d41d9b00e8a9b0a9b7a900aab800a99c888d03974da236db010a43d81698019f07a28013b6eb6),(4,0x880580180080,0x21418b40517bdb9643f9003a7bec51a0600e13444081b000124f81b0388bf95c22ae86c0001bdfb3a00949f0a),(4,0x901501101001,0xdb6d81e98f7899b0158267cd179f218079da650514000833a15907be7c87434000af9f329b007019cf66edb000039bf36),(4,0x911511111011,0x13f6600c3fd8e6c60c1278cd86dc0a0d9140000faded9dba720025c60007dba13200b465a1a463076),(4,0x951551151051,0x141b019e77e2308999d19223000f24f26db6d9225e1a36ccdb233ac7ced1182cae87f6ab0294d4192),(4,0x881581181081,0x981337ae636d836815d8b000947b56c1b9dec001ce7ffa23e36c00049cf823060033e2beca0dea),(4,0x905505105005,0x460de1980033b78c1ffb9cb936ecd8142e9498171b21aa2f3e00fd6889b6c446dca),(4,0x915515115015,0x6db768850b464c80451f61801c4f605900429f001955afa51b84c689f800757a839360496507ba),(4,0x955555155055,0x8da45018ebcc5cdb0000eb1f9440fb69c9b6c4d804d8cec23a6013a487fc8053af66e),(4,0x885585185085,0xd900861d8d11234c86099edf4a79c1c9637b0db004c7af30945050ae6db6ac436e8a192),(4,0x707507107007,0xe8ba1b14d800794f34503000c4df828604b668d884c0c1c7311b76d360dfd1be85421a00a91b800043fa1a),(4,0x717517117017,0x2c9cc19adb7e9908adef3023603e6ac000509c09806cd90ccdb003b14bc136001d8788c326),(4,0x757557157057,0x1899fb1f6416e1b18f0a978044fd4b664a1b800167f42691156beda26cdc32c00610f450436db2),(4,0x777577177077,0x409601f2b4726c0444b0001f26c53e2836c846003f4fcb6dbe08669eb9e6d8b6d92)]),(3719176,[(4,0x600400100000,0x186c88d81a6853fd980e9fad46d411fcd2f4c48011d3c000204f418013006fbb4db6f16daa),(4,0x610410110010,0xc3707c07eac07815b61dae04399e6dba600457dfad8566fb311b44400324d7ee208455218005d7702),(4,0x640440140040,0x3100003257928c12ef5a3a62e8087f72900066fffcdcc97a7e62d0c0557fbb650d888df2),(4,0x660460160060,0x1b6eda026fce566201fb000326d14c00496b5f04b030173fd31183021833f6a6db60a36db2),(4,0x601401101001,0x26c2316f2e4188de68700053577a61b13aaf661260743ef4c04afce05b009276059860006367826c101878fc2),(4,0x611411111011,0x36680058002a9dd44c03ea2f6890040ea7d446fde4607e53d29442f087020fc5728eebc028c762),(4,0x641441141041,0xc00be7fc0a1c1b2d496c08ff5319e23e34db000c3bf16a0105668cce867049ff44a644280001117ba),(4,0x661461161061,0x1043a5cdab6370ac00c8de84103455eb80b2fb0460e621c2087fdf29b2fe1089ca796de6f02),(4,0x604404104004,0x26db0007e35ea945990000957f7ec100a08b0018234e30c31700099f9193db09206fc8cdb04c1be8f51b0bf07dd0db2),(4,0x614414114014,0xd801741e42300a177606e98acd2fa83b4600a39d8133600192be8c8e53626f4cf6021b52e),(4,0x644444144044,0x136d9987934f6c9f12c1a3003fce9f2600d9bc0008cbc8cdb7e60e87f20fdd00350e55b6001d3e000109792),(4,0x664464164064,0x8c0ef2836df2980077d7b06db6cdb80d92ebc8b6013ad6c2330db5364f17f001775ec52),(4,0x606406106006,0x3f0a6007806c298adf6c0037ef8936013d9f70e2f3fa0000a13d991802376e106cc4a6d80517700013ff528055e7a62),(4,0x616416116016,0x6280004fc7f2237e88c001eb7d8aa0db6e9b007c3a42294f00e59ba012a93a9a1814ac3d92),(4,0x646446146046,0x1001b17c0001fafe84bdce141315721e0a0370cdb08015511fd06027ec004a9c8e2d2f506dc3a06c000ba8faa),(4,0x666466166066,0x46d89b0013b6f45430fee0da31b0028dd8b7c4005fbed4da5c8d73f530611ff64200a164ea6)]),(3817480,[(4,0x600400100000,0xdb6db734080e0065f61aca323a8abce6818682785201976d806c1bbff0006c8fca4c0676fee534737170f72),(4,0x610410110010,0x46c0061b46c09c1b6c136db748db14db6000b993d4db0131ac00088bb037980a6af62c8001871f6e),(4,0x640440140040,0x6800216f032029b7810daa78c5d77ace2d0b97998a00010923fda111f326),(4,0x660460160060,0x7415c9be6c546d8456803d25e6a01b6dde602a1731eabed643c66c0091ffe9b60024b2fb2),(4,0x601401101001,0x67bc860003b9f55b60067b23edf4d92807067b24c4ebcf3448300cdb62c3bc4f4152ef081f2),(4,0x611411111011,0x62bc028cfdf02558cc1591b6c88c032d03f04531e860007fbfd41362f00128fceb61c1f3a861a2),(4,0x641441141041,0x4564ee8db0343bd937a2be3007a7f66d80e98f9822623afc001127919193400b0dc0006a1d162047d6600123972a),(4,0x661461161061,0x46d8a86c589bbe0084f50724c15377d8a100233dd0937e886d99b600abc722),(4,0x604404104004,0x130094defb9b60ce47e00022ff0a604a3e4324db709b642ef003a100fb583001db7b4720055f7b32453011eb9aa),(4,0x614414114014,0xc04b9fbdf85036d9f102011801fdf591b6e9b000c2fc10bcfc14f3bdf933610008856769b00450fdfa),(4,0x644444144044,0xa000204f68987dcd933605b6bf00003f1f06c0604fb7c9860271f3336c00a509f342189ae60e06db6c00291bdea),(4,0x664464164064,0x36c470526e611802183fc44009095d8128002bc57eae65209b08f301eea6100a4000977e0b00c11a81a),(4,0x606406106006,0x200069ef811b60f9b600452ea3607e35d0e9b0f3f4000059ff04468fca27414c162f3daa6d8ccafa1a),(4,0x616416116016,0x202987d0c09b2bfcf1d1e924c161e3204f51f210a4024d6a0dc91b68e237a299e8daa),(4,0x646446146046,0x36000a81f0ba1b1a3b94ee65204f362cd8021e3f9536c0006a1e6810000520bd120002d77fa08729ee6),(4,0x666466166066,0x7eb90c591728dde6fda606c8a1637d850400843f6159b6e59061a55b8004dc9c09b00268bdc8c1ddc600151f9852)]),(3588104,[(4,0x500400100000,0x30132da30200e47680b1e437002fb1e5102590d826c001fdfe086000253f9ad87f2fc0019f762d4650e8f9aa),(4,0x510410110010,0x1822b1e0009cd6846dea9b35045cbdb9446cf3fcd3b83bbc195a380008ff9511b68ee0615106c72),(4,0x540440140040,0x801553aca1b6e98cc9700126afa28db648f60d1b24c30003c4fe890013debd1c833c0266ef6),(4,0x550450150050,0x3202987e7c830daa21200002bcf89af3d0d8b300983c0007ddfd76c1a87cf709102e7f4321db20002b079a),(4,0x501401101001,0xc1903325563882f3e0168f81cd404e325c0cc095af00107afdd3037ed1b90a399320046eeb200d56c000c89c0e),(4,0x511411111011,0x6db146083a639b22003d1fd91a8220bc98032a573044c619e600618970262e761bb515abf002197d4ce1bf12),(4,0x541441141041,0xdb60042bfa1b0204eec22474366f6aaf7b5461343700124fb85366009284ef450adad183c8c14ff00413e4260020897d2),(4,0x551451151051,0x283000ba3fcdb629a022d46f4d36d8498e63b0cfc8c006a87ec2366cc22f7e001073f2583600925af56),(4,0x504404104004,0x1b634b6a7f786d0ed387e07943436b0036255cc11286c6c8275cefe618840199aea36c00133f82),(4,0x514414114014,0x21b6a66253420083800313ba86e0f36c2ab6c174ac9c3389969e4300ec8d5ee9300297dfea802a7bdda),(4,0x544444144044,0xae0dc1b6c6db6f191b6000bcfd9a0131f0062fd0a8593cdc1b1314da72661b666d82),(4,0x554454154054,0x6864fc68e48d80103dfb34c026cfb136cd103b93e6000127efc046d07dce6e54c2809df869c61135ef72e),(4,0x505405105005,0x18787790fd90000ee2f443b9d8000b119e26c5f63f400000a17c5d85a5e00589694d1b6c9932d91075c8aafb618000d92f16),(4,0x515415115015,0x607f49d1dec0a2b91280324e8600015cfd8db006a7e7dbc20008abc0002057e9b63b8dc89b00b03dc28699375712),(4,0x545445145045,0x26d41031c9b7be64db6001805fc96c2ee2870b309caf8005a4f726cd1512c87cb0167fec42),(4,0x555455155055,0x80214203dd9032f01574fedd88c0808f96c000366e266db139173ab00044172311894f6bbb02b015c06c0a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(3703304,[(4,0x900600100000,0x166d80515800203ed661b84c404ae43682f06de14f0ca40e8f3db3b03b68713d201b37300078078a6dba),(4,0x910610110010,0x1b6d04994ea7dd888000aef7faa1b061c0c0000bcaf876c015bfbeacc76e030cb800081f98db7ce),(4,0x960660160060,0x50dd2048f3d9a04004f23d60836c419866989820ce8d0c0ab07c81a4c00401bef0681b6ce),(4,0x880680180080,0xdbc047727453505b4d18002c0e88f230368a600032ad8b4816e2d1bb4ac218a8a3ec354c5faa6002ddfb0230023e3b82a),(4,0x901601101001,0x6db51ed7003890e846a04795e0009f5d443358e0028de1640325fd7d1a01c5a7c0001087e0d8ba7bc0013bbe26d80da57dfa),(4,0x911611111011,0x230913ac000e9f88db708860055ded9b6c2b4d8c0093d569488019b16000174722db70a615337fec88d9a),(4,0x961661161061,0x1313606dce00203f6330306f60000798f91d168dda6d8002e04f6ad0c0e1c80ff3086cd9182f0033a4a),(4,0x881681181081,0x18720068389d89877d9c0011fe5802a1dbef99241b54d81200fdbd6d030004a0fc1f30db7e2000075c7e2),(4,0x906606106006,0x60c3e39ef04d5c001006fb26241d0c0108f8feaa3a0832568d8a825b2e642831ee0285e666d8006adec94439b2),(4,0x916616116016,0x68d869dc7a31826f0d8f58b8ef001f779f348e9b2c0035ff8d11b6000171be8c809af2fd2d30b39ad109b00044a8f26),(4,0x966666166066,0x6cab03b1804e355aac0007e38920da7368609d80155e9c9b6c4c7e2b940ed36d99b6c416fd6e06),(4,0x886686186086,0x489b80793f01b6277daba1ab17c34000fc2fd1b6dab300ce3ed16218a46db096fdbda85a9bc6),(4,0x707607107007,0x84000729bf07c8db125d0a7d129b60004bdf4b00c006007bbe90f36c0390ccf1308e1cdf3180024fb000226f188605e2ddfcde),(4,0x717617117017,0x8d9d1b3c862621bc736c003583be56dbf78c004e3f626b1b46e9813070380ce8772),(4,0x767667167067,0x8636d056000493dcadb4e400917db64fcd3129cccc3d93000544be0600ba2becd304ee9ca4782c498e16),(4,0x777677177077,0x1006bbed8433827d75a14001ee3da44030cdac1b4360872ecbc536dfa40444a73b6)]),(3572232,[(4,0x900500100000,0x60029cfff218464368a864324dc3c66db70d436c8d800d080fb53603bfc8fbb3600dfecf76),(4,0x910510110010,0x606dd7c2025b0022c70000cf3c9cc10cac0036f7517270260e41ba6d82db7621b001de7808009a6ff92),(4,0x950550150050,0x36c1d163dd126182345ecd963746c4dc2bb45340020197b74db0002d3fe8a086c8739ead31c515ed913000a48fc2),(4,0x880580180080,0x8c0d801ab6c3330103e6106605941b831fb4f2a400fca7fc3002bc600169f02),(4,0x901501101001,0x36d91a400016bdfecdb6e4d090079a26c5ec0ade95b6d8a68000ca2fb6430001d75f2e),(4,0x911511111011,0x180032c27991a54402c86f8c100016bdec821ff81ff783c6600d86b0000455a72987a4360016b4e98b6c00f7fa4a),(4,0x951551151051,0x18083ff78401a4b395a67c2c3b61c436ed8409c0007393f8b240e2c465c9d894d82e6cfed8306dba),(4,0x881581181081,0x136db8c1be68e6db9124dd00074b7ea99087f2aa1824c6b7cdb21a3b601a00e16),(4,0x905505105005,0x9bf32ad1b7aa6cbf62bf630d981f362af43b3f5c0953507e90e81333ec3998a1385e1a29eccd8003cf47c2),(4,0x915515115015,0x6d8003f5fa21b6ecd3536db66f304e44fb736c0976877f1a8609dcebd8198064dae86),(4,0x955555155055,0x1807ebc2b6db1726334fd8007f20f20630400e0034f68e988600779d0d823600af36604cd808efe000cd5cc1db00947db16),(4,0x885585185085,0x221fe744c019ac7e1e6d9cfe227e43207298194ff40ac29c3c006136b013e983ef2edb106454a6b5c832),(4,0x707507107007,0x36609830eeea3260ac00773c49824ef005e57e2a00fc7805a4a9e6cdb0bcfd773a86d845a743087e400623983a),(4,0x717517117017,0x54e78003723de1b00100bc9216c8002baff310d8001e68fa69b2a8f129a2bfb0c5ca08db00044fd0293019f52faba3662afb001013ec6),(4,0x757557157057,0x800e5bfc3600099bdba7981071e236d80018c7ed1308e29ce001713816a5a101fa09ff2b981b01e95e000310772),(4,0x777577177077,0x362d007b0f7b2541233e0b3094c3c718008bdc8b02f67000d0b46699403c06300073271adb0004d51ee9d070f26b0208ca84d980017f5cee)]),(3674632,[(4,0x900600100000,0x283747e5c6af00460cbb084805abe136c00a57ec910d8a8c0404ae6698000a16fd3206004f9dffa),(4,0x910610110010,0x1020dfc00581e6cb1ec0f61d3360271977c56c0079dec56db15d55c006c7368846033421800173ed06a60701ac0023506a1e6db2),(4,0x960660160060,0x1b6df34db04c3cff54dfaba36d93140e4000586fb2b07f73fc0d378f436c001d80fb2),(4,0x880680180080,0x5007fce00332cc04a08c9cc8cab800b1fad2000e25beecc3f0be002e5cdf6801e6374027c8c05083c2295ec02),(4,0x901601101001,0x221b94bffa0970ab160073aef4d8001b67b1808f98003f6e04d37ca360e506d804feb57a1b00465f0000773e2e),(4,0x911611111011,0xd812cfd1cc09c35cdde40204f62bce99dd00004c7f08a0f0a1059428b30544f5e6000174c0781b6075ccfe06),(4,0x961661161061,0x1b0a4a5ea0c11b4e801bfc8faa6c070e460004c7d8a36c936c01339e0000a63e0455d402b93ec00024d72b302453a28e405485a4a),(4,0x881681181081,0x131239a1909d7b088bc9ec0a8e0f8ffbcfda0cf839ba0f20f00151fc8d37040a46d419a),(4,0x906606106006,0x27807fcaf10c300c755e066c264a980044fdef11f1c0109f2a61199def720ae8002df5f641036db6c4138778002627b2),(4,0x916616116016,0x8002e07fd236db26db001e178000266fc300d07dca213d001665d7eaa830406ae0004a9f4e734111640000ad9f694008ca740a),(4,0x966666166066,0x10c3db0949b0c937362ae6fa819886d91bf73d4d81adab4fd26d800d50ff89f5a0094bc0011ff452),(4,0x886686186086,0x6d821b1ef6258000c205fea6c860a71c5eb743000ea3dd13edcc0024aff02463e02d542e6075017130011df8cdc09a4cf0a),(4,0x707607107007,0x99b800257fcc5e79000a234f830993f002573f4a0c09c5c00241f3310cb19bbd06d8000284f44d809bcbeccda842b8f2a),(4,0x717617117017,0x4c04cda772d80bd5f42a6c478af0003f4e61e4bf6026ad419b8c1b0beccdf94d80704c000eaf999b6e903a1fedba),(4,0x767667167067,0x2360009f5fcc46d8a92aaac9e46418e128f3b4d881d0b3ebd4b6cd10003be7a36d80085dfc6),(4,0x777677177077,0x26c551f63ef086c59b6013ffed93a800152a7b398284e862b6d8a460557ec3130258e06)]),(3686920,[(4,0x600400100000,0x66684c005e7d8f5b6dd9b01b11c000fefb1821b002d27e536d9986c015e34f79b6019a2ebdda1a0595d2772),(4,0x610410110010,0xc5927d90644d000061ff49b005a641e44d9a506094a160004135cce86c000d69e8fc200138cf791183f2f992),(4,0x640440140040,0x401dcf0169780b9761929b7c16af38446db010db76fe62c69eb2030f5d3f06),(4,0x660460160060,0x2008b47605602aef000a5fe1ce40c5df3e406a7a0d6bce5236fcdbc7900837c01551cf24400646dd806),(4,0x601401101001,0x46000e27f440c53e6c99b206fcc0315f769b076b5e0004cb660a8748d800e27b0073699897df3e6),(4,0x611411111011,0x120408f483608a016dae7664f37e001fe1c06d8017a21f37909f43018b3800268ec0b230356663feb6c9ffc5f218e3b6c0679a4a),(4,0x641441141041,0x6dba4828689313181e72db6db7291806f16000c95dc988aed5f688713ec0002bbff2491f356),(4,0x661461161061,0x5a8c86f1360201bd8c413fd82a6c66f5bda626228b94d800537f34db6001d96f35902df41f12),(4,0x604404104004,0x8b73d80000685eeb6000356f54c01f4f801768fe98351ec723c0dd24f21b6dab20005e78000213ff64b5c80015830000c1be5e),(4,0x614414114014,0x1c2be00f7ce00021a68220115f737683ed3643824182aa5674a6d80152fc8481ed8005faf94308d86000b38fa1b6db56),(4,0x644444144044,0x804bdda2ae4e309c86ef9e1512df1ac0a21e0001dabc19b025797cc09c8a05490f4148dbb109d2),(4,0x664464164064,0x1b00b64b988c33e6b8000f87919b6daa418b4a6780008dba4a74066543604c2966721b26c403a73b52fc3a7a),(4,0x606406106006,0xc386580099b605457f3637e74eec42b06dc10084b55f04f0cb736000532f228d80fab3daa6db644b4360064c732),(4,0x616416116016,0xdb6cdb6cde9b0741e9d7cdd181dcc946b8c02418d834db0369b384db6c018c6ef9a),(4,0x646446146046,0x60016d279a506c000b34fc48f10ecb70a518320007091eea001187994c000a84f9330309360002f3f12),(4,0x666466166066,0x210c585ccf6002424bc536d0fdd5a3286004876ffbc735e6d8ac0b1dfb04c0212f6d98b15bcdd2)]),(3326472,[(4,0x500400100000,0x10d802c347e4b60008abe1981693800d8bb04d0c07a57860314506c880e4a68491804eef42bb6d894b2d732),(4,0x510410110010,0x13600542fd1a81bf0df9caa86c819fe8c14db264360e6db18521e752),(4,0x540440140040,0x11a029e618000717e627c83fc517914029963f30d2361719bc012bd8eb536000925f827dec370a701b19de16600379fea),(4,0x550450150050,0x181ad3d8043766c538fde6c01df5ff2cdb00015b3c0d9332bc00230e8e886c00d013d161800ab48f46),(4,0x501401101001,0x190322141cc099b6d8886db64f06515e0004f7d8d300d3b4669192ee13b0814beb9fba),(4,0x511411111011,0x100fcc002fe7e66da009f3d73a9b60003f4bc4987df28cc1122edc8000cb3efc6af7800723bfd100005a7ed52d3f6dea),(4,0x541441141041,0x1b600bddd0200ce0f1a300cd81cdc470102e7ba536c0083ffab6c92f236dd91ff8405ee419a),(4,0x551451151051,0x1b05825e168d87c3804ab07452202e4f8842b7466940025fb8480293fa5a6c27f8a721b0039f7fca),(4,0x504404104004,0x28600095af236cd85b39a53c4009c7efd6d801737e5a86d908d8061679ed53640390fbd8053651c6dde86),(4,0x514414114014,0x50036ff001dfaf0600207e544177df8028e5f441b6c506c7da4a104125372fbdd85c6d000135de4a604a390e0c0344f00005c9f46),(4,0x544444144044,0x601301fb24817d1e005bde6109a4043f83000e96f7187dac01ae72a15e30125f30686183463800859c8ac1800df37c9cd80146b2ee6),(4,0x554454154054,0x1003f23dc88cd98565a305b688ea0c02c0e000114bd16c0a93c7f6491fe4000a4fdb0281e00070679a),(4,0x505405105005,0x1b6c1366a700e7337299884da90310d1c9c39f1b00045ed31f30f5d60016b73b43000949fc2),(4,0x515415115015,0x1436c8c123b6094c83d5b9e646e80429a9da9839b2e504ac1a1780223d3de3c40014ff00011c3ccc8d82),(4,0x545445145045,0x61b6e20285314fe45fde6c9b034c98002aed39a860043b1fe66c0039bf6f9e10db6c0c5916d501ea),(4,0x555455155055,0x2c1840da11f540f3f400008bdf691b6001f22f89096e00ba39d30410f0013657c246db72f1e4fb0cc8cc9797000400f2a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(3835400,[]),(3708424,[(4,0x600300100000,0x1b65b9a6e8c861be4da0fe37028462b41b7c91bb4d8079d9d69b602d4e2fe2),(4,0x610310110010,0x436dbf7b6db44db0e6ccec0a8e2ec216c03358f091800a53db34db6c146db2),(4,0x630330130030,0x1b001f5fdf6a1b6f90842507014bc1e54600b272199b00595de68c1801929be8605945c8326),(4,0x660360160060,0xa0006ebbff0db6c940584f8000b99f15b00cc32f70886a03ecc3139c4350033e9f0000aef911b168dbb4d9a),(4,0x601301101001,0x36a012d77ecc00db2460d186ee8d1d3ddb0043f600022ae44db6d8843383d8bf1a46000f2bbecdb06),(4,0x611311111011,0x5762d1e9b0048afb859870d803e887021fb5edb701cd700db39f3cc7d3800ae59e06c038a7f78a),(4,0x631331131031,0x9b00249721e6036bfc0015fed09f236d8b6003137e92022d69ec5e6f598344cf6a2a0ba1d2),(4,0x661361161061,0x36db6cc50c2dd885b78c6001997ed88dfa6d90881c0013f9b84be436c8c1b6d49800224f16),(4,0x603303103003,0x2836f4462a4001f07e80442fd41ebcdb119375c64039c78015776f34441befbe6106c033017d8a),(4,0x613313113013,0x2c003bd16000106709b437f47f47265018a2ccea6492d0002bbf788c1836bb302579500b633000138f85cc080008e0bc5b6ca88df732),(4,0x633333133033,0x26cc8db269b642002cd36294d9b1ed74606c0034ff9b16b7366a36c01b5e9782),(4,0x663363163063,0x360004707c53eb1d000489bdd3083fcc002a2fe7321a34c1742730a14d70000851a626deb9b6c5bc613ec20629fa8326),(4,0x606306106006,0x61a7285f99a54020f29fe0039bcf3a0ad079d9800663c000f1781608e56c5b118003dc9e46c00d757d2),(4,0x616316116016,0x30aa0f0060fefc53001027bb360004c1e26db26087978000599ed8db600026dbedb14ee6c360d843d321ca),(4,0x636336136036,0x6c43236de29b0001091e2c5000016b7f34db366350a6d193cdb604d9a),(4,0x666366166066,0x9b666c5028c600009ab4c798a38d1be68c2a49b7cec4666c016c3edd418bf372661c2)]),(3577352,[(4,0x500300100000,0xaa1ec180023bffa10c007ede2948dcd9043000bf67c9262611e87edd39965b3d4c0081fd82),(4,0x510310110010,0x21b530d924084c5e210d10a9b0001fdd0911800347ff918300f312bede6c03d2bdb27360bbb4df1a),(4,0x530330130030,0xc0299f347a1815f217e888d80044c9e6209d40c0028e68ea038cf8001607285f0d18003182fc4c1a8f41b6001c27aa),(4,0x550350150050,0x26e528af600396bd12052bf004405feaa181ba7c0005dd7f9e440617abf599c000047bff240023a7a1b01d1ee00028871a),(4,0x501301101001,0x141831a0c00359f476db04980030abf635e82e00248e929b6dc2db6cc30001067f0db36),(4,0x511311111011,0x190827553a86f1cd8a60b6a6103c36db2671dfc4e60182dea1836dbd4d802ddb3026801f24ec7a),(4,0x531331131031,0x360af1ffbf50db08b7cba0bcd812f7d7f911ab04990d991800893d591b24db48a8b1721b604e66f7ba),(4,0x551351151051,0x34d8b1008475d1da601bde103210c047a670a23600038d7b2808bde00097e7c26d80045efd17d39fa),(4,0x503303103003,0x6c03a4527d98073cfb68982c07f6e88075620fe2b019c9ec368619bd600210f99995145a3322098085fb06e),(4,0x513313113013,0x4c24eee72200679b04c200543b000145f43987591b0ad43000aa1be8595cd81e08274549824433800079fd2a2ad0c4a),(4,0x533333133033,0x60046df6e9a836d8000493e08c00610fc4660182583a35a6da1807206000c24d8b614000311e72d9e000785f46),(4,0x553353153053,0x36de985b53db24d8681db9c08de26c071b6fb5200d8bdf26c06e9e0011c362490fd1ea),(4,0x505305105005,0x6681c2d947fb811039a000103f8987989f5eede2101b61e6c4a6000577bd5c2180004fbf836c01653000270f62e),(4,0x515315115015,0x1b0038e3f2400a07a1980341f6e120447a600186fe4498007717bc1d3e8c5707870290602777b1430c03042d7ba),(4,0x535335135035,0x50c98bebce0980e26dde044d805cdf74a36012efd8231830114ba000058fef9b0248fdc26cc3130c00c16fb86),(4,0x555355155055,0x2360001597bb6011ffbb4c008d0f2104fe3e772204e0005c33e4d9c03d802ac068ae50bac026bdec7185da740001eefaa)]),(3847688,[]),(3720712,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(3819016,[]),(3589640,[]),(3702856,[(4,0x900600100000,0x400edd7a698360dfb5490a2ec700051e39823339417000b1b8402900a4178002e2ded5706db60880ff5c00c8f30710c5fefb0006ae63052),(4,0x910610110010,0x86c05818b360000be4f6660b2bdccd8a014e4798140033317fe960e807f38f50558216f001b37da),(4,0x960660160060,0x429a5d430db6dca6da2241721cf18600abfd15a1800ab3fc4c2d618012c9e436dea),(4,0x880680180080,0x4c88124de31843802f9e60274da524c1cdf9206163ffe80c57e7a1ea46d92),(4,0x901601101001,0x154f600786fa04730c001c2de4918041aba62db67167f73a1bc2006102bf55b60005bdf71fe200510c001d2ec0a977d0d800110fc2),(4,0x911611111011,0x21fb34c36c00a53da264e37cccc0410f6fda00710f6ea6fd300dd7fd8a68279da),(4,0x961661161061,0xc0af37b111b26da72ab29741c1b62be87ed0910ca5666000d79d24c403bc003d9f5a30705bb19600003e6ea36f5e),(4,0x881681181081,0x11b35321d41d61ccc70002e4d4051a34643666c0b0005f09115cdf180217f60e824ed42c8d39a2),(4,0x906606106006,0x30481bf6ab6c843f000308e42536c001118fa36daa9b6c9cf7f1800b998000222d88472e380349b0000c5f62536c000251f16),(4,0x916616116016,0xd69cd0e0ad278e96d06d5b638db60001657da6c00c83c000539fe9b6dab203cc1749b6daa),(4,0x966666166066,0x99982f83800758ea029180194cf70cc1c20e74841807e483da6261800bcff9646c5c95b7606b60171bdf2),(4,0x886686186086,0x6cd060dcdcdb3097b9ba81280e00279bd0ea6d91b6135fd2d010a5fc049eb98016cc22),(4,0x707607107007,0x206c000755e6800c595e0c46002e25e2b60095fb404c803f33000eedd87078dedd31001cb1f91b605af90e826),(4,0x717617117017,0x1014b1f401897d3800b99e804c29bde8c48bd9831798cd8c01527000133e8090dbb71d2de010d9e8536da2),(4,0x767667167067,0x131039072f8145e8a90000bf7f4db60e6d8000a53e131eb9c3f302e13da980044fa62),(4,0x777677177077,0x30cfcb540934010f180110e88e483229858cf403b281b6d8005eebd1305d25e90114b2192)]),(3571784,[(4,0x900500100000,0x36c08c04aefda052a19edeed18982c1c3f7a3200959f000054bfd60fee8d1360077253f092fc077cd1ba),(4,0x910510110010,0x410cd306a1a2687cd8ea0030603c934153019517d0886c38e8bbd36c05d5d0d5e4022046f82),(4,0x950550150050,0x4d919376f4649418200ff39483fed8a20750f46220146fa12480c7e2cc00491f72),(4,0x880580180080,0x121cab1d43930001973dda427cd801308f783fd8136da1b9819b8343615cd90f9361c987cc0c0abb9b2),(4,0x901501101001,0x168f21b75a66cd80048dfb80df3a362843418ba000fa7de9b6ed3649517e5012),(4,0x911511111011,0x60679a8711a0663a4a4c8087a6800001737cca49a00c6497ebfca0c28ae205e0e600d9c07ab1fc5d40002592f43600837fcde),(4,0x951551151051,0x3fdb0c2d9527856e03172969033cc9defe0000641fd1931803fba024dbb3f663dc0010b47e0c1a386c52),(4,0x881581181081,0x5018dd6790a300bcfda22f7f2191b0015978b11b736018513f8421b0e428f6986db6d8fdcc7a22),(4,0x905505105005,0x120f8001e4ff06c395e3d1ec50207200dcf4db6c9803327db66db6e98a7fb000166ff4b0e03f081da),(4,0x915515115015,0x2418808c46d421d211660c00700beb3600e51fd5304097438806803d12ca5f9890c8f50230f24f0017faf96),(4,0x955555155055,0x180342efe311cf580039af443820601345eddad804452c0001db6a18f309eba000289fe26d80020c5e0e418dde002627191a312bba32),(4,0x885585185085,0x281b003738de2d36dccaa5db487c400a49c81ac98a6c0048c6c429b458048a742a4c19978d98134dba6),(4,0x707507107007,0x14380f3c9d40c215f98a9064f57b000612e410d80f297621d1320ba8236c0cd77c002727427241b451b16),(4,0x717517117017,0x41dbc68ad860025b6f44d980c0cc1ec11b21943e75a4241031d41cc045ed0d4e0faeae8842812),(4,0x757557157057,0x36007c7cf6eb27cef000ceba13ea1b6c0032af91000773a80a18b7dc8a8fd000e1bff28ecdf4000414f33600fefdb2),(4,0x777577177077,0x28104b8d1a3736dc3258d602377e866dbb66c00491f2118000b3fc118051ba365306)]),(3674184,[(4,0x900600100000,0x8001913c590021e7434c4051763a81a0c9180237720687af300a36e922483db066caf8e7000470f61a61a8f82bc1e97fa),(4,0x910610110010,0x8de3b009b2f44b118006b4c0001647e84f839aa61900dfc1e000293380c00142e909d0d68ccc2cc3c9f9bf6),(4,0x960660160060,0x2c09260fe2e002383c8326d92db000d847932364573fba0d8033ba17ab98b7d70038e7421182),(4,0x880680180080,0x1b405b719a0326005029fccd83cb93a2a807c048bce1900241bdfbe5072c61b6fcd800411f56),(4,0x901601101001,0x14360cf0a2d0c900b02534172fef0002ab7ed1800af1ed9a9808137af26d80026a47bb36db24c82de874c537f61cbe),(4,0x911611111011,0x6db25a7898338e8ccc08edb2f97b69b9a6001c77431034ff600155ec038abb61800633c3e0c07a6d0000050bf2e),(4,0x961661161061,0xa0db16ae6be429436dde2d5d18246c93600d713ff36c00961bed9ac04e0db002dfb390e3600068edf4e),(4,0x881681181081,0x618000aafc8c32e97ba238c30e0fcf3d404cde0029edf44db10ca0fdd40d011e9386013fa6d934006184ff2),(4,0x906606106006,0x22f68c8ae41b619063ffe4099c0808a000ffde0007c67e536df2c0de5900000810f67941b277e56f3180c947dd2),(4,0x916616116016,0x3c37356e8b7b6027f11f944668c36c59e8ba370010e0e7586c5a055176a0cc8c239ce00050ba822),(4,0x966666166066,0x18786a01c60df214e140246d9a45168db4503da001a9f3f51010c5f2801a67b321b2),(4,0x886686186086,0xc21a68d06c5a026023a630000527d0ea005fcec239b005c33bcc3018d8cd1f9c3e08084201229800953446),(4,0x707607107007,0x201e4da08206d8007adfb4a0db6c493900206fd2936000293f423605b988fe5b643360021a7da),(4,0x717617117017,0x6cd23bf3d0606cd30c1640f210731bc080f4626db65837b9ca599c82321a28513fc80a),(4,0x767667167067,0x8c00a99ee0a0df2467abec34d0a81cd9287e30fd11b0580bc47316),(4,0x777677177077,0x2314cdb94d3cc9d06202557e0009e3a1b11b0101731b219a6d42b16dd04cc0d80df97d9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List ExplicitEntry := [(3686472,[(4,0x600400100000,0x4f5731360023ebe1300cbce82506003d2bf3628364a60e6ad80a4fb07ecc10a47322806cfbf60e),(4,0x610410110010,0x10d89d0f4d084327b364fd7c01123e4346db6ccd8002c9f6a61b6f59b6c93c109a288d92),(4,0x640440140040,0x236f9234b4609b0c0323b92d2960ec3ee136c003497f846deb36e8c0fb6f21ca),(4,0x660460160060,0x808efe4336188e43064deb30035cd8f4d908c346b9d250db2699a),(4,0x601401101001,0x565a30001d5f9902f267206e21b2751076b013cd804be5b00810000550f931d0fe6cda3efbb62de6da646c459bbec42),(4,0x611411111011,0x183600b56fe8a6e188c920062dd8448048dce00051c1d03006f2cd41dc3fc46a0f550d1d21b00574afa2),(4,0x641441141041,0x208b4c874db6688d589ff3a1a67be6d59016b4dcfd1b000455e0f9517980eadd7dcd80d6afa84a),(4,0x661461161061,0x2364e66b6c0046cfe49b00249f7640ebd83769853de7a60635f80025edfa3e21862168d0db7ce),(4,0x604404104004,0x316019b0068a8f929a00ead4e409e241fc02d205b4089c0c3536032daba013018bf8010dafe910db06),(4,0x614414114014,0x2afb21991810769a0210d551d380444ba19360474c7628c28c879402e6db649862fb15f452),(4,0x644444144044,0x182467800649ce8c11979b27ca37506a83701ec18c4798a6c5cda200281133484c5052),(4,0x664464164064,0x11b17bc5d1c506d9086000fd79043609b60943df301181d9a7b84457798303008af73072),(4,0x606406106006,0x2e07104c4ecc39b6da6a9390f4c1ba7e9a46db0003617b290007361e4a02e6ec3749bbc836d1e),(4,0x616416116016,0x11eb21a38306c866936df2004877b9623646cdc0e5e8e4db0313ffcdea),(4,0x646446146046,0x307b56e60230864c862cd85cda241801fc9bdd4c43939400b6dca17c361899c74014f08792),(4,0x666466166066,0x1b6ccaeccba034828bb1e401236d9989a44d6471be6043474d530db01d5da800a00875be832)]),(3670600,[(4,0x900600100000,0x36db78d80493edb220000acfec4d801ac17d246e1402a08e870d90000bf4f1660014d8fc2),(4,0x910610110010,0xdb786c7c13bb424c1de1e8642ba5804e3d804d80138a7f126f9e6c02673f742000909bf8e),(4,0x960660160060,0x6c81ad79c2c1b0538afa81a6da0197d46c2a6c8f3f66c0d593d7b3407397e84c30470e001f8ea286490972182),(4,0x880680180080,0x410d44848decb4b62523007add3d304c1e0169ac5e48935e00a58d8a7f1b318059fa832d800a5d7c2),(4,0x901601101001,0x1c48aeb417b150ab9ba3060cf3b1a7f3cd8d90002bcf926db74d00ac1ec9c436d98e8798386),(4,0x911611111011,0x60d9181fcc741661337f460c265b300006401fb49d3a836d92460019cd4f4610302d665d83a),(4,0x961661161061,0x310df32360e2e64c0130b425991bb46cd36db6f56d9bcd86bfd7a52e0089d1edc3e),(4,0x881681181081,0x11b6e602a060011eb416d0d02fc003406c685030d351b61d91b601b3d9a22d402602dff6e6cd00a),(4,0x906606106006,0x980033ffd6dbe4c1f5cf5034c0c000695fc620054ae6084cd36010539d9000821b81a),(4,0x916616116016,0x6c003d378261b35b5013b003f69d218019de79a40cc773003013bfc001c99c2cdb04cf36000216e8626c21124ed8b6),(4,0x966666166066,0x640f024e8136070bf42446cb049ac00cf3464c01607bc5b3f525bc20d68097669890dba),(4,0x886686186086,0x1404c1befd1c9b6c6d802e36c5a983d43cc8cadd5a0264bd2d20d583007f4af46),(4,0x707607107007,0x1b0208cfb7641fc100d9200606983edd27069320f352830eca71d41ba60017eec12),(4,0x717617117017,0x803833a0d405d55d8332868300323d606d59b50c081bbac001a6278291db862),(4,0x767667167067,0x201011b4c73000b12f14a0c0b041eddb08b7dd119b004307b3300bffc20762111436d92),(4,0x777677177077,0x3610dd663dab601d4873a001e81116c307408f4b8004e3d092c0c076df6eaba580288e83433fb00bfae744daa)]),(3838536,[(4,0x600500100000,0xd8060d9d6e1b17b6a843d230061f6a0e91b6430416906d82b9e8ae),(4,0x610510110010,0x84851b6c932c0865e4b73866143ad04c06cd7a1130073774a545a),(4,0x650550150050,0xdb6289c878bc2524d18001ae7abe6c313dfb76cd20a882228b6),(4,0x660560160060,0x2032d8008abc136db630c33c007fba2dc2003886c11b01823d83277fd066c24b5a2a),(4,0x601501101001,0x205269fb266cd32818745a4ac23bf4426c19b62b0046368ce),(4,0x611511111011,0x30ca0e28378cd851c274fa3100011a1f2f0cab50664650167012f0d388013aed002),(4,0x651551151051,0x28be66b6d9a741ab1602b345cd69d835b7c8402343d924c2dc822),(4,0x661561161061,0xc18d5197a0ccd819907bb4d8c214fa34e7644520d51802cadc81184cc8ca0b6),(4,0x605505105005,0x36e3d0000574bc446c012db7dbdb0ddc700161acc15db6cc2000704fe9b00099bee9fcda8a30727ae01a),(4,0x615515115015,0x3892ccbb12c51aba0536d160144dd16899bcdb110c001530bedf3640e2822),(4,0x655555155055,0x11bb11b7cc428c10c04a9fa395120245ffcc61b57d93dc9800e09e03600b21d78be),(4,0x665565165065,0x182052301527d158434da0c2e64d0917d3462a6070d981183fbf53cc030bd14cc62),(4,0x606506106006,0x687bef9a29b6db3100b934b5b6888261b0185e9c840023befe3600d9dd411e),(4,0x616516116016,0x3836d0c47dd983f4146ec036db35080d5e408c181fb44d9850ff506480dbef446),(4,0x656556156056,0x40142df72a600bb75004a1b2321350cc19b60a1fee949b6d1500da4f486),(4,0x666566166066,0x88804a831c82330432362a032f5e8cde0f1c0694a0843c00bfba02d300a)]),(3850824,[]),(3704392,[(4,0x600300100000,0x155e8dd180f88e0004cfd10a04513800369d0c8e1d86ed362a6d9b9b0da4f00081f90672e018037f6d002),(4,0x610310110010,0x1b60064def8adb6dcb9816fc6fb7580809fba7309d9a59d809f63ab4844142550cc1a),(4,0x630330130030,0xc60281f5c810c00c61a82b934076868cc15d40bf8ffb64d91ebff90f26c001d2bc5383600131fe16d806a9378a),(4,0x660360160060,0x6d479b1ad2469698933ba36224a480001026f02642127ec5bf30a17d8158933c828d805be961012),(4,0x601301101001,0x23110db266d81300581d113602b7ba09e95a9f21826db6e2801bd43d8a),(4,0x611311111011,0xdb63ec52ba39b6001069e4b1a7ba8033608392fb0a9ba00a0bafa4b600cbbed93004935fc2182c5a22),(4,0x631331131031,0x100c9ad3f460db6d5f8e0c4df506d001b0033adf8cd801583e865d14d11360679194026c009b27ece),(4,0x661361161061,0x2836dbe10db953661d2bd80f12669688018d0fb255b9f43f0c0023cfff8f6b46db96),(4,0x603303103003,0x70d6e64db6d05bead11230005287aadb0004d1fd1fe28006a46fb22836e1d058f940df9b208c7b27a62),(4,0x613313113013,0x882d001e95f469049c660cd9b643236ed8866dd29a3f36c0343ea0499c248d9a),(4,0x633333133033,0x3103e60bd04400124fea140db17840c16333efd40004fef666de215e79b686c00b1dffa),(4,0x663363163063,0x1916b60054fe6ad41b62e34a1d256db6421d0206db60fcdb000509ec6de2),(4,0x606306106006,0x25a4d08cc07a196001d5da3b986c24c8fe5029b6c85e2374c54300c393981c8022171a019cc362e0cfba32),(4,0x616316116016,0x808ebc0054cc2093c20a6eec324c5e18ad1ab200704fb46200a03b425b7a9b6000680fa50c5f4f5c80a),(4,0x636336136036,0x86007de9ec6c6c50d41510c131fc00403e86a6498123ef78db649005447d823094d70012dfa0a),(4,0x666366166066,0x603775840e401666880494002acf0830a0ca061cf46b36dbf51991f64d418bf50d802943be0081bd6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
abbrev c10g10 : List ExplicitEntry := [(3573320,[(4,0x500300100000,0x1815778000917d9077cf800815a222ef5e62c4255aa9d812622ddc00445a3adb6f523600127dfe1801589fa7a),(4,0x510310110010,0xe27a000639f62d83847ecd360032ad8251b6dd41139c00abfe41824bec62611a8d40d9806c38fb2),(4,0x530330130030,0xdb85800addd0d3600a13d92451c9194fc17410b0bea0491d009b600184792),(4,0x550350150050,0x163dd1c619a3f73501459f3e00260f036d80090ff07c21b236468abd05b60857c00320ca052009723f86),(4,0x501301101001,0xc07f79b404b601a4308218807913001634d1510000b2bdd9a369ad5e8d3c400f667a0a6caf5bd1904326),(4,0x511311111011,0x13f7313626d7e740a9b6c1a084fb00340ba3d3047c7001279a1189766c43426adeda0c376),(4,0x531331131031,0x1a00470d41c20280f5f74cc36e894039594d6024992db64986023f74ed4009e7c6c6a),(4,0x551351151051,0x2861e5447432c087760011abb16a41b70641c2fd0026da98e4d3800834d2593228302657efd2),(4,0x503303103003,0x9b83203155ce6665ba000717f44600f071ed8102a5321b2d812efe9cb72079e2d1a42),(4,0x513313113013,0x2236639e07bb809ab992234118002d6f76e50db080fd980236f38540260d1ca30600fb7df2),(4,0x533333133033,0x20a0fcd80b57d826180869e406d01ccae1022081b6a600a37082189016a2ad0cc1aee437ce),(4,0x553353153053,0x26007697ebe81846370ec2b301051a6a6c021103f291b6c53007ac2fea411d8003ece945007f7992),(4,0x505305105005,0x9b536379a8ba3918029e67cf030c8b7800552694f250c555cca0a6c1012630d9680a0531fda2),(4,0x515315115015,0x804bda3ac118336908641800a35f44c0258d016daa19db803c37334c11d83a316),(4,0x535335135035,0x210643454f1c0195720dd9b01184d435b6c0116bfb2236ce81ac398a95c052c68c6c39e0ba832),(4,0x555355155055,0x36c009d9f4d088820731f016bec4ac300010b783203cbf80053c721d8430aa5e06c03cdb62db00edbdda)]),(3675720,[(4,0x600300100000,0x61b646db7e9b6e0db76cc4055ec0988ec455c0253cbf03621b45a42),(4,0x610310110010,0xc0f475b100203544c79837a3bb60510d41f3283887510dc808636d1510668c82aec04a9a02),(4,0x630330130030,0x404d5e9ad00173f21e88dda22b6a069181b7061870e3d193a0508239f9b049bb9a0a),(4,0x660360160060,0x3641010c00080feee80142e9cb6d8001d1fdd33ef381225f31798514983681ecec75026),(4,0x601301101001,0x302203a84ba185144c20348023f3d46155e8002eaaf57ea1b6f9683b646c926db6182),(4,0x611311111011,0x46e9c803ac8d1991b3063c2e8004d1e8c44e7791db214be41b2622b3dba08192),(4,0x631331131031,0x6db7e60a79380085fb41aa6226d46000311f4653001135fc3c37dc8666907acc1ec76000f5bdcf40dbb6),(4,0x661361161061,0x33b790f5b6d9300449c821b1c6378400f14eb46000a6abe0ce56f3866c5de5ce946d92),(4,0x603303103003,0x360642ba19e815857d0936d098390a26a0c9b6c540bd1dd83a6dba36dfa),(4,0x613313113013,0x20194130001fad40c60005dc1f2ac1b706c003c6f66347f4736001c7fba621b7e4c05707402),(4,0x633333133033,0x2600c2abccc293e6ec3042eff190e1e6dca0fee436421b604f7dd0969d1820f9cc182),(4,0x663363163063,0x386fffb628d90161d1133cbb0004855fa685b7e1e41ac4600ffc69051b6dd98619668ab6dea),(4,0x606306106006,0x604a3a32c9815e404d20ca750610393623f9c81336c003059ee62ff5800c236051088126ccf8aa696e),(4,0x616316116016,0x1382c09b3940ac6dae80051f3f050290b7491400943e0062a8f144003d58cf4760a5d7434db6ec9cee816),(4,0x636336136036,0x38365025c3ebe431186e8860c224d31215f00f4fa326d8004bdee8971e8372f930045a71b300da75811e),(4,0x666366166066,0x180a71fa0e1d01bb4400b03ed82f1b61cb300a44cff1191536c2feacba1286dc2)]),(3774024,[(4,0x600300100000,0x1b740d7880340509302d014d9a86013a9d2128120d878b7bb074b034206db96),(4,0x610310110010,0x1b6ccd9407416ce7a9b6d0a180465d40da7041d8741301d55b50d4693602c0f21e6204f328182),(4,0x630330130030,0x801f8f7a6c0b717608a1aff8400007bbf86c804768e94071aca0436a0063886a149b3402b6d82),(4,0x660360160060,0x1b60a976fb536dc3cd8698be0004ffa62c05ec5d19936c04002df5ff4436dc300254c7436),(4,0x601301101001,0x1b6c120054a610526d9195bfe003f0e669b3820fde1c71d1bbe6c80b05c9d00a36419b75a12),(4,0x611311111011,0x30185ea085006d1f5004468989d30cec031002f2fb784800354f0001026616f91b6ecc809dd19a),(4,0x631331131031,0xdb6dd8285c0249d3136c801d298d15f6c0050ff24a5f46e536001fdf07e6db468b1d1c2),(4,0x661361161061,0x130040f9f063505600cc8ba6a60c40e94306c930aa60fcdbd6400010b79a),(4,0x603303103003,0x36d4db0091f1a207a60828c677980087f474c1f0f802d21fd5183164917682e6c1a25b21cb6d82),(4,0x613313113013,0x800342f7a6102ff62111b6aa3000bdcf0492054b0821d6f436c615365a6a68314fc9d1246dca),(4,0x633333133033,0x1002aaf440c30003797ca6d485f743a0e8c7b62c9b1f0d7e8636e58c1823646e8186046c7dda),(4,0x663363163063,0x9064016685e60eb0d45ec151cc73cbfcdb72350e6034703e6d0091dc4f436c001187d19b4051f86da00086dba),(4,0x606306106006,0x194000098fe4dbd4db23ac12827618233a3b0e4c13d74548c0c78b4550c013dfa852),(4,0x616316116016,0x6fbe006f5fb110385fecd0baba1bb76d98b166d41d9824168d4d9d4e9a0a6db05b60d7185a02),(4,0x636336136036,0x9b68510d92039661893d38c077cf72cc305ee86d41b02eb3d41d30044dd18c178da3a),(4,0x666366166066,0x6c44fc3cd8c2e2c3a2d9b6e5160266282c08020196ef0d31086d530ff6182)]),(3716680,[(4,0x600300100000,0xdb602cef5e8e5b000754faa4a7c0683ccd207b6fd980537c0010834e3698b1000a75a83a6d0078b58e826),(4,0x610310110010,0x280132adc801b01fa350748981edca0c01d7080d98843d10210780a6cfb1898085f800599a630ba30089f9aa),(4,0x630330130030,0xa001027303ac10b16438660a457d81330443dd3d18aee6e56d9401300455b0d9a11b46),(4,0x660360160060,0x9b730dca72051baa9b002001e9ffa6236a10035274b4430071cf7bb141ce),(4,0x601301101001,0x602837000938d1100afaf40b91a496b46d1650066d8054a5792c360629c3440a5400d8b90663096a0db2),(4,0x611311111011,0xc090347462195e0017fcff6384e80081333fdd0d01bdb534e4d84a06d68820037ef457133e800829eed301fa3dda),(4,0x631331131031,0x1b000704f99b06ab660e5841800ad0ee92101242b44034c3bf396d8003b4fcd36da230027abdaa),(4,0x661361161061,0x6c01807cced3fe019ed8410e6db52c007def43a80106ea0c6c0056dbc136ca813dbd0e462148c00463a1a),(4,0x603303103003,0x4ddb2a939b000351f34e22aa7db1289b6c02dee8dd36daa5c002e7e8e804801277fab11d321fa),(4,0x613313113013,0x2110b68dfadd004ad574a7528fa1b54213454001126c232163081800145f912806),(4,0x633333133033,0x1c823a93190c88d22dfe6e9b6000ed5fa23fd800438be2fccfefd87a661651b4829a6c0017f3eeb6cc7a),(4,0x663363163063,0x181a09d3d337821e8766d899ebce82602e4e4818a7a2ce9e00492fe43fba3729b6d92),(4,0x606306106006,0x9bc4c423bf58150c6cc02fe745686d823591ca0d301ba4f64906053991071e2c008fbf402),(4,0x616316116016,0x160cce617451052a5cd839b0747a7a3932522016d9e86a926ed182a1b74326b80203d8c6),(4,0x636336136036,0x8d0309f780d739b45400284f20536762f600303b90648df2db6001145e49b6d9069fd1c2),(4,0x666366166066,0x1008ca95fda81a6d81018d80010b7ba6db95a0330a3f42260e5bf00030bf836db16)]),(3585608,[(4,0x500300100000,0x1fad00b993a19323144f7ed0d100089fda1b19f26c87c9811d3ec3059972192c60d58a06dfa),(4,0x510310110010,0x181f60e4db7e840990d92c4fae01021e843236c113fc037b36606f88dd2c0c9f3002acda0a),(4,0x530330130030,0x362bba7a5182e5e41fb3227c01187a1c8d800362fab186c6c8814a2c14eb011b014a68fea),(4,0x550350150050,0x4db34e4cfd8a6cb8026129780102720e9b0355b7a12049f688e6d800777f1047fedb56),(4,0x501301101001,0x32069a841b6c0b042e8888dd221b54d80034aff1804609c8726c3e579c20122fe1030156dbd806),(4,0x511311111011,0x1363064678004a4d8b7e6e365d9e8111ff81319ea0e93003dad8b117f4d4c05d4b4b14bad1b2),(4,0x531331131031,0x26df8803d75ed9241e8f090070cefa0d4cabc474b386b77aea0a8cafb4000c35fc1b35d1bf436),(4,0x551351151051,0xd804e76c428c037bf6ccda279c760123f4cf20fa200286d928393e6d9840d82b0aba02),(4,0x503303103003,0x4a1030005e22f36483000145fda601022173e4603337790208005b67b8621c48773b04603517a862),(4,0x513313113013,0x93ee401302301c008d3a05360097ee86106f370cc19d6f40a466a82189d9eed00d800653eae),(4,0x533333133033,0xa000e84fd880102a760aa025b234510e7a3748041358001b4e9ea3008e2f424540602366),(4,0x553353153053,0x181a0530114b434c0230f40a2d460217e101a2c087252074836200fe00266f4c4db7c6d80045cbf8be),(4,0x505305105005,0x10b52743630c2fc008523f587f7800463f240ba5fb3498980bdd800407d01b4e146db2),(4,0x515315115015,0x6d800840fe0db6db44430537f646db06610a3800fc69480880e0010bb2c024653a836a5017eed856),(4,0x535335135035,0x80955db0cdb72a11cf3000c8f9908f9cda26d8019c74d3600ab3f72980780a75de6c000953e5e),(4,0x555355155055,0x1b606225339a2b061eeb1a49b24b1ea72000b9357e3f6db260d5bc80cdb06)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g10ok : ∀ e ∈ c10g10, c10valid e = true := c10good c10g10
abbrev c10g11 : List ExplicitEntry := [(3688008,[]),(3786312,[]),(3327560,[]),(3670152,[(4,0x600200100000,0x8c04fe0e425b60048cfc5236ba44fd1a201b368fde557ea0f88d8b16e8f8052d87c0d421264974a),(4,0x610210110010,0x236e16c00441f05404536dec8202846e0008c7a19a0c003e7fb4d5b803e9e9282abf6d890df6b9016),(4,0x620220120020,0x1418cfb813a2c8038ff62c34f1a00004fde66c002edfcac47078024de33ddc45fe00157fed188e8c09805a2a),(4,0x660260160060,0x1b6de88600f6b8000d8b503664218b9e0005aed116c1097ef5a4c01807c79ad82d86f305336c001fa7dd88e88ca016),(4,0x601201101001,0x436d88be5c0212e86d59b6000d43f4360531ee81621d00470f70000595a2a808b7f60000709fef36442a6e824c8067794c2016),(4,0x611211111011,0x9804b137f640039678b26000b1e3e1e98290444ae746f0d812724ec73cdb660b953b4a3400c73b0d82),(4,0x621221121021,0x11800ec3d59b0145d8f9a24819cdb73a100240f6e136c0cde6bf236055f968cdf303f5f622020c6),(4,0x661261161061,0x8c001cdfb36d8003fde8cc212d0000885fd7b6cc08d5442ed4482d4001198de4b6c1f3600aa66fe0963a1b2),(4,0x602202102002,0x1d078cbf4250db0710c0664b000483c20851d5f80039b2fca46c146cfa1220801bddf98622018f5cdc9000c73b782),(4,0x612212112012,0xd9d95b39011efd900005e5f04db682119324d5d4b69074c3648085fb0a2fcf900003fa782),(4,0x622222122022,0x36b2ab7800133799a1b01f005bcd36c0c237b61d30000fefd24c790e450629b7610000b21fca),(4,0x662262162062,0x37424725a1a871b080b5d835f407cd000fc41ee603eacc000425a5336dbf5b006bcf6e1d19c17001d89a528183a),(4,0x606206106006,0x27fe0002fdf1260052cbf45307a71e001059fbdea418424ccfa22a1c1a7a45def5b029a0c1e6c8070afb96414a63c000683a12),(4,0x616216116016,0x23000ab5e4ec889323e1bf21801d1be2ca0d90744de01800678c00080fa823360501e77da46c0004837ba),(4,0x626226126026,0xd80ba07a4b35a01a230068d600027fcc30c9b87c002e276a2000e8bf920d834079f2600a93ed81b058cdf5056),(4,0x666266166066,0x746b80723b983d167ee0c1be6c0c6047236db123003e56000183682d3600013ebc960dba6db7c681b86)]),(3739784,[(4,0x600200100000,0x1b004e6f8d500a17d80014a7604981c9fb30866cc9e5184046184032d41db91227cc026c03f7bda0f6),(4,0x610210110010,0x60f8dc006f3e8048399080bce507a6f3e6cca35f00b867463360077d7b178a0006e12ff132a44ec0000eede4db6dd2),(4,0x620220120020,0x60c00b64b7dcd80652afe5e21b606425e29f61d3601bf7b95a01ba34d43911a822360013af82),(4,0x660260160060,0x360116fce9862c7680940031cfbf26c536000196bc0c040f7bb4804717b666c49b59cce),(4,0x601201101001,0x6d335160023eee1710dab36081fdb7c236e510bf506ab283164db3180eef18003aae96),(4,0x611211111011,0x6d82cab2189b74941b00a71e369800f12f1421826c0270bf4466db001c8bf06d8f401a2a),(4,0x621221121021,0x1c18051763f2728bb1c002777503443608d68f9dd4049069d898204973700022974a86d8310c00101fc84104a6d634d6),(4,0x661261161061,0x30c7b7b6dcc284f3c7e6176b643b4d8e6cce000551d81246d92c1d5df4029b00302e6142306),(4,0x602202102002,0x46c01a09ef08efa003924a7a3e627c0c00493c482000485be8c46a6d8569579aa6d8984e9668dea),(4,0x612212112012,0x1b50c408843b0ecdb661a9fe067622d81730192bdb0486d8001cebdab34dcdb00ac1a1fce),(4,0x622222122022,0x69035702600e59b1a9b004f7e41cf1040d600032771b98024bba821a6648008eeb800078bc291b46),(4,0x662262162062,0x18133de4093600076df3500e005a41a1eaa0e84801607614e07ebc002dbfd26db3155e8d92),(4,0x606206106006,0x1b016b49800028bd807c46c7c00a43bed191ba31808e40000e21f6980c911ee4db6ccd801591fae21acf618e),(4,0x616216116016,0x2e4f5070181e43c47a3f3641dd7805596506b20072b7000078ded1000693bf1fc9b000ea30000c47e4c2c69c802),(4,0x626226126026,0x3704c0a70001e8f60db1171ea0c9873e6d042d804a0fa11303f0e758458fb354362b022858001447412),(4,0x666266166066,0x36cc6781a0002f1bc54830655d0dd988243800636d0530c4b78007b2f5043604205d0986b4346c4db6398f9e0001e7f3a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g11ok : ∀ e ∈ c10g11, c10valid e = true := c10good c10g11
abbrev c10g12 : List ExplicitEntry := [(3838088,[]),(3711112,[(4,0x600200100000,0xdb68b6db34d0039f5df78f6057078003b4b62136db23a158f1c00b1a789ea1803dbc3c8d8861a6d00a),(4,0x610210110010,0x300c7b3015e283e1740b40b041ca906c1f331e6a9b01125c00189dd00b66e71e7402200664f3e0a6dd3e),(4,0x620220120020,0xcddbf800515cf4db37cc33534626d4025e20f625079d9879b001e36103a6db761c0c0093df9a),(4,0x660260160060,0x65523f003b05bc1cd157ce88701cd4768cf4008d4f43391b0cf7964305b001302f74db00b3e1ea10d92),(4,0x601201101001,0x10411c870d36530005e7ef0d848d6e00064dce9e2a4cfac0c6d800b9fc1c8db68db6003afdfa6),(4,0x611211111011,0x2832080193ac001247d2b418097f57e62353802a674a38f0c0135790c50593cc9903a1f3d07e3d8a9906da812),(4,0x621221121021,0x11145d8e000c2ad844492f60084f1c82a20238b003cecc1a9368cc05ee04fe1b50d936da0a0d9a),(4,0x661261161061,0x8cd86d688f9b16085ec48007fb50168dbd680813d9180925800653841a900a0bdc284566c3a),(4,0x602202102002,0x6cb088b40000eccf7318307c4e304c1e500a616fe1051b6c01d1bbf0901e4326a56168c817e1800fa1a2a),(4,0x612212112012,0x200251f6dc4cfd823101330f800255f8d603029c8354a1fb6c84985e45ec0002fabcca4f0e4b00008ff95e),(4,0x622222122022,0x48330cda60e30148d1032839f360003865ecb601b2dbd8bc9f1b236b7f9d1199180474da22),(4,0x662262162062,0xdb1183dc0027b6e136dba6db6490b56f798868ffcec2a10c0139fc69b763f5d001544c000713e251b46),(4,0x606206106006,0x6db350d8223011073bc19809f95d419365b3def42144580623800288c860a8445da8e8ab6dc2),(4,0x616216116016,0x10479398000f31eeb40022f8ef145b97413e40400012cdece0c0f400191abf83f1cd1318376c3003353da2),(4,0x626226126026,0x907a30db66cda236e5f367d85f6c08c304ff727a5ac047cb90c9400498efd2),(4,0x666266166066,0xdb009d9ed915ffb8000821e8860a6db668c31e2d4bb8db77314e13ef84312dc560006d1f4a)]),(3580040,[(4,0x500200100000,0x2606c8f800110f1341846e879594180297f7a90040c536c21c8b68490008597fd9b03b147307ac60d82),(4,0x510210110010,0x329b4762da002b15fda3109edb6c4d8031b7b689812abc002f1078b90036e9d08d36c0a5ea7fb0402c77c80a),(4,0x520220120020,0x1436f4c4e4e8f10a4f780000f93d8da0425bfa0242faec0062ba53a6c96801197db34da2),(4,0x550250150050,0xdb158d29761c50368cc012d7d9084262003a7f992007fd35e2cd1444361e0486a01ce236f426),(4,0x501201101001,0x36003e87b093580b7f00085b6019b07b4bb624cbf76000033df8b0206462d5de411d003fbc0019e721021b46),(4,0x511211111011,0x4c0003d0fa1b6dd2a1c037553ce18364847cf6f8db62d3686d92026),(4,0x521221121021,0x800285f636cc00e3e2682e70bf981836c28fdfd100518012f7304400167fb045b601c2e3dd2),(4,0x551251151051,0x55060156b000207ea5b0021861fc79911b184a100166cf459019fd984260567f6f990cb002),(4,0x502202102002,0x800581ed6685ec4a236d933015b574b913fd9eeaf174d21d6f3c66c0019cbfcc773a0a),(4,0x512212112012,0xc30114053cc937e0162bb0669b000c157bb006137fe111bc30d80079b7f30bc3ec002aaf98801e92ec62),(4,0x522222122022,0x180666b8840071df62fe63912d84519fe008bda3628ed5d11a9045d08c96904f81c00061ffeb906f4356),(4,0x552252152052,0x65574c862401baf75b1002417b0308dbf000ffbcae4c608d011b7c01dc35e89ba18fecda7d06c0012f7fa),(4,0x505205105005,0x605c2fa40c4c25a39b609a3340500002e1fe2d36d8187dee43d7ed20d93313d353d852),(4,0x515215115015,0x102d5346c490310fc31a87adb2486006113f288010acd209d3d97641b661a10051673a),(4,0x525225125025,0x30083be00073e761030430c1c1d088733e84122ec3d28006327d8a49809a601f05021c2),(4,0x555255155055,0x60a73c00849c000140f436db00069f7e8d04679ec1846db94d41837c9a80a6c0f4ac20a3607397ffaa)]),(3752072,[]),(3850376,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g12ok : ∀ e ∈ c10g12, c10valid e = true := c10good c10g12
abbrev c10g13 : List ExplicitEntry := [(3736200,[(4,0x600200100000,0x612d1c2d8030e83e4986db03601d6f30d51180ca4c8025453fab9b29b0760090d82),(4,0x610210110010,0x1056ccfb25b40974e68a6c4893168edc40040dba80230027d7b20c0133230010dafa35f36c005237bb26c380278f3a),(4,0x620220120020,0x6015472b4180015dbdc3c8d51a6e6f8f5c4a70015c8ec4a40035f6fc8f25a356401c9ff1ae09ac15d832),(4,0x660260160060,0x687e371a360604c09ec326db14f18cf41920fd3052790d9b644d5e003ff1a1a081b7acc049a08fc2),(4,0x601201101001,0x1b6c1081743151d3506d8b2836f1d0c039f73332082d13a3cdb001f37b14d8ac04cb79bc8d92),(4,0x611211111011,0x13600510c00040fe8b6002f3feb3076dee56266990cd2568d121fd056dd3e96ff600aabee56),(4,0x621221121021,0xde34009a7d4190293e9ee526000bf3fd200f3fdd3900960f66600ca70004b1cc925d9a00020df0460dfa),(4,0x661261161061,0xd008788431103a0dc00463a5ba6dbe2016bdec540ec3d169836d9a),(4,0x602202102002,0x3601b7be724180041287f3e6b01cbd9ce0436e9b6da27eb46af88f081307b003040fb2),(4,0x612212112012,0x8dc2d036db35300ca2f6c300298e0013576a601eef31537afcc0965e43b7e203f9d2),(4,0x622222122022,0x36c0047d7e3edb779b028cbf9018601c05c0044fd498918f0050c9e2ceb1d1bf79b69f874b3600ddf3d92),(4,0x662262162062,0x2000f233ed8c4ee3ea069683037f22d0cdb6c5348000551b7e13000037dfa79b6dd918108ef7466),(4,0x606206106006,0x2007eeea04db20795563a524001945dc38d5c0003d77dd1a6ef2049b64900f53e00bc64ff88c369f9fa),(4,0x616216116016,0x26c00fef0002e8e823126af3f64064dd0e96c8432875a6c02337db3a8360232ec9001845de202984ac5ed9a),(4,0x626226126026,0x40492d438c011fb80005cfa12a1b53600131ff7e9055f6008d3b0af1a3e72405e9a93d6),(4,0x666266166066,0x103ac7002d3f9a13709884b741420a399a4600c327c511ba41802e070b760002edd1d2)]),(3834504,[]),(3707528,[(4,0x600200100000,0x100955ed120d801f1f3f5e2830006e93eccd61ae6c1b493694c47fa3258560f6000a93e649b2),(4,0x610210110010,0x323006f1e01f40c0003ddd012002efee164b1a1b2000c1e7f8b001047d5e40020fbf4b01b03c0013eb5016),(4,0x620220120020,0x2aec800011dfc4c8ad7d0985be7e6183b3f50400db68e942a67801855ce9812d4f00013af413e4d09d2359d1a506d82),(4,0x660260160060,0x1b0be2e3a3040aa281ee18a146010c990e8d800e14fe4d300053d3c4a93b002275b1ce2dfd1bc5b6c0007b8fd2),(4,0x601201101001,0x1919a00e6806db24caf01c009287c8944786a7d0f608a9fc01ac5e3c0c0ca5f0004d3f73d36c0014e7ec4f9e),(4,0x611211111011,0x118c72e7a1cc3c0b993f5a61a26c8c81ec99b0001dcf928c1d6e78000b54eb7886425d5a1042de034efbd92),(4,0x621221121021,0x30639c2002065164364a6a8556007133940c6db74987a3e00839c0003fa63011b695fe7437cdb7c6c000830fc2),(4,0x661261161061,0x1fa9e00e3860000ea34a4a0000d8fbc9cd600002c7bccc43b0e9bb094407a362720299dbe77d203d2d8602b46162063eb6),(4,0x602202102002,0x8c21f18015e70830d403500278e881a4d826702ebccd1a181d63dd336d23833ce1d803551c802),(4,0x612212112012,0xc0e5938000fd1a19b83a2774c66db53609ff306fd36c00853ed860012c720c9017e9cc998018ae3fa7e),(4,0x622222122022,0x61335fdb9b0009cd7f2948011677d8236d8003c979a3da7e6d0db03300ba03c886ceaf000326e6075a02be59a872),(4,0x662262162062,0x6c000bb7d93003b9d8b4d8008a4fee4608ce9ee918f4805d5fe4196db6d18be968d92),(4,0x606206106006,0x6c30e9edf3e5b6c000953fba9b025aefa3136ddb6d100c0f2835a6008e8c7bbf5000172fa2),(4,0x616216116016,0x183602ec094dbb4e0b8f03980b46c00838fbc661dc5e002766ff3600517d02e6079b9e40d8861496ef3a),(4,0x626226126026,0x327a07b7a62e64d600490136dfb388b9a3c851b00146f7dd36dba708bef774a),(4,0x666266166066,0x30043265059b07e73ed508634b9b4f742156e17a12404fcdaf44811e4c0201f281ea2008c74b50d92)]),(3576456,[(4,0x500200100000,0xe4025700498169c300892a3d82204d0000c59fb30b6838003c364344918b9bdc70834a1b04b003b5e7b4264f8fd7902a),(4,0x510210110010,0x119155050c9b2010080362c821db3083d100775f79436389b174366db60317e9df4483677b841ee),(4,0x520220120020,0x98012f2ff1b6dab283600c75dfd91b600429c0005cbcccda049ed4e5300212d1530fd99b8382826026),(4,0x550250150050,0x54973f5b6d926055b79416209a13801257a1936d8102da700167e8c52a6720d05060ea0df6a),(4,0x501201101001,0x11700c814430083fd4a8504d437a9b6007fffb3360a8b878404cdb62b29f6c191b0000b7beae),(4,0x511211111011,0xd80a1468465094c01e97f6a740dc31f3182bbf6a06c9c2a07391e002bdaec4c00d8bc818239ba),(4,0x521221121021,0x6db531195b407e61fd6f6c0400460378b8bdfc0220f9011b016373082dca002bcfb736d9a),(4,0x551251151051,0x436c34ffe07152395b60f3c72a43609026d3c01ad98f60ba0034847bc4db60b9ef8c08b6001253f0e),(4,0x502202102002,0x1b00344fb62f40a3570000a97ea91b0c671e411b34cff9b55b00212f7ae60135b80db6001dcfca),(4,0x512212112012,0x36c0fb75e430bfcf983330db6e9460016d3e0f940bf45d191e0580235004db006076d0228068fe0018af5a),(4,0x522222122022,0x21b218faed60c621b484aa77a199b6002dc7e06107db0009b2f901a10fec3451b69b10bb7a94d46fa300031eb430c18a),(4,0x552252152052,0xaa3d32db6c5236c0023e5bfd920f4000048bf28430001c7f89b00163cbdbaa1b000927de84d8a),(4,0x505205105005,0x4c02a09ea3605a8f006603fe94dbc36fd36c7fd77f4086d80004e1faf9b00833b02aafba001e64e5072),(4,0x515215115015,0x402f9d1c0c0a0c5241b6c6db249003cbfe000826bb14306160b582df36c000935e21d57366),(4,0x525225125025,0x301425c7a3db0442e0011fec5b31053c80000bb2bf1d3a4103cdd58701b6d1f84383001c066c2a),(4,0x555255155055,0x4107602f0012e6750b36c2a4998404c98c788d20a21c39b46461a2d80289afd7c60c01383ef868c03c2e000bb990e9e)]),(3678856,[(4,0x600200100000,0x6d9a801bf784048660600aaba2336db84db6c560d8839237b1f32b60780140afd1b60027678a),(4,0x610210110010,0x3601a8728202e0036d80e04d4148d62b73b110d8000a19fe3033af8001097d3f3641118036ee7aa),(4,0x620220120020,0x606f2fe0003383fcc4000ce51eaf88ccdb5cc00003e6f76b6001cc9e446c9f3a00dc31ea103106c36ee),(4,0x660260160060,0x3600113fa1823dfdb16838d5800c9350e36c5340b00e1ed0df61a3bfb6e6c00027bfda),(4,0x601201101001,0x2600abdbd9287f40380760003ff682990386c0903c015cd6f9264248dbd1d1004e59fe28804187cf92db6c00055ff8a),(4,0x611211111011,0x843e2006123330018709e5c89b0026f738c823abe001dd2ec1a6d8a388fc8a60771436106b3115ee610451a2bdf2),(4,0x621221121021,0x10041f46a16420d844af9d3400117c3dd604aabf0002127e5886d8124e3944669b02d1f800390350010000917f82),(4,0x661261161061,0x500da790d4d827c316c22400a29ebf49b56605d5ec13f59a344d800152afb582377b64e),(4,0x602202102002,0xc517b9b941b0fd80001b37cbcd15e8bc002bef50230e054bb74e4d87d41e730727406f69cf605407507b523006f53d9a),(4,0x612212112012,0x1006867bda85abd0c136c4dcd5ee8bbcac695f7406857a1a008c00c0befd4cd9c0bf21d3d8087db9fa),(4,0x622222122022,0x929002bc4e7520870ef6c56c0484df7a9400fd7da9b6c11003c93d82a0d92),(4,0x662262162062,0x1008e0f47250daad9000490adf666000fd7eab06c04935e812015b64fd148302c051d389bc6),(4,0x606206106006,0x47feda0c0f4002aa600053ae8c4d2305136c0a6c00864fd3125fa8000ffdbc98804173db1b6da2),(4,0x616216116016,0x3043e3000da74448e9360013bbfe625f2300175e741250004a9eecc02bc7b14c06d1fb64649edb76),(4,0x626226126026,0x4d97e6ecd4024bda00ff40bf9b65027e50c16e936c077036fe36dca),(4,0x666266166066,0x179f002e2e5782222c8003cf9f87230009803d8d804945bc12c1e020335c2888f43d3b0c1cdb0005a77c0800d9bd92)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g13ok : ∀ e ∈ c10g13, c10valid e = true := c10good c10g13
abbrev c10g14 : List ExplicitEntry := [(3719816,[]),(3818120,[]),(3588744,[]),(3703944,[(4,0x600200100000,0xd8303f3813605c8f5320001967c8da5169d20249867acea0e9400b93c81b3694caf7042846),(4,0x610210110010,0x28360013b47a18000eefeac509cde30675c01e768c950c00c8f618c737f4003a7cfdd3606fe7d920c8c47eda2),(4,0x620220120020,0x7a6e009d277c0db6cdf9b000c2af230c56f940d1173390e0c30074fd80320341f669b00131fb2),(4,0x660260160060,0x6c00b0ebbf55060136c7b07360bf5b004c17600ea06cdb660cc0b23d02c3fbc837a61729e900a),(4,0x601201101001,0x10c016d12fe14ff400046df46217f300016cbcdb6dca6e8028dcfd192339d554d20461eddc00f8721b186daa),(4,0x611211111011,0x311a2f376db00be06000294e94d84c2adee8da80b7d6cda55b0a64ee828c000ac8c00021c789856cc01757433e),(4,0x621221121021,0x12606db46094487ad0c180726b5c2a13b0236f4b9936cf6006c08ea9d824d800fd7036dcc4632d1ec1a),(4,0x661261161061,0x36d90800231f72886dd36c0c5fedb34db350086f5b1e9b6c008213c546d929916c4a),(4,0x602202102002,0xcb1c0e6c1f6e41b66c61a07635f9b0083bf5302a8f72886c0a2346000349bd1483c671cc4a00c99d8003c89a2a),(4,0x612212112012,0x4300213f6050004198600a69b912780b99ce96c891c613b4218003577eaca0dc3ccd87742),(4,0x622222122022,0x4601daa1fd3a360d0bd1a638ed58124720000a23c0647a1b3007497daadb6dba4dd1b6dd2),(4,0x662262162062,0x980c49e4340b99c004c77e9984b200135d80009e3d10f0296cdbf49808e1f6d532af61b62be507a6d804001083d92),(4,0x606206106006,0xcb37d8010e7d26c937c26e9710c80b08d6760684b5e6c507dad8c680140f3001b6b01b3c01a7a),(4,0x616216116016,0x6db3186000fd07abe6d168aada0126062679c536011e1b80009c5f70b7f9800033cf54db64b0366d800428f41a),(4,0x626226126026,0x2300d02f47144d8069ed1b265b2ba118215f9923fd3802e4e0000683feea004f95f783918455e3ec85031b2dbb802),(4,0x666266166066,0x6d18195a134428002887b74848ed0001957a2d80838f42405667000a1fa3b0947800347fcde6cc23eed3be231356d1ba)]),(3572872,[(4,0x500200100000,0x2504bf80070dfcde37df007fec000603d1534001ae2bdc800c47dd3171bc866981b1e2d1ff603240230ee000124ba536031cbb9e),(4,0x510210110010,0x3600915e96c01757202d20d800ad52f56604bcfc7da660006e71be5f6c058baff4cdbe583442df3f42),(4,0x520220120020,0x36dba101834e7be49b68040c136003a3f9adb00ac19fc5300664e0011a72104022b2f432),(4,0x550250150050,0xdb02e6f600b64010a87d804493d0c0009287829b6e18a04842600067feaa6db6d9b710aa4e8dda),(4,0x501201101001,0xd800953502212b560022ad40511a250002c67d8bcc4351001bff00010ff5a6c016af80002557b36c5bc976c20d6),(4,0x511211111011,0x9060af371d29d8785fb946189b6db05b11916001f8e7e13fe8e9286dbaa0982),(4,0x521221121021,0x36c03f9a74136c13cfa47e26010a3a5a6001d783f9880083ffb610db76c9b6cd86c02bb5cf86),(4,0x551251151051,0x3283722ec1c0044caf54f2987ef2136a997ad7003e81c8237cc8db1d40c9b07efcbfeede),(4,0x502202102002,0x304067a08db24980b8660005fdec141fe76981069eda236369c9b290a9c208300fd7dc2),(4,0x512212112012,0x1b6c918ae7d1660819a143fa190a179b78e30c186b4d3046073c8c7d01398198068c4c0df7c001ac4782),(4,0x522222122022,0x403150fdd02061ba67c0005e7d0c9b7e6d426e04e24d6c5bc123ee6f926ccc041ffdaa),(4,0x552252152052,0x10029698000a2f9861800653ec8436661a99f3a6c2679c2070f15cc15a86d5500586fb86),(4,0x505205105005,0x30d0b488c712d802c9e666180684ded99802fd6a0289036221dbe824c1b247be446d800293ff5f4dba),(4,0x515215115015,0x23000045de21f4f464e202fc0d7b04dab3ce98134cf2046c868479eb30066ae0003a6ec384300897b5066),(4,0x525225125025,0x1231da6bfa598421b003046c3074db8a000a18f7e22020bbd8336d834d7ee834c25f2f000270f04c0015479a),(4,0x555255155055,0xac9f436a6040af6f1308bbd800326bf098013febe59b1658f3c48868b6eaf5c0132ebce602198f41a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g14ok : ∀ e ∈ c10g14, c10valid e = true := c10good c10g14
abbrev c10g15 : List ExplicitEntry := [(3675272,[(4,0x600200100000,0x89cb410dd36d8a60017cbbc9341c8a2cc013af20c86d9cdbb36d82),(4,0x610210110010,0xc04ca0f60b6d994366b033ebedda6db57b60155f4226c00320f5307afde418a),(4,0x620220120020,0x2621674f00006f7d06413fa00005bdfe3ed06d92af1d80b360d94d3dc88da217eb9d2db06),(4,0x660260160060,0x48328038424321d29800ab81f373467a73811c31fec825a1242c00e95a87ad8051abbd4c38867316),(4,0x601201101001,0x1b6ed4366986001637c4401377d60f6601eee981cd78004b5879b9838bcf1bd458b416),(4,0x611211111011,0xc00fc0b60435639ea21b6fcd80e65742672c52e6d34c299f31661945c4a30112dd842),(4,0x621221121021,0x64855cdbb9792980070eec05221b8069fd18bb0c11866fd813913e4344db62cf0339e4e88643000905fb2),(4,0x661261161061,0x1b3e13afa298389fb72981a707b7818bf99d0062ff308230b922fd09086000668f82c36db2),(4,0x602202102002,0x68bb6146ed2603c0224fb5e180040177808d806ddc6f37b4c4db6db251821019c000c67fb904d8ce9ae),(4,0x612212112012,0x9b0d47a1e40cc0f7a17b24db0ff0f7c26c01945a3b36db78b30a9b65071923468e),(4,0x622222122022,0x26000bcdf00d0798004cff888014dfff23058474d71e2be94d8008c7d93681e914e824c7ee866e),(4,0x662262162062,0x8a5df801c2af49b0f92cbec111936c3ba5e6dea6db01b0b1d822800515ec536034717cc0a1d69a800127dedea),(4,0x606206106006,0x118000c83e4040c1d5fd3c8054dbc0c028417376612397b7060fccf7e9b68c820780931a12),(4,0x616216116016,0xdb006ebbfd5db6000903fd2202b8899a693648402d180004ffff1b272fcc000bb73097c280007d4cfd3037ec00aef9de),(4,0x626226126026,0x4836d1aaec803979af78ccfbf700409729a205ff800ae2d153604ff5c000594e310003247b44d92248bb08c90140b8c00238fc82a),(4,0x666266166066,0x6c034f7db46306000c47f7662892b8cd807a6f6d93cdb600c42d04c5a24e7a928e88c466979dc6de2)]),(3744904,[(4,0x600200100000,0x204d18c082c338d3c9b34c376812b6f000258c203661b034686db649c2ad71c000af19848c009a7fa02),(4,0x610210110010,0x1b000737ec046ec48ed8000d79f5207f8022d87f52f370297b90436db94800728fe26002887c2),(4,0x620220120020,0x230aa6e7953000d26c0013ffa03232207ba3c36df39b10dd900462b0f24a0c834c3b020511edea),(4,0x660260160060,0xdb0220ea0c1154ae00d54701809822d8279b6c03b5c1e8301672fda980b289d1cb705805029a12),(4,0x601201101001,0x1a35b4efddc810e49d29b749806937b346fdfb0001e2ff8425c0120bdb97901503df0a0011e4ba82a),(4,0x611211111011,0x6c82fb600980dfdd1593743d6da07cf5f48646c04a7e601580638f0000be7b5e21b000fb3ff4db0037eafe2),(4,0x621221121021,0xa2cbb2e629774e00f50f5a4dc1c0c1e191e889b0a4d8c0010d9eb201f86c63e23009ef75000edb9b06),(4,0x661261161061,0x136dd6db06db76601032ea4da048117c00022b710ff0d0001bc7d3c1036709f0f01843fedb2),(4,0x602202102002,0x9be230076ad01901643c002963bd6de81bbb8c720ec6d5da39843f7d80003bcf750206dc002351c80943e6),(4,0x612212112012,0x2300601f4031231a834506f65ce658cce009ff5d4093603eee43c4ec8e01a2ae8460db15db67e40c56dfa),(4,0x622222122022,0x60cf4606020a7bd711b6c0023b1e06c0001f0faa65588d0003204f136d8c44abe9e903ee5eb6606de2),(4,0x662262162062,0x1069ed8000ae5f06f625b883741bd065d3a28c40f7b188c36d499886dd28005189e2e),(4,0x606206106006,0x1b68478387a3daa86d8b569b0b5d7da2930094c3ee935825f202b6c09127f907a),(4,0x616216116016,0x18639d1b628a94c870a4f9b70286ddcdb6e1b60942c0506c0568dc872),(4,0x626226126026,0x6da5e566d0430006f5f1b83a7e00179fdcc16b2e8f4db17581800213f04a000f95fc8c009c39ba),(4,0x666266166066,0x183e4f786c003c2fe9cd80002eaf44d8cd964d190f5990e16db0741a178008698000529e0b6db26)]),(3843208,[]),(3687560,[]),(3327112,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g15ok : ∀ e ∈ c10g15, c10valid e = true := c10good c10g15
abbrev c10g16 : List ExplicitEntry := [(3671688,[]),(3769992,[]),(3741320,[]),(3839624,[]),(3712648,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g16ok : ∀ e ∈ c10g16, c10valid e = true := c10good c10g16
abbrev c10g17 : List ExplicitEntry := [(3581576,[]),(3683976,[]),(3782280,[]),(3753608,[]),(3851912,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g17ok : ∀ e ∈ c10g17, c10valid e = true := c10good c10g17
set_option maxRecDepth 50000 in
def c10rows : List ExplicitEntry := ((((c10g0 ++ c10g1) ++ (c10g2 ++ c10g3)) ++ ((c10g4 ++ c10g5) ++ (c10g6 ++ (c10g7 ++ c10g8)))) ++ (((c10g9 ++ c10g10) ++ (c10g11 ++ c10g12)) ++ ((c10g13 ++ c10g14) ++ (c10g15 ++ (c10g16 ++ c10g17)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 19)
    (selected : c10mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0)
    (hrange : 4540200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=9) (cut:=7) (depth:=3)
    (prefMode:=c10pref) (by decide) c10rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c10g0ok c10g1ok) (goodAppend c10g2ok c10g3ok)) (goodAppend (goodAppend c10g4ok c10g5ok) (goodAppend c10g6ok (goodAppend c10g7ok c10g8ok)))) (goodAppend (goodAppend (goodAppend c10g9ok c10g10ok) (goodAppend c10g11ok c10g12ok)) (goodAppend (goodAppend c10g13ok c10g14ok) (goodAppend c10g15ok (goodAppend c10g16ok c10g17ok))))) hp hl selected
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
      have hb₁ : 4540200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4540200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4540200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4540200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4540200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4540200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4540200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4540200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4540200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4540200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H2_R1_H1_R1.H4 := CryptPrime.PacketNew.excluded
