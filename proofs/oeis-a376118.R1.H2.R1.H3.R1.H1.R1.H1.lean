import OMAReductions.R_oeis_a376118_R1_H2_R1_H3_R1_H1_R1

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
def c1pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ ((Nat.ofDigits 10 t) < 1521210))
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
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 1521210) : p ∈ ([] : List Nat) := by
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

def c2mode (k : ℕ) : Bool := decide (k=5)
def c2pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ ((Nat.ofDigits 10 t) < 1521210))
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
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 1521210) : p ∈ ([] : List Nat) := by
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

def c3mode (k : ℕ) : Bool := decide (k=5)
def c3pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ ((Nat.ofDigits 10 t) < 1521210))
def c3valid := explicitValid trial [] c3mode 3 0
theorem c3good (xs : List ExplicitEntry) (h : xs.all c3valid = true := by
  simp only [List.all_cons,List.all_nil,c3valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c3valid e = true := List.all_eq_true.mp h
abbrev c3g0 : List ExplicitEntry := [(512,[]),(648,[])]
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
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 1521210) : p ∈ ([] : List Nat) := by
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

def c4mode (k : ℕ) : Bool := decide (k=5)
def c4pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ ((Nat.ofDigits 10 t) < 1521210))
def c4valid := explicitValid trial [] c4mode 4 0
theorem c4good (xs : List ExplicitEntry) (h : xs.all c4valid = true := by
  simp only [List.all_cons,List.all_nil,c4valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c4valid e = true := List.all_eq_true.mp h
abbrev c4g0 : List ExplicitEntry := [(4096,[]),(5632,[]),(4680,[]),(4232,[]),(5768,[])]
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
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 1521210) : p ∈ ([] : List Nat) := by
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

def c5mode (k : ℕ) : Bool := decide (k=5)
def c5pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ ((Nat.ofDigits 10 t) < 1521210))
def c5valid := explicitValid trial [] c5mode 5 0
theorem c5good (xs : List ExplicitEntry) (h : xs.all c5valid = true := by
  simp only [List.all_cons,List.all_nil,c5valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c5valid e = true := List.all_eq_true.mp h
abbrev c5g0 : List ExplicitEntry := [(32768,[]),(34304,[]),(46592,[]),(49280,[]),(42112,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g0ok : ∀ e ∈ c5g0, c5valid e = true := c5good c5g0
abbrev c5g1 : List ExplicitEntry := [(50816,[]),(37384,[]),(49672,[]),(36936,[]),(49224,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g1ok : ∀ e ∈ c5g1, c5valid e = true := c5good c5g1
abbrev c5g2 : List ExplicitEntry := [(33352,[]),(38472,[]),(50760,[]),(32904,[]),(41608,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g2ok : ∀ e ∈ c5g2, c5valid e = true := c5good c5g2
abbrev c5g3 : List ExplicitEntry := [(38024,[]),(50312,[]),(34440,[]),(46728,[])]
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
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 1521210) : p ∈ ([] : List Nat) := by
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

def c6mode (k : ℕ) : Bool := decide (k=5)
def c6pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ ((Nat.ofDigits 10 t) < 1521210))
def c6valid := explicitValid trial [] c6mode 6 0
theorem c6good (xs : List ExplicitEntry) (h : xs.all c6valid = true := by
  simp only [List.all_cons,List.all_nil,c6valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c6valid e = true := List.all_eq_true.mp h
abbrev c6g0 : List ExplicitEntry := [(262144,[]),(442368,[]),(263680,[]),(361984,[]),(275968,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g0ok : ∀ e ∈ c6g0, c6valid e = true := c6good c6g0
abbrev c6g1 : List ExplicitEntry := [(374272,[]),(443904,[]),(336000,[]),(434304,[]),(278656,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g1ok : ∀ e ∈ c6g1, c6valid e = true := c6good c6g1
abbrev c6g2 : List ExplicitEntry := [(328832,[]),(427136,[]),(271488,[]),(410752,[]),(337536,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g2ok : ∀ e ∈ c6g2, c6valid e = true := c6good c6g2
abbrev c6g3 : List ExplicitEntry := [(435840,[]),(280192,[]),(378496,[]),(425992,[]),(299016,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g3ok : ∀ e ∈ c6g3, c6valid e = true := c6good c6g3
abbrev c6g4 : List ExplicitEntry := [(311304,[]),(409608,[]),(295432,[]),(266760,[]),(279048,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g4ok : ∀ e ∈ c6g4, c6valid e = true := c6good c6g4
abbrev c6g5 : List ExplicitEntry := [(427528,[]),(300552,[]),(439816,[]),(312840,[]),(411144,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g5ok : ∀ e ∈ c6g5, c6valid e = true := c6good c6g5
abbrev c6g6 : List ExplicitEntry := [(294984,[]),(266312,[]),(278600,[]),(262728,[]),(430664,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g6ok : ∀ e ∈ c6g6, c6valid e = true := c6good c6g6
abbrev c6g7 : List ExplicitEntry := [(442952,[]),(296520,[]),(267848,[]),(366152,[]),(308808,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g7ok : ∀ e ∈ c6g7, c6valid e = true := c6good c6g7
abbrev c6g8 : List ExplicitEntry := [(280136,[]),(378440,[]),(262280,[]),(331912,[]),(430216,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g8ok : ∀ e ∈ c6g8, c6valid e = true := c6good c6g8
abbrev c6g9 : List ExplicitEntry := [(303240,[]),(344200,[]),(442504,[(1,0x0,0x6c59032)]),(328328,[]),(426632,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g9ok : ∀ e ∈ c6g9, c6valid e = true := c6good c6g9
abbrev c6g10 : List ExplicitEntry := [(299656,[]),(270984,[]),(311944,[]),(410248,[]),(296072,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g10ok : ∀ e ∈ c6g10, c6valid e = true := c6good c6g10
abbrev c6g11 : List ExplicitEntry := [(267400,[]),(337032,[]),(435336,[]),(279688,[]),(263816,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g11ok : ∀ e ∈ c6g11, c6valid e = true := c6good c6g11
abbrev c6g12 : List ExplicitEntry := [(362120,[]),(333448,[]),(431752,[(1,0x0,0x284483a)]),(304776,[]),(276104,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g12ok : ∀ e ∈ c6g12, c6valid e = true := c6good c6g12
abbrev c6g13 : List ExplicitEntry := [(374408,[]),(345736,[(1,0x0,0x1400d92)]),(444040,[])]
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
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 1521210) : p ∈ ([] : List Nat) := by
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

def c7mode (k : ℕ) : Bool := decide (k=5)
def c7pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ ((Nat.ofDigits 10 t) < 1521210))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(2097152,[]),(2277376,[]),(2098688,[]),(2196992,[]),(2110976,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(2209280,[]),(2278912,[]),(2171008,[]),(2269312,[]),(2113664,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(2163840,[]),(2262144,[]),(2106496,[]),(2245760,[]),(2172544,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(2270848,[]),(2115200,[]),(2213504,[]),(2392072,[]),(2261000,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(2363400,[]),(2134024,[]),(2375688,[]),(2146312,[]),(2244616,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(2359816,[]),(2130440,[]),(2101768,[]),(2527752,[]),(2114056,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(2393608,[]),(2262536,[]),(2364936,[]),(2135560,[]),(2463240,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(2405896,[]),(2274824,[]),(2377224,[]),(2147848,[]),(2475528,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(2246152,[]),(2359368,[]),(2129992,[]),(2101320,[]),(2527304,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List ExplicitEntry := [(2113608,[]),(2097736,[]),(2523720,[]),(2396744,[]),(2265672,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
abbrev c7g10 : List ExplicitEntry := [(2409032,[]),(2507336,[]),(2277960,[]),(2360904,[]),(2131528,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g10ok : ∀ e ∈ c7g10, c7valid e = true := c7good c7g10
abbrev c7g11 : List ExplicitEntry := [(2459208,[]),(2102856,[]),(2201160,[]),(2528840,[]),(2373192,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g11ok : ∀ e ∈ c7g11, c7valid e = true := c7good c7g11
abbrev c7g12 : List ExplicitEntry := [(2143816,[]),(2471496,[]),(2115144,[]),(2213448,[]),(2097288,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g12ok : ∀ e ∈ c7g12, c7valid e = true := c7good c7g12
abbrev c7g13 : List ExplicitEntry := [(2424968,[]),(2523272,[]),(2396296,[]),(2166920,[]),(2265224,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g13ok : ∀ e ∈ c7g13, c7valid e = true := c7good c7g13
abbrev c7g14 : List ExplicitEntry := [(2367624,[]),(2138248,[]),(2408584,[]),(2179208,[]),(2506888,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g14ok : ∀ e ∈ c7g14, c7valid e = true := c7good c7g14
abbrev c7g15 : List ExplicitEntry := [(2277512,[(1,0x0,0x276d900a)]),(2392712,[]),(2163336,[]),(2261640,[]),(2364040,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g15ok : ∀ e ∈ c7g15, c7valid e = true := c7good c7g15
abbrev c7g16 : List ExplicitEntry := [(2134664,[]),(2105992,[]),(2433672,[]),(2376328,[]),(2146952,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g16ok : ∀ e ∈ c7g16, c7valid e = true := c7good c7g16
abbrev c7g17 : List ExplicitEntry := [(2245256,[]),(2360456,[]),(2131080,[]),(2102408,[]),(2430088,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g17ok : ∀ e ∈ c7g17, c7valid e = true := c7good c7g17
abbrev c7g18 : List ExplicitEntry := [(2528392,[]),(2401416,[]),(2172040,[]),(2270344,[]),(2114696,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g18ok : ∀ e ∈ c7g18, c7valid e = true := c7good c7g18
abbrev c7g19 : List ExplicitEntry := [(2442376,[]),(2098824,[]),(2426504,[]),(2197128,[]),(2524808,[(1,0x0,0x141b7ee)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g19ok : ∀ e ∈ c7g19, c7valid e = true := c7good c7g19
abbrev c7g20 : List ExplicitEntry := [(2397832,[]),(2168456,[]),(2266760,[(1,0x0,0xc1b67b030db66)]),(2369160,[]),(2139784,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g20ok : ∀ e ∈ c7g20, c7valid e = true := c7good c7g20
abbrev c7g21 : List ExplicitEntry := [(2467464,[]),(2111112,[]),(2438792,[]),(2209416,[]),(2410120,[(1,0x0,0x1fd3610d8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g21ok : ∀ e ∈ c7g21, c7valid e = true := c7good c7g21
abbrev c7g22 : List ExplicitEntry := [(2180744,[(1,0x0,0x86fcd92)]),(2508424,[(1,0x0,0x2288d414dc2)]),(2279048,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g22ok : ∀ e ∈ c7g22, c7valid e = true := c7good c7g22
set_option maxRecDepth 50000 in
def c7rows : List ExplicitEntry := ((((c7g0 ++ c7g1) ++ (c7g2 ++ (c7g3 ++ c7g4))) ++ ((c7g5 ++ (c7g6 ++ c7g7)) ++ (c7g8 ++ (c7g9 ++ c7g10)))) ++ (((c7g11 ++ (c7g12 ++ c7g13)) ++ (c7g14 ++ (c7g15 ++ c7g16))) ++ ((c7g17 ++ (c7g18 ++ c7g19)) ++ (c7g20 ++ (c7g21 ++ c7g22)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 13)
    (selected : c7mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1521210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=6) (cut:=7) (depth:=0)
    (prefMode:=c7pref) (by decide) c7rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c7g0ok c7g1ok) (goodAppend c7g2ok (goodAppend c7g3ok c7g4ok))) (goodAppend (goodAppend c7g5ok (goodAppend c7g6ok c7g7ok)) (goodAppend c7g8ok (goodAppend c7g9ok c7g10ok)))) (goodAppend (goodAppend (goodAppend c7g11ok (goodAppend c7g12ok c7g13ok)) (goodAppend c7g14ok (goodAppend c7g15ok c7g16ok))) (goodAppend (goodAppend c7g17ok (goodAppend c7g18ok c7g19ok)) (goodAppend c7g20ok (goodAppend c7g21ok c7g22ok))))) hp hl selected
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
def c8pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ ((Nat.ofDigits 10 t) < 1521210))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(2097152,[]),(2277376,[]),(2098688,[]),(2196992,[]),(2110976,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(2209280,[]),(2278912,[(1,0x7,0x21a73a4dc2)]),(2171008,[]),(2269312,[]),(2113664,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(2163840,[]),(2262144,[]),(2106496,[]),(2245760,[]),(2172544,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(2270848,[(1,0x7,0x4d83e34fc8992)]),(2115200,[(1,0x7,0x60fc2e636dc2)]),(2213504,[(1,0x7,0x2c7fd0c4396)]),(2392072,[]),(2261000,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(2363400,[]),(2134024,[]),(2375688,[]),(2146312,[]),(2244616,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(2359816,[]),(2130440,[]),(2101768,[]),(2527752,[]),(2114056,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(2393608,[]),(2262536,[(1,0x7,0x360655c2e0285d816)]),(2364936,[]),(2135560,[]),(2463240,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(2405896,[]),(2274824,[(1,0x7,0x1b0048eff36db96)]),(2377224,[(1,0x7,0x1b6e984061ec12)]),(2147848,[(1,0x7,0x51ba361002f0fba)]),(2475528,[(1,0x7,0x6d9886d9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(2246152,[(1,0x7,0x31356d866242)]),(2359368,[]),(2129992,[]),(2101320,[]),(2527304,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List ExplicitEntry := [(2113608,[]),(2097736,[]),(2523720,[]),(2396744,[]),(2265672,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
abbrev c8g10 : List ExplicitEntry := [(2409032,[]),(2507336,[]),(2277960,[(1,0x7,0x286fd888e)]),(2360904,[]),(2131528,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g10ok : ∀ e ∈ c8g10, c8valid e = true := c8good c8g10
abbrev c8g11 : List ExplicitEntry := [(2459208,[]),(2102856,[]),(2201160,[]),(2528840,[(1,0x7,0x3642aee418a)]),(2373192,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g11ok : ∀ e ∈ c8g11, c8valid e = true := c8good c8g11
abbrev c8g12 : List ExplicitEntry := [(2143816,[]),(2471496,[]),(2115144,[(1,0x7,0x2640503eec192)]),(2213448,[(1,0x7,0xc269340140103a)]),(2097288,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g12ok : ∀ e ∈ c8g12, c8valid e = true := c8good c8g12
abbrev c8g13 : List ExplicitEntry := [(2424968,[]),(2523272,[(1,0x7,0x85ea321b9001c5fd5e)]),(2396296,[]),(2166920,[]),(2265224,[(1,0x7,0x4de942a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g13ok : ∀ e ∈ c8g13, c8valid e = true := c8good c8g13
abbrev c8g14 : List ExplicitEntry := [(2367624,[]),(2138248,[]),(2408584,[(1,0x7,0x2605506a10c1871a86a)]),(2179208,[(1,0x7,0x5e7ca0811b2)]),(2506888,[(1,0x7,0x1f368c540f6be5022)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g14ok : ∀ e ∈ c8g14, c8valid e = true := c8good c8g14
abbrev c8g15 : List ExplicitEntry := [(2277512,[(4,0x4210,0x26e9d004c02d86646c4281136ddb6c5a626daa),(1,0x5,0xa3721bd5b46)]),(2392712,[]),(2163336,[]),(2261640,[(1,0x7,0x415f46826c01aefaa)]),(2364040,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g15ok : ∀ e ∈ c8g15, c8valid e = true := c8good c8g15
abbrev c8g16 : List ExplicitEntry := [(2134664,[]),(2105992,[]),(2433672,[]),(2376328,[(1,0x7,0x30402281ca)]),(2146952,[(1,0x7,0x137aa01b05c822)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g16ok : ∀ e ∈ c8g16, c8valid e = true := c8good c8g16
abbrev c8g17 : List ExplicitEntry := [(2245256,[(1,0x7,0x236e91ba)]),(2360456,[]),(2131080,[]),(2102408,[]),(2430088,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g17ok : ∀ e ∈ c8g17, c8valid e = true := c8good c8g17
abbrev c8g18 : List ExplicitEntry := [(2528392,[(1,0x7,0x3f5e66400d9bfa6)]),(2401416,[]),(2172040,[]),(2270344,[(1,0x7,0x100a357a980c37fe2)]),(2114696,[(1,0x7,0x1276c22d92)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g18ok : ∀ e ∈ c8g18, c8valid e = true := c8good c8g18
abbrev c8g19 : List ExplicitEntry := [(2442376,[(1,0x7,0x286d91314db812)]),(2098824,[(1,0x7,0xcb5d7d249e2)]),(2426504,[(1,0x7,0xdb6080b6dba0a)]),(2197128,[(1,0x7,0x46cdf400e8bdb2)]),(2524808,[(4,0x3210,0x18360813a0d6db54e38e6ba00218a6073ad8e68a159b6db236c0339782),(1,0x5,0x40e4d8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g19ok : ∀ e ∈ c8g19, c8valid e = true := c8good c8g19
abbrev c8g20 : List ExplicitEntry := [(2397832,[(1,0x7,0x13e0d2081013d8d6)]),(2168456,[(1,0x7,0xdb45442)]),(2266760,[(4,0x3210,0x13d289b503447df4a10531341d04740049b936dda),(1,0x5,0x6db24c336)]),(2369160,[(1,0x7,0x1b51499a22)]),(2139784,[(1,0x7,0xc1112d826d8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g20ok : ∀ e ∈ c8g20, c8valid e = true := c8good c8g20
abbrev c8g21 : List ExplicitEntry := [(2467464,[(1,0x7,0x186450ba0028bf06)]),(2111112,[(1,0x7,0xdb11c1aa)]),(2438792,[(1,0x7,0x36202774c30eede81a)]),(2209416,[(1,0x7,0xc0194f9886476)]),(2410120,[(4,0x3210,0x11b34cfb80b65b12cdb131eb61c24df08db14c5f20043fa8398759da852),(1,0x4,0x304046de2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g21ok : ∀ e ∈ c8g21, c8valid e = true := c8good c8g21
abbrev c8g22 : List ExplicitEntry := [(2180744,[(4,0x3210,0x136c881b26f4024166afd868805e2ba12252c6156809b789804fcfca),(1,0x4,0xc1b68db232)]),(2508424,[(4,0x3210,0xdb00200460020cf036d530afcb443641485eed08d0396),(1,0x4,0x1800281fe5016b5a80a)]),(2279048,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g22ok : ∀ e ∈ c8g22, c8valid e = true := c8good c8g22
set_option maxRecDepth 50000 in
def c8rows : List ExplicitEntry := ((((c8g0 ++ c8g1) ++ (c8g2 ++ (c8g3 ++ c8g4))) ++ ((c8g5 ++ (c8g6 ++ c8g7)) ++ (c8g8 ++ (c8g9 ++ c8g10)))) ++ (((c8g11 ++ (c8g12 ++ c8g13)) ++ (c8g14 ++ (c8g15 ++ c8g16))) ++ ((c8g17 ++ (c8g18 ++ c8g19)) ++ (c8g20 ++ (c8g21 ++ c8g22)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 15)
    (selected : c8mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1521210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=7) (cut:=7) (depth:=1)
    (prefMode:=c8pref) (by decide) c8rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c8g0ok c8g1ok) (goodAppend c8g2ok (goodAppend c8g3ok c8g4ok))) (goodAppend (goodAppend c8g5ok (goodAppend c8g6ok c8g7ok)) (goodAppend c8g8ok (goodAppend c8g9ok c8g10ok)))) (goodAppend (goodAppend (goodAppend c8g11ok (goodAppend c8g12ok c8g13ok)) (goodAppend c8g14ok (goodAppend c8g15ok c8g16ok))) (goodAppend (goodAppend c8g17ok (goodAppend c8g18ok c8g19ok)) (goodAppend c8g20ok (goodAppend c8g21ok c8g22ok))))) hp hl selected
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
def c9pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ ((Nat.ofDigits 10 t) < 1521210))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(2097152,[]),(2277376,[(1,0x87,0x136cc60db3fe381b85a)]),(2098688,[]),(2196992,[]),(2110976,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(2209280,[]),(2278912,[(4,0x85848380,0xa1b136db44d89136083abe83040c0094b5e892000271fe930003ff7ca),(4,0x57473707,0x23022c37b8441f6f001fa9fe389eba362a1a169c61003078de03e14bfb5b002369f15b6d9981f51a2a),(1,0x77,0x43023bfb036891c8ed11e)]),(2171008,[]),(2269312,[(1,0x87,0x436c5b00a23dea)]),(2113664,[(1,0x87,0x3a0dd04c0027fd1cdb76)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(2163840,[]),(2262144,[(1,0x87,0x183383cfdb011a770a)]),(2106496,[]),(2245760,[(1,0x87,0x21b8b003a7f99546a600af43a5a)]),(2172544,[(1,0x87,0xe81b7498e5a203c6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(2270848,[(4,0x85838280,0xd813cdf64b601747b266c01593fa080113f918a0d8ac4334db64168f61a2),(4,0x57372707,0x4000306f536007a57b470bf5cdc27bfd9406e6c0a9560009d760c479a03fd36da2c1c4e1a2f12),(1,0x77,0x8603f5ecd6d8a)]),(2115200,[(4,0x84838280,0x1810afeda11b6bab18f0a6c0373379110c0199d5e6c551d0d8c41ce00e4ba81a6dbb30910d7da2),(4,0x47372707,0x181a4608436ed6e4076f7a690936c9b02893ba05086e6063ae000fc72a),(1,0x77,0x1a0290cc018c1cd9436d8749f9f432)]),(2213504,[(4,0x84838280,0x1a61504aec29b019e9d1993003e37d4db6d19b281d47591b6d8a3cee41f2d80180bf92),(4,0x47372707,0x10366ec30192b1f24b001e953a042968c0004cde29b341683751845db0019d7a110c00509e63f1d000115782),(1,0x77,0x4c0016cfe660c9ded8a)]),(2392072,[]),(2261000,[(1,0x87,0x1b6c418ae0133ec5a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(2363400,[]),(2134024,[]),(2375688,[(1,0x87,0x6d406477f9421809e7bfa2)]),(2146312,[(1,0x87,0x140000a17e82f3fd82)]),(2244616,[(1,0x87,0x1b96c0bf3f1a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(2359816,[]),(2130440,[]),(2101768,[]),(2527752,[(1,0x87,0xcf7c00185fdcf0cb66f2a)]),(2114056,[(1,0x87,0x11b6222547bb4d6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(2393608,[(1,0x87,0x30bd2e87c6d92)]),(2262536,[(4,0x85838180,0x86e680d80df026e40bf0373a56c0c3d07bb919a98c7ca20081fa110c180ea71ec6c0d8bfd2e),(4,0x57371707,0x6db1ad4a3a1826c06936c69b002edf24c0e747c8690e3d0015161f9a03fcd439a46),(1,0x77,0xdb111b96)]),(2364936,[(1,0x87,0x160d4405f89b25c5702)]),(2135560,[(1,0x87,0xd8e6e07ee1604d0b7ba)]),(2463240,[(1,0x87,0x271e0407de6dd2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(2405896,[(1,0x87,0x6db6c6d82)]),(2274824,[(4,0x85838180,0x643b2181344db640300a7dd0c1b111f39ca61b6810daa),(4,0x57371707,0x3600b08de06db6ed11b1b600530fd536df08360a610304bab9b236d9a),(1,0x77,0x2830034b2f036d80042479a)]),(2377224,[(4,0x84838180,0x12cb8f21bb10dd33106f6671d5f226c008e9e26040b77fc9180aebfe16c2f6f9f1a),(4,0x47371707,0x40006eff913364314c36cd6819d260fd8021be7db0768536a055e606a00c933374d9e76),(1,0x77,0x18857c020d3bc46d9a)]),(2147848,[(4,0x84838180,0xc1b4ae00088b464b3eb45646db76308e8d4779ec648cee35b600321df494335806ab782),(4,0x47371707,0x2860395f730023e7aa19c7c00b27f8c07b2330c4d981f4c0012071a9aa10d8286dba),(1,0x77,0x980d967cdb873e372a)]),(2475528,[(4,0x84838180,0x2c028c68c960a18dab740fb0e010d361dc2819180a3d8003e4e844daba05363ae43f12),(4,0x47371707,0xd0990ff61948d3004b1bf8dbb4400def601360d60da1839838005abe46),(1,0x77,0x1a06dfa8db86)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(2246152,[(4,0x84838180,0x7957c661f65fa15237c9ad143bca9b600c8f94db24db644d9a),(4,0x47371707,0x1c28f16f5b38c5cfd287f3321091730b4db76db60ce0630f5b106c1a50f2a),(1,0x77,0x10d802fbdf11182)]),(2359368,[]),(2129992,[]),(2101320,[]),(2527304,[(1,0x87,0x1800fc79181a35a12)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List ExplicitEntry := [(2113608,[(1,0x87,0x260db00253782)]),(2097736,[]),(2523720,[(1,0x87,0x36dbb6dca)]),(2396744,[]),(2265672,[(1,0x87,0x436c4dbd6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
abbrev c9g10 : List ExplicitEntry := [(2409032,[(1,0x87,0x8077994066db2)]),(2507336,[(1,0x87,0xdbc5824bba1a)]),(2277960,[(4,0x85848180,0x18cea5a6901072c501a5c6169ea8136dc8518650d4db6d0d20ee),(4,0x57471707,0x411cdbce43e4c87c9b3631b2810c1863e8248251bed81697c0d410b0e6),(1,0x77,0x1ff36a064d92)]),(2360904,[(1,0x87,0x30aa1ec156df2)]),(2131528,[(1,0x87,0x16a6c0109f3019b007bba72)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g10ok : ∀ e ∈ c9g10, c9valid e = true := c9good c9g10
abbrev c9g11 : List ExplicitEntry := [(2459208,[(1,0x87,0x46d9a3d768c18afbb6)]),(2102856,[(1,0x87,0x1b6c1527dca)]),(2201160,[(1,0x87,0x81fdfec0cc8a1741a)]),(2528840,[(4,0x85838180,0x1b6c0d41a21924db60987b760033cd0143a28370d0db2),(4,0x57371707,0x10db64d5cc1bcf001f0e82b06a1ec110d9a60c01999faf36db2027d4f47a),(1,0x77,0x6daac1a7da32)]),(2373192,[(1,0x87,0x18065cf6c602531a32)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g11ok : ∀ e ∈ c9g11, c9valid e = true := c9good c9g11
abbrev c9g12 : List ExplicitEntry := [(2143816,[(1,0x87,0x804a8790d678e)]),(2471496,[(1,0x87,0x90231402e09ec12)]),(2115144,[(4,0x84838180,0x46860bf8b90d4d940c257f4138a9cea1e7957697d012820074136042d3a5a),(4,0x47371707,0x36410aefdc26da9b6435168170820c9c9b64941a),(1,0x77,0x311e8726da2)]),(2213448,[(4,0x84838180,0x9b6df1b00eedef1304e35841a46e530620c006cda21105418087f7cd017eafd832),(4,0x47371707,0x99281096880e8b2cf3561b4ea10cc826db4595f475014d037ae),(1,0x77,0x87ee03027a18665ec42)]),(2097288,[(1,0x87,0x1643d134b460dc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g12ok : ∀ e ∈ c9g12, c9valid e = true := c9good c9g12
abbrev c9g13 : List ExplicitEntry := [(2424968,[(1,0x87,0x6041df90a4a0d92)]),(2523272,[(4,0x85828180,0x632a7e00232ff992d1004ed7f0c3593625403d38ff8d600e9b1619b5a6a),(4,0x57271707,0x1459a8310e59ed926801471d164d82224d10c4043801b02e579bf14430102741a),(1,0x77,0x306db604a05950fa62)]),(2396296,[(1,0x87,0x50b7802a5363d2000dc0febe)]),(2166920,[(1,0x87,0xd91b74e)]),(2265224,[(4,0x85828180,0x2800bc474398369ee909b76464ec7b5046612b9ec944166016cca1dd19a),(4,0x57271707,0x1199e8936c0106e88c8026af000419e26079c736680081fdcb297fd1126dc506ee),(1,0x77,0x307d8700097bad919a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g13ok : ∀ e ∈ c9g13, c9valid e = true := c9good c9g13
abbrev c9g14 : List ExplicitEntry := [(2367624,[(1,0x87,0x1b6cd081aa)]),(2138248,[(1,0x87,0x1203170a35e6086)]),(2408584,[(4,0x84828180,0x14aee6d1b78d0567be8436de24cb39f9145b2405b00be9a3a),(4,0x47271707,0x1b74ed206880be17e803607caf61136de360187fb7481e71a70e27b0dca),(1,0x77,0x1b183e4f432275cd82)]),(2179208,[(4,0x84828180,0x36db636dd0d3fe00425b062304c05267b61605a21b60d44a),(4,0x47271707,0x9b6dd340ed30ccc45f9d18b70d41abe7206e70752c8cd94007fba2c28182),(1,0x77,0x1b002f2bd4982)]),(2506888,[(4,0x84828180,0x201456503a36d700d81a3411800e59e898d276608d001eb7d536da36fdfd2c9ba),(4,0x47271707,0x1a04636db210ec61bd42f9e62260fc8724d8db36),(1,0x77,0xa0ff380c19a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g14ok : ∀ e ∈ c9g14, c9valid e = true := c9good c9g14
abbrev c9g15 : List ExplicitEntry := [(2277512,[(4,0x40201000,0x1de7905a12c1e50531400302986001b27b18017e39ec6db4460348bd3140772af43a),(4,0x21110150,0x1faf412db62982b965804a8362cc010a3f0c8a98981f4686c063f6c5a),(4,0x12025141,0x6cda334db2443009a0373624055430022978a90740e730c20e1054cef412),(4,0x4524222,0x21bf5b6e9b06870dc85260019ff826047fb1e941a39b6a16a36000554f96),(4,0x54442414,0x60a4fa34a0dba605cfa3228093185b21b354300510f7c6db64e),(4,0x45251505,0x36db94ff494308f726c04b46900b086d0c040fe0057078262905a71d7039086),(1,0x55,0x1b40c1fc6d022d47a)]),(2392712,[(1,0x87,0xde23f15a878baed826)]),(2163336,[(1,0x87,0xd94663ba8128d8a)]),(2261640,[(4,0x85828180,0x21b09751fc839950ab0017c34350842e8646c09203c2084dd3aa8e6f199374f9ca434cd9ba22),(4,0x57271707,0x6c1991d11bb500c1bc50029f2759b6ce6c03af762cdbb6),(1,0x77,0x21b930d780b4eeb01a)]),(2364040,[(1,0x87,0x6d9c831b6d8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g15ok : ∀ e ∈ c9g15, c9valid e = true := c9good c9g15
abbrev c9g16 : List ExplicitEntry := [(2134664,[(1,0x87,0xde234706182c23680e)]),(2105992,[(1,0x87,0x18ef46046da2)]),(2433672,[(1,0x87,0x1419b030b9800611a12)]),(2376328,[(4,0x84828180,0x18015c5e88388bdbb3602714fccab5d8005d77a26cb60f7a0cce0c99b6004a1f840581edaa),(4,0x47271707,0x6c03fbe8b3254e7206cd0368a7aa6e56c0028af053056b0e9664187f44a),(1,0x77,0x250e02cfd1b87fb99a)]),(2146952,[(4,0x84828180,0x1360a300b3fc80b215b0bd80a8103fc8620a000340f8398201437f643630117ba35e),(4,0x47271707,0x605747d911843af0011568a8ddbcc8407fde7891b17d946503998d4c12479b4066dbd6),(1,0x77,0x1b6d82c2b9600a175086)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g16ok : ∀ e ∈ c9g16, c9valid e = true := c9good c9g16
abbrev c9g17 : List ExplicitEntry := [(2245256,[(4,0x84828180,0xc0b1de9e2009b87f76300a38f7a3591e8849b1086dd32b41c20626dc2),(4,0x47271707,0x617f6d0cda8b4c04a3fbb200d9afa2303bcdb85b62d301409ec00c0887d82),(1,0x77,0x38302dda014ff982)]),(2360456,[(1,0x87,0x160d9ac4366)]),(2131080,[(1,0x87,0x760363487a)]),(2102408,[(1,0x87,0x438fe7c906181f4e37e)]),(2430088,[(1,0x87,0x915f6646c001c4f92)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g17ok : ∀ e ∈ c9g17, c9valid e = true := c9good c9g17
abbrev c9g18 : List ExplicitEntry := [(2528392,[(4,0x85828180,0xa1260dea6c3562005f67e49aa6dbb26096709a8a7680d20141ba32),(4,0x57271707,0x4240cca1c88d9918d445fd4e21dadb72c8f5b7823f0ba2a),(1,0x77,0x46c898a)]),(2401416,[(1,0x87,0xa0e4db003e9f66)]),(2172040,[(1,0x87,0x509ca21aa)]),(2270344,[(4,0x85828180,0x41b31fb60730745a87a609d9e00954bf0903dedbb202ee60095fa38ffae43649b6db185b23e6016),(4,0x57271707,0x529940ab6ea40a0846d14c05c5bdda60045c3f7407f8dcfe9e90b76c12),(1,0x77,0x21b6c2f1b46ee)]),(2114696,[(4,0x84828180,0x3235308227b173655d1b63c80eebd1136f1050bf3064cab0efec51436f9e),(4,0x47271707,0x35086dc2230055ef17609ea4db930c2df9086600fd650490431fc822),(1,0x77,0x1b15e87400860016afc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g18ok : ∀ e ∈ c9g18, c9valid e = true := c9good c9g18
abbrev c9g19 : List ExplicitEntry := [(2442376,[(4,0x84828180,0x1b000a6ff0593c800045de29c63a3799ada37afec4240193660cc5b3900075c3c998876bdeaa182),(4,0x47271707,0xd801d75f134dca300232e5039402d6f6fd0edba18a5028438c00106ff0860062bf6e),(1,0x77,0x2159aafb876cc2a)]),(2098824,[(4,0x83828180,0xa02401a7fdf248281350468c360130fd7fb62611f868c9a62db26),(4,0x37271707,0x43245ea0c99a40047c7d4c8305d5e8f7a86001d17aad06cd302794743901d3f9012),(1,0x77,0x30d80ae4762d934f809ada4a)]),(2426504,[(4,0x83828180,0x13ae013869480a375064db74ec00595eed002057cc45008c3666db2),(4,0x37271707,0xcc012000ec092260742727200037ef04c00b4bf6e9436891a3c306c86a91a2),(1,0x77,0x1b60050c3f9edb6dda)]),(2197128,[(4,0x83828180,0x34c09f3236224639b274ca57756949800263f04d823371f89001db79a),(4,0x37271707,0x36c8554d1136067bf7c308e00281fd710286708113000a07c99207057d33a39b6201353dae),(1,0x77,0x1b72aee7402)]),(2524808,[(4,0x30201000,0x843b6899b941b42c25c80905ec81030059ffb73061918364e),(4,0x21110150,0x238b46242ec0837a1507dba83f36c2115cbb1c819a3d10d8094fa038eb1ec148b09a6a),(4,0x12025131,0x6dbe7b05b2ec7b10233604d604cd803daf601e1b00871a2ad8012fdea6db2),(4,0x3523222,0x22b7360400757a726a04db6c5d37312ce1f9839506f9e60690f646c1002),(4,0x53332313,0x6db78cdb629a16f332b6de26443a142d982000c02012e80f9b469b6d9e),(4,0x35251505,0xdb0305e73a560db10a7fe00258f74bb36010fe98cc2b7adcd85596c52222),(1,0x55,0x3000963fe936dba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g19ok : ∀ e ∈ c9g19, c9valid e = true := c9good c9g19
abbrev c9g20 : List ExplicitEntry := [(2397832,[(4,0x83828180,0xdb3160076f1d114c709ad1cc504b33086107f464c203d408e0c0120740a),(4,0x37271707,0x4006c0fb30c120dd0fdc436c00530fa545e801e14ff3940046a7d461591902180649edd2),(1,0x77,0x1b686dc4f20b4a6)]),(2168456,[(4,0x83828180,0x735d80064ef80cb790b5300f53cab17ea16e4ca5258d241d2e8c5698918f9b9d1ca),(4,0x37271707,0x600b11fed30434af3459ac5b219330101e9c624044c020e7841460313c7ba),(1,0x77,0x40080ffa6181d2)]),(2266760,[(4,0x30201000,0x309b90fd2d41dc8d80557c83994254011eef6c883191a4b98422b721a6c0084fdaa),(4,0x21110150,0x1b00c59be26c0acf800eaf50f50844e8d8d83742ba0d14022aac00923d002009b1ded19b6f540a0fe102a),(4,0x12025131,0xc1d3af28016d80492d213058b3a044069e3540d4a008065a831b689b6e1aba3cd9a),(4,0x3523222,0x18109e806a3510da2dbc480257fb55b60e73fe8c7086d919868f426),(4,0x53332313,0x11b15404131f58019b01135fbadb00518f5689095c0032dea58e942e8073836f141700d896),(4,0x35251505,0x9a9940e6db02b33a6260127afd36e86e9e43e36dc326d4d80a07dba),(1,0x55,0x18ebd2a8127bda376)]),(2369160,[(4,0x83828180,0x506c1e169f802a7f8a20de86e8c843e01a3a607b3ca0a11b668a019dccb028db0aff7326),(4,0x37271707,0x50ddacd04b9810af940ca00da789f4804e67b0460056ef826d1fc97702186d8a),(1,0x77,0x186c50a69e69ea)]),(2139784,[(4,0x83828180,0x10a7403510d4360241bbcc4b23e86e263f009c8d203e7f601b35f7e869fd420560d800d79fea),(4,0x37271707,0x1e4a3c3b10686ae7f4333a058470d410c07a1d42d8823eaf5185aa73cd01fe608114dba),(1,0x77,0x1247400bc5bc9b6dd2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g20ok : ∀ e ∈ c9g20, c9valid e = true := c9good c9g20
abbrev c9g21 : List ExplicitEntry := [(2467464,[(4,0x83828180,0x9902833f7c4a6004fff2c604c5c743180ef87b761356c725f4d358773a003b93f8bcc0c67ed75006),(4,0x37271707,0x6dbb141d31800191ff346872980400fc9b00326fd66003f5ec2000f5df26),(1,0x77,0x906d12b7cc040ee)]),(2111112,[(4,0x83828180,0x1f998075be8533129000c2fd0db0011ffca6db251b600d15faa4dc18062ba13e),(4,0x37271707,0x30cc8008d5fa4c58af3045b036713dab30113f42400288bd9980e3f4836d82),(1,0x77,0x18a5e9e576daa)]),(2438792,[(4,0x83828180,0x2000996f84554ad15cdb00089fd5940d9320f4cb46cf6e583c0072ed864a59300b2b692b6de2),(4,0x37271707,0x136003fcfc5a1801667926682cd8164fb0688db186c5e60093cf336dd2),(1,0x77,0x140db21007ebe1012)]),(2209416,[(4,0x83828180,0x118141154c0580fc6d8149fb94c8ef7a3a69be4c02b9e8e6dda),(4,0x37271707,0xdb4305585a802d8044fc801b168d071b74a97a326073aba3a7f79ea),(1,0x77,0x306e48020a782)]),(2410120,[(4,0x30201000,0x662980f03d824db6890d6049c112e2d405db78e6e4405b46180025dff2),(4,0x21110140,0x102aafb226002583d51c4f4238868a6d180023ffd444dc8749802567c2),(4,0x12024131,0xb8d95cfa650632286e208785a3a3d9e8d0dae29d750e66ca1ed18c7f55b04e),(4,0x3423222,0xc00d6d9dafa1864b5e628d02241826d924001b4faa0c83c01525e26df2),(4,0x43332313,0x982005917b26dc1b708989a819b6cd26dbb46c001d879a),(4,0x34241404,0x807dbef13084d643c73048bb08db60b305746a6c09dd6f83618c7a33350d18801f77de2),(1,0x44,0x200bf0d24db003c5fda)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g21ok : ∀ e ∈ c9g21, c9valid e = true := c9good c9g21
abbrev c9g22 : List ExplicitEntry := [(2180744,[(4,0x30201000,0x9b731a51f46a6de234089006f1c801822dbbfa560c15383a25b06673e1022),(4,0x21110140,0x52596eed0ce4246ae66986d83179f307364c1097d9e6887bbcc5617ef803e40f46),(4,0x12024131,0x1b4612cc8ea044fbe6d111aaa22be767426401353503585f65d1aa04eab00100fd0ec6657d9a),(4,0x3423222,0x1f61c01fdec0ad8e783d064d8b3aefda402c0d73605db51e62fabd0ecc61cb00275d41cdb16),(4,0x43332313,0x186c164190d3130590c0f55372db6c561180e80ea1b226a6430187fa1a),(4,0x34241404,0x36c9d94f6249057fc46c0310e821da9b6dcd826c009c7e286409a82a),(1,0x44,0xd82e5c016b6a0034fb00c77a1a)]),(2508424,[(4,0x30201000,0x9924dfe8c46d804fdfdbb3641660c0fb17b26681b626c84046f200c4729bb6),(4,0x21110140,0x6c16003edc209717a58035ce622536400fed9f8446d8986e0e808600132fbcc36ce41b2),(4,0x12024131,0x286c475bc0823a82a63fdfe92617b3ef54e80bd5ff4808c36001823cd30e33e00323e815307e),(4,0x3423222,0x64060b04d14db54d8036cf626c00a97e4c362e68d80583ea18b6d802d3d20a6),(4,0x43332313,0x18e471a39131e8c1583176c829a9363eb3e7301b8d9b8005137ba6c00feff2),(4,0x34241404,0x50c002c0f10c19e14be8c5400ef8bc51e6fd1a9b00d7df84dba0b1b90d8a),(1,0x44,0x30acdd7b064017d300565b04e)]),(2279048,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g22ok : ∀ e ∈ c9g22, c9valid e = true := c9good c9g22
set_option maxRecDepth 50000 in
def c9rows : List ExplicitEntry := ((((c9g0 ++ c9g1) ++ (c9g2 ++ (c9g3 ++ c9g4))) ++ ((c9g5 ++ (c9g6 ++ c9g7)) ++ (c9g8 ++ (c9g9 ++ c9g10)))) ++ (((c9g11 ++ (c9g12 ++ c9g13)) ++ (c9g14 ++ (c9g15 ++ c9g16))) ++ ((c9g17 ++ (c9g18 ++ c9g19)) ++ (c9g20 ++ (c9g21 ++ c9g22)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 17)
    (selected : c9mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1521210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=8) (cut:=7) (depth:=2)
    (prefMode:=c9pref) (by decide) c9rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c9g0ok c9g1ok) (goodAppend c9g2ok (goodAppend c9g3ok c9g4ok))) (goodAppend (goodAppend c9g5ok (goodAppend c9g6ok c9g7ok)) (goodAppend c9g8ok (goodAppend c9g9ok c9g10ok)))) (goodAppend (goodAppend (goodAppend c9g11ok (goodAppend c9g12ok c9g13ok)) (goodAppend c9g14ok (goodAppend c9g15ok c9g16ok))) (goodAppend (goodAppend c9g17ok (goodAppend c9g18ok c9g19ok)) (goodAppend c9g20ok (goodAppend c9g21ok c9g22ok))))) hp hl selected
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
def c10pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ ((Nat.ofDigits 10 t) < 1521210))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(2097152,[]),(2277376,[(4,0x907985984980,0x1b00063bf776c13b0b80021936a189007fcda335b600036ffd1383009050fb46614ec7efd0c003911e102268626f7c00047fa862),(4,0x87977957947,0xc300b2ad15b6db246c001f379a163e80064d7fa6db00f6577a141839daec2b34000101fb134379eaf3a0a),(4,0x887787587487,0x1b08cca68dc38200157975f9281446c0000a58f24d907a438390249b0000cd0789b00751ff484c7d000deafb040031b7b06)]),(2098688,[(1,0x987,0x6db7087f496)]),(2196992,[(1,0x987,0x2603961b50764c1c000dabf2e)]),(2110976,[(1,0x987,0x120366d8a00002ef7f5e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(2209280,[(1,0x987,0x36d811800f3bde2)]),(2278912,[(4,0x950940930900,0x8c51003e37dbac23fc86c561010b3068d130ae0e4085000143fd98a0012407f9436d9a),(4,0x580480380080,0x8003abc0004cfa80ad8012e39f69b4c0c36dca2180149d5fb39b0009aefd43022ae111a48e501a),(4,0x943933903880,0x200ad1ba013600811b5f2c60147bc00709b0c61b6c13011e7801e87480d4db94308e86c0002b97906000da3800181f412),(4,0x483383083953,0x1401add60010d3ee0cdb0142fb6e8c0c000119bbf191fce86cd3610faf80039f2f758c301ec04989f1600982e9e6d809e6b6c1a),(4,0x934904883583,0x363ceff000449c850400093bcdc61b030d77741206d98020ddc292005784f736db848c53419800162b46420089be0001bdf82),(4,0x384084954944,0x3600131ff8800041fff48db68db0000829e4e10019efc00023ff736e600466ce6849b703004c4f7ae),(4,0x905884584484,0xfd7e01319b0ec7e1600d77414db72f401e9f0015474324d81653c001ab2f730db654300023779361b00051bf9a),(4,0x85955945935,0x260ebdfd3d46c2302541f8e6d0d04c0194b74d5b6c1b28fac0157dcd98430000823ee9a60000224f704006dfc000267f16),(4,0x885585485385,0xc247fa3606c40013c41f84350e00c7d5a41858fd008ae5cc0012a3fc3409fcf6a9182891f6c4c0427edb16),(4,0x507407307007,0x10c8c251ec8db0471273404db6df28133f6001457481cccbc45d8536a1d88701a7aac00028eb50b5b000614bf0e),(4,0x437337037707,0x36d8062a35e8c00b2380011b7a21f2600834f7ca0cf0000653f89b627edb0ed03940ba5f90dbc536c2f16d1a198743f040ecbe792),(4,0x347047737537,0x3448007a8355b0d46895f4714186317dd8a30171be6a9015dad2f89b64cbc3600018f69cc7b5810b68ddef1cd23a22),(4,0x57747547447,0x1b60be1ab941a986015a76fb14ca0022db4df4300659f007f8b77e26d8d265e000827d02603a73c00045df09b21a1ce000456668026c574fb000cf9bd822),(4,0x757557457357,0x36e56c00a0a35e0c665a00a31f800069fe8850cb5f2b000393e90158c301b1b43fba8d8010d0f66cd8522bf0000565ee78cf44c004037a29e),(4,0x577477377077,0x1b00125ff5740e1d99c83a190730024198783611dfdb64cc9bf1e000559df8b0801202d1b392b5600f939b458911f0e77dec7e2),(1,0x777,0xda24d1437eefb0aa07ce000285fd9a)]),(2171008,[(1,0x987,0x1407ccbc001ecbec9c3edfee6)]),(2269312,[(4,0x907985982980,0xd821c0d6a08513f200048cdec986ccf6ef09b0f136df9b4f7c1e142c06fd481c0038117a2),(4,0x87977957927,0x136c927b3c0608eafc5020615c17e630545f6d110c0227fbf6436dba6901c86780946997d09b06c466f42),(4,0x887787587287,0xd903c8a060002787a0db0027f60002cfe649988039d7b0000d8bc136001aabecf076dc8000171dfda980761c000e9f5005300958c782)]),(2113664,[(4,0x907984982980,0x46c00db87d9293173600bbd3fb76dbc4980115dfb56800320e9ea9b6ed0aa46c0034f1e56),(4,0x87977947927,0x60efce6a6d80fdb2e64c0e3b98420727d0f5350c1946fc003f6c00045dc80a6db16d802af180008539812),(4,0x887787487287,0x8dbb32dd180178dff688009d7b86007caf64c81cf60b2117226db0639cbd2c2002418bf1404716c03e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(2163840,[(1,0x987,0x9c7c831218037b10414edf61b2)]),(2262144,[(4,0x907985982980,0x1b46c690759d8836db0661806d22af211b07300c7bdbb2c0044343c536d9b4abff22),(4,0x87977957927,0x80835781436c0002bcde29360308cb7fc4a008abd821fe9f2336db00324a87ba8601ca01dc09200014be00004b1f0bd0725d1a2),(4,0x887787587287,0x506ca9df0f8901977002b67533223d1b6c002e21be93005d527aad86833c9c0021beba9b6c01e652bc898ffac8e836)]),(2106496,[(1,0x987,0x13008767bd4c00f8bfa2)]),(2245760,[(4,0x907984982980,0x62d95f8002d97e3b42db1cdd4c9b600006cded4c4a330022aed49b0201bc800bb6a7ff731e8cd19580213ef982),(4,0x87977947927,0x3448a7af0001634e41f7701956c0336c00cdaf348006923c94c00022dff8e3a9f3798b9511cd8ad80011a792),(4,0x887787487287,0x943036c003b1cbd95836e43317ce6d7d1538130c09f6e7eb6dfa44324c800cdfffb26)]),(2172544,[(4,0x907983982980,0x40ed3630d6af9f84c01df578221b54e1d305a3566076b2e000554fc68c007ddb3ec5e7432b01e5f416),(4,0x87977937927,0x10098fadd9019fcc9ca0d8000fb5f9aa87602693200012347ec9437ced804faf709b6de8c2866d28fee6),(4,0x887787387287,0x1b604f4f989b6c110c8249597d289900c59d39d21a50e9cd86c02770fb94d8f6bc39ca0014753d8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(2270848,[(4,0x950930920900,0xc4167c00341d8b440af00bb0c7f240a980356e8730a079839180100c7b4236cdd00bb7db66940dbd6),(4,0x580380280080,0x36534aecc11b16630867ab20488f9fb70d36e8c188bd27ce2fde60006e91f6520c2c0bae87040db30daa),(4,0x932922902880,0x1b62e6c99856399000003e9f428843dad7906ae21b002ed9bf0b6c00896fa4813a1b68c13ebe0024fbdd2),(4,0x382282082952,0x84ff5f6c00125df26d85d3ae002beffa5303986f00001e2f91b6d8ad00baee6fd4501a2518004f29e353004cfe0001f85e8b64cec777a),(4,0x923903882582,0x6dd9b61d2edfd1a981937b60000659f91a770011d3f24c021c7d66db364405e3d8661024ae0165712),(4,0x283083953933,0x400404cfd9b094cedec3a6ca0cd3000aa776a6db6694627001c1ac0000edbf9b00b7bedca6c01bff37a1b0ff709ff8a),(4,0x905883583383,0xbfb680015bbbf0100cb53a1a4000dbfdcc855dc8346760122823943f6e87a91b7364a4fb000f70722),(4,0x85955935925,0x6003cefe26001e7f9a2c0d98a06a08a509800ddeae24704e60d222e00012e330509018000db5fc7303cabf72b0c1896c00203e604e),(4,0x885585385285,0x36db081346c511b33601e07d0aa6db984bf32000037cfe38863ab25a378f3025fbdb86),(4,0x507307207007,0x14006bbe000eb97f0805dbb0e94dd1b600376c7ff48053c8743c8001369800036ff579b0073e2fa5bd87e9003ea6),(4,0x327227027707,0xdb6e96df2a1b6c88c000cd25f2980947c0024a7acd981b6a44c00011271b3419ec1d9a1940019cbdbe6),(4,0x237037727527,0x10c07ee5c538962cf1d0126681a12863c65fc0013a4fad276b60131cbea9b6078853bc046000761fa2),(4,0x57737537337,0x46dbf23814d3ade24c3048fb1ffc4014eb19faaa001ce4f49b6c008c59f926c0bc2d380004ece072b9736d92),(4,0x757557357257,0x3606fee01860014ebf191b26b06290001b67e186d80008c13c13604997c8315b01e4a0f22),(4,0x577377277077,0x1b6db2200b421e64db0461b43ada811da61d5de003383e46f4005960361d3610d725becdb0003d2bf46),(1,0x777,0x24180010a3c9b0269afdca)]),(2115200,[(4,0x940930920900,0x2182f1f0ec3198774000118fa28212f004a63edd8a31fbd407bd850ff5802acb0013dfa2310db789002c54c0001fde56),(4,0x480380280080,0x36ba323ccc98003887aa60222f6d08dbc71bab30001f49ed120db6a96ebcc0037578360d415c6e),(4,0x932922902880,0x36d7df34761b0010bef54db60054777e83bcf60ad7683c50800a570ffc9802a57a1ea6cc9ccb80004cfb0084ec800399d782),(4,0x382282082942,0x200f4d87be120510f5ec68100bdbd23009f7ed1e24df900007f13f52802df3f63936d99b600146df06),(4,0x923903882482,0xdb600f6942ff160028af008712bfe2105010499f0009aa9e830db29b0478af305141b74a1b62216e86d800011f3ede),(4,0x283083943933,0x136db45b61745afda38a00d64db3d0d80e86980006bbc49546c3812d716e25b0000c23d1cdb60006e07d58c1808da78000919f0be),(4,0x904883483383,0x61001bd4601a09f729b00020df34d81be6a5e8e6286b2145d0fcc2027d89862df603ddd40022bf9f06),(4,0x84944934924,0x5006ed0c000893899b322e60003fbe84d9b824c004e1db14b4504bc77cce61717b47e6c00f67e0000245f064e5de86d85066ff0b79be6),(4,0x884484384284,0x124780014c7d84343850ea0e9945bdd0c582f73ddb307a3798db6ee10c00013f7a2430e9d49800018f71a),(4,0x407307207007,0xdb000bc3e850d9b9019670028de419ae1df5ee250e016608280000236fc349cd897382d41b2),(4,0x327227027707,0x1000aa537e0d4028a1db0e840005237b91f1e7c9b6dbac0022af3e2d98317c033d7e7e06c004f47f36),(4,0x237037727427,0xd80d2de000529ee20194840fd22a73803d3736d098ddf0e6109b600b702f04c0ce27df24407543f703db0002e8fc6),(4,0x47737437337,0x1a41d2906006e600f273600034f7ccdb0028e3f53a04fad1987250600a893df086003995800147370350013078001bf702),(4,0x747447347247,0x130dd9af94d93fe86077b13474411e6dd1b6c4d901ee04a21a031b76ffc183c7200920d3f046017f68b4e901fe),(4,0x477377277077,0x68bf400001d579241b6a1d381b810c93d802781be16da2d46f39931d66f00272cfdd2d800ba3d8a32e68018b0ef306479c000041a792),(1,0x777,0x186fb8045dc8b6db96)]),(2213504,[(4,0x940930920900,0x11800fd7b5108ea86c000051bf2b6d930ae2d8b51851d07622c0600f1bdb93003c6e51fe),(4,0x480380280080,0xc0b5cac86db2c0fcbf000c994fb33007243c2d140d58c61c00032f3819b5af449d0b600eb8c0006d3d9e03fcdb68941ba6),(4,0x932922902880,0x813a233e000046df536c578af000270d3936dc14300016d27cadd80d8374f61e29b46600503a12),(4,0x382282082942,0x61a0f37046d536d8330e3ce56ccc33d8000f179936db27a0000c7bc59b00026bdfb9b0209adfaa),(4,0x923903882482,0x181c3b8c9b31e4ddcc01403bb7f2370608aba7bd4db6dca0cfd51ae2443600a7fa1b602897a4a),(4,0x283083943933,0xd80065afa4c0c259cae870c8c04bef906c60fd07b0000bdfff44033fb000edb611b02cd8c000bd2e87131f980103c2bc9db757b2192),(4,0x904883483383,0x6280dc8bee36dbb66c006d9ee2018bf8019d8ef64436052343a3d0603000f72df49b62220b56ffcd9e),(4,0x84944934924,0x21b000230f98c33e8bbc800090fbf6465e7004cfd0c0db628c2837dbede70b902079a13581cb4c01c4fdb943000e11ff2),(4,0x884484384284,0x6dbe26fd2c0db6dbbb00101fbb44302144d1aa46c92054ea0c8c3bff983a),(4,0x407307207007,0x1b4c6e4acbf42200d2de0008c03c9184730019514f8200dacc0010538d360be448e315765000c1173dca6034e237d80430e42bedb0ee),(4,0x327227027707,0x13f68c47d390db7421b0b17db709437a9b6db985796780011a378b4200034d9fe23380b4c000f17a11e),(4,0x237037727427,0xa18039127d989517ba0304436d9fcdf06f0286001549e8981cfdf74683aff675a6108bf8009ee9be0c204c742),(4,0x47737437337,0x3643a88d01ca6db60001fa7d93600adb97cad8c3513478ea20ce41dcc11615276a08c9800732fbfcd8ea4b3081fa),(4,0x747447347247,0x6cc0ad88c3d81368bc16c000e657811f6dc0257e60050dfa61b0000f50fe4db17a701e3ad8000623f526010b7b6dde),(4,0x477377277077,0x280089ce94c36dd3230052ebcde1dab0073ee348d801c434f32032843d8336c8db0010e4f8a),(1,0x777,0x13600d5b7fe4c7ec411732)]),(2392072,[(1,0x987,0x1181648ad85118001c8efd6)]),(2261000,[(4,0x907985981980,0x1b00e5d7fd946530102b890d8b8003ca7e24c56264c000411e1484063ff7614900e883000d69c8c8c721bb6c2f7f3006),(4,0x87977957917,0x341d199b788a21b21c1b6284325362e6d800338fd1b1cfe380001f37ca),(4,0x887787587187,0xcc7045da3729336c079ffafdb10c0059b7f89b6a941b09e769e71307827457b76)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(2363400,[(1,0x987,0xca0f5600813dc2)]),(2134024,[(1,0x987,0xdb0214b00092bb086142f8020cf3a)]),(2375688,[(4,0x907984981980,0x118004a9f6e403c6e6c569a9b21c71d1a3f2833fd39ccc400743f000094df2e6db00492e236db66),(4,0x87977947917,0xc1825818006c0e44c2fe00c47b130eee68e4d10d00058af45430010a7f0836b7bd9b34a6d03639af7a),(4,0x887787487187,0x11b6000402f1640d80941cfc307f7d85ef55f8590c01698fc18800a4eff694e7f3b54303d6857c09b002ae77c2)]),(2146312,[(4,0x907984981980,0x23665400c68ef0350c0812fc2f41808097f6ef6c002843e8218092d0d053600a13a1e671f81292b712),(4,0x87977947917,0xa0c61b81f118f3b36021f180030be9028009cdf02506c8d86648c00124f732004d4c001c7f0ac00e27dda),(4,0x887787487187,0x30b9f460400084bfd36014c66ff7081b34d8a9fc7c6236ad1c29cec4071bba0db602de24ff2)]),(2244616,[(4,0x907984981980,0xd80ba96fff4b99a83c48c0d7ff6c190004a278550c000babda36005d84f24db64a0465300327741a),(4,0x87977947917,0x11b662015dfb0005f6742446dd96198085b8d36d80324ff609b17dcdf0a6d9151d9e831006771e36),(4,0x887787487187,0x23b3605ec9579aa255adcc0c155e013071250640bc69bec79b67fd65b5014c0ac1c0fc3bcd826)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(2359816,[(1,0x987,0x9802106c29180075f7fa)]),(2130440,[(1,0x987,0xfef33581407732)]),(2101768,[(1,0x987,0x20a9ed41b40947401100578a)]),(2527752,[(4,0x907985981980,0xc04639808a0dab3283681fed8002987b84db436c50ff7003983ec1d803aa74a6),(4,0x87977957917,0x6c02c0fb666d801e2be088de9830abdfb36cf8a8f3856db2721bbeb61888d8002228f26),(4,0x887787587187,0x180b6a7b04d8008bbe1e4dbb20078cc3cd36db64603a6f7a6c0033ef91b62dc929987a)]),(2114056,[(4,0x907984981980,0x24639801c45edc18421c41f24caa740015f5f26c786b002dbec127a296fcf8da87ecd8cd43e000c257726d8a),(4,0x87977947917,0x20002eb7f4180051e77db882322ccfea0f9f1393f8007d1f6100429e41508c390d99b6228d9983a),(4,0x887787487187,0x50dba3025caf6a2d2de6c35cd0071473f8298135e7b0db3c8960ea501e8001741f650000b9ffa2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(2393608,[(4,0x907983981980,0x608e6002755ea460023b07d942ef6f334c0122f7a5e300ae97b7020813e2b7cf130db5440017adfb2),(4,0x87977937917,0xdb00046ef41180007fbc19b463c05bba9365911e0d82498011b7e51203398492c01d5e606db6c01bdf02),(4,0x887787387187,0x46001b57e040edefb7c98270ed60c36db0879e3e46320fc059f2780406783a130dc0d800461e06606c02017b62e)]),(2262536,[(4,0x950930910900,0x30b12c00727c26c062bdf2a66036860856f37410035ce55879cda394c1f72700024ed1a390c3612af1a),(4,0x580380180080,0x43319901c26dca46cdd629a19b4a9b00823ec4d8d3386e0660709e002c6ebd8805c87d2e),(4,0x931911901880,0x120394190c48d029c07f8de040db669b16c86b380116fde4187b91b004b2f8c46daa),(4,0x381181081951,0x1b6038efb4730912fc002f1dfaa2003bf84f62300623fb147beb8024bf4345427906c000515ea937450009d36c32),(4,0x913903881581,0x61b01039d0d18287afa01305d4a3daa41b1cf691fad180027bf32606408f6e99ba0b0deba701000ac62e66),(4,0x183083953933,0x181bfbf70b6a7d8c795236e1222b60d84305e465b10db600439fb366c02ee57e0a0d80112763e),(4,0x905883583383,0x200fb5f7bdb60062f57a265823e0011a95fc4842fcb9cd1886c0032f1fa6d8555ae61ee510307459811b030be004fed1b2),(4,0x85955935915,0x12800709e6946464cd8012dfc2d004889f6ce4c003404ff39b6ecc085ba1ca80593e60d8a),(4,0x885585385185,0x6cc01b6091aadb10936001ddbe0dd06ef91e07388ef6dd061b000555f06a1a330c00fb9f9a),(4,0x507307107007,0x36c01cac6f92e01016cecc00102ba21302a2fa4da22e3bc1bb71b9b58b608c897526db17a362732bf32),(4,0x317117017707,0x180c7d7000eaf8d2004be59842647c6c001befc3e6906e300005737926dc18c59c0228b00013ef436),(4,0x137037717517,0x180a7fcfca0084eea71418156e7b90923002d8cfda281800113fb18192fffdc31122f7b600074bb10346f60091f76a),(4,0x57737537337,0x728e016af48d60600ae2e66d853af9e886006e77b38c03b78ec6b6d804bcafb3306b6f81b0130bde2),(4,0x757557357157,0x607637c002297fb990002c69f9519fe3619346d8008bf8000859e69003631b0adc1ff9ddcedb000617e02457c81b2),(4,0x577377177077,0x4db709b001397be2a6c003abf65b059dc0bc50593900019e7f389d7010668e12360940db1b821b3c2e),(1,0x777,0x1b70f629f3b000297079a)]),(2364936,[(4,0x907983981980,0x6dbf6de1243dee480f24b000b9bce60475f61ea6c20d2f87a180c26d1d12fdd2a6d9e),(4,0x87977937917,0x86cc9060f18300097bf1c931e237bec661b68336b0139fde99e6c71180f5dc0011ff3a),(4,0x887787387187,0x2805b3b0a18464366e920d4d324430005c3fc9418ce86dd8162aec80005a7f908dd2)]),(2135560,[(4,0x907983981980,0x680018b5ff88db000094fec986d3fb2283000588f62f2fab40118a9eeca0d9d88d1d87661f5ba1abed0361f1a77ec1a),(4,0x87977937917,0x36b5a1b6487e39933000455eae401057af10f15e6d910d8a23e6),(4,0x887787387187,0xc3045fa4bf64002011e49b6c0608d18143c6a2b4000129f81b600b33d93f95800dbf4920a38c016073a)]),(2463240,[(4,0x907983981980,0x6dbe26810fce7c2a0aed80268ec7189017802d86fd591b6dcc301e44e053842e3bcc0e0d8a),(4,0x87977937917,0x30a00002af79a8db0e7fdce60488000b9fd89b0030c49fcd30777d0000a67fa280003cf7ea995f643632356),(4,0x887787387187,0xa19ae487bc8c0229d841a981591c8318144de0004607c120e09c01bab61cd39b3ad20ae96c366378d9862)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(2405896,[(4,0x907983981980,0x136e5db6c084f94793203e0455c000ce5ee550dd336c0813d99c94ed6a0dd34db0860ca11600094789e),(4,0x87977937917,0x8d8003983e05030c0142ee8666c013a1782436db35301ca08bccda7f93c0020e74f790673f44366e),(4,0x887787387187,0x36031cfb431205c00917b9a6f8db6d9cc10d2d80010e3634db600a94f00004c1e4c81cd5e001b8f9190df2)]),(2274824,[(4,0x950930910900,0x12b9cde14c7e606f684eb461b6ee80b57d41b33116865ee36001157d220517a73da9b0047e4f66),(4,0x580380180080,0x136e4db091f053a130e67b8c8056b18002307a150db626db635bef9d9300f491fa4c0184bd82),(4,0x931911901880,0x18350f98d800094fe6830bcc0000509f689003794cf64460538f1ed9e8c0a10e04db0139cbe04051b80109ec0a),(4,0x381181081951,0xe2acc0045cedf73006ade00021cfe1f28c70001357d8f0bcdda2183ed1e00153f7091b7cc800e643e8db00015478a),(4,0x913903881581,0x501860b0542e6d11872b00917c0011a5e4f4c0013567c95b361614ef316db56),(4,0x183083953933,0x4020a39da402c6400011f3f9cdb626c00947f6d522828003663601312fc7b002168fa1800745ed82),(4,0x905883583383,0xa000aefde0609d9b002191be1f6c048c78000ea9fb4c3c95f6edc4003b5afa318300427e0000babccc0a3575a),(4,0x85955935915,0x206a5a37c0005faea5b60039778a6c006dfb12e1058366515edf532039b0e646d87c3ae80736d81541ff61a06d9e),(4,0x885585385185,0x1b157e3d9260000c1bf9360055f6000169fca8df3e301d52d1b88603c5c862f285046aedf2d19a),(4,0x507307107007,0x62fc3a00a000d03b0c983209c8407bba30791b60003be7a102263b14f19a9e0c476ebc04076bcc0059d2d15e),(4,0x317117017707,0x4800b5dfa1b3175ae643261836e8d801e9ba94db092e92cc11301feeffc59b05f63c21bee8d8a),(4,0x137037717517,0x254e15b019cffc6901db600a239da3007fbc005b8afe239eb90c0c082e6000745b18c7b591324d4af712da3810f72),(4,0x57737537337,0x8608c4006c58a0c041ff2fe2613a2ec3181615ee9a00a37dead402d509f6a60332f0004e1ee8d80713e56),(4,0x757557357157,0x119901de6c314c1f6df63ed523277363c419af4f536940153c6203030321b56),(4,0x577377177077,0x2135de3d91b64f78d8002b8b854c052cbe0605eeb00123b60936016dbed8d4adb600317c00062bee2500cbe3ee46),(1,0x777,0x4db76503615c2d8ec02)]),(2377224,[(4,0x940930910900,0x600216df08c1b6cb817bce53400517c890de2549c087f46c4461c06d990f19b3062376),(4,0x480380180080,0x6c019937ec44088fd5f226c011c3ca9860007b5ee9b6a6d8034bdaf6421bd140c609b0fc2e),(4,0x931911901880,0x2603ca7b136ddb3082efd9a567d0027ea47e246ccc453bc0043e3f590b4e01410c0003daea40505bc2016),(4,0x381181081941,0x3e1c206dba906000953fdd08193e8b3007a5ff8a6da8080519fa933167f89321a65472e536dba),(4,0x913903881481,0xc3f33801097d7fbaf77b0041efd04ca7590619e9fb4013dfa536db0008f17b9855ae00503d0a9b606db48c8f22),(4,0x183083943933,0xd80834ef3607c9b660c9388bdc3800222ba291e054ea5c09b80e76d6c42258cc1d29b0001091e260b11800fdba1da),(4,0x904883483383,0x204e3d1f9804ebec19b600c6ff62b04b1ae84c80ff930004fbd3d300092bfae406d3980042b7909ea),(4,0x84944934914,0x6db6a6c0ffa5bd02e24ef04fe6630092378099b958ed3c0266ec01b2442ce00013f3fa9b0396e41e49804f19a02),(4,0x884484384184,0x2c8f8320ef5f336c00368fea91b6e96050cf9d50109fba0c21d34bbc89e0cada60001b674331c0e60041e722),(4,0x407307107007,0xa181f003f6241b65dce3da8495d000020178ad01489b95c9c8c03be7b76cd3336daa),(4,0x317117017707,0x1010d3d8a86001ea4ff23b866007e6711a87ca600b84f60ac1800407aff4409c9f668800809e1062),(4,0x137037717417,0xdb00039afa9b60099e766c24f809ef0c0478980014f7619983c80e02031ea67e4e320e56429720daa),(4,0x47737437337,0x1b6db3360258a8f379b306d75060063dd0e9b0cd57cc0c0d84d5980052fa626c2229d398636240cc0080470a),(4,0x747447347147,0x50e0ab70d5ca401fc00595b049b02756f72db64a86000679ec9861f3267dc9b6dd1b4621b992),(4,0x477377177077,0x50db18488ea0e13790f2a8e00939c711b61f13047526db4260a8465b979c08751803f1cd8a),(1,0x777,0xde780949800266e34c112)]),(2147848,[(4,0x940930910900,0x8c16bf6000d774c5b0097db9f29b6d061b206df27819003916af36c1a76c3a612f660016d9d66c1760cc18a),(4,0x480380180080,0x10317f72c100ec001a774398115be626300001107c190b59abee891bf51e870cc019e7be70355643e6),(4,0x931911901880,0x120d5a30164fedfa8248845faad807db7d8bccc0bac4ec3752e879db8557b00d46933016),(4,0x381181081941,0x6dba5300d5f5d0e4dd1b019e0d9e2c2bce0123b000384e24c04ff5c0029871246e48c009dafaa),(4,0x913903881481,0x3609abc0125fee5e3001bcbc0059dbfad184ef998c19d9a6c000b578d31837ab031d7304484649b087aaff0a),(4,0x183083943933,0x26c01224ff0c02e7f6689e3808c721b08012c2ff8e469cd8158fec62246b96fbd1ae462e),(4,0x904883483383,0xe17f0015f57fcd9b74ef726d3140e0f389901511cd16009a9de0943024235b0a90001dc4f16),(4,0x84944934914,0x436ec9b56980037ef46a180048bfd930483360cd82be2e2639e5c0006f1e0201d075edaa),(4,0x884484384184,0x23688e00b1ff95293e6d8220058aea26c1f3090839d00081fde272022ff8731360001117ca),(4,0x407307107007,0x1b7ec03fe2fba442658f7530010fe606ca0db44f01f541c89360103fffc0206d801302f96),(4,0x317117017707,0x60058fee8a1b67c52b1eb40ff70001b4fb430dfa6d83f2c3d8f4c1d97330769b0008159f2f91b6017f777d2),(4,0x137037717417,0x218003275e0917fa1d261a9f80008efed9c8074af0002a7fab127be0009ffc4db6dab9b6c0010e7e6ea0d800106792),(4,0x47737437337,0x21b07de92e710c14d9eea72f7f618183f59a3669b13a71ff51a059291c09869a6c336daa),(4,0x747447347147,0x383adddce47b0d96099d8c4028876af61f55800a279a2290867149e3524703da880f30008beba446018c637aa),(4,0x477377177077,0x98445380063dc0b6004681fab1fe579b9701fdfb0609b04eae6e6042d4d1b7288285cef6a46c000268faa),(1,0x777,0x70394863e624873a)]),(2475528,[(4,0x940930910900,0x20005ccfe3033ce6de32300903db3360c21fed59413b21e88d1a86007507c8c354423bfe),(4,0x480380180080,0x1198b5b4004416000340f2a608639d2842ff023663fdb886d81d1a8e6661b78cc184bb0003cc745a096bb0d82),(4,0x931911901880,0x541cdfa1c24c003a8f6d51011b974330008c39f0984c8fc002583308100572d8c7264f320f04988c001df1e66),(4,0x381181081941,0xdb0f92dc0018adb10a37a0bc0911f0388201e31f7ccdb6fa407f9801c81f291800704ff8cd8000c83d56c0094bc000204f46),(4,0x913903881481,0x307a6c05944b81a80300c701001faf000234fe4c3525c0040ae74836e110007adf93617a0c008e5752),(4,0x183083943933,0x503d830257381e6000146af64ccd72700559bbc861926080770100eaf99230e6c028cbee762aadc00acc68c1e),(4,0x904883483383,0x42470002f5df936c7cf61789cc48302931d8f5418e4fcf98b8e59a3602366e405d13e8698421f8004639822),(4,0x84944934914,0x8c008bfff26cba317b51a2390d811b6db04264f88a0e073827bd240014447dcc801101e66),(4,0x884484384184,0xd0f3e26886c07c034f07a604c3869c850b274b263e0014cdf43a182b57bba15f2387a143659896c22),(4,0x407307107007,0x6c02097be66c05fa3a5303b45e64400a5bd8248240209fba403141c8749803d67b6362fa00026cfd8a),(4,0x317117017707,0x6111660002d3ffc4c1f0e8d50eb7e00bd17cdc01607d09b6002bf2fa6d8000bf7d1cc0013d7cc46d8ff88c5e76),(4,0x137037717417,0x9b0220b001079de615127801283e814306c136d93040002bbfe19ef900000445f6984f9b6c18800b33f82),(4,0x47737437337,0x1600dc6fb6ce6cc4a1577000a497d9c51db4609b16464c001671e66db78ec730dc000482fe50db74e),(4,0x747447347147,0xc0005eb7e021c5fc3ad864c2063a3646d60cd304bddcc4c43698009d7631980e95edb350db01278732),(4,0x477377177077,0x186e9600df7dd3900bef9bccc2329d0e59c5dd2d8002f77412c0f36fbd2016a6e631524600368f1a),(1,0x777,0x6dba340023e5cc1de)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(2246152,[(4,0x940930910900,0x6042cc0062fa61b49c2dfbd8374d804c02f46c03ade8c88238ef462ec042778000578f14405027e5260083ad7a2),(4,0x480380180080,0xc154af942c8e40001657f230009be4fb5b0101f8003b82f7644e1d1b666d807179d8d42193712f38cdb0034860002e4e26),(4,0x931911901880,0x1801723c62001865f6298058f7b70c1b616398578d10057959fb11a26dbc4d284bba62),(4,0x381181081941,0x3600549bf0300427ded926d440017347e39b6dd60618b80054c5c0cdc1d6918780c2282f62),(4,0x913903881481,0x9fb8c8803bfb8d09d3d0800f46edd01268c3f524b0561939d9b6c269106e873009fb6016002c478a),(4,0x183083943933,0xa2ce689040cddce2e264000f77cc4004fe6809b00b92dbeaa003775d0ea60182027c9b00146f8a),(4,0x904883483383,0x80573d8d300f871ce9180e62f3e208d98ade4a860222b6203ec9a375b6000222f3200310bdca),(4,0x84944934914,0x302933001345c66c021ff72cd802a6dec6800018aefa485c3bf3d7109df002e6ee1c86a7e86460aafe76e),(4,0x884484384184,0x6096ee795e43611bbf001bcbf326c0008bbe09b0e02183467236001e7fb19268f800cce7a5280ee6f4db6da2),(4,0x407307107007,0x38026173158078f74a6c40338fa065010ff354c22e9fb5d60688673001e22f0a610c130002cce1514376),(4,0x317117017707,0xd80089cfeb9b6c588901d04c71080011a7b84db628bcf80497cc099800fd380034ff4936db2),(4,0x137037717417,0x83c0f003d3738c00d5bdcadb04734dce6d800267fe6210a794f8d36089acc0004a3a819b3a6b5ea6),(4,0x47737437337,0x401d122be8506db9650d828040febc536c01a23800143face554f5600029868e8595cc4c0263fb06),(4,0x747447347147,0x1b00b6a5eccc46f56000dc9ccb6db008ffefc09e1c03bbf7aa011a7b00029bf88c362f35c500d17d18a),(4,0x477377177077,0x102bcae000761d84b6c2df3b30243060003bbf818c3de0c47800139e7d2a0d817460f6aa6df0400316e000907a12),(1,0x777,0xc213d41b436c0784caffa)]),(2359368,[(1,0x987,0xfc68018ecf443621d2)]),(2129992,[(1,0x987,0x2847df575a59eef36d8a)]),(2101320,[(1,0x987,0x6db036c07bfff446)]),(2527304,[(4,0x907985981980,0x241800d55fe9b619a6db4a4d802ad7906584aad40d227d00839eb023d92037d10c801d56a0c30cfb30d744a),(4,0x87977957917,0x6047608d9897ffa02f31559fb5721b6c9a2ab168db516ff4344c0b9f3000240d19d802c4bdea),(4,0x887787587187,0x3628004ec3864dd013352d60b520db25a47800146e103286d807e377f910db05b000ed5ea900b069a212876)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List ExplicitEntry := [(2113608,[(4,0x907984981980,0x1b60271fa81e6d944e15d09a06e4c20532047cdef6059b003a4b7eb401073e0011f3e9319f8f000a2bdcc4a4fbd8a),(4,0x87977947917,0x1b6c00dabc869438f0d6d31200f65f768837c020cfe829d46841b6fb0950208e80a04d1bd6),(4,0x887787487187,0x2021dfec49b01253a80336dda01003ef536ab80b917dec639a076009b00018bfb98abdb218a)]),(2097736,[(1,0x987,0x3060067fb009f86c0237741a)]),(2523720,[(4,0x907985981980,0x1bcf6192314f0071fa2b201d2b000ba3a3c83e746c58809eb3d0c30fd30aacf41641b36),(4,0x87977957917,0x102a5e8e4cd10a1ab344c46dfd02db604a3e3a3261b4f7639a64fe),(4,0x887787587187,0x4002813ecf6c009bdf345001c35b4510c6a9c6c3b6282893600cabdea6c00e2bfd0d986dad1ea)]),(2396744,[(1,0x987,0xa1a9b232)]),(2265672,[(4,0x907985981980,0x60c107db4166033ff74983557d89bc2605da429a8168315ce1e411080022b3e4c86e),(4,0x87977957917,0xc1fbed4005815e6c1327b619e1bde9ea20943b42c8e4334da2),(4,0x887787587187,0xd0368e96129b0104f0809593e43f49b73412187e989b644d82)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
abbrev c10g10 : List ExplicitEntry := [(2409032,[(4,0x907984981980,0xc2be2e000b274e64004d27f29b3a1f3001637403442b12e894c0b69ec0ddb51ccdb68040001f27a2),(4,0x87977947917,0xc39af312009ff4c4a027c1690c834beeb90071f3f2106081f3d60c052f7b6654bf00abb466),(4,0x887787487187,0x1418776df32214c44fe806229bba31f200c3f6c498aa37d154b072b6db16)]),(2507336,[(4,0x907984981980,0x30bf3651075034c00ab5c839b0146fb54db1674ae89543690097a04d8f36db66),(4,0x87977947917,0x1935d7a111e03b64b4f48acda10687f6db266100c3ec4d2599a0d45085bc6),(4,0x887787487187,0xa3761f982322d81630d9a2008b13ee188de1003c1e909ba0215cb9a2)]),(2277960,[(4,0x950940910900,0x6d99820f4991826c0d855435800942c69adb7c98323f709b36),(4,0x580480180080,0x4eccc07ddba6c22db7e3060c4e60012f69093c20517d0d11805d2aca03323a),(4,0x941911901880,0x3400d01edb036dd4c23f65fac0a6db0d6af9a2a6c3e39f60cb302e6da1af8800669be4e),(4,0x481181081951,0x6dbd11b0267e5a0a6c071fa1b6d9a27b927390f1301f8f72887ae),(4,0x914904881581,0x36d48db04c0689ca04663bc0e7a8d02e646da388db6490567402),(4,0x184084954944,0x253300c401143e43cb6590de246047fec9b41b7c88dd2b5779ca),(4,0x905884584484,0x1b60b05392070a004d6d01183600097bc1b6dbc66d600940000a4fe5203abaf441b6ee),(4,0x85955945915,0x32511b14464cb03a6db65b164e4db46),(4,0x885585485185,0x807d87425366cc01f8da0a286186a4d29366e600813c8253674407da6d808af580006ffd8cf01fe),(4,0x507407107007,0xdb008b86901229be80c4020014573024d87a1a46c4d8a9d576049b000f9fedf89aa3002d5f426),(4,0x417117017707,0xd03e00f63e6e6c00fc360534c0e61f28f701a6df1345c01a50ea12980160610732002dbe5002),(4,0x147047717517,0x906db9b009a2d21c8c00f87d81ecedfee00080f4a7306f7b40c4c03fdb029b6d89b64b6),(4,0x57747547447,0x1431c47aea166db0062135014db00369fc081f31f7afe9b6c30d826412481a),(4,0x757557457157,0x36282cab43300010a7c51a96c033fb9a20463a6a6c7251346146ad1116bbc02af7480c8607c8376),(4,0x577477177077,0xc100e9b5d15b603618e4053604109a111ba0e6456650191b46300d5b0099fa349a2d19a),(1,0x777,0x18789ef68e6db26)]),(2360904,[(4,0x907983981980,0x100927db72580766b350e49b746a07fb9348116c8024a51a4854be6ecc06f9390c23f3b0da2),(4,0x87977937917,0x22428d9151b0f800893f7406a38018f6e8149002b8390136d928351116c52),(4,0x887787387187,0x3058289a931275d1b26d80030ff6efc836d82311d410c0913742a)]),(2131528,[(4,0x907983981980,0xb06c076da001aab4462187c636b009b18146e72886e4293d18bc805f63a118cd13d8a),(4,0x87977937917,0x4032ecea0a44fe0ac2bd4004404cb600a31a40c1802b6761499102961b50891b6330cb34a6),(4,0x887787387187,0x8015960812db4765b46fd4b011c23d860c476b4873233b3eb4750d8605fe68ce)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g10ok : ∀ e ∈ c10g10, c10valid e = true := c10good c10g10
abbrev c10g11 : List ExplicitEntry := [(2459208,[(4,0x907983981980,0x1010061ce68ee5b6e800463de2a072ee87e9ba4713c065dc0017ee88e0042fd05300f4fa2378da1468ee),(4,0x87977937917,0xc3308a1b6e51801d403f736d81bdeb4448fb7a83411826c50329b16),(4,0x887787387187,0x668056e759a11307559e96e20018b7485a00024cdf2a6d91b6daad8cc9bde39836d9a)]),(2102856,[(4,0x907983981980,0x438103c2b7b7a984633b0eb01c26a0284143936d59b062ff646004bf7bb6),(4,0x87977937917,0x6c01631ff133603280345fb045b001af3fd4c0776dd00d436c99b001d89f86d9a),(4,0x887787387187,0x24180c09bb1ed827bf9dbe583a26dd1edd807d0d04db6d9cdb430b339aa)]),(2201160,[(4,0x907983981980,0x267cafe8ccdb00145df14c88cbd1b6cb611ceb0821cdba30356fb08941b61732fd84026cc47ce0008dba4a),(4,0x87977937917,0x36af6f3a12a001533000260d054d82e30747b623fa0d826f4014de5f20221a5761c00288b60d140da2c361af5c79062),(4,0x887787387187,0x1908d9a406cdbd4db6c040b49fd804c8ad418310c5d85d9416a6dbf3202)]),(2528840,[(4,0x950930910900,0x1e0e861e90418e0d6006a7d3536021b3ee00cc903a6c12914e9490ca06d7e50d11d3069e3000ed5b41a69ca),(4,0x580380180080,0xc43fbd88581678e000577a5a6d80069f7bb436f13007969d0a6d934404d899c869b21a),(4,0x931911901880,0x1336d3609184ccf6d039b008a5b0ca093b1f74236aa1fd860031073336db68e),(4,0x381181081951,0x4c00783f120027ed85470be028e7f469090a6f046c8f2800db002ce3ecc461b4d5e866dc2),(4,0x913903881581,0x10048fb600c0898fb24356e6c84bd3e00118db108ccb46c9fc800021ff966c00420f572008dcb496),(4,0x183083953933,0xa0c1b6af7283c98021b4fc4d774003a43fba85d580181e8dd34d8982d6c0109ec426c1135f4008daa),(4,0x905883583383,0x1400c1ac000f6b9061023bfea806e6c225f9f9017709cc023dda03e6ca086085df6d8a28021f8d8976c1161fda42),(4,0x85955935915,0x1068d7a1b4049c68e550194fd10c25a1ec3d30c83c802db6003857e4e643d361d6d80024ef16),(4,0x885585385185,0xc18000833e9940c7bdee7e9a000530fd66000abff04d84dee68c7a2ae2600044fa126db730dba),(4,0x507307107007,0x1002e69f8b6e8013037d5a41e16036dd36c00471fc0c4681a2a509e624b98686db7ae),(4,0x317117017707,0x6c8249bb4800428f131f887dca164fb006d46f2690629b000252799873ef70e),(4,0x137037717517,0x1b008303f06c9af2d8629b00647a4ad81abeba2136df98187f46a6db50837281e3e),(4,0x57737537337,0x50640ea1800567bc512c681b54281b64a99e0388fa5269068600a139016),(4,0x757557357157,0x1b61b57fe6a1746436ea86a0099198d1cc116f8008ffd0b4c011bb581d4db24d820d07431b6003397ea),(4,0x577377177077,0x2022bdec1db61579a75094d811c1f601836cf412ab46ed6c00b51d82be10db836db16),(1,0x777,0x4364981b7aad856)]),(2373192,[(4,0x907983981980,0x85bfdec8c069c37b546cdcde0227e868f350d408180013ebd936d802d5e8c497bf80015f7e0e),(4,0x87977937917,0x36c0bb3d9b0e80411d31264039fb3c2065b6c00124f8a1ffed191811ce9d12cc74abd0c46e4ce836),(4,0x887787387187,0x1a0837b9a688f536a0d433d2ff60d1000edbfe0600159fd2940149fb210dc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g11ok : ∀ e ∈ c10g11, c10valid e = true := c10good c10g11
abbrev c10g12 : List ExplicitEntry := [(2143816,[(4,0x907983981980,0x2e4f6dc91a6d0000e66fb2402eeef66fb02961ca054c300169fa08018636359903d308390c2e3980c99d39e),(4,0x87977937917,0x100b5194066dd389fde021f1e922408c546d1126d81b0286ac0007fb4373023ddee84049e53dd2),(4,0x887787387187,0xc00c7dfb02234c97ce909b003bb87c1172c0663d1829b0002dbf8886c0404cfcd20260d81308f5a80a)]),(2471496,[(4,0x907983981980,0x36c004fa3f5a055f600474d8b78400445ecd6df79bcfd11d9817aef84028d3b900001f4fa2db6de2),(4,0x87977937917,0x6d800368fd0c1a51e000d81a3246312ab081d1151984089b000407eaa1bb5300a80bfac8496),(4,0x887787387187,0xdb310c08c270001fed053c3e453906260ca9da326db28459bdaf9075414e5350728ec390d9a)]),(2115144,[(4,0x940930910900,0x280935e002cce89230019d6f14c654ef6090d39b264f8b00e84d83327276002c6ec2336db182ac0b54046),(4,0x480380180080,0x61eecec4050224047dcc9014306f53237418001cc9f09b01097315b6d92),(4,0x931911901880,0x186015e2bf76c092be8dc3302d5d2cc0c09c0043f760492414d8008b4f708cc8f00213cc1d1186d179006),(4,0x381181081941,0x1022a3c841b002167ba78c3141576949b72936dda098683a2a6078bc0041ba41cb6d9a),(4,0x913903881481,0x1a0600f17dcadba98b800572e86488c83bc13a418841c0016e3fa5b0049ac00115b4e66416db07fa6fd099060a37dba),(4,0x183083943933,0x26db606db74f30615a742237373944654469c862db00106fca2bc6028c60009635034db7ae),(4,0x904883483383,0x3032e6a0e6c01010fda6a3190dd22ec79b66af5dc02511d150edbc0113f902483780d5d6f412),(4,0x84944934914,0x723578da20085a7cdd29bc2c0008f8faa4d801db7602400bcf4c69bc13373000172dfa6),(4,0x884484384184,0x60563e00103f3336dba2c78cc1d1b64a006f4e46001c269011b6c54c8cc2192),(4,0x407307107007,0x3828ee1d8668dd313530129f08008d803d2b48093c59657a233385a6db70d8014df416),(4,0x317117017707,0xdb6e8115680047b1f6c919db126dfa4d80072bf0681042b306fd4823ea07d81483003827ba),(4,0x137037717417,0x9301590c6c031400d9669a91b02947dec090808c0ba8726a1d354d8011d3f0436000f7ef66),(4,0x47737437337,0xdb609180d4bdd2512764312008c0f6a9e414cda6136ecc00cb9ac18d0dd2),(4,0x747447347147,0x601a3f45110f000e22f67205f8059fd296dd336da900234d3dc60a1b27600c613f2e),(4,0x477377177077,0x4dd91801343e4a80df7c00a2b9013606b3300059fd21109028366cdb6d5b0568da2a),(1,0x777,0x430001f3ff2436dfa)]),(2213448,[(4,0x940930910900,0x6454309bf462cb71e8cd1800016afb288a6d802693d8e44b1c0009abd5303be7c000b676188368e7d9a),(4,0x480380180080,0x4d6272b50a30110bec9309399c9018401bc5f618e2800245390562002e3fed930084fb0236d8a),(4,0x931911901880,0x214701e9f4c7a935698901f75a1b401d0e688ca95c8000841ed9b2b69692f9006ca1d246000595eee),(4,0x381181081941,0x1b51c200576c00213ec21cc8447c1cc0c300cabc0012b57e180ff36db55b6cdc50b90db43076ac00cf186032),(4,0x913903881481,0xc36c28004f4a28dc802422e82ce063651d3d40b6dcc1b250ccd8013df4b730579ec0cdb06),(4,0x183083943933,0x1b6c0311d18d800329f54db83605a0afb474c07013e5025436e99b72987f360e),(4,0x904883483383,0x220d78c6c0a8c009bf3f5286df180bf4c2014db76606f3c005a7841c9c6c677502270e6df2),(4,0x84944934914,0x1b35f1f90950e686e6ad352000c47d9bb6db7e88015c1ff435a742a602beebf6605002),(4,0x884484384184,0x46e820001eefc330db0008fdff168ec02441a33610db2db060b87307210c0c5386a009419a),(4,0x407307107007,0x6c92a1bd58482d045aee4812314f2000c227dc286c0cd1e84886c146da2),(4,0x317117017707,0x1808336316d926e43c2dd1460253ed886786acde00085fa73006ff5a72283123024fba22),(4,0x137037717417,0x236db6c40103bfa1530c5bbb08305917b0006ab7bb30174bc000c474e5b00dfbd8336c9401f3b00c02a1f61022),(4,0x47737437337,0x27fd8000665e288001271e89824ed60236400980c9f3219b23666cb022600fa77ff7e),(4,0x747447347147,0x917a00d9c927bb0c7989c00e85360046d7cda6d9ad9806c3707002b9e8ab001dd7ca022),(4,0x477377177077,0x6d02db54ec04db151296b0019b194101dcea0d96d812563ea0021da4c001f77d04602e4f5026),(1,0x777,0x6db000dd27ebb6d82)]),(2097288,[(4,0x907982981980,0x3708118bd1050d8263a16c00f86d85301b8fa394d82efecf4e34de3a6c0009fff63504c7e8f743a),(4,0x87977927917,0x23cf46000463fe6df26c59bd5b408b6018d7ed19b01c2f7bc02d7b9ba61e9bcc1908000323f66),(4,0x887787287187,0x557d0c040014e3ee88db980ce590cd8889018db21b148d80095abf45b000342f76)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g12ok : ∀ e ∈ c10g12, c10valid e = true := c10good c10g12
abbrev c10g13 : List ExplicitEntry := [(2424968,[(4,0x907982981980,0x402a97e000287fa3430076ded1c8c0aec3c000678fe5c7be0f902b88d0c0427d80a1000037df84c1b00593a82a),(4,0x87977927917,0x3b5742ac2838e7088025c68a280014a1d089b2ef33a416602f0f43a6d84756de8186c1e),(4,0x887787287187,0x182149800665a4890394400e74f7d14c3c5e5f6ae6049bb5801301b4fa0a240980cdb6d7973eec3a)]),(2523272,[(4,0x950920910900,0x186f4c0a673e884d806a6b1e6ea0c08b0d9f35b0914d41a9006ac9840e865bf851351e428d80b7c1a12),(4,0x580280180080,0xd83bb7fb830c00900fde32dbf00a49730274cd260a301f4103fbd0ed920de34361297a4a),(4,0x921911901880,0x7061d57a1a000c0be888209971e002084d3c21b789b0077a7c829b689b600545fb844c1a154fe8d7e),(4,0x281181081951,0x156b8003563ddc436000da0f44202651fb6c081b74db211b34c096db21b562017acda32),(4,0x912902881581,0x180a26ba721932f5014c68468f4db647f25b43460db667315b216e4802a860049afc536dd2),(4,0x182082952922,0x4db13615020fa036228a2013d750949000403e924d9336cb79af4d8c581665e836),(4,0x905882582282,0x221c1c52d414db569b64b622478d0536b268e7a148d80681fa3d0c19ba37f4119a0f6),(4,0x85955925915,0x34832db35005e7d8644003eebbc9d437681e764327343b5cc1833031d633a5a),(4,0x885585285185,0x1b001a137c1a06d826d43ad8da3ad11241b536d8bcd8624cbf70982fdba5a),(4,0x507207107007,0x62601912a9f7ad89b55f90d736d91b61f42cb4549f77b0a0b93e7698c36379d08e60d8000a61fee),(4,0x217117017707,0xa01fdf6650004140f04462edc9dda015840af604cd8047df4050d841acf6a0c9436c354987d1c2f9754016),(4,0x127027717517,0x40008a5e260e7cc00d1ae4019b6c00ffbcc08b0461f6291bac0dd860a10bc38720ae6d80129bd89b2022e31a812),(4,0x57727527227,0x11800a37e16c01139a2a8009c9fc11ba627fc07eb4784d9b9b64e2000f0c3e9e),(4,0x757557257157,0x55ac04eba80881f21b366d8a8de36c017faf826e13601c0cb3fdb6db66),(4,0x577277177077,0x1b0030bd40531674000b03f64db00103e5ec21b0e536b4979b4091ac974f11c5e4564483236cab959a12),(1,0x777,0x68002803e492c70008bbdba)]),(2396296,[(4,0x907982981980,0x2c009bdd2d602cff68e2012d0e000af3d082edc86e9b0117ab0808c1a51ac108c8f21c36c00b1fd9a),(4,0x87977927917,0xc42c5800eaf5055b009ab27c123003fa77e8e0841a118003a474c64dc1318c09736421825ae4d825432),(4,0x887787287187,0x15fa1800d03a819400c77800da799230859ea0d414d800080fcd50d800e2c2d414c0207d313a63a8373466871bc00062fa12)]),(2166920,[(4,0x907982981980,0x1b3ee99b10b6001af3f1340d804fdf48280a1dd191000805edd545f8026a7d00a200068bdf0db0066cf456),(4,0x87977927917,0xd94e22e0720c0c39cff0710002033f8db6e9a03cc491a4340267ee889b31053d9868db00379744a),(4,0x887787287187,0xc82748cc000971a126c5340ce7d0b0003f46c788dbe480377dc000509a0b80c63c0031ce8291800b92fe4642bd575a12)]),(2265224,[(4,0x950920910900,0x36001b8df766021ff6cff1180156bec920c2a7bc003ac7ca602b07d438d805447b4536002a23c56d92474db50f6),(4,0x580280180080,0x4000236fbb9481c0224fa1a9b300ab6036d029b0008cbf49b6db266dc262226b41405506903a),(4,0x921911901880,0x427940f8c1f2640002a3fc1e2f4b4232c00164fb7619c7a80005395e46c0c56d60c4c74db0047073007329a600c4f19404e),(4,0x281181081951,0xda847b55436116092418001b0b404d8006a4f81814573442d7b4000bd5fd14dd22bef00a97cc0c633d86000e27436),(4,0x912902881581,0x6d84c2ed816db60027137cb202f3f6c5b000cd0e7839841ce00267d886d80ae0f90566c1051800c6db0ce36bfc2026),(4,0x182082952922,0x3603726e029002dfc004b1a5262861b00edb0061f43e145002d528e40d982bafdd0934d96df2),(4,0x905882582282,0xa0003bd7e2f981826f4442011a8eaf248c40053218a46dbe543fa411a7437e86dce01979c0b0256de001576618e),(4,0x85955925915,0x11b004511ecd421e61be8c6463cc924151b87e8090c89c00011d3cc8e088d4b62dcd81547bf10002b9fba),(4,0x885585285185,0x640c2491cc56db149ad90a00377ab48301036006435f252034cd7f6d8a017dfd8001d3795e2297364b6dea),(4,0x507207107007,0x141b0002357edeca6940f669b6d44002987ee9932c23d8016797619a830010b9f866db6c8685c00d3d17e2),(4,0x217117017707,0x101b36ec1c906f93147b3800203d2936df2a001cdde85260a41b7ce5abd1b86),(4,0x127027717517,0x100217e10111c101bfb500640c216002cce7a90db000831be0fc7dc3a00d940536001583d102062e),(4,0x57727527227,0x130468702e51763cc02e6db66403fe6e8868a4adcd1310851db4e640131fd408d83d637412),(4,0x757557257157,0x86395cbf472db37cd801933ee1d568d8a620f1a37fd2cd80653edba98094ddc6014f6e8ce),(4,0x577277177077,0xa0c37fb000670d7c498000725f478800365fc021a337f5ba236c183ed00408300c0009175006200b6cc000a37508302273dfa),(1,0x777,0x10019d70005b3a108ade04a927dca)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g13ok : ∀ e ∈ c10g13, c10valid e = true := c10good c10g13
abbrev c10g14 : List ExplicitEntry := [(2367624,[(4,0x907982981980,0x3608711f2046db3f36f920059c70002f739de6db550db0610c0023bfdac6673a02),(4,0x87977927917,0x1b0000ccbc44610cb7f4226c001eef91b00c37f40a6841b8b5037a2a3c002831fc9a052f31b1610da2),(4,0x887787287187,0x3602ed3b0ccb0cc042160004ecd8548089fdc1b6f94c1aa8d2490006efe9052193b80024efb20142f8008e9a3a)]),(2138248,[(4,0x907982981980,0x46169f9cb6308002a97e6f9b661800c09d100d3640260966c004c7e864db00735d8c76d9a),(4,0x87977927917,0xd824c77de8436c91b64236f13300b9d7720c1fae8366c551b60011bb477db6daa),(4,0x887787287187,0x40117c83ccd8534c7a0c5280004413ec4001b37b220262780314af125a87355869ef21e4667b161002)]),(2408584,[(4,0x940920910900,0x11b664ed1e9f9fbb0a08c9c4c86491800603f7cb0d80b000c234649436ae99a),(4,0x480280180080,0xdbb36db01c538e4219a6fcc012e7d0188f9840e1eaafc06ffc2024c0a7906a50c03a9b5f26),(4,0x921911901880,0x100ca7681da81752fd1a28006c8f888613f1874066db266184ebdbb00983199c8110d321e2),(4,0x281181081941,0x4db76f41492e8dd39b2075980032df40c8141b8018aeb043118003bbf8b4629b6446dd2),(4,0x912902881481,0x8c5636737a8fd7c023bf3658112743141009a0f431310fac00a13466a6d800270f836972930009cfd41aa),(4,0x182082942922,0xa13cda285f58c00455a1b19fee62606c73d0ec4000599ee4abb9da9806afdfdfadb06),(4,0x904882482282,0x2c0db1186c33103da032005579e22022858006cdd8f361cbb9fb01274c610306d8be),(4,0x84944924914,0x9800883ed0d8549bc86cf982513f33cc0187fb70c4cdf434584b13800607c8026c8c1b6db62e),(4,0x884484284184,0xa1b0360659f98059b02a1fdd0e99880513a3b65808719f9ea222f6006d66d00a0b65fc802),(4,0x407207107007,0x2600186d7988005cf3f079b6e602cff6ca77027a38074691b661feed1920db2),(4,0x217117017707,0x1b64817cadeddb418041be000531f710c002d87f1a86d91bfa6d1c500266e00275d8609b000eabe8218a),(4,0x127027717417,0xdb0c8f5f4598176ec3e66da2db741010c2efeae8437b39b36125fd800419ea50dea),(4,0x47727427227,0x180d67b31ef5b0225647a316bde408ef66ba5500177a7e2c50b236c000c9bd136c56e04bda7745a),(4,0x747447247147,0xd8c289a19d01f6e0d15cd20000b21fcb8769600a9be83661b64600492baf94da138881cccdb00030979a),(4,0x477277177077,0x36c8ae2d872fe4ddbb42f5aa8d39955746c000a13c49b24b15a000b7bf6e404d4d1e2),(1,0x777,0x8ca000cf0782)]),(2179208,[(4,0x940920910900,0x50db000ac61e23a8e000611ee1c218a6db25b20c3679034cb13cf4e560c04c1ed89184058721b2),(4,0x480280180080,0xb8d8120f9b10b03c889b6cb1abbff40020000e17e6880050bb1aa593c004e77bbd302defffa190f03a832),(4,0x921911901880,0x2185f00049de49bd7cf14db6e1f0896c00ee7454c3d7474360600b49be532c0d5339bc00be74e6),(4,0x281181081941,0xc0029c3ef0d8a05504cfcd5a6015c23ec980beafa041000457fa318af315b6c005fdf76),(4,0x912902881481,0x107193681d136110cf6e9688ab47ab61ea0db24db3360cddeea0c88c0ab205ef1b281a),(4,0x182082942922,0x6c1592fb6f1202e93a1a6d81cf397e26145de6074db6cb0469b129017c321c9b6d82),(4,0x904882482282,0x38331d7a008db64c00e56f2109449600efcd4059ec54c756e8c73042b5a8222002edf6d56e029b4bb1ee),(4,0x84944924914,0x447dbc010eefa04b9b90ed88c019b91f0db6156d77280526c6d804ca0f1610439da4070867a52),(4,0x884484284184,0x32809300c5f94188b2d900002b67884334d92e70d0cd82763f5096c5c674c5b0aa260029d6101a),(4,0x407207107007,0x308483a32304b9fda2617a5c0030be8836dc26444590c56083bca6ba83a63345ca09236001657da),(4,0x217117017707,0x6180596fa2168e4dc0044fd2511b6a9061904c87ec76f7400007e3d136cd31216dcdd8fd7e00dbdd10e),(4,0x127027717417,0x4a4d1a072ce6f98665f360d82601f605446c13903015e3a21100129fdb110079a12),(4,0x47727427227,0x1849c70000c23f8a1b76e2360cf577940261808445f769b0004e05e26d0840b26505bf360057baf85b002087da),(4,0x747447247147,0x13606237aba0189f4688a314e01c2ae8dd6c0448df7a6db44805f0bbdf39472),(4,0x477277177077,0x850050ba7a9cdc2648043ff8e7cd3366db758a140c000cf3a053601913d8840012dfec5e),(1,0x777,0x86d14d82)]),(2506888,[(4,0x940920910900,0x36db32366c306adb03e147ed1d4186446f191d049a343a256d9a),(4,0x480280180080,0x2090e001cbbe5db61b619800103e8288656c32204d9f60dcb9869978005c6d42860d3572b5b2dd1aa6629fedea4d0e60dca),(4,0x921911901880,0x180af1edba918d100b02f69c8d3fcdf1b005fcec7a3a3f3000332f46c02f9d19360101f50736db46),(4,0x281181081941,0x19679b7ad0610363315fee9091b6d9b6f110d43d6d30326c01277b35b283a),(4,0x912902881481,0x36d8027efedcc6073800ae5a1b841ce00c31b04a41821b433474460b0f717dbd49015e103c66d01a),(4,0x182082942922,0x1025e4e00451ad0d2181f6a1df49b6d48189e39aa9b6c1fb6000103fba09030080f501303a5ba1a),(4,0x904882482282,0x36da8ccbf432608099b200c2abe503a60573600184b9d44d198200014e3e2b00949c802),(4,0x84944924914,0x1206b7b0dbb8dec026096f5e885882b402990c936007267b710d7d3ec007be7502730c2c107e826db66),(4,0x884484284184,0x871a0003827a987b3e0001313fda43a8530021fbb0eb822025d2f364084c0738ea77b1e9801984fe4a0477fd816),(4,0x407207107007,0xa00160bf3101e138025a3adf4d800833e26d84ab07c832686a181d2001804639ee136c56c191f800776f9a),(4,0x217117017707,0xc14a7bf1896e86d126d8d94db13dab36003329fc140d00a6d80469e000407e2444fe47c1b0ec3a),(4,0x127027717417,0x4036a6ffbc36028d5df0f88606972f415b6dea6e66c079ad42dc6cdae8373d5b5000028d7ed6453f9b2),(4,0x47727427227,0x2500862afd0a3807e0004acf14db76c5dba36ef989da001e32f66d920950653e0052dfc061ca),(4,0x747447247147,0x4d80009fbc0d95897d2528ae6db6ab002b8bd9bc706c3089b6a4d9a),(4,0x477277177077,0x6c087efb6589377314f1daead3cdb7a9180017c3d1627ea8f7c859990048d187bb46202294e7a0a),(1,0x777,0x306470da7a19b00917f472)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g14ok : ∀ e ∈ c10g14, c10valid e = true := c10good c10g14
abbrev c10g15 : List ExplicitEntry := [(2277512,[(4,0x400200100000,0x1869b3a362f6c0307742610d1740c918d9804d1c87adb2a44e745b100cd63b027906e461022),(4,0x210110010500,0xd8970e6000572d311854402fdf00acf97c43c5f8035af0001d5686cc350d1d2d95462de82ca0471de80b6446),(4,0x120020510410,0x343b37a660ed30107cba4b92407a1e9875cc0103ec37531a396ec71460c01d174726d8064dc8db000fd7d2),(4,0x40520420220,0x3600e157b0236dfa6dcb008461fbf4c13a6e000917506305860e001fdf681530032eec0924880798a),(4,0x540440240140,0x64023615088ce9cc25c74341001f3e001c4e8e19b600603d0cdb78a600fc56f728601103bf82),(4,0x450250150050,0x8c056abdb05987e88d01766e9d06a360059507ca3000d074d280567bc000defd910d80313aff18eb4f9026),(4,0x201101001550,0x69ba5127d008392fe6cd8020e7c5307e7d9408860d9618019b1ed51836461801992f06),(4,0x111011501401,0x1b600c3c8fe3d00e13083191b122deb6a0060a7fb8001e63a29301f5db90620015e3e523236d5cf08060d9a4a),(4,0x21511411211,0x200e8b903230065b0bd5a201c3000ca74c5366cd801e63f75b6e13600a4f4454301e9fdb2),(4,0x521421221121,0x1b6dd430152ac00085b4348f9b08ec02a235055c838ec8c000e9790127a9b692db0f90108281a),(4,0x441241141041,0x1b000ba07e8fb600fc68cc44dbdee843004681ecd0c4dc0117743a0e477800ba0bc54d802d54f32364c010b69052),(4,0x251151051541,0x31241ce4a0323a96a008469807eb20000351f4354e46501221b0006233f5e801a7b000779d843211d183f5cdca),(4,0x102002551451,0x3201c3cde686269bec1ea0925700353ec61274e180091800be9f42fff283d10c14bfe7e8a6dbf6),(4,0x12502402202,0x42385600e5c750350db6091b644dfa6c00c61e28224e864c4fce005d5cd8986001177a2),(4,0x512412212112,0xc00b9f4130155fec1089fd803ba5eccc1c25c003c1750f66d44077e80145f4368b6c9b01f37b00011a7c2),(4,0x422222122022,0x6544cf330cf321e3583626c1fcce8cd040d8b466309d3598796c7edc10366962d1c812),(4,0x242142042522,0x9b28b92fada86cde337e96cd844f7c0011079043011026c2a6dbb6800d92d29087ccd81baad6506a),(4,0x152052542442,0x54a640004cd3c8c07ffb90d62836ec46004fc4f75845de00122f8261ad9d074048c010651e46034070005baec12),(4,0x4552452252,0x2000334bf710dd3a6db002878f92306dc33641445506a126d8a6da11168002c96f82),(4,0x504404204104,0x1b6db2293d1b64081800bc5bfcdb6c598f8273230115658009814bf801a5afea033adf900a),(4,0x414214114014,0x98009f7ec3002ae39fa8401112e0009fcd2021b6e936e88e04a436b4b66d9136000146f92),(4,0x224124024514,0x3626527a368b0e805ce7f41424af9a035b60877b9d29014126fda334c1915a312300608f78e),(4,0x144044524424,0x50d01113b344365811cd95b1233e842007a5741a50019ef609ed992dc741445ef602dde34436640a56c12),(4,0x54544444244,0x68d60231c001fed8d0defc099deec3936dc861839d0794049b6002d9f40800709a436d80cfba5ecb1a3ff3a6),(4,0x554454254154,0x365b8e00e805b022e5ed95c0049f60010273136daaa1b6dd64baec004bbd8149a9400e79f0001acff8e),(4,0x405205105005,0x33fdfe001e773bb6d411b048e506a6e01a66bc6606546e6db3cdb7e8d79edea0800acfd021ea740025eff56),(4,0x215115015505,0x286d82906d5e794bd1c001d572102374dbc0b9b840000299fcac8f0d4396),(4,0x125025515415,0x44ecc02057bb4db22003ff6a00980c11ce124970003637ea6da2208c3a4a6dda),(4,0x45525425225,0x1b6c00511f0ec08897b15b6d1a008bbd8326babf03a558af8b0336c06c0fda93001937fc5e),(4,0x545445245145,0x60a68628026015e3a019bc3230fd25a00188e00081f9094280db3418a2b8e60fdc1067b851fbcdda),(4,0x455255155055,0x410d13c01e8011826c0162d7b1011eb3000aa1b8de63437d1c60378bb0547f4e1032244f34be80a),(1,0x555,0x1005f63a124e1a36d92)]),(2392712,[(4,0x907982981980,0x1881de8f16c012575809ac000253fd2dacc3e7902b7408d2115ae7cece9b9cd9cd8051ba7a0801c4fd92),(4,0x87977927917,0x36000469fac327600655a1a620e38015b3a8d804b72de6e1f7700eefa340a57e403926cf414d90251fcaf4d30c09b57b96),(4,0x887787287187,0x1b60285bec9234650d5174ff9c34d8808d32a1a0b236d8a208c23b004194cc20d6)]),(2163336,[(4,0x907982981980,0x9b60001dcfb3445246ee00620df608c35cfa8801981cef4d82579ba2184707002c47d05a65a5278001f4fb061f6017778000655a52),(4,0x87977927917,0x230107db50110dbc4c1d39e001253a84a8003b0c5fe9b64901d7d983a4885004a06b02ad80087efaa),(4,0x887787287187,0xdb6dbc5090b54341743fd1a9b1650c01391b084c0bd99692d9504f72db001b67fa)]),(2261640,[(4,0x950920910900,0x20014afe8c101a5082d1b6e61909ba498000ff74038d4747aa41b44c0687d1e98181721b2),(4,0x580280180080,0x36c03f26fd04100038d7e2986c1b65ecdf8002a57a159005b24ff2db6812222b34366c2c8ff3430c1747802fdddce),(4,0x921911901880,0x1180b65a11bc46f2f50f4815c05e780048b840ab6c782a6001930682cc05b3ecd4481c8900e87e884c0a5028c7c0185cd8d6),(4,0x281181081951,0xa0cadd3ed400b61689be8688db6f16d9224e87a8524c140114033e9366d07c9c809b024a5c79a),(4,0x912902881581,0x90b9800f1bddb3055e7d830a023717d04a60366fd82db42b09e804d4345b3bb94e816),(4,0x182082952922,0x8c16051a7c85a50602976f4320419840db1630db620bb746e99891ef0012bfa1cc00058f7da),(4,0x905882582282,0xdb686db34db14198bb0860010eb9fa3cd8dcc07e52c7ba70674003326f72886d99809ecc98026),(4,0x85955925915,0x360b1a761950c0284dbe0cc131e78000e3fd96033e7686c8007eb80004a9ea4f5e6000379f8b91b60212cdf4712774000710fd6),(4,0x885585285185,0xdb94c001f87da60e0e3ee8c1403e6c550c1671ee68086c33bd22f906b380e421cc0cdb0013031fc701fe),(4,0x507207107007,0x1b6303467d35607baf8000eafa0510c0083389618c8c8a74a661f0d801e2ed022b7f99b0394721285d0b0830c19968daa),(4,0x217117017707,0x1b6013e176002483073277d21141c8d81a364a608ab46e50d93f860c106c17800e17fda),(4,0x127027717517,0x6c06b6cd0d436c40cd2e501a6d80011a78249aaa28f50462385b0c984c207888600b3a0f336c03e57d78a),(4,0x57727527227,0x3669a4af8d9b6f9968d7002c9d4216ccd1eae80a61607ce8950c061f7dda10c950b4c2057591c27e7ce),(4,0x757557257157,0x13d187fcd933029649d414d40a460c2c7e36f5a506cce947d8408cc1ed68dd060c6b4d2bb14e),(4,0x577277177077,0x98604f1a84986a07a82cdd009202d4b3b0116ce8c00930f7c30c0021acc7fadb66843d5b6d8a),(1,0x777,0xc36810c00611a22)]),(2364040,[(4,0x907982981980,0x207c86c05176ffc887190d9210d998427e074ae0f609b43ecaf4740180ba3c0011d6f44405d19840221b08007347da1a),(4,0x87977927917,0x46db7e6c003277826043fa11cc5e2d80016bda126c065dca00320d2bd6000943ced30067fbb015b692d97fd022),(4,0x887787287187,0x10c001f63793a1802dcf1f4e65029d0cd6c009f479a4623371fc82b1187005d5cc50a07434191c720a805a0f426)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g15ok : ∀ e ∈ c10g15, c10valid e = true := c10good c10g15
abbrev c10g16 : List ExplicitEntry := [(2134664,[(4,0x907982981980,0x41565e001861f925827a39646e0d85884df6e1278e00f7768199b6d0da093b45a3a),(4,0x87977927917,0x6c05db6ca04665a3768d136da8281d18a30fc86d482e28c00a8fe874c09fbc000b1efa36c008e57ea),(4,0x887787287187,0x6db0037f7ffa404f85a344f24e6dda6de2460feff80004fdf0b6032fb8bc5188abeeb684b23a)]),(2105992,[(4,0x907982981980,0x6c0192b5804d801bc7b7535c1068ac7a31684a3ea0c608bfd109a016e8f4d6c02f37d82),(4,0x87977927917,0x4c40c127b3320e36fe62e6d8074702f431611dcc936dbc254e61896cc1808da2),(4,0x887787287187,0x405abec021cd3e660fdf610326c007bc97913b4db73035df000143fe96d84ed656e1410d92)]),(2433672,[(4,0x907982981980,0x1ddb8073ecc15a300ba3b0066187fb0001067a27cd580361e82a201b47d37d08a340d141cddf9aa),(4,0x87977927917,0x8c408796021b6c59b032553bf068222067d82230c001727c4923cf510142f80043fe8f6da2),(4,0x887787287187,0x26051c8b7f09bb200745a4166db6cd9830f0c0020872b46c59b6dbb0dd5c001306fda)]),(2376328,[(4,0x940920910900,0x1b301d6c000c24d8f141da6006f4650020f98f8009041f7664d41802b31cde2200087f9087f4db01b30360ddb30c67800212fa056),(4,0x480280180080,0x1b00c5fd8060001907ba6db6001f77d4db14731e7b1acc3ae1e000da3ee9bf301fe5583d000131f8adb68d44ad7442),(4,0x921911901880,0x180a8185012830ab306d136f13d54e40ca1b4930a34966c02b06fba260001257cd11b6c4db60bdebe82e),(4,0x281181081941,0x10c127d4b68148032a34149034800c183151fb6a9803fbd2cdc06af40f61888c08260a600191f472),(4,0x912902881481,0x6c4053da2600551ec534d4db0044ebbf28c1b004ff800204ec1462ba820514298d0111b174200011a79a),(4,0x182082942922,0x1b0002f7df230603611ec5286c0a9fed04d81a23a3466c86203986360d80296a7eb2f1b011fe400008d0f47ba1b2e241b9a1a),(4,0x904882482282,0x59f5805307a1100e2f8007e1d0a9374f7854d070000d3b474c25fb999b60933dfa1a6d458800d377dde),(4,0x84944924914,0x5aef600c35ff298069342fc6236631a0e6e8430033985eab68e8cd0c0006db7e662246f40a),(4,0x884484284184,0x800f60d10c6a98e862c8df9b00143fd58441704479062601118c0002d9d352092b9f800231ef7736c00041a792),(4,0x407207107007,0x860012227d1400d4fec54c000a4ffd613afb04db7310c03800b85f90558427edb336c47191c832),(4,0x217117017707,0x101f36433302aa660e996aea0e56db74a014f6e7f12f3e8000d07fc536c000b93fcc1623d9a),(4,0x127027717417,0x124f3684aacc1b4498027a43f136c9241b07d048f440510a26004a3cc93600687ff62045cb426),(4,0x47727427227,0x120c88c04a7e884db6a60617800abbd0a48c004d5ed8db6000a6bbfd36db606db26),(4,0x747447247147,0x4d8000b1fc5401613ed829b042fa3f4419f637003b4fd093602057ba58103f3f42002307b8d0eb28c00593ea06e),(4,0x477277177077,0x3c5e6165efc000617d00366f005b4ea02980f31a09b60ba95bea0a88896057400801e95ec511b6e04300005e7f2e),(1,0x777,0x20fccc007eb46adb1da5fa12)]),(2146952,[(4,0x940920910900,0x18e9cf600149b789b64e21404c045d1f648933d39c3a8728024bd3f54db603074fd186d801623dda),(4,0x480280180080,0x462228f50026c8bf49a68cc80080fb056db64925fc0004a4ee71756e0015f90f807b5a86a60f2af0003fbcd046000217f9a),(4,0x921911901880,0x18000b15f2236d1140db722314802016b00b368dc1d3769c9b6c19309a80180c5b7d82),(4,0x281181081941,0x436c002727ff6c80f6e8262001d5df4600ec3d8fc03fcc61a300207d4096d80011d3d9350c1db65d36de34a6),(4,0x912902881481,0x1b67385a83729b03c79b62d34e58517bf6dda80113ff6050465034f0b615a11c3e008aab61498000384f16),(4,0x182082942922,0x14000032d7b2401523ba82b3600084be4436dd303e39fbd2a09e352dd16ccc3e36024f00f16),(4,0x904882482282,0x36027f17fd520c8373300038762814cd810bc680605c3e8dd4dc0acde0002a83edec353e8dfb5cfd821599c802),(4,0x84944924914,0x100ec3de1b2fa7f80123dff6cc00517ec4db6891b280a6c92d60d82cc192a2a31984be),(4,0x884484284184,0x36c3cef4721afb683d9bc86fd2024d7805f3ffe1ce400fad93d4192f9c8607407d75fec0a21b6c439bd1f2),(4,0x407207107007,0x167cf37340bf513b064d800923fc8545580633340660240cc00073ad8c3d18ddb00077eb4949800451ff18351e6dda),(4,0x217117017707,0xc2e4c70008993b9a685af3479b00195be023b1a354d8004debc59b45012470023bea0c308d442c0069f6c6a),(4,0x127027717417,0x13048c0044e7ab2c1b02c18a20081f5fc82000482f64c02c4b4f300e8fdf36),(4,0x47727427227,0x47fcd4d9783ac002123b044164e43726d853282f4139b7027f7347cdb087af9e9822dbcd82),(4,0x747447247147,0x4242c154780228bd924db8c370a16ff60037568228de0040fed930273b28102000154792),(4,0x477277177077,0x2300424afb1b6d9a8478ec010cbd116d80135dfef0d0fe00c68e6680a27da86a12d7b045b69f74cc00002167d3e),(1,0x777,0x1b6e8800419fae)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g16ok : ∀ e ∈ c10g16, c10valid e = true := c10good c10g16
abbrev c10g17 : List ExplicitEntry := [(2245256,[(4,0x940920910900,0x25055981d1c900350d8649b0002567b90089b37fd31e97ba1161b54c300040fe861a48cc1ca),(4,0x480280180080,0x1007b4ebc080153a7b94c20cf6db9306199ae8098547e00996e86295e04bdac04841818926dd4018821a4a),(4,0x921911901880,0x9869aa3000207b609698a43fa001fbcf64406fde0005fdff420001d87a1b0067b690a7206a9c09d04180070a774026),(4,0x281181081941,0x1598c86001475f2f0985edc2650000042dfc409366105265004aa4f003bbfb16936ab02327a306),(4,0x912902881481,0x3115c6c5b061f5b46d8324f3a00013d7f4c191ec314081bd18000c61e09a3af4002f3dbe59823099a832),(4,0x182082942922,0xc07ba1b042ccd00081ff76c4601273faa0211b61c5adbb04e4a1fc00db390424ee800ed7bfa66b7f0076de408300687c00b7bd812),(4,0x904882482282,0x2c1b35b6cd936d81b74c5cb7a18042f97991b84c04a4c87810c000737e0e),(4,0x84944924914,0x1825af436206a75801571d2536ec38744683d86464e801ae7b2101fb001d71e292001187000a2321b8757c00958bde2),(4,0x884484284184,0xd80069ef228307229c000b7cd2926c0435e5b0c6db94d8a0311803fbe18049b6c0192b000491f6e4c3aced1bcd01fe),(4,0x407207107007,0x362ec6fd0aa1812f83a4ad804679fbb6434db020e9e0001d468a6110200f00027fc90018c50323fcc20b280116f80022b743a),(4,0x217117017707,0x509a108c0e87e00098f4149b606187fec12461b0ba855d04d80045efa66126b4036d800579f96),(4,0x127027717417,0x14681ec70008bb7d052306d136095747db28600ab12f24d80266fb036d8a25437c86a5c6d18062c76a08b6d04d778000204f06),(4,0x47727427227,0x408ad801846608e84220dbce936010b3df1b01df22e0791b000655eee6155cd824015cfd939180b131a4a),(4,0x747447247147,0xdb64610a8fed8a30e94d9a601b9bdbb4c39e0c004bc35084460002567f141a8f6c32),(4,0x477277177077,0xc20cf43a1b6c88cccdde86301b6ab0000c57adc823fb0e930bfe2f5044d80055c9fcfa362e),(1,0x777,0x8cf00786c41b6dca)]),(2360456,[(4,0x907982981980,0xd84003933be048ddba018c37b7155f007290f66a6c0080fa3c7f746c9b6ed90db26),(4,0x87977927917,0x36c00059d7a3b7204e864c000735d0d4cc122eddd14a146a128df7468034eb3600c2a7f3079b6d91b60002abfc9e),(4,0x887787287187,0xfc5f6193b6d8a6004d6f6e3b6c802686b48010893db6e6282936c00d7dbec0eaf9c2)]),(2131080,[(4,0x907982981980,0x11ba7249c878d20c0058d0fa2d8044df709b0295df8c36168d9cd83930f5007156b470e),(4,0x87977927917,0xc6ae300287f45900120fc00018bf822c0f4000281f136dbb7918201660014279ad98d6d80623ba12),(4,0x887787287187,0x165bc03c5f0001caf4436c127a9800092ba13156bd0dd30000bca7b3c427c001befb62db01b30e41545726e682800841a12)]),(2102408,[(4,0x907982981980,0x724390004937e862f41ac00d36d94006b269a9b6499587465b649b46426d97b02600920c00027fe8c6),(4,0x87977927917,0x102f3fdb4248e04ffa84b30124e3da9b0129aa3c5b43173c5b852a0b3074cd8009d92f44555d4192),(4,0x887787287187,0x6c05cde862364cc8d99900012b9f949b781d63900000cf3c53017736056c2417c5a842)]),(2430088,[(4,0x907982981980,0x1b064c4e60a86e5366829a181ce8e136003162be5c6b52f7aa608d4e00164f4283e57b6ede),(4,0x87977927917,0x46db0004e1e2918fe0f1dcf20666c0d11f720c232618bec334832c1c6ca00536db825c660006b1fdfa),(4,0x887787287187,0x1b01c81b18340dba63458c00545d28559b00591ca0d54301be16000176e86c860065f3d51808215e97d8233668ece47442)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g17ok : ∀ e ∈ c10g17, c10valid e = true := c10good c10g17
abbrev c10g18 : List ExplicitEntry := [(2528392,[(4,0x950920910900,0x236d5db0019c1f1446d16d817015d3911b3740f64600271f21ccc4e7c720263a73c005e37b2),(4,0x580280180080,0xdb6ab0089574829720836fe10370f0bc862fcc106640000eafdca35602303484db6eb281bdf4fa62),(4,0x921911901880,0x10601260009f4680b6db6c9b6d0da8966db536004acf824800e47cbda1000d40fdba),(4,0x281181081951,0x13601c43c000413f4283007c651e0f360172bc2021830621ae889b04b91e0001d16846f3a5ff00310ed1d086d893211a9a336),(4,0x912902881581,0x468537e020d5fb1446e0401f0f3042297300013afd9c8082aa7d02a6d1462c005d274b4830008daff2),(4,0x182082952922,0xbcf981db6c9f36d81b0060f3908498016f7db90364b61b3403be60025de9a8c18406f7a22),(4,0x905882582282,0x2057d5c20e1020cb73144666c77d5345443675a3976104003277b26db00004bdf246004307ba),(4,0x85955925915,0xdb11faa1d34c80000b33e53604423a489ebd80002717d543c85a61807a87b54d1334b37a30c016758408e),(4,0x885585285185,0x1b884e48aec04d8a40f874231e4dcdb3300fc7b77305396c000a8bd1cb60b2970005a8e860b0d3f80234e418d8138475026),(4,0x507207107007,0x1808d7fbda2600b0fbd14a0955ed99b188965d10ca000d45fc2c00d9b900791959e86000ebae86482a),(4,0x217117017707,0x130b65d0e16f63f9404362136c28179b9367c386c000595daf36d800072bf412bfc83244613fe76c02c4e6fdba),(4,0x127027717517,0xa0010da7ee1b186849352600056dfe13468ba56ea0ca3663d30df940004cdfa6),(4,0x57727527227,0xdbcb125e000abbb08319607b0c646009a2e873001773d9250cca6dc00a85ad1160d09b50f4db14daa),(4,0x757557257157,0x6c1a7b0801f48fe3ce9acf02a16fa819b6d99b720c2b8049e866d8b8ff6d07a740a921ec3d34e012),(4,0x577277177077,0x324f0076cf42848ed1b54db14c6001890d8410e46d8001d6fdead8030cfdaa61096c303600cd33fa2),(1,0x777,0x13600025bfe0d801207ba6)]),(2401416,[(4,0x907982981980,0xdb702618df780038a7b00a6c84b8e852f63c3590d9982232e78017c1395e6d800d2efb2c0439ec02),(4,0x87977927917,0x11c303edd000194bfaa5d3b00617e0000445f0cc0e705caaad7803bbc694c4d5e437a0bab800373bfd360201d8000de3a1524806bf6c4a),(4,0x887787287187,0xa005f070016bdd06155f0015c7f926d807205d0560b1e5ec1308fdb000915d0d341485abd000254f46d58a5c00653fd85a)]),(2172040,[(4,0x907982981980,0x601fc4fd931eb72000aae9ea94000517e8db606885ced7c6180a37d71a24d7cc6e100c68ec9bb2801787c002876f51fe),(4,0x87977927917,0x30114b9ba80963db14d80f846b031b7e919356ec0026f743323be004a1d2d11b636d8a),(4,0x887787287187,0x280b67d801233bda1327d04849f5d15a6c07c75eb05ac13e1f334906cd3068a061bc2054d0d364c012b99d0446c0906dc81a)]),(2270344,[(4,0x950920910900,0x1c2e527721670f25b26d111cb39b61c70d1b35362f0fc3a39a8366c7cf91ea1e10d45a),(4,0x580280180080,0x360314de85361881c005d1d14db01b41b41a315c860011ffba61806e5f68c6c018fdef108002f9f606c92cce000a67a62),(4,0x921911901880,0x1fde8da88f7f001b17aa4306e6a0e4059b262a5301253a62db6f136d838d1dbd0dd09460eb072),(4,0x281181081951,0x2000df0bd0db1460c0181dd4d30942067b1c9b4fd5368c981800213f64da7090fa30d171e65a812),(4,0x912902881581,0x57a1c836c96d859d6100a202651e00220f75390017d580009efb18880443b4060821da985d00886c00b54cf93b08c8e61a0a),(4,0x182082952922,0x102d573df82e5c86dbb286c8c2b1cc00b21f2129b6e59fd2e8ab6c070e30f33605f87c0011167b2),(4,0x905882582282,0x14d2e00da0e868db2000031ef1521427ae60ec156db648c0070798c1bfb640845e2d09ac1802abf6c96db38d2ee000203ec72),(4,0x85955925915,0x26db1a06dd36c4a5ff8000c89e691e55c25a3936c0058df44461e0c1dc046c007e6d7bbe),(4,0x885585285185,0x6c8ad8ec1db205a693dc2980aa27b6221b6c120227a099001066504b21eda0e405362d2b721a2430147bc0003f4fc2),(4,0x507207107007,0x100063df86d9a600dc9b023060d64fa21225c83004aaed0c6b4300533ec116db7050c03264f7ca),(4,0x217117017707,0x4c00c273e458fb0c00118fca1357432302007605e6c0792761cd8ae8f90b660cd3d80013c7a00db1650d74d6),(4,0x127027717517,0x6c008640f13009e23b40c88697523840d0802b8b601999787a18b3443d2f700217cbb0cc4001b01792),(4,0x57727527227,0xb8eb002a2f204671e14008801db60022ee60229f806d072149b05d2f62cdb09745ed87660076dc26d4f6e5c87ae),(4,0x757557257157,0x1b00289fe06db6c10c18025007dad8028eb480936d998dcff800b23ec11198222d192),(4,0x577277177077,0x36c0001277f36c02c42ff9227cc00e97c820db62c778720001afff92c16ed7ec930aa1c008d39f36dc2),(1,0x777,0x2826372e75cc843000ba978a)]),(2114696,[(4,0x940920910900,0x1841739b322ee0040ae10122537b00151fec3fdd080899086a0cc080005c36f83b7827787eb02a4dbf3b06423dd862),(4,0x480280180080,0x740bfd2730f7d8118edc80b36f2d074d1f9b06b39f4849030192bc0026c9efcdb0051839de6d8c2aafa08a0d82),(4,0x921911901880,0x135b9b78d26fd41d302806c54000fc8fc92300978703236049f63bd59b094e167b25b6c1e),(4,0x281181081941,0x1b02544d3dd2afa378e7366fd46e96a67240760ca6fd46d9aa1903250279daa00a),(4,0x912902881481,0x4c00ae378235a688980491f6ddb6c9cc058f6a8086c7ea08e669b744db2),(4,0x182082942922,0x80f293a61b6064189a1ac5427db74edc083b0e080a9b60b151f0000c23c5d820348a12b4080d6f4e6),(4,0x904882482282,0xc0a01f3127993001b7e909b7acc0000d34fa4db00bd9c2085402a73a374c1244b8000c3f180542b4f8fbd6),(4,0x84944924914,0x86000aa1fe1ab68ed85ade80825e390458e3560070bd0598ac098012f8f32583dd9eb79b600957c000351d108a1aa),(4,0x884484284184,0x3006d11e550d8053db0001ffb619cdb00b938416db609b015cb50058964e00b27d19086c0e85bfe361b06),(4,0x407207107007,0x20162f661e90d861d51dd2942181b6cd92004a51ea0e6c000429f5421800596fd6c34837b26),(4,0x217117017707,0x26002177d85036435a831fb074e80e1e4c205360402d19260aa4dedcc034f6c0311bd5838edc00101f5047e),(4,0x127027717417,0x143003c0afb13417d97e000403e8c9005d6dbc89a2a007043280cc1a60e001b1799a6db809656e92a1b76),(4,0x47727427227,0x11b46db66872cf00858b90130a31300181f440c00f53a33687243d1e13f720daa),(4,0x747447247147,0x6c00852f87e263e8fd3688fd9c00058ad256db04d02d7abd0a68c10121d99205908ed3d00001f6fca),(4,0x477277177077,0x46c006fb800063dea460cb3ba3210db00fd6a0e1e10b700b6ad9e64c7bfab99269ba18a0f0005527f0e),(1,0x777,0x36dabd401733a1c2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g18ok : ∀ e ∈ c10g18, c10valid e = true := c10good c10g18
abbrev c10g19 : List ExplicitEntry := [(2442376,[(4,0x940920910900,0x4360102a7a24402d4cabf09b2692071b60482c00449cdd8c362db6d8b304d07a348d8001bef9a),(4,0x480280180080,0x22400223a1bf6db462800247de210d93e4d89a0b3ba08c145ed84640095dbdcc0a38d1ea),(4,0x921911901880,0x6fa38014bea14c41445031d8534436bd049c85b08001773f56db000618fd7da87c6d8031c6782),(4,0x281181081941,0x465004d931328296db616238d0517e86010c2d2074d846f2e7de880ff28c7c30152dfd1885acf74b4db6c2cedabd81365e94e0017278de),(4,0x912902881481,0x3001cfb9bbe51cb6001343fe6c01756c12343f397b62b6d0fd18c20040cbdd987ae7d19a),(4,0x182082942922,0x9b2736d998150fdd02a212665e0463d8002e07a0aa8697b45c204417fac0064dd0c886039ea3741b2836e5e),(4,0x904882482282,0x1a8f002cdb4436db6d912a73d36da3e2ccd1912795b0c25e8810009ccff0620a00286c00177c7ba),(4,0x84944924914,0x6cc06839e000949a3243a866006ef3a80a6d80c0f7f5b88004717bb4c18d18013eb841e483000b9afc110c0154773310439a6a),(4,0x884484284184,0x36dbd3677cbec000491d159001fb68c60370fef0501a1f6208db007759ef5236a04bb429de1e9b0100b440c6),(4,0x407207107007,0x36c0151c2f25b60005b4f8b086d811b7091415c0efe80209037cdea6dbc30450f001353982),(4,0x217117017707,0x61805ab4d0c6000bd8bea9406713800b23a81940224f0023fc86ea6db66db628436e0db005a3bdf2),(4,0x127027717417,0x36005eb7ee10c31d086e8089b6db1b6da3b206036215a81118292e688843510c0147adf36),(4,0x47727427227,0x1b6c0c05343a3593002b77be0db6c91a636d9cc399350736d82),(4,0x747447247147,0x183a0449a0a72025861ba1c081b769237c00b62747b809ddc87ce2c9e6d801ea53c0d840708c6003a7f426),(4,0x477277177077,0x322919c3af4ed191d16436c53608cef37dd30011d6e419c424dbd7f6da2),(1,0x777,0x12012705e8a49d9cd92)]),(2098824,[(4,0x930920910900,0x6d8edffc5c872f59c0170fd09882590499fe0011a5a7a642c95b23040c24c8b5a1d2524dad0000245f75a6ae),(4,0x380280180080,0x4c1e7f7b046095ae7e9c1b76e4064c007d9d118b00011221eeb23f9802fa6c12980027dbc1b40054f83db56),(4,0x921911901880,0x1b6d5d4bbf20003f4f8b30d616d684b6c4922268284393098f30629b6d180c83c00b9f3d9a),(4,0x281181081931,0x70000917dc18611e0034f7ba4a91b804343a2068c5802d874b45fbc0554ad43d436042bd7b08c9051246c2edc76b05a),(4,0x912902881381,0x4c1b0d8ac3b0f00494e8c5fcd80092fedd9083466a6db28dba6c074b7e8190c7a),(4,0x182082932922,0x26f44601e17ed98a5bf614d0db6f543066a1b646bff41b62a477db76),(4,0x903882382282,0x1301e731b14518f01163a32450662314d8237d1800c05f283d42649b0120f4b312022),(4,0x83933923913,0x9b7ab60c7fda7a50bcdd09407616a7200e64743010e2fdfb22f740001231e26db16),(4,0x883383283183,0xa1b003407c825ec0409d84a6c00d22ffa040f73574837a6019d7a313606facda851422),(4,0x307207107007,0x100012c7b73603055d129b6c0004d1793d036017c97fe4c62cf3c00012c7b160d826d03c68990e8d8019027f2),(4,0x217117017707,0xc02d46000b93415b6c1065bd0e6c0027afb2602ad6826c50bcba1e2db66cd800362f36),(4,0x127027717317,0xd924907b0c0c4246c226db6583609b00b787f91f8c86f9360c033a0f4ec1a02),(4,0x37727327227,0x5aba36c4d80585dcaf980c118007e1cc4c3618e6423e40540bf7db66b6d90b2b4a253604cda02),(4,0x737337237137,0xc40aec0a46c30728eada0a621c60434d88580364bb09646005309fd821cb386ce7b282899022),(4,0x377277177077,0x36c001b57f94c005a0fe93600abedc2489f400a17c20d4450d41c6986df26525e87eb8e9a0da1a),(1,0x777,0xe17ca6c0d7add6e)]),(2426504,[(4,0x930920910900,0x9b6260891d97e9236c0460dadee7ac4023ea346481c43390b66c0d3cb90f50dba),(4,0x380280180080,0x10db7460640c148140000785f9860d5280526de86b68988ef20e13644b4ffa4ac03d2517b2),(4,0x921911901880,0x368907f0015d17624d800336bdda6db45b00cc0cfa4d820310bf9b2732f5f43a1f8f600078afaa),(4,0x281181081931,0x1b24142836acc491f801549b084c01efafb336c1b79d4698b7189d9682a600d3bdbb100e067000e11e1042),(4,0x912902881381,0x99bd192410d00084fd8b36004c67ca447ef1800224d3d90c1e008adb06f64243f40de26db00c5ff4936001201f9a),(4,0x182082932922,0x2017b447b15b62c40255d7b348d9aa857e3f61b2305270c001763c81348367339742386a94e000aef9066),(4,0x903882382282,0x3f41801b7e8d1b6a3936cc46173f679004d81d1efb44081936d8130017bef86),(4,0x83933923913,0xc0472b0005b0f4b21b55376f6db6088fdcc0001b1cf92ca0000565eee6f65a4d6f502761008e76e),(4,0x883383283183,0x136d523d4c503f63a4300351c0005a7d8234836274019230610630bcf5030d82f6dba),(4,0x307207107007,0x36da9b42910f2069b0d26f64edb7488ff422368e4235040c018db4b6),(4,0x217117017707,0x90047273de8bca71bc8afe6005aa27d1b6ccdb932c1a8212d0846ce),(4,0x127027717317,0x3472cc92d400c0a99e000abbf9180030bec10c1491c00253745a140c0af98ba87ddc048bd00e43830099f462238700f77b017e),(4,0x37727327227,0x23646db6e1208726c09b27208e2000449ec6dba2000fa1ecdb6d8a),(4,0x737337237137,0x36c2ce498000f59b12db66dec5cd1e60bb78015039c90049eb4b4db4d109f7a0b699b3008ef800266e96c5e1300234390d6),(4,0x377277177077,0x26daa8d800cb93f467af1fbc00204bbc21851e207adc9b44204802981d870013f68edb605453a82a),(1,0x777,0xc28f780080fa3446000769782)]),(2197128,[(4,0x930920910900,0xc24d7314a19cc0000407fba6001c4f8b436d5370d79852d0df081803c93dca6c0342d29437811cb06d022),(4,0x380280180080,0x4603a1e2e843781a670d4119825b1b0ebae6436e9e4601b1b000540d3c430046a0f36db0001637c5a41b06),(4,0x921911901880,0xd825df800317f75ac0522ed0b01264c2741980679eed31658fa0000509f153373c7000a53414da2e77fb00516736dde),(4,0x281181081931,0x9b1236d8ad8325980083be94db60002567f880ff4d8021ff0000b7fe046e93875f21d414db00f9ddc2086),(4,0x912902881381,0x240cc8648c2f40026dbdd316083db7c47ed803a2d159b700c9f775b6d9a6db610d1a8c65747a),(4,0x182082932922,0x1305a03f4d36db2440271f20cd200491e00131f50f43f7750600293ff96d80280de888c002b8be1d1b00065279a),(4,0x903882382282,0xb06db3c0010da3286c1507a3d5841e408b55e806612b0e8423649b46f65e7eb00e8feffe),(4,0x83933923913,0x1b006efdf03600f40dfa9906c6617c0918101449ef5c42dcc0005dbea60783f6d92350dcff9a1b302d1a4a6c02),(4,0x883383283183,0x1b005b53c81936d5101fe6cf6f0e418bbfa33504736c0007e3e162630c86e93438b8453c812),(4,0x307207107007,0x36c017730f1260003ca6a12c729b46811a68494362926d7b344744da2),(4,0x217117017707,0x6d9994d49c8219640fd00a80bb7db3641b6dda9b48b2134f4499095f2b494a0050b7b0e50033c1800113f432),(4,0x127027717317,0x1b66010e1e82ccb5c024da6f6a9b00227f646d9cc161e8448d527ee418910f30003a4bec9863bfd24d92),(4,0x37727327227,0xe60dd96ec4ab50b003a2d864c98382b3664366982b06c0b219ef201d091100d4a9e950003663d5e),(4,0x737337237137,0xdac00db788866606f1940a9b005b2c20b365044d8009a3edce0f2c6c000709d832),(4,0x377277177077,0x2400023dfd046050c0f4c4d80d5c69826c65e2add11286daa6d8bfa9ec1536009a7f202b6002107a2),(1,0x777,0x1b0cbf8e65c842d06dda)]),(2524808,[(4,0x300200100000,0x80387b0003abda025b14e22e41d40bfe7b746d90179a63d8243fff91e804053db7093016fffc811a0003edf46),(4,0x210110010500,0x1b4f9606a81549ccd0a5790daadb0000427f29e1a0f38003983a09b1400cdc4ff02d0cc36aba00001597ba),(4,0x120020510310,0x6075d7b94c027f7be79b60001067f90839b0100d37c1282400c0105184029b50a32568001de7c2),(4,0x30520320220,0x360875f50f500e11e4354d81287416db0000ef3c12335b0000396781b00680e82e400c934c3004cb6c22),(4,0x530330230130,0x1b006c16000224ec21308491b16b63278c00be9c06dabc43004bc3240730204313ee936c0016ec793201ab9a6a),(4,0x350250150050,0x1424013341ec0d0bbae8264db2115b21800103fe8983222fdba29868f1300f6ef304ac28d0c009d5747a),(4,0x201101001550,0x13039b729903686d8822607fb1cca3746373e9b30f62acbc05f809ee9b600b15eecc3001097d2),(4,0x111011501301,0x803f0c00a5f4e30c8f9b5610dc3401eb3484400d8ba6985cf39004d999458025486844deb600245a3dba),(4,0x21511311211,0xdb6c96c00b9f904712b0f3326000208fba46442771fe030024af23cd80070ef679a1578d380007f7d8e),(4,0x521321221121,0x11b0018af8a659761b3fa0bac7b911e336004f7d0db6c32552a834c66c01f918000f8763d2000456f16),(4,0x331231131031,0xa1be04001043dc38e0cd86e4db6a930aba4be866df22334861d92ae6c72),(4,0x251151051531,0x1c19137ccc30ab9888c0023bfcb21600303abb506ed260a1b2b124c000a93a0a),(4,0x102002551351,0x141bf36db579194768d8911b0731124f000b23ced34784000aaef9886db46),(4,0x12502302202,0x214b20000d06ff2db02d2fcf4e4db76de383458001026889b44fd3df47052fc001b17d93600014c7c1e6000b5ef66),(4,0x512312212112,0xa0c402ef8f3080143003c557ea506c0012e178b6c05eb1cb62df10fe0409cd9a60020f7e13024a0e86ec06e37db70e),(4,0x322222122022,0x1b6db8c0ceed800551cc19b001dabc9db0030cbef59d001f15700012bf61848b9180ad4ef4126c004d6f21085b2c14da006),(4,0x232132032522,0x192095cfdd0db0003967ca88cf0c00389d2481b3ef0010c9e808c3676d8a82e28d4242004ee7dbf6),(4,0x152052532332,0x5836db10f2d418000aa0ff61c268c0006f9fc205047e000555ec01c2cb6a1a6c068b7ba4ce084dfcc00eeda32),(4,0x3552352252,0x1b604910d43dd836000163fdb9b129137902590ce206003419cc19860023c7bc8dbc7e6dbe3003a47406),(4,0x503303203103,0x19a9b0c421926c3ce31d1cdb6ccdb78980227fb6fd36dea86c060156104a),(4,0x313213113013,0x1b504db601db61a1250001ae1f04a23801b2bfcb186c00027ef872004bdd0698227d60736de2),(4,0x223123023513,0xa001fef664034a3d9a6d8001f67e9e812def669b66b6011897412140df3460027f78a),(4,0x133033523323,0x301376f4c3603d33800288b454db64430cda804012c4ec6844602888bef127021d06b9024c1b6ce),(4,0x53533333233,0xc03e7e8036d89854ba2334c0d4072e9e0011a1d1e9a6e5b4e5edb0f67c9ef58800e17f432),(4,0x553353253153,0x6db03602a1d4f77235668c36202b494c74273c1830a405b00083bf43b1006179840cb6dfa),(4,0x305205105005,0x1b64cc1dc0f6c88c5e88790b6c04ff80089f90e5001535f74306d8b940c114002a8bf6e),(4,0x215115015505,0x20c89fa30846ecc905268a6dc881398a221c0f11d420da0b2197a1f2),(4,0x125025515315,0x2374d0c01516bc136d918268e82e6d80412f7ba36fd0c4180469a386c131fbc6),(4,0x35525325225,0x804e4fec1ba06006f1ef9236c14a3c5d40d6c03c5dcf049b23058e68e8434188dca),(4,0x535335235135,0x146ba83836e534c8db639ab6a6849b68947afa258d3f90e922839824ef002e67da2),(4,0x355255155055,0xc2aef6c94f668001447b34a0c001273e46c0960fd8a60df47000b12d40cc821f94b906536b3f51d418d092ba74c6),(1,0x555,0x2003a9750548dca)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g19ok : ∀ e ∈ c10g19, c10valid e = true := c10good c10g19
abbrev c10g20 : List ExplicitEntry := [(2397832,[(4,0x930920910900,0x1235a53800470750066db2661144f436810dfa68337e465d6e0ec84f10c000362f16),(4,0x380280180080,0x2116bb2815c4bda30446d8116fb0e536dd36db378d22e0134fa810c3002e5d6066),(4,0x921911901880,0xc0e1da3c1000f77daa2b07d11d0db14c83f3d9800442ec18fb3e6299b3ef0033b990c16003cc7a203a),(4,0x281181081931,0x8c00207fdc2941a501882ad056901443636389e88b20cb5cda0b186da9b00056cf86),(4,0x912902881381,0x26e04743b634c3486d18341b66c00b9e70b980eaef00054a9ecc1c139f214e1e00625b494839d1cbdb6000411f56),(4,0x182082932922,0x58374d8879f9075301307c81ac3871801557474db603c5e3fe94036ae00abdd1485036000758ff10081fcc0de),(4,0x903882382282,0x200135be4db35954e9a9b04e760e82b714d30ed3550d25dd3840c605ccd42d302e27316a09298bd0b6),(4,0x83933923913,0x441358a30800403533d814809bdb000b4773b4d984fb6437500ac07d3584005fc97e56c01666101a),(4,0x883383283183,0x316e049ae80360407ee909a9d000260bf869db36003c9b7f4c3ec025ed419332264c010a5a29b1c65321c2),(4,0x307207107007,0x800131fc96dcb3642202a5af4148d36eed011b2619f6b0013bfe8a2f57a80a),(4,0x217117017707,0x9b936cd516626c001797a095000142fdb36003447d09801c58be4d4300013d7c4d8002b97b2),(4,0x127027717317,0x464c1386432241ac741fbb02c429e6e4c0fd9edeb118014bf3e8cd013a113e4189b04c9ecc28611a3f6),(4,0x37727327227,0x100267f6c618862f110214e6b8100a81ef1e30a64143d664004f5f3c8db001027da),(4,0x737337237137,0x9b72d082cb1df0002ccff4da24df0c180065bf8cd80584e000843d2c27dec5be),(4,0x377277177077,0x183cfd199b00959d40d28390ae7cdb26409c377ec10000db7fccc01737436dd2),(1,0x777,0xc0265bddadb96)]),(2168456,[(4,0x930920910900,0x69548dee7c6c58e7b34f4db51a6c00db3540c44302ad4c001794e5580e90fed19118d216c167fb00050879a),(4,0x380280180080,0x6ccbc81a80e5e7b62c9b70860e6d531b3e3463649d69cb0219b605c6f0005c9b066d9a7623d401e),(4,0x921911901880,0x46001473e5602567324834e000b93dc46cd9b6c0010f2f7507bd0c53989dacf80c800213c7dbe),(4,0x281181081931,0x62807b41461806216da056a1bf837604dbb66d91005e7ed136d93ca1a5c007e77432),(4,0x912902881381,0x2400378d434db609b6014356180ab6c029d1df69b005737b472e07840008ac4fcb300babc00184deaa0085668ae),(4,0x182082932922,0x143001d86887eb9caa1b0ef28e41101b05ee19b6db2dbb48041db000193761a4dc2),(4,0x903882382282,0x36c9de3f608db6ea6020700789054263fbc4deda3a7fa6cc254c000384fc638374409637366),(4,0x83933923913,0x2005a7a840c36019963ba2509539b126ddf08b1f6c00012f7d2c0c1bc000ef8f9b6142fb18987f0018afb36),(4,0x883383283183,0x6005d1b414a18e7918366d74b23e48d3d86cd3ce3a0530ece8a9812c2580008cbdedb015c1a3a),(4,0x307207107007,0x1caf21f9b1406a86019d66fa365024da748ca70c004b06c8c6da2),(4,0x217117017707,0x10d8005d63d88c0004c1eacd832b7ec94c0081ff0788db704027e4b46663596c0064da1a86d8a),(4,0x127027717317,0x80515e0004ffe2218018dfd4e60122f7ad80c3f0013ae9ed360200932811616e3d4314d94348e9c681801184f06),(4,0x37727327227,0x800d0d4f90d8b300037433f59a315381b4f361317ffb014d0f1543a832d9bb23b98320554f0019efdd124f60216ed806),(4,0x737337237137,0x4447ae103606dbf4b064245e66a600e177c4c2849d02cdb625822),(4,0x377277177077,0x36c001b47f1306dfe004a5e8e9c27395b62940309cc004e4ec091b000cdbbecc30bfa0d9ebc16017138de),(1,0x777,0x2238203f8007de2fd6)]),(2266760,[(4,0x300200100000,0x2069d0c49b6e985a0f00128f2ac31d0476c6336db786806328744b360270d7b035030cf1a22),(4,0x210110010500,0x10013b71f92004f66a189206e95060084c9f448c3649df08251ae7804549d069401f47fdf3e0c9e3a3a),(4,0x120020510310,0x84806e41d1b601110d09118009c65ee451ac87c9b6d92c01bee88049436df26067d21fa0a),(4,0x30520320220,0x2837eed806a7d40d88004e77f2600c41d0ec877fd0000d67f736020a1b0a84003b01d3079d900010978a),(4,0x530330230130,0x188e15edb51120491b6a20e7a83729b6f546030add013109b5f68e436000c57dca),(4,0x350250150050,0xb011f1c0155fd6f4380a9aeb40536d950048d79e230c00245f71eef40021559e4c32b700696c000829b08cc084a7426),(4,0x201101001550,0x190306429d18367f127400002d9f84c3744c00203e36582960f1b8002947e85d67a3a66dbc44005fb2fde2),(4,0x111011501301,0x1b6cc109fa8348e1c058ae0004d29e8cd8000ccbc1286d8933e5002091b90248c001ec7fa69b2),(4,0x21511311211,0xc1b6000689f53601c72680f36773b60682303c0a2b43536db706d82361e0220e000a379bb23604930b496),(4,0x521321221121,0x43fa6e0034ee824860693a9b41a9017ce7b16f6a0d529ff9b049996069360002357cc565a316),(4,0x331231131031,0x430018c83dc8db24cffef4c6605c778004437a0cdb000063df69b6e88233d3f6a980d878005b2cc1925bbf01da037e2e),(4,0x251151051531,0x11b564306c00c7b50064000a5d7884c790c0038d7f9316cfc83000491fe6a0362f002b8dfc9b6000d1a7d1a000227f46),(4,0x102002551351,0x812930046ec00030bd388d8330194f1b2011c7190e5f362ce7ee9c9e6fec0132028e3ff455b155e36103a),(4,0x12502302202,0x1001fa3b0036c060aa74948c005db8000917d0210000c31e4986024317403b64e4c6a5693000993d3c9b000c9d7a2),(4,0x512312212112,0xdb58c04e0001386c098109cec4a30c14f807dd0200dbdf608a410aff80116ee88b05883d094d9b6e0181fce614e),(4,0x322222122022,0x43000080ffcdbc49b907cec314436047ae6d99b00007f7f1286fc354fa1d2),(4,0x232132032522,0x6e3620c1db0620029f2bdaa2000350f7aa8360981096f326436db265791e005afed3c8d402),(4,0x152052532332,0xc30048bdf676c08ef8ffb7a86011ea7f0484025865a1b200639c200641b600308df849b1118a),(4,0x3552352252,0x217fddecc8a1c9b6d8360811200c9afb236d8a602081f2025001da3fdca),(4,0x503303203103,0xc7d87c003edca0626c53673f9690384f1f6d12003503f0140c00a2f17c3c80ce3da0d4dca),(4,0x313213113013,0x1906d321b78a40ddaa0c33217f7364a6dd32308aa45d1c8dfb300114174a11b000216f36),(4,0x223123023513,0x2818000d43e4db97a8004aad14f4636ba1930977c0000a17d821ae920bf444906f9b6dbf6),(4,0x133033523323,0xc01019b661022d1536000959e2b740ccf68ab97af6006c01c3c1f94c73e70000c1bf411f3a1bb6),(4,0x53533333233,0xc07a264360e970131f4314a92d2d36d8a6db7a4c809809d3454d0c340bc874290dc00d81d82a),(4,0x553353253153,0x50c027a4c0002e5e3583979a2bd3603cc637d00c5158097b000947c815297b46f898000f25fec46d45002e9dfdf2),(4,0x305205105005,0x36d800517e0a000c11a6a4da0aef306dd36dc18016113fe1d019b5d3421009712e86fe),(4,0x215115015505,0x40fa836241b350a0c68dd30268b001df347750999069cdbf4531e6f1a000d1fe2e),(4,0x125025515315,0x218032993f04c2db6f8000815ee85000028df236a0926014def7ecdb76a6dd10d6f9be6),(4,0x35525325225,0x286c5320e86c53605265c0005e7d0db449d44740b205da7d91825568d5e4c012f87c080ebdfc822),(4,0x535335235135,0x1836846800a2e92cc157d800a2b68049832194c1b9a133815b9e3c80a0935801746a14cc19a9d5edcdb0008af78a),(4,0x355255155055,0x6d01e461a2b0d01d1ba2003c3bd24421e00fc6c73c2d7bdb651b24d6ad18a4001b4e7e2),(1,0x555,0x1d1f9b6d8d8072767da)]),(2369160,[(4,0x930920910900,0x309ebdd06b6c017abd153003f6d4307eb430cc8d83bd73ea1e4836d91000648f686c1537e00105ce826),(4,0x380280180080,0xc10cbf62ada980518d425200fef8005e31ed1f2e8fd800303d25a86c00455f0602a6f4f4a028bb1e9640015bff82),(4,0x921911901880,0x81b29c00875ec31b0998fe000350d8e4db6240204e769b6002a23f16d8e74b4728b6721b32836d9a),(4,0x281181081931,0x102b2f001f39789801093e698342f6c0011e2f85a800de30d2130f13fb03037bf000e9bf291800841e49d01a),(4,0x912902881381,0x26da18293b7474b036d8120037cec20e660748ffb6c96c084aeec3d2410845f3000253f1b6c005ada6a),(4,0x182082932922,0x1802cad800767e10336d8487ea04984eee5039180e60e7b0661014f42d60115f8001b93a5e462ea868dba41808c0f47a),(4,0x903882382282,0x1b1842e804299f63dfcdb7c23649b012a10ff2c14a7758151c97e001bbd3e16c01fa79016),(4,0x83933923913,0x2832acc8ec3c30bacb99e98de3be46d800851fa880122bd00b60006cdec884837e802c93a72),(4,0x883383283183,0xc1809b112f85b00e819a83a6db94a1cd9236d0c468b002a8c300135819b64e),(4,0x307207107007,0x50c003c2fb26c02559da5a3fdcc81d660f1b20026f6d3930b8c7b1aed80557ec126d5c915d0005e6fb2),(4,0x217117017707,0x90af8027b9b0c480228000c11f06109da810d018a0014df00058fced400dae9d14810003fe708109e66d1b2),(4,0x127027717317,0xd0f1bae000f86d60536184bcf6891218a0078bedda6d975a5dec108a1e00dabb1af4e80228af9d006d04013d7a1a),(4,0x37727327227,0x60551ee5b6d8a10c0764746c9283204b41f0001f269616cb040e4c09216f7a463ae3f472e),(4,0x737337237137,0x190786db2181809066904b5800ff746ac500fc003325e0920cd067261030c013ef081badb6c150db86),(4,0x377277177077,0x583b4c098cf66981343e000374fd1ed80c173d10940001293f04acb6180649a3c59b023be0fc9629a3c004e1a84a),(1,0x777,0x339f507460b7fc014827f2)]),(2139784,[(4,0x930920910900,0x11803f77a1183a6460ce7fd1b811b628c18d54a7a04c3d8d940ff20ccdb60cb7f3d405a00b658002cff42a),(4,0x380280180080,0x1000306f052000042df09b0012cef75818e77014da0725b476723f01ca0b6500081b076b8fb86),(4,0x921911901880,0xdb6890062fa3e7283035811bed280018997fa610bbd9854cf900536022fdf4754009164e8c6),(4,0x281181081931,0x86007acf7e631fad1d3026c98600246005ad278232679fad80482f64cc21ece000b2bb82d20dca),(4,0x912902881381,0xfad90f96820318d4091003e573f3069bf3d8a040000270fd36dfa6817610c769bd1ba),(4,0x182082932922,0x186e8d80897f080936d76bb1fa5990b8b1e003a8fe8b543786db8736003ddfe5928f306),(4,0x903882382282,0x1b783004433d6094d86630aede80a03463a7246d0db003c9600015968e9b6e6c104a),(4,0x83933923913,0xdb6e447acd800948bf88d826c09126d11212ac866886d8b6c0755350d6),(4,0x883383283183,0xd800e8fed44a5f37298803c5ee9d0db17a78407b190db08012e174bc98005f0fd10058ae418a),(4,0x307207107007,0x136dc60c1ec7fa326801a8bc00221e825b021844f44a605690e00022974b600465f848f590fce3ac9ba00005effda),(4,0x217117017707,0x236d9b6d80950a5fa980a1760cd8509d661fa03fcc0a2a4d05b719e238006c5a0a6c895bda412d36c5e),(4,0x127027717317,0x202177db95b74d85dad0ec62db002585f7421b336a1dccfa0d44069ff816c1b59e002fa5fe9e),(4,0x37727327227,0x6c0023a3c160dcefb0774c00369fe2f7f803f4d7c1918382780231fbd5b610bb70002b2c8749b00aa117991b6de2),(4,0x737337237137,0x6c02446bd16c6240cd42d30c0402d2d61c2ee0019c7d08a80b2ac80001f67f0f2000dd3ee598126af46adb86),(4,0x377277177077,0x6df28000bcbecc4000aa9f06261b20000eaffdc8000284f16d8002c0fb4de806aaeaba81a2001d7ba62),(1,0x777,0xb2b9b0001cebe041000028e7da)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g20ok : ∀ e ∈ c10g20, c10valid e = true := c10good c10g20
abbrev c10g21 : List ExplicitEntry := [(2467464,[(4,0x930920910900,0xdab422c0026ebd2d4a6c06dfcaf9b6a2d9b6ac89f4701097a1322a71d10937228000b21fea),(4,0x380280180080,0x600db7c812d8000babd9216145a391b601093dcf8c38c80010f5be4cc00a75ec134047e7b981a4ede),(4,0x921911901880,0x1020e12001c974e7f36d96c038f7d19350840113ac000a07a2d4c0db46c1940273f0013861042),(4,0x281181081931,0x1f0ec8000232ff0385e48028a000ba7fec6db6f1c07f8fcbd0011cf3d88dbc6438f984815b9863b60046f27ea),(4,0x912902881381,0x36dc14198379b060e5f2b5190d86dbb18947801bfbf508bfa8000a4fcd2bfdb0c1c86daa),(4,0x182082932922,0xd800275fb321336cc10b6a0c21b6f51000c4bff9b6c021cf4b640611cfcc13eb9da),(4,0x903882382282,0x603b4600103e9eb601a430c0946c5a83786d06d19b407e0834e308c7350044305940bd818127dd18a),(4,0x83933923913,0x641361b2503a38711fbd0f546ce9d6b5034db3200101e0808a6013df800129b4e260051af82),(4,0x883383283183,0x304367000d87cc946a874ae60600d6bd0510db766d800b49f744555a822c308d80e1042),(4,0x307207107007,0x4c9c1f7350a3600506fb21802069e000e946c4185da7002c0f49501abb79fedb6d90c1dd1b0413537800187da42),(4,0x217117017707,0x1b239b8ba83118a0b642861354c36d918b26980045fe415c2000593f2602949c00043fa7a),(4,0x127027717317,0x73ee6194c4ee1012db6150027424db706c077cd503d301d66e8f2954e4344c4c72e8c487a),(4,0x37727327227,0x1807fb219936c59b0107df6c45ae5cdeac45a7b6215de80096637da080162e748296db413801ec22),(4,0x737337237137,0x4c0db6a9195b80017a5f0400ee2c000ac8d09de9ab4f3906e84017bab3caf360574bb47305c8ed042),(4,0x377277177077,0x40b27df68608c3a02da8067278c90199b9510000b8dec8c0d0c7681538768c49bc6),(1,0x777,0x2360063b7d8a0e8b60738f5bec5a)]),(2111112,[(4,0x930920910900,0x1b6eb0713cd80793764000326f74db5141bb4a0c05563b1adb6d8a),(4,0x380280180080,0x6c00617fa60482f0031117ec94000eafc54013ffb54c19ff3136db19bbcbe100a46c8cd012),(4,0x921911901880,0x1b602c21f6166db2a7a0ec2a980026dde625bbd1b65357c51e60a60000b6cf0736e0addead14080059d8f43a),(4,0x281181081931,0x6f04079f50e72b3d90d93ca13033b4b16e06602a3c6f6af4c03447fdc1a804db6490c04a5d7f26),(4,0x912902881381,0x32387f0008ffd5b60a7a13d1c8800debf68614afc0020f3dda61fd38003b6fc4c08b13d06cdb607fb40002537aa),(4,0x182082932922,0x1418b36cd3600ee2722805e6edff3404e35c8604000594f74b003aeb80052fa619f2c30014af9e2),(4,0x903882382282,0x9803726fdc4000647e8c8b0780210ba2d6219261800dc77f0e0a2ec7a0111b7046d92),(4,0x83933923913,0xd801359f7320cef6f841a91b6840edb8027d680a8c1bfe7504200ed3c8649b6f54e9e),(4,0x883383283183,0x1b0458ec53e46a0126c4817ff800def4b48027dec3b9db7e009b3e42910c8337afe42ce1d1a316),(4,0x307207107007,0x36010cbd18e803093fec258a92d400066afe1b606813bb0a4a08b460b40c005403f12001d8600016afe9b01275ba842),(4,0x217117017707,0x957e41808c0d15cfa3a427604fee810d86b2891b0cec81800f87c561b6acdb6d01b37386),(4,0x127027717317,0x4c1885b40e20128f90c94dc260228e3f0936c466839a21f4e8c541c2872c076),(4,0x37727327227,0x136da8801d3e2f84dc23254784dbb7c61b6b3110de986da831943e6e9a8dc6e43536d8e672e92e),(4,0x737337237137,0xdb1182814a180eb6dec3541317f2825109c91849f62d0d4412da89d0c2182923800547ec52),(4,0x377277177077,0x16569e6da01c36e34c536e9e2c8b306d586006e38f7dcc92e78013eba1a10c02b770001f3f61262fb1c00c6474376),(1,0x777,0x6d9a1a47454c002b9fca)]),(2438792,[(4,0x930920910900,0x30a39c86ab06c0796fb7ba19139b26c32412e5a8532740317b7f4d4c00124bddb20f403cdb1b66f39c64376),(4,0x380280180080,0x120c009eff936e02c2fdc209436ab46f89c38db2c8626de26de8ca78036e9a84a),(4,0x921911901880,0x1b6ecdb66ed8bb2b00298fced86c011a9f6a920d936e5303f0d39db6c536dbe8d6),(4,0x281181081931,0x381f0e6ec1878e350d4cc7d5c6db6dcb9b6c042187f2d8bd2536c02358be21747396),(4,0x912902881381,0x30c005efbe0b03a801814ca06646dc36c00191fdb260683c7d153e6c2000ba7ba111c27a327b61446ee102a),(4,0x182082932922,0x61503c00565ee53004f7c001137a0136d814cf161052c300903d826dc98079c7b7c936f498001357c2),(4,0x903882382282,0x13600356f7aac01097b629b0106ae86b603f5cd19d831cbcbf9a886dab9b000428f78d875e75026),(4,0x83933923913,0x6c002e37eea3006fb800342f6ca2c02fa01a57000edb4c6491206ed022db6a9b6000149fb398002f9ca016),(4,0x883383283183,0xc0332f000407d40c40496b5046a003cfc862218085f99e8f30cde58001fed1c46af00a2ec7cdea1b056b55f62258f02583f0c0e6),(4,0x307207107007,0xdbe18480a4d998b386a0a89b273320032cfeea6017efb68e9804acf8000231f66),(4,0x217117017707,0x1003c2f50b4db7e91b01001b3f7fb200091cbc8281b6dd38803b71800306d0421801613e2e),(4,0x127027717317,0x915c86c89a40110c33fc6d86283f80631ea00a6064a733f84300c11ef5c436002c8fe080018f6f46),(4,0x37727327227,0x19243600c7b6a189b8543c947990206c1a801e25ec1b6dd366dbf6da09b6da2),(4,0x737337237137,0x18b380251e874b02e01a402cc04717b5328a3e854202156fa008db06c6193a4a8342c017473c6db037d6f412),(4,0x377277177077,0x36080d40f269801700d0dc8dbc437fcf5be2d498033fd400581edb64c60c480a39e00518ff26),(1,0x777,0x13003b2bdd8a61cd8a)]),(2209416,[(4,0x930920910900,0x50e8d8018e6ff8e31a300665a608d8458ff7501446e84334ca2b1402536de336db46),(4,0x380280180080,0x466114f492026e69ec53836dd50c00c1c7ba7306c17439200f3c74323a6ec3666d8070ce0004cfa42),(4,0x921911901880,0x200839c0007f770632196178ad43d34183c87628db232c57a314e40c330680900035dfe4400497ca00300888743a),(4,0x281181081931,0x2009087fa06232f20d8b36db007b01ed51093bf980013aec6180ff1de736fd6dcb2040140193ad938f581c2),(4,0x912902881381,0x118310527816c09c9c00231ea73310de966db64c00743f108000121dee8acf8084bbd9b36),(4,0x182082932922,0x1aef6015e86c59c43926c9001cc01e1744202e19fb24cab228031223d4a30929ebda335afc010ff412db64fe),(4,0x903882382282,0x1500008339130055e7dee2005596000356e013bbd0001f477d3c8cb2e827471801233f048c10bb7b8f06dabf23e),(4,0x83933923913,0x236dd1337b0066c5a030fef21ea815c9fa25843664c9e105bf340064c74336d8a),(4,0x883383283183,0x100021627c9a60c86d5941114c1c885741a40b2d80326e6046db9446d93ae8d18057d1c802),(4,0x307207107007,0x36012471ff3284a6c0291abd5840cad0330003e9f45250d8b3006b6f280950c04e321789047040f6),(4,0x217117017707,0x26e05f3ed80e255d1d33019a7cce463f5d00125e7ec925f210108577d830dfb3676eef43060648f6dea),(4,0x127027717317,0xc1c559202a628a0dc0e017800813474d806ffd8723f5600db5d016c123f3dcb3707bc7b000101ec12),(4,0x37727327227,0xd3679cd918673f4364f9b706d93c804d93de1b003161e89870ce4000218ff33272),(4,0x737337237137,0x120d80df6b9808c0955ee187db90df320006307826e63d826fa20815e4000133f8b280b1b38006657630772da3d6),(4,0x377277177077,0x236f4d80179fa84a6db411b04d0e7d89421b26db6c00253fd3f0b27c0257f47e438301349c81a),(1,0x777,0x18311e6c9dd00f852682e)]),(2410120,[(4,0x300200100000,0xef9d809324599f4a41db6c3623002cfe60966dc45b5ed01901e26f639879f90005cb1f323000e11fda),(4,0x210110010400,0x30547ec002c5ee05b001347dbb9180054cf64b05d07b7e88003443d940140fb6481197c000c23c1886d92),(4,0x120020410310,0x10c8c01b1bb9e202602696d03707dd26c00742bc4d8358170805fcc11a7b54dc2),(4,0x30420320220,0x2600119af44d81e00c002737a1a6db01ae73d8a28197863d80b360f42b634db629c400c5c0002ead102e5d192),(4,0x430330230130,0xd858a1dcd1b60fb901d43536cd3b4daec0c9b2520db35400db3d92275e669802be2f56),(4,0x340240140040,0x60050478001f5ba20c8163cdf43706d3a36aa3000aa3c9955e885e6fa877250186f9cc16af800a9fb00ec07b5fa42),(4,0x201101001440,0x316283000623a200084c48c0d503da014a99d1690bec03e9f3a48c01a167826db536dfa),(4,0x111011401301,0x430d1a68ac001e8aefe9e606c0118f7d118f6e262000f4dd12a0618f60000aafc4c020079b2),(4,0x21411311211,0x1b0016853e61003ff66101b180492c800007f7c8939780232f3f66d980b499eea14ed8004658f77c611cdd3bc22e37dce),(4,0x421321221121,0xc02b073e36d197e18085fd00005defe34836019fe17f336f040e650620fd6400e94fcf776c1e527a62),(4,0x331231131031,0x5d41980008adf8b88607f620d214db111b6e936052bb9042000fefb84c84934b4d34db6d8a),(4,0x241141041431,0xd800565eadb6f5ccc000100be4d80002aeff6506db00cc65d0136c9db14db2da72),(4,0x102002441341,0x60258c86460dba7b07c60d9abcc7280021b7c936c0c89ded76c003e9fb3730025ef789183dabfa356),(4,0x12402302202,0x1b634f8be8d4db6dbb426acee10dbf7f0206ecd8110fe90332046df6a6c00113fd2),(4,0x412312212112,0x2c001604e82323d173254374db00f15d053400e8b9a8837980266e00092fd1c93bcd92),(4,0x322222122022,0x237e4db62c832207311f8e41b54d9d33f6ec319b6ae68d6684ad08080069ba1fc2),(4,0x232132032422,0x3601956e80a409b0c06acc029635042022e634d4cc3631a955f62e854ae00eed80007e363d100252fdba),(4,0x142042432332,0x3a5680016d4fa30d80962fa2b179f3019e26e8ecc02c6cfb84db236c51f3f3430427edea),(4,0x3442342242,0x41092300207dd18b00004133e6e4641e6c0bae3a853f36da90106fea12c9b6f9e3000694743a),(4,0x403303203103,0xc19aadad3cc13ef4669b6607e003827539a17b257d3536c4c3d4b443604b9fdeb10d81f5bda3b60123d0fba),(4,0x313213113013,0x11b0010979fed823e7e500b28a00f4f67dab3418cc02d09e6ce9fb980f6affbb2ccba32),(4,0x223123023413,0x20003593fcc1346f47a901a2da8111b00007ebf53600fd98001e7f528d880364bac0adb005dbe00d64ea79b001bde5032),(4,0x133033423323,0x1985f5b1a10d8a46002c9f508000963d536c3f855c30008fdd000fa7a05301fb3000de3a3cc2d04f326),(4,0x43433333233,0x1967f004f5fdcd8232ec029bc10000c61e2f4c035570004836824003027fd200ad2de7186ede),(4,0x443343243143,0x30094458002ebb50b5499cd824d8e068c5d1d2039336000e39d4292149a5c8026000d07454982f90000e62fa1b60001cdfb2),(4,0x304204104004,0x8dc36c0a70f5014402cf46dfafa682b4318347520c0224e415720d8ba6ac3a0331976d60836c0676f80009eba42),(4,0x214114014404,0x3ac60675d1a3db6000487faa6c003be1f62531802aa7452605b6e002a673b46c0a44cf62cd819f061d006c1340e4fd2),(4,0x124024414314,0xdb6f5c923cd92511c8126fd8c3c6d44a309b00d3fb06600959cc04e),(4,0x34424324224,0xa1b63687611f4b62cfe400033cf236c00dac3e934008bee9fa10daa3f5d1b0362190ba81a),(4,0x434334234134,0x337fac00821d0e8db006dfe82cd3330688bf6d13280a98f36108c1e89700029be9a9b02141f7ca306eb2ff62e),(4,0x344244144044,0x30db6e46d8bc41191b00b57d8210cc400193dfda1000983d4289b36),(1,0x444,0x4a635062b6d8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g21ok : ∀ e ∈ c10g21, c10valid e = true := c10good c10g21
abbrev c10g22 : List ExplicitEntry := [(2180744,[(4,0x300200100000,0x300043d0f2674cf0033fd4399c00d10c002ad69c6c006fde2ca0d8002e6ff26d8005063c90aa39aa60017bf792),(4,0x210110010400,0x1536c01a7f4a31364f000aa9a0a466288b0005bfd0251098d93fb6090014f763598326fd80984547d8a),(4,0x120020410310,0x26d96c03e497b27e9b55b6006887a2104750536c0082f07b336006e7ef90c30021060001eefda),(4,0x30420320220,0x241a89811f85d012868581394d436e0db3b0148c018c3000268e502963e5002),(4,0x430330230130,0x13069f599412646d98d217a9b65004db6deadb60004faf958c53c2078d82198e4316),(4,0x340240140040,0x102f3f50723602f2203c5cd1c63b16a0646c019edecd841875b6db7e886016dfd8101c3e60006bce8e6),(4,0x201101001440,0x4d93f3600e893f4f2836010e1de66c0100b44034c0ce8b43100805886dc0e56740006e3fc6),(4,0x111011401301,0x58300588da0070cc1e0041df404c1095f000ff6922000e9f4c536dc9b60059c3ed301021ba2198014ee782),(4,0x21411311211,0x21034d3747367cccdb684860dd2ccbcdf3236c17380dd044c0f801fec86cd9b4e530c000dbdd0e9b06),(4,0x421321221121,0x4c08557741069a69e90060788f96c24be828c002ad6c10e3f800051ef479dfbf3011b7218a),(4,0x331231131031,0x9b6c5600e17ed1e9800ec6ff46df2218002d5f7e4d93003187bd320a),(4,0x241141041431,0x6bbac02240e64cc313bdb2230033fbc136c538ef300075fbcd23600c2b7f4db006d1fdea),(4,0x102002441341,0x90b7619032cfbc440638dc0044cfa2cdbe4403327cbec600001bf7c26db745046),(4,0x12402302202,0x286c00595e4a0f3c8010c72ec287d9d0000deafb22833680409e001433f566c0022d6f7743029f2e79a),(4,0x412312212112,0xd84a3ff2c00205db0e4010fef802c0ca0a443788801865e4296db669b60e02f2ca024d9056f5abe82e),(4,0x322222122022,0x6e41985f8eda0a1142e41826092bb1edb600266bfcb30a9ef000a39a3a6060117b46ec91740126ab280cdba436d41c2),(4,0x232132032422,0x86d0c0da73000297c2014801b66e808d80476342710000c93c0d80380ba0336df9b6db7ce),(4,0x142042432332,0x3600a2b30158b93d0002057b62e69ea4144218bf84db6f5ed8c05f001926a129800c487452),(4,0x3442342242,0x1004d0d69060572f6805301a31f686c0a212e6076671f000028af66605cdf90769a8729ce3800b0e78a),(4,0x403303203103,0x4db6a9b6ce200a21800491e825b6acc1a3fa82982e198008046502a980093a7fdec0194fb56),(4,0x313213113013,0x6dc180247b782220620f2e506a1030a4efc81a6db76c60ef809cd29fa501b7e005dbb0266000010b7da),(4,0x223123023413,0x3673a09f3578c0034d3ef99c4081b000964e98603fbe002d027ed31fc4fdc1002c1f00017ef4522dee0221d6056c5615d0c1e),(4,0x133033423323,0x10007d77e0f804eef902259e9802fd73536db148d80005cbec69004f0b370b4db646d0295ddf416),(4,0x43433333233,0x401997b6c98000101faa3060416bd83b130d790479b007623d0ca0c536f9b16bf73f6),(4,0x443343243143,0x60f114f47a0f56c080137a1a2cdbc0047bfb7300308e8e422ac8001ecef166a31079da00009cffd36000be4f06),(4,0x304204104004,0x2010fb5a6183ced000032e7da63a9a3da36d802f3f080930d35eb286db38206ce09a67c811b0019ad7da),(4,0x214114014404,0x5000306f6646dca214b00c3f682545009b604b9bc0002bbd18a00043fec12206edb5e84cc01042),(4,0x124024414314,0x981b686c0c56f788b34c0216d421201de00b313db073008bdce9b0e29d7da7b880052d3c5d86fbe00529c802),(4,0x34424324224,0x4f8e325f2ba1a62007005cbc8291b6cca1825667c83a6a1ab3602e4ea0c83b139c2),(4,0x434334234134,0x128b6c1795afbf48a3e880a2ec7a1c5cb7b068886db626d81196f5e8d4314696d0c809c6fd82),(4,0x344244144044,0x1804e85e000c24e14dbb79b006a1cc0260c0a618335980005a8f74d83091ce4d82598c000feec6a),(1,0x444,0xcc13d49c005357212dc0214b5a802)]),(2508424,[(4,0x300200100000,0x36c5d84613002abf28213010738003bcd056dbb4d80e4cf6e8c1b06971134c4cc0001127f95b0482457cde),(4,0x210110010400,0x680081347222fe90280c4ec3a9b2203aafda06708601a57c000351d1d6c004fc7fa5436eb6001f0f92),(4,0x120020410310,0x4ad5cd440054cbdbb660311f7a980c7fe00665c803982a38c003637940a46826644f40298017bebe4702651dba12),(4,0x30420320220,0x5800194f431b01ff74c4c16105a802c2c16e807cd8169949eccd9aa0c317d06db2),(4,0x430330230130,0x6d0b63db10b69745f7cc1c88d8982a2790120fe97083588db6223a66c146ab00090275076d806564bc9e),(4,0x340240140040,0x2002787d8b37a977ba3666db04800a0750436cb2a2a4d05307386005be69240245d1fa),(4,0x201101001440,0x4c008b87e13605f1a6bcd9b749193e3e6e200cf90d86e980607d009217cd99ca055300098178a),(4,0x111011401301,0x1b407e0fb4450b7374a6c192971d10c03e35e104a140dbf6db0eb364364d37e68d6c154e1022),(4,0x21411311211,0x602d1d8004f2b8123b6410cd10c02b18fca6e38f6de364600cdfe8cc1034a013f4308031a1c0011d1a2a),(4,0x421321221121,0x4043698005b7e836d9e400c1bdab71de85c82a100033f57c58c7b47ed0405b878c000540d18dba6),(4,0x331231131031,0xdb3086da2a088d1d606728362980164e8a980a001d00c2181f8d4f614602d4747a),(4,0x241141041431,0x68fc083363d67778c00685a13237239b380507b9016200161d3c53af790003e45f04cba9f9d11a558024d792022),(4,0x102002441341,0x61b158035ce40d36102340e84c8020126e815dce1a819b092ba11a2311b16cc409dc6028acc0de),(4,0x12402302202,0x10118559fd100004c7fec2fd640006857fa9802cc0be0db6ed2372cdb706c00a73f96),(4,0x412312212112,0x40a1b0a0d81075ad435100cd2bb0d36e50e8b00b1f9b66a0204bda31cb3906d8c36dd2),(4,0x322222122022,0x304e67a21b03d3fa6233de02ccca0536cd300ee6ba08c6069d87ec548f8011fe8f4dc11c80e8ede),(4,0x232132032422,0x4019ededc8a2b46c033edbb1ea18045cdf81b11576c00064d94149b1a118d1c306c20952b90249a390000eaa7f2d8013d5ec1e),(4,0x142042432332,0x1a0034ac3f4db6044e6a04b403872d1d8c1b066f83ca074d801f5dde2e6d93521d01ba12500e),(4,0x3442342242,0x6bba3651fdeee8060f25f300250db6298a81b434361f3686d3ce467b412b6db118487d41cc60dca),(4,0x403303203103,0x234c938cbde904a9a011c5ec4a30db6620001d73dda6d8aab96804d92557d0c005df6f251ba09d97bc84a),(4,0x313213113013,0x6c68d39690528a00009f17b22830053f5eed8ea7b9ba6d801463dcb36ed101b850fffbd815377d82),(4,0x223123023413,0x920d18006fbf6fe6db223864dd39816a2da536836e703e7ada3a),(4,0x133033423323,0x460f781f43e5b1c21ac000e4f61ba6c942f3bd0460e4cf00141c6a169b001f0e8a3020075d1f604cb713800e27ec033482a),(4,0x43433333233,0x360dfcce825063bfe746dd1ffb600016afc289b94463d8034fb24072f57d8001c1af34c03e7f6266160600193688e),(4,0x443343243143,0xdb00a016ff8b6873ed9b6119b00f772180813ad780020f78de4d1e6e536c936557d38dd0dba6),(4,0x304204104004,0xc649fd0df2607a6d0136002dfd20d8100fd0acc18fff004067501520c98549f80001fdf8310bf6c016),(4,0x214114014404,0x6c009e1f6072bc2b8011d2342499372c7a3801092bbde8434350dfe8a345788281340045da832),(4,0x124024414314,0x36126770012066c59379721a3944732230019d6f44d92739a21000d9f1efd0400d8bc008d29e06294bf0004b1f6e),(4,0x34424324224,0xdb26d8041bcc02a409b51a20430000d5be562c23cc8c0b2b9aa50773c81299e9fb19d75805abc2006),(4,0x434334234134,0x20008c7d4c19cfed82db6c6e60150c79a52236f96db06af557902590820fe8f9b6c32c37000231da096),(4,0x344244144044,0x21cc4a5235a08437ef360095ce84460a3e7a3a4d5a841908cb9b709b0001ed7ec20005ecfea),(1,0x444,0x85380a4fa05bc637df472)]),(2279048,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g22ok : ∀ e ∈ c10g22, c10valid e = true := c10good c10g22
set_option maxRecDepth 50000 in
def c10rows : List ExplicitEntry := ((((c10g0 ++ c10g1) ++ (c10g2 ++ (c10g3 ++ c10g4))) ++ ((c10g5 ++ (c10g6 ++ c10g7)) ++ (c10g8 ++ (c10g9 ++ c10g10)))) ++ (((c10g11 ++ (c10g12 ++ c10g13)) ++ (c10g14 ++ (c10g15 ++ c10g16))) ++ ((c10g17 ++ (c10g18 ++ c10g19)) ++ (c10g20 ++ (c10g21 ++ c10g22)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 19)
    (selected : c10mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1521210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=9) (cut:=7) (depth:=3)
    (prefMode:=c10pref) (by decide) c10rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c10g0ok c10g1ok) (goodAppend c10g2ok (goodAppend c10g3ok c10g4ok))) (goodAppend (goodAppend c10g5ok (goodAppend c10g6ok c10g7ok)) (goodAppend c10g8ok (goodAppend c10g9ok c10g10ok)))) (goodAppend (goodAppend (goodAppend c10g11ok (goodAppend c10g12ok c10g13ok)) (goodAppend c10g14ok (goodAppend c10g15ok c10g16ok))) (goodAppend (goodAppend c10g17ok (goodAppend c10g18ok c10g19ok)) (goodAppend c10g20ok (goodAppend c10g21ok c10g22ok))))) hp hl selected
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
      have hb₀ : (signature ((Nat.digits 10 p).take 1)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 1521210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 1521210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 1521210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 1521210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 1521210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 1521210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1521210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1521210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1521210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1521210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using hcount) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H3_R1_H1_R1.H1 := CryptPrime.PacketNew.excluded
