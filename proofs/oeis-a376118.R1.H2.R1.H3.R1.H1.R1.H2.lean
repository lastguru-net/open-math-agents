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
def c1pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (1521210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4042200))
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
    (hrange : 1521210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 4042200) : p ∈ ([] : List Nat) := by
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
def c2pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (1521210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4042200))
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
    (hrange : 1521210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 4042200) : p ∈ ([] : List Nat) := by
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
def c3pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (1521210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4042200))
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
    (hrange : 1521210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 4042200) : p ∈ ([] : List Nat) := by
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
def c4pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (1521210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4042200))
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
    (hrange : 1521210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 4042200) : p ∈ ([] : List Nat) := by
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
def c5pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (1521210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4042200))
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
    (hrange : 1521210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 4042200) : p ∈ ([] : List Nat) := by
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
def c6pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (1521210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4042200))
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
    (hrange : 1521210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 4042200) : p ∈ ([] : List Nat) := by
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
def c7pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (1521210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4042200))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(2885120,[]),(2983424,[]),(2897408,[]),(2995712,[]),(3065344,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(2687104,[]),(2785408,[]),(2629760,[]),(2769024,[]),(2622592,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(2704512,[]),(2802816,[]),(2688640,[]),(2786944,[]),(2631296,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(2958976,[]),(2729600,[]),(3057280,[]),(2700928,[]),(2799232,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(2901632,[]),(2999936,[]),(2770560,[]),(3162120,[]),(2540040,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(3048968,[]),(2921992,[]),(3061256,[]),(2934280,[]),(3032584,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(2539592,[]),(2917960,[]),(2889288,[]),(2987592,[]),(2930248,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(2901576,[]),(2999880,[]),(2541128,[(1,0x0,0x368506e)]),(2654344,[]),(2625672,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(2695304,[]),(2793608,[]),(2637960,[]),(2622088,[]),(2691720,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List ExplicitEntry := [(2790024,[]),(2663048,[]),(2531976,[]),(3162760,[]),(2704008,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
abbrev c7g10 : List ExplicitEntry := [(2802312,[(1,0x0,0xe3f4428326)]),(2688136,[]),(2786440,[]),(2659464,[]),(2630792,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g10ok : ∀ e ∈ c7g10, c7valid e = true := c7good c7g10
abbrev c7g11 : List ExplicitEntry := [(2671752,[]),(2770056,[]),(2540680,[(1,0x0,0x36e8dca)]),(2885256,[]),(2655880,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g11ok : ∀ e ∈ c7g11, c7valid e = true := c7good c7g11
abbrev c7g12 : List ExplicitEntry := [(2983560,[]),(2627208,[]),(2954888,[]),(2725512,[]),(3053192,[(1,0x0,0x87e4202)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g12ok : ∀ e ∈ c7g12, c7valid e = true := c7good c7g12
abbrev c7g13 : List ExplicitEntry := [(2926216,[]),(2696840,[]),(2795144,[(1,0x0,0x426f5e)]),(2897544,[]),(2668168,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g13ok : ∀ e ∈ c7g13, c7valid e = true := c7good c7g13
abbrev c7g14 : List ExplicitEntry := [(2995848,[]),(2537096,[(1,0x0,0x981823779a)]),(2639496,[(1,0x0,0xdb150b02a)]),(2967176,[(1,0x0,0x6dea6e3f2016)]),(2737800,[(1,0x0,0xa1ab5024802)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g14ok : ∀ e ∈ c7g14, c7valid e = true := c7good c7g14
abbrev c7g15 : List ExplicitEntry := [(3065480,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g15ok : ∀ e ∈ c7g15, c7valid e = true := c7good c7g15
set_option maxRecDepth 50000 in
def c7rows : List ExplicitEntry := ((((c7g0 ++ c7g1) ++ (c7g2 ++ c7g3)) ++ ((c7g4 ++ c7g5) ++ (c7g6 ++ c7g7))) ++ (((c7g8 ++ c7g9) ++ (c7g10 ++ c7g11)) ++ ((c7g12 ++ c7g13) ++ (c7g14 ++ c7g15))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 13)
    (selected : c7mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0)
    (hrange : 1521210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4042200) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=6) (cut:=7) (depth:=0)
    (prefMode:=c7pref) (by decide) c7rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c7g0ok c7g1ok) (goodAppend c7g2ok c7g3ok)) (goodAppend (goodAppend c7g4ok c7g5ok) (goodAppend c7g6ok c7g7ok))) (goodAppend (goodAppend (goodAppend c7g8ok c7g9ok) (goodAppend c7g10ok c7g11ok)) (goodAppend (goodAppend c7g12ok c7g13ok) (goodAppend c7g14ok c7g15ok)))) hp hl selected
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
def c8pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (1521210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4042200))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(2885120,[]),(2983424,[]),(2897408,[]),(2995712,[]),(3065344,[(1,0x7,0x47e20c2a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(2687104,[]),(2785408,[]),(2629760,[]),(2769024,[]),(2622592,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(2704512,[]),(2802816,[(1,0x7,0x1b810dea)]),(2688640,[]),(2786944,[(1,0x7,0x309ea1c8282a)]),(2631296,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(2958976,[]),(2729600,[]),(3057280,[(1,0x7,0x621af1f7360688722)]),(2700928,[]),(2799232,[(1,0x7,0x10db042be8d41d2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(2901632,[(1,0x7,0x2303222)]),(2999936,[(1,0x7,0x1000c83e0d3a)]),(2770560,[(1,0x7,0x43cb600db6013578a)]),(3162120,[]),(2540040,[(1,0x7,0x67308d81370c03975a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(3048968,[(1,0x7,0x236c4468e)]),(2921992,[]),(3061256,[(1,0x7,0x9ea8dca)]),(2934280,[(1,0x7,0x80179fc46818a)]),(3032584,[(1,0x7,0xb54c0320f218107fb086)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(2539592,[(1,0x7,0x132100285f86)]),(2917960,[]),(2889288,[]),(2987592,[]),(2930248,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(2901576,[(1,0x7,0xc3a10dda)]),(2999880,[(1,0x7,0x1b7c4ef3b504e)]),(2541128,[(4,0x4310,0x26d4040149aa1c76e102b36f0d899c3b0e64b507dd1aa),(1,0x5,0x331e4374c9ab6c42)]),(2654344,[]),(2625672,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(2695304,[]),(2793608,[(1,0x7,0x61d9b282a)]),(2637960,[(1,0x7,0xc16f784104212)]),(2622088,[]),(2691720,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List ExplicitEntry := [(2790024,[(1,0x7,0xc09b04fd9c82a)]),(2663048,[]),(2531976,[(1,0x7,0xd910964306)]),(3162760,[(1,0x7,0x1cc6c575062800f27f26)]),(2704008,[(1,0x7,0x436c17870126b90b6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
abbrev c8g10 : List ExplicitEntry := [(2802312,[(4,0x4210,0x34d7040241356e884db7060761e405c7fce03b4b4136de269074d82),(1,0x5,0x1b6f56c59c34e6)]),(2688136,[]),(2786440,[(1,0x7,0xa109026)]),(2659464,[]),(2630792,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g10ok : ∀ e ∈ c8g10, c8valid e = true := c8good c8g10
abbrev c8g11 : List ExplicitEntry := [(2671752,[(1,0x7,0x40ccb4d36357efb26)]),(2770056,[(1,0x7,0x2662026ada2a)]),(2540680,[(4,0x4210,0x14322086d530871fb230faf69ac80ed9e400db0e02ed0532851463982),(1,0x5,0x20a72006c09ab9056)]),(2885256,[(1,0x7,0xa27fbc3202)]),(2655880,[(1,0x7,0xcc011402)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g11ok : ∀ e ∈ c8g11, c8valid e = true := c8good c8g11
abbrev c8g12 : List ExplicitEntry := [(2983560,[(1,0x7,0x128fa3930d8a)]),(2627208,[(1,0x7,0x1006d3cc006dea)]),(2954888,[(1,0x7,0x60078dfa63fe57dba)]),(2725512,[(1,0x7,0x80578d428a0d92)]),(3053192,[(4,0x3210,0xdba66c13033dbd89b0232e80cd9a16de8c46f19b6e9a826),(1,0x5,0x10748682c2a5e1405a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g12ok : ∀ e ∈ c8g12, c8valid e = true := c8good c8g12
abbrev c8g13 : List ExplicitEntry := [(2926216,[(1,0x7,0x2c0cd6db2)]),(2696840,[(1,0x7,0x1b702113a0a)]),(2795144,[(4,0x3210,0xc4cde846c950db6ec50a4ce80090197cf6e9b6cd410afc80a),(1,0x5,0x136ec21ba)]),(2897544,[(1,0x7,0x201667b635822)]),(2668168,[(1,0x7,0xab3e8b146fa1a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g13ok : ∀ e ∈ c8g13, c8valid e = true := c8good c8g13
abbrev c8g14 : List ExplicitEntry := [(2995848,[(1,0x7,0x115b468edba)]),(2537096,[(4,0x3210,0x60204f646263ba329be4503066db537e90389fbd0d79d6026),(1,0x5,0x137421b06)]),(2639496,[(4,0x3210,0x3f1ce437afa319b6f84a5e181698150344082322e53d0db04c1c852),(1,0x4,0xc152f412011aba42)]),(2967176,[(4,0x3210,0x62f09b06202b07f20a463136c98a9d390b0c479b2082c0ebdff91b00d56f26),(1,0x4,0xd9a8db36)]),(2737800,[(4,0x3210,0x1b7061912ba392072fb4510c0d9b90443068c804c2cc3c407fa6da3212),(1,0x4,0x302d43c809b6d8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g14ok : ∀ e ∈ c8g14, c8valid e = true := c8good c8g14
abbrev c8g15 : List ExplicitEntry := [(3065480,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g15ok : ∀ e ∈ c8g15, c8valid e = true := c8good c8g15
set_option maxRecDepth 50000 in
def c8rows : List ExplicitEntry := ((((c8g0 ++ c8g1) ++ (c8g2 ++ c8g3)) ++ ((c8g4 ++ c8g5) ++ (c8g6 ++ c8g7))) ++ (((c8g8 ++ c8g9) ++ (c8g10 ++ c8g11)) ++ ((c8g12 ++ c8g13) ++ (c8g14 ++ c8g15))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 15)
    (selected : c8mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0)
    (hrange : 1521210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4042200) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=7) (cut:=7) (depth:=1)
    (prefMode:=c8pref) (by decide) c8rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c8g0ok c8g1ok) (goodAppend c8g2ok c8g3ok)) (goodAppend (goodAppend c8g4ok c8g5ok) (goodAppend c8g6ok c8g7ok))) (goodAppend (goodAppend (goodAppend c8g8ok c8g9ok) (goodAppend c8g10ok c8g11ok)) (goodAppend (goodAppend c8g12ok c8g13ok) (goodAppend c8g14ok c8g15ok)))) hp hl selected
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
def c9pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (1521210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4042200))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(2885120,[]),(2983424,[]),(2897408,[]),(2995712,[]),(3065344,[(4,0x85848380,0x179ec3e28be860e21b26d80e09d8d4c05db92009b6d591a1c6db2),(4,0x57473707,0x4daa0527fb00029ffa26d9779a83e818e23f7f37a02c4fd9803a79840e46c536c05cba10e4ab00a127456),(1,0x77,0xc7029d144cfda316)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(2687104,[]),(2785408,[(1,0x87,0x69a182f1b416)]),(2629760,[]),(2769024,[(1,0x87,0x18601849800115690902360e)]),(2622592,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(2704512,[(1,0x87,0x286dc040fe027ec3d9e)]),(2802816,[(4,0x85848280,0x18e727240450d34e501596c01b647436ee4d8050ede46dea6000562ff06df2),(4,0x57472707,0xd800ef3dcd9a644500407b18f36db9b6c1305f4b4036c1b84be06),(1,0x77,0xc01200798c002d95fa2)]),(2688640,[(1,0x87,0xc19278176657c4cbdbb8012deec6)]),(2786944,[(4,0x85838280,0x20048bc000266f25b6001bc7926c36cf30007a1e3100a83b9eab6c02ccd15a3600eedfc6743673c1fe856c4e19edda),(4,0x57372707,0x9b68a3002fdf153621ae8d29b768faf600fd1840dd196024c099cf466789019732),(1,0x77,0x36db62203e006b4678a)]),(2631296,[(1,0x87,0xd91c4a719d4c68390d92)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(2958976,[(1,0x87,0x21b910d5787600175db04e)]),(2729600,[(1,0x87,0x6c069f47f26db2)]),(3057280,[(4,0x85838280,0xc1ccde4083346ca012e341200a17c0026b7bb740c6b2c69ec6087fc008159e288da91aa),(4,0x57372707,0x18619f801349fcdb21c9d1130df90ff000947f47db0857f4a849ec00665c6880509a3432501982a),(1,0x77,0x9834f54bc03527400648a7d2)]),(2700928,[(1,0x87,0x43606f65d86dba)]),(2799232,[(4,0x85838280,0x6c002923e6f405dffcf05b003877b836dab187230ef2f61c8c41d8602282fda),(4,0x57372707,0x230634f8002d3ef30c01ae7fe524bce00a75f22c2037a93f4334c116f800a67de583b45507386c3e4192),(1,0x77,0x6c010079f06db16)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(2901632,[(4,0x84838280,0xee79a9a063ff08d3136c0010b1e464069ae7334d808ad8f858170fe64e206d0ef646dbe6),(4,0x47372707,0x3047fed536e130395bac0e8db08ede70a2346059dce240cd28010127e83f5b0de2),(1,0x77,0x3058c96a1060d4cec0a)]),(2999936,[(4,0x84838280,0x6db902f6ef6318300051d7988bbd42a401522af9528f80ec3c8374400b3cbfb0810152ff66),(4,0x47372707,0x1b6cdb06a6721bb16008115079908153800903583126dd286473375024db72d81247dc2),(1,0x77,0xd80049def4c083dfda2)]),(2770560,[(4,0x84838280,0x1305070f3036db649b6ddb60092f3f944009aef64733d801bee828316f2988000220fba),(4,0x47372707,0x36005a8f010041b90f1f3664db066db26d8398248f800410fa300b97d9a),(1,0x77,0x81b6c48c01235f26)]),(3162120,[(1,0x87,0x36887a5ea28280d23ce56)]),(2540040,[(4,0x85848180,0x36d895768dfa6d8b3f5ca184cfa83036c6a77fa1230068b1fa4db26),(4,0x57471707,0x11194383986a003b9af548c00bddec1b939aa23603636025c6604c8d86b0a3a8c0229732),(1,0x77,0x36013dc5e623003a6f82)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(3048968,[(4,0x85838180,0x436ec347e800251f7490054cee36da244fc000e4be8583e616cdb6af401274f12),(4,0x57371707,0x36e962b8ae002a178dcdb94801eddd6f369c7d9ef180084ef7447a557cd82),(1,0x77,0x50c48a18a)]),(2921992,[(1,0x87,0x6031680f80fd70a)]),(3061256,[(4,0x85838180,0x1b6e45004e0bce124fb803fdc46d53611ba5ed109b8db4048b036c50dfa),(4,0x57371707,0x906d04eff98a20338033ce730247e722625a1d04d3db01fe236a30db56),(1,0x77,0x4034eea3680a0a8722)]),(2934280,[(4,0x84838180,0x4dba6d8134cf626db000a8bf234cdf10d91b4544f9e2602ccb7a3a4193e),(4,0x47371707,0x31014bd4c8bfdc89600a52780906db64d0007e39160b9938d2c0806f817c062a89980a),(1,0x77,0x6db0cfcbe05c092aef4a)]),(3032584,[(4,0x84838180,0x40309701b6c0207be59b901cd7c1ce204696009c7d49b00de8ffa469cc184291577a056707f12),(4,0x47371707,0x96fd800bb74e4b944bbfe76d886c380043fb0e9816dfdb1b60792f853603119840c52c6c12),(1,0x77,0x11b641a69edb2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(2539592,[(4,0x85848180,0x137450024d7a83390204f001b1792cbba83a607290d20b6316da8429b0128cfc1460a6855a812),(4,0x57471707,0x86c440085dfc4421086298eb2f21ca637f8c684cd0d680f481c5000a187ca),(1,0x77,0x1a624600e62f8a)]),(2917960,[(1,0x87,0x600549f236037df5056)]),(2889288,[(1,0x87,0xa3073948001157a2)]),(2987592,[(1,0x87,0x2001883cc8406)]),(2930248,[(1,0x87,0xec361a086009b3ff6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(2901576,[(4,0x84838180,0x6c5d2b7a056dda18bf9bd2b2e60cd9a82c61061808334449b88e1a2a),(4,0x47371707,0x1407d77a82264f4d910144008cbea9332872cc3fbd6a086d92),(1,0x77,0x6db74a6006)]),(2999880,[(4,0x84838180,0x80263d1421b666dbb5b4aa17a1d52010411530407a83b1182),(4,0x47371707,0x602e8d0c807d4192a1b0e5ab68c0b57a1aa640c09f36d2861ba9b732293f40a),(1,0x77,0x200260f6234476192)]),(2541128,[(4,0x40301000,0x36d80409b163071a80256d5b0e61a4ef6ccdb736fd236ec56ef356),(4,0x31110150,0x200572f6c4ed99a016792c872981837b1081f50a4c1ed7208506d8a),(4,0x13035141,0x36f101547b68943018bf742683a676f80245d00db7cf30c5033e43006f1d852),(4,0x4534333,0x59a68cd4283a5a502627e7c864c681f290c7b9741260222f6ce61c2),(4,0x54443414,0xdb682c14f980df3a4ac0f53d0ccdb8080fa0d41598d8530d8d740a),(4,0x45351505,0x10ef0304032b11e425203eeb42236492d1cdd240a54be8a6221fd60a6bc9e502a),(1,0x55,0xdb6e5b139b2)]),(2654344,[(1,0x87,0x636b9c0106df43401446d00a)]),(2625672,[(1,0x87,0x80172e602db6ede)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(2695304,[(1,0x87,0x306de9b6d92)]),(2793608,[(4,0x85828180,0x4fbd41c7e3282936247f9d80986f536c68a334a2119a9bd5b70e),(4,0x57271707,0x8267ef2831681b1460c01fdebc09bbccbb17d439d80b2db08936a9b01c3b476),(1,0x77,0x8063d7bd230b4ef416)]),(2637960,[(4,0x84828180,0xd807d55f72324c0856780073af230715741adb64d924028f7b6c687a8c1a356),(4,0x47271707,0x60800c08785a132378a280e88f6828c47c04d272006306e9b6dc36d8a),(1,0x77,0x50dc406129ca0c6)]),(2622088,[(1,0x87,0x425de0120fa25810dae866)]),(2691720,[(1,0x87,0x1816f9b83182edfb06)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List ExplicitEntry := [(2790024,[(4,0x85828180,0x3030bc90185070cdb0027d7e8d9fae9b4169805921ea806e3c0025ed294c02b41fa4204852),(4,0x57271707,0xa00091df4dd021eee347421b6c230e8da2a180c7cff2db7891b32f1cd2db018635036),(1,0x77,0x100fa3fa6885056)]),(2663048,[(1,0x87,0xdb662009397fce)]),(2531976,[(4,0x85828180,0xc150b4a40267f74990e2a7d1b9314db6fd6c6699f4e4977a83530faef21a2),(4,0x57271707,0x11204660f3e8b5260b600a95f04db9236a877e64347b6026f7dea),(1,0x77,0xc04a035054de2)]),(3162760,[(4,0x84828180,0x6c6d025e408db14db6c92864d8003f1f0c8c3b003b18cc51c6007d3d80a482a),(4,0x47271707,0x2181b307b90c215fb070920736e6a39cdb70ea03327083920128fd22f83a362e),(1,0x77,0x18e5679eac1c69b426)]),(2704008,[(4,0x84828180,0x18301f9ee80586000b93d5330046a0d203b0f68981baff43331cd0c2011400047479a),(4,0x47271707,0x30d8c0507081cdb542dbe1052dbc4d80b91e8b3600607fe91400821a),(1,0x77,0x200a2fda3b6dba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
abbrev c9g10 : List ExplicitEntry := [(2802312,[(4,0x40201000,0xc7393b0e405540ff536000e13e198463720c8802c8fb923459dbf74b4db66500fd980341e86ce),(4,0x21110150,0x2601427db8bc8b00839ea08936c4dea0abb460609c361536c45f7ec4cc52),(4,0x12025141,0x236e26a4c005bfe8900795cec199b76f6993c4606db2),(4,0x4524222,0x80e575a41a03fc839086db88c54c01a35ee4287f384ce3d024daa),(4,0x54442414,0x186c0db24db6d088b4481246fd900de60900aafbcd800227fb6),(4,0x45251505,0x8116d2fe3408a6ec00d08d251005087449b609860810c9029003e57f25050dfa8c02410fca),(1,0x55,0x182bbf7c253e800362f6ee)]),(2688136,[(1,0x87,0xdb204ddea1437ef008d3406)]),(2786440,[(4,0x85828180,0x1204081998b9e8248c018f7836db8469c5801db7406db00493e4984920d054201ab01a32),(4,0x57271707,0x601f1be02837acc0445ed5b6d8b1181b6d83c2c1f2181b02fc390b6),(1,0x77,0x1a0f4b07a68b1de00d47992)]),(2659464,[(1,0x87,0x6db686dda)]),(2630792,[(1,0x87,0x9b144d708149b26)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g10ok : ∀ e ∈ c9g10, c9valid e = true := c9good c9g10
abbrev c9g11 : List ExplicitEntry := [(2671752,[(4,0x84828180,0x36db636dbc6a41967c3ec1aa3917c1d4191a629a8629b1f344f9d2),(4,0x47271707,0xa000ded1e88c19a6b0746005ccf92610968246020dd1d3301f3fb704258ee0055ff442),(1,0x77,0x436d0c36d92)]),(2770056,[(4,0x84828180,0xdb62c80989b6fd8601e0045dd0ca401b3600833a388010a74f4c501dc831a4fef4d6),(4,0x47271707,0x1512c031ed05320044023437ba6593a00270fb520cc212e836403c93da98133700131f442),(1,0x77,0x36c0a61e507a)]),(2540680,[(4,0x40201000,0x400260f61007f9b40508f5d0d4256b61bd73080c9cc8db60980fc740200d03f8a),(4,0x21110150,0x26e0cb53f801039a5a6c0a7bd851b649b166bdb043ad3d094097e6800f7721b2),(4,0x12025141,0x1012773e405abd109436e6c0ad9ec130248f20440f95d8029b11c07d20820a6c0a),(4,0x4524222,0x6d14b8e26883f674026b0286e1d06ee81b14d8261068060065bf69b6da9b66e),(4,0x54442414,0x1b0008adeab6029ff41266808593cdcb2a8ee00893d409306032e53e91400b55ee8b201433a22),(4,0x45251505,0x186a9ec3722ece8166c0376e180230c536db1c0f55dcb4d8b8d2dcacc00680f96),(1,0x55,0x30e54482a)]),(2885256,[(4,0x83828180,0x557321c980c2f90e6600481ec4edf36d9196123ac1a943605414ca006),(4,0x37271707,0x16835ae8d42215c22b4462e7be8ecc948503e28081a7c8033690d1297a83a),(1,0x77,0x62bfd3a00b2742802)]),(2655880,[(4,0x83828180,0x364383681b18b6d8a6c079fd0810c9918011ffb286c37282e90980a68fdf1402496a0ce),(4,0x37271707,0xdbe6d198249b9014841d581ac0e91b84db959020265f434190688b6c00659f16),(1,0x77,0x3065e62bd04311c0425a32)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g11ok : ∀ e ∈ c9g11, c9valid e = true := c9good c9g11
abbrev c9g12 : List ExplicitEntry := [(2983560,[(4,0x83828180,0x3017f6d4007e8f6daad85a93a1c800ab5e2989ece8284223d41136004f8be49b86),(4,0x37271707,0x362c203049b65cb89ee518f5e37616cd848834531f05c7b547dac0469a370e2f80685a6a),(1,0x77,0x18066cbf82001d8782)]),(2627208,[(4,0x83828180,0x38868d56db369b4486d9b088ba193434f257b05735850c10e2eaeb022),(4,0x37271707,0x2603d0f38c2df460f5c00188e94cc0a13a3a6ca10b0db60908d4db0038bfe2),(1,0x77,0x254c10968c8d99dd0e41d2)]),(2954888,[(4,0x83828180,0x18965e8c46e769298fc2e5061823a6104a280215f001b1b95db6c9015b300293ca0a36d82),(4,0x37271707,0x60d8060f3d93006adc812db6477a6d0d2c0c08656a0c2843d929d9b004eeff5e),(1,0x77,0xc107baff24812)]),(2725512,[(4,0x83828180,0x140a12b21a58370a7a9b6359dfa242ee68001bdf8236dfa00127df63005c9fe6),(4,0x37271707,0xd3bb92029f3edb167a0a65a839850e1f6091d098b07e8536d924cddb6db96),(1,0x77,0x3be6a808b4ee4182)]),(3053192,[(4,0x30201000,0x5814360266d1d4d82db84d80150bcdcdca21b6430de2),(4,0x21110150,0x18a7c8374818e5800d73a29200c32f2221bb62837040021c7a21b36c0a60b97004a9a0a),(4,0x12025131,0x7cd90902204420e9a9b644dd3692576360c4323d1bd42d4c54b73b1303f6000551f4e),(4,0x3523222,0x2301369d16c4002e64f534c10c1d985581e829851efa00d8024afd2),(4,0x53332313,0x4001927b08c0fd55e07cd802d3bee96c081f3680532801b709b6417ced022),(4,0x35251505,0x183125d24a001a8fb34ee439bc6d9d533ec1260da3ce84308b4da084c2c23cf199a),(1,0x55,0x1be7b073001457e2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g12ok : ∀ e ∈ c9g12, c9valid e = true := c9good c9g12
abbrev c9g13 : List ExplicitEntry := [(2926216,[(4,0x83828180,0xd02adb648a074283379005874f14dbb4a18d101fb1cb4790001d47a2),(4,0x37271707,0x500f5ee9660fa5ca0264c7a837cc6fec02aed425c8dd6015e6e8e7186e96d803247e2),(1,0x77,0x1502531feb00ac100a)]),(2696840,[(4,0x83828180,0x1960e4005f4fe4c2a9675bc39d5f2054c43030d4f80210720ad01cdfb15e3fbab21da),(4,0x37271707,0x60395fb4128f9a052400e33f8246dabcb036e61b688af3ce52300d79faa),(1,0x77,0x182c1299c78001117ba)]),(2795144,[(4,0x30201000,0x1111f4f9da270e20c71d8d862d830f56c60d7236f0dba63074a6d82),(4,0x21110150,0x6c33605a1184afe47a6c16294ed0930732680f44324c2ec119ba0268c9a3a86d1052b9aa),(4,0x12025131,0x9efb00094df84d8a6da91b789a60948b0866476924b46db2),(4,0x3523222,0x36d898176f21a992d83619b0c02dd750d4da8c4db74d8a52f3000874e),(4,0x53332313,0x2020b5a7addb0368f4111530e21b08c3aebdee405936fa0d2a8579002),(4,0x35251505,0x98058e7c1b1445fec72912411ffb743bca158617a40c994aec04f668e982),(1,0x55,0x1001a23e8603eeea10e)]),(2897544,[(4,0x83828180,0xd93e6be8061b44db706092bf47b18304c93a0bb06f2d1019c1907682081323fdb56),(4,0x37271707,0xc19d6c00341d8536d9a6c47fcc005c8f7bb02773ec1e9b606065e6002b0684c506c0c02b7cec4a),(1,0x77,0x60c1f68820a)]),(2668168,[(4,0x83828180,0x36da980a8db906536c0d065ea362ddcbe8e791b000c89e4b4c140201f5044245d1c2),(4,0x37271707,0xc26e9ded18683d048800745ceb6d9bdb749b47100495c20430ae8fa4a),(1,0x77,0xc6d73a83448372e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g13ok : ∀ e ∈ c9g13, c9valid e = true := c9good c9g13
abbrev c9g14 : List ExplicitEntry := [(2995848,[(4,0x83828180,0x1b647f873601b6495f5d40d4c03ca9fa1b7c90045a3e6b06dfa60808c35c3a842),(4,0x37271707,0xc0172741186c536c09b679810b4f212b06d120097c7d5c80443ba22),(1,0x77,0x11810c1cf411b2)]),(2537096,[(4,0x30201000,0x11800510f420227300126b424324d08c1314e62986c17800dc1f3230d593583188cdb6d8a),(4,0x21110150,0xfc3035cd205a3f21ca605c9e0011ebe96035017c26db2236c520023ff706181ad45f76),(4,0x12025131,0x61fc0014c7dde8c011f3e585e7f003ddf176daa90c860e862941d26020a361cc163da02),(4,0x3523222,0x341bf5b05645e8e66db168013f7b5446e98114fc002c7e8148c060deda9098747be),(4,0x53332313,0x1d69f315cdc0188abfcf19d760005b67d2c08c074821062ff6d4dbd6c4aae62b600eb1eae),(4,0x35251505,0x133328733600d0b4836e5087c906db164db636dda),(1,0x55,0x601742f32805b961022)]),(2639496,[(4,0x30201000,0x20cd2f500238570bce84cdb011ca61517f310955e0296a79a10dd28cc1a),(4,0x21110140,0x1be1361936deb326becc014d9858beb64180179fa3101473db41e5ac01f7795e),(4,0x12024131,0x1b6c48c0b670026ae68ca5a741a207c900d982062e478cdb636d82),(4,0x3423222,0x82b84ed011bf47ce600d9b5811a01756a069012d750011b4440008c7dc493b001600ff2),(4,0x43332313,0x1b054c5b02d07730073374e664452c00618d30e0dda6de98a7b7bc446db73a07d5146c1a),(4,0x34241404,0xc25b0dcc08877e8354c0172781b0291be8054d985dbe7ab35eb618066daa),(1,0x44,0xa11f80f4b6a182)]),(2967176,[(4,0x30201000,0xc095ff501198282261449b0c04580aaa3a01186d8db6ccdb6cb0849f2096),(4,0x21110140,0x1001135f92db6c536c543f180475f423930500a85d099b0665ef598011eeec701fe),(4,0x12024131,0xc0d85d086d80110fe26c7ccc7609a18261b60582b20241e8db986db18005fba4a),(4,0x3423222,0x11b66761e6c29831df40246c08c0170278a6df2c01eee84cdb314007266502a),(4,0x43332313,0x132159bc00316fc32803a6b00124e9c600f047bb3089cd42cd8a0a4c435130b992),(4,0x34241404,0x13b302d5d0845de0682db1c8811fe67b936c00ee6fcadb9236c05957fa85c6f0074df7461800ccbfd301fe),(1,0x44,0x4362b232)]),(2737800,[(4,0x30201000,0x16e2d0d04029b60fc8c20446adcf14c05234f650d14db6310b95c812),(4,0x21110140,0x1067cdd8e31d433b9d27761803533f6b401405b414723d8b460740d5619c842),(4,0x12024131,0x5000adafb30b5ffb0488234a680806e7cfb4517cd0411e2ba81a83887b626dba),(4,0x3423222,0x190c5c4d8600229792237822b3400e8bbfd36db75300b051e66d92),(4,0x43332313,0x1b60e39cd1004c19e77ed513e8ec00abdcd8a9b001b17c0d805bdf609b035edd2c4204cd99c842),(4,0x34241404,0x1b0019e3d8d816bbe102a464037091f3980125f90b3e81eaf534b483c89a60804c7f0017cfea),(1,0x44,0x1e22923c20010fac0188ec7a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g14ok : ∀ e ∈ c9g14, c9valid e = true := c9good c9g14
abbrev c9g15 : List ExplicitEntry := [(3065480,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g15ok : ∀ e ∈ c9g15, c9valid e = true := c9good c9g15
set_option maxRecDepth 50000 in
def c9rows : List ExplicitEntry := ((((c9g0 ++ c9g1) ++ (c9g2 ++ c9g3)) ++ ((c9g4 ++ c9g5) ++ (c9g6 ++ c9g7))) ++ (((c9g8 ++ c9g9) ++ (c9g10 ++ c9g11)) ++ ((c9g12 ++ c9g13) ++ (c9g14 ++ c9g15))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 17)
    (selected : c9mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0)
    (hrange : 1521210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4042200) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=8) (cut:=7) (depth:=2)
    (prefMode:=c9pref) (by decide) c9rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c9g0ok c9g1ok) (goodAppend c9g2ok c9g3ok)) (goodAppend (goodAppend c9g4ok c9g5ok) (goodAppend c9g6ok c9g7ok))) (goodAppend (goodAppend (goodAppend c9g8ok c9g9ok) (goodAppend c9g10ok c9g11ok)) (goodAppend (goodAppend c9g12ok c9g13ok) (goodAppend c9g14ok c9g15ok)))) hp hl selected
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
def c10pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (1521210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4042200))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(2885120,[(1,0x987,0x892f002327fcc60d92)]),(2983424,[(1,0x987,0x988cf3de0c963600019eda87a)]),(2897408,[(1,0x987,0xa01ed158000320d282d97002ae33d8a)]),(2995712,[(1,0x987,0x2008cbe0006b3fba30878d1d2)]),(3065344,[(4,0x950940930900,0x1418045ecf6cb80093b9ca80addc0043c6a06d8001a57e93a192edd000082f7f56db04d07f3a2dc81dd83dc1b60259dfa22),(4,0x580480380080,0x460071dec288f3e8600cbf83f4c900185f6fd933fb9005a74fb7e9b6d844f40000b93f24128fe0063a1f8b3da977af50058f6798004cfa6a),(4,0x943933903880,0xd82c59800a0dca01360fefd00000413f64db036c0005d1f2a6db4791b6091b002f7bf99300002177ca),(4,0x483383083953,0x1026376000af390c981b863000586e82b6063666ee00034af840646dd24751a00007caf34180f00285d21c46d0db6db26),(4,0x934904883583,0x1000be7d066b3b1ca0d42c6f000783cfed0c4720002a30f24a0004b1ec8d808576ff0e5836d911a3d9ba12),(4,0x384084954944,0x26c1409ebf90c3098000dd2bd53602c3de8c1000efaff36a0100fa3143004118ff4440334eda286003c71ed8a),(4,0x905884584484,0x6c0bb4df5e66dbc73187df988c040a6347eecdb664009fbd8fd390400003e5789a31a93edaa),(4,0x85955945935,0x141c1c0f371e8061800bbf98000d5c6a1e6d9855201ea58d01a0016d0ff9955f36dc2cd916c002a06a0df3e),(4,0x885585485385,0x36db762192e00037f1fcb1008b7f33d0817b422792937c6c00a17deb185061b233fec1a11ef8023e740a),(4,0x507407307007,0x1b6000268fbc486504f000709840090000b57db130767af76900120fd5fcee04591d801755cd114d8d0e629d0890c0de3b8001cb2f44a),(4,0x437337037707,0x205ad6c87ea1133e6c9b6d936c33e1ef42288c4506000fb7000043fe08408210564696fb0ee37dbc6),(4,0x347047737537,0x46dc1b60142bbcf279b6c000d79e2610096b11cf9994c8ea00001a27d16c002f2edf89b08c57e82501855e006d96c62),(4,0x57747547447,0x1838e7db646906f229ca0059036d42f3f005281d81221847a4e0010f4e8247f4c03dff43e446c038e774c4c3ca2fa1aa),(4,0x757557457357,0x6d803197c000120be08e1c0393c001576a1ae69bb362ce075665e408dba3d8321910b68d92),(4,0x577477377077,0x36d83b2a9da0034c00051c7eb98944fe00083cf34db74db6c00046a3d413af80be47e8a45ea300510d189b001293da2),(1,0x777,0x2009286aff2500085cf80009137ba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(2687104,[(1,0x987,0x2810107bb96d8670f7346)]),(2785408,[(4,0x907985982980,0x52238005c42f602304fb95a87a4602f43b0000428e25476d000a7ba3be6c0cadc0016b7518600c8ad294d8001cc1fa728122),(4,0x87977957927,0x46c0005197e6b6d8d738b0004d2fc4e7047a341ebb0c01177b0017e3afcb28364616ed800bb789200589661846dea),(4,0x887787587287,0x28360a1a24a712c0fc3773361752d191a0001feff72400006adf86dea6c084bdb60b68d9a5b184f22)]),(2629760,[(1,0x987,0xa210dbdc000c56e250cd424f982)]),(2769024,[(4,0x907984982980,0x6ca3b75afd646d8246d8d813a7ea7f210005cf09fe7cd6870006ab7fa904dd0fc00032de7307bfd1ca),(4,0x87977947927,0x120c011f0d7d320c000fd7b3275d40013560008ab48040c05993c000306e27361abdf9e9b6c000118dfe908361b4621217d0946c12e563a0a),(4,0x887787487287,0x60892f800a4177c5c40031ef64921dd0004124f5403e860026a6a0fd9b61b2e1fdbef236106f803901ee541efa739b0058fa1a)]),(2622592,[(1,0x987,0x6d80047f3e04092e9c9fc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(2704512,[(4,0x907984982980,0x26dbb5a00003d6fe350587d2e504fde002aef6ac7f79c33754e00022174d68030be76a022ae6d55541d1be6),(4,0x87977947927,0x8d8c0bd370d086c07e467a12001e359e62836a9b00cf834a36008aed8f66d060035e07f523f6),(4,0x887787487287,0x1832478000e8bc5b647417003aa1b9113bbec017b77dd2c0611be000085bd92c1b766d856b59c0001a7b8dd310d9f0e80863c20cce26)]),(2802816,[(4,0x950940920900,0x20ace7220447585f17f3011c3f21b6e11800241f7ac301b4ff3266d8000d8be49d2),(4,0x580480280080,0x4c00f36e55b60006144fa6db0a704f2f0280071ff8d100300f308236da3f8c000a9b7c9b6d9a),(4,0x942922902880,0x2300b3f281f8a4160116f840d98de5cc1887e85a8c02d3d1922ee7804c7700025dee12d3009e95e46db600e6b49eae),(4,0x482282082952,0x800346dec6db09aebf9926c7262700071cf1aa62b4769b600a85d8b1b40b21b26468b31a7c00d08e26),(4,0x924904882582,0x1b24610ba00ed5a00308f00041aef74db1ced8fa13049eef5a9b6d800015cbf8906c00b1287e3500e71d83642567457e),(4,0x284084954944,0x6029d78001e5395360001da2f0480c091d681964d41a384300001127b9b0003c17c536dba4800ffc7b06),(4,0x905884584484,0xdb2064221898287c688dbd2801fed0007cfc7fd9b016c0600018af11804cdc86088600fde98ff140504b14ca0712),(4,0x85955945925,0xa00833ed80004bf7b0400839f000122fa24c14951e00006a3c8a67d1b709b6c003226000067fe221b6de2603635e869192),(4,0x885585485285,0x40056947d1b13f3b1ec12d06d01bf7139020029ab80011f1e8590331d57001ad0e326c0099bdb649b1899330000f67c8600b6cf66e),(4,0x507407207007,0x9a627e720021eee0000cbbceb0e7ee8c0001553dc982c37c001f0fc89eaba1f9ce6adc8ac207665bcd90595a8386),(4,0x427227027707,0x36d6b73d800183eed5b6002f5d7cdcd827e1a7e86258f6869b6c009ba3fe3da70a2da4a6dcac072b9fde2),(4,0x247047727527,0x402d6f6c9886c19b608d7cf43a36135218af9664c78026a779003d6e000935a52612bf9a91b0bc57d68ae),(4,0x57747547447,0xd80f6618000455c26c0119ad9f892c73051aafcedb624fabb77006624bf9078a1b1d22bf00015ccd8561e7f3000212bfc2d804a93ff6),(4,0x757557457257,0xc0ac8bd020052417e26d801fc97e86d82654fd0cd4c11008f43440e3b80118746ce603bce874a00153dfaa),(4,0x577477277077,0x5000eb1385d805c53faa6c00992e9e06d80021e3c1a6db1cf3dc002b3ae8ab6e86c6bab3ffd28935b0db148dea),(1,0x777,0xa1b60000a5bf14d800eb17c5e)]),(2688640,[(4,0x907983982980,0x8800062cf9a28346619f5c0042da328022accf14db1fa06a176a60000e4fdd309a3c000df91f4480906e16),(4,0x87977937927,0xc01231ee1b030cfc009740fdb08600fe147f1180002a7c7d96db468ab80007d0fed23608d06ddf3361c7efedd2),(4,0x887787387287,0x2fab0818aca7abd192a449eb21b010000269beccd84573de0001127f5074af6c000156be091ff3000123bc4500ab778093e3a3f5e)]),(2786944,[(4,0x950930920900,0x1a0ed77300016672086004c619fcf9b428f9fa002fb9fbc4a001d003c443000f60f14c1127800ae7d0d88053818001ae712),(4,0x580380280080,0x6329560053dbb1e2800494d8fe510d806ae7b7a9b7a9b6d45e470006b6f4f3085dd06c8c0003967926016843f92),(4,0x932922902880,0x6127da3b36070cb919320315e7f81b6c001079e4924b981f4646d04db7894000ee2c0002d7bc85a9d804c578000302f42),(4,0x382282082952,0x361288f73c4d0b9823b3e000e38f5adb147d97a126d80012b3e26d800073cfb261ec8c00fc2d316c007a69f0e),(4,0x923903882582,0x6d5f62f28000007ebf443000de38f148126cd885860473fd8a4604459e00083785db60001ddbc59b00663c7fa941b8074f800221e06),(4,0x283083953933,0x10054bf68400048a7c2183000213fd0861f0bab21da684acb4e7aa80031b7b1640c6cbec04310474289eed6),(4,0x905883583383,0x360dfba183623b8e689b6d99b023346103422c0071fcd9a4159ff007b6f780a2f46d54da75a64ec6ac0de3fdb76),(4,0x85955935925,0x203bb260002f7711c1b6d8264001f000427ee9b4e4c5e94dd009c001ce9a41a210d9b21ba),(4,0x885585385285,0x1143c643616d75f9d26e2254a1e45919f3628c36d4c0369f6de3c28002b111e4db6dea),(4,0x507307207007,0x3ac7b0046e5f31fac86c150db63a6da3a5b6dd36d854185e6c46db39b0297e1e22bc6036ce8007f752fc6),(4,0x327227027707,0x6089f1cc0029cf28000010afe0cd833c63f308285a18fb856d811ec9c04d908002fcaf73057074a),(4,0x237037727527,0x218fc300144be71cdf424cf1b404d83a36798082d9e6f110c012227000028dff080574dd0c5980127dee42c2bdb26),(4,0x57737537337,0x102bb00051763f46c0e39f669b04e319c793119bec00d6171e29803156fc58c000027c1e6e6d8e0ccedf691b164a3d816),(4,0x757557357257,0x136de843600042ff729b612762e8b363a937081e3d436000c93c58ca7f4344843ddc009eae530e9b74326),(4,0x577377277077,0x1286e8e600bb3ed1888057d9e00024479932193f412d5e8b14c0215bc4cb3a321ab36002bcf9bb60175be96),(1,0x777,0x6f5f3064606f526d92)]),(2631296,[(4,0x907983982980,0x6c79e15d1bade56cd5cf936dbf4a0c0019919fae4600c1ba1b2d8030ff00001bc7ba619d79b74a1b6001f86000110fa2),(4,0x87977937927,0x234019c35ed200058df64c2583db00057b6f8adb000d8180001e37b2640001847b11a31b6c0079b9e94c471f856c04e1f62),(4,0x887787387287,0x6db170c55e87ab6c000ea3c1303bafdb436d9833d87c29b08015ede9b003bd8ff31fe7a003a3df24cdae6001f7efba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(2958976,[(4,0x907983982980,0x36c00b93afd30187dfa51286b3a09f70410d90ac22033026236cb6aba9f000763f7d19b6001dcfb1b001814fb6),(4,0x87977937927,0xd800455f08a37c0225b9068c7ced803aeb8000338f624dbb00409a3e5340a57cc9e80dc498000d8dd14a13a560037dc87a6078bd0000163f82),(4,0x887787387287,0x1b600156a7d8e97c11bbfb062c9b0000a37edb6d939b0161cf205defb66b2ea3e7e46db2)]),(2729600,[(4,0x907983982980,0x160f587e872204d1bf4a1b7660eb4e04db046a9e000c1bbf230d706297a92360734f5d2d1b0068dc7b2),(4,0x87977937927,0x81db6c356db6c52000887c5340003ad5e69b815651c000452ec3026af6ecb20600bab21b08c069ae000893d016),(4,0x887787387287,0xc44380005adec9a020a33db9536c001357de4b607d2720d8240007acfc1180d387ff49b0192fb000089bc40ca7a0005f96fb2)]),(3057280,[(4,0x950930920900,0x1b6025eef7c4436ca3d8dde744605722b3d59e18a1e60004bb5c89b3b78e00737fa19e3b6f001353db8460005dbedbbf6c000da7f56),(4,0x580380280080,0x4c0b03d8b1004705cc98f5be6042344dcc254cdba109b86db6876e2af8c400e8696782),(4,0x932922902880,0x224b172bd6c39b6002fdef87321b799c686ce73f9d21000224f0360266f300008e1e54c13ff3170c2f21b2),(4,0x382282082952,0xa0db002eaf64b040458003cee548d800b5bd926db66cbe1b6c426db6c3709739819d0c762efe373682132b8002d3f49442dcdf2),(4,0x923903882582,0x8d800adffd48a1bb7cc4a7f6e560a21b4a66041cea0d145ad808886c3a23086dab81378486f58000d70f4a),(4,0x283083953933,0x1811def61bc36010a6d3f190265bc00109ff2c36ca37ff9c0931140c00509e00029cffb4685b0c1b6dea),(4,0x905883583383,0x61226d5806076a0c96d803b887a3461425b1e4099b600281fed506f2d1aaa1b230376fbe6),(4,0x85955935925,0xa1a4a44f30210c002a23fb330713e0a668ccff14eb20268af0ffba8a1117a1d9b6131fe74c201ba87980ac0251a60012fa75a),(4,0x885585385285,0x1b0c7abf27cb6dba460002c9f724d1409aee6ab40003c30f77c4301b3b8003e6d8051b00dffed9e),(4,0x507307207007,0xc62d54ef7a30c014d14fa79a8000f67fe480049439eec23e6c0006f3bff118246c95f0f99bd80088c7ca),(4,0x327227027707,0x10247980122ec0390dbc6980590d1f050c5c46c5b6c292e58002bd4e67b60c5f61f180acb400001667aa),(4,0x237037727527,0x236000e88ef20802fc9f0000c60d895430000fefd946e6042f5114fc6988667db36db314da747a6822bdf1ce5680a428f4c6),(4,0x57737537337,0x1008835e136037922afd48c813033cbe70206f98a00030507cd80389fb74c87d700939c868601726c5a),(4,0x757557357257,0x186db16630749808f4bc000aa57fcb006b1fdb6df23c9f00c1b0004ebcccc300e3ddaf166c01e355ee5e46dc2),(4,0x577377277077,0x46001c43cd436c110c07b264799b60babf15f54aa3400c0b98030157f98536d8d789f7010202ea91da812),(1,0x777,0x6c0d182db017f9e610e)]),(2700928,[(4,0x907983982980,0xa00017cbe4da8641036000255fe1cdb873300025e2fc94445a37478c9b600099f3fe5b4050fc30000d3da0a),(4,0x87977937927,0xdb626c225341c8c18aec3669b0d39009f894000a301e6207f602aacf8001445d8cd803cdd8000b0ae2764dbb0d82),(4,0x887787387287,0x757a3d6c01307fd4d8093e8ffe1b0b4c0780001d477a4011e5478b236c93600b6fd83850844f1f9e2)]),(2799232,[(4,0x950930920900,0xd8535ddcba064eb3e1cf9903de80035c3fa5b01a96e7b14c1dfaf0005cdf336008ebf00013a6faa1e2f803dfefd8adb2095de00097d9c6e),(4,0x580380280080,0x500035a7ba6a13361bf701acd77b936c000783fdd10d800055af936c00a12700002edf54d8010a3a9f6c1b1b00482e66),(4,0x932922902880,0x8600d6ae14c86934dc2c3f5e00d1ba7780293f014f437e240495d1903f5ec0f79ee14e2d60db507a3560c01387c83a),(4,0x382282082952,0x1620ca060000e1ef1660012c4faa81c2da82a24ef6421c85b81b88d8011a7de6054cbdb14d8033b41e46c2fa0d1a32),(4,0x923903882582,0x13284d1388dabe05400e5de002c7fef04430dab71adb3b98b00074fdcd36000610f88c3002717e59b6dcd9978139ba),(4,0x283083953933,0x4c095ccff56c4c4f481cab06000136ef65183ef2ec00010ff02600ed18001c4ec51b60006593e4c40356d80000935fec80250273e4e),(4,0x905883583383,0x6d8001a32bc030304ff9ef8536000f9fdea81ac1640000e22f1489bb340001f01ea880baec00713c8b0d80001b67f2),(4,0x85955935925,0x141800905f4a891e00f4660000bb9c8c50048bedb522868cc2aa7b000e1a9fcb6c0463eed88600345bc562db5c0004a4f16),(4,0x885585385285,0x906db6000075bf620001cf7f866bc414e003dfbf1f48682d54ff2070b08000c8fd1fa603167ec921b000019e79a),(4,0x507307207007,0x18594bd0000207cf20e6f470d40407f004c9dfb3600017278a9c04000389f820184d800261b89268626b1f802128af06),(4,0x327227027707,0x400e1cb00025e5e07c3fbc01f7b73aa1876908f952002ab1f78e6c770b4e8e33de033fd86c981011540081f71a),(4,0x237037727527,0x6ec3010fdc2a83020cf539b6c000427de2668b1940d536c02d0932800da8060e8b7dac3afbd044acec3475805eef722),(4,0x57737537337,0x238660d80000bcfd84006aa3000165bef4c7c50c003b9d30c8dda8006bd6f07384c590be80002d0ff36db22b7df5a),(4,0x757557357257,0x1367a0004db79b236e18860201c7bdc9b6db44c1851e6c8c00dbdd29806c17b00003827e9b219060d2eea6),(4,0x577377277077,0xce0d8c24e3002376000149f1b32010ea6b80db00044ff0940958b004fce43610dbc49b348d9a),(1,0x777,0x10351da000291ffd97407a75e8da2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(2901632,[(4,0x940930920900,0x3600892d8000140f8902fd360018b9cc98074bdd825b015718ef4441073a6fe02649b6db2007b3bdb2),(4,0x480380280080,0x21c6d40001f97fc46c49b9b000e2afd0a9e2b66ad501a36d803825be8f36d800048a7c98917f30000b27f8b981df9800925a29886dea),(4,0x932922902880,0x4c2935ba3e86c7a483c000441f34b0003c97bb6d805fffb76920d8136d0e7a0af406146f51857d3ed92),(4,0x382282082942,0x30d154fd000f726000067ffcc74de6c48038c9d0e9e5800941e000611a091b00e17f6260b54c008bfc46c808e74a),(4,0x923903882482,0x8600b79f7f91800da3f4a40f9b70040538cc3775ec00ac9efd938436ad98689b0360b982218001277e2),(4,0x283083943933,0x61ca5d0db568d9593cef4240773a000cc4de0cc002483ddbcd800f13de8840d82adac5f69b60178613f2558e712),(4,0x904883483383,0x8024afcccdb0a02217a3b20025b180002bc789b6d83ca1b148c72bf7460cc465f0030bef5a56),(4,0x84944934924,0x6c01a51d0c4c2709b602579bc260631dec000074fea9857790dba1d47e002b2e72cdb1476c3e8a10d4027d1346c3a),(4,0x884484384284,0x30605416982364db0819998060031f5bbd14b0e005dcc878e60a82b8003c11ca4343a0003c5be49b60061602f151b352b580128e8ea6),(4,0x407307207007,0xc3682e60c498027bfba4c4b1b20013ea9ffe6d831802c63e6450db94436c6db2),(4,0x327227027707,0x50c138f27df63f66a000943bdd88db048c000e3fddc607a00054dfba6d8a4697cd04b6c59000d06fb46),(4,0x237037727427,0x6d824339cff00116de34db60000429f461492780046870a1b1701257853400117bd9b26408fad1e000232fce10d9a),(4,0x47737437337,0x78d331e686a1483304cc14636116cf11e5d1eb8f3ef00419ea6874368042d80ed536008e57311402),(4,0x747447347247,0xd8027becbfcd8001d46bd1237c728bb1c0011f3811529ed80000bcfcd600bcfda283ce4d191b0033c6000245e06),(4,0x477377277077,0x160db32810001b47c55016ce800055dfa8599c0082349e4cd81b27bec54c0010f4f765082ef96f408fe9906c5e13dc89de16),(1,0x777,0x1b0e8d6b981880dc1d1fa)]),(2999936,[(4,0x940930920900,0x6d8bdb0c998c0010eee37cdb780e448e454300fa88e76906013f547aa46556600a535cf5840046fdfc14156e70010c7f32),(4,0x480380280080,0x2602e2bfb37cd0345ac0f43443f1c00100ef05b004f22ef9250db605200cc5b4f82601fe21b0138a7c0a05cbcb27ede),(4,0x932922902880,0x400fe6efcbb9872d67de261820d01dcb45101838c005d5d8a4181e4cdfba086c9835b7cc8e0db341801d277dca),(4,0x382282082942,0x36003369ef128360aa9ee530808e780014d77c8c1575d8e4281b44c08037b1fc09b6d9a010d8b281ba),(4,0x923903882482,0x260a9fd8b4331cfe000704f47a46ca129b3053140fe789a0e024c0027e3d04c00335becc4362100055f38000142fd2),(4,0x283083943933,0x1b004436a78a8c000bc3ef5200d5b22f6612e0086b8fc1e6e15a4a7bbcd802d278936d176befa7391b56),(4,0x904883483383,0xe4f8005737ab04fef6c8e139b64d85a05e1530018aefc4d802677be536da04d5c80000343fb3e),(4,0x84944934924,0x1059178006c178a400c258008c3c2c27ef5047b973770151b02a8e7b12f086c0caeef3002230cb513a53a64fe0ba598417ceb6),(4,0x884484384284,0xc10c9f8004137fc6d909406df61ba200018bff1378cd80166a2feadb019d393f145f3edb30b85ee41914230dca009a82a),(4,0x407307207007,0x18b683d4edb6cf9300b702f436c94d9330160743b4c01fc6600011fbce82b2f6db1bdd5e7772),(4,0x327227027707,0x2801997b930b84e62986c0035d37eac80160700091dda9000dacf55b74915990dbb45b6e8c0001fdf86),(4,0x237037727427,0x32405087324c03dc1c8a46205ff6000126b5094460062b60001fa3c56c034b6000a6fc4d3001de1fc4f7c80035abfaa),(4,0x47737437337,0x80319560001537c66de2a1800470ff0440146346432e771b6f9e503a3607020bd0bcce),(4,0x747447347247,0x26900002a67a2c7549f0a6db8583a7f02625c8f54d8000acbccc10973a4db6a90daa),(4,0x477377277077,0x1b6c8d8bc9cf629b64a64399f7a1928e8ddb0cd7f612c3e9e103666c793aa70a),(1,0x777,0xa000edbd9160001817f8a)]),(2770560,[(4,0x940930920900,0x1b0000a85f910001b17b3628300001aefa8f9b8021f47f2b480005278bed1000f77c000421f9b36c3b8244fea6d80302f5a),(4,0x480380280080,0x303dae6d08db6000655f2cdb000c1bc4800138bf0a606c0075c7f23027a59b02468947c10186fca068e),(4,0x932922902880,0xc032c63f45b25cd8a5001ae7e6066db00048c2fea218023edfa8c327a6042270004e1cab06c5ff579a2),(4,0x382282082942,0x342c807d3bedc1b00053ff97400c75da0623d7cf6c0002a57cd300ed1800497e236db044619ad66e5118a),(4,0x923903882482,0x2860864a1d4828dfe8026dca4d59001bbefb166c0016a7781b6cd234629a3f000466bdde),(4,0x283083943933,0x10d8146efe0000419ca9b36a07e00046372169b00aed4d0c24e3006a3c0001ddfc536d91b6ea87802d8d27ec360045e93d5e),(4,0x904883483383,0x60914f000930178321b6001b0bdaba620cb1c0024fefa540688f8004a5fba63b177b0000649f0e600367eff73173b18013deb9d182c9dc6c3c6),(4,0x84944934924,0x60896f6c1b6000c7b3c12360c8ae9e778eb739108600012f7b80860041b7fec603beae78607c9edda),(4,0x884484384284,0xc4a36c004d272adb6daa6d90847cf3637a5700178c70994003b3f93e4f9b022187dc9b65a6930005ab9812),(4,0x407307207007,0x2319f36002eaef72a5fa00209cff8cdb604724a1f850c00360e3fca8620bde8d3c60d92c614bcc56e6229ba3c0e),(4,0x327227027707,0xdb1f191780003daf7901257d8d4d8039c6f60b92719b8002d3974a236ec8c028ad77c264fb2e0065ffce5408de109fa6),(4,0x237037727427,0xc181258f0886d8682127424691f6003761faad80d8b04bc8d8000318fd198213f000d0fe010c0065f3dd2),(4,0x47737437337,0x46c059a517d9b00f9e8f9b240e40005bab9e46e3c15d68ed0eaf9c2817073a1c80dacf6235ff9e2),(4,0x747447347247,0xca4e6cc81a9fa18a4800049b3cdb03d40000c33f66cdb1ada98e63982a1f3f4b98a8775b307679aa),(4,0x477377277077,0x40647d8343e803246039b2200751e0269e8bc16dbd6660000c873d9360000222f248db9dc00bf67671a),(1,0x777,0x1849c07204019eae0007bba62)]),(3162120,[(4,0x907984981980,0x1b6f5a0c036ee0f8a9b0002dff065896018c3851e9b40039f711043d800bbb1f2a86d477c4ef23d83857cce),(4,0x87977947917,0xdb2b07618001353c89a1c81e0650dab60351d35c61b236dc29c6ed36b91e2aed182),(4,0x887787487187,0x230043cf4900ec3d9a429d1899e4773074c21b52000b436f844acd1b7e46c279649f22)]),(2540040,[(4,0x950940910900,0x4d98fefe8de331830330c5315c0a1721b1b6db72b6e8d044a97fb842),(4,0x580480180080,0x2601fd3d8282010a3984206000725d7f981f6747c97e1d402842e3a5436c0ac01f4c4db043b7746157b800e79782),(4,0x941911901880,0x36c257a9b4336003b47da20105ce67436cbcee000f17a14c099a6efe5b18031830058369f89005675c81a),(4,0x481181081951,0x1b44a30c0014a1c66d20c510d0e68a836003adf3f1984217e001489f5ad8dc433cd434ee4d80089cf45b02486d1aa),(4,0x914904881581,0x980dc82e248dfa980ebed8c5b6d92a1b68b6e110d9dffcdcdb6035a77dce),(4,0x184084954944,0x203d4380028e661e179f00b93a054d351234e6d800443ea990118807623a6e903b4906001974f336de2),(4,0x905884584484,0x500150edf7247f50bd0c9c3d86dfadb7a84001d72f336c000a9bf94da801b167dc218029ef5a),(4,0x85955945915,0x1b6ecdb6f588665d2ac000a57b08b43fcb750b4c004a9c260906600151799936f9317e1ce00027df3a),(4,0x885585485185,0x90091c9f02c1517fc4cc7b2f004fb731b090277b06906db0800d0b99300c57db7100dbb9ffcb01fe),(4,0x507407107007,0x1b6004b1d0230b923001293db933494b41bc4275e00013afa22000176fb06),(4,0x417117017707,0x80015df8b6dd39b009c7ed92db0048ef7a980c89384c25037ed14d804f2fe236c97d821f72),(4,0x147047717517,0x465015400611ed136da2c523ce500b301fde530f0be82a8a4af0a61859d11b10db6db2),(4,0x57747547447,0xda81ae3e6001e88f190048cf000103ec7a18000bd2f45b0002cff94d0004c61e09002b23dcb11b66640001c2792),(4,0x757557457157,0x6c00aefffb1606d8a604d4f686c0c390bf6450bd0db6678178aae54a106675c9e55001ad7c2e),(4,0x577477177077,0x306c2836d510000ed2fc10061ed0fd34d8de047de60729bc00044fb1ab4004a6f666c036d19802),(1,0x777,0x263d1911b6ae)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(3048968,[(4,0x950930910900,0x61a045a8df22045dc832684df160056a9c60a6d36d93360106743d201eb9f72c8055060004d5b0c6dba),(4,0x580380180080,0x11a0cc0f7b126c47296ba111b250ca396ba1d303229a3ba03770049533c58695c86d108aa7d92),(4,0x931911901880,0x21b23123ee000445f6cc36c50436bf68886c56c00251fcd9b7864c04cc05e),(4,0x381181081951,0x630911ba6db33607c70bfda50d98c1b6004d0f8b3047fa36ea1a3f64ee1022),(4,0x913903881581,0xc2c7d1b11013b08e7da4c0014b7ec66001111ef64f2ace5d46c2a1193f729b009ffdc0c3e6),(4,0x183083953933,0xc0443e0003e9f108d360003087f1c6b260340760aceb21d250db43405e106ec253661b9b00240bfd92),(4,0x905883583383,0x10020d27c4c0ea1d7f6a9a06c038b4ec79a60fb78941b6051857deb020b9da986ee98003f6ed61127b6dfa),(4,0x85955935915,0x40152f000abb30811b6c9b6c8663e608ca96502282030d8279c0684771a6cd31ddd6ac1b76),(4,0x885585385185,0x10115bf0000cb9e44c161cfaf62c9835864f2a46e19b4c2c3d04c0c7ad894689e86d0d884537a9e56),(4,0x507307107007,0x86a6d800c967c246d739ad73088eaaec004b03b0e4ca0d7c00145ec61b002581e4cabb46f56db06),(4,0x317117017707,0x236e0d82d111fb1cdb388cec0013f9b004a1da3b3a0323ffa1cc0011f3ed740c00ffbed81b9012ceee77a),(4,0x137037717517,0x50c0bfb78002ab3f45b6dda6da1b6c00141bfa9ec7b1546c2980e79e249be36d800706792),(4,0x57737537337,0x5fff324dc2969a774246dbe30d67d418b36db02189f0000a2b9480080e2bcd159190019225f99200053ac00062fd0e),(4,0x757557357157,0x118002bbde68e9f200028afcd01fe9801fa4789a19ad6ed864c11e67b62b4d5600671f03cdb62498b0085b89e),(4,0x577377177077,0xdb6d8c0b309ef3407f98360a6c20206010fdc09824d98005bfcebc7f6677a67bbcd41b03a0023eb07e2),(1,0x777,0xef9c000428f0231ad6c712)]),(2921992,[(4,0x907983981980,0x847c2f3f3836c008fe7ca21e3cf2f9833017877a9a868436d868490d0441e14742a1b009bab7d08db000379f8a),(4,0x87977937917,0x1181d87eb6c96d81f04f64b6dab20dc860908b6c1936cf04014bdcc135e2cba81a),(4,0x887787387187,0x1457b51aabf1c8b1df001e35f6481f2bc011b3ff9b00f9fdb7e9c3a1c3b0444c19b1e78d2ee504c77db46)]),(3061256,[(4,0x950930910900,0x400795ef036f079675c0b720063ddae611800165bf566db1382052dcce1610f4992d25470a),(4,0x580380180080,0x30bc6f6e0b2acc1ba4db74d84d2df43ce64638b0046037a5903002bc7ca6901bb3b8d8d74db66),(4,0x931911901880,0x36cd0ab7cd40968b02dcd845825ef000b36f710002285f2cdb626cb1f8e00094dc2986c01701e8740088e8afb6),(4,0x381181081951,0x8020327ead804f730001157724db6440085c1f148db68610967cc936022c71fa6823f6),(4,0x913903881581,0x30ec3f6c0d825d6f0adb6004860bc0d88b1279dcd98047d187538751a0194876fd530021ed7e88c3f218a),(4,0x183083953933,0x218b6da3ce649315788a00094d7ed36c0d304d1bf46008217c0012a3fba6c0201decca1da),(4,0x905883583383,0x801f19c000918ec6c3654c00257f316db3632a5ccb0452d41826c9550e0008ff846b1f012e7e34da00d899e63c80ac82d1987a),(4,0x85955935915,0x1b7298009d23c934d535faba14436db85426dbc5bd827dbcf8536013ae3ea507a00a444ec52),(4,0x885585385185,0x101b4fc61849ec06a3edc0f3094fd0c00042efd06def62668e53b93596e418142f0adc181d95d02a0080f80027fd895b6019c4cf46),(4,0x507307107007,0xd800aeabf76db144f7e1308538035ce8344646db6125e37db39b6d0c0b6330003a3f52),(4,0x317117017707,0x304aa5d01b641bfc61e98e9b0bb4ee8f071c7902546ceadbb00057dec710087fc002dd7d92212393e220007b17b2),(4,0x137037717517,0x619115d673ad83682f3b6468b393e2fa54078de002fbdfb4e00baab0003f5e56b6636c7bd81535ad807623de2),(4,0x57737537337,0x2031956c7986eaf00252efe44d1f00de5b1e605cb80106f3d730125dc00224bdecc1b0017efbb4da43200e9106c12),(4,0x757557357157,0x1287360122f2336000113fc8436db330285e6ced8003eb78213ff804577c81886001e0fd8a),(4,0x577377177077,0x96bc006f157a317c99812300014cfdb1858af6c00031efe4d79b001279eac4300540f703b6de0001cdfca),(1,0x777,0x40102b63db107df0009a1f26)]),(2934280,[(4,0x940930910900,0x9b223629b0a177fb1530008a3fa6d8036e94ff28272d2f033029be001cdf45187727e96),(4,0x480380180080,0x36d872f25bd08363e96ba3e6db65b68e30601279ed839942d4c1d805ad742),(4,0x931911901880,0x140debea57ce51000619f9ac5135800f7fdad36dfb4003fbee5086048cab0007623b130dca),(4,0x381181081941,0x43619ec4e389d0e0fe7dbd4a0019913d1f717909e3521c0225c060755a3d58faef000da7b0311e2),(4,0x913903881481,0x1362940c0045fbf54c344ec0002583f9a19b38380079c7026dbf26c000ed1f4d368230046f27fa),(4,0x183083943933,0x48300108b3f46db521a4abc2e46db4304ecd400003b9f06906c37ca87a345802cefdacc75b9ee9c09358011775a),(4,0x904883483383,0x18240e0012e1ff0801dc48f44db6120b81c2bc081a376274328937e8e0db10bd97986b10c015907e4cc27d0cf42),(4,0x84944934914,0x36ddac3034b5d41a260712f8008e65f324a780011579a10c2060dea4fe065801a7d79d303876c000dbf4836d9a),(4,0x884484384184,0x6c12cbc00212e662181d762cf074c0759cb4e1b9dc00c0b8002417612982187b434655a37cd32a34da588dbe6),(4,0x407307107007,0x2180161af5303897bd3c457f5c206c0c0a8529ed8000495f96608ff123d53208ff22dc44717611e),(4,0x317117017707,0x61801f39ed83981b7e982ce236110f4dd0cc0f6b841465ae40530c8682cde01c763d6a81d343000fb721da),(4,0x137037717417,0x619a3ec560b57d8789b3ead1ca1003963f64d36cfb617b9df7b918dced9ec7928f0018c7800050bf0e),(4,0x47737437337,0x186db836c00d7f4f064831a6f88e62300953a1c4000c23dcadb0000509e8cbb79a9ed0c2478000a5fa05e),(4,0x747447347147,0x430342d4199832f330d480027ef248426c2dedcac61b63283c4d812fa7b030061de9ae),(4,0x477377177077,0x26d9340446009b575398100f1ed1506001b587a26db64c01cdfc0003b6ef710809187bee250015b7ce26),(1,0x777,0x1b6c8822d7732)]),(3032584,[(4,0x940930910900,0x100072bf376009ebee9e6296fdb6d0575361936c000b97c5612f9b80017272088c5fb0002fd7bf20c03a00004bf7c2),(4,0x480380180080,0x9b0000611ea6c048a81eae2180203f621443c0049af254360021c7b25b5834730d7cc56d9a),(4,0x931911901880,0x263fb6e6db1a1d805d0d04c77001bcb98d800a193d1a180bf800c867f93600fbbda9b0048af452c023f3a1a),(4,0x381181081941,0xc34068d9b0361ea008fb17a366c051bbfeeb6dad28db660892338aadc29980d74a9b06400b9fe907a),(4,0x913903881481,0xb9f0288d41b68400a99c6a6288e70005dbb1ca0181fb7284115711e1e0480a7cec52283031d527f8e004b1a32),(4,0x183083943933,0x4c8d8042b5a6a60066a7b450133781316036064d4994a6b5c061a579066e),(4,0x904883483383,0x36c060587f2db700dca574526db65b62853a0933146db7891b60000947d4d81042e0009c7a842),(4,0x84944934914,0x10adc86c4c1904f44495ad0190eb27aad8042b37dbaa111f6bf7adb669b6db641fb7374e),(4,0x884484384184,0x4db10c9a3a732335b2191b004b5f7ec2000a01fd07b7660c000d1ff04d72db6d7c60c6f6a),(4,0x407307107007,0x36d998130cec326d8aaa21b8860db629922a39bd201bc61ec936e0605fc832),(4,0x317117017707,0x40012d7fcd8d87fb60d08695ec0044b7b7540577c0001277c886000623f09300691b1e2113f3c901fe),(4,0x137037717417,0xa1806e24e836625f74326149e0270e626c00bddb14cdb23cf3ec4db06db00004a9eeb600dfbd82),(4,0x47737437337,0xdb036c0006cdf8a46e8800b57c00027ff94da089ae6f16c1176e97280147b887b5780002b07ba),(4,0x747447347147,0x8292180165b619b6008639fb3c37f7b0000a07e059fc045da00020e3fe886dbd69a8321bc79b0c35edcc6d753dc001a874a),(4,0x477377177077,0xc5a3b90000213f3140fe0073ae41ea10011453f9a5fde001e2f12997aad7b04fdcdda6d3858063003b134db01fe),(1,0x777,0xfc3906d0369e000385fba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(2539592,[(4,0x950940910900,0x160d4d4526d82273eb403605b41f68b19add409605a7fbc6616fa868801499c81a),(4,0x580480180080,0x1b00e80e9079b68960600accee16a46f379a26c00c83eeda17e9756829841cba798080fdb76),(4,0x941911901880,0x641ce13e000a21a72db0c09f437d068d9b21b0b86b5ec0b6c0396f902477990c36e3db4130dc9803e1c00088b4c48069ebfb85002f6eec6a),(4,0x481181081951,0x6dbad8d92a2fa0f4d80042de860557ce8a9189e8de98da0a7083a0240653b0c44000dea792),(4,0x914904881581,0x10c2d5b66c59a08f8efe4313140c1463c0360cd6014d8fb713b006db14c8a604b1edaa),(4,0x184084954944,0x6db191dbcdb6c5b6db649a80f4a13a0c8008b1f78b60259e32829880f08182),(4,0x905884584484,0x3469c9a23d14db6a91b6f9436c01289bf8c90a718178822b21d29b6d0c3d9d0abec52),(4,0x85955945915,0x208cf7002659d1a60150b8001e76869b6000a5ff1b1afc0481da8364c3ac8f60e09a75a4b36dd224e8601115a3a),(4,0x885585485185,0x38be037f65022601331ff890084f680ca1b78cd3d3001427ba7c963806cdba35d06daa),(4,0x507407107007,0x360123b750636c0188cd35cc00fd69e4dd3cdb68db41b94287e5048802d3fdda),(4,0x417117017707,0x3da9dc86f60ccda7f4f7086c00d483e0c606694405cd4ee8d6d8424ef9045b08726ec1d6c104d6c7a),(4,0x147047717517,0x118116627614c5c6fc002abfc5f980ec7ba61859b6006bba22500bb36002c7e41061a2c40001b9bc96c1f49801cb5a42),(4,0x57747547447,0x362f9dc00b61fa2948001e35fe4400aa3d8b283d4da6a26d1c98026bb080198a02cc002b77463801a07d82),(4,0x757557457157,0x305dc1d122e9ded9262e1f0085dd049b8637f736e4c4f05c008d53619205e77bd9b023e6d062),(4,0x577477177077,0x9b0067787b980fd660005f3a124c92681ac00fb6c0007ebf0e16c38037bc00093b4d76e051763a84262f51f0403361118d1b2),(1,0x777,0x9b35809ff9819a)]),(2917960,[(4,0x907983981980,0xd967f4721eedb24f1211468e10d9336c0014cfd19188f2c05661b001b70fca61bf6),(4,0x87977937917,0xdb6e082d5872815312f63000cb5b0ae994c9bea0e536c002417e19c0d8864931f77d19a),(4,0x887787387187,0x8d3ebcc0075d7446d802fd6e0ea64b6472a77b00a04913e8498064de7e336c0294da086e8264846c5a)]),(2889288,[(4,0x907983981980,0xb06c88287ee0011168491b600049de4d04c2b4000524f06a336fb00120f4836db662382707a85765032),(4,0x87977937917,0x64539d1939306363001433d14a0ad201ec158ec3a8000610bd0d18fc78ba62205884744991fdf003085c83a),(4,0x887787387187,0x1b01189cf82d800853f8a40e6c34c19964001f4ec025001d57202f4300577a6390ba0efb410de2)]),(2987592,[(4,0x907983981980,0x2374ec1b18c005ad6a04cc114ef9a260c085e34149a04003a7cb019360005d5e03002c067416),(4,0x87977937917,0xc0dcf7983524768c1366df39ed03078cc00887604851c4034a23a5a2b99802b9e9013b6c00340fea),(4,0x887787387187,0x613568c0d9004fc86ac402457da2c18069279a325b207c8281c86a6c4497002b9ec12)]),(2930248,[(4,0x907983981980,0x3082980329e81360592134048c1df5e003ecffa58b0bf8011eee8369b7a880041fda077982d5ec367436c5e),(4,0x87977937917,0x104000539f82db6c14837c66153c00918d1d0fd64350c9190c0005fbfe841a01400fc61022),(4,0x887787387187,0xd8000837c880075d1e49306e83817de989b6d998379780017ebc50445d8120ec8e9002)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(2901576,[(4,0x940930910900,0x1183d2cee906c0d501740b180527ed03a40fa8001279eef20406af618b1adfc86ee90600b5fff6600271ff2),(4,0x480380180080,0x2a67002843fc286c987edb0d82d3f681550db72740c9b1c7c69ed16134f8020ce500a),(4,0x931911901880,0x9807c7a3f1505047220f804c7b129b171ad5a8626d80806ce886265e408f216940001e0fe46d3812a68ce),(4,0x381181081941,0xa5fdb75b62f950ec80007d9f74b027d6a02db6fcb47f3a4c317d421cc0004147a2),(4,0x913903881481,0x6c004eefc4db179b6dc1b00444b90a4d9a056e8269ba040050c34a486bf719a822),(4,0x183083943933,0x301871efca0c5305abe744b2700c5fd0ae9b61bfefd20dba4c55d70043c6d0388019d7000565a2a),(4,0x904883483383,0x18138f4528ca347cc8c1bd874494364e2280205a3e769b21823e99682cdca),(4,0x84944934914,0x602290643736ac2f3218a690868160be7e96061001615a03a86dd60dc2),(4,0x884484384184,0x11b000ed7f998021ddc86b30e03e1c5ec28a80e574744a2abc085b4769b72ca18f1fcda111801c957a2),(4,0x407307107007,0x1376b6c90b9ffb16a6dbf0903d819452e87613b3680cc1ee3ec920070106e8cb6d8a),(4,0x317117017707,0x6d8048cded16d82a1402113ac00b1f404326e02060fedcd8215d348091619805f3a0183f66c12),(4,0x137037717417,0xd8180bb7a3db008bdedd9b0871d8a018420bac13a12601bb7904301a8f3849b7591d2),(4,0x47737437337,0x26d653b9e9b0cf618604a232e01de860c1ca0e4113da6976dd87131ec3e450303d13900503ea6fd9a),(4,0x747447347147,0x60d801e9bfcd8010439821307e1a3689800ae3fcd983fe790d5b68a8e010e4da4bcdbf362169da1a),(4,0x477377177077,0x6808000216f4230babf8002a8d844db6ccdb466033fdec09d2990089436080ab0455a1a),(1,0x777,0x807d3800ff74508db2)]),(2999880,[(4,0x940930910900,0x1281011b3e1002dbc62226a1136d82c818bc0f4809102720c50fb8201a),(4,0x480380180080,0x10c1151e64b6dbd66ce18d5b00e823f707f7cde98d1a9f68cdb6080189d00900002087d2),(4,0x931911901880,0x26076de8e639066107336012572c0a367ffedcc99a0b0436c001de7b0485041b0887fdea),(4,0x381181081941,0xc8e9b0838c1b1cc802e5e6e46d8a40700142bbd9603fc5d5c81070ce824bb72818a6180172720cd9013ed8742a),(4,0x913903881481,0x12001f39b4f7400a3decd300809df219a6e0170fec1936df197b2b909610c409974141002),(4,0x183083943933,0x983aa01b4d5a42588c14bb9d08d90143239a734b06de9b28326c2ba26ec0a619a),(4,0x904883483383,0x183606e2e5a6ac0593a83a608872191b007b768c8e64e8f36c001997a2361ce0058cf618b6dc2),(4,0x84944934914,0x260f6d140d9dca0849b000320f3303650d0991b6a200257fb04d81a36347602062),(4,0x884484384184,0x5276c01ab8da07530024ae86d0852c0150b4136d58c3023af692d848af907bfa6008369e2608298017ee501a),(4,0x407307107007,0x3a00015a5f136da29c8365be9f6906db6cdc2005cd3d384005b53281d26e41b7f402),(4,0x317117017707,0x2c7f2c046db6c90c00022c74930dd3801fad29a0c0d9136dda4c248afd8a4db46),(4,0x137037717417,0x36c06af13e82c6947a40ce87cc7007067a384075cee429186f9cdb34c11d29ff21b11fe),(4,0x47737437337,0x167ce00f87d0160559ea169170e41f346df282f16e606cc4a21821e79836c1bf4ed01a),(4,0x747447347147,0xc14315713f90b306fde0023adea918db7df41240024bf610a81585e4323c63966c0a7067495d189fd301737b036),(4,0x477377177077,0x4d8788087243d02920e399d20423007f7d82612b3004a6d08c24d6849b6d50ab8f43a),(1,0x777,0x1003a13d92d803e6e792)]),(2541128,[(4,0x400300100000,0x3015616504180207f74cd8049374f36dbb43a4bc000c89fab1ead803267494db7861800fd7402),(4,0x310110010500,0x980893dc101b76f600f3601e4db402886c89d077082d36f921219b042ef206919a),(4,0x130030510410,0x2048b9a01a84c136939acada393600e02de29b626362b6c3c7086de1a0242),(4,0x40530430330,0x301b93fa405200578d8e4d8c5ad762c681e20f598028bd4002005dcc1e6ca010fe68c4d8264c7402),(4,0x540440340140,0xdb6ccd83f97e101b9000bc43e5b2064447374d80532e0006f1b0823fd1911b7a28360e),(4,0x450350150050,0x1b6db4585c517d8b322182963001026c1b98900dc03833b04882a058026c32),(4,0x301101001550,0x36c0ac07d24dc0e41ad258436c69c08d19a6d8082426c0443ba2100145ec12),(4,0x111011501401,0x627abc001fafc36ddaa180a4f0f441a3245d0f444c00cfed831ab980511a02d8205ef786c0695c0021fd05e),(4,0x31511411311,0xd80236e1001b006acbdd483029a7d16b6c20bab7a0bf9b476acc0010a3415374c1036d4400bcfd92),(4,0x531431331131,0xc00d160f76b68f18300876bd0646db6290260f001f3e8d9b280169ea0290a046db76),(4,0x441341141041,0x20610bc8056db16d862b600427b0e6d06edcdb6dc8db669941b150bfb0047be8ce),(4,0x351151051541,0xc1b41efc4a7e41b97a850646cd519746610d8026179008443d000179f827013618ed021083906db2),(4,0x103003551451,0x1b7aedb6001c7fc2681d8db160405f2126db3731f39b002085d0c9d3643163001b0f00093b507202849a0a),(4,0x13503403303,0x10047aaf8080b747ed52868120780b3a694a05adcda01022871c7001576843b6d41d2),(4,0x513413313113,0x1a139cc69c10c8094c009b57811874f0e680c88db4325b4d8c737ec536c0f9209d415e),(4,0x433333133033,0x100220ec698285f00180f080d10c0107c3e2d80ec8688c84b9c220ca6c126544bc00dacd40d20027a3f82),(4,0x343143043533,0xc40d7f000379781b00fa4d409cdb64adfdc003fbd8678e64c016ae9e9b0064cffca1836d498005b87aa),(4,0x153053543443,0x40e4d842f25a0b86fec0343e8ae430059fe4214c0c019770c0e4200a39054d8146f36581735bd92),(4,0x4553453353,0x200fc7bf67e3a1826287682cd801588f9280683a87a49068bc863d319b001576b02a6d62a66000eb9a79b35bf3f406e),(4,0x504404304104,0xa0d800cc978083cf601236c9e49bea08c00346bcda6008db80019568010013ffb6a9b6003e9fa4c00d1fa81a),(4,0x414314114014,0xc347f0035de8a36dc32b25ca09307e1e0027c1e0cc2b5e3500750e934fd081a110b1a346),(4,0x334134034514,0x841d84a219a5002f9e418c0221749736000e5df4641342e06101b30b8970009efd184020dbf60e),(4,0x144044534434,0x4db7063855da075432113629820c5dc04400229de4d6046db46dba6),(4,0x54544444344,0x506c442727a224097cda32655ed80105361c8d8564cae94e85ecac0054af400ecce749c7b2bb485b6001b37e4e),(4,0x554454354154,0x6d845d4c0020e7a04db00bc03c87b28483980dc1d2d1139ec0f7b7740a7407f9e600065ba3b58300315f66f089ce806),(4,0x405305105005,0x2022a4f5014c3579b1732fdb801b08da8ce806720108c5750a300c2349623354017801145a22),(4,0x315115015505,0x4eba000fc6d0236c6d05836152368400220fb3481d3747060977e001647cd4daeacec38d474c6),(4,0x135035515415,0x982735a83476c00278fba23684600c9ded92830ef07794046d8014f7506748cf796f760c40008f5f2e),(4,0x45535435335,0xdb7c61460d190805eb7682d800ddbedbb22000249fa10c02b3e000eab60d0884bc26e506086003ce6f66),(4,0x545445345145,0x3c2f01349c813b035576825c2141b6db4528c125f803f5d06e37234d36db2),(4,0x455355155055,0x3014a68c74037e61a7b9b02af2f4c5301d663a25086f46eae400011d1f69b607e269d00500024af82),(1,0x555,0x2603abd75035180be9a42)]),(2654344,[(4,0x907982981980,0x1b6157bf5d87250906e9f47294300454700008c7e9db0adf3fa0a2333586698601d73454800331ffb80285d2016),(4,0x87977927917,0x60008087c51907d01b7561a8335801e1ac003857423044de68ed84cce742996aa60069ae8cc856ad801197a308d92),(4,0x887787287187,0x62a55c00076dfa3640d1046000599a2b8649cda2a1212a0ce6fde9939236008538f608011027442)]),(2625672,[(4,0x907982981980,0x17c0d003ef12f636019e3de244db4108c9b0411917fef92b9a3942d3e64400552bf76),(4,0x87977927917,0x74000d64d307d470019819f6a41904dbb3081840e7b014a4ebfd2003419a0182c0e66a3623e00216742bb6dc2),(4,0x887787287187,0xdb6ccd11e8b539032bc7c000e8fca4c0075abe1cc033cbb0cb014048400c6bfc815a18289fedba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(2695304,[(4,0x907982981980,0x201eef3970919e0069fd4058869452e88906a126ee4294c01bfb0f32360001127aa40d72ba1d46de2),(4,0x87977927917,0x6c01926a14606413c000853a5b36d99395404680c0047e7b0a236c93631397d0e612d1b000016b7aa),(4,0x887787287187,0x201117b040def46ce5064d530ea04a004d67dab23005177a1cc0c56e6e9b36fcd60003b0d0481be4d1da)]),(2793608,[(4,0x950920910900,0x64646157780047ff2913f50dbc5403107bf26c536d9325ecc00d2bc842),(4,0x580280180080,0xd8001b93c56d8011c34343a834666db68e6c665ee00042dd14b12db60026ad2d36c0b6878000cf3473002f87b16),(4,0x921911901880,0x6dc8020f238000425a603b6c03f1b00000a5fc1e90022d1d28d8009e95e6905040a0c883ed7e80d36002d4df82300b1f8fd6),(4,0x281181081951,0x136ab6da3260021e3fe060d8aa09a41c00362f20e20a6b58201a6284a74226004e78f26),(4,0x912902881581,0x60a1db000fafec126d1c1faf8013fe9a61c97db0642b700de590e4db06be4e6a0cc46d19b17f69c000fd1a3a),(4,0x182082952922,0x286f0d98822b4d4c44eb9b24b01a421f307e05a3a4d801ec7fee941b6c99402),(4,0x905882582282,0x21978083ce408db0107f6c0049b62609b516f7e00022ed081337911c8c0179f40980c73800425c82a),(4,0x85955925915,0xdb6c400899e80d0d979cd960d0615e0e6054430293f7c6c0df5f000560e849b600273bc8dbc6),(4,0x885585285185,0x4c000813c08db6441bb0e8c1247ed11c55a19b0145d8f9bdb60c0effb436002497da),(4,0x507207107007,0x1b005c5bdbd086c10e365b414cc27a568c4d8d4e77a2d618b9cc591b5710d804c58f27711e8f5a4a),(4,0x217117017707,0x20542fc008277c83d26d1360e624e8a301871c8224b32c02400d1081211e00149e94c806c230821e6dbc6),(4,0x127027717517,0xa01f5b9a9b68b2823cfd9b006ce27a2c75fb0028ae81588a5cc440005fbeee63dc07721a42a000e7378a),(4,0x57727527227,0x243c2a668c591a68f1840c9beef0005dce425162b9be4460b6c36f8cf7ac546dc87a),(4,0x757557257157,0x1b1d621e4196a185403fcd80ba9ed05304c7fbfc6d05c82233f4360b5089b60062ba809061b2f000456f06),(4,0x577277177077,0x1b6000216f40a06de380ff36db06a0c002263f8caf9e017734236002593fc980298e0023872044d92),(1,0x777,0x102dac7b6a6180649a0a)]),(2637960,[(4,0x940920910900,0x9800341f861159a83b4800b1bee12205614da832183628749b6d8d8003257ba),(4,0x480280180080,0x46c04b6bbe6da2cbb462d303006935fe56d0234106c5b96101f344b50830342c00599b029b0004b1e4706dea),(4,0x921911901880,0x100648f0004d1f03163bf6e93649b62a42da938408300815c00a2f460943a5b384cb00531d686e),(4,0x281181081941,0x1955bfb940985eda24fd9836c90c0d433631c07fa60395f3019810f3b10a059d7438544b46ce),(4,0x912902881481,0x2382c01bd7b126c57c7db029b6d461b544809b0c7b571fed5dcd99b60006277890337c8356),(4,0x182082942922,0x43666309d4398d79e00b89d0841bac0dbb330e89b0a27e594169b6c000aa9f04cdbedc00530ca076),(4,0x904882482282,0x340e3408c202560dd04ffec0e95eb6396c11c3800ccb50e5300224fcc430084100679f270b9001956505a),(4,0x84944924914,0x8c09b511fc809b6cd30093ba30acff903a6d801f427fc6000e09e603444000983d607020600142f8a),(4,0x884484284184,0x8d845aebd20b20144360d1830fb9c865021364d8027fe851b203473d00e621932cfe85802),(4,0x407207107007,0x209186dd36df9b0000fa7ed36c907e4fc42001fdfb7749aad80c89fd92),(4,0x217117017707,0x58193879b4130120b08091836f136209ce720c98012d7412300c03dc2d888746ccc646f336),(4,0x127027717417,0xc09ab464c0141c618129a03fabf0811b1a02ba09300653a09b0193983d59b0040c87d88de2),(4,0x47727427227,0x30407e103080019e7bd44905871ccd822340fb9e60003fbd19305faee8740026fcf7460db3300b87c20b6),(4,0x747447247147,0x1300012abf84626672d0d11b04d2ef7418a4f4001097fa828ad1b2a0d80039e7f59b601ce348125fa182),(4,0x477277177077,0xc186596a3465368a60129f60001bde8ed0257fba4d80297f00009d7c9886dba73601a31d3cd20dda),(1,0x777,0x1b6da2c1b6000362fa6)]),(2622088,[(4,0x907982981980,0xb0000530f767c6700baed4154ca14d805c8d9e69b04843f4b407d6f70876dc03bce6ccdbc6),(4,0x87977927917,0x2242dce06c8c1fdfd211d8732263d1b000457de491b021ad11e47a023c281c81a61656bd0422c0ac807386),(4,0x887787287187,0x3428bb9800da05a09017cf43564c01bc5ec48dbf4c125b9800092ba4980e6b940e9181fb7b72d1b6dc2)]),(2691720,[(4,0x907982981980,0x340b9b85b010ffba54300013c7c4da8336123901640267c6866c04143454db6001512f92330216630f4a6),(4,0x87977927917,0x21b0877b4e92d016b1b281936c567a3ee895b10c0272089b0476a5ec580593ee1986cb3981a55cb91760ce),(4,0x887787287187,0x1208e68d688b412320c000db5d09086ea15767cd8242d3cec60db333c03c007f76314c04dd3df4e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List ExplicitEntry := [(2790024,[(4,0x950920910900,0x236e16d8022f6f8b05dba36e9b00414e9f4980965e002d9d846d08ec21e9e9800d5b000893909321ea6007426c2a),(4,0x580280180080,0x1b6dd3140cc8d81949800515a31b14109180149ff9109db36e820dd7c001b57d05a301ccdc2076),(4,0x921911901880,0x1565c0000b1fc42f868db76380c315033d29399e418798000cd5f2100143fd084db3ca7332c0050c0568a6fda),(4,0x281181081951,0xb33983ec00a97a2b3088b9bc118030fbfea6c00df790c17fad8379822e1ec83c5e4376),(4,0x912902881581,0x621922b600029be9a680003fa7926d9134ab688a6d80004a6fe4c08e7fc801896cb08099b0419c0001757da98005e13dda),(4,0x182082952922,0x100bacf0003b9e62db00079bfd59806ae30000ff7600b06000350fd58641e000f00f510038b7ede2201bbad1b1b38d05a22),(4,0x905882582282,0x71334b7402039cdccda80593e03a2257c943b2b6808a88c0403ea086d50668d35a6d8004362fe74009d7dba),(4,0x85955925915,0xd81032f704c003d82fb779a02e9f743283011c1c000c47a152303d3ec8766c00b27424506e4d2eef803669680e),(4,0x885585285185,0x401550308044600028e7826292e6002ea3a39b116a1e000660ff9a6c000181fc06cdec046a9a1a60b6fe006540fcdd09f30033137bd301fe),(4,0x507207107007,0xc7ecf468e800b3af67c60c01faf2053025ef0003ee1fa920db53c3137f00065a34050d9ffa336dea),(4,0x217117017707,0x4360a817fa49c8048b7362d9931cf800c09fd6db1661cd74531a436004cdf47440010e7f46d9d05abe107a),(4,0x127027717517,0x1b6d94d8092647e6cc10c4f80007eba21b6d9a6d972ab7d0a4541ec6a6c022406fe54055e0f000275f46),(4,0x57727527227,0x4428b6c000042dfa4d9a60326d409183749bdfd818bec7220438fd10c18beb0346),(4,0x757557257157,0x2836cd4000584faa6c0575e94db0e96cd0526f8c1b46f15b1235ab4c118dc84a),(4,0x577277177077,0x303991d0ccc01565c4f9b60878f00047fc830c31736021f5ee51f90600b7fb50948c0ae0bff62033ca066),(1,0x777,0x21801517f8b2346)]),(2663048,[(4,0x907982981980,0x80140fb45800af3ee59b0d90579a39b6030bfecd236000bbdf31082b75cec5391b12802513f402),(4,0x87977927917,0xdb002228fc040b28fd1da78cf6fe86c0428966031a3c003c1fa9820cd864281b0180121d39086),(4,0x887787287187,0x36e040c21fa1bb9b6dd9a167d53000106f20090b79cd9281b6dd30133ec32737ce)]),(2531976,[(4,0x950920910900,0x20022e83e8db60900a4fdb00006d3e4e1c4fc801a6dbe241f26db600008bbdcd805d42bd8a),(4,0x580280180080,0x6c00dfd8000611a21370379a5ba1136c04c6f7f09a962b3d0936d801c6f7e6db6e1cdb6000a98bc88db16),(4,0x921911901880,0x1151e60bd443f4a7124de6a982209eddb6005993f16200da3f0001ba7dd4611b0ad19405a5fcc01e01463dbf6),(4,0x281181081951,0x464985ceb736db148981b0e672d2511811dee744a60065e3e0cd8008aded16107ab000a97a32),(4,0x912902881581,0x21a4f63d1d0c7fe43649300d54dfc1b4087c334e424835000117c3dda36c016cf7ab10680420006761fa2),(4,0x182082952922,0x93923d5c600f4bd9d0098242de55a60e6082b5e67236c98e16e00091700007f7c544574079b2),(4,0x905882582282,0x10db68b1105b1c9b63afd8e9860893472c8db27783843bd1e25001f06d3c536134d7940ee),(4,0x85955925915,0xcd03d42199f002b54bd58672f0112a9f56600f53c82a443757bc000a2fa10d9f0d7bb0e901434b629d089579a680e),(4,0x885585285185,0xc03a2f6dd9b62070c34a4c36000755e26db490c745791e1d3f43b36c006d38f14c0712e6040aa34000384feb01fe),(4,0x507207107007,0x230004cfe6648082051a7a6c36473a38300dd3d093780c79ad414500076f1f69859c721b988dae00e91e27e),(4,0x217117017707,0x24000f9fa29a189283e000528fd94db000c857f86120e59181e42f646dfa6013337db98750600a39a32),(4,0x127027717517,0x19099f31a39b05b9600475e8a9b6458c8f3002c4334d8b5133d0610dea6c010e3782460c46bd80005aba0a),(4,0x57727527227,0xdb35b4577af4547c3cdbb9b0293be0003ae77bc8d800834f57313c9c1ed590098ffa08c195270003097452),(4,0x757557257157,0xc18023a1160f36d1b14804bece48046c0ff6c36e9840afa025b01ddbda014b04746fef710c1b59265032),(4,0x577277177077,0x1086c0e4085d1cc90bbdc019e3404c02a3f741a6c0358d9410b00d55b0efcdb01cb0fbcc9000639cf96),(1,0x777,0x2600017ef99918a)]),(3162760,[(4,0x940920910900,0x3c6c023fe7a2822646d8009a7fa021836db236000defdd194e8e62089a3d44e2f9e3236c1e),(4,0x480280180080,0x1b62906e17c8acf4133005c9e401a1b24bf082851b41303cec6680ff30792bc000d8bcf9c0b2da316),(4,0x921911901880,0xb060125dd8636c1e21b6c61705b000fb3f615140005faf0366e889c86f1a860b2818001915a78e0afa1d2),(4,0x281181081941,0x8db6d5db6dc310d80117b4979a89cedcd04fd0addd1b169b000410f2341a846),(4,0x912902881481,0x8001cf7f6e5830003557cd4db282fb1689c6d90074883b9c89c987eb8fb6d99b6e9a1ea),(4,0x182082942922,0x26000a37dc9a0017bd7d1343f7abc000f543e8db0001c43c1982c1fc0008cbfc689e6da9828dfd92),(4,0x904882482282,0x182edd1b8486e536008bc7cc4378cc36db66806a3ec150dc3a7a167a8db00026b3f4e),(4,0x84944924914,0x6d8000607e8a1817ce8ace6ca95449e41cdb6a8c25759b8004a9780d803bbf63986e86366c1834036c02e85a2a),(4,0x884484284184,0x402343000267d00db000303f15360248bfb7c8400590fa21c511edb730b89cd127a6c021a97aa),(4,0x407207107007,0x6d820fed80487e103b09fb46c1408cc2e67c001176fb23020ff6b98f1600b67a1e9b601e1b0c0a6),(4,0x217117017707,0xb0605173e94601303ec6a640000773fe237cc804e7e000b334d3004b63631236176cfb6a1e91aa),(4,0x127027717417,0x230303cc0022f7d05613625ccd36455d0003e4ec1511bb093b8005abe2a01d88f66b6025aba81a),(4,0x47727427227,0x100c15bd43d90367f48f36c10c1b64a194358d4214dcad77368d16c0150b5e09b0019927fe6db034b2ba802),(4,0x747447247147,0x6a26024be8e48372964fc87cb0db6485036dcaceaf58402cd882f1294c20223089ff80067e5a62),(4,0x477277177077,0xc1043466604fe6100a6a069acb1a8636c6d253000435f4859cb1e00251e6e88c076dfe8ea01c4fbd301bbfd873e),(1,0x777,0x1949cf3f6219a)]),(2704008,[(4,0x940920910900,0x803fbf000c6e3c5432f80391dd01286db0656ede60136d93286ec836db3641697b166d80109f41a),(4,0x480280180080,0x30c00a62bd04005c3361d36d046e861038d7e10624c00983f666f03291350f68c323607e223a802),(4,0x921911901880,0x202304f64a300950f2069a055e34f306c350e001f159e4c8db6d8d8e441bc84aa18056103fb2860df4bf61012),(4,0x281181081941,0x60839c004a7d8f7d3623ae3f90c62a36f003b42fb2804ce7d0cb60311f000270f92302b070004fda326008d2f6a236dca),(4,0x912902881481,0x82665d6e6c009733f69805c6e41942384c20a34401140c073a0bee98586d800393d60a3280cc5e2d876),(4,0x182082942922,0x120c03eef602b409813c80002495f07807fa6dd29800ca1dfc4cb4600de3e80c46891b6c56063534c6),(4,0x904882482282,0xc1b78927643044413ddec000827a13297e80278f7fd5e306b0049dcd1db600090d7c1361019300044fa1a8600099bf9a),(4,0x84944924914,0x104736db6ed2dd7013d9980b607314d4119b6c16088069b006c0e9e4b0dfa),(4,0x884484284184,0x230554bebad90063d2d7822360007e9fa102b80465c000fb74f6634a4ec44a6d41b271847e1f2d2880f803cdb9096),(4,0x407207107007,0x18251ca0c145f400259fe28f2bd8008ff4219964301cf00ff0a868f8a8e84786bfb6928a95d1800209f89300d879fc2),(4,0x217117017707,0x3009117c000491d3080048ffd18867741720f99c09c996504241fd1bd586e19cc433bfbcaeda3be763b076),(4,0x127027717417,0xdfb9b97d807d9f6084003333d9b6964de0078dbe8f6a180078bfe1ee0c00f9f90a4db6000b01fd4da6d2c79b2),(4,0x47727427227,0x19819200b80341e66c8d80021c6f07b47e2e07a3d286de2993c71bb4744c179b56),(4,0x747447247147,0x23000841ee8db6d59b0041cc9e865c0ce64db600058efe8d800810f649b009e96f13004f2bd82),(4,0x477277177077,0x407403d102d21ba4cd00885cec1a62011e8c0dbf506e93c00045dfcca190c0030bf03e),(1,0x777,0x18b4bc0146fa1086009539eee)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
abbrev c10g10 : List ExplicitEntry := [(2802312,[(4,0x400200100000,0x18db46c90280136c00085df11000e278000977ecf32528f2828c03c6f7098092be0006a9e8249c60208e8df2),(4,0x210110010500,0x181307b950a10e438f9e298d7378fa703354f6903818c90707081530e0b9a1ac2753a0a),(4,0x120020510410,0x30d816b0fdaac4293db14806d4bef7280a213da8426c0028d9eddb6e9905c4d8006c5d2b6c000542f46),(4,0x40520420220,0x400a68fdb1852d300229688918013aede8db6c0869ab50766018bee501ace00c80009cef026d82),(4,0x540440240140,0x1b6c169be4d8010f1ed883df2014db00986d20b01005478350e66da0cae83507c618e58a06a),(4,0x450250150050,0x2bc7002e05fa6430006e9fd285f4b4644db38441bdfaec38c18b761b64db133c93a032812),(4,0x201101001550,0x3c38f0310059e07b366832551ad41b281053ca089b002f88f850c030a4a7ca6c92d850ce007bb8000607a32),(4,0x111011501401,0x20002aebe04904e1c005dbd8966c106c0b415836d819cd99a802236de1b03934f2188517e0475ec208086293f907436),(4,0x21511411211,0x4505e8530681f001157fe6cd8000216ff286df26cd0cdc8665293f43238bf000aab7ddb6dca),(4,0x521421221121,0x236cb67912df41462434000300de8a31665be8e66d8222d0e926c01225bf2466ff008efa02d8155e1032),(4,0x441241141041,0x1b6c1d30cf438beae80046e7bdd92f702c13c004b3ba82080c10b580526cc313bdb4585b7d87a60081fc0002bb792),(4,0x251151051541,0xd820d760009f8e80341dc8004032fc1304b1e003827bb6c001ed79218009ebfdcb000031ef7736df1b01fa47a5a),(4,0x102002551451,0x36c0001447d0a0d80067c4fe5352d1b748ec39001052ff0c8a1539821965da0534862),(4,0x12502402202,0xe8143c30d80004fefb4c6ed5d04472e98000e3ffcdb00012b3c5cc810bb0eafe408c8806d9dbf40a),(4,0x512412212112,0x313eee00394ba9b0a53bc84a619baec32180006c2f54400704e9e6ded4002fb19e2c647a000e3bfae600869a87a),(4,0x422222122022,0x6db000c23d5da6f19b00545ec126c23bf2d09350187cdff441c13a000a2cf17c408cafe676035270003fba72),(4,0x242142042522,0x19044b0017bb50231bafb9a344d2fdae257f009438000dfbb0c4db93603a787d0d30dba480fed2c00023fd8d6),(4,0x152052542442,0xc020df0021cfc8d2109b6d160527b4149b2221ae1f80046a9fc984b46503530685edd2),(4,0x4552452252,0x6c20b501b02900005cbee514007e8e56a001e1bd7ba6c14129b1e80983dbe728014f4cf7240813a1b26),(4,0x504404204104,0x28361055b8f4230db78941b1fee863a20a0db14c1eb7d1a324160209f3048db3320830dd7dd85a),(4,0x414214114014,0xd800943800041be4b9255dd056db007c02f13c1d405c83c4c0769fec4c1d58bb024db17b62fa04c04b19a052),(4,0x224124024514,0x1a31d08d90d55fd2d053600621bff4c0402f6498c93f2835742cc8e0d42d1c0007adfddb01b6f000b15a3a),(4,0x144044524424,0xc08043a2d46d8b98517ce60d9bd1885bec00173362d02001075da11b079b32f4364a667295a4b20c001553f92),(4,0x54544444244,0x1a08c78242c5de844c00eb1f89858df6f0e26f46d8649b66a36da398c07dd146456),(4,0x554454254154,0xc6f939d36dbf48db236d9246d1fb6c000263f8b36c0033ff976c000cb3fb2),(4,0x405205105005,0xdb00005d1ea6c4b5761ba4ce027d0c54349e5d887d0566e8cd4871602f600100ff11891b007af34a6),(4,0x215115015505,0x40086d7214a36dba6d1888d159f61300d41e7fcd01fe20edc5c8119a3807c9a2a9b7cd1a1aef57a42),(4,0x125025515415,0x5615803d8b9eb237a203fc59fa0002fabfd5836014bfc7d936dbc18300407a87ab11c87e6a6089fc007c39f82),(4,0x45525425225,0x101f0013236f75b0b6a3361d286c5b6d926c04e24d8110c1beff6e9101a1a6a066d80e3860006b3e86e),(4,0x545445245145,0xc0903c00be4fd8d8855058000407d029a0bc386000378c20a7134fd129b6d90bf5d0e53427b51ba31406a1e0004f5fc501fe),(4,0x455255155055,0x298eb0362dc3e709b306906d1f88c0c3c9ba010758b801659d815807f880bf7720046c000bb7dba),(1,0x555,0x1a729b6fa0000afbf06)]),(2688136,[(4,0x907982981980,0x36c5f567470aebe419a61e8fc0067dc86a50601ae7be5434244094e7241b6edd00eb1ed0d806c2ba02),(4,0x87977927917,0xdb000c467b036dc228003da7f93300002633dd118001a8efb36db348add0c007bbfab4d8a),(4,0x887787287187,0x18044fa00c36c111817be5ca0736d56b5bd15200c7fe9c6db6e9b038e7485b6db2)]),(2786440,[(4,0x950920910900,0x64cd8e004813a0b283601656bfd1360164fc840d5b081b6e9005c1dfd3935b1c00aa21d214c00b5ba35b060020f2fc2),(4,0x580280180080,0x4006593e864e9198307081cf0239c57e8b09355a5260b2ad87e624ab6001aeee0c9419ccd9a3962e82d1ba),(4,0x921911901880,0x1669e6116b9c448357983641cd8c4db0000e4bec9a2c2f60005856909b7ad002a5f462),(4,0x281181081951,0xd80293e87086d96897906002dfee976c03a4dd053610bee68c843630d2bdd2403e2fedd9b6018dbb436),(4,0x912902881581,0x30c04150f452a000a3b7b44dbb515ee00258ec790008e9e26dbd531153038404a130e6da2),(4,0x182082952922,0x191d506c001427fd6dbb36c00084bd8246d9186eaf006629a7a6c08146c072bd678a),(4,0x905882582282,0x980fd0defd2160c9b0221f00031b3dd04f56a0da336007f17c1020168a84362401c2fc001cfdf76),(4,0x85955925915,0x1b6cca697a34c5534fd03a6c103fefd6dbb26dd9b003fee00028c6849b02bebcc0a9813417bc6),(4,0x885585285185,0x202df3618804c17da26db508033fbda3a6c018923c9a36cda600a2bdebb107a5a22),(4,0x507207107007,0xc08738d05b0d01d9db3404255f9b436c90c00e5f6a142050729b7e6c87a4e001051a62),(4,0x217117017707,0x460783df21060f71e60980a71f85a0d2ee1f000723badf4c00e22bf946c005f3eed1039803c6c000c5fa15407d9e00362ec4a),(4,0x127027717517,0x1b69b0a95c0275d20b49800338fb88005ba7e136e61f33b000a8234d49805789a80ac4549801055da026),(4,0x57727527227,0x4dc1b1e8df1d0ea149875042600157fe8c947b0000419f4059390c126c4460848e3a62),(4,0x757557257157,0x60007457d1001fae854c80357d9a82b23c5360b0e7b826c59b76db07ce1c7a32),(4,0x577277177077,0x832afc00983e8c6db26d8001f0efd23214caf43e66a0583427f8001197daadb6a4003187ca),(1,0x777,0x118002e9ef1310c5e)]),(2659464,[(4,0x907982981980,0x6d80214fbb11402607ef982040d1b316c8c0020cf0250e436d16087f9b12307576102a),(4,0x87977927917,0x163f806450ca0c362ec997920226c328770010d8b4c6a1ba4a0c0f5c980011c3615d00f94fedc24d12002ecda80a),(4,0x887787287187,0x1200106daff0d3ee000e97d5340db27a6c00034ff8b1db7f614c09f6d6074db604b95ad8932306)]),(2630792,[(4,0x907982981980,0x18a06e965373d860f680020be7a1b6cd88ef90008fc3f56c4e4fe00179fe8a6db26c000b837ba),(4,0x87977927917,0x280016cbbdcc3644024b5e000251e85b417002aa7302323a70035af3087cc619f70002fe76211800eab989800751e8e),(4,0x887787287187,0xe055833b04073601668b4462a679a0c302a66a009b7c608bfe40ed430018f5e4230008c6fd6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g10ok : ∀ e ∈ c10g10, c10valid e = true := c10good c10g10
abbrev c10g11 : List ExplicitEntry := [(2671752,[(4,0x940920910900,0x300798c000a23a498000332f57936db3a689b6dbad20e59083a00029efd0b61d1ea),(4,0x480280180080,0xc000425ed9f60337c2bd1e9b626db018875d18a6c0427b0c022024189e827cd92342f21eb90c0067b79a),(4,0x921911901880,0x527a0a9bb45003eb6003c5f3d6600798fa0f536e8de04b7f9b06a6002af7b1300fdbd8a),(4,0x281181081941,0x6083b6c3110839eebc000671d05cdb55765a61b012c1ed536000208f9bb6c1dc9274626db224c21ba18fff68d8a),(4,0x912902881481,0xdb56d2c3a126db3450363c338f7b3c5f37a9164300d5c3416a0db64dccdec9c0002cad8d3a00fce3f907a),(4,0x182082942922,0x1b6df943019c9fb15b6699358f45260dca61800f0a3fc40000e8bed9b600165fbcd10021b15fa6),(4,0x904882482282,0x6f19c8d800275d1f9b6f530c846f696605aef789a4113b2b46db3f301039e000081fdd6c1297edd2),(4,0x84944924914,0x6bd05c86c617b7e866c4009a95e3149f32e5ef26a0ee6c0b9e7800229dcca40afbcf466232357a6c000133fd2),(4,0x884484284184,0x4dc665ad688126c00287fa2106052c8ea0000cd8fa4a1800e9fd5608077b70cc060fb000281d00618a0cd3b016),(4,0x407207107007,0x815d83f686c1e18ee6a930392004f664802c2199c59a4158414cd807c3a0a914e6c000106fea),(4,0x217117017707,0x1b24aae72814301a17b002d72d05881340190ad0c8bb618000a75e694bae000413ff36dd3d0323e7ee8d8a),(4,0x127027717417,0x1832de60222e000f6be0c9b16606f1c623cc04b3df43a41b6c92c0c00469ec906dc2),(4,0x47727427227,0x3a020a018000dffa3181083de26db6ad8050eec4b200179bf2c048cfd820aef462b601d39a6a),(4,0x747447247147,0x588f746c2a7aec2aa1c02368da211b31cda41a5234ed00153def8430302ce0001b3682987ecd1b26db07497ef9072),(4,0x477277177077,0x40d02fc00a772f1360042e1bd1cc07c05d408c21c6a0c941f08d09301c3ec0006d9c87ad8b1a6003b6c00020dd815b6db2),(1,0x777,0x36d489df6e3760b4fc48036)]),(2770056,[(4,0x940920910900,0x3093de8c8d88a6d8416917f2000c9ded4d813a7cc20961db602c7d1b730985ecd4c00024d7e286040bd8003a5ba22),(4,0x480280180080,0x485a9870011a03a18abb50748206ad8ffc83530e5dcd136ccd100ef2394d3e7298104ed94044dbe6),(4,0x921911901880,0x61951801cfb62933000e66dd3948254dc7bd1c981a07bdd210dda8db869e0a84ae50018300fda2),(4,0x281181081941,0xa0d80078e3d8185a7cdb76e60845300278e9e618e7d92981723e836ec40005117eb308cbd042015997a80a),(4,0x912902881481,0xdb2140c0128f80006d3a4a600dfdee9b6065f3b7186dbe36db68981f70f66e8db36),(4,0x182082942922,0x9b3528cc06e460006ae68098a65e6c588017a24fc95802c4bc000e8bd561d004ad61d0f6e27d25d02db00076dfda),(4,0x904882482282,0x80356fa01532442a700008ff4f4449cc0073bbdf29be66c03588d1cd82d941c83366c0177ae7ea62cfd8000672f06),(4,0x84944924914,0x1b0053557fb9000362f78c8db0321dff3579b0407b60001356989b6002d27fdd0a06c56a1be6),(4,0x884484284184,0x8a47002f5df626c0062e7d1cdb683e6e72d20c34705ac109b5543009b6c000779d18288d192),(4,0x407207107007,0x300623d000be7c02e0a3f28c08c0a0000fc78221b6002a01e2b6231b172129acdc04246a0dc8de06c743496),(4,0x217117017707,0x4240114180005dbe0cb036000b27e56db5750c21d52dc0cc3fa1f000131ff536d9b41802c2fd82a),(4,0x127027717417,0xd811eace8b5b110261840c9b625040cfb68812a6c84cbe1d8c118000d26fc7981f6f210d004431792),(4,0x47727427227,0x34694bc6346290c0000fd7ea6c16d8012507f136d83b355bd048000438f161001b17b649d1680520ec000511a872),(4,0x747447247147,0xd030059fa69b6c550091e9c000407dca78db6db34c1cd84d1d36d4cc011a6961002),(4,0x477277177077,0x11b72ca7b790f6460428f6adb601de8ba0936018b7da9430f002abea736db436c00915f96),(1,0x777,0x6001fbe5e64800245e8c6)]),(2540680,[(4,0x400200100000,0x1a278002337f8804c0c27c30dbd808f9ac14675b5a223a7f682480274e3fb6601cbd7b6862287b000a25e500a),(4,0x210110010500,0x363e543505597ef6003f6f9009fcd80414c00181f4930028e19eae230008657c1376ea052cb001356000106698628679ba),(4,0x120020510410,0x14d8e8000689f15b12193840a9b002943cca0c01f6e8ead86d9cde2a88d1ea8a0db1b031ed7d82),(4,0x40520420220,0x26dd2d809ff21a29a80c4f534026dfa2836e150dba4db6f0a0c130b5d41da),(4,0x540440240140,0xc6fe9c6f8555f6e93058dec209da46c014c75015000e45f66a6d8d4ed97a08db01e7afc842),(4,0x450250150050,0x6d8002678f511b4610db05023a7cc52334f5f0025f8d805b6cd5821c577428a06c37eada52),(4,0x201101001550,0x1436e1403df9f43260dea78cdb01727b9765bc6e00101e824c0c90f5a87a688e065c0005a8d1cd8012bd8f56),(4,0x111011501401,0x33010842c00136ed8a196b7430001777f2901d1b8005aba21b60079a6fc948300cd2fdb031e68c00c61a3a6dbd686d8a),(4,0x21511411211,0x4c44211ce88483005c4de69b260f076814db0210373f88180e60e9f46cc9b626c06eb86fe6),(4,0x521421221121,0x6c9b347e98fb9039f31e412930185a5f3180b1d380069e3b1ca6850060a85ee984008f9e000a1fe290d80ac2f000128f442),(4,0x441241141041,0x13000cf1f2465c65fc8136c867dcc1aa4c601280e82e6c04b7fb6446614af30786dd2),(4,0x251151051541,0x286d89b6c007e3ed40e8df6c8860e6c0049e78ac018f68ed6012abc005d79ee240004bda80a),(4,0x102002551451,0xd806759fe0daa736c014bea0e6c8f55832c83ec000611dad826af00145692c436f4d804dcd7da),(4,0x12502402202,0xc30fe7461f0e80004d278a607dad7b96d8f67980100ed059b70bd4a8dc6ed8ed6bc00122e889b6ccd8f20f6d2016),(4,0x512412212112,0x400ac8c0007bfd3d6c113cfa82a6d86620e0006f1a819b6e536db0286c536ccf67390cdd356),(4,0x422222122022,0xdb60cdcbba831b24a461d132e8010c049e58000d2ba526c34a18e56103448d9e738da0bb06df3e),(4,0x242142042522,0x134343336ea006c4ced2eec0a20362cd42cdb6c931affc66898b43476f9b6c4401ebd6c52),(4,0x152052542442,0x360018afb179b0004b63d9982338f478c41c01ac63a059b1098202c876a3144ada324db6dcd8026d5d842),(4,0x4552452252,0x6d801007fe9eb06ed2318cfaf5b4a33c02c8de7a98228fb97026b66f63a60462a37c56db6051c4bd8c6),(4,0x504404204104,0x1b010f79b086dd2611f5c00025a3d92009c3ee8e48c002a9de26d80051cf5730b85f21ab4001747a2),(4,0x414214114014,0x12e0021e79d0db6c691021d049180b3e3cef217e600001db7e930acf7bb36d8fc16e0d11233f565a307600db8ff82),(4,0x224124024514,0x3837c10d5288b018175014008cce8a9884ea5d83b0036c0001277ba6d85e4fc000bbdf0300feed00a),(4,0x144044524424,0x11b00f305a812c83a7a22601ee93f64805c75800c25cc5987415cd91360981757b6a6c00978792),(4,0x54544444244,0x60804c3079d0c926006d17fc6046e1302a4f80002d3f6304dbbdb772007271e0a00665ed9a),(4,0x554454254154,0x104dd0c0037b349237ec9bb6c1f8af436788001967ccc4c07e000b5bf5c8db710cc7e0c7412),(4,0x405205105005,0xd496020f5f8016637fee405bfda71b6440b6ff4433222db34c073e7a02028eb9ca),(4,0x215115015505,0x1050bba00008cdf4143930294e6ec46252875d04936cc40001f5bc5311d8f4930db600170a7f2),(4,0x125025515415,0x9c320000324780805827b84c25ddf7618001b4afe2a269ad3e5e418080034b1f93983e4de0005416983b45c862),(4,0x45525425225,0x26d0c513f001fae6e981292f84004dbf5409ca31d8611d312c1a00416eff1368e),(4,0x545445245145,0x1185641e0004da6826029b27b666d67aee62d0c05d05a1a9b6dda618002909f459288cd48dc0045ef406),(4,0x455255155055,0xdb25073287fd8a200d18fb036c5b198007e349502f29ec8848c06c3cc1f3280020bbf236d9a),(1,0x555,0x8001eeffb9bc6)]),(2885256,[(4,0x930920910900,0x6d888db74d8537fe8b3007e3434d06ea6d9a6db618002e3af26),(4,0x380280180080,0x36c0fe1f184006d8ade11b484db00016dbece51e0e001d16103a32268df9ba0f69a7e40fc43cda2),(4,0x921911901880,0x1b029892d8150d80059a7ea6db313ddc000d434311bc64013f8fb0b36dca6c00810f379812d51e903a),(4,0x281181081931,0x9a801c60df451b6da20200016699e691b68f93836006bfdf66cd0cc2be001557b042176b9800420e826),(4,0x912902881381,0x98020cf6e230013e2f24c5be7b0001387928c0f4c00ac5567407301c11f475b6db4530fa17d4006000b2d80009d9a4a),(4,0x182082932922,0x36d8063aaf420801bc17494619180a9f8006a1c81a6082e60016ce9e4b9f40038867da981ce59cd8db60b0441d816),(4,0x903882382282,0x860023bf9189435d86ea86df1b669824cdd1828000885f34d81b347a421dfac013dfc812),(4,0x83933923913,0x4c0131e8a9944b69e909012c25a4917f9b966d93ebf5c44106a761dd36e6412b7b39a84a),(4,0x883383283183,0x100e84c000fd65049e096b8f4123de3c0089f6194da2b06d590098e4bf8cdb4ce69db4e36dda),(4,0x307207107007,0x18d9a3706c831e739dae61258e000ca78d9aa3f004a33a29300194e906ca02479353a2108613cc37618518d1fa),(4,0x217117017707,0x31019e002cfca0336bc213000860e84498a6b8748300a597a22706d805745d875c305f1e78880253760023642b539e103a),(4,0x127027717317,0x601967d9322062400599f50876dead802429ec4db57cc8379098011e57a791b2a38bb416),(4,0x37727327227,0x30b67999a807672ec426f23a0eeb262e6c004d0ffb10008d0d11cc025a3d89b247a7da812),(4,0x737337237137,0x2300b8665001b63b4d1ea069b6cddb6a9b6d5b03df7c003f190c1c2002c1f411af3d82a),(4,0x377277177077,0x9b6c9360002387ab9b6ddb61266c007b5a722001125fb2f773e74d8056b9f918d190dca),(1,0x777,0x1c76890d90f5cd97e80014f7dda)]),(2655880,[(4,0x930920910900,0xdb25b00009fffd36db7a4c94c025acd1b24d88ee1de8c8d0a2225e41dcc0f6dfa49b2c944b5026),(4,0x380280180080,0x30a00a97f70808de1d1abd182604283a9b62df907b1ee920e481b23e669a98abdd8006fbc83a821ca),(4,0x921911901880,0x130279be00013fe9eedb6f9cdbc684d91000072ef33c65aee80cdb13600a61fdbe),(4,0x281181081931,0xa0008c761040c1fb50203e0103f18c41840d9d3c0caaff20adb0662cfa0b1de68db130655a346),(4,0x912902881381,0x820110f5e00014be8630c0005497ebf50db475069d2767480d598b15d0c880066857ec9820e3040efd8a),(4,0x182082932922,0x13784269b61904b25840a9b00591d24c0f3bd8246c0016afb530492f6ac440dcbdb502536db66),(4,0x903882382282,0x2701e7b5d0411abed8a281b0760d533e6c136c2ba05a3a362c76b80089db985b9b01dd780022ed2d0575e104a),(4,0x83933923913,0x10d98f0fcfd2c5ada45e6afba42258035703a2024ef6d83301aee8e4dc8313b166b434c36dbe4db16),(4,0x883383283183,0x91df400237298534fa149b66e6029d78001061f136d833600424cbe1b6d8a),(4,0x307207107007,0x26db1c9c8ff414d800131fc128000887fc201a96c0035ab495341d15fad6c003d43fd2098fe8d89500a3b66b022),(4,0x217117017707,0x40c0aacd6c08e0001a3b78326da9347d8000a1d780c03fd3600855bf018362920c19803299a832),(4,0x127027717317,0x61b126071c8111800bfbe898632c6ad43c801bff50846c63466f6d841b21a4a409d8000d87ed1b703baa0e903a),(4,0x37727327227,0x9479ba07d6e6d13600800be4b280646e0e4010e27a1c8a0d07fb85da0a040c0e9760e86443000a357e2),(4,0x737337237137,0x149f0042787e4100654fa191080e6af7a83820600267fb64db12024ef6f19b6c00349de84d8000245f36),(4,0x377277177077,0x37368d90d79a000611e29b012e33fe4db68d40573c872f2f2e01d47453303ef721d0b51edb16),(1,0x777,0x6c000a63eca02035eb062)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g11ok : ∀ e ∈ c10g11, c10valid e = true := c10good c10g11
abbrev c10g12 : List ExplicitEntry := [(2983560,[(4,0x930920910900,0xc1b0113ea0d8db631fdce92c0c08826c0a80089346425de60000173fa11b6434f4b027d760d3260579b876c072aebdba),(4,0x380280180080,0x2840bed69d04c0f438018db444d8128ddb0481599e6f5d43600ac7fd8d950fa3b08898f4613d2df705036ee),(4,0x921911901880,0xd8fe66321aac19f7c6321ea609234d196cb00a884964f840e681b40d9d74f4326da086daa),(4,0x281181081931,0x100506df7ab600a957b653607babbe8a309b5060000a17c4e01fe614fbe8e45e830051ba1a9b000e35e29802545fbd6),(4,0x912902881381,0x1360077cd1483d9dc002b5e3c1cc22d5e00286ad434d438530025f7ee64d4db0543b98987206c3e6),(4,0x182082932922,0x6a96db461837cd9018c1a0460dd7a29003835ed59b104e734f36ca7795e886),(4,0x903882382282,0x207877c83f7b6c6d15f1a726c2c81800e45e236e9cdb034ac346304e1def1100625dd3530001c4f9a),(4,0x83933923913,0x6c02654346360033fd60e46ada000955de8237610c009f96792456601336829a8736033cba2a),(4,0x883383283183,0xdb6dc2a0c25307a19b39bb0a736c1ad800a2ffd4c00fd74428362cdb2e5021f85ca0008bbd92),(4,0x307207107007,0x168ed18cac63c0001d87e14241ebd910bf93d0e84350445edbe621b000084fecc29c7d802aa57ca),(4,0x217117017707,0x19e7802507f64d801a23e88d031300303d2d39b25c91be84edb6c136db23601e166d01a),(4,0x127027717317,0x6dbc6012d5d19f91b1390d0081b14db003563dc901f98097d75fa44004443f56de2),(4,0x37727327227,0x1b6a03acc0004c2d8711b866db9842ef78f359f400016c3fe641698005997c121b0001e7f82),(4,0x737337237137,0x38c73568890028b6f40440438768040793fa2a5008cce6faad81ceb00324686e6c01637df9b23e195a3a),(4,0x377277177077,0xdb50c6db249000142fdb0022b7b166043e73a5be0002cb7e26cfa51d477b201c3de0005c4f56),(1,0x777,0x58007bfc0017469e6c1d09a12)]),(2627208,[(4,0x930920910900,0x64c1b7230801b29c004c2e62cc09078010530c0f36013becf34d900f7effe4047d039a20d0fd0dd401befe000145fca),(4,0x380280180080,0x10d8dfb74d04a0c5324fa09c903c973a4086dbb36c29ef4e81086313c2dc832690026d82),(4,0x921911901880,0x187c6798000914f960e35b000c3f456b3b727d1b30a2be8681fc8e743a30005a7a02421ee0d9a601c771ee0c45afc85a),(4,0x281181081931,0x4d816237b6a991d1cfb0106f2000810ce1d6c026cec78e0048a2d1120d0c7af30002dbf43a10c844d1e8001177f2),(4,0x912902881381,0xe3d7a2c00117f62c1bc7803f21e401a86c84365a1d4ef7300dcf4d96953c001cafa0598676ef6cc30011ec9a1a),(4,0x182082932922,0xc0251d04c36dfa3000203f8a01efd800379f4026c86688ab785ec310c936010189f8d8600849e8b6),(4,0x903882382282,0xd36a6c00e97db1642630d19360172690126003f6f430eb1e000492bee9b6d998f5cf422),(4,0x83933923913,0x230cdb6c00151b7dba6c3759f000224ed5b7e9001e4bdb382193083d646ec982),(4,0x883383283183,0x9ab739239ae7c9b6009ddf609b00595a026c04fa9dae0002e7f06323d86f4c0d069a3a),(4,0x307207107007,0x192641a518b5a0f6d82a1b78b6dca6c008936116027d68e92377e00639d116d800421fb2),(4,0x217117017707,0x306e9d4288daa6636eca0736d99b00295fbf36026b7dfa4daad2b8015957a190126ec0017f3a22),(4,0x127027717317,0xa18274d8010add30da1399d1ca61bcb4766d6069b007274f91006947bd4803db77b6360053fd05e),(4,0x37727327227,0x18e5ce8db6d1203f6709b00123e9f8e613850c186ffd421308cbf37086da2),(4,0x737337237137,0x236d2fb75e88411c54cf60d003b0ec0858085b9944b4643d6640019d8fe2e863ff75ba4a6db378a0cee804293fdd00a),(4,0x377277177077,0x3607a6df7880915c00210763e304254caf21f2db70900837b480860f526db1e88c0549bfe2460112affa6),(1,0x777,0x400fc7334800047d782)]),(2954888,[(4,0x930920910900,0x21fd6e88941ba4e8d80818ef93301e8de881d0ff001733e6893052543b081923252),(4,0x380280180080,0x8dc360234f688a0003f23e0d0761bc53018a360eca1682ce4041af1c8106bfec0a),(4,0x921911901880,0x1c145d8f4228d87eb0a7920731a17000234fb30fd000d67d2d8fa77002c7e8458cd9fa384e7902b4113f682e),(4,0x281181081931,0x1b6c8c0671da08429be8fd98004fa5e29801d25f12800222be0f24052823ad3d2f7001293ef36),(4,0x912902881381,0x2c180de7a3c360069dec5086498006949d14c40938cc1db6c0c67cbdd317d76012ed69e30eb60135d7416),(4,0x182082932922,0x1027ae006d3a316c0ca76099b6001b49f9886c00b03fa533082bafb0153007a1b4c5b026b3a4a),(4,0x903882382282,0x1b602f4bda9940d88600664f40340813600785d0126dbb36127ddd20b4c36421b2),(4,0x83933923913,0x300a79cfb02066986dbbb6412817457318f9f00100fa858993f001607836d92482190dda),(4,0x883383283183,0x11b649b600315de2cdb40682434932e2d41b70c4372600409a026dc1b801b444dda),(4,0x307207107007,0xd779706a425a3059874800c8af74da71fda12c9483c00456f6acd802af9f14142180101f412),(4,0x217117017707,0x23fd190d50fc018a13f98315d1c11935103215ac0828000c61ee860d891b007f9e104a),(4,0x127027717317,0x340922de4254702273c7a094db1313253000af3c83d4dbf1806c3d000067df4641c74300174cae82424743a),(4,0x37727327227,0xdb6d9070005631f788f3bc8192418012cdf4e61b6c18185dd08db0072d744736603f10e6c61841ba83f6),(4,0x737337237137,0x26c65a17b0236c00d2978a6db1300f72da3b5400287f442dc0abfe1e80620480061b2b44fda0d6),(4,0x377277177077,0xd032054e411d813f1bdfc88016263bdc4800018dbd8bc3edd41b6046e9086e54212),(1,0x777,0x286e8da0096aced012)]),(2725512,[(4,0x930920910900,0x11b828bb1e464020c5800584e906a6c0024ef126bf522e854a21cc000acbc88c0ce3ed8a601107a1b901999edfa),(4,0x380280180080,0x13279a3501ec1150ca12d8270e7ae204b53e646c1cb270001546809b000f15f42800ba8f4f6),(4,0x921911901880,0x6088bb075b6c536db786090c8db789b4da26d803494fed212c86005149e4e),(4,0x281181081931,0x511ec243b9f9d90c001b7fdb14006d3e0000b93c1a5679e680ff3219b11f6dc0010dad01cda086f48748746dc2),(4,0x912902881381,0x506db16db6c00a469e8860deb686b1c004afe874d91ccc590e5b00875f43350002849f76992),(4,0x182082932922,0x581b6537898316bd4156db609801b71e8236c00b577c517a5e4186c601bb755f45a),(4,0x903882382282,0x2019c9ba11699b1c6ac02d71a41640fe020dd19a6d8000d3df8a02bbf603bdb5c8126db9386),(4,0x83933923913,0x1f49802aed1828d402601d2c785b6c005f4f1640013c7c4436001ff0bf99197c81c1b60240bfc82a),(4,0x883383283183,0x6d80051be6b3000054e7fde4600037df25b3951b00417ed88501207bb303c71c8221cbb01067a148010e3792),(4,0x307207107007,0xcc13dd016053ddbde288d09800a2ff121b4d41b1b6c7eaf4d011141adf47e8d320ea5a7412),(4,0x217117017707,0x6061c73d30210b434c361e9654f4258360005e23e11832035f0cf4b78322d3281d30a1df6d5d903ae007dd6c7a),(4,0x127027717317,0x180c0f61c3a082cfbd926042ead7da981e2f50152004a0350136d923b56026ad415122b840d8a),(4,0x37727327227,0x346b650f6466b008cb80016ae104118a278bbd0688c89ed13080546db769b6fdd82457d92),(4,0x737337237137,0x104513b41cd8c132e08384009b019f543e8c6c03ff1be136050efa3536f56c04f087214600607a3a),(4,0x377277177077,0x32b8270016edac1a99c273235025b6cdb6d136ca1461634fbc68011ace842097bb5046),(1,0x777,0xdb7a66fd1c004cfc812)]),(3053192,[(4,0x300200100000,0x1b08d65e5050a0dd0af3cc8db9004e0e4d0d10d814bb6d3cd42c3fc666b00469d00cc201ffe180020cec12),(4,0x210110010500,0x10d984f1c86eda6d89d2237e6ca466fa0f530747c00cf180006d3c22313d1d51dae),(4,0x120020510310,0x1304669f0bc8f07c00c4b7e26d88538ccd1d038ab00133790d9c80cf378d8ab8e00bcfa3b9b66a36c357757d4e),(4,0x30520320220,0x6c01035fe0db68a02e9ed156de331af6f4000169feafa0c805100136ac20936c00669bfca),(4,0x530330230130,0x28644360477ab7aa60ea35ed9e41b66936c600b75e843048a7314980d879f83f5005b87a5a),(4,0x350250150050,0x6c09c3db236c936c13ff8007cfb1ebcdc43fa152300d0a014d801287c960ab2f6c1e),(4,0x201101001550,0x8b00360680be82900d08f0001a35e2f400959d06889f61834c38d30db6000e5af152606d1b60065e6c4a),(4,0x111011501301,0x11b7303e082ff9400649a31000115fe2982f9f0016b1fe291403b0d10e41d300b65786042),(4,0x21511311211,0x8c47ed9a03d6db0dc2f8c2034c12af9d1e6d861bc23ec79b6022fe01f3e809b6067f4f88c378e),(4,0x521321221121,0x601c11f0003be7604b280eb000959d0298195bf0000e13d82ee60262730529acce79404595b4029821ff602d47ba30595ec029927b2),(4,0x331231131031,0x60a0000952fe886008fcfb342ebb460ebdc01576c3166dfa732660c1304c1e01d0797a22192),(4,0x251151051531,0x20055def86aaf5cf236ccdb37f4db9b514cc3acbcc25008f5dae),(4,0x102002551351,0xc1080d58d1826d3e99b000212e87302821efd91a82eed0e68a80d1db0c014c85a721b9b6006887f4e),(4,0x12502302202,0x30f9030820040669a0aba0ff404a05abfb64d8329fe0012987d1436cd100329e86303867000a2b50e6),(4,0x512312212112,0x8005e5e42d60672c005fbce12309f387083c9933071ae72b16cee814d8000d6bfc74812),(4,0x322222122022,0x1889fffed8db608c019cfcdda2003d36888c2863035567d00230db9b600ead7436),(4,0x232132032522,0xcc36ab040790e9220360e4227600d104c021a6180ca8024ab6c3b31eef324db60096093c4a0038fc002e4d39e),(4,0x152052532332,0xa041cf47461d8b610129b6c9642f98a109fb042ac7501580d1dfd929a83360223b6c0a),(4,0x3552352252,0x4db55b619397d0d36db174be0014e9bfd64004c81de89a8730001207826db0aa66f0280269fb1e),(4,0x503303203103,0x98080fc001d568a81f37b0000dbfc50edb00eaf9c0802c1350166c1c967d2033013aff6ecd01b9e01d434d20daa),(4,0x313213113013,0x21b645cfb4e684600463ed92607c67390d3601bf8d1536ecc140fb14d800d157f6dba086),(4,0x223123023513,0x8c908020fe00c0f4669043136ced57d64344c36fd60a2bc00c3f47da6c0309768adb6c9e),(4,0x133033523323,0xd8320a4b9d90a213a344a82e6d8581b6ed00538f40a408f51223a37c98303f91a0a),(4,0x53533333233,0xdb606c535de884d8017957f11081cb9803b1e60342f951004bb16c4b302df34136dea),(4,0x553353253153,0x4c0457e0009fbb02201b8fda26db31670c010b743079235a53800cb8b46322a63183c02183fcc6193e),(4,0x305205105005,0x50c0045eff2007e96b07a28bcc0058700f750c0794d0d981319cc0404029b011894fc150d82),(4,0x215115015505,0x16ab1c8608dd6f16f0f72c0436c1c89d230000a13ed9b013afee5f46dca),(4,0x125025515315,0x420b4139a3adb37f9f86808b036f13401c86c9240c0cc0f6260b81f208cdb5038123fec494008ef7a81a),(4,0x35525325225,0xdb03a64bd821bc7cf3e92a86d81b6fd904dee43836dbe4db000fd7db13606552fdf2),(4,0x535335235135,0x30284f42b36daaf0f5fa01987fd4e410e212abd169b20b80fc740a3002a13af686dfa),(4,0x355255155055,0x100041beab6c3ac74d864db6d89b002f507824157a1a96079c21000aa4c000783d20ba3982),(1,0x555,0xf0646360002dfd894e09c005f4bcde)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g12ok : ∀ e ∈ c10g12, c10valid e = true := c10good c10g12
abbrev c10g13 : List ExplicitEntry := [(2926216,[(4,0x930920910900,0x184e96f78a9cf2004511d4e642d01fc6d021b74b7b20c16fe8b141b94c7839b35b60002caf76),(4,0x380280180080,0x906005815ec4db62982b06003fdc832d267fa80015205ee886d8437d86d29f10c0037578a615c6c00461d31902812),(4,0x921911901880,0xdc51763d0241adfc012d1d0e986080143001747db60903a1c88e1a0001eefb221801979e6200465f2c0c6),(4,0x281181081931,0x36db78f2002247fb736c42181264968ccdb62b4c18a60110f5a88ae),(4,0x912902881381,0x286c5431a9b121218418989da0ea0a88065ad9ed9f60ca5f4b4db61c8395d411218083e7000172f2be),(4,0x182082932922,0x30c132fda1a64c906058d3f452307c31a3d4db4ac465d854414d1d1aabc8000340fc2),(4,0x903882382282,0x37054084fbbd1a9b010b813e48c612373f73607418c000f03ee7db197346e9b68db00727d812),(4,0x83933923913,0x70b3476000859940ae6d800ff3f24c36d48db0b6b43416b32ef7d0c99b38331d8768800babfe4040df2),(4,0x883383283183,0x340db0b697973039b02954ae6a86fec86650052bd11328018053fba1a46c0002177a306c6f2016),(4,0x307207107007,0xcab739080511a7dcbc2000356f310c609d989002c8d087ba6f412627299ac029b6639bd18a),(4,0x217117017707,0x1000eedf62300112650426c1dd78ba18c364f164374024c3232c015f7800329e649047e798983b6f9d2),(4,0x127027717317,0x6c0d9b21e932dffbd340660c8f9da0d95f0020a1b0ae0406c00ae5800089fa28fdac01fde86a860c3797dcc18d06ce),(4,0x37727327227,0x28181b6d935800c63d089060014afd8b234829337dceaf42410210214c00138f4146558089361b2),(4,0x737337237137,0x2017a2d400c05ad5e649400060e3dcd800f0b800048bf090c2d000013ffea618a56004e0ba83a6204ba1d6c096f64326),(4,0x377277177077,0x286ccc080fc00711ef35a09d11b34100ddff4302300929afe936033b307d56d8a),(1,0x777,0x3025eef6e6dc2)]),(2696840,[(4,0x930920910900,0x1b6c88d3e6e2331ea6010c5fd88db6d8b920db345c0bc80a46000567f608003405792),(4,0x380280180080,0x49839436d929d16c3b4c476000141ff166d8071fef9955f360f1d00000dcefb500c6cf00047fd02e),(4,0x921911901880,0x136cb6067bebb069b6c2cf195a80ad81d67600056594068c6c7000fff0f423a05b36000df57a3506000752f8a),(4,0x281181081931,0xd00009fbc9370a600c5fe90b0681d5a9d18905b9ac00dcf70828d409adabf4962ba3805116946db86),(4,0x912902881381,0x36db35858b6660dd8b574259b900aa6b7f4626300ab0818c1fdd4000a7b9f48d13ac04b60099fc0003cef66),(4,0x182082932922,0xdbc180a3f432d03cd801307e854e46671e82764a461b60db0031ebdfa6c01541f9ba08c4f46ee),(4,0x903882382282,0x30b57f000567f336d9d36d8ab06c0043e1e89b4750cded4c530478001cb5e0d01d3770a1457356),(4,0x83933923913,0x14f7981b6c9ea347d0aa60008a5e88824b9b6c440509c01083b0b7cd3032d8071efa0a),(4,0x883383283183,0x2d5e04cdd8058df4d7ef1981fb737e6db77a14eae00022ef5215f9d337dd1b66db0475091a842),(4,0x307207107007,0x10011a7ec16d82265e34264259810d87a1d9b6d18374f384d800306f92003ba5f66),(4,0x217117017707,0x12ab46c1a0000678fa4c354f6f00087f4531062d011493906663fe2e82936881448e1032),(4,0x127027717317,0x6c00c0f3d1466e03f4e82cd9faffb1d089b48f949d00cc2225f68e7dc9e0000653ee9b6c96013d7d82),(4,0x37727327227,0x36c01d99d0e91b03175fb87a6d92f124f602d016ad35044c18d1a0930307dfd10936a2007e3d82),(4,0x737337237137,0x1aee8002a17d96003617b8446c00131fe046c5cdb000d64fe0db6acdb003c6cfb200511a02),(4,0x377277177077,0x1b458321f4539c62300478b474a0011c399b60004a27c99b6e8c4037003556c7b0d0bc021e3dd1b000509eae),(1,0x777,0xc0b81f13306db16)]),(2795144,[(4,0x300200100000,0x36c0d800a374f4db164186388c13e557d866c10afca014d800ffc7aa6000b57db66),(4,0x210110010500,0x80036bbe4d005cfa1a340ea1a6c0108def16706d988600120bdd260000fd7a320199f6000d87a4a),(4,0x120020510310,0xdaa6419fc005cbb04e6c22ddc0014468c21b02d153ca0173065590df1b07a77f433241410c35ce8848d8001b7fc2),(4,0x30520320220,0xdb6c9c0cb47a00e6008d3d80572d86c126144c473c1b039821ddf00dab90f566066de69022),(4,0x530330230130,0x3480b403c6e6d99b026fdd8d4c0f9800410f373642368375145f45a10c7de51dd006d80020cffa),(4,0x350250150050,0xf9f9b350cc3d446109c7463c65fdb47ecd80326ff89b6687bbede0c0147b99be),(4,0x201101001550,0xc03008440ff123e814b06da1b0418cd802969f918c0402fd80041f9dae506d9b36c000822783e),(4,0x111011501301,0x136c4c0b9beed21f9f70011461e6f2844c336fa5ba1a0b6bae8d48163cb46cb6c00a13dd2),(4,0x21511311211,0xf327c361a0860d925a8224d818249ee60a64b60839cd03e1b0ef17778052bc86069a2),(4,0x521321221121,0x46c0113c7f33859ba7000208f13e180092fac1ef6c50567494d050337000167e9c9a1dfd7d168d2ba36ca341f639b2),(4,0x331231131031,0x4359ce43c834f00b47ed530ec4d0000d92f65006afdfc52f939803d1bde820044a5d18c5acb4002849e06c0351da85a),(4,0x251151051531,0x1b00465de26d8281169800b674d36da246002252f35b6c136c001e01e0627b9b00002e4f66),(4,0x102002551351,0x1b01593efaa48c7436c8db7c02e40e8291893eb17435301cb474b528048df18611e00f9e9fee),(4,0x12502302202,0x1184bddf20437cec1927802a4cbdd906a0f4d154db6007a67d46e9e40005c4be5280322b500300ce3a22),(4,0x512312212112,0x1b005795f26d8018d9e4e10de2a0a40066d804f54690fd81e175034e83480bcf5cc026f2ec02),(4,0x322222122022,0x13600527c2db6e9309e9fb6ad00e8b4b66a089b2530089f4a309ac7a12),(4,0x232132032522,0x4a02c569a366e32ded6b0623000aabd8c8980bcf5760d3201a49fbdd98d40f00316e8ce4c004c7f35b00b33416),(4,0x152052532332,0x58740c5c0df6e897db00e64d86536dcd80a593280926c96db74c4a6b90dc3fd90c1c80f1a1a),(4,0x3552352252,0xd8001639e861c0f37f68aa6cf0bd39d1178d431c005226d212368c0ffeb079b3bc189a41e9b6d96d820b6),(4,0x503303203103,0x6061fcafb9b04455b3f48407a34241b6e980aae76972a3283591a38d15f8004a1f66),(4,0x313213113013,0xc31900046c378b60144d8a01a60f14342479b6a00020453e1360549d47d5f6cc185208fbd09981e95d006dd2),(4,0x223123023513,0x9b689c09313b36846d42243024ff90a259810189aa),(4,0x133033523323,0xb89710086694da003027b34c4db66f112e98200345b40430468002eb078981518600070bd392ed6e6c000b54f336db96),(4,0x53533333233,0x1103bbf8c000540d008db6f5e6cc070e000b57604db600010ff833610582b000547e8c2edfa0e52324e9e4216c016afb822),(4,0x553353253153,0x82eaae844c05506000b99a4b040db600007ebfc8db000150be9d30260ff4d7db014927a8526a01f539d74666003f0d80020f34a6),(4,0x305205105005,0x60ed3f6ae600124fb571bf6436040227f6c9b0403b8da0336f90aaf3000008c7d0db60007c37da),(4,0x215115015505,0x8300f7380e812606e9b003ac8fc9a580916e79d82210c056edc0001fed35d8792c868a860ec67a2920da2),(4,0x125025515315,0x8c0bf00374f624890344007eee0004d1e430c02325fe9db6006f1a3902cdb21fa60887c00ef1a78240ae3f416),(4,0x35525325225,0x420cfd76d05196f00069f7a26db04d822086cdc870808df3dd24003993c9d814b1fb66),(4,0x535335235135,0x2298d0016fbf7fac207b003047901b0c38f6010006c2f4465380bcf60dc775e01473474a2d4ff208b01aabda2),(4,0x355255155055,0xd81a299ff23000d8c7bd6202e4936248cddb75f210e46c0b1adea0e6c05bb686981d0fc000c83ea6c0339f4c6),(1,0x555,0xe0c147b3f45a98007e67c2)]),(2897544,[(4,0x930920910900,0x4f051a55a0aca5e9a334c06f2ec14ca028436a6db54c3141c006e769b0fe8dfa),(4,0x380280180080,0x705254474348364843336dcb8d0002dbbef27203236dd9802abb840ae),(4,0x921911901880,0x624fb80450f9ebe6d8a500010979860000f5be4941ec3ce7d7d10f6143f9bc508d9300101f2045800bdcc2076),(4,0x281181081931,0x62dd5737ae8c01416fc1e6c0407a52a104ffd2191000273bd59504380065ae874c185f90810db66),(4,0x912902881381,0x1002aebe4d0400a1041840ac43fec80cc002e67c199365b800469a318792fbdab364e06f0007cda2b36df2),(4,0x182082932922,0x3140a6cac02f7202980805e00c33bddacc22fce933d7ac01a38688b0dc1c00def46288d891bb6),(4,0x903882382282,0x4f0349e3462304c312cdf6000207d881c33cd9e6c0a93c83636003d21f8c62390dcd8278cf46a),(4,0x83933923913,0x602018c000773a0b20d8135999fb4465e86d18200033e6fd48a1ba433de72d40dc24000e9ba79b675182c000757a12),(4,0x883383283183,0x18300d88a7d0c03a44d42d086e5a64f0c186f0b761cc033afb9421b1626a),(4,0x307207107007,0x14c3985a5523b0d7ce0e9e00094da32782ff23a1a6074aca06acd0e257b68b6c5283236c042fc00351d8e6),(4,0x217117017707,0x603f5f8001c4f4d36c03c582d4313602d61b405304c266f03b6c002291e29b0102bdb15b13ac71a87a),(4,0x127027717317,0x4d273d300fa7c8233007735e4003c9f50000a17d52c18086c5307f4c00dd3d0844d92),(4,0x37727327227,0x88f1ab41b001e4b4b66f1001cd874c00409ccf3d93ff73cc540994089b601079cfc0609096),(4,0x737337237137,0x26dd282bdf3ade508eb66dd817625f37000a217464c2bafdbc28604a22e874c0f6ef0003e9e9071b6002c6fb2),(4,0x377277177077,0xdb2f699e41cdb662e6fc836a6d9a6c0004fef030c02ca2d40536dd1b13bb3a22),(1,0x777,0x200d7fd042080e7a1fa802)]),(2668168,[(4,0x930920910900,0x261265abe674cc3d5e6e9308aff0007f7e5a01cb5d8644300474df8b6f5e4024a1e1078b3f80021778a),(4,0x380280180080,0x10d80046ef47cc03e60ff28c939ab980097bcd9b64236d136d18208660fde),(4,0x921911901880,0x40c00030c79b6062db80018f6a12b60205bf646d81c3de7903b1d70e429a0db84430245f00410a3c8d8129f7705a),(4,0x281181081931,0x4340fc983182fb084cb8efef684dda6e282a217441b6d5384c8db000341c2064430018bf432),(4,0x912902881381,0x729590c0db2736b6f73000303d0c8db74d9876a0c6c7e30004a33474da38373f61498e15bf47a),(4,0x182082932922,0x983611507a12a1ca86dfb3409d934d43083f80db3a0536db6a87eb40008d6782),(4,0x903882382282,0x236001609f04600deb47a2461946c084749e6c664b00665b04a300896f6ee280113f60cc9412),(4,0x83933923913,0xc3025b3ce84699f980081ef34a180631da0a8168874a664789a492a74009b93d8a6c074de7e985a444b95e),(4,0x883383283183,0x143761997344c011838000de7a311935225290f6af400371bffa6923ad24d804566f26),(4,0x307207107007,0x19192c36c000581fca780a9156c29808b5b5034d0192e0c000249ee731681074749b746d92),(4,0x217117017707,0x9801021e08eaa61022212e6000128fc2c30527e001a868888db81aff807fde804d801623a0130004cfa62),(4,0x127027717317,0xdb6000c3f7b2db175efef45260cba7ba36c0003a8fb520a1a2d0000993f7446c08e22ea0aa0fa3fa0a),(4,0x37727327227,0x31107e852e1f8048bd1ec4300b2d3ded0db2198a25ce7aec97e3500361fd883424d80c2627e9802ba3ec5e),(4,0x737337237137,0x36db130509c009c39087200511841846c0089ffbb36335796000133f79982711800470f530c000250fd2),(4,0x377277177077,0x30269fdba23002c9f74d36deb8872e6d8047f8feea002fd9de49421a31200026a792),(1,0x777,0x332e6d0d803085a7a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g13ok : ∀ e ∈ c10g13, c10valid e = true := c10good c10g13
abbrev c10g14 : List ExplicitEntry := [(2995848,[(4,0x930920910900,0x62cef940c906dba6dbb305fb840e9b024930bddb0c0349a5f6cdb66e770321aa),(4,0x380280180080,0x286e491964512da81b1737f6c8d8011f1fc708001ceef7650020a4ded95003217a839b6006e9fe2),(4,0x921911901880,0x8087c7325b619060f44a45be8dc2d80457e78a100210760246f54c00cde789b6000109fc2),(4,0x281181081931,0x67e2bcd930310a13d5b6d8d3a215ce71482ec86f2407f9b677ce373a9f6a2930d34fba71163a72),(4,0x912902881381,0x3f1c8300e6953fad830009c33cd2c13d1dadb023d2350a6db6d9db7098288f645002fdd1d2),(4,0x182082932922,0x1b60353f13dc081b074da7d0536008e567ab100001837aa6d8002535f012a64301142e7aa61b62db003366f46),(4,0x903882382282,0x308244c000a4cd854c4122db60626d8fdc9d90cc80e476003761a139314050933dd421a2bf3c006443f6cc8644fcda2),(4,0x83933923913,0xc0e81f20c30000c93404e7580d01a83b9909a87a986010dac00069dc0b60785c00419a5b30db23a0b6),(4,0x883383283183,0x143397ffcd81850f73db29bc40fd4f9017360054fd872836d8b3201b64e),(4,0x307207107007,0x6c9cd824311fe49300255682f60b2bcc0006b9a0a81727d800288f23005789ea98771643a36db06),(4,0x217117017707,0x10c7f47982ed87200900722fb17ec80c8c8bd3e39d0adb6004950f42791b005e2de0b6c9737b721aa),(4,0x127027717317,0x2310c45bc8290282180068fe50124603a5f8f9143649b60734a600024af5a6d83cdb1601846fc822),(4,0x37727327227,0x1877ff00101e849b6ab0dc1c86d8c005abe0cd8047dd7f185abbd1684001b9db086d8152d7a32),(4,0x737337237137,0x6d883dc668e3a8e02a1f7610900c4e2ff91bb48db60dbd8e855f5074c0a61e000ed5b0890080f5a3a),(4,0x377277177077,0x86c036a91f76c0f77c000b6fe69657600edba3b5b0014f57d92006f85ee906052378000411f17e4c0005f3e46c040a23eee),(1,0x777,0x1c1857757ec31b4822)]),(2537096,[(4,0x300200100000,0xa0c00cf37e01000c47dca6085b7d086c00097bcd365471fceedb222a1b6d963543e41ca),(4,0x210110010500,0x123be007e30402360003c5f64dc83bffc4e76181eef6f5cc2cb7418103a4d8007cfe06c1002),(4,0x120020510310,0x1b0260974550cb17edda200341fafa4cff801634ff444105df3c36db6a9366941bc85a),(4,0x30520320220,0x1b6c861b64e3277004011bd50236f80096f7d3425116c62c222b9e3a86dbf48360ff7fc81a),(4,0x530330230130,0x1cc42760010d3618a0d8003299e29b140fba08817bae86ec5e7a0001effcc46c003109eecdb04b8574410dea),(4,0x350250150050,0x188225aae420989d291c822225b9b6246d9b248076d8be842368886c0007adf14de2),(4,0x201101001550,0xd806817b74b07adf003921f4480d4fb4086db562004320f67622b7efd200b1f580cdc01e30dd08e),(4,0x111011501301,0x4003fdc7c56db5dd265ca085012c720c10004d07c9325b0f000d01c0db6b0174c00605f370b75ec19a),(4,0x21511311211,0x1432012b597d8530f4022ffbe60e66db06399318216ccca1e001315ec0bba01314e40000f6efea6003427f20ce10c004637d186df2),(4,0x521321221121,0x4326400010b7c360c38c0033fe854d80b91d940644a1cd9936ed3600b363f1a09fbdb430a17db26),(4,0x331231131031,0xb34fd1998453b001527281936193ebf4629b60044582002611abf90726c0096f5f466144be804dba),(4,0x251151051531,0xe6ae62d20db631c76d10393a0b18d1a39b600644f14a0db6697e747a217d9000034fbc136c0874ff33e),(4,0x102002551351,0x18f64002bb76981e8000306fe7987b1f355c09b32ea049b000205799b679567a1a9b6a70ff42be80a),(4,0x12502302202,0x1e24005d418c217e40000b93f7660ae17b150002d47bf66c0642d3e010d9f79897a1a21b7060fd9801d0f406),(4,0x512312212112,0x4c00c7ff82e61bd6e00034b763d8347f2084c81233d82a4052abc87b6006eebfd403485c0008c0d154284a),(4,0x322222122022,0x1b06fe0fe82492bc000cb7d5a830d05020007a2dec917f980052b1fcfd8f53f99a6c8e6c018beb06a),(4,0x232132032522,0x80af1a41b688c02ccfd064045c7c8346183004822fd120da0c8a000c72d81236073bb5a12),(4,0x152052532332,0x180ccbdd36c6b1fb000457b6159b628840cffb47646000f47e4991f246001733fdcd1a3a1ea),(4,0x3552352252,0x194b4b80055dd0d5906dfa200198f000263e886c0885f6e1260614afd833011695d8600986c0007d3d1de),(4,0x503303203103,0x1005b87a2886e12800e6fdd980f877b5698002527f9b6c001e2fee92d70220f3230df2),(4,0x313213113013,0x680002c7fa6582b8010b3a219b6cd4814153a0ca4fe738646c191800f86f7583517f326),(4,0x223123023513,0x46fc819518020d34048067a7000668f452db0083cbf0843d0c182db3ae894db005867be86d801263fc9e),(4,0x133033523323,0x4636d63cf1205d76e001d7348750018bfb62f6d813eddd3986d5c03ede8210d80113f41263228600245730f760266fa22),(4,0x53533333233,0x136df10010ad7be44449e1a78f9f41bb003f2fd9f36006c17bb6c1f85800f65d0136c00020cf831ca3a12),(4,0x553353253153,0x1b0002bbf244e4e4357241b6ad8121fed59811573d1386c374995a1fd85b48ab6002387336),(4,0x305205105005,0xd808c7da3609adac029b600052bf15b615e4bad2d364936c00a2b454c6e6ad092360050027da),(4,0x215115015505,0xdb646d83fd25e844c0f9f181514fb14c0fb3ec306002cd83dd210c01733dc3c71fcc0007fbdba),(4,0x125025515315,0x400253fb836c93c45811a28a000529ed11003a8f6480012778a61d4738260004bde2e),(4,0x35525325225,0x8a1c065cc0288e64a029bfa40c013dcd1b244163e8d8db048c01026a02b6cb01a),(4,0x535335235135,0x405ae5800418b6318807466fa138801c8bec44646a013d25141b26a18004e19fcf360969321c04378e),(4,0x355255155055,0x14012b3c001bb8ffa4000a85f8cc8cd005f574030f15c8001f7be260110f8015777ed9419530d7430c1ba1ba),(1,0x555,0xc180006e4f706c01a19bd82)]),(2639496,[(4,0x300200100000,0x139b719b61069b02a0a688980737b08b0e81eb31231a03cae4746ec8c16978015278d8c05f001a07b1e),(4,0x210110010400,0xcc085926001a52e88321047001607466c2d1e40000260f1094da3848c038d5a61b6017c85f362526011a721a2366),(4,0x120020410310,0x100067fee6c0037ffab6803dd9c00129347285006d7bb6051286098f42ec014209ef0017ab9f28ab7600daae8c10d92),(4,0x30420320220,0x6c00f86e8b213d161acc2cfb6c584200baa2bb0e4b06ca001ec8f349b723f23d41a),(4,0x430330230130,0x62b05ec38491990d9b30542f7dd90009fbdd2035c7001456c3a8c02086a04cd8002eaf3101d5d90d9a),(4,0x340240140040,0xd910601019ffe19a6221b024a3ff9936de26168d9c831b6dca2086b033ffa82986db2),(4,0x201101001440,0x22fe02cfc864e6dcb3037368e983654b424db6f4d81feba5b30119e70808db4060b4fd826),(4,0x111011401301,0xf6d6d01a8038b36808c02242fb21eb7b001a0213dd26ac124f438809c9ca066c200259e1f0200013c7db2),(4,0x21411311211,0x49c1b28439b6e980870694856cc02a5e880d12987804e2f682936c05f4bdc0206c09951b4f6),(4,0x421321221121,0x300dabe002b97f8cb5b2080191a0f203608014b27b12360003a7fb6308c86db46d80021a7f2c8dc89076),(4,0x331231131031,0x565b170043cf3d0660e27d8009db6f8432df00f4dec930600926be4f23025cde10312038180d0599f74032e847cc8dca),(4,0x241141041431,0x61a16c3661337000f31eddc200023f7c0d0be84600041ba81ac8d8db6d536f037d33404d87d08e6c6a),(4,0x102002441341,0x6db8515d0c5361b3f9c000debe45836d9bc4628963be74b5ad1b3748304793daa11178035f7d9a),(4,0x12402302202,0x482e51bbd04903426d1aad92ac7d086c04383c0001447d260487fb45b012a46f669b6db710d82),(4,0x412312212112,0x428109b04af74f41336db350727780055dd0495cdc8007603ed09f2228b99a6c153b65c82a),(4,0x322222122022,0x989cc95c86c4f9e83ccf20aa57c8298373682cc2ea3a3814734a4d80c9be8fa35a0146f8004fb782),(4,0x232132032422,0x26d8008e2fc1e9b66c4107f0e0c0011a9e274c8cdb2822d98546e0f355b600c37df82),(4,0x142042432332,0x1b6c000896fa302f675074cd800d8c7c1b028676feeca0db66271e01c4e602f981ecefb305e7e6dea),(4,0x3442342242,0xd21edba400059a7ba208f8040ac000a23b0266da36c2caa600083790820167927fd2065d350510c107bed072),(4,0x403303203103,0x6d13db6d8a6db6d9adb0270ffd9a10002abfe4e80d8731567d19205211f0001623d9db2802),(4,0x313213113013,0xc152fd43121b64503286f8ff50836d12562f218a8a072e000b7bd124d8a306000bb7d542812),(4,0x223123023413,0x10014bf8002417ecb0f903000f4dd06a40121049fa0260e862a04cf730b3600074bef1c8002987b8c18019ffb06),(4,0x133033423323,0x1e340d990ed604fec00649a4a901788c868b00639f0000ae5ee900123b0000e4fdcd8056787c510dba50d813a03a0a),(4,0x43433333233,0x813618b70adcccdb6ef330ccdb6cf3c6c38ea026c04e465022306db682173cd9a),(4,0x443343243143,0xc397dd06fb600e97db8736007787db45821fe000083fe8cc13c99800084b903506e600009d7c936c08a6efb0db00189beae),(4,0x304204104004,0x9b007a0dfe4d88957281135811b6db649b069c330526006f8fd4e400915ca023222),(4,0x214114014404,0x5000409c821b6dc3410aff4106c01b47d93f36026af6f5a01427001c26c0228180109e8c501a2380379741a),(4,0x124024414314,0x10025de84b60194f8001fdf75b01427b536e0f4ecee824500800e538d843081fd1910e383cb074c236dea),(4,0x34424324224,0x23130ee0980027ab404da0b02dd16201763cc510a5840011eacf147acc05c9c000d5ba2da15ebf3244bdc802),(4,0x434334234134,0x30d2dcccc35257b34980037bf4443a62d2761b06c0680f7a9b68b611dbf41a),(4,0x344244144044,0x16ff36c936af3700df7d74119156c03daad80227e0aeabd213115ec00c83a3b48010a5c82a),(1,0x444,0x60b5db0cd46c011a65002)]),(2967176,[(4,0x300200100000,0x340fefc785b00c93ddb26c00084fde22801b6236809311d76d031af8cb281d1a036e0813afc20f6),(4,0x210110010400,0x1b0612f00120c7f11b649b643a2acf40308014572029b018bfd9ac069ef689b2859b622d23f40a),(4,0x120020410310,0x103d43800341d408db03124dd1910508040c004c1e2c2e4e800e5653c964c8db00011b7f5a82715ec0d1aa7803e864396),(4,0x30420320220,0x1432e8707e351a1e4ab4ce57a6deba64776bf2089b61d6b7800131f50e1b26e6df336db7c64a6),(4,0x430330230130,0x1b6db9300f856f8bd3000952e0003c5fa0a504f9a26ced02c00656f60d46072078004527fe66d00f21a69ab4156f41c80a),(4,0x340240140040,0x634c9a3c360115b00041bb0cca0c31d24d1430221bdecca0c41032048843d818a40ec1f00540da2032506d8221e27a809b01cbbdaa),(4,0x201101001440,0x4406016afb82001855f8a6112c4fba7a374a1600ca69b402a6e19b44802c47bb3272),(4,0x111011401301,0x1b6dcd80bd8578a408e52c000dbfd05491c86d5303d6e80a40ea187360cc18be80a5c780617a822),(4,0x21411311211,0x88d236ebe1072d80102b3dd311586007be721928018f60028ac1019141924045f5800221d8166e06cb2a3a0a42f05dbc842),(4,0x421321221121,0x310da1b4d2c3dcc1cd374b6ddb8c002285f6b60009c9f26831bf4436d82),(4,0x331231131031,0x3648100089fe8888022427daac4a3868f1907980b27a18088a00edbdba36d82),(4,0x241141041431,0x286008efe00012769ce402c8be41eb412efd814364b0529c83f68437460062a3d153651ecced0011b00226079a),(4,0x102002441341,0x6c0184b4b4400045cbc53170e6001fec2026c0149e7dd160613b376c3260a493d110a93c00724f791b06ef27d82),(4,0x12402302202,0x280122bcdd600a2fdbb4c8408c0035cf20936c001d95ee50e132808c2c098065268d51830009cd9ece53db90000856f82),(4,0x412312212112,0x1b14dcb90e13012ef444d8628724025b008d3dd24dd18099fd926c0641a6ac0611ed92),(4,0x322222122022,0x40263590da187cc0fb14253fb000599ee89aa4840902bed25b6922c1b0c1364191f424522b3daa),(4,0x232132032422,0x208712f33f33b92e049ae70d20db6ced884be600062fb0c988bef43236c000a957ca6db0d01ca096),(4,0x142042432332,0x15001d76f0002ede180221b6dd60a02500cffc000d34fe421fc80000f1bccdbd42001243782db36),(4,0x3442342242,0x2d5ce0059fe834c04958be8a00496df6b03f1ec0022bfdd17e8d1a860093a503d1fcec149947600886db2),(4,0x403303203103,0x1841fe8708458727d9bcc4396c044e1e846081b1714d79a93c44360364e58410f309046),(4,0x313213113013,0x3624734e666d32acde824dc306aae64b665da643674c03f2fda8804cdc00fc3c82d099b40014f7c1441a480c0005aba12),(4,0x223123023413,0x1206001a31fb118b2050cfb000ae3ffd826afa034c137ba59180278b7ba4625fded00106ee5c0027fd2016),(4,0x133033423323,0xdb6da3e2d31a4a44891fa8226db6c836de8c93349730227f80777c00087f609d200c8a1d849b60001d47ba),(4,0x43433333233,0x1b000b03e2b730c2857b424581e7686db398101fd02c6fb5c86260e4018001db791d81bf6c42),(4,0x443343243143,0x30d81b6a089718bed03244f546c00ca3ef75009ebec8c047bbdd26d8000903d511da),(4,0x304204104004,0x60332f00076df8a44400cec00072ed19a820a51b35023092d76028adde6e159601fed0dcd800248fb034dbc901fe),(4,0x214114014404,0x11b626d80005dbe0f91b736000103f9ac4d0721f827fc90313601cfde8936315cb80026b740a),(4,0x124024414314,0x32df600046d7d5da8e19b0cde6db66d0e263e004025d3936d8bb6c920739b044009b27b06),(4,0x34424324224,0x230fdf3800285d83118a46db4c00fa37401186f193059937580823439b84c1d80e001a1be8106bccc1aa),(4,0x434334234134,0x906ecc03defa21889fd80df043c8db6c93600406278a46c19000044ff70c1ea),(4,0x344244144044,0x40dbd4c0b54e8566c27f7df66281b749c0d7d2e408c300311e804d82712b639321a),(1,0x444,0x36d826db2)]),(2737800,[(4,0x300200100000,0x186dbb50cc9efe00074ba526df886c8469874f722f78053ac20e5309245fe8488018cfd284280a),(4,0x210110010400,0x1364d828b3c0003f5fcf6da9b1f6973a026d22aa6a0e0b3fd7be3257370a300814747a),(4,0x120020410310,0xc4245f0000761e860c083346000955cd93614f13d183986c111e9e106bc200062caf03431084f20c880048e4fd0c4b7e0085fa872),(4,0x30420320220,0x235470b605366f9ba4c16470033cec396cc4636c374c10cdea061cb5b0dca900006e6f84436cde),(4,0x430330230130,0x18d66e8d80400212df77a80f25780036fe854dab040531d68ccd82012e67a6df919212fc003bf5a1a),(4,0x340240140040,0x121849dd8810c1293f0004f5f4662009ad87c846ef729c9b8006b9b02a07d000487fc330118e480dc40071fa5a),(4,0x201101001440,0x302ca6a1a6d8271b27dc83e5200522ba3f8c07f90c3a1977b095b7a6c00fc7efa6),(4,0x111011401301,0x1b61e1c85a3b36c006c5ef4c07fa6c283c57438ebae649b6c48636d90dd0b4fc0214ea02d1a031e41c822),(4,0x21411311211,0x2047b360017016829b84d404839bbb0861b148d80291bff5a3006eb7f245000058e7ca860e4f745a),(4,0x421321221121,0x6c7b377345b07b41fa31360020f7df8d0004e507f17a86c0001447a983557e10124d970079dd1c680201fe),(4,0x331231131031,0xa0d9ad8d8acb4b48ab9900833b7cac436c002c93f2d3635c04c0002eac20445000767e5fef01fe82048c0056ee88906001185f26),(4,0x241141041431,0x8600df79f6330ccdb4306615eff01fe4dd9904b489d827a600daba8208002cb782),(4,0x102002441341,0x9005c5068dc9b6db629b6d8502317cc9e4db9690059fe7a60cf57de2),(4,0x12402302202,0x36d828c0019979a6da667bc9cadb604fcc5da066d803066fc2b1f460002ee7b39b60134fc80986dda),(4,0x412312212112,0x6c2dc17b566004712fe4900168307e2d96422c20062281a3809ca886000905fac4287ce14c39016),(4,0x322222122022,0x11b6c000c83d911b609b6003c53ec602567b34d810d3436db629b63196a00b03b6c00983466),(4,0x232132032422,0x9b5360173ff2084c0986ba11883ee003e7d093026af6c47279060b3df606c738d0002e26680ab00064dc832),(4,0x142042432332,0x181055d418332721ba6db0011f3dddac06b94643b4c6fe721b466c918c78408b2862),(4,0x3442342242,0xc85ca03410800e974de8ca19331d649bcf9a6c18c805d802de3ab23000665a2a1dd7d1221c2),(4,0x403303203103,0x1b0cef3001669d0a3abe878e6c163c7b176d86f8ce8f4db830a018b64c0002fdd19206efe4355b6000192782),(4,0x313213113013,0x40c3a2fba22281b0018c7fec9b6db620244dd3d61d878017ecf8a6c000aafc9302f0e84236c00a6fa2a),(4,0x223123023413,0xc360003f4fc1c81668d7c8129b0087563c191b64a05394c00481a3a68000169f8a6d8429db080946dca),(4,0x133033423323,0x20010fc7b9b6bb69a350a54300f17d89b02c8bd3542036ea311fdd90c9d20c000e5dfedb1f57980062b741a),(4,0x43433333233,0xa0db1598eaf9dd904fec36ec207d1800351f30f25d0c508666681d9b10e8f000653a40e10c00065cfb6),(4,0x443343243143,0xc300e358200a60163fe8ccc0054cf7c9946fa0f9e4e8ac430048ae50106000e48750048e53200185ff746c00d9df36),(4,0x304204104004,0x1b05a28d9e4db78cdb601c1e07b93810fb6dd0298bdfec39c0050fbf4e405eec0062fa3a1000886faa),(4,0x214114014404,0x30d49d1cc0cf1e0001d17b2200ea0e42cdb70cc9be01993800103da0086c001e378b9a337403d144dfa),(4,0x124024414314,0x6e40b08613a6b1a2a6c00ca37a9b04a6f609b50834015d3780015d7a5a8108c7ec5100031ebdaa),(4,0x34424324224,0x61b6da2a0416a2e6904269f85036276d97e8349d9811168665db4548dbf289f7a0000452f56),(4,0x434334234134,0x90972f03d14b21a6790724cf901033b46cd430030c3f04430a13ff601b7f304d8005b3e660680f000a49fce),(4,0x344244144044,0x182a0ee5001b6d58cb761bf23510918857fda0e48db74c1088f000e1f391607c470030c688e),(1,0x444,0x4001c6b7bb6cb03a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g14ok : ∀ e ∈ c10g14, c10valid e = true := c10good c10g14
abbrev c10g15 : List ExplicitEntry := [(3065480,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g15ok : ∀ e ∈ c10g15, c10valid e = true := c10good c10g15
set_option maxRecDepth 50000 in
def c10rows : List ExplicitEntry := ((((c10g0 ++ c10g1) ++ (c10g2 ++ c10g3)) ++ ((c10g4 ++ c10g5) ++ (c10g6 ++ c10g7))) ++ (((c10g8 ++ c10g9) ++ (c10g10 ++ c10g11)) ++ ((c10g12 ++ c10g13) ++ (c10g14 ++ c10g15))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 19)
    (selected : c10mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0)
    (hrange : 1521210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4042200) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=9) (cut:=7) (depth:=3)
    (prefMode:=c10pref) (by decide) c10rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c10g0ok c10g1ok) (goodAppend c10g2ok c10g3ok)) (goodAppend (goodAppend c10g4ok c10g5ok) (goodAppend c10g6ok c10g7ok))) (goodAppend (goodAppend (goodAppend c10g8ok c10g9ok) (goodAppend c10g10ok c10g11ok)) (goodAppend (goodAppend c10g12ok c10g13ok) (goodAppend c10g14ok c10g15ok)))) hp hl selected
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
      have hb₁ : 1521210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 4042200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1521210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 4042200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1521210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 4042200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1521210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 4042200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1521210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 4042200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1521210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 4042200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1521210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4042200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1521210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4042200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1521210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4042200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1521210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4042200 := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using hcount) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H3_R1_H1_R1.H2 := CryptPrime.PacketNew.excluded
