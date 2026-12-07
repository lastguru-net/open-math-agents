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
def c1pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (4042200 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6110010))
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
    (hrange : 4042200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 6110010) : p ∈ ([] : List Nat) := by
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
def c2pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (4042200 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6110010))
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
    (hrange : 4042200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 6110010) : p ∈ ([] : List Nat) := by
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
def c3pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (4042200 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6110010))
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
    (hrange : 4042200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 6110010) : p ∈ ([] : List Nat) := by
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
def c4pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (4042200 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6110010))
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
    (hrange : 4042200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 6110010) : p ∈ ([] : List Nat) := by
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
def c5pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (4042200 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6110010))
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
    (hrange : 4042200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 6110010) : p ∈ ([] : List Nat) := by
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
def c6pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (4042200 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6110010))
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
    (hrange : 4042200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 6110010) : p ∈ ([] : List Nat) := by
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
def c7pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (4042200 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6110010))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(3670016,[]),(3293184,[]),(3671552,[]),(3683840,[]),(3294720,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(3571840,[]),(3686528,[]),(3227776,[]),(3326080,[]),(3679360,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(3163264,[]),(3589248,[]),(3573376,[]),(3585664,[]),(3688064,[(1,0x0,0x2b13ec4902)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(3229312,[]),(3327616,[(1,0x0,0x6d481403f16)]),(3575816,[]),(3588104,[]),(3703304,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(3572232,[]),(3674632,[]),(3686920,[]),(3326472,[]),(3577352,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(3163656,[]),(3261960,[]),(3589640,[(1,0x0,0x183769ba)]),(3702856,[]),(3571784,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(3674184,[]),(3686472,[]),(3326024,[]),(3670600,[]),(3195464,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(3293768,[]),(3704392,[]),(3573320,[]),(3675720,[]),(3585608,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(3688008,[(1,0x0,0x6e050d6)]),(3327560,[(1,0x0,0x140086db36)]),(3670152,[]),(3580040,[]),(3195016,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List ExplicitEntry := [(3293320,[]),(3576456,[]),(3678856,[]),(3588744,[(1,0x0,0x58111d2)]),(3703944,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
abbrev c7g10 : List ExplicitEntry := [(3572872,[]),(3675272,[]),(3687560,[(1,0x0,0xb0491ba)]),(3228808,[]),(3327112,[(1,0x0,0x650020a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g10ok : ∀ e ∈ c7g10, c7valid e = true := c7good c7g10
abbrev c7g11 : List ExplicitEntry := [(3671688,[(1,0x0,0xedb99323a)]),(3581576,[(1,0x0,0xc18a132da80a)]),(3683976,[(1,0x0,0x6d5900a)]),(3196552,[(1,0x0,0x864a1da)]),(3294856,[(1,0x0,0x2abc8646dda)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g11ok : ∀ e ∈ c7g11, c7valid e = true := c7good c7g11
set_option maxRecDepth 50000 in
def c7rows : List ExplicitEntry := (((c7g0 ++ (c7g1 ++ c7g2)) ++ (c7g3 ++ (c7g4 ++ c7g5))) ++ ((c7g6 ++ (c7g7 ++ c7g8)) ++ (c7g9 ++ (c7g10 ++ c7g11))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 13)
    (selected : c7mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0)
    (hrange : 4042200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6110010) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=6) (cut:=7) (depth:=0)
    (prefMode:=c7pref) (by decide) c7rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c7g0ok (goodAppend c7g1ok c7g2ok)) (goodAppend c7g3ok (goodAppend c7g4ok c7g5ok))) (goodAppend (goodAppend c7g6ok (goodAppend c7g7ok c7g8ok)) (goodAppend c7g9ok (goodAppend c7g10ok c7g11ok)))) hp hl selected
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
def c8pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (4042200 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6110010))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(3670016,[]),(3293184,[]),(3671552,[]),(3683840,[]),(3294720,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(3571840,[]),(3686528,[(1,0x7,0x4094e7a6ad809cd7fa)]),(3227776,[]),(3326080,[(1,0x7,0xd8074be0b033b8fb2)]),(3679360,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(3163264,[]),(3589248,[(1,0x7,0x164798808034064e)]),(3573376,[(1,0x7,0xc07607ccd8082279a)]),(3585664,[(1,0x7,0x405513fb9803fbff2)]),(3688064,[(4,0x4320,0x46a9b60c61d6c0096bc4edb6d1ac1809a0fa118b933d86797bfc03eacf05003e872a),(1,0x6,0x6c0bf9fe936d8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(3229312,[(1,0x7,0x1181367a38c003cc78a)]),(3327616,[(4,0x4320,0xdb7c6db7093002edfd30920791236c4d8252fdaa50210de2),(1,0x5,0xdb686d82)]),(3575816,[]),(3588104,[(1,0x7,0x30f41b4e73a)]),(3703304,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(3572232,[]),(3674632,[]),(3686920,[(1,0x7,0x11b88308e)]),(3326472,[(1,0x7,0xdba2033aec02)]),(3577352,[(1,0x7,0x911814fa793e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(3163656,[(1,0x7,0x36c84386)]),(3261960,[(1,0x7,0x10c529ff4a)]),(3589640,[(4,0x4310,0x80080fd18599ec534fc9f3b26f918f28de4447250603f47a2),(1,0x5,0x112073cec326)]),(3702856,[]),(3571784,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(3674184,[]),(3686472,[(1,0x7,0x2a4fd03436dba)]),(3326024,[(1,0x7,0x8371f480e90232)]),(3670600,[]),(3195464,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(3293768,[]),(3704392,[(1,0x7,0x3028eb4036da2)]),(3573320,[(1,0x7,0xcc7b04b584a)]),(3675720,[(1,0x7,0x43504b1a4a)]),(3585608,[(1,0x7,0x1b07667b5329f5f412)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(3688008,[(4,0x4310,0x113cdda6d44335207494db7590937662c36d41c2),(1,0x6,0x1b030f95a0a)]),(3327560,[(4,0x4310,0xdbc10db26d8440365d5a85bb7a98fbea1e6dca),(1,0x5,0xa04d442)]),(3670152,[(1,0x7,0x11b26dba)]),(3580040,[(1,0x7,0x23642201a)]),(3195016,[(1,0x7,0x21bb32812)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List ExplicitEntry := [(3293320,[(1,0x7,0xc98611fe900a)]),(3576456,[(1,0x7,0xb034c00320fe2)]),(3678856,[(1,0x7,0x36cc593ed82)]),(3588744,[(4,0x4210,0x202def708db07186289542d25362488e020dd194c3846d430d8046afd2),(1,0x5,0x7b0b0401317fcba862)]),(3703944,[(1,0x7,0x1c7fd40cd9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
abbrev c8g10 : List ExplicitEntry := [(3572872,[(1,0x7,0x28319473e43c310b50d6)]),(3675272,[(1,0x7,0xc3b21a68d8a)]),(3687560,[(4,0x4210,0x7d00ca9e68a4fd983d34e805b24dc180dffee19c8d276a1046df2),(1,0x6,0x283311c2)]),(3228808,[(1,0x7,0x340b0040fa02033c740a)]),(3327112,[(4,0x4210,0x202089cac5c6c02d9cb01d096321a1b7e980950fab6dca4416bbd929630443d02e),(1,0x5,0xdb20401c4f9026)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g10ok : ∀ e ∈ c8g10, c8valid e = true := c8good c8g10
abbrev c8g11 : List ExplicitEntry := [(3671688,[(4,0x3210,0x11f9a8061400bdbea025014d768c93f68cdb7498918a036),(1,0x6,0x1b8109e2)]),(3581576,[(4,0x3210,0x1b6d5b600a37d936d0c8963b1e902d8cf4440815186a163ec2a),(1,0x5,0x3040ab054aec22)]),(3683976,[(4,0x3210,0x117929c8588e994208131ff10251fdf47621b06236dcda2),(1,0x6,0x503350c02e2782)]),(3196552,[(4,0x3210,0xa0a0ea6e936dc9b6c531206241b149036c8d85aa3a02),(1,0x4,0x601b7f840025a)]),(3294856,[(4,0x3210,0x340425cf5c98bd78760936c5899b4d63b56c3c3020f75056),(1,0x4,0x38a7b40846c0bcbc862)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g11ok : ∀ e ∈ c8g11, c8valid e = true := c8good c8g11
set_option maxRecDepth 50000 in
def c8rows : List ExplicitEntry := (((c8g0 ++ (c8g1 ++ c8g2)) ++ (c8g3 ++ (c8g4 ++ c8g5))) ++ ((c8g6 ++ (c8g7 ++ c8g8)) ++ (c8g9 ++ (c8g10 ++ c8g11))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 15)
    (selected : c8mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0)
    (hrange : 4042200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6110010) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=7) (cut:=7) (depth:=1)
    (prefMode:=c8pref) (by decide) c8rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c8g0ok (goodAppend c8g1ok c8g2ok)) (goodAppend c8g3ok (goodAppend c8g4ok c8g5ok))) (goodAppend (goodAppend c8g6ok (goodAppend c8g7ok c8g8ok)) (goodAppend c8g9ok (goodAppend c8g10ok c8g11ok)))) hp hl selected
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
def c9pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (4042200 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6110010))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(3670016,[]),(3293184,[]),(3671552,[(1,0x87,0x403a3ec18c005c5b5006)]),(3683840,[(1,0x87,0x4155b1ecc8c00267f46)]),(3294720,[(1,0x87,0x2860d96fbc86862550f99a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(3571840,[(1,0x87,0x8000cf1f661248f982)]),(3686528,[(4,0x86848280,0x19b3d188c04362a606000d69e060463cc94030ab0005d5a50ac735000045179a6102e6c3b0c28303e4cfade),(4,0x67472707,0x1a6ede00ed0b476d80a2533f1db0349cbf150ddb9b002dc77a310d8005e97dde2011d760008add61ddf00b4f992),(1,0x77,0xd90c7ce00050bb10293e0554f0f06)]),(3227776,[(1,0x87,0xc81bc2000673faa)]),(3326080,[(4,0x85848280,0x3600420fb68362a41c1b001eadf8a8673e61f3180693b4d66db236d92),(4,0x57472707,0x2006bb983b2009602f8223a26e83aaf19edd0fd9b6c880098a9f12118a),(1,0x77,0x4628e8fd83a)]),(3679360,[(1,0x87,0x4cd2815c280daae36)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(3163264,[(1,0x87,0x202f87b66edb625f6ebc822)]),(3589248,[(4,0x85848280,0x19843070c780086cf626c2d53db14805ad90d91606c00061fe660ee0343e0008adc291800c2fdb636d9a),(4,0x57472707,0x1bc141826961fcde708c740003827bb1501b884c58206060dd46db067acf46a),(1,0x77,0x50088a70027677880709d47a2)]),(3573376,[(4,0x85838280,0x19152580076ce886069ff3064a0004217d91e0f354d8053fee204e602498ff84db236d8a),(4,0x57372707,0x182cff00035e7ab306401f46a171b98506ad86ad98343600e1df0cc07806c08c102),(1,0x77,0x10c01387bf40217dd84a)]),(3585664,[(4,0x85838280,0x1836e7d11f800d9bc1302ce1f313d7323728101b6c50893c0cc445e86de2),(4,0x57372707,0x101142f6d08c00eb9de8987162b3e8436d5f30584f1a6db2203363db07b7ce),(1,0x77,0x105d4b0015772a31b7b0011897e2)]),(3688064,[(4,0x40302000,0x36003af3f84660a036c1b361013a3fb26ed0b2af600052bf4129346d93030c9f726dfa),(4,0x32220260,0xc1c9871e4f6f938827dbceb60210694cc654b90df9197180781c9b0bb40f134187a),(4,0x23036242,0x60ec6e9e7092d0d42b236f76609f7c0886c0004a9eedb6db548c00189bea218089cfaa),(4,0x4634333,0x663d1d26d9b0131ec355334c29fdf4666c131d93d1c9ab8d630a6),(4,0x64443424,0x88bc016dfda8c2b736620d1e7380204176a79465368e606b95d0cd928f274b12f1380042c6a00e),(4,0x46362606,0x9539060461cd2dccf307fdc8606dbc4d8b657ca60bddd02c8d81604c00550712),(1,0x66,0x8d98d773008590578a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(3229312,[(4,0x84838280,0xd43a2605de21f64a88d1cadb76a1dcb68e8c0fc74394c36da241b01d8e4fb2),(4,0x47372707,0xd912c960005d5c86db04dbf410016493990c1eac5512bdf2a0009107d28e09e923a22),(1,0x77,0x100ddbfd846d8a)]),(3327616,[(4,0x40302000,0x9b33021cfd8a6c246f00293e576c704bb4149b662659801e374a27ed00910e7b1997bb61ca),(4,0x32220250,0x1011d3db366db6ce6c00171bf1d0c0389f6d5100cd09c8a1fcc0356381480252660d9886da2),(4,0x23035242,0xdec3bfa0dc645668c130aabee43018af7a481b789aa7b5c003c5f81213e6d8962b61b06),(4,0x4534333,0x400267f966dfac374f0026aeb440085f7b0736db602360cdb6da2c09c3e26),(4,0x54443424,0x142f36cdc86db6898b8673120002ac2fc4e40f28986c28c01a4c36019b6c0a0041f47f2),(4,0x45352505,0x1002cd3dbf36c072f5cccc26e61233e415310f54300047178a236c48c525ef4396),(1,0x55,0x6db2b51d2f409b6daa)]),(3575816,[(1,0x87,0x19524732400686fb0b6)]),(3588104,[(4,0x85848180,0x8c007f7e66c0443df566daa6067d57c53008faff6184990ed3406d8019f7e1e),(4,0x57471707,0x300b93d834a7e015f4f4b303d19c66c03364fcbc40102702c2affbeed9845bcf4406b3e101a),(1,0x77,0xd840555578de865d3f5e86)]),(3703304,[(1,0x87,0x1b7a20001b1782)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(3572232,[(1,0x87,0x1431386)]),(3674632,[(1,0x87,0x1f5fe87c46c60d6ae16)]),(3686920,[(4,0x86848180,0x436d1432f39b6ed40065af826dca6c04b070a408bdf36ee88058ce398821700b02722),(4,0x67471707,0x4b803b394eb11bd683fbcf48a1ccd802387e8db642cdeda3336db1335b982),(1,0x77,0x6999280c04afee6)]),(3326472,[(4,0x85848180,0x3283d36c13310600971b129b61f287e932831790318308290537e06),(4,0x57471707,0x180f47ef89b00469fa24d5bc00e8fc260d67f64e60dab800c7ba3cdb6f0c07f9c81e3a9c4611127dca),(1,0x77,0x3109ce101a4000b2bdfa)]),(3577352,[(4,0x85838180,0x3f4b9b930630e16506db236008aa3fc904685ed1a0e60df241de9bb8215a),(4,0x57371707,0x6db4541b044646115b8936db7e5001f75d8988a239b2686de2),(1,0x77,0x44436d800155f82)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(3163656,[(4,0x84838180,0x901381fa3630118f6c5a6db6d8a200cfbf89368cdb649619f62c4c190dca),(4,0x47371707,0x2085aad8766e941b120ecd3c0021c78a6db966c000feff1407f9004ed7951836),(1,0x77,0x36d8029abd8a0da2)]),(3261960,[(4,0x84838180,0x1b7c489d065e72f20f8dbb421c9b6e59a83bd0c34e68dca),(4,0x47371707,0x185123d21a5bc06f29fd9360010fdec6db266c0138682c0b5b0042da86380ff3062fdd804213d18a),(1,0x77,0x13666dc2)]),(3589640,[(4,0x40301000,0x1db6c35306bbde04d8322377adb708bf74613b2eb91681b6d92401d9fec59c9f22),(4,0x31110150,0xc1cbb9e1024fbf0b65a376c4136c88e99b000963d9232e8dd90ce663e66),(4,0x13035141,0x404d1610305b7499860a360007fbc936004b1ea6db7aac280c76e0e34c00f7bf46),(4,0x4534333,0x81e0a000c93ed36d8a0c90a03b1898dc99d0e92501cc0518b56011f9e56cc42),(4,0x54443414,0x4d9f32c189cbf7c9803c4b30636056590d99a00281f6ccdb6495936f5e),(4,0x45351505,0xff7802a67a9bd4c262bb6016db20253626c1a46db10a46c0268e50354c12c2fb31640c024af5a),(1,0x55,0x1032d40004bb3c1600542ff6)]),(3702856,[(1,0x87,0xf1721b1b3aa8c7412)]),(3571784,[(1,0x87,0x2786d92)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(3674184,[(1,0x87,0x18b201b0cdd83005e)]),(3686472,[(4,0x86848180,0x30cb9d029b6c1a864f41361c008e1a12c7c5341301caf60d880857f0015978080457c7da),(4,0x67471707,0x1038139023600c47e12354e8a6809a984088d6be62640aa629a2330606980dbda6a),(1,0x77,0x989b18b8e6d002)]),(3326024,[(4,0x85848180,0x6da24023baf4036d800859f06c82cc128ec4190262c1a23351cc60d8a),(4,0x57471707,0x86dc94fc4d44000d47c84327fa9a124838913e83342526ff404d000949ec83c6d1a2),(1,0x77,0x360477f082169b2)]),(3670600,[(1,0x87,0x11b0507277c84a)]),(3195464,[(1,0x87,0x1816eda809003eb782)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(3293768,[(1,0x87,0x30618e8010f8d1a2)]),(3704392,[(4,0x86838180,0x348227b2f46230c44054fd3d4049c720a263f43549a86d3a52),(4,0x67371707,0x1386c306d09043eb06a081a241fd19980466bf5c436e5ad6046973d4c527f218280a),(1,0x77,0x1b00acc7a1182)]),(3573320,[(4,0x85838180,0x3282a62986c00abdf21e77b0400e6dc20d00b34004b1d06b059bf306),(4,0x57371707,0x38fd1b9b66c8866c67a3853942bc6a0e50d9245041118c0198f416),(1,0x77,0x36c110446)]),(3675720,[(4,0x86838180,0x120610885fe69e848c48829362b029d6b05a20611be946d9a),(4,0x67371707,0x30dabee1b6cd11b95840fcdd2626db0016ffb262ef7a29374e),(1,0x77,0x391b9e8504a)]),(3585608,[(4,0x85838180,0x122f43234f913068c16c76f28d15190ac0133ea026010ea7826101ec5ba1432),(4,0x57371707,0x755d836491b68f196761b2302809ca0c0383cf1376a0d9af214f4ab097472),(1,0x77,0xd9009b76)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(3688008,[(4,0x40301000,0x10db614a731476da86a15768087a3c02ead156c19883504736db10c1da),(4,0x31110160,0x61bb76c00a4fdd10d04c7b0e15002f3c200270e4db2183046061012),(4,0x13036141,0x109020d8060da5a10c1394db02360042cf042080df973443619a4da86a),(4,0x4634333,0x60c01c33ea9f6bc02feba19a8014eba18c0ad9ee131387fa61b00266f0536e18a056),(4,0x64443414,0xd9ac274defd163701336c226e93785f933455982b742a6c05dd7443140ae),(4,0x46361606,0x2e2f68d4d819dc9a0b98434e6088609b482992510862b7721a2),(1,0x66,0x12001e37b44c00d43dea)]),(3327560,[(4,0x40301000,0x182480ee14db4c00cc0062ff450da2c14bf21a661533141e856832d1b1a02),(4,0x31110150,0x51369c896bb0ec103230c18d03ed314db009fde0d60db46907d26688a1b06),(4,0x13035141,0x37974315855ed8b462dc8035cfef5b001733f0c07f9181b39a6fd18e6c1b6d82),(4,0x4534333,0x6dc11cb5d34c1b6fa3141a23b04a186338ea0a89c6c9297d3d0400684dc80a),(4,0x54443414,0x1059560085dd18ccb09800c0f4b7100ef8b44519d04cba0b88f89fa50e5940d82),(4,0x45351505,0xc30266995f474b4b0148c3b16b7396140d191b2),(1,0x55,0x8d92ede9a0a8d8a)]),(3670152,[(4,0x86828180,0x675add116da26610c36cdc8db0a6790d9a51a6db86),(4,0x67271707,0x2374b6768c536003dafe586c91b02c95bd8d809663d110de2a0d8a),(1,0x77,0x1b069f468230ff01b179096)]),(3580040,[(4,0x85828180,0x6094f84006f1daea688c40abccca075811c1de491b70db0317fb14503148de2),(4,0x57271707,0x36da1b7288df2f40e9a0e6d1c75ce000407e26cc87ed60844322283a09903c949a22),(1,0x77,0x21b68bb2b21f2)]),(3195016,[(4,0x84828180,0x1c8be008ace8e3a06e9b02556a089b7c8565e010b7216d9353583981e17d852),(4,0x47271707,0x4368b00d6ede4c47a4dcbcc1517ed9b011f59400980285f550dea),(1,0x77,0x1b2c186d840229a12)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List ExplicitEntry := [(3293320,[(4,0x84828180,0xa358a584023917b04446adb669863f76a5e7d8e4a073000419af865ee7b36),(4,0x47271707,0xd4398080bdd1d019b03bf0f119316346edc8dbf304c2db16b6d15ed35350d418a),(1,0x77,0x4261bd00320a)]),(3576456,[(4,0x85828180,0x4010bb800853b0a167f5060cbd8b8028775031083d1857e2bd191785e41cd925d3ec35880038ddfabc45f174f6),(4,0x57271707,0x13ae8003aaf214b26c1a10c446de3383a305bde74b6db6169e8dfa),(1,0x77,0x9ff281c180cbafe3416)]),(3678856,[(4,0x86828180,0xdb3580f37ec4a906db030c2f5a6f64cc1d3ee0aec9ec13872024410cc1ca),(4,0x67271707,0x36db26d9af03a4b36d0e0f970b940001907d3404f7e26506e5260f017734e5b629218e503a),(1,0x77,0x1036c59801ab7ca)]),(3588744,[(4,0x40201000,0x30f25ed4807877a8226dc2db34402961686a374f360e2567b74464d79bd60a6),(4,0x21110150,0x6db70cdb246f4a3b60102b68012221e83a39b01c3ba259984301fbbd8e),(4,0x12025141,0x50db4165be837287c2080e0c3fdb15001d572129826a4761d2c6c73a356),(4,0x4524222,0x3602603f210dab50dbd591e29b70c1863b0d668192155ec3081b55a22),(4,0x54442414,0x61460d2560378dd1693a02354a686080b6c8fb68c980041be410d8a80761840dcd9e7ffec0a),(4,0x45251505,0x10c19202e8cf2862581b565f3a8376480b36075a746b401369eda2),(1,0x55,0x68826d41da20a)]),(3703944,[(4,0x86828180,0xc3b3346100dc99d0f94011c3e501a41b66cdb0e4d3682603f91a226db436061799206a),(4,0x67271707,0x32598284362548234370941837127475c1f19ad834c23b1ee96d8043fa4a),(1,0x77,0x805273a0b41396)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
abbrev c9g10 : List ExplicitEntry := [(3572872,[(4,0x85828180,0x186c04300285f6c16c00809fa120018f696986d881c77444c1340f6d16426),(4,0x57271707,0x10dea0b5ec00d79a5a46db150d824ef9d06c436ddd87386503216d38038fd418db26),(1,0x77,0x360014a7a983f33db2)]),(3675272,[(4,0x86828180,0x1b6e8c54c5f669b6ab009d7dd26dda08537d2123001e87e5322a),(4,0x67271707,0x40a61a870c95c02b607ba11fea0cd9008d34f630c2902ac20f181dd1f29b00213f64c0c515f26),(1,0x77,0x3079d801faec18c0fc53dba)]),(3687560,[(4,0x40201000,0x92041070743208668611cf81031206a6129350d323b1802573081badb6d12386),(4,0x21110160,0x1f3bf419b6cc38e40130564600231e6356f40656790325071f46c0a9b66204326),(4,0x12026141,0xe08ee36c3902c12e82912c5030ceb3f606cd9a870e860d04729b706c048534f6),(4,0x4624222,0x36af40048fbed4db06601788c87c6ddbd36c96ce01ee8b6603f6b496dda),(4,0x64442414,0x21e5a63940039a7e0e44c0c584c2c862982bdd6a161fb68c111e1826b53d8a),(4,0x46261606,0x4db225009436c61a84c01013d0937356c3336c00146fda6d80271bf2236d82),(1,0x66,0x262bfb7f41102c14fbb6)]),(3228808,[(4,0x84828180,0xc037ee42143629b024697fa224cc1ab36588ddcc0a23e4c59506a062386),(4,0x47271707,0x36ec4334837c2c00781f326313ee3c2f8401202f18316dbb33410234f2a032),(1,0x77,0x1b6d9bb6dea)]),(3327112,[(4,0x40201000,0xc00a39e8b0079d9412860dc2640edcdb766db649406431161ad4192),(4,0x21110150,0x80376e5022d8196b8df3101af219a81c548f62b41b25b010d3000aaf4244211863dedda),(4,0x12025141,0xdb036bd1bb18002225e498397ad18db6cd360047fe69309beb3a114db84c102a),(4,0x4524222,0x575e926228b992460023a7d063de00ffc7aa55ed1936424800284f137089ebb85e),(4,0x54442414,0x10364e721060c647200cdb6dd2db68a606917dd1011f3c819f88a83b0418002b07c9e),(4,0x45251505,0xc6e7cc00530d08d802f4bf99b60987c4e68ef08429d12f0818101f80df48a687801529ee6a00a8fbe100a),(1,0x55,0x1316fc9c0d8071fedda)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g10ok : ∀ e ∈ c9g10, c9valid e = true := c9good c9g10
abbrev c9g11 : List ExplicitEntry := [(3671688,[(4,0x30201000,0x8c108e3e248e5a86d16db75436d89b01adbd1911c184143c40a6),(4,0x21110160,0xc29d7b6c3ae30042d841288e0436128a16c0b4b0510dbd4a4868f8c24cba4a),(4,0x12026131,0xc21dd80149fa48a40e00fbb94009b66231e6c148342804db60506da2),(4,0x3623222,0x201f0e8ea3789820cd101d2923a8000f7ff69544d1be59058a0d81986d5e),(4,0x63332313,0x307b06a04c1837ccda04009b6c528043aa3d8980c8f0821300fbbec147cd1aa),(4,0x36261606,0xc42ebf54d19f6daa10df26d9b922e436c4ca00c9000249f36108a79022),(1,0x66,0x5111e8008272)]),(3581576,[(4,0x30201000,0x8fce007fb6096e80f70de4251004f11f726b0149f1b001bdfe32a6da18de5a1a),(4,0x21110150,0x2364d9aee1010dc980d73040e4c0944f602d80b95e868d85a589a4e0783fb90d0407721a822),(4,0x12025131,0xa2b81cf436dbb9b6f5dbc415d9a6a6c0133fb9b78cdb32634db6f442),(4,0x3523222,0x6c41e64c20136284513474c1e17ed536c110085bdbb54324db76992),(4,0x53332313,0x46e14236450607e6f7b10d32000b2bc936c0315f7ab6004c1e6e2058d580089308104327412),(4,0x35251505,0x6d85c8ef4830813078011ffd0429b7a61be446d0dbf680320d811872e),(1,0x55,0xd87582fba621b36)]),(3683976,[(4,0x30201000,0x118092bfd9400be3af766c0d3b60d8746f384b037a679e8e824de3ec4f4a50daa),(4,0x21110160,0x6fdc0ff5b841a14be022ef30259b0b33fc0b6e993602d27a352640830f5fff20ae),(4,0x12026131,0x36d990124e809b7221b54d8722eec328e077d7b46726db336dda),(4,0x3623222,0x4db7eb6dcb9b6dcb074c3aae85607b83219a8110fb57d41b06),(4,0x63332313,0x400db2d10c929810b7bf346675a3b45450729b00d141eeb45c1b39d50641b9bf2096),(4,0x36261606,0x30b72e41d2d805fd680c80527e946187d801f3e9088dfadbe4100088dfe8218a),(1,0x66,0x404d298408604ebedaa)]),(3196552,[(4,0x30201000,0x364554f600332d1aa4c00342f43004cff8e35f7f6d5895350148877f5e001d8712c8ce),(4,0x21110140,0x241c1019283b9cc0611a829b68a83048133744b340db980690f6dda),(4,0x12024131,0x36d9b6e982d9f001421e09b6d991b086eced048c1b44204ea5bf6),(4,0x3423222,0xc2861549a0016a1f64351d1826d8b20122fe823602c07c302d0665cc4a17696e),(4,0x43332313,0x13d7c034af902220078a790859a08782a23002e26101b9b281069ec0315d41cbd36e6dbb6),(4,0x34241404,0x6c067bcbd936f1e60c0f80db68f3d7097d1cb6c0369f7ba1d168c0174ef236d92),(1,0x44,0x36cca182016)]),(3294856,[(4,0x30201000,0x25bf9a1b001427ba6c0537fb99b6e9c1f4f301986d432373dd1c1860c75d1b2),(4,0x21110140,0x3702515dc2b6c9e200f77de2db57cdb68a360886f0e24a86ca047e),(4,0x12024131,0x6c00425e0b6d934d81a1e3dfda1b340f973c103217a226d01097ebd6e),(4,0x3423222,0x130d49f6d89812f7b6661592ec3430d2be102a30d80400a44df09806df80043fb0e217be),(4,0x43332313,0x1378820609b6cdca0dbe62bf3b149c004156bc1f4811d6c905a),(4,0x34241404,0x1b482b1913a1826dba36379505d4e6db45000a94f3720a0a1807a22),(1,0x44,0x1b66018fc8e806)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g11ok : ∀ e ∈ c9g11, c9valid e = true := c9good c9g11
set_option maxRecDepth 50000 in
def c9rows : List ExplicitEntry := (((c9g0 ++ (c9g1 ++ c9g2)) ++ (c9g3 ++ (c9g4 ++ c9g5))) ++ ((c9g6 ++ (c9g7 ++ c9g8)) ++ (c9g9 ++ (c9g10 ++ c9g11))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 17)
    (selected : c9mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0)
    (hrange : 4042200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6110010) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=8) (cut:=7) (depth:=2)
    (prefMode:=c9pref) (by decide) c9rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c9g0ok (goodAppend c9g1ok c9g2ok)) (goodAppend c9g3ok (goodAppend c9g4ok c9g5ok))) (goodAppend (goodAppend c9g6ok (goodAppend c9g7ok c9g8ok)) (goodAppend c9g9ok (goodAppend c9g10ok c9g11ok)))) hp hl selected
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
def c10pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (4042200 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6110010))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(3670016,[(1,0x987,0x1b006323dc902be67402)]),(3293184,[(1,0x987,0x1a001c4e4faadb0c690f8f456)]),(3671552,[(4,0x907986983980,0x1b646db015d7a304c0baf33066860262c8005df7fb260005e0bfd301656001fdd1d88c04c903c83a),(4,0x87977967937,0x800181fdae3256b90b66781ac01b017439b000e29f8b30d8017fe7d4db6c72edf7747a680029758000531fd4d80007cafd6),(4,0x887787687387,0x4c00bffdf7e6166ce004b3fa0d0abb992a004433f6ae6dd2d8000407ffa6c260dd1b4543018cfbefd2)]),(3683840,[(4,0x907986983980,0x6c010086000063de66db60e6d800ff65e2eb1bf9826fcc626940c001319e868206dc982cebdb2),(4,0x87977967937,0x6000815c831b604abdf4c66d92c1c4f800eab4844608119800157da3986a1cdd26de5a46000bead202264acc27982),(4,0x887787687387,0x60c03749c0004f3ba04c36e19372b6c01dc4bf0497cd802a9da81b36003a6bdbbf9b30c41036d8a)]),(3294720,[(4,0x907984983980,0xdbd286c5236009f5f78a6698340da9b00509b402a0939f6d828dfa),(4,0x87977947937,0x224d000350f6269ea6d8026544fc4c01a0761923708862580008886d00986c21f2aa9e6cc6e66fb57b60d2879d2),(4,0x887787487387,0x62d2fa0001973da16670080fa83261d8c8bedde0800003f2fc19b6c18e48f6c8d805c9c00171b4c7087fc02e01e90176f804146e06e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(3571840,[(4,0x907985982980,0x40000a13d8b08f7e6cfe21858060d732ca0151a3e8b6906b4f4380018f6986f248b5e54980d56e9e665957cd9a),(4,0x87977957927,0x21b60db000d43cd501888dc8db0198f281d408f7fd81b00221f62a6c006fb3f26c2edf376),(4,0x887787587287,0x3e1ba1826c00089fc998cd3721c2d400e23ee1623314f21a04cf3139914e3cc1e274b7039b000f61792)]),(3686528,[(4,0x960940920900,0x400490dc66db0cab6c5b0a9b65141026966d32ec3b98356603a2b3f6ad953c038ef4b190680044d67a1b024a4380004fcf02),(4,0x680480280080,0x13ffa00380580007fdd0cd8010bc60000577ea862ba00052c7f1815c1c6f360003fde0602419edfa80ff406f84d2893590c00022f7da),(4,0x942922902880,0x14181028497a9b3c85d3e349b6480023a6f2788b1f80028849e0cc0776987d9141a1b6db6ce),(4,0x482282082962,0x1b6c29ca2f028110a660c8206da8c9ee00a49800093b631f36017c43f5d20f46c0016f7e4982c0d2d200075e47a2),(4,0x924904882682,0x1b600649ee0d866d99b009b601c98fc000771361421b6db5660380bd89807103c7ed100061afda9b688eda47980a),(4,0x284084964944,0x10044b59ff9436e910fec0020a2cfa0aa4e005c53f8350c0221f66e0ab5dcc1b34204f6dab6d80004417c2),(4,0x906884684484,0x680010c9fe6026db7f94de043443bb6a0f05eed40010e27f44404eef991d86c63e),(4,0x86966946926,0xd859c3f0000491f43003a2eb536cb14b88b94c747b8026e7e836d980002db3e446ca69600281fcac46f046d1e),(4,0x886686486286,0x1b6c9e8d80023fdf659073d40000bb73e8d807e2b1fed1ffb3003ce330d0a06000510f60c800864f00003be788ee7f42),(4,0x607407207007,0x18696e606c387df37c9b6c000b93e2460018bfba3df3cc00053afd587133ec936dfb98306d0fa22),(4,0x427227027707,0x36e8db07e19e000362e07302aef000403f9250613026b62d10c01296bfb3b6c7b100d39d9b002d057d926039c9e26),(4,0x247047727627,0x1b00595d80001f6fa1048a7803b417fa38c1b633d9d3a3086d80139eefb5736c10a411a2adb0301e9b6214816c08e470007a074c6),(4,0x67747647447,0x6c00ff6a044db64d9a1b1bd1836c0cedf0005b53898206dba4cf4d86003d36f434c0d803486ff25000ae20f66),(4,0x767667467267,0x286d164254ea7989fcd00151fffaa601669cd9e30c0004751eee01a3fef910c0bbc87a2184133800619f1a),(4,0x677477277077,0x71c8c5801ad7f02602df59987a11ff36009b32f8adb600fb49f64d8449473fc1b6cd040d832257fcccc80258d8e816),(1,0x777,0x286c006422fb89a0640003de07f2)]),(3227776,[(4,0x907984982980,0x86020b5722d807b3bb13702a73ee110031f13f89902603da11935236c8be7281b26),(4,0x87977947927,0x608a23b94c001239df6a11bef281a9c4a98ee628f09e80005117f862c068a8103e67b60b7f980010117b2),(4,0x887787487287,0x353e04fae855b000504af9a7101469e230c000260fb4c9fb4d1c60000a413fd10c0450f70336d98d0d29e9ee)]),(3326080,[(4,0x950940920900,0xa183ae07239b649b6d801c4fa78b601b9b90649980000f0078b869de0170be0002f51b1890276de000245fc106f43e93e9702),(4,0x580480280080,0xc5aa9dc21b6483ed70008b4f40ecfd1a220002b3fd1b6c9302c33e0005dcd8b600c89ecde),(4,0x942922902880,0x1a0f024e3308368d7d4cfdf0b6c0794fc001cd5bd5d0c003fbe4f36daa60007defa38c003cc57c49fa),(4,0x482282082952,0x231ba007b0d93602af71fd4806addca0004937cd368d9037eaf01b63bdcf6f8d3042930007bbd4609e5f800216321a2),(4,0x924904882582,0x1ea1cccd81c4cc3fe6236c44368c21db61ecbcc292e5c0b67d06c1a806c0f00349b4f6),(4,0x284084954944,0x9b0000212fc586d8a6db541000009eebc5118f80ccfbc0001e4ff26c015529ef123693df7a02d8c4eb3506ee),(4,0x905884584484,0x4135321b13000727e78262bba6004031983102dc7e00abba9fc661b295b39759b6dca6d2847643436db64e),(4,0x85955945925,0x50dd1b6000e35eccd880000c73e8a360005579ee91801aefb02805bdf8008a83e111883f6c03f0e00165e3fea),(4,0x885585485285,0x20010effd5e8005b3ec110d80005dbf0d8240bde99e6a00006fdf2a3414a0fc0028edc4e4035dc8000121df220225eed901fe),(4,0x507407207007,0x236d1b6db0e69c2ddca60019c70000620f9309e9e004c674a6d80006f93c1cc005b3eccc07b7600128fd04d84f0780044fe86),(4,0x427227027707,0x3649587000b99ec5b4059ac67c29a6462d61ed800ac07ff449adcda0fb416ff00072ec000179f9b982c1fc0034ed3f4210003912f36),(4,0x247047727527,0x319b67e0003c0fd9fb1df1e34d3686db4460c0d17780028c19832db00be9ec530d06600898f13b6a9e),(4,0x57747547447,0x20123bc008ce3ed0665f40d9300c89800207e0640d94219b002f67d4d800fb5f4904f7fb00249afba6d800d63fc2),(4,0x757557457257,0xe8bdb6e2dd7007618001446c344b8b6800be8daf131763d0007f49f609b20165ff3a0c1b66c86ca6c1e3695b129b00dea6e14e),(4,0x577477277077,0x3603ffc5f0143f60005eef0000216f7ae6d800023ebf8da3f18017a9c3424d80976f800042ee81003be68fd3401271886c2417b6610e),(1,0x777,0x36004ca0f0320002147ba)]),(3679360,[(4,0x907986982980,0x10b7430002d9f023010bd7a9301c4f09300b054f44a001d1fa1a22a8c8000147bc198270ef6f10b0cb80115974e6),(4,0x87977967927,0x740d88436d9b11058e9cb43100000d3fe6cd8101abc0002eefbcaed9000959f0002efdfca60077a2e43162b8b40000792f76),(4,0x887787687287,0x6343fe004cf1d4236c9344100394db6c1cc1afbf80035c4fdcc2d5f50709b0081368a6db16)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(3163264,[(4,0x907984982980,0x6db726d93c46c0009c7ecd60062f980bcd8007144fb2d80022ef14506ccc4fb7356),(4,0x87977947927,0x26da9880ffd67e04d9a3763cc34c1655e618e6d04b13ef610db02f1eba81b30d66ec4878d7003c2f42),(4,0x887787487287,0x1b000e455e26902139fc00179f60db6c18a1c9c86db0034fbf50727d0c0db6f517bb8001509be4f6c02087b36)]),(3589248,[(4,0x950940920900,0x221189306c000bab9db360133fb7899813f65fa1f0b2d90c0daf0141799304d0e8c5301463a1a2),(4,0x580480280080,0xc23b078c8f6ccebde3f13204362257e20c6dcc1e6c07b6cbf83a36dc24d5cd93bbabfcf4601a8bc00b05f02),(4,0x942922902880,0x26007657d28354df76053090726db6a9a6ce8fbf5d1a2db001a17ba4d93e81600218269620035e7dba),(4,0x482282082952,0x30bcac00e95800042dd00b6046b960002875d0810300036fff66c05c0bd980294000433afe387eece612e2000f491fe303ae68d8a),(4,0x924904882582,0x14303fe2e00085e1c2fdb60019b5f7c9b20825f5e82469a3236cd6c0015bff9298e507800411c000084f80601cca07db2),(4,0x284084954944,0x4819abbdba2480014225e2c93836dbf4d80242bbc120001b1bd18800abbc00200dfc2079d5982a),(4,0x905884584484,0x460939f48f46802a74fde2259d8049ae43500726f3494436006fa58f323651c0fb4448c002023f80b0ab60000ae67ca),(4,0x85955945925,0x7b5c04c7e41c9b05dbe0002653f298098361b63629e84e00011374448d65064f207f7412075767a26c00eadd3dcd0014165ff2),(4,0x885585485285,0xc3600d24bff650e02b80bc8cb060afa2c72136a9b60abd41e47f30362886c01f4efb96ddd6012cdd6e),(4,0x507407207007,0x20405320df4d4c164b70004a2760517ffe00cc9c000599c0603def00075ce572307b7acd7b0c18084138000c6676a23000b53aff580e8d7d9a),(4,0x427227027707,0x28c6600000da7f89b7287207370a005a7700054971a6863dcf38390373aadc8cdbd8a3b0fc0000d4394c479398a),(4,0x247047727527,0x1b6d8c38cd082ec0b30d169cd0db3f8b9e00067abd6cc8639962c000f4369863f89d2062cd87f7ce0004cdc062124600172f7a),(4,0x57747547447,0xc52c61000244563d161fa374cd8011fcff36083e1ea4845fa01fb781123dc00020a3ad312df90c110dca),(4,0x757557457257,0x62cf802405f686cc5a6db0e3cfe4306a18000084fe5ed8064d761c30035bc50f2427ee5818fde7e7788c043bdc8e),(4,0x577477277077,0xb062a03015ecf8310068bbc207046c2841efc4d304149f904600039f9fd4844ee2117b809b6e3e76000083b7a2),(1,0x777,0xcc36e6004687b26)]),(3573376,[(4,0x950930920900,0xc2501cc880317f0003755fba20023a6bcdd91aa64211d4c0040bf5063612267bdf3220de8ecc0cff472e),(4,0x580380280080,0x9b003238ff32062afd884d8122c23ea6d80214ba911b03d2e3e63623caf68c9a6d1edb044e4f5fea),(4,0x932922902880,0x685c0bdac37e86c0b2a1e94c023feafb500067b793987ef5e8706c0d3f8008838000203e8536d8db0667e70be),(4,0x382282082952,0x180227fb96d805e4bf7bf6236d5013d9e43546a4bd0460da78001a6d7d39b66a5aa79cec30800026ddfb2),(4,0x923903882582,0x30526dfbf36c0709f43f5a8192ac6ec0b6c00b8ffda9b00082f4f03000c2f0000ba3c51087d8018003b1bb08ea18a),(4,0x283083953933,0x118004f37f13132d80449f3b1844c5efad007083006d3d0c1362565c4fb610c000a6ff2f8551d0d8b05e1f0187d957e2),(4,0x905883583383,0x4c0049cfc9a80000251f94d864ef7360980052bf06200491d41c2c04297b6536d8001019fb230079c5f66),(4,0x85955935925,0x980aba2f7a58020e85f6e511808817bc13000b61cc0933d4d60051ab61c29b6dd3400a93d126d808b311792),(4,0x885585385285,0x1b00963688db60043985f093036dfa23016b49c220154ef6ddb810084ca2d7f1b6db26d1712),(4,0x507307207007,0xdb0086a3bdd1446600035d179a6c0155c3fe2a1886a7380007cfd2c8db0acb800d13fc536364f2c000d1ffa0c318f6192),(4,0x327227027707,0x15cfc0443df6ecd813ffb83310c7b8272010368a6daa3253731b6c291764ff2980d03f469b0003f437f2),(4,0x237037727527,0x15b9ea0c0003f6ff4a00f7fb0011f1e166d801639e06c1f4b800893466cc245f6f4f030030635f6c21b726da2),(4,0x57737537337,0x46d8bc7495e34d818f023a21683038b070001ecb98726fe3c0074fc6862398300019c7fb9b6003d2bfba66da015878ee1fde05cf90d8a),(4,0x757557357257,0x306c59840db14366cc0ab3e24db6a9b9003a861a28acff360e6d80aee9a5b9965cc1a2),(4,0x577377277077,0x8c1da467b1524fb005a3f0000b4bea421833303bd44001b5e7e6900f9f9b9b7488cde646dd2),(1,0x777,0x36f061fb6000e45f99202057db60e)]),(3585664,[(4,0x950930920900,0xb060635070fb698016dafc9200237cf52000038d7c246002b6ff8906d926d898cb6fe92a0a82700430746a),(4,0x580380280080,0x36d8fe32df401802bef4000012a7d24cbae68ebc668a78618002b99c8900020dff6980b8371752400509ec83dc7d80f2c27da2),(4,0x932922902880,0x1b0099bf80004abf1bedb37c74fb9c80af46c7fd91800562fe2c9b76809ebf8002c1fdb3480294c84fb30f6c39e061d856),(4,0x382282082952,0x11b00441c5f0460348857f54d800ae67835480ec37aa80a4cd80000e35fc9b0002a3fd5310c87a3980d18b98a),(4,0x923903882582,0x36d802794f7c8c07895ee133fbd6003b57347c038d600379f024836d8198fae007a1d218a6474746f1331ee4386),(4,0x283083953933,0x18048df29902d3b1f30066123b46c5b60026b7aa612d746440b47a32530842f6d936db66e),(4,0x905883583383,0x36ae8c546160f20ffb5b46aeb80026d8f250db6c931712700097ba096c0000b3fe88801493000474f6ca3009fc47c2),(4,0x85955935925,0x40029c7d8adc1866464c000209e8ec46004d5f91b6c00696be6a86d1980156b0008c3a7b900a34eb3e1e8005c07d9a),(4,0x885585385285,0x1868afa3a71a849b688e5bae8c730b363c006a687bb6db6c329a2775b307562f782c9f0120fdd3cc688fb724306f787b9d2),(4,0x507307207007,0x198f46fcc1c7746ac400743afc16d808d529e285f4e6c853db4001a9bbd5d0668f4b1002429a8316),(4,0x327227027707,0x140221f01be5904229f668eb201000004c7f276d800791df562830b5074b63898002033f771a7743644de2),(4,0x237037727527,0x22836dd81f4128604500f9d8c1b66f486eddb000a72ba59b20ac5e077234c16cdceb63d36e131bab7948db56),(4,0x57737537337,0x436a4b00a5b473b34d536c3e9e3daf1400102729007edc893149f8ec11b0010fd6f82),(4,0x757557357257,0x1a5d4fc008819ec6241b00429c0004ebc2f87c3ec3b922f9da98e8c001acdf46d000704fa0e35c0a6d82042473f6),(4,0x577377277077,0x9401172472ae22660e000b1ddc891b6d8101fe7ed126d3bb3860000a81c288603896700005a8ecf01fe140dc18596e7b07e),(1,0x777,0xc067e2c000315bb13650b6)]),(3688064,[(4,0x400300200000,0x3645a2300042790c4db60033605e09803a678000e13d1da005c4f6d1f9d034c37b00d8228590e988db748db16),(4,0x320220020600,0x401d0af000033ff66242ac00c0f619f361d060f4293507870cf97fd9141b2204ebf460000989e48206e08c0fb97a1ca),(4,0x230030620420,0xc03c2fb75b6c916569423f60d0e6308d3f01b6c6bc19b00f31a40fd43047cd1e989b6d56d0ae466f52),(4,0x40630430330,0x1b0052019e246013f1eb4c0575e82d89fff4366d89b6c099575fe2219002c8b80007a57f4e),(4,0x640440340240,0x14105e126bbb4c191e00c7b281fa62703004a3a128d8037e68fd94db27a0010a3f5e6c08a965f8b056590000713f36),(4,0x460360260060,0x3028c660f59c56737488d891b020eafc20779b58266ee884003b8bf1960709bb1bcaa1b36),(4,0x302202002660,0x8436fc8236bb0000385faa6c036ff00060769aa180072fbc5e985cd7800c0ee9050003a8f458bfe3c8b50a6830732),(4,0x222022602402,0x43002677bc56289fcd9e78674cf0001e0f8d3f1a02616f6699e4e6604c3dad41b074db00005e1fa36dfa),(4,0x32622422322,0x2d87d0001b93d4c3e8f3b4b062247b87b8004bbbac068c30a75027fb98161b60005ade84230d88d4a73628c0ef670003ae702),(4,0x632432332232,0x2601debe160184ac000ef395391d46d840d1002d595f89a6e08d81c03dc2a86db9005f99cc9e),(4,0x442342242042,0x26ec43600087fd922e5e60000c9bc564eab4000d8fbd9360300bcf6c4c006b87fae200961fedb36dcc1a5d1da62),(4,0x362262062642,0x2606e8b85614a17800438fd2923011337000163da40c33d0006a77fd1e400c25b00005f3c461f6785186d4a39a00caa89782),(4,0x203003662462,0x330dc36032e6e049b60000c9bc1f430fb1a6b7ead06c00167ff43a8e6c530b9038008cf73043601ca319f36),(4,0x23603403303,0x2062c465e00035e7c26db14801d33e5674021a63c283a7e8001914fb505189c00015c1fc91802d85678183d1ff02),(4,0x623423323223,0x30329f800258c206230009f9f466db6082000604f8000157bf9200e1347aedb6a9b6c0007cafe56d800a93fb26),(4,0x433333233033,0xa11aa80adc2d430c7d01f6d1a608ea38781802d3f7ef98e5cfa40c96c007393e09b601185d893705e0fbe0000140fa2),(4,0x343243043633,0xc048334936281c26c000c0fd5b60047df7e69b6c099f401707c7d2601583da36de2),(4,0x263063643443,0x36c8d060026f7000058ffe98a08fe6674032e538d36db913b346000027ef4621b681400015def76),(4,0x4663463363,0xb9bf400000294f54db04c5bb712a1b6f0c0f77f0008667d59bc66e9300175e5a1b9baaafd80006e47121005b8f896d800dae67ca),(4,0x604404304204,0x4d803e84f11000b3fddb201589c000b3f403602dd9b8d21066df1e00052ffcab600fec7cd1e0fd00001169ec914ff9b1dd179cf3a),(4,0x424324224024,0x10002a5dbf2b0208f8002f52f2446002c560001fb7838124fb7893cae615c018fa0db00474b7c941e5340006f05ff360b47780003c2ff2),(4,0x334234034624,0x181b74d1a36141570005dbc8126d06a8ac00032ef22db000713f298220e00419e87491c246000d9bdbb04086c00384f21a2),(4,0x244044634434,0x4bda002b4a3ed6d8000366f679bc1f09d8000a9fc6b6001a96f34db6ac86c5cdb005b17fa36dea),(4,0x64644444344,0x84ccd80bf670002c4bb9cd8b3d760007a27343601ad39581fef607e8c8751c820e964394db0ed2e7024c7a0000384ff6),(4,0x664464364264,0x1800eafdb2488586ca5e9ae2360650b81e2a360009ebfed5212d1d0c1000490be115339a88dd2),(4,0x406306206006,0x480ba6e7d802270e20783f003eb748f1780a13a356dbb444fe0018151e09b00779ed1b6d9a),(4,0x326226026606,0xc1ba300cccdc299b6e446c98b5b98025220ff36c10dbae94800e6cdfe861b2),(4,0x236036626426,0x360000595e460245cc051b9dec007fc9e4685e8e39a26c00cf5efe8b0989e43c4da0f958fc62100e3e39985a),(4,0x46636436336,0x66429c006dbe26d800419ed1cc29d78012b3c270f7c0353e6969b5d63bca000002ccfd746dda52bc087fa1a14001990782),(4,0x646446346246,0xd026d433da0406051e63dca40001067b17db030751e849a86ddb6002d79bf1c46c5410c86dea),(4,0x466366266066,0x306fbe02ad79f6a9816be57b6c9001f43c0003b5719376cdb7ab028b474129b044642fa5306511574a),(1,0x666,0x2200f9873992246f002a4b982)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(3229312,[(4,0x940930920900,0x612f682ef11ea10db64e8709b990b478041bc0b011eec00087f46630db536dd9b66c8cff9ca),(4,0x480380280080,0x235fc1f468ec3ba590000794f666c002479ee48006b87cd309f3ed8d3021ade7d936c00763ffa400ae00cfb3a1a),(4,0x932922902880,0x1606000fdf3e260f02fa36c98ec6017b64c0c2d3ef260b4f460001a77b410c008473bdd8a090187c9a40dcdb0eb247456),(4,0x382282082942,0x9808095b780801043c0003bd7e4f2ef7019739060fc34808fb0e60acc01ae019fb1804367b530146f5dacc0db16),(4,0x923903882482,0x431504f64f9286d9b300093cbd82d2a109acbae3742260270c004c190fd369ea1e2fb0001c13dba),(4,0x283083943933,0x1005736000761a5243657b93a1a24dbc34832621b0001204fa886d83a60042bf88d2dc00491e5f86),(4,0x904883483383,0x30007dee000376e60450009406c1a60cc96c61b017513fe2cca034b26fc44da20e537b813600782fbc13c79b16),(4,0x84944934924,0x1b0002d6f3236e5340da28294bcd9b6058169f666d8059d3981b2c9e57c2035b6c00127791b0077567ba),(4,0x884484384284,0x2836418e0031fb0000213e144370a6db8101fa3364d0c30598011ab90ed3601927301eef016c13de2),(4,0x407307207007,0x43483043732c0279da1336d48c00c3c87d988071e84ffe840c0014befc1cd81b2e7000122f2b502f1c1a316),(4,0x327227027707,0x136e16d800f5cfbb4d996c7e0005287036c01301efba78d280c000fd761460803791ffa130b1de00522300001f8e73601107d8a),(4,0x237037727427,0x4e50f3b9b3cdb00bd71a708601b29e14d80f5bac0d9f8f7bc8001421ff897457400025ef659503600746f1a),(4,0x47737437337,0xc0d03f59b68b55983b129401c5e70003b6dd8730d18ce8974326db0000179fe98ffa73176dd0d9e13c773034a0761b1f1a),(4,0x747447347247,0xa183629f60cdb669b006039bf9849dcdaa3f5a1883317dc207660c2ad04c3ab7e0047597da),(4,0x477377277077,0x109d56f00023aef15b003a7e0f9246da1b041f635829301c779bb60a81801faf129b64a001bb7db16),(1,0x777,0x23000cacfc0801053a7ba)]),(3327616,[(4,0x400300200000,0x50604241e14db019c8ef218a604f50d415c80b217c000509ca91b646c04818f6e990001712fd183be7b72e),(4,0x320220020500,0x50db604c10a07a98000258f77360026dbf4801885cea162ce40960126ba1b2),(4,0x230030520420,0x40a92c86e060000761eacdb6c002d3efe44db6e9b5e3749c0189bcd93023773bcde368dd2),(4,0x40530430330,0x1d5f811747db8866c9d4cc86c0b4014832e27943002fcfff0da0c6d435e87b9b00f3a72ff9b0008f77ea),(4,0x540440340240,0x40176ec028e824140d362dfa6db608f1b21b14c350d18280120760cd98353e436cb61dc59e000208f42a),(4,0x450350250050,0x190d35a36c6c0178d8000e2fed8bcd800c07e86184de000dc1f952df3b9130003f67ea46c0b243d7a180903500000142fabe),(4,0x302202002550,0x28300e545b146cf7f5740a6c0b4029f436032f8cfb27122bac0043f7a96db545bfcdb043d3e77085b241c1e0005d075a),(4,0x222022502402,0x36d81b6db24401a21da6d363dc86e936d4bc3e000d79dc9800e6fd54c000c61fa62a8bc008bb17eee),(4,0x32522422322,0x6c00ba760000fc3c539f3a1bf621b6fcdb6cd30c604943fc013f74234fb61b15420a53eee9ce),(4,0x532432332232,0x300623940dcdb067db600097cb58219974c86e04029abdb04c360002766f64d8dc24d80005bfc0d36c16b2f7a494082807316),(4,0x442342242042,0xc0581e0007eb445b6de268269f9800118f626016ad300005eed874807a8345e6b6c0161fbfa88009ed03c55061b06),(4,0x352252052542,0xdb034ab47f759448f9d35564300184af7eb6d8003a127f53d2165c002e368ab6db3301d96d41c05999872),(4,0x203003552452,0x85d5c0002bb7d1a27a57f632600f3b88800d8e7dd6613de80ee2d80000a2fdd48360a40297a990005094f26),(4,0x23503403303,0x8013f7b70b00fd7db479003096000260e4430a39000022bbf9736c0c54723e8d8001e779bce818000140fab6c0cdd390dde),(4,0x523423323223,0x6d803aa7df36c06306000d0785cc2c0ff5bec1ab060016efd8f736d8900b35bc8a0c0059fe4941174f5e832c13024479a2),(4,0x433333233033,0xc01d47b626db60000ed1fa930b801a96e8258ec0536dbb4605d651f548d90526f22500005b4f82),(4,0x343243043533,0x360072d7b3100d9e8fdfb36c929d77f408d99b032d6436d846c003a321e2a60026972f53aafc80028f0af76),(4,0x253053543443,0xd89a21e0008dba61ba0a86a78001877ea7388a2eec00088179cd88058b00027bf62d236d0db612f5d3906afcc78e5800c7b443600480bf36),(4,0x4553453353,0x30802404c9c46bce600fc3c000ef5f922136c96afa180001083cd36dbc36c05bb6a029b274f33779b600155fe2),(4,0x504404304204,0xa000f6bdab20d8005c693d5f9a7068d9a8089d6001a8e80c2d6d000156be46d80008ebf4446d8ae6ca454139a2),(4,0x424324224024,0x982764ecf14ceb64334ac1c044c98001747462d80345f00011eba19260e1e56618db62ce158003813a2de6c0a4f47b469ba6),(4,0x334234034524,0x6c00d6a8fe260a21e000823e69b40528b3a1251d0000abbdea6c001067c36d061ab186c526c04dbbdc36db0000983f9a),(4,0x244044534434,0x260013e5afc360011d3c92610c36cf608d809b22be136d832836f9e2635a37646d8a),(4,0x54544444344,0xd81ccdbedb98ac9ffec534c0d803759be51c81a001c147f092f80779c0001575f84802c67b83db707291cf52),(4,0x554454354254,0x580367ac0027e761934016dfc0038bf7bb9803ab7800059fc023008954fe25c9d41e1b4c88c11df355fa4da2),(4,0x405305205005,0x1900028b97fc4304d1f3040c078fa37ba43600aef1f03e404d4f0039a47c4c266e437a98087d6000461e06dbe6),(4,0x325225025505,0xc167618c41321bd731fc5f000679d8c4877b6c983b0c01f8e15816ffb60000317f9461794346),(4,0x235035525425,0x32108c19b2ae201f2a76f2418002c8bc8c102bc0005357ba42773047ef8d39c8d92),(4,0x45535435335,0x182c56a0fcc03d838d11b0000b1be2a836f11000351dea6c0007f7f6f4121eb8001d3f7902e4778000be9e4fe),(4,0x545445345245,0x4c8853f3e4c239ce604081b1551bf444c103fe0000fd7b32d3f98010c980005dbeef980b03c002d9fa5a00034a2fc2),(4,0x455355255055,0x1b6cb41ce2f7a8d801701fb4c231e600002b2f03424f7327a6c0040b1ecdb008acdfc91804919fda3d00709180011577042),(1,0x555,0x606dcf59833de007cdd12e)]),(3575816,[(4,0x907985981980,0x1b6d0c155fb573600143fc8e4eb7d800d023a9169ec3030386f1a600cb4ba5360531c004fbe21821c77396),(4,0x87977957917,0x1b4e40eb1c01913a18a4d8007317ec8d8003b6fbb082380419c4b06e18ea4c0b65cc410364e),(4,0x887787587187,0x23004a1f74608233d293608c1b23fa740002bbfc1858cdb0011d7e6d86a0ac001bc77a)]),(3588104,[(4,0x950940910900,0xb0346e9b0893e0061276a618d7c0003397f980175712640099fb00054ce664a87804045cd8b4c004205e06c01b687f16),(4,0x580480180080,0x63ecfe53007083dda6c76b2f000069de038268d922d3c80008c7ecd802d587cd9b6f161157b0c9aae75006),(4,0x941911901880,0x26f4d8002caf62902a7fb0000511ee6c01cfbd9bc61b95b600323e3664115e61a3b10c000179fea),(4,0x481181081951,0x3abb9b05b002a13e69005b3f10800eccf7e8293e9536e550c15bed80008138930d8fdf2a),(4,0x914904881581,0x2016936000faff2a02c0f80071c3d988db766d9133c3d0a886020e22ffb69ab36c000761e26d92),(4,0x184084954944,0x36078bcc10d80311f728a084db00410bf69b6443607b0936db64c0852f0007ecf85346b9b16),(4,0x905884584484,0x182012e8d920db7a86fdec49b6001dce00011ffa26cbe53b8002027cc306db0736004b43ea4c019e74a),(4,0x85955945915,0x1336a002d14ff8902abce76982b6af8d43004758f344fda3b586df3118180a19e0009ffd826),(4,0x885585485185,0x300b99b00a3000288f34436002f357c10973689b60938f628fc640001fdfa708600028df44cbef6fedda),(4,0x507407107007,0xa1b70d803f23c000c3ffc54300612c7e661b6ee306ce2342f5323643cc973f4c63668f046015f5e26),(4,0x417117017707,0xd0236c49b874dd36c51efa1cb50c21fbe57f88d926016d3b1094001da5b1ee),(4,0x147047717517,0x1b626d821c40043a3fe1bd1ccc5299000ddcbfa40821ca9b692e9b8898a),(4,0x57747547447,0x6c0046afb936019796f9223000103deadb1d957b6d531937e80058031e4db600184be136dbf360811f800830ff66),(4,0x757557457157,0x236f4c03f5c20942cad18136003fdefc536e4c006c5f60a780d763f2bdb0314d37aa),(4,0x577477177077,0x28603571ec93182e64fa6000574bf1e476c2260a7b777128db049c82c2d4cd8136cf6bef3a),(1,0x777,0x10047178000443d2a0ddd64376)]),(3703304,[(4,0x907986981980,0x11902347e506d586d5d1b0236006d9b7b14c163ea1c6d8107ab3e69b010e8fa0d8002377c2),(4,0x87977967917,0x2207dd35c21c27b039005d06940e9a83a2246db6688cd6091d8630fa86007a3f304610dfade0962172a),(4,0x887787687187,0x36d8c9d57ec2a6205cf40c70b30364b460e329e0002727c91009a07bc5a5aedebcd136dd30813992)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(3572232,[(4,0x907985981980,0x13015fec000def98a0c023df5e0cdb6c0c61ed826d0ea8b8000b5b98c0a563bd4d8744778402840c0cfc73ff2),(4,0x87977957917,0x200607700007eb9c21b000079de0988702e8d1938401872600099bda30dbc4db6fccb429c800024afca),(4,0x887787587187,0x2140002030f254010b9c001b371b36007cafd8350f004cb7bd66164fcc99b6ccc263f90eda00347f12)]),(3674632,[(4,0x907986981980,0xdb622141eb6477e90037974d883624235f3f5987df002383ce90c75ccb000155f53350d0400275e36),(4,0x87977967917,0x35c9e6634ae8d9a754e8dbd36164a3e54d800339ff236c0e983ec9214f0b20098ef316),(4,0x887787687187,0xc24fb8017d39072601047dfa6028f772d81159d48c00b2ebdb720cc86c1236e546dba)]),(3686920,[(4,0x960940910900,0x401447b56b60dc04f8d4db3360d4bdc000a88e56281b2f0c1efc830012c7b142818005123e490db86),(4,0x680480180080,0x40d0746fd604cded9b30266f7ed36000c62ff536007a15ea6dbc301fe6db86424f0014a44f27e),(4,0x941911901880,0xa37c874aa8d00b2c3a87a21d00fdd3c000827d0604a876253632485c0a86f111b0020606f023fa6),(4,0x481181081961,0x23003c803e8427c07edb29b6ecc02ee6000c93b93836e1117b24db0046e2f036dbc6),(4,0x914904881681,0x3600d5ef4241bed801e8cfb66db6890db2518781d7395360bd89f434672c9c00e50712),(4,0x184084964944,0x26058d3f610460f6666c5a218030427f100566300080b70a2c0db9085c780003ed7d246005e7ea5b9002394c6c02),(4,0x906884684484,0x34380866c39b6c0104e7fd698021c9f936c9f0fef99b3aeb981a6c0dc65e15200825a6c03e),(4,0x86966946916,0x180c2fc00251f24c6dc020e179d400853c0bc7995db02cd80a97f22a57cd8ad002287ed1400abebfd2),(4,0x886686486186,0x6000a07fb944022ea6c1a403b75f108cba37e9801b9d800085fdab60031ef3650d83a3378770043dde86),(4,0x607407107007,0xcab81f6fcc2b3f801683f9730285f00120dfa1fdc8002f281eeb06df802eae6e4c0ab539cb302675e0003f4713b18aa321b46),(4,0x417117017707,0x328000069dfe61f3304e9b000cb7b54c0008c0ff7320e2e0f00031cf2290018dffb5646000d79f2f6c006f17ea),(4,0x147047717617,0x27ee4100d4d473360db60a6d400e10d7e6500317f62c2d47b6000f45bf84338f4d80150fb6099b07f7cf43220567f0013f70a),(4,0x67747647447,0x603afae5300414f668cb3a3436c07f487226199990c1b6c3ff1df85cc211b39d3206db66),(4,0x767667467167,0x12020a80ea230afa3a3b4db604d9b8883b081000a685f07cc36005e7eedd82231d8346),(4,0x677477177077,0x10105390601e37b00015dbd926d85aad83981af5998029facc1c2602665d863c0e84ec12a1b21119af395987a),(1,0x777,0x86cd70e733600167ff72)]),(3326472,[(4,0x950940910900,0x424044f68461b6bae5498074b1cc083f6d874db00616fb0cd009737b84c5d71d8a04fde00191fba),(4,0x580480180080,0xcb993906c88200b0f4f46460c0377effa265cff5e00015972261bdf769c3ff3b8911b251dfa000042bfda),(4,0x941911901880,0x34000260f07306c34867d00cdb74c02d438000d13c8a840632860004b4722600f47d69b1800004a4f060b3fc008b8fda2),(4,0x481181081951,0x137221c234c9d8358f0d736c1b5888e80002303c117f3a36e6d80033def9650608306f11b28306),(4,0x914904881581,0xa0c00e873cc8eff002384fea9b6db1b6865c4c000f9ce84db6d82828af8427aec3e446c0015dff11800249f06),(4,0x184084954944,0x18037d5e46005fbc4918721b688c828bb081cd00261ecf5663078edac75fcc12d3e073f8e436dea),(4,0x905884584484,0x202bd7763a3003f44fe4a1193d192db02b38e14db6e4c39f347e847c0660ab0595edbd6),(4,0x85955945915,0x1337d879bbf6068b1984223646c6126f9d280387bfd91430000a75e0d3059dfdb46c4f6d8012c0e16),(4,0x885585485185,0x4048bf9839a343ac2de0002af688f36c000c397c98629e43b4d80172fb236004818f57200a57743b3005d14fd501fe),(4,0x507407107007,0x10016b0ff18915e5428102c5cdbec1388db3db2141ab41b10b41b6a583007f17df2),(4,0x417117017707,0x4600389fe6d90c3947d67126c0817bdb36d80052bf650011a1ee910004d9fb74d20315834d8e586c0004a6f76),(4,0x147047717517,0x982f75e0006aefd4d800172ff2467cff760d1db0710ce0002aa7126c00b03ffa50dfb280069c17a0cfae00d07456),(4,0x57747547447,0x449983628041a7b6c9b018cbe000362f61b628430107fdb28c126ae0013eb992ccc80060f61e86c19f2ca79a),(4,0x757557457157,0xd81785ee82e9b62c8084fd927285646b850800c52ec1201fef000d44f8726c3cfb77f51c36cdb21b2),(4,0x577477177077,0x36e16d82594e0de6287d8a6d1286001067cd6dc336120870014c570adac1ba),(1,0x777,0x283601625981987d3bc2e)]),(3577352,[(4,0x950930910900,0xc361d842fb88c344f36c88c70a72c000263e734ea400356e726c001800fd502fff00264f4a36000495f86),(4,0x580380180080,0x9c2b2035a336d81dcd7ba42017324436e960fa449a904bbcd81c4fa136db7a6daa),(4,0x931911901880,0x6145de6242b340073bbbe891b6dfa20da21e8d130581e5366a437345736dbf5b6db56),(4,0x381181081951,0x1b0506e003d3e9a34b7b0a1a45e47320026cefe862b27643752085a010c01f75430005903d9d80a2b9aa),(4,0x913903881581,0x6d9096346f91a76a0f56c004485f17360569f000491e566c510db65b60033efaa),(4,0x183083953933,0xd82671e000e6bb12a0ca9b47c8a06d8f195dc660b99eda330f7f1800461e020113d2f970e098a03436d82),(4,0x905883583383,0x21b379817914a00c8ffc0003a5ef4d818c89ca8088f4d864db711b20098477b936d120c3a),(4,0x85955935915,0x30dbb36d836600016807c8436db23040b492ae44c18052bba03886dc3016dfdd2),(4,0x885585385185,0x1b662300065af6a9009efe0009adec8820281a3e4d829343d1f886db1440387fc001e5395da606db2),(4,0x507307107007,0x23746d1887ede5ce9823773286d1a63506e9806d97fbe530680081ff4794182),(4,0x317117017707,0x206fcd8008f7e42386801b37ef5d0641c00055f7c91b018c3d0961837021b0008e73fd0b7fc06d2ec0002d9e45b09d5f732),(4,0x137037717517,0x8007eccfa51805307404981a07aa551c29b620f330002c0d80360222b818c00550780008a5cca18044563032),(4,0x57737537337,0x1c3f1f1e7482a646015cb3b5c8115839f330d80534fd89b6d1309da8c02),(4,0x757557357157,0x8040dbad8041f380007dbc69306400012e3d96460a6d81b255e836d0d30f761bb141f34d166000412ff9a),(4,0x577377177077,0x611d0c006998fc3e5a8d1b6c5367abb30011a9ee746015dfb648dc7e00de3d8a6004ecfb736db76af1a00248fdc2),(1,0x777,0x825b4f3286dd2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(3163656,[(4,0x940930910900,0x506a4901199a3a54c085007920c0007d0e97cd809ea3da0c36d802c699fee7d01a784ed5400ee6f2a),(4,0x480380180080,0x1b78957db8936c2e121a7027106e3b00013af12c0725c002bbe24c1738041dce33600081fd1200fb7dc886daa),(4,0x931911901880,0xd90c435a4de4761a2fb000a85e1460c02c77661cb6c16a5dc000308d2112fbc01527000188ec20e0f385200c0fdbf2c1da),(4,0x381181081941,0x60022cdb7c9b64f0837081da140a9b136daa2113694c003d8b305480cfc712),(4,0x913903881481,0x360036e7cd002047c4c8c05a86f6f0c3604b539a538801085af67425a000257fb38e873001d47098606f5be000871c86a),(4,0x183083943933,0x308298027fe78805abc69b00022dbea44da260b0b7000d58d8930b03fef1981b45c00125790c0f25801583b086),(4,0x904883483383,0x6db6c550008cbc29430477c9fdd317e41739b07d27cfba6db473d00eef000713385366),(4,0x84944934914,0x506b998002c6fe26db0001021ee10c02de47ab981fa6390db009355ec535c78003d13d52006a87a85a),(4,0x884484384184,0x1b6003896fa9826f5d85aa80d80f30000f77ad9b681a6d5330e8acf740008fe1ea9c091b773d6),(4,0x407307107007,0x43000cee3ec8004c9fb94420c0a0675b040038b7ef11010c3e0012f76a08001a5f7c536d92184278014a6dd8e),(4,0x317117017707,0xa00a1df6260d1fda9b021c7801b759fa4d8000a4fd1140002c13dcdb3e5683ba536d960036dca),(4,0x137037717417,0x2400a67c80906f326f6e479532aafe005b679a91374d803a26ef731314f8530e66bd977e7530003c97d2),(4,0x47737437337,0x449e0217713689e6db43823fa042002923ec936c00270f573714d1d26c840d6edfb5980dd9b9873e),(4,0x747447347147,0xd81b6700015b5f640b8b7394d8bb0d36c90fd3c46b014d982d470002e376b3414239bc6),(4,0x477377177077,0x218000d43fe14b790c9301847b426cd8430018d0bf5ba0609b6002ed73c446c008d937c3e),(1,0x777,0x8dd26db26)]),(3261960,[(4,0x940930910900,0x36dc4028848be8a6d89b6c584e4e436c148000eb73c550c01d45fe8db000253fba),(4,0x480380180080,0x1431a409f601360000fc3d541377d885836000213fc7162b21b766c00607ea8a4fe8cc83ef5a),(4,0x931911901880,0x301e7ec3043841fef6dcba14304c8093c00249698b6c04a038001a2f981221b439b76000338f38c44340000593fee),(4,0x381181081941,0x37a0a444e00617fe25c6e57f7a5167f9b25bc106b3d43fc07f9b0031c6fb3e106737adb6da324c7e002bcf52),(4,0x913903881481,0x604d0f8000c6cf7282866849f6010839b23abc8600018e7d16d82d6add153251d41ea60a795cdb254300030ff06),(4,0x183083943933,0x812c0c00369ea383007b637bb099b80463ca6c76e4180012d7601e5064350059617fefa2909c008a580005add82dcb8002497fa),(4,0x904883483383,0x118000feffc80009dcfe2271fb00321b5eaa064afcc1110db6a6c488f41086dbc4672d2062503a3f6),(4,0x84944934914,0x436d8162bafa4c00be5f74d80913aec640017f5f6a60cbb8027f6c31b0b64ced660aa0f00181cfb39b6db46),(4,0x884484384184,0xa0c06c67d8639a1b0edcc301063bd05494f14010c939b0cc436dc4300ba8fb54e232b6c0013af840a511b0da2),(4,0x407307107007,0xd8003a73f830078db1cf69b648604122c00065ced49b127ce17816db066d80270bfd0d40a),(4,0x317117017707,0x1a0481a8ec3609b66e3f00e648c05405eb5b406df13913606b076792306dfa),(4,0x137037717417,0x11039a651e9631957003fadcf666d892d7dd811003c015adafa4c0b2df8005ade0581b708430105e9edd36c0081fdda),(4,0x47737437337,0x1b601ee78fd4c36db3280610e00695d8068405826b00010474866014033f2604d1f7e9b6c7fa976804dda),(4,0x747447347147,0x67f78288389f46c00361f9bdb608386ef74e01df3000acfb10cc13b9cc315237100690fdd09b6e115770a),(4,0x477377177077,0x36008ffd8ad84351bd8b9b6e884fa1b00585ff464df9806e470208083b64fdb1810004d1e56),(1,0x777,0x6d80dc3f5f83740932daf0a)]),(3589640,[(4,0x400300100000,0xc85a9802058e603003c323f7e8a0c22916ec26ed2300b2e93d4d8b2f3e96a0f6eca064cd69a02),(4,0x310110010500,0x118a2e3a5ce100003aafd4c20cd874d83bcf00169fca9a3916c001beec0a5c27000350f24c6bce43e66ca8489ee6),(4,0x130030510410,0x581c0919dec1b653dd5d81497ba0041fbe886c045f23a19817c8f980adb526c78002d5e618f44db1d304009bf7d92),(4,0x40530430330,0x4c9ec1b000eb3ba59e00c052bb0000ff7624c790d80436c9b6d990592fa829005eef7484716866c2346ec0001fde16),(4,0x540440340140,0x36006fd1f72b893bf761ea6d9a915b0cdc9f30e9dcc000f31ca98577c00104f7c8d43b440687cbdb52603e52bd8c6),(4,0x450350150050,0xda50ddc003fd7601300b8a33c5a6c0213c5e460432f0002cac20c711803cebfd8e8af801931c29b6d8920d8a),(4,0x301101001550,0x1956022ad193c400007ddff5a006c1bc0007bfe910071e4cc01918aa4f000c0f84d8005e7f926336bc00a037da120dca),(4,0x111011501401,0x61b6c30c508000792fd4c36000419e898768fe8661805117626d82e47d1fc1b71e40003a6f82),(4,0x31511411311,0x340c0061dbf9990c3e00474e1644384c60b4620088dbf8326c105ebfd86c8a3dee150099f992605208af92),(4,0x531431331131,0x36c09af539093001353d108014bf3e4860077d6fa4f2dc89c001b1aee76edd41bf640003fdfc220ea00013ff82),(4,0x441341141041,0x1360c1c3ee4c4254843cc19040178edc46c64e53c09b6d1c09d6b0005dbe14cc767a3930fb20005e84fca),(4,0x351151051541,0x4da9002a2a7f210dc0400206aff14c3959d19ada2ba79c0e30c731e600305269e6db06),(4,0x103003551451,0xdb4575727d4ad2d68e55aa77bf59436dd0b1cd1badb6a9a418186d8a),(4,0x13503403303,0x10a5a7d0ddcc06a0ae34984055e7b93059169a8d1df4001dfff010db54db6004e80f245006),(4,0x513413313113,0x396731def1ab81b6c124180110f0986493a3d4c4e51c00c813a0c09c3d80288cfd1a404257f0006d73e5b741eaf0cf0a),(4,0x433333133033,0xc0249e50da0d00004d278264074281c0660d9b0cb8585739661b76322b98ad32),(4,0x343143043533,0x219d4816000851e75b005baaf9530000c41f8b6c02b31c29b6c94dbf4c02567bb300510f37aa),(4,0x153053543443,0x6c01172f6490c000e4bfba180005fcff921b3710019143c0a9790d904002ba2f52441fa37c002345e66),(4,0x4553453353,0x18348720daa4cfa345097cdded06d8029c3f3520c0040ac000224fb38203bae67e61e01b227d86dba),(4,0x504404304104,0x18285dee4db6e16c0038c9edc280022bfda388c0024efa686fdcc37cf312b3a000041479a),(4,0x414314114014,0x139190017a287eca1b6ed130b019974a61b34436dd430042eec7c5060001f8f7ab6c1c223e36),(4,0x334134034514,0x6c0d8ef0003966a12a3630494d7226db0eedb7a56e801c4a7d00cdb62d8a1d7b7094365606df2),(4,0x144044534434,0x18000583f9941b1093771c4841eec39b2bc29ea660a6af8003f77c5b02d960020dd844471c524fdcea30000fefa2),(4,0x54544444344,0x1c9f000c8d7b88c0a4bb5d0cc074fedc986e4f66c8ac7ce0dac1aa21b000260fe2d3013a6ad816),(4,0x554454354154,0x36db0686007bfe8e5a0c006003c5460cb03cc95b7e7ad80bdfb2c0472400004cfe8cc018aed072),(4,0x405305105005,0x46c2d8eee710c000779f8ac01e64751b004e2e00034f732a01bf78001a9fdd366d90c198088c739b6ee),(4,0x315115015505,0x1b6001b2f3e4a024036003edbe253002d3e820d5ba1d3c580040679871c009bdc00216e9446e90536ff52),(4,0x135035515415,0x8d804bd8406db78ba0006077db436028a8dfa39b6c5b6d14d807483fb111ea),(4,0x45535435335,0x4db3cc0016d4f74c36c3152687d40c28000fd6c52100b8001fbcfc10d801181bf8e7020003f21ff1100014d29f96),(4,0x545445345145,0x6c811dbbbd8130220fce9b6c008d0c000227f436bd91e8e9c804a00d8611efa009d2beb4d398c1e2),(4,0x455355155055,0x330000b93d580487720c9384d4479c1b6d9d0993c86d846c1236bf980232fde40001757808c0b547be06),(1,0x555,0x60c0bbf0f7cb6da2)]),(3702856,[(4,0x907986981980,0x1b02416c13b44dab9a200227fe0299bffa3da72c5800427d1a920db42608800cc79402346dcdfa),(4,0x87977967917,0x6c33cef0004aad14c7439b0e907b37a408c004e9bf49b000635fc1b0575ce8b48c03b2b420455ec066daec02),(4,0x887787687187,0x1b621e29bd8c31386682cc0080ada33e4d536dc8a214d801fde7e8cb17b9fa)]),(3571784,[(4,0x907985981980,0x414e78cc00df474c4d8028497c49dadb009336681a6d9652777b064400665ec8c3445bdca),(4,0x87977957917,0x6152f989b600596d864a0db902387e504b14001d99a136dcb9801b16c69597326),(4,0x887787587187,0x9503a04c266f002287ed9995edb800595b1a2394a00055dfa40022bbfc48006e6f24c03557dba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(3674184,[(4,0x907986981980,0x13302070a6c011d3a04c72d7002a6684a60055dc8390b7378e4b0604acea0c88005e247ba),(4,0x87977967917,0x200636db40cdb10c697216c986aeb7447b6e1305c9e8048988a76fb615eca0000e9ff83c3b741a02),(4,0x887787687187,0x186fdec314db6291b1663f186d29140c13004b4680946301a2da87a)]),(3686472,[(4,0x960940910900,0xd86e54da06a40ca2580043f741a6c001737f56440762013efb44350db2d80194e798e13e000567f96),(4,0x680480180080,0x236fdd8c9e3c80a50fd8606db47c802bd0d1d402467a422841023c2d8345fde41b76),(4,0x941911901880,0x9d004a2535815a1b97a01e766949803745f9a301c8b803ac6101987ba8c001e87080d300e09c00089f280846cc4a),(4,0x481181081961,0x157ba24c080f464f36c6d0d38c9805e55d8cf01fe5000b0de8426400e247e16cda39b02477fd82),(4,0x914904881681,0x4d80157761428eb99336c4145b6842832688fd4d8261d63a3b5b1d177840ee),(4,0x184084964944,0x9b7aa3695923a1260245300045db0c802abfa112a2ea0a88005b53d8b0860b874d093001337c2),(4,0x906884684484,0x26db24c1b1539064e7ce7e41c60268fb94db0497537a1a6db6699158f21e1c396bcf412),(4,0x86966946916,0x6c17b16d80646c00088bf150a616d1c9b7a983c6d2160a1b373a152c78d1d64fcfe0043f9a02),(4,0x886686486186,0x118017f3f1319ad60059ff5014c1bd868891fe60db466d80106f206a1b4682635a69800bcfdc2),(4,0x607407107007,0x880e90c0d01a00425ed136c023333c56b084e543152e844838621ba6daa),(4,0x417117017707,0x18b59692b0406e506dfadba6b05019da6e40560fb3ce19b18c6b9a1cceaeab9ba),(4,0x147047717617,0x30284d43521b6e989f5c00123cf16db62e402c13981b62cc0245fedc1db78013aea16e),(4,0x67747647447,0x262ad41534ec800b3ad01cd83557b66b6c03d5bbe6f1000249f922ae6c936d84465a3c6),(4,0x767667467167,0x614c708008d3e6b9ac009b8114bc3a128d9192a274279b01c21afb126840d5f404c08b4f6e9a6dca),(4,0x677477177077,0xad07b0144ffa830002defda616db7a29cd43279856178008cbf20a4c36fd734c4c19c8f999005b4e0003fb86022),(1,0x777,0x2fdc801075cf8390d81bcf466)]),(3326024,[(4,0x950940910900,0x2025577200b0f529ed538e552e70500cccd18a8e0d1b714ca084811fe8e145ef46dd2),(4,0x580480180080,0x36cd20c02bc9dfea60971edf3e40182ff42bcc300198c7914035e0ec374da22d535087460025c782),(4,0x941911901880,0xc27ef6d9a6d9a708ddb87414860056e8fd48d8e24b8c2004503f6623d27c000ae5f865086),(4,0x481181081951,0x1314e314b30ec03e6d800b2bf446c12300b33db36d8030c97aa623da7608658e9f9018a),(4,0x914904881581,0x21b564325b0e7bf001c91e82260dc1a1f2009b003833c140d08d4058206c19b5dd2cda015c8cf9ca),(4,0x184084954944,0xa57a829b014cad6a0e9b6ccd204f3ebea16886c0008dde46282188d99b0126e7dca),(4,0x905884584484,0x1b6c98656ec521277436f98c8d60044fa7a6db839934f3fa73cd9f6d58ca0672007b5e414e),(4,0x85955945915,0x360010f2f136d198afd6f4b63fba396db001bf4f9b2818c16002c7d430ca0a920007489f0dc91247000761d866),(4,0x885585485185,0x9c5d80003fdeafb8f190700025ed3d4d802f0bec4c0270e9e89301172f94186413e643d7040c7dcce5001336),(4,0x507407107007,0xc5856a0c8da056861d0088db15b6c92005261d14c08753000a2cd1d9406865fb62836c5e),(4,0x417117017707,0x360117fdda40051533e691b6d4db084428d2d450646db6e51ebdd1d36c0058afd6),(4,0x147047717517,0x400679800133e80fb098b8ca074d80122ec19b6372707e8b4ca001d0d9db6003347dd36db0b2553ca03236d82),(4,0x57747547447,0x25bd8408b02198fbf4db6c0602f8414db6ddd38437ead15d90058524d4153093ec00d8b5034232fa02),(4,0x757557457157,0x1181829bf20d9364951f8002e4e90b6d9ba800263ca006602b2b7000c93424c5011b00e9a1a842),(4,0x577477177077,0x80271fd009700d408036fdb6106a30003f1b402f6c00482f64cb3d3004293a20306001863d59821fdea14468330e102a),(1,0x777,0xa1b002ebba01421ba19a)]),(3670600,[(4,0x907986981980,0x642d2ca0c144d8052bd05282c022cfe39084a00066f3e18800b6dbf0ac008e71360d0947218278bcc03b15f486),(4,0x87977967917,0x23000b23ecb0409940ca265f7367d82074db6d0a1b6478b90db6d09e2),(4,0x887787687187,0x3287b698b02abf75066742d3fbd1960834c00463a63360381eea04c41dba18d15c4282918354d6c0a)]),(3195464,[(4,0x907984981980,0x83cf606972f422600611d80b08283ac055ae84c527f0074fe90265b147ce94db6e16db56),(4,0x87977947917,0x1b027fd1c980619dd06980ca8d5025312a52e502a500081f4c36c1b29768a98146fef0c24f39067e),(4,0x887787487187,0x36d8286b044403333002a0b4345062a221553cc9022ee7ce4694c01fc8e864b7bca076)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(3293768,[(4,0x907984981980,0x2000c61e46d86852390248b7c04f1d08c02304c20a4db76f323c3000eafa09e7041903d1e42e2bec3a),(4,0x87977947917,0xa63a832233536f884b46daa5003c97d06a07a22e8709918d807365d806),(4,0x887787487187,0x188c13d116d82604359d08da85647a59400611269c872ed305f2e02c9f9d2)]),(3704392,[(4,0x960930910900,0x103ec58011c1d10d802383e0c7ebe02cdfdbb212e00581f68d3098035056a0001b0fcd9b6c8052234062316),(4,0x680380180080,0x818e5033ec00ba3dba3dc268a3afdd009b6ab0737cf53168b700357bb1e6d8012f8f92),(4,0x931911901880,0x36d1b6d9a6312f5574f501547b000275f46230458c1e884080fc007eb43471ab6191b70e),(4,0x381181081961,0x4d90205afe607a6c9361e72ee4119066700135741b25105c9a3669b600050be0a1a2),(4,0x913903881681,0x3600d96fec42324d984d4d8649b6c536daa6df343073a77a12),(4,0x183083963933,0x36e5986cd36c844ef7204f620000acbd136a3c8db84465d183a5af4326),(4,0x906883683383,0xd818967fb730085cf216e6c1be16001473600c44a668c86e9f6040836000837e1f6d2180406dda),(4,0x86966936916,0x84ecc2f7b3306cd30beac00cf7b046c0c56d1536c843003401ec5360227f64e2619c00bf76b062),(4,0x886686386186,0xdb20e92cd0c4ddf00849e806604ada6a146f055766d3511838cce6884484d86b029ef0422052),(4,0x607307107007,0x6c18581cc046ce6921c82a39c640015de501a602400d01303235ec50800355b44468349ea),(4,0x317117017707,0x143004767fb5413052601221c0075d696b6db2a00f95a3d5b60835a3a02613af8018b72815b18316),(4,0x137037717617,0x286ddcfae7c8339a07ab9fa6a437303c5f000f6bc838804d4f6cd3231b22a),(4,0x67737637337,0x201549a810551c84230067038fb6ca2e3e788801d28e418d814f7c002727e59073c027df3230031ee8a6),(4,0x767667367167,0x800100bc8db0642c00b18324c5f700d2468ea03c6d401a8c233778000647b126d803a6fbc901fe),(4,0x677377177077,0x1304c44bfb40d936007d9d24c2382d01040a05428645032f951362461bf99a),(1,0x777,0x18393d04c01d9fa81a)]),(3573320,[(4,0x950930910900,0xf25d80011b1fbd688d3dbad0d8c1837c2e6e9b6e9400ffe2be1db000294f75b6db63367ec006bba62),(4,0x580380180080,0x1b8799bf5a5980725d19cdb48518e9f79f3364547e9600963427303723000b51c83180146fb76),(4,0x931911901880,0x1b6f45f3cdb56db23937e91b01bf99f03600098fc99b01913000713d82a3cd1802386100a),(4,0x381181081951,0xd8013f9e40c61a8ec63c7427008afd29a1b0207f455013d7a3d2209e0047af68ccc186ddd468ac2d53005736c2a),(4,0x913903881581,0xc350f9ab601eee100246c5a600003edf74803c5fb373003ec3e8980773d046d8046cdfc2),(4,0x183083953933,0xc2dbe823017cef40a7002abcd40808092020a684b0887746ea6d9d75ff3a0a81a82a),(4,0x905883583383,0x101e237da29b000f05fdb9b00515ed12301d2c1a8426dc9b6d936d880226b485814d8e80e),(4,0x85955935915,0x36d1886cde61394f42a5ccf600771be0cb00006fff52628a00124f7bc32822),(4,0x885585385185,0x6d8003c2fc2055d74548006a3ce04b341ced2b50c69b266ca0a980247690d30253d3a12),(4,0x507307107007,0x565f1d9482e909b5446490db64a962e98cc0940682b6d92026c9b40890d056805fb036),(4,0x317117017707,0x18020a7b56ec034bde6889b2611bb6130ad42561b211a1a6089fb41c907f9aa),(4,0x137037717517,0x194323d0e23a4009143d54d920f9f980529b8002d80f24db7028005c3e001b47426),(4,0x57737537337,0x30168cb4476c80850ba3609801e8f50c6b000751d82064135811310dd4cc12),(4,0x757557357157,0x6db666e855d29a024524c01ab8d0860003e8f926db15b0022b721c98188fb0005e7f8b6dca),(4,0x577377177077,0xd9c433800596c2025281537eb043cf800260d01918123d9a71dc7696e2130207067b06),(1,0x777,0xc2c81d83a8c017f75036)]),(3675720,[(4,0x960930910900,0x11800203fe9460f26f6a881408644e017e6694edb6c01a938406ac0c125ceba1dcd842257a1d36da2),(4,0x680380180080,0x8c034ed2da17543004aeda33f360011c7fa36229ca7456a1800509f1110ba00012c793935790049cad4056005e9bd9a),(4,0x931911901880,0x1a69d156e8060581c2004cb2f3c7264f00607800167e8ec81caf004c7e8f7a8018a5d1d362c0ffd2946027de00173f41a),(4,0x381181081961,0x30d80814ce104a418001293fdcca1a5050cf9000369fb530b7fcf690c191e8f88581fa),(4,0x913903881681,0x46000260f46436d1327993a2560236f3f460c5c5bd1826c981b18c10110819a036),(4,0x183083963933,0xc23fe0003daf011b6c29ff7484c03db5f400236d13073cfb648c8b98a1dd7b0f1d88a1e4306),(4,0x906883683383,0x1403f66a0490c006a1efd2c1a325a4b002f6cd19305abbedd94003df73f2a81abec01697a308dda),(4,0x86966936916,0x206c00914fa5b6dc31800983dcb88a5ec911b14c1b14c02303db8cf6c03256c12),(4,0x886686386186,0x190c4821f7841aec833b10d0d274de6c0b03252680586b4a100dbde001223a2221b65848a6d01a),(4,0x607307107007,0x26dc0f09e421301aefb7446ccdb726c0841e1a626c115f37904591c2),(4,0x317117017707,0x36e032b49d20f3f20005c9f4db40693800293d4008d3474b6d202540650464600cd17ccc2a17b06),(4,0x137037717617,0x10006011f86db60d2010a00d8136dba440001f6f82a004256fb143b6e68d80c966c32),(4,0x67737637337,0x26cd36c1102f93d89b0023a3e9985024c18e5cc0cca0e446db26),(4,0x767667367167,0x8c44648fef20dcdb34c09279818a1926db074e3750636111c4e501a),(4,0x677377177077,0x645619416606dfeda26d809aa3fc0c2ce9a81310ca1a410e3db14c0270c00204e814910e00f65d1d2),(1,0x777,0x31ee604fe6ba14d9826)]),(3585608,[(4,0x950930910900,0x1b6d9028ad1e3306791d1821b566db632c70350629b005a137a26c0075d7b76),(4,0x580380180080,0x1374601ee7f6088e0db6dd303a2f0001337bb36bc9dda8326dc2400427a22),(4,0x931911901880,0x1208a24d00281a246c1955bbb036d40c710c004457a0d40739ba1c40187fb34c01536f66484a),(4,0x381181081951,0x8cb22fed08804fdf0009aed0130067fc842483b340b9bb36d3266c92db6dda),(4,0x913903881581,0x40adef60e3237db6d11a48c01b65d0c6d80140df844014ed7080db1f283001acfe410e18f7b7645019e65a6c0a),(4,0x183083953933,0xd0c7609b07976d019a09f39a1010b682e90000c5fc100cc17fed1df3f502369e20e00196f41a),(4,0x905883583383,0x36d8e4a1c7425603e5af5074800871b60629b6289779001a2e3a25db00428e94e6dd39b1aeef36c42),(4,0x85955935915,0x8319980157b46646c18587d0a9366f000acfef5bd8193e7740318600a533a00429fe014eb44711b248dc2),(4,0x885585385185,0x4666d8a2169f6c058d34f630daac80bba19a4f08753466),(4,0x507307107007,0x86c4436302a23a05298480fd763dd8075d9a4a2180533c000e6f4c584b1b57b0f48c4b801394fea64ffff326),(4,0x317117017707,0x11d010d8e761b8461b330a827000f17d04cc00da75034c022b3a31e6c04d70be16000187ffa),(4,0x137037717517,0x262830bab46edcc022d3dd90245cd0128600535af6646d5343cf078004e1ec326041fe60a6),(4,0x57737537337,0x2860bf405d8231f566501a3393e6e21b06e62b688b6328a5ec58840e2f001a48e8a446006fbff3edb00f26c2006),(4,0x757557357157,0x40fc00597ffc58115a3b0b661b8f4916df46d8a6c00357bf218000a2b6253603d3ea08b6d92),(4,0x577377177077,0x10271ec004f734b5b606500d41528300423b9ec3c736d8c02c9d0130bb747c4e190c06a77d92),(1,0x777,0x6c16480ecc3143cdda)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(3688008,[(4,0x400300100000,0xdb629f2bb4e32026d80eb9ecc9b24101fb0d10966ff66c40585da3958c6fb001951a4a),(4,0x310110010600,0x4dc2cad1202d408277a1cd8e4c4f90124400d2ee889802e5ed8a421bc5b6009efbe0e),(4,0x130030610410,0x9a4fa19b000768f34d2041ab6a0e130afa72809a6c523664502e00216d18a),(4,0x40630430330,0x2182b00b50436d8726539f33650f2019b372149987a6d900deefd8544eab21ba4604e4b5a22),(4,0x640440340140,0x6dbe6c1067b7ac431b7c7fa05c8c000f3fd9cc104f4f236d9a603ae6926d42a),(4,0x460360160060,0x182a2fb726d817b997a29ca49a8410f1c6d0082b5c00a187f490012797b8c18014732801c27ed1899070bc86a),(4,0x301101001660,0x6c00134fe0b60095dbdfb9b60005c9f072364f2f8643006788f9a20d01a4465d872c36c96502a),(4,0x111011601401,0x36d91b7ecdb765924c2094db00865f4211a07b35269c8430007897c9b298b0fa1d2),(4,0x31611411311,0x1a009a1d41fb637d1c00debe8d4436dd606ef9a1a2925e8749001387b04da020090d0cd807236000b6fb1ee),(4,0x631431331131,0x16003077000713b18606a7e8d507c479034f03c0285d41ab08518941bb7e2ceb54057404b6),(4,0x441341141041,0x18afa83100380445cdd36d936c00a313f9cdbb300c2a7b2490077d7ea0c98300e705a85a),(4,0x361161061641,0xd92f8afa0313dcdb62db61eb09ad01cc94bee649839efed588c4601b84f5006),(4,0x103003661461,0x1b6c09b64a14e1d60000249ff4029c0e8171d0f9be6db6005b1cfa4d805c9ec12436df2),(4,0x13603403303,0xc1349ec3b2c7300827d853100113efeab6065f3a2b69e187895a316624199ef94f41b69f2),(4,0x613413313113,0x1b6152cfe906c856539037230014f7d9336e017ab1d35190af000de2fcdd8035e790026db76080c1bd801a89a42),(4,0x433333133033,0xe1360a0a281b000c9bd51003d50d24d816a6d18a64c11a3911a36888061474630c7603f402),(4,0x343143043633,0x3040447103b3bd1cc5f2e01e534136f136c8db00277ffec4cdc02e7d4247f6d8a),(4,0x163063643443,0x6d988075d9d8533db1c6b59e81300e71b00a0463a83268db7ec984214de8336001cdfc2),(4,0x4663463363,0x23500e40e5a229800d4b7a39430410a7741a5036ac38003ed698e4db4501ed801a2fa86a6c156c688100155fba05a),(4,0x604404304104,0x1a178031ec0007f7b83d6c00f3f5036306c36d4ad8f36df2227ea0da9b689600074fa510437d61012),(4,0x414314114014,0x36d8b2026777c8191046e38d70054034a738d158b0003f6d29d047a2e8c41e778022ae873611272da02),(4,0x334134034614,0x286461e3cc0fa7840c2008ab5ee18501b62ee7bbb02b0af9e00247688d36fd619fdb80a),(4,0x144044634434,0x6db00140f8930652fad359b604d772d054d9a6db18088bdcb36a14d808c3a32),(4,0x64644444344,0x8e4d80419b0cc25c73a086ddd430c9d81ed94026b7b0446a0c0800027dfc2),(4,0x664464364164,0x808f982013469ec161a1b0498015b4f415de80016f7ec91b70dec14b6a7a290800c5a1a28f7f90c009a7f96),(4,0x406306106006,0xc2e56fa04f1e8e1e7290085fad1db601afba0a1837a80fc6c1aa1816a869a941b2),(4,0x316116016606,0xdb68b6dd8c1b9800f947ccd801e368ee21a82083390e5200fc2c2083820f83a22),(4,0x136036616416,0x60dcd5a1ad402400985d06a07d1b60c460601885ec99b6c09cc6eeeb8200a),(4,0x46636436336,0x1200201ba1b7025076e806400c9b082536d1140db766d9a832a6ca0726c014e1fc2),(4,0x646446346146,0x181c6c72820a0c0051beae6055da351247a32535809849ce9690503db736d8001f3792),(4,0x466366166066,0x65eb5d19082800029278a2020f3084aba1a26c8c13300026ad34401eee88a0ac2f455b07acf0059cd7ba),(1,0x666,0x57068d09b86)]),(3327560,[(4,0x400300100000,0x841582973468d82bcdce828fa3edbb28cf7306ef0bf6e00815a1987ffb000f179a260fd7b43212),(4,0x310110010500,0x1847204a36440474da86bc53de8728c03cc7a0dd65934c007dee809b6000915fa35a9661002),(4,0x130030510410,0x435106c10226db000f4dfdb025bda3e73605bea682906e6210233d0d8b836501980ed7e000611a3a),(4,0x40530430330,0x1b6dc18ec7f0819b08740461928886a0c9b6c061c4fa28db6000751e6990cd8002e8f56),(4,0x540440340140,0x1b6225c474a581c1e7d8a6e067012ec1a62fa33498001aefd8b679a280371fbf50e38033161f6e),(4,0x450350150050,0x2477b74b0376c8d8f7b91720ca86e135833001207b254c7e3175011b4fa0a),(4,0x301101001550,0x143600227f6f88b5f484cc477483720cf18bf406745c00506ea126d8a90203d5efa082000c76fb26),(4,0x111011501401,0x1286da9b00013ff93e6d82347b5046c992dc2054c4b9a7402db022edfb993505005b068b09a12),(4,0x31511411311,0x136db136142ec005b3d18a01341e8362c0e9b10c8406d66d032788deac80bb673c852),(4,0x531431331131,0x12c3d6da26c15d7cc5ecc22601338760050f9986db2427a),(4,0x441341141041,0x30864f00240ba81ad82371bd01249e6d898785e907a2366ed8052d3f2794002337a08da5d7bc85a),(4,0x351151051541,0x40b9bfba232124ccc0800a10d99b007d9f41b300821ed026ae87ee),(4,0x103003551451,0x201f01788d81ba7ccc38c07f9b0cb16d09001ec1e29b64cfa6743110f0008a1ffb36063c5ed990967f1c81a),(4,0x13503403303,0x217fc3a2d6da0e1a35692991d13e4a0443001c2ff910db7200906f76e),(4,0x513413313113,0x30d9aa75e436c93690688b4b660e593ec936001b7bdd3300b663a0b3200003c37d184737ee),(4,0x433333133033,0x91ae00f44e8f5b65004d806c56d1098002febf9cc25678007d1f768ab9b78986db6dc08d8a),(4,0x343143043533,0x6db95433c333668ac61408ed2c04086889c8c6ead8d36c00388bcd1c5f4604932bb0b31ef9d18a),(4,0x153053543443,0x4304bf78000d8bf5f61620f04074c32e6afea0ab1c13a327a0168ed28db6ddb9b00688e8a8c1b6daa),(4,0x4553453353,0x6069a3d1cb6dba19e68000edbf064f49b52107b0023617b3cda060e51a60d9b61b66),(4,0x504404304104,0x3603f25694b42496eba0a1836e9db0054f68a9b6004fda85980e19744331c07e00227d882004a97426),(4,0x414314114014,0x21ba2f34013078bc00eb9a8326422016cbda385ccc20e5400a17a01cd813feb4d23600236fc2),(4,0x334134034514,0x480c10614339828bc0109f21621811f5b24054d8002cffa50157f72835119b9019a026ca0611201dd0de),(4,0x144044534434,0xc5b018014f7080cd56d7a026d89854ba79d064410d3910422ef2f9830c4e7e8d520d5f47a4de7c01159a0a),(4,0x54544444344,0x23d736c23d70023507da6c1092bb036d8163e74732370200a6fd80a613bfd25609ab3dd2),(4,0x554454354154,0xdb01ec7afea293f00903a11843002394f81ddbe140698c3600805a34368c37d6c5ac4c1fc022b47e8f9804b461002),(4,0x405305105005,0x28017597d81802e04e8866c9aca79fad801fef6aa80136d80023fd09a7e98850720c222),(4,0x315115015505,0x2d9d80497d8452f8746ea07e3c81ce419a5a7ef20acc8196009a3d84ada15fc55d048509e6a90042ee8ee),(4,0x135035515415,0xd86525d20036000837d910067b6a029ab70093cb90c431a3506a23769b6c00be79fc4c001279f4e),(4,0x45535435335,0x1b766da41528eba10de06b7bf453ca056c28d1e80736db986593cdb2),(4,0x545445345145,0x180a218020ff363603469bf94db666d80222d401901482d1946001447ba591bc30a06a),(4,0x455355155055,0x1fdf50000326f0341cf3df30c1b60a10fe80033c8f14403fadc86a6006cda414986d801db7a30db00010ffd2),(1,0x555,0x2003e1df8adbb6)]),(3670152,[(4,0x960920910900,0x601e89c80983b6e6491b0003b4fdc9800126bcd236cd820003f3be8c9b7eb6a77d9a3a),(4,0x680280180080,0x26dd26c01224de09b6c00cf077d2db8788c260f75d042010026dbc8b7d41c21ca),(4,0x921911901880,0xc23c76000e5ae4604c18012c71bcd800e09e04afca060074cff598123373458224fa83328603318f7a618cc2ba832),(4,0x281181081961,0x26c92063d8b9bc836c26ace7aa03fc801666969b6c82936dc182dde8f4986d800a349fee),(4,0x912902881681,0x436e16d9a988b86b460637e4378cc4185c005733a194a0235a9e909001609eea8dec1807969a80a),(4,0x182082962922,0x1b0080f5045c019e0f21932327e23d10b063dedba44000cee7a9b482a403a63d08afeb019d7081b2),(4,0x906882682282,0xd801ad67d04b8c862981e2e8c56db44db069f3da818dd2b00298682842da002e4efe2c2f6ef44a),(4,0x86966926916,0x43027bdbda79469576bb60b8539f9b6c018aaa7a3340204f64f6db04c42e6d5b000e27c5e),(4,0x886686286186,0x20019e5f66338e02887442626ebf001b927e57432522fd2d1a0580792e6eb6054eefb18e65072026cda7dba),(4,0x607207107007,0x400279bec04005e37fb54506dc90856f390f1c77d9e746c8ea006d9edb7500338ec1a),(4,0x217117017707,0xa00aa7b00039772109b6d5ca0055ec00222d3cc60287ec1125f90cd6db544000761e66d88f639fa0a),(4,0x127027717617,0x10c013c3ef0da4298207846d800cf7f6e6d8d7a6ba0086c0006c3f754334d7f4e36d800775f82),(4,0x67727627227,0x11800841ec835ef8008bdb08a8446303c828960315b0a69e9ac09856d5c82a6a11646539f2),(4,0x767667267167,0x903c45e6046dbd64812db6cd20144474810dbc5b00a17f76c058efd9a),(4,0x677277177077,0x60755e00065beab66653f4660abda3c150000c857ca9b0169d9fc93003933c54dc9b6dba6),(1,0x777,0x300c9af4036c7672fe81a)]),(3580040,[(4,0x950920910900,0x1b6c16d8004053c536db9084bea1ed01a6dbc4db02c1633c9900893da3003fba82a),(4,0x580280180080,0x800cf9bf66ce59970002edec7b9b000fc7b54e033927703e4d99918b5131b21eea08281b3a397fa1a),(4,0x921911901880,0x6c76836690980caddb01d3090125a4e000524d08402d6bdbe4906e4503c000263fd2c9825ec348002b9f92),(4,0x281181081951,0xd8000cb3e6e347fdb344308c1f6000b5278b436c1c7f6fc84210401e957d10431b71568c9b4618170269e30dd2),(4,0x912902881581,0x68117983639a031b194048b93300264ce408c69a3a3350abcce62a2127006217a724263fe6e6224fd82),(4,0x182082952922,0x4db665b673949b74db601d13c000449a3b85ade0258ef90326001b4fbb40347e0013fb5004436ce),(4,0x905882582282,0x186c0005b2fa6db8480fdac002bb762a002fa5caf36c17867308585adb0d19d879800053af56db66),(4,0x85955925915,0x1b6dd3c801c45ed1360c8260021a1841c2625e378003bb74b4d98cc6b43086001d01f54d8121e7800095ff06d84db5bd86a),(4,0x885585285185,0xc004bbf709b0001787f1cdbe10c14f81a62609adec000117789b600026dbf9cd83d8590c5202c96e8d8a),(4,0x507207107007,0x314eae0040e68e60270ef74843000737e22e43c01d399400e10d8817b9183010e3f75c0087f90030da818de7a1a),(4,0x217117017707,0xc0d95328056db6684004a5f9039b7ca61352fd8a3600767bfa330131cf411b048e5d00e),(4,0x127027717517,0x6c029daafc920db66fe6db2186edc46ec86dcb100b87f600013d7d8d80591f78e),(4,0x57727527227,0x36dc493e666d8000cc7f8cdb6dd36dd2a1b000d8bc5b01d52c001965d3dc60db0a30fdf420492c8001f8bf9a),(4,0x757557257157,0x32cfad19903adce60f42c0ae6f8d88769b6de90450fec004989b0b99ffe836),(4,0x577277177077,0x801eb30005abc2083605bd11a0a6d801b66a1cb6d168d4acf000ce868a6ca52dda842605a9b500040c00a687bb6),(1,0x777,0x3300001bcbf1c427357321e3e)]),(3195016,[(4,0x940920910900,0x8000ef47d9b70e34d7009d9a3980249d8f4c0d9be030389721f39b0639e86c80aab8009ff9ca),(4,0x480280180080,0x50d824098fe7db148dbf4399b8027db506f51804937c0004a3f26db14b000351d4056c00cd7f9a),(4,0x921911901880,0x2080ee25e66f4050f73a35cc34641681740708bda362cd04ac0350626002b2f36506db3784b5f242),(4,0x281181081941,0xdb003f5e036e5f2000a1fe2b6d8b30c9423680281380240e8466c0055afa4ef4d800fe9a32),(4,0x912902881481,0x98b9245f6829b6ea0ce86c001367fcca0db7099272f21bd4c364b470b05c9ea0ae),(4,0x182082942922,0x1360943510db74a602e0dd049b000d55e0b14b7e64f118631260004d6e240443d4e),(4,0x904882482282,0x186da2209a980883ec5a0c2b27800ae2d01cdafc176000258d304513d0ed386ad2f23b3db7fd002),(4,0x84944924914,0x5577c00959d842a64c6bdad352836dd2c2556436718000ebaf6100ef9a81a4c22c8aef8cdb7ee),(4,0x884484284184,0x400d7fd29370a8510b2162c00947d150600b010709cdb148d92c0856fbd6),(4,0x407207107007,0x100dc99b08cc00452f68980449a2ac180530e8142000308f1361cd9d18400cc22c860007cfa69a1b8bdce37e),(4,0x217117017707,0xa3064b4e9a66f0dfb7e8a0c5332edb2e8166c0156ba83a8212f78c00724b4c4c0523650688c00250fba),(4,0x127027717417,0x308300f201100393e8d4d90960145afa0536020f3c000407a203876a0f93606629c812a3a6aced002),(4,0x47727427227,0x30f447002c5ae833009b6f4014c015e3d8183b6f60cc826db323d195001b4ea163060109f472),(4,0x747447247147,0x8d807e1a08a4f21d20fadd8208d83100ec023d6000342d8136000917c910240c68464b6),(4,0x477277177077,0x101d09d84309eacc1fa6c0094fd109801d374d63ddd1827a53390348607314d8a46dae022fe849000c2f416),(1,0x777,0x2c31083583448199603a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List ExplicitEntry := [(3293320,[(4,0x940920910900,0x14007b6bdbc36dbc4d801757bd7014a5e848805367e7001c80a0c9b20536c0dedce504a),(4,0x480280180080,0x1b0265980033574a32d59f344439e8e56db3183108c5f3b30208e481ad0f72d800323d415b65f213cdea),(4,0x921911901880,0x1b20ffcc00093b4436c0089f5056c31cea0c486154836646e11067c0176f28209b46),(4,0x281181081941,0x5030003f6781b0006273e936fcc788ad1536dd1896ae928427d02602b9fb26),(4,0x912902881481,0xc1d7def98800b33d9a6d41118128f43742d5f00b4bfec46004cf2f24c2291800fbbc0b6d10ecad896),(4,0x182082942922,0x26df9b61fa8aec0be236f50b96ea08943c226c914092c3ea80e30d9a),(4,0x904882482282,0x180f02c460010a762db02bd5ea0a9b600c23c0002e4f336017e7d8c794001befb6262732f21e32824602c3686b44caecfed06a),(4,0x84944924914,0x681d0c0b9e7ef12301fe9d8528008453b094da3da45d813601ea01eed125f010b686612e2fa80a),(4,0x884484284184,0x1819cb60cdb04c417a6c099cbbe00f50e101a21b4f11fca07042fc097b9b078a00207f6d994018df737ae),(4,0x407207107007,0x83e49f3f6a46daa2800c5dd9f0300054cbc9ce5ff15d1460d73f218a400920c00052fa11b12183000e19d8e6),(4,0x217117017707,0x1157200d833c1800851e8d646dc04e1d0dab2c05ddf74436da26c025ef66b0d92),(4,0x127027717417,0x36000f53eecdb3660327731302b8d80016fec226d92a3d9cccb01241b800727a52483a00cb10e448600045efd5e),(4,0x47727427227,0xa06011df07f3a600c836012211e68b0629fb679b6db107200c003e4d29640dba304f1d41c2),(4,0x747447247147,0xa0fc21401bc61a1a6012b980019370ad94258c00b8df9f240009ffc936c3dc6fed11301306da52),(4,0x477277177077,0x187377001db6c1a6da017c84a706d3ebb774210db6c9b6d9d2c29080004fef976c04c7a0a),(1,0x777,0x19096f900b21800ab8fb2)]),(3576456,[(4,0x950920910900,0x6977800ed6ff850709eb0b7ed008b8dcd8000717f14db1dd97fb08013b4b80031cfaa63c29c80b0c61e00a5f47ea),(4,0x580280180080,0x4374306daa1eefd0ecc0407a5a98004837bb3605e7ce5e5003433720cec2cd470004cdeb00a),(4,0x921911901880,0x28de68a0167e430536d91240146fa064c13ebed904347885782e0024ed3d30147d6000146e8ae),(4,0x281181081951,0xc00babdd100d6f7218cd8de1be41b94639d0c3a3e7b6809b6c00109df240127da0a600c9300062bb1090033cd1ba),(4,0x912902881581,0x36d8980540d213043f98378b029dcc000e79d393601b9da4186c004ffec9b000ae7edd2c3f9801337f6e),(4,0x182082952922,0xd821358005e7840c236ed20008a5ee5340db5614739d103f4f000173ff04c05bfef520d36c56000815d84a),(4,0x905882582282,0x32040445c1a42bbe3003abc00052fd8224d956abf8d05175bc0160721b26d8a79fae815b60032af5560080fedcb220360b7fef416),(4,0x85955925915,0x1733cc2e4433e8210d346000e357c2306c684fa692999733ccd360c635d30925439e709b60e46467409fa39b36),(4,0x885585285185,0x1b01bd9747a86f1cd8000b7cf844003600bc530004f7f6013534e530c6a960005eaf8885a86e0012c37bc701fe),(4,0x507207107007,0x2cb7006971a39431b152bda126605161b6356e41985690a608e2f418db0001eadf2a6d8002b2f46da077441a3a),(4,0x217117017707,0x32364e86e10cc9441d099851ab00366f28248c4483b9d2236c84367bd72e90980323d8423000581f82),(4,0x127027717517,0x445c8031dca2fc621803ba05fd4c36020bbd1411a68f1241bf5b6de238000306f64280da316),(4,0x57727527227,0x404bc3440536db767016b9174818680e744c0004a6d1d0c4ef018ed03e0d8005faf44436463cf9c009e9f7be),(4,0x757557257157,0x2102813981a6aedfe718007a65e0edbe6a2806eedf2189b0a357f696a86008e1d2cc0008cb7f36),(4,0x577277177077,0x3173074436c00ac8f649b6c625eed1b3ac1800649eed82768e8b4800123ffc5ac1aa),(1,0x777,0xc1ac3f324a0c00115279a)]),(3678856,[(4,0x960920910900,0x3097370d439ba44300baa77c5982852df66c81c4e8d8a1b0768306c1668e1604d6747aa),(4,0x680280180080,0x438dc001fef40d98d1826d8010fa3f033338070996f8a272721b60edb60700ff5059c9cf43b610ba59e846),(4,0x921911901880,0x506eb6d928646b50e36dbb489c9b7ee809efc8604c00060df8a),(4,0x281181081961,0x98cc87ca1386407c86dc2600270fbcd3780ddc26c18c1b012d87b40a9b6c42c299f406f4601d87466),(4,0x912902881681,0x603e9fc00497e41c986e800375df29b6000a21e8c7f7081b68902b576000ac1d4042001d06e949b6e4c8d50d41b06),(4,0x182082962922,0x8c0017efb3402481f729300c46f7d840285f001181e8239b64e060c000857d803219e31800611c82a40d9bc0127390f446000c007a2),(4,0x906882682282,0x10008bbc000bfaf6590b1390dd4d9460670800d0874325d06cd833e4dcc88d800bf8bc91180101f01b0000f67fee),(4,0x86966926916,0x6db274000f87fd4c960776eb02b36d988cab59df464400a39eccdb6db46),(4,0x886686286186,0x132427b9a3e46000bd1deefa00a2fa310b34e8686dca08348e13000dece8558768c00ff73032),(4,0x607207107007,0x46db110108f6f78a60025cdfed0db087ec00641a72829b47d938896f70982a8e807c8de2),(4,0x217117017707,0x2000c68f032c0c9c8895bdc8ea0d1da6c20555ed44f3f802db7b0473619dd0d180e4fa192),(4,0x127027717617,0x9fb811ba5b7a2db62c800fe9f666d41b4c1b92bc869a1519a35060c843cce4345090a6),(4,0x67727627227,0x2003b55789b6c000298fb31000b76e401b623d3dd0688c95003f1e000d56f62e60b6d3f666c5baaba42),(4,0x767667267167,0x198c3d11e003d43cde6dc886c004ae7a336061e0f3e918ad983947fdd1b649a9227ec02),(4,0x677277177077,0x2057007f4e82159ee60009e7fd988bdb0da2da492ba3b3c6c8ffa858d074600bf177826db60b60f3ac68808e),(1,0x777,0x870b60975d8002e839046)]),(3588744,[(4,0x400200100000,0x6cb879fd396c00a87278237ef506420009dc4f4500ac1f0000fe9f66c0f5db000310744b301107000acb5014bab9da),(4,0x210110010500,0x1001359fdc9b00db86fc993606e663fbac089b6f5602a30c0007b3d0536100974214007e0182012),(4,0x120020510410,0x101010612e000207f049800074af04c02bced01326f0c03c041f35187c40924bd1c2),(4,0x40520420220,0x180c9ba0c3b564000b717a2405faf7a116f90d92417d000a7547ecdb74881ebd743d20792bedb2),(4,0x540440240140,0x143236da39b6c0c01f14d1536c001b0bd5350d54db70288b2000071fe2e),(4,0x450250150050,0x183beaf66a0775db0d131da5802166e00906c052ab800118da726db00087779ac1e8b64300009a9e6c7a3e0220b9f95ebb21c2),(4,0x201101001550,0x1b482ad8042ee8688604c9980019d7b06543b4c0360b00027fd6066de24681176a8680b2366),(4,0x111011501401,0x18099f5035b0081a378a621b1b60cdb72b603ece000c834648ae0b00457f3759003ca7fdae),(4,0x21511411211,0x42dced0050994109b019e3c820c01433ed9a443200881da49b0003fbe09b00369fa54c00055eff6),(4,0x521421221121,0x32d60208f36410d14cbba7e842304ec2f20c136000d26f74f27e7a98bead3d420002027f4e),(4,0x441241141041,0xd98950c0880a778a605e7e00042bfe0c029f3c84a30c23669390161d5fb66b609bbe43c710000e13dda),(4,0x251151051541,0x6d812a47b30276c0030978a98095da7e9db200d95668ebcc819d0000b54f030363a6a00889a68577bb40e50c005725782),(4,0x102002551451,0x8c104efb4341b0b9b1088001713dd3d000dfbd9a46c0e0a43fa9b2c0e9b04ab8eff06022a3346d5e),(4,0x12502402202,0x1598d42c4360096d1f69b0006cc3f4d80526dfcb9b6e103a7f6c00a6607d26d8003e29e0340c008144faa),(4,0x512412212112,0x23001354dfc6c604469be742a6db40e04fa288c001346f9a6c05b3f9e26d800a54bf37cd9f306dd0a46c02174ec62),(4,0x422222122022,0x10c0249f6660084bde361117ac0cd9098db0000b4f63163df5da0704ed3836dd2ddb4a014a9abd60c6),(4,0x242142042522,0x114ba1b3a0c801d44b68290c11990c56460b6dca41aa1823dbd9eda0430d8000fd79a),(4,0x152052542442,0xdb6e92089b00c8759e46196744b42646d9bc00aea650034db7a6c023fc87ba),(4,0x4552452252,0x1b60d59f399010003255fb48db7afa14df906c9a40009817b236c00bc3ac009b2e73274376db64e),(4,0x504404204104,0x13729b649b1c9b2c000b674f407b3cc1bb5004ddf605602e3e686cc11568000665f4b6da2),(4,0x414214114014,0x462c8dba51eb2977600963dc8f1836d09b629197788e00103de8041288e007f4f412),(4,0x224124024514,0xd801187df3a80b238d401c9e0f005dcc0003e9d821f86e0094e1ea98061fed4d84461a3d189007e4696b202),(4,0x144044524424,0x11801ed6d03a0959e001b47dd36d802511f04d009ac0082aeb01336dd185219ec920023cd7f6a6dba),(4,0x54544444244,0x237aa4428eb0005cdd213642306f80c00093ed0136c001bf7f6106f3172833bfeb002bfd3493601a5ae503a),(4,0x554454254154,0x106363b0c118012e7fb48666e8c51b6c937250dab6c00ec43ddcc009f5d832),(4,0x405205105005,0x4ffa362878d746e9b600140fb1b6c2c92af43b91b6f48c07071ef101fe38679066db6c1e),(4,0x215115015505,0xb07061ea00a1b6c9a6c001084bedb6db17807f9b6002c6f9913f90da5b8e9a918075ab50340a9d3000493a4a),(4,0x125025515415,0x842436003d8b9e11b6f7407f9b6c0037cdf16200012d0fb340dfd5ef56dba4d800f29ed8d905bb01d8e),(4,0x45525425225,0x30001144fab402f663000142e1002f4fca7000d2bccb6007ce7f30e91c014430830c0a07c000234fe44b7f43f10c0cc5c9fca),(4,0x545445245145,0x2800ed5aa020802225ac06940177db0004a87425430049e3f843c6c86080425edea643d4740c01855800b12d8cf01fe),(4,0x455255155055,0x13208002f3fb14db0d9a5070bb6c083b69ecb913980024afc3980295f6580ff20008e1f660ecac008ddd83a),(1,0x555,0x30db7a6c03eb97fd2)]),(3703944,[(4,0x960920910900,0x617bec0085275a80043cfe399095093e606c01170f609b6db346ed36c01436ff6731282f79ba),(4,0x680280180080,0x26a11cc1332e40d2831286c1ec3cd92808f43e6c008227b5710000902ffa331de8711b16),(4,0x921911901880,0x26cd853f1d60a1fec8003cc7902a54086fa00e4790c49a57282936c2a8bc7c20610db2730104746ea182ab9ba0a),(4,0x281181081961,0x8000a3de02836d9160009f47f330991b000551c8231a06da180cf1a374c00959c4ded8e79b9f2),(4,0x912902881681,0x40fc418c0c622bff000680e847403617b6460317dec013601c9dfb7c3b9bcc1d0b27f4368b6002682f36),(4,0x182082962922,0x1b6d99502cc5de98f09d74789b6e11836df880a03733d04818e6a91aa),(4,0x906882682282,0x260006fdedc407f208886d833621222c0011c1e97988aa7d8730149a34466c1f3f80616c720a8c1818f083f06),(4,0x86966926916,0x20899cd60b300c47444c009f23defe9800207f60e500238f800204ea0fe9d8139b02078740260001e779a),(4,0x886686286186,0x18591d80001697e4a19807cdb06a1c3b084c00491f0001f8f05b600689c000481a416babd70039755e09b6aae13e78740d40a),(4,0x607207107007,0x60d56f6d90d5bf436536d9147b11a1b6c920c4ceedbe820c1ca),(4,0x217117017707,0xc253780be95d1c9849b90f6c930dae2f6f08018a2efe4905d2d23080920000545f9536f0577b0dc2),(4,0x127027717617,0x60db08113a5a2097de00c838000a6fa23306032c36db24db02089cc0255ca7b29401cc81d0ab6db36),(4,0x67727627227,0x6dc3e76db4748600ec3db54d313781e8fce804d82fdc1a83aa1536c082c37da1b60a136eb00a),(4,0x767667267167,0x2297b0036e9eab6dd336db036dc2100809f4434293c3001a876149965bfa40e0c02a5b979a),(4,0x677277177077,0xc75e86d4cb8f2e8689b001032fe51b09deb7466f9a4191b28026306c538f22c67416),(1,0x777,0x60096fc000491d196db6c0036078a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
abbrev c10g10 : List ExplicitEntry := [(3572872,[(4,0x950920910900,0x2419b0642e34f4e10c058739c26d802e921e26c001bc79b980b57700020a361d36217b1f74f4c1429f800078ba3a46c000e8579a),(4,0x580280180080,0x3601693ed8c3035ceebe8ea1438404e98d100936db63602602f206e906c0024ef373593a1b2),(4,0x921911901880,0xc81f61ad8d5124f00f657add314064604dd4ee0898055dc8118410f62820041f3c0010474431873ef6106a),(4,0x281181081951,0x361a48b9afed661be4db446d53405b689b60b6db26c8dcdb0003097ba),(4,0x912902881581,0xc0530d414c17ff800d075074c25733281a98062f800293f66991527b08edb832a0a7681d3026a600285e87660bac6d6046),(4,0x182082952922,0x600d79a31b601c434d46f1a302035d840cbc2b807cc188e64e86002697f840dbefa0988dbc003c5f830156b5016),(4,0x905882582282,0x1430185f8002b9fabdb601d4527384823760092746f83ced8001fdf9a60331e001656c118207f6c0003eb78a6d8000350f65366),(4,0x85955925915,0xd20a5a7a370a155f5a35412137dab0a0600498cf10dd380603c000829c80b9855cc001021fcb6988330b74c6),(4,0x885585285185,0x239063bccf8004707610983cda01f950d0cdb01d942f20f6604653b0b36001549f29bf6800757a6100327b8000773a02),(4,0x507207107007,0x16ff002e3cbdc11b6e936db6300b33d836db159f479041b0000907ea9823400128fe23fcdb12f5e07a1a),(4,0x217117017707,0x504045cd89940d11bd26d8a6d914474e8d425b1ced4801e287b80551ec000fd679a),(4,0x127027717517,0x130b9b0241b84597bb04b00c33b5805c8c2b09fa0d190183f650c300dbf90d36dc2),(4,0x57727527227,0xd8095cf62b0d802581b06f365c61bef46ad413dced304735cf0804ee87ee960001337b4283016b68ae),(4,0x757557257157,0x46db6de1180007cdf6e650136001dfa7a2084bc02eb6d1d607dd690c4300b56dba085ab80a239ba),(4,0x577277177077,0x699b8b07d8689a2174be000491e8330f17c86a94356db668c36dc436daa),(1,0x777,0x1b166aac0043e2e56c00818fba)]),(3675272,[(4,0x960920910900,0x50353d73786db6160c5f42736c008041ec130d9a6d087c6001ace6866d8022c07daa906dc60049afdb26),(4,0x680280180080,0x3610affa6a8ab8003dd7f04d8cc657b0736dd340216b7304536ee6cccedb00021676b8207d19a),(4,0x921911901880,0x9b64b02081e000124e80931f560bc831b6f9300b2b8514bf94358d6373e6d98c6bc842),(4,0x281181081961,0x18fa73e36deb9b000377ffe506db0001bf7f69300063efc8479f368a4266843bc000120bf08db46),(4,0x912902881681,0x31000034a3c8c1fadfdb60e614718016fed00241b64c821761ca0fe801881c0002cad2920800004c7e6200708fdca),(4,0x182082962922,0x2158e900000a2fe42c0640175ac74c5027d7b60000b3ff9a1812ef5ed58e4bc016f7edd18075cf6e885015b03d9367b46),(4,0x906882682282,0x61e13ed4460001aef8b0803d16f6298170181ea089b6cd3005cd3f74db6d12c1f60002bb782),(4,0x86966926916,0x4db43650a19234f4600001547e14192ea7800a51f41a604d93c0004db7c086db649b005c73d90a0d41a),(4,0x886686286186,0xdb646d8010a5f29b5a88ab21f26c7d96ea0c48c18ca135074d809748bfa517b2180022a4fc6),(4,0x607207107007,0x6db458636d1926db72cdb0006363c93603557bb51b6876c9eec73cdb002f9f60a01d65e180ce),(4,0x217117017707,0x8db450022ae1e6d21cec9d0d61b83a314d8363a2720088219837291df47e4dd2),(4,0x127027717617,0x1b600601bd0c0aa39b94db024755a2391921ffb08183b02da9ee536e460076dd1cb1d87e038d067d2),(4,0x67727627227,0xc296f982d6c360a6c5a93686db04db0029d7b01f4b90db1650586ac0540f000194fb36),(4,0x767667267167,0x186262fb0124b9b26c0090ff26c35a680b098f0084b6308cd178f41a6cd013a305697d82),(4,0x677277177077,0x2178c04c7790b4c180503750966c0228b6819674044c2defde060000c60be1102883bec1b60016a3de2),(1,0x777,0x36d99b4822)]),(3687560,[(4,0x400200100000,0x1b6e8db603c570003b6ec732de56c3c36c0006547c2654796001a16d03860011fcf6ecd80fd7e000ab76804004affb2),(4,0x210110010600,0x1e5346dc1b80cc72d2532adebd8002665e0cc0099bf279b6d03fba8003e29a1a200182dd28081a2),(4,0x120020610410,0xc230d399db0a3c1798246001da2f89b7a940046c2c20436c5c15ff6153283d203bce6ae),(4,0x40620420220,0xc0aafc00311d409342233a3d986a1f80044e7e10110e969b02276fd8a9800255ff5640c033574436d82),(4,0x640440240140,0x90671b8cf41518002dfef24dbc1003a878001b8f580d06bbedb626c96a800f7fa099a8b3406),(4,0x460260160060,0x8d91b0077e6000344e84844c3f45a6c5220010d0ff1f2001be7f09b966249f7340c1b618a),(4,0x201101001660,0x36d543005237b27a807a3f0007cdb0f08c465f28011836db6286d8aa1902c8fb3d80750c0e7dbba52),(4,0x111011601401,0x3419162b8e430db00250e86942e5b37b47216fae00a176580e510d9117ff67d0ab60b16c3d8a6d987080605fc84a),(4,0x21611411211,0xc2ea7f00012f7a2c0833c00e9f6fd261802aa6301bd80f0be00048c7e24008ee4ffb6220bd159b6e042ed00435be807e),(4,0x621421221121,0xb0346db0b23a003431d351fdc8606882cbd4db231403213a0a42ed8600187c7c4db74e2383c000407f22306da3000fa1a0a),(4,0x441241141041,0x101069ed8bdb609b7ed8093580072790e5e2011e6747b8860881a69419f7c00a4f5076),(4,0x261161061641,0x374f90d81b6edc5601b64b2a4e010f9e281ca8619fddd3440007ecf5543236281ea),(4,0x102002661461,0x60040fee4db107baf462600bd3fd0d96720e7218cdb6001443d81b600ac34f86210c0f1cdea1448be42cdaa3446),(4,0x12602402202,0x11e0e00b27d20436db343097802159ec081e8ff4a48bbb800fef00007e34d58b87ea08900064deec84159c832),(4,0x612412212112,0x4f5c0cf3582821b6dbc49b72019b719e8a86db68abcda36e10a06000827ec9a806f9f1c812),(4,0x422222122022,0x8d5b71758edba25364263fc00046ed28c300d92f00008bb4150a7fb800cce790111b260106f80dd892f611f2),(4,0x242142042622,0xe1cc6ae502301bed6d00a527cd8da830cda455a0a12b5c836c9b002e25e69868e6d8ab462e537d000c7b7d2),(4,0x162062642442,0x8c001457f9959ef2c02582b2f0034a65e0cdb9736cd5184ea166c04c970003fc34a42dcb4600028879086005e84fd2),(4,0x4662462262,0xd8010eefd581c2da026d43221b6a9b6cebdd0ef418426aa86d814004853dda),(4,0x604404204104,0x260408780013c3a4936f99b0221c34030c29a79f60c8de32000364ffe26bb00c2fa1da605abedfa402408e1002),(4,0x414214114014,0xd67bd0490db66c281b034193667396a01307b2632dc30215007e4600268f20e5218019cb601e),(4,0x224124024614,0x1b60010b79b50030f8c2014c0a913800e80f09b6edc35574923b21b0788c8da6fe3643d6),(4,0x144044624424,0x538f90dab61f24f334794e6c8c0e1f3df25024dce0031b6a189b6e930dc8e0000dbde821b0f36a682e),(4,0x64644444244,0x401076e5025460f2bdc812c133f000694fe09b62f179ba000c98f736db74b6a7218320ac0013068ee),(4,0x664464264164,0x260220113c4d804b2f3035b0002f3fb65a60db010c1fb5cf10800aaaba42d442),(4,0x406206106006,0xc009abda986dbcc1d2231d41e2db669b04dd37408a22e6c8c5f9d180853c852),(4,0x216116016606,0x4c0384ba311b00008ade4886d11dbed08d841efb0001367e2a60114b44360389d6096283600253faaa00058df56),(4,0x126026616416,0x70607d562c202580dd3b823f20bf6f800ec0bec6e6528bf17443300a651d06464d2f5c0008fad8846d3a000b2df640033efb66),(4,0x46626426226,0xffae00fc2d08c52ecf3009cc15f9ca0c5a808b85f90122020a7b68b6d8be6c05c52d400d5460268721b2),(4,0x646446246146,0x36d96ada1e408cc0b9253474860043231ee0c56d3004bc34f461801647a1820036de8f19b6067cff19b0028bdf2e),(4,0x466266166066,0x1b04094f98107af3462f176e8c0c0bf71800109db06d60d8010a30000aa3c8d80617a3a46da0c18010fe7e2),(1,0x666,0x9b60340fa7980595a22)]),(3228808,[(4,0x940920910900,0x26000685fc2c30019effd9b0e1adc0009aed3d60d87c0a17d189181b9dede180b0cd2d28321badbb5063a0dca4780008cba0a),(4,0x480280180080,0x606b9edeb401fc4e82a6006ee3ede88d89f9a762dc4360096b0f738300077b9e29b6a6c6d64f301a),(4,0x921911901880,0x181a878006bcfd984965c003491a80246c83b869686500003047ca46000565eadb6dea605c357408850ee),(4,0x281181081941,0x118002d77a180311c007f79c22198bd36c3d101fe4c2ccbc73a980401dde8cc1457b6021cf00a99a3b6),(4,0x912902881481,0x4d82201fd3c04064c389f400003b9f4086c9118ccb72e866c28dbee8f4d8060b9f1305d8ed002),(4,0x182082942922,0x6cd0ddf6a0cf23562fe7900008a1791b6e14db6c96c08070f6e86000a773a05f6411b79a3a11e),(4,0x904882482282,0xc042ef2ac1ec76000d5bb5cc7be9e86c141095328253600482fcd8800fa3fa80a72e6e83b4146d17e6e0014635016),(4,0x84944924914,0xe2e6acea0a6da221b66fd830e30018bf4728959a83000040fec9811cbfb0489c5014193000b3fa72),(4,0x884484284184,0x26d0415036004e3d870db6d9b2019f39b400936761ab410fa064b4fe6d0c61dec336),(4,0x407207107007,0x3027bad39618054eba233250a2bc104f743443009c5d19d0672c60014269ec285cc0011f87a34d92),(4,0x217117017707,0x306e0993200d1fd84a6db04d9ee214b60c100040a35064aa31819d81079801b36c42),(4,0x127027717417,0x890689d3a5d405366c7b5e864cf399203c182ffa9b3832d8011a13a68819cde88b6c03344fdce29c2d80034b61042),(4,0x47727427227,0x4364262960bcc511b1e7b47dd1b617bfb350165000f2e74418301a35eed3436c2f7a04d80202da2a),(4,0x747447247147,0x6e6c3c00a4e866db6c9b1fabed81314f9e804e1f05efba0982353ce132114f0021b4721e10c11299a81a),(4,0x477277177077,0x102728f206c80315da1260df37d89b60e6181dcf28f81b175805241bf241c2),(1,0x777,0x283c1df2dd42c401727b76)]),(3327112,[(4,0x400200100000,0x641b1c1e8f5b6d839300004fdfa601a1fd8a6c000887c42015c8dafa3e6c1241df70ca0db16),(4,0x210110010500,0x2edd04d89171dc8026c0983fd14d8899a7841e89a2cc1c8acbc0240e411c9b3204c802bb600203e24072),(4,0x120020510410,0x36032e006c234523018146f07187edb00a2d1e6c4301d3cd38c1008fd8b2400245f7a92021b7ba1a),(4,0x40520420220,0x236db648c00415ef55010a13dfadb44de5c001d57b9b0177a45e89826e7e8036a1ba),(4,0x540440240140,0x230dd3600c254fd736c000407fca6c00338fa24f4d94259b008badbd1319ff7800c5fba7a),(4,0x450250150050,0x12876105989b7743042def3666d2753b6b5014e01131d8a1180181e0f6736db64d021fa),(4,0x201101001550,0x360833c0011a7e0c83000063de49431b46d4ded727bded032204e6c34597b6c091b24db6000b5a7d49b2),(4,0x111011501401,0x18623fb93020d3daa69b260a0012f2fd254e6188c574365b09d3e6000222d42911bd4d800fb5bdda),(4,0x21511411211,0x6d805873dfbc8db7d42d98e5b7fb510db6ae623e3ebee0a0c0a2c8e01997401713982748ba1a),(4,0x521421221121,0x6e39da4172089783b0027d74622c00460afffa19ff8010fded552122de46836646a0d92e2bec3436f6032987d8e),(4,0x441241141041,0x19861f801f887506537a88c002987a92cdc60d26dd0ea3681c26c0572d0991aa),(4,0x251151051541,0xdb019c1c870cc002ff3f96a182417e000745f26d1c78e000557a433150db906364c1597b644876a77412),(4,0x102002551451,0x1032cfed88324f4fec1a07e8f6d8c3ff46d53648063ee4fa51860053457d1301583000aaf480480b23f8000f935006),(4,0x12502402202,0x60d8a841a5d7da0d53782c09ba80b500345983f19b17c9e74736db14d6fa9d0ecda2ae1d1f6d6a0ce),(4,0x512412212112,0x360d40f800295f3536dd3e040a08c3004c61e09b600318fe19a06ec4301bd1ba6a980008aff06),(4,0x422222122022,0x61b6c10fa7c003e4c000285f0784001d6fa01360f87d7f49640eb4ec34480b537790f4d837c2bd14c07bb86012),(4,0x242142042522,0xd8014a6c11002d9e41dcd9867da9536149bc7c9800289bdc1a24ff404d06e7de434744336f41c7a9e),(4,0x152052542442,0x8d202ab1f507cf1459c000593ec96328d80188ea169846a7db67b6006db7eed302f3d1513ab7a81a),(4,0x4552452252,0x2825c730017b3c8018ecd3db749807d4cd84500cedf58014d1fe1006da51dd2d6d8012bfe111b525019207a),(4,0x504404204104,0x1080cebc5e226e1e131fb626c0638dd4193601c26a0a6d8480057a0d10043871e46c0972b800055da02),(4,0x414214114014,0x5921806b5f300a4002fd720a9c80e9fe8c86a630678011d39045101ddb3d1b358316fb266d8002dc3e9263300837982),(4,0x224124024514,0xc06c0f624da2614d1e0011272361b6a9b6c0013e0f05b729b086c5fa82134812),(4,0x144044524424,0x1b7e4648eebd1b68d417b981ae6923a5bcd598253e60d04d67d803e1efca),(4,0x54544444244,0x1b016127a61b00b4ad5f69b64d850fde6aa6c1a51f3236da26db83302f3f803a42),(4,0x554454254154,0x2006857d0ca195ebda6336dbe2343218400e3d01c89d6800205ef976011b3f61ecc0c2f4d408a0001effd9a),(4,0x405205105005,0x1506f15a9a3b6df328000a0dff7b6da3366dd8bc86ab6cda0341a7b258cb03a326),(4,0x215115015505,0xde021e45a6918018f35f08869d036002cd390736dba18360029efa240032c87e59a410db02bf97d9a),(4,0x125025515415,0xc12166f12313e8c936c00058af45b4a0771840c986beed039b0009170000903e13740919df739b0008abd9a),(4,0x45525425225,0x7a7e6000155fea98001da3c198101fa80ac258fe68f1a07600045efd92008da4ffa6db7ab604e6fdd2),(4,0x545445245145,0x40851d38d8009997da3fcf00a8bd02401ecf404db036c1303cef6cc885f7547a812),(4,0x455255155055,0x181d098008ebd2cdb64a80ffb90000471fc88c17b7c00341e89543003373fe61597b0ca6ddb319e1da12),(1,0x555,0x183604eefe7307583573db76)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g10ok : ∀ e ∈ c10g10, c10valid e = true := c10good c10g10
abbrev c10g11 : List ExplicitEntry := [(3671688,[(4,0x300200100000,0xa0c12418000b57ed11801bc47d98a086005f4d814802aaf21281e4d841690a17d800c3fd18db0031c378a),(4,0x210110010600,0x8c22c3784066c19ddb61d12e7d8466028af6ccc363fcbfb940a18300229def136d0052adf4a5000172fba),(4,0x120020610310,0x627d4d1b64fdbd07c7e77a5f236e046a9c1fbcdd9b666c3ee26e8f620009103e0c17468e1e),(4,0x30620320220,0x1b18707aa041884184dc35094db458366e606efe843e868da22d54d1d8eb1cc000a70fc2),(4,0x630330230130,0x50c020ce80d1b019acfdce60afcb4f301181c000b1ffed1279ec15afbb080cca78ac00894b080d10db92873181dc874c6),(4,0x360260160060,0x6db6c9c5acb0057f321caa1b20af5f907480526bbfaa6c00495fc88db6000545f70990d76fd3d116d82),(4,0x201101001660,0x13c6218000917dd9001c9ef2330d7dee67406145e01fee6c46c031aa746a44040227e8b36cc02),(4,0x111011601301,0xc730780011fcf7186ec26ac607a6db7446147d2f9075b037670bf2941a17449f01093a4a),(4,0x21611311211,0xdb6367ed2b000c2aec25062bedf18666680e655b00dbdb1a619b580196f604860dad12300027bf4617560427c80a),(4,0x621321221121,0x506c1ac00cd9fb97d360001043eca001ed700027fd2d36c02630f3b32005ebc3502736013f6001386c4884dea),(4,0x331231131031,0x36db028073bbb81a22c3721b32830054b87b342fd346c0d9037cc0059df240544d67999a40000a9bf36),(4,0x261161061631,0x2239b601d09f280d9b610dddbe862360000b7fdd3600031b78ad09f699d824db35003d3e9022),(4,0x102002661361,0x180a3dbc812d8024ef6d1898fd0272e180006a1a21b648c233c4fb0fa14d808c89ec530241fb136d82),(4,0x12602302202,0x302530f3b7b61bf36cec119827770012a6a0e6ca19f3cf134d706cc00c8c6d0043021486bd9305215b024000eafdb36),(4,0x612312212112,0xc4a0f47c4e1984cfe01fe4bf236e8005b7e9c82bf843649a0b36397605330e607d3a52),(4,0x322222122022,0x141b33fc2efb06c997dcfd26c08302721923a1fa8236d926db1a97ee3a38ce5a72),(4,0x232132032622,0x1003527470200646de91800482f94980067fed08c32298d3988d826c000d1a7ba),(4,0x162062632332,0x102867cd8ca0d120179972f01039adca0a498120008e2f60e3f59000d2bb410db26cda7476),(4,0x3662362262,0x36dc1b60c1e8fc00605f31bbf808a2c000def63d1aab4a254b6012eb6a029b2b1ad8009f23c0507843157a1e),(4,0x603303203103,0x367c6df000813698a3035a61037eca01667800983f8d802aef6cd31e178e60e989383c86cf201536f6f16822d55f436),(4,0x313213113013,0xcc07301d34631c92f6dd249c6e804fc4600037df4460db6001aefd0c1b7a8800266fdaa4fc06dfa12),(4,0x223123023613,0x1b1d7ffcc1b650db628810000612f336000647e2e20dcc191b01bd3608029a0004c1e01421a3a6),(4,0x133033623323,0x329c8e008803c83286db4641bc0421fb74c25ae7000709e8a98d3cb480420040227f04d900799f1d1042842),(4,0x63633333233,0x9a983a02246818db6dd36066ae61c904b4803e6f6c6d80044fed9a),(4,0x663363263163,0x7cda859b6005ab8fa26d89b003b0d0d36031f3fb83620b0b9034db1b4bbe818c103fa02),(4,0x306206106006,0x3503839f218240316ea009b028186000389d8276e21ae168ed301334e6e8815a344d8026873026c0a6fa72),(4,0x216116016606,0x203276a000b3300a2346421b684f7f3789b000384becd36d510d8b370e),(4,0x126026616316,0x503a438c53b480d50c01469af2440455e0136817ca306d1360027d1eea1b6e524df80986eb140005a7f0e),(4,0x36626326226,0x906063fb3d870b972002f2b00028dd8f450746db39c25e000231e4214d814d5761137888da210b0f4c6),(4,0x636336236136,0x186c7d44747b0b938009a40f97223b600893dd2db72a83273e603886c28103a6),(4,0x366266166066,0xe4c33dc00067fd1444e526ccdb648003087f49063659cfa11931125d68290dd00e6ce),(1,0x666,0x320431ff80008ff9586069da096)]),(3581576,[(4,0x300200100000,0x1b00563fb06ec110f3549fbe1028c180c2965f4cdb6cc619f46033e12c20446180b41a3f3505f274386),(4,0x210110010500,0x8017375dced8c6756000cd8d8066c029616906c14582fb453002e33ecc506001c57fe2a1817d49ffcb600aa02fc2),(4,0x120020510310,0x1b6f96e95b1888d805aa5bac04040db7ec98ac32afc003d1f40a9b00e0fd7890240ba346),(4,0x30520320220,0x200026af15b611837f4347f7c000b0af345bfcd530469ef56c063f6c1a46c28d33db9302b6dca002),(4,0x530330230130,0x8d8000a23c4dbb673ed1b9b601f07da0e4db02878e9eb72705db609086c8c013ff432),(4,0x350250150050,0x2801589d8c186a1e99013433f879680a602a1839084801e1d3484c61fb7b74b1f24b00326bf46a),(4,0x201101001550,0x118125f47240028fbf379822af007013f736dbe72800338f12c1b61cc88c000ae5c0f9012f697b606d95bd77f43a),(4,0x111011501301,0x1b0266c9f66b6db66cc5667db436d77e21f9064c162bdb736d6798da3066c05f654f92806c964306),(4,0x21511311211,0x400947e864801160ff10c91a000258fb4803f4e82cc403f84024d9a603cdb5096504802),(4,0x521321221121,0x141b6ec9b86220c482274c4c137f5c80a3003b3f9b0c0b250c0037ff53d330c4c183696e),(4,0x331231131031,0x1b6c0257abc5994467a3a4c18f643640a31ec5106096db608802927800058feeb0234abdb26),(4,0x251151051531,0x306dbd7b6d8458bffc6f11b606cd00a21b60bf5aee82c608e649000f7fbc94105d889a42),(4,0x102002551351,0x4c4c6d63ec0696b8072b75026404cbcdbec630d1b217d346dfb6c001dcfba183c586b066),(4,0x12502302202,0xc001c55e09a0509c3280123145439a610008cbed19b64a140f663c012cf7d0c8e1344616fb8f3536000887db2),(4,0x512312212112,0x436fd40585fc00290effbf36042c6001b574718134ff906cc6035386001910e8259fcc00afe78b23d36dda),(4,0x322222122022,0x42e0e70002463c5a03f600090584069143c03dfb000217f7a46dea3f0e003e1bf5d94b4dc00a8c7d2fa238284e049ad1ca),(4,0x232132032522,0x40db7360d98f28151c432000a893e4a08ecdb6d9b6001931f08b030c5416b415b6db2),(4,0x152052532332,0x130002193c8db011d547b06a0b20600453b080c738640066a60004d3e90a641eaf682d6db6090604700402350f1021c2),(4,0x3552352252,0x7431e24d7d086d14ece000f4ad011421c004541fe6db0ae601e107aa1b609b5a2880054fd052c0380ce826130780081a7fa),(4,0x503303203103,0x8c0165d4f8ad80035a79a18000a13f418360a03347800a3b684440602c14e8ea6c000917fe9011dbf9032),(4,0x313213113013,0xdb721103233761d4c01a18ec2a6266b4fdfe90426c0169fb64d8468bb602a6c3167f000264f4d208560058dca046),(4,0x223123023513,0x1b006b7b435b01db7b74c027f3dc986b59801184d20466dc93b665f4a68290d30be5c84a),(4,0x133033523323,0x80064184002044573274db730c80dfbc1cc08880062fc82043a00c1614d0936d8003744f576d15d17e7b046),(4,0x53533333233,0x20acbc016a39c3abbc023c2bc9cca0d81362cdb000e89fb18df80683a0000d01eae604dd7a31b600376fea),(4,0x553353253153,0x1a80480483d6968c1a068df30200236175eee8a66c000fe9f7585b3e009add802),(4,0x305205105005,0x2001207b61e368b5cdc52465c8391b60920db72098fd8336d11c6b00b4f61ea),(4,0x215115015505,0xd81f99f202605848e0007c3a5a4c0003d43c5b80db15439988193ee503605b0f1cc36fcd80cf1edb2),(4,0x125025515315,0x4015d95f1364f303682886d8f8411fb1860ba3c00bcdf17217d179b08dca815b6cc19adb6ee),(4,0x35525325225,0x60326d04c0284e8299238001273e0980207f6dd91b9681e0e390669820336c06c736a08e),(4,0x535335235135,0x1804b7f411b49ba980030274d66d01454f1d0598d4906009d980012c73a681d38bcc3dc20f721b686db76),(4,0x355255155055,0xb67c86d901000294da054c5897800b93f770d739b14758d00009c5f93081817ce8ce6d86247c5f5014db36),(1,0x555,0x2836d89b058df80071ff5026)]),(3683976,[(4,0x300200100000,0xd803a01fb181c00ba112836000a13f48d858530d25234356f0022aad10dbe5b6c030d6bf611b64e),(4,0x210110010600,0x180308d14c0a39800815d16a4e14241d84208e8a4d42165fbdd854245e8c340db00266ffe2),(4,0x120020610310,0x141a98668c1b6e680400053fbe8cdb6db4483008a17d0226db40f9de4362e),(4,0x30620320220,0x2c0000eefef82d964000d9c4f84c04b1cf96c01c27800099b444c15deb4a50ca8d1761d340003397aadb06),(4,0x630330230130,0x9803b4b639020800046df54c15dec00717e803078f6c4330d80047bfb1b2bd34c00091da0278dd28c007169d8131032d1aa),(4,0x360260160060,0x5001115f74db00d229f749e2204d1b849b736de336c250ddd3d08000185fba),(4,0x201101001660,0x3085bd0142881d08db609b749000b7f4f4d8d008dbe4414dbf0057078408e2fdf6dbbe),(4,0x111011601301,0x6d8135e334134f91600017549e0579e6c9b4015cde76006c056eea069400649c8108001e7cfa2),(4,0x21611311211,0x1a194879a78503d49f16430004bf7b88c2e00db34831241800c09f976046ae1f0441047705a3b6),(4,0x621321221121,0x144094929e8b5b6c2efe13684e61c24006c407a25006424b3d9b027dfb6ee6db626c01aad8000f29a3a),(4,0x331231131031,0x90001c770000833d182f3e8c942f67c019e41fa9b40897ce9886d80217de6a36ecd80c7d3b0a2306a1e001a0ec7a),(4,0x261161061631,0x46c59800a35ec3d58118078004aaf210000915f244a6e4000316f91b7c900279ba20a00412f7d8a),(4,0x102002661361,0xd437a6db04c866b2558001625a0880449941098098ffdb73b067f18da3a48c455287361146a),(4,0x12602302202,0x221980751d00cd3e040d832c0d8c4367a21b64b03bc8028262c60005c9d12e80124f47a),(4,0x612312212112,0x29e9a36220019913e118044fb800848ca0c36d8a4600cf784046032e7be46000851fb6d87f5b00146ec02),(4,0x322222122022,0xc3844309ca97494844201cb5a6248366a836c99007fbc009897c115c13a4a),(4,0x232132032622,0x1a01df594066d800aafe530d17b68256dfa470b052fb12f09fb460008d2f13232),(4,0x162062632332,0x36d8036baff530017b7f066022965031b01c92d2117a2c86db2336daf03c8007c47c1d8864f00144740a),(4,0x3662362262,0x36028868e5b6048dce9c89438089ba34306a9e00549d8c4081eba00ec657b44407a832686de2),(4,0x603303203103,0x26da0c360671477606c8d80114b4519cfc009b0fca17eba1b466410d7b9ea00cdb686c900a),(4,0x313213113013,0x283396bfc0001aefd26b0366d0cb83cfa81369054d43981c9fe0002a8e00a63eda3e9b000950fb26db36),(4,0x223123023613,0x1807ace64140dc3236db7a61e4be8148d8023cbbe021bb4db60b6c006c02fb2),(4,0x133033623323,0x1436d9adb6502f27ed5a85f21800060de69a41c1b8479f7605e6580cd82763dd822),(4,0x63633333233,0xa000fbdc0001fdd181033c744c000fef500420002573e5a8076bcf6ecc185ea124db344cf8418456d1fa),(4,0x663363263163,0x606c2c00515a38300581edab3600867de06dea28329fe0e0007b77536db7888009aeca0010cc062f422),(4,0x306206106006,0x46c00020cf410001f43f073612c9bd00219b36d8936d93110ba3b2e89600668ba7a),(4,0x216116016606,0x6cdea02900268b4609859b7c002afbfc4c2d42b9064cdb6316323bb961100790b4d800297f836dda),(4,0x126026616316,0xc0e9fde1b628222c86f0f03fd5bb009b621d39748260001e37ba4600876bc5100032dcf06),(4,0x36626326226,0xa9f807cdf202940005bdfd4d822b634a2874cc828db62a80547fbb4db0e3a40ec2a),(4,0x636336236136,0xd800defdb84c016b8e8645e37323847cb1e8c498000ed5f40887c808c15b402280f00c7a2a),(4,0x366266166066,0xdb65278df2074db04e0001a45f893001dd03eda86de2cf4af80101fd189b6c48c231fbdfa),(1,0x666,0x11b644dd2)]),(3196552,[(4,0x300200100000,0x6c0431f800084f4211801c10f04434032f6e7412016afa01204531ec53034b4b434db0eb9e6f281098507a7d87a),(4,0x210110010400,0x3b06636d17e81320250c18a6c7202db64c431ddcce6ab6c0053af44404c0b50c200a0bda812),(4,0x120020410310,0x36c00044fe05806fd5bd8be441eb43e86860675c301526c1081b66cd80ddac1e0601758ca0c6),(4,0x30420320220,0xdb6e4d80823edf2236e4009898002e8e894c212f21862abebd8828300063abc5236d4db76),(4,0x430330230130,0x243fa1b23141ff6c163341ce124ce7b33d25186c8da02b6d18246cce942f60e3a2d8007ee9ff2),(4,0x340240140040,0xa195a617f40d6dca984bac600052990dcbe1d53e00544bf9208385f6cd90db144662c7d6506a),(4,0x201101001440,0x1851c7b4720069bc5e2cdb6ca434be58000eab424db842804219176f42886),(4,0x111011401301,0x21076786a18a180d49d3d2364a001547800202ef74a1ea1b1f74d4db29e85c00094d940cfb0cf7cdb2),(4,0x21411311211,0x84876504180a964d826a03f3ba39b001a4bf9a62b8f3a59b569b003573dc1807dc3440b6),(4,0x421321221121,0x1b0a718bb02e222236076eeea0050948fd720a98341ce66b06dd3000b5b9004406dae008bd841e081ca),(4,0x331231131031,0x132373201dae98400a6d82c0572c002146100a61a21a832db0006c6f15b6004fbd28d9f182600074ad806),(4,0x241141041431,0x197573a35448ec80001f67d5301dfe78006857ecb6000d8bfe50e6f99ad8179b80062ba6a841b1f419b600b97d82),(4,0x102002441341,0x3606db669001d797b13001e06f94db786c0127380011d3447e9b6040120cf6dde),(4,0x12402302202,0x46db71c7bf47b1193634e0003aae47601d1c3b1d436d48c00944fb30c00107de404c5da700222c20b6),(4,0x412312212112,0x6c006995f5646d536db1436dbb8779c00527c82094302b1f2f472407d408cb1428d1aa),(4,0x322222122022,0x3005caf0008a5c4606d1f0009fe5f8e874d68d9290007d034e5301f46e00044e70ba60025c78a6263dbdb1b6c5e),(4,0x232132032422,0x6dba2bbd182614a18013ebce6168fd8c72410158c76a02a03357dba9b72c8c18bf6fa3a),(4,0x142042432332,0x6dbb2300a85d06980ae8fb020007bff473952e00212d8662011f616968c2b3801073c2c816403800840f4c6),(4,0x3442342242,0x79b9bba818880e8001337e22d46431686434d31630fbedb74c27ddf080cc8de2),(4,0x403303203103,0x1c74a470009c5ca006160998372840267ef47b64b65800d8b21b47360e499e4256d829b936018aa47aa),(4,0x313213113013,0x6c079bf00020de46c82e8b5e69a8ec679f9b3049b3eca2f4108caf295cd05080072971a722e00dfb50a6),(4,0x223123023413,0x6c584bbf2016db44e3612cba18d80ac1d3c12300511a608600a27fba66c08ec60006c59200136de2),(4,0x133033423323,0x11b314d8f3a1185916c336610539904013f3edca6db6850d2f1b33d3589c340096060001846962828185f96fa3a),(4,0x43433333233,0x2c1a1f8005b0045da00195bf6c9b6069583fd189b67c0063b57c3c60c1048df62bc459fb47c9b6007bdaf9a299fb78e),(4,0x443343243143,0xdb5b9c26c3f3606a67a2240a99dd04d801069ee9b606dc39b62617146001faf43a),(4,0x304204104004,0xa1b64681b54ca413a182614024db6453b7e6290026ef7a14301c50cd896),(4,0x214114014404,0x43576dbb66d813bd721ca7283b9e766d826c016627e9b0018f78a),(4,0x124024414314,0x136c5cdfb10c055073d91b0116bfde8c400f3bc001053dca0dab1924f436a149346dde),(4,0x34424324224,0x18589e7ec950004d1d409141881fbe8c40203f6d536c8023927b410230006a2fed1000e35fbe36c0181da86a),(4,0x434334234134,0x364116f98112187693741a6c48036cf2dd40140413fcc1e901cafd830118761f326006779ec405eb6bfba),(4,0x344244144044,0xc6e81a34582a4fb14cb88f981908001faf70b0e95eda9b662d36579dd800102660ae26af006887452),(1,0x444,0x9b40001727badb0f44aba32)]),(3294856,[(4,0x300200100000,0x6c79285fb276d8119bec9d30c29ff8d6145158001d73bdcdb000511e210c936a07ce55bd0cd945549a02),(4,0x210110010400,0x18042e38402d818186d81d028a4f3000ac8f7ad80251f76983ac73364600069df8b6c0a21ae8e1aa0d86d9a),(4,0x120020410310,0x6ad572f62db31d9ec3e660d537a81218336c310780182af5480612bdb1b60272c2f92),(4,0x30420320220,0x4c00228fdcc393aec0336c00b153cd60393e81483d156001447450200b7a9d4e981977680d50dba),(4,0x430330230130,0x1184be97e86236dd36c000cb9f2300646e00142746b9b6d4eef80c0f21aa460063f5fa46047ee87466),(4,0x340240140040,0xd8017a5f1486dea50d860fec072ec00510ca0276c03b10c000284e07228b40001e9be991b7028de666db56),(4,0x201101001440,0x28053df00022f7d3c2b9f800abef2500c5f90625df0017907cd986d1a1a4312638ea6b74726da5f964327e),(4,0x111011401301,0x11b7263b4b9b57d204f996a0c480aa980110761fb3059f0d2440004817d99b600e8dd00306001597c2),(4,0x21411311211,0x78b81d2e84b60058c7e8c2118b53427a14808d5361c22608e2a6942e4d00474ddfe391be30379780036f79a),(4,0x421321221121,0x400d0de000511cd8d874a71ec13605edfd88999601537800151fc6f360e7cf8ddb0c58fe89d1c8901800487fc043002b79f9a),(4,0x331231131031,0x2189a306000aa4d308c032dcd2d36ec2bc00b897b123f42a8e0007fef64b0d5391b0105aed0d23030092ba42),(4,0x241141041431,0xc49e640001f6bc5d80ef0f37660a1abb05541b608c3000527e4a1b1a8eff083d300d73db1112671ded866),(4,0x102002441341,0xd8009085f4ec25c65036cf36d8003b0f999f67f800a2c5fe43a2e606c025e85fea7145a7f64391180012f79a),(4,0x12402302202,0x36777bf413600089b7c99305b083e1c74d66c09692d20db6f1fcc3f33c002c374e58bebb001b47a1ca),(4,0x412312212112,0x6d57b7cd364c800ce5b5f4945dc87eb6c01b1650226d90545c0251e8d503581800c32f134030e0053fe826),(4,0x322222122022,0x432d2173b0ad803046000270d8f4a0c0357d80009538d601197d83906e434492bec000fa1e691b08f15ed02b2192d4d1e2),(4,0x232132032422,0x6009a9ecd602abd41964f7768e446c111ba5b6d9a6ca006120fdb76),(4,0x142042432332,0x2ca73604d8001f67f8b0511cf0c0a1dc002fee8a92afc00815ed8d09be06000a4f4709b0015503c95077c822),(4,0x3442342242,0x506c21c0fd81806c5f7acdb62400947500461bc3da99c2ba2d3680db89cd2db007ffe0802e),(4,0x403303203103,0x100758f7c9b266d81553e00052bd012007d8fa2320004fbbea21f8e1207637412506c286519a71b6d9a),(4,0x313213113013,0x1b02edb713300021a793a8007d3e404c098ce8c4c03107b350011015fa936d4db170a9b96002),(4,0x223123023413,0x300188f91400495ca096ac1b3dddbad18db64cd80444d7e10bf03e1e6498170cc001997208439fa06a0ae),(4,0x133033423323,0x6cf902e8754189c90f00020f7bdf36db010b16436d19b600079fecb788ac9347a8ff68f4c4e2fdaa),(4,0x43433333233,0xdb0000b97ec21803363ba5a600452e8b50339fd11322b0e4116130ac00463d0e886d82516ce846daa),(4,0x443343243143,0x1cde436c6db373600923d16c206c598221f0082b27cd200739b00021fd1aadb6c4576e8f6),(4,0x304204104004,0x86d9262a417000e33e9c88d0687af90c08cc18a986d1b12cc7685cd96db475801377d1aa6d81cccc0cfda42),(4,0x214114014404,0xdb020277780065ba132019add014db4680e9f00341ca0948364cdb96c052fc82a),(4,0x124024414314,0xdb6c194085707bd1190149f39b00313bf5e6db56c3c947ddb3605070fa054822),(4,0x34424324224,0x4db3ccf168e4d124bfe9d2110c05be7b15b03903d8e6200ab0fec0ddb0ad184dc2f9b64ed805c3fd9a),(4,0x434334234134,0x341d9ef800456747286b98da84a4c068927b0a40287743421b1176380929e86cd180a3ffa3136d82),(4,0x344244144044,0x10c001d69fc6db6cc4686015573060ec25bef46a621a7c0069da5adb3500dbbf9e0b00ec34c6),(1,0x444,0x6302a25b76046db2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g11ok : ∀ e ∈ c10g11, c10valid e = true := c10good c10g11
set_option maxRecDepth 50000 in
def c10rows : List ExplicitEntry := (((c10g0 ++ (c10g1 ++ c10g2)) ++ (c10g3 ++ (c10g4 ++ c10g5))) ++ ((c10g6 ++ (c10g7 ++ c10g8)) ++ (c10g9 ++ (c10g10 ++ c10g11))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 19)
    (selected : c10mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0)
    (hrange : 4042200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6110010) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=9) (cut:=7) (depth:=3)
    (prefMode:=c10pref) (by decide) c10rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c10g0ok (goodAppend c10g1ok c10g2ok)) (goodAppend c10g3ok (goodAppend c10g4ok c10g5ok))) (goodAppend (goodAppend c10g6ok (goodAppend c10g7ok c10g8ok)) (goodAppend c10g9ok (goodAppend c10g10ok c10g11ok)))) hp hl selected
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
      have hb₁ : 4042200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 6110010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4042200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 6110010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4042200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 6110010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4042200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 6110010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4042200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 6110010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4042200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 6110010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4042200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6110010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4042200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6110010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4042200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6110010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 4042200 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6110010 := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using hcount) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H3_R1_H1_R1.H3 := CryptPrime.PacketNew.excluded
