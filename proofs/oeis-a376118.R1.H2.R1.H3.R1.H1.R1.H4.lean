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
def c1pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (6110010 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6110010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1)))) : p ∈ ([] : List Nat) := by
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
def c2pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (6110010 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6110010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2)))) : p ∈ ([] : List Nat) := by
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
def c3pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (6110010 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6110010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3)))) : p ∈ ([] : List Nat) := by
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
def c4pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (6110010 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6110010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4)))) : p ∈ ([] : List Nat) := by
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
def c5pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (6110010 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6110010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5)))) : p ∈ ([] : List Nat) := by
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
def c6pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (6110010 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6110010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6)))) : p ∈ ([] : List Nat) := by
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
def c7pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (6110010 ≤ (Nat.ofDigits 10 t)))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(3850240,[]),(3769856,[]),(3782144,[]),(3851776,[(1,0x0,0x1b7448e714e101a)]),(3743872,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(3842176,[]),(3736704,[]),(3835008,[]),(3818624,[]),(3745408,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(3843712,[(1,0x0,0x1ba16a3d92)]),(3786368,[(1,0x0,0x27af318395f7a)]),(3833864,[]),(3706888,[]),(3719176,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(3817480,[]),(3835400,[(1,0x0,0x11182a1792)]),(3708424,[]),(3847688,[(1,0x0,0x32729819a)]),(3720712,[(1,0x0,0x1b60d0dc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(3819016,[(1,0x0,0x3009ea)]),(3838536,[]),(3850824,[(1,0x0,0x1bd20a)]),(3774024,[]),(3716680,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(3786312,[(1,0x0,0x31408906ae)]),(3739784,[]),(3838088,[(1,0x0,0x6dcdb06)]),(3711112,[]),(3752072,[(1,0x0,0x120836072)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(3850376,[]),(3736200,[]),(3834504,[(1,0x0,0x237406e9f06)]),(3707528,[]),(3719816,[(1,0x0,0x9b72283a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(3818120,[(1,0x0,0xbf5d08edb2)]),(3744904,[]),(3843208,[(1,0x0,0x11c9852fa2a)]),(3769992,[(1,0x0,0x864212)]),(3741320,[(1,0x0,0x1108acf1a72)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(3839624,[]),(3712648,[(1,0x0,0xdb646dba)]),(3782280,[(1,0x0,0x8d88eb7a3a)]),(3753608,[]),(3851912,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
set_option maxRecDepth 50000 in
def c7rows : List ExplicitEntry := (((c7g0 ++ c7g1) ++ (c7g2 ++ c7g3)) ++ ((c7g4 ++ c7g5) ++ (c7g6 ++ (c7g7 ++ c7g8))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 13)
    (selected : c7mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0)
    (hrange : 6110010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=6) (cut:=7) (depth:=0)
    (prefMode:=c7pref) (by decide) c7rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c7g0ok c7g1ok) (goodAppend c7g2ok c7g3ok)) (goodAppend (goodAppend c7g4ok c7g5ok) (goodAppend c7g6ok (goodAppend c7g7ok c7g8ok)))) hp hl selected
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
def c8pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (6110010 ≤ (Nat.ofDigits 10 t)))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(3850240,[(1,0x7,0x2129cf001666a086c08ada1a)]),(3769856,[]),(3782144,[]),(3851776,[(4,0x5430,0x40bbb1a31b6a982011d8fed0329b130fb7a118e0cc66ebb00010b7ba),(1,0x6,0xd8092ffa6db56)]),(3743872,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(3842176,[(1,0x7,0x81ac0ec200cdafa6)]),(3736704,[]),(3835008,[(1,0x7,0x63aa2ff93600ce3f96)]),(3818624,[(1,0x7,0x3040c4a1da)]),(3745408,[(1,0x7,0x1b35b27c8201067b26)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(3843712,[(4,0x5320,0x306d1b92c1aa3fbc06dbc4db6c5504c843fd9e424e346ce),(1,0x6,0xcc1391b2)]),(3786368,[(4,0x4320,0x19360731304c94f4641163cc530e6e178206f8db038f17a20acb507356ec72a),(1,0x6,0xc3f30ed581ee39862)]),(3833864,[(1,0x7,0x807ebfb136d836497da)]),(3706888,[]),(3719176,[(1,0x7,0xa0a1ccc12)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(3817480,[(1,0x7,0x90622ed18a)]),(3835400,[(4,0x5310,0x36c00e13fd4378ac1b661156ef40b06bbc8650a1fb94db76dbf6),(1,0x6,0x36e9906f1a)]),(3708424,[(1,0x7,0x187b6bda341fa)]),(3847688,[(4,0x5310,0x6005abbe2b6c1cdb15b70cc3436d92add80dace076dea),(1,0x6,0xdb7e19273b6)]),(3720712,[(4,0x4310,0x6d61e46984fcf61b74464203175faa14eb21b3583d97de2),(1,0x6,0x643a990dca19a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(3819016,[(4,0x4310,0xdb32366cc2b58212e84893817057e96db94d085e78084b98a),(1,0x6,0x106b1f8c8d801097fa)]),(3838536,[(1,0x7,0x25006db2)]),(3850824,[(4,0x5410,0x690536db629b6eda28b44c4968441d04572e826),(1,0x6,0x10d0db2)]),(3774024,[(1,0x7,0x140d936cc52)]),(3716680,[(1,0x7,0x182d5c205501f99a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(3786312,[(4,0x4310,0xd3fcc4d93283581986f1a02362d1b35b04a9afc501fe44a5306),(1,0x6,0x6db07481a)]),(3739784,[(1,0x7,0x50cc2716e0aedf2)]),(3838088,[(4,0x5210,0x4aad38d606841ee846605740d81b6fd10222465011b66e),(1,0x6,0x280607f4e103a)]),(3711112,[(1,0x7,0xc98374732ae779002)]),(3752072,[(4,0x4210,0x21fd2ccc1a273b300538794019f8f30201662891d044133d812),(1,0x6,0x10091e2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(3850376,[]),(3736200,[(1,0x7,0x42c0f082899a)]),(3834504,[(4,0x5210,0x1b6da9a834da84306a1f20ed9df56a104649b140e6db2),(1,0x6,0x2d97bc4a0ff44a)]),(3707528,[(1,0x7,0x23e3058fa5a)]),(3719816,[(4,0x4210,0x196e8c1101110db54db6870e6e5cc33407f8d0321557a18a),(1,0x6,0xda2e3bceedb96)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(3818120,[(4,0x4210,0x1820d119088b3404086c937e52de106a6d9a8222),(1,0x6,0x185026dca)]),(3744904,[(1,0x7,0x723643f320a)]),(3843208,[(4,0x5210,0x47ca860a41b007dbe4b6d9982fd35808c8a91b14da2),(1,0x6,0x9f06a046dc2)]),(3769992,[(4,0x3210,0x26c9228030c25cfcdbb4d830635fa60257fdf980ff17ee9098a),(1,0x6,0x212eb69c46da2)]),(3741320,[(4,0x3210,0x3605093e08e9905274820436ed0a73d4181be41036057cf611906d92),(1,0x6,0xdbc1c27b70e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(3839624,[]),(3712648,[(4,0x3210,0xb3ff3214735084a1cac2501d0d6b0008027dbe5a86c1cf9fec3add2),(1,0x6,0x64c7400ba3d92)]),(3782280,[(4,0x3210,0x9bc520fd4c8db6ca609357c8db6f5407f932503ac7218a),(1,0x6,0x100141c7c305abdce)]),(3753608,[]),(3851912,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
set_option maxRecDepth 50000 in
def c8rows : List ExplicitEntry := (((c8g0 ++ c8g1) ++ (c8g2 ++ c8g3)) ++ ((c8g4 ++ c8g5) ++ (c8g6 ++ (c8g7 ++ c8g8))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 15)
    (selected : c8mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0)
    (hrange : 6110010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=7) (cut:=7) (depth:=1)
    (prefMode:=c8pref) (by decide) c8rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c8g0ok c8g1ok) (goodAppend c8g2ok c8g3ok)) (goodAppend (goodAppend c8g4ok c8g5ok) (goodAppend c8g6ok (goodAppend c8g7ok c8g8ok)))) hp hl selected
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
def c9pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (6110010 ≤ (Nat.ofDigits 10 t)))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(3850240,[(4,0x86858480,0x6d803b59ea6dc2210d115a3001fd3601cc3819ec24a0008ccf8a4d9ad036daa),(4,0x67574707,0x802ed3f93a002ec7d826c051efb03641da6dbc3715778da226d82014686f8a),(1,0x77,0x419db16747bd4156830771377ba)]),(3769856,[(1,0x87,0x36da350d82)]),(3782144,[(1,0x87,0x1b6d826180defb3a4a)]),(3851776,[(4,0x50403000,0x60537f60b6d93c40789f5062c9bc38000851f4c9a2e606db066de31f99bdba),(4,0x43330360,0x1803ac60018ae866db001b23f8336dd2d31661bb7db06d80c52bd9363b744d405db080ab800185e80e),(4,0x34046353,0xc13a86c224029ee0021fd80536d5e5072cc138fdf98a07c9b01424ea046026c76002f11c822),(4,0x5645444,0x1a833600938f5646c930db44de3e5cb472e4e6ed310c439a9b00a2c07ba),(4,0x65554535,0x40010d3c0401b3650324061de9e4904c5270012d184149b6dc1b25a602417b7a12cdc0002e4f46),(4,0x56463606,0x49ac074590d4b00011abe488dd430acca4d8e423be8dc1ca438dcdd2341d1b40576b9a22),(1,0x66,0x11085f3194186d0cb51398a)]),(3743872,[(1,0x87,0xc5342e000d738021b96)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(3842176,[(4,0x86858280,0x241b2662fba24d96e2f97ad1992e86f523b4e0c4ad3fa05362c1036d934180810fda2),(4,0x67572707,0x2c1ab929e630540c008bb8530db7a731b585fa19b6029903ccd838adaf8aa2319f70008c762136006990f36),(1,0x77,0x1b0114c7c9b00033df92)]),(3736704,[(1,0x87,0x220fd66c149a1e502a)]),(3835008,[(4,0x86858280,0x86d8801616fc231bf011c5a21b62983fda0003deffcd01f580059598126c0d8823e26db86),(4,0x67572707,0xa0cad9800b039fac36f923001421ee8d84457ad31398037ee036030fd4056c3c45c862816cec2a),(1,0x77,0x26581fe6f1c81e2)]),(3818624,[(4,0x86848280,0x6db6df0400027ff45b76d060027ef6e886046c95f0500ff00026cfc1101a6d6608b600a6ff8a),(4,0x67472707,0x1b600030ff26d8034ef669b4e48300474f473607ae49f05b332005773e7066d2f02d1d36010c7ffa),(1,0x77,0xa109123f0004a7e3492be4366e)]),(3745408,[(4,0x86838280,0x303d2a723837273249b136d128300da19dc2c270f6d988c79eb9f51b6db36),(4,0x67372707,0x31ef6d9180ed9f0001b7f92a1b63626f07da134c0032efb220ce64d80a4adbc4c0491eb6),(1,0x77,0xd9a6006d147b36)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(3843712,[(4,0x50302000,0x26d81801ecfd14c271368d1f405b6b002dfd857483668a00df2bc4c8d8000a37c4c0709800bab99a),(4,0x32220260,0xd81e90e7edec24a2ed4c023207abb6db27412ca97a3a601188fc5986c0db6015d83f36),(4,0x23036252,0x39974acae746db34dc981b23ca903f9007d9d7ed43f3de004eefd5141f9002537fa),(4,0x5635333,0x9b731822980118dfc0d20d916ff730003557d872ce62a00263efc88daa),(4,0x65553525,0x4c0119be0b6d8224a2e6c6c2142c002ddba191d027eace6120c8f36d019b7a6d9f3f804348703e),(4,0x56362606,0x1d57000943bc0d36d10c0000f95ea081b78997527a333611b31d68b0d600f25d0d108033b798a),(1,0x66,0x3a05f9ffb10d6064c0e0010ff336)]),(3786368,[(4,0x40302000,0xc04bdf80124790db6c038f89ec915edbcab6dbe49bf20042a3fd3cdaf6b064243a9670a),(4,0x32220260,0x130373060926dba60078f79a6e0f126b9c10040d673c5232e642ae56db0011b97c2),(4,0x23036242,0x1368c18bef42a980494e4313600267f058dd69ce121b008b96fd261a2dd16406f4da22),(4,0x4634333,0x2602f29d0c9a302365e7b26013df81360010bfc5a6c26045eda1b005ed77aa477e3140c50c7ff416),(4,0x64443424,0xa1b00203f330817f5a654d279031297d1b2861838d5c0005ccf171400926fdd11bd6),(4,0x46362606,0x869edaa86fd040c440010ea79318376253e804d351f36404746c6b6db2d7d6f1a),(1,0x66,0x1b02585d7e980acdf0005baf82)]),(3833864,[(4,0x86858180,0x36c9e9d539d30df26075c769893776220029f3f010dbb4c77d76026057e75e0e),(4,0x67571707,0x43356a5f84c0518c00251cc0504fdeddb769220d1b87c980a2f2406c1380135779b1911979812),(1,0x77,0x9af380338ced307343601e)]),(3706888,[(1,0x87,0x1b18da9f3b46834c008d2e26)]),(3719176,[(4,0x86848180,0xc9dd4b7ad36db88e130cba3c208ec2a4001927b636d9a),(4,0x67471707,0x1406c2b80150bd246990d8b1800cb5de445c0021c7f6cdb5230162cf789ab76d9a),(1,0x77,0x1b3569f03a79f402)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(3817480,[(4,0x86848180,0x601fffa01b148c2d267a4d86c6df7b90836f21992270f0be0020cf91b60e),(4,0x67471707,0x601345e44c9920e14dd2400a807b4202968d5e9b7841ec5ec22),(1,0x77,0x86e0c473e70a)]),(3835400,[(4,0x50301000,0xdb6fc404325c891b96db6a9b61bbaee602bd2ba5391410f3d040269fd8e),(4,0x31110160,0x301ad7ec16d32f7c0980c0a709b01b7affe9b6d0306000425e49b0746ed03e38cd5ef4a),(4,0x13036151,0x36000c0bee6db649b949a25836891be736013865f2306dd2),(4,0x5635333,0x10d4067a3a33051250e62c591d60609026413a9fe536fd270e813992),(4,0x65553515,0x400101fe26cb702aea70bf7e80c989fe126db2498083321da308d1a0592d8f42),(4,0x56361606,0x460179f198222f7c9b6f8ddb05d1e004be5fa600cc61f89b032b89f36db46),(1,0x66,0x6cd36dca)]),(3708424,[(4,0x86838180,0x3604c4f7ecc001b37b1713aae066ceb71b8d40d40f00052fc46dbd4da30a7e23d0901337db96),(4,0x67371707,0x3048b9800270d10a1b276c144017f36db24833037356823b0db29b7e4042cf6d9a),(1,0x77,0x21c318be8da2)]),(3847688,[(4,0x50301000,0x40529e0022a3e44cd2e6c0ed9c005087724d93e46ed26dcdb06421722),(4,0x31110160,0x9b94c8980b2b60d17c1e00951bfb6d8003fbf8e61094e0010a39dc0fa7d2e6db7c27eec6),(4,0x13036151,0x136a6763dc00ffa70b4db05f54fc4687f283464d020df666db7ccca00c5ef8e2501f126a0d82),(4,0x5635333,0x1057e79b4300427f6a6db6736d8a1001ec5fb1310da230e8a58e62e),(4,0x65553515,0x15533000040ffe4dbb4c26e23916c0053ff164c11660db86654b99b0acd80607c0c40047bb7ba),(4,0x56361606,0xc7b21b1118a815b4f74f819b460008ffa50800213fa48cd4c023a8f14a1d2),(1,0x66,0x36026033eab4ce)]),(3720712,[(4,0x40301000,0x300027ff13008687aa981f81ff824601ab1c2e607e39021b788a013ad600935798db008e15f0e),(4,0x31110160,0x2b9743721fa3db649004721a284e7906ed4db9b0c4a877b8d3183448219def8009c3e06),(4,0x13036141,0xdb38e5ef32a17988364399402fa5ec8c0f478be5a4dc936ae48000927e0d02),(4,0x4634333,0x364564dca581821eaf89cc1ac9ee16db7498031e4bb56c0362d844c8094e5f30036d8007c6f92),(4,0x64443414,0x2212a0c598f1d5ce4c28c7b26609bc3a4d84aa669a93068dca9ca),(4,0x46361606,0x2001a27e8da866db76c039660007e38d11801ba2f151872a2f6cb41e672b41800113f9be),(1,0x66,0x4dc0f3f2181b666fb6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(3819016,[(4,0x40301000,0x13c1d62f226d01b5e1c86c0f6b800defbd3074b7b1018b3d28f6ba8000469e46c01b37b06),(4,0x31110160,0xdb780a23a0d8047aeb4cb031231c860048dfbb360d31a1f2681208a2e8c740db86),(4,0x13036141,0x61d3780c0792ca06447688639801d2de886615cdde104300a233004cc03b03ff406d1a),(4,0x4634333,0xc06c5d86900b3dbfd880193600109730a0685886f0d8060b3c1d016ce50323027ecd0192),(4,0x64443414,0x8db88c5118db02422ad800c77e26c001d1fe936d8c593e132f6ef1a),(4,0x46361606,0x801dcb7e06c5e400028dfe59b6c56a19600e0cf7981e63d09e401d43f4301b7079a),(1,0x66,0x806833fd4b016)]),(3838536,[(4,0x86858180,0x224cb345536cd08f58601a6064e42926b078c0a61ee0d8336c1e),(4,0x67571707,0xdb04d9a080072bd0112064d8941bb64b30b11d812),(1,0x77,0xd46294da32)]),(3850824,[(4,0x50401000,0x740cf3068a8989b2233083b68ce50608ebe885b6e8506b4016fec5a),(4,0x41110160,0x2a65a801b6d550680020fe01a0ec1a6d8979f98354c17ad7a1dc623a2a),(4,0x14046151,0x80a5f4f36dca4607d3d2d436c19822bbe410474c4030196868907a80a),(4,0x5645444,0xa17c818c311bf403320abcfb1a998b30f257dc264c4a6c084a9ed8a),(4,0x65554515,0x21a0c13111a1906525698f85020bf761063920c120137ba52),(4,0x56461606,0x2176d3a396505736e1b02383d1aca1d05ffe007eb4b4db268db96),(1,0x66,0x30400a356)]),(3774024,[(4,0x86838180,0x40f24b081cdb600216f54db6df100221bea981a48f410c22d3a15302166906da2),(4,0x67371707,0x36d96daa618376afb61868a0838e8e6d801279e89b6dc9810a3d82),(1,0x77,0x7d390e4c9022)]),(3716680,[(4,0x86838180,0x1b6cc8db64a7b9d830801fb3083d1043bd840ea080cf06d059400109f983f0f007b1f82),(4,0x67371707,0x20a106081fd925841b66a6d8adb68d4022739044eefc842),(1,0x77,0x1b00869a028272)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(3786312,[(4,0x40301000,0x304ffa81119708019b6c0b21ea02f9ac01e86e10c31a40f56ce3d65a62),(4,0x31110160,0x18b04d1a1b2822dba36f1230302743212e0509fa33cb03b06a36dba),(4,0x13036141,0x10adda0930098f90d79b666d44b33009301e006a1a7a4307ce089012),(4,0x4634333,0x27ee82509004c8094128e447cf96454dfadb00424fd2),(4,0x64443414,0x104bb9e8c343e0540ca004db6484028dfa80a6dc434d806a3bc92366),(4,0x46361606,0x1083a181b205484dacd8810a580495e6888ffa000812fc307d6c00593a7310a4d3c917080023a6c12),(1,0x66,0x10d34f320a)]),(3739784,[(4,0x86828180,0x1019c03ae6986db14ce135800935a01b0097b3c19803581a19a099128d1191210605083a12),(4,0x67271707,0xdb2529f601301ed682d8101ebd9281de7b3202b4fa03086c4c93992),(1,0x77,0x1919a958990db2)]),(3838088,[(4,0x50201000,0x2556503181a136c036c1d5dcca032ac20879b6cde084f4449a2c081cd30481ec00de3792),(4,0x21110160,0x1b4176ab50236c936fc507aca000c19fa88c0c385b62136c930042bfe2),(4,0x12026151,0x6f67d011b600d074b48a0aae626cb4a93e989b6062b4df74e3b6d86c84018a79601a),(4,0x5625222,0xdb37c80492f6c88aba10dacb59e7082064a301995d25300b57dc3db27a),(4,0x65552515,0xdbf4cd0a58e8f45b4f20c08d8052f684880b10c7b96702bed3d0ee6c01262ff3601c55a81a),(4,0x56261606,0x46e9805c10fc4db6a6c093b3fd2620c390c8281e6a9b72b6d82),(1,0x66,0x4c6a719d41d282f9643b056)]),(3711112,[(4,0x86828180,0x1864d31610dd03f1a0b41daf7edc9802aadf464625d188f3b21ca),(4,0x67271707,0x8f0432b427c8609b6dcc58743541ea798260006f9f86a000c07ed43afb3074e),(1,0x77,0x340e0351d00a1b96)]),(3752072,[(4,0x40201000,0x6d842ef1e82100e13c007dba5b0f9b500035df244b006988617d0fcdb8730cc340e5062),(4,0x21110160,0x301f2084c1cd852107ad9884d8318743b5007ddbf376989b0830ba22),(4,0x12026141,0x4483136fda814106db648604010db2201083a1bf6599a852),(4,0x4624222,0x1b00810f648d961bc7b011b246031506a0e6038fd1a266144202),(4,0x64442414,0x3602941af1361863de180ff31eba34a4c0a9674066c690ccd28a1f24ddf0114ba10d936fdd816),(4,0x46261606,0x98ea2ee90230703277f80ff30275f6a66019b6db836cd228128321a),(1,0x66,0xc1ec1789895cd1f2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(3850376,[]),(3736200,[(4,0x86828180,0x2766d899811a82b9974ab5055003f46869428e277604a1a299fd3ab08151876),(4,0x67271707,0x107485d05b02017b362e4f058fad2cd857587d0c882ccd36fc9b6001f378a),(1,0x77,0x1b06d64d8d4a0c59c878404e)]),(3834504,[(4,0x50201000,0x46e16c0209ec3a2f2b46236cc34d39825036a886f9d014c14792),(4,0x21110160,0x94211b246f7cda1b6c1998d068f1ec01b3680d304b5e4056db26),(4,0x12026151,0x36c4e403483bf6b886c0db6de2881a40be428278fb609b00a4cf330207a),(4,0x5625222,0x6d8990be844db40b1d2f081d60ba0d29300c4799c0477d41ea9b007f9bf16daa),(4,0x65552515,0x6c72f7fb30a0f4d849eb4936051b9a80283e734622ac5802ddb4b481157356c99c042eec701fe),(4,0x56261606,0x36000953c8509ec27be3a4228419b4cb42621db3460925f21b66436cc89f506c5cc239a2),(1,0x66,0x143726d9a)]),(3707528,[(4,0x86828180,0x36cd23376db2dbc503256003e7d40c61eb300ff9c00483e568dbb6),(4,0x67271707,0x1000e33f9188e0f2088810dccf9cb4f6506e42477be48c0f20e3ca5c0375dd83a),(1,0x77,0x1b6050283e6)]),(3719816,[(4,0x40201000,0x140d70ca768008ab618b36002177b9b010fad4092026a2f460200101fb6691800dfbccc36dc2),(4,0x21110160,0x3601889fe1021bebb0b44fda012ccbd08603e9d42530c71f0ae820c000503ec910c22aafd8b00d3b476),(4,0x12026141,0x30f0c3b82f6c5879d90ed40ccb7a0d94000a37c860c039827eb36db4607d3c014c3436),(4,0x4624222,0x482e16a008edf4b4ca4e606d8717add0cd020a93a00db689b6dd6d8a),(4,0x64442414,0x8551801ecf89b0419e874b05200112df689bdc01bc743186e9360d4cad20d9b21bf6),(4,0x46261606,0x119f96500ba2b1e82900b8c011b62960dbe486011c17ba60735bf624df2),(1,0x66,0x19032403605124790db2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(3818120,[(4,0x40201000,0x181541d8a4c0db2536db1500109fb249c022bc3d052304e0002a93c8306f012337a2),(4,0x21110160,0x214166c1a52c101d3501cf30ec31366c4cb300cadc8721047d80181f8a500baabdb03222),(4,0x12026141,0x6800757a69b6c534bc4f20860545ea18cc4c9cdee354396b01fe6e826db4530d7a32),(4,0x4624222,0x302a4e5061b0232bfd515cdd129802ead359b6003b6fc9002a7f61a8425a3925de801b83a1a),(4,0x64442414,0x6c66ee7dc9b000303ff7086c8c0c470c0b446d83e1f9c26d07c601364f66),(4,0x46261606,0x1ab980abdd089e0f080123d0a586b00a8c01d87fd36f96da7e5a3b5400236be846d92),(1,0x66,0x146f3a48db2)]),(3744904,[(4,0x86828180,0x1b01459a5080f9072069b0004cdf06db749b6ed2003e3741446c9622a8f46a),(4,0x67271707,0xa011dc7b68e808206d800e7cf42002f11e4a8604555fe1b6c8801cdff804012d700557a22),(1,0x77,0x800be71407100455a4a)]),(3843208,[(4,0x50201000,0x4000d3fe46dba6db54460b6d8cac1c878219470ce854842c0441d15506010e97b2),(4,0x21110160,0x613f19d81180cb7a290300d400989ee9861b593d4d0d399acaf85d4191b60741af82),(4,0x12026151,0xc07d03a2cc809b6dc980573e8d502cff602016d2e84920cfc5fdd192),(4,0x5625222,0xd0746c880470e879804d9e8850db26d80ccc3432305209a4a081b6a6d82),(4,0x65552515,0xd0368db756da80b2300655e2b104ce00b50ec2a60ea1f4526c96d01b1d20a01003d802),(4,0x56261606,0x4c13e41802a1686e8065cff1541b7c921cd42e8edb6f5c500df5b8008dda088da2),(1,0x66,0x3a0db2c3c4ba31b500e)]),(3769992,[(4,0x30201000,0x1b6e8191e016fe50126d8186001ae7b26d6086da22054abc0023a7e0801577b36),(4,0x21110160,0x81806b37e8d80856fe49b646c143f7494833a000494fa9b02635a2b84000306f15b1ff6fa32),(4,0x12026131,0x6d11391f859d00d1c3f631981ed79a15de4001ff4f45b82403ee04db27c61b1414126d8d1b2),(4,0x3623222,0xc300655d221b000c93e1c944e00d075828c53db0025569e86d668dcdca4026ac00837a21654bce1052),(4,0x63332313,0x268b39e0024168c4028f7b25b39177000b9748450609822bfd98402d18a10d16d9a),(4,0x36261606,0xd9e83cfd8250c02c0f648611cdca46cd231d85304aac007d3d02a6c3b8cad342000470f86),(1,0x66,0xdb00fe9a12)]),(3741320,[(4,0x30201000,0x86002cff9bcd8a6c07d1df400d0600471fc98d3da32db44c51d4d873079fed8a),(4,0x21110160,0x8db6f5ed80f265ecc340786a0950db036c001f3fba402ad8d8c684bfe816),(4,0x12026131,0x7764c00b6dd04407e8e6f5307224f744c16c48cda80b6dab9940b015ec09a1bd4f9a842),(4,0x3623222,0x5000c83a408dd86005037600db07900180fe5a3fd153077e743736c0c5f81d852),(4,0x63332313,0x3005b4f9ac0455a40481001297b126d9266017886d415b6d5a60012bffc747c2096),(4,0x36261606,0x306045ed0136c9232c3bc7401890d1ea403407441b601a5978246010b1793603c7b7fa),(1,0x66,0x6db644c41c0079dc86a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(3839624,[]),(3712648,[(4,0x30201000,0x9b8202bbf609ceb9828db36214b41202225ba0726006a3f62007afdf66),(4,0x21110160,0x7c06c32874035d57c811991a3bc0db74943011b26c15b3da2401cebdb2),(4,0x12026131,0x1a83483600162bdd1666400428faac4d67281da49adc2d6c46d7240548033cd434c5967466),(4,0x3623222,0x1b6e446003cff7446d9adb6cd36de11b2661ef7b4610db76),(4,0x63332313,0x183b715f5f6e550db4319a273a530d82e20a0027d7a1ea1b048d8a),(4,0x36261606,0x1a404c1abdc20b62181d0f5080fa7080d0977a3636cd1400808605fdb5086),(1,0x66,0x605d5a3a65ad80332fa72)]),(3782280,[(4,0x30201000,0xc00acdf6290d826d4017903ec0d60687f6898b38744180140fca4003adff29f7cd8a),(4,0x21110160,0x6d803f67e660a81941e8c354c320ffb1443709b0217f4133428327e805020a),(4,0x12026131,0x18c1a9b367f1a0a61139ec911a7b2621b6d09be736de12002e6e506a),(4,0x3623222,0x24019b1ac00881f7d3698ac1b606c021b4f1708704da3100106f99b61a56dd684e),(4,0x63332313,0x13626db6fd3ca7411a801b7e996655b4028a8b90ed360196f20810dca),(4,0x36261606,0xd8054cf78801f3f45a6df88502b05abd10350e04b706c6326c84015bba832),(1,0x66,0x61b07d83abcc19a)]),(3753608,[]),(3851912,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
set_option maxRecDepth 50000 in
def c9rows : List ExplicitEntry := (((c9g0 ++ c9g1) ++ (c9g2 ++ c9g3)) ++ ((c9g4 ++ c9g5) ++ (c9g6 ++ (c9g7 ++ c9g8))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 17)
    (selected : c9mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0)
    (hrange : 6110010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=8) (cut:=7) (depth:=2)
    (prefMode:=c9pref) (by decide) c9rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c9g0ok c9g1ok) (goodAppend c9g2ok c9g3ok)) (goodAppend (goodAppend c9g4ok c9g5ok) (goodAppend c9g6ok (goodAppend c9g7ok c9g8ok)))) hp hl selected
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
def c10pref (t : List ℕ) : Bool := decide (t.sum % 3 = 0 ∧ (6110010 ≤ (Nat.ofDigits 10 t)))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(3850240,[(4,0x960950940900,0x1001957b641e08c01307c0000edba1d4c0ca9fa2ac491b6000c9bc811100070ae0000c0fc440281ee37ca6c008349f030d80109e2fca),(4,0x680580480080,0x61800ddc1fec70011df9aa6c003bfffe13f700996178bcc308cece000477e4188335f802176909b0000d47e88d82),(4,0x954944904880,0xdb7083fec026b067fce64140d8576db62c810ff0006692f636db336437badc00d141bb006052fe0273e2af66),(4,0x584484084964,0x31204746c200140fbe09b6e47d8da394c245e86f54d1380094de000e19f048c00a63f82),(4,0x945905884684,0xdb7ee6c00207cf2446c4b26fa0336d1140055bd1fe9903a4c0cff4664045ff0003422f06),(4,0x485085965955,0xc146fbe518067e77f8603fd36d80000cabf0d803b56a14881fc036fc87c61476f0005a7d10886d812df70000b974458eee3800a69e3c9e),(4,0x906885685585,0xdb0006cbfa1a835779c000425e49b40110a3dc0d4629d9b97f06a307162e0008e15d1ce987eaaec42200988cffa4200f3a182),(4,0x86966956946,0x60dd11232d9aec18c0005c03d50c11cdc1a8605c460006b27d148c0019d6a3c56c1f47c000953cd3933466c19c8fc000c6b3ece),(4,0x886686586486,0x21b6db08c00d9a27c26db3e5eb9d1d61ac9b0286dcec3646db012177da0b70d55cdf9918a),(4,0x607507407007,0x988221d7a1d9061e43825e4e60b57edb01007083a3936c880117780033773d536df1b00b05e8ce),(4,0x547447047707,0x32015d1ba36006b27aa6db6313ac9b1091ff20c00022ef04800567c000985a821b6f5379cb0f6000234d8706120bca0ce),(4,0x457057747647,0x2c00315d80010bf5063600481bdf48c1b6e6c0fd767d926d81c8a700023a64372300871a364c0572f000910f92db0005d17f8e),(4,0x67757657557,0x160c0aa5da869b0932987a19115de00e2fd1e64488dc61ea1ca041bede91b0050bb1c8620d4000179a7e2c329ce000883a22),(4,0x767667567467,0x10b8e8dbf68afb8004163db26fe701231d08660073867606a400014c7c0db00141b8000317f926ae700d8999bf0c95b7c00de98f66),(4,0x677577477077,0x6c10c33a02ee049cb19e83448db62606ed19d12a006dbf00005abeecc02849d01374022763d1561b96),(1,0x777,0xdb6250600020df62e)]),(3769856,[(4,0x907986983980,0x64fa5e00ceef7d96c002193c51000b57d408d80015dbd5da0d8475ffa61000cffd8b2632bab190c5300002e6792),(4,0x87977967937,0x86d0a0022bb30000221f4421801aaba05824be80007c9f89b6db65b00cf0a7d9a6c01907000231f4047c31d18a),(4,0x887787687387,0x20135bc0001c7fe98d15700065e7c5f3049774608615c97b0000630e42528004b5d85761734743f4c3a7b7ddb6db16)]),(3782144,[(4,0x907986983980,0x30125974718360117c5fd72c06998e984064c8001011fc930149e00249f66e51c7cccd0861dc80b2c054fff00002bbd434859c0033ceffa),(4,0x87977967937,0x4c11ab0f6dd201656e8749498b004f3b61d90c00e8b70f63004ea6600016bbd04400284f649b136c1a5df8002395c862),(4,0x887787687387,0x102846e000f4ad815b641bc68fd0688db78857d1a23908ccaa3b9400985ccf006db5f164de2)]),(3851776,[(4,0x500400300000,0x360593977f221c264520e87ce80004a57fee329d188caab0e8a50c0968d96809b0636cdf403b600e937d9a),(4,0x430330030600,0x36615cbd3999815b9b503a3d10d90b9d07459b6b5b79600017736113460c358700003e9e40c8db27360761eda8a0db76),(4,0x340040630530,0x3894af6f408517e607a11c74f48c97799800315af443a0047ad2d9b40d0e8e76cc384cc12c322ba2042e3a8300003a1f82),(4,0x50640540440,0x248e40682b3dbb0d5b2193d01764fd9984bb001b7ec026280d1179a78469cdc22370dbf500002aef06),(4,0x650550450350,0x36374568c090034a76c52506c0003623ee6dc22300087617f3c8c01f7de7c584300151878bfb01471ed9a),(4,0x560460360060,0xda01d2a4d4206c5d1c3a6d9141817a20d43d20275f9800002307c0d8172a03f04436d96d80ae61a12),(4,0x403303003660,0x3045db400006295e2b0db0002057b3e6c0010f19e46db34d803683425b6000bcfee986c0098f600d80d6bc00122e105a),(4,0x333033603503,0x1b18c8d1b6210c9204393a3436c00a03c3ea94259a17432c00d00d3e130acfcc00012a78b641da692e),(4,0x43633533433,0x1184266d8000955a0b11e26c3103351e0230f63fc000c93a39a86da0054e7410e9ba00132227dd11ba3600268f9a),(4,0x643543443343,0x1b67dbec8e8d36023bec3280047af86c0a37c000be979a805513000407d1c2edf000aa4f5499c82041cc88d330281829fb7f5026),(4,0x553453353053,0x2d5f2003fa7dbad8002bbf24db6cc82318f9b8502923a819844170000af37926db62081b451dff9f2),(4,0x463363063653,0xa18000be9e04c101a209762930c63c0125f21e3163e800002edf34c10bbed89b0002122f8336c1b684ec380012a7452),(4,0x304004663563,0xc37ecc02686ef2530003e1df2a1b6acd9372aaf6cc20076f1a80a6c5a10fa6ad3d90039cdd802),(4,0x34604504404,0x6c013727da1c1440ded310800bd3efe4830009c3cd18235f0970001854e4392dfd002e6b9becc751b0dbd4d8000227f56),(4,0x634534434334,0x1b0116a77d48c000155fb3146cc86d8d80559fe00004fdc85a6d800adefb236c00077b9f888000767f82da9d41cd92),(4,0x544444344044,0x200084fdf1b01bf5e949b6df9a0ce1ae001190f20ac4faf300e92187984003ba580008c0d113702ed46b6356c423e842600004e1a80a),(4,0x454354054644,0x4800264bedd8a1fec0f1ea7c86a600e0980008874d5848e580076ad87480a59742a82190c0be20b90f4d09fabf0001d86822300023c57d2),(4,0x364064654554,0x136cc43b3c000303d28db1b8d0d180009233c99803aaf0002c1fc1485cc015aac00026d3b08648bcd04ec2f0011f67e845b6c1300925e83c286dc2),(4,0x5664564464,0x142fed8001e18bfd8c9768c1cc0cb5e0003379e69187941dda83a649ec2f6e21b0082be3f09860460073e5b003c26fe1e),(4,0x605505405305,0x4836809eeff45280a1bef6e9b000022ef23108a64315b08d8fb60909a35de103b8be746003257be1802aa7b64e),(4,0x535435335035,0x6b4f61ebe60e88688f3a66680000207f786123ec009ecd86510003c11e06d8004333f08843301f8003406c68903a6),(4,0x445345045635,0x4039668c8db036e2ae88460d9a35fb000104fb0126dad7f6b8ec024d8000266f8300f0a70000ac1a226db04d82),(4,0x355055645545,0x1b409770039c0dc24db60077cd5f450026d3a006cda317c460eccb3a1b90028433d8326000555f450c022b425eee),(4,0x65655555455,0x802b2f608db4a8f5f0001795b02c853c0049da018d8ee004cfa8314d8119976fb6804605e421880061fe0001f77c8db6da2),(4,0x665565465365,0x30b61f00123180001066101adb7602c003209a12da80fbdb77421000661deea89ade3840dcd911f97902210d8854ad9d12d81c33edb2),(4,0x506406306006,0x362b92fe8f2a8d4000623ed826d800940af62407ff70cf266c004a3e00009c7e66457fcddb4836c2029380026baf200b24a),(4,0x436336036606,0xdb00034ff88a003a6157e6cd85f3abc0000f9f90220089e6793e60f4de002b33d08d4193d36d870c61b4315127b0d8a),(4,0x346046636536,0x1b6daec8a0ea0dd140e43629180036dfd2dba4889faa350b3795fe0c001b7fa126e5bd401780fb14e106a),(4,0x56646546446,0x20120776292309b4be00039bd3936007f19e09180097e77dd3003917d0c8d54d1c11b600001607930c060081af8000140fe2),(4,0x656556456356,0xd80217e7bc6410c601e86390766c0017b3f266800002a13e086060050a3d190b00d5480c00031fb5094c0cbb8008efb0c13603c677426),(4,0x566466366066,0x6d800917dcd0e90cd41b70c228b00786fa02236000647ee1a6d8135879a086c0088dff130a53b8005a873066218300b579b2),(1,0x666,0x36000122ffb580303bdba)]),(3743872,[(4,0x907986982980,0x118004e95e06dbd496bcdb00250c6f988440ee00266f0bc400118f80001653fd1207b0107a6e769b000167fb844300183577ea),(4,0x87977967927,0x9b0003f1ec8306c189abec624fbec001233f04d80f9ad6f930611d0deb368038ef0006c2f06),(4,0x887787687287,0x8c5b6fd2165c01f679a941b005085f166e02fc3e7a5619cc7b00047efb240944de8649800949fe8e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(3842176,[(4,0x960950920900,0x2038723c00013afb1b6c000a81de89b6d1c906e800198fe593011cf27e0900008617ab36ccc81edc8000288bfb6),(4,0x680580280080,0x1b0c7ff8003c57a4d848f9e8062abc09279d309e1380004b07f4a6dd183fdb0688200418fdfb930008a5e8e),(4,0x952922902880,0xd804637698f67fa3629b6fcd1b30713c0125f21c9b66a0179fdb223b9f03e),(4,0x582282082962,0x800ec3d93a19421f800704d8366c12d0ec43e86054aba18a6604d085760a69f80321780009317524cfa31a00c3fd811b00720bd782),(4,0x925905882682,0x236c005e3578246cccc333b03b3340cc01c8cb6ce990d021b025113f5004d80e4f470d8d01c2),(4,0x285085965955,0x2049cf78f9170059576d80ff48cf2609800084f61cc5007e2b4f8107f7c04bace00012bfb18bcc662c8000124bfd1805d14f000e7c6f1623439c2),(4,0x906885685585,0x1b6025263dbb22268687d0c5d00b57a96081fd86ac7a01e606c0384f6c926da1b6c010a9a712),(4,0x86966956926,0x1906dad3848d80002557d336c000ba3e0603c23f0000827ec9b639b2c06101b6d20e92000071af366d9a),(4,0x886686586286,0x981c09f7dba41481e805b0004aff42048a087ff32002277be9b6ed0983801d0b600006c5f4fe21da),(4,0x607507207007,0x60db310c9d3000bbd6fda6000666be1c551ec0012a7d9b167adf40d11773e000a49f8a300294af8a),(4,0x527227027707,0x2204081b0002e07e164020b9f4f94b70e40f3e6cec36d89f79d76253173cc012d8e3494f71a826c0e6cd4308080dcf9da),(4,0x257057727627,0xd80b71ea0c56c04553c09802abef4db002ce3ecca0c091658f1100975dd04c98000cedf86db667a7b5ec0a),(4,0x67757657557,0x6c000120bd8e419d0c467c2e4297a37e300204723dc2122e800407fcb6da0502a7f8d092780024cbea483124507316),(4,0x767667567267,0x8039d7b666a3e8000146cf44639d1800045dec4c2d870025839bc543066f300168fb0d8001e9fd136002861fa1b00947f47ea),(4,0x677577277077,0x40eb7efd6400001f8ff7903f357b02ee5f4347c9b3b6c00113fba60ff790c306313ec79b014b1f80003e4f06),(1,0x777,0x2002963f058d94f0001d2fb26)]),(3736704,[(4,0x907986982980,0x4000806fb1b6c8c1b6ad0a3993e0fbf4f48095a1df6adb0001907bb921b600213379a),(4,0x87977967927,0x8aefccda84fd0c05c6f000c393d9220030e7385608d37edba4dba340d80ff6fd89458205ff2b000080fadb6d92),(4,0x887787687287,0xd8036423f54b67a1811fb47c50ffb805abe6455edb0d11057d3b0290d20ed30227f0000cc7e2e8db62e)]),(3835008,[(4,0x960950920900,0x214b9802a3f07a04001ad6c3c52300055dec16db6e54c01b0b6fa3600a226fd26c39064e0000dbf30930112780025578a),(4,0x680580280080,0x702eea5c000133790db60e50c4b0ccdd061607c0049de49b12dfcafd10a0001d0fd11a5790000560f1586dd2),(4,0x952922902880,0x181b1700131f52db76a65cb3b8000248f8184afa6001d5779bbb478f743150c0a7384f8a4db000023e7f2c2e64e6c1e),(4,0x582282082962,0x6db0f443c0018c8d113c4fc0014ad9fc9a06a61fe000db3b5f6980009927e528300053197d88d85a87d68cd360008e0fc93600238380001607da),(4,0x925905882682,0x600768f68b7340c959d73b36002ca7b1b6c0057aef24c07e058000727dc6c023201e89b211b469739bb6),(4,0x285085965955,0x260137c7f26d80032b0fda200644e6202a16002d6e44c2983800b70d86e321d840e93600115a3cd436dd2),(4,0x906885685585,0x4c0001787d56d20d9c21b0047dd7c1b01f9eafbb6140000b2deecc01f6bf6cd9b0340e1b83ba352c8de722),(4,0x86966956926,0x13403d8b30001afba708009c17c932555f36d8c07e83000240e8c530084fc0013f9ea9000987ff6898114dfcea0618bc00574bade),(4,0x886686586286,0x30b1f4600034ffb1b3388b000de8cc052360cc1426b00036069a9b635d198ee50012c8e1e69430028dfe4a1b00789f7fa),(4,0x607507207007,0x1b69b3e958e476c00a9fbdb32a7f43f1067800b52be150a0000a66fa9bc17f2ad8b4d8001d71f2413b0bedfa),(4,0x527227027707,0x1836049634cc24c4e05cd13601807ed9360008ffc92c0047ad5fb36159c6a0cd82aed40001871e0283000030c7b2),(4,0x257057727627,0x237c5800b0b2c0001de703a6dbb4c0a0804fca60a2f46061c4fc03b4bdfd12305d0760dccc1a97f732),(4,0x67757657557,0x400052fe45b1bfbc1d73b4d9bc4edf20c570a2ec7993001ad580003637898150ec001bbfd02e4d80004c4f25c18a6e8df41fa),(4,0x767667567267,0x61fcf7001aa0ec4e2caa55a23f305bdc004a3d26d80028b17d136f930001ab783e040003dcdf55b6d80001127aa),(4,0x677577277077,0xdb199f372860e1921aa7dc00098fb4c0b91c0049c77a28302843f956c0001d17c3a6dbd107bc0014077ca),(1,0x777,0x1b00171f5e4236dbc6)]),(3818624,[(4,0x960940920900,0x10054affa8216c80003c2f8a603e1f64606ca1f6c1392af5c001d2f108002edf14b00e9c30024968000020cf430a03b000bdd8000128f3a),(4,0x680480280080,0x153fb003dfb681d241b60012c9f04180019a3f3086ce55bd1cb3a032f9a3ac20098158001139c0e6c01b23dca162),(4,0x942922902880,0x136000022eff605eff0000666bc5930000859e64a03581ba6d825d42fee1451e8d926db2d3b7bd6a600b57a8326),(4,0x482282082962,0xdb76f030f09b01331fed936e9d00814e7826d88858f3608c25568dcadb61467b6f39c08759eda2),(4,0x924904882682,0x60a8bd0d89f331127e866db60017fa6ff66d80002217c0802036e74db6d4e859cc9f22),(4,0x284084964944,0x80000f6bc4d80ec3ce98400eefc7228d90ffb3a1d2608f3e236644db00270ff9d4dbf365f8ceb0000427cce),(4,0x906884684484,0x181cc0f8000709ec93ab7a8000306fedcdb6f543058ac00bcf99b26db7c40084b4163c9300dacc00061fd0840c02aaf22),(4,0x86966946926,0x1186f9f6db64c55770024d74928008214744a515b0d809cb3f4c5b46462beed183080029f4f624c00140fb96),(4,0x886686486286,0x785c070ed18086ad2d9e400a603ef5230f0375a9bb6201fb46a9157009e27c26dbb6),(4,0x607407207007,0x612b3a000a071be0c060d7b6d5d05d4780001c279930004ef47f261b11712b2fd1200000ddbe0e9030000b8dfd9602111e0021b59a072),(4,0x427227027707,0xd8009a3fb52009316c2a6da3460009fbd13044c76000308e618af3a84bedcf6ccd8400fb76e),(4,0x247047727627,0x40ff60000607ec0de04537f98229b000031ef5241b6ac80c979d0f96100ebf78f11a3674e0e411bb21d2),(4,0x67747647447,0xc8ab60001e87c52800a1f940f161bd4d8008507dd8880e4e9bc0f42d49d0d59b46),(4,0x767667467267,0x6e86cef6cdbd8a7a476280fd1220d1f3e600e15d053051175bb6c09768f6dd371c659b00015e728347f1b6590dea),(4,0x677477277077,0x36006a77da9b604f547fa336001086f85835c9f5a4004901fc990b53a936db0000f5bfb2c13aab00037fec52),(1,0x777,0xd80480bc4c2829c00414ed6)]),(3745408,[(4,0x960930920900,0x2207f424380d8244eb0003f2fb18c01937b00006eafe36d877d097c0e6c0266f706c01337800188361d50d830bc4d04733700722f42),(4,0x680380280080,0x6c01034fed195b802c9e2543004055f24c003c93e5236fdb40d3f5200927b0808d0003861f56),(4,0x932922902880,0x26cd6c01d370002d3e6449976000a7f7fa5e22923d89628100e5a5b433674646600032f3c6d36d80005d1fe10c0cd676e06),(4,0x382282082962,0x6c02d737c498cde1e000c67e1814e6070ce0021c70b363573dee804800aafc0009513e0d8056a2f6ac850ae5a3e06da93b2b0002383a4a),(4,0x923903882682,0x26d80248fbe10850233cc10800bb80e6167fe00794e44d4b33cdb2307a15800b2bb911833d1d881e44e008ce8bf56),(4,0x283083963933,0x236430db60cd019932b88db60566ca6c0a1ae73709b669891db8004aad193400de2ff82),(4,0x906883683383,0x20040b1d061b0114680f74d80bebb0003d73ca236dd0c0000c2fcc8c3ce370008c036254c05eee626020a1edaa),(4,0x86966936926,0x503f20cdfb541dc86d818f61bb14d80078eb79bb009aa57ba6c0c49d80028b4711a31afe000815ee504cde00a37dbb5b009d5d7f2),(4,0x886686386286,0x6c82924ff81240c58e868b81880d36b21b9b60887c7b60000329f523fd3022d0f80002e5d01ca8143abcc31604a9edf2),(4,0x607307207007,0x1b600cee37c54361fe47800f563cc31360126d60001f01ce2cb3a35646c002962f9be06397314430734c1712c60000c6c7ba),(4,0x327227027707,0xc17cf80075fbdd6d8b407eb46e547e388f53895cee60947c11d5dd3eae86d8b21371bb0d0000181f92),(4,0x237037727627,0x2300052c782c3f1ac0022f6889805847913662f52bb86ac692340005e7f15001a137bb183600013a9f836c53c51d712),(4,0x67737637337,0x180d77731800d8df098626fb6d191b6e82000663f6c0db032f8dff829b01f1cf4376),(4,0x767667367267,0x6c00021a1f2f62800016d2fbf4db00183cde40fd7b6001ed3fe09a781f002633808008e01e298410fc20848061098011f8752),(4,0x677377277077,0xa00eba394f6e54e4361f2a01110e86e2378cc036630004d1e466db24d98a000410a79a),(1,0x777,0x1436db22830d9583e4192)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(3843712,[(4,0x500300200000,0x3603e99c001115ef10038abdba7e6c0044e7b21830032cb80001997d2236e44293d8035f9d7f260117f306cdb002d3c0007ebdf2),(4,0x320220020600,0x6a5b870b9b4e480977dc0003e373055b6dfb361216cb00060d741001f7e7d92860003707fd708d13aee6),(4,0x230030620520,0x6c023fa3d09bb69c1b02c9acbe0a851d0700266fbf8188629b600008f3f55b626b8c5a306),(4,0x50630530330,0x104d1bc0de836ac17ee17105b6dd1bc36c1dc6ba32646d94653668684e235356e0fad4daa),(4,0x650550350250,0x212e0002b5978191bb36402231d5b23f1b91a0001307f21aeed870cc02ccb7b6aed8147cbef92),(4,0x560360260060,0xa0d0a1024dd868e16419f85800a6fca6c0892e8c15002492f9550006e10cf35436001123fa990a7bbd742a),(4,0x302202002660,0x40d800088a7f81bf688986c00573f6c46c00af6bc1f90972bc0003055e4e86dba9800191fe31894f00020087aa),(4,0x222022602502,0x436c5263e80007fc9e09180024cdfa90a00438b3f8dcdb6db3a6009e76c7a6d8000758f8236c0005345f4e),(4,0x32622522322,0xdb03aed1a3236e94d801ee2f8261a8a4dbd3276c3130221e62edb01aadedc8f43600a75a2a),(4,0x632532332232,0x60db78a8c68000887f93600da7888c0114fc0003f6bedc0200000d01ecde4679e02a27aff08e0d80013f3f80def008378001b43fca),(4,0x552352252052,0x50056cecfe8999a2dbf41b200a2071941813c275a6dbc58f11b90e928010a34736d82),(4,0x362262062652,0x1b600fe886f75b0025bfe530d40b6b78286c00281f848a08c0ee001a8682245fa0009684fc531c65600af539144de2),(4,0x203003662562,0x460443a96a1edb60000d43fd8b3321e130008ffc53176c3200001e37b88db246703a0006aafb7a202727081b62e),(4,0x23603503303,0x2001f1c67d0a00e98f80009fbda3cec1b365f800145ed016d8239317b948e3f51e3ced481326d9800151b73b16af043723d7c8602818a),(4,0x623523323223,0x30406dc000c6dca69e30c0f4002c136119b00127ac0000b33cd9818f59ed8c06695ed5cc4285801214e412bf00bab9b46),(4,0x533333233033,0x118004cb7b6301463db541a17b6d48c13bbedda3e4e60a0204b000a1363dcda623600284f36),(4,0x353253053633,0x3600159bf2d89855b0002fc36018800577c40b5b9b166db000203f68a2a7457322e67378b601f2233026),(4,0x263063653553,0x1a7621b0004a9f89b28304a000038d792467ec57b9db606e66e005776e8c8c30015157baca0000dd1cf06),(4,0x5663563363,0x6cb6f18bc4a610d0a6bf94a006e9f41e6b11a50fde265064040f1a80b61c00b54e96b034e80000403faa),(4,0x605505305205,0x8ba35c002ee6606b600263fb2600de3db36c095db0002c0f333151cbb06cd892f98099f61fad80083d2f06),(4,0x525325225025,0xffda36cc46f0ff320e1815c67b5f9080076df978b7b80e972199b0c6a672741728001c2ddf0a0058af4d6),(4,0x335235035625,0x86d99b604315ebf579200030ff628a75a830001553d10b3bea00031560ff76c410a64366900c7573622000032cffa),(4,0x255055635535,0x10d81268789c87015edef130959cdc2fa78008d5c0002057ba6d814ff61b96c12eefd29b6000fbabe510c012077b62e),(4,0x65655555355,0xd810721bbd0d8280df468c4000482f315b6e41b94ca0a7004437a8436d552020bd430000409a03886d83e),(4,0x665565365265,0x280001062f04801e9a71311b6f0e51763a4b9018374000c5347aa79abcc5f1180a981661a90c03c86e8ce),(4,0x506306206006,0x1436e4306c0014c3e50200020cea36c00157de690023aefe4db0118ebf6ea0bd6f00110bce5a6c22aefc6c2a),(4,0x326226026606,0x980029abfa306e6172bfef4b26f49b50e51001221c000c59d8310db74785f36e0a1b0007067ca),(4,0x236036626526,0x3d13c021f77a27ebbd028804c4fdb95b6266e9b7029824af7118b3aef8000b22cc1936df0c30003d4fcbe),(4,0x56636536336,0x8c0000b99e082c6af000340bfdca0325038000258cc099266c03abb9b3843001bf0bedc1fdd000475e000089fe29807e67ee52c01fcaf000b9bc0e),(4,0x656556356256,0xda8b41004786f2a801226c000688e966d856c34c78a607759cc4d80203f768103530d4c7f00019a3e2e),(4,0x566366266066,0x130002955f60d8593e8dd920001457b2d90798bc9c4cd14f49e7ad23a421dac748700002d2ff1e),(1,0x666,0x10dd182c4712)]),(3786368,[(4,0x400300200000,0x2006b52f7a94002feb0002447ad183007913f24db190a0f322b9601e771940007f4fc701fedb0637c60001fb732db5d908f2a),(4,0x320220020600,0x180007d2e000041be46c008a83cde6c1d89e07f29bb7dbcb01fe10d800043f7d9b6002447d82621ba66de2),(4,0x230030620420,0x1288206243ec901fe46c00d937dcb625583900000167fa23005d29e04c00085cfaa8c066018d216d74cf321fa),(4,0x40630430330,0x260405350408f9a36fd300a179aba01697e01d05d9fa4c1cc86000ec399360737e00655af366c90b35c2601fafb0002e4fda),(4,0x640440340240,0x182313ea3657107000b0ae366c16386f7ab051d7800e33fb2120301de65d8236003e99f5510000891fc84e1a3f301fe),(4,0x460360260060,0xa1b706db6a9b01b4a59f91b21f36a273a6de08c0375ec0003fd7b1407f90b6400a703da1b6272d5fa72),(4,0x302202002660,0x39ef90dc1000159fe508010f3eddd30000cf7eacc02a5e00087f88c30ef9f7f81d43252196c305910192),(4,0x222022602402,0xccba183f20729c3819b071c7c006863ec9001e0bd318a0d80782e8000ac1f24c13fb00267e23600250ffa),(4,0x32622422322,0x484767bad8842d5e000527f69034c044fd41e9c97b95cc0ed25aee218bccdd049bab47a836cd870100f833081d2),(4,0x632432332232,0x50c000709f6460427ed98800bfe1e06c50f8b000fd99caa6d8000659f136011960fe29838e70037ce00010b38130095758000331f4a),(4,0x442342242042,0x300e5d800245d180c00155395d4304520c000ac1d4618182bca3d5360018abef951b5933dee4c0148a3a31000745edda),(4,0x362262062642,0x4300a398001fae07a426466c0025cd761532064644f193b608db0391b6000bfcfb19b01ecf0cf63465903c57c491b000545f915658107b80016af6a),(4,0x203003662462,0x302fefb84d8ba082ad8844000bf7d5209204c003dded481a41b0009f5ea410366190f3d0cc1e8fba035202987c8306),(4,0x23603403303,0x436c4800ba3d79b480d73fa0001cb5f33023d6b05b0fa8600f7bc86ab04e7fb04db085f746824801ba9b1bd9e),(4,0x623423323223,0x549d180257a780d8b9bd446c00c95ee07859801a1f61d11800012f7e1013a6fb6ef3477fa5b7a146c0165772),(4,0x433333233033,0xd63db6196b7a6f3736167bac0013d7f9d46640770009c8e079b6000221ff34028eb4b48d0718e8af4f1db7a36dde),(4,0x343243043633,0x140f065d86205e2300150b00004fda73933ec3236f206c73afb73decb00002930f450d92a497a31982a09c00268b455b0012917f92),(4,0x263063643443,0x36875a3fda308782e34580007dbc498d5c6903a10d81e04bef54db0dc56bce6c1a3f8014e3c09b1dc46b773386a3a3a),(4,0x4663463363,0x360243bb097d8112af9d36c03fdec012b459ec9985d7ba910478000231f63610e7375ea84366498b01c4bc8fe),(4,0x604404304204,0x500124e8f62e6db62c9b3cc498bd4c436f198385e00dabb086c010a0f8a6d801438bfcf30dc26000172f02),(4,0x424324224024,0x180207d10db024a65fd19ece3b1e00080fd66c130780272a17c99860009f6f136023cf919b6000e35fe44dea),(4,0x334234034624,0x4002577f62d894fba4066986d9a0003c37a185eee0000ae37b2db6dd8c95b00019c1f046180b33f000628ba090987ce74f496),(4,0x244044634434,0x1b1018d308e16600bc57f353002e674291623ac2d8a4d8035ea9f8db70e6ce4ff5e8646db0022fe178a),(4,0x64644444344,0x2112b68e6cbe4d6001f99a125832c60f9f113117bee0004c7f497a6864cf002ce736153fb6c00b2b30769b001a3ce7c8581c000ac1f76),(4,0x664464364264,0x6c00f93a308002f3f7533dd83f3176c0543ba7349a086c4d53c60000f87919b62985f856000de8f0a),(4,0x406306206006,0xb00368fb00037b8fb3b009ceeb7233d32e11a0280581e00c006f3736c0016cef25d0101c168c8a003217f79a60122d47ba),(4,0x326226026606,0x3b0d005d51c0002d5e15870a761da61b0895cd3600d80a1c8fbe64d8751a360005917d33209c0055fe0001443e920593e01223a02),(4,0x236036626426,0x9b6f5436080514e94db6ce2967b3c4eda30a693572262afe627f80e84c01e9f4c4db6002b82f168d801a201f9a),(4,0x46636436336,0x8efcc03098a7e06ccc69e6e927ab6c0c697b8dcdbf26c598778720dd208f7f00260b80004db7b2),(4,0x646446346246,0x30008cdd049818001107da26071bac000509ceb064dcd1990f26d7b57d001b1703c8cff004cf90ecc0e15e76e),(4,0x466366266066,0x36c8fa2f0001bf7108c0cbae8793cc8835e536851153e0e15004c4d1e9130642c61030000550faac0290f3dea),(1,0x666,0x6da9b6c6b5170003a1ec42)]),(3833864,[(4,0x960950910900,0x13fb9b711b749b1b13ade0368336820f20e9a1f7c9c8cd803bc6be29b00400ef12316),(4,0x680580180080,0x143212f0f4d19bd6237ecd02800745b1a93000f5f9ee4db60fcdb6d1306dc2),(4,0x951911901880,0x2189f001d56107acad37c00a28fdd30d43d89b0818aa7e8b6c04cb3000285ed31076c00f7ed8b4c301e8b7334402a2e5e46),(4,0x581181081961,0x344ed80b4f0015768c936da3133e40161708f8498a882e6c08a8068f54c9075dd420c0001597ca),(4,0x915905881681,0xf3fe4189dccf4e414002144f6e8977d0e1ce9e7a317a20afbc69c46c0011c1f9480094fca6db60004307ba),(4,0x185085965955,0x6c09c49c46c2b88e8f1341c57ce8c94027db7126d800457ff41eef4375714c7bc00f9a5e616d9a0000aebf26),(4,0x906885685585,0x8db9084129221d0c9118026c6ff2497bb478b10cad1b86131e8dd26caa8d7e310c00265bc9e),(4,0x86966956916,0x7406000f9fdd201617c00560e76600b29ee54836ac815856002c09a3f1868e20243b36350409a0000683eae),(4,0x886686586186,0x506de1ad78306e70a3685886dd843728900052b20f14c021c752),(4,0x607507107007,0x2000df7f6d5db619713ddc90000e97dd60420c003f1c8940c01979e740000d43e9364046b79a31100033c7b2),(4,0x517117017707,0x188cef5017638026b7384d807b8f47985f6ce64915e4181b6c00ab68f8a6b4d8090ebfdbe),(4,0x157057717617,0x104906f3523006ffbbe2c804647bfa4c8cdc73a683bcf3000b477018c28e00678ea5360d63978c02ec05cfed8a),(4,0x67757657557,0x1418000a17c54d8000a5fc1c440b4c05380cc0a140164e9800124ec5198629ec79e5f61928dc2),(4,0x767667567167,0x141b74a3902c5b96742324c860049eab61d30070ef000d6aff9a6002e04f61808ea3001d1600013af23980810f608b49c860fe),(4,0x677577177077,0x36000419faec213aba5108cac8c7f2969f4003aafe06401937dbc1ba01a8f7a37443d989cbc0010d3ad88000b597aa),(1,0x777,0x36c000b1dfb110a)]),(3706888,[(4,0x907986981980,0x283001685fc98f2b18006c5c08d9fb00295e84a011c017ea500118df49689fa67430640a38027a4f726c0068ff8a),(4,0x87977967917,0x6c002331793a6579889a3b4d8283fbf608605300f27e769b625947b30476c2ee217904248768ccdb0047d7bc6),(4,0x887787687187,0x236dcbce053a8000142faa72c54ad41f1b00dc9982a4697276408ec00596e94300149f0fb9236dba6)]),(3719176,[(4,0x960940910900,0x18d79d1b94168ec011c1e1650da99267f4d68640a835c76019a8000187fe223689b6001999ec6da2),(4,0x680480180080,0xdb0a58f1d30d84b18e879b6dcdb0006d579336c007052f9aab2ec5432a8bb0017a2e666dea),(4,0x941911901880,0xdb436db510c6fbd275b780014baf82801da2e616f302f3c3001c03f188c01e6eff5a6c127167631db6dca),(4,0x481181081961,0x367e343841e23a7f1400ae5ffbb0901b64c46d90193bd9a230042ef6a797a80c004b25b04e),(4,0x914904881681,0x13f36003bffe0d43c1665fef42c7e66cd8006aaf35b003febe0e9b6a56bcd816378002efe7a2),(4,0x184084964944,0x46db1b600088af78f15a7c019276086829a89b08cd614da6ee7c2a6db66b6021dd5fd2),(4,0x906884684484,0x28d7db25a1db79b009b600273cf63600713e354024ffb00017878db00745efd9b6c000db5f910008318fa6),(4,0x86966946916,0x1301a3b7b1710014218c0093a1180caca0fe79b0130ebef1426b52e00018af6a5060025afe1b0021c752),(4,0x886686486186,0x1b0a1dadb1a2012fcf1eec4c4f00e1c711696b8936d8b213e4d803d223e53601201f7aa),(4,0x607407107007,0x18104bfd8611e8b000c61a029ba1002ea7f64e220ac627f62db603853ee8540b57d1e8c0de40164b4af46),(4,0x417117017707,0x110c414c003c5e70b27d801206606f4f02014da3da9b6c858dc800011a7b54db6db6cf2800186d7ea),(4,0x147047717617,0x4300cffd8160d80d8b9bee9b0191300097b90400f29a3f73600cbbb00619230042dc888d915dee4001ebce46),(4,0x67747647447,0xdb0044e712d80046af8b1800169fb06c00cd1f72cde77801ddf21db0d6bf001cdf3003c9b8100029bfaa),(4,0x767667467167,0x50c0e05570843264db110604a6d87c817803617801789fba9b001b30f1308bdf9de),(4,0x677477177077,0x402fdd81302c58b99286c14f72ff8a81597d00070e8fb4d8c293e6fa01ce618000e09a5249e0e0dda),(1,0x777,0x182fa7b6a646cdf346)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(3817480,[(4,0x960940910900,0x300fb1f4226db853000146fee28370cd841116000d3ee4360008bbc102064c4c9dd1da),(4,0x680480180080,0x30da30f1479b9c7bbe02df399140c01f9e5e250031fb21a261b8323978a00085ebf76a61a184f426),(4,0x941911901880,0xdb009b2b00008334220054ebf09b006607ff3a0db859582b000fd701b60757bfd8244364b6c0011c1f66),(4,0x481181081961,0x9b50f4fdef364f7e7a301931e6d936c003b579a418042bebcde6d8000249f078006619ffa),(4,0x914904881681,0xda336db2673bfe6ebc1e1cdb028dfba249b402ec1c29b97380088af1108dfbe),(4,0x184084964944,0x61b32400117bdc218301233b9fce600e1ec000d0be445e8b00c26ea643049d155e2843073cc6f2086d82),(4,0x906884684484,0x6c0010a0fa900126ef27304cfa836f05471803d03c2e60f87dbe486b4ee6b8d23006434fc27d3c05c9840c9e),(4,0x86966946916,0x6c7aaee8d1d9d32b004eb5dcc43c0e604684a016efd2d260457bdb05866dddbd069b601337630081400c9adf4a),(4,0x886686486186,0x432862c0dd39cc94c002ca78185dcf4000132deecc038fc002c9e7c4005f3ed51625c00126bd84cded2441e3ee6),(4,0x607407107007,0xd0fd0001ba7f766c009f3bf4c21817cdf5f34ae580e13983888206be3e86db164600ea9c0009ffe971a0012584fdea),(4,0x417117017707,0x280083ffb80801175fdb34d8088e60007fde4360010bfed9b6c921b66b602241d8123658e02e06),(4,0x147047717617,0x6dab01bee800028dfd7a868479d8e6c12c2a66a0000350f729bc1492ae7e647c83668d69a350ff9c020ce00032de26),(4,0x67747647447,0x409ba8f7a6c372dda1a1b7b9bc728001457b94794e003a53f7406797d8a54d7a8015f8fe836dd2),(4,0x767667467167,0x7009ac4c0009038482980bcf851a06f0d0a1b673adc8c1c20d1ca3036f56d800031eff386ba76610e),(4,0x677477177077,0xa0007e1ecc58fc8986da3186d50823e0078bed98c61cdabcb77781900071d8fcac0f87c002e09f8a),(1,0x777,0x6db66b06db2)]),(3835400,[(4,0x500300100000,0x36d827a1c037ed8d4281c04a3a36f9600d3bc004e180008ffe9943744dba62bfde40c8db44256d19a),(4,0x310110010600,0x102e4e800041be8982075378fe8248c043acc0002e4e951983af039b0aec339badb002d68fd24d8001257e48d8d85d43985a),(4,0x130030610510,0x351e6c960e09c69bd2cd8035671f09b6000354ffd9b6df0bf7643b4c05f0f62ed8115ef64e),(4,0x50630530330,0x8f60088c9f5982c7ce473672c7b9a3436c169fa5c4cc0036ce2230012abde391b6c3a9918c14800f78fd8a),(4,0x650550350150,0x6d5162ec5129b20001e37bb6602c7e8649004ee8fbe53002851fe4025ccd27ec836554ed6),(4,0x560360160060,0x1d079d6fec36a022ed6ec4a20002a67a182a3f00187f2261791ae43f6c80074b4ff30bb9a306),(4,0x301101001660,0x84fb003eb760ea182ed0580026b6c0258303089c0025b6ea36001ba7d8260339f00092fed51b6a6057f7b50c00a6af72581b62e),(4,0x111011601501,0x20003a1a78a5036c149987de9364219d38ec004159d00920f4c30516f75a6093dd80025cddaedb0c57ecabe846),(4,0x31611511311,0x1800604afe0d8350fdc26036cd874cf9e173f66daaa104fcd9b0c88e8c1a2c600209ae36),(4,0x631531331131,0x880db80abd812c04c67c0886c1230e1dac001d81ee4cafab90001023bc9db0dbe2f524a6c0abb30026d38d67a2a),(4,0x551351151051,0x1b6d1b699b9b62e40265273a300337af7ab6d92218013ff4143732e30039f7752),(4,0x361161061651,0x6c0aa776044600081fdf224773642000959f1740d7fc00579e6c21b600042e7e5086d84574f3c62301b9dbe26),(4,0x103003661561,0x34c0a2f321b14e23e8ee000231ea2c0005e83dbac2965800893462a37a9b000469f6a000656fc2),(4,0x13603503303,0x2000989fcb088af00bd557a26062cdea0206262c43cee152f8056048fe086f126c0009c3f4746db06),(4,0x613513313113,0x65d2ac86c0402f9f6e950d87724078d6c783de001f50e836400b6fd18600161bd4990caf71e3e3468fc037be86),(4,0x533333133033,0x300b57e003557aac232fa3ae00059fd897307c107d91c52b3177b30033d97bba21e6c5c463337746cc8c1305c004f570a),(4,0x353153053633,0xdb6f4db6db26c016307a261bc4db6c1360182b6989b600413f436c004457dba),(4,0x163063653553,0x1b6c16dbf4db6cd6072bc00545d8048047e18001d95ca6c070bfed46111002342fd2),(4,0x5663563363,0x3308603e73912860209ec1260db11e5537a6db21182e0003a3f426a06e9ff00017e1f462295c004f7e87e),(4,0x605505305105,0x14300187f8b40057967ca617ab1f686e4005b233b911eac1e6de8e92a2fc00c3f4646c08b9a77f2),(4,0x515315115015,0x100540d1b36082e70b99243bf000247ff86db034967c2c5060259db7c1654e9800ca7ad92348280029a01e8e),(4,0x335135035615,0x9f9c0384d181553208159b6f46aa6000e2afe287cd4186d5b04d5b47acc432481ad590c00012a7ca),(4,0x155055635535,0x18b57f0123461e46182ac00bcae74ae2cc0149d9b06010d9fe6db65b4aa3722604afe626c9959f68182),(4,0x65655555355,0xcc613d8a0247e68a90004293c446049157fb8621809d31c2d6df398133019dcfd89b00d87c0e),(4,0x665565365165,0x369e00297cc18db6e536008d91f49814193ca08942de853602b11702db6e9b6d9a),(4,0x506306106006,0x35109c00ab5c0c836e54d801910feac06cde430660757edd1b20f49e1c8346640000581e2b0618fdf2),(4,0x316116016606,0x6c055dedd102e667026db78b6d933600d5a7faa980e02ae55427ec95c89000409c782),(4,0x136036616516,0x21b00bb0fbd5a2229cdc0cd8006ade46d836fe56c02a1b68280007657aa6fe3460a1803b0f6daa),(4,0x56636536336,0xb0302296001de719b3d38f605100e75770d4c000e27e0e6d03f6286c5944c1c3c891b0005d41e26d8070d6e36),(4,0x656556356156,0xa8080004a6f126db24f4403b0e00257f12624a360013539d9b76f50d8fb391e10fd6a0c0029ec79a),(4,0x566366166066,0x1b60003f6fb66dc20d77478f6db6ed3606146578a12b9cedc4180286),(1,0x666,0x4616c5fbd813606b23dee)]),(3708424,[(4,0x960930910900,0xf62c67200006eafa4fa1cc0024ef37c46624aebf89b61b071c0008c3c8c93246ddc0044abe66d80c005cad436000b5bd8db66),(4,0x680380180080,0x504050a59c282abd86a8a06c3985bfd420d43e180066590e136dd9a86dea227ec3630b89d000012a79a),(4,0x931911901880,0x6540360009c3a1436db7e9b0117dfd8b6c04d97cc2dc57fba18b36db34d8a0ee9ef86e37a18a),(4,0x381181081961,0x1b600aeb2bc4400641a62208ca7ce6c00cbb7d28040ab9fe3a2d00c4a97d8a30c7c004de1e6a60ed2bf472),(4,0x913903881681,0x201f3ce7c1c0dd2571ba86db23604cdf8910d800e5afcc81806e54d80dacee26c00019e7f2),(4,0x183083963933,0x46000e57ee68c7c0b8e763a6d16464fc005fcea0c5843706d801156bcd20218467e2b6de2),(4,0x906883683383,0x3205f23b1da6d9c9c7c001d53c0e6db176b06deb2836e5463f605db68a0937e8d1a0cca5f7edc2),(4,0x86966936916,0x39be6c6da04e0879d733050ce4314db001a34bea61b61210ee0652bb80298722d8041eaf46),(4,0x886686386186,0x3c0320004cfe0a2f68020abb1a936ca000590fe5e311e80003d6fe932ce6000883f696a77000b147d8db032ada3e0e),(4,0x607307107007,0x1b6026d2fc088780fc90ec664787ed93b008f9d6920039cdedd186f99b6cc503037147b76),(4,0x317117017707,0x48fb800d7dfdf261b00012f7f20c839b73602f07ff5490773e3a3f530000751e09c69b12e6c10000905faa),(4,0x137037717617,0x80b45300110fec29b29d581dc94083ebaa600065168e8b338004bdff29b6db2cc39dc000a75e491b02b447a73400172792),(4,0x67737637337,0x46c446d1e6816104fa1306db952016b5ed5b6635d6c000f26e34db00027ef42836ede),(4,0x767667367167,0x50db7061b6f9b601c80c0005aee63620eafa21b0698b49c010a35062224e6c9983ca6006cdd6f302bc4ec02),(4,0x677377177077,0x7d4321b20876920c041b67fb0430079fb5eea6c06b66f8c60e09bbbbcd530d1df000fef081ab30dea),(1,0x777,0xdb6e494e031df42)]),(3847688,[(4,0x500300100000,0x43f90028cdaf84c3f9808d65f033602defb2480222f60000a4fcd320e614fffe836ce8ee6c000254e97920089cf8000509ea10d009d8af2a),(4,0x310110010600,0x1181cb8ccc019b0001e4de2d4005baf6b6d81b381cc2130e6af00043fd46c1bd7d7c284300317c00099bb065b6db16),(4,0x130030610510,0x4327e6466066026af0004a1f848c034b8e736d934dba1830faeec000f9f61d305427000b57b021b56),(4,0x50630530330,0x36dbb387210f026da6795c001ce34686c070ffce9086c00191f8a70ae011a743629b0921de00024d77118191300101f42),(4,0x650550350150,0x602b3af644666545dcc8cf851d1d180685edba6db646db083b0f7e283fdc0113dfed983e1c772),(4,0x560360160060,0x135a6176f9838fd7400bb368c68000de7e6cdb0195c5fdda340c706661aa63486),(4,0x301101001660,0x42fb00577a58c30107077bb3790287c00d812ec62cab008f3cc018a0c000ce3fa464ac0618d8e4d8e52475c4cc5dba347e),(4,0x111011601501,0x1b6c16d8e463348421ca0074ff5330bcbcc000167f904364a41604356),(4,0x31611511311,0x26c002df2f9900c2a6001f85ac069b02975f62c86dcb36db726c1d056efba3604fd9d802),(4,0x631531331131,0x1418009ffdb986c01178fea22805b820dc2cc29304b8f0004b9bde2d801dab465b00acdc000f25ca912be1262e46),(4,0x551351151051,0x10000bf9af22000aa47e69300f07ce5b6e9985e5cc08d802e1cea5091b8c006a9be50c7b016af2a),(4,0x361161061651,0x9b600118fbb46dc2d0002717fce6c07e2feccdb0001047c14db000b67f6e060324656e8021e6fe0cc001f4fe2),(4,0x103003661561,0x1041d8c003a6f23b0185f22db210a7474e620986c41b6deb36c00b6bbf423624a27722),(4,0x13603503303,0x21f2efa19b6d61c0f99309f23db340260f6dd2c476011d2f30324a491c86d8000a22fe4042aed806),(4,0x613513313113,0xc18ade000214faa443d9aeb81902c243301708ff50e42002a5fb72006c3abe5a86158573a50032327f2a),(4,0x533333133033,0x500008675e450430f60f30b785a8e41b784de2400f1a33d990d9a6c337e3fa1f0ea35074e),(4,0x353153053633,0x606c2ec6e40a55e64c506e6002702eb0cfba3d536c0f5bc7182c8c04c0780016cb61d30309180035a709b044980203d00001f3792),(4,0x163063653553,0x91cee9e7a9bcb13906f150c0338f0002e5e03230001583c530a1728b3a73286002a07a3205598731e2bb9b8001c4ec3a),(4,0x5663563363,0x28360c10006817d12e71a3a2e123691d4348840d80542f66e46c879fde806c006dfecde),(4,0x605505305105,0x36039330007bbcaa3031a053e28200aebd0001047d9121dac0000342f054381d03d7213ef9b6d9983993c0136faf9a0a6d5800445772),(4,0x515315115015,0x2889f26e00080f6056dbbc220b600021c6f86d802fd1800063d98124c05d11bf8ab8df62191b6d1a18002d77b2),(4,0x335135035615,0x4c0c2ed3f436807609f32715604bf7364593b0000abaf92a1b72db003b0ec02425ba3736dba),(4,0x155055635535,0xdb000ce3e6e506e910c004e2ff050d0e257e74d80607e00174ffc060001e63d950dbb91b46),(4,0x65655555355,0x21800311f73601b172bd5cd8000427ec604ee79a3cdb6dd9b60063083cd3053adfbe52001f875a),(4,0x665565365165,0x8604fafc098011cd936da2e402ba3a3b130dbfef2830000649e48c02ff9cc0d919a),(4,0x506306106006,0x26dbd730b2c2fd9268940818bcd02ee4164f4366630466bd45e80000cb5fa5000aef7fc2),(4,0x316116016606,0x10b76004c02d7ed6d99c35be8487f90736d802727f64c61af9460031876240c6de01f675ecd8a0006937bf6),(4,0x136036616516,0x4000755ecd144de002d27d54c03085c4a046f25ee1f10db6843439da4200bbf768e9f980348cbf66),(4,0x56636536336,0x36c47b9bb0899e03347619a30c0013f1f5141825d2a7494dc2911f761b9b6a936458000106fe2),(4,0x656556356156,0x28161fba33748045e46c0a4609e49e7c5b0c006c17ea402ddfa314c918360006fefa36d8018475a),(4,0x566366166066,0x27d73436a5e6c0bf0e230c01c7d78260ccb9d3237a9b6c07eb80b57fee6),(1,0x666,0x11a880028c78a)]),(3720712,[(4,0x400300100000,0x204c98c0008334848478ce104bd1e0270c802a8789482ae1e5c8503029077f6d83706d8a),(4,0x310110010600,0x26040b57b0c281d86d9183613d81d800801586fb120010830001207d1d0d0305c01f463d09b60b343b3f446de2),(4,0x130030610410,0xa133000010c9e44dd91b10526ef30353e8cdb6c04410f6e6c390495e54880c15b66f30e0949d85a),(4,0x40630430330,0xebef20000338fe2ca81cf80009f5f4886000ce3e0db0311cba2b2212aa6c006c11e833a656002bcf5b26d9f8f7d38598085bdaa),(4,0x640440340140,0x60203d1aacc00008e1eae50000231f374d808752762509e8000d50dea98389e8d1647e60062fa22),(4,0x460360160060,0x6021ff62140dcb183000524f25b0014e3fb7442026c65ba9b600cc61f2d31f494bf50926daa),(4,0x301101001660,0x74ac86098303d2d800187f62600332f218993001446a0c5230412b6000241e6162004b323c18401cf260006bbc2399ba83c6),(4,0x111011601401,0x6db6221800a5f454d023b33ec18c00617800c23404436db16a0d85047c7621c3ca601bc60005b3b12db62955b000320ec6),(4,0x31611411311,0x315f66f786c086c41ea86217000bb1ff86c0002567aaa180240f7a6ca0e7b000893ec2b188768ccd808f07dea),(4,0x631431331131,0xc80016223f06004368d8f501262e77b6c03b57781360004417cb900396600294da07ab41b74c60006df37f2),(4,0x441341141041,0xdb2e92b9f37294e0013d2783a6da6f55b21b91b62a6c001b76faa6d8365c4ea4db600646fb36c03d5bdb2),(4,0x361161061641,0x30422d6bdb669a00cbbcd88c30a5a78ec3262cf6e68506c033f93c510db6001387e1c964e6c80000bcfe8e),(4,0x103003661461,0x61139c846dc220ca01980001bd7f8307700b1cd41a26c0b249ea5b5329bc000b93c4920c0074b7f9301465dfe2),(4,0x13603403303,0x6db5a7de68dcdb0010ebff26615cc0488f43556c913bed199b6db0fb7797a2a50dd9820d3000fd6c52),(4,0x613413313113,0x400cea30000bf7b4c475dced36007856f335011c10e04db60131f30000818f930eef804cdd408db0083c179a),(4,0x433333133033,0x1b0b9c1b615499acc09a4e1808d2e97286001076f276c01089d8c6a00e70f626db6c1e),(4,0x343143043633,0x1b6c77f0f8000aa9ca6db34164f80163f21b4a341a314d93ff1798180451fb70cd0093b45d290a3019368dea),(4,0x163063643443,0x1991e008ffb88c6d6068a87028fd3c66d9be6db6062c1ee004e8bd4c405d07800140fd2c4bb160018bfe46),(4,0x4663463363,0x36db45b6a5f8fc0004c2e94c105058000b3fce6c4621b000308e8612a70bc653cdab98054a9b026d8024bac0d846),(4,0x604404304104,0xdb60c8002afbf084b1cc1a940c00fc65013232fb0d818aca98004ffc6990137fbbe322123c2e06),(4,0x414314114014,0x6cc19c1261dc0006e3d0936096a1fbb26dea6c01e38e8286c1220e51b7fe030e257a02),(4,0x334134034614,0x98124c2f7ca6e98c36420134afa0536db70ad01b59be0005f4e0698000cfff56a04d40308192),(4,0x144044634434,0xdb64b1c23d0000c7bd52836da336d8260b131c846f191b00010f1ead9130214e8c000241fb2),(4,0x64644444344,0x8151aea18a781c701e344050377231808f646001fe1f424001073e82407a087454d20d0ad3f8023c9985a),(4,0x664464364164,0xdb05eb1d37000776e24221e86e140040dff69b6d4d8007ede08c227e2eee406b9e00acfeda2),(4,0x406306106006,0x46e5201abd8218002183ed36e1436f536de8809ab36094db84800e3fbf2e),(4,0x316116016606,0xdb005caffe1b60090395385ac337318a0dffece44db6dda6f9905e7e00905a314531bec52),(4,0x136036616416,0x80247dc46c046e0df098ca37b6d0300b66f800181f402567d1b9305a3f0006601eaa042cbc868001655fb2),(4,0x46636436336,0xdb66ceccfd8a0315f0038681e8a1b6c9001670c000461e611bf66cc69ee7e6992),(4,0x646446346146,0x30600317fe1562c0179fd06a0f65c00a4f604c07121d2c814eb90621c0002ee7aa6c033b7b16892647800198f21ca),(4,0x466366166066,0xc2017de8680b60203c9f34d3f10cd1f873044861f1b5004e660d0d0907d46dea),(1,0x666,0x36fd3d5ba11e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(3819016,[(4,0x400300100000,0x13004aa6be6594c86c598600245f6c44c76002b2e04d8f8f3d3444573f013e97d188801a082f606c01981ffbe),(4,0x310110010600,0x30012474618020669309da3d6610601a7f9d88600414ea4436863813adcd855abb9842318e7bb6),(4,0x130030610410,0xd16eb69ce0966c8306348c65e366c020b18000fb5ca3fa6c91826980f28a0c5306aae0300032f9f96),(4,0x40630430330,0x1b6036b9ca20002e3bfc51092b98886de26c013c5bc4db8480414cc05b6089f97dea),(4,0x640440340140,0x1286cca0026b6000b4f9930172660d936c04b3fdbc76d52472cd80fb52e8140dc2),(4,0x460360160060,0x1802d43de6d8001c33ed53005e1f7edb086492f5a6d800ff6c308db20b1f80008abdd2db6169a1ef0a),(4,0x301101001660,0x3f1c00075078187c36500004c98f04c88fdd0d1e4f801fde64936433ee9a1b6db04c332dda06cca0d8a),(4,0x111011601401,0x35005b19fa809b6cdcd8419dbf898b111b0d826d9410702e410218a5061819cdd0b6dea),(4,0x31611411311,0x1b13f5be00025af1086c536c0020a3f4c10000c9afbb3046c7983918006e0fc936db28895dba32),(4,0x631431331131,0x100176f88c040fedc336db1903aa4398b11a7b600013ffea4145ef60136de221b56),(4,0x441341141041,0x186001d478181df3081924fae4009f8f9fe45da20482ebcc090878980002c0f3674017a83e61009ee5bdfa),(4,0x361161061641,0x63d58e848218873d4db0040ae736d8a64843e000fef3636011a7722681ac10fdedba),(4,0x103003661461,0xca4c0713c0013378d9001514ec1a21b361d53800aef63522809b7c880d99180031bfb4f47e71d846),(4,0x13603403303,0x14004b8c001dcf1ac02db7000566e439498adb60a8101f801fde61e4071165f04c018a5c0003e7d10dc2),(4,0x613413313113,0x7b8f10899f0010c43f59c3281b7636db210018df37eb0b6cc008379da6db1306cdb000a133066),(4,0x433333133033,0x20412fec63332d1a39b0229f7fba6c045ef00090f3d99b26d81e60f6c00681f7708e806ce490e8c798303b80ebc5e),(4,0x343143043633,0x9be186d8bcdb7641a89b0cda6c027f25ee137c981f8753209f000cc41fb6),(4,0x163063643443,0x2362d0db0736c000905fc1274db0256abb3026c011b7000254d81793666d82),(4,0x4663463363,0x524c616000e5f738c7d38130107f9b64179fdb0536c5a0d8c19bf68cb6c0034ef230f06538b3016),(4,0x604404304104,0x52371a6e4333061b2c6026140c00138afbb506c60625dc89b232650010970328620e9bd2026d87ddfefa812),(4,0x414314114014,0xc09ebe000481ec88c5c98138a5ba813c529d0002715f848c0adac0020cd2c94c720a19b60020ac7b0c1102ff977a),(4,0x334134034614,0xc29e8bacf2726fdecd896bd5ed9a4407a17781367e924cc3146c1c294db04ce243a1ec181af727281a2),(4,0x144044634434,0x14105f40dc26dbb507463002cff39b00c2fdd3d36092750ed680163c67bd7e230000c61e8d8533f6d9a),(4,0x64644444344,0x206002543f0361cd1b0005d5a87b22d39b4200d01c00124b424c29776000cf1d4d86dfb9030bec1b210c012787a2),(4,0x664464364164,0x400702600032770bdb6c9368a1b74cd8009073efcdb6f93027ffdaa61b46),(4,0x406306106006,0x1b6c001c55e8d447f800b12e77313d3f00b5b3dfe383c718600a88ee5b001a03c13600c41b08a00012a7ba),(4,0x316116016606,0x62043c008d9fecd801837b0631afc01562e468db6f5cdaf2d6d1b64384e00810b7f4db0c240c05e26),(4,0x136036616416,0x6d83a0129e3ec5900b15ed8a6c0010bbf520c19b5447364ccc000bcacf020076ae66),(4,0x46636436336,0x6460000cfffd68187c355ec026c11cb5fdf9b01a9274c4376f383600c1ddf86602225ed040563fb16),(4,0x646446346146,0xc1dc041fd418040215af953036d8e126de2a1b60480bff430c00950f8261b6f9803d117452),(4,0x466366166066,0x363eced5de6ad8200585f9d91a04575ff1ce9cc9f4bb98dbe457336000bd41e021b6dca),(1,0x666,0x50106ba91f288018d9bb046)]),(3838536,[(4,0x960950910900,0x2343013d75030b5da52300293d428c073ce908c049b390350059be9298a6f34710c1012),(4,0x680580180080,0x209264164e54dd2683c0284f6e202097a6db9582fead415e),(4,0x951911901880,0x36d150c91193d828266a089a8d3640ca6fcd55c0555d421e),(4,0x581181081961,0x1d060653d431cc006c5a2a6cf11cd10c2b3fc80a806d67479b60178ae86edb2e768760adb6dca),(4,0x915905881681,0x80e1c73f140c9cc40ad18118790c64c9601e368c986f430ff583a),(4,0x185085965955,0x50000439fb8c080acc7ff880ff100b4035800402cb7f4f662808408f3c2075005e1e43589870e8b6),(4,0x906885685585,0xb343c7425b689086c0251d8a49c9d40d300a40e8ac5435a526475948fda02),(4,0x86966956916,0xc12fdb832cc279d190d3fb0cd88872835304d7f6a02113f20a90a069836da2),(4,0x886686586186,0x11411400288ec1d4dbe52eff4864de32a03a685be97c801b21a),(4,0x607507107007,0x8002bbf25b6d9b98457d940022251cb91b42642063cd56161d3406),(4,0x517117017707,0xd000b526926daa6c60fda8946819a868c805e9b080c91e6c2a),(4,0x157057717617,0xcd063a160a936a4c136daa9b74a241b17a02e806),(4,0x67757657557,0x9b6d0c36ddb2030c6003a5d00db2731a4ff452320a8406db08b601105a02),(4,0x767667567167,0xc0531da194af90b4d8695f452021634564a082dfd01c306cd8b032),(4,0x677577177077,0x1020de8e4db364b5e00a51f428848907a32607a25d0514e06a1e3f8803c0fd9a),(1,0x777,0x6030c61001a021a)]),(3850824,[(4,0x500400100000,0x1004edb5061606c53051efa11236f9320a1cc47d930065390e936db91008ada81a),(4,0x410110010600,0x430546cba19b011f3083da6dc246cd36a40c68650c4d80df970800d86293f20ee),(4,0x140040610510,0x11df011a6824619360abb9809a0449e889b05072d410b036cd450c0c182),(4,0x50640540440,0x2414e1071b011da74c48024bfb8660042b3e90ff5f62e0a2ef30640062d5e8e62fd1da),(4,0x650550450150,0x236cda360cd84bbc2078cc074436d35200eef1a2b6d9219fde9044d80af22d806),(4,0x560460160060,0x100737fd07361db0ed05260560da0136d82200080fe62000b7bee540a447be36db36),(4,0x401101001660,0xc60000ee7d960b9dda62400f09f6216bb21b84d83ac61814f08019ef0831308b9660cd147bdb2),(4,0x111011601501,0xc364b0805979e10368a274f6821391a87b40091750136db74c90b0c4190daa),(4,0x41611511411,0x1832cba84886d530d9a00947625a025cfa6b6d43a3ede00297d14a1a3c00c5ce94e),(4,0x641541441141,0x136c20ae09d3d30801bc47c0002f2ea1cb6c0084bde280ff1671da0c1046cc4636dba),(4,0x551451151051,0x1b6dbd536dd39806a1b0ab6db669b6c442864608c131f42a),(4,0x461161061651,0x2860aeb4721ae6282d8b15a21807eb50a4c2a1d801257b01488774e4db6da281042),(4,0x104004661561,0xe5d8047fa839b001e2fb221a77dad30c8d39b74e928557a367f22661093690e6d91b20a),(4,0x14604504404,0x101ec304db74c1a53b6159c20c010fed00be2004d3fb719f5d1d311b60f9801c3b90d6),(4,0x614514414114,0xc9e350d18a61b95911446da9433549d15991010a0d9ce05a812),(4,0x544444144044,0x40026a7b66c059bec5a104e5b03661b445b6c002d97c2f0a597f43222802846ad2860a06e),(4,0x454154054644,0x461c09274f3641566f40a640272a0c2026460486cbb10cb00056d6986d769a6ec29350030955a026da2),(4,0x164064654554,0x60c00be74d30285f6cd049ded8a0856ba1141fbef786c00214fca6d8fea4ae817775f46a),(4,0x5664564464,0x26001b6fcda02ebcf7e9843e3d0c9aa6ce804986e1118a86dc2),(4,0x605505405105,0x6c4ce49d12600c8360936e8bd2e41ba4db031403b0aa02e27b24c0bb7aa03236c000896fe501fe),(4,0x515415115015,0x11801afbe6040daba691a1eca0f138b9000384fd1e46db079b00109aff701fe506f4801e617486),(4,0x445145045615,0x23e30d16d182604a3e006a105fc40679cde680ff3500dbe7609040c1012c4c7fc84a),(4,0x155055645545,0x94c00b67b5c07fb05e7a091b74ca24506dda6505324a),(4,0x65655555455,0x120ccdb023fe6eb04c2d876a009d7af3798893f0079d5ecb6db6eb60139bd1061ca),(4,0x665565465165,0x36db52142d40b7f90d770c2ee2d25cd9853e760122419886012d7b021b000044ffdd01fe),(4,0x506406106006,0xde4f8834d51b64418236027d7b5750d9b08049e747b36f0a0aba7a),(4,0x416116016606,0x50284a64da8424a9b0c9070cfb84208f915d02743000de7e698aa374b586ebb00128e101a),(4,0x146046616516,0x191b9378d300250fb7309b7ce6eca00144720061e341e7434200aff6a16886db46),(4,0x56646546446,0x6c3a139d0c8d92401c80ec2920c2666ad11399b0b27a8408daa350f62cc177e9a81a),(4,0x656556456156,0xc28c1ecdd88a8f4339374f9403f140e43742017bd9a124729a334446),(4,0x566466166066,0x9558102b415021e7d39c800410f654184e81b0819633738017c3a04433ce6350c44362cdb46),(1,0x666,0x6db7aba037942e92e)]),(3774024,[(4,0x960930910900,0x36c0669d9e030e1cdb626c4629ba1a6c011c5dfa1200086423fd0e3fc03f7dd1cdb001e53dc2),(4,0x680380180080,0xe16d41f3140c0922a3b06c400a2b9aac86cd5eccfb16f3018676a0e10011ce7422db60d0e78412d232dee8ae94e),(4,0x931911901880,0x2964d1b1b7a9c40a43b4740800cc2b9f305828e7b34dbf5591808e9a5a),(4,0x381181081961,0x28023ff64986871721c84317eb99e76d9c248cbb0c301fe50c4e0fb494d8261a57c201231e27c96c42),(4,0x913903881681,0x18314fd8986db4710bbd8003ce3c1307309d9a3e23648281d41b160dd2),(4,0x183083963933,0x1006f7eda18d06e00681e6ecdb66880008e2f164da0f15b281d0d81b0d821b16),(4,0x906883683383,0xc1b601517c30116db028c6dd401903dcb686b60003b0f24c43376db7a851be837061967a1a2),(4,0x86966936916,0x237460f65d40d08601b1de1a12c00ca2d258a001c5f9066683945e8e88ab8802d589ac04db60006def56),(4,0x886686386186,0x8cd98b6e43143e1d8310db7a9b04be5f40290012ab904662ac2e92fb0207da5a),(4,0x607307107007,0x506dc191b749b60d1d134b506536dab6d83221bf20126be8a6),(4,0x317117017707,0xb65a3334c59b6d828dd310104361b34c217b0f4d2584ff5c0041ff2006),(4,0x137037717617,0x2003923d0e6cb00220019b1a336db336c961926800492bed118018df840661b0492e5ec52),(4,0x67737637337,0x1888cbe6280c25a81b9298e6f923648c037cee046c0452ee8aa6db736dd2),(4,0x767667367167,0x86c5b04049857a9ee1cc33ed5f56989b0030bf6066d8a0b4d30620a),(4,0x677377177077,0x26c1b600693ff0498007ddfd54d9b303a2c00595d0621804a82bcd9413d0c2cd0bd8a),(1,0x777,0x801bcade4cdba)]),(3716680,[(4,0x960930910900,0x621e195197a734c0d864cc2d5015941e34b789ff4000510f25b625655d2d1121ec2cad1da),(4,0x680380180080,0x100dbb9a83260c0c5b6103f4232e43936c211d97282164c601ecbecd12cc6340138840bb773e826),(4,0x931911901880,0x46c81ac7f20336e024e2dd8253644b253a0cc2686e000bcba6221b6e4c0049af744613c88f452a1ba),(4,0x381181081961,0x1b170a4e8e61b36583410dfa9b6e16183c007d3e4169200159ba42d80193e7ba),(4,0x913903881681,0x3501a33001d63c936010fb9f248004c40f042766c12d8001597cb9a2c4c6ed2d2f96e0059fd2de),(4,0x183083963933,0x800ebf7888042fd42d0d5b4001440f210d8006a3e0e10f450301b32f210f2451763d008c32),(4,0x906883683383,0x440bff20136db3986237d31610afc20842a934d13dcf6004130f4736447602417a22),(4,0x86966936916,0x120deaa0000bc3ea9835daea0a602d6b000533d804d8a328f6a23c4d9e527b044003157f9a),(4,0x886686386186,0x2005fbed5300173f82605a7fd106db16745821ff20a4c132d8416909ec300806e826da2),(4,0x607307107007,0xc09d2b50236c536901580b627b362c9c2024d82f4ebd84a47306ad2c6884d841f3d1a2),(4,0x317117017707,0x4c518947b4200263e1802e5851b74e9317b80329a68cb6dea506d480a0fec3a),(4,0x137037717617,0x9b7660d658fde33802968e502b20c1c06660ed36c021507c0c1ddc6000a2f90448c7d58fe83301fde826),(4,0x67737637337,0x34d505ea7da01660607a3136c43f3179095881590ccd802e36000509a122aff4d646416aef9012),(4,0x767667367167,0x1b6026b7b75b012827b044bdbe01823000216d112b69a0a400e25bf860a23281a26067dd8a6c1490f3f6),(4,0x677377177077,0xd8d9c1f405b6ed9b005c5b443600670af854300567f0819f436d5300b32e10536049d82022),(1,0x777,0x6c001a0fea506dea)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(3786312,[(4,0x400300100000,0x6c006df7ee50614c8f900268001180fb207475c000813083dcd8026bbdc037ee6d9b342d07139607308c7b0026b7422),(4,0x310110010600,0x611278097223d8c09733ec5e5b53014d5a528d3c8609b1192fdc086081536db6004acf6061b6d8a),(4,0x130030610410,0x6d830185f8001a878b11b36503301424f9d098a0d806e0bed011b6140c4da1a3ac00248f4836dd2),(4,0x40630430330,0x61443c0092bf6d833973549b5500531da05726d1b660c5ce829812a720d0ca0dde),(4,0x640440340140,0x2180864f4120cd1f2532e8c0007cde6f436d114189b61bfdd7ec05f20ff436098ce89fa02),(4,0x460360160060,0x880b760606c761e943001d89f06c03191c833d436d4d80c1668298145bd8603180ebdca096),(4,0x301101001660,0x218ad80044df54c0607ee88dbc301fe343e02f0e000859d1e60ad2e8d9cc133f688b06000a19f36),(4,0x111011601401,0x4c00385cbc0d801719c00028c7e380ff105a365db9b86906c0b072ccc40801ec7a02),(4,0x31611411311,0x1851590c93e542c703502058fcd822000b93c90c020fddd1f345843268fc9ca),(4,0x631431331131,0x36003525f94db27983bbe9e4dda6800b5790784db44c7079c00c2dfa4c20d7600123b4db01fe),(4,0x441341141041,0x13d3007eb6390c3f6000df76818db166c0843300032a395c8003827000043ff9603fcc17077c869b06cbe2e60a6),(4,0x361161061641,0x26c830bf00873e804f0ff6668061ff30036967b14807f98dac9ed9a0bc27900a6db94a306b01a),(4,0x103003661461,0x18300150041ecdb44c1190e802f9b7d401a22a5b283080c42fdf34836c002af7c1b27a),(4,0x13603403303,0x36087a9686eb760c00539e5062903731e001a8ec40755c002f9f4736065590e4c33a390c9b2766e6e65066),(4,0x613413313113,0xcbd590edb008c7daa60848c8745050348d84986a682c86db766c00294f9501623db2),(4,0x433333133033,0x2635b0d91986d9b083fa2260badaf44270e195e41821c268cd4db5271962b37446),(4,0x343143043633,0x1141819da6a0460201fdb265824c049da3ba022f7c861b782a43ce90e449c00b97ff8db2c71f1a862),(4,0x163063643443,0xcc080c00aa4f405d036448b90de28de0c25fe9091b60124b614e071cd9b91861409e),(4,0x4663463363,0x6020564798003eb6c32d98b5d036c5ef27d046084b5034c00aaba588026330f7660c5d3c808db68e),(4,0x604404304104,0x140db9b82a76079094d80248fb051a119d800f56d40dcd8d75861053b0c52f60edd43003a7ec0146d04ea3a62),(4,0x414314114014,0x1bced03d20db7a981ce01c2bcb03040138f50b5324ad20a980866ad016c04c6fff4e),(4,0x334134034614,0x30051be103246c93002a8dfd460c16db6d8086483536c56db76),(4,0x144044634434,0x350aa07d1aa2180e61ba831818e74866c00a923cd48ecd099b3024dda),(4,0x64644444344,0x4000b24fa900085bc5361303610230ebae6ddb36d808db70a61184c005adb164dabe),(4,0x664464364164,0x286c921a81791e7ec00bb7740a4db6f90c1b729b649c1b6001d5bf36),(4,0x406306106006,0x2183560f0001b4ff91b6d136cc4969f00aef746b4d828184b600475ea18d430122bd10640df2),(4,0x316116016606,0x10d0288e9031b02b7b8004bbda0366d8755376208c00f8e7f11206c4c094eee8b6304640001e37f1b633dc7a84a),(4,0x136036616416,0x6db72a36d9208055d01a13dbfd8725060e2afcf0c8e5e171b4001e89f021a),(4,0x46636436336,0x86011c7dfa11b00015dfabca0d82baeeda59807ecf76b6005a2fe270cf72c0010bf4e66d9200ce5a872),(4,0x646446346146,0x6b268da1b6881036cc46dd29b600a5bd308dca50602df468e30d9a),(4,0x466366166066,0xb79584028851cd13438093002141d04b20e1f50c45cce0142790221ce5fd826d8003d2bc137ae),(1,0x666,0x605c4da0336138f6c72)]),(3739784,[(4,0x960920910900,0x6db6c54ad6600062dfc4804bef61cc21afa4b8805c0fd00462595de83b30a93ec155216d8d200fdefdf2),(4,0x680280180080,0x118041ff91b6ed020001a51e24057068f548142e760001d2f09bc0c97bfb5e9b00028dfc36294293ed9a),(4,0x921911901880,0x28005fcfe428d74002cabdf246002239e86d014a02804618023037d949b26da2),(4,0x281181081961,0x64003def21a9b6dba50dabb1003eed3076ded999f373340a64db782434c3dc2006),(4,0x912902881681,0x6d800dbdf6a3524970008ada81260907a36e218aedd46503aa00e59d0c8d0000455f6a6e08611da71e7467b61a2),(4,0x182082962922,0x8d80024f7f4d4cfa1ca040dca374d68e1040cf63aec1a2acb50742008e5ce8232842),(4,0x906882682282,0x6d9974361018860103f35500b4817f0638b4da034306c02396bf66c0013ffaa6c46aeb4d6893e6e5e),(4,0x86966926916,0x1b6c6c0812a6c14384f69b01147edcbc10300657a7c360a8fd88661809b56000bbdd30db60000fefca),(4,0x886686286186,0xc15df3051974d5f00040ffba9006649ec0a60c044cf4b66dbc51b37e6da1801087a52),(4,0x607207107007,0x6004b37210b6c0491d1fe88b8600b15aa00189f8cd814522330766090ab980d9b6e880274f6c02),(4,0x217117017707,0x2141a3900cfdaaf763064a5813b5c001e49c2fcd8237f7a228d5c86f96db3362f3316c02),(4,0x127027717617,0x5f99ac04200ac14bd1cdb2007cfcb283d6060798384d0048413a00d8a36974b48db732024971b18e),(4,0x67727627227,0x470b00317d4091060d96001b91a81b6d82618cb37c201530000ddbe2d360035c3f736da2),(4,0x767667267167,0xd8031913c4521bb40e9b6027dfffc29b689869ec01a0390f5b0016befb54db0538536043b9e8000c0fd8a),(4,0x677277177077,0xdb86c0ea0f48012000196bf8a02fd40f442a028d7c008b91e66c000f00fd4d60aa1b62e),(1,0x777,0x1b6dd382062c016)]),(3838088,[(4,0x500200100000,0x369174b9e260cf1301e4299b6db718300ad56505a46c000332f11537900011be7db36c0dc61d1a4db66),(4,0x210110010600,0x6d80853dfec6ca7da740b100297d01840c0ef9bed530460f37e46454db6c60297cfdca),(4,0x120020610510,0x80e455ed0db00114c7da46c10906f8402b0d97c2044d80594cfc514bd9404837dc0323e844c005e5cc000745a0a),(4,0x50620520220,0x236c452097b0336c002573c5c94be64986d9230002a2fc8ccb4001180fcab020000bcbf61a1f992),(4,0x650550250150,0xc041ef431b6ee46c9a3c77d1cd4394d03324f46cce4cd1c2a195c50f90b36da2),(4,0x560260160060,0x393390802000960ef564600443a829b0010c7fa22836a6d99778a7a5330248f42b6030b7c00595a4a),(4,0x201101001660,0x20e53600208f3d43fbb0d19b0005f4fa0861291f7604900a7030005c6e400d81addb454da0f1d790784606b57f452),(4,0x111011601501,0xb93b12298f3002cabdbb9808408e435460f96bf60b6da2d931501cf23991b40fdbc1e1012),(4,0x21611511211,0x2803233e000481d10320f6f9502807e006523f9a32764300059fef1c8c1b047000207e86236c001b93d91fee43018dafa710023a65052),(4,0x621521221121,0x4800012b3fe6db6d8b260530b7411b621dd1e4054c43d35a21132b9926c022bbec29964d39b2),(4,0x551251151051,0x3008d2d288e00faf1d1d210f801357b048d8a236c306dba60d2d80199732c317f8009f7d8e),(4,0x261161061651,0x4cf762d6041a6d299300928b902536a8266e608aa2760ae236f1981603ec22),(4,0x102002661561,0x6df9807949f70943464176129c2dec015f7b412ac1b6d08003fbfb2a1806e7b940e6042be82e),(4,0x12602502202,0x1005bafef93004a09c301da50c0c34fb9b363fc6fa0709000449edeb369386d19b6ca0000146f8a),(4,0x612512212112,0xa000157b7cac03ce2e9acdb014c5cde26dba7996064f618197800173f41b0e27a09b60013ffb2),(4,0x522222122022,0x1191faa173e42b3005fbd00609cfd90c19b6c07ed974219435325a4d8428007c02fd6),(4,0x252152052622,0x405dba3a5c4319de74e413e6a8006f1f6c8db01f3b9c20836db76236e56c0d1afdd0ce),(4,0x162062652552,0x8da8be33d851a06f3b0d3d408aab583d36c936603fda796c1a28425c0c0b63934330db46),(4,0x5662562262,0x436cb78b7a4184a81a0308001247cc828e7c7b60a6da9180527ed01b628000128fe8581cdc2),(4,0x605505205105,0x50001499e2300120d8002d9720c9015936000ab5d0cb08ed0f6a9a86fc449f200006ae7a3c43d300695d056c004abfca),(4,0x515215115015,0x184d9e6c31366670dd168a06dca2cfe76e236d930b9b0f92626da46dfdc822),(4,0x225125025615,0x23600958fbecf200a3f5cc60a7d00dbf7bdc436d5cdb0002851e4fa86004261ecc2c9f00918c000653a01b001a7fd82),(4,0x155055625525,0x1b606d85f971a2a906000222f330eb97b04c0085dc001ddb5011957214cbe7a1b93e6),(4,0x65655555255,0x1b304bef422ae9d80140f200d0104edb1610c07d7f688836fc0203d85483669ec066393001837ec71206c9e),(4,0x665565265165,0xc1997b46c02004db78e864194747cc169069f0c929b39853b6db67a608ebd41d36da2),(4,0x506206106006,0x231758cfb4c263e436f9cc00cff4436000be7d99004fbdbf48017917ca60a0873050a8dae6ee),(4,0x216116016606,0x429c0216d000065df27f3665fb73e616e3005a87e8116db84c284f613e887e88428314c49b9b0002e7c68001887e1183c862),(4,0x126026616516,0x23746c0279dd069811abed826d1f00d43d425408e980146f6a43105effd9b10000647e0f36003509f92),(4,0x56626526226,0xdb6dba7993e7800c52e8e534684e826c029eaea0afc402a1fb4036c000b7ffd236061c7cf49c2),(4,0x656556256156,0x11bd30a3498002e7d2530fd3b21ba3000f7be814c523cec6ae3b5a6790366a00020cf07702587e1022),(4,0x566266166066,0x4d8c2f51cc1b8a000128f9b36818383269c6d8004357e0cc227e0005f278ad80e61bdaa74161d18ca02236de2),(1,0x666,0x46402a0e13b9e6c01a7da822)]),(3711112,[(4,0x960920910900,0x118f600e39d866a94e41b6e88d83436dc39180577ffab087ed41924c1353b3840c9801747412),(4,0x680280180080,0x4db003a53f8084067829a2a236d9d90ae51968c58c3ed4191404696435640441390d651f1e001a5b4b6),(4,0x921911901880,0x86db324000e2dfb1637968498005b3e68c31145b7c814d80168ff2420044993fb88204af95d1ae),(4,0x281181081961,0x2010a72601db6d8001837dbe6b45839888226ccb484c22c34c280a6280001c43d960060cda22),(4,0x912902881681,0x18249702906c000384fe66c245ade79b20080ff70c46060085669290008e0fd9b6c2a7dfc852),(4,0x182082962922,0xda4a5b80031eec3644f8e8cdd30d09bc0018b9fe5076900aca9a2b0071b4d43d26ca0102c6b032),(4,0x906882682282,0x6d31c94a77404838a53d8a4b9f012cfd87e5836d9a5215c03aac8783db0caa23f210c2d9f286213fe100a),(4,0x86966926916,0x8698080f4122801a5d88d193631b170009f5ca056c01ad7a81a36aec534daa9b62c836dca),(4,0x886686286186,0xd8004ebe89a01f357f21282060031a9e421901eed84029b020417472c05a3f000626e8484003e9dbcc46d82),(4,0x607207107007,0xdb6e8db3fc9f590f1293e66d80053ff15410766f1f206602b77db6ecc2d1db06463fb108c2096),(4,0x217117017707,0x506f36ad80168f000140f4526c012bb7e2a216061d425312b1760f0c86d73fa73d04cc0e0736815f6dba),(4,0x127027717617,0x3060014b7ee0db6d9cc335aa1c86217deea10c9b60603e6f60cc02f3f00017cfead8036cca006),(4,0x67727627227,0x6c01207b55838e7d9263cb4e8536c005085fd4d8001b17d983d6ed0328087f28141800159ef66e),(4,0x767667267167,0x1b6c00128cfe360028c7bf4324cc00141ef742bdac007ecd216179fdb84157601096d0021116baf1d1849f68d9a),(4,0x677277177077,0x103bcf6d4400f15f7a9b6d99b6c43d665c85a50d94e5d2945fc8600ac1be8a601792da878d8b600059bf82),(1,0x777,0x7a5e19d064dc2)]),(3752072,[(4,0x400200100000,0xc2f00a5f992db6daa4600064efe2cb3803cfd80000fbbe0f36020297b78db50f980776fdb6243b0159f5036),(4,0x210110010600,0x1375911118fa37c004b72e366818000cfbfce67a85c0114bf50b1803947c000c95f0936c5040db26),(4,0x120020610410,0x6d95c81bca50134c38004276a0cf36da4f8063c8c842c86da39400851ca90c000a92f762000adafa5b60f0379a42),(4,0x40620420220,0x2849bc8b5d12a4544df40d50266984029801d86949b600353fc1b0088ad804c0b1ece4209838026a6c3a),(4,0x640440240140,0x202b68761a400173f9246ed1f84374906736e0d8001cc5f47b6db436c01163d4e),(4,0x460260160060,0x301314da004000e27fb560c06485d021bef0008d3cd1f8d640003b2dec5074364bea13ba9cdb083a072),(4,0x201101001660,0x308f7c009f7940a93126446fd8c1b6dbb48038bd4da0462850ce7d1aa),(4,0x111011601401,0xc3601ddbdc88db24080520004327ea2181dd93d991053600709a1040020b3fda),(4,0x21611411211,0x40011279360d88e8a8d3b4002bfdec56d43d2010d0f0005a3d4154da264a36012b3dba),(4,0x621421221121,0x1934c3d0000110fe3b6d8b36db35b6da2d80665841680270cd014d939b001b7bd8a),(4,0x441241141041,0x4d800de7ee686009f43461b00203feca08c89e13d1dc84cdcc840005f9fdd2360e604d4ef000871ece),(4,0x261161061641,0x101607eec68fea10d40baab580d401aeffb14d801c80fa0fb5a803a6c000bfbf26c002f2fba),(4,0x102002661461,0x6c007d3c000482fc51800da7df23017f5b6044302f23f7bb1005219eecda0406d33bdc503f306e180002b3f8a),(4,0x12602402202,0x1b6dc16006c6c002dfe865b002e8e8823003443f84d881569c6650328c02b597a069437ecd928eba2de),(4,0x612412212112,0x1b04e51fa002003a2d4012088776f606d830de8da0686dbb7cdbd70a3dc000c157ca),(4,0x422222122022,0x8002987e4db0003f5eec801f9e7c1b606b3b13cdf89d7900006fbee982cadef19400b05e481623fe6c5e),(4,0x242142042622,0x10009fdf446dbc7e6df1b6541dd1b029372b01345841c91860b3001c33a831b0098cc000653a22),(4,0x162062642442,0x11b10a23db74c1ec06003c4ae5286002185f4f36c08db44d80a9bc0017d34e7b0a3c7800187e92e),(4,0x4662462262,0x14009733a419a9bb43530126b89cd0be05a83a6dbc184b462c7607907ab603aa5a33e),(4,0x604404204104,0x20402b8f53ca004918d86fd26eb6e06843b580136c05781b90141000757ac0aa086b79a041b6014437faa),(4,0x414214114014,0x1053acdc09c68313687527306b2d3d1d31804757c00081fc80cd9c0110c0128d07ab6daa),(4,0x224124024614,0xd800d55ee52029fdd1d1281f1baf618d80091af8a60d1c321c98c63d1bb982aadd013fbf3001625ff2),(4,0x144044624424,0x4000d1ff746f9d1d260c4de786c00055af15b000e70f03648053601ba7000332d38b6cf30014d2fba),(4,0x64644444244,0x67b7b6a43f68f527b3ca109ad788c00529d9863c8db7ca010d33dd330250f800117fc8409f7da5a),(4,0x664464264164,0x7145d8ec5a000e4f00004ffff603fc9c9b38c33940084c7c0438e6e4041cc62df6a03120da2),(4,0x406206106006,0x286d804903bc16dbb58967e007cd941898146e869b6e91a07a9a28d409a6c8d8f6),(4,0x216116016606,0x182ccc011769cb634575be814d874bd9a02684d17a0d98432060016e9cc31b640d1793f4a49b3106192),(4,0x126026616416,0x120d8ac16078009474e496186d8350ca0a579668c9b6cd6d04d081840d8a),(4,0x46626426226,0xf3b800213f518830227f61e932673c6db421b4bb4963060b20768019c0d930ea04c4613506fca007aa1a0a),(4,0x646446246146,0xdb736529f7a357501280fb60c03f002467eacc274f7b95b020df78a6d823917a12e40338e9a0a),(4,0x466266166066,0x4000581e6b6db76e600212f31577011c5e0004a9940e9b00540e40193f4d4126d82),(1,0x666,0xa0001b8fcd9d2bf46ce)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(3850376,[]),(3736200,[(4,0x960920910900,0x802e670009c798588d8467a37a84b9400a63fbb370274cde874db6ec40011f3fd23000d8be046c90c6f0003a57304a),(4,0x680280180080,0x1b0019cff09b200532d349a412b6000c9d7aa4db228049ce6000018efc906a3805cbd04a1a05cb45eb00a),(4,0x921911901880,0x1a0001089fa3081ee7c84d1e000ec07e0db0117c29f0900002fdf30517b001a0d0bf1e6c089f3778b603d5bd9a),(4,0x281181081961,0xc576f6a0d1d04f6fe8e9b2208c04c6743869b004fe682236e9b13bd56e0c99860003617c2),(4,0x912902881681,0x86c1b60027ffcd6d8023be0006bba21b0b71fb709881fa7f66200098cf8501f6ec3e30a1c380047079006),(4,0x182082962922,0x860200453d120c01cef7bdd01fe6d8012c6ff4e66dc3ad29917a1f800b1ba3369542c01088ea0c9b60074b7d02b0743d6),(4,0x906882682282,0x2c1b614d71dd0db025e5d1d987347d86da3ac0c00196bdd9b6021dee86230035753f490fe436c4dd22acc3cd8105737fd6),(4,0x86966926916,0x26c48e5d43009b56a02b6001936000113fd3340a0f73a3160c9ded924b31801d5ea0c46c0028dcfca),(4,0x886686286186,0x600bfaf669fafa86b36d89b61cb96c000524d88707acd41ba60246f692cdb4804dfe41c4a6),(4,0x607207107007,0x4d4192dca67d384014bf49fc9e41e01dbde411467f839df4126db16db366d8d41197d2514b7c872),(4,0x217117017707,0x9b6ed43602fd78003b23f69b0b696f447234cfa60098caf74311f60007d0f94823a8d1a9b62b5b5fa1a),(4,0x127027717617,0x30d47600320e842029c7fa0a640239e7fc5c0100fec92004d0b782db6e9859fec1103c6e17a015c1d822),(4,0x67727627227,0x26c7979f000522395ed900c3f4eca0242d3e60003a6fc1002a567fc4d8929298402cc4f9de80e11479836a61db7803141fb6),(4,0x767667267167,0x183b98e000bd5f62c232e00b1f28219b6690c07b17a2b086dab6c0311f000285d0916b7b4df059b904360064da1a),(4,0x677277177077,0x60db724dc384311ecc694d418025c6a028800a773c861e264d5b6d9a),(1,0x777,0x136f4c4a6b8005a7a42)]),(3834504,[(4,0x500200100000,0x18336b9daa1a22003b8b00016b7608db066800028aff180050a3d1f26008b97ca61b26),(4,0x210110010600,0x27ad20559b1f20288600d26f6292049036d0f3263df3ecd286d0d803986fda),(4,0x120020610510,0x230271e17c04360007f7ffd36c000172fc9b00f42cc3025236d8c496b46ecc0aabcc08c0003247ba),(4,0x50620520220,0x143020d71b108de300c93c81d30311d1db6dbd736c052c3800101fd4ccbb9800977d5f170abbcc06a4a2ea06fb64e6),(4,0x650550250150,0x613b3db41b7b4007c06103b226c08d9830062879b981b8f5064c6726c00477fa171f6add886),(4,0x560260160060,0x360257f000576d29403115f21c91b561fde789b081a1d0a48d2156a2f400001277d221b361b2c000d3ed00a00022b7c2),(4,0x201101001660,0x236c001e2f91b47713f40b36b67b17aa04a8f6381e43536074158001dce50391b66cd887f774174c0dfa),(4,0x111011601501,0x46c70df9ec21d009408df4022004a87d99b78986803db736074fe0014c724044db00531f20336d92),(4,0x21611511211,0x88dd91856d2f00055b1e291b5360655f17d13601ecbedf1210b0059d68e10d5b28000425ee2d49c00230f92),(4,0x621521221121,0x11c26c00329f065e7d1b6df099fc8155c1da4b36f187c69c802312dce9005f5ae886),(4,0x551251151051,0x1b04417a2001a10105f3f642868600513f982534818a5bd41d260c1b5083836000f95fee),(4,0x261161061651,0x6c2c63f63d6c0080e7fc8b1470038ee000118e9cabbe0003ec3ea996add800f71e06c18b0d1d2986b16c0033f2d3cdb0446bdc82a),(4,0x102002661561,0x3004bc3e131cdebe64986da9b6db3711ba186db84dbf2d818c17d8d6),(4,0x12602502202,0x30da8a000fa86a189b6f14300dc7cfd26400168bbe86db000384fd48db0b9e855a2020684b7f68ce),(4,0x612512212112,0x9bc44b43800dfb90169909b76000a356c19401b00959ba7a6006aaf20f480673fa835502a5e00a6fa811b6001157b2),(4,0x522222122022,0x3601cc49e2301d8dc01adbe8861997803cec001d46a14685c830c4ba740a707a92ad82580da74148227ff419b6026582f76),(4,0x252152052622,0x3001b99a7998c7fe00540c8789b6c840031ef78cdb0006babc16088e696cc0bdfbd888dea),(4,0x162062652552,0x6d802e01bec6d824920d8f4805c80004e11f34c08bfcd4cb954cc1ba4d805dbd0ec8d82),(4,0x5662562262,0x30a1198b908b9074903044008656c0330ab53a01880010bbd150db08ae1eec11b487a),(4,0x605505205105,0x36c96d01e7cbf4b6db72601ca5ac18e200f0f1c811b00061fe29b6c588abdbf301fe),(4,0x515215115015,0x4612bcbea0ccdb00ba75f6ec4b8c0935800362e622050344436db330c01633b1a603fc8d9e193790689fa7db46),(4,0x225125025615,0x6c091c1a831b0b15f3454db0051c7bb18300698d7fce03fc60dd0d9cd92dad34d990f38008c9e8c9905738006dee60a360034079a),(4,0x155055625525,0x1823918212e81e4a28bee501fee8301a501d086234f9bbe6df26c9cd8017eefb76c05435a822),(4,0x65655555255,0x440308e117b60cc37f36861c4f802447a1a26017cfbc6a10092b361052081b6a6c00cd1fa2),(4,0x665565265165,0x6db030430b903736dbf580008597ed086ccdb6db24d819b5e7b34680f00665fbf101fe),(4,0x506206106006,0x26c130008bde10124a09eca6004648e94b1f9e6002e5d844d800470ff1b6d59b00e9fc000267f276d800e687b76),(4,0x216116016606,0xc320f47ba68c0002bbf7608058dfd1818176f40ad32fba1a226b743a6c80871967b1e9834ba6000481a72),(4,0x126026616516,0x36d80c615bc9b10998d4b6b00b8c1a90fcbb0dc1fa7474986d91b1541c0d15310cc7082cdb6da2),(4,0x56626526226,0xa39ac0c258028c083444802ba9a839b000873f4481184e88538ea0fd303ce3dba10f02e00fa4a),(4,0x656556256156,0x1b002d3c00099fac8d87883da0170a61a80008c7df3ee51d1ca2851b6d5cc32ffea5b04775790e6),(4,0x566266166066,0x36c00bf45f8240127180028ad05310c05d3cca06fd305e239808d805107b0a843000be9e2cc4c247f62e),(1,0x666,0x26caff994e806c0003cff86)]),(3707528,[(4,0x960920910900,0x8c03c9c67c12007b13fb6650000a9d9e6cc02041658009b0036d7dd36086af0005c6e37cc0b69370b11efc00a3de7aa),(4,0x680280180080,0xc831dafa04263e0001105fad094476116848f59a3479b0edbf9f1b6cda6db732680b9c2),(4,0x921911901880,0x1014bf8001127d136dd228ad0076b007ab6d80c402e835006783d936c001cdfc26c94686001f85e8111ca),(4,0x281181081961,0x10016f79404b6d80dfda3455b5014c3a360d6db1f807f9200010ebf0341febcce8d4442fb6c9c15032182),(4,0x912902881681,0x86d72d818eb8004fda626615f6002ddfa03801992d053213906d1a89f20e510011074d5802fd61022),(4,0x182082962922,0x21b93600a39c86a6db126c1119a600088bcd20a15390e560a3a98002ecdb00e),(4,0x906882682282,0x61efd7281ca00572ec0540a67b41c64346d45fb02cdb009a4e012800be8888b9bc4c7b8060b3c00029ef9a),(4,0x86966926916,0x3601303ea10205cd6c007759a400cd0060cda221207a14cdb306b14ec7800538fa439b035130008b4d40dd8d727b1e),(4,0x886686286186,0x61b0481fd5e29834a24f6314c0c99277a26c5486855f6400025ef136140046bcc0675c86c236d8a),(4,0x607207107007,0x62639c00752e92a00332d39302a95c00065bd818606002abd4054016af2046d80a8e3a01a8017b9ed9d86dc2),(4,0x217117017707,0x2e8d8706f9c06d9cc9236eb7098dee0004fb68c895fe8002ebabc5e30464314d0a00f6826c122bed92),(4,0x127027717617,0x136c598d78043fb028c31107a3741314a660d924001465f99b6f168002376861d37600016b7fa),(4,0x67727627227,0x6f0fc6473130c0f47e4364db7a6db64a6c1414f4c02383c85b18010486b039b1402e),(4,0x767667267167,0xd3436ca870ec2094d15078ee746db3310c779963e9c2180815c001cafa05b6db2c0989a80a),(4,0x677277177077,0x100160fd145b0cb32750a4d80035cf67a986400065cf14d8001f27a936c9436880d21a62),(1,0x777,0x1b6023b1ec4c500a)]),(3719816,[(4,0x400200100000,0xc36d4a20b3b25a8626007bdfaa9b00a421be4f183ba31112db4bd0f19b6070e3432c1b2),(4,0x210110010600,0x21b95b2950ed897c80a032f64edb60a0704e00004c7f690000b12f944b27990c18013bff26),(4,0x120020610410,0x6c0c77cc8db10ae67b10d20db83600420f94c3cd7d089b04d80d5bc000bddf8842cc86de2),(4,0x40620420220,0x13012f62f445dce0011117c2a003cb5c6d80adac002717494c0275fdc2d89e96f00018ef4f66db00008c3fc6d80050ff7ee),(4,0x640440240140,0x1431300155fbc460005eba7a36db7a9b70edb0ba9c75382060cae3dc1b0366ff0000a2bb9e),(4,0x460260160060,0x6d808d37a1ac0df7db74a4d911b7ef36d501ad17ec1cb05b080cc176f99a),(4,0x201101001660,0x6c0151af8240b9f349630c138512f888f7407fa80007bbe86c39380d0d260cd2bfa00db6000f77dfa),(4,0x111011601401,0xc358fa0000f26f550c00b1f000258ec901fe4faf4001e527ecdb0005d0720eca00250fb176b076cc818ea3fc6d184601b30da2a),(4,0x21611411211,0x30402f649094033b7d9946a6d80047cf236dd390fef002626a0888600145f9a),(4,0x621421221121,0x6db7282800064ebd13b061ee897436d832af004d97f24c20af6000c8350162090f3c48e631921df461b00153f000081fc0601fe),(4,0x441241141041,0x3604060de0014be969808687da46d8b980bfba18d8b47d203fd36f0cc07c20f1a84a),(4,0x261161061641,0x878740009f9f74e6d8000823fa809f5efd01fe613d79f1a8966de15341e236c001607c3e),(4,0x102002661461,0x1c810001e844059bec000938d018c130304fbe87288dbb3c0c721b6811383b4e1d43cc8043951d84a),(4,0x12602402202,0x5efe8d898604df60a6db3180098fef1e6d80004ffec6c00851f366c02b3e47b239cbed032),(4,0x612412212112,0x11274000284fd2db005bea79a213d1f26c063ae2fe6510da83d207685b109418014cf0821840ce40e8000e2af66),(4,0x422222122022,0x20041ce9a6d9a2182b1c268c15db800baf0fa49a3cc003991e6ec0f05e70cd85a2a0f08294d9a),(4,0x242142042622,0x80098cf336c278993281113f73000b27dc3605cfa7a602c178002e8350d200e87ecd040d89b6db2),(4,0x162062642442,0x1b19c1d1b26df2228fdb43c2537b800236bd4e9002791fb3324f0c007fb9025320837001db8d3cdb96),(4,0x4662462262,0x183006c774830b1590000429fc4d8a27dff208081804bbe824483ec1d13af002fde886303d86c6c103a),(4,0x604404204104,0x9838004d3ff3b50c5c92cd98e0004d768a61711e98c802e686bc480bf79ea6c2c8bf6626108daf462),(4,0x414214114014,0x36dca8db9420035bfa400a6ce4e1336849141212cda1a04739800365fa2144359c00b7169e6da2),(4,0x224124024614,0x60cbbabad148db2608d9b601c7fb86980cff082cc8dd9b604c9866fce886),(4,0x144044624424,0x500213f000285ffc280a008a263f4526c00858f60b67cffdcc52311e32c1a118290ee8c8816f50b4c0093678a),(4,0x64644444244,0x6dfa0ab5f002272bdd3613906e00019969c46e5cdbb710c01123f9260001e53c14c04c1c87a220cfc2d1e2),(4,0x664464264164,0x1b6da2320cce10cf7c2f125780004697b13689b006f213f9e28b3003f1d0f1a04f7e00267d40946dc2),(4,0x406206106006,0xdb012d51f03b6c251294e401c45044603233e50239b600747da022034acf2028cd1e01ac9b0cc8c00b8cb7a2),(4,0x216116016606,0x508ad43a2ac1a7f464f2402e7fa37023fd8000178dec980c52ba00515c8079ca9b06e4f73800c6df6039182036),(4,0x126026616416,0x1a9f00c5f495327fd439f2a0103f800e9b86019b621dbbcd1983e93608204c8609a874d8c52b00435f4a6),(4,0x46626426226,0x2306ce64308316dd2980908f605a00cdd9ed12c9c13ae60d8c577fe00258fd4358565a001374be215cb61c2),(4,0x646446246146,0x3004a89fa6c116ada87a6c0481af608d900bead66901a6c1058ff6c14009b40ff274802d5f6006944f923641bd5ec22),(4,0x466266166066,0xc1b604db979a161daf534739c014f1c20a6906007ab279a400ad5fa87a6c3f2dbfb02410e7a802),(1,0x666,0xf1ec01d8790719066f5fa32)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(3818120,[(4,0x400200100000,0x466009a22bc23000b07df0f286cbd926e684b604b06e3f940be5f000f0bea3000b27a093618207ec1545fe60442c79077e),(4,0x210110010600,0x3060000bb7d98080bb5062a865ef74418356e66cdb73abde3086469f573b730455b00002d6f70d77992),(4,0x120020610410,0x3600050ff3386ccd0823e8648c3cb1f0002a6f6050537f03d9243ec9943cdb62893ec8000c98f7367c0de001756101a),(4,0x40620420220,0x1b6d998060add0d360164fd1d44414638e7295cf500123fd42990001d3cf35b6c53007d8436291677426),(4,0x640440240140,0x6407ff37b0046db87ccc0000434f27d00a3deb03a651b9e6c841825d80024ed05307542d1aac0f43ed9a),(4,0x460260160060,0x23024216c1a9b06607673000c467449b65a2039840a9b6000b6cf85804abfb94d8231dba0d40336ba22),(4,0x201101001660,0x6c01b73a0189161d0d53600ca5fd08c02871ec31323f7b6e99816bbe8a699a),(4,0x111011601401,0x2b83c050313c46100907bb082d307737000e1de40ab08f37d0526ede80f31edd8fc6b0190007f7edfa),(4,0x21611411211,0x1b34b1bba28c19e02051d18a6cdc8a5685ec3bcd828c08bfb4c1ba816241b9a43262b6de2),(4,0x621421221121,0x20e39d04db00079fe89b0025abe8b61033614836c4a618177001305f4b2104fb45cd01301b05a84a6001787dea),(4,0x441241141041,0x1b00b03ecc8d4326d94927c001b918402657a7c00323d1d9a0681c005c86cec0c683404619ad80b5df50c6),(4,0x261161061641,0x34f70070ed4058017874f4db09587f21fa4d1f60040a0178b6e0ecdeae418c0599ef5a2d087002bd7e436c001c97c1e),(4,0x102002661461,0x1ac07981892be809b0026903d8d81e727b07120030a7b7c536dabf502c02301db7dda),(4,0x12602402202,0xa000fd3c8114d93e8014db988f3e62cc022e3f60b6c2cb13e909a0769180031b7aa),(4,0x612412212112,0x4000b8d8000443e4230001073ec84103e852f21ca8c0050ff666d801b8fdeac07acc00362c2014a0d8240215e4046db2),(4,0x422222122022,0x9b6865cdbc004aaed7985e7ff00007cff09b26465808957d1be5d0000ed1e02ddb46e1e),(4,0x242142042622,0x46dea8ff46dba6188fe0038ddeeb6f93042ec0092750330bfcf9094c0c2fddb6dea),(4,0x162062642442,0x6d3a368b2bd4f434db6c000adbff8443a36fd9c80ee90e00083de825859b70014635054d96c10f20e618b3f00049da7a),(4,0x4662462262,0x136d9bbc32913000212d2536de88600baf2ff4cc33040c004b1e0e6d90a06c00092bf8a),(4,0x604404204104,0x95346d44231b7ec7684a021fc20136c005a7a2a28380c11940dd280860001387f061c61977600040234e701fe),(4,0x414214114014,0x360e914834636d886689760136c41f9f4010db7a88033fb61804314b42e00029cf633407f98378f7b22302ab3c2086),(4,0x224124024614,0x9c36000085deab0a2ce97cd80028e781930343de180ff6c335df0023a3609601c9f8000b27fb49e6e600011c3d0432089514f81e),(4,0x144044624424,0x72fb4000068ff1360023030000515ff203fc100f35f9060a1b60f70c374148d14b2d94086db0015cbf94a1900b76000311d400db86),(4,0x64644444244,0x6d802dc20ff362815201ab17de0203b5ad8a485411cdc900518c001386c4a5006e647b247e39ba),(4,0x664464264164,0x46db24d800608f14436dd221eb086dd8c3000593ecf3c24be2c000388771020ecb50c301fe),(4,0x406206106006,0x41d677536c0f09c001dcf90326d8000620f531832640a21ce4db00215fe4980f98f43d36d82),(4,0x216116016606,0x4c0caafefa2c05e234244281ad80252f444506c000149fe9950f7dc0491b6cd46c00fbabde2),(4,0x126026616416,0x26ad40520c11b3bc7c2500346d8607118ec7c7a13286da04366d36db30c0054bf0004fb7301a),(4,0x46626426226,0x8d8000362f3280088dfdfa6238fe0075bbf64c8f596fa5a720030f934a360178afb3446db87b6a3fc700042db0ce),(4,0x646446246146,0x186061f6860cff20005e39fca4b06dd9807ce6000648e804d9a0b38a540b72149a0013e77ecb60220fed1e),(4,0x466266166066,0x218000779e446dbd6a1b6834b0de576d88ba7d1b14c314046d8001543f08868a16e00259b917944b3c0011ebd0d6),(1,0x666,0x1b001747b8bcbc842)]),(3744904,[(4,0x960920910900,0xdb0004a3fbadb649b05072c001f91c4c8c00202b7c26c003aa7d9a80de8c0081fd09880007ecf6494306),(4,0x680280180080,0x46db8a0cd8c0591790cc9eb91b0e1d847902936d51cfdc04523a0d32016cb6d806),(4,0x921911901880,0x12d6660e9218db97ec3e7918427de000be4e8036c0294a7b26db6ca0683b742661b70808a8f44a),(4,0x281181081961,0x48013d543f2621b2443601abf19e6a600db9d1e180ff11b1dbbebea10479030437c6e92843008321a80990c7c5fcb50b6),(4,0x912902881681,0x1b000641fa46001071f7736c0d1439274530fd1803dde4253029f5b000ce5a426db8080fa1a2),(4,0x182082962922,0x13b04002943414db082d4b434649d8033005f0d41c8db57e607c1f90836c00168bf92),(4,0x906882682282,0xc3007b5d8d76c000f5bfc8c000665be6231e015da9a72040009f6d428dc2b9078cc10fec3630c053f39600a),(4,0x86966926916,0x1b2ba09b08e9024a0c8c140dbf64005803eec43f54004511d08db00503d85a),(4,0x886686286186,0x1b6fdb0023fc2095b44c42194086db44410e8782188386e00050bd18a641800971a366e),(4,0x607207107007,0x6df26331a0f619301337d8983a15800529d1e980283da0136c920e05001a0ddf82),(4,0x217117017707,0x338edf600032d7e0579f002e4f305a421884360004cdf6cc0e95a8395012b3c002405f8900c3f476f4d8a),(4,0x127027717617,0xa00f26c2033170ce00216d3936c003173c162b9b00413d86ae64c40c01019e9e46f136c8081f30404300081f78a),(4,0x67727627227,0x26070a1e97a729016534558887f4c54301034f6cc82ded30007e1a0a600409a81298000207f06),(4,0x767667267167,0xa00221e75b0004e1ec1c8c0290cd3010320e3f81e869356d1b32e66025de00115b9016424e73a1130606355fb16),(4,0x677277177077,0x1815f774643797800fd7cd2876651b01280c8769864079d4600044fb1661b62941b0070ef60a66d186f8a5fa096),(1,0x777,0x997d9011b41884812e896)]),(3843208,[(4,0x500200100000,0x36d8b010be8230ca7e9a860000085bd9f0001ae79a1443010b3b808e3ba52dd194db0685497a28ae5a302e565a22),(4,0x210110010600,0x80586e0023e6c5136c11180172daf43606a3d80014c3b0473600abba301bf7b36da8136002e4fe2),(4,0x120020610510,0x9b6f1b0215fd0f1860dd20d816bf24f6540c3473711b0c1dd8ba6a4688d8f0bfe000559e92e),(4,0x50620520220,0x6df98237539d2281bcecc6d90e518bf810ebd833047fc83e4e12cadc000ce3d2884b80105678a),(4,0x650550250150,0x21b60a7dcee16e40e86b0d40991908e07df908241b7291b600042bfa1b6c89b09c6c0f485b002309fabe),(4,0x560260160060,0x40263a1f281f519d00a9c824d407b5b01ebce834c0570660ad83f21d15d36d26a109ec2d4d8a),(4,0x201101001660,0x1801123fa1180e46c00118e808a0c000b87f30d73d8019a67f94c157830016479c3d86c01e81f6c9e2012dfed888e4026),(4,0x111011601501,0xc5996e62980b0a97e68fd6931d7f463a718a06f93600171bc081e17801d37280910049f760c5b0128fb6daa),(4,0x21611511211,0x3677f23c8688ebe788a0c001409fa6db6aa01eb35020d2dcfd994348001d497ca),(4,0x621521221121,0x30706b001620d8d76d8148de68c90c2d880464cfb6e9b621c350022bfc000267d1d09c3db6221e2),(4,0x551251151051,0x2867f7e760e10fe800ae6bf6a400903db72b6db269b6f4db13f26a6929b007ebdf36dda),(4,0x261161061651,0x2606e898001257b083620699a3a6d805ad6505134104535d2512479800607f222344e70ea08fd43624dea),(4,0x102002661561,0x16005af0ffe162ee7cef0c1c1812318005d5b00cdb000c35fa8963c018f610023008e1cdda400a03fc822),(4,0x12602502202,0x1b60bd46bd248dcc9170c3481da4016af35268b011fe000ff6c1a6cb7537620d80593ec0020dbf3541630680069117d0d80015cfdca),(4,0x612512212112,0x6db4300ed2d21b6d80be34f431c3ac3da394436cca1828cc5b61d50db000b47f630c00e2dfa2),(4,0x522222122022,0x360e27580021fba0046037e36d053600104fe48053fd411843130c8fafb62dcc0683ec8a2b219a),(4,0x252152052622,0x9b075293a82309c5f800debec3930eebc01cb7a08411e003d3ff89b609b6f1ca07a0092cc77d980fb2da81a),(4,0x162062652552,0x4013ee39f6601eb7dab10a1a1a9d6fd0505fdd1800070efc44d77989525070025eda064db65849dd1a29807fe76b54016),(4,0x5662562262,0xd803f90781b6d834002543e6d18006c6fe4d802affd92b37b004fed0510009931f424cd80222d1ea),(4,0x605505205105,0x36c19b0aa15da01416af36ab0204f0000b6fe294364f366fa530127ae41936e84dd4b0ec3dba1b15713fc812),(4,0x515215115015,0x1b687c68d434c36b618f7a1926180c469e1686d9829ed3768090edbc01b4ea1ea481926e50059b6c84b0361a2),(4,0x225125025615,0x1815579a39b254c30d4c79091f6f43629b68b6c00101fb262a65cd4db60e),(4,0x155055625525,0xd83ae5801118e70e2c47807db7b1ccd70518285060010da6c7a4c00169fe0d80409e00612de2c47a182306cdd03a1a),(4,0x65655555255,0x10307a621b26c0060fbc41030caaf00131f503520021023625b6079bf000a5bf4725060739668cdb000c2ff2e),(4,0x665565265165,0x6047fccc825d93000595dee6043cec22db649b094de7d8bc21b8736c5cf49745b300002c8fb46),(4,0x506206106006,0xdb00197afccc152b800c83a0dcdb000eeffee21bc6a81a551b423686090d4098801072f602d00d55c004cda4a),(4,0x216116016606,0x86f52d2721ca6c85732a3466808706003256106a6c05e45a505003e57ed13630702368e),(4,0x126026616516,0xca053a34980003e1f74a0460aeda360b206c84026b7800517ec9300a5d688cde2),(4,0x56626526226,0x191b6d940060de9ee3235cdc8d800eb73d1500d8ab000937ea14b140d130c50700088b4236c0a9066107a),(4,0x656556256156,0x1e72f1e00392fc809b6db74d8a0436d8012b350856cd331e4802b0f17e00004a9e0a6002831eeb6dba),(4,0x566266166066,0x50c011638000c91a7043b4db0027660001667e900fd0c196a8f40a6d4184c555ec09008e9b0001bcf4466d8008e73f536de2),(1,0x666,0x18c15a1a26ea85e8f6)]),(3769992,[(4,0x300200100000,0x3f4b8000212fc61c71c2014c42f96000b6fc0a7ce6db6c855d98316a1802e7e8f630c133a86a),(4,0x210110010600,0x8c0b4e7b90284e00098e7e9c46e56dbe5eb8005aa74539400010ff8ad81021a6f26395ec364e0d0abe000113fca),(4,0x120020610310,0x9b01c9eb030e000a37ed052647488610f2de86cdb6625bf61b745e9f802327a4880260b8000e8b60de),(4,0x30620320220,0x501927f30218186e34e4d804b0bfbf11bf630c0005117b1b604bbfa85a660000dcefe6d800371febe),(4,0x630330230130,0x44b8ada076c0985a334800d9b4c30de10ecbd6094db0005c9fc21cf21eba86db246d3a000e6f4f66),(4,0x360260160060,0x30769fb83631dab000953f5bcdb00915eff980d5c3b5e2836ccdb6dd1086d8c17f5a6a),(4,0x201101001660,0x6db176de48d8e63000612f6e500e183a3cd01fe2ddb4003ce87ed3602092bf266061cb004697202e836daa),(4,0x111011601301,0x6db74620efe012b2ffe280ff0b36d190aa32004749dee9b3a00b46007e95f44460034f1f7a6dca),(4,0x21611311211,0x1b02549fddbe801c97d0536043eea3c58f40ec3264cf9000509ee8d80623cfe49b003468fa53b6),(4,0x621321221121,0xe27d41c3bcdaa6c00f1174c421b96c6fccd1f26052dea0063b81e002fe2f0654059c7f0003e81cccdb3e80ed1ec701fe),(4,0x331231131031,0x6cad22b462600c9b080d16068a3011f5a8426440ce0015b6df05b0427c4f6180ff3410facdd851f0f336),(4,0x261161061631,0x3600ffa7ea41220c00d53d43191f380442fbd6460600df780e01fedb00083ef80400f64745a6d908d8013811eae),(4,0x102002661361,0x506056d39060c8f28313093d000220f81b600f0c25a86b36d99b60d37a602887412),(4,0x12602302202,0x7203aeefa31180009d7f62f48000ddff063e09eda26dda40cb3e00474d1dcda065266000f00d2829fe10326),(4,0x612312212112,0x10002ef7cd2626c0e479afe300cb3d87246dabb2f3ce007b3b474a6000192bc0d801d1fb046),(4,0x322222122022,0x3971e6c002a4e8cd46841b4dec0926da26db629d02e2ea6946d81967575094460036afeac059e5cc05e),(4,0x232132032622,0xdb142c3721b86d188f5c7424403502df6ed84a9c80002965e8c4e6b90310db02d4aa7c3301eb7d88ae2f4812),(4,0x162062632332,0x10084fc002defcdb1448ec6242aa2b0028c4e7c70195fed0d36c5508ccdf6c03cdb00221bf26d82237f21e2),(4,0x3662362262,0x60785d854cf96499b18a6d800815e446db842c1346e84360001d3fa2db6d1264fa18a),(4,0x603303203103,0x1b6baf720d136d9a6db74cccc0466f3262818014c7d4c0738d0d20f3461042c1bcb992),(4,0x313213113013,0x200ca660009ada83200b4fc203699567f800853f42e7a0f5b480988c403fcb88d926403d8e6c0263e36c0a17e836),(4,0x223123023613,0x1b0110fb6fd10d1c60054718000d8b6256c085f8007dbd8f26d4809b57b26205dcfdec8d9001ceb9a32),(4,0x133033623323,0x36a2c0db04a0050b27fb980458fb6e1cd9872f9e43ebb95d4f6dbe48db2),(4,0x63633333233,0x6d186b48b1d8553458578005e5610026d82ac1ae34020c00722fb641011e98559fd8008a00043f7d9980a4970001c774e6),(4,0x663363263163,0x229fa0000611e0a2127512d1d84354008d4eb04a2300a4cd410c809b60737b49b08b1719b081f2),(4,0x306206106006,0x806e761008608c65e15a3a70433c6ba10db6ca6d800045dfe10dd3388f6004ad6c3c6d801d1661ae),(4,0x216116016606,0x30c065e1e82b1db09ecd3600212fc36001557dd26c88d3fafc00c0b5a0a6db6e6cd69ba06c42),(4,0x126026616316,0x1b3877da0081403e6cd880017f5fe45dc0bdaef709b00685ef1101878dc00224f1438ff802593a12),(4,0x36626326226,0x14021455a424000232fee9b6ec801c86e1f141ff744809c0cf58016d82093132f780040e61022),(4,0x636336236136,0x1a07041400035df6e536cdf0f2fa14d840333cbe50725f0e875303e8a7692844fea052db280a),(4,0x366266166066,0x529a36e9b609b8b5c32ef4b6c17712d2d36c04817e9e6cf9ece0017136112050c6c000baba059028b1b002b99c84a),(1,0x666,0x13004a9d06435fc81ea)]),(3741320,[(4,0x300200100000,0x98000da7e9436c12600a8827e1b5092ae409900390c7d1181364c20566c04a1eff64d2b815e321b2),(4,0x210110010600,0x4d021f1bd3936f1c43690d0a0366a6db50b47d0c54a0719ff386da25213a1a),(4,0x120020610310,0x36da11823bf8006c6d0591da6c3e88bf41b266a16301e3692a1465e680c0c27dbdfa),(4,0x30620320220,0xdc0713eed18581c87a9b6c9604ca7c0330b6fd4db7e6c0299e98cdb1b2380517e406e),(4,0x630330230130,0xdb13a85fd074402e399d128436eebbdb800f874b53009f461069180299e8a9b635d7074348003f1a80a),(4,0x360260160060,0x43a969ed8bed91110c30a7ea069b0203dbd8330533f000c61fa6c010358fb21201404d80016b79a),(4,0x201101001660,0x102788f42182a6fc8768862b8526e928134fa5b258c86005535f251bc48c0069bdf96c4a4f21b86),(4,0x111011601301,0x241b07b8136196065380181ea0494046c78001347d16d8000515ec872ef002bb720ea800027efb420003c0fdeb6c03f5e003baefa6),(4,0x21611311211,0x32000dfbdaae04e59e43366dc88c5dccae101a600369f3360002f2f831091900821f8001c4ba32),(4,0x621321221121,0xc4367f00098cfd1501b96100159e38d61b0f1db3a434002913f05901f200d1b660eaf400146fb736d92),(4,0x331231131031,0x136df2c0a94d31108a6db283b3f4333f6a60064efa0936d91a820376f2192),(4,0x261161061631,0x2bc7b00050beefb0c00097be993030bd1b77304d07000ffba79861578003f47bb50d805d1e818e1c786002),(4,0x102002661361,0x3ad33000024cbf6a4151002f62e9e6474542e68f41027c9bd82a46d92db282a),(4,0x12602302202,0x500068fa3e44002ad68c840046d5ee5cf03c3334c4826206883c2f4362c2180025df90923fc014e0f8a),(4,0x612312212112,0x6c0007f7ecd981aab10ec7a1633b0fce609b95eed7c61f94374c4001307ea40449fd92),(4,0x322222122022,0x241b6f8db44c04da60010e3441192081604507066f6da84a6413580210be8208d8a),(4,0x232132032622,0x6c1ad1f27e1b018ef07d9cd80685b02ca73e86e59b0249e9a291bb4db0deafffb3318a1e41bc6),(4,0x162062632332,0xd81e1721cbb00fd7dca44000288f036c6bf2fb62d4a1cdb614b74fa111112a1cf200212),(4,0x3662362262,0x1b6034f18000a4f467bcbbd0e002dcbd3d185006db5421b001f10fe0457dc8f32361b46c21a),(4,0x603303203103,0xdb1360033efba10da8a00060dd0c8809d9ac1e6d08736901a88dab201365ca066),(4,0x313213113013,0x129340074d60001f6e986c01ceb5f2909680361fb8741952f384d0000d8bed236f9fa6c000eaef510dbe6),(4,0x223123023613,0x101609fb026dbb4437c11df401b2417d26e6d4bc94f401181d96d0130421fb02a06c346),(4,0x133033623323,0x2011ab94062302cd09d290e06dd0206d8351b7bd19360802f5682812786001231d8031fde0005f57a29b36),(4,0x63633333233,0x328024ae075310dd2a031a1e4189013f1fa0d360270d191b66348dcec33918913df3b4817b9a2),(4,0x663363263163,0x745d83001043c1430016c3f8aa04997a04c0b5dfd9a6028e7b27a0073e5b088a0d84db8bd066006d57b86),(4,0x306206106006,0x6c04876a0cb6d884d66a47a05f880821f86059b006c3f70987db37b6c6dea5e1e41b6498d4c0198f24026),(4,0x216116016606,0x383633089861caa8d098681c01a76c026dbe49ff4600d24d3d5e5021981e7f3022),(4,0x126026616316,0x18e79346d98cf790ed8883f116d2c1fb730526db63670eade8a4d82a3437b0930546dc812),(4,0x36626326226,0x11800b93eca180b381ef52007bf1a51805585a12250c2d593cd308c6088743e4800aa27b8360019e9f16),(4,0x636336236136,0xa0db0005cbee2b35e62a6dab4c003f5e2e1836002d63780288e6f5f11ba11b68e),(4,0x366266166066,0x41a6ee001db65069a27b26fcc9b60108a6846c03f2f7dd2002d765021b20d56d8067087d072814c053af0001e2fb36),(1,0x666,0x6d800179bec6db56)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(3839624,[]),(3712648,[(4,0x300200100000,0x98329fc0011976016d92441a3544306a037218c875301226d1b9b6db26506104f11de408a3d8d6),(4,0x210110010600,0x46268061079cc0c9009743ec0c5f5700117690a60a14b5940e8b2bd88aa953502440004607c190c004c4f76),(4,0x120020610310,0xc5967004ace84698001a7bc965a71e81541b66a6a8c61b99b8842e6c6d82),(4,0x30620320220,0x731bff95e8b21d7a5a6df8c1b648c00a07db7e6d827077e50311599ec1cd80586f422),(4,0x630330230130,0x1b69e71800b4e3dea481f96e0d82741ba56002c577adb60387b5940ce606457efb194e8c361468e47a01f4836e5b6c16843ae80fe),(4,0x360260160060,0x17f780012c4f911806fde0010b4bdd5024a7a2183d36c43e6d828b97ed10c36c0003e1ff5103c52faa010786e6d92),(4,0x201101001660,0x6082445ef190093f8dfb4d800a1fee88000bbbf94db00a550fd2d8002653fca6d80018efe88c05bf800a07486),(4,0x111011601301,0x46e919ef00d9b4c52020dc5d0098060ee107a690830c004ffed9192346cc6c5a00414bfa2),(4,0x21611311211,0x36c3fa1b8d2d40b449a84a1181bc05e846dbd44004613a0cdb25300578ede0a300a6169e0e),(4,0x621321221121,0x100ecd7bda1869bd3300032de689b6c000b7bf09802b46da0f66d8000841f640070ee854a189403358f402),(4,0x331231131031,0x31cb00636e4216dca6cfcba2f4b436662466e813715edede876611def90831c91d41aa),(4,0x261161061631,0x26cf557f840eb681a981a226d820d9034a36c59b7463347c000b0d792650c98016af58048c00212f46),(4,0x102002661361,0x6dc91bd4c128f60ecd802372f65328040743462d1b15b7ae9c880f1ea7ecd4df2),(4,0x12602302202,0x236d1a35e595e814d97bab66106c01d2fbf71156600001977fd0fdb8001025f69b6da2d808b86c42),(4,0x612312212112,0x62182c0240e66c74b4c00859a2a362d000df745410300012c791951560069a736630600e5be866c93cbc032fabf36),(4,0x322222122022,0xd8006b9ef56053af003374fd22a35c0117b280cc004c1e494362220be87ce44090e63f5021409012),(4,0x232132032622,0x11b6000917d44649b6c02813d843f2d6cc1d320124f33580550e0045ed0136019aff6821b6a267b3477e),(4,0x162062632332,0x19e1779c931440ff419b10eab85a84271937bb0dc21b06b7d4e8e490001b17c986c00b5af36),(4,0x3662362262,0x3f5f40a9db6c09b6000c23ddce1f45ceda013455e4278406cc54034036008897b66e6c0ca9fba364b53721e2),(4,0x603303203103,0xd8001427a1b34adef46e8c3001657b9160000b2700008c7d9302d27d9991aa4691ea9e40e0a5fa19a),(4,0x313213113013,0x4d943140485a7ec477f85ded80b50fb7691b746d850258773ec00c6be430db16),(4,0x223123023613,0x19e5ec01304d6d40536deb6c0b1a7a3932639ec35b0098dde40c9b000324f3750db2364d97a52),(4,0x133033623323,0x1204669e006cb7ed305aeaef73010bb21c2c2c6e8d92100207e9efc6147a604e335068cc5f21ea),(4,0x63633333233,0x6c700d1f646a03b397a18a600779c2c91b341bd82336d8937ac8012d74350c16163dca),(4,0x663363263163,0x1436d891800dfb6118c002aaec19b25f15800203e8346dae8421801a16505a62103c00596d08a3b601ffba19a),(4,0x306206106006,0x1a868002106000140fb2436d99b00e4e9e86c1257400006c5e4cc0ccb6209b0001097fa6d801591e26c8fbae000ca74a6),(4,0x216116016606,0x1b648ab1fa62c284f006522782368300d2b80015dea106db04d8c89ffed8ae13a1aa2965a001424fa2806),(4,0x126026616316,0x23626c3592bc0002a2fca602567dbf26c0c7be7d05300aedb41ae4607a50f72029b608a7dbf4018964ad2016),(4,0x36626326226,0x50001fb5eaa60010e3d14d5b25c0042e7a3d003c17d9a6c0022afb360bca64814cd803c42e430dabe),(4,0x636336236136,0x2805207481c73c000bdd7ea61b2360028dfdd87e1750e3237c8400ab8dbe1e8058f2e826),(4,0x366266166066,0x4771801e2f472723b00db8ed00230daa86c3c937a5b1860107af60930b65e08372c7fda60919ec1a800c3ff86),(1,0x666,0xe2b321b636d83e)]),(3782280,[(4,0x300200100000,0x26c30301ec69b003cfd25c2acf21b3100048bc0f26c846dd3640d802fc4be2f6c06c059404e),(4,0x210110010600,0x18409c9ef50326d5fa60813180018b3a2ac8dea6cfb4d3b189193a03109a205984cf8e836),(4,0x120020610310,0xc0042c7b55b07b23000ba35004c03a7da0036c0d3e2fd0a98eb1d005b6b4000c4d3f6918318fc002acbd4217f300011279a),(4,0x30620320220,0x205fd6c23db00b630f948db030221700069db12f3221b3a8b9e8e9822aad807d8da7399e),(4,0x630330230130,0x2364a6e9200c7bdbbb0d8bcc92005b1fec83240d7b17918003d50fe4131ae836),(4,0x360260160060,0x36f0c89ccfb7a9b6c07bba0024d7b67e60326d0cc01bff00028ad393055278002a0b4c36d906134c6),(4,0x201101001660,0x980a4ce23602b38f62f900f3f900680251f60700ff3418f5e690c373780fc2c5f4a70580d1ba016db16),(4,0x111011601301,0x807017dcadc07dc49d32c07f8a0000c93c0c014b4d29b6046df0004cde421e98054a64314db0005093fd1f43c0123b9ba),(4,0x21611311211,0xdb30014763e834d8003d0fea6c987c1c42317cd0001f8f7290db6ac59fe0005c9f26c0033c7c2),(4,0x621321221121,0x647a3783a1346dba4c22f1d8f2304db7c3444908621839b6d9ab03004637fc501fe),(4,0x331231131031,0x6038cf8002b1fa2083e10efbd4c3443c00413d1182c473f4e0c047777b15b6f6407f9b6770ffb08309a2),(4,0x261161061631,0x1b6e0d806273454816530051cc000617c046d801d39fc203fc8c0056d3f080d77db709b6cdb64b6),(4,0x102002661361,0x46da98600089ffd30085b50642c8f8006f7ec88600dbde0001577fa85003a380ca0069f1b014326ff2),(4,0x12602302202,0x6b0420001443f5840093c398647cc004157f5cc1b273000194f42134e98db8361a07ce7336),(4,0x612312212112,0x61bf7b001ae278136c910dd3c80027fd78310008d478adb62943766d8010ebfda),(4,0x322222122022,0x40db0592437a2060cafaefb40d59b6189d9fdb1eb23762300067bf64c703dbbd9260918c20336d82),(4,0x232132032622,0x10d1aabd02ba1880421dd4118c00b29d082017916102a4000a2bdcadb709b6c9b02c77edb2),(4,0x162062632332,0xc061d6d40467981127334520b46641b0012e6f74d8159f502363c293462918002017f8465f4100a8ae8d6),(4,0x3662362262,0x182c60c00585dce53005cd7fd3880453bf682004c5ce854d8f12ee000b77f429c32837eec09e5600091da3a),(4,0x603303203103,0xa0d836f77a82a18db71bf36d8001517ee63079e000f3f503681bef800593ac109b6290003fbfa5c2720dea),(4,0x313213113013,0x100c30f7fb1751e00029c7c12c6e0555e6cc74274000c9d7db30005b4f9ada079039d07edd6c000a5fda2),(4,0x223123023613,0x18606507936946cd00260203701be3c8142f3e800830e7c5274d70030ab9e082b0c7fdba4e0bc3c5a514003d0e1072),(4,0x133033623323,0x1b6f1401a2bd405230002231e89b00025f7ec980263d2d6c000a21ea9800617a81886002dfd7c2),(4,0x63633333233,0x4db7e9a42538ad0eb000470d60941a174000582ff936db451b6aca1b75b632807e878e),(4,0x663363263163,0xc04fae000953280846dda6d8082b5f41620020cfb366c00977ec446a1d1d5a3b74c01313d8230727b0809e),(4,0x306206106006,0x23003d50f545d2fc2094c80608a3f7c9b6d08fb509ec4fc6c0038371ecd0000c83d16c06e720fa6),(4,0x216116016606,0xda038fc1d40da0db6e8a0da0c143d50002bcfb41e3640005a3fc48d80672d885b6d92),(4,0x126026616316,0x4d8039d8782400e7de0003d4fab860d82c00284f6ccc8d08db066c0115ebc562be7d81a),(4,0x36626326226,0x400188e680218304c4ac3d0ce03d1fb864800241740ac0688b456607eb46682a55a3c6),(4,0x636336236136,0x400057f3dcd81d734b4db66c876b48049e1c0834d1838c0081f9045b6d9286c6d82),(4,0x366266166066,0x6c003defc9816b1b909446021407402001c97c5230118390ccdb0009095e6f20109dc83b6d82),(1,0x666,0x4db224854468ec22)]),(3753608,[]),(3851912,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
set_option maxRecDepth 50000 in
def c10rows : List ExplicitEntry := (((c10g0 ++ c10g1) ++ (c10g2 ++ c10g3)) ++ ((c10g4 ++ c10g5) ++ (c10g6 ++ (c10g7 ++ c10g8))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 19)
    (selected : c10mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0)
    (hrange : 6110010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=9) (cut:=7) (depth:=3)
    (prefMode:=c10pref) (by decide) c10rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c10g0ok c10g1ok) (goodAppend c10g2ok c10g3ok)) (goodAppend (goodAppend c10g4ok c10g5ok) (goodAppend c10g6ok (goodAppend c10g7ok c10g8ok)))) hp hl selected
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
      have hb₁ : 6110010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6110010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6110010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6110010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6110010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6110010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6110010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6110010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6110010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6110010 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using hcount) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H3_R1_H1_R1.H4 := CryptPrime.PacketNew.excluded
