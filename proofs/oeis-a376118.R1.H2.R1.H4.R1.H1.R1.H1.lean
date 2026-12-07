import OMAReductions.R_oeis_a376118_R1_H2_R1_H4_R1_H1_R1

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
def c1pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ ((Nat.ofDigits 10 t) < 2520210))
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
    (hmod : (signature ((Nat.digits 10 p).take 1)).sum % 2 = 0)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 2520210) : p ∈ ([] : List Nat) := by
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

def c2mode (k : ℕ) : Bool := decide (6 ≤ k)
def c2pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ ((Nat.ofDigits 10 t) < 2520210))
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
    (hmod : (signature ((Nat.digits 10 p).take 2)).sum % 2 = 0)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 2520210) : p ∈ ([] : List Nat) := by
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

def c3mode (k : ℕ) : Bool := decide (6 ≤ k)
def c3pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ ((Nat.ofDigits 10 t) < 2520210))
def c3valid := explicitValid trial [] c3mode 3 0
theorem c3good (xs : List ExplicitEntry) (h : xs.all c3valid = true := by
  simp only [List.all_cons,List.all_nil,c3valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c3valid e = true := List.all_eq_true.mp h
abbrev c3g0 : List ExplicitEntry := [(512,[]),(640,[]),(584,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c3g0ok : ∀ e ∈ c3g0, c3valid e = true := c3good c3g0
set_option maxRecDepth 50000 in
def c3rows : List ExplicitEntry := c3g0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c3cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 5)
    (selected : c3mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 3)).sum % 2 = 0)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 2520210) : p ∈ ([] : List Nat) := by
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

def c4mode (k : ℕ) : Bool := decide (6 ≤ k)
def c4pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ ((Nat.ofDigits 10 t) < 2520210))
def c4valid := explicitValid trial [] c4mode 4 0
theorem c4good (xs : List ExplicitEntry) (h : xs.all c4valid = true := by
  simp only [List.all_cons,List.all_nil,c4valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c4valid e = true := List.all_eq_true.mp h
abbrev c4g0 : List ExplicitEntry := [(4096,[]),(4224,[]),(5248,[]),(4616,[]),(5640,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c4g0ok : ∀ e ∈ c4g0, c4valid e = true := c4good c4g0
abbrev c4g1 : List ExplicitEntry := [(4168,[]),(4744,[]),(5768,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c4g1ok : ∀ e ∈ c4g1, c4valid e = true := c4good c4g1
set_option maxRecDepth 50000 in
def c4rows : List ExplicitEntry := (c4g0 ++ c4g1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c4cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 7)
    (selected : c4mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 4)).sum % 2 = 0)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 2520210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=3) (cut:=4) (depth:=0)
    (prefMode:=c4pref) (by decide) c4rows (by decide +kernel) (goodAppend c4g0ok c4g1ok) hp hl selected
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
def c5pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ ((Nat.ofDigits 10 t) < 2520210))
def c5valid := explicitValid trial [] c5mode 5 0
theorem c5good (xs : List ExplicitEntry) (h : xs.all c5valid = true := by
  simp only [List.all_cons,List.all_nil,c5valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c5valid e = true := List.all_eq_true.mp h
abbrev c5g0 : List ExplicitEntry := [(32768,[]),(49152,[]),(46592,[]),(32896,[]),(41088,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g0ok : ∀ e ∈ c5g0, c5valid e = true := c5good c5g0
abbrev c5g1 : List ExplicitEntry := [(49280,[]),(33920,[]),(42112,[]),(50304,[]),(46720,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g1ok : ∀ e ∈ c5g1, c5valid e = true := c5good c5g1
abbrev c5g2 : List ExplicitEntry := [(36872,[]),(33288,[]),(49672,[]),(34312,[]),(50696,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g2ok : ∀ e ∈ c5g2, c5valid e = true := c5good c5g2
abbrev c5g3 : List ExplicitEntry := [(32840,[]),(49224,[]),(37448,[]),(38472,[]),(46664,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g3ok : ∀ e ∈ c5g3, c5valid e = true := c5good c5g3
abbrev c5g4 : List ExplicitEntry := [(37000,[]),(33416,[]),(41608,[]),(49800,[]),(38024,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g4ok : ∀ e ∈ c5g4, c5valid e = true := c5good c5g4
abbrev c5g5 : List ExplicitEntry := [(34440,[]),(42632,[]),(50824,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g5ok : ∀ e ∈ c5g5, c5valid e = true := c5good c5g5
set_option maxRecDepth 50000 in
def c5rows : List ExplicitEntry := ((c5g0 ++ (c5g1 ++ c5g2)) ++ (c5g3 ++ (c5g4 ++ c5g5)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 9)
    (selected : c5mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 5)).sum % 2 = 0)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 2520210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=4) (cut:=5) (depth:=0)
    (prefMode:=c5pref) (by decide) c5rows (by decide +kernel) (goodAppend (goodAppend c5g0ok (goodAppend c5g1ok c5g2ok)) (goodAppend c5g3ok (goodAppend c5g4ok c5g5ok))) hp hl selected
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
def c6pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ ((Nat.ofDigits 10 t) < 2520210))
def c6valid := explicitValid trial [] c6mode 6 0
theorem c6good (xs : List ExplicitEntry) (h : xs.all c6valid = true := by
  simp only [List.all_cons,List.all_nil,c6valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c6valid e = true := List.all_eq_true.mp h
abbrev c6g0 : List ExplicitEntry := [(262144,[]),(278528,[]),(409600,[]),(361984,[]),(427520,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g0ok : ∀ e ∈ c6g0, c6valid e = true := c6good c6g0
abbrev c6g1 : List ExplicitEntry := [(275968,[]),(378368,[]),(443904,[]),(262272,[]),(327808,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g1ok : ∀ e ∈ c6g1, c6valid e = true := c6good c6g1
abbrev c6g2 : List ExplicitEntry := [(270464,[]),(336000,[]),(278656,[]),(344192,[]),(409728,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g2ok : ∀ e ∈ c6g2, c6valid e = true := c6good c6g2
abbrev c6g3 : List ExplicitEntry := [(263296,[]),(328832,[]),(271488,[]),(337024,[]),(279680,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g3ok : ∀ e ∈ c6g3, c6valid e = true := c6good c6g3
abbrev c6g4 : List ExplicitEntry := [(345216,[]),(410752,[]),(362112,[]),(427648,[]),(370304,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g4ok : ∀ e ∈ c6g4, c6valid e = true := c6good c6g4
abbrev c6g5 : List ExplicitEntry := [(435840,[]),(276096,[]),(341632,[]),(378496,[]),(444032,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g5ok : ∀ e ∈ c6g5, c6valid e = true := c6good c6g5
abbrev c6g6 : List ExplicitEntry := [(294920,[]),(425992,[]),(266248,[]),(311304,[]),(442376,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g6ok : ∀ e ∈ c6g6, c6valid e = true := c6good c6g6
abbrev c6g7 : List ExplicitEntry := [(262664,[]),(299528,[]),(430600,[]),(279048,[]),(410120,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g7ok : ∀ e ∈ c6g7, c6valid e = true := c6good c6g7
abbrev c6g8 : List ExplicitEntry := [(263688,[]),(300552,[]),(366088,[]),(431624,[]),(308744,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g8ok : ∀ e ∈ c6g8, c6valid e = true := c6good c6g8
abbrev c6g9 : List ExplicitEntry := [(374280,[]),(439816,[]),(280072,[]),(411144,[]),(262216,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g9ok : ∀ e ∈ c6g9, c6valid e = true := c6good c6g9
abbrev c6g10 : List ExplicitEntry := [(299080,[]),(430152,[]),(278600,[]),(409672,[]),(295496,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g10ok : ∀ e ∈ c6g10, c6valid e = true := c6good c6g10
abbrev c6g11 : List ExplicitEntry := [(426568,[]),(266824,[]),(311880,[]),(442952,[]),(296520,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g11ok : ∀ e ∈ c6g11, c6valid e = true := c6good c6g11
abbrev c6g12 : List ExplicitEntry := [(362056,[]),(427592,[]),(267848,[]),(276040,[]),(312904,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g12ok : ∀ e ∈ c6g12, c6valid e = true := c6good c6g12
abbrev c6g13 : List ExplicitEntry := [(378440,[]),(443976,[]),(295048,[]),(426120,[]),(266376,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g13ok : ∀ e ∈ c6g13, c6valid e = true := c6good c6g13
abbrev c6g14 : List ExplicitEntry := [(331912,[]),(303240,[]),(434312,[]),(311432,[]),(442504,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g14ok : ∀ e ∈ c6g14, c6valid e = true := c6good c6g14
abbrev c6g15 : List ExplicitEntry := [(262792,[]),(328328,[]),(299656,[]),(430728,[]),(270984,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g15ok : ∀ e ∈ c6g15, c6valid e = true := c6good c6g15
abbrev c6g16 : List ExplicitEntry := [(336520,[]),(279176,[]),(344712,[]),(410248,[]),(296072,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g16ok : ∀ e ∈ c6g16, c6valid e = true := c6good c6g16
abbrev c6g17 : List ExplicitEntry := [(427144,[]),(267400,[]),(332936,[]),(304264,[]),(435336,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g17ok : ∀ e ∈ c6g17, c6valid e = true := c6good c6g17
abbrev c6g18 : List ExplicitEntry := [(312456,[]),(443528,[]),(263816,[]),(329352,[]),(300680,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g18ok : ∀ e ∈ c6g18, c6valid e = true := c6good c6g18
abbrev c6g19 : List ExplicitEntry := [(366216,[]),(431752,[]),(272008,[]),(337544,[]),(308872,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g19ok : ∀ e ∈ c6g19, c6valid e = true := c6good c6g19
abbrev c6g20 : List ExplicitEntry := [(374408,[]),(439944,[]),(280200,[]),(345736,[]),(411272,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g20ok : ∀ e ∈ c6g20, c6valid e = true := c6good c6g20
set_option maxRecDepth 50000 in
def c6rows : List ExplicitEntry := ((((c6g0 ++ c6g1) ++ (c6g2 ++ (c6g3 ++ c6g4))) ++ ((c6g5 ++ c6g6) ++ (c6g7 ++ (c6g8 ++ c6g9)))) ++ (((c6g10 ++ c6g11) ++ (c6g12 ++ (c6g13 ++ c6g14))) ++ ((c6g15 ++ (c6g16 ++ c6g17)) ++ (c6g18 ++ (c6g19 ++ c6g20)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 11)
    (selected : c6mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 6)).sum % 2 = 0)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 2520210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=5) (cut:=6) (depth:=0)
    (prefMode:=c6pref) (by decide) c6rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c6g0ok c6g1ok) (goodAppend c6g2ok (goodAppend c6g3ok c6g4ok))) (goodAppend (goodAppend c6g5ok c6g6ok) (goodAppend c6g7ok (goodAppend c6g8ok c6g9ok)))) (goodAppend (goodAppend (goodAppend c6g10ok c6g11ok) (goodAppend c6g12ok (goodAppend c6g13ok c6g14ok))) (goodAppend (goodAppend c6g15ok (goodAppend c6g16ok c6g17ok)) (goodAppend c6g18ok (goodAppend c6g19ok c6g20ok))))) hp hl selected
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
def c7pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ ((Nat.ofDigits 10 t) < 2520210))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(2097152,[]),(2113536,[]),(2244608,[]),(2196992,[]),(2262528,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(2110976,[]),(2213376,[]),(2278912,[]),(2097280,[]),(2621568,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(2162816,[]),(2687104,[]),(2105472,[]),(2629760,[]),(2171008,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(2695296,[]),(2113664,[]),(2637952,[]),(2179200,[]),(2703488,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(2244736,[]),(2769024,[]),(2098304,[]),(2622592,[]),(2163840,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(2688128,[]),(2106496,[]),(2630784,[]),(2172032,[]),(2696320,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(2114688,[]),(2638976,[]),(2180224,[]),(2704512,[]),(2245760,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(2770048,[]),(2197120,[]),(2721408,[]),(2262656,[]),(2786944,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(2205312,[]),(2729600,[]),(2270848,[]),(2111104,[]),(2635392,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List ExplicitEntry := [(2176640,[]),(2700928,[]),(2213504,[]),(2737792,[]),(2279040,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
abbrev c7g10 : List ExplicitEntry := [(2359304,[]),(2129928,[]),(2261000,[]),(2101256,[]),(2396168,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g10ok : ∀ e ∈ c7g10, c7valid e = true := c7good c7g10
abbrev c7g11 : List ExplicitEntry := [(2527240,[]),(2375688,[]),(2146312,[]),(2506760,[]),(2277384,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g11ok : ∀ e ∈ c7g11, c7valid e = true := c7good c7g11
abbrev c7g12 : List ExplicitEntry := [(2097672,[]),(2392584,[]),(2523656,[]),(2363912,[]),(2134536,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g12ok : ∀ e ∈ c7g12, c7valid e = true := c7good c7g12
abbrev c7g13 : List ExplicitEntry := [(2265608,[]),(2114056,[]),(2408968,[]),(2245128,[]),(2540040,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g13ok : ∀ e ∈ c7g13, c7valid e = true := c7good c7g13
abbrev c7g14 : List ExplicitEntry := [(2098696,[]),(2393608,[]),(2459144,[]),(2524680,[]),(2364936,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g14ok : ∀ e ∈ c7g14, c7valid e = true := c7good c7g14
abbrev c7g15 : List ExplicitEntry := [(2135560,[]),(2201096,[]),(2266632,[]),(2373128,[]),(2143752,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g15ok : ∀ e ∈ c7g15, c7valid e = true := c7good c7g15
abbrev c7g16 : List ExplicitEntry := [(2209288,[]),(2274824,[]),(2115080,[]),(2409992,[]),(2475528,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g16ok : ∀ e ∈ c7g16, c7valid e = true := c7good c7g16
abbrev c7g17 : List ExplicitEntry := [(2246152,[]),(2541064,[]),(2097224,[]),(2392136,[]),(2523208,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g17ok : ∀ e ∈ c7g17, c7valid e = true := c7good c7g17
abbrev c7g18 : List ExplicitEntry := [(2363464,[]),(2134088,[]),(2265160,[]),(2113608,[]),(2408520,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g18ok : ∀ e ∈ c7g18, c7valid e = true := c7good c7g18
abbrev c7g19 : List ExplicitEntry := [(2244680,[]),(2539592,[]),(2359880,[]),(2130504,[]),(2261576,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g19ok : ∀ e ∈ c7g19, c7valid e = true := c7good c7g19
abbrev c7g20 : List ExplicitEntry := [(2101832,[]),(2396744,[]),(2527816,[]),(2376264,[]),(2146888,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g20ok : ∀ e ∈ c7g20, c7valid e = true := c7good c7g20
abbrev c7g21 : List ExplicitEntry := [(2507336,[]),(2277960,[]),(2360904,[]),(2131528,[]),(2197064,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g21ok : ∀ e ∈ c7g21, c7valid e = true := c7good c7g21
abbrev c7g22 : List ExplicitEntry := [(2262600,[]),(2102856,[]),(2397768,[]),(2463304,[]),(2528840,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g22ok : ∀ e ∈ c7g22, c7valid e = true := c7good c7g22
abbrev c7g23 : List ExplicitEntry := [(2111048,[]),(2405960,[]),(2471496,[]),(2537032,[]),(2377288,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g23ok : ∀ e ∈ c7g23, c7valid e = true := c7good c7g23
abbrev c7g24 : List ExplicitEntry := [(2147912,[]),(2213448,[]),(2508360,[]),(2278984,[]),(2359432,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g24ok : ∀ e ∈ c7g24, c7valid e = true := c7good c7g24
abbrev c7g25 : List ExplicitEntry := [(2130056,[]),(2654344,[]),(2424968,[]),(2261128,[]),(2785416,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g25ok : ∀ e ∈ c7g25, c7valid e = true := c7good c7g25
abbrev c7g26 : List ExplicitEntry := [(2101384,[]),(2625672,[]),(2396296,[]),(2166920,[]),(2691208,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g26ok : ∀ e ∈ c7g26, c7valid e = true := c7good c7g26
abbrev c7g27 : List ExplicitEntry := [(2527368,[]),(2367624,[]),(2138248,[]),(2662536,[]),(2433160,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g27ok : ∀ e ∈ c7g27, c7valid e = true := c7good c7g27
abbrev c7g28 : List ExplicitEntry := [(2269320,[]),(2375816,[]),(2146440,[]),(2670728,[]),(2441352,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g28ok : ∀ e ∈ c7g28, c7valid e = true := c7good c7g28
abbrev c7g29 : List ExplicitEntry := [(2506888,[]),(2277512,[]),(2097800,[]),(2622088,[]),(2392712,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g29ok : ∀ e ∈ c7g29, c7valid e = true := c7good c7g29
abbrev c7g30 : List ExplicitEntry := [(2163336,[]),(2687624,[]),(2523784,[]),(2364040,[]),(2134664,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g30ok : ∀ e ∈ c7g30, c7valid e = true := c7good c7g30
abbrev c7g31 : List ExplicitEntry := [(2658952,[]),(2429576,[]),(2265736,[]),(2790024,[]),(2105992,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g31ok : ∀ e ∈ c7g31, c7valid e = true := c7good c7g31
abbrev c7g32 : List ExplicitEntry := [(2630280,[]),(2400904,[]),(2171528,[]),(2695816,[]),(2531976,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g32ok : ∀ e ∈ c7g32, c7valid e = true := c7good c7g32
abbrev c7g33 : List ExplicitEntry := [(2114184,[]),(2638472,[]),(2409096,[]),(2179720,[]),(2704008,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g33ok : ∀ e ∈ c7g33, c7valid e = true := c7good c7g33
abbrev c7g34 : List ExplicitEntry := [(2245256,[]),(2769544,[]),(2540168,[]),(2360456,[]),(2131080,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g34ok : ∀ e ∈ c7g34, c7valid e = true := c7good c7g34
abbrev c7g35 : List ExplicitEntry := [(2655368,[]),(2425992,[]),(2262152,[]),(2786440,[]),(2102408,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g35ok : ∀ e ∈ c7g35, c7valid e = true := c7good c7g35
abbrev c7g36 : List ExplicitEntry := [(2626696,[]),(2397320,[]),(2167944,[]),(2692232,[]),(2528392,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g36ok : ∀ e ∈ c7g36, c7valid e = true := c7good c7g36
abbrev c7g37 : List ExplicitEntry := [(2368648,[]),(2139272,[]),(2663560,[]),(2434184,[]),(2270344,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g37ok : ∀ e ∈ c7g37, c7valid e = true := c7good c7g37
abbrev c7g38 : List ExplicitEntry := [(2376840,[]),(2147464,[]),(2671752,[]),(2442376,[]),(2507912,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g38ok : ∀ e ∈ c7g38, c7valid e = true := c7good c7g38
abbrev c7g39 : List ExplicitEntry := [(2278536,[]),(2098824,[]),(2623112,[]),(2393736,[]),(2164360,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g39ok : ∀ e ∈ c7g39, c7valid e = true := c7good c7g39
abbrev c7g40 : List ExplicitEntry := [(2688648,[]),(2459272,[]),(2524808,[]),(2365064,[]),(2135688,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g40ok : ∀ e ∈ c7g40, c7valid e = true := c7good c7g40
abbrev c7g41 : List ExplicitEntry := [(2659976,[]),(2430600,[]),(2201224,[]),(2725512,[]),(2266760,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g41ok : ∀ e ∈ c7g41, c7valid e = true := c7good c7g41
abbrev c7g42 : List ExplicitEntry := [(2791048,[]),(2107016,[]),(2631304,[]),(2401928,[]),(2172552,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g42ok : ∀ e ∈ c7g42, c7valid e = true := c7good c7g42
abbrev c7g43 : List ExplicitEntry := [(2696840,[]),(2467464,[]),(2533000,[]),(2373256,[]),(2143880,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g43ok : ∀ e ∈ c7g43, c7valid e = true := c7good c7g43
abbrev c7g44 : List ExplicitEntry := [(2668168,[]),(2438792,[]),(2209416,[]),(2733704,[]),(2274952,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g44ok : ∀ e ∈ c7g44, c7valid e = true := c7good c7g44
abbrev c7g45 : List ExplicitEntry := [(2115208,[]),(2639496,[]),(2410120,[]),(2180744,[]),(2705032,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g45ok : ∀ e ∈ c7g45, c7valid e = true := c7good c7g45
abbrev c7g46 : List ExplicitEntry := [(2475656,[]),(2246280,[]),(2770568,[]),(2541192,[(1,0x0,0x132810c52)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g46ok : ∀ e ∈ c7g46, c7valid e = true := c7good c7g46
set_option maxRecDepth 50000 in
def c7rows : List ExplicitEntry := (((((c7g0 ++ c7g1) ++ (c7g2 ++ (c7g3 ++ c7g4))) ++ ((c7g5 ++ (c7g6 ++ c7g7)) ++ (c7g8 ++ (c7g9 ++ c7g10)))) ++ (((c7g11 ++ (c7g12 ++ c7g13)) ++ (c7g14 ++ (c7g15 ++ c7g16))) ++ ((c7g17 ++ (c7g18 ++ c7g19)) ++ (c7g20 ++ (c7g21 ++ c7g22))))) ++ ((((c7g23 ++ (c7g24 ++ c7g25)) ++ (c7g26 ++ (c7g27 ++ c7g28))) ++ ((c7g29 ++ (c7g30 ++ c7g31)) ++ (c7g32 ++ (c7g33 ++ c7g34)))) ++ (((c7g35 ++ (c7g36 ++ c7g37)) ++ (c7g38 ++ (c7g39 ++ c7g40))) ++ ((c7g41 ++ (c7g42 ++ c7g43)) ++ (c7g44 ++ (c7g45 ++ c7g46))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 13)
    (selected : c7mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2520210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=6) (cut:=7) (depth:=0)
    (prefMode:=c7pref) (by decide) c7rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend c7g0ok c7g1ok) (goodAppend c7g2ok (goodAppend c7g3ok c7g4ok))) (goodAppend (goodAppend c7g5ok (goodAppend c7g6ok c7g7ok)) (goodAppend c7g8ok (goodAppend c7g9ok c7g10ok)))) (goodAppend (goodAppend (goodAppend c7g11ok (goodAppend c7g12ok c7g13ok)) (goodAppend c7g14ok (goodAppend c7g15ok c7g16ok))) (goodAppend (goodAppend c7g17ok (goodAppend c7g18ok c7g19ok)) (goodAppend c7g20ok (goodAppend c7g21ok c7g22ok))))) (goodAppend (goodAppend (goodAppend (goodAppend c7g23ok (goodAppend c7g24ok c7g25ok)) (goodAppend c7g26ok (goodAppend c7g27ok c7g28ok))) (goodAppend (goodAppend c7g29ok (goodAppend c7g30ok c7g31ok)) (goodAppend c7g32ok (goodAppend c7g33ok c7g34ok)))) (goodAppend (goodAppend (goodAppend c7g35ok (goodAppend c7g36ok c7g37ok)) (goodAppend c7g38ok (goodAppend c7g39ok c7g40ok))) (goodAppend (goodAppend c7g41ok (goodAppend c7g42ok c7g43ok)) (goodAppend c7g44ok (goodAppend c7g45ok c7g46ok)))))) hp hl selected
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
def c8pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ ((Nat.ofDigits 10 t) < 2520210))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(2097152,[]),(2113536,[]),(2244608,[]),(2196992,[]),(2262528,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(2110976,[]),(2213376,[]),(2278912,[]),(2097280,[]),(2621568,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(2162816,[]),(2687104,[]),(2105472,[]),(2629760,[]),(2171008,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(2695296,[]),(2113664,[]),(2637952,[]),(2179200,[]),(2703488,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(2244736,[]),(2769024,[]),(2098304,[]),(2622592,[]),(2163840,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(2688128,[]),(2106496,[]),(2630784,[]),(2172032,[]),(2696320,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(2114688,[]),(2638976,[]),(2180224,[]),(2704512,[]),(2245760,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(2770048,[]),(2197120,[]),(2721408,[]),(2262656,[]),(2786944,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(2205312,[]),(2729600,[]),(2270848,[]),(2111104,[]),(2635392,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List ExplicitEntry := [(2176640,[]),(2700928,[]),(2213504,[]),(2737792,[]),(2279040,[(1,0x7,0x366646fbc008159862)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
abbrev c8g10 : List ExplicitEntry := [(2359304,[]),(2129928,[]),(2261000,[]),(2101256,[]),(2396168,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g10ok : ∀ e ∈ c8g10, c8valid e = true := c8good c8g10
abbrev c8g11 : List ExplicitEntry := [(2527240,[]),(2375688,[]),(2146312,[]),(2506760,[]),(2277384,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g11ok : ∀ e ∈ c8g11, c8valid e = true := c8good c8g11
abbrev c8g12 : List ExplicitEntry := [(2097672,[]),(2392584,[]),(2523656,[]),(2363912,[]),(2134536,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g12ok : ∀ e ∈ c8g12, c8valid e = true := c8good c8g12
abbrev c8g13 : List ExplicitEntry := [(2265608,[]),(2114056,[]),(2408968,[]),(2245128,[]),(2540040,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g13ok : ∀ e ∈ c8g13, c8valid e = true := c8good c8g13
abbrev c8g14 : List ExplicitEntry := [(2098696,[]),(2393608,[]),(2459144,[]),(2524680,[]),(2364936,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g14ok : ∀ e ∈ c8g14, c8valid e = true := c8good c8g14
abbrev c8g15 : List ExplicitEntry := [(2135560,[]),(2201096,[]),(2266632,[]),(2373128,[]),(2143752,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g15ok : ∀ e ∈ c8g15, c8valid e = true := c8good c8g15
abbrev c8g16 : List ExplicitEntry := [(2209288,[]),(2274824,[]),(2115080,[]),(2409992,[]),(2475528,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g16ok : ∀ e ∈ c8g16, c8valid e = true := c8good c8g16
abbrev c8g17 : List ExplicitEntry := [(2246152,[]),(2541064,[(1,0x7,0x35446dfa)]),(2097224,[]),(2392136,[]),(2523208,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g17ok : ∀ e ∈ c8g17, c8valid e = true := c8good c8g17
abbrev c8g18 : List ExplicitEntry := [(2363464,[]),(2134088,[]),(2265160,[]),(2113608,[]),(2408520,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g18ok : ∀ e ∈ c8g18, c8valid e = true := c8good c8g18
abbrev c8g19 : List ExplicitEntry := [(2244680,[]),(2539592,[]),(2359880,[]),(2130504,[]),(2261576,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g19ok : ∀ e ∈ c8g19, c8valid e = true := c8good c8g19
abbrev c8g20 : List ExplicitEntry := [(2101832,[]),(2396744,[]),(2527816,[]),(2376264,[]),(2146888,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g20ok : ∀ e ∈ c8g20, c8valid e = true := c8good c8g20
abbrev c8g21 : List ExplicitEntry := [(2507336,[]),(2277960,[]),(2360904,[]),(2131528,[]),(2197064,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g21ok : ∀ e ∈ c8g21, c8valid e = true := c8good c8g21
abbrev c8g22 : List ExplicitEntry := [(2262600,[]),(2102856,[]),(2397768,[]),(2463304,[]),(2528840,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g22ok : ∀ e ∈ c8g22, c8valid e = true := c8good c8g22
abbrev c8g23 : List ExplicitEntry := [(2111048,[]),(2405960,[]),(2471496,[]),(2537032,[]),(2377288,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g23ok : ∀ e ∈ c8g23, c8valid e = true := c8good c8g23
abbrev c8g24 : List ExplicitEntry := [(2147912,[]),(2213448,[]),(2508360,[]),(2278984,[(1,0x7,0x306e4f7eb06c3d6046)]),(2359432,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g24ok : ∀ e ∈ c8g24, c8valid e = true := c8good c8g24
abbrev c8g25 : List ExplicitEntry := [(2130056,[]),(2654344,[]),(2424968,[]),(2261128,[]),(2785416,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g25ok : ∀ e ∈ c8g25, c8valid e = true := c8good c8g25
abbrev c8g26 : List ExplicitEntry := [(2101384,[]),(2625672,[]),(2396296,[]),(2166920,[]),(2691208,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g26ok : ∀ e ∈ c8g26, c8valid e = true := c8good c8g26
abbrev c8g27 : List ExplicitEntry := [(2527368,[]),(2367624,[]),(2138248,[]),(2662536,[]),(2433160,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g27ok : ∀ e ∈ c8g27, c8valid e = true := c8good c8g27
abbrev c8g28 : List ExplicitEntry := [(2269320,[]),(2375816,[]),(2146440,[]),(2670728,[]),(2441352,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g28ok : ∀ e ∈ c8g28, c8valid e = true := c8good c8g28
abbrev c8g29 : List ExplicitEntry := [(2506888,[]),(2277512,[(1,0x7,0x9b110adf7ae)]),(2097800,[]),(2622088,[]),(2392712,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g29ok : ∀ e ∈ c8g29, c8valid e = true := c8good c8g29
abbrev c8g30 : List ExplicitEntry := [(2163336,[]),(2687624,[]),(2523784,[]),(2364040,[]),(2134664,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g30ok : ∀ e ∈ c8g30, c8valid e = true := c8good c8g30
abbrev c8g31 : List ExplicitEntry := [(2658952,[]),(2429576,[]),(2265736,[]),(2790024,[]),(2105992,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g31ok : ∀ e ∈ c8g31, c8valid e = true := c8good c8g31
abbrev c8g32 : List ExplicitEntry := [(2630280,[]),(2400904,[]),(2171528,[]),(2695816,[]),(2531976,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g32ok : ∀ e ∈ c8g32, c8valid e = true := c8good c8g32
abbrev c8g33 : List ExplicitEntry := [(2114184,[]),(2638472,[]),(2409096,[]),(2179720,[]),(2704008,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g33ok : ∀ e ∈ c8g33, c8valid e = true := c8good c8g33
abbrev c8g34 : List ExplicitEntry := [(2245256,[]),(2769544,[]),(2540168,[(1,0x7,0x19410c3c85c832)]),(2360456,[]),(2131080,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g34ok : ∀ e ∈ c8g34, c8valid e = true := c8good c8g34
abbrev c8g35 : List ExplicitEntry := [(2655368,[]),(2425992,[]),(2262152,[]),(2786440,[]),(2102408,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g35ok : ∀ e ∈ c8g35, c8valid e = true := c8good c8g35
abbrev c8g36 : List ExplicitEntry := [(2626696,[]),(2397320,[]),(2167944,[]),(2692232,[]),(2528392,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g36ok : ∀ e ∈ c8g36, c8valid e = true := c8good c8g36
abbrev c8g37 : List ExplicitEntry := [(2368648,[]),(2139272,[]),(2663560,[]),(2434184,[]),(2270344,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g37ok : ∀ e ∈ c8g37, c8valid e = true := c8good c8g37
abbrev c8g38 : List ExplicitEntry := [(2376840,[]),(2147464,[]),(2671752,[]),(2442376,[]),(2507912,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g38ok : ∀ e ∈ c8g38, c8valid e = true := c8good c8g38
abbrev c8g39 : List ExplicitEntry := [(2278536,[(1,0x7,0xc0172fc9402)]),(2098824,[]),(2623112,[]),(2393736,[]),(2164360,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g39ok : ∀ e ∈ c8g39, c8valid e = true := c8good c8g39
abbrev c8g40 : List ExplicitEntry := [(2688648,[]),(2459272,[]),(2524808,[(1,0x7,0x2808fd594106dc2)]),(2365064,[]),(2135688,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g40ok : ∀ e ∈ c8g40, c8valid e = true := c8good c8g40
abbrev c8g41 : List ExplicitEntry := [(2659976,[]),(2430600,[]),(2201224,[]),(2725512,[]),(2266760,[(1,0x7,0x3c2ec09801b4f906a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g41ok : ∀ e ∈ c8g41, c8valid e = true := c8good c8g41
abbrev c8g42 : List ExplicitEntry := [(2791048,[(1,0x7,0x19438d82)]),(2107016,[]),(2631304,[]),(2401928,[]),(2172552,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g42ok : ∀ e ∈ c8g42, c8valid e = true := c8good c8g42
abbrev c8g43 : List ExplicitEntry := [(2696840,[]),(2467464,[]),(2533000,[(1,0x7,0x8dbd230230ec02)]),(2373256,[]),(2143880,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g43ok : ∀ e ∈ c8g43, c8valid e = true := c8good c8g43
abbrev c8g44 : List ExplicitEntry := [(2668168,[]),(2438792,[]),(2209416,[]),(2733704,[]),(2274952,[(1,0x7,0xdb6846dc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g44ok : ∀ e ∈ c8g44, c8valid e = true := c8good c8g44
abbrev c8g45 : List ExplicitEntry := [(2115208,[(1,0x7,0xb93db4364e6)]),(2639496,[(1,0x7,0x37408918a)]),(2410120,[(1,0x7,0x18e4daa)]),(2180744,[(1,0x7,0xdbf30c77a3a)]),(2705032,[(1,0x7,0xc00d5b639618c3da2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g45ok : ∀ e ∈ c8g45, c8valid e = true := c8good c8g45
abbrev c8g46 : List ExplicitEntry := [(2475656,[(1,0x7,0x4c4a18a)]),(2246280,[(1,0x7,0x361131d8711fa)]),(2770568,[(1,0x7,0x9b7022ad856)]),(2541192,[(4,0x3210,0x3601f4fd9b20ac52eb4686db6e8515edb12f2fd04330905e5078825a),(3,0x754,0x2280992f87474db4892dd05d053e7a152874b212)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g46ok : ∀ e ∈ c8g46, c8valid e = true := c8good c8g46
set_option maxRecDepth 50000 in
def c8rows : List ExplicitEntry := (((((c8g0 ++ c8g1) ++ (c8g2 ++ (c8g3 ++ c8g4))) ++ ((c8g5 ++ (c8g6 ++ c8g7)) ++ (c8g8 ++ (c8g9 ++ c8g10)))) ++ (((c8g11 ++ (c8g12 ++ c8g13)) ++ (c8g14 ++ (c8g15 ++ c8g16))) ++ ((c8g17 ++ (c8g18 ++ c8g19)) ++ (c8g20 ++ (c8g21 ++ c8g22))))) ++ ((((c8g23 ++ (c8g24 ++ c8g25)) ++ (c8g26 ++ (c8g27 ++ c8g28))) ++ ((c8g29 ++ (c8g30 ++ c8g31)) ++ (c8g32 ++ (c8g33 ++ c8g34)))) ++ (((c8g35 ++ (c8g36 ++ c8g37)) ++ (c8g38 ++ (c8g39 ++ c8g40))) ++ ((c8g41 ++ (c8g42 ++ c8g43)) ++ (c8g44 ++ (c8g45 ++ c8g46))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 15)
    (selected : c8mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2520210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=7) (cut:=7) (depth:=1)
    (prefMode:=c8pref) (by decide) c8rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend c8g0ok c8g1ok) (goodAppend c8g2ok (goodAppend c8g3ok c8g4ok))) (goodAppend (goodAppend c8g5ok (goodAppend c8g6ok c8g7ok)) (goodAppend c8g8ok (goodAppend c8g9ok c8g10ok)))) (goodAppend (goodAppend (goodAppend c8g11ok (goodAppend c8g12ok c8g13ok)) (goodAppend c8g14ok (goodAppend c8g15ok c8g16ok))) (goodAppend (goodAppend c8g17ok (goodAppend c8g18ok c8g19ok)) (goodAppend c8g20ok (goodAppend c8g21ok c8g22ok))))) (goodAppend (goodAppend (goodAppend (goodAppend c8g23ok (goodAppend c8g24ok c8g25ok)) (goodAppend c8g26ok (goodAppend c8g27ok c8g28ok))) (goodAppend (goodAppend c8g29ok (goodAppend c8g30ok c8g31ok)) (goodAppend c8g32ok (goodAppend c8g33ok c8g34ok)))) (goodAppend (goodAppend (goodAppend c8g35ok (goodAppend c8g36ok c8g37ok)) (goodAppend c8g38ok (goodAppend c8g39ok c8g40ok))) (goodAppend (goodAppend c8g41ok (goodAppend c8g42ok c8g43ok)) (goodAppend c8g44ok (goodAppend c8g45ok c8g46ok)))))) hp hl selected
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
def c9pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ ((Nat.ofDigits 10 t) < 2520210))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(2097152,[]),(2113536,[]),(2244608,[]),(2196992,[]),(2262528,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(2110976,[]),(2213376,[]),(2278912,[(1,0x87,0x68210526c1933e991ca086)]),(2097280,[]),(2621568,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(2162816,[]),(2687104,[]),(2105472,[]),(2629760,[]),(2171008,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(2695296,[]),(2113664,[]),(2637952,[]),(2179200,[]),(2703488,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(2244736,[]),(2769024,[]),(2098304,[]),(2622592,[]),(2163840,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(2688128,[]),(2106496,[]),(2630784,[]),(2172032,[]),(2696320,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(2114688,[]),(2638976,[]),(2180224,[]),(2704512,[]),(2245760,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(2770048,[]),(2197120,[]),(2721408,[]),(2262656,[(1,0x87,0x28026cfa092ba386)]),(2786944,[(1,0x87,0x36c8b008597e86)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(2205312,[]),(2729600,[]),(2270848,[(1,0x87,0x8b03f115fe02b187b2)]),(2111104,[]),(2635392,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List ExplicitEntry := [(2176640,[]),(2700928,[]),(2213504,[(1,0x87,0x11805180f4360205712)]),(2737792,[(1,0x87,0x180323e331de5f00219ced6)]),(2279040,[(4,0x84838280,0x6c00f0beaed80d8dfbc460c003fef8b300265efc9cdb1732048a77c2084db71fdd419a),(4,0x37270785,0x84d70b6c0454e1ec9b604a163f0236d926db6360dc67818801c8ec0009fbad6c182d5f02),(4,0x87775747,0x18e0f00c047c84517273629b61a4c7ccc40455283e5236d9bcd907cfb0de10d73cb9f9dbb872)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
abbrev c9g10 : List ExplicitEntry := [(2359304,[]),(2129928,[]),(2261000,[]),(2101256,[]),(2396168,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g10ok : ∀ e ∈ c9g10, c9valid e = true := c9good c9g10
abbrev c9g11 : List ExplicitEntry := [(2527240,[]),(2375688,[]),(2146312,[]),(2506760,[]),(2277384,[(1,0x87,0x30b5db0c1840446)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g11ok : ∀ e ∈ c9g11, c9valid e = true := c9good c9g11
abbrev c9g12 : List ExplicitEntry := [(2097672,[]),(2392584,[]),(2523656,[]),(2363912,[]),(2134536,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g12ok : ∀ e ∈ c9g12, c9valid e = true := c9good c9g12
abbrev c9g13 : List ExplicitEntry := [(2265608,[]),(2114056,[]),(2408968,[]),(2245128,[]),(2540040,[(1,0x87,0x206e4731b6c1e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g13ok : ∀ e ∈ c9g13, c9valid e = true := c9good c9g13
abbrev c9g14 : List ExplicitEntry := [(2098696,[]),(2393608,[]),(2459144,[]),(2524680,[(1,0x87,0x6de87aee4000396782)]),(2364936,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g14ok : ∀ e ∈ c9g14, c9valid e = true := c9good c9g14
abbrev c9g15 : List ExplicitEntry := [(2135560,[]),(2201096,[]),(2266632,[(1,0x87,0xdb74c5ae5dae)]),(2373128,[]),(2143752,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g15ok : ∀ e ∈ c9g15, c9valid e = true := c9good c9g15
abbrev c9g16 : List ExplicitEntry := [(2209288,[]),(2274824,[(1,0x87,0xd8037cf9b177389e)]),(2115080,[(1,0x87,0x2039c6e840c1ba)]),(2409992,[(1,0x87,0x4db36086577a)]),(2475528,[(1,0x87,0x10001fef35b62e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g16ok : ∀ e ∈ c9g16, c9valid e = true := c9good c9g16
abbrev c9g17 : List ExplicitEntry := [(2246152,[(1,0x87,0x1b6ed50d82)]),(2541064,[(4,0x84838180,0x81bbe47cc830449936ac1d2987fa7ad83fbfedd120b780521630819a),(4,0x37170785,0x2300078be8981bc600341e245abe000f5df15b6004bde083b9d8706c052cbde26f329c5ce6db2),(4,0x87775747,0xd6144f66c33360d3fda8033429b526115bdca6819927c6207d45a336)]),(2097224,[]),(2392136,[]),(2523208,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g17ok : ∀ e ∈ c9g17, c9valid e = true := c9good c9g17
abbrev c9g18 : List ExplicitEntry := [(2363464,[]),(2134088,[]),(2265160,[]),(2113608,[]),(2408520,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g18ok : ∀ e ∈ c9g18, c9valid e = true := c9good c9g18
abbrev c9g19 : List ExplicitEntry := [(2244680,[]),(2539592,[(1,0x87,0x109a9b00a235046)]),(2359880,[]),(2130504,[]),(2261576,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g19ok : ∀ e ∈ c9g19, c9valid e = true := c9good c9g19
abbrev c9g20 : List ExplicitEntry := [(2101832,[]),(2396744,[]),(2527816,[]),(2376264,[]),(2146888,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g20ok : ∀ e ∈ c9g20, c9valid e = true := c9good c9g20
abbrev c9g21 : List ExplicitEntry := [(2507336,[]),(2277960,[(1,0x87,0xa31904af4e876)]),(2360904,[]),(2131528,[]),(2197064,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g21ok : ∀ e ∈ c9g21, c9valid e = true := c9good c9g21
abbrev c9g22 : List ExplicitEntry := [(2262600,[(1,0x87,0x604c4e8c1c0017cfc2)]),(2102856,[]),(2397768,[]),(2463304,[]),(2528840,[(1,0x87,0x12074191827047432)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g22ok : ∀ e ∈ c9g22, c9valid e = true := c9good c9g22
abbrev c9g23 : List ExplicitEntry := [(2111048,[]),(2405960,[]),(2471496,[]),(2537032,[(1,0x87,0x26d8a0250ff442)]),(2377288,[(1,0x87,0x4db8a10e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g23ok : ∀ e ∈ c9g23, c9valid e = true := c9good c9g23
abbrev c9g24 : List ExplicitEntry := [(2147912,[(1,0x87,0x13666ca0ce)]),(2213448,[(1,0x87,0x9b3107992032)]),(2508360,[(1,0x87,0x8dc1a000690f66)]),(2278984,[(4,0x84838180,0x963040258344d07981b00675f6446d4d98848c0230e9c6177c7907a),(4,0x37170785,0x20898043c6826db7440581e8f266886c01706fc4d80b6cd0dfc809b2dd316406),(4,0x87775747,0xc4da6846c04f7d405a84cd6c446ff4c41036c1f6c0ed2fc81394003e6d04c103ec72)]),(2359432,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g24ok : ∀ e ∈ c9g24, c9valid e = true := c9good c9g24
abbrev c9g25 : List ExplicitEntry := [(2130056,[]),(2654344,[]),(2424968,[]),(2261128,[(1,0x87,0x36c8f3db37a802)]),(2785416,[(1,0x87,0x120dd980212f76)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g25ok : ∀ e ∈ c9g25, c9valid e = true := c9good c9g25
abbrev c9g26 : List ExplicitEntry := [(2101384,[]),(2625672,[]),(2396296,[]),(2166920,[]),(2691208,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g26ok : ∀ e ∈ c9g26, c9valid e = true := c9good c9g26
abbrev c9g27 : List ExplicitEntry := [(2527368,[(1,0x87,0x364e4dfd4041923c00cf4f92)]),(2367624,[]),(2138248,[]),(2662536,[]),(2433160,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g27ok : ∀ e ∈ c9g27, c9valid e = true := c9good c9g27
abbrev c9g28 : List ExplicitEntry := [(2269320,[(1,0x87,0x2850218e7460e)]),(2375816,[(1,0x87,0x620e6d8b60c93005d5a1a)]),(2146440,[(1,0x87,0x2669001086f06)]),(2670728,[(1,0x87,0x100055deca60027bfaa)]),(2441352,[(1,0x87,0x130396fa14db30eeb21b2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g28ok : ∀ e ∈ c9g28, c9valid e = true := c9good c9g28
abbrev c9g29 : List ExplicitEntry := [(2506888,[(1,0x87,0x36d16dda)]),(2277512,[(4,0x84828180,0x12c68d8c838e00decd894a239fac1b05342520c8ccbd5b41e8e84ec288daa),(4,0x27170785,0x21789ec319431502d6190f0b8ff006353d9c80c4d38a0c84ccd0710d01a),(4,0x87775747,0x87a1cf0db7e99c26b9004c0294d1536a6dea2e6f807d473e258fc021e9a4a)]),(2097800,[]),(2622088,[]),(2392712,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g29ok : ∀ e ∈ c9g29, c9valid e = true := c9good c9g29
abbrev c9g30 : List ExplicitEntry := [(2163336,[]),(2687624,[]),(2523784,[(1,0x87,0x23810da2)]),(2364040,[]),(2134664,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g30ok : ∀ e ∈ c9g30, c9valid e = true := c9good c9g30
abbrev c9g31 : List ExplicitEntry := [(2658952,[]),(2429576,[]),(2265736,[(1,0x87,0x2354d15666746a)]),(2790024,[(1,0x87,0x8018f6c1ac32842)]),(2105992,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g31ok : ∀ e ∈ c9g31, c9valid e = true := c9good c9g31
abbrev c9g32 : List ExplicitEntry := [(2630280,[]),(2400904,[]),(2171528,[]),(2695816,[]),(2531976,[(1,0x87,0x1005fa34830927c013f3fca)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g32ok : ∀ e ∈ c9g32, c9valid e = true := c9good c9g32
abbrev c9g33 : List ExplicitEntry := [(2114184,[(1,0x87,0x1364cfbb90d82)]),(2638472,[(1,0x87,0xc7bc82936d8a)]),(2409096,[(1,0x87,0x1306c00058feea376)]),(2179720,[(1,0x87,0xc180a54af922886)]),(2704008,[(1,0x87,0x11507392306ad0eb00a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g33ok : ∀ e ∈ c9g33, c9valid e = true := c9good c9g33
abbrev c9g34 : List ExplicitEntry := [(2245256,[(1,0x87,0xc1ac0e8150daa)]),(2769544,[(1,0x87,0xc69a600a49a40436d82)]),(2540168,[(4,0x84828180,0x6da2db66c81021801eff50b4428249b41d1e8aaefbf11bc44dbb4818b941bb6),(4,0x27170785,0x6088e610391c0dff2e8454d35fd668ab681b2721ca600e95e68969b0092740588aff60042efe2),(4,0x87775747,0x5006d390d16600a90066f3bfa63e24d18a100166fedb06c1721a92000b97d0462e)]),(2360456,[]),(2131080,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g34ok : ∀ e ∈ c9g34, c9valid e = true := c9good c9g34
abbrev c9g35 : List ExplicitEntry := [(2655368,[]),(2425992,[]),(2262152,[(1,0x87,0x18224d41b236d92)]),(2786440,[(1,0x87,0x1a0db1b60e)]),(2102408,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g35ok : ∀ e ∈ c9g35, c9valid e = true := c9good c9g35
abbrev c9g36 : List ExplicitEntry := [(2626696,[]),(2397320,[]),(2167944,[]),(2692232,[]),(2528392,[(1,0x87,0x2047e18a05bb602f0e001126c32)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g36ok : ∀ e ∈ c9g36, c9valid e = true := c9good c9g36
abbrev c9g37 : List ExplicitEntry := [(2368648,[]),(2139272,[]),(2663560,[]),(2434184,[]),(2270344,[(1,0x87,0x1b7c11bb8001f3f9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g37ok : ∀ e ∈ c9g37, c9valid e = true := c9good c9g37
abbrev c9g38 : List ExplicitEntry := [(2376840,[(1,0x87,0x6db6f080971d852)]),(2147464,[(1,0x87,0xdb436daa)]),(2671752,[(1,0x87,0x1436ecd9e98f75036)]),(2442376,[(1,0x87,0x3640b85d04cc02cb6903a)]),(2507912,[(1,0x87,0x1326439334f3c6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g38ok : ∀ e ∈ c9g38, c9valid e = true := c9good c9g38
abbrev c9g39 : List ExplicitEntry := [(2278536,[(4,0x84828180,0x82ac2e6c600e087da90262252e603730e0cf74b6519ef506480605ec04818d7800f5ba12),(4,0x27170785,0x26e88c0933680cd815d85e46db84c02386506304ed7dba349dcd149da4a),(4,0x87775747,0x98022faf24665d00046df86d81ebd7b26dae064800538fbf4db04b030092c3ea4b1a812)]),(2098824,[(1,0x87,0x2c9a61062804eee104a)]),(2623112,[(1,0x87,0xd093173a01340d92)]),(2393736,[(1,0x87,0x18300185fb454316)]),(2164360,[(1,0x87,0x1b6c0cd00a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g39ok : ∀ e ∈ c9g39, c9valid e = true := c9good c9g39
abbrev c9g40 : List ExplicitEntry := [(2688648,[(1,0x87,0x32ae6aa49a1b2b50c6)]),(2459272,[(1,0x87,0x1824768c6c4c64d18a)]),(2524808,[(4,0x83828180,0x36d4200542e41d36dbc188f000fd7ca0fefc0041be05b3c8226c05789fb6d8ef472),(4,0x27170785,0x18bf004d4e8344374e63cd5c00779c610daa80ff1d0990ccc299ed06b9d80a6daa),(4,0x87775737,0x308da79f886c0aed1a6a6db026f5fb0fbac00c57082cc25c7610e843c36dba)]),(2365064,[(1,0x87,0x26044c00fc7c2)]),(2135688,[(1,0x87,0x2285f68d590a9f9076)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g40ok : ∀ e ∈ c9g40, c9valid e = true := c9good c9g40
abbrev c9g41 : List ExplicitEntry := [(2659976,[(1,0x87,0x47d74288dfa)]),(2430600,[(1,0x87,0x241b180837426)]),(2201224,[(1,0x87,0x101fef6c880100b50d6)]),(2725512,[(1,0x87,0x4d8a9fa)]),(2266760,[(4,0x83828180,0x12ab036fe8f0d2bd0e920a9b24601b91ec8a0049dcd140f3dfb6a9192),(4,0x27170785,0x328318262c6a0e986c4c9efb84109b0385b6866d921300de5ec8db6f9e),(4,0x87775737,0x20474d401b6c5c61c34314266f081161b7b00411d8166d898bdebcd9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g41ok : ∀ e ∈ c9g41, c9valid e = true := c9good c9g41
abbrev c9g42 : List ExplicitEntry := [(2791048,[(4,0x83828180,0x4a1cadbf421b2705345b41a90846dca903d601d08b835e55a22),(4,0x27170785,0x8c02047e46db5726dc18aa76c2004c5e7fa0d99b21a035bd0dc436cbd0b9e84db0012dfe2e),(4,0x87775737,0x81c432810cd6c7ac0aa6dd147230657cd740650298b85fc2025844639fa)]),(2107016,[(1,0x87,0x11f87bbe505a)]),(2631304,[(1,0x87,0xdb70a00d03a32)]),(2401928,[(1,0x87,0x34d4db009f5e856)]),(2172552,[(1,0x87,0x1867a3345f3940dd2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g42ok : ∀ e ∈ c9g42, c9valid e = true := c9good c9g42
abbrev c9g43 : List ExplicitEntry := [(2696840,[(1,0x87,0x2cac2015021b5a3a)]),(2467464,[(1,0x87,0xd9a82ba31b7b72f9fa)]),(2533000,[(4,0x83828180,0x11214b28023079a3526c91191b7e9a410d820a73c6),(4,0x27170785,0x26c5a28639b629bb664313327da13807c13a1136db4140daa),(4,0x87775737,0x26d89940d50db606daa6d028119d248d9a0f9f218996026)]),(2373256,[(1,0x87,0x10360d884ee60d6)]),(2143880,[(1,0x87,0x1b11be7b0360c0b43d401e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g43ok : ∀ e ∈ c9g43, c9valid e = true := c9good c9g43
abbrev c9g44 : List ExplicitEntry := [(2668168,[(1,0x87,0x603f0bdb0d81600623d02e)]),(2438792,[(1,0x87,0xc3736003e7f06)]),(2209416,[(1,0x87,0x360133f21240053af76)]),(2733704,[(1,0x87,0xd901c6c47455b60c50a7412)]),(2274952,[(4,0x83828180,0x638c990dc21cf7c01a09d1593611a26da862ff6d56db7820373b00227f9042),(4,0x27170785,0x8600921bf500b8ce9ea6a6c23e2fe40dcc2ed6d112255cf7ccc29ab4632a06a),(4,0x87775737,0x281e1b15a067a024c00b1bf4c60e5a1575d04c11d77bc5436d0c095407aa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g44ok : ∀ e ∈ c9g44, c9valid e = true := c9good c9g44
abbrev c9g45 : List ExplicitEntry := [(2115208,[(4,0x83828180,0x14e7d08410adf6293680f30dea08946bcdaa6068b1d0a23a736d1022bfd8a),(4,0x27170784,0x8dd833fe0004d5e4e1206136a9b6c9d806a26100b30426007b1ec50fa380b679c2),(4,0x87774737,0x28697f7e68ad8040fd0a886c90d7b3cdda572d74284d5ecd360e14ba14d804217ca)]),(2639496,[(4,0x83828180,0xc1607f602035ca3d8b384e99dd08a1b57a86dc9add04c23d7802d3fdb280142df8a),(4,0x27170784,0x31709ed808141156bbd834c259fa598241fbd41d4601b66c6b6db6cc80103fe4e859a12),(4,0x87774737,0x8d44d7d007bbe5053900371fb136c136fcc0bb7edea2b668dc8c07cd33b086)]),(2410120,[(4,0x83828180,0xc1956a0d5a03acd80133ec3b286d44213141bf36db74db60d00dbda12),(4,0x27170784,0x36db35088d36ed6c04326c52740cf723614a7fc8026c014e3e0cc316),(4,0x87774737,0x141911b068f46a1c8a066a29b6044360b7ab36019300d397f260a576c4393711da)]),(2180744,[(4,0x83828180,0x26ad1808aff001bdfd29b005047f06dc336daa6cdd66d1d27668368e),(4,0x27170784,0x602b827d5c820210ec9665a83c536e81035bbd7a0d280374d7204a83212),(4,0x87774737,0x1302c0fa25b03a12ea08875bc206e424fb21a33055da426efdc009ada525cfa836a672fda87a)]),(2705032,[(4,0x83828180,0x147bd4136c035fff36183b37a9b08ac186003740b82f1d82a4dc737a366),(4,0x27170784,0x6c1e20f080d4300b37e40d360099bd8c07e360136df28600927d1303d13f62cd82),(4,0x87774737,0xc011b25b6c8dad4d1ba52239212052183941062)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g45ok : ∀ e ∈ c9g45, c9valid e = true := c9good c9g45
abbrev c9g46 : List ExplicitEntry := [(2475656,[(4,0x83828180,0x32d4ac0064dcc4580993268587326c1c133fbc66da906607d80a),(4,0x27170784,0x50004fdec230be4029b6e3c1761a2db003557b74c3a0e3a1d304da600323ca0f58079da842),(4,0x87774737,0x6dba22ad86d8a998318d3469fefa0666db7cb00710d60d4c07ddf7098a066)]),(2246280,[(4,0x83828180,0x1180a13db336c92d9c864858029b769218f0c01e2e8dc986da2),(4,0x27170784,0x6dab2625d1536ecc101a492765d60236db0654e700b9708283c97a32),(4,0x87774737,0x1a0c806d28009b01706d156c0d079aa040d8f740fd256d800abff172661e43cdcdb5832)]),(2770568,[(4,0x83828180,0x10500b30752f42a614a3c006bbd08b014c3d83086de1b2b0c6e92cc202b7b036dd2),(4,0x27170784,0x60c8664c461b6f1537e00cb5a6a10bfa08947458326c104ee98b6de2),(4,0x87774737,0x40d0fedc61b335944e004abe80c013374266c03a2f78cc013ffba3a7c0641a3aa0d92)]),(2541192,[(4,0x30201000,0x429ed92000800903635e6d8e8e11a6946be2c0ecdb14c4962d4119b16),(4,0x1805040,0x347f40ac08dba12c4cb30022ad194c130b6590e0c11ab79026341e4002e7f36),(4,0x41312111,0x4d8b0b460cd03bdb6c59b022f6c19b6cd3003b0fcd3002a9df0e),(4,0x12028151,0x4171bec29b6da336c0460cdb723a5e7888d8181d01ae),(4,0x52423222,0x306d9edfad802b23daa6dbf4c21bd7b648db9b506956b400311fb120366),(4,0x23130382,0x31e917a18c07adf454db000e27e26c00465f64c0a010d439680a823001fb73d59191743a20c811d852),(4,0x83534333,0x1a04861fa739005da40acdb1312072fc3414d86c34c73d41d6506c1843011fe0455a0a),(4,0x34241404,0x8db7726bb404c92d0d1cdb6c86d9b0c63119a4a6c5a4c668e6c247fbfa056),(4,0x5845444,0x6397803fe6fa5b069b5e94981f269cb662bc974566124f80048efd47237337300f6bd084d29a52),(4,0x45352515,0x647ccc5b67000983f849bc2246e01279ed00b17cd73d4c8ef73b07450001e77a201a8f7b2),(4,0x17078555,0x65b804a9a1860661dcc04842f2313e073948db6ed0804d0f61e8b0006078f32800316ffa),(4,0x57473727,0x3038ff7039f69686ffc01bc69821b54c09a9ed1733c7ab7a3930c01b7fa9e4bf63436),(2,0x8777,0x2004a9d06db7aa1c8a75066db7ce)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g46ok : ∀ e ∈ c9g46, c9valid e = true := c9good c9g46
set_option maxRecDepth 50000 in
def c9rows : List ExplicitEntry := (((((c9g0 ++ c9g1) ++ (c9g2 ++ (c9g3 ++ c9g4))) ++ ((c9g5 ++ (c9g6 ++ c9g7)) ++ (c9g8 ++ (c9g9 ++ c9g10)))) ++ (((c9g11 ++ (c9g12 ++ c9g13)) ++ (c9g14 ++ (c9g15 ++ c9g16))) ++ ((c9g17 ++ (c9g18 ++ c9g19)) ++ (c9g20 ++ (c9g21 ++ c9g22))))) ++ ((((c9g23 ++ (c9g24 ++ c9g25)) ++ (c9g26 ++ (c9g27 ++ c9g28))) ++ ((c9g29 ++ (c9g30 ++ c9g31)) ++ (c9g32 ++ (c9g33 ++ c9g34)))) ++ (((c9g35 ++ (c9g36 ++ c9g37)) ++ (c9g38 ++ (c9g39 ++ c9g40))) ++ ((c9g41 ++ (c9g42 ++ c9g43)) ++ (c9g44 ++ (c9g45 ++ c9g46))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 17)
    (selected : c9mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2520210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=8) (cut:=7) (depth:=2)
    (prefMode:=c9pref) (by decide) c9rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend c9g0ok c9g1ok) (goodAppend c9g2ok (goodAppend c9g3ok c9g4ok))) (goodAppend (goodAppend c9g5ok (goodAppend c9g6ok c9g7ok)) (goodAppend c9g8ok (goodAppend c9g9ok c9g10ok)))) (goodAppend (goodAppend (goodAppend c9g11ok (goodAppend c9g12ok c9g13ok)) (goodAppend c9g14ok (goodAppend c9g15ok c9g16ok))) (goodAppend (goodAppend c9g17ok (goodAppend c9g18ok c9g19ok)) (goodAppend c9g20ok (goodAppend c9g21ok c9g22ok))))) (goodAppend (goodAppend (goodAppend (goodAppend c9g23ok (goodAppend c9g24ok c9g25ok)) (goodAppend c9g26ok (goodAppend c9g27ok c9g28ok))) (goodAppend (goodAppend c9g29ok (goodAppend c9g30ok c9g31ok)) (goodAppend c9g32ok (goodAppend c9g33ok c9g34ok)))) (goodAppend (goodAppend (goodAppend c9g35ok (goodAppend c9g36ok c9g37ok)) (goodAppend c9g38ok (goodAppend c9g39ok c9g40ok))) (goodAppend (goodAppend c9g41ok (goodAppend c9g42ok c9g43ok)) (goodAppend c9g44ok (goodAppend c9g45ok c9g46ok)))))) hp hl selected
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
def c10pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ ((Nat.ofDigits 10 t) < 2520210))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(2097152,[]),(2113536,[]),(2244608,[]),(2196992,[]),(2262528,[(1,0x987,0x6cb48bec3baaa8c028374a6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(2110976,[]),(2213376,[(1,0x987,0x161a05df6a9800013f610008de2)]),(2278912,[(4,0x985984983980,0xc37b39b15a2eb70f000044ffd1115720c0005abe8603161800152bd8524d8000146fd2db206121afa052360000d4ffab6d8a),(4,0x957947937907,0x2820872f69c85aa180079f3e898904fa0000d907fc421fb600004c7f048c8aee075070802c1f6e0d5260cd0c53e4883d828fa0a),(4,0x487387087977,0x26c3391dc0006077a28c877000a51af78936e8c9a9b6cb3f5fa1a41c1e8f569c9b619b69e86ed123e43000cce57b2),(4,0x987887787587,0x100005deabc040007adf14430006b5fc263670a11d313c1a6c0000e27e0820c428ff377902615d0ec859177462)]),(2097280,[]),(2621568,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(2162816,[]),(2687104,[]),(2105472,[]),(2629760,[]),(2171008,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(2695296,[]),(2113664,[(1,0x987,0xd801323b7d5500a86b001187416)]),(2637952,[(1,0x987,0x6c00b3197bb607771800165b9a2)]),(2179200,[(1,0x987,0x4001ddccf50b11d1ae)]),(2703488,[(1,0x987,0xdb6c49b000028e7d2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(2244736,[(1,0x987,0x135cf67000c0bca5915ad60006b8f02)]),(2769024,[(1,0x987,0x2005fbe00043d0f636dba)]),(2098304,[]),(2622592,[]),(2163840,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(2688128,[]),(2106496,[]),(2630784,[]),(2172032,[]),(2696320,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(2114688,[(1,0x987,0x4461a981c001358762d36c3c867bec3a)]),(2638976,[(1,0x987,0xd064c1c81c300eef624c250d7de2)]),(2180224,[(1,0x987,0x4007b9d7e4d302d07f800029eec02)]),(2704512,[(1,0x987,0x3483a68c48a00018eaf56)]),(2245760,[(1,0x987,0x1856ccf0b8131e8000583f8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(2770048,[(1,0x987,0x6c001fae9ec21b66)]),(2197120,[(1,0x987,0xa31cc84031aedfb26)]),(2721408,[(1,0x987,0x18231f604cf28f05b600042cf56)]),(2262656,[(4,0x985983982980,0x3600cb3eec2006797db2640000231f858702782428727e931280e7c6d864e77b06e883ce860906d91ee23be8ce),(4,0x957937927907,0x4647840169deb4db52301108879246c01fd8f4099002dc00017d5f54db78400494f8000549f56),(4,0x387287087977,0x3600288c7eb2abba360cad1b00492d04506f5300545c0007bbd16e8cf8c2f3e5b6d8c18b6efa18a1ae6),(4,0x987887787587,0x1310c7a7b04f89c30103f3688be973706d8044cdf00001bef8246db7e6db600a04e0001997626cbf1a7423623459e56)]),(2786944,[(4,0x985983982980,0x1b6dbd274b68dc26cec7f6c0004187a840461e00039afb441030021acfc191b26c03d577c56c81dbb0c001884d846),(4,0x957937927907,0x36db64fef037a3ec938b11cc1e626003133ff2341b2372790773403a1fb8129b097207b35b000d16f76),(4,0x387287087977,0x7cf983639a833ecc1c8d8dcf36b9de621908224ccdff24801e63db53067fcd14cd7cfbcc9b604d633daa),(4,0x987887787587,0x41b168000aa4fc8db6006d1fdd3c406a9d60fbb00b2b61e311b1d54901cc1cc149e1800a93e9c9a68483002a3f7b2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(2205312,[(1,0x987,0x8d945c835e736dba6)]),(2729600,[(1,0x987,0x23600042ff30a087846aea6)]),(2270848,[(4,0x985983982980,0x6c0010ea7926c02d07b79a6b030b5ef4e60e2c18f45a43e002f42e8583003833be0c82480f615b600f34f4f16),(4,0x957937927907,0x14360697af84db101a1383d8966d80048e0f23600207fb4db66db7ccdb74b602b1327a2),(4,0x387287087977,0x46c0dc3e3ad3d7cf60007773e53191906f68cc18026e57f26c00649a01b6cfd6a219d6c828c86c136d1dcc5eb426),(4,0x987887787587,0xd80420f6ea0164eb0344420106893412009987de8e331e500000122fda84000b4fdbc7c5d06400037cfa8402b44e06)]),(2111104,[(1,0x987,0x2001d379459fa002338f92)]),(2635392,[(1,0x987,0x6d80001447e184102f3a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List ExplicitEntry := [(2176640,[(1,0x987,0x1b580da7c021b5f22)]),(2700928,[(1,0x987,0x30c000187fca6d8a)]),(2213504,[(4,0x984983982980,0x80038860000b5de26c20987fa0cdc807267b6eb014ce6be53601bb8e000130bd821a9fa1b7c91a665f90000166dfc236c7556f8ec02),(4,0x947937927907,0x61c112e2e258582688cd807bf6000665a11b009277004db6450ed1b4fa3d2084c3dbc6),(4,0x387287087977,0x6c0085bdb62832d3bb660ea0653edd640001a1bf1416ff80565e9010c000fc3e1cd013b3b0e8a212404bf782),(4,0x987887787487,0x2376880c7a39edd309287e0002bcde26db0005dcf60940007a6f34c83805aba00027623d12860005d13f69b04977ee7aa)]),(2737792,[(4,0x984983982980,0xe0337ac0125ae837890b873a10c001207b37123b306c123604ddbacf95855e0c866f986013c56bc1ea0c0cf208b436),(4,0x947937927907,0xd8000ccbc8db6000269fd9360346b000c4dcc14506e518000546f7f88cdd55174374c22df84db46662245f2a),(4,0x387287087977,0x40ccd026e0fc9b000e2af966c0020f3d1b600bb1f708403e10362147448026b2bee0ea46619f001306bfa0c1b0d99fd0f92),(4,0x987887787487,0x640005d65fcc80001f87a280f8ff80010a38833ae01cdea0c91c35171bd2647e9003fe7ec36d800014a7da)]),(2279040,[(4,0x940930920900,0x2601e78e36e677402d87457a1d0001132df53602176c7f066db00e1fd7f0db000833fcc506000411f5369f40ef5d387f2),(4,0x380280080950,0xa18f291743a283004ae9cfaa50001703f636d8022c878a39f398019cfff480048a7926d802acd800045dc0cc000813d1e),(4,0x980880580480,0x100c4912ff22100014b0bc91db730002228f550c01424c0004883fd207e6d1980cd33fb54c1fdf056891ff410d8a),(4,0x942932922902,0x34355049b0e1f98095f9c69b01c8a2bc8c2063c8984afc011268d4d8251ef53c4eccbe636316fbf00004cfe4e),(4,0x382282082952,0x863d2e0002f24f8100529dde900396600028ae1589c5e8fd26af46db6c1a3001577b141bef20c6db00086d7ba),(4,0x982882582482,0x31566078000675f5300dce67bb227e41b036c004f0afe94d8005037e9b6dc3305f338001fad1818a193c0028e3daa),(4,0x943933923903,0x61bf20241e0050bc8c4005df91e6b901cf15800241f5a6c00043ffa50c0190c1f4790167f0000dceff36cac0843fdae),(4,0x383283083953,0x6088b3a4985d0c01021fb5460000366f5583419800ff5e143060000258fa35065ba93ce9233b19f0008ab99a6a7d4d800152785e),(4,0x983883583483,0x3049aac00213c7402300040a3dea6d8005f27bb48009f5d8e4103550f78008c8b8190fe60005e7f000076dec9046a7d939647580000ca3782),(4,0x944934924904,0x50c91000131ffa6d801f28f92c301c83da0a30008058f74836c0030f95ecc6180051abd91a24e0b803087f21ea),(4,0x384284084954,0x610834666143645061de97fa189b780b9e574a275e6ccc2a4ba000049bbd166647802db5d0c110c115ec000cff702),(4,0x984884584484,0x3601aeec0004c7b106210e7454c0af6b0006bce43f680325f23ed36d8a506c3d5ba1c6cd43e736dba),(4,0x945935925905,0x6c109d9000055d3fc360005b3fa2600c9381a75e000d53f67311457238000bfd7698792f00659d79a60f421e0001c25fc36dea),(4,0x385285085955,0x8004acfb05372c0ff2e2700747f6e811a7b0000e23faa10008d77f34695c022f732661ba04c003d023df80006effaa),(4,0x985885585485,0x340aedd9dc6180977f00032275a4fbd0000709e6b6600000cffe982bbc0275d86fcd8014fbfdb11801e2dc0001493c1b6da2),(4,0x407307207007,0x182be7f360acbc00acbdb64db0004771e0b28133000bc3d0c998434f6ab600cb5800205762403469c6d8a3e7800beaf2a),(4,0x27907707507,0x1b7660256b6c344d803a1f8000af9f0080c3600be0cd832a0f2811ed8110c38d27250c1f86f1cd5e),(4,0x527427327227,0x6d800302fb3c8dda6db0bb979a01a07e1e3bbdc0000bf7a9901fa8366237098098f8003fdce2573a0003557b66),(4,0x237037927727,0x286d961c4ec0019a95fd29b6002a30f2301a7df4314d849845bf95808be8c0011768691b9a5aa4bf688300059b7ba),(4,0x737537437337,0x46db23204e1e0d8a428be6d0c12afede26c00270cfa50c40000196bcd18a009c001d6d3627b94f72a),(4,0x347247047937,0x1b6db74601d568d14db6c4d80090fdfaa6d800491e00004e1e221823d970bcd9d16677ec5b463f9203800014472a),(4,0x947747547447,0x98014e1fb430748dc0c577b0c0021930000207f94dea506c0742ffccb04e77803b997bfda6deaa1848586f12),(4,0x457357257057,0xa001b3d7c16db6db7a9b0000249f836da29827b6f0002b3de2d8e6bf0053af7ff32836082859d4a0232fb00007f4f26),(4,0x77957757557,0x36066d6001e53b1461e60004faf926db9119230600864bd12825a053ef4b36db646c2f343b446),(4,0x577477377277,0x1180345fdb184c7f40001837ffa6c54996000a2fa1c36c0015a7f06822c7f6d5282d46c9cdd3052f6002d3ee5c10854b00006c5a42),(4,0x287087977777,0xe8648cefd106db000a95f441d56a0ccc0300d800407b02f36012ad93e8d8125b7b566d8001553f82803b47b000426dfb2),(4,0x787587487387,0xc00e9730f7d861ffe0028327b266db6d0db0001053f936db1b001bbaf064000648f24104f005cbe84a),(2,0x987887,0xd8001ecafc1026e138a4e25c0003dff6a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
abbrev c10g10 : List ExplicitEntry := [(2359304,[]),(2129928,[]),(2261000,[(1,0x987,0x5e7cc07d34bc6b03fbed8a)]),(2101256,[]),(2396168,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g10ok : ∀ e ∈ c10g10, c10valid e = true := c10good c10g10
abbrev c10g11 : List ExplicitEntry := [(2527240,[(1,0x987,0x50c02b28bf62000850de2e)]),(2375688,[(1,0x987,0x45db9b63130d79a2)]),(2146312,[(1,0x987,0x6dbc66c0556f878a)]),(2506760,[(1,0x987,0x10c00167cff8a008690ea6)]),(2277384,[(4,0x985984981980,0xda81339680022067cbf0f09f6cb6019947a5340e7cfc000dbf30551a24d89fd62fa4a1b000266faa),(4,0x957947917907,0x26d86244080ba9402ad753ca0dbba1800f176159860c8000d58f44d82a25b04601f8f0003827a2),(4,0x487187087977,0x1436dba1956c86a9b001c6ef036dbf7323136c01565df75382864ded3d0094827ed6),(4,0x987887787587,0x615f77218250344612ea00a6a0fcc6d4a6cd2bcc007427bcc02a8d72b9a60004ffea6992)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g11ok : ∀ e ∈ c10g11, c10valid e = true := c10good c10g11
abbrev c10g12 : List ExplicitEntry := [(2097672,[]),(2392584,[]),(2523656,[(1,0x987,0x2802ddb9b181837c87a)]),(2363912,[]),(2134536,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g12ok : ∀ e ∈ c10g12, c10valid e = true := c10good c10g12
abbrev c10g13 : List ExplicitEntry := [(2265608,[(1,0x987,0x2600896cc2498345ebfb08e)]),(2114056,[(1,0x987,0x3007ddd855054198016af402)]),(2408968,[(1,0x987,0x1cf990d0d42)]),(2245128,[(1,0x987,0x609466002441dc90b3d00b02f70a)]),(2540040,[(4,0x985984981980,0x1418000c24f55b6c0fd5ef426c0bf6e00067fa43d20c00da63f191811e83cf026000a127b46100084fd9299f980028cbf06),(4,0x957947917907,0x6e1732aef4bb60025137c9111db457362aff017271a415746d52766d4ac29bec306),(4,0x487187087977,0x6a190d8886dea42cd1a8a04161328d8c4d83607dc004032ec305ade0075ecfe11aa790db9360d427b04e),(4,0x987887787587,0x807e8f0004f63ea3a35c02ee7ceb4140266ffc000323d20401e7e006dfc88800b504f336d8a3000079ff86c0bfeb4f9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g13ok : ∀ e ∈ c10g13, c10valid e = true := c10good c10g13
abbrev c10g14 : List ExplicitEntry := [(2098696,[(1,0x987,0x36d8047f3ff25b679c75712)]),(2393608,[(1,0x987,0x810314f4780cab08182)]),(2459144,[(1,0x987,0x1010d6af6a4debe)]),(2524680,[(4,0x985983981980,0x1b003333e15774d87ec42774372b6d806a16fe126d8caa08de824180089fe09c131bde6060403e000ff752),(4,0x957937917907,0xc02fee431537ee600cb9ce1bc7801cb3407360066fbfb112ae80011c03e530c893001591da2800b5d800456c20e6),(4,0x387187087977,0x100fa36f590c01fa4efb48c24839c6db6c19b3e92740000de7fc506006d1fc2603e446c6261b626f1a),(4,0x987887787587,0x5aed1b7e61864b000d69decd802cff6e6c0078beae98001923cd2181bbe47d1118f73550d80190702)]),(2364936,[(1,0x987,0x4836c94331db761e2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g14ok : ∀ e ∈ c10g14, c10valid e = true := c10good c10g14
abbrev c10g15 : List ExplicitEntry := [(2135560,[(1,0x987,0x181cbb61f89cd68dc2)]),(2201096,[(1,0x987,0x236ab6c000402f46)]),(2266632,[(4,0x985983981980,0x136c59803f625ec8861a984e12041f6f11010ec13c8e00def6e236001fdf9a),(4,0x957937917907,0x460a1a1fc0c2060606f000785e1736357c68e136db6c928013136059800c55bcd0b51a3349c346dbf6),(4,0x387187087977,0x4d89b288197344c0896f77c90058af0007a6fc1918489a7a51459c80005711f54c101f8011c8fa180b67d82),(4,0x987887787587,0xa06c00185ffb4304a7d7a72173e0270e00040fbd8218003d80f64dbd6c047a8f422143136d82)]),(2373128,[(1,0x987,0x36c0a4ff20f551a8c00805982a)]),(2143752,[(1,0x987,0x36db7e4dfa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g15ok : ∀ e ∈ c10g15, c10valid e = true := c10good c10g15
abbrev c10g16 : List ExplicitEntry := [(2209288,[(1,0x987,0x8001313b944c2623d9a)]),(2274824,[(4,0x985983981980,0x2078be0a925c7d4a0db005be600045a712403d8be684db465417016422bf17407b5fa19252864336180c9b04daf32),(4,0x957937917907,0x98b505c00504eee54000b67c930220e0020870ac3600fbb7fa88035c4731b0055ef6e9b66ff7679839b7ce),(4,0x387187087977,0x1b00e6ccf625800069a3f2a6c381f5f521831636364000798fc588d8f00405b3067360b612300036ae61e9141acabfa02),(4,0x987887787587,0x48000f186f1063d80511c4f9b60002d9f33c1fa83a4410d2ced916904e909add0d81b038e5d1a2)]),(2115080,[(4,0x984983981980,0x201ecbcc16c72bafc819b361b0239f840c25f32abcc0051bcc923103cc3fdca880035a1f8287798a),(4,0x947937917907,0x37811c54e46cd0cd800b4be629b6000e9fdd46c00036cf84a75b0cce070ce77324025cfdf92c0442e0083de76),(4,0x387187087977,0x8d80530e8f130120762920f83108ed36d956b9fa2b936060befec000f62e64c3a2be40d046f5e),(4,0x987887787487,0x506dc994b833f4966d803094af6582229c0028d762536c07c37b0200e27d926c03e33e7b900a4ff12)]),(2409992,[(4,0x984983981980,0x238fb7325c66db6003e8ef441036dbf3011ff62661c1808c53d1ac991b000ff7fa),(4,0x947937917907,0xd80c85574984ccb850a06c50fda398018c25300a6c1faa60da0736c020edcab60019ff92),(4,0x387187087977,0x1458303bf0fd8e367c14f000755de991991cc4d6867d2044d801e1efc846d8a6c006a2be8a0c4a),(4,0x987887787487,0x4836f5675c07ebe40cd1421cc0001c7f82c017efba4c6a49e0000d07cd6029caf6e5880040c75f2b30ec026d39f2)]),(2475528,[(4,0x984983981980,0xa1b6c8d800963d838469cc5b6d31f81800094fd89b046180fe291f758015918c12a890fe659811826ad0000531fa6),(4,0x947937917907,0xd311903c71439a22000833c8db0019a9e0e46d1fdb001c13dbaa1800cffdbad8464a300016673a6),(4,0x387187087977,0x26000e8fe0a70c86c19b789b6736141e76103844327f02420dbd4180867a8f86c62),(4,0x987887787487,0x19598f90fd6dbbdb6c12572df624610a6f3aec3dcc36e8097926a0c8420006d7be8db04a9ca6c0117d7a2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g16ok : ∀ e ∈ c10g16, c10valid e = true := c10good c10g16
abbrev c10g17 : List ExplicitEntry := [(2246152,[(4,0x984983981980,0x10459c5af130690dcd988d8a41b1682b31e000927cc802178cc390c1b002888ff810db2),(4,0x947937917907,0x1b004603e8920004a6f6c8c0005a8fa4c021d78020efc49b00820efd5d100ffc03494218017235fd0c1b0a9916f1a),(4,0x387187087977,0xdb0969adb0490d80dabfafa4db3f0f47ea36d921e0180491e8d0a00069c1e8cd802ef8fa66c024d6c1a),(4,0x987887787487,0x36000224fa36cd40bb43a832418371d068acc3a03cf9d00a7b6006cc75a6dbc362a9680f2a)]),(2541064,[(4,0x940930910900,0x900003487907e66c2bccbb17c002556a0e1e1fde70888a3493788be2e0002dfd099b02719e00033c771b506c5dd01fd82a),(4,0x380180080950,0x64b676906400004a9e2a41b16c5f4b00249723c10360594c084b40006e15eee6d2250000432782),(4,0x980880580480,0x1b6d9130ddecb7b27364f6bd80035b7de880071dd857986d802496fff760a7b600359f8510c846c0186db7b2),(4,0x941931911901,0x61c007d80ff9e6e8786d000a37000204e536db000531f14800157bfc98a249e0015b7d84610c02345d0c46d9ecd600048b9842),(4,0x381181081951,0x199cfe00acc6430230055c97ec88e123e01e07b666a361c69a1b3bbe0017a7f590133741fa9b60dfdedef34d82),(4,0x981881581481,0x1b6c7a525380095cd886610a0c005b2e45b606d79f202c8d859d578460143807f6798d9be70603842fdc2),(4,0x943933913903,0x1097e300709f108db15435008d9c6000601f51b600506feb91b036005803e4c871e80009bbfc08c0039bf16),(4,0x383183083953,0x1361951b3ef50258fc00647c888c000fa8f110db0008c0f7a9430101cfd91b6d730ed4694cdb6c61b03c85800194f32),(4,0x983883583483,0x36c05000132cf57c3000606cfd36c015d79832b0002698799b3c66b002cf9e75b0f4df800a81bbd28386),(4,0x944934914904,0x426b46c96db84c69478011a8e2593b25800685cee3c5f000db3fcd89fe573a6c004a1f75b18f8eee06),(4,0x384184084954,0x103603d0b3a5506dfb2c0214e1ed8b7b1612be3a910de3374923866ba3a600d816c32),(4,0x984884584484,0xc8fc18aec3709418059fee4d800b99fb64630cc5f80d8008b5fed9e1f979c83e5132650dd1c2),(4,0x945935915905,0x26db6e8053c7619a13e960067438cc067de66dc2265bca60eb4bfb34c05f0f6cd22e8c03e1aba1e),(4,0x385185085955,0x6d807fabfe26c00a7b07ea6db000346df08800549f6c936940e743748d00dbf64db14c0113980007e395e),(4,0x985885585485,0x3c32d2f9e86eaf6d8a6038b7ca14c3db74c07dbb0d56c081e6ee4c40db7320204d192),(4,0x407307107007,0x30503cc0da031693ca9a130f672a06387db276c2038f07a1b6c91ba58dc5300124f396),(4,0x17907707507,0x26005eaff06d7aa1b6eb3f6698481cc43c858000be9c29b010d963cc7d9fa37443601dd3e648d0176f218a),(4,0x517417317117,0x3601c64f91b207d754e44db628800059c3f95081d8647a089a2f007d3c0010a395f360007f4fb6d811567e26),(4,0x137037917717,0x236000103f89e795b308253015aae3118579b9ce949ab46d89805b67b348db036d7a),(4,0x737537437337,0x9cac001c277a3000c5a1e278e448d606a8554c0530d4199039a0e0009ee722401e00e832107430012d97a2),(4,0x347147047937,0xa180bdefd22002827bd99911a8223462963ec0001381ef920031ee94c3b6f3932176fb0008cadfae),(4,0x947747547447,0xc04b6cbf621b00356d8c4a1820844f601b74075428fc49b000ff4ff36e052e45e1662d52fb68ecc22),(4,0x457357157057,0x4830004747a1b06230f1a6db3208000115bfd1289d180010fdf2536c939b52ab62b600406750600329a7a2),(4,0x77957757557,0xd3ba0000167f8a20f7c2066a0120f84db06a419be0d893d743830da350c0fc7800474f336c1c4b7cf82),(4,0x577477377177,0x1137980085fed44004c66616982b11d1b576c0d773d854d800a39ee5b6c2ea27f8938779d5b0f92010ab7ed8a),(4,0x187087977777,0xf07cdb1582d960053fd0d2862769b603088bf230690fe7c98511c46d80e150c002c63e06),(4,0x787587487387,0x130015030000cf3f1b0aaa30023f390d931419703bd86035dda83148c004fafa34c0d1186dd9b0cff016c02),(2,0x987887,0x400cf78001dcf4098b0ab0071ff621981741b0003f5fac8c02417b06)]),(2097224,[]),(2392136,[]),(2523208,[(1,0x987,0x1a806aa4f324036db0001727e2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g17ok : ∀ e ∈ c10g17, c10valid e = true := c10good c10g17
abbrev c10g18 : List ExplicitEntry := [(2363464,[]),(2134088,[]),(2265160,[(1,0x987,0x6c232aaf4c7b005c81f82)]),(2113608,[(1,0x987,0x1430b1877608ec0327600067fd81a)]),(2408520,[(1,0x987,0x46dfb6db16)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g18ok : ∀ e ∈ c10g18, c10valid e = true := c10good c10g18
abbrev c10g19 : List ExplicitEntry := [(2244680,[(1,0x987,0x36db8568fcc18a)]),(2539592,[(4,0x985984981980,0xc304975fb01bbfe68ea1b6cd41401283f80317d1031403a8308150a050490a192),(4,0x957947917907,0x3001b6788bb79b54d804904f8b7a0dc8d40d360986f001fed79983775d83a20201c380ca0b5360004faf86),(4,0x487187087977,0x385f36d484b618024470811880332f7845af803ca74222001645e2db6c00f1aff89b6d98e22e7ee),(4,0x987887787587,0x36018cfe862360137e7e2cd90c651a93a484001d177eb27e23000284f9530f40e43e4d8148e57b036)]),(2359880,[]),(2130504,[]),(2261576,[(1,0x987,0x366cfe1ba1180e04ca056)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g19ok : ∀ e ∈ c10g19, c10valid e = true := c10good c10g19
abbrev c10g20 : List ExplicitEntry := [(2101832,[]),(2396744,[]),(2527816,[(1,0x987,0x60eb8d08100a94d18a)]),(2376264,[(1,0x987,0x360022af2497b61422)]),(2146888,[(1,0x987,0xd208edb36)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g20ok : ∀ e ∈ c10g20, c10valid e = true := c10good c10g20
abbrev c10g21 : List ExplicitEntry := [(2507336,[(1,0x987,0x704ea006df2)]),(2277960,[(4,0x985984981980,0x4d202cd8a6c0e6c4482bf15a2246ddb30a7e8f59b6ccd843d87214e),(4,0x957947917907,0xa0f535dc096347acd81f5b0012c73022d41a50d810101b6d8187f43e5b6634b834e6),(4,0x487187087977,0x98087972166e80753c6a04d365086dd471960622107abdb936245b5b414db66a30d465fa72),(4,0x987887787587,0x41356b00a60015dbdd9816a0bd0221b70e46666efa6086db44c17cf4c039b6da2)]),(2360904,[(1,0x987,0x1859cd6c4336de2)]),(2131528,[(1,0x987,0x6c08ef90d8d125a35a1a)]),(2197064,[(1,0x987,0xc3af3ac029625e8ee)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g21ok : ∀ e ∈ c10g21, c10valid e = true := c10good c10g21
abbrev c10g22 : List ExplicitEntry := [(2262600,[(4,0x985983981980,0x36001bc7fa803e8fb2736cbd96fd31608375074712e03027477db093ee876e6db6cc8c07dba84a),(4,0x957937917907,0x88aa97ee869001967503141c3928c30ca1c9400490686a5eec19a),(4,0x387187087977,0xe4c7b386052d9a0b4c2142d34433736e8c14bd3c80b3258400149f42a),(4,0x987887787587,0x36d169070a84026d29d14d011d47612cda1b1bcf5d029b6075a746b6db2)]),(2102856,[(1,0x987,0x600341c002fdf6422003d823f6ee)]),(2397768,[(1,0x987,0xcff610412806)]),(2463304,[(1,0x987,0xdb62b6d82)]),(2528840,[(4,0x985983981980,0x2002cfafa14803aad43136db350b73000b107cb16a34626db68b60c1bc00495d0160d8a),(4,0x957937917907,0x1808bbd82601ce4e5013308c4fd91025a82b32939d19a900007327ea65023017c9a12),(4,0x387187087977,0xd948535a02c28b300362e500a366d189f0c17445002453a01c80866af6cc157dcdf3c306a58fc0361ed0366),(4,0x987887787587,0x431717ffe01774fbe4db7301713dca6d8004417888daaa143b10a1e2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g22ok : ∀ e ∈ c10g22, c10valid e = true := c10good c10g22
abbrev c10g23 : List ExplicitEntry := [(2111048,[(1,0x987,0x1a0058ac004a9f41063066e)]),(2405960,[(1,0x987,0x1a60e004e1d1a52fccbfd62fa02)]),(2471496,[(1,0x987,0xb06d921aefb46)]),(2537032,[(4,0x985983981980,0x6a08725ff602a0103dec1a6c02443d006d41b36d00a2b47608a836d5ca0cca045d852902d845a0a),(4,0x957937917907,0x81e84b90768c6d88fa0e5232e499c811a84490fdb1e6c08d151a026903bcd5601427304a),(4,0x387187087977,0x2188643b906664dc02bd05ed9141b00080ffe44c0c930830f8001a1791b6c002bb7f26db7e604d41e101a),(4,0x987887787587,0x6d8001727e3b006f2c000d7361937426f502f4830c017e9bf11b123002e1f4d6a350fa0688861737a8b877e8b6)]),(2377288,[(4,0x984983981980,0x81e0f60018f6921040507ba6a0a98049da41b2ad55d42936f4c342fdea6d8002e37926dca),(4,0x947937917907,0x1012cfd1db3023cb9d029c0103181fbee104a60612d05b1ac1f2183a6c12226750a5b40e3a41a02),(4,0x387187087977,0x111fb8001af3d0db00116fec5e82ff6bef882178d40521b5a41e621d26d80371f4202004639a832),(4,0x987887787487,0x9b176003adf93188df00133e9421838c1d40d11b27503cfac9a325020bd786a0c6191034f6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g23ok : ∀ e ∈ c10g23, c10valid e = true := c10good c10g23
abbrev c10g24 : List ExplicitEntry := [(2147912,[(4,0x984983981980,0xdb0681bcd3d40fa180221e87cc43c1fb5fa8208e1cdaa6159769e6dd84cfb02b6d9be),(4,0x947937917907,0x982f000f5bec6c412323d34d76d8002497d1b6c140320e41521b480a46c8624f0089fa1a),(4,0x387187087977,0x36013a41faa0f4edd81a8b07be0012affe886dd9b6c120098ce8674d89b9dd69020c72),(4,0x987887787487,0xec3e00641a0b81bb7002cb68a8ec8f3a302057602c60c80ec90e98ed800e4a7b26010b7b230698ad846)]),(2213448,[(4,0x984983981980,0x86dc3b4640007c3fce460070e3d53c35a3230daa6a45157454d8309df74336c0379f42a),(4,0x947937917907,0x635518018be8683396a008e6ced0398013f68091400e19c800d93fb943b0e01b5750833e1c7705a),(4,0x387187087977,0xc1ea074434342f7a02982f6fec4646f129308ab5e40062f5fb90a6db004159fc40209e00109690e),(4,0x987887787487,0x727d20173a3741b5fa6e814c1ac17800725f1283609a4fd926d991b7895593c83460c05e83dd2)]),(2508360,[(4,0x984983981980,0xdb00ffdc80986db15320682c9d1d26d008ee401004f7d1136d80c44fb0f1182036),(4,0x947937917907,0x1b002c69f2b6171fed1d98130da838842d41cb2300d470005c9a852db00072cf548846dda),(4,0x387187087977,0x366e626d830b270106e43861eefcdc29b564769b031afdda21d2),(4,0x987887787487,0x1b6af2519d0c5304c7a35310426001f8d425360560fb04e4016ff80026dbc5ca0c96dd2)]),(2278984,[(4,0x940930910900,0x26e421b6442da2010041d15e080060df208e6b0d4a9fa364430042dbf3320a),(4,0x380180080950,0x39c73236d83d8e6d31086e029fe01156849a877c0b716000ff7208992cdb76),(4,0x980880580480,0xdb93603952e86da024ae821c13d0db666db43039c61039481145a382020fbc802),(4,0x941931911901,0x601d5e8639668ed342790c8190efa2186d8ba604aad016d801427680d9b677f09a4947a),(4,0x381181081951,0xc03695e85080058fef91836db10035e72109200067be8d6c0cf6d0533404ca00059fd0ae),(4,0x981881581481,0x8dbb8c2a50002bcf81a8f4d8089f34912d7462cc02b89f74c81a5ebedc2),(4,0x943933913903,0x40097cda22437688db6c5482d18043b178261fb3c86e4da17820e40d20fe41424a003d81f43a),(4,0x383183083953,0x13089deea0e25f4c027b3c82260c42c101fb66cdb05b01946f464407adf001bdeb02ac15fd7a5a),(4,0x983883583483,0xc30a8bc00b03465b001854f2520c1b57c00109e86d89b6f6a93d7d86dcc022b362936c8e209bb0816b8d1b2),(4,0x944934914904,0x1b6cb600d9bdf2dc80331b0ec308831cc20c4c02caf6a50c02a063d411901f26904287a),(4,0x384184084954,0xc05dbe000f9fe1d307ed5ee854416d29a831b613414da1ad9c01300550bf943b4f00527a0860d9a),(4,0x984884584484,0x26838870343680372a7bd6164f31086e920017d3c1c836e934e76f200982),(4,0x945935915905,0x46db6a464b6609abf685dbd41bd66dbc5b769440b4c0ed11905cc02837416),(4,0x385185085955,0x23583e0071c761df43676f3bf611361529d0a404b1fd0ce47ad1d937898ec69a3624272),(4,0x985885585485,0xa006afa7f032ad40000d77d98317e6c0dbf69810049a2a86c46855b1ccd9a0a76c115af5096),(4,0x407307107007,0xdb03600216ff4c803476cc03d77a193052be6474115b5fa39a6dc24862),(4,0x17907707507,0x213991136f1302a6ef60a9837c9801205e8310db7ce65ebd7dc1b05e2eec02),(4,0x517417317117,0x9060d34af4663dafc005e56a0e9840853df4a2044eb4347d9c874b0b107800204d0c7fa0128fd186c00315f26),(4,0x137037917717,0x102956f60d0c840bdc29b038334d31089ef800356ec018b7ab006156a04b2c04f99400c100a),(4,0x737537437337,0x50d9a21b14db6a46d8001befe336dc9b062e741593cdf00271e964464711f7422),(4,0x347147047937,0x1501943c46c1086d5b007e01f2e6055d7281cac8018f45d1136c1beb4e8568505a),(4,0x947747547447,0xc00425a8223a1380025af9a18319bce3b024d8a6878ec3a15e86032b7681d202b58d8428013ed8002edc2096),(4,0x457357157057,0x600fd7d354dfb28e64003a476c06287ccc1a27a3cc07e3dc336dbbb90289d8f6),(4,0x77957757557,0x81300180b274b4d80157bd0c41c818e45000fd750e23657b27a204261b15b0003fbf16),(4,0x577477377177,0xf6ef36e4dcbe6db76d84d530085bdd2db08ff95d0acc08bb98059ba6),(4,0x187087977777,0x65072a3a0fb1039074cb8a6d20234d0001473e110d80069dee6db948c02687621306d800172faa),(4,0x787587487387,0x1b601dbbbf0b61e2b2e89744c10045b7a392351eb6c39bde66cc40f50dea),(2,0x987887,0x1809c8d3010028de7e981f27b2500887d8a)]),(2359432,[(1,0x987,0x62d9d86009b005bfffd2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g24ok : ∀ e ∈ c10g24, c10valid e = true := c10good c10g24
abbrev c10g25 : List ExplicitEntry := [(2130056,[(1,0x987,0x1b01a17c84a801493da2)]),(2654344,[(1,0x987,0x287e62a6da376)]),(2424968,[(1,0x987,0x713a3210430f80149e8ee)]),(2261128,[(4,0x985982981980,0x2000b14c7a9b0045383d12003e5c7c1b07a97f4c461b789b6f14fcc18d9e8ee),(4,0x957927917907,0x26c0035f7f930808f22a6c0a4d15b4980487686a08e57901191ce98003bcd09cda06687a356df2),(4,0x287187087977,0x639f5e9660ac1f0011fdfeda6d89b6c0b729f2819a64e84bd81985eafa80325c69090c040b1a862),(4,0x987887787587,0x2002be7ee84357ed83110721a90022a03e191184cc6a0421b00531d4298801852e80fb066ed7b86)]),(2785416,[(4,0x985982981980,0xd904c48fb32fbdc0316da406c8c0c5700181ec31b6c11647801ba7db685007b9fdc26d800781ff1b06b809a4a),(4,0x957927917907,0x36c001763fe402cfe40590128fa03140c005647bbcdb6c881dcde844e40fa9874331fde601945f7e2),(4,0x287187087977,0xd3f3054557d00326d9bd86d1e006dfb0a91808141d89460c0b313282d176e80005fd7f98083be1012),(4,0x987887787587,0x10c8016db54f02148d84026d8f94a1e401cdb02eeba4006d80330346736cae792cd05b007e3378a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g25ok : ∀ e ∈ c10g25, c10valid e = true := c10good c10g25
abbrev c10g26 : List ExplicitEntry := [(2101384,[(1,0x987,0x23008796000366d0d400c9be5002)]),(2625672,[(1,0x987,0x2ede40013d9fd5846c78009ece40de)]),(2396296,[(1,0x987,0x1b001b37dbc8070c00c16f42a)]),(2166920,[(1,0x987,0x2019f313feec0bf7992)]),(2691208,[(1,0x987,0xc2001eff1a336d92)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g26ok : ∀ e ∈ c10g26, c10valid e = true := c10good c10g26
abbrev c10g27 : List ExplicitEntry := [(2527368,[(4,0x985982981980,0x2360021c7bd3221ee002edd85650daa601c5a7681930a7ba80000edbe0f390b0d0910db64b62a077412),(4,0x957927917907,0x26d80007dbe465406a84000893f56d8007b5f366de9b6002edfbf446c1c60008ebf79a),(4,0x287187087977,0x69801b6d824680dde001027421c801ca70d847a126030008f7e60048bbc98d436e0db00a86da812),(4,0x987887787587,0x6ceed4f000414d40d23d5900040a3fe920d4c59c340000b33ed0515f4146c1fac9a726d80b80bda08d82)]),(2367624,[(1,0x987,0x46c015ce86c61000c16792)]),(2138248,[(1,0x987,0x2807bf600281c20f44001207792)]),(2662536,[(1,0x987,0x40014cfc0c249f61072)]),(2433160,[(1,0x987,0xde80b6bf5f501200c1b4e6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g27ok : ∀ e ∈ c10g27, c10valid e = true := c10good c10g27
abbrev c10g28 : List ExplicitEntry := [(2269320,[(4,0x985982981980,0x1b030c21ac721e44e68db68cc60f0d905938720c0020df76983a13db3b6c8c1c8e6c10d92),(4,0x957927917907,0x1e63466b60bdb31d435860da991a336db210c65e1e00062fd08a86ddd36561072),(4,0x287187087977,0x86de10175dac06986c91c8291b66c4300022b3e09efc058f90c5366b515a81360483d876),(4,0x987887787587,0x607a36c40234d1ea967e40052fa4141b64905fa6c621050c00b6590d1936eb23ec799a)]),(2375816,[(4,0x984982981980,0x62b73d49fdd000aaabfe6607b3ec0932c0298678cc000d0b430d16d421321e7d2081a006),(4,0x947927917907,0xc06e3f7228009203d60248041cf080094226d901bcdd418c53ffa634089fd81001e2ffaa),(4,0x287187087977,0x4da088361d6c8239cfd435308b93a2980c60e8773291a68000b9fd136d9a218060d6000815a85adb26e913d816),(4,0x987887787487,0x1061a3d1a3b6d822c9e626c1fd2e8acc166fa3ad878815f580de423a1a2ae6d82)]),(2146440,[(4,0x984982981980,0x18012dfee26c1b62ff432690a30a53db24510e006b1d7c4c14af47ca40007fbd04002c6fe2),(4,0x947927917907,0xd89f6192079b6d59b6c4a0505a3b1e9b01577800366f73612ab9b2426b081811b66),(4,0x287187087977,0x6c020575e6d86d1e8d5cb11ba10a5f809401a5a608d0e82309a7f62a41b68809f9f74076),(4,0x987887787487,0x236d590c15c18006fbd04c9bc11826d45f48313600bc63d89b62973cf20001d18f736036d7d9a)]),(2670728,[(4,0x984982981980,0xa1b70e60177ba5336db066c0c941d019b003027dd36d8a601503a204017f6c000ffba12),(4,0x947927917907,0x9c7a62e1684b6e9271e049ad1cc43d9ca02536420146ac00392ea12a190ee6c623d16c72),(4,0x287187087977,0x6d800128f99806ab6a0ae991a2e09366ba29936ed71398009ffe19b0347fda9b60d0319ec7a),(4,0x987887787487,0x18124e1021b688800d17b4e236c55009d85c20510db78a60317d4208c001067b60e)]),(2441352,[(4,0x984982981980,0x9133fb2e6870e4c9ba19236c8d8000f59f0cc06ae60040aec2043c7b02a1bfec01b6c2443cf4803808bf56),(4,0x947927917907,0x1b00ddfc20130ce42380136cf374d9c889d386fb90d83928536d8005ccf64d829d3ed8e10004254f56),(4,0x287187087977,0x46de29aa26804cc81a739000986d4354103dfb78608a8f20093622da4f2036),(4,0x987887787487,0x184a6b800f36f2036a82e7b0309efe8c6600376fbd12074028ae8680c7ce602b8ba3dd82b3fb26db00025dfb22f2ae007a0fa207a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g28ok : ∀ e ∈ c10g28, c10valid e = true := c10good c10g28
abbrev c10g29 : List ExplicitEntry := [(2506888,[(4,0x984982981980,0x18002dfd1c4017bbb075b61723b2e832000234bd1cc0500cea81024001034c20766128fa83c26db26),(4,0x947927917907,0x402ddb4724bd980221ec39898ef20a6c43448c060c41e072041870c86e9b6582c992),(4,0x287187087977,0x1001cc53f4400ceba3bd03e4f0002fd7e2801c2b8418880d6afd0c523364db95c3cabda1a),(4,0x987887787487,0xdb7ca3104bac86ecd804879d044edba1b74c98a600da4fd527ec8c14a5e6a069184e2afa1c2)]),(2277512,[(4,0x940920910900,0x18ed7f315bc07b4c6969b07e1cc0a78e6defa853b7405aee3a822c396ba2de3010643a2071436daa),(4,0x280180080950,0x1bc0b333e8260c53e40536da9afbfba3534daa23fe6c1c3af79be3077400ed55a4a),(4,0x980880580480,0x284f00374fc937af6db682188732e649b000663fc4125fa3a609581d1ca36a0380028e745a),(4,0x941921911901,0xe81b3811caf2086c0fc70002177c5f09aee845b6c5f317d5f3e4860015dfb26023c5ee4c03a67a862),(4,0x281181081951,0x20003f0f14509e00834d101930cdf1b186d800106fda60152ce1041802f18f34db001349eab02e5ba0a),(4,0x981881581481,0x80595edfb360002c0f8444744ee00368bc802c86031c3ad40dc8183b7d40d11b609b0404b01b55c0002d6fd6),(4,0x942922912902,0x1d47000851ff2c7e6dd18001206fd446db6a84fbf6dca6c0640973033b6d89f053a2a41b02b6366a06e),(4,0x282182082952,0x286002f34f9236fb60014d0f766dc05031b3efea0526c0098fdb3e808cd6002d9d31360136ce9610a79da),(4,0x982882582482,0x9fe58014cf5066b6dba4902802607c8ba33d3632442f5003100004c2fc736dd2a1882cf60007cda2a),(4,0x944924914904,0x187660124bd9264df46c6db7ccc0929f6d09800da3fd298008a479242a6f2d18a),(4,0x284184084954,0x907b0004a767ba402c800275d0da1fed7000176fc0c580a9b6dbc5802c73ddb1800231b4e36da2),(4,0x984884584484,0x1b00a5300089f401b36c003e2fa40a98dc4dfd908dd10cc5fb742985a7be6694362cdaa),(4,0x945925915905,0x8601163e886db000332f74218b9806f2f669b6c013eb0fa10d8a69b27b602c6a5fda),(4,0x285185085955,0x2404ed41e530b9ffbae07f9b86055b08208db56040d800757f221a804d803aad044b1a52),(4,0x985885585485,0x6887bf7ec20821ba6db832a5fe0060534672088fdd18d80312adeccc03f0c00bcf4f36432a9b6ba0a),(4,0x407207107007,0xc232d70002536826c3ba0b4844073dfb06467990daa6da82daba81a64c66daf251cd13c29cc005b0fb2),(4,0x17907707507,0x220952cf1a60c3a4c1e8f800e46c2041cfb5007d178ef988a13a003a2ca0464d4c0fc3443034ffb26),(4,0x517417217117,0x303ddc00b674968dda6c83861b3530b866103286c0378fde4a6000214fe0c20f3eedd00e),(4,0x127027917717,0x1a40cd83e1c7e4088200b72f6c47c13c00b49e42544c6c00b03a03e6c02aece400d815d1f90a6),(4,0x727527427227,0x181b83ed16a11118001a3fde08d8a65b686001a5ba01612c7b6c1100468761062e0f7c0001fef86),(4,0x247147047927,0x8c9aa332828c0533e824d81b145b0c4db24430d122d4388c00102bf48a0d80044ebec600db9f4f6),(4,0x947747547447,0x36da2800792f8736d4b60e4336d805d1edb3286e460c0871e000b6fd0883f0d14c043f680e),(4,0x457257157057,0xdc16d38e984c001c7fbd4db16afd7c2074db436000e9cfe4db00128fa1b6dca),(4,0x77957757557,0x21b9761101d21330419a300080fa698f38bb14cd83f80e9063609f23404c30419e00797ffb360b57a3d6),(4,0x577477277177,0x360017abf56c01869fe5368c5352f7a1b05c587442612da340230001aef9a4c02c1f21d3e),(4,0x187087977777,0x1802087200e3e9b60022ec860d36da32201b17a8426a026867d10b7b355b71f3f46703b02d60f80c5f90e6),(4,0x787587487287,0x6d8001747993000ca4fe4402c6fb64613b87417f04016cbc80cc6d5f46d19b6eb6dc2),(2,0x987887,0x26dd29c3f886c50108db96)]),(2097800,[(1,0x987,0xf5b980023fdfd26da2)]),(2622088,[(1,0x987,0x1b00131fd886c000160792)]),(2392712,[(1,0x987,0x823d2c00320f20ad0ce330d6d03a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g29ok : ∀ e ∈ c10g29, c10valid e = true := c10good c10g29
abbrev c10g30 : List ExplicitEntry := [(2163336,[(1,0x987,0x1b002483c09ba6)]),(2687624,[(1,0x987,0x61675840a6dca)]),(2523784,[(4,0x985982981980,0x12f2e00869a4a815126100a6d36228005cbdd04ca5bc0293d3067b6012f74324c90e0d1d8436d82),(4,0x957927917907,0x240e6002cb7fe4c248f20001e5ff1730b629cc5a1b603ba473f52306d2b3a2cca5ade7c840004debde1b6c0efcc3c872),(4,0x287187087977,0x58e70169421f28594ba3648064c1ed8a1b247da1a200008eff88573e0006cdf29ba012bd3d0d9816f7dba),(4,0x987887787587,0x330000294fe58271c27b3490042d861009b7e991b4360286af2024c021774532852)]),(2364040,[(1,0x987,0x50612b935ea1830da2)]),(2134664,[(1,0x987,0x50d89436d1e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g30ok : ∀ e ∈ c10g30, c10valid e = true := c10good c10g30
abbrev c10g31 : List ExplicitEntry := [(2658952,[(1,0x987,0xc9bfa849008e600ec69e0e)]),(2429576,[(1,0x987,0x118009cd792993025ec62)]),(2265736,[(4,0x985982981980,0xc0ca23c0002caf8222ba1bb4d80362f666c34b21390c48009a3f89b6ed186ce758d4d410d8e4ac6c52),(4,0x957927917907,0x1b37223003d02d60358137bec0fd10d806f06bfee506e945abce8044202885b4d090de7b0a980ed11a52),(4,0x287187087977,0x8055f8c00072bd0cdb76a6051d7800064af15836ff0084773f136c0a000607ebf13076e33060040db2),(4,0x987887787587,0x60611c8353058ab800227e824dc03abab600d3a490016dfa1b250e03f52ad8110de2)]),(2790024,[(4,0x985982981980,0x15cb00f9b60c807c05d099871178007dbe4b0b7f3ff689a028e71b4009ceb9fa3e4964394c0035a778a),(4,0x957927917907,0x11b930263f3c446c00e005f640163cbfd11d101fa4022b21e66989cc8d1b9b6e1e),(4,0x287187087977,0x3e9e8001ca3e0b16936a1e9b86afac6e8a90c01e4b0002d9d8d69901afbbd608641b5610de22dfd0017c4ef06),(4,0x987887787587,0x2000577ed846c0a86b3414431597b61b96c5d6da3a65070c86c0c89e6903be61016c007a1ca04360fdfe7402)]),(2105992,[(1,0x987,0xabdcc04082d29c430001547ba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g31ok : ∀ e ∈ c10g31, c10valid e = true := c10good c10g31
abbrev c10g32 : List ExplicitEntry := [(2630280,[(1,0x987,0x61cf13466db43d8b3001835a4a)]),(2400904,[(1,0x987,0xdb600596c00032df06db10036f6c62)]),(2171528,[(1,0x987,0x9ab46ca2aab9a126afb57000851da0b6)]),(2695816,[(1,0x987,0x40440703ccc077edf7ee)]),(2531976,[(4,0x985982981980,0x28005d5ff550004943c13646a6d682a2b640011239e6f20507bfd91b6000d5be9d30000eafe0c3002d5e00027fe886),(4,0x957927917907,0xdd0c4217fd38c0142df95461b1b58002335a39b0147967c39942d21b709b6ecd94109c00138f9006),(4,0x287187087977,0x200c659e465db00c8ae729b23280037df346c5a3a36c00cab454db0ed6be00021c69430d874d16dd09e),(4,0x987887787587,0xd801687fb218bfd80196b683d05eed1f9b50dd50dbe11bb98059b6c5eba79a0b236daa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g32ok : ∀ e ∈ c10g32, c10valid e = true := c10good c10g32
abbrev c10g33 : List ExplicitEntry := [(2114184,[(4,0x984982981980,0x8028c69835f7901a585bec1a6db04c03cc7b15b5a443b00c815b5600c16e80940045d9e40e200fd1eda2),(4,0x947927917907,0x6000551e2d1c3a18048db66b6dd3363e697dc11b6c008b91f2c9b230119a4fa2),(4,0x287187087977,0xdbb204b46c510db327fd18051763e4f88d121b0022fe000131fdb50e02fccdd216db26),(4,0x987887787487,0x303e1e8636005a8f34a03addc00776ec01b0097bb61d91b0483000887c140513600146ec7aa1ba)]),(2638472,[(4,0x984982981980,0x2b7fc01bc74134d9307b9fc0004e3fd287007dd0f21e327d701d23696d8561cc00291b60de301460e00035cf93742198a746a),(4,0x947927917907,0x455c0178aed061b484a6b11bc008b973020010e68f94c084a74a102c004d1883913d1ca410d1ea),(4,0x287187087977,0x1b6003f47a99180015e3e136de1b0002abbf09009d7f0001957f1b6e9802c7f6c0b7ce0004e47d2),(4,0x987887787487,0xc313e8ee100a6a3af980018c1a338c3373648c86d948042cc00cf39eb360000c3fc94085d3a3f309a06006ab6c52)]),(2409096,[(4,0x984982981980,0x2600aeacbdd0002c57e34db82836040c9e84db6c00ba3d8216887619b141b02fb433f0243b98011aa7aa),(4,0x947927917907,0x360d58a7760c200284d01c8db6085d2d73073600384ff07eba00004d6f0621b6a10dbd6),(4,0x287187087977,0x46000b97fd60a85c004bda84391a02f1fa35d31227a7b06543b14e3ec001ce3dda30fc8626d92),(4,0x987887787487,0xdb0203bd5f46db628e8d476169b008e3bd11b6db566b0936c1ba470001ae741a4c160da0c0062fd05e)]),(2179720,[(4,0x984982981980,0x30253ebf662dc3281ca8394ba1f080458ec3f4db0023e60001f4f80f9b700c4432829236c1c8947e9c803174c2016),(4,0x947927917907,0x1b0003607b3a1b0001127b04db25b6c91ba2d0004d887f280d816000b7ba23236db3588c543dda),(4,0x287187087977,0x1007a860016b68d5c013fb000455a1a6db7e0bcf9b56241443ed20a342f07fc0008dbc80336c003cb9f5368700ffa5a),(4,0x987887787487,0x1401c62ca0276c005fbef988daac22bef729b02e8563d0db003796105a6c18cff76608f339ca)]),(2704008,[(4,0x984982981980,0x430584bbd01155d39eb1ddb4004ecf6626db800329f14c2273e410d01037c9d3f424d8027321f85839c6d042),(4,0x947927917907,0x2801f4be00011ffab30043fed19b420c016c52db74db7c30006dbd435886c0218ffd88618febc4e8b6),(4,0x287187087977,0x18025f78003eee8c6c003e87b31021a3b360cbaff608f178a02b0c9d7b0031cb1e89b0218a89e44001150792),(4,0x987887787487,0x1b6fca0c9ae67433986597db606d1283d65d2d36ac3b580014eba18c0925b0daa40cbcc0097b080068000c49fba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g33ok : ∀ e ∈ c10g33, c10valid e = true := c10good c10g33
abbrev c10g34 : List ExplicitEntry := [(2245256,[(4,0x984982981980,0x4640b83c82adb66cc2e7f6060172e8cd2016f7db6c6c0207b7cdce8447ca83081520c5ede2bd812),(4,0x947927917907,0xc0042de7604b669df6002fe7b04e46d91b010e6ef15b6003a3fbfcc0b93e001b27fb4d91458ce60dd2),(4,0x287187087977,0x83477e6c9208d9a771e60fd980971800617a28332e709815cbc0008f27b98073ef00035ddf2c32e6a0d888003fdedb46),(4,0x987887787487,0x4000317f8280f755ef98a175024a79f80b9f0008d3a19b11800419f8b615bb8b414400779841ece80c006d5a782)]),(2769544,[(4,0x984982981980,0x21b4809b6d94c0dff2f76bc6aec7d02930140405e6e8dbc05d51f4c7304e040430f801a0ec5a),(4,0x947927917907,0x258d388339800161bf6cc0109fb6e56c01c2dedfa6c01468791418f7884307d86ad298360744a),(4,0x287187087977,0x4600253fabb2364c0212ad8a362d3fa7424d8be27073f30bcd3001271c84b360288cbf93a0604cb0003917416),(4,0x987887787487,0x20142b5940490d83acdfa3d305cf80284d40120c0033db7b2a03a8fe40c600386f8000ddba029b704d92)]),(2540168,[(4,0x940920910900,0x36dc286e110014b19f060c23906098126ba0d4360010c1e2936e4d895c9392042),(4,0x280180080950,0x4c0015247929236ee0001db7ecb60025ef9214680004c1fedcd8257db3400364069546c0a608cf750a26d92),(4,0x980880580480,0x2618807b9d60834cd186c4436e5882d0dba00020dbfbb9806c6f629b01994ff686db06),(4,0x941921911901,0xdb6a6c021936a149b6d847c6b7d04506dbc4c042e7db2302fdc2096236d96d8004aff16),(4,0x281181081951,0x4c00407fbb2007cbc3d1623eb0053fc87cca8d78023efa3273601c4fba36c000920f54c582743000266ffa28180163e7e2),(4,0x981881581481,0x3602a83f4b68d8001f14fb723600746fb646d800b2bcd10101fc0058af46a001b47800084b0815ea1e1d5760f0db02348fb66),(4,0x942922912902,0x20808fc872d364c2042b57d19b6c00f16f8a6c039f2d21b068fc01313983d236c1db26a),(4,0x282182082952,0x18309780042ffb4c012a68ae6c07c0af080ca0c207fc00315f6cd207dcf9c1b60029a17c9e9d8066563fa2041b6daa),(4,0x982882582482,0xdb6e1b6d53601b2c5d0ac882595c1ea0ae9b6c18c35fa0754a1a3609b000366f810e7b0db2),(4,0x944924914904,0xa008ebb680051cd00052b6f86b020f7740b30c00b309f29819127bf401d474025070630618f004e08fc2),(4,0x284184084954,0x36720ced0d2f868dba30c002a73f460234f680910c02afc2f76600190079a6c05a7a2886c000b27fca),(4,0x984884584484,0xd8058597b45b00274c9e2cd8003fbea6da60c6b41d83c6d84903e001430f608ef321800046ef536c00058f7a2),(4,0x945925915905,0x8000509f4da8852014686000fc6c61200010d7f45928d7d0040047f3e59180425ec155dcc002497ba),(4,0x285185085955,0x400f9cf6e6006d38a03308000eb95fa11b2e49fc0037cdf44b003fc2002c67a08db6a9b6db9b6d92),(4,0x985885585485,0x1a05c006df0be820002a8f0736000ce0fe1b00b94fb024c05a3c002d6e8c2010babdcbc5043d801e973e0cdb86),(4,0x407207107007,0x1a81bb0013ae90c8c278e968e9881edf6ec288b003c6d19987e9dccd09a7fb1623f2e6bc01956c62),(4,0x17907707507,0x36c00c685ee6db62e6c0ac18014934f646d8231a4d3e02c46b07a1206a0002a17bd15e701577386),(4,0x517417217117,0x6c14e2dc83b236c130af57a40800dc4bfa39b031b37442800b88fd59b0009cff739a5c985a86a),(4,0x127027917717,0x661c1d01d94768d1bf4c6c9b21909b1cc4fd1188002c8f836006363467306bbe00198c3c4ca02c38f9a7a),(4,0x727527427227,0xc0a35e872850626d9713bfc83c70a074669437040a7580216d40130da8a005d1097da),(4,0x247147047927,0xd8281b7a1c9b1621807edc819b6db6e53a0a6d1390689b15c79000043afd923355cad299b0003eefd2),(4,0x947747547447,0x1b0115c2bf9b63a9adc000518d824db2a630d1b62311438e80a430a6069c6c0246ddea9b0090afe068da3e91f44a),(4,0x457257157057,0x23071fb800512fa0c10340cb6e91a0240fa3012524f154125cfc003c92d25c595e00e3fe820d800445eed301339e90436d80039c7a2),(4,0x77957757557,0x3600469e84086db0736c4a0db7087297b6c530006e77f2e4db626607dd6da7436),(4,0x577477277177,0x60356f600010bfcc466f3c4d81bbf84040818083ffb6088c3e58bd149007b1ac20b4d81bcb60cc1002),(4,0x187087977777,0x2011171a33cd86911741447a90d8006cfdec90700000dc1f728600049c783350e900055c7dc2),(4,0x787587487287,0x10000c1bd92d80737fdb336d800051beea180037fafb513f6d800b03b0c6270f00807c000434d2936c011367c9810670040ad806),(2,0x987887,0x26d8000794f528104b84c6c2a206b16c003ea34b34239c75d08e)]),(2360456,[(1,0x987,0xc18102aecc02209a12)]),(2131080,[(1,0x987,0xc3c83d439d839838005bfa82a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g34ok : ∀ e ∈ c10g34, c10valid e = true := c10good c10g34
abbrev c10g35 : List ExplicitEntry := [(2655368,[(1,0x987,0x18807d000d14978900379b7d2)]),(2425992,[(1,0x987,0xdbf310c1f982)]),(2262152,[(4,0x985982981980,0x2180354f281190db7a888979074da2403bcda0136ca0a8449cdb65a0f5fc3486),(4,0x957927917907,0x4dbb1811fcf800a2cc501510db836db70db035d369630ed9819d6d3962501d8c6),(4,0x287187087977,0xc8d528c7436e9835a6a0c9687737b0006d976029402563e001e32d40160695e42523dfc206d48021fb8000779a72),(4,0x987887787587,0x1b01b66d4019a3be8d9280ca70022ed2983046a00ca1b68b6dbf48523800aa1f6e1197982)]),(2786440,[(4,0x985982981980,0x3f3bb0e4d16b87fa39b71a89f3a19b6db39b6dd283788f87a181b91aec008000ceb7b2),(4,0x957927917907,0xc5107b83b36db64c545f3466d527ef601008d05401d921fbf730156633c4db069159da3a),(4,0x287187087977,0x36129d4ec3636c015077c530e4be00281d8526d8298000324f36d801228df349b93096fe41ba),(4,0x987887787587,0xc12e7f418a46a700420e6698095cf60d80bb98003dad1530be09ce1cdef814879a4262e47506cd6c0d0b6182)]),(2102408,[(1,0x987,0x300f77d01366e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g35ok : ∀ e ∈ c10g35, c10valid e = true := c10good c10g35
abbrev c10g36 : List ExplicitEntry := [(2626696,[(1,0x987,0x308286002bb694081084707472)]),(2397320,[(1,0x987,0x115734300a5fdca)]),(2167944,[(1,0x987,0x1b0042eea0e1127806da3d82)]),(2692232,[(1,0x987,0xab3c866a49c800f90600016aec2a)]),(2528392,[(4,0x985982981980,0x98002547f93780c869d8866c02073d8b407355c000e21d0a8436e8e082682e90ce0692b650398056f9c2006),(4,0x957927917907,0x4669b64d376814c3001aee849b0026a8f5646ee2a839024c003a1f82),(4,0x287187087977,0x1808a79d026c04c7efdc9bc3d8e58c009539c81a6db6a3d80e42136df91b000201be2e),(4,0x987887787587,0x1b980169c27469180090ef466db351b6f182000350f00008d3446d80e51e8d4549d80590350d5b000a4ffaa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g36ok : ∀ e ∈ c10g36, c10valid e = true := c10good c10g36
abbrev c10g37 : List ExplicitEntry := [(2368648,[(1,0x987,0x6c2679e78a03d360062ba52)]),(2139272,[(1,0x987,0x347fd1eb42ed00fc5c5782)]),(2663560,[(1,0x987,0x1b01b2d79e861377d4182)]),(2434184,[(1,0x987,0xd82e64e833600179feae)]),(2270344,[(4,0x985982981980,0x60d558009d747236e126db35a1554ec0015de9e8810ef76088c372a601f9d9410ccdc79b76),(4,0x957927917907,0xc7fe8dc340931fa1a60839f64b6c0d3b4f206cd964c3800d8330810c1b160094740661b53f903120db16),(4,0x287187087977,0x2767b6e9f3182fea0e18c181302f74231e02c4d2512000d3b53ed21b01a43000d477037086d98500034f0bdd2),(4,0x987887787587,0x37600d4dc69004060018b5faa6083824002c81e8c4980074b7fab64b4400dd7df010c4c8f49a32)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g37ok : ∀ e ∈ c10g37, c10valid e = true := c10good c10g37
abbrev c10g38 : List ExplicitEntry := [(2376840,[(4,0x984982981980,0x80301e94613053dc32881ba6b9b396fdfa0936023916fa3383547217c0014cfd44bf321ba),(4,0x947927917907,0xdb396aaf3b02d0dbb4c008b4f1118246db6a4fd9926801f65b608c009abdaa),(4,0x287187087977,0x6cbbaaf0003bf34c4430681ee500a76028e78ca0c48502867d668f59b00e9bed960d8042a43ed26268c51840ee6dd2),(4,0x987887787487,0x4014afdb62edb64d3638000df75036306c01399dfda6a1839b6c7ab99ea18988ea0000860f66e50081afb0c624f2f000531f96)]),(2147464,[(4,0x984982981980,0xc1eb300311e43936f50901144af807747240e97c0267367ca8d88a580064da6b0805270d1dd55e4376),(4,0x947927917907,0xc03a5686e18ebef12633019c74912150c2d1823e1c0623cc00069f78260c1018001c3ba0d2d9ca000fe7b50923600047d78a),(4,0x287187087977,0x400332f629b6e9360581c0048ee408504046358d158c43fa49e7c9800e4fc0001757dab074404bdd800493da32),(4,0x987887787487,0x10d8b9b64c182fec788605736001197a01301220d870f93807d203fbb9b005e0b0c0d084039c89a52)]),(2671752,[(4,0x984982981980,0x4c14f703e411e6df22805d01e18089b6298007e3d5a3d70000e09fa9808bfefc21c2),(4,0x947927917907,0x141938f8e000648e853605ebf746a60e01794026e4056ab5a8033da33dd8019dffa611818e1bc0002167a3c4087f7c809a7737ce),(4,0x287187087977,0x26d92db60af82eb6199b0224d77c582327e000712f8a4db6461615e000b27c510e1f9fbba14d3b6ba306),(4,0x987887787487,0xe40c1f14688b6d19b600055ffda539f80217f47331279700026b5f46d803e25bc536d80ee46d01b68d8882c95a822)]),(2442376,[(4,0x984982981980,0x6c03ea86fd3609517d0ee4db1b000685e0a8600366ca00590089437206f36017c2b90a4e0672ef39fe3f3a62),(4,0x947927917907,0xa1b01e47ee9c4fd360c8874a11b37cdb600007fbc16db689b04eef98b0f88e009e77442),(4,0x287187087977,0x140207e60b02dfc862f10db60001c3bd8d828dce0005b9688f3506794fcc0c1fdfb30e21c5b088c02475def4d806befa41ce),(4,0x987887787487,0xd8c8a9600040fa308013a6fbd50230ec1b6434ce6491c1b007aedb02941802773d086c1e36da1a)]),(2507912,[(4,0x984982981980,0x2808efa315b6000590fc98e09d0e5f6c04751ef59b6db6d4c4fe743850052fb4064d8726557446),(4,0x947927917907,0x508ce32cdd0dd6d80141becfc8218860029bea0a6c15215f7e88d8000434fb307367001837b06f0206c000abbe030bf41a),(4,0x287187087977,0xcdad181b6c536c00a6c2f4080099f4d4827a80016561003200b8373348008bbdcb6d8007cb6f16),(4,0x987887787487,0xca83ba2182d3e0001277d398021fc200260007d3f94c0124df4100b256affb8203c20024000cb98000985a6a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g38ok : ∀ e ∈ c10g38, c10valid e = true := c10good c10g38
abbrev c10g39 : List ExplicitEntry := [(2278536,[(4,0x940920910900,0x30dfce490001dabd136cb39d53e826db6e54c00481ef4a09cdb00ae0d14681d1e2),(4,0x280180080950,0xe000f2fff221b68c200359edf66db000cfafa29010cd4002ed3ec91b6c00213fc30d79ea10e),(4,0x980880580480,0xe274408b514d10d06dcbc418f6604f4f5829e681e5b3a3e2005f11d0eb6db96c8dba),(4,0x941921911901,0xa0db02002f73c1204bf68d4463c769e80981cdf8002dff41f8f06be180041fd40162209ec03a5967b1806f2fb00e),(4,0x281181081951,0xf19033cdd00feea0cd98683e06d5d6bdd2801315eff44db7e6db7500aa3d80576f6000fd7d2),(4,0x981881581481,0x624e700517a830eb1b0d58fc39b6245034d8013ae94c860004c2f74db6dd400284fb2),(4,0x942922912902,0x6d42980655d108a0db84d845c7700015de503b301d88d1d36d8320010d3e8805b53d82),(4,0x282182082952,0x80097e3a0c216737ae6d8000d26f710c077efa873c816145d081669c837630236c6db56),(4,0x982882582482,0x6dc806546350d1015f3f000212f2682357db0a0d8000356f466db0443670256ba026514ae6c16cc1a4cc6103a6),(4,0x944924914904,0x9017aef3b76d800263faa351e766089fe94a981622fb80005e7a1ba182eebc00120ba258a164dc2),(4,0x284184084954,0x10010e7b0a1003109d14a41b6e16d8005a4fcb30230e8c50c9ba151bde6000165bc43fd90d92),(4,0x984884584484,0x6c000cdaffb36d1361eb2f800299790a3080afa4f4825340428a69f20e9b6e9280727b6d1ca),(4,0x945925915905,0x5852d12d1b276008d635d19241d8b7ba0010a3906736e0402daea02dec0d90c3a12283001447d33244f78005c47a3a),(4,0x285185085955,0x86db8e0c01f91fc268a30fa093610895e8d422ad08d8001907c2222ba36515b9b089911fa1a),(4,0x985885585485,0x4d8451b3b0c798169f8004f5d155007d758001cc9b0498f8df300017474224194c01f11ec0895b740005f57d3310085c368a724530f326),(4,0x407207107007,0xdb0163f9b1220009eff84c72df300004ffecf149f00ccf83dd40ad5600268f204904f7ac00abda239b6d56d800df87fae),(4,0x17907707507,0xc362b000c11e404cdbe0da7e00210ff7660c778013c76282147b6004fbda0062da180278f34340c0017efca),(4,0x517417217117,0x36df1b6cd315d4c86cd400085bc93666deae105183cf1800aaef2109b022c127b366d8a),(4,0x127027917717,0x31fc074f6200049f79a6037b3db26d9804200555c00260e6a6c0edcba7b3300a5f4d303ee5d18a),(4,0x727527427227,0x483b303857001139a4a62189b68930bc7276199b6f54db173252),(4,0x247147047927,0x180abbdb350d8025c780002f9fe48db7c230838f1e92c4002a2e000267ec0131df56700008d34248022865e86c03d97a4a),(4,0x947747547447,0x21b45c0117bd3cc0146e82cc30010d21e4d0d826d800ee7000109742360e3f1d2926d988da2),(4,0x457257157057,0x31217e1dd8136dbb186cd3c6c206db778b6d70004531e06d9a6c006ebbf410366e),(4,0x77957757557,0x8c1a118019c79012002986809c2fed27281da008d44fc93899b1d7216db6d9a4c0c141bf6),(4,0x577477277177,0xc36c56c03d9adf9631de02b96c02056f6ec0be5028643d836db7446f460d813a8ed8f6),(4,0x187087977777,0x38b49490e9a619f780011dfdba6c0315d80009f5a63db66a60878de8427c98b27f6dbb60e970062ba316),(4,0x787587487287,0x4c345d7db1a862e4271d435617abc0076ad40d172e4013553ec82000e82bed302cff424c1a72fdb2),(2,0x987887,0x64d36c9a6c187ef6507b182a891d1a2)]),(2098824,[(4,0x983982981980,0x6dbb583404c002d71b1ac9402a929e9a602697f20e4434023b306501110a0d639b2983951d800449f482d96a9803f5b0dde),(4,0x937927917907,0x286dca099b6008c14f82d81f19ea10889fcd8001115e66281cb36cbf4a94d00c1f443b046),(4,0x287187087977,0x203cff6dbadb346f56a089b6d4081197c8e1688990add0002f81e630d800b657e4a6c00343fc11802e26d042),(4,0x987887787387,0x105683a0286c001367eac9e33205fb9868d110d4400173e0002abf247e32000438f40b1f01336c52)]),(2623112,[(4,0x983982981980,0xa00b67600354f082021b5710001177c8c305133fe8293008cbea086900000f9bd58c0004707cc9d2),(4,0x937927917907,0xd9da2160008bda83adb549b7200655ee936c000b5af253327f742a3ae7000d85f0b2ae5b406),(4,0x287187087977,0x187d879bb31a96300087f46478f7d0325804d27b1c8a06c00191fb0307d3bd168474d000031eff26001e167ba),(4,0x987887787387,0x36d98e16180333ed21305d51fdf39645b00278768018c00470f941e6d8241ed8207a50600048bec3357010f190daa)]),(2393736,[(4,0x983982981980,0x608286804336f8f8006bcf484db64f43003f79ec9b021dc3ec19a4113600ac8f6aa0413b801332d8c7e),(4,0x937927917907,0xc92ab08059b769b103f2c2568c400d68a7e25806af7c838dc3382ac86487a86010679b418366),(4,0x287187087977,0x130093b683d3d9f0024a7a05c409a30380fcedd8042180076cf98580c20085d214837360081eefaa),(4,0x987887787387,0xc2eb2f6f482380b5780008abde25000102bf8c0622184048d27f8047d9d302182176dd40dc500007b5e0a30005d5e4e)]),(2164360,[(4,0x983982981980,0x1804e71c000de7a5bd8006dfe488023ff0002f0fcbe836e51cdfc0233728149b3e126d743a4db531ed1a3fedd33b02e),(4,0x937927917907,0x483202c00156bdf24d80021ff7048f6b5ee834306383f6ea0ea01d53eed3033c1d02a86d9a),(4,0x287187087977,0x86c49b6e5140015e3db180c3be001a76c026d8088cfb8008c002c0f769803d9e0004fd84026d82),(4,0x987887787387,0xbb5b003fd90f1a30eff8b484d800e9af74a80007f7e09860221f206ead284db9db36cea53eb989b00187fc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g39ok : ∀ e ∈ c10g39, c10valid e = true := c10good c10g39
abbrev c10g40 : List ExplicitEntry := [(2688648,[(4,0x983982981980,0x8a04613b06103789b00777ade661378b083d8b57800b5de4e76ad1800364df0c22145d8ea0a70e5f1c0060e35086),(4,0x937927917907,0xb619cb4234c13105ee0043c6c2adb2bacc769c88e01967db95a7c41ff8001fdf96),(4,0x287187087977,0x230013d1fd4db44db27047b4e6ea805abe00487694a00ae0b0831303c90600157743936d9c8fdfa22),(4,0x987887787387,0x13606b00fb0eb6a350837a0446ed1017d300907cfc400076a7cd0779edbe36d82)]),(2459272,[(4,0x983982981980,0xa1b0647cda0711da9b6088dba3e7302cb4e000315d18db028e77a42506022d31406461867a02),(4,0x937927917907,0x3061578018a9dec6db6e9932530026b6c3520c3c00e578001797414181f00ad4a2fb520562b7941a84003b46000605e8659d6f0032b7466),(4,0x287187087977,0x4c31f5d8558a12643f53000bcd3f1b6066ebee9286c16c82eecf1a3b9c0439bb4936db2),(4,0x987887787387,0x197ab9c000110fcaa58700896c0004a3a230a06e56c00b2da529a5ff47f90126dd21f268d8774d5b5081180079c79a)]),(2524808,[(4,0x930920910900,0x1b83c8a96a0a64109b02418ae102a04fded8a63a1e7d8ada2ce527478cd80689d88369a2),(4,0x280180080950,0xc2a8d0000ffde02c12918b6db32646c00c893c99b6e1301ee03faa),(4,0x980880580380,0x1a00008bbda341f1f7f768e607506c098011a5a41a8a68f40000d9bccdb6d988da999ac0432f9aa),(4,0x931921911901,0x36d1e3ce1009b027d9750b536dfb3c17200017a6f54378d000134ffd5b6042f3f504536c0156efa0e23311dbc000b65a32),(4,0x281181081951,0x240159afbd760060d8001726d0026c07ffdf41304bbe8272424095cd6d39b83fd7eb90d703fbc8326c1c2600b932819a),(4,0x981881581381,0x260c2827b001147d80000a2bc9300b57e8089fb8027a64fe50249721c3001a5790a4d81d00fa406b09ba5d826),(4,0x932922912902,0x36030b7d09660536d81af28ba18d80025bfe136d8b20070179005a8606c08b4d41ea),(4,0x282182082952,0x359361bb6c2481f60f36dbd6c0481d169307000168fdc8002887fa69b64620d192),(4,0x982882582382,0x11801003f06db5878e7a3a609d2b00045590c08c675d85ee5ea180dbda1981e639834c00e58590c8c504a),(4,0x933923913903,0x30c59e0027ee40080c9ae003636a089b6c42f001b29c2044027bdd113ac7010e3082d067bc20b460ddb62a4b081ca),(4,0x283183083953,0x11b06c1b6ed436d010007278002e5e60476d800bf6fbb5b61b2fdf4b750d80201ff136003cc79a),(4,0x983883583383,0x11d9b6e930fda7000c1ba19f21064304d80a237b0c095b70f3488ea1bcf0c3000376f8a),(4,0x935925915905,0x18347a3d83a6000779e8cc0353fb666465a157f763da891dfad04a002338f9336c96e0568939414e),(4,0x285185085955,0x2030d9f1eab016b7316db6cc506c9b6cd241bf98329e9cc5219836),(4,0x985885585385,0x36003c97b6aef2b8ddd87a6c06d808cff00245d41d98605b86e401d3b6d1bb6404c1fa04db039f51e806),(4,0x307207107007,0x8dd182d09fa07480fdb00469a801988540ec6750536deb0880d859da0469b46),(4,0x17907707507,0x40a39dc006c08cce82904946ca022360001fafd6611c398256c0309ce8b4581b076d00c358680e),(4,0x517317217117,0x1835930017d34c36db6c59b01e1ac2084db0444d7a3b3006a19412c21ca601cb5a4080370601f6e),(4,0x127027917717,0xc31689443421733414d8f0bdd864c1b4c68d99107b4feb01ad80e4eba2a6a04b6d780016eba31200147fb4d6),(4,0x727527327227,0x360016a9f661332c004a3a733656756d420c3437edba774f21b248300099bf0a6c5fd95f907a40ebfd800b22f4b6),(4,0x237137037927,0x6c13c7580009c3b0d7027c2d05f233cd0cd9a401b0b000275d0cd46b500c2c0d31e607a105f7bc1e836),(4,0x937737537337,0xa0db3db0009fbd9ba601aa4680996403d1d3305e7d1b26c001e1bd54804cda000024ef636db76),(4,0x357257157057,0x618ac2f9e8666863aff20000785f8a315e00058afd56d800213f2119a417776e102921b40007d8cf82),(4,0x77957757557,0x1811219f626c8156fd1a0aa06159c0024ed803649961a334da8b087ecc43d3c0086cfe0559b8002702f46),(4,0x577377277177,0x6c000fd9fa9b010f67f471001d73484206858f19a126cbf676000d03a86b1800139fe49476e000935f21ebb807066500a),(4,0x187087977777,0x2372d06d136049dad18c01181ee948d0867bca081ab7011dbe0007ddd15340df7af4048336),(4,0x787587387287,0x11b784c0ca6dfb2736c10a7e60611a9d212c1d89dd21db1e861d21a8a2ec72828dca),(2,0x987887,0x3645873b08108c8f5f2038fe6435a702016)]),(2365064,[(4,0x983982981980,0x2f86d0368b6d77dbbe837118025d6f68db6d5d303e8ef64b6c93045c34036dfa),(4,0x937927917907,0x236c141ef37af36c0fe5b34536ed30232c6c72c792742a40606136dc2),(4,0x287187087977,0x19588b99286000619fb260421e8d938fe00fa78002cb74426c4b4f7f6c8ccd29bec53269b68cab3a812),(4,0x987887787387,0x286f90212dd1ba10d93e5004db15a16fe8d429360ab7e2f746dba)]),(2135688,[(4,0x983982981980,0x818b00ee0686c018110fb145abb41010001003f2ac1b600122fa2601ae7e86fcd8c6fde000c03d827237ae),(4,0x937927917907,0x36db1b0d781ae836408349c0004a98412b1090f800099fdd84352141d30db0273a7e40472de0203ec62),(4,0x287187087977,0x50001b353cd0b544c0027db4d7118e45010ecded288c8eb408d0e110ce989db79b76843000fa7d18713e00427a832),(4,0x987887787387,0x620d5d38db609180751d026db3d4eeb283d0800d77df1b0180fdb873004fcff6623d57000503a2a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g40ok : ∀ e ∈ c10g40, c10valid e = true := c10good c10g40
abbrev c10g41 : List ExplicitEntry := [(2659976,[(4,0x983982981980,0x21a886f1a6e946d536289056a02e3486013f74426019bd746b46d8a),(4,0x937927917907,0xe97c0299f4088088ecd9419c9000260fccdb5640016e1ef54c002f2f8a),(4,0x287187087977,0x16e1c00fe857a0600056adf0e50a02a9a37d0ad8015d8bf59b6c231437e9e306cc3fc2d40d9a42507b57416),(4,0x987887787387,0x23b48b61e8f48dbb9002c1f47462fa000493fea0d343c80a37368b0e30a5a7902a)]),(2430600,[(4,0x983982981980,0x20a046d807c9ef1a03fdcd82d968d9fa06e079015b67b6c2d60566c1c1c6fd8bd87a0790d6),(4,0x937927917907,0x1854fe7e90db241206b011bd432192760b52dec000402d21906790bad3a7464a0010773c1cd82),(4,0x287187087977,0x189fcf6dc9142511b6deb60a527a0d286c8d861a874e4501868611f3a182),(4,0x987887787387,0x435f7281c74270073ed159015b003637300b8c1b5650846dd1ea166c8210e8c99d0001297e86cd14cfd182)]),(2201224,[(4,0x983982981980,0x142000577de26a0c7b0c20f7e62a61720ecc00dc77d126c9e4bf300949e9e81000a580d429995993cf62e),(4,0x937927917907,0x3200273e35033d0ecbc00234e4054c031db80006d9a10c0015037a39b0af4b76196c04abe1022d325b6c48a69f8416e),(4,0x287187087977,0x4e1606c2f6e9b001133f6163bd1190480aeb05b21b17405261cd5b0681455fa6c72),(4,0x987887787387,0x36416dccda5926103a6d8acf6a12fb679b6d0c43b7688937adb6c015b3d9a)]),(2725512,[(4,0x983982981980,0x980d81a9ea6c2421686a0469ec9ac0e8d1103d3ec00a3de8a310533d9ba324d8860dca),(4,0x937927917907,0x36f4a0db0450041e6a2990c7e008e9a80300751b00c7a7d19346011f6bf8a),(4,0x287187087977,0x860cd375f21a8c5224d6c3f5b603255d3d2ff5d004db266075be62e60023d78a),(4,0x987887787387,0x680acf57e9890d939004663deaca0d19300196f82611abad012abd4000c015f872e8e6ee)]),(2266760,[(4,0x930920910900,0x50dbb46dca4c0018f7cb3e4d1b47982f8720a500080fed1c613736e35e7400067b7b16),(4,0x280180080950,0x36aa7c7a5286004783f491316c2405d04cdb110d860503c0e80c400df26b0626d8a),(4,0x980880580380,0x36de190316c95ba439309dc97470b6dd00641edeecc36078040ddf25a027433300f257000db7a43a801c0d8f92),(4,0x931921911901,0xe4f00a4fb015b629b005cb8001456966c9daab98a5226c02ab7e82790000ce3f68f06b4f36082cfc842),(4,0x281181081951,0x224e6c6db673a06d5400212f342bbe0043ce00029d68a6c001784f676d800083fe8583001df3d92),(4,0x981881581381,0x14e61c836e5c1e7fb6ddd9000040d3dd6c413b6001221d359a7482ed2700028e68c9b012bd3903200da7000fd61042),(4,0x932922912902,0xc0735e43936d9a3ca7342d24fed04a1b3118cfc71a4a408e5312bf4f147b50a6),(4,0x282182082952,0xdb6c2e1f9b60c8c003e9fd315a0f800451fda60ca7f906304c376009b6c101a0398a),(4,0x982882582382,0x10316bd4156db68e918ca1800b97580c5689597a11a6d09d214c730786dbe6),(4,0x933923913903,0xdb07f31800403e8a18014d9fdbf48db00ccadfc846db45399d15a8c200145e4000231f1798a0136d82),(4,0x283183083953,0x1836774c36dda242e6a37412364cd9415203e40043fbfa02533b90ffd04db6d9a),(4,0x983883583383,0x260d42cc0985b000351e8042003e6a6903b6c05b3e102bc2b6731590d4f00131e507a57af840863478eb062),(4,0x935925915905,0x3600155fe9b004faf68e10d806cdae8d665782fce1a6032cfb8087c9b708129fdaa),(4,0x285185085955,0xdb04811ae87186682037a1b980761ef96a13ad42964712c01424e8036c02cc9df0610dba6d006e1e75026),(4,0x985885585385,0xa1a8925a366db0191b8005bde883043fa3e49b629b62c436e421b2),(4,0x307207107007,0xc18b7003dad1c103140a85f3d0dd10c1a002e07840c983833d9aa0c00eb4cf64d80017bbf042790dd2),(4,0x17907707507,0x100d45f604e43131889c103542748e405a1b7621802b127d43000d5be88cdb7460e270c0b6),(4,0x517317217117,0x6db3c723cd1cc25cd80021e3db2943b1836c000342f54db00a9c1fe4067038003a7e846800cff1e0c5f15f402),(4,0x127027917717,0x86f1b4002e4e698c85586d353f7750001420f926c10f1b004dbacdfc7d066d809949d87a),(4,0x727527327227,0xc1ba7b0df7bfb60c8001097b54476c3c7b80003cffc236f121387a3ed9c9091f15a2a),(4,0x237137037927,0x46dd2c4253d28d8f4d363126efa066a902aa2d80027d694236e9230460d6f411b022c7486),(4,0x937737537337,0x8e243b7b9b8c364f9b6019337f10de7a5a6c41f6c639a11b0019efd93600e7dd81040010e37f2),(4,0x357257157057,0x28177dda86bb6d800465f64db76b42584072108603c88030c1e26c04bcba02c029cfdba),(4,0x77957757557,0x1b6ec3371c006fec8628b060f2b66501840029ee78a80d69800cb5d801a5dcc1b26c002abfc7b6c00e02fe2),(4,0x577377277177,0x182370625f479ca6c2e37e7356360b6835cd87a5fe8ed8142fb348db5615e79c2),(4,0x187087977777,0x1262c86861237edc2501415b94066014d93e9930b8001e4de66db7440021afe2306c34f7d79052),(4,0x787587387287,0x61bf5e000e6f9f8200448f7d82620a3a1b868441fbd7429dbe001426862372cd80144dfe20564001699ffa),(2,0x987887,0x300095df792d9a1d3f000bf7d480c8d6503a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g41ok : ∀ e ∈ c10g41, c10valid e = true := c10good c10g41
abbrev c10g42 : List ExplicitEntry := [(2791048,[(4,0x930920910900,0x1b001a98bc1608013118761b312cdc00650efe334058953e8730246e37044306650c0094bf36),(4,0x280180080950,0x955a83d232585d182284ad600531e8230d80b41bdbc7203b9f0019ffd91b481a2958e6d8a6000236fca),(4,0x980880580380,0x14c3a001d99a2b64646e5033791b7a471f60e5a12399ba7ad809c57d922395a3569b66),(4,0x931921911901,0x10aff4e6d4c2773e0005f3ecd60d8014c1bd5a01f5ee74f140d802558e40d101f501e404f0f47e01dbb0f230711f5066),(4,0x281181081951,0x6d00ca2e82b06cc6004acec0a28300610bc460c1002655e7cdcadb0985af68211854e83360c5b7336),(4,0x981881581381,0x118105d9a59840006c63303e1e60407793c0007e3467c401bf9d411940a08a2a6103330808ba34d83c487c802),(4,0x932922912902,0x3603aaf646186358b9054db66600fd7d8a6c20073f7ea064c7a2c00b85d8d411f36d8004b0be046db419515f442),(4,0x282182082952,0x1360782a6a0a98009377d05b3922cbb906247038d5d5d0af161d3001fd321c11b649b6ac99b80869a02),(4,0x982882582382,0x4c66a8f4130c03d77484d0d2ce3281cc26b3801583b06e50602d52fb66c12526c000eabd8803925e83a),(4,0x933923913903,0x18559b001cc9a634d9a2301f39ee0db44430464ff36c33302f7fd81b08b01a7432),(4,0x283183083953,0x1050ce00a31a8738864b1df1c0079d940c849b34729401042db6ee64222b3269a4dba),(4,0x983883583383,0x80443ba8219a004d15830076f74f486c000dfbe528300026af8300c47df3c1036a31b39aa),(4,0x935925915905,0xa63e8006567c5c8da26c5cc48e8172804254e480136c1a81f7083dc9b62300c1f600195744a),(4,0x285185085955,0x11ac25983689b0176ba7c08888fc3400057dfc18e17fa0fdc73cb00acf61031b31ce),(4,0x985885585385,0x436c4565d0f936032098000edbd0e36db04801580270f280d4d826db0ea5c03e7d1f2),(4,0x307207107007,0x180f01e7f382600417eff73604dded10432684cdb004447bc0c08d1692f4c0f25a2980e3b800bcbc83a),(4,0x17907707507,0x23706c00062df548cdd1b66620f33000d0de82e46f94836c926cca1c2),(4,0x517317217117,0xa1802a7dfee218023c9eacc16957ac1c6c07a074666db8c36ef11b7020050990dda),(4,0x127027917717,0x80853ce8d800106f8b36c003bbff07d9c20d4c3704c00827e8981ca0f2034cd0d9a7432),(4,0x727527327227,0x307cc70808800378df8984e1eb0d440220776392c1b669101940c8a74343dad18000599f8980015bf3d9e),(4,0x237137037927,0x26da0c007176de6cd80207f76a9cad255001db7b1040d8be7e8d54db6443603023a02),(4,0x937737537337,0x18304800e32ba2932e000e7ee8f1280408a3206480415980022fe86506dba),(4,0x357257157057,0x1817d2f60696a11d5b1a84008b783ea605aec00599a1a609aec00293e66c8284d16a0e8218000833e4e),(4,0x77957757557,0x6db64a132536a2e39a18c8e7a0000d2bfeca01105e983000aa9a126da1b4ef78e421e),(4,0x577377277177,0x360d45fd066d80004c7f8cd80310bff8d8010fdec136c002463ec602410e68189b6000c6bf1200145fb2),(4,0x187087977777,0x1ef786039b0c42fa1da6079da69cfb470f411b7c00477fe45fff803127b0cc306c1b002619c00074fa32),(4,0x787587387287,0xd43400826741409d7db779b00062dbd0480080b6c2b0ae5ce9b6d536db93987745a),(2,0x987887,0x18368fa0b51ea6db26506fde)]),(2107016,[(4,0x983982981980,0x1b6ab01b4ec2b62875e0027b6f91d5700858dbdd11811ce7375b0869f001cf9a1a65056),(4,0x937927917907,0x86d8001a17ab20c044dec11a831dcf3550c01b3e9fa8428154384cc0a5c8fa0cd452),(4,0x287187087977,0x6da03a87ef45236c9984fbbe8053003707e88abaf3262189005e21800d03ed09b2),(4,0x987887787387,0xd04f735f421cc86db61bba6f03445b4b214059b6dd62573801d568c9b002575de0db0027ffdba)]),(2631304,[(4,0x983982981980,0x30fb3e07157c7e0792e8002a0cff630212b821e80306c50206dc1944ad800ae7a025523e83480d8dedaa),(4,0x937927917907,0x36c0062bef86001795fd2cf5fb8013cdd15a80088f5d2d9812ddfb66b03f3b5084c2141f0007343435001cc2bdda),(4,0x287187087977,0x9ba5b6dda081bc51b1b8a50ea00fe9006f5e001546100bb151c643e650c1175f580c8d9a),(4,0x987887787387,0x10c00329fa10c007f7fc646000907e49a40c011d390a4db6034ee000ba97c213dfdb451935e2600065ba12)]),(2401928,[(4,0x983982981980,0x1300ab6dfb068007eb4061447376db0731e00f600084bc9b02d7bd8264002422fabc60db2),(4,0x937927917907,0x8db561973506e9140db72db6d1a66b00887dc22181c403f4216d8a),(4,0x287187087977,0x208960184ac864db00076df4980271e00027ed283fa601e2f0002f868487add001b57d2d3709000577f26da2),(4,0x987887787387,0x5b6f36498105afd02a681b97203e03002e7d1560ffdd12d00d45fb9728001053ec6cc601e9f5076)]),(2172552,[(4,0x983982981980,0x400107fa0c40c0993cdd08f9418049b9fd0d45e89e4d57b1ca613195800120b406172fe006d5e70a6c8041c13c00fd1a3a),(4,0x937927917907,0xdb6e560673f60ef986db64b6a119b0017c9e0f36dca202405e001c2bf35b28eefa852),(4,0x287187087977,0xd8514e6820a1380066fffd2c1a2500015979a14f79031e5380146350846b5731360003dff8a),(4,0x987887787387,0xc2a36cc1b18268e4344813462b6dbd6a180116dfb79b66d0af45642b30195180017b9a623aad0013caca076)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g42ok : ∀ e ∈ c10g42, c10valid e = true := c10good c10g42
abbrev c10g43 : List ExplicitEntry := [(2696840,[(4,0x983982981980,0x1001b4e0008ff62cdb0f575f4549bf37009477680c8500202defa2562875ed0d843592e8d6),(4,0x937927917907,0x8fae4044022fbc00087f9a2408ab081c251bc0006eaf179b0152ffc811b004f5650322028c00047cff6),(4,0x287187087977,0x8609b57b64c825a3e004a7d011000ac8fd710d926c00ee97c900bf5da3330a13e005697f0461ad4ff402e),(4,0x987887787387,0x18b9e6250a0d90314ad82686005c10f769b60a00263d40d3154ec008c7a208db00a73d7412)]),(2467464,[(4,0x983982981980,0x1a64d1c221b7ca8c61de2d4244689400529b08f46db64c36d5ec161e7a3a),(4,0x937927917907,0x1b1d69fbc202bb0e60e7e574b5066b6ca01d837eb0039e04a43ba15a030270028df486a1b67d022534c2836c5553bf436),(4,0x287187087977,0xa1b6033f2fe815e6db25d0b007f708288505441d323f800021ff1360006d97a3ac0163e503336d8a),(4,0x987887787387,0x20091dbd04cd832ff47a6dbd1001afb7f5317ef6c71b6000833ed445cbec0933f40001c2782)]),(2533000,[(4,0x930920910900,0x40098cdd0044600310bd1311d1c1b6c06265ec5d43000ae47dcd81043dcb8921b800254f62db0e9d0b74036),(4,0x280180080950,0x36db6a9418b30c00d47db60a802567b72a601f91ac0ad8214e004bdb404c609db6c03d0ec4a),(4,0x980880580380,0xdb0001027e36db6d5cd812b3b1846daa10c341877a10a0d180190c1ed11177d0386),(4,0x931921911901,0x60ca8f000167fa2d8037307dd212930063da86191e8c1ab56d41d6b000049af336026327b64a0032d6d2ccd0760001d6278a),(4,0x281181081951,0x36db34607dc6fa0de6d861fd54f50f36c131f12d824db6ed506db709b2e521c86ec064c9a22),(4,0x981881581381,0xb0304037bf7a8fbb9000579c00055ee89300a733b0370c001a2fa83aa06a9f9d81bc21d9e72600cf7c81a),(4,0x932922912902,0x1b6f0c2849e81531546ea046000eadf9a6039007208a000fa9bc920194f800dea2fa36cca5e68e),(4,0x282182082952,0xcd043f60bc3c85b36c1614a1a60bc3a837c8c1f6c36c2003b2b4a4db6c60fd7b6dfa),(4,0x982882582382,0x46d93290c016534f4db00176d5ee201085a3b69b005713e0b707ae15ba0521fb68261b6c0df14ba2a),(4,0x933923913903,0x5001391afdcd21afb1ec9cdb0034434b301537b04941b6016a08fb180eed8019fe869a7c6c03fdedda),(4,0x283183083953,0x350e663dfb9da84314ef3460040f9ea9b6014b4fa15e0403fb72e283000148df42406db76),(4,0x983883583383,0x4c0241fb0360092bf9a200499bdc2c1ed7d25e9b6cc20000581feca2c5804561a62c86098007fb5006),(4,0x935925915905,0x36006b7fc0d8001f0fba6d4dbf651efe1037a9b003c9fd1309b5ef6c14015477486),(4,0x285185085955,0x1036005e7ec92ed6c016c3d0aa60004ad7c1b6ed11dac55b7e000c5fe4860db7260010a27abe),(4,0x985885585385,0x82cefa860b00a6168468c4dc0bf301d01a48310d2da4a2d6b200049bbd96dfa),(4,0x307207107007,0xc267f60008d63e1a018a834148c00917d890002a679336c02946ba1146a906dc85a603b9c003a8e400d80cef5a12),(4,0x17907707507,0x1837bcb014a0a089b0038bea0c6005ffe8dd236e602ede8864db6c84c790d92),(4,0x517317217117,0x41024434f283cc00df7dda2f4d90000aa3f0db6cf36d8a28126c00c1f1fd081408e),(4,0x127027917717,0x64c10db34600311d19378b600b91f606db6c98c36000260f036dd2),(4,0x727527327227,0x86e0436c530bb38c00df56106350081d6d96000010a3f0c4491d60a4d802886d837db62e),(4,0x237137037927,0x229b60629fa86a68b9e3665806237c986d9b032e9ed111b2943a),(4,0x937737537337,0x18eb8d0007577ecc64dfa0d24000c13bbf0d800443eac9b66a81e60c61b30800131fda),(4,0x357257157057,0x36d924046d5a3b4c0fdbdb0500449f6029b2a1bed253002afbc519e6c3000350f56462ed182),(4,0x77957757557,0x68305fe6dd20e76db7661083c013e0d1480466ea0c980649d84acb73004a6d0936003caf7c9051dfcdb76),(4,0x577377277177,0x14011dfc007391fea28374e9b6d9a050639c26db726e59b3aacf2189306),(4,0x187087977777,0x200c83db61037e9c01992d347fb41a10e30f470b041ef304e0fe8ae94284d19b313febb0d431ed86d82),(4,0x787587387287,0x1eff2001c20d31e863992f000f6d6829930d8eb3d3000122e80981495ba2c30051d4c000829a62906de9a094593e826),(2,0x987887,0x959d18914046fc7e8ecb0001313dd61d639e2)]),(2373256,[(4,0x983982981980,0xd3e65cd940109ed03aa0bdfb005597a6a8cb1c0fd8542627b00cb1bd85403b081eedcd8663666180816ed80578d19a),(4,0x937927917907,0x6d81023f6e1a7ef4000623d08852fec8c88c8011fe805060646e1030736c003a57899182),(4,0x287187087977,0x1c1b236f5680fb8fed8ac16f37b0c5080004c7fb3601df0ffd5436c8ca0dbd6),(4,0x987887787387,0x2381e5fd299264984aa343443b6235480b68008717fd11a9a06c014555fb6)]),(2143880,[(4,0x983982981980,0xc03cc60075bd0cd45a2e39c8193261fd3ac16706da32a018bc94690e4600049f782),(4,0x937927917907,0x13e26ed4da3b6cb45301a91341520db60012a7a9b6c530774fdb717a8d182),(4,0x287187087977,0x1e15e66ec212f74000e270001307b26db0016b789b629b6c34cf0b4a4dc09b60005cfa522fe2c008dd80003f1a488446),(4,0x987887787387,0x4deadb1dd066c384d821419b16616b77a3e4db001da61e8d898ee902a46023ecaf4223a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g43ok : ∀ e ∈ c10g43, c10valid e = true := c10good c10g43
abbrev c10g44 : List ExplicitEntry := [(2668168,[(4,0x983982981980,0x1b7aa090a1c003ef750e4281b45b1cb23a426d188f68bf901586d67b343fbe082df601eefa862),(4,0x937927917907,0x6c0d78bca003583e4d806413f663061ab1ec5e6c13ad6a0c0d80d7fbec9183840b25b0d4d91ee85a81a),(4,0x287187087977,0xc81e1c0070b6866173888941b64180017ebd9a3a7c86000a22f50b6fd0d111ebae7d1ba),(4,0x987887787387,0x31195fa83128273628296064ee6e1e6c013f7c000204d866c031d5a0246da85036f1e)]),(2438792,[(4,0x983982981980,0x10d80385e000341e8836dcb11800224fd96c5a8569cc600067bd152f83a1a4004bded56dba6),(4,0x937927917907,0x36c3c1ea4d8920eb3fa1336dbd360191f46a4036fe425b28f3be83910db03700f44bbd4096),(4,0x287187087977,0x112da36ca1c736492539c6ba31b0122e848fefc003a8da024a0c01c8c2f0592bc721b9b6001b73fc2),(4,0x987887787387,0x4e2e01623452709b014a6c314d434008f7e8c53605f4fd159400037ffb1791b5257bc000dc8d15b6404c73e7a5a)]),(2209416,[(4,0x983982981980,0x1b600df9be0cb569a122296400024b6f06c2fdf6099072cbf80014a7458e57a3e4c13e174218040e7b66),(4,0x937927917907,0x186000f0dee5893773444c7c00303bcc83afad0000842f14500b5ab8004e9ba33b6c59807b8e0007b3d1cc0c0de0004ffa842),(4,0x287187087977,0x1e8f9016d800226ff3e6d802d8cd60b66da260179fdb608efcd92620000329f02a036db2),(4,0x987887787387,0x1606cefe49ad2460c174b91690936091a780a9ec001a86989b6e89b14d853cf1f786e843f07a852)]),(2733704,[(4,0x983982981980,0x2836dcdb6dbb7c5736a0fcca1acdc6c70e0034d3a829902e0db1a8426db14202c64b4e6),(4,0x937927917907,0x34f53005f61ff1a06bcf7291a2401ab593f56096368e536658e77b0226010d087ea),(4,0x287187087977,0x9b714afc051db444600300c7ad1d18f39ba1ba6d8bcce9c3063c3a6e8a9319cc1937fea10b1d6ac00455a62),(4,0x987887787387,0x160d83db080d8e889940d3855b4761d2a66430c26d0f4336dca10d988d28d0a742a)]),(2274952,[(4,0x930920910900,0x351d1f2d8001427b048e523a00f442c3be70001d73c536016432f82db7084360c0ea2e85209f9f2182),(4,0x280180080950,0x140cd1f800ffae964134cf610ca1b786d0000ece7ba6c0298f2186c50226d8311026a16ec248f464e),(4,0x980880580380,0x2e97cf846006d3d8138451e4306336bce140fe739074d8a3010d11e40498006847da),(4,0x931921911901,0x6db7e6c005bdf44b001460f781956436a88001199f37303bafc001737a0531768e0076734236db2),(4,0x281181081951,0xd802e5f7480362e8f72400798f683598030191e0a740276bfa1136e508728e1ec025fb406),(4,0x981881581381,0x3024f5a1ba01197c00148da52502800acfe0d8567e600000641f4b01da3481536c6ebf7f4e5041f2a98600a),(4,0x932922912902,0x36db2c885c750a1fdfb08660080f8603a40c01ddd0bd8049a3721a8c93200037cfd24605060e7b0c47b000152778a),(4,0x282182082952,0xd81864bdd9b6d93100005e57e261ab3011f398ad821678004ffdfaa6c6e99c360ca000f0f1fae),(4,0x982882582382,0x312bbea08633cec3001675a33260c8600bd36c591800528ff1e5000174746a6c001f3f83cd8000227f7365dcf61d00e),(4,0x933923913903,0x6c56d0b082c81347501630bfcc946080d36c014afdc39021a24416c000a3df0506db2),(4,0x283183083953,0x8220868aa01c833281d9431430efa4adb26643cf800fd7410bade00fa1b189b00577dfcd80db3daa),(4,0x983883583383,0x428e8e9636b0c01492e84db645d1ff90631635698990337c829b12a5ba3263fadd1cc1b5dc002f3e44042),(4,0x935925915905,0x112660004e5df748d92300050ba407e670016e8fd126e9f3120293ffb04db626c00c35fe2),(4,0x285185085955,0x4610b8f42a20c0b603468a9b6cb600067ff2a80ed4e4335034014837c9a61838cfc85a),(4,0x985885585385,0x300cd1c201745ef8087db9097302d3f6fd4832eb9ca6c0394bd91848ace0004b5d01360ed3c206ab6d8cfd5ee8ae),(4,0x307207107007,0x1b001cadfa2419a61008f000c2f3c4dbf4329d1b37edb001577ba10c0058d9fb472bd41c2),(4,0x17907707507,0x86d80d0bc0a63bd8a61ba98f78461d6fad056382bd08d81f6bd06461ba6400a42bd006),(4,0x517317217117,0x416308000656fb24000a13e550db0186d9a9801258be59b054c0fb46480217dee8803af3a2a),(4,0x127027917717,0x26469064c2ec70819368cc2e95390666006afffa328304b282fd96c361366501a),(4,0x727527327227,0x36c0010a4fd306a5b00091db0491b003277606218998bee7885b7e0024afe66da26052df47eb689605cc06e),(4,0x237137037927,0x40008a5f6b6c27df4c20550364bdb40b6fec006fda1a6c06023a821148c06efe00071dd2131d9af9e3318732e806),(4,0x937737537337,0x30616bd39b14b2c237000e6ffc5c9b72a6fd9b666d80d58ba0a806d1f0004dabf020156918200a),(4,0x357257157057,0x609b536db24d0d0aacee0015c5a83b90a3401337dc05b6d800222f84306430ae),(4,0x77957757557,0x3d9ee0012b027c1c41fd8669b034efec291385700431cd844c6fe38003f4df3680203f6daff4c008365ec2862),(4,0x577377277177,0x233fbb1c000b039b3d435736c046dabf4f802f0df2054c3601dcffa0f0679aa05b983f6580037bd28328da3a6),(4,0x187087977777,0x64a0c874d1ab683bb009b28008db8475d5e85500285f76a902400bda23081098350600199079a),(4,0x787587387287,0x8f0760f8014c34789e674ddd81043729b6177257a4268f15e0042f1a80b8c18494568dcd8008efe8e),(2,0x987887,0x1b0d23bc80000427e4602dfe867e6d80288f7423002e82f36)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g44ok : ∀ e ∈ c10g44, c10valid e = true := c10good c10g44
abbrev c10g45 : List ExplicitEntry := [(2115208,[(4,0x930920910900,0x18637e8ed4da264f8bc818801307b07360004a5ffb506db547fb4101e3fe0f456400980eff2),(4,0x280180080940,0x306ddec01127b264003a6e8a081803827000179e86c500002ee79940550ae860cc2a0df44186dd2),(4,0x980880480380,0x36c014469a9b70c601cd700620ca0d50c39267c000460ffb367b15780017eb4351804c1d802a1b6c62d183d92),(4,0x931921911901,0x368d386fd06617f9f486940c9b5e00088b630cce6f5014c300341f7a602ef7dc26db130f51f4718225b0018b79066),(4,0x281181081941,0x36000203fddb0abec00ee7416237e6d8cae417507440901120d806085a3a6e1a4aec000b51a02c2b3feda2),(4,0x981881481381,0x281b6f5a36c02c14f300223779234da37a82c7d1d34206b733b0162282eed23a3cdb6007c4b7fa),(4,0x932922912902,0xdb72281b376388b80076b3de140bfcf800078bf44506de20263e8149b786d090c56d072),(4,0x282182082942,0xc2345c0029ee8eda0d8063003dd1a2746ecdb004acd79b30089ce000224d00f2c5b9d4219b0bddf7900600d0fa84a),(4,0x982882482382,0x2a7f3b500bb7b402c45093f039a26166bcb4a446400c76bd6016c0ba3465b0203d1926da2),(4,0x933923913903,0x1851364352884db7609137b054b00001f8f446105e82b68691b11e2bd143022a),(4,0x283183083943,0x1a64d823579c22305b933b148593cc936dcad82c41800a17fa0c64c980919bd2026),(4,0x983883483383,0x141e0947a1d2643ed700034daf236dfb302629a19b06855d60942001fcfffe982145d8f9002),(4,0x934924914904,0x36d918144add04e363bc00f07a1adba3a51802e6643d041118c7b6a00843746d8a),(4,0x284184084944,0x1b140090c0a569ff64d90f5cfd18461a0bcefa0dc8c05629bd536c5f36ca06420c8650346),(4,0x984884484384,0x40cabdb14860107fd8a506c0003e1f10977cc536c953b8d0509ceaec1d36a1c89f5cdaa),(4,0x307207107007,0x72df00125b7a1b788c1b0061bffe2b386009cd6868436c000d7df73010a3800234ca0b50416ae60220290fd192),(4,0x17907707407,0x205b972080b3f9b64c581f6d0b00257be3cdc3e8720d82804acd8f4db5024dda),(4,0x417317217117,0x1436db346ed9002311ff2db6c12836e0c547b692c9a1e603e5353e5b08dbed82),(4,0x127027917717,0xd80750f4762107def52d0d334084c000856fc390571b61d886d80022ef78d956df9039b6c2e0aab456),(4,0x727427327227,0x4db41168d98da0066dbb6c13e0e7e8cd5d4189180062ff142008fabd83180c95800434e8a6),(4,0x237137037927,0x4001079f2b6c03c7dfc94dc1430009b279326db336d839b6d884300857c000b8da2a),(4,0x937737437337,0x43cfa000c8cfd0c188274424bd8216d1891b9640ac803c83c000cb744200c4a7484db65400587e9f6e),(4,0x347247147047,0x2003307ecd021e7db44c2b2e800022ef036f1236c424169d853600a28ff936c0f09e3c822d8d17d9d81a),(4,0x77947747447,0x1844cce002fab5013620fcf000beaf47a740d80134ff6367fb06d3111b26d42f447b394ad86691e20221c821b604e74e826),(4,0x477377277177,0x1b6cdd194254e000545e8574826849cd0469a8364f099f4005d29f636daa6017d58000c7b501586029d9f426),(4,0x187087977777,0x195247800e686a126100004c7ea9b6db644d20ea601d17b14482f2226db6736c013db782),(4,0x787487387287,0x30810fa0d14192803d0af7891f7d0d3017f5d1a140c27e600d256e40be2df9a819b600081a78a),(2,0x987887,0x41a6c3f26c11f0f60d8a100173eb01a)]),(2639496,[(4,0x930920910900,0x60c1034c86d1cc00463de8b1613e001187db2c04d16a009b6e49aa41671fa046400162bd92),(4,0x280180080940,0x30c8dd07336015ebe8650008e62fe4d8045ff0001bf7f9b6d92001f39f620df01a85a),(4,0x980880480380,0xc1b75b44460db6a9b017879e9b60c84ccdc00996d401db035ec8682d36c6281aa),(4,0x931921911901,0x5cfa10c6abd22d11db1247ac00202da0b366e0fbe406cfa1e0147360d362929700048192002c500be002c2de8a66c4baaba63360006def36),(4,0x281181081941,0x143000545fa300bf5b0e9b001e2fb138439bb487086c0153f000226ec408dbd443600056f7d5b6db2),(4,0x981881481381,0x204a03db926cb28ffe82cfae601787a210acfce8c6a73e8260fd734061fc000668fc2),(4,0x932922912902,0x234ab16eb4048734430e0e84e506c355918000d4fa6a8158af5055b602c13040e32c98090ed8050192b0012061042c0c9b446),(4,0x282182082942,0x1b6dc220a3124d80046d7d5301bee503be836d8a2a0002dcbb0464002fee88e),(4,0x982882482382,0x31302c007bba59812576256c00b97db8584e19d1688d80a7ff0838a000609de8886de286d82),(4,0x933923913903,0x6c04c29ef323009025a0a6d80e46f7ea30007cff2f36db6ea0006d97b3941b000238becc4346),(4,0x283183083943,0x9ddf41330db00b02af054070430027039e919b80aef9c39b6c004b8f4080011d3c1346932acdd81ad80649b8316),(4,0x983883483383,0xd8000fa7e0617b2b21b26db036c00062ff066c150bf21d11802f1b00013f68e9b445bf4d5b6d90431a3a0a),(4,0x934924914904,0x6da562e390732126d8ae5a1da2bb053ada0e4d81696ec7a180c7319700022968488dba5b02802ba812),(4,0x284184084944,0x4362b6a711760c98a065b669c6f535c861b61cbf1dec0911a86365d0cb5cc1e),(4,0x984884484384,0x200007d3fe4c00861fc13138bf68d94182851d3cdc2c00465f748a0dd886d2985dd02e),(4,0x307207107007,0x1436c00176ff523be900024575f6cdb6621b6dba60298ed3523012715ecd0400fa1e00182af211b36),(4,0x17907707407,0x40004687d9318dc2d1936c016bf7b1811586a1ae9060a3c746100527ed13608faf666c003bbf8a),(4,0x417317217117,0x6030bfa37aedb000623e49009624e8b32000018c3c53836c0610ffd086d818b2be8c4d89c29e000617d0aa1b00089d7ca),(4,0x127027917717,0x9b41877c800008d3d936d44a174e40d58c005bdc2014c9073cdc219b20007dc3c8a18a),(4,0x727427327227,0x15039b37693b6d1e3c8d800806faa342f60075c686a86db54c130194ff508236d92),(4,0x237137037927,0x36c1605d5e000fd078336d04ebf3789b06d66002d9e6ec407edb60886c006eaf5616c390daa),(4,0x937737437337,0x280041e6000308d14db00384d8e610da1430b11eb4044cfa0001fefa11b6d92604eabdfad94bf9f3032),(4,0x347247147047,0x20058d5ec4c04187a2ddb049af001197c20a519224be0005ab9410c61904880110fb72cd90047dc0d14c047f3daa),(4,0x77947747447,0x316bff003408e885077db8324c02e39d14e8088e698c9e26daa6d800034efa145736ae),(4,0x477377277177,0x360626f41100c76e001723a8126253ec006f9d00c888aa7b50b080293f000a9ff4c80331e506acd002),(4,0x187087977777,0x2705b08b414d902a6db6eb10f136dea21b0011b5f1583f5ee0d827afe1012),(4,0x787487387287,0x6dc194543ee510041f7c0005ccf3680338f4248c708183d1fcd813a07b486c384db0117741896),(2,0x987887,0x1856d7316443c84b234d206ee8ed016281d3000f9ce886)]),(2410120,[(4,0x930920910900,0x10005b3edc436e980d87a28c36ed301f4ba2b6238bb044c3577800841f402506c012afa02),(4,0x280180080940,0x365d243c811dcbd3d01d0944e67d08613c4da8043142f48086006837f14da67f4539033055d16c2a),(4,0x980880480380,0x630b7c006216a1a6068098001e7e869b610155f68e6c91991a80b3004c17080d6d8000b5df6c21a3c86d9a),(4,0x931921911901,0x18870d8480b440a4db60002c9fe6851c93a6e686c1cec3c00020df5543c0fc54e420d0636fb7a192),(4,0x281181081941,0x483048cdb442a9da30009587c9920d8ac06ffca0d4dd004e05f63db603557b7ae642486021599c842),(4,0x981881481381,0xa1b57b0b207d1924010fdcff88156bedb04c5b1fa3a76050a1edd10a523e60257f396),(4,0x932922912902,0x4c0159f9810c215f9b34db600482f90c18a2467a80ac0aebf494d4108777802c6cf9a),(4,0x282182082942,0x3601a3537ab6db63c865ad1110c009c67a9b202d96dd069436623006193e2c2000abc7c193df798a),(4,0x982882482382,0xf5e3bf4c66476882ca02711b6db1b603ca97faa040d1a3056e7ed9b1303091fc801b0010b7fa),(4,0x933923913903,0xc04a3ee560daa6e40149d828ac0231c872a800b8d80023d688601d1fc821936c1b781870da42),(4,0x283183083943,0x1401e63002cad1c8e3b4617442200cf927d4810f61be646003056fcb6466a58b7e101062dc022ed18a),(4,0x983883483383,0x9be402fead82513ea600b2069002a0c2c7c6000de5b00c8db10416071a5f000409b40692001a3e07e2222),(4,0x934924914904,0x30d4c8c9241822e327d8036d933137ac01183a3b5b0038e7d98a06db510842b373a1f2),(4,0x284184084944,0x18605262c0005fb84046c7903474974dca6047f36801f200bcfd420db44aab454e0fdb3b509138742a),(4,0x984884484384,0xd802e6e8cd409a9180216f74db81bb2dd802805fbedb10d7c0203d42936d91ddb9b90936dca),(4,0x307207107007,0x26da88502c50504b6c005b01f6e432ffec29b214532cb4174dd2600b3fdc2),(4,0x17907707407,0x20176a77f36d901ded29b00fa03d660036fd42c21b77483054af20665005b6002d5f036db2),(4,0x417317217117,0x405ff7fde983fbe002cfd3d340db820fb6f9f3260600b93ec0d801cb343488b90603059f082cc04031a62),(4,0x127027917717,0x6d800434ff305d65f60c9870548d1c8046cde4213237cd3000985e0c306db15a50f76b4f6),(4,0x727427327227,0x9800fd1f6b12ccbdb37886c2e5997b1646010427473302a9ce438a222605840a985aa7342360039bfd6),(4,0x237137037927,0xc5fc6f000231f430490600210643048db5236cc1cde80027d1e8e88b6002d5d359b001529fab00208fa2),(4,0x937737437337,0x13d23e47bded021c188c5cc59bc455f5c833706d51fde1031111669ca0388f800813744a),(4,0x347247147047,0x52bf6e0c27c8ec026c0171f7c322517638418cd8262337f834007eebc833ea180122eaf15306072),(4,0x77947747447,0x36db5736c105395d419e80a53dab6db2512536068c19875c68071b1f3a84a),(4,0x477377277177,0x15de4301e290ca0d10ed310c0e37e32c2037061fa005ee0ff06a00973e7bf4d813a199f210021d2e8c6),(4,0x187087977777,0x1283e6d03c5c87ccc0a61fb15b603c428f93936e46dd3230b23a30000fef8a),(4,0x787487387287,0x4c0a105a821b9800e63a1a7a2830416d0054bfffadb64ccafa60dc7a3142e57801116904a50e00295f43a),(2,0x987887,0x234b46a2801907b608868947dd04ed80138bfce)]),(2180744,[(4,0x930920910900,0xe248b1743301fe6ca044c585fd834c77d0dca628d9ce10a2b1d39100236fb1260005cbe2e),(4,0x280180080940,0x23706db4558eaf4721b6f21c3a1b643a66468a904bd9801ab8d421a0006fbf49005d47d8411800340792),(4,0x980880480380,0x280719df626ca1491b6f0a07e4304251e6c121a2db1c94001b23ea81ae6023bec630ec5b001cdea1ae),(4,0x931921911901,0xd81774e0005e56909b763f67a0001091f845ed8000f17f136d16cac78746260cf07a0bf3e8fe005f56c42),(4,0x281181081941,0x1809497a13437ecc8af5ba06a436cd982f1ba1b83180000a21f287d9c86246486),(4,0x981881481381,0x6c08cb800a4f6056dbcf9d41130113875005b6488016335fc540054ff5646d8ba597a3d6),(4,0x932922912902,0x4b0270c2361ca918ff109ec3a4db3736dab600b93df261a166000c2f60526086),(4,0x282182082942,0x61dade000cab081a0c344a0041dbd83b280336c002a53e030749b00ac825a4336dd2),(4,0x982882482382,0x1b6d5400cd23f6460c00b32fd160c001cc9fc852990003991ee4d800527f09b626c23bafd8d6),(4,0x933923913903,0x136e1304404d89f459324c19cfec1600bbc9a5a6de08283a),(4,0x283183083943,0x470e9ecc0272340440546d8004a9a6a86cd98008d3628a00c162c200444590c0001f87e9b6000a82fc6),(4,0x983883483383,0x46c01a316c3ad80173f21c98252e79024800fa7d8a30db5300b7f9027859be8806b09c23a22),(4,0x934924914904,0x280004c7f87372f9b00549e83303901f4069823d600509cd45036c04a47761911c1400db46000515a02),(4,0x284184084944,0xa18039fb7d5506ddb36db6ed815acb481136e9b600501bf54db0005f4f682c9e86d82),(4,0x984884484384,0xd412a0ec074f3a27b9c28112e5a87a60ca2c00745a8236c1ca0d31364da28761495f9000062cfd2),(4,0x307207107007,0x1410c1e8d8b6dd26d8000aa9e6466b4956003967b519c708112600673fe260c41a42),(4,0x17907707407,0x231e25dc0010a3a04ce8798013d3c20066d08797433a3a68deaa1b6262ce09fbb590c7e0e420c43cfed9e),(4,0x417317217117,0x12cee8c84005caf90047c13a3d141601e1c98ec256d8007a87f1816d9ee11008b7c00581e8b20868dc001273a62),(4,0x127027917717,0x26001fe93d5022f694cdb7e6d61c19d1532000b7fc000f0bfa230043f68cca0d81b76),(4,0x727427327227,0x200e334f1300bcf484dd00e8741ca078c007f4e0008f5a85b360613ff7b1b469c709d31d0936e0bcde829860037d9fd2),(4,0x237137037927,0x364871f00095cf422d000ca8f68c3dde7660852f78e4c076a74166c000b03d936dc0206db2),(4,0x937737437337,0x181c2660d5a86299e22b9b6a6033fd0130db74807c53daa9b0090b9f8160600d0657d2),(4,0x347247147047,0x688cb7ba02d80b22b7d5274f20c001713f5cdb633389e8662f7368c9b21086db46),(4,0x77947747447,0x184696008d0d29b6c5f41956e82641ba48da984aae8669c66dc79b36da23a5a0a),(4,0x477377277177,0x6d800636fb500103bf54801c4e000a5343646c559a6e5c003e37a04200e77b0005c9e81661611b001f6368c900037979a),(4,0x187087977777,0x55f7b4838103629b6c995ad7af20ce6dbb370985c4bdf3230050bef6ce),(4,0x787487387287,0x460527cf1e248f081b34280002c57a1805b87d06f30c2bbad9e412d41803562f8b10013cdf23682f7d679016),(2,0x987887,0xd81c47d0d1a03400127af448001f87a8c59e01039a33e)]),(2705032,[(4,0x930920910900,0x30364fc8798a08b282d8879c0245d18a86d9cdb64906c27575a1a620d9aa0f4f7b6011b1d6086),(4,0x280180080940,0x50db61f9c1fa862c284f003373fef39b5db57a24d92262b501736dbb61c47d41bc66e407c30e399260c1002),(4,0x980880480380,0x236d8001d1bf29ccae01f391fbb300ff7bb76dda280011f7f6643402cd99b2c6d0c569f004c4f2026),(4,0x931921911901,0x19670404196f806c2345646dea61bd4612d18adb6a8c180119ba588db26),(4,0x281181081941,0x6db17640414fbea16e6e060c13750d5b6021c1a5b50595d800de3902160ae8d936d2d31e0006fdb14c9dde4003633792),(4,0x981881481381,0xc1633ef0de0a579b404db709400a9ae0004d5cf94b0836c00020cf36306e1d0097d1c2056),(4,0x932922912902,0x9b0776c86d9b1180adffe8e6034c1d098868131894ca08200e26fbdd36379eb001a84f4741211f3f6),(4,0x282182082942,0x1b58032300d014dfcc8011d57e1650000188f8ab00f14e0023e69eb6db07500f4dec000595e6b16978039d7442),(4,0x982882482382,0x401506680e86c135e7424d0002b31e4c1f0f304d8002693de18517790561f6bd00008fdf25b07e770005cbc84a),(4,0x933923913903,0x3602267d0e60ccb4f48c0e139aa21b26db7ab516980acb4821059517f406),(4,0x283183083943,0x1303be7800055df0981a5fb00016068c90da74305366980117fc13729b6df084ee6dfa),(4,0x983883483383,0x36c230a7a1185eed1bf66d80fbdd2016c14287b04280d022090fd4319b010daf63446d82),(4,0x934924914904,0x40079fa20212d8769b006395bec10c023a47f0cda721a2c7d8ca063647e920c004143f1f6d9a),(4,0x284184084944,0x6c01118f6ecc05dcfc821741a5009b189b0064ef4e4436260757e021cca793288c60096c7442c36acbb002e58ec32),(4,0x984884484384,0x4399eca096a0dd24df260933275064c02b068c6024778001fafba820de70cc0124fb56),(4,0x307207107007,0x6c234b2b9808c0b5d800a2f99230661ccb0b1800a6fd1a902baf00382680cdf318fbc01c3b9b1b006e9fe4e),(4,0x17907707407,0x7169a842c02a2fb6664815772009e1c28fd1c400107df865630c01062d09fb6dc2),(4,0x417317217117,0xc2231b4066db632ef7e9cd32361805b6e80c9917adb3c83a60024d7ed99b00010d3e8c0c95a1a),(4,0x127027917717,0x9b3086d136004f2bd4c03b0e902a4c0044a8f36d801e17a3123814845e0004fed2d6c001c4f82),(4,0x727427327227,0x10103cda81ad18384fed805436d880a9dd0291ace6004d8076613cc60c07fbdb62d4366ec1c37c20c6),(4,0x237137037927,0x206ac8d09a01f6ec327140091e6a0621804fad014c8c4d08fe36001aa0d8166084eca063602c17a12),(4,0x937737437337,0x36004881f85b00023ff07300dcb7d841b002850fa66db25a8d79821ac7630c1ed56500a),(4,0x347247147047,0x9b84301529a33a20adb70980f6bdbb6981fa63e3bf4108d82),(4,0x77947747447,0x801b7fb6a6db6cd9b6dd88ff804baee4353600581ff38e619c00dc8b58196426a6cc86f88c00fd7daa),(4,0x477377277177,0x2828b332d08d93fd4c006869a32202901fb03369074c0638fd82c279d80132cd25a6b005efe192011b02531a42),(4,0x187087977777,0x1810dc89ee31073566329fe000983da28f7f40004cfeaac18010e34c36db70900f0ded5e28326),(4,0x787487387287,0x502ea3edb1b003f6bc926c9601b669494fbe9821b6c9b16ed9ae86125f0106e8db2),(2,0x987887,0x1b027b3dcb3604c1a3d8f4da7709e10383016cbdaa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g45ok : ∀ e ∈ c10g45, c10valid e = true := c10good c10g45
abbrev c10g46 : List ExplicitEntry := [(2475656,[(4,0x930920910900,0x18b5361078b867801bd9d02e303d1800178de84906e818a60526180009534636f9618bf801345e2218006def96),(4,0x280180080940,0x9b6d0080caf3f98000de7d240ff366a516003f8bd00506a01588bf437cda8b51b4632623f190cbf827a6086daa),(4,0x980880480380,0x2d3bcdbb1403e609b0b047cc130cf013ef6319b6d82306001f3faa6c63a0001a65fb9b6000c6de2e),(4,0x931921911901,0x140388fedd980006dfea9b600042dfe6db729b04e6bdc979f80833ac128d8b218004bddfa6d43a),(4,0x281181081941,0x421c0f004d95d186c00a21ee1203d48bd83a30001b47f16400ff0801907c000204f16860089fc85b36c077b1761061cdaa00a),(4,0x981881481381,0x1403141d8737402807d3a11274073d111515b6e82a1e06b080c46fd8e9f61b6a1e06d1b2),(4,0x932922912902,0x10140c3000915dc05ec0570741266077550610230b2dc0001577db2803b8dc00097ed1ca000c5f7f179b601fbed80304c97464e),(4,0x282182082942,0x50005fdbdbad865cce0006078414c50600180fbc550dea645c9c022516b00249b1f01c7da0773000b7cc000445940221b00cab5d02e),(4,0x982882482382,0xa181e07afe0b50001863fc7a8055ed860d93d030016b721293e08016bdb50645617b0c16c00d5bdbbe),(4,0x933923913903,0x109b25b6dd368072b6762cd436093868de2d81273d009b03adce89477eb5036),(4,0x283183083943,0x30126b6056db609368bc93b0001e057e5d36ecc006682fb2455a36c92863b41300853a6a),(4,0x983883483383,0x6c044115f518186c530163fbb1a8fb67773e5a0beca44f628dc49a5c5d4299b231448267456c00943a86a),(4,0x934924914904,0x130f5d774c6c2371079056201571e8936db62cc0833c004603e0831370010b618189096436262ce4eb06a),(4,0x284184084944,0x600829f41ee59c72000037df5628008fac0013ef5820281b666c081f17fb2db28c9c76058a370142f204ed80e168f43a),(4,0x984884484384,0xdb0a7a3f040c5b600c1ad0991b0012a7ba234ef9b000d85a3a46c0853fb831b4e30821900e4f59404a0f398a),(4,0x307207107007,0x11b2407cec02a180006bbe69b6dd2219cd2550d80a536e8c66003fa57ba6c9cfe3a49b00158e1e2e),(4,0x17907707407,0x9b002b7bed9642726c86db0046cfe0e6c1cfe5b1aa7e9403259edb75b6da2),(4,0x417317217117,0x218047cd814cf3b1c004aad40110d8b8229a0918043c7a1b6c826d8064ef6869b0002ca7b982cbdc001b37a22),(4,0x127027917717,0x36dba1c5fd0c7301b4e30824db21119c0008bba259b74b90bfc5d832ca5d8d156cd6019a7a),(4,0x727427327227,0x1400110a7810b14d80169fb0ea063f68860617fb064c8e84cb3140349997b9f2086c00207f56),(4,0x237137037927,0x1b6d0c04f1d01e63831c009c5f60621b0073f6f9bac05d7eca01500131390049044810dda),(4,0x937737437337,0x81fd01ccd21a513171002a234c646c00340f82081bf0800271bf04d800f54ef910c00413bf8e),(4,0x347247147047,0x6f0f459d256d8000266f873031061022e3b51aca03421ba36c7aec692930077fb7d935edc00a07436),(4,0x77947747447,0x1200091cbc9d015d1c00478b4c4db76679afec21cdb6e8180c00040fe88803e2fedd1858ceb032),(4,0x477377277177,0x141b74cb5d90d92660439f2720a78e0bad40137033b3b7a10db6cc73c7e321939805cc3a6a),(4,0x187087977777,0xa1b8743009c5e854ca2af90e4db68c4217b6edc78835d069b62d8010c1a62),(4,0x787487387287,0x6c01eef208d41804bc3d19e60580af6a53ef8023be98a0afcb002784e8f5844a637e6a9b2fccfa38400017cbe8e),(2,0x987887,0x6d81ae56d0188c001cdf839356d452)]),(2246280,[(4,0x930920910900,0x28460af18ae8a60cf61110d8006c0bc930c007e361d30cc6180029bf478841a37ee46d87edbcf48096c11070013f6c5a),(4,0x280180080940,0x9b6d421805d27daa620c6fd06b3fbe4601aec9b0e861f73530373b00080f61cb9b6821422),(4,0x980880480380,0x3b6d1b55b6dcb36d8172bfba156c8ab80e86b6c03e84e8e506f430800e1d8350768aa7360cdb76e),(4,0x931921911901,0x1b6edcc008a3f54dac1a2689d86000755e88d77650328906c9803aad18b036db76),(4,0x281181081941,0x36dbb10ed9b6db3084dc26186ffdd1363b9effd02cdb78402364746a),(4,0x981881481381,0x6dc04362820072fba046002e7f6a91801bf8fb286c02ff17ea109b001a5bed607d76e807e),(4,0x932922912902,0x1b6c00f97afc36c00ba350566db706c50034d8005c1bf9b41ebe6c550478ae0035c3a22c05b4e1012),(4,0x282182082942,0x2009ad7fa6a1cb36146f3dc1b648315d0d30c0011d3dd0be9a30000a53fdc60008223f136c1e),(4,0x982882482382,0x1b64a30039887d26c0005cfed0403f664334d983db7940cb1d0d39b866c00fc8fe04360181b3fa6),(4,0x933923913903,0x362ec3a371fd84432680a6d80022ede850db2218b29b93680cc09a7c00378d1aa201a31c00351e4016d9a),(4,0x283183083943,0x50988c192d18239800d775801314dcf001ceed10da0ef006ea02cc40e6007f750830181fb27e),(4,0x983883483383,0x5a80d86421bf4601d2af800324ffd79add73e41ba602514b404a46c03d6ec039841aef766c5032),(4,0x934924914904,0x6d8065380041ba1adb6ac80320f6023000236fe34c01945c851b402ce2fd409c2821401c78b4c6),(4,0x284184084944,0x1b00023ff936095ab1d0d40195bc00053dd25cc0df79b14c42b6c00a686c03b0f2af000b3f90266d5193e9a3064f8d9a5be),(4,0x984884484384,0x300196f9a08d3e0002c2be5c990b05f321a9b627d68d9b3601307bf236c9122e800577800117720e6d92),(4,0x307207107007,0x36a09b0db247eb5818b10c50695d00014bf92d8c4b7686e6034ffc87100173e501a),(4,0x17907707407,0x136004d81e29b26a8dfa0079b600ebcfbc3604bbc0042dd129b6f9368a626c05136b02a),(4,0x417317217117,0x1804aad256c33e3f7d1d1000ae7fc3bb761d26c000c1bc89c2200786d10db0e208deb04a),(4,0x127027917717,0xe03dd2dd06b0b80fb189b601db53fe60185cf0001fdfcd9b98484f7a688b7e66c39b3cdf260234bdca),(4,0x727427327227,0x30810c87c6d82a0d03b360008abc934369e84a6d188603c0f634c5002),(4,0x237137037927,0x1890ec00c1b9f1a3d988e824db78b1a92e909010247433360315ba7b26c00298fab3603c65a83a),(4,0x937737437337,0x9b72b003ae7ba4529a364f6db474c05774d10644e60900d7b1ed16c0b0edd84a),(4,0x347247147047,0x60f26e64257e8f9051ba00009fff49b64c51bc4025a0fd04e83628800297fe20cd6ba19a),(4,0x77947747447,0x9b600f53cdebe410cdb0079fef18800c7ec000455b1a245e62986e4cd215d4701253a12),(4,0x477377277177,0x4143c810c0284390373a11627ec3918019d1da0e68956dd19886005edb7d1e90914bf421b700c63aec02),(4,0x187087977777,0xc29316000a3dd8229b573600c230005a7d06260f677e869b002c8be4d3947eba202218ceb011b62dac99201a),(4,0x787487387287,0x86de2c41b0d136803949be894af1d8316306047d9fa08490fe648c280cf4e7202b257e688e),(2,0x987887,0xc0d0a3a4843f4c2397cc191b6dca)]),(2770568,[(4,0x930920910900,0x1b6d841037b9ffa31d0400ae805b6000b183e1ec8e0c513cf66c5066b61059600181746ae),(4,0x280180080940,0xdb736c01e84bc130b15a50641804d5d0f536c84a7e600144ff444d3f4370a64f00c7426),(4,0x980880480380,0x6e69c0c2ea0a4e5fb4b007800d0b3f0db35b059e9a411b60c10a3e948d116005f39a0408760114e4d8dfe),(4,0x931921911901,0x6d82d2c1344552f280136003933fd360004d5eeac180e19d8e4db78cd8013df580c61c2),(4,0x281181081941,0xc1945800c5f4f60819a27fe6c0688f9053054cd11b0b053a304211c4ef3d81bd808f8fbb6),(4,0x981881481381,0x8014b7a811b6d800341fb4dbd232223a2c8003294fe5410eb700097b4d4c07ebedd6d80103e9ae),(4,0x932922912902,0x62fa4fb0000593f4405535d4219826268cd6c8278b9cede2306c0ef3c6f54f083e49b006d406270741a),(4,0x282182082942,0x46c5881d2d4d43990000555f930379fb6ae6c09a91f7c601c434a4c316003600d2d800179f45a),(4,0x982882482382,0x604ecdb00d40d8defda2d804fe7b610061cad354d8222cf50636d9a61b641400093ef7032),(4,0x933923913903,0x188e60c000893f8ba418a906c00991bf9b63193b000d8d74039903566001283f14d80492d10d8045f5a32),(4,0x283183083943,0x3600d4d0fd961a18e9498ab27e6a60af3ed8a98023461fa6c07097d824006dc7fd324e801993686e),(4,0x983883483383,0x36000303f2545679b666e682441b42100ff73b608180511074508d51ad30209ea186c1e52eda0a),(4,0x934924914904,0xdb0001a03c0729b9a20fc3800028af411b7ee6db61800938d1d50c069c58001051a51b040e7612e),(4,0x284184084944,0xd804fb0f7480bf79ba68080a629b6003077c443041b67b240800e17fb7ad0db68e),(4,0x984884484384,0x604e00fa780011bb60dc6f5747e8802dbcd40110789077d0eca1808765e884c0016f7c9364106ab87d026dca),(4,0x307207107007,0x364866f3bc01767b404339f21b713dfe40c9b30d0db6ed087f426600999dfba),(4,0x17907707407,0xc72ef8010a7e82240bdbe074320bf7d805cc3fdcd8469e005d1a83a6d98836db01a64c7fa6d9980761edda),(4,0x417317217117,0x1a50013277a00574d3c19a03690f280d024ed41cbc99600b068846011cd6d00a21b00a21a1b640d6ab3a0a),(4,0x127027917717,0x18a94e7eed8723d7d18a005c9d8a301578d40536858ac79e9804fa3d83b6c01db7ed9962ba1e2),(4,0x727427327227,0x68be31346269b74c58a3800e04d04c0ecf5b4189b701e143d024006b9e0001bc7f2725c6d90c8c36008158001d2f21ee),(4,0x237137037927,0x605d6f003f3ba2121b14db6220cb19bec58ee721905854f485b9bf90969b436c229e5052),(4,0x937737437337,0x1002c0f6cdb4d7f000b93481988dcb859fcc137b0478eef208b6f9cd3a541b56),(4,0x347247147047,0xc5ce1e002fb6e82f1c18a38fc800996e42cc3401cc16a689f970007c3a87a8c2fe861072a18032d680b0b2bc016a8f43a),(4,0x77947747447,0x4c13041a8ab61c43610dafcb0192c0d1b868d8bc5000eadf4436c2845af2029419afe38004bdd046011d7a2a),(4,0x477377277177,0x40e03342086fd2601bdf302341b609b23840cf3c01008f44a859000234bc8c04307316),(4,0x187087977777,0x30b02357a9d414c1dfbea0a900717e82361c199400d304eab42204e6005a5afe4479350a3676bc58001f4f436),(4,0x787487387287,0x40037dd435fe8131a1800212d4098863510c1f0ebfd87b3614609c0008e1e86988a5fb149827ee8e113042),(2,0x987887,0x186173133402086c8436ef60717f00051bfaa)]),(2541192,[(4,0x300200100000,0x4db84c001877ea9902dc693a114329127e41a26d9adb6a83fcc338e12fa821b001f0fba),(4,0x10900500400,0x380aa1d6866001f2baf44c0893f6846de881208974149870df2e8a54001541f7cfc4423db0c0007cda3990c552da6a),(4,0x410310210110,0x36c26e66db0460edf5a36d936de323004fe600012f684e6c003cf7e89b608c3004e9b4871c3b018bf9e2),(4,0x120020910510,0x36db07880001757a24076febdc980927c00256bcd0860f0080e7a841b7cf1402d898027f3a19ca005cbd822),(4,0x520420320220,0x26da1b00f86d116d8216f003b3ebf8a2e2980f442b00384d41f38b675060e6d80672e3c8c7d4580269ba02),(4,0x230130030920,0x1b402eb7fe8ea830a61f2069000b05bd9ec1a44fecd3601412cffa8053dbdfa41e6c600465d254171be6ede),(4,0x930530430330,0x13000113fc0a1800651bc59814c7a1d27064c7a6e8004fae881eb398a6db45b6de2),(4,0x340240140040,0x6083db03a1814367ce8352a4d18b6127be6c9300b1ec000641a70874345f72669ee6db022ffdf6049b6d9a),(4,0x50940540440,0x203d19a23b60016578bcdbc6dbe4db022b6c3729b6e6da2),(4,0x450350250150,0x1434fdb3836142fa643d4d96db07d0262ae3840c58d49d00095ff079b60981b30d1c2946a),(4,0x180080950550,0x9b6c12496103e48bb9b7428180cb9dfd99b0106f87b266006657dd940f3626c0368e0008bb476),(4,0x580480380280,0x1b6015c84fa58194fb776d9c8e9e42440001527c51712d199b689421a000df87f86c4c6b1a84a),(4,0x101001980880,0x21b6d81e59d0f001bdc744788d9a6c001097bc646dbe36d9a6dc1007057a1a),(4,0x501401301201,0x1b60030c78bb2304d886ef80090ed10f9390293f6d0550c05383a21801f8f609e410bb63113f4700117f9006),(4,0x211111011901,0x10da9a86891b72b6d69085d3d988759e00056cf75b0bab6f729436d8b611087426),(4,0x911511411311,0x6c80f4eea026d44a40a57802c0e6821b6098054ded001b049b3dbc4c2f4779b36da01420ffa22),(4,0x321221121021,0x34f08084f7840a84380827e018683a526c015cf481561d3ee8d56c2441e002577f3720d801867a2a),(4,0x31921521421,0x2300216abc546db65362ac001d54ec0d10dbb6d998db1fa4336d832c77ea1ea383cdb2),(4,0x431331231131,0x991b0013597c2a1b6dbf37028adba84a4aae005a3be2fc53e79a272056400e8b30617edd2),(4,0x141041931531,0xd80ad056a1ac87548736736c02ca07400fef4007c3a3aa1b6d9114051016a77b94db46),(4,0x541441341241,0x30007ddc000a75a634010f97446d9caf1d404db948c3098700028dd8558745ee609a6a30d82),(4,0x251151051941,0x20224f00098fa38db6d12010a3ce130779b14d8008b97c360396600b3fa8026179ffa1c644e004c665012),(4,0x951551451351,0x980515a80ba06d1b2e26346e8c0f24fa024989e1fb4c5b6198407840ea6d8e75e88b0d83b816c2066),(4,0x381281181081,0x1001609e4c05c03f60e105800a1b74c36ad3708e4cc0341f20e64061a2),(4,0x981881581481,0x8db518629b666ab8fe8785956013d590d933165be60b28dce8d530acc7b836000479f92),(4,0x302202102002,0x26db8a000a3df45a6c0004fbf320065cd0d6d80bfd9600023fd18d800e8b60536db9b0caefc000c31a32),(4,0x12902502402,0x220106e2e8909fbdb56cf42b801fb3d08f07109e000263d399b01ca8b48308db001ed3f9a50f5299ba62),(4,0x412312212112,0x6db74605d5ba4260bbae8e0db0025c3faa40004a3f929bc6a1b7640002f7792),(4,0x122022912512,0x8c05eee86249100ed0626db62803d79a426030bca0818f58094be6c9820430302cec32),(4,0x522422322222,0xe3e1779a38780643c4998f3ab4149b651bc58e480ac8d90c25068b496800f05f41a),(4,0x232132032922,0x25bf477a003bf5e49818b3e077c387811472db661affa37491b1323600400e8f50ad5fa52),(4,0x932532432332,0xdb6dea6c1281e001951f66c03e77a4a8100a6c28907d02c7195a3626dba),(4,0x342242142042,0x3009fcd8c760dd134689b60ba27dc3c100023a7e0c602871643d58b5efc00297b4e736dbb5b0f957c001163a7a),(4,0x52942542442,0x286c0c55073779b6ee6da9400b4f0825d43504ec0a7b9ee931139c80a95cc86d92),(4,0x452352252152,0x26ddad20e910c0f65e8a63220600146e869b0008cd78980b15800463a3a306c49b2),(4,0x182082952552,0xc83d8002861ec4c526700018e7f5b10f3cfcc1542b24074a0c02b07d04b50db34618640effd212a8c800583f43a),(4,0x582482382282,0x8d811b000207bd19b7c2fab00cbbb089241c2ba1f0103000ab5f270b57f64f6db26),(4,0x103003982882,0x182f1b46aec19369c9b0021a7be0b23cc0028e0f96405449a32c3601c3db08f91b05794d1696b6c00a1d7c2),(4,0x503403303203,0x601bf86ff5a046999189e40188c1798af6c6464a6c224fdbd4c003d67cb3601e55ea0a1f0ed00016aff2),(4,0x213113013903,0x800026b79ac08ac1ec988a03afb067429b603883f7cb36ccdca7d06c887fc00b2bdb29ccb48ece8023e6),(4,0x913513413313,0xdb9308056df0e815408587800d98d2540a06e9b010cbf0000851f6976a600a57a126c02fd769e4c000860fc6),(4,0x323223123023,0x10cd9ec5d40c400be88f7710d800ed5fe10c016cea1290c8dac0f56c0005f3ee8400a7ba4006c491a3982),(4,0x33923523423,0x368ab0e0017ce8aa1805c8eb002605b668a4d8261364c0064efa02362e7927d16986c6f001446b0126e01ee4da5a),(4,0x433333233133,0x4c3bf4b983500494e106a800c2af72fc860124fb449818c731d18f340db151b129faec62),(4,0x143043933533,0x21bf742037b4346f790c02891fa0e2005cce88ccee19c0004417fb4095ce005b3b40c900169f602e80aa2ec0a),(4,0x543443343243,0x23000114bdc46ec4000130bcd6c00353f8a6cada56f4011b6c1086e5b6db96),(4,0x253153053943,0x801c27b130213590c58f5ba3646d8238aaba25363a1cadc860c0003ee1fccdb0580f95fba6),(4,0x953553453353,0xd8520ec0011874808dac61dac00c8d8030887891b0028643d5cc22ac74a646000228be9cc091ef430a9980407a0a),(4,0x383283183083,0x26db01d8f9feba63e6f9304f4bf20ec4364db002051f148d800eaebf4995391a392309fded25e),(4,0x983883583483,0x22987361be59219b0036ee7e08031c77fb5a41fae21ddac0011c5a1a6db76919a),(4,0x304204104004,0x432e9c8311b668a36e0102b4432b79ab06d9ed911b6688c4d8051dbdba),(4,0x14904504404,0x60bfe3a72802888ec226d8f481bf609122d1d069b1e715800294d401698000b33ddbc103000827fe13032d7b26),(4,0x414314214114,0x4042ef604407200024a1e29b7c2024dce100a40878d2085b222773e4009b6f95f4b40028e3da2),(4,0x124024914514,0x220c44ada0366d8a0f878037d71fa361277b003b67c14c0bb7e000285fe311c3f4122030c3e40947052993c80a),(4,0x524424324224,0x1870dcefb67310331e8d4d197a6a7798362eb0390e4db6442b11e000f8d3d136d9e4929b4376daa),(4,0x234134034924,0x9b0a3fbe3a2b3015cfdf26041a7b46d8b50dc00177ba02a1b000f24fa5898e3a0b360115ebe846009ffd8a),(4,0x934534434334,0x2301f0f80036abdc80006dff4c281a2601dd8be68b0376d86c26fb40ae4836e0cc10c1d1a52),(4,0x344244144044,0x1052d268f9980170bfeef894fc00b587b158aaefba4d8163a9d116db74c63d2c00a29328348c0029ffea),(4,0x54944544444,0x4097b9aac2c9c0294d2de236d5b40b045360d9828dc8000a5cbe0401b5e4be0f28034fb61b9b006c0f50a6),(4,0x454354254154,0xd9976c3a83b2176402484cbeaa0308c87ea80f4fee02e60ad52d148a05481cd3936ed21b68e),(4,0x184084954554,0x600968e834db66886c4d42a61b420098117e2169ea0688010bbd82),(4,0x584484384284,0x6cdf7a600074f840690d800138ff14de2c03f6bdd2640f9803fa70824d0000fb5e0a1976746c991da),(4,0x105005984884,0xdb6c4a1b6a931e8eeda3b0b2b8000a1df44869a83666f6213714e4056db766c0029ef92),(4,0x505405305205,0xda878305bd0cd30083fc87ac1b60001277c3241b230db4536d8086d92),(4,0x215115015905,0xc9ba1e0400d4cb7d3d07b723f6e20179fdb749b60181effd37e6c019735084c1e07801c4fa8729f7cdd2),(4,0x915515415315,0x430dc49e4056c50226d835587da1a6049ce0014268ac209e8001543eedb6d1f98567e6adb412c0da81a),(4,0x325225125025,0x14282df4567422db600beedfb26df3b0db62cc537a1a981b91e0004793c5c817c35066db00004cfe6e),(4,0x35925525425,0x4c052ffb0420065f17e098020d5f84c0651600061fa32340c0014f4f536dd936eec1d7ec2016),(4,0x435335235135,0x60fd7402906272a37303a103f3b5b024f2d35360221f6462042fb0649824f3a1c9b03beeafe0e),(4,0x145045935535,0x34242c5f431469a600fa742726dcdb1720bd5fcc0db669b00560d1c8c176fbf6),(4,0x545445345245,0x3131cea18c029be0016ff43adb466e5e3d7441b001e13f8cd9e7dcb2d0cdb7acc75c3a1a1011f63a85a),(4,0x255155055945,0x11b0005903f0db78cc013fb00115b0800c4e6cc01130324084d800042de661c56698f3241b63da656c12),(4,0x955555455355,0x8001fdfc5608bfa832237cb00027abc13600644f5440003afbc5ca527005a7a4aa2346c9e),(4,0x385285185085,0x2300b9ba410029a5f844090ef00a1c5e6b301ce84688994033078a2024d9ad093019cb08150612360004a9a6a),(4,0x985885585485,0x238b01357421b0e688d826613017dc1b6cd0e53600425a4b0e5df00133744a9a23f1473476db68e),(4,0x307207107007,0x1b6dd21b7ca50f5820031fb50f4d94208a029b006d0a3fd60595a3a),(4,0x907707507407,0x6095e8d00853a726d82006898c5143ec12402d6d836da261613d81902e473b096),(4,0x317217117017,0x2100adbe0e8736028873e461b001216fb9a5d000ba23303e9e001f6f4028db15a0c68ffec252fdba326),(4,0x917717517417,0x15aae6dc9b6e914302b64fc81125cf00299cfe2e6c0106ffb1236e941b6210ede),(4,0x327227127027,0x11802bbd41cc988c007fbdca08d2e41bc48e1d181bbe79a6100857d152364cc039a7a32),(4,0x927727527427,0x20069de000dfcfba46d910cf5cdf501231d31e789b01e77bf5829878017f09e4c98181187001596c02),(4,0x337237137037,0x21b94810d1ba21b0027a7e4b600196f8ac4000bbfbd844c350fdb61d11e201a2da5a),(4,0x937737537437,0x3664a6e001421a61827d68a998188bd5b08603b82e60b44a7b00434d25314e81a701cdcd805aebfaa),(4,0x347247147047,0x1b500aaa00c90104009531f86506d8191c65a118019d6c001231a3b980224f463701acf5696ca39fa000260be89ba026),(4,0x947747547447,0x4db724601607a81a60815d4003f4b21aa7070411bba0136ed31919f904300b2dedba),(4,0x357257157057,0x6a3a004a8fac1260986c2026611a7806073ee861809c3f6ecd0000f77a3483b1a37421b432822),(4,0x957757557457,0x1b0026d47db6c1db6b36c0f7943430d951dfce08049b6010a3db1b00339bf771830f044d60230a910c0005d5a42),(4,0x377277177077,0x200029d5f35b649c06720d56d903a36f730b2fe6d156db649b2849b21103a82a),(4,0x977777577477,0x101bcf9c1b6d939b90132587a498f04b605cdb7480003167f0cc569ba1060c1fe43b446),(4,0x387287187087,0x36c01e2e8f15b08e662d8a5871de629861a4c001549a121087dda5d8736c006833ed36ed304d75c000557a5a),(4,0x887787587487,0x40e32b9f3f3001197f99408335e790e4db608449a3b480153e5a0336c025c13e01b3643c05af8f416),(1,0x987,0x227e3408e86d0546431a822)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g46ok : ∀ e ∈ c10g46, c10valid e = true := c10good c10g46
set_option maxRecDepth 50000 in
def c10rows : List ExplicitEntry := (((((c10g0 ++ c10g1) ++ (c10g2 ++ (c10g3 ++ c10g4))) ++ ((c10g5 ++ (c10g6 ++ c10g7)) ++ (c10g8 ++ (c10g9 ++ c10g10)))) ++ (((c10g11 ++ (c10g12 ++ c10g13)) ++ (c10g14 ++ (c10g15 ++ c10g16))) ++ ((c10g17 ++ (c10g18 ++ c10g19)) ++ (c10g20 ++ (c10g21 ++ c10g22))))) ++ ((((c10g23 ++ (c10g24 ++ c10g25)) ++ (c10g26 ++ (c10g27 ++ c10g28))) ++ ((c10g29 ++ (c10g30 ++ c10g31)) ++ (c10g32 ++ (c10g33 ++ c10g34)))) ++ (((c10g35 ++ (c10g36 ++ c10g37)) ++ (c10g38 ++ (c10g39 ++ c10g40))) ++ ((c10g41 ++ (c10g42 ++ c10g43)) ++ (c10g44 ++ (c10g45 ++ c10g46))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 19)
    (selected : c10mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2520210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=9) (cut:=7) (depth:=3)
    (prefMode:=c10pref) (by decide) c10rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend c10g0ok c10g1ok) (goodAppend c10g2ok (goodAppend c10g3ok c10g4ok))) (goodAppend (goodAppend c10g5ok (goodAppend c10g6ok c10g7ok)) (goodAppend c10g8ok (goodAppend c10g9ok c10g10ok)))) (goodAppend (goodAppend (goodAppend c10g11ok (goodAppend c10g12ok c10g13ok)) (goodAppend c10g14ok (goodAppend c10g15ok c10g16ok))) (goodAppend (goodAppend c10g17ok (goodAppend c10g18ok c10g19ok)) (goodAppend c10g20ok (goodAppend c10g21ok c10g22ok))))) (goodAppend (goodAppend (goodAppend (goodAppend c10g23ok (goodAppend c10g24ok c10g25ok)) (goodAppend c10g26ok (goodAppend c10g27ok c10g28ok))) (goodAppend (goodAppend c10g29ok (goodAppend c10g30ok c10g31ok)) (goodAppend c10g32ok (goodAppend c10g33ok c10g34ok)))) (goodAppend (goodAppend (goodAppend c10g35ok (goodAppend c10g36ok c10g37ok)) (goodAppend c10g38ok (goodAppend c10g39ok c10g40ok))) (goodAppend (goodAppend c10g41ok (goodAppend c10g42ok c10g43ok)) (goodAppend c10g44ok (goodAppend c10g45ok c10g46ok)))))) hp hl selected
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
      have hb₀ : (signature ((Nat.digits 10 p).take 1)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 2520210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 2520210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 2520210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 2520210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 2520210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 2520210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2520210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2520210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2520210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2520210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using hcount) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H4_R1_H1_R1.H1 := CryptPrime.PacketNew.excluded
