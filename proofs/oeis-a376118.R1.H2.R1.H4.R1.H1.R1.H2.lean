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
def c1pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (2520210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6003210))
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
    (hmod : (signature ((Nat.digits 10 p).take 1)).sum % 2 = 0)
    (hrange : 2520210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 6003210) : p ∈ ([] : List Nat) := by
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
def c2pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (2520210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6003210))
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
    (hmod : (signature ((Nat.digits 10 p).take 2)).sum % 2 = 0)
    (hrange : 2520210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 6003210) : p ∈ ([] : List Nat) := by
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
def c3pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (2520210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6003210))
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
    (hmod : (signature ((Nat.digits 10 p).take 3)).sum % 2 = 0)
    (hrange : 2520210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 6003210) : p ∈ ([] : List Nat) := by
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
def c4pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (2520210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6003210))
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
    (hmod : (signature ((Nat.digits 10 p).take 4)).sum % 2 = 0)
    (hrange : 2520210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 6003210) : p ∈ ([] : List Nat) := by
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
def c5pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (2520210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6003210))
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
    (hmod : (signature ((Nat.digits 10 p).take 5)).sum % 2 = 0)
    (hrange : 2520210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 6003210) : p ∈ ([] : List Nat) := by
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
def c6pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (2520210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6003210))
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
    (hmod : (signature ((Nat.digits 10 p).take 6)).sum % 2 = 0)
    (hrange : 2520210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 6003210) : p ∈ ([] : List Nat) := by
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
def c7pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (2520210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6003210))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(3670016,[]),(3571712,[]),(3162112,[]),(3293184,[]),(3588096,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(2885120,[]),(2995712,[]),(3061248,[]),(3585536,[]),(2901504,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(3261952,[]),(3032576,[]),(3327488,[]),(3670144,[]),(3571840,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(3580032,[]),(3162240,[]),(3227776,[]),(3293312,[]),(3588224,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(3671168,[]),(3572864,[]),(3581056,[]),(3163264,[]),(3228800,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(3294336,[]),(3589248,[]),(2885248,[]),(2950784,[]),(2893440,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(2958976,[]),(2795136,[]),(2995840,[]),(3061376,[]),(3585664,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(2901632,[]),(2967168,[]),(3262080,[]),(3032704,[]),(2803328,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(3327616,[]),(3575816,[]),(3194888,[]),(3325960,[]),(3670536,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List ExplicitEntry := [(3572232,[]),(3162632,[]),(3293704,[]),(3588616,[]),(3671560,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
abbrev c7g10 : List ExplicitEntry := [(2917896,[]),(2983432,[]),(3048968,[]),(3573256,[]),(2889224,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g10ok : ∀ e ∈ c7g10, c7valid e = true := c7good c7g10
abbrev c7g11 : List ExplicitEntry := [(2897416,[]),(3163656,[]),(2934280,[]),(2999816,[]),(3294728,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g11ok : ∀ e ∈ c7g11, c7valid e = true := c7good c7g11
abbrev c7g12 : List ExplicitEntry := [(3065352,[]),(3589640,[]),(3670088,[]),(3571784,[]),(3162184,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g12ok : ∀ e ∈ c7g12, c7valid e = true := c7good c7g12
abbrev c7g13 : List ExplicitEntry := [(3293256,[]),(3588168,[]),(3576392,[]),(3195464,[]),(3326536,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g13ok : ∀ e ∈ c7g13, c7valid e = true := c7good c7g13
abbrev c7g14 : List ExplicitEntry := [(2885192,[]),(2922056,[]),(2987592,[]),(3053128,[]),(3577416,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g14ok : ∀ e ∈ c7g14, c7valid e = true := c7good c7g14
abbrev c7g15 : List ExplicitEntry := [(2930248,[]),(2995784,[]),(3061320,[]),(3585608,[]),(2901576,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g15ok : ∀ e ∈ c7g15, c7valid e = true := c7good c7g15
abbrev c7g16 : List ExplicitEntry := [(3196488,[]),(3262024,[]),(3032648,[]),(3327560,[]),(3575944,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g16ok : ∀ e ∈ c7g16, c7valid e = true := c7good c7g16
abbrev c7g17 : List ExplicitEntry := [(2793608,[]),(3195016,[]),(2801800,[]),(3326088,[]),(3670664,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g17ok : ∀ e ∈ c7g17, c7valid e = true := c7good c7g17
abbrev c7g18 : List ExplicitEntry := [(3572360,[]),(3580552,[]),(3162760,[]),(3228296,[]),(3293832,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g18ok : ∀ e ∈ c7g18, c7valid e = true := c7good c7g18
abbrev c7g19 : List ExplicitEntry := [(3588744,[]),(3576968,[]),(2794632,[]),(3196040,[]),(2802824,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g19ok : ∀ e ∈ c7g19, c7valid e = true := c7good c7g19
abbrev c7g20 : List ExplicitEntry := [(3327112,[]),(2918024,[]),(2983560,[]),(3049096,[]),(3573384,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g20ok : ∀ e ∈ c7g20, c7valid e = true := c7good c7g20
abbrev c7g21 : List ExplicitEntry := [(2889352,[]),(2954888,[]),(2926216,[]),(2991752,[]),(3057288,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g21ok : ∀ e ∈ c7g21, c7valid e = true := c7good c7g21
abbrev c7g22 : List ExplicitEntry := [(3581576,[]),(2897544,[]),(2963080,[]),(2799240,[]),(3163784,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g22ok : ∀ e ∈ c7g22, c7valid e = true := c7good c7g22
abbrev c7g23 : List ExplicitEntry := [(2934408,[]),(3229320,[]),(2999944,[]),(3294856,[]),(3065480,[(1,0x0,0x425a19432)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g23ok : ∀ e ∈ c7g23, c7valid e = true := c7good c7g23
abbrev c7g24 : List ExplicitEntry := [(3589768,[(1,0x0,0x36021a2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g24ok : ∀ e ∈ c7g24, c7valid e = true := c7good c7g24
set_option maxRecDepth 50000 in
def c7rows : List ExplicitEntry := ((((c7g0 ++ (c7g1 ++ c7g2)) ++ (c7g3 ++ (c7g4 ++ c7g5))) ++ ((c7g6 ++ (c7g7 ++ c7g8)) ++ (c7g9 ++ (c7g10 ++ c7g11)))) ++ (((c7g12 ++ (c7g13 ++ c7g14)) ++ (c7g15 ++ (c7g16 ++ c7g17))) ++ ((c7g18 ++ (c7g19 ++ c7g20)) ++ ((c7g21 ++ c7g22) ++ (c7g23 ++ c7g24)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 13)
    (selected : c7mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0)
    (hrange : 2520210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6003210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=6) (cut:=7) (depth:=0)
    (prefMode:=c7pref) (by decide) c7rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c7g0ok (goodAppend c7g1ok c7g2ok)) (goodAppend c7g3ok (goodAppend c7g4ok c7g5ok))) (goodAppend (goodAppend c7g6ok (goodAppend c7g7ok c7g8ok)) (goodAppend c7g9ok (goodAppend c7g10ok c7g11ok)))) (goodAppend (goodAppend (goodAppend c7g12ok (goodAppend c7g13ok c7g14ok)) (goodAppend c7g15ok (goodAppend c7g16ok c7g17ok))) (goodAppend (goodAppend c7g18ok (goodAppend c7g19ok c7g20ok)) (goodAppend (goodAppend c7g21ok c7g22ok) (goodAppend c7g23ok c7g24ok))))) hp hl selected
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
def c8pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (2520210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6003210))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(3670016,[]),(3571712,[]),(3162112,[]),(3293184,[]),(3588096,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(2885120,[]),(2995712,[]),(3061248,[]),(3585536,[]),(2901504,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(3261952,[]),(3032576,[]),(3327488,[]),(3670144,[]),(3571840,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(3580032,[]),(3162240,[]),(3227776,[]),(3293312,[]),(3588224,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(3671168,[]),(3572864,[]),(3581056,[]),(3163264,[]),(3228800,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(3294336,[]),(3589248,[]),(2885248,[]),(2950784,[]),(2893440,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(2958976,[]),(2795136,[]),(2995840,[]),(3061376,[]),(3585664,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(2901632,[]),(2967168,[]),(3262080,[]),(3032704,[]),(2803328,[(1,0x7,0x4eba3870ed5a5a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(3327616,[(1,0x7,0x36d8df2)]),(3575816,[]),(3194888,[]),(3325960,[]),(3670536,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List ExplicitEntry := [(3572232,[]),(3162632,[]),(3293704,[]),(3588616,[]),(3671560,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
abbrev c8g10 : List ExplicitEntry := [(2917896,[]),(2983432,[]),(3048968,[]),(3573256,[]),(2889224,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g10ok : ∀ e ∈ c8g10, c8valid e = true := c8good c8g10
abbrev c8g11 : List ExplicitEntry := [(2897416,[]),(3163656,[]),(2934280,[]),(2999816,[]),(3294728,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g11ok : ∀ e ∈ c8g11, c8valid e = true := c8good c8g11
abbrev c8g12 : List ExplicitEntry := [(3065352,[(1,0x7,0x103eaf7a91aa)]),(3589640,[(1,0x7,0x1ce3729b22a)]),(3670088,[]),(3571784,[]),(3162184,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g12ok : ∀ e ∈ c8g12, c8valid e = true := c8good c8g12
abbrev c8g13 : List ExplicitEntry := [(3293256,[]),(3588168,[]),(3576392,[]),(3195464,[]),(3326536,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g13ok : ∀ e ∈ c8g13, c8valid e = true := c8good c8g13
abbrev c8g14 : List ExplicitEntry := [(2885192,[]),(2922056,[]),(2987592,[]),(3053128,[]),(3577416,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g14ok : ∀ e ∈ c8g14, c8valid e = true := c8good c8g14
abbrev c8g15 : List ExplicitEntry := [(2930248,[]),(2995784,[]),(3061320,[]),(3585608,[]),(2901576,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g15ok : ∀ e ∈ c8g15, c8valid e = true := c8good c8g15
abbrev c8g16 : List ExplicitEntry := [(3196488,[]),(3262024,[]),(3032648,[]),(3327560,[(1,0x7,0x1a034686db26)]),(3575944,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g16ok : ∀ e ∈ c8g16, c8valid e = true := c8good c8g16
abbrev c8g17 : List ExplicitEntry := [(2793608,[]),(3195016,[]),(2801800,[(1,0x7,0xc22a8e80b6025df9a)]),(3326088,[(1,0x7,0x808206801087a12)]),(3670664,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g17ok : ∀ e ∈ c8g17, c8valid e = true := c8good c8g17
abbrev c8g18 : List ExplicitEntry := [(3572360,[]),(3580552,[]),(3162760,[]),(3228296,[]),(3293832,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g18ok : ∀ e ∈ c8g18, c8valid e = true := c8good c8g18
abbrev c8g19 : List ExplicitEntry := [(3588744,[(1,0x7,0x619820212)]),(3576968,[]),(2794632,[]),(3196040,[]),(2802824,[(1,0x7,0x807277f2b210d89e100a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g19ok : ∀ e ∈ c8g19, c8valid e = true := c8good c8g19
abbrev c8g20 : List ExplicitEntry := [(3327112,[(1,0x7,0x46fc28182)]),(2918024,[]),(2983560,[]),(3049096,[(1,0x7,0x6074fa20110a00e)]),(3573384,[(1,0x7,0xd84a23a41905e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g20ok : ∀ e ∈ c8g20, c8valid e = true := c8good c8g20
abbrev c8g21 : List ExplicitEntry := [(2889352,[]),(2954888,[]),(2926216,[]),(2991752,[]),(3057288,[(1,0x7,0x86a17e5042)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g21ok : ∀ e ∈ c8g21, c8valid e = true := c8good c8g21
abbrev c8g22 : List ExplicitEntry := [(3581576,[(1,0x7,0x902301f3c6)]),(2897544,[]),(2963080,[]),(2799240,[(1,0x7,0x603e4d158c02)]),(3163784,[(1,0x7,0x86f109d79aa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g22ok : ∀ e ∈ c8g22, c8valid e = true := c8good c8g22
abbrev c8g23 : List ExplicitEntry := [(2934408,[(1,0x7,0xdb52c1a2)]),(3229320,[(1,0x7,0x184f2da19b2802)]),(2999944,[(1,0x7,0x1b6c1366)]),(3294856,[(1,0x7,0xdf0829c00565fae)]),(3065480,[(4,0x3210,0x100140e86f342d5cd21c9b6610c130db21dd3d3126c08daa),(3,0x754,0x280150b90426d14dd60a5f426611c7d156dc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g23ok : ∀ e ∈ c8g23, c8valid e = true := c8good c8g23
abbrev c8g24 : List ExplicitEntry := [(3589768,[(4,0x3210,0x1356803f5b14c4281b4d92a00324fb0a0f767c5bd860508e),(3,0x754,0x270d356ce9f169098666e13209967efa5a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g24ok : ∀ e ∈ c8g24, c8valid e = true := c8good c8g24
set_option maxRecDepth 50000 in
def c8rows : List ExplicitEntry := ((((c8g0 ++ (c8g1 ++ c8g2)) ++ (c8g3 ++ (c8g4 ++ c8g5))) ++ ((c8g6 ++ (c8g7 ++ c8g8)) ++ (c8g9 ++ (c8g10 ++ c8g11)))) ++ (((c8g12 ++ (c8g13 ++ c8g14)) ++ (c8g15 ++ (c8g16 ++ c8g17))) ++ ((c8g18 ++ (c8g19 ++ c8g20)) ++ ((c8g21 ++ c8g22) ++ (c8g23 ++ c8g24)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 15)
    (selected : c8mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0)
    (hrange : 2520210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6003210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=7) (cut:=7) (depth:=1)
    (prefMode:=c8pref) (by decide) c8rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c8g0ok (goodAppend c8g1ok c8g2ok)) (goodAppend c8g3ok (goodAppend c8g4ok c8g5ok))) (goodAppend (goodAppend c8g6ok (goodAppend c8g7ok c8g8ok)) (goodAppend c8g9ok (goodAppend c8g10ok c8g11ok)))) (goodAppend (goodAppend (goodAppend c8g12ok (goodAppend c8g13ok c8g14ok)) (goodAppend c8g15ok (goodAppend c8g16ok c8g17ok))) (goodAppend (goodAppend c8g18ok (goodAppend c8g19ok c8g20ok)) (goodAppend (goodAppend c8g21ok c8g22ok) (goodAppend c8g23ok c8g24ok))))) hp hl selected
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
def c9pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (2520210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6003210))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(3670016,[]),(3571712,[]),(3162112,[]),(3293184,[]),(3588096,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(2885120,[]),(2995712,[]),(3061248,[]),(3585536,[]),(2901504,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(3261952,[]),(3032576,[]),(3327488,[(1,0x87,0x4c186b4e4008dba)]),(3670144,[]),(3571840,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(3580032,[]),(3162240,[]),(3227776,[]),(3293312,[]),(3588224,[(1,0x87,0x6da8c36dca)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(3671168,[]),(3572864,[]),(3581056,[]),(3163264,[]),(3228800,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(3294336,[]),(3589248,[(1,0x87,0x211bc7b0cc98a)]),(2885248,[]),(2950784,[]),(2893440,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(2958976,[]),(2795136,[(1,0x87,0x60d84d5bb8d6db36)]),(2995840,[]),(3061376,[(1,0x87,0x28008e2cc01b6dfa)]),(3585664,[(1,0x87,0x306e0154bf729b06)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(2901632,[(1,0x87,0x1b6f4218a)]),(2967168,[(1,0x87,0x8002bf3f6b603be74a)]),(3262080,[(1,0x87,0x992c0109f02)]),(3032704,[(1,0x87,0x907a0f2ba00db001171fca)]),(2803328,[(4,0x84838280,0x277761f1402cce6c9040c00193becd8409fb3c51f90e8d93e600d55ec9100194fa2900435997ca),(4,0x37270785,0x37ef6007f7db1832b8e64d81dcd600045dc0d0c0cb4b507c93141937400800953d59b0026af476c00176f92),(4,0x87775747,0x1b648a9c74343787895e618a68e0d83c021803f5840e92836e731f2ae000515b029b666d9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(3327616,[(4,0x84838280,0xdc7142b3a408c0078df8e38fc86002f15f226c5360ac47601b00599fd136057d73f56bef801c2702),(4,0x37270785,0x690d1b6621927377bdc8dbf180058df150533e00100df01184f5fba19b0005ccff2c1192),(4,0x87775747,0x60ec300511c25fd7300076978230079b74a80c3ed18b36c16724e83601f8c2f54573e86cd0b5eaf52)]),(3575816,[]),(3194888,[]),(3325960,[(1,0x87,0x403074ffa98b2ff983a)]),(3670536,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List ExplicitEntry := [(3572232,[]),(3162632,[]),(3293704,[]),(3588616,[(1,0x87,0x4da36da2)]),(3671560,[(1,0x87,0xc1a84c00470f20d92d1e2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
abbrev c9g10 : List ExplicitEntry := [(2917896,[]),(2983432,[]),(3048968,[(1,0x87,0x111e297bc0b6d1e)]),(3573256,[(1,0x87,0x6c9ff3bd0c1001d8712)]),(2889224,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g10ok : ∀ e ∈ c9g10, c9valid e = true := c9good c9g10
abbrev c9g11 : List ExplicitEntry := [(2897416,[]),(3163656,[(1,0x87,0x13007b2fd349427dbc812)]),(2934280,[(1,0x87,0x188f77314c06daa7d2)]),(2999816,[(1,0x87,0x10063bcc01463399752)]),(3294728,[(1,0x87,0x1b026b7b326dba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g11ok : ∀ e ∈ c9g11, c9valid e = true := c9good c9g11
abbrev c9g12 : List ExplicitEntry := [(3065352,[(4,0x84838180,0x40857c004c7e10859c2a6d12e4d86af36dbf3624319b810c19258192),(4,0x37170785,0x11c679c5da51360c506d101277b000434f44c8000427e4b636227f8d1995e8005f2f890355b97abe),(4,0x87775747,0x120db0400496bf9153214bfe0074bc29b784182a6608403b45d41e2)]),(3589640,[(4,0x84838180,0x46d1861ad771183e4f62f183365cdec34cc21af420304943001faf76dbb6),(4,0x37170785,0x1009fcc00295f1138502cfd1c899f4001b8ffd32141f21ca10cd06f1d81ac34e9c0018474a),(4,0x87775747,0x17c39b04c005bfea99c1ba28b007b8474a602fedecd40fcc00ebb3c19801fdfc8cbdc8d1b2)]),(3670088,[]),(3571784,[]),(3162184,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g12ok : ∀ e ∈ c9g12, c9valid e = true := c9good c9g12
abbrev c9g13 : List ExplicitEntry := [(3293256,[]),(3588168,[(1,0x87,0x36d9181009e)]),(3576392,[]),(3195464,[]),(3326536,[(1,0x87,0x4769b06)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g13ok : ∀ e ∈ c9g13, c9valid e = true := c9good c9g13
abbrev c9g14 : List ExplicitEntry := [(2885192,[]),(2922056,[]),(2987592,[]),(3053128,[(1,0x87,0x18cfe8260d1df406)]),(3577416,[(1,0x87,0x2eef081b6260e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g14ok : ∀ e ∈ c9g14, c9valid e = true := c9good c9g14
abbrev c9g15 : List ExplicitEntry := [(2930248,[]),(2995784,[]),(3061320,[(1,0x87,0x13c366022)]),(3585608,[(1,0x87,0x1434778bcdb2)]),(2901576,[(1,0x87,0x6db6a6d9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g15ok : ∀ e ∈ c9g15, c9valid e = true := c9good c9g15
abbrev c9g16 : List ExplicitEntry := [(3196488,[(1,0x87,0x50486c61a34a6)]),(3262024,[(1,0x87,0x3641646db2)]),(3032648,[(1,0x87,0x297f6f0c01b03ff6)]),(3327560,[(4,0x84838180,0x3603f5e8e58092db414d06ca57321926da185fa69a8e3fe01aa8d0db65046),(4,0x37170785,0x130077e7fb46dc2280082d8070c0b4c8a6e80988db76980bcba4a),(4,0x87775747,0x1009efec9a1f26826331d188db709604b602a732499b0755edca)]),(3575944,[(1,0x87,0x137a6115682e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g16ok : ∀ e ∈ c9g16, c9valid e = true := c9good c9g16
abbrev c9g17 : List ExplicitEntry := [(2793608,[(1,0x87,0x6ceac79a02a1b06)]),(3195016,[(1,0x87,0x400271fc11a7842336d05a)]),(2801800,[(4,0x84828180,0xc922836650c41d2e8f13007d9d187eb5002ba3d4193a07421fa2b6dbf6),(4,0x27170785,0x36da1374c20df6c07011ef3a7b30c0127af4593d4d840bba7d92),(4,0x87775747,0x735c0449cf18801c2094a1838c03a0880051af92835a730309647d41d138f60060da0920dd2)]),(3326088,[(4,0x84828180,0x16013eefb053141a943666d8286e5a9ef1407c86c1c8991400224fd9a),(4,0x27170785,0x14043e3c0047ef610142534ae07f90bba322c11103b5fd822c2838d42136f09b06),(4,0x87775747,0x184fa2fb236c1202c334934e01b30623ed8a9036d47444dd98a056)]),(3670664,[(1,0x87,0x19000503c82b6d442)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g17ok : ∀ e ∈ c9g17, c9valid e = true := c9good c9g17
abbrev c9g18 : List ExplicitEntry := [(3572360,[(1,0x87,0x6db17470b7743a)]),(3580552,[(1,0x87,0xdb95b6c03727412)]),(3162760,[(1,0x87,0x120de08dc2)]),(3228296,[(1,0x87,0x1013dc5a22db00181f9a)]),(3293832,[(1,0x87,0x15cce4188647a0a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g18ok : ∀ e ∈ c9g18, c9valid e = true := c9good c9g18
abbrev c9g19 : List ExplicitEntry := [(3588744,[(4,0x84828180,0x300eabdb9b6009e3f0c8388f8044639064a5bc03ca6888badb628c801914d3d483602d0f780c192),(4,0x27170785,0xb06dc398339fd826db1460daa6c8621c24b4126c90a040cef7d256dc2),(4,0x87775747,0x1185098f9e26800f4da2980f86f50473094dad215def0028dfc42000113f9b6db2)]),(3576968,[(1,0x87,0x8dd183577e402e)]),(2794632,[(1,0x87,0x1836c603f4ec2a)]),(3196040,[(1,0x87,0x327a461fc2274f6)]),(2802824,[(4,0x84828180,0x1631f9079b039ba69ccc8c9f1055ca072886d8c2929d04c2693df250df36db06),(4,0x27170785,0x46c6023fe42d4c7991a039b4726d91ba6800361f998013d27f2),(4,0x87775747,0x30b03fee861b24db53004fda5a50009ffa0010344d805827c1b6db76)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g19ok : ∀ e ∈ c9g19, c9valid e = true := c9good c9g19
abbrev c9g20 : List ExplicitEntry := [(3327112,[(4,0x84828180,0x24620ab9c1b2abbfe84b36fd6c003cef62b2275750936dab84e3f6c09b2),(4,0x27170785,0x1190a7a1d8361e0102ba2981fe60c7ae8236306d974644d5f4000857f56cd2b3b00a607bde962372e),(4,0x87775747,0x1405209a83191b26b041ed7db00110bf0820239b6db853786d92)]),(2918024,[(1,0x87,0x18b8974404486dc2)]),(2983560,[(1,0x87,0x1002ecdfe6c00551f0e)]),(3049096,[(4,0x83828180,0x200432bd4c109cc32f4610226dd301491d25b01e2fba60fb3ce55c04812),(4,0x27170785,0xdb51f567000b6feaa0f7ffa42f0e2296500b065ba7110f01077f689b6a6dba),(4,0x87775737,0x33186dd2910d23e96db6f536daac0b596c0a6016b5a8588426)]),(3573384,[(4,0x83828180,0x1b426a371a0086d993810ca0898204d602361202f4761096c42982),(4,0x27170785,0xc5071b410b6019f7454d80967fbb5b00b5979a6403eeb34711b0121fd02cc3030ff6c9016d1ea),(4,0x87775737,0x8c98a538001597ca300118a7f143009c5f207520dbf694133da0d1d36c4a5f801287d82)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g20ok : ∀ e ∈ c9g20, c9valid e = true := c9good c9g20
abbrev c9g21 : List ExplicitEntry := [(2889352,[(1,0x87,0x6db624c1e)]),(2954888,[(1,0x87,0x1034b8e823262)]),(2926216,[(1,0x87,0x6dbc05dbd1bc6)]),(2991752,[(1,0x87,0xa1b64f3802)]),(3057288,[(4,0x83828180,0x23600dc7eedb70ab03f871a1a82822601e413f146d8bf2372150346cde),(4,0x27170785,0x7a221ee89200114bc510db054004099a02a2f3d0004c2f0761a6d6a149180530d3c400e21d0ee),(4,0x87775737,0x11b0013afd881c1d6929820379870d30026a7cad44a60ba34832812)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g21ok : ∀ e ∈ c9g21, c9valid e = true := c9good c9g21
abbrev c9g22 : List ExplicitEntry := [(3581576,[(4,0x83828180,0x192943600737ee5f36c1621ba30c8db05ae5b4161002e67a085096),(4,0x27170785,0x280d043609180754f904ac0babda2331f441864c75004421351ad418da816),(4,0x87775737,0x21b23281b90816321b9b6dda987e7dd0d0121fd0a986d8a5000815a2a)]),(2897544,[(1,0x87,0x136e4436dda)]),(2963080,[(1,0x87,0x300c35ea102326)]),(2799240,[(4,0x83828180,0x1b6c501db7001457204e6c0040ffe234f50451c0a700104f4311c24125f802b9f40a9787402),(4,0x27170785,0x1851bfa18196e4009825f84db2c4a85a59360e6c11c0d9a460068afc4db18749ec52),(4,0x87775737,0x3341c2e078410940006d9f24022045eecdb70567e6cf50c17b3b280925a)]),(3163784,[(4,0x83828180,0xd9354dd156ca00e716da3b610c3628800457fcb4d92a13030527a802),(4,0x27170784,0x2000581fc61804faff4c0ff2310b7fd82b52fd8848db00352de8a1b6298308708185bf1a22),(4,0x87774737,0x14c7c92db7ae11c3a3c481c3300b7f340931aa8d01369013033fc0088b0811e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g22ok : ∀ e ∈ c9g22, c9valid e = true := c9good c9g22
abbrev c9g23 : List ExplicitEntry := [(2934408,[(4,0x83828180,0xbeae648b2bc82930121fa40a06d9980a6fa82a0432fa259b6d421aa),(4,0x27170784,0xc180a37db99014dc18f75f462dc9cd6f40086106998365b6d134a7d1c2),(4,0x87774737,0x1a04f23f0809801fde102b30b7bb0ec249d1aa902801324816a1f4146192)]),(3229320,[(4,0x83828180,0x1b3acc4d0da62981a99d1e869ff649b014b1a2053360a6db2c1400a),(4,0x27170784,0x6470608a1e001ab76903fcb001086fd60bf27c202461c3a047cf60c4460cf7802cfda016),(4,0x87774737,0x120c0e47688126c01fee844d81068be41f4347ae106f812af9d0c89adcc5cd914db16)]),(2999944,[(4,0x83828180,0x3600113fe130009abd198a247cd0d98f494d40a9743b804468a4091db801543a026df2),(4,0x27170784,0x115b9b9606dc26c00ff7b746a07ac8ed03a520139b3df150186bba9d1ecc0910600a19e42021d2),(4,0x87774737,0x1b00907a4a00079de6e8234c20b621b74434500d2bb189b600577ec6de2)]),(3294856,[(4,0x83828180,0x1801fb7b81028f46a3e034069e40e64c0120f9ba6dbd590000859e69606043436148105a),(4,0x27170784,0x1b726df103fcc3755e826dd38b74e8c803f4f21c8449e68088dea),(4,0x87774737,0x230a118f604d00727d0aa6de9b0018b7f1d37ca316661c21ba)]),(3065480,[(4,0x30201000,0x6db646124f60288dab64941cdf303430c5ba3c4db60b262),(4,0x1805040,0x46c5b021a721c885b99b580006bbea943981d6df4a48159090b580edbe402e),(4,0x41312111,0x23242719b49698004bbf26dbd4d9181034430c53bb3426906d91804b1a52),(4,0x12028151,0x286ede0a61e00563e929524602327d108b00ab06fd465c2050891418854076),(4,0x52423222,0x6d803c65f0b24336d1401e4cbc9e8102745a46ee86e889fe00b334a0852e6c1e),(4,0x23130382,0x430e1c53906309abd42948337b07b4c583600293fe1360163579266763b424d8f2a7686db6db2),(4,0x83534333,0xdb6e0c8e901021b29285ba7a6c76b69684f90afc03f3b61d06cdb87130016ff92),(4,0x34241404,0x1115a364d819bb3cd01ac1b7610c15131d15a58126de34d860a7902a446),(4,0x5845444,0x5edf00293d193011416502b3ceec1883c3fa1130520f8db453606dd2),(4,0x45352515,0xc0629f60c6db04911c0445c809b6db14db00524fa300573f844736db64e),(4,0x17078555,0x8df086639f8d83784368141aa6005d5e0180203540173e822c0644c15a42),(4,0x57473727,0xcaab750e23e4db626624aef64cc143f540a51b072228e50d1b84c037f740a),(2,0x8777,0x30cc5084081460daa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g23ok : ∀ e ∈ c9g23, c9valid e = true := c9good c9g23
abbrev c9g24 : List ExplicitEntry := [(3589768,[(4,0x30201000,0xd923ebbb01209de7e9879f7940c48384c3004d59e660de2c00d1fd01c4acf40b20027f600326e8c6),(4,0x1805040,0x3293a1b187bf8e903d31110e414d98b4c24e700203d3dda0cc15d1d36d0d61ae),(4,0x41312111,0x311e4c00a6fd104005fbe4981d7341304755d1540f25a387139fec93c6c8b6435301eeec0a),(4,0x12028151,0x36c52643d4013060304800a81e8236002a5f9261751d1cdb62d412130c00ac1f56),(4,0x52423222,0x445a36090a1d11a2a98b98a9b6cd6c0a6d5d0ce10f0a000d18fba),(4,0x23130382,0x6d9dc45ea0e450549bb5b6684354d96a45c20848c1107e84360844fa22),(4,0x83534333,0x1368c21c6505b0ef3a1d100e2d9ee91e0f5005817909f8520d81147a22),(4,0x34241404,0x1b6f04d372192a04165cdcd800204f55302b31be49b7ec850a48d9e911e88e),(4,0x5845444,0x906e6db6c8533d60f211526d91b0179b9406c5000084be0d704a),(4,0x45352515,0x1b686c00648fe623f6db6a998836c52088dfa1b188c40e405e),(4,0x17078555,0x603f1edc08000813d92602bce8c404473b0b4d031408a320d740356d41d6b9cd3032),(4,0x57473727,0x1b6d89b749b48490429c690c71c761c9b0245fb02cdb6cec0e4fd92),(2,0x8777,0x1049366214e82564063007900a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g24ok : ∀ e ∈ c9g24, c9valid e = true := c9good c9g24
set_option maxRecDepth 50000 in
def c9rows : List ExplicitEntry := ((((c9g0 ++ (c9g1 ++ c9g2)) ++ (c9g3 ++ (c9g4 ++ c9g5))) ++ ((c9g6 ++ (c9g7 ++ c9g8)) ++ (c9g9 ++ (c9g10 ++ c9g11)))) ++ (((c9g12 ++ (c9g13 ++ c9g14)) ++ (c9g15 ++ (c9g16 ++ c9g17))) ++ ((c9g18 ++ (c9g19 ++ c9g20)) ++ ((c9g21 ++ c9g22) ++ (c9g23 ++ c9g24)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 17)
    (selected : c9mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0)
    (hrange : 2520210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6003210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=8) (cut:=7) (depth:=2)
    (prefMode:=c9pref) (by decide) c9rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c9g0ok (goodAppend c9g1ok c9g2ok)) (goodAppend c9g3ok (goodAppend c9g4ok c9g5ok))) (goodAppend (goodAppend c9g6ok (goodAppend c9g7ok c9g8ok)) (goodAppend c9g9ok (goodAppend c9g10ok c9g11ok)))) (goodAppend (goodAppend (goodAppend c9g12ok (goodAppend c9g13ok c9g14ok)) (goodAppend c9g15ok (goodAppend c9g16ok c9g17ok))) (goodAppend (goodAppend c9g18ok (goodAppend c9g19ok c9g20ok)) (goodAppend (goodAppend c9g21ok c9g22ok) (goodAppend c9g23ok c9g24ok))))) hp hl selected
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
def c10pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (2520210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6003210))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(3670016,[]),(3571712,[]),(3162112,[]),(3293184,[]),(3588096,[(1,0x987,0x2300645bf66c00133ffa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(2885120,[]),(2995712,[]),(3061248,[(1,0x987,0x38efdfb0005bde94626879060026177fc6)]),(3585536,[(1,0x987,0x360582f00048be418906d8a)]),(2901504,[(1,0x987,0x141b21830298703da2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(3261952,[(1,0x987,0x65cd86000061feab6001bc7bd6)]),(3032576,[(1,0x987,0xa0c0377c8f92436d50c1ae00007bbd08e)]),(3327488,[(4,0x985984983980,0x283008411f574131f01ead2d183080ff800a416c236c0b2ac00270dc218f42b21d8207203b9a606507a04001bc7fbc6c3e45e896),(4,0x957947937907,0x1b00b57d811b0003ec5edd1b47c019260002c9e864436cd1040a4eca3d8366012ea3f91d79c026af61b886c7437d8000c5ba802),(4,0x487387087977,0x427d90c1d060d067b074c00be7c000fee9f02300963daa600d47c005f9bde2a6d8000551e2b73142d6e8c5b70a1be16d01a),(4,0x987887787587,0x6c030fc9781b27cb7d896476fd00000b36f03609f3e5800016b7d05a366e6c001ab1f49b2ea92df466f1f0f0007773d9b05c9f806737bf8a)]),(3670144,[(1,0x987,0x809a9d0edc60c005fc3f36)]),(3571840,[(1,0x987,0x808735edb0430001bdf92)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(3580032,[(1,0x987,0xc0d73db3118001ee3ece)]),(3162240,[(1,0x987,0x1b00037cfd0927db56)]),(3227776,[(1,0x987,0x36017b670000469ceb6c01666cf92)]),(3293312,[(1,0x987,0x4e1a8000530fc0545f4306)]),(3588224,[(4,0x985984982980,0x8db6c9309deade866db2360c6c5c00073eee4980001727c0c03183424c23693e0000bf7fd4381e64ae66),(4,0x957947927907,0xc4eaaf6db56d85158d8000578e824db6114ba5cec8017cf30000294f25b6000267f6360064c4f84c071ad156d800a94c00016ffb2),(4,0x487287087977,0x18110fba36caee74666c0070b60000de5ea623838014f79b34b2de021d78000a6fdaf6c022187d586001bf6bdea7cfcdba),(4,0x987887787587,0x8002867e46019b3f669009d9d0c4d066fe7f98be9b6e081b62941b6d8302d76c4a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(3671168,[(1,0x987,0x300e0cf64db60caa93a81a)]),(3572864,[(1,0x987,0x440a97630001110d8d6687c09eb800326e36)]),(3581056,[(1,0x987,0x898882e9f6004d9f22)]),(3163264,[(1,0x987,0x6de1813eb00169f6a)]),(3228800,[(1,0x987,0x4db6c9300471a278a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(3294336,[(1,0x987,0x100923e2365a6bf00082274a)]),(3589248,[(4,0x985984982980,0x30ee7801272378100bcaf7ccd800f00e3c4200e917f7e1cdb6dcac01f5b91a803533d199b0021ba7c2),(4,0x957947927907,0xdb66f900181fb6a920001957b851b2da91ae34d80049af176a15347274c7acc06cd721fa),(4,0x487287087977,0x1308b5ae000aa39b0ab6fd36dd05b860ee3040893be001240f4135002d5f6e1880974d7b241de7000e857d1862fc0167f9ba),(4,0x987887787587,0x18023fd8000049af15a03a40c99b0ea5d1ca791283d1bc4c86a2587300003e7eb4a3d80fd746888000c738000146fb8949e00c579d2)]),(2885248,[(1,0x987,0x2600e06afb8466e)]),(2950784,[(1,0x987,0xa03590e0011e4e15b6ffe)]),(2893440,[(1,0x987,0xdb6c8a1828aef3b822)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(2958976,[(1,0x987,0xa00025ef25b0543278f8a)]),(2795136,[(4,0x985983982980,0x140d8cc693507e4c118293e5646db62ba5493a21300c4befa4d8002801f8520c0055078b196f00490a5bc898059a8f9a),(4,0x957937927907,0x9b6a33fe6d8a0c8fd3133fb26e1704243c000139af369b6db27cc00254f7ef6c019191f23620dad700004b1c0e),(4,0x387287087977,0x5005eb3e14b2eb8011723ed306c6c00989dcd81bf7a346630d40002d3bf0040db000178c7c26d87cdd0d34d8067bf60e),(4,0x987887787587,0xc18b13f797fc306000920f37cda01489e848d82d900004061e25277d207e8da780500055bc79a)]),(2995840,[(1,0x987,0x8600029ff9bb6dba)]),(3061376,[(4,0x985983982980,0xd80191b80005d5f480758c0040aec05cc0ccd7b701613e00c3ff639cc14dfa1c0800b987f9a2300185fe8d5a),(4,0x957937927907,0x4c00fea3fc10ca7c005faf7cc58000083fe893c79b84db78c0b7bce936c001ff9df4e800a8f07e2),(4,0x387287087977,0x9b2089195398db6000f9fdb079a067233e644600f538000d9b60930c003c93d8c0341f7d824402d1ffc04dba),(4,0x987887787587,0x873576336d4182419a94ddf5b300f88e00031cf2336e19b6c00f4fc260ef034644c1e077edf000045a798807d26ded1e)]),(3585664,[(4,0x985983982980,0x40130179507d6fd019b002d08f8340378c3c0000be7811004601a4a6b3f0000f07bf588fce1a11ac001e8ceb6),(4,0x957937927907,0x36d81b5e7ed190034d0fb66ca1b1f26bd1c8c751e81a7207fa910c000d79f912000e09b0e9828de6a4d92),(4,0x387287087977,0x680d81faf6da26c000ed7ffaa0cde269f226c00e35c82060c150d800cf1c7e3306dd2),(4,0x987887787587,0x81af97000c58732a0d8d84da8f6298372643802030035a7b84e2f747d72321b0001fef2661c6b0078dd26404ad38d0de)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(2901632,[(4,0x984983982980,0x6c9601367cc1460144be87ccc398870920db9460db62b07c380297d1bc71111aad9ef36d8006babc9e),(4,0x947937927907,0x1cd9c01353a5468dcdda080259d840f08d85ee8f000bb5be08b898074fa704c1d000a5a74217578045fe136d82502d800075f702),(4,0x387287087977,0x2647c42e80200256b0bfd0861a4e2ae8686dbe4db0329b8e88530000d8bcde6e0585ed731846d97e87dd8b6),(4,0x987887787487,0x1860813c5d86cf01b39ba6603b9e60f237688db736d1c0cf82e64c0c3bf6d4c52678071fbfc2)]),(2967168,[(4,0x984983982980,0x8db27b01b6f999b130a730000871b828a37081b000c09be49b00136dfc4e1c1f6700027c8e14253fbc0a59e3983b6c3fc87600008c3c0e),(4,0x947937927907,0x6c3caeb000522388c0dbde949b03f4fb6e0200b2c4879a30c80864e05b2220bc088005713e26d80a65d4192),(4,0x387287087977,0x36cc937d8001369cc6d8ca0bfe54d98931fc4306001a2df4c3e0300593c00031ffe46c0f5bd47822360000893f0236c00f07fc2),(4,0x987887787487,0x9b6c0bb700953800041be6e6c6fe7b8d007d9f6cd3836d9ce30dc6612b1837e8d8330503edb048272cfd92)]),(3262080,[(4,0x984983982980,0x316a5643836c48451edd286000419f54db000035578204000593fa220911bfc8cc2f09d42501bff436),(4,0x947937927907,0xc00684bb006d877e770005546e3680aaf50236c0573660c9980fdbda9ec238a6fb536c002a6de49b600ae1b9fe6),(4,0x387287087977,0xd80e599822583348d812e6f6fd6d806a177926e601cf3e39c893a1aac17ce4325b60457ae98e),(4,0x987887787487,0x860153d80023f785b031873b5600792c00409a79b308f5000c25cae461c42d8004d8bd0d30cc8f000751a098c1af6dda)]),(3032704,[(4,0x984983982980,0x800059ff350c6100ef00006e9fd33264c60087a6a12e8d8462ee0005266849b6dd9b6002837f82470576d806cdff3a),(4,0x947937927907,0x800209ff34c1802b9e0004e1c69b6000e35f6e6c003cdfe69360005d32fc30918c00dc7d48c1404c81b56),(4,0x387287087977,0x1b0131fcfbb3600028dfc523000024bfd1ba0e5bd7c0003b4b629320c7ffba181b6f96db00005e7e09c2),(4,0x987887787487,0xdb66f8800379fbc4db162fc3a0c7a4bc0003929eec4080cf800651bc4db6db84d81a5fb8045005948470a)]),(2803328,[(4,0x940930920900,0x11b46cbd39623dcdb0018abbf49b073c4d1d91b6730ac18039be6cd4d8150db60000509c0ce3113ef2b6e05bf24b9de),(4,0x380280080950,0x400610e0003ac70120ce600106fc221b113f9f05ae4e82b6db6c991804dededcd800833800078bf48c36c8db26),(4,0x980880580480,0x50c09af7e0002705f056000be9e0000d1af448e80c5bafa54600d49c0005eed2d90c36e236d826c1e9637bc448192),(4,0x942932922902,0xe81bf13b0e0e81671f0e564069f5e336c011096fca9067486dc2d41b6a9886a47f7668000124f82),(4,0x382282082952,0x360006fef10a97a00033c79a4c0a0823f98030468e93600af19fd56d0e987001194f30249b62a6dda),(4,0x982882582482,0x415623800883f00400032dc000146feb90ef730fbd1f3c0391d980398209a789c0169e400002c7f3736d8000351f56400331fdfc6),(4,0x943933923903,0x13c82d9580010474474606b3fa3f130d80025fbd4c2feb003edec4d811923a3a81593f600008b4f1440758d86d5b8b0b0b6c42),(4,0x383283083953,0x606b87ee4a180011dff16816b49dcf46152489e8314db6e56d8b9189fc0cdb701247ed8a),(4,0x983883583483,0xc02aed1fbb08a5edb2602287ecd443cda32a872007325a7db91b708d072d80145712),(4,0x944934924904,0x10098d6001271b1a20157b462cdb0000968fb764319cbeb800050870b301faf6449131843e43a36d9a),(4,0x384284084954,0x626b13001837f51b03aa070001253c2f04004c61f7860d7be0024a74c48d8001e17ec9c5f506c9360051a80fc236031f5b000030fe46),(4,0x984884584484,0x10434001250fe236e918365036d4db00d853fd136c002d45be5c432a5dec0022fff626db650000320f76),(4,0x945935925905,0x1008c0e8338e7f75e5481811c0040fe8c8db729b00909e87a10033bb67da46c001d783f5f6db66e),(4,0x385285085955,0x27be055dc2ca1dc029d643be07f909e43e6c683c942f427320407c58002aff7211b600b21cfd6822df9b1a00049117b2),(4,0x985885585485,0x80d0e350664007549fd2613ae400344d378241b6c027d47bd19b00090b9e8b6c02b9de3e09e7cc4e0020ff719800b04f702),(4,0x407307207007,0xd87825f0000126bc1a0027d4e854c135b906e995e6d0001957bc440148cbbfe46c02f307c911b648bb800316faa),(4,0x27907707507,0x6d81c2b3a8db6c0002d3f8505623ecd80c5fc00587be2943609b021b327c310db34400dfaf416),(4,0x527427327227,0x88663bbf3d4c300cbbcfa2100216346dd90d8a9de73e573600260fc1abcf00919e96cd801254cf549b56),(4,0x237037927727,0x138cf9b443c0d8046a30000e13d8a4306d1641e35e34e466d8017a6f468003a27fe90bbb00350cebf12000039afe2),(4,0x737537437337,0x184fb643761000407b79a611777000a06f58c000469ec19b0006f2f35080761e73f2cd8409d1ce815b2c06953821a52),(4,0x347247047937,0x8e3ac6d4ba89b6c001051facc6cdb4d3616a85b345661d79e46005afc378a64042c813adb0a85a000042778a),(4,0x947747547447,0x16ce8002b2bf8ac020a780010dd3c13605390e0001ceb956d91dcdb6de38d1b640004e68fcd9b0024bec088c000abaff2),(4,0x457357257057,0x1eb5e4e00314f4036e14c813e4a30000fa8e3746d922180492f6f98c98f36441270ded939181fe890fa2),(4,0x77957757557,0x234e02d2dc3d84601fe222fa69b0b1e868c920c127bb00107738536c00040afb368cc11efd000007adf6360048f300005f0f76),(4,0x577477377277,0xdb7eb4c64c00f25ccf350d99b01021e000554d299b000e57e2b6d82460c029f6f4c80002c47ea),(4,0x287087977777,0x6836dba486c008a0be28a0c9ea00d36860000e6f892300c2dbfd8e11bd0dd8f91276900040fedaa),(4,0x787587487387,0x10c00eb1ec2c7cc19a40251f6cee54223800350e7284aff0113c5fd87ebf37aa480032e203d14db2),(2,0x987887,0x182b15e1037178b601313ee536e546005857ba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(3327616,[(4,0x940930920900,0x1b6010c7fdb130037c2f04d804eabad3604a6be000256b850a07616af9826e1488d6c71b601211eaf16),(4,0x380280080950,0x1b256cd9ec33099bd1b148c0241ba1b3b0db00993d80002c0e04d80e471eec98009e3ed1362988f1ceb4030d1e),(4,0x980880580480,0x281b6d891d9fa1ca409ffda1ff4437894340ce12a197cc980ecb660884002d4720f5a60001430f66),(4,0x942932922902,0x995506e60db886db362800a35e8f98641e4000460fb648c0013af999011da46db6343dc5fe6d9a),(4,0x382282082952,0x2400e377ba080001bbfe698139fe0006c5f576c03821edcb886d800050b7f96c06acc4fc246c0074e67f2851b9000006a7fe6),(4,0x982882582482,0x30e3c300089f218a86c283973b9d40025799ff0daf43d6fce180bb7db16474e06e7b7ff448310edbd0fba),(4,0x943933923903,0x2500002760f35e37004b6847cb4db6683669b0002b6bdc1ac1ea300258e56d1f8ac00268f6a),(4,0x383283083953,0x2027bfa1aa881700b0cea4d82807a343039a1edb28119efb6ac8c7506d936c0007e3f5a360e),(4,0x983883583483,0x3096ba360907428c00beaf605cd8009a83f9297d004413adc9638024ed41f8a92e6c1e6e51466ee0846dd2),(4,0x944934924904,0x2000f63c0000837d4402a55b1091bc580b2ae1421935ece0004cfa60779ac00001faf4621b6f08c03617b66),(4,0x384284084954,0x309bd00cafe8e6261360b8f9926000607e4cdd04e05f80000bcfe5982412b302366602e00165ba29986dfc00574df7203c860016ffaa),(4,0x984884584484,0x4604fe97ef021922039f3c002557b9b28126d0a41700073cbd044852d2315ec930b3ae68fd81229a22),(4,0x945935925905,0x8d518c6d404db0006dfbf479004ddeed5b018365f448c01997a7191f26c4b16bc1f6b6de2),(4,0x385285085955,0x2807a0473d2ff99b600045ef7240ff409c5f6d533d3c8360881622fc1fa6c07e17814129fc0c5fb91e4f8b04c01f6799a),(4,0x985885585485,0x1b61d87a0b40f9f2904b498016eb80003e5733e08003174c000438e616cb9bd436fe60e89b6a9300071cfa842f6),(4,0x407307207007,0x3a083c71c06db058b5630000366d825a0c6b9cf000735f889b6e14c004413fe9a3600041b4ff4307aa07deafb26),(4,0x27907707507,0xa06cae6a7cfd6b6c00014ebfd118a5e8720dc5117b60000812f64a0c1146cc00073df99c83021e616e666d848d15f70434e0000196f9a),(4,0x527427327227,0x136c00be4f13d91c28af3544000bcfed30015cfa7834581a8a6fec00f10f8246c7aa769061b6bc000109fd2),(4,0x237037927727,0x3041c4293f413b60983c004d6c80000155f8a6db703eeb50000541e7fb36c1861f7d2906019239d36f4d90127f8722),(4,0x737537437337,0xd827b8739101430f6d132697e6c1d83066da4639c002dd7996f2011ce9e000d6edc2c080c040af00002d9f828000fdbde2),(4,0x347247047937,0x40600d07a0cdb6ed237d73706d80132daf0642abbf326e10ec72d19364cfe6cbf5af1adb6d92),(4,0x947747547447,0x534c6ec13c692631b496f626c01e99f62648091ef0e60ca12700805d83e486c11fe1f61136c002c0fd92d81a45c9f46),(4,0x457357257057,0x3d9bc02141ef5b685fab6e0f1368f4f686400030bf4462c01aa3efd0f306b4cc3936dc9828e63d9a),(4,0x77957757557,0x103636442f7bb1400022ffaa6e1e62bb91511ca01301d57f45891750001837fd21000d71cc14406bfe00779a83b6),(4,0x577477377277,0x6c0006c3f35b600028df444c0b3b9f7901977dda42798360301a9f0a8740c12028e083f53602d221ff2),(4,0x287087977777,0x6c00eb4c000393ec6d82d77ed66021358001126606b60d262c0004c7b0ea600f4b702d8b3e8b67f1c60d80032af93601653d82),(4,0x787587487387,0x4db328661bfd8003acdcee1277b0c5fb937a0a006377920384c33c14ff61b600057ddf04b0000647fe46d8015d967b2),(2,0x987887,0x800dd760000a37c0da1865f39926d803a9ef7c72ae43702)]),(3575816,[(1,0x987,0x12872d886ce)]),(3194888,[(1,0x987,0x4604ae1e9860488346ee)]),(3325960,[(4,0x985984981980,0x511a006f78f6461b62c618a4fbb94008800700bd1cd87e6f6000e56f726cea334e8cdb01de1987a),(4,0x957947917907,0x9b0001d6ffc401369edd0dbfc8708815e01ab1b02f286002aa07c961bf4e0019238588054e7d811807ecce8b6),(4,0x487187087977,0xdb61b4f05b4c36000ebdf6491b7a5001af7c000bdce04c160780b0b1be457d5e00049df89961f9a35580a9574a),(4,0x987887787587,0x208341d26c03017cc153638276d834d0c77fe7b926012b89faba86000d71f94d800146ffc464361f002046752)]),(3670536,[(1,0x987,0x6d99a0f19c6c02)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List ExplicitEntry := [(3572232,[(1,0x987,0xc2fb2f9f9b6001127a2)]),(3162632,[(1,0x987,0x365d03fd8e306aef2192)]),(3293704,[(1,0x987,0x36003e697e4c1427b017e0ce107a)]),(3588616,[(4,0x985984981980,0xa0c057739e0400195be6c46af6c0044179b5090402252e8483746d4db56),(4,0x957947917907,0x4db6d120d18d5ef8f12380011ab7f323b8d19a4012f77b7497190d9b230337fe0003c4bc4d80a0efdc2),(4,0x487187087977,0x363e49ef44097ba99b0033d3fcc80a68dda6dc3211de007be7a193637e6d7b0c2a0f3dca),(4,0x987887787587,0xdb626d8c01248346d16da3acc0cee4210760c001f0de488d9b460b58287e2)]),(3671560,[(4,0x986983981980,0x34002c0f000ff5f5150182152f88d8076cf43c4f32441e02006bbb60d10a25025b6b000142f6a),(4,0x967937917907,0x236df119062f399a46fd300fa1d6e20182ed98231511cc5304acfe864117f9da),(4,0x387187087977,0x6c027e7d89b6c5091dcd8da52ccc0066c5cc8e60f8020b1c4486a98dcec4602237f0000bcfe2b60140d68ae),(4,0x987887787687,0x188beb800215afa40bbdc8629b180adb15cefb3c69c2580eedb8d40e17e0a1e0bbf131504e503c3219a13bf12)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
abbrev c10g10 : List ExplicitEntry := [(2917896,[(1,0x987,0x301f37b4761617f0007b07aa)]),(2983432,[(1,0x987,0x21bc36daa)]),(3048968,[(4,0x985983981980,0x26d8a980ae467e6cd012b4838c101000180062fca9b6d16db648ce4f0028ad87c900203eb6),(4,0x957937917907,0x8db6c28366d20db6d4c853ae669c8323943a1b1e303078001127226db60c86d92),(4,0x387187087977,0x93bb00ebb8e30de3200197b1ece3c5f2101279674033132d41b3430ff6c5b6002dee000173f8b30ef878007b2fc480ecfd1ba),(4,0x987887787587,0x60c01bf5f91b0493e000977e488187de41f1b023a8e44c803d5ef0000ccb98c1d0fc0032472311b6c50d1a695f62)]),(3573256,[(4,0x985983981980,0x5847eca700170fe62830aae6f6336002e4fb3608210cc1d10c003e23e883cffe666d84b950ee5b055b8c002022ea6),(4,0x957937917907,0x20dcdd044e1b6d8a6c000d43e1f3379600cc774036c120eb1d81221b64e00ddf8cc29ec780003cef36),(4,0x387187087977,0x8d82666e00150de806d800c49fca6c005baafa3015b390b643c7e86f543a030f0c703134029f2380009538dd180197efa2),(4,0x987887787587,0x1832cfe000596fc0460c2d039de5003dc9a19809a3d6cc0419dc10db31199c01e1791f0fd9cd9a)]),(2889224,[(1,0x987,0x822a8e00161ba2984a9d0ce1fe)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g10ok : ∀ e ∈ c10g10, c10valid e = true := c10good c10g10
abbrev c10g11 : List ExplicitEntry := [(2897416,[(1,0x987,0xd86c94fb036db2)]),(3163656,[(4,0x984983981980,0x1b6c08dca69e6d800de37826c05dadb06b019e75336810cfe50c301d417a529803c936044300a938001e770a),(4,0x947937917907,0x143606eac5cab0c01c02fd1f3308cfc8c03e8e8f52120606c04758d824dec23ebff905573e8d82),(4,0x387187087977,0x9ba07c405d79d0c88a0db02fb4fb0e9d043cb30022b5f41ad9814463643664320416b621e),(4,0x987887787487,0xa0c3fc85701ed602f5b0a988000ef2f93b806661b0000599ea990e3f9c086000907bc13420827f036db039ecb772)]),(2934280,[(4,0x984983981980,0x6dbe06bcc0188e90526dab358b3b0cd30057331e0880130ebf15b6006e4f6ae58ad005314af33006bff7a),(4,0x947937917907,0x6981b0011a1ed10cfae8db1b000eb1e6941b7a6d175233c81a6d8a668780008e1d0a000a2bdf2),(4,0x387187087977,0x340a7d731de49d23600f5507da809e0ae14c4328e6046d82d312e766db98e87ec22),(4,0x987887787487,0x60b62751b4268f4bc29b02732fd905cbd8e65019762c4467ed440113e480f046c1be50dfa2)]),(2999816,[(4,0x984983981980,0x474f28de0002d6f870ba3c0536ae0236c536c5d30000a7be08a0df0bd1720dd2),(4,0x947937917907,0x6c1caf6ed200727980b8b1ec051af48411d18aa1b0001353d4d85ffb049b00434fec583000843782),(4,0x387187087977,0x204fbc0098980006adc4b6c00379fb26c00a2b610600e8af304d804f73993007cfed9a4de91b96),(4,0x987887787487,0x36001effc1e82e68f6f593602001d0fb1303857ec0c1a938016f7cc0c1980f87c002e37b8f65d1b76)]),(3294728,[(4,0x984983981980,0x551e00c52fb9620002477f7790011ac79243602ee0dcc9a6d81b002b9723343489fbcd83bf973f26),(4,0x947937917907,0x4d770084d09f06d800689f4493590dbb067dca0769b6001c33ea683afbaf3379b600270fdcc0310ba31e),(4,0x387187087977,0x980038d7e67420dbedf8d36ecc12d8e72f207e800b47ed0b979bd7300a0370001047473183a6),(4,0x987887787487,0x2036e27d93b04affb1750c7bffb0002cae848f7c020cd1829801e06bfc408d44e1e2867bef0fc74001e474f06)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g11ok : ∀ e ∈ c10g11, c10valid e = true := c10good c10g11
abbrev c10g12 : List ExplicitEntry := [(3065352,[(4,0x940930910900,0x40e6fdd9b6ed85000ce0730c428f96001d873a6c0de300234ec103b596fef50fc6a00091f60001ab711b6dfa),(4,0x380180080950,0x4c18d98f6c8db68cdb4446bce8e88ca0f927fd800fd55c060164f800148df69b06706f70430002927da),(4,0x980880580480,0x1457024001c27ba30efe8e478dcdb0660c27ba831b140d7910c73a140c005fffeac0b03c00d11ef16),(4,0x941931911901,0x1b0110087eba36d550c6cb63d04c0407ce7e24db0680398bd8304db6130efb081934db6d8a),(4,0x381181081951,0x403c09bda8a7b8104398b20194fbc2316c556e41c2176f38213e6000294f5504ed1d83450db86),(4,0x981881581481,0x5f8700925c4405d227326d0c12b80da82fe9afe54d828b97d2308d1800511e69b68c35e36e924d92),(4,0x943933913903,0x6c1a7da36eedb200f657e674d2b90c0207b000344f0a230406f7c4608d3c005a7c83046007cc2979101e180da2),(4,0x383183083953,0x19075246003f3b50210d2b4c001e6df4320e54c185be002f3ae602d6b0081f46c136828147e000146f7bb205e7e78001795a22),(4,0x983883583483,0x571b00f0b800109f334802db871a46e18709900013d7dea6326dc00bceba10db6d108069cc9f68629c780004fb7b2),(4,0x944934914904,0x6d81509e885b609b765130c403e1cc9b6c8c016037ba6db70bccd91e16),(4,0x384184084954,0x300658bf6261b7c92f303fbc28801583ee1237ea6e1e580a),(4,0x984884584484,0xc010e4ec31b608976f904427b3007a9f206e21b6e11a77305633363d4002cac00047fd8cd80500f0003f0bb09816481f32),(4,0x945935915905,0x136190de2d04a00301affca219a5cd801665bb920d880f969a71b9905faadd101884fae43666d9f4dcc60d6400d21e0001ae7da),(4,0x385185085955,0xa5380b933e636d82d3cfa19180008d3ed6c0288bdbba6d80096ddf91997b10a88fb54da703a70001a5b85b6a182),(4,0x985885585485,0xdb60fb612deb800172f024808983721b6048cbbc6cd9836db6c88db35099a),(4,0x407307107007,0x2044fcec9b364df39fc668002903eccd8666cf600d832e1ae461de6400ef255eaa000ee27a2),(4,0x17907707507,0x573d8831420b9536070990f820033adc6982056004fda49180a1273f1a4a602d6bda2),(4,0x517417317117,0x86d9140011ff2a6cf6316004112e6360005867c246c0eab75e2183000193be930207e9207bdf12),(4,0x137037917717,0x26c0cdfd9ca400eb7ce936e14008f260003966600980b99c2810bbc003c6bfe260307ff1a0b090d41a2),(4,0x737537437337,0xc274937b54e1236db9360940022b7f83400006befa336003903e98c1800edc7fa),(4,0x347147047937,0x200b7fc0079bfd160ca700565d894002a5e000a6fc24393807b074a40cfc600668f186000155fbb4c019d6fa181beff41a),(4,0x947747547447,0x186347e602d6d81420109ef1ff8ff85cd8a604a26e6046dcb71983e610001d52f01836dda),(4,0x457357157057,0x182c37a96c0e87fb344007eb9e2db873601dd1dfb032134d258000a99cc985c0321b9363516bf6a),(4,0x77957757557,0x80d73fcfc40005b2f94d3c6d80067ff4981d37c0021cbfa8803635fb273600bdcc000565c246c0ea766c4a),(4,0x577477377177,0x4001f75ea8833d800653eed118192e69e6205761c00036178386004bbbec1bcfb3be000983a9cd8624f00441f4036d800163fe2),(4,0x187087977777,0xc1578e75b00236f1b9b42201737c002b8b9da6c07dcb8000eabacdb60039f3f44885f0f300192f3852080acc1e00088e70a),(4,0x787587487387,0x1809ecc00905d01001028f6a9b690311a384600008f7792231b010c1d4614ae98004b43c29b04493f6646da2),(2,0x987887,0x1300607e000213ff5b6d801d861e898c19602fe86000106f22)]),(3589640,[(4,0x940930910900,0x6c049378000c91de6879643000983e54982f82cba0c07d8da2a6394fe001eb391b007cff7f36c00685ffb8e87c0081a792),(4,0x380180080950,0x6db666078b8c0e986005d5a19869d141b0014bf3a3557802d1e60084318a589c207246daa),(4,0x980880580480,0x30630e7655d9804d95b128b000050a3d8dbd664a261ecd6f658027a3bd361031e8749b14c1b3743d6),(4,0x941931911901,0x21fd1b369b6c1300529edd186da26dbf5b60047f1bd510cf959abb015b621fa18f72),(4,0x381181081951,0x350d4c0194ff6488c390dab60db5d86498231e8000071ff46d80982aff688db09d0f3730c11f1c86d82),(4,0x981881581481,0x11c203486d86fd50d84198784db2674b7b08cd8007559fe3040c7000d47631c46d0cc1a),(4,0x943933913903,0x11880fd892af6800f07d7e52020e38007dae25c181c2abe0630412cec09b14b3bc0010f3980b340db005ff9f236d5a),(4,0x383183083953,0x8185b236088db330ed0915e64b601d17b8586000e1ed3c5ec296f00460ec52),(4,0x983883583483,0x623b0c600893506a8a69e009d74686dd0175f376093045f0c001b73d0f0bc27005dd785099f46ed6c086fae51fe),(4,0x944934914904,0x480095adff86b8fb0001a51eed30146af66b283cf803ef63f645efe01c2f46e941933a027eda6f730e8f802dbf336),(4,0x384184084954,0xa6341ef4c60836dd8c000054bfd660049ded926c2d86f3076400033dbf1cc085db8001307c428302b7f2f0a),(4,0x984884584484,0x164f38040c05dffdfb2506c001c62f67623eef6d56da351164e82002473de0cdb61690b75886c000c7ef96),(4,0x945935915905,0x36061c82f82db306c8132a2f1be63171d2ea7090361bb36df880f0f78003c9bb50c1b5686c825e81bf40a),(4,0x385185085955,0x11b6db11b001440fb4d80cd1f786dbf671261ed0000849f75b2fb5f9ebc506d8a4004680f74e),(4,0x985885585485,0x4002a86f4440006bcf64167f20dbb6db6c9805d5ed940a37c01228dfc980cb2ec22c102630003c1f3a),(4,0x407307107007,0x14c380649ebdbc36001907ab31132b9d1a2427a1d1aa7b475fad41929ba50ee8001131fc0800b9799a),(4,0x17907707507,0x50ca00dbb0b983ad01a3a7ec5a6c042b7e81402647f330963a1b62401a0df76ccc5fb80089bb10b6501878c2026),(4,0x517417317117,0x1b02467c8040cd236d8a8823cb1c83266d801251bed37e902e3731484ec01db702),(4,0x137037917717,0x6c01ba7b00ec07fde14c33280ff8fa539852efc005d95d430dd2841a8e626d4da49983a),(4,0x737537437337,0x36db3686b0836608f36db26d0f260c001a874a6d8060003c2fb26078fbe0001db791b4ae),(4,0x347147047937,0x30134fd2f46db848d88d9f1cfd430047cee48db073bbdfbdb2833481aabb808182886af42),(4,0x947747547447,0x5803142701b190180f2b4c002f3f606110fb6660087dbd16a1b7c00bb07726c001f67e8b0b81f800266fca),(4,0x457357157057,0xc47e79f9b6c000588fc66802a16c0004ecfff6c364de60c48f3464b0c23d80062ff5437dc80000b67f08db02fab000737a62),(4,0x77957757557,0x1423687d6b4411b1dea7d70a6c002d87c41036f1118011827e8a04e0089bc291863630021e5b0e21b13554752),(4,0x577477377177,0xc52dec000227f626ce4f7e800054cbc1c300053777b1b6003fa07ed9b0021db3f0a0186330000f9a9e29b6c6cc12),(4,0x187087977777,0x1491e40000d03e460a63ec92015cfc000284fa9810467000176f523ddc09ff21eadb44db00c1c3f0d041e3328f43e),(4,0x787587487387,0x2603533e278a6af00543bb911b726c01faf609aa0050641a288db55006bef4a46c001996fd2),(2,0x987887,0x8de201e9fa25c61ba1894600bd5f12)]),(3670088,[(1,0x987,0x3c29e41a9b6db36)]),(3571784,[(1,0x987,0x6d805c343f5b640554fbeb022)]),(3162184,[(1,0x987,0x1b64593f3285a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g12ok : ∀ e ∈ c10g12, c10valid e = true := c10good c10g12
abbrev c10g13 : List ExplicitEntry := [(3293256,[(1,0x987,0x28004e1c80b202e7fa1a)]),(3588168,[(4,0x985984981980,0x78ba1438db55207d266b051b23a527f9b274a1509019221783494b65a0003eef92),(4,0x957947917907,0x1b050dbbf470400176fdf336c2982bf0839db640688d91b00515ec59b6fcc00a5fdc2),(4,0x487187087977,0x1b001f8e8851c5b10cdb6640241fd0224044f9cf278168ec00250e8cf2d5e080c42978f50e36df2),(4,0x987887787587,0x8c035f9bfed89ee6b03a450300d9ae96d00ae3fa0536c547bf70036c5ed0ce854db049dc9f458af1a3000236faa)]),(3576392,[(1,0x987,0x1b7c2a8d1b26)]),(3195464,[(1,0x987,0x3231b2c14e)]),(3326536,[(4,0x985984981980,0x1b5801a4394c17131ecd003263b044c3391e90e8c037f3a526d901a803a3f452),(4,0x957947917907,0x2420e795d25604646e988883d0a040e91b164006949b188200420e42d36187d3f4f6),(4,0x487187087977,0x250e43015aef690b00da74569b0034f7b35b6db266db6e6db60945a81b2a3456),(4,0x987887787587,0x6db021f0c87098bdbbf60511d0259b09008280b3094da720bd4bdda)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g13ok : ∀ e ∈ c10g13, c10valid e = true := c10good c10g13
abbrev c10g14 : List ExplicitEntry := [(2885192,[(1,0x987,0x1a54dfaba12d83c8bfa12)]),(2922056,[(1,0x987,0x6d80933078b4027f6001fdeb012)]),(2987592,[(1,0x987,0x1b00e6be8c400413feee)]),(3053128,[(4,0x985983981980,0x36000b49fc6d99fc1800409a1a35af98193643840e9b206eb78b465816056a1ca6e4801617d836),(4,0x957937917907,0x79da1a80080c3f9640c01c7394049a035036600a17db368c00b3a9da6223628001890f26),(4,0x387187087977,0x4984815bd186dca5061d7a3ec8db866db6ccd8033ce8a4a7e7478a04249bda2),(4,0x987887787587,0x30c6f100ec1b2800045a7f26f1f727ec3b46193103fa59ba02372fd405190743579093d801427ec12)]),(3577416,[(4,0x985983981980,0x50e4d802489ff536c0524f66d0398078dd04985707b05002affa013600133fd9b583a),(4,0x957937917907,0x9bc100cbe9c852943b15b580378d894db446a76e9299436bf44a6db0360167f62de),(4,0x387187087977,0x3603c5ba2180e14b404db7064a1da0a4d9a9db4d8ae367204e860bab61da),(4,0x987887787587,0x9bb530006f9fe4400d8fba81a6c19cc930293c20008701381d79fa35dc80005137b9856c76000517a22)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g14ok : ∀ e ∈ c10g14, c10valid e = true := c10good c10g14
abbrev c10g15 : List ExplicitEntry := [(2930248,[(1,0x987,0x1a865b3b0b7c85a)]),(2995784,[(1,0x987,0x200275f74c86990de2)]),(3061320,[(4,0x985983981980,0x436009f8e90239f0f000f5ebf950c00596fc96009ab9057330e9b48384d91ddb65c8307472),(4,0x957937917907,0x10b74688f9cd51bb7982db0003f1ea98aa8ded9b6dbb10a5809598001d3e8c6c9167d812),(4,0x387187087977,0x2028acf3d4d8518a5a03e6df8ff0ca03681745f442d809053a22a0264ba3c36c50aead19a),(4,0x987887787587,0xc33f1a3d5b091cd9b1088004c7ef8808a8f208941b00266fc152b80af1d8526d928d82)]),(3585608,[(4,0x985983981980,0xa0c0804308016db6df07f890000d15780800ce5a82220214f808000ca0674336b9cce884595a00617edb2),(4,0x957937917907,0x2c5643706083d128f3536c5cccc598025ece6074db24481a0807edd802),(4,0x387187087977,0x28364610e4057bb81a622180131ea002810936cd3000249f15b22f5d80037ed40ca1b36),(4,0x987887787587,0x36db9cc4f2e13a01cd803f3b7e821bd530045dd80982114c0022fea08a07063d149ed65002)]),(2901576,[(4,0x984983981980,0x10dc1606dbb4c016938006c2d2131cbd40a750da3a13c864cd80407d06ec084ef96022),(4,0x947937917907,0x1802feba1cdba49bc364d7236fd8609b948040ef90679800aef5a7a),(4,0x387187087977,0x30de08bd840ac805c3e906db1530014a3f810db6c9b22359d20136c632e7442),(4,0x987887787487,0x8646007cdcd93740c9127436dcba4003c5fd9118fecb728014d86e5dae41120036cf62e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g15ok : ∀ e ∈ c10g15, c10valid e = true := c10good c10g15
abbrev c10g16 : List ExplicitEntry := [(3196488,[(4,0x984983981980,0xdb01213fc80a40485bec989f9f00428f4357b6c07ca41a139b325107a0107ed4e8050800055af96801aabda2),(4,0x947937917907,0x2eae70880e687ea08e60201dec311800c57282d8680f110f506c5edbc0d5bc031a3dc2),(4,0x387187087977,0x21a2dccd6d46262f37b083141a8206c23ab3a518387d800639d824db648845f3300112da32),(4,0x987887787487,0x36db730c02497b448c0258da01b17ab7b424db6ea2806214fa0f021c2)]),(3262024,[(4,0x984983981980,0x8c0bb13b46c936fcc1c7e0083390363cee013d0f740448084fd829b6062a71f436),(4,0x947937917907,0x320f3d1e1a80007d27bb9b6c00117be1b303acd379f38802640b4667aa1a4a6db83602e37a5a),(4,0x387187087977,0x4b3f98286c000cb3e6e4600617d08d80213efb4d938c32334db132872),(4,0x987887787487,0x6c17bae428da82666012fbc763d6d218995be700275f6192411340028bf7057e58602a)]),(3032648,[(4,0x984983981980,0x1b1c06a3081928638a9be786d8024767a26db06a7c02ccd09d437e403700f7fa22),(4,0x947937917907,0x500120dd12a8360010ffb39007db800b3f08356c8c9211b2d8526c7508661b41b0c50434e7eae80e),(4,0x387187087977,0x1828c7c00146f20c980578c0013eb4770a06d8a3f1e836e99a07827cde6a04347f4001b368aa6db2c031eb416),(4,0x987887787487,0x16000052fee601f67a1b3030aba016c003b6f0761be70038fe66db64d513a2b36dc26dba)]),(3327560,[(4,0x940930910900,0x180cb3941ce034d3466c50768128e50526db012b346deb10f09505f46ac107a),(4,0x380180080950,0x60b51d02612f6580a8fd6803293c4001733019e68e9db866f35d14c208a7dda6da2db001177fa),(4,0x980880580480,0xa49c02d5f49236f51004deb000503840cb0f536c906e5cdb6a61d09e62e),(4,0x941931911901,0x1bb721c8f3270038fd814c14d3d400be1a837c99a7161020c6c7c0ee344443508402a6b80038269ee),(4,0x381181081951,0x101079a31200b4ee4812c9b6d81b00aa0d21081fa1b6261bd4cc5b6db16),(4,0x981881581481,0x37161fedd2550c4ae79b02e1e86c86625cfc0007ede4a6020ec6966d0125b36a0088600ff2fee6019d7db16),(4,0x943933913903,0x85dec001597d00b6d80033af8261862e000a2fa10300003cef2421801733e30fe8062e694ac1b6e590d05465052),(4,0x383183083953,0x1230ff257d0c8245ce8d50a14720dba30817fb1ec450f50706d801ca5a0bdb5a052a000b11a42),(4,0x983883583483,0xdb6a6c0110ba7260986154d5a421f474646016516909822a053a1e9002),(4,0x944934914904,0x1ad5a81b60ca03ddf3e904b31706c8724db266dfa983fab6e82621a83604a70ca0d6),(4,0x384184084954,0x6c04e527f8c1e90e6af08722c049300017579843571005b7e43991a2),(4,0x984884584484,0x80b17b000685a5941cc25e5b7486a1b736002a9dfe9b01337b0210a00911d30031bfb0f6),(4,0x945935915905,0x3275a36c440a4400c101118ef5025b62902fa0af08c70c027946250504a4e3803f43fb76),(4,0x385185085955,0xcc911800f09d09600665fb264ee7800d6b3ed6c7eadff40543bff3a1243cf30016d0f14c61e9f0002e8f0331bc6d03a),(4,0x985885585485,0x812d1a1121450d793ff8127dc001156a1cc8036721fa71840d3b06d4600db506306edd1e2),(4,0x407307107007,0xc1b6c8c309cf4467400119ba1be6c02199e8469941989d37423980fccf60b6de2),(4,0x17907707507,0xd2146197ce66a6003ae5e808081dcfcd884db37b60b37ded5cc052fa87980be67416),(4,0x517417317117,0x9b258253736491c9b629820008d0c01fd3404600021a7e2dbf6),(4,0x137037917717,0x236f1b03fbed9a46df182297305250d999d1c016bba05101ffee7881167da12),(4,0x737537437337,0x1b5809b001a5be530051bd1e60e1076029a726db60cdb3191342a012),(4,0x347147047937,0x55c721a937c84300033ff376484c0018bf50336002e5ca0066db948c2605b741a),(4,0x947747547447,0x15339c9003a2d4112015d1b3300955d81b8f737003c93a14db000224f74bcf9e982cfd1c2),(4,0x457357157057,0x910f0a0ec08c00b5fdf62a010fe1010a0d9230cf4dd00117b00ee760988c0120cd1921316),(4,0x77957757557,0xd6f1bcd820d390566d9a6000b97edcde9637080d360408cd056d8a),(4,0x577477377177,0x862404456d6010a75074e832013901200080478a618184ae439e51ab66f99d3d99d70bb00e),(4,0x187087977777,0x8efec000395f8260007c9eac773f9a2031ce0026b76008a08145d8ea0c78262d3a4b1400497e8410031c6e86e),(4,0x787587487387,0xc385e00947506a6db54c4befd9181369d0ad0385e8e6dca64a297b9c2),(2,0x987887,0x9b35b6f59b01457bc310ac750b6)]),(3575944,[(4,0x985982981980,0x140dda281b28c9f19206b9b60049def96050ed80025a3414c0bacbc809b64b10f0751c80049f7be6),(4,0x957927917907,0x1300115fec6300000963cdf0860d88fd4051f9da3a232498151192c31e9ad81eada812),(4,0x287187087977,0x26d80004ffe821b10ed4e0003a7d8a6602cfd420e14286c00207da5b1d868d5460f281808ee61a8388006076f9a),(4,0x987887787587,0x1bcfbcb7314c01aabc000dffeea0354f000a239004c303a7354004bfe1802d8ce60c2051cf72cc03183dba8649abf80013ff452)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g16ok : ∀ e ∈ c10g16, c10valid e = true := c10good c10g16
abbrev c10g17 : List ExplicitEntry := [(2793608,[(4,0x985982981980,0x212d189b4319ba026dc9b09f0b0007bbe408886cdb03049b43499ba1c1bb85968ca4f780463a802),(4,0x957927917907,0xa0164fcd8c348b67399232d2f435311fbe688f300b67d20db2e62ded01a6c01f733f7486c20c3fa2a),(4,0x287187087977,0xc098f00249e629e159b9d43526e04006386fd641205e724f9b6456cbc8fd0df2),(4,0x987887787587,0x1719c01b0f50646c06af790554001ae7fc1617e7f00224b7da6818004945ea60410ca0c7ba064c36c0648db85a)]),(3195016,[(4,0x984982981980,0x186401ec8c0159f4e4d80c457ed0c36c130402b00340bed30088c61039b00840f50e6),(4,0x947927917907,0x6cc4b6c038566849b6db8b2b61136d0e65bfec08a1b14c03a2c002abd00436d92),(4,0x287187087977,0x62bccd6db7543192167e86e431e642ba307094bc016b73814001bf7a42983151e80d87421e59c812),(4,0x987887787487,0x3a061ec15d1b982da5e86f1204fbd42d25298003573d8918c22af2189b6d48b4e6013ee74e6)]),(2801800,[(4,0x940920910900,0x3206b91be40598066f5c80a8001847a971b4d8e1e1cba6a1d1f9b6c90003f1a426012e3dea46d82),(4,0x280180080950,0xdb6d89b6d82347f4330c0256740a1e0f9dad801535f94c230be000ea0f704282a),(4,0x980880580480,0x1589c01b9348206000b762f6698f05e007fec9009b0079cfb18cd909e2f807683de21b689d6f020cea1ae),(4,0x941921911901,0x6d48166db05b842fdba14e4027be7b009b0030e5ecc88cb080d07ebc01b8f0805614ebd8000106fc2),(4,0x281181081951,0xb91c8000503ee0400d891a8426dbd4da1777cd050ebde430d14ccce41b74c926d801eb7f36),(4,0x981881581481,0x85de000bc2f8ad8824f3d08994d23003564ca0248db24c1177441000c2ad11b60ce8b46a506dda),(4,0x942922912902,0x5113e41d08d8009ebeacd801d2fbd58112a9a4260142e8d9b6db6622429cfd3a2a),(4,0x282182082952,0x140007cdfe60257c79065307f9b0006d3a80900debd40d368396a70d4009b006628bcd300f0dd1850d8a),(4,0x982882582482,0x9b068542e7d07a4db0241bb36c936c03ddb7e1a0116dc00103fa0a1d87aa002),(4,0x944924914904,0x2836c05454690ece742c3de26d90120cd07a687eebfe8021803f85fe88102086dc2),(4,0x284184084954,0x8000784fda03ec3800257e50226db1b6c9cc2a4fb76478b080d4c00858f0323f67b07ce),(4,0x984884584484,0x50dba192b46c20b4ffd06d406e7fa188c00ee7f8a6c001a43fd61a0216d5fa31e6db35004d6e435e),(4,0x945925915905,0x2802ceb485b6003a6fa26c0ffbe41060224f002936f2650016367473008e3f42b3099e7462dd0074a3be886),(4,0x285185085955,0x9801f477c8c000fddf0501fe21b6c8621350027ef805dbd8788524cc1c88016367436602cf17b95b6c7e029fa862),(4,0x985885585485,0x40e7cf00101f459b6d80008e1f09b1080da7fe82301d5e00212da01537c98017bb4966c04bdda78b279ca),(4,0x407207107007,0x2c0002a87f8403abf6e94168f003cef20336c1980fefdbf10d800649eacdb6f038ab219be),(4,0x17907707507,0x50002c06ffa460024b4fe66409ea606a02b4fd36004c8de04621a37ddbe69001349ed8a),(4,0x517417217117,0xda54e9d0d5ded27e9ba1d1d6f9991e7a0117fa3e89b490779ea6c05b163edda05873000eaed855017b980208e5012),(4,0x127027917717,0x3283936c1b4d99406b6193c7db8313b5c0080f40641b80c018b6d410d8011a7e4f1c5f017ebc808c32a24bc0003dff92),(4,0x727527427227,0xdb7261ff0b0006c3d42d5018c7b0ccd0b84273266d9ee2d9e4104002a17424402659b0dc1b6d8a),(4,0x247147047927,0xc60bdc0032d6102246475399ebe0b4753000524fe6281b609f9cae949253c02ddc0fea1386800c19fb286040fd00e),(4,0x947747547447,0x85ad268440034b7a265d65a869881c868c4115e3414c02605a631811e08dfa),(4,0x457257157057,0x100c38c00234e803600ab16a06860e0dc6cf720091b87360cc3c3db26db6e2493c811e6db00d3617d81036000722fea),(4,0x77957757557,0x6c00d07fc0db7c940a05582c57eddb3602453d88802377b049b6669a2),(4,0x577477277177,0x46dd91c343501fefa022369affd032a1b62152f3d62024d7334b32ed032),(4,0x187087977777,0x8014fefeec0342f4a4c6216009f6d6097a1b6075d7f212ca21a3600199789b6c5446cdb000e77792),(4,0x787587487287,0x60785d39406f0d800529c86b15bde6808003257b17120300263fb14c0194e908a0c482f6d2de40145d8f8a),(2,0x987887,0x36062d7800101ea810163f806053dab30ca3720eb6dda)]),(3326088,[(4,0x940920910900,0x600c47411001bcdbe14d60221b548db0203bafec393816499d0cc48cd802911a0a),(4,0x280180080950,0x82a6743808281215e746a906001197fa71400645643d36db1750c00ca4d194dc2),(4,0x980880580480,0x236647601582e68ae6d97523b414db68c800c83dd1b0115f8001fed013a7340006947e18bf8b992),(4,0x941921911901,0x4004bda398557ef43a6c9029386480d91005c9ce8216e1c8314c329f003b13e4d852e0d1e2),(4,0x281181081951,0x362e8003edf24c03f3cbdd3360faa872818db6e9364bd05400adabc510006f1e691b160af75066),(4,0x981881581481,0x1b60d81c9700344e8aa11d6d414d8018e1fa4c15157b510c09782d2534dc1b00159ff96),(4,0x942922912902,0x610d84c7a003821ac00c595cfc437293d5e403260b80128ea0c9b6dc1b6dc2),(4,0x282182082952,0x3001002b3c44000af1e29b6c564366a26a1e404bf684a6db0001fb7d10e7cdd2),(4,0x982882582482,0x2825bb0dda2836e0a0dc26dbc5bd95a4e6ec4b8a0c16d44a),(4,0x944924914904,0x618000b03dca0036f6a0e9020736dba70abed199b000ff79b4c03f5f0000833e46c6d182),(4,0x284184084954,0x406c8e0093590c5605b3a347984edb21b931f38536821a03fa85adb6298234e404c2db3dba),(4,0x984884584484,0x400402d08db6058287404400b5b00099b4972850d800967f40246dbb23009355e4a6c00e18fe56957052d419e),(4,0x945925915905,0x1b4527ce6e1a4010a97d92568fa3e2816105802372ec322db301021cd4c2ceb466985c6ec0121b627bd7ec52),(4,0x285185085955,0x4d803c2f9f7304647c001affd240ff10c0396fdcb24ba30035b0e848a0cce4f85c5a02a1a80719fe0007eda2286003a24fa2),(4,0x985885585485,0x181ba2d1a1b02b7937444c119fe001625d8026017383eec081a1430080cf601f94fbe02610da0715c5c832),(4,0x407207107007,0xca8c8001f67eccc2273d04c2000f0ba43cda2200325da58544600bcbd069a67d1977403170fda036),(4,0x17907707507,0x1427ae40c0066f3f14db00a699f29b70a0690f0001607a080a35bf6d936d8aa1811cf5a1a),(4,0x517417217117,0x1b167843a03a03cc9d6929b6dc11c508d8f212ccc044ab93d1e60b1fdb06479942dc004b57b810d06006248fe6),(4,0x127027917717,0x26fcd80b4eec1b10c58c30031fff9a6050478000b4f4226f13046dc86e6261b35016),(4,0x727527427227,0x1b6e8db00338e480c9a664459002457dba4304b600d47456b069fb3a68adb142895a72),(4,0x247147047927,0x1b0007067ccc0297f64cc4a0f9075b480a614b1cf0401edda226e4194a4c079fa6d8a),(4,0x947747547447,0x7bf1a3348435b007ccb480a2b40038873022462464cced7305212bf46c6030c78004087fae),(4,0x457257157057,0xc75d18008adcf943640125308012007cfa839b2439b6e9b066d8cc125f4728485a),(4,0x77957757557,0x6c26a0f50411878d40f4a66c008687ea82e7af282136d5f5c00409a1936c9841266cfa18db1c3dfe856),(4,0x577477277177,0x308d8fbf3618a1c2084c059b68a40000fc7926e0d0f2ee1806f902b3082112030006cde4d80387b000173e9ae),(4,0x187087977777,0x646cd04b99d834c08c034a5b03ff02f48543842e08b50c5b0024bfdba306da9b1e37d3a72),(4,0x787587487287,0x26277a3000407d431e7166ca0b4d807e3db126db74e2ff8a741131ac0158321a391800e95ee983f48f0000fd6c2a),(2,0x987887,0x46f0db0016dbe0e9b876dfa)]),(3670664,[(4,0x986982981980,0xa1b0006d61ea6cc6cc68d9ca199b6d13cd36f60019a3a02ca9f800d074061b7e60dc982e70f000110f402),(4,0x967927917907,0x436d5b6cfc4a5a4a6db83214df6090cf30174735086c12022746422809cde1940498367fe1002),(4,0x287187087977,0x605d5900000903fca1b37893cb006aae88b10a580266e669b60003adfd9b633f1ed15360038e7eccb002),(4,0x987887787687,0x36c00109cf82717ca0468a00003c97810023a300027ef74b05a7a31226f1e6c9819e30081f5076)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g17ok : ∀ e ∈ c10g17, c10valid e = true := c10good c10g17
abbrev c10g18 : List ExplicitEntry := [(3572360,[(4,0x985982981980,0x36dc1b2847b80028de4114c045dced3640a07d84445da2028dc0d38c059de17fa6c01443483003a3fb06),(4,0x957927917907,0x3641fc6b8c90210ba34f66db000b0e9ee409c39e8789b0010e0f85b000751e8d3600092fe8d22b80be180035de405e),(4,0x287187087977,0x36c2eeabfd6017b0356e8e493768c5823ddce907e1803f190f0db18f2afe42d236c0227ce810df380617d84a),(4,0x987887787587,0xd827afe0005f56949800833edf330db004277f6323c66d800d0df91b0034ab9e6d644013000a61a8403daec1e2)]),(3580552,[(4,0x985982981980,0x11411b10c998126cf6c4c36dfa9802ef7509080181e9ecd81016d404460004b37d2),(4,0x957927917907,0xdbf614468007832fc130a539b10146f46a9801d63e8a00cbcfb669064536dba),(4,0x287187087977,0x1b68600cff506480907ccd98049d8f82c254f00226f80c99dcd1940334c6c0b6d82),(4,0x987887787587,0x991e88dbd4adde00234bfcda060ecdd1d303b0e626c003740f44214680020313d92280e01b11a33e)]),(3162760,[(4,0x984982981980,0x6c93ca7602b30c530087d7a18da24d5e96a80119750c2366cdb6d8d8003ac7fa),(4,0x947927917907,0x305399a879185596c3748c08c8b0002fd3473600e13903530090acf891b001637c961145a350821a),(4,0x287187087977,0x256b80005857cb6d932337470500324e4050a07e60267f00158aff9c20334dfed99b6d9a),(4,0x987887787487,0xa8b5d0cded87a377334c36c9404ccb4a4281168cc8fa6e7894284084b80040127f2)]),(3228296,[(4,0x984982981980,0x1b60010ffb85300129fe9302479a3758189ba2b26d9040070133d9366189b6c2d57f6c3a),(4,0x947927917907,0x436455f734073004bb3f2886cc1bea69e511d83001cd03d5180495d418ba62e500022b782d806a3da0a),(4,0x287187087977,0x9800212f76fc7c3f36af30e18f002dd1d203b3fca08cdb76c010b780012cde298034af43836055f7dd2),(4,0x987887787487,0x500c5cc006ded0c8ac0ec010337a0150db20c1b5484b222f6e9237a936f56c0e157466)]),(3293832,[(4,0x984982981980,0x6db0280171cc000e97a2908004fdee9e460af865d2536df9b6a0098f2e5800a6004f7f176c00051cfd6),(4,0x947927917907,0x8c036337d2d8a2c6db08a781afe7d0c10004a477e188689f1cfcdb04022ffb94db666c008cba7a),(4,0x287187087977,0x18d32600e04d41931da1b3a292830015e2791847c7909493b40045d23f88d29f111e854db6090e380002a07ca),(4,0x987887787487,0x101eb7de141b6c5211d320db00a19d8366c002c87f9bb6c06c6369e8e0c003d0dfb68c022a035a85a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g18ok : ∀ e ∈ c10g18, c10valid e = true := c10good c10g18
abbrev c10g19 : List ExplicitEntry := [(3588744,[(4,0x940920910900,0x36e89b1dad40e86b39c36006b6f9c2402c478005cfe8988684028dfec910b1804eba484b5e003796f82),(4,0x280180080950,0x32373607ed3d10f50c008a5ee1601f986a129b0018e7e4d80029bfd2c3b8b200014e57e0c03d00009b27b2),(4,0x980880580480,0x110f43e5b6c5cc125fd9020644062b73634229f462600142e0001157badb7ce),(4,0x941921911901,0x4d82db7090090419a011820178013fffb164d80edba0028de7e326c529fe8dea),(4,0x281181081951,0x10b000f174000e95f29c8714ea0e54d59ccd3600bcafc0a0c13c38ba6b50d802841783cc021207992),(4,0x981881581481,0x305a9d801b17a3ddb03d002e825002926c61b606a73f62cc18bf8154161f16d06003c3e7e92c0a0a90da3398c6f92022),(4,0x942922912902,0x28375b3bbbe3a0a20374f80095cd884636d0002dff6dd10c01a27d92db0016b4f8264dd7b0f5b00d321a842),(4,0x282182082952,0x1000e01a7e96c0111740a21830182d80088e7d3a6644ab4276d84687dfd0936c0ad21d8618501fcd58001ce1a2a),(4,0x982882582482,0x47d9d00005357bbdb6e58680c86de32000f29f8cd8007927936dbd650a18449f618a),(4,0x944924914904,0x1185d985ea14c206db330c00ee6fc08c001d1fdab48c800dcbd4208da807f6e5e86fc46d9e8024839e6e),(4,0x284184084954,0x302166003ede60e5b74984bb5800a2ccb02069a6180cfc402eadc00095fd29d001e0978a483610066fbd856),(4,0x984884584484,0x43004b65f8661e1a3d0d500879c0078bd126db6e54db64a62e6c1003e76c6e1edb0080b6c1a),(4,0x945925915905,0x6d1a291ce0009bde8f3202e67a69ac785f000851f676dcb32311f60c00014578100daef452230001df9e46c003e0d7f2),(4,0x285185085955,0x10008a3f40a7bcf136d8021c8fc020000618fe23801fe10005b31ff36c0cca368ac5aee603dae6daa),(4,0x985885585485,0x218004db1fb49cec0315e628850c4f59c758008ce3b1cc33cf582102e8bf6c94000d73db880ea6da7a),(4,0x407207107007,0xb09c878b0c04bdedd2468ede2d1fbdb76a6db66f0f85e10718fc368cd10c9e2fed049c8047341a52),(4,0x17907707507,0x15cb21b526d536dcb5ff41aaf63e4526b02b3921baf3b48de32a2f004d2fac1a8203f800905f9a),(4,0x517417217117,0x10f5604c53680f23629d230019d7dcb2004c368ae6db1b005a7eda2),(4,0x127027917717,0x8c002c9f04ff9d84500ce3d38db65a0dc136004e0ffe150b005aaedea1e2eae86d82),(4,0x727527427227,0x2320330069cbf9643c743531328ea34e6004db6000c38fa200089fdc248363bd257a5310daa),(4,0x247147047927,0x6d8a9b6f9cc14b0fe40c2c0c86db0536d800438f42c32f36adb00263ffb204b13a822),(4,0x947747547447,0x2806413db721063e9fa1d286d082788ea06c86811941b78cc7115c8511b0c2ca43a32),(4,0x457257157057,0xdcef003ade986c795f3506c920850def0245f6c09b381d1ed4300953cff1b603dccefd536d91181b17a19a),(4,0x77957757557,0x6c818fa7c00168ed00f4626b800117df9b9813aac010bbd122000407f0721e301883e8253005e1f000adf9e8e6c9b54276828d8009bd782),(4,0x577477277177,0xdb706d87089fca006c3e56008ddd0a30d91dce8d56c0835eda0d629a5cc1e080838fb0ae),(4,0x187087977777,0x6c5235c399ad800844fba281b7810d1f360277c720c10df26c078be9460c07ed8a),(4,0x787587487287,0x6793f90db9b6c0018adf0900239afc25064c91b9ba39362077dc85a0a579402930001083e8840003e8faa),(2,0x987887,0x32c08a60f01b6fa1cb98d5ef40001337d42182)]),(3576968,[(4,0x985982981980,0x61f70f0009ebfe42197b71168cc41b004d80601edeaa8604cf7db253709b7c610196878e886),(4,0x957927917907,0x40925700125743443f49b7cb6dfa801df927ba83ae8e7ccdc881a17202cdd2),(4,0x287187087977,0x8127bd20d8029aef14c0659f001be760d6db64c21c73e141b6ab6db1307e77001946e419be),(4,0x987887787587,0x606e0846ecb84c0407cd94300cd27feed36c5404ee9a366db6cd0afaf80078af92)]),(2794632,[(4,0x985982981980,0x2c1c88d9398273b4643035e824c320a60023e79a40e84c007fba1cd8391ddd856),(4,0x957927917907,0x4e1ea004bdcc30186d1dcc5d65a000050bfa6d3f3a334266db6c9880019767cda40a10cdb6e5e),(4,0x287187087977,0x4005aed1c9da9a00006a1f0a6dbe28500b96cf444d80a8d7d0c6d19a5de804db679411e8ed901e),(4,0x987887787587,0x36400c6966a16e6c00da7b0b445e380196b000085b4136db064012ef435829fad1536739a3840660664fd012)]),(3196040,[(4,0x984982981980,0x87f46c3427ff204a6d9214008062a3f4c01fae000b5ba05360858b080198ae80012d1e09b0a67ffd02610bf9b06),(4,0x947927917907,0x21b6001433f4c81f3000cd2f62598ea772818840034bbedda83cdb280d61996e002087216cd926ebed85140024cff416),(4,0x287187087977,0x3d0e034ae000c25f408603734ec53e6d0a7fd8749a61dde68cd80a4334fd118003b07f04c66e78001c43e14300a13a82a),(4,0x987887787487,0x460042cf05806d1c00edb6254a0295ffc74691a43530dd2600311d18c1d88c009bbeb04a6dd11b6dba)]),(2802824,[(4,0x940920910900,0x40021668690c6f9aa34809200857fb330b1470007eb3a02d2830a58ce5012c21a643171404646c044edff8a),(4,0x280180080950,0x360679a802c03b9f41e26db004b547e8860477bcf41931073c35e8c44804cb31800129308294d89df6ad1da8495aab476e),(4,0x980880580480,0x26dbf2010faca034716980377f083cd87105f9d04f36012d7da1b00167fb1736da92cbc860002767aa),(4,0x941921911901,0x4006fcbec400defdd391b54c0fb6f000488345446f510c940713a3776c04216c79a),(4,0x281181081951,0x1503618000805e44f7d192218004f67dd21535c00fd3a84b186009a2c000249d14a0db26db236c01200782),(4,0x981881581481,0xf6bcdba8db845036d8001fb3c1f9185c8002063f2e88f59ce0802a59df67404336b7b20131fdd2),(4,0x942922912902,0xa01f2643831361e6091bd7b07f7ec183d322c9a3dc98064560008d2e40d0647b0983fb61500fda12),(4,0x282182082952,0x21807b1b7e2cc001db6c722333cd89b025c2d21cd805fecfe29b66900294baf421696e8c0027d2f36),(4,0x982882582482,0x1ce588e96b4041bc732809e180007e6792d81290760a8533d1b026d1918198003ca7a7086d0aacf7d06a),(4,0x944924914904,0x4d897470000b7cf379b6980acd8c504e99d940c90010827f0392ec370b6db000b65ea404098c000b03a2012),(4,0x284184084954,0x1b011a4da03a181f1ba374c1e96ec1fbedb44100251f7821b7eb600f4ef78b6dfa),(4,0x984884584484,0xf5bcd8246dbd48c002cffa9b280003f98fb46c4700b0ce41eb607907e41921c640067223c5cfa7801afd07ba),(4,0x945925915905,0x2800a81800226fbd5b0001a8f9a46c00075efe981f9de60e6400d9a3f8bf31af213a31c40084fc00020cf93000c83e6e),(4,0x285185085955,0xc5a85d1046da39808c798aa004cb60016afc80d3644e22cfa1a006f1a82a6c19447461306),(4,0x985885585485,0x6d8009c0bd45000445cc0a98091da0208015c0019d0d2d4c089eedc34d8035ff601843606d892136d192),(4,0x407207107007,0x3055dd0ccc145dc002bbe60e49b2424255012a2f5083603b14720a9b0049bb9024c22627c80a),(4,0x17907707507,0x15e6e003b33d0db38a72f3b0a66c004b1bc19a87430096a3b62525f9a3d316c3e004e3390b48fac0425d0ea801a3f800c9da02),(4,0x517417217117,0x36273c73648c0e90be503a50d90a2b90609141700c767461cd7401a0df424c0833ec54024f3de2),(4,0x127027917717,0x184d6a692e295a74768c00049cff8c3197f7bd09360545f0000da7ccca01c8323d3548300a469f4b0e71a81a),(4,0x727527427227,0x1b2a277a3236cea0fb00019e74232344ff9800d655a2ac099bdb34db706c00c32f9b20058fa29001637dd2),(4,0x247147047927,0xa04e00eb1a71b5720f740042198d1c57375805eed0d0a06c000813c0c3bece0022e8e82e11fbb0da8424f60ae),(4,0x947747547447,0x4d887545d08c3d1f9924658014e225c53d00a400abfec19db6cfcccba386301b9d6002f0e8c6d1c6d68c0001bdfba),(4,0x457257157057,0x136dea4000e4ffd91b76b0707cc4346651f257410837db000215beac644c30283e41b802),(4,0x77957757557,0x540d109f025ba5ba8781032195b802cae80086e5345115a361049b613397fd8039206f8a0c01e5a7bf6),(4,0x577477277177,0xc3333a29306000285f26632f760013068c9003f67e909001e35f7660e7d800dfb9e221b60c8320ae34b6),(4,0x187087977777,0xfa1cdd280326cff165000136a3c4e4d53dd2054d9b1b9ba61b607259f70a6db009dff7a1990c0014bf8a),(4,0x787587487287,0x200383dfe5816746909100c71e69032803c6c00623c823342716647457017f3e000313bd136dc286c0019d0f96),(2,0x987887,0xabe7474468c407e0be13000bc274150de2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g19ok : ∀ e ∈ c10g19, c10valid e = true := c10good c10g19
abbrev c10g20 : List ExplicitEntry := [(3327112,[(4,0x940920910900,0x2015196bd4802de477e261b646dbf4c81596dba3534478054a5fc54db55edbde5f80005c9a42),(4,0x280180080950,0xdb6dd878bf6de26c809c993a10e0a4777414306d92d3607a80181231800463b049b6b305d940cd86d80001fef86),(4,0x980880580480,0x1b6023af000757a4b608d3c002a67926d80142fd809b6daa9b68b6c002aefa4c0465d4088dd2),(4,0x941921911901,0x10c0039d9fbbd8322388bdc00e92e880848198f2c86484403ddc7504080067cdf668800c479b880f2180042efca),(4,0x281181081951,0xdb000409ed8722f0014b7f648c005f4a7aadb602cbcbd9262576f4199b7c886d5208e0010b1c868c003396903a),(4,0x981881581481,0x1b603d1bba24db8250f35d40d301bc7b04800df7982d3a045539a088017f9fbb421b0003e77f8844df003591f06),(4,0x942922912902,0x741bf2fcc0a6d80315d41191802bbc20b31386b466cdb600d614fe5460020df47972ea0012c9d101cd192be67800044fa32),(4,0x282182082952,0x72d7989b7c9437660c59ec2a88dd0080ed348325af6018f692e),(4,0x982882582482,0x6035e6826434d80851a5ec6c0848f0002eb7f49b109b78007e05a6184fdf0014a731560c023ff3c4f3097f98326),(4,0x944924914904,0xa0025d98000e71a0bf6c002fffd950ec18e3b21dd833406d807c82260bf724076444322137fd27a09c1bee60d54c0059d7ea),(4,0x284184084954,0x98b4e8f940036cc802e9db40cde6c1e00ba3b40c6dd840090009c3da89407d64348113646c4643423800221774006),(4,0x984884584484,0x4ae6c000e9e1f51204344b841ecd8003357d16046d70005a7a32a1996abb085801726868a06d962ef2ad14a1b46),(4,0x945925915905,0x18aea7800d91d24c3235a82b990411cdb6291830000593e698726790d96507621b44c0edb61b2),(4,0x285185085955,0xd4030e4300025ed20666c0361bbf5c436d990a5d401ee4cd05316019a7c8cb26007ebc8308cc022f686504a),(4,0x985885585485,0x9809c6a7ecdb74d85894aec10401a218007dba7b460000e79781ba0377c8f4726c03175bd91603876786012),(4,0x407207107007,0x141055b10e8ca601072f4126c04cdac144602a468f14c142f8008879a26c536001f27a9b005b99b5006),(4,0x17907707507,0x300b6a9e40d3600f1247a2807b5d38586e43241f3600e27b0049f7cd1350ac80005b2fe6),(4,0x517417217117,0x6c2165f081d4c111b911eadb6c4506f550c38adf72026daa),(4,0x127027917717,0xdb002efef868c686e684c5030047f8001fad884d0061daf4a480129fd9943013381c82a646c0980b447cff6),(4,0x727527427227,0x180fafed0010b01a64407458bfc00a6afd012560e00003fbea9126ad98000b2da72609b59a83321b86),(4,0x247147047927,0x10000618fc100503a721e9b0068fc00061fa86b4301b154f83cdb02a24c000b67d8f583f2f0024836831301cf5c000647d04b6d9a),(4,0x947747547447,0x4d4db66a600b9fda28d82c1e0d152803aebef90081fe8e4c044dc00266e434db6d82),(4,0x457257157057,0xd80204c7b5307f179921b17a1d9b6c2b6afe60d36cdb650e4db6ecc2573cdd2),(4,0x77957757557,0x6c0c38ca08340003c97aa6d8624c37d3457a36c53650f660038fde62d91b55cc1f8f8fb0b6),(4,0x577477277177,0x13db6864dc336026767ecc2000bf3fe2a0510ddb12a42038dab509560c000b57da221ca),(4,0x187087977777,0x3600468bd59b54436fcc089befd50c01c5a67c36db24d80f4cec290009e6fca),(4,0x787587487287,0x6c01f8f6650017fbb414f2243fb8232382c0095ff102110005ade4b00281e80410302069a821a1404f7a84a),(2,0x987887,0x8bb9aabc3cda33627306004c53e866c0bf4e846)]),(2918024,[(4,0x983982981980,0x141802106a18651fec876e6c1d107c863b15fbe888935c8365b0181763eaf36db55b28c990747a),(4,0x937927917907,0xd840ad800027678b029d6009f7a7a60fa8b0008a3e814456d000260f64db000130bc950c1560342543000a4ffc800903d92),(4,0x287187087977,0x6c80e171e6c39806cbf42a6c8067b1874217573c073d7686960dc1240936c0208f7c500a13db3e),(4,0x987887787387,0x6db0af53281d9401028f5fa98136b1d83883fe80029537fe723046e0bfba5b6016b33fa4c8c269db404491f4306)]),(2983560,[(4,0x983982981980,0x283600023a3e9a3660b8c7dc3d23f7017473036c99b0854f8004d1740a81cd86e1e936db1486c0001faf66),(4,0x937927917907,0x180140f3405b000983cd943e08005f3a7336047fcf6221803c369e98166ef410800039bffce),(4,0x287187087977,0x3005a01f41000d45fca60788dc3034db001b6600030fd39309e5b475b6d1d36d56d82),(4,0x987887787387,0x1b70947002557e9cc43669b6f0db6f123482931a6856000266d058823e012af8408886d82)]),(3049096,[(4,0x930920910900,0x13582c6d156c8e2d7360986fd90d01b018d1ba6d8d26eec3a36db34990224009509a3a),(4,0x280180080950,0xd8082e6a0810c011dfbf14c054ff72d80eaef78e6c008e180008bb45101fb7a80288d4d80273b436),(4,0x980880580380,0x650e2fd345109410724d9ea06e0191f45230ab6180a0dea6d920725c0115b0839e),(4,0x931921911901,0x500b741f20936c158f0e41d202ccdb505340c76ddb218246cd6c06ad57bf4db0001b8fcc2c57b0006eff92),(4,0x281181081951,0xa18048f53d8d000845f5006613ebc00124bde34de281d376001340d0cc102b36c10307dd3dc8c317eda2a),(4,0x981881581381,0x1b63a4510e4154011ed3c128084b9fb048d80493ec5280bedbb1023a4c062bcf5b4852),(4,0x932922912902,0xd802c6fb6c6d80006d3f4f10c10ebf80023b1f289042232286cc98ee9157300b6d8089ff40a),(4,0x282182082952,0x6db06e29f21a6c00164fba6c004ef5f45b600061f7a26391da3726db54c0d558005cbc861003293da2),(4,0x982882582382,0x610317783605460005b0f8b64d81e8dc3b6e1cc3b59983d7a3112b2c06e9b080eab94060c0d92),(4,0x933923913903,0x6c033cc20c36ca896774b66065f3d075009d9e0044a6fc440581c00009ffcd46002c7c0004fdfc90c990f0432924b800217f907a),(4,0x283183083953,0xc04f66a04a6dfa61b686a08bb5b800307740610c09b6faf058145f80016ebe6e1c4f992dbb6),(4,0x983883583383,0x36d90a030c111b044030456d00b36dbf303c9fdba9060cd5e87c9b00955bf26),(4,0x935925915905,0x10d800074af7241d331415bc8333838646dc43054db474216108853d0007b17fd2),(4,0x285185085955,0x360f281a52dbd43333a182d801fde401980500f00011fe8a6cc026d8025ca3eeb18a23bfa86a),(4,0x985885585385,0xa00a5042f34828152360116e7f8236003cc7e24db95301341f475400165600043fa84310839b96),(4,0x307207107007,0x9b60906dd990da3002cdb60c5000d4b5beee60915e89040c646af800087f464c3934e439416afa3a),(4,0x17907707507,0x506c00191fcad805b52c20f4ca0eaa62e7e998936c7f20d68cd43740c0c0005ccf56),(4,0x517317217117,0x3d3050ca0a721b5c1eb436293800697dfd611c300593d009957f7368cdba68003887aa47431f02be74211b00871fa3a),(4,0x127027917717,0x18609743e40e91ea61b6fdb823487280896c87c64273f18026c0f45481050f6f0d800113fa2),(4,0x727527327227,0xc2d7643666c80a34a5fa2b8c239b6f14366a4043c305e19c50093602214d2d2361288c7a822),(4,0x237137037927,0x1808024b583281524ed1f3918ec006b13de22b0017bfe0c9b7486004104f6421b00093eff10266f9b2),(4,0x937737537337,0xc3014d92fd1034e2d8a446c68545f7d292600530c3ec46001b0be9cccc1da34330523b41a02),(4,0x357257157057,0x3206dd43387b8d3b4051babdc18668bcd13017d9c000d5bb09362dc229e849b6000d7ff84d800b47fb46),(4,0x77957757557,0x6c3f431c1ff34c113f00d3b0005fbb0e99037623263fda00b10660c0da40d0f3a4431a693d81b6c069afb76),(4,0x577377277177,0x230ac163a80bed84a297a0d48002885f076c0248350164307b6c0db00254ca0e7cd80cc96000518c20330406e),(4,0x187087977777,0xc2317fd77f4f36da258d3c00029d7b2c27ec3a312089a8c004531a1a825aa736aa2011b566c4a614dcbc822),(4,0x787587387287,0x1b6cd6c2345cd9141a266811f1830078ae0002dfd0120247dccd42ed6ec0543004d8dfee),(2,0x987887,0x14b6c0b74a04006b273066d98c306)]),(3573384,[(4,0x930920910900,0x133f00776f908364566d612b0c2f5b5f6099a1f898d01b05b89e41d6c004db78346db66),(4,0x280180080950,0x3140dd1cec24d80d966900a5012abf4432e650425023a6608f2e6501a74590dc8f9346dca),(4,0x980880580380,0x36c0ecf93d18998efe7fa193082d5a800f53ce9940a384f200636ccc00adad824c506987c73e00021678a),(4,0x931921911901,0x602cdb8001a7f4233406e7a20e8b44f67c0085bdb131fc054968c9286375237b06260015f3f25340ea74f5812b3fd00e),(4,0x281181081951,0xdb6d4c043fedd4c0020cfc2c27af8012d83c9a6da1b0018eaf26628c868e60be21a32),(4,0x981881581381,0x1027800d55f84d96004806dd6ffb40ebaf6f998096bee9c493ed8a4df186db06),(4,0x932922912902,0x200df7f68680b8f13601cd01f4efa48d92fa07488ae93e0e424436c4c694fd3d4db7202a23daa),(4,0x282182082952,0x46006d9c79361b6cc21b66a00369d3111ca02f37000da760599404a0875e2600138f456),(4,0x982882582382,0x42036c3cd1de8300112de8f18074898006f3ca0c0824310083fb829b6c930e70b49610346),(4,0x933923913903,0x11ef80b6790059a06e9814ff00142e10318a500d41d26a30f1ab3780051ef40540457e5000015b5f4c9b35800bb7a0a),(4,0x283183083953,0x87cf20102b69db36e56c81975fa83221b61414ece805b0017a0f6446c7f4d274510d2000056cf26),(4,0x983883583383,0x681a03f005954d29d03001257d506bce6ea00a818013c7d0e4da801e7a0d63668c003edf765035a37660c50ed01a),(4,0x935925915905,0x683776c0007f7d1360725d8a36dcb040c001337d96c000649e0cd21ed000169faa),(4,0x285185085955,0x634068b46890064d3ff84a0089bd08b02a2350f6617a0c00afbd0d11820070d1532db860068d744080581d822),(4,0x985885585385,0x98231d00c06cc3db15000f86f60201c798bda3a03f5840ccc32843310e88dbc6),(4,0x307207107007,0x60006840f150012e30001f86c5a46c01867a5b8887c02d7600080f465323602b6307d31f26436c8d84f2bfb56),(4,0x17907707507,0x6e61bb1d1c8128015d1f833009ddfb6142536e9a0db179b037a526846db281a),(4,0x517317217117,0x141858038004e1a3020cf6db04db851b0175ecd40936c001d63d1682eaa7c85b36003bd3ff600db91a42),(4,0x127027917717,0x11b130d20db00db2800c0095ce8e446eca00747c2034db136d847ce2d8a6),(4,0x727527327227,0x54fc86dc2d3772312851e8d82c00bb9ed13606fde002fa1bc8db23015e8ee9b64621bb6),(4,0x237137037927,0x1080adae34530f6034464d9a297d86c911be24c590905441e7b40f590c01072fc2),(4,0x937737537337,0xd9d039c0020a3502640dc1e0090f68ccce903801f63e8669ba6de1806b98418987e1680b60b9abe886),(4,0x357257157057,0x26e0c554f800e6f4653417e133605901f3a04a389d837040d80003a2fb7362405578b036214556edc81a),(4,0x77957757557,0x113f007a557a09f5a85b8dfb9db94e7c580d941b1164768cc611c000833d136db543a9c6c12),(4,0x577377277177,0x9b458b01d9b027ff001d63e6102abf73066941b6e160c01a86900bca4330048bd166df2),(4,0x187087977777,0x6c0aafc00207b9046a029a32f8400cc43ebd801000d0dcf66d41210379f8001795fe91910dbc0043435800d800429fdfa),(4,0x787587387287,0xdb000524fc18362886df98b02600545d1c31b0b9a1f3c931a4184fe7a0de261efa68ea00815a72),(2,0x987887,0x10e7edb046e0f4c412c790211b0e2aada42)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g20ok : ∀ e ∈ c10g20, c10valid e = true := c10good c10g20
abbrev c10g21 : List ExplicitEntry := [(2889352,[(4,0x983982981980,0x5140c53ac876b021fe62c4362661526db71004707456228f4f7442d0cba1a),(4,0x937927917907,0x63757e002a73d0a6db628503666c0a5ef5ef1c42e7c80ba542f614d90d9a1ce10fdb081be320a0ba1b2),(4,0x287187087977,0xdb16c43e520c0062380009174526c59b7ec0a0012fd80685a3c6143f4e36c0041becde),(4,0x987887787387,0xa0003abd2c90601442179a60d7761a946de42032da3a6b98f6dde00053afa4c282e25d114c183660806a20f220f40a)]),(2954888,[(4,0x983982981980,0x918f662301878fdd26e81d11b60c491e8ad8acbc013c3940cac1eb91c1d415c4337c802),(4,0x937927917907,0x3601abbca026c8cc33b7c008c0f2186a94005012fc043006e9f41264f6ff3543abe806),(4,0x287187087977,0x60368f000420d04db853766c17d8e0006c5b0cc5003675c0023a6c1a46c010563dd300e9fd11db0341ba802),(4,0x987887787387,0x36c02789e1059c2379d72109b0058f69421b018f25d1698061f69aec007cdfae64c4d82)]),(2926216,[(4,0x983982981980,0x6d805bb744364025e40001427e93600538e581e90d42cf73e4e6375d6fa39691cec5c1039509c1b1014ba0a),(4,0x937927917907,0x118e8c01127d1d626127cdec331e1ad3d0080fa2b26828798000ec3b02450c2e0029d68ce2edea0de33015e3db2),(4,0x287187087977,0x61a8f3b36004ad7ca71228deec63d0303be57bf4c0ece600109dd12d801d21eea6de141b001e2f8a),(4,0x987887787387,0xdb70c8db364d8390dda288002bc7cb30463cc1ca7f90c0081f6f0724af43602cabe0001f3faa)]),(2991752,[(4,0x983982981980,0x1b600033ff610e8678b825d8d70ea3884506ed30271bc004ffa79b008e3e000207e419c46d936a4725a22),(4,0x937927917907,0x306d1b001445eef20107a6d800041bfe62000334af170b33db66645da00044b7c24001fb3d0c0d537f400e),(4,0x287187087977,0x30475f20f971bf773a8126188cc206c12801229800419a3b843000366fb5b7036148b4048c0014b97c1b603b83e8ce),(4,0x987887787387,0x300455d0cb6db34d80a65e409c3187800413f8420036cb90723036ca6e969b6001347f009abd80274dd82a)]),(3057288,[(4,0x930920910900,0xf4adc30db2007c50650023476c009474b180c04721b6446a12c780125f414595ec60039ee053001db7d80a),(4,0x280180080950,0x61804cda6140349b5014218009ade4b603839fee19b00360bc82913860216d3d36eddfe8ab14b49c852),(4,0x980880580380,0x1b63fa079e1014a3d41131a6975025820d4e00058ae8247027374c12c1f2400472bdda),(4,0x931921911901,0x140968c26e70cc553de000493f29802a59f479180afe13e2b6db644636dea),(4,0x281181081951,0x1b271b5ea0469815cdb00b2dafe2812536c001f67f6b6002c0fd2806e760011c34512cfc0248ec22),(4,0x981881581381,0xd06f980c73ec530c49f2d1c39000202df29b6e59b00ea8ebe9cc0dcffb44ef9a12),(4,0x932922912902,0xd801cc37d9b50145ea3a1240de7803246e80a46d81cd25b5801509fa9b1520dbc36d92),(4,0x282182082952,0x36ddd3466c01a219f2a56643c444dc46007b77e59a00016e5e8332e6ce),(4,0x982882582382,0x36c000957f22c0d014cccd435c4342195d399b0cd97350f43d1f21e1b0039267f94d891274376),(4,0x933923913903,0x32171c00917639940d0103e8cd0110d80816fd308c017edc2014db351be4c8d9bb7707a61b00a2bd82),(4,0x283183083953,0x83127840c480b409c20d4db6421b620c7edec11900a31a326dc69e668092c68daa5b3b98a),(4,0x983883583383,0x18534b80065b860005c1b9f260232f80019770824db6cdb74460c1bf4b5311018fa0c08582a),(4,0x935925915905,0x141f193b43a01a46c0004aff144fdec110117d393602b07d01286c00051ef44db76b826c53b1ae),(4,0x285185085955,0x46001257e96125560024cba2bcd91052d405db689029c7000fd7436db469ef7d05b941856985f630db60015c2fe2),(4,0x985885585385,0x40043c7a07b3d4052001c9e849ea4832c5c87a12437e91b51e8fa2a),(4,0x307207107007,0x10031b60007eda48a4ff14129b6001837b2260063679b886db1b480ff063040573618228d24173f4000407f06),(4,0x17907707507,0xdc1c04ffe8d136df336dcb2007ede0008c3eacc3d16c00a383a05b6509530003e9fd08002e2782),(4,0x517317217117,0xa0032d7bb4d8009677b246d9a46498409643331215f001946d0588600cb99ea9802719f9a),(4,0x127027917717,0x218626c010babe13015dba28db30d883d84536cc926f354c5cbfcfda1b6dda),(4,0x727527327227,0x26678be005162ec6221836db2529068dca6db6c14b7c0009fbcd11b3017a3d21b02a23df2),(4,0x237137037927,0xd80e6f4611b62900784fba686c1cbb424c895b0012a60000fc6c49b000326fb66e060ce7442c1ea),(4,0x937737537337,0x4600e782f81b0337fcfd503a1fe8b3060526c0016d3e86c10b1a3348db57cc60775950e8a6),(4,0x357257157057,0x1036083908e9add015cc32811f360670f6505a62cc9e43274381a90568ecd1223a0c43606847fec12),(4,0x77957757557,0x1b40c5c41e9e60e61499c82a90287080728f42220022b7d859b6ddc306fcdb7ce),(4,0x577377277177,0x8010233c48db6d5303637e4126404d86930c20a18602386001f869a9b6dd346d6312da02),(4,0x187087977777,0x130ce00be9d12d36c910c000777f1720001257da260e75b0c89800f5dbfa88c0eafaed8a36d82),(4,0x787587387287,0x36ddb40478b00297e60cc92e7004cdf9831a016657af80109e5001001a0cd15323f66dba),(2,0x987887,0x102ff3c86261604fa024e9962e70023e6d002)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g21ok : ∀ e ∈ c10g21, c10valid e = true := c10good c10g21
abbrev c10g22 : List ExplicitEntry := [(3581576,[(4,0x930920910900,0x58fb0c199cfe006f7a3328452925cd9086db749b6e6d00a07868ccdb6c46ffd1b60e),(4,0x280180080950,0xc1b9008e683638c00a5f90c4d819fe43e11206c8090d7e8358530f005dc57f510db6c2d1f356),(4,0x980880580380,0x30f846d826db218b1e86e6000695f645f2ec3c19d721b16faed3a7b6db34a02dd0650dba),(4,0x931921911901,0x80170135fa9029b674628800631fbb36d8f06b3a2991b06b64b90c5940188027c217a286c567875036),(4,0x281181081951,0x4600c21720ca1b0003c0fe911a1410837b9d84248332360007a7f86040c00fb8781b0084677a2),(4,0x981881581381,0x6c264f2da0c36dbb4d19859800b03a3361347c00a73f7e98209fb6aa37e300359bd0f50c0c5360128fb36),(4,0x932922912902,0xa004f1f6e90c03f37ec1c20006c0f26c249e86cd9b6498b6d878d0d80027ffd9a86b0c36daa),(4,0x282182082952,0x80259b614a1ea4d9ba0266e7e9b6f5e4d5fc802374e35076619403000bd4b61961247edca),(4,0x982882582382,0x602cfe40121906bd618000d77444800ab179983303281536003f67b972362c6000833ed88a8b80e978000977f8e),(4,0x933923913903,0x6db736da25837461ab8c005dbc1001cd80babdd189209d41d3052c6002d4680408ac26f78e),(4,0x283183083953,0x10124b503302e44e8d4d96473d20b360bbdd60011bb446c87a98004d5a0b6d8cda9f38440003e8f904c7e00e5ae8c6),(4,0x983883583383,0x36c004cfea65173e501b36df9481c02a2e90529b6e1f6db6e98892ae86ccd8010f8bf9e),(4,0x935925915905,0x1804ae7b6dcd801e7f7f897573006a38002e5e410c6c39e6084db01039a3981d537422314bb0dbc588d60fdfa),(4,0x285185085955,0x103724f800115ef36da4211836c00224f36ac83c868936df27eb083d3678f1b446c01385fdc2),(4,0x985885585385,0x6d89aeec30007adf3503edf001503e0ca7b700221d2004a0c0241600081f282c20034ddec05ce3808b002df9d20c071fe004cfa5a),(4,0x307207107007,0x203f803032af036d9b2867494a0c077fffd9b25b38368400368fb4644d8d43a),(4,0x17907707507,0x1840004acf7aa1809347e401450c4436693985fcb83d3964000faff821b57dbf36d800aa0f56),(4,0x517317217117,0x2049d3ecc230700481b1292d8c2064f900110de6884000224f50c1d310c00b7fdb31d359000236f8a),(4,0x127027917717,0x6d9983b9baa0436169e82a8aee8dbbcd8019e34a7a182ccf8006f9ec399b6205b5d86b6c0311f66e),(4,0x727527327227,0xb33b06498372cb0014dc7a52e1628b743503707b10400920df661f75a3b325a),(4,0x237137037927,0xfcf600758ec10208c9b02c3b6c4aca0a98f996800a5c7bf0c68030049b3906662dcbd1a186dea),(4,0x937737537337,0x317d8fb20402507d4059180671f74ed3649d0d1cc58afc01d6d2f967518118f41a61b950db6c5e),(4,0x357257157057,0x4daa82513a87250620202007e96d00c73a8426db05b6000c31f826043e1a869b148af001400ec72),(4,0x77957757557,0x4cd3768c1807183eec081b34c900a800798fdd0c015134f62210f00685d812),(4,0x577377277177,0x362b54feec1004bdbd0199102c99b236ccc0bb2b4b4618001be7d839e5380005d5f2e),(4,0x187087977777,0xdb6230e53047a5ca0a61cb5801fb790226d455a6c3036db354301427b60c5f21a2),(4,0x787587387287,0x6d800a2ff5f5060208780017f3fa939001283500d07d99b502d8688c306440139fd83a),(2,0x987887,0x2369e40cc196fb6cd201bc6a02b6416)]),(2897544,[(4,0x983982981980,0x401a03a412941b36fc1036093653a2336c0052ffea900034ef14e113c5742b90f1a3f6),(4,0x937927917907,0x3003dfbd8a2b06577484816d3ee1604b72d05a18a0f60dcd800e9bf69b7f30120348b6e86e),(4,0x287187087977,0x60bfe180020734557346a0093746c80def066c1a218000d69e2c1d62e8298067dc2034393e0019a5fea),(4,0x987887787387,0x4657630c0008f9a0bb40dffb668366da05350e9360629ca799b64a004d4f7210dd2)]),(2963080,[(4,0x983982981980,0xd942073c9a625bd4c86fd2111204c00e327d0efcdb0082bff936c8bec08d0991b64b6dbd6),(4,0x937927917907,0x36db64602df8d425f16050443bda126db636054e077a069b0060deda1276798a),(4,0x287187087977,0x6d82468d5a83be41b9634021a8359ee001596c124c00d734c56038a0ba84239bba83b402a7bd82),(4,0x987887787387,0x625eff0002edf526020af6a12e6503628985fa0a8da501cc9a326c0474b3edcdb3443044003686ff6)]),(2799240,[(4,0x930920910900,0x560210847411b5802806bcd28620e86f950c004113d8346c0005c8fa39809fbdf08013d7d92),(4,0x280180080950,0x43000445e06e05a736f422810fc78002ab9e6a026b37ed93004de1ed4c100ae001fb58a02a6ddb34389f00383cfa016),(4,0x980880580380,0x600fefb66db000a21e6c803637b9314b7ed8000eabd9a508b6db0002aef54601c55a31b00a318002eae856),(4,0x931921911901,0xdb6a6d21ea6c4a87fd439b647c84374bd070004a03c11001a8bf6e4980f6eba81a),(4,0x281181081951,0x1b6c06ee33fa2db7e982b97314db002c0af6690008abd56c001fef361433edbb36051bcc0005b7d1de),(4,0x981881581381,0x8dbb2866c4203b50dbbd888c7800207f030a1dc0115fa2b108c52015da4bec12),(4,0x932922912902,0x1a1c5401c80888bc073cbdda40ac0cab8002c47888c090612f4446c0b411fd8718a8b5801487e84980abee833a06745e1802e),(4,0x282182082952,0x37a6c002e02ff53218e658b90430808f8004abf46280ff9c87cc8fde62ac18201002f46164e5012),(4,0x982882582382,0x323641dce0213d3588dbd183502b2783c01c3ed1021e246c147d6437658100d373c000324d19e),(4,0x933923913903,0x50d826f957d11c50026783eddcc0bdbe868983400aba4f74be960349ba2d1543cdbb9b68a4e97a19b20a),(4,0x283183083953,0x119ad898023523a2cc0bfbed59901d27643000d11f86400da3c00110741303b1ba1bf6c031ffa42801c98f416),(4,0x983883583383,0x36dc8400387ff729b6db604008b5b50b4c6cc60130db0c8c77cdb68e2b2f04767da00283601232bf92),(4,0x935925915905,0x3605ac3477d08d59e08ba734579187f49be8a880025dafa36d44b9b601a27cf8186dc2),(4,0x285185085955,0x1a828300142741849dd000be77c1360d9818003beb453612777bdda4adcc01ec073019b6d93680acdb1c82358fa84a),(4,0x985885585385,0x77139b1472be7ec9b000ef3dbb360122f8003659e88c1010e09f6986db2440f9003f9ef62b06c0c0071fa0a),(4,0x307207107007,0x1bc14665e8a68394d1922106279fd1d3725f0557a313a00fc0180067de62a34c3457d1dcdb000565e491b0b8a0bf302a),(4,0x17907707507,0x1c1b0527800e75790555de808321a81b4db60b08134811106e60db900d34c00203ec253060ee8d0da209f9a52),(4,0x517317217117,0x1c3581b68d04a81ce14d80178df08358b6103a18002d7bd88a57a337062fe00169fbc45d1a001339bdda),(4,0x127027917717,0x200c93db1373066395b0ab6db10e9bedc298080a17e09244754f30480975b000260e726de2),(4,0x727527327227,0x200b934758092fc301130e35cc1606f66a148f16f43332722100011effa604326),(4,0x237137037927,0x7c3b00050b7de0419e8001c97000155e88900c98d865b6c0e4f60023ad8400cd9454a600088ae9c236c18dabcc251ea74a0c2fa1ba),(4,0x937737537337,0x11c1bf556107a9844174cd001086488006e82200b6123dd30e611800aceb2811b00181f9388002321f78203455b0d82),(4,0x357257157057,0x2010fc2000611ed54830307db80bb0d15e00686f61920aa2e00493b840436d150cfc70f3746c2f39d19a),(4,0x77957757557,0x360836fe4056c2c6a7b44dd0037c20ec39b0bc96f6d12b33a3219f3780c48f5e2988641001bcc3dfa),(4,0x577377277177,0x401e0d7200335f803fbd41911768d80065e7a9b6000be97ca46027c8d08511cc0d514d29e6212ac0064ad184600160379a),(4,0x187087977777,0x6dba3601fbb3f041bee88603c80147ddb06cd80053efe2d8048774636c862163474e),(4,0x787587387287,0x4d6d30000cf07d14000cbffc54db0858fdf2046dbe4d8033f93c0980018f7e24dc3460195407f2),(2,0x987887,0x1604c8d80328b472f506c004e5ffd6612570051780012a7d03980a67a862)]),(3163784,[(4,0x930920910900,0x6d2366c0098168a2800b1e5a1b10424e642f5033026e2350b48308580165b50e586c80435eee4804cd93a298d419624b4c004459a062),(4,0x280180080940,0xd9194362b7d3343460db576df388644d18bd0a99bf36d9346096a980019f74c6),(4,0x980880480380,0xc0f24f70db6000893f936c006f14f33da7f5d169b66f4100f8a0ec01920246dbb6),(4,0x931921911901,0xd807e160005c9d384337ecd4d801b2d5fc604acfb95961a1d0dc2aed18000a1fe0cd81e29f68ed83e8ffbd09e),(4,0x281181081941,0x8d9f9b328023039eba801e2f4249c346d99b0027e27fedb11c86eb6dda3b3f464e),(4,0x981881481381,0x6cb2057618166c004b27d933d94ec70517ced502f281ee4a002ba6f6e8400255ebf86d8b79efa42),(4,0x932922912902,0x12811fd0326f6f19879c9cc9db74629cd50cc7806a1ac1e98338257720293436c032fffda),(4,0x282182082942,0x450226c00a46f64c104132808a0a0d2007360000a17e0a1b6ae6da1b03c1ed40de),(4,0x982882482382,0x2417471b03310ec42a1b008ed0f12636ebde1022200b0507ec40730da0b304ba4e40db05ecdc2046),(4,0x933923913903,0x361012bda8a002dfc002bbd409886df320c00b279014d8159c3df369926084ade76236b80340742a),(4,0x283183083943,0x181bbaf7ca4164344c13f6c29b6fd36d8002e5be838362cc3020119400db63c2f7000cd1ec4a),(4,0x983883483383,0xc05b4be946db544002fc3e461801356949c398eb0014706c02c5b2ecf64f308139c7e432303ca741a),(4,0x934924914904,0x649ab90d8061ffb6ac2181bb654fc301484ea04e21908a1da1207e0a784e94498b9e2),(4,0x284184084944,0x31009af682ed4e6cd40011174128dab111ed2536db53606cd8016b684900813c00060de0f6c1d39800d8b437e),(4,0x984884484384,0x1e67a2e003605c828a98b083904c790001c1d7d9849c68a9835957b16d8b21e0038fc2066631801bd430c9dd9d1ba),(4,0x307207107007,0x1185744dd418db053e92e8e4cd03b5b6080c3b037301440c001a6ba20a0c92097fa1b937ee),(4,0x17907707407,0x6c143d4e90b0600714ef74db726d92603bcc00557a1b9810d960db062d5e88ec44d7d18fe),(4,0x417317217117,0x59b7014b7d20d9402bc00605fa2a4600fbdc9025edb64400c99d806d90060cf0688943378f95a839418e0051e87f2),(4,0x127027917717,0x300117fdd20000a5fcd32391e606c104bab0660c35a999d09366f00e71a82a302831f64fd20810db66),(4,0x727427327227,0x23012ef77c18326e6ec6180413d42cdb6f558423fc574514439c3e6c0169fb276d8c40d71a12),(4,0x237137037927,0x400010e3dd2df3404049b0072ed1546e910db646c8669f608c465053606546e846),(4,0x937737437337,0x20350f9804c0fc7800466f8a6cdc1bc60064d941297c26006d3ce136e991d08379f2),(4,0x347247147047,0x305e66e8e39174600266f648003ae3f1e238bd0d6282880e8b9076cc0342e8d2004da6c12),(4,0x77947747447,0x1b67c758bd8c5b000a97f081030002537b1011bb0de48940136579a12c6d14e000432fd536cbcecbe646c0258f64e),(4,0x477377277177,0x100bffc0016df4218600977f416918000254f43085b08298873c2093615be2d8a4a0c07b821f76b06d82),(4,0x187087977777,0x60a2fc04f2d4f230c848955ac1e300018b7c56c03ce4e8530de26404c583506360082af9a),(4,0x787487387287,0x180ef3001a17441190cc91d0fd3937b022f8be4085cba22395bc0005e6f9936a93c3cdfbdb23a),(2,0x987887,0x26d8400100bd994010d9bb0060059bfca)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g22ok : ∀ e ∈ c10g22, c10valid e = true := c10good c10g22
abbrev c10g23 : List ExplicitEntry := [(2934408,[(4,0x930920910900,0x6c77e9dbd12236ef4cc31f7a02c48365032b00391bd9bb60003a2f36b06dc8600055da02),(4,0x280180080940,0xd97acffba51b1a176849400e57c0000fef9196cb50447187983b4c82ae9a636c033c2d00c42c7432),(4,0x980880480380,0x8da16845a10c1b6aa8601f4f000445ec8d8163be8471bc73686c274ff7a29326d0ba18e419e3a72),(4,0x931921911901,0x128ec36d56d981aaf90c62360f6db6e936d37360c00d6a0690009e3ed99013c700647a7a),(4,0x281181081941,0x40017d3e884d1bed8a377f200afcf67e0a06dbc66427560027d7483a01bfd9b0492023f4b0007a3d415b6dca),(4,0x981881481381,0x6db2680ec0f37ee351d14c0c9346fd902bae74b08bdec004c7f4cdb6da11a9f27c00259fa42),(4,0x932922912902,0xc2481d210b57619ba600284f8bc8c7401e27e8253662005234f44250145e2c205281d03d7402),(4,0x282182082942,0x318041d0f046db3e5b4980288686676fdd199822bec001596869832df60009a2f358a68600c95b1682ad7402),(4,0x982882482382,0x1836fc515a800012abed10db6c164e29e8c9b006e051f4da09e07f4c7307f7281920153a7a802),(4,0x933923913903,0x4e5630341d0c9885fa10844fb00027ff34d2dc00074e7e307fdd1ea30fe60042c3f91a00ed07800400e103a),(4,0x283183083943,0x2150b8020dd86c282b2068fe0025dec4ac92c8db70646491902b7b87402f0377b9a7a),(4,0x983883483383,0x81b2590dba2bb60140f20c9b0016f2791b07b22b21926e6087d55d0cc46ecd19fcd80d37bd0821432),(4,0x934924914904,0x3601eee7618a1b16506d926f912afc0013079992cc7422600f876c0b602b4ba2a),(4,0x284184084944,0xc0109eb05361b24d8024ee82583959f60886db06db6f523602bdff28084daa),(4,0x984884484384,0x45086db073602679e41d90da99cfebb0f4db836db240139394046d8a),(4,0x307207107007,0x100bf8dd06db093aeab90a4d81fa77bb236d984000581f85305b5197454d8025aba7083de002b793f2e),(4,0x17907707407,0x2804e11d31a09f36c00e2ad60466c0014c3f0e812b55d854c327804c8fa7aae0e777ba4b40d71f6d45060011caf36),(4,0x417317217117,0x6016138001b36a04248f980007e3d5187f368b6c00b043f1650d0d3711cdb049b7240c086),(4,0x127027917717,0x6c020f7f62b06c48d75f206f186db6d946002cffd2236ecc0989eb00ac4333cccd80481a02),(4,0x727427327227,0x26db25b58624d4d8ef7463283336005a3f75981a340d1ca21b623822),(4,0x237137037927,0x40960f6d4c811f911a724de202eafe000254d3198026efed846000299fda6d91700ee860e04dc18a),(4,0x937737437337,0x1a0660ae000842d096d800e33bf2cdb0000bb7f0db6d994b0b00203d40cd81a2f6e0e8bcac20d30de2),(4,0x347247147047,0xa1b6f9b6d14db02324db007ebe82c60d800b387e3cca0855ecc1c3e),(4,0x77947747447,0x1021a97b676013b3d8223336c213f369cf237608dca21a2022c35a1802c59a2b36ce16213d1ca),(4,0x477377277177,0x36c2b265b1246c0004b1e0e0cffdb6cc82864d804d79ec0cdb001e633fd26ed9836c00a0e2fa6),(4,0x187087977777,0x3065d3000c07a02c1a8129b6052c3e8ab08c7dbc4db336c1437f7cc54a7e01814f45a),(4,0x787487387287,0x615f3f90a6033c7bd461b626d822304985d0ded80c410e82c8801af7c86a46d76c80f40a),(2,0x987887,0x23128c1a2836e5706dca)]),(3229320,[(4,0x930920910900,0x802483a04d82b1f464983e1f43040db162304320d1924050de3d8a601b1b0006fdb00e),(4,0x280180080940,0x2603bc0ba0244160253600061f9414a60b206c0986dd8465c20726c1db7b00170ff68434710c004be1fa6),(4,0x980880480380,0x745a801f0169e8db6c557aa7a1d8c36dab6db34db7ca36db649805b6c0038ff66),(4,0x931921911901,0xdbf1b73e8c136dea0461cc000d73083d423fc700173268870796360005e1d31201b30c2073600c7ef79022),(4,0x281181081941,0x606dfe00035cf5598779b01503dd9b600101fda6da0caacda012380b5ccec42601c47f6cb6dba),(4,0x981881481381,0x130065abfe16c14c3dba401f6dd4153393f3d1130968750460ab50cf7e9011129a5920dda),(4,0x932922912902,0x1b0051c3f45b000279bfcccf89a83b300cb3ef9f304d03db90a810cc5a04ec493b069002),(4,0x282182082942,0x6db002905f4ca0db6e900271994126db8433fbc00596f5157b46c9cd8043be7ed113799a),(4,0x982882482382,0x4dda2005a780f9644990f56db0003f1f4940185ec3e51901c621a2a10d9ad062fa13600ea5d411e),(4,0x933923913903,0x8444db06506c08c97d10c83ea8f000c57083dc80483f74a860cd8e4b6e7ab6d8a),(4,0x283183083943,0x360623a414b6002b9be5cd83282f6a00d01c818012a68d1360447ee5029971680009f5f278dd8600985a41b03e8dfdf2),(4,0x983883483383,0x4029a3f40160edc7bd7b6ca10c3f67801aef7c936d91b17fd11d14e407d1b6cc5e1360015f57dda),(4,0x934924914904,0x1b01bccc5e0dc810d70350645062ae1c8f42200ab8ed81ac58e6012bf90684027af68aa033b8f900a61ba),(4,0x284184084944,0x36db4086d19b680b9ad3c811b024a19406cb036e52181fd6744446cc524c08ad80049da32),(4,0x984884484384,0x4bbf6003f437c2c2ad740b086000babc16089368214c24f374044810993ee5cc10353600082afea),(4,0x307207107007,0x30a7fdc011b968850601f99ed193132a4ed86dde560aec1db6a6c1ea1ab10798037f73766dba),(4,0x17907707407,0x11b00bb61a22401d998004c9f4322013ebe8042c6c000a53f13a1655149a1a3fd7e00134cf8b141809047fc103dff1edd2),(4,0x417317217117,0x6100b60cdb7446c8446c0b4f635024db6da0a000fa3f40294028de646098cc008e2e60e),(4,0x127027917717,0x36fe40dfa0120a99400986db1b024f55d088430802174462003ee3ec1260410e6830dd2),(4,0x727427327227,0x32cc575078a3749580049ef4c6600e19e815009fcd0d1004072d3c86c028ff684a60016aff5606743daa),(4,0x237137037927,0x4013523d083087063400a6da41d140ed27df439508c92008c5ff9aa0c601f43496),(4,0x937737437337,0xcfb7f46360022af6650db3b6c91021257b708012ecf902a205e2dc80aa008ff436),(4,0x347247147047,0x10da14183fa6da6a12f660de26daa31d9c009ffd0370c479016464029073f4083020a),(4,0x77947747447,0x60050009123ff4c8a5f8009d746750d8b9b6018a7e100a6c9481205585671a5a),(4,0x477377277177,0x1b00095af4310d998786d0936d8a6db0114073590ec19f36000251f2680d647a2de),(4,0x187087977777,0x48016aea0e604897b0288c3399cb4b36037dd4012646dd4800925edb9b26a),(4,0x787487387287,0x188e9e00284d150ea4b000c0f4b7886dbc106f204f3138ba291c2a7d6d2136db318010193436),(2,0x987887,0x302627a12941b6c9b0071af744086c017ffa3a)]),(2999944,[(4,0x930920910900,0x1b0328b0006a3d0afb0db24d92490040678007f7a0a6d918681e62c59fa324d920979b84a),(4,0x280180080940,0x1b14c6ae740131e8e881fe30770099f906c9b0d8f83305a1323044aba35309e93dca544682886d92),(4,0x980880480380,0xc074f3d8a8501710db11c5f46c50f3b4726c00573f25b052a58003bb74698237660daa),(4,0x931921911901,0x2e5fc012fdcd061b0430090bbfb2368c80e073049b4cabf4c20710004789ed150c0252f00034860814cc11cda2),(4,0x281181081941,0x41ab83a24c4ebf002af6809b6d99532c0280dd111c00ff36d8016bdec80f29e96e6c5268dda5021fec192),(4,0x981881481381,0x104c4c015de882943466ca016c00f37fa2604a3cfdb00bb7d8282b9780245fa3bd2f64344af47a832),(4,0x932922912902,0x1e38e6122c6434511b9710d81a61da87a2000266fb4c01fd6b1fe2800454750253004fb721a4da2),(4,0x282182082942,0x1b036c96000299e80ed0e759ef41260255d6946d8cbe7c00127684886da1b05ea5ec1101657b7a60617d04e),(4,0x982882482382,0x171b47410668001e3782080b21580165b48583ccc1ea6da9a93bc83d3536017432743189b8dd8334d92),(4,0x933923913903,0x46621b6d5106f00138f7aa8d803bb01e6920db060d82605447b60a4192),(4,0x283183083943,0x1b7379e00c433d0eb6db144001e2fbd2001eefd24c008eb7f13768c00abde0003a2f051b36),(4,0x983883483383,0x36d88804f19c81b40a9d7c20174a7d41b76200058b3da2a1fa980124fb34cf1840de2),(4,0x934924914904,0xc20dbe986dab36c00019ffc9b633a963cc00f1dab01b8fa0d430edb987210982c74fbb48654e4ba1b2),(4,0x284184084944,0xc28d5c808848d42936c130b67a426001d73c5360517fbdba306c950dba601dfcfba6),(4,0x984884484384,0xdb6846005639f6ca0c0011f3e1b600576f54db610047ee83363984ef502480079b6c7b849eed18a),(4,0x307207107007,0x6c0078bf736009438402cca0449ac86c936c027dbd14c0749bd0dab36c004befc4427c00bfba832),(4,0x17907707407,0xdb6e420fe43d4def20001c13ed8800bb069401715f4718af004a4fa113025f4ec1cc03ebfd83a),(4,0x417317217117,0x8d800524f83021fd09085028500d1c62fd81210c14b19ecc9b34d947916000d44d14cd0336),(4,0x127027917717,0x20849c207820185e005e7d0e1cd85c2b1e82ded91e547a3b20245f8009a3a821e09722758192407e75f081e13630d5436c12),(4,0x727427327227,0xdb662b998032cf364db74012827e8f301a11a1ac804bcc8d034096db76b6dd06a),(4,0x237137037927,0x4c1085800b89a83100b924d85537c280555be9488dbac31ac63e929b50aa6000b3878a),(4,0x937737437337,0xdb86c180d37a5f8880f92721a2a64bcdb24c11a2e903b20141a8288c86a8c1ea),(4,0x347247147047,0x182c0ac0036d1a4180208fb6e935308609ee12300061fee840036f7fa9c04792b940f3c7172fa5a),(4,0x77947747447,0x105999801c134063663040f4d81051ee16c04f49b06900517ed521b7ee6c26ef180011c3a49804a25f66),(4,0x477377277177,0x1027000688f81813376149b600347fc0a1b66843280adac359b6db6a6049f7f41a),(4,0x187087977777,0x30624c709af769b11ca7800badea18460122ea00d46cdfad40121bf4a180007e3d1b262),(4,0x787487387287,0x300531d19100b0308e000179fa3360acafa8336db94c59d3002bef30746c8808168c536ca001bfa9a5982fddd842),(2,0x987887,0x26d9b8c1b6d5a6c001d63f4c0527a22)]),(3294856,[(4,0x930920910900,0x2017177ef0d80196b78a6007e3da1320387c302917bb9062b00881ff69834577b4317387a52),(4,0x280180080940,0x1b0021fbe0a1b60e6ec0b65806a0e684092f001372682d9e6b700156b50708600007ebe5e6c00074fe440960f9c2),(4,0x980880480380,0x140b02488d136c03c305f04f870216e649b444e6da86b1836edc79368808ec599980089bc83a),(4,0x931921911901,0x74bd0c56426dda0a68602090d3511db300364bf9f63707006aac0002fdd09b6c130680c005a7a37236dca),(4,0x281181081941,0xc1b689192be49750966d805f3d0f71133c0178746ec30002fe7e61db3c0079ebf05020a236dda),(4,0x981881481381,0x8d80501b540230779d0088f3c86d51000019f7dde73049ee7064ba4e66c4015bba33746c5ae5df446),(4,0x932922912902,0x10353d9fc0006fbd1270047df4461004e29ea0840029efb65903007d1e80328053b69a3b1012fd8018834436000cb7d1e),(4,0x282182082942,0x9d02bdb6b6bc2ae98c43009c5f0000fd7c1edb0a4dbf6088db74db6730db6c9093468f326),(4,0x982882482382,0x6db36601a36d8a543017c461028f4780713c8026db7ad3048cc36a1ae6c00738f160b53b0009f7a6a),(4,0x933923913903,0x1b6d83797304d811c3000b974648aa6001297f66180a3c0e80d402dcb7000181e8e4d8a),(4,0x283183083943,0xdb2272c21b636002f73e5e6da19342da334c167a69e4d8a),(4,0x983883483383,0xa060000204f44c19ffb66fe1836cc4504e68c2004e3a4280032edf0cd8103df60008c7a1fa),(4,0x934924914904,0xc10f9e0086168f5acaa6889b70602a25a82b300593c863d80977a2a6d80032b3e46dbf6),(4,0x284184084944,0x9b307d3eda26db78a8363e42f84049b6db24007ebf41350c16169d08ec82d589800204c2096),(4,0x984884484384,0x1501b25b000727f0c1fde80023c9e06cb102a5a124309f600428350a41036d922360d430594ab6504a),(4,0x307207107007,0xa01baec0069ee8a361277e928e59cdfb60088b484db04e27bd10a07506da24f7d3d6c14a42c005083a3a),(4,0x17907707407,0x646e4c0689ec2d9b7c4d8a4db606c039c698ac06e466822832),(4,0x417317217117,0x86c43b6700456e874a00a5bfb43680de387d8c7d3668009f32418039e2bc56dbf6),(4,0x127027917717,0x40c8602182499dca026d803b81fc4d8004a3fa981607639163fb00b155fee60b7fd8013cfaff6),(4,0x727427327227,0x6122fc2033202e547c84240297e87360011cbfea4c00c128f61808715c001607a5a2acb00eefa83c5b2815dc002441a2a),(4,0x237137037927,0x1b01a36e40930c0f5b6ef644200fb41ec5880052f94008206db1b6294087a37daa420a84fec02),(4,0x937737437337,0x3035dfc0010d34a32b8eb5f6a9191a7eca0db43600103dfb223a760688684e),(4,0x347247147047,0x1c383bcb9033600d21ee5340c9d7afa1d6e400d1f73474d801a7abd1d4601b3257d264d360001f6ffa),(4,0x77947747447,0x81031d8666549da8000092bea981b123a10c0c11ac0c8842486d826db6000b65eec8001a8f82),(4,0x477377277177,0xe83ba00ef46305d3d8002ccd1999080b0038c9c852d806f8fa414920702210ec28206dda60a5e3d00b7b138622b4d6),(4,0x187087977777,0x1802fa760061626342630040b7d082346175af6d0d2c28f31d106db62382e7d0110081b86c505a),(4,0x787487387287,0x1c51763a821b85f35da3146547901e1207344653edb723016fccfaa481844dca),(2,0x987887,0x30d77f5042dfd000088be563d13e41cda2cb07403e)]),(3065480,[(4,0x300200100000,0x12105a49da35736c80d236e51d4ce802443398e3800a81b4c3600ad70f064080dd819ac7476),(4,0x10900500400,0x1547033a97b14007ce7bb9b4e10586f80272ff826dd8c3a4801566f4308d0dc80a),(4,0x410310210110,0x81f80542abc94c0350d0520343d6fcca0c72280013337cccd03a60257fb6cdb6d82),(4,0x120020910510,0x6c0e656001091a0b2099c65a0b1c4ba00005a3f16800a6fa80398452300110f40a200bc5defd30c086eddfc30189b6f82),(4,0x520420320220,0x360959d86e200194f20e9b6c00b6cf722e8301091a8026d045734748c000833e90ba0f00ccfb43486db071d6bd16e),(4,0x230130030920,0x30600133faac05c7968492574f2417d853a2b988bef9c84346061bb3c87a638dc01ecd684f6c008065f4e),(4,0x930530430330,0x3cc73624899e40011913e5f3618a2474b5017bec0064ae4114db1300e91bdfb920dc0008cdfb3015dbdc2),(4,0x340240140040,0xa1b6460c6cfc000284ff33081911b17a36430dbe44366d901f14190d9e60f73e82606a3ec003277d2),(4,0x50940540440,0x6db6a131f46c9b2dcd4d1008db6c00341f2698b7d3eccdb0016f9f28a002374e),(4,0x450350250150,0x1b001085ea212198665c000ccbc9941bd4c17d3a212076de005c9800087fa15e156bec000de5e446dda),(4,0x180080950550,0x190233b033901e864dc1918005d47a24472fa424e5db6d926dd00df14f24015b01553d9a),(4,0x580480380280,0x40eedec79b6d9a6c1018bc930049ae854c08957d91e12baec201646004476f7502bfda62),(4,0x101001980880,0x1b3033ed0c001a93a190b005300c07736c01bdb3f44dbd5180792ba03c60c002d3bf46daa),(4,0x501401301201,0x23003be743986edd80002a53d1e4600061fe266fe9800a4f50766c00947de26db7595f9f240b36dfa),(4,0x211111011901,0x36000c3ef910c0dbf6f6088cb6f1740db366023b1ef936dba36dea),(4,0x911511411311,0x1867407d7e89364378400947db226234cf0d053408b3300ea0c9028de60013f6c233626fcf6446d904a),(4,0x321221121021,0x18a893004d67507745042a8bc001f91b0ca62a801c0004cfa1900ef4445bfc0032af012cdb83336d8030efa0288208a26500a),(4,0x31921521421,0x3009413d16606f9d800210b424c0aaff66840503453f3cd5600f67a5b9b6c948ed5d38c030fc00155f40a),(4,0x431331231131,0x436152dcc00062ba02db0142f2109b025e192031820d85130006e9e86cc70fbd4181801bcb4262a3fb0936d8a),(4,0x141041931531,0x604d8fe502a1c139b8730689e6d598c790c001f0de28dfd80e279032803f25ec4336a189fa),(4,0x541441341241,0x36dbf110009405f6a9b0e16474036c204ef50d66d80059fff8db563e6686980a637d29a1569ee504a),(4,0x251151051941,0x1307840dd080091d77a3f16ed80636ca0d486e5980384f6808c75e70d36d0de661973a6),(4,0x951551451351,0x42108e334330c0cef68983445e9aa769b70db0dd5ed8669b6317c10790026a3c00664fba6),(4,0x381281181081,0xc584e8ddb064dcd8b31dd6ca070a80059f5ef9301907b536000492f5736c019537b9a121eaf6c62),(4,0x981881581481,0x2000bfc7c8d85ab0e102b3020de86140242e7ecd88136013d9d06b6065bef58b77f43936db2),(4,0x302202102002,0x36548b9f208480156e34450050c3140f5b6dd36f4db874db31c60e00985a12),(4,0x12902502402,0x20c8e89f64a8629360005dbfc61114739486b88c00a6ae6edb600079dee9415bf5ed0cdb06),(4,0x412312212112,0x1814526a046dbe4633f081d4600221f34d812d51ea026300503eb50b45bfcdba7cd20ce),(4,0x122022912512,0x11586436a9606cde5026796004abe107241b7acc042ef001f4be4306006ffe8766c3682f3834003d37b37e),(4,0x522422322222,0xdba4bb460a10f21bab083de6c01336880c61125c0087d6502a60a451c0023f760d6188800e0003e4d1d9853560058fb06b60a5870009cd6c4a),(4,0x232132032922,0x1280de413d4056c021fd1136c00400fdadb00c1d13c9fa86008e57f8ada00e0766000240d15302a30d4302008227218e),(4,0x932532432332,0xdb6c000455eca86e530267e8179087a355b6c001775f930d49f6cd4c8fdb00b7f486),(4,0x342242142042,0x401c4350968011f7f7a9b6c1de92d04c5236a0e9378ec360036379226c6da0928366e),(4,0x52942542442,0x180abef300b613103df26249bcdb5236c9b6c541015c509e809b623fe39b40680e6afd9a),(4,0x452352252152,0x70f8cd68c46d90279ad1aa4c04e7ed24d8b3627a0b980805a2acc185e6889c7cecc0045bc9f2e),(4,0x182082952552,0x6268fa682b2e76f2069c3a107c3cc001170f769b78400d9ae10124cd4001b1dfb2),(4,0x582482382282,0x436dfa823e58e8a986de1b139d3e180cc288d8506d996cb21ca23a6dbe6),(4,0x103003982882,0x10b875c0007c5fc8cc057c00320d82710046dfa0a305491800494f3e66c008e9f8a282522872846),(4,0x503403303203,0xc06d31800483c20269801907f510000e97d144007e77800cc8ff5c2c7e0019c7e94d8a6c042e9f745000047efca),(4,0x213113013903,0x2300350f60b00491f60298258efbc36dba6740db19c3dfed826d80041ff64c00678d6016),(4,0x913513413313,0x160dacfece000681d196078e3dbc4cdeb2189318811a3424581fadb70f11b06d804639607a),(4,0x323223123023,0x20774f00102680b70b9a36000848d25640c09ffdb903486e40acdbf8cd0291726804b4657f26001999e0982433f4b463dcd9a),(4,0x33923523423,0x603001efcc027274d447be01da39b7a9964c019373f72800b05f40bb004fb6f7291b0000c77e2cdb57e),(4,0x433333233133,0x3a139b23603a387bf4d802f9d049844768e82db050a1cfc4000d8bddc636ec182400081ef96),(4,0x143043933533,0x36dcd4cf800328bd536d80111cf15824ef6c911e22117c00de7e4029b021b380027fd2920042549ff6),(4,0x543443343243,0x13000317f80436ce4042fbdb06d82436c000cabb024293e0002777f0db6cde164708051001f5180015df9032),(4,0x253153053943,0x982010c00257e989080a2143424c16978008a5d146d99c3de72c9b10f4a770804f6c80b13c874e3901802a4f3436000295fc2),(4,0x953553453353,0xc18067fec450000de7be59b01117b70200c857214cdcb284f69c2503a7bc5d2d1f368dc886d8a),(4,0x383283183083,0x809c9bfbc10536d9191bc66db00033ff05b23266db136d92),(4,0x983883583483,0x25047058c20910d8527f7d1d2600298fe9b014549a2280d3d940e8d80757ee5e7402b5cc6c1343036e7000cb9a2a),(4,0x304204104004,0x95ab4d36c1302f7f63543000737f2f288e01dd1f7c1a0200009f7eacdb6c400466faa),(4,0x14904504404,0x10efc300124e88b877930ba1b13a9e6c8c3f67d1e9b60027fff16ca08cb9f2830d81fdb7be6),(4,0x414314214114,0x183422f20c5b585a51bf604c05390330bf0f304c241b64376684601fb68acc37acd80447efda),(4,0x124024914514,0x28005b8f3c98e4968d8b36c019b03fc4140217ee4690a6db9b7acc662cc001fae969800d1af0501fe),(4,0x524424324224,0xd806f84ec2446009fbbf826db1ca44db0692bf80925a122e5d1bc180367ee6024db76817c658000f17426),(4,0x234134034924,0x1a002ac18f3089f9b866090a68814b42f540e686a288f2cb27aea0e1f4c936d934286dda),(4,0x934534434334,0x5086906fd11306830e7404d95be2c003923b046db66a86002792f57c6a8300545e101b98375da8202024c660038864326),(4,0x344244144044,0x600fa7de361bc35fcf61d2e66802a8be0001607f213e0da024db782005aef2005436f46180079df8e),(4,0x54944544444,0x61e197a2cc141bcfd8f2cf800a7dfe1db64299fd05268537b5ff418d8644d1bf680378e803197ee82e),(4,0x454354254154,0x3619647cbd41e2c553f60008c750354360142ef6e4c3854278412d366403865d16a861e48e763cc323f028d6ebe381fe),(4,0x184084954554,0x4989b7a91409306dd9826b5c0021634e50080fed838326f6dfb9c13e8dda),(4,0x584484384284,0x10e02dd0f69221b649b6df985b1eea16960c000f59e060ab07b06cdb3537ba30ead7a1b36),(4,0x105005984884,0x1b08f1aed0594000a9a3d54db10407b4fe60715974008e59d053626f87d00603abd824d9c3266a0a6cf38d6000493a62),(4,0x505405305205,0x8d99ba0128c1d415b070ec2085a095b61131025319dc3015802c6f422db7a4dc2),(4,0x215115015905,0x1003c5f90c36064ba750678b11b06387de0031cfb36633396436ed000cfee804dbe360866039086),(4,0x915515415315,0x9b762507a3860dfbd80015dbe930010801fc246c002e7f028db9000ecfe43d9803dbbd104d9a),(4,0x325225125025,0x6f8fa002fff9f2460d98440b02fce86d940111a27a52dd3cd81e517b12900646e82306032d6000eab306ee),(4,0x35925525425,0xc216f0031de84608fd5edca1005c8fb036c000221fb650c099966a0621b7c900aaf00267e8136dba),(4,0x435335235135,0x4408f6cdc4e96f405735e8466c2692fa308811cf6bb822d816e86f626dbd4c062ff410800b749fca),(4,0x145045935535,0x1b039c7f7ccd832c9e82481f017a0d220024d8eef51da2a6cd8c0239b7718386),(4,0x545445345245,0x3886f168db430935c000196f8210002997792608db87b06236c6818024ffbc5a02a8d1b08740c5baf0001336c3a),(4,0x255155055945,0x136c0064dea941ee68981cb3a09d0c0c372fa08632a5da0a27c984fd90dd6db66e),(4,0x955555455355,0x186d886527368990b79c8f5096399bb0d824d4188db6ee4600167fa8bd2d18a),(4,0x385285185085,0x177f3a0001ba7eacd3638b7087040c0024fbf6236c9300a5fc8054072b6c102d9b695a54698b708e8761072),(4,0x985885585485,0x1b6c89b00075e7e96c80f6709b006d802dbf21e98712dfc0b48214f136c006213d16da2),(4,0x307207107007,0x6db75919b4db7830c3d41b466cdb0004e1eed8731fd19202887ba3600040feae),(4,0x907707507407,0x1b602343281043b66c0098f5810c3a4dd3137200e1d21a0886d9a6c30356fa05c4367410166c0a),(4,0x317217117017,0x36dba409f3bd052003b5af25b03ec3fba4a1b136d8b919d004c14643009c2ba822),(4,0x917717517417,0x4c0588c00234e86020870c004746a0a9d2b01c776150d2bb000b243d04000596fc59b6d826daa),(4,0x327227127027,0x5d41a396437661823464c709a378c3b0e7cb6c142071e0017c3a0ca00369fdb16),(4,0x927727527427,0x36db666da2200e1bec588002881fe886d81b0460ef76c430e6579b1b6c402d1e8b6),(4,0x337237137037,0x1b082cb000b03a1d840fe0163987c2850a346c3001adebe0d303b83fb86db6c932316345f00641c000445a12),(4,0x937737537437,0x1b2052aac35034d8b0a7bc000629fdb200c83edb24d82db7ecd8bdfab7401b6c001747aa),(4,0x347247147047,0x604c58d1db6dea2837640a346ee45a38034b7216d8b87d350edbc01f6e88b6c0005a8f16),(4,0x947747547447,0x11eb6601d4c3e8b4806b26002c134653fbf004d5e869aa3f68293002c96f8231b8c02c41a3b60524c003a8e60e),(4,0x357257157057,0xdb1b15a79001b648802111f60a6c829037c9e0027d7dd69e3cc02581a39852dba6a),(4,0x957757557457,0x4d9e021c60006f7ae03390008a2e7e33274af7edb01d7580052868a8c9eb801d5be894281ab9b60093dff890012c0f46),(4,0x377277177077,0x109198355800821ec910010764f0040427dedb24b9346012b3906d59b6e60ad486c20d48dda),(4,0x977777577477,0x6c346bb0002e4e602086c1341b7ce23941f3f8051d3a018879d192980807a7c18222b000b1f446),(4,0x387287187087,0xd9189b6a9a1b49f61009b6df26cc5086c02e7cd1514b1d83682195242d18a),(4,0x887787587487,0x1b6f546d9a205630f45140424cf4360f648fef47b9b66d436000ff7ca6cba377a0a),(1,0x987,0x46ed6dba6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g23ok : ∀ e ∈ c10g23, c10valid e = true := c10good c10g23
abbrev c10g24 : List ExplicitEntry := [(3589768,[(4,0x300200100000,0x11bb9b6e21b60a6db13002ff67f5418f66001026c7248a4492e432661172f6f928301b86161022),(4,0x10900500400,0x30d9d3800393d1828009085b1a8effe015b34706c010214f04c5c15d86a4d190322980099b456d800775f8a),(4,0x410310210110,0x803f0a6d04b50200023d79a6db00d0e3981461b22adef2029b6083d4a7c4c02837c00080a7fb89639fa808eafedba),(4,0x120020910510,0x186c0fe4a8d04db643532f4b4324660038e45fa8c10c7f56dad098806b6f5804c0ac1f464c8c3910336b2750d589d9ef60002b07c9e),(4,0x520420320220,0x2300a5af7939b74fa6db4280009abc9041bed89a834e06877ba3428ae6d8a),(4,0x230130030920,0x100131f405b001b1dfe4804e74ca0867e46014c3a053426228d346c064cd80ad85d60650240e6),(4,0x930530430330,0x180101f0805b02cad840e986d3ec002513d18880686b90f93c04814358145617a83a623220340b6831e),(4,0x340240140040,0x13000b793d0a4f5064cc1e34b6c01086c5118001b17b430166d800227d2d91800a2f504686da7627466),(4,0x50940540440,0x36005b89bfd30a03ea6fa2126cd2af6051ec00234c202443682c4e6a046dbc6804c9f431b0001847a2),(4,0x450350250150,0x8db66655add01304730fcc02d28502446c4f951e801a7fa0002615fce42620e8004c0c7edd362e),(4,0x180080950550,0xd800385fe0b69fa0a4cdcec8c10e47d8024dbc3234a78002c47f310db819041d2cd800a4ff76),(4,0x580480380280,0x86c0bc3a828c4ed1b14251e684a199838c9cf1a00b12c009a4d0536b0530c9470015066c02),(4,0x101001980880,0x100b1f000a1350d30c0112a47d3c1c4f21b3474b90008b47f534cba720c637cce8288da18877600a92ca026),(4,0x501401301201,0xdb05d56469049b6c99b0084cdbdcdb000641fb4c0221b80006b9a42000fdbf5886dbb236db96),(4,0x211111011901,0x9b136d7fa6034f4d9fd1d390e140aa77ad0de60b915edb162b466f8eb1c03f4ed02243004ebec12),(4,0x911511411311,0x10c3f67813e833e4cdb1487e3800576fe2800477d844db049e574789801ee0fd4d990f7800c96608086c00b2078a),(4,0x321221121021,0x48000f07f064b0b8020e790e5886d898283749804ffd045007d9e8d930b1cf6f4d80565a7a),(4,0x31921521421,0x185dba0005f5798c1c58732e949b68901f43d012397e6c000c1bf4804783d008400204ba0120121ec0043e39d2),(4,0x431331231131,0xdb7aa19bcabc0012a74438808d3c013fb4628005ccca064c0c957000285ca007300042df2e1001906a0ae85435c81a),(4,0x141041931531,0x23219b6ed23000b4bf66d1b668c3646decfa3936c03d3606e4ae9846018fbec22),(4,0x541441341241,0x61b2fb0e4306e6dc3360761ee1a1cdbbca0345a8d1bc36000a7fec88c9a11b26),(4,0x251151051941,0x2d2fe80521be49bc7db21a6c8255190dd3305815134648f13464e),(4,0x951551451351,0x603c0f4b37f680ccbd5ef18a0000b03edb6e18809ead1a2db0012db5e2e46db85f390dca),(4,0x381281181081,0x36dc897b21b6491941508ebd18a2180217e8490037ffb47977321b6109a2),(4,0x981881581481,0x430162cefc4506d8766af62141a36f6243acc6434530189ba51887a1d87baa0257a7b18606fb8604a),(4,0x302202102002,0x436c8c0883ed112401fc99d812db67c0cc8c2074da073cb57a1580102df9a803e3761cdb075177466),(4,0x12902502402,0xc1069cdcc0983ea16cc21ff7a63c996a0e90870960ccdb60028a4fb4c0107f9ba),(4,0x412312212112,0x800aa15fe33149001e20fc93709b012c60021fc20436da26db3e8133a28c0552f486),(4,0x122022912512,0x36000a95f7760172643169316c08f3f8009d7e86445004f3bc744182cbef50c4c36000631fb19192),(4,0x522422322222,0x23878055d09e6e581b164026db452708864e47f5065b0cd117f414cd9e071d36096015cb486),(4,0x232132032922,0x7ebf8024be92d0068ab0009fcd41936d8025de0003fda311b1b0b5b283d36df9b04169b6db0bbdeae1001e7d2b60011ff43a),(4,0x932532432332,0x4304ee8e580a6cf8e9f9062a24186a28fc3035370cf47e170011efa2241b6494356caf01e0001597c2),(4,0x342242142042,0x7ad8476a106c063563ee900c697d0a603397b47d39b058889fa53360772b6901a81ad321e341b447000b2b446),(4,0x52942542442,0xd8000bddf42000b93d00c6c2346d8b400d49d29144364351393c00613bf24c0b12e7c448dc02417a52),(4,0x452352252152,0xdb66506d80bce79054dc01def396032db7298730d941aa309a1b8002abd053601ff3a402b618bb7446),(4,0x182082952552,0x23e64005e2da236c130e6d4390876b2bbf6c2298ff27c001a7da0960e1330e9b6db2),(4,0x582482382282,0xe098090321e98278790649b00092e7d0dbd630c4bbcc0d8340acfd0c8800843e8a4cb27452),(4,0x103003982882,0x86600ad06a9b6df886980d24008003a6841058668ea0cb013561a12),(4,0x503403303203,0x36f4c1b06cf6ce6220be8418600042ded9405bfc841503900007ede888d083bead866),(4,0x213113013903,0x1b014bec373e812e064b5036d849ce906da26d82a6ca7439b61139137a0c9910db76),(4,0x913513413313,0x4b0234ff73609814b7edb166a0536f830609b6d99803fa7402),(4,0x323223123023,0x181ab868a940db6e9f409d4f42ad807098f6c8e71808134786d1cd2e62fa80b69c5014c31602a),(4,0x33923523423,0x61c67c005a8d14c3001577b60918001e77e9d00ff933444c05125ed8f612fdced30095cc000bf74a5b73ec3446),(4,0x433333233133,0x60c21b5da8319184f000983cd10c01cc81e62357468cd80011a5ec0fc736720308d18b35a1165e83a),(4,0x143043933533,0x4d590d44b468db68f9b000fefc530c16eabdb148a1e8e4652d73000350d40136018c23a84a9b62e),(4,0x543443343243,0x4db7740dbb4c29fac0067a7c8048d9fbbdda3a61087ee4d8005c39fe843652c9a5a8398005cbedf2),(4,0x253153053943,0x21b6261b002ccffee236ed107bbd800266fc28c00ae3c741981b32e000eaed1931c7d6103468db6dca),(4,0x953553453353,0x1b5110b9834db017793281914574008213df8c25643c441014003137cdf35869a043e4e980051bf443e),(4,0x383283183083,0x261c9fcbec305054db6000d34ff3b3614e86f9366763e000fd682b60de56f6ac8db091793ec3900099c7eae),(4,0x983883583483,0x141b66f05eeca0e30bb4fb1644d30126ba093119a7e835236c001868f84dbb31039e001f6fd2),(4,0x304204104004,0x3179db800fd3b441a873249b75baee0001307b87902195a79b6015aa5e096d0f003263a2910b7336),(4,0x14904504404,0x36db6236001d71e29b6ccd0391940a985bb37a1889a3cdbb62011e7e00473cf7221800e39fa6),(4,0x414314214114,0xd81874ac00182ad2db600100c78bd85b7c864b022b3dbb90005e97c16db345011be4d816e9f1e2e),(4,0x124024914514,0xd80e2700102760cf6dbb644d08db6d948300372a7b1b20080a07202a4005bfcc9b6d8a),(4,0x524424324224,0x136036cd28823cd926dbf36e11414088f9cd20812b39b16),(4,0x234134034924,0x1b449184e7690d07a1b91a000af43c49b66cd9fcb6c209480fcc54c5fe67a87b6149fb36),(4,0x934534434334,0x1c67e56d424dbb443201b6dca6c0b7c1efc88243f7c81aa1b7a6c5062),(4,0x344244144044,0x26d80012dfee9747204936d9180739fd06a6014927ee602fed9602a6c00aa3501040c048cfa192),(4,0x54944544444,0x8a1b32801e44d4258566e014e3b1682f67c004b65f29a72eb0ab21aa6d8000713fa61a1a8b8004d5a852),(4,0x454354254154,0xab8f420206db06449ed802f41e66dcc1cc236d153166c6a0021a12ea835056280006b9f66db26),(4,0x184084954554,0x267d1aa2402483a2b8016b74722dbe00c3f61b34d8032a95f28c1ba60b4fdf8860ded5684e),(4,0x584484384284,0x10ecab9082003491a7ac1e2f801459d16663d91c580cf399330c93602dc06f87ce40b6),(4,0x105005984884,0x18304106012738001d6f4a4db001386000124ff26000203f34c015e7dc136dd368a92342216d2c0275ee742a),(4,0x505405305205,0x6c5f9cd18d80a440df09b00a4e1a1250007427b84959783e6fffd10306de33023ebc000124fe83000095fe6e),(4,0x215115015905,0x2803235a6060ef3f460c7b96b6c0544c2d0936c49000342f6a8b6d601999d852a02e60e505a),(4,0x915515415315,0x36dc08002750fa4d376e803829dd8d4d80e13c002b6b464844db73218b96b720011df74130345f992),(4,0x325225125025,0xc438180680e506260e97c044d63e1a118a115682b07225cf5db6dbc3281a),(4,0x35925525425,0x302f9f00092abc5423014c3464db048d8a165b904078ba3343397401180047d79a),(4,0x435335235135,0x9b63ede2f9020a0000619ff336000d01edd840005247cd30c13f25a01a98239d283bb8c0048d7501206babb056),(4,0x145045935535,0x4c0638f4800d833bb1ec11159a1360203d1b16900727d3da32800f12f708adbf3e22852),(4,0x545445345245,0xdb1332e2c00a57a3844c0cdfae94605cb74819286d9436c936d8987780b51a52),(4,0x255155055945,0xd8440227402a01cb27404d8005cbfe8d0db7699288600767c4d4099188e30e503549fb9aa),(4,0x955555455355,0x83cd30a1e38c09007800805a01b06a7c00b47a4bc34ffa857b0c448de000bb7454a0c0a2d7eda32c0de2),(4,0x385285185085,0x2c0d86f54280289b0d4154c4f736d21a6ea86c860c0073dfed36d892000137af06),(4,0x985885585485,0x36009743e061589f6c536db050db7490813352ca0726db6c928300cd5c001733a09ca1a2),(4,0x307207107007,0x60014fc27f102ef5d05200285e43d6c00299f9b4115bdbe0a93806118603aa1b6f936d9a),(4,0x907707507407,0x60101fb236d5cdd817b647e4016dbd66c03e29cc188a0070537b866c0566790c31527c011c3c812),(4,0x317217117017,0x6db03edfa7bb360008efea98c057b4f605a0283470009c0d391800af25fdc8c6ca9802301e41599184121c80a),(4,0x917717517417,0x4104fc0119b941cd0007d1f789364db00ebad11286d9adb63686a7e8af36d826dfa),(4,0x327227127027,0x36dc8206dda62715c00cadec3241b2ddb5f48736d81b0572a308099b7845f17283562f82b00121aec0a),(4,0x927727527427,0x1b603187b7a986cd36cd66a53a3be8c46c005e5d0d3052bb7044bb1c868d21b8765a491d1a356),(4,0x337237137037,0x346b00d0b9bb968ec3d5203018db21ca006869e888013a2bbd21fc5b3cd92506dc8c396),(4,0x937737537437,0x5bfcc003e39fe0d4f804e3c0008134d4a1802cbdfe4b1a00a6d83d22f60530593d0a981c1af46ccc02c7bdb2),(4,0x347247147047,0x20101a6c0bbd6ad208661b5280024a7fd11b7461abbc01793e7c9b6dc140506a),(4,0x947747547447,0x785031f283146dda6c000a93ec950600940e7a39b4386c37631cc2884c0983d9280eadfa12),(4,0x357257157057,0x6400200a8fd182da5e769d1743f30a48600207e896231b00ce863032f1e6ee6d84e882bb04db6ae),(4,0x957757557457,0x46002d47b28236c7609100034ffb936cfead41a2243c3f5a41b6000503e69b6d8a86d80c6de688e),(4,0x377277177077,0x20545ad8136d802ad7433183041cedb6e52201a3fa6c3b155e102319486a0e93c95e4182),(4,0x977777577477,0x21b13001af3ea960d023c3af441003ecfa099a429ed81593e411280323e6050024ae003a7e846),(4,0x387287187087,0x99934ebb50e3601076d2d500c90b50636db68f98ba4f8006a1f8aa6ba0bc314f00617a80320c041f7da2),(4,0x887787587487,0x614cfc0094fe0a600671f0530097b9086e145d8f60a900b16b6185c9a300c2cabe19b601073f60f2001607b16),(1,0x987,0x8d81aa67b1a6da2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g24ok : ∀ e ∈ c10g24, c10valid e = true := c10good c10g24
set_option maxRecDepth 50000 in
def c10rows : List ExplicitEntry := ((((c10g0 ++ (c10g1 ++ c10g2)) ++ (c10g3 ++ (c10g4 ++ c10g5))) ++ ((c10g6 ++ (c10g7 ++ c10g8)) ++ (c10g9 ++ (c10g10 ++ c10g11)))) ++ (((c10g12 ++ (c10g13 ++ c10g14)) ++ (c10g15 ++ (c10g16 ++ c10g17))) ++ ((c10g18 ++ (c10g19 ++ c10g20)) ++ ((c10g21 ++ c10g22) ++ (c10g23 ++ c10g24)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 19)
    (selected : c10mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0)
    (hrange : 2520210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6003210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=9) (cut:=7) (depth:=3)
    (prefMode:=c10pref) (by decide) c10rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend c10g0ok (goodAppend c10g1ok c10g2ok)) (goodAppend c10g3ok (goodAppend c10g4ok c10g5ok))) (goodAppend (goodAppend c10g6ok (goodAppend c10g7ok c10g8ok)) (goodAppend c10g9ok (goodAppend c10g10ok c10g11ok)))) (goodAppend (goodAppend (goodAppend c10g12ok (goodAppend c10g13ok c10g14ok)) (goodAppend c10g15ok (goodAppend c10g16ok c10g17ok))) (goodAppend (goodAppend c10g18ok (goodAppend c10g19ok c10g20ok)) (goodAppend (goodAppend c10g21ok c10g22ok) (goodAppend c10g23ok c10g24ok))))) hp hl selected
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
      have hb₁ : 2520210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 6003210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2520210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 6003210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2520210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 6003210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2520210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 6003210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2520210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 6003210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2520210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 6003210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2520210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6003210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2520210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6003210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2520210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6003210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2520210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6003210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using hcount) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H4_R1_H1_R1.H2 := CryptPrime.PacketNew.excluded
