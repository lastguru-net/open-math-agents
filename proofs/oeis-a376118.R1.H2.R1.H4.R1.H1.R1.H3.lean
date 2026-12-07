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
def c1pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (6003210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6501110))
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
    (hrange : 6003210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 6501110) : p ∈ ([] : List Nat) := by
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
def c2pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (6003210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6501110))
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
    (hrange : 6003210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 6501110) : p ∈ ([] : List Nat) := by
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
def c3pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (6003210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6501110))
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
    (hrange : 6003210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 6501110) : p ∈ ([] : List Nat) := by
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
def c4pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (6003210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6501110))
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
    (hrange : 6003210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 6501110) : p ∈ ([] : List Nat) := by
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
def c5pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (6003210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6501110))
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
    (hrange : 6003210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 6501110) : p ∈ ([] : List Nat) := by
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
def c6pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (6003210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6501110))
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
    (hrange : 6003210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 6501110) : p ∈ ([] : List Nat) := by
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
def c7pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (6003210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6501110))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(3686400,[]),(3817472,[]),(3769856,[]),(3683840,[]),(3786240,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(3735680,[]),(3678336,[]),(3743872,[]),(3686528,[]),(3752064,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(3817600,[]),(3736704,[]),(3679360,[]),(3744896,[]),(3687552,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(3753088,[]),(3818624,[]),(3769984,[]),(3778176,[]),(3683968,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(3749504,[]),(3786368,[]),(3702792,[]),(3833864,[]),(3674120,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(3719176,[]),(3707400,[]),(3686920,[]),(3817992,[]),(3708424,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(3773960,[]),(3716616,[]),(3782152,[]),(3687944,[]),(3819016,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(3706952,[]),(3686472,[]),(3817544,[]),(3703368,[]),(3674696,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(3719752,[]),(3704392,[]),(3769928,[]),(3675720,[]),(3683912,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List ExplicitEntry := [(3720776,[]),(3786312,[]),(3702920,[]),(3833992,[]),(3674248,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
abbrev c7g10 : List ExplicitEntry := [(3739784,[]),(3711112,[]),(3719304,[]),(3736200,[]),(3707528,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g10ok : ∀ e ∈ c7g10, c7valid e = true := c7good c7g10
abbrev c7g11 : List ExplicitEntry := [(3678856,[]),(3744392,[]),(3687048,[]),(3752584,[]),(3818120,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g11ok : ∀ e ∈ c7g11, c7valid e = true := c7good c7g11
abbrev c7g12 : List ExplicitEntry := [(3703944,[]),(3675272,[]),(3740808,[]),(3712136,[]),(3720328,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g12ok : ∀ e ∈ c7g12, c7valid e = true := c7good c7g12
abbrev c7g13 : List ExplicitEntry := [(3671688,[]),(3737224,[]),(3708552,[]),(3774088,[]),(3679880,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g13ok : ∀ e ∈ c7g13, c7valid e = true := c7good c7g13
abbrev c7g14 : List ExplicitEntry := [(3745416,[]),(3716744,[]),(3782280,[]),(3688072,[(1,0x0,0x428b077cc2036)]),(3753608,[(1,0x0,0x1b6dd232)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g14ok : ∀ e ∈ c7g14, c7valid e = true := c7good c7g14
abbrev c7g15 : List ExplicitEntry := [(3819144,[(1,0x0,0x6c16da2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g15ok : ∀ e ∈ c7g15, c7valid e = true := c7good c7g15
set_option maxRecDepth 50000 in
def c7rows : List ExplicitEntry := ((((c7g0 ++ c7g1) ++ (c7g2 ++ c7g3)) ++ ((c7g4 ++ c7g5) ++ (c7g6 ++ c7g7))) ++ (((c7g8 ++ c7g9) ++ (c7g10 ++ c7g11)) ++ ((c7g12 ++ c7g13) ++ (c7g14 ++ c7g15))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 13)
    (selected : c7mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0)
    (hrange : 6003210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6501110) : p ∈ ([] : List Nat) := by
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

def c8mode (k : ℕ) : Bool := decide (6 ≤ k)
def c8pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (6003210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6501110))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(3686400,[]),(3817472,[]),(3769856,[]),(3683840,[]),(3786240,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(3735680,[]),(3678336,[]),(3743872,[]),(3686528,[]),(3752064,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(3817600,[]),(3736704,[]),(3679360,[]),(3744896,[]),(3687552,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(3753088,[]),(3818624,[]),(3769984,[]),(3778176,[]),(3683968,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(3749504,[]),(3786368,[(1,0x7,0x4a4f80224d41aa)]),(3702792,[]),(3833864,[]),(3674120,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(3719176,[]),(3707400,[]),(3686920,[]),(3817992,[]),(3708424,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(3773960,[]),(3716616,[]),(3782152,[]),(3687944,[(1,0x7,0x17e7e6ea4af32)]),(3819016,[(1,0x7,0x306fa8c3697712)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(3706952,[]),(3686472,[]),(3817544,[]),(3703368,[]),(3674696,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(3719752,[]),(3704392,[]),(3769928,[]),(3675720,[]),(3683912,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List ExplicitEntry := [(3720776,[(1,0x7,0x18602c63e8c6)]),(3786312,[(1,0x7,0x35cd4181b67442)]),(3702920,[]),(3833992,[(1,0x7,0x1d003b3a36ec4a)]),(3674248,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
abbrev c8g10 : List ExplicitEntry := [(3739784,[]),(3711112,[]),(3719304,[(1,0x7,0x6c1a7fd049064e)]),(3736200,[]),(3707528,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g10ok : ∀ e ∈ c8g10, c8valid e = true := c8good c8g10
abbrev c8g11 : List ExplicitEntry := [(3678856,[]),(3744392,[]),(3687048,[(1,0x7,0x361d61da0982036)]),(3752584,[(1,0x7,0xdd982671fca)]),(3818120,[(1,0x7,0x13e6db06)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g11ok : ∀ e ∈ c8g11, c8valid e = true := c8good c8g11
abbrev c8g12 : List ExplicitEntry := [(3703944,[]),(3675272,[]),(3740808,[]),(3712136,[]),(3720328,[(1,0x7,0xc38c031ed4216c0268fd2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g12ok : ∀ e ∈ c8g12, c8valid e = true := c8good c8g12
abbrev c8g13 : List ExplicitEntry := [(3671688,[(1,0x7,0x7f7d0c4b02293f7d806)]),(3737224,[(1,0x7,0x11813d5b0699a)]),(3708552,[(1,0x7,0xc65a328109da)]),(3774088,[(1,0x7,0x183eeb9071baba19a)]),(3679880,[(1,0x7,0x50fca1e2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g13ok : ∀ e ∈ c8g13, c8valid e = true := c8good c8g13
abbrev c8g14 : List ExplicitEntry := [(3745416,[(1,0x7,0x50dd88dfa)]),(3716744,[(1,0x7,0x1b629813afd84a)]),(3782280,[(1,0x7,0x448497062)]),(3688072,[(4,0x3210,0x36ec2a06a009b33a0753689d91e60896ae502260b29a42),(3,0x764,0xdb14815d2d212300985fc04029a8509c7a22)]),(3753608,[(4,0x3210,0x30dfa4015174b4493a02bcfca0244689da62c35d1a6db76),(3,0x764,0x860cdb20a4d40191d304006d9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g14ok : ∀ e ∈ c8g14, c8valid e = true := c8good c8g14
abbrev c8g15 : List ExplicitEntry := [(3819144,[(4,0x3210,0x9b6423644605003ced1593ceca015826a760298128fb0360d13a22),(3,0x764,0x13518f4db1bfa1a29b6c9086e9100cf4ec22)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g15ok : ∀ e ∈ c8g15, c8valid e = true := c8good c8g15
set_option maxRecDepth 50000 in
def c8rows : List ExplicitEntry := ((((c8g0 ++ c8g1) ++ (c8g2 ++ c8g3)) ++ ((c8g4 ++ c8g5) ++ (c8g6 ++ c8g7))) ++ (((c8g8 ++ c8g9) ++ (c8g10 ++ c8g11)) ++ ((c8g12 ++ c8g13) ++ (c8g14 ++ c8g15))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 15)
    (selected : c8mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0)
    (hrange : 6003210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6501110) : p ∈ ([] : List Nat) := by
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

def c9mode (k : ℕ) : Bool := decide (6 ≤ k)
def c9pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (6003210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6501110))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(3686400,[]),(3817472,[]),(3769856,[]),(3683840,[]),(3786240,[(1,0x87,0xc0236ec2080729efb06)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(3735680,[]),(3678336,[]),(3743872,[]),(3686528,[(1,0x87,0x35cd1b11000f86fc6)]),(3752064,[(1,0x87,0x1d89c04d466f83600bf7d9e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(3817600,[(1,0x87,0x420003e1f4304e2fdfa)]),(3736704,[]),(3679360,[]),(3744896,[]),(3687552,[(1,0x87,0x80fb1fd93cc2f811e2ffdc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(3753088,[(1,0x87,0x50691b6fd7a1d46dc2)]),(3818624,[(1,0x87,0x31cd1b90060925edea)]),(3769984,[(1,0x87,0xdb002717dba6db76)]),(3778176,[(1,0x87,0x8003d97ea6d82)]),(3683968,[(1,0x87,0x40c6dcf0d07400f0a0f8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(3749504,[(1,0x87,0x61b550db2)]),(3786368,[(4,0x84838280,0x4d81c4eae863037f7b666e594bbf711b6d9a4180095fedf9b003c37eadb60689c79860001befba),(4,0x37270786,0xc3e6ed36f9c8db13366dbd204c00b1fc8c19f5c003b0f4a),(4,0x87776747,0x30be4d1812c68c9361542fcf16830536f8c06ae1d48e00026b3e2631ae60015cf992)]),(3702792,[]),(3833864,[(1,0x87,0xc093ef6063322ec02)]),(3674120,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(3719176,[(1,0x87,0x4010e0f6a6db2)]),(3707400,[]),(3686920,[(1,0x87,0x665d0c9b6c007b1ffa)]),(3817992,[(1,0x87,0xdb6238f7c0159ba3a)]),(3708424,[(1,0x87,0xc83840ec8338101f3036)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(3773960,[(1,0x87,0x43607fe36802830008f3f36)]),(3716616,[(1,0x87,0x61b1cf08436dca)]),(3782152,[(1,0x87,0x531e370c91b00144702)]),(3687944,[(4,0x84838180,0x40e13b064630fa6000fc3993002b774b11b7e9b620c83c01a62bf1985a2f800b09e340315e36),(4,0x37170786,0x8076ddeb6082bc1f896014de3000bcfa09cc0d849e80f7a38333600f81783081f183cdb06),(4,0x87776747,0x681c310bba1b04c0118e100901c268dd937ece52e60cccaf196d4c8005813d1e)]),(3819016,[(4,0x84838180,0x20168000af1ead818edd8761800102781b6ec481a3606d804227f14ba8f90f3226bd1b56),(4,0x37170786,0xc062fe2694d8179e8f94c0054abe9b6002c7f84db66f236d936026b93f8700c0d7001565a3a),(4,0x87776747,0x4daf1ed1ce5a0249c1d87320182ae8d790d800196ff26db644d12836d92001657aa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(3706952,[]),(3686472,[(1,0x87,0x437c6d9a)]),(3817544,[(1,0x87,0x19408a0dea)]),(3703368,[]),(3674696,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(3719752,[(1,0x87,0x540235a71b035e)]),(3704392,[(1,0x87,0x1b600605f736dea)]),(3769928,[(1,0x87,0x4d061ba)]),(3675720,[(1,0x87,0x1057b5a12e014ff9ea)]),(3683912,[(1,0x87,0x188ec36c61402)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List ExplicitEntry := [(3720776,[(4,0x84838180,0x2c35db02f0e82a30d56db26c0db3508ade823c9f24036),(4,0x37170786,0x18107ba2900d3fa80b36dd91b94c0f9ba0541a6d82c2aaf3a6),(4,0x87776747,0x286a039205064c0e64d40d62383b069023e7e944625980a07b0b0ab5a0a)]),(3786312,[(4,0x84838180,0xc1ce93c801ec86a232065039241532672e1002306dfa6d9ac36df41a),(4,0x37170786,0x13d5809a9d84321a26db68d0a0c0859a335140973e740920bc100d880783d408c9002),(4,0x87776747,0x1b42a2f61d02034603d804db64300278b6825129b62440dd1b66)]),(3702920,[(1,0x87,0x36db459886)]),(3833992,[(4,0x85828180,0x4069ef3311b848db966db77113fd0003daf248286c900115bc4c3796c22),(4,0x27170786,0x1b025661039a18b74629019cdec3971b9b0631c40d43455302c2ad10a4046),(4,0x87776757,0x30c807caa740ad8af4fd2d36c2b4095a0bb951b875057a60598fe92da802e92ba02d82983b434daa)]),(3674248,[(1,0x87,0x1181440401bec32)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
abbrev c9g10 : List ExplicitEntry := [(3739784,[(1,0x87,0x581c8664d82)]),(3711112,[(1,0x87,0x4000837c898a)]),(3719304,[(4,0x84828180,0x613afed9891da37621bd0499b28019b78236e880097ef21df39ca),(4,0x27170786,0x1b31a460dcef50266dcba8629980251e0458e105a2aa6866c0daba1a),(4,0x87776747,0x36ecd881d4e8091b8207fa014d813eefa11437e900f0f343236063f7ba05e)]),(3736200,[(1,0x87,0x210e0dcfec1081aa7edea)]),(3707528,[(1,0x87,0x6cc362ce9a2002)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g10ok : ∀ e ∈ c9g10, c9valid e = true := c9good c9g10
abbrev c9g11 : List ExplicitEntry := [(3678856,[(1,0x87,0x46062df5e6026)]),(3744392,[(1,0x87,0x9b6000b5bf9b280a)]),(3687048,[(4,0x84828180,0x8bba1b66f6ccb7bfd824db6a6c001f8fb4d8071af706d1a9a435d09204e866d9a),(4,0x27170786,0x18075ce418d807195e09b766cc2a980099be86c2435d2130cc1e826daa),(4,0x87776747,0xb2de8c022d346e90033afb34c3cc73e9688cdb6d936dbad346)]),(3752584,[(4,0x84828180,0x1828df00106fa8a06fd086e5365c0b42000353ff1b6c0024d7d26d06bdfc861cc9982de886),(4,0x27170786,0x154702dc1af336dc26dc18225bd9bcc1f0f4374dbf43528664004d4fc6),(4,0x87776747,0x26dc9b00a3efd9202ff5ae0308daa2364db00dbdeed8ef9ba300c4dca)]),(3818120,[(4,0x84828180,0xc113ccf82804a0c0f25ecc83bff8020734c41005623a80a9b05b02a3bbf245016),(4,0x27170786,0x26c54307b07b2660bd0761499056e53d111247405860192390e5436ed70f01a5a862),(4,0x87776747,0x101544e84301ed7b4440427bd805a08f367d050e59cd91b0665bb18d36d92605decfb2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g11ok : ∀ e ∈ c9g11, c9valid e = true := c9good c9g11
abbrev c9g12 : List ExplicitEntry := [(3703944,[(1,0x87,0x48460dca)]),(3675272,[(1,0x87,0x36db2582ccf6d8a)]),(3740808,[(1,0x87,0x18c1ba8c0acfedb46)]),(3712136,[(1,0x87,0x4a00f0787481ed40463680e)]),(3720328,[(4,0x84828180,0x36d99b6e144126d9b2374a3620f75d313500db093ed1aa),(4,0x27170786,0x5061e53b692237ae6c00b6dfa050ba4310dc0b01b36c436a8a1ae),(4,0x87776747,0x2376a0044ff44581a0a4cd35e6d628bb46680d9b90949b416c7f402)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g12ok : ∀ e ∈ c9g12, c9valid e = true := c9good c9g12
abbrev c9g13 : List ExplicitEntry := [(3671688,[(4,0x83828180,0x6d825e43d1e46ed93c6c1190ba2b440d3230d1cdb24906c060014bfd04a),(4,0x27170786,0x7b3b7fba36416a32192a017e1a3a984846bd8258b49c00eaf080cc0c8ac00254d11c821fad8a),(4,0x87776737,0x583330de2e8051892809dae00419e429301d6324056dea4dc9b6dea)]),(3737224,[(4,0x83828180,0x36db881d07b40750a14c8e1281873666d802d5fd1b0baec00a2fa1146c0083df16),(4,0x27170786,0x706660dcde10e4b65052d90506000500fd5e64819a51b10fd13f7436a6da2),(4,0x87776737,0x360229a7d16d800213fc4db20fc643060ea346dc8089fd9227fe8436db2)]),(3708552,[(4,0x83828180,0x9e18123ba010e57edb54dbf70b8da5880125a7aa415ee82241b16),(4,0x27170786,0x36e4d4cf42b201db21f86d1b38611da7b330e1364ba6b5074db6236012f6c7a),(4,0x87776737,0x603fdd0e340012bf081930ee2c00da74374301dce5003cd21e6629236c5832)]),(3774088,[(4,0x83828180,0x11b011b86623a010d23f0e60031af60d21d4c031672810dafe84fa6a6d800f95f8d807d4740a),(4,0x27170786,0x341b7af436daa17379800cebe46c2ca13d0cdb04c3ae50434210d4dea0e9b6001e378a6dca),(4,0x87776737,0xc01beff8b60242cd1d6c00783f02b2d1801db3e0990b7600c0ee40cd8a0d710ca5856a0e4006dafa2)]),(3679880,[(4,0x83828180,0x39e4e816c18246d91b680b905e98986579e5e866caccde86cb3639013212),(4,0x27170786,0x61401003e03c191b6db713373628da3cc585646e8008821a72bc06cda12),(4,0x87776737,0x19273f306816a18cd90ca81a0265095b668c340207027b33a22)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g13ok : ∀ e ∈ c9g13, c9valid e = true := c9good c9g13
abbrev c9g14 : List ExplicitEntry := [(3745416,[(4,0x83828180,0xb02363b10a5ab8068d74739b2074fd0c8bf74310ff45a6da0a6db86),(4,0x27170786,0x10d8009d7dd2d88945a12d82f7f4d4c06a2ff04d0d2ac068cb6dc2cd51b70236004bf782),(4,0x87776737,0x1303004497c8c15e7455022af6f10f2174129b7a6dd26db03202)]),(3716744,[(4,0x83828180,0x60543ed0810360c08100ffb5ec30911ec19281caf4436f11e37600ccbe42c8d43a),(4,0x27170786,0x18dac3a39344097426831b3c8764600b4ff135086d828091700212e5015588d0002fa7ca),(4,0x87776737,0x70015037834de30c01904f786c098fdaa617f3f2086dda9be58076cf47a)]),(3782280,[(4,0x83828180,0x220b4f9968030d826d3cedb625436fd36c860c0053af94cc11d67b4158e4879046),(4,0x27170786,0xa01026c28c181069c84280b67df8a8024a7d8b30469a3436d826d8a0317eec12),(4,0x87776737,0xa06df1205661b7c4dd28a64317f3c3a2a605bb7b536db2)]),(3688072,[(4,0x30201000,0x6d21a48d60c33d00fd07b3666c31c85d169988140002567b2233303fda1a),(4,0x1806040,0x236e4c53008c75025b64e42512ec4ad00054cf68d3021c1d810b27d18a),(4,0x41312111,0x103c42f4116c098fec58dbfe003b0fcc5000187fa21003256a086c111058058ae863480a),(4,0x12028161,0x12081861aadfa0a6106834746daa5ba83a23736daa6f2021be2658022349a0f0c006),(4,0x62423222,0x286c4db60ca0c3f816821e768a9c1b6d9a86da261896713a841b02af60034ee836),(4,0x23130382,0x31058c0115fd1860947deb0da3b40c61118f668815f5e7a9020a44a612767416),(4,0x83634333,0x1821180b97b5024d80629e8a5dcbec1108bb0113ec0acc101b06cd80117780812fe5a1a),(4,0x34241404,0xd6bec1db0cd2bdd264103e7a61ab09d9cd0d86c97b60d8f357630400482f96),(4,0x6846444,0x1082c0bda1a60f47fb042d3d05fb6c530d7358158800a0e5e8fc80a3474f5830ab426),(4,0x46362616,0x110b89cf0db669b462fbd6036db62a05345a4ac595b417480c1d8c18010b7fa),(4,0x17078666,0x90354aba0c8db45360d830029ffaac9f23d189529a374db002eb7e6981bc7462),(4,0x67473727,0x23c9cdb636c0033cf844280469afd009ca2370d757315074ad895370ba87a),(2,0x8777,0x23568c0d1be4768b482844390db2)]),(3753608,[(4,0x30201000,0x2001357f8755d0003097b26c065b8799827d7280531279a2919d504fc83260a1dfc808852e5a3b6),(4,0x1806040,0xa181dc25f54e8312608c23e986da230f88de0aa42e889819787e83c2192),(4,0x41312111,0xdb9304d174326882b41a13db000c83f5086dd4c36022ae41ab2aa0f3f4d01a),(4,0x12028161,0x1b00557ee9c8b007f50609b6db636c5300d9b000903476851a981cfdd894d705a),(4,0x62423222,0x1b60640c19180f3b709200d0b4e4d918dfe8d2800ef869c820602540d2560641a81a),(4,0x23130382,0x36db35b20ad83347a2918175fbb0044360f1ac8e005b3e80cc8104237b18619cc7b26),(4,0x83634333,0xdb62a03b81a0a637eae84ac9e005167daa1895870811906db47c80fcd82d9411f741a),(4,0x34241404,0x369587df4547d9e709b099acec10860337bbfda6dea826b3a6a9b706db2),(4,0x6846444,0x2005b4f936c15593d08902f9750336b006604f67b400b00a31edbc6c234fa0c0bcbc81a),(4,0x46362616,0x9872eaba253008b4fb66c0b91d20d801247e6f3025997b060baba19360255fc81d9b2d413d0ee),(4,0x17078666,0x131303f775004db0196e8c9b4c5a2f209286c1c8ccc11d35076),(4,0x67473727,0x658014002a9cfb66cd6df336e962ce1941e985b67401b6dc2),(2,0x8777,0x606da1d1c9b0e81cf405b6dca6192)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g14ok : ∀ e ∈ c9g14, c9valid e = true := c9good c9g14
abbrev c9g15 : List ExplicitEntry := [(3819144,[(4,0x30201000,0xe40c4ce86428294c18c47411bc6d01221b74adff4749b60f6dea),(4,0x1806040,0x1300c1f7e0b0362998436d963d5b453141cba154a08802b46f96),(4,0x41312111,0x10f0db002c0ff08ec5b98ac08bbd82101e8f4d801a7bc936da092fa200a),(4,0x12028161,0x184ee57442c36493e1834a5bbd401b6f8c05ccf4626810d23ea00600245e806),(4,0x62423222,0x141d24a7d0908604464462fd2334910601ce8ecdb336cc32),(4,0x23130382,0x4db600754fa1c0848074b66237c347306e3d018860394b406c30474d7b741801346f4108dbe6),(4,0x83634333,0x60487ea1ab0113fbc66d3c617c20e02004d8297b4064366e21fbb6d9a),(4,0x34241404,0xc2c01cd06b1157b6eb00263f44c0ddfe8aa6cd108dc2),(4,0x6846444,0x64401301159a2b312bfb408a66e40030fd393045e3a1909ccc0925f4066dba),(4,0x46362616,0x286e8c251f6299191b789001067edd01997e824991b6dbf6),(4,0x17078666,0xdb6c5066896d010206303f5fb1ca606dbb446e9220396),(4,0x67473727,0x609ab9b29926e627c9bd316c044f9a52a00ebaf686110fb849802a2fc49da),(2,0x8777,0x2869b22fd4153640e9818b7dbb7d065006)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g15ok : ∀ e ∈ c9g15, c9valid e = true := c9good c9g15
set_option maxRecDepth 50000 in
def c9rows : List ExplicitEntry := ((((c9g0 ++ c9g1) ++ (c9g2 ++ c9g3)) ++ ((c9g4 ++ c9g5) ++ (c9g6 ++ c9g7))) ++ (((c9g8 ++ c9g9) ++ (c9g10 ++ c9g11)) ++ ((c9g12 ++ c9g13) ++ (c9g14 ++ c9g15))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 17)
    (selected : c9mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0)
    (hrange : 6003210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6501110) : p ∈ ([] : List Nat) := by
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

def c10mode (k : ℕ) : Bool := decide (6 ≤ k)
def c10pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (6003210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6501110))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(3686400,[(1,0x987,0x6db1086d800745f8e)]),(3817472,[(1,0x987,0xc341b90d88aa390001b006f26)]),(3769856,[(1,0x987,0x8c1127a3369b16)]),(3683840,[(1,0x987,0xd345894b0026ae816)]),(3786240,[(4,0x986984983980,0x44383fcc0054ebfa0c8087f63910c013378000b4f506237ac9b950085753f0c80219cc00031bf90e740eedd1b76),(4,0x967947937907,0x1005277d316c020e7800114b460cdb64993c02abd18b2027ed1e14334c816290d4396db038380e4401a),(4,0x487387087977,0x188a5a310fbbe00494f9210d926c014f8df04a999005507dd1b027d7b668c002f4a7c44320000331f9a),(4,0x987887787687,0x148034fc53414c000c757eb361e9b4b9fad9b4e7b00006c17ea6d800c97600004ffe6ed81cf2d3936e5236dda)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(3735680,[(1,0x987,0xd00000c0fe42020154bbf52)]),(3678336,[(1,0x987,0xa1012d800c9b906e6c00109fca)]),(3743872,[(1,0x987,0x1129b6077fb7000044de06)]),(3686528,[(4,0x986984982980,0x110fefd06cc2006f8fcdd1cd7a05410fdca0001576b79a600bf0d3880062b80005a7e69b600123bfbbb6392a6006227a0a),(4,0x967947927907,0x10c22a13f6210007acd291656f00254f60c53de009f20fb2219804eb9bd610e029843f7b5286d8265d1bde9b0c0f308e0000853c0e),(4,0x487287087977,0x4d958a33749b085a760004516608cc51d96bdb70fcce74c2034465ff9ad815dde00091e696d044cf3097661ca),(4,0x987887787687,0xa06024633000053dcc1ccc0c1e19a344529ec0066af9a219060095ce43669ac74c9073669000a88aff30293bf0a)]),(3752064,[(4,0x986984982980,0xa00022ffa3a020ec74a62304c60910d80e0d9c0000d4791e6200001ecbfa223d19ccdcc214ca6cf73336c007b02f26),(4,0x967947927907,0x10044de41908dca21ac257f90a02e52e453780ca8472078ba30002a62fcb3643b1f800106f11b028fdb80003fbf22),(4,0x487287087977,0x203ec1b0436e936dba42ce4fa1ba2000366fdc60d80eca9a7dd880059fc46db68057b0d9872),(4,0x987887787687,0x1a1fd201c32a5e11000708fd59a130d800ebdc00016bbd1875cc034b6867022151c0002d53b598435bc0039670b3001ead80001ab7fa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(3817600,[(4,0x986984982980,0xc8d3b00318f0000a17d885b6d5236da11b72f20ddd3d80005037e5600e0990c522001e3fbd54362e),(4,0x967947927907,0x334be6c56cbd18b464a02cccc0010e0e15b65001069e70aa1b500828ff8dfa260d4273511b604bd2ba12),(4,0x487287087977,0x6c0106bbd1a000410f64d30002665e22180cdb9f6ec9d7a100f1ae1c046179cea10db124d9677c1b00103fca),(4,0x987887787687,0xd81b6ebf7a180ecab892800160bf6362ad6e001a21d4a6c0010cbf7141b942011a6b71f0b6d8008c1c000140fe2)]),(3736704,[(1,0x987,0x403f5f0036f37f264a3deb6)]),(3679360,[(1,0x987,0x3a06e5300030ca4f06)]),(3744896,[(1,0x987,0x140c206761a0826ae6db56)]),(3687552,[(4,0x986984982980,0x4300491f6cd0c00dc9e000067ff09803639f6646c00281ff0e43fa000b17be56164f80393af9239af802f4b90530143af6000285f26),(4,0x967947927907,0xc006a133e877d601517000533ee536c001eef9e8d187c5300438f0000326e24db003791bf933423443e001756dc69a864ce0454eb982),(4,0x487287087977,0x4377b6ca00194a0e1481d9fce1db2040cf0000971c6982aaf11b634a22cf416600c9300049d8000122f3bb07aef8003fbfe2),(4,0x987887787687,0x869acaf5d0637fc8990ca6b8f001085ae04800062b7ba6c32aee0014a4f53408d89b2f07140017bf6000109df6f6c0006adf6e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(3753088,[(4,0x986984982980,0x617e013c4fdf1b04ea7000ce3e80b4838fd4fba0261800704f149b0006917e0b602887b689c086b56946c0aa1ebcae),(4,0x967947927907,0xdb0010c1fce61b6ed11b136001959f26690786d8026b5f68f1836d160d321a2be7d2e),(4,0x487287087977,0x3f2ad000167fea826956003c5790545043bcc1119f000284e34d8b1f968fe0805d18008ff46ccc3b93f8000bb7f98d0ffa306),(4,0x987887787687,0x1828b6dcfa3e81b6001a993ee9a408294d182600fee10128c0039f7b64a1b689801e25800d28e16)]),(3818624,[(4,0x986984982980,0x8c03618e757ffcc000a97ee99b019f128f15b247a5fa0000081fcd2364b60760d7d9a85bb1c66d80e3ae3fea),(4,0x967947927907,0x301364d08d971fee054302b194bf510805e1718000460f4adb2801046460000d0b89602772b00004a3dcc89465e6aa1800266f8a),(4,0x487287087977,0x236dc2a1b66e9b0638ab9b76840fa00014f1f1402d760018f6868818a5720da1b280089e5330e6),(4,0x987887787687,0xdb05aa8d80004836c3b6dbb4c9190db60361f400476dc0001d0f8918006d05f8040c08bdfcfe33703d2f6c0000ccb9d057f3d80067117ea)]),(3769984,[(4,0x986983982980,0x13600706af858104fa1f26dbadb0004db1f6e2300f68bdf7736dda8359b801bc5a6ad85849e002a17f62),(4,0x967937927907,0x6c12074e8310c00cb3efd4c072d7a02984d0a6fdaa2400b02a8deeb05476e88c92f3cf48090fe26),(4,0x387287087977,0x6db016fc660a61c656004f19941c8798e6e21b0000f047826c013d7423628849edd33630aa50768812a73000b33f4a),(4,0x987887787687,0x33140fd7500004457dd36f9e8204668d830b7f981b0e23709f371c7e10000daaf35b6d8a)]),(3778176,[(4,0x986983982980,0x1b60690c7c89811a22fb4560037bed63c5e040cd10d80a223f08e5ae0112d8000c31c0cc81bd7a3b96d800033cf56),(4,0x967937927907,0x6d8009e82fa3020a1a8375b6c0226a770286df262d51f6660a75ca983f14c00120f9d46c1ece5ec7a),(4,0x387287087977,0xc5fd6e60401bc7b16400cd7e8880bcf400012467c26c174e7979b18364d89a2f2072da816),(4,0x987887787687,0xa0624f1330e6d9a5a73e886611dbe846db1faa968e054046a747461ceef41c2)]),(3683968,[(4,0x986983982980,0x10860f01ade8fb530d006ceafb99b064852e61c200549e7536012cc6000224fc4d0d316da68f91986c12cbb87e462f15c00bf774a),(4,0x967937927907,0x46db13025bd8005b3f2a0eab008339811b00b33385986d9a607a9b0007862f736059c80bfc6),(4,0x387287087977,0x3604b0dd06120b400037b47ca609143000dc0742db6cd9800c84f0000fbdd834dc56d9f600031a399309474d644c5bf16e4182),(4,0x987887787687,0x6c00655af926cd4e5b00125f3cc213415a24fc2b6c961ed98304c2c2ef0001907f8c382700213e74d94f6c784d8003e9f60e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(3749504,[(4,0x986983982980,0x8d810ed4ff6b01418e86ecd8017c223e0db00075aff8274000029e3e2b641324ae6c3a6c001a2fe09ef7b20041357fa2),(4,0x967937927907,0x81871cc1b6db442d968d91b6e5a6d8016158000445eaa00c70f60c190103f43b18adedaa),(4,0x387287087977,0xc1a27460b0aa0cc1b1631a3c07ed97b251a97069c000124bb16d117970390c11b5bd800014cfe988c01be3ac000181f688600a35bf56),(4,0x987887787687,0x1b51a33800507facc0646f8000f847b566c00145f885d060098fa8231801cd42f898c1da2198f05c837030015afafd2)]),(3786368,[(4,0x940930920900,0x1b05dedbed312d2ddea86df1208fd06f911e86e8c0018b7c88d8077fb7d3429af3000b47b0aa3002b54f9a),(4,0x380280080960,0x3015e770636d8336d8847fcc0002db3e2c801fe6db11ffba180d5de6048abb98000f767c8c0793f02),(4,0x980880680480,0x4601832f000080fec26c05158dd4b6011a3de46c0c3ec00554ef4c6cabc003d3f11b00b6aa7e89b21b95e697bcc616027b26),(4,0x942932922902,0x86f8980078f78a603b9e000045dea462000425b7f9cd807a753e0db004523a012860001d96ff191f0013fbd7c9e),(4,0x382282082962,0x1cc9d0c0033c8f51000f95afe4a0e40847ef30226c0c018ae929b00379ef64db4207dc6f32a1b64218221ac732),(4,0x982882682482,0xc39efed91b6093f78001ceb3006500070af00004d4f131674f6c00092abe0c100e65390dc2db04d80284e80b6024562fea),(4,0x943933923903,0x410000407e048d9612f9ae84c234bd8036e06f765cdda347d027df800e691f5231ae51ec002a3efec9b6083492e02feb9b001b824fa2),(4,0x383283083963,0xd0d80fc868306aa81fe9b6d16cb35570000493fe9300008d4fb0236d9a040c02963de88d9a),(4,0x983883683483,0xe2fa00a79ac78186da24036c96000857f39b0027c0fc4c3600033efaa2eaf6c9a6873c8936758638009bbc713e21815de4f32),(4,0x944934924904,0x36c7f065f95204757a000bb1fb6d80003e9f053603b0193de2801a3fccc4012b5600085e39883abf001817d92),(4,0x384284084964,0x18033035057db60001999e8983e738003bca5ea6c007ddc000216f24c2e1f906c4d0746ed9b6dd9a192a4ec18a),(4,0x984884684484,0x481022bb7c0009c3381c80b02c58f24db4c2c944f008039f3681ab9b6e0d813aebbfd19b00914cc10db3296f7af22),(4,0x946936926906,0xd802496000565b0021b78a6d0db6d80083fe8c45e390d960755ede240266573ba001e52fb2),(4,0x386286086966,0x11b0021df3ee63aab7304db007591fa0843381236e603e1d8000b3fa2d9a628369f56b7081ea),(4,0x986886686486,0x30035cf62980586fb55b6005e860f5341ad01e000595b426200040ebf820092e7a12800bf7c0001623dcc24fbe0032627ca),(4,0x407307207007,0xb51840dfadb600118a9eefa850c0000903fda3002e4f6c9180d1a837c56093e5802e0ee167418f79980005abc220014a3f16),(4,0x27907707607,0x320000445e0f36c006257fb3306f1940000208fe0c001314fdd9b8ad843002b49dea2499715c3a026d16dab0002ca740b6c00037a3daa),(4,0x627427327227,0x6db817e2ee87c5f3cd1936002fd44ff6cb303800f53800025270a46acc298780065a3c110001e967e8a31c84343b8300022fbe96),(4,0x237037927727,0x618ebf94d1cb12c680003e4fa6202576f74266ec1801affe0000425e68c1803204bc1b073873066c0047edec0c01a9fd82),(4,0x737637437337,0x5ad80577c83e11b0003bcbf0840f9836da2a0d8000ad9ecc201551fbfeed18000d5bdd9104cc1802451fc1640fb41f22),(4,0x347247047937,0x36df9211f80f3a70438a700016b712c1312e90e403c6bd8039880a4e000655c82a4027d753025c6c00004ad7aa),(4,0x947747647447,0x106193ed05e53004aae689b0246558003a73987e1a3059ae4f003017ec6d808e73efd236424c48a75b248b2f36f0a),(4,0x467367267067,0x982ebcc001d1732db6c41ff27a0a6dc980d7721932603c1c9ba19f6c006418000abbcd23000021ffa6d8001b37ea),(4,0x77967767667,0x401f67e00035d5c8d898fe40dbc4436d121b5446d1dc8c9b68cd342e4001abbe9480d8be000be7de2),(4,0x677477377277,0x998426c00245fcd9a8d730000344cf27e46706de008601e9601813c8344807d3e0007463d5c43f42b2d0000263f50a0622ef1f3a1a),(4,0x287087977777,0x136e991e4017b99ba1365e23f9b44449c68a071437736000041bcc6c0b11d06a41b6072ca700005abd8e4d8000e107b2),(4,0x787687487387,0x1a321ea8380003adec33ac180063ffcd3601e9bad108110d081208db0eb0053abdda341e6000359fe1c010e3da2),(2,0x987887,0x200b2b749b6000f93c1236c09818027df4fa6)]),(3702792,[(1,0x987,0xd8049ac4f4484c9964000213f36)]),(3833864,[(4,0x986985981980,0x69a886d83301d45d3d52046694180734300035c7a8c007db8000953c10860001a5bc56d31333cdf2),(4,0x967957917907,0x36000559bd8c80008b1fcdcdb11339f30f22ebe005eee68e61576010671ac11032de000c0f819b07d08ae62c08021780e6036),(4,0x587187087977,0xc3226f93125979c2848936c5b037ef64d0e3df001157015e39b017a89f4a),(4,0x987887787687,0x8000c757936c06adec536c00190af89b6d926c01271e0000d8be48d8003b9f248303486006fdd4e)]),(3674120,[(1,0x987,0x421fa31946189a0b407e16c02)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(3719176,[(4,0x986984981980,0x9b00016bbe9605c2736d950c0043c7fc26c936c00689f6a506de06734f126d80c3385e0918a),(4,0x967947917907,0x23600966ff64a36db34685ec24ac1b1660864f708a0c061bfc00e75800089fa3d3412276900281af06),(4,0x487187087977,0x55ef016f7ed8bf088bb0769b6d1b608ed0c0004d1d1910066a68240a3c7000768e60cd8f543001741c0941b0004e7f8a),(4,0x987887787687,0x84787c29b6e99b000893f8c7c3afe0001f5bd932c10a1b70982ef5e8706031eea6)]),(3707400,[(1,0x987,0x5e83009c9e6740a61f7a)]),(3686920,[(4,0x986984981980,0x1b61ca256103bb004dbbf64f0af411c6f48345b6db6dd61808223899b60006a3e2a01ba79a2),(4,0x967947917907,0x1180111b3f4506060fc87e9350c4db24773f9b64e4000413ff79b6a61411600208f1a),(4,0x487187087977,0x9b6ccdb78c275cc19880032b7fe48438c8002246fdcdb6c120545e008d2cc30db68e),(4,0x987887787687,0x46d18329d0003247f8a6c03e5ce782b0c620041bc6b6d063c35cc254c0e3bec0015f7e090880bf1a873d6)]),(3817992,[(4,0x986984981980,0x1006a3e0002eaf053646012705a783460074bec1a658c7a68d8dbc444fcc3bc5e77484ffd8000665faa),(4,0x967947917907,0x42a23e0061536196c05c97f629b0093b1f53146dc0253dc68c579b646198b50700013b385300f47a02c0a759edfa),(4,0x487187087977,0x12939a2c002ca068e9856df00110f350c1b9da506000222be8db649001ed7e01187a27ced6),(4,0x987887787687,0x6d6e34720c0c16d3cc893bc1809b80018d9d018370cdb005f6730720430bc0006fdcf5040db669000701e7a2)]),(3708424,[(4,0x986983981980,0x43017de762c240c8008ae7f74436646d802968f8ac3b819841b0025181f09160d589329e06),(4,0x967937917907,0x6019978001f8729b005856000203e14949c622b7360c332e94db39b008fcffcb64006efbf02),(4,0x387187087977,0x6dbf3600aa3081da584069df3c461b6890164f700025ee15b6e910db436c00144de0e),(4,0x987887787687,0x8cfe6c4d113008e1c08d80b906a646898881b800493b1e185f374db600014f7c4d8014877c000133ff2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(3773960,[(4,0x986983981980,0x9b7a4603b0c004ebb853328f1c0109dc837c295f4326603abb0004fed1829b10cded9c284a3e00c5bd85acc5a),(4,0x967937917907,0x3bb68000dc9f0b60002eefd1361629b601ec14bf02120b300302bcf8000d02f547d26436d4460146f80025aec5a),(4,0x387187087977,0xd9cd103605c4354db7a44bbb60022ee14506d80147bf7410daa6c0032578b6959c01b286c62),(4,0x987887787687,0x36894c0ddf8afeb938cd1bd18601dace7c1cdb60e04c7fe000f3b3cdca1b336db16)]),(3716616,[(4,0x986983981980,0x36075660dc1520ab94380006c5da9b6c0e897e80c57c017e1ed936d8086e6af7100107dbdda39d70001445e4f62c4bc86ce),(4,0x967937917907,0x218060d53dd33ed57000ef9c29b009fb9520021adfb64d85597801435711b41ea62fdd801f4f60d460184275a),(4,0x387187087977,0x32005cfcece837399800ff9dc4cc5f860085b8936c8b9c8b21eb6d80aae05f32947ce528000f17edb37410f2c00b7b9862),(4,0x987887787687,0x10ddad40919b3b1a6d0a18077970002e138126c00449e4c2615ec9f2c0be1ef108dca)]),(3782152,[(4,0x986983981980,0x34ec0ff68e970eac4721d26c0104ecf8a6120d4c00045db06c80009e1fd4c00a997cb0def8004457818604aaf6000a71f16),(4,0x967937917907,0x4da9a066c006af87b10b7366f36c16298ee87ee6d8e2bfee431703c021f59802),(4,0x387187087977,0xdb0002eebe2b40756a70a982f0bfb4c3600db27c14c1d43b5f83b0130b0007e39aa4009ffc00d274f908c078e3f42a),(4,0x987887787687,0x36c0f71c7a15c8e12023cdf0001c2740b303053d3000c5fcac894c30ab470980bb36a14b138cb000abd9802)]),(3687944,[(4,0x940930910900,0x6d8000c8fd54014ebf688e27d0c8920d000ea24f34db0001bc7e08823831bc88545d80002ee782a1346000254f16),(4,0x380180080960,0x46044bde0000eaff060004f3ffc936c3005bdcc0d88da1b002c73811ce3b06cc8c10c2f000c989f0e),(4,0x980880680480,0x88024fa7e036526e5f35642ab3e86c8ac7ec0768e3b0ac400163f6941bb4c0052c7b4301d4f6000871f0a),(4,0x941931911901,0x1d57000599fa474010d21f021e1b8007f7f011a2612c2fb6d4d8011b1f06495e607e66f3075102e399be76),(4,0x381181081961,0x3003c5ec51b0200f5eec81fe72085c9e41bc6c01aef12430d022017f0ad1d268e047fd8340c1b0079c7f9a),(4,0x981881681481,0x86e8506d53611c1c006f2e22c00115cefb44060ef36a642b3aa7c4cdb0219cc001fe1c240c4d826),(4,0x943933913903,0x1b6cdb40208ade7498000fdafd5328558b60120cb05d82aee86cd8c36000581fd44a6d1b86),(4,0x383183083963,0x86005b1af9130dbb98600305ffd61583ea0d56db26fdbcd836db7e994ac362940bdcf0167aa7f4e),(4,0x983883683483,0x300a49b106c2c714e34c1efcfdb259c7200006667da14a610300096778a80bd5dcf75436db0002e7f16a1b36),(4,0x944934914904,0x1036d8bf6c00071fec9ca0239cc005adc6edb679b00811f453901cfe0a7ca6d8eedb700047e780c09e6c00bf72fa2),(4,0x384184084964,0x7d7301050e609b44006c00099ba21cdb6db6ab60022537aa33efc0138f906498154edc4d36ddaa0005799f46),(4,0x984884684484,0xdbb48db35873ef0028d3f786f019edfce9b2429ccc304313eb41ec1b4033c72110043fadf86),(4,0x946936916906,0x2360037427e5602c6ec2be60db39884374d80224d866704d19a29d660898008c7da2),(4,0x386186086966,0x30081fdb4621b6020409fb421b13154b39be66c05e9b0003bb744936de22b9e8df9b61e44fa80a),(4,0x986886686486,0x6123fd0cde40cb2121f336c00b97b4d845e93b532322c0195bd840e15ec36098640b8fc3ec30d3ff42),(4,0x407307107007,0x3050390cd30139fa42980227e608929b460c4a3f366fce0cf7568ac618b39cc5c06d9f7b2e66),(4,0x17907707607,0x6c000959f8192b200017fff48f939003676d7e10fefb0223ad7ece236dbe24ed86e110c0019abf0b60021779a),(4,0x617417317117,0xcc00f7bd86c136db9b6c0007bbe690008f178360b9cba4b236007097d9456f6db66),(4,0x137037917717,0x282f1be002e37391b609b6d901ef245d460e19c005a7c2980d0b90f36c159176350907ec0012efd8bb390118001fed41b2),(4,0x737637437337,0xd8236b90d48c5ea24f68e6036070336231afee64c3d72702d2be6dba36d82),(4,0x347147047937,0x20012603d0db14c25ef0049daf234c136db7edb6db07406c65eccd80ea92f42),(4,0x947747647447,0x231874fe536c19e018ee7982b8be8181805b6e909b6c5236c52003cfe536036016faa),(4,0x467367167067,0x1091c8f1ce333d55a38436c194025d3fa084600664e00012c7da237460712fb64e),(4,0x77967767667,0xc9d0bc0087cf47281effa19b4836f5db0cea7c4936ca07d4db0da24aac0cab88b22e418000341fd6),(4,0x677477377177,0x1b0102b5fe9b076218002c9cc294d8000a2fc1cba27bd2032e9ce460a126c1a9b00401e7b34366e),(4,0x187087977777,0x6208f5ab3c6fe600aee3ec1c8de98234d0000d03f9a6d88cf63a4d80040af34e61fbb3ea31f0ee26),(4,0x787687487387,0x1827b3c00194bf90827cdb24506f48139db1093016d8e5e41fd300cf34729b6db6daa80b84f6c0001ae7c3e),(2,0x987887,0x3c1e8df8581e87888dfa436dba6)]),(3819016,[(4,0x940930910900,0x46164d85c6610e3dfb36d9b6db01259fedaa61bf79bf53310dfcddb601ca57422),(4,0x380180080960,0x180dd1b6015c1eed280002abfd3602ba3d8e6c25f9dec66c54800a92f7ecb20003ea9ff6),(4,0x980880680480,0x6c0f63d1a283fcdb17900ca787b6e410527c004e65fb336db62b152bd0d93733184339821801cd5f82),(4,0x941931911901,0x6dbf5830266f4bc51097002ce97e26d903dda7b14a85c0815e45b0017e1ed93c4056ce6e60579f6df2),(4,0x381181081961,0x8c00dff7f0237a9b6c000a85f0227d000bf43cd36db62200187fb8536d0bd9c03f5d1ea),(4,0x981881681481,0x8001aabf0c15b57b2420438001e63e49c8d41b046205cc8ecc10d94186bdc9b60428dbd86c02374f8a),(4,0x943933913903,0x16105209b80f4613fa52000665e8db6c1b6c05a7f7e6603871c09186adc5f73b6603245f4e16),(4,0x383183083963,0x6c0007b3fa200ccb9f322c72000226fa2e0efa8f0a6c00dc77d1e61822836a30c004eefa2),(4,0x983883683483,0x20008e9e8caaf80a1a04fba2447009d74606c00437ff8336c009b6f54ed160088721ea6db091031d1841bcc009e72f8a),(4,0x944934914904,0x1bde06df90f9b05fdf000b8df9b20655b046d16a5bf8d3006b95c46d803da94f673601047d91b0024afb26),(4,0x384184084964,0x2c27c41a32c36deb36c00315df83378e01ad5f60ae62520c00350e366db70a60078dd46c0124f3a),(4,0x984884684484,0x60d21ae03c64000b4ecf9264141c29c0a1bd8357097c29b6adb70d6e007e1b89c21b0006cefa980472bde2),(4,0x946936916906,0x180234f7a601231c0cc05c9f7a603981ec5b6007cb8f8620436970000389f0410060e30043d3909f2),(4,0x386186086966,0x86db736028db80016fe8e9b60920063703e4986c96c01ee4d011c134004d65ee6dbe6),(4,0x986886686486,0x13003d9fb876c0b1113dcb4d183e3287b80184b9b6ce61b6d871ef1c8e980029a0f54db00097ef74c0df60bf96),(4,0x407307107007,0x1003e38df108003da7f666808755722860018a7f8a414ba7462e8db34c3307cc56c9052f0a),(4,0x17907707607,0xd41339c0cc2534db40c1b980007bbe0f1848801026f6e941b6449a46784c0b5ac00204e06),(4,0x617417317117,0x180db2c001a4d90c5db6d946043fe7e3bc3d2b609c080000873f04e5e9b009d6bf136c0053af16),(4,0x137037917717,0x197acf46e4c27d7800581fb4cb5bec0016af32205463d83585fbb00a6401500f38136c0c1ad3c00c289fea),(4,0x737637437337,0x8db428b7ce15b011a72a6c082b1e00014cfc5906f14c1973dbf645668002e7479bcdb604f75761186dfc0046a47a2),(4,0x347147047937,0x9b6633e3d8b04906001bef0210d8712a76ed6280a6ad46d813585f0394180a19f616b0754b9ca),(4,0x947747647447,0x46db666a0f0b4180025f7dac8d79cda1b00986d2588dcac01757bc62006d1fb73096cba842),(4,0x467367167067,0x100023cfe0db6e5301dd7983a8041bedf26cdc3ae274c72e00303b6018beae00c5fa9e83252),(4,0x77967767667,0xdb6003bb7c13609400039bfd586b1fdc26c0192bb9361390575269c303607800cc93f26),(4,0x677477377177,0x143600ee747b189d4321ca1830005b8bfc21b74db000607fc619f30002c93ec984052f2a6dda),(4,0x187087977777,0xd8000b27f57022b300183660ca6db276d931a0067d7da23f3b0045ecc1d36df29800031ef06),(4,0x787687487387,0x19280e00cb47116147801cf9983a608147431700685ef1e30c0515dcc2460c3c1caa71a6db609b36),(2,0x987887,0x362a4ea3b0284bdfed5306353476c0371d600019271a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(3706952,[(1,0x987,0x18b3db0053db50e36a192)]),(3686472,[(4,0x986984981980,0x650609800665fca70e7d1d1880c2f5074e81b7c6d9c6283a159b61ef423d419983bdb3ec2a),(4,0x967947917907,0x187b858f60d807553dbbe6d8023fe7e2a539b54c85fac2016db18b89741736df201027452),(4,0x487187087977,0x1360049d841e650d5933af001606842020374104f9ca21004a1b3446208db35924a6c866e),(4,0x987887787687,0xa04adbd05085bd8225cab4953689b84c005c03a24d81346f608993a03cda083f80611800258d866)]),(3817544,[(4,0x986984981980,0x101feba19004a376c3aa10c1ba6c315b41a98f800bc9e86886049b5ed92d813dfc0040f9e290004d6f936da2),(4,0x967947917907,0x342dac1c000221f45a834c949eb38c326c17d97d02cfb0e0107f282511b6a93a6),(4,0x487187087977,0xc0d5bfba710c008f1deec676e01f3e8d8d80542abfd9b6d81b6ecdb6fd61a2740001067a2),(4,0x987887787687,0x26e9300395ea16ca0003a1fa2db669443200560e41499210407f9cfa4a735d0c62)]),(3703368,[(1,0x987,0x300a61ef16db6c9e)]),(3674696,[(1,0x987,0x6da419a5ec106680e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(3719752,[(4,0x986984981980,0x980b778d219b7ac99150de40011c3a32603182d30549601e368ce6d9217d584109ba0d6),(4,0x967947917907,0xd44888c4e91bda064db0dcae9a439041df788049b601e1a748102825a10489edd9b0f8003247c2),(4,0x487187087977,0x606079a8329c29802cfffb58481d0ca6054247409818a1d2054d026e3ce8491f2f4396),(4,0x987887787687,0x2228cbbd0cdb0013efc5203637b126db648da4056082d2029c1d11b021d2)]),(3704392,[(4,0x986983981980,0x360684ba81185d50d090f707b350004517aa6db7c6db60ed1ad0dc2a8d862ebe9fa1a),(4,0x967937917907,0x90045a3800f12d04794da0d5436e3002c73db14db870669b465b7a88676a6f000e2fa12cc056877219a),(4,0x387187087977,0xc8e2180099bdd312ceea04c836d8230236ad011b57dbb48013283d09412),(4,0x987887787687,0xdbe36c00aa39074c5613c20b54344644e001eef41ac0c5f21db985066dc2)]),(3769928,[(4,0x986983981980,0x180b87342480ce8f430730ffa780126d7cac0c6cda81268d2ab893432372a60064efc0e2f743a80a),(4,0x967937917907,0x101154e8690602724f601e48000118fa9364273b00690d0cc50a398a462199b483a),(4,0x387187087977,0x10379fb000531f34c0eec296d401a20eb413093b1d419cdb6e6009ffa0993000aa0f840cd4f00146cf86),(4,0x987887787687,0x3003c6eff490e4db6d9182c36f68931f6cec200100240f64980cabde1b68e)]),(3675720,[(4,0x986983981980,0x86703c819b7e9b00d15ea08601517454d08f95f469803bb7b16dc39ccb000d44d1c82b5a306),(4,0x967937917907,0x1b6dd2db6a990661800588e8f501abcdc8329802090fe302edc0099b90164017568a69d2),(4,0x387187087977,0x1a428c102a64522c056da4101f8f6e13462e8626d8a0d6),(4,0x987887787687,0x400fd97f012df940cd14e7a374cd92293f00983b00350d950c001fdf52861c00118fc2)]),(3683912,[(4,0x986983981980,0x1b1cbee78581b6dd0c1b336012e23f09b61b875d87880043f84009b0015bdf3364b6),(4,0x967937917907,0x430004d27aac106326c135049b0019a0fb30c00adbf8336e80d506d45a),(4,0x387187087977,0x19855698b000b8ef4e4d80560fa0adb280a6475801937420a00985815800cf2e82b25a),(4,0x987887787687,0xa1800b03d13eacc0188584029b223280083cbecd3100014baf626cd50c07e00d28d06d8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List ExplicitEntry := [(3720776,[(4,0x940930910900,0x303095edd6daa1669a3073917c01de5d351073d00020cfba3c6e001fae9ca4009abdc2c8dcb80247da1a),(4,0x380180080960,0x26ca089405712f3494db836f9300a6868e91800b0df14db7eb6c05873406),(4,0x980880680480,0x32097b000c834636f9d021b3b0c606bce002def61cc80285f74b1c18e007bdec43c403614ca0b48d82),(4,0x941931911901,0x23626db44da18493b0d434ae84c8ca10c6a2600805c802981800f3bd16d800270f16),(4,0x381181081961,0xc0b6df6c9460c43000d77e962453a09306fdbd0cd8af00e92900b0350936103c3a12),(4,0x981881681481,0x430178dd0830280536105a1b10611b708158800b67c000d8de8d00b33dd2228436db2),(4,0x943933913903,0x6c0abdb904660cc02bbf6c6c45cc6e87446f56db2485b5072415f9c8000977eae),(4,0x383183083963,0xd80f0b3ec11118a4032cfb16d834c7e166a0223484210040730a379e2),(4,0x983883683483,0x421fcd09b26140cc20008dded926cd5833a869402b606808800cf55ea281a),(4,0x944934914904,0x980b2a1e8b36002befc1b663184e2bd87a622f53db885bdb001297e890031cfb53018858002f0e82e),(4,0x384184084964,0x136ca6004a71b61d26a64458596e811447334e2bed3b029832842),(4,0x984884684484,0x3504d800554f06228b0085b4e241b60c2525d1dcc142700231d38c184fbb027a6a0076f20d0c40469a370e),(4,0x946936916906,0x6035b0ea066204bec3260aac700065cd28840003f6f361cb347846edc3e7e60ec619d800c0f476),(4,0x386186086966,0x1b6d8b10456603d8de8c6c7fabe684c306e0c3dab80103fa226c022fdfa1b66eff452),(4,0x986886686486,0xc17cd68866154c88b5069b6c08754d800bb75094c103186c01c81a86a),(4,0x407307107007,0xdb23024ee8148bba192da854d200db101efe8e93f36db2),(4,0x17907707607,0x50c02892bf12d46e0d936c01127be3608037484988400fb3c803621a9b70e),(4,0x617417317117,0x1d31c02e07a71b040098013ef4f710c53114b9b0083692d0dcd801609a802614fd2f456),(4,0x137037917717,0x11a7c83410c3327bae86df1b6043cf3872836d8336f1a64537937d0a60bcfd9a),(4,0x737637437337,0x6d37c76d2880248fb674db9334db7c6db5530064ef0009cfff2418a),(4,0x347147047937,0x8015d7e943000675d15364c306e7f5065374b631859d35301b9da39b7ee),(4,0x947747647447,0x1b019c7a613011f34c5911960055ed40c10340ed7681de6c38f4cba1d401451fa4b98403e00320d04db60e),(4,0x467367167067,0x37c26103702202e8f7c80a982805eca095b6dc2707b45720421b62981fcf7a1cd801136fba),(4,0x77967767667,0x800871fe4d4180dcf7464804f5d192c8f3010662d3190133740118e4010133ed59b6e88c00103fa2),(4,0x677477377177,0x6db85364e2e7e6c4c07278006fba852600cb790f300e4f0045dc86a52bd8629422),(4,0x187087977777,0x9c9c8ccdbc85b2c0045068576f6d8f2825dd8a4800b9a3c4d4f840db2),(4,0x787687487387,0xa21a12db74c477190dc16000ac1b048c005c73dc88dba8c6a1aee8d8a),(2,0x987887,0x906d4d92fa71d401303fff50336c9e)]),(3786312,[(4,0x940930910900,0x20315c206c4980303f62981945800b57d8728648c1008d9a62a95ec21402d7b9016),(4,0x380180080960,0x1b6db706c8a197b9207f9b6d9604052e8248c045917459919316c39a393600f17a80a),(4,0x980880680480,0x20243b000d07a20db80579fb47421b01724d7836c020df709856db2808600bbb18400947a02577d816),(4,0x941931911901,0x36025197d93176e4003c934a543005dbeda0920d092a8346cb07fd3a090683a2390dba),(4,0x381181081961,0x50db80aabb83f4d825d0f80d869ace00137e6a0e27801fe0fbbcc4881016461d156db95a806),(4,0x981881681481,0x215fa5982e6ea18f3650623002f9f68cd406dd2d90190266fd8ac0463cd92),(4,0x943933913903,0x60032a3dc136c9363bc63f451b00368bf4cdb01012edd06cc25027bb59220e70a0185ed0356),(4,0x383183083963,0xd8070aee06503a364a65086f20b6fa1a2000d79f092574166dbe663d91a1a),(4,0x983883683483,0x86213ef9ba48c00503e04482d3600240fb64135ac12f36014a68c040db002e26c3a),(4,0x944934914904,0x10de22367e7ecd8096d1a6189825c001836c12180054c5e865a8083022e41598d97005b53a119fd0e0035cd836),(4,0x384184084964,0x6c0abde6a02e8303d885841a9b04d1d60d3600815d0928008834f12300c9e3240174d911db007c3edd2),(4,0x984884684484,0x10db66813c059fed8a6238bc002b23ecdb6c014e73e0e46d9c0d6de628c000242cf7736db05eacee966c039c30c046),(4,0x946936916906,0x120c012166926c2e7cf200446061801b8fdeb9b0003ff7e2411e8746001523f89b6d92),(4,0x386186086966,0x237c21900a6c093b57b536003617d3310de9b2004581e8daa2ff8e1032),(4,0x986886686486,0x8079cfa498343ea00d8d95f61d1e64a76000f6b404c0679a319864599cde286877cf316),(4,0x407307107007,0x180068fea046c0328b5064c020869a69044db6669f92e6094d20db1748005438e1072),(4,0x17907707607,0x7eda00031b79945240a75ed9283074d05cdb6d90a17c027b3df39014c70800da2478c001426c62),(4,0x617417317117,0x186dd221b0504963a3280419efd102b7bd0c0d90536d5b0b7b802ccd1ca),(4,0x137037917717,0x6db811b5447c5066a09be864d84956e8c582d3bb06cd801e01fab10dea),(4,0x737637437337,0x36db56226e0167f412603899cc1c30e945f3ad009b369801110fa6800232f92),(4,0x347147047937,0x304456a0218300edabf44db6008877e96dbd72405e8e5db6cd36e9d86471267d82),(4,0x947747647447,0x47ae6e3d3eb02a3000c21d04c4354db01266d6015b603e1aba09e2f4b940c09fa),(4,0x467367167067,0x3079ed8a9b24c2afed4214ed2300a31a11002e4f444d808a5a39b0024aed002),(4,0x77967767667,0x2605f9ce8f36c53783e5e9d40481640c00857d41136051ce893019a9a126c2b849a09537a802),(4,0x677477377177,0x478d06424d8490aee8c1a86800653ecd0fa1a802d8002177a32341000222fc6),(4,0x187087977777,0x25386c13306da33720068389a0b6da33508946e43b53066e3eecbe720c32),(4,0x787687487387,0x8c1041b02c6ed052b06db1b28731016d390cc9fa4fdd0a06ef564326),(2,0x987887,0x14300f5cfb550e80d4be1a3b50c83035c72182)]),(3702920,[(4,0x986982981980,0xdb0d8f44d8d65a13841c983143065044d807e5e8eb07771edab3662cc0332fa3a),(4,0x967927917907,0x401857bf6906db2800bb73f5836cf41ea689a5736d03ada33b70a36989b6df9c6ad2e5032),(4,0x287187087977,0xe81ac48f4ee035b6c9350df332f4996d02a681e61bd41c46da2650036da2),(4,0x987887787687,0x2004acf602d0d818233db0461b84c045a6a18a142a7000d8da21801edda1a721c83ccd50dba)]),(3833992,[(4,0x950920910900,0x1d083b0bb0c5b00503ef1905ee00bddb08b6c000356f35436dd3ec06cf5ca0a48d80540def88cc72),(4,0x280180080960,0x11b055638f4e6e23019d1511bc71fc8c86ef4dbe5436d5241b736db16),(4,0x980880680580,0x841170ad34931127c00acb609141b72429d86d911b626d0836721688e40121e6d894dca),(4,0x951921911901,0x15814ccabd80308ba9a4a6580846d132805eacfa72c84a68e1b1ae81fe1a187d26018f5d81a),(4,0x281181081961,0x11b008db87b83163bd419b3713516b4e30165fba1d086a464e6d82abf0056e2fc88c002891f96),(4,0x981881681581,0xc057d7a10db5319fb280d360023d7b2360137f27aa6e29ab8ea16fdb60004d6f14db600366f5390390485e86e),(4,0x952922912902,0x436d81c811814d429e6dbf48dca400654de440097bdd3330d8886048ed182),(4,0x282182082962,0x2830194d6fcc992a1b310e334735a31747391b0b38e58400620d37370834ee6d96081da),(4,0x982882682582,0x1366640a96c4d35308785a203a9899731e949b03903a0d4840a2ec7a118a70e8c48df2),(4,0x955925915905,0x2f9d120a8bc6fe500950d8006073e646dbb4501408db70c8c2f206109bf6),(4,0x285185085965,0x1b6046ed790c43de07f918010eb7e8db6c206c0f480d0c95ce0211b62f360025297f91b6daa),(4,0x985885685585,0x4c004127f01d36e000347fd26c01ae7b730768d7031141b76e80015e7cd6402280346d9607e3db06),(4,0x956926916906,0xd846a0c002f1b50274d9b840001b17e2e86d28f80025a3404c000441f3087fe80d298f80567c20d36dda),(4,0x286186086966,0x8a4aeda0173126bd684c82821b02932fbf4340fec005e5cf1204d30e4011e174436107a1a3a),(4,0x986886686586,0x14185d11f4e17f7200214ef76960c981319ec9a41b0003cc7c94016476355020bbca0a76d0f52c00728ec2a),(4,0x507207107007,0xe49743530c3125bd14c8db20bcf0146e84cd8017c1f658443d83b5362db6003e347ca),(4,0x17907707607,0x196e9432a3580d98beef00340b472286ae46478acd18943000e0cf87986c005fa6f636c016cbd82),(4,0x617517217117,0x4a22c00f62e8936010afe606440563f372b6635c3f4026509118010a7e5f36d13026000bc6d861192),(4,0x127027917717,0x86e59800c3ff99b00220be8680e824a18005bdfc5873868cd9b00a2f3a18dacc8c7a32),(4,0x727627527227,0x240ca0b5b68b60080cfd99854359404a074bc862059990f5cdb646dea),(4,0x257157057927,0x64f69b24c160841ed54db2648b8118f20ee306109867300361925fdb26),(4,0x957757657557,0x22e180528684d81847b5466b740026a779b6004eefd31418006901e2d85d68f364d0646bf9095b7ae),(4,0x567267167067,0x11b33183579857f308188cfde8f2089180abdaff5f10fd4c0414f60b090c6),(4,0x77967767667,0x30b03c87e601f3ea80a925f90465104d356028758006a3a231107d82005b00623f45a319fcd8c01a9a6c32),(4,0x677577277177,0xd829f2bf6410d43264f7ba198894a3a529828bdb1eb032370013fb28193601fb6d03b4604714c7b2),(4,0x187087977777,0x6c5536b3a00c05d3fe8766db004bdec16a0389526c03260024c47aa299cf394db655886f455807b0003d6fba),(4,0x787687587287,0x280bb07b6e91b14c104230012768ee460043fa21783b00347ec3340a306a129b0c2d89a0a),(2,0x987887,0x1265f2006d80e5df436421a7a5c89c000d439046)]),(3674248,[(4,0x986982981980,0x26c0dec1e8020004cfec936e1c97a474810008e3fbb3819505d864019817fea60830c0df37d9a),(4,0x967927917907,0x60bfba3120c4cfa84262425721ed1b0077e6503a7386c00641a0adb6d3b2baad804e861e9bfe82b0ba44c001ae3a0a),(4,0x287187087977,0x5035118004547e588001937e2500aef60089cd4013211329e9a9b44cc3ac07b933d8a),(4,0x987887787687,0x6d807ca2be5edb6c019dc9e09b000515ea4dba6c0059ffc4f065c1dd028851c003dc7d4db76)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
abbrev c10g10 : List ExplicitEntry := [(3739784,[(4,0x986982981980,0x6104d7b41ad3db442e4f4003166bc1300a807b866d83834b5f0003797d26c00bf7c0008c0fa4c229b73022),(4,0x967927917907,0x6dc9a419a4601353da3edb24db6a6d83c7af9034dd83e9d1aa),(4,0x287187087977,0xdb7a60d96fa40ef50db83180000bcfd9c91687aba8626d508823a9da29b3c63fc002051a4a),(4,0x987887787687,0x30438f00236c7ecdb70c600bee5a613373770018c3424db10380bd2cc102ba0221f7823003896fb2)]),(3711112,[(4,0x986982981980,0xd99e778018196a0ab0a21d129b7e9b6f9901f98b465fc20b6812557af148c0033cbf0304b6),(4,0x967927917907,0x1b140a608293003f4e181eb1c32c87ca6dab43789806fcda1136daa),(4,0x287187087977,0x4d8002c57f11805010bf1100995aec00d810f41f7491b6498320e644019cc9b043007dbed8000ffbe4e),(4,0x987887787687,0x4db6a4d9b4179f00258e6498db013ae829b050cfda98749bedaa6c017e1e8330000ed3fa6)]),(3719304,[(4,0x940920910900,0x34868fc4307e9dd8404918003047ea6dd4dc1001d73d930a06460944ba22),(4,0x280180080960,0x1b6e6db76886db431410442fd00828de606a60d43e805204e86c8d80f44ba0a),(4,0x980880680480,0x6db64db64a1da7c9100f119fe84b0c5ba3d4ca5df7db4723e7e),(4,0x941921911901,0x130253f461b426960d6036200a56a3e0a1b827a8aba314c001871f8236d58436c9061837eb012),(4,0x281181081961,0x1360281abb00603b4f84c07f9a068348d8ed216c24dd801ac9a7260465d94026075fb8001547903326d0a0d946aa7426),(4,0x981881681481,0x9b6da18493ec06099ba05cd032de1ba3e641b64e3ff9696a6c9581b689b6cd6d82),(4,0x942922912902,0xdb005757bd9d00042dec111b968d58840572c3340620008d0f111bb42c5743d3041a4e4c003d19a7a),(4,0x282182082962,0x30bb078001847c9b309798003c5e8564dbb1002d4d8001a07444801ec7d10d80681f0001657931011db745530083747a2),(4,0x982882682482,0x4c443d334162d9e78fe61534761dd0c11e2d090b57a3689b2018e6a6c3b18335f437d80020018a7e0004b37e2),(4,0x944924914904,0xc039af841e825bbf46e886d364286804c37aa0f50666476b8086d11214dca),(4,0x284184084964,0x60b5db0d9ad823bdfb2620120f7441b00f79fb069b60a021fda0d4226fb6c56d8000883e8e),(4,0x984884684484,0x36d9edb0584ce6504b1367a4298018387c936fcdb962997a1c327e570010bf50f6),(4,0x946926916906,0x36c0224e861e1380a95c202432a3a093867800a28af249dd3d07ec833b00002087aa783610da40793e019b5a52),(4,0x286186086966,0xd8cac0ed1d20906a9300030979a9b00141ff86620f376b3423362e86cd4db6a60184bdc2),(4,0x986886686486,0x10ffb60797ea4e748f73f680dc08dd8920d2481dcfd42148301db77b054861015e04d182),(4,0x407207107007,0x9b00037ffb9d0c1ce61688e4f0d9b7c839078e706cdea143b1d5700f0515fcb70aeb6761052),(4,0x17907707607,0x264cb401a385b6c52c0019a9ecd0fee400010bbfc9b602e83a1887c58030ab44620014be1040a234001393e0e),(4,0x617417217117,0x32950f421b81cd20b28154db05b60005167db020000a6fe04904815be8c9d002d8b7a879b6d9a),(4,0x127027917717,0x8c1c17ba626f133242d1b950003f5ee5286d1380ca56a7a37e9b601862f5033833704d61407a),(4,0x727627427227,0x11bf602dbec0a8c1960049a2286d82f3fce94946b807c9ccc9d7282526beae7d20b365fe02d182),(4,0x247147047927,0x6d8009f7eafa85bc0020f7c9390092a7280db60a9aec1a6b87a19b6daba603e32fb95b602b40fa3a),(4,0x947747647447,0x1b6016bbfb9180010afe6991dc600755d81986946005fbcde230d96f39da1bb72ef54da0a6db20bb00a334f06),(4,0x467267167067,0x23001eeff936d99b6fc21ab040c4293de98400e777be6a01f4e007eb4d6c81da),(4,0x77967767667,0x6db6a6d859dd40d14e3c002affe91199b6e881025edf26dbc5b401cf75fd022),(4,0x677477277177,0xc6601ec5430a13f0013bbd18f30a967000e22ec20db5632d74c1849c1d250095f9404a86fcd42a),(4,0x187087977777,0x1b6dca8d80204b40430be101adb7440bd8048fb50736c003e6f24c3a43d82c100a),(4,0x787687487287,0x231d18004bb3e646005d76f927420c95800722f460df7d1b7cd0713f00058fea11eb218a200833681ea41a061137466),(2,0x987887,0x423564507a0c409ec0132da738a0f898a)]),(3736200,[(4,0x986982981980,0x60f3c7335b47eb473a019b5019ab2634030839f412394b98000c5be29005231e804a0118770c0210023838000751a42),(4,0x967927917907,0x36726be001d75b04c6173007fcf374db6db936c01068de4988fb7d811000c395e088d9b4001f37900a),(4,0x287187087977,0xc07a7c001fad82307a2680b0b2dc00047fe26404d4330001d0f61108c084036806c00dc8fe536df0e51c901ca),(4,0x987887787687,0x7f72000fd97f9418006c3f3616dae00073f7c8400097bd5300e5ad04910fc0f3d1acc021472830dc1d7448f45a)]),(3707528,[(4,0x986982981980,0x1b0006485f4616cae8e50d11c8000cc1fe36cc5f0e3680c858d5cdb46c136e5a0a6d840d19fb011184a4fb9016),(4,0x967927917907,0x6aae86ac4f7c0208ea189860016bfbe1604c53404d01e7f4d18461f235cc1228f58388c0a2a9c85a),(4,0x287187087977,0x13343fba0000438f0660d7a780019cbb0a36fd202e44d41d20d803a6b6f653609da56b4131349802a2e98e),(4,0x987887787687,0x2001e6de446db003d6dfbb646dbe7460000ee7c53051f5d1e10006157e49181ce1800848e8a30c001447da)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g10ok : ∀ e ∈ c10g10, c10valid e = true := c10good c10g10
abbrev c10g11 : List ExplicitEntry := [(3678856,[(4,0x986982981980,0xc24e4b49581777ef19376980a805d429c46de1806a0ae8048d8002099f953727b60e),(4,0x967927917907,0xa0081a6504071df600110fca61f51801d2b4916000009f7e09b025cd340593ace880c91b74919798eda12),(4,0x287187087977,0x59d6501280cd9fa0260810db6dc270b5359ec29360805836a0e91a80619e300014274836db96),(4,0x987887787687,0x1b6c6061ffb0e9b703224d183943236d85e5f27424c13bb80089f466634f1a832)]),(3744392,[(4,0x986982981980,0x36db3581da7edd26d4c36dea23d5b629b623040475f7a32),(4,0x967927917907,0x6c00805fca281b07cfec005a8f2540020b07e98cdac064ad31869de051650fa36dbf641875c2e0005d5a02),(4,0x287187087977,0x11bc185f00033df826988430022703c550ce952f9a9b00be9a138f0bd12886051317a1a),(4,0x987887787687,0xe801026c3d78edee80003bb7d510d92436019c8b7f141ecfc01aa73e830019d8ef6a9b00ddd7b681bef60c0069167aa)]),(3687048,[(4,0x940920910900,0x140162d600097b2801cabee608206002b2fdc837a000ef8fda9800114bf04709b059b7b410000a84faa),(4,0x280180080960,0x1b001708decdb6c5300d4389a0344f459003fd03259800852d11602bfd8001ab9a0b9b604e936ff591ba),(4,0x980880680480,0x1b005ad6a10b6a00008437f245665002815c0002a2fd92600abd6fd36045519fcd3002f0fb736db62e),(4,0x941921911901,0x401d95ee0c332d1c26a0003f9d79ac500005be5fb446cc8506e945f30008bbcd61c2),(4,0x281181081961,0x4300641a83180b15ed826d8004b07b750c58bdec001979fa44004c7c20b4c5fa9f000251fa054d8077173031931cd92),(4,0x981881681481,0x36c00a865f891800dd27f56c00dbfde867fcc029b000dbfd0da025275d409651aae6a46006b8f452),(4,0x942922912902,0x1b2b427c000c1b0834560d2d36dd46c960b4ae9890532800b82b3f90400028bfa7e6ce99e74f0ce7e74e),(4,0x282182082962,0xc90b6081f70be881fe50084838003401a7323a4da865c21a111d40984011c1e41930038e6fd862),(4,0x982882682482,0x506f88c03d1f504443002d6d4080ff78051763ea98470f80047fa09b6a93eb9a042c0b15a52),(4,0x944924914904,0x9801110bf0b6e5cd9495ad00d4136d8057f3df080683c37c90fef60c000fde7b90041ff00054a7472),(4,0x284184084964,0xc32ffe8cb600ae8df348d89355ed14803f0f0004e2fc51830103f469b00c5fa4221b00800428f412),(4,0x984884684484,0xc1b1300301ffd280def407900779e00093df9336c00f907be45036610004bbf62b6c1d84ce741a),(4,0x946926916906,0x86c12fccba13b2dc0b99336c05000943ee9f3019e6a0a104367dfdca7474c8000bd8bf06d9a),(4,0x286186086966,0x4cde668af19001657b4144621cd4e829400045a3fea64c3072673c481f801a35b80130011fb79a),(4,0x986886686486,0x36d92db003f5e425ea18027fc00117680a1e3e00411ffc49b5530003f5ea9b6cc46090d86e401e),(4,0x407207107007,0x1011bc3cc02e5031eec4c000cdad2186ab6800ee2ef526c017d2fece2334dfb9910ea0d998585d8006b9d852),(4,0x17907707607,0xc81d8870563e3ad0536c09bb49fd304a6d05200045efc4c0162bd3dc181e86b63479b8001913b016),(4,0x617417217117,0x8dbe30833c003b0f6e9300e9f4c14000bf56fba50015bef7f0601f536a009860026af6c23fdc26c46458ba83a),(4,0x127027917717,0x1bcb21be36605a600df7da2593a8346660243a0ed012d90d36d86dc76ca02560dea),(4,0x727627427227,0x408646601611ce4194f11e0df63d6db7ecc00f38f436d91012f68a6d8a),(4,0x247147047927,0x1b6c060d9a12236ecdb68cc3bb780139dc800a06dd26d06dac00b147482d9b06),(4,0x947747647447,0x186a3bb7b0076c01a794feb30607b0cc40056d5e09b606d4c9be00229de829171e0127ad0846c81526b621e),(4,0x467267167067,0x101d39d0cd511c00aec3c91860027df83b60022b78b981ac87debe23e63000497c5e0cc36001207e98159170000917426),(4,0x77967767667,0x4481a64dce7000a97a8626d141cd6f432c212d41536d91b6d536d464b0f20c6c0010ffaa),(4,0x677477277177,0x10011befcc8cb702fc000212d25431cb6001d09a698422ef23a1d36d80c0226e8804a1d3cfa186000c474b6),(4,0x187087977777,0x1a78200983540749b0010d3c8d801b67b742814036dc2236cd2001028faa),(4,0x787687487287,0x6b778c20836c000c83d933d380615746a08004786eb07b1597ed91811a7b348e97506620094677daa),(2,0x987887,0x436dc26099a249ba8022006aa3982)]),(3752584,[(4,0x940920910900,0x36d83861dd0ec8001837aa602b2f0078151ead0010aaef6ee50c6ecaf906c90d559f30002aa61032992bfac002bb6102a75d6d00a),(4,0x280180080960,0x31515180075a7a5391b744ccb47e133f80bdbbef53600a38bf9181ff3840e19b006c6da0e6a1b00033adf0e),(4,0x980880680480,0x6d83db31dd006d93faaa69bfcd9009a512f61c410d1ca6db776d826e8f000113f6093600e3ce7f1b61dbbbed92),(4,0x941921911901,0xc1b96db7ecdb56436c00c9d7926c01018c7ab6d14c005f3983348b6f00179f21c46001387ba),(4,0x281181081961,0x4681559fa51b00463a638341d400325967b918064dedaa6c02da97b2c81462cbe868c32ee8c0008ffcdc8a81967402),(4,0x981881681481,0xa18067dbbe1c8dc27b3c04c3a5128cc206d5c21837da17d20c5343d800442fa21229cd81f3e1002),(4,0x942922912902,0x367effed1e1b3408b25006c08b03a3b5b6ed603de3c0005e7840ce6038bf44a8db62e0d6ba32),(4,0x282182082962,0xd90dbc49fa0c820f3f00021d7eccd8005f4bd8d80e1e580002d6cc227801fe23fe6d88d800b5bd926dabd0302d809a3a),(4,0x982882682482,0x1b7c6c00dfbdfa61733500040d821000b453f5c03605ed53602d61ef1d80977801596c02),(4,0x944924914904,0x2000554f130216ea7830679a3001b77bf86db40c2ebfa426c6ab4f37201427fec110db6e0d801b4ec0a),(4,0x284184084964,0x4001823e1b6c9c445a37060c312c0003a5d0911808ddcf910cbcc18b91b810d93bf468596cc182),(4,0x984884684484,0xd80503a626f936d80038ef9a4842cfc80000647e622678026a740b108ca9e746e51763a802),(4,0x946926916906,0x4015b34427d2c032ad841cf0800bc8bd91b002f86881acd8051ec00145fb26dbc61002012c00028dd390460fb36),(4,0x286186086966,0x98008a6de0b608cc4e4182207d800c25c8632cf8600203e43930c64fe000149f8b069e4f6d998203d1d246000350f86),(4,0x986886686486,0xdb44017776b05a9060944bce5cde7cf12606d92f1e5d193603cef64706d8a),(4,0x407207107007,0x120a0d1c005d5b0c9b66e80917dc0fdad1b56219420c3810c1561407a6c0f9f8e000768d40cc688bbf000ae7840ee),(4,0x17907707607,0x30a1d9b6c136c0008fcf891ba72130e6a618011dff24c0572c0127643661001656e806),(4,0x617417217117,0x287efef448b5b801a733fe736c0016cf8a9835ae3505500098fd5461662b841ac23e7000813ef85836db2),(4,0x127027917717,0x46f1c10f1e001177e22418c00813080d6a0000b3ff130944e00362ea084cd180cdfd8007a1e400d892c6f20ae),(4,0x727627427227,0x6013c7a04800a5350149b70a08e9700173762518005fbb49230007e97b44c4304d870e19800045da32),(4,0x247147047927,0x2085e1ced6caaf95682e5be8e60626251d66c4a60f0bc8598967e0038fd1511b686c00727a813e),(4,0x947747647447,0x306d9260c177e98001105a0a500c05486dbb369c561c87a283000518f16989afae000883e92b6c027acf9a),(4,0x467267167067,0x1b28fd3ba201a2187ba931d814d958bb36048159c6001abbe8442cd348013601de08f14996b58e00072de96b010b0fdfa),(4,0x77967767667,0x20600a65d41047ca86db1b857af7581e26cc4cb7462d8002c90f1680b97c82d60362f303a),(4,0x677477277177,0x379e01a8ec73b00215be49436c0006e0fd1a0fc80c005accd21990863ff50864629b005cbb1861b86),(4,0x187087977777,0x283015c5cc0e237ccdb6a23749b6c06675745203e6ca06ccd80421b3f7142680300fbb026),(4,0x787687487287,0x284f3688a062c0bd75086a18050eda72006846080ca600170ff6621ea6db74fb6c0015778a),(2,0x987887,0x1823c8f8000d56fa2308348fee936c53867c01565a4a)]),(3818120,[(4,0x940920910900,0xd831fbda32c0a321d85aa0684dd004dbb303ecf001343e4060400584f3d4c31094d6f3ed0282000c2fa4a),(4,0x280180080960,0x6db6da24046679b26c017ee10101fef6df26d801197f6a1f0f90d5cc0f80e86044021affa812),(4,0x980880680480,0x2189816cbeaf04db04d7d4d2930107a1a8126d1442cb6c10c180003aaf14db6a603e861022),(4,0x941921911901,0x1bb00c01735a138565ed8a46d26542390e5677e004799f8c60804b847b0825ed81b4e8e510d9a6c037d197fa),(4,0x281181081961,0xd8024be000515d00984e617a0398409edc18149e0042d8201382f3f006719a399e34bc00739bdd880aa376304b8043cf380007c9a12),(4,0x981881681481,0x287eb0009751ff24c5640d8a7a7f009eac000530d01481283f20c96c0023afc19a5b80008827b26dd2),(4,0x942922912902,0x1b6c88005ccfab3605e536868953d81bdd2f900b50db43c6c21b00049b3434d800f137f9106e801655e504a),(4,0x282182082962,0x2006bcf6cc8020fec0b4205ed00001547d08604e7fb60b6c51e9f4051807f4e60966c09b93eed6daa),(4,0x982882682482,0x18360006bffbbb099b2000042efb260fb5edb6365507346eb6c00050bfa1b004bbd608646c198302145bdb2),(4,0x944924914904,0x200060e3dab6dc3f8c001d0e78b15b3d0a444fedb6eb6db0448109c2d28a1a2),(4,0x284184084964,0x405e370000425f480058afa49b336212c2650491003fce80026e4d144001597822836cc6000110ffa),(4,0x984884684484,0x891f5e62c002fefe236e9a39b603b33509517cbb004919a8608db3446da1183b89a52),(4,0x946926916906,0x8d80004b1fc6081ff6c911800a037a89f7ec3ab65ec2b880e401733ce52210981f60ccdb0000493e6e),(4,0x286186086966,0x3009ad800306d8337835b470000d9b601e6d806b75a22430c48abb0449ca6c0b0e980011efa6a50031ace8a6dfa),(4,0x986886686486,0x8c00a37f89795807eb40536d03002217c000d47c930101f21c0436d853984ea0c9b026526d43ce2a4f93a1a),(4,0x407207107007,0x9000b38f44adb028aa5d09f30036cbd83db94d8014c7282123fe60ccbef3cdaad8085bdca),(4,0x17907707607,0x2300227f64081a01c9d9a6a10f992f64003a8c2074600003a1fd88f53600fc8afd1605e23497e),(4,0x617417217117,0x188d3d860b6db34db43b5d1c08028e6988d25f8003fa6fe2407f326d06f940ebd5b0db36),(4,0x127027917717,0xb039a1b6c10d018092ba811a7cc43b0b1fe807c5039ba40000fef8187e30d11e),(4,0x727627427227,0xa9f90dcbb603c29a3b4113e8000463f46c01ba7c819141d8c13b440065dc20f404421f906a),(4,0x247147047927,0x46d442d23a088603010fe40ac4018bf43b61bc60131e9893c0859b6c2887315f10eb28118a0d9101468da81a),(4,0x947747647447,0x4600cbe7b5250f2829ca1fd0284364c5b6e80006d9e48a003035ea1e4fac80259da2a9b310da04e856e1012),(4,0x467267167067,0x286c0351c3d0c004dcf8408980d3a7b04606d1c00903a198c300010b7ca218016ec5f69b00058feed5021bff21c2),(4,0x77967767667,0x60b23ef5105056400461f6d99000e8fed1e2b9b300001d1ff0a0d98566c003026faa41802a0b50d6),(4,0x677477277177,0xa080609eac00959fa0c446ddfa0d800259df89b60006dffee619b9b2fbd8ad18c0445c802),(4,0x187087977777,0x2602681800207db14b6dbc5b633d8b000eb4d8678717f6c99b6cd601452760688cb06200aa4f6f9e),(4,0x787687487287,0x7edccb0502070517638408cc60d988006f2c00030bd2598059b6d00ac360b689b4e4c11a7d81230000f1efd6),(2,0x987887,0xa1bf66608e625e689b81b61d9a2adb5ad63a336)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g11ok : ∀ e ∈ c10g11, c10valid e = true := c10good c10g11
abbrev c10g12 : List ExplicitEntry := [(3703944,[(4,0x986982981980,0x46c536b7b0c21a60881890c00a99f418d33ad330038af34662001080bf59193b110721a1b68f35d8002383a42),(4,0x967927917907,0x980b477dd0a06f5987a7003adea186db019d93a09360028df60a320e6bd19a231201197c00249c792),(4,0x287187087977,0x1362b69e813474d8150bdba1bfe398a4600f47d1960a446000b575034a800e7dcc0dc8c009a3c80a),(4,0x987887787687,0x1b6caf86680001b7bc510001369e2e4e3da34246ee8000258f066db609af02b4c4c00713fc4d825073d0f686c6bcf561032)]),(3675272,[(4,0x986982981980,0x187f35fd9b6db002cac20066dd2a002b4fa13040db05bb727a734372900b936392832036),(4,0x967927917907,0x6db6a83ed7b0a9b6c1e2295ec2130aabdc1e6d866a73a304db606cb56986dc2),(4,0x287187087977,0x322ff68e5613bee0049e5a80b112790fd160d4db70480061c10ff4c71935030e13081fa),(4,0x987887787687,0x4c00263fc0b3350949b626dab316f4362c3eee40011183e098055a6d8b6a6c79b56)]),(3740808,[(4,0x986982981980,0x4837361aeaf001a81f4f4c0b5d5edf1b6c2640f5a833320a6743b0c307d1d86e9a043ed386039b058dc008d3486),(4,0x967927917907,0xcc49158f540373991f2ae0009c3d4019979d60049f5e431acd67b0c6d8ad857a67478400e4068ae),(4,0x287187087977,0x284a019814c7dbe4c39b306c44207bf0668a9b06bdef3020903055c73414e4fa5b0020476a0a6dbbe),(4,0x987887787687,0x11b7ce86f512c1806e3d400200019b5ecf36db41d56800b54c7d1140c1b838005bfa0310c00015dfba)]),(3712136,[(4,0x986982981980,0x28015f7c0000887fcd8006feff936d987cde003617d2401e6d2f258300afae7fbe655bef200001a778b30de2),(4,0x967927917907,0x10d8a00109f21a8e81260d8de00184bbfd918453003e57bf4d808e9d0820097c3800052fa1a),(4,0x287187087977,0xd82f377ea0a60cd8d6035360a6d39e884d833898016001ab2e833640d98e2ac024773a502d26d1da),(4,0x987887787687,0x6d99c2396edb109b6f4530d2d300f6ec001287413600548fe89b021c6ca0530451f422)]),(3720328,[(4,0x940920910900,0x133edb380041ffa21c80145d8fc32c3cf2f0008b5f4720007bff966d877593e84084fd83c4135c8524040c8d813a12ec12),(4,0x280180080960,0x400859800164ea1a6d2bf9ad1d360cdacc1c9424252418462a7b044185be6102a9b028a677429b2822),(4,0x980880680480,0x1fa5e00524e42986ada8364c481d94026c0546ded5236d52080002c0f3480f8cfd0593663b8d67416),(4,0x941921911901,0x14651bff600c0a73f4649b000366f46e16029d0930d8f5e02d3cc013fb61926e44010435006),(4,0x281181081961,0x1801897ed019b0042d3f2a60202da6bb076ac86d96c0e42a96a5a0a801feba132677c51b066d82),(4,0x981881681481,0xb06c0149e8cd1800715df14d190ebfe720a24fbc0210fdbb621b4103db0db26d8b436db2),(4,0x942922912902,0x378dc6dc00130741044145d8eb0238a0d9a86cca0d8110df6904604054db72032d78008bb7b2),(4,0x282182082962,0x146f8039ae90cd854f3b08119843b16986db144500eeafc20535329e0029fed04a6dfa4dfa),(4,0x982882682482,0x1b02ded3501486d8b167f0106eb002d8019edb1ca0056f76830da8f446c868000593fa2),(4,0x944924914904,0xdb60d7cd49066cced019b6db0a0da330510c00469d0c56d83bedfa0220fe8043764f1131ea0860e2746703b08e),(4,0x284184084964,0x400007fbc544e7a149b6e8d05009156b00012e30000d77e8c0403e10239b023856100b007877a62),(4,0x984884684484,0x26db07e836d510a0ed18001457c22001f4f45241b1ac293a2b360a32bcc96a6ab7c00096afea),(4,0x946926916906,0x86412d27df3506001ed7c24eb8203d80002e2783d376984410c000fc68f0d900a2c0cd3136db0600002b678a),(4,0x286186086966,0x182fb9686230032fa7aa10cdcbca2c007a86c0a203d94fb62b6db669b6cc9b2),(4,0x986886686486,0x365076c14f8fa0b27052aacb4330043fa85a46d9c916e826db74c558cd429d0d8a),(4,0x407207107007,0x1b6c000a97ea8007d7bda3ccfa0de007755fe0a046a83a5600eab4d7b600d34fa0b4218b6c2f70f90b6),(4,0x17907707607,0x1349a32563f0001ba7c510d91102e8f9280234e7610c109e7c82adb007fff4284ffec14261d846),(4,0x617417217117,0x481de6463990c00761a03361962f0006fdf20846db9508214c006327d18db009a35be0f28304829c000d9bd8736004457ba),(4,0x127027917717,0x302fc2b50b361215dc813a0590ff746d8002fe7f14d81f1cfb16c037dd8066db60001913c080d5230002c37476),(4,0x727627427227,0xd82a7e8a4c06a7ec1136d92c2285e0010af7d998644d1190808947d84054b501230519a742a),(4,0x247147047927,0x13600129ef3206ff1d04991f1b6c130017cbfe9b0081b3a3a6d910c087d600069da1a),(4,0x947747647447,0x201bbac001433d114000fda7d93056d6002deeb011b6ecdc481fb5066c000fd79b9026b0e58169804afd1b2),(4,0x467267167067,0x60d2be1049a0daa6dfa1492f43a62106e71fa03300263f00211078ba0e23e003e93a30c084fdca),(4,0x77967767667,0x62df6ecf1da6d80070a7082d08c7a25012bfdba663174c00680d0c8c02327ec130560f0009d7ff2dbb6),(4,0x677477277177,0x2009f8e8a98a0666c00c3bfb261869be107adb646048a1800187da0a4c003ae77aa46d82),(4,0x187087977777,0x189b5600630d0c38fd86c99844df006d73ac141a16800e9493e18bfb809fb447204e7564394d9c288d92),(4,0x787687487287,0x4468d87a289b66f36c26437de42461f3200893a01d0db66a6da1b6dba),(2,0x987887,0x28096fd43046dbf4da0329d1c2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g12ok : ∀ e ∈ c10g12, c10valid e = true := c10good c10g12
abbrev c10g13 : List ExplicitEntry := [(3671688,[(4,0x930920910900,0x46dbe7b0c56e41833233138be709b267e81b0830c1311eb9fac07c8bc812),(4,0x280180080960,0x1b232c06e67f68e302e5fe428c2cade000ed7fab36000bb7e2db00c3ada80304ffc027ebb3d8d01d1b86),(4,0x980880680380,0x60c7fdc818df798007c5fd92407bba58803c51ef747fed180006a3f6982166003fd983066c8d82472f66e),(4,0x931921911901,0xdb60006817f1b012068cc9b65b601cde880898aa21f70a800c060be13133cb001e2ba01b0014b2782),(4,0x281181081961,0xc0362d1991b4e0076ad0510d990001a3fdd8c11803c85d089b6fc80b93c00419d83a),(4,0x981881681381,0x211f88d9a4836050003af7d936c1383ed43d46a7012bf80012ab4a64cb0a0b8000e3f4336daa),(4,0x932922912902,0x60289796072d802077fa3a00d13d08200099bdd3123df94102c0d8b64e1fec00002eaf5102225c00fd9720ee),(4,0x282182082962,0x8da00b127bec3a4610631750e460db43033c3cfd53008024f3596dc78000896f846c590089f5c829b02943d82),(4,0x982882682382,0x36c02eb11e8b6db3d53b7a312824359800664ff3fc731700463a8199864db741a17a3000532fe2),(4,0x933923913903,0xc4d043aba3b2679ef4fa02661c3e8d8014497a250602ef758000aef434c00d4fd842d80953e866d80124f41a),(4,0x283183083963,0x48264c8316a3149f7d43cf3be9b609230017c9f8306d9a4d8002197e0a360a692ce826),(4,0x983883683383,0x565810b736c6366b801313904489d690a1e2d788d09cd8001fdf65b6ddc807eded88450c3e9d2b8603a),(4,0x936926916906,0x1200ef9e0007fbd9a49b9b79e33161ce626d52136b4073602c0ff42b6c0146350a410301051840a6d83307da32),(4,0x286186086966,0xc0b03906e0a0d800aebf042d3e62b04c93d1c94002361bd920a099b48084003277a3a),(4,0x986886686386,0x6db6dc886da330085f9fc21bde361a26ca7def5076db669400880e0004c9ea18cf879c2),(4,0x307207107007,0x121401476ce853170e1e40d1c816813a48a0040166d80021ff7ab0146bed1211cf250da05745fed1aa),(4,0x17907707607,0x34f2e6c30c021e9a1a23001837e1180706682cc0249e80118115713dd36003f1efd218009337aa),(4,0x617317217117,0x281400209aa60ec3f6a4dd260b16dfa36e9000221bf8e9800793782c7c38ec1ba),(4,0x127027917717,0x30833ec000d5df9bd801caf1402715cd807ebcde0b1f8004837924104d1c09f9c874986000786f2306827466),(4,0x727627327227,0x131dc081f600048ed28d80a7b747a4e0303dd7b4d5004f5d42942964c00603d3c7a4350689b31f03865068a0c00484df66),(4,0x237137037927,0x203fcdb41ac018af344506f146c18851d1ee43014a01c8524d8a08182),(4,0x937737637337,0xc173fb6e4db6c9080b6a02db00032df966db6f0db94db00524df279b22002),(4,0x367267167067,0x1807bde82abbc809d15bdeb26002273c9431fa7f2e100a6c001625f290db6c55070b3692eaba87a),(4,0x77967767667,0x362c230990ddf2d6b801fc15e23e7d86d12400412ce986cdfb71d84b4db15b4616cfde74e),(4,0x677377277177,0x36d81207d460f90441fafb6e14038c47452db2359ac001543a3a6c9a61da95a3611f2),(4,0x187087977777,0x1b600ee6f4008db24d8007e3d4906dd232200380059974036c5c8c8c60095fa12),(4,0x787687387287,0x11d1cd936c04afc88024c40cbe808dbe4c020238623cb840691801ed5fb31604a),(2,0x987887,0x50017ee6fdde7b1061ebb444d810324de8603c4e6f66)]),(3737224,[(4,0x930920910900,0x103daf6000688fc843d698055d742280003daf57301949b126c004fcfe2c4010e97608b60251e856),(4,0x280180080960,0x200e5afb0726dfa9b55b0051a1f8a323e00c8dd04e620fedfd0323e51d0000c9de24dca),(4,0x980880680380,0x2f0fb600d0cbdc84980882c001fb3a1d2c7c8004037ff061b7aa608f55f0000679eac410f6ed8845601c8f411c818db0d6016),(4,0x931921911901,0x62b81b98981573b002cf9e86712cfd429ae3780414d894c007ebd80bdf6d03948db636838e9740a),(4,0x281181081961,0x6047468c0d8002a8f27360904bd79a61b62a6e0f4d281cc9304e3f0001307a8c3003da5fa2),(4,0x981881681381,0x46c8d804c39bc50800200dfa3618241ba1991a5e092a74c7b0172f437ae6c001503da0b3fcdb2),(4,0x932922912902,0xdb6e9f886c1128f3709b21fb0815310e8218006903cdcd80131f40a801a164376),(4,0x282182082962,0x10dfb6dc246cc4db79051183b597a2dcd803dc7a34c88ca0db0060947bb200a63c872),(4,0x982882682382,0xb1b90db736d9b486caff08db166e05895ba0dc906000457f8086006a7e81661b29e0000be7d96db2),(4,0x933923913903,0x501689da35583703800853ea148a50d1e260db3222e6003b6ff6cb0224fce5369421750232c0ee),(4,0x283183083963,0x50053af6ddb06d8b36c063672043eb68c00384f6f1104736c34190f42a6011ebdb036c2082ee896),(4,0x983883683383,0x8db33630ac5db0159b0035c7e1c7c13003b0f20e91b000a7f7cd6c02afb4e620009bbfe0c0046037ca),(4,0x936926916906,0x1b001c3de6363790c9242de9e2c203360f327000427a0a2e25c802c00eb1a5a6c000851f276d92),(4,0x286186086966,0x848136f62f729a68acc0460fb810c00131f821b7e86981481f601c802297e82605b532fda),(4,0x986886686386,0x4366f96a0e846c01f19d854577a006a7d00c331350ff464c40a0e00041ba840477d110c5b8094fc873d81d23a02),(4,0x307207107007,0xc682dc8395b6edf2860f09e3a39b00250f8330a39c0000babcd6dba4600113af706084539066),(4,0x17907707607,0x139834256e8e6181bc87c9805ddec0974643d4c26b5c0020cc86061911f002258e92c080c000dbfe99aab21412),(4,0x617317217117,0x46c84048b56435446dd29b6295f9b800859a5b6c000cf1e4c46d9ac259da22),(4,0x127027917717,0xe139e330011327b336430cbfd1746086c11865208538200a3060003f0f3621800d607f17bfcd8a),(4,0x727627327227,0x1300b7e2fe26005541fe48dd480035634d63837a6099f61a36d801657b15b155643a1ea),(4,0x237137037927,0xc0b6cfb8303990d021fe98b0a1e000d4ce8860c4ec00449983c64285290482a6c0327def702000eeabf9a),(4,0x937737637337,0xa00daf5d0aec0a35d41150d8000599e440080f50e660c0a3623e6bd85446e0da8cd317a22),(4,0x367267167067,0x634c1e60f10029a21f3507274f60004c53e16db0620051a3a38ed3e4112836e1401936e000e13d876),(4,0x77967767667,0x58003abbd41446c91180054bf73136de005f57c136d9086db3a11c1c680b36060c617d2),(4,0x677377277177,0xa0414664c00431fd052dfd08048d2ba6a601d874c30816347c000617a0b086cc74e1b40291f346bee160e864c4b803c1f336),(4,0x187087977777,0x10c6592688c20615838650725000ccbb03484553006601ac06c8dbb34000c59bec66178747a),(4,0x787687387287,0xc3d3b7460c1b991d8d7b08099000443e21ed7001bf57c13007f7f629831c7ee136001473d89b60071b1f16),(2,0x987887,0x136008601fb10056c97fb4c81bc30131e84e)]),(3708552,[(4,0x930920910900,0x8d39da86030f4696f11b5368b1a3581936c19e51ee4016c119ba2b305b6e43f149fed82),(4,0x280180080960,0x42351cdc1b05ed9a4a608147401114e555a822600552fc4dba421b6647ee),(4,0x980880680380,0x26c04707a1d361b931e80a6f06107ccfb280530f73e4301000449f294006ac98000c47443601e7ce100be),(4,0x931921911901,0xa183436f373b4804255cc1c212b87a02400016afd086d61886a27800893f87a6e6daa),(4,0x281181081961,0x86dc980a73df689436004a7c000288f26887be5f7a9b031b82fb52002777c9e600267fc7c1ee7c004c1a7a),(4,0x981881681381,0x1410c4b392d1d160326d8014bf413c801ea7081d304ac3d0a468c8998da126c02e7e8b580a0ff412),(4,0x932922912902,0x6c0b6a58000dbda1bb6c9880451fbb100206fd01e627b8b906e6c02ccfa0265407740dd2),(4,0x282182082962,0x328584009f6e8c4c20b5d4296d80844fb62e081b000b57ccc2f93ec293823ec3a52b0118a),(4,0x982882682382,0xdb671f5974743066908744e6a302086226909b0f51fb4460f47e005aa78336005a3dc1cdb62e),(4,0x933923913903,0x6c013874fe5b25a40735f001387aa41b1a43d83425c6011573650c00685e406a82077124c2081759600f43a42),(4,0x283183083963,0x168f401a7377836c0047fe6a07e39bd207e008669f6cf30c98e4344c28c7d25416afa0d84997002aa65042),(4,0x983883683383,0x46018a5c205646f12616ddb1d34445601dce869825a3434a0604ae750054303293501613d5a84a),(4,0x936926916906,0xdb230041e7218a010d7f744dc2204163280c9841237b45436c003f1e230003d0ff2),(4,0x286186086966,0x4414762c2054d82612d74476d801c4ec6221b6cd64021947d4398e0417d80c206edc1b6c40b0fba02),(4,0x986886686386,0xa0115bec0d90d3648e97b425ba030d0e350244360097bda13b3414c1e37372360c590fa52),(4,0x307207107007,0xdb0524211000b97de183f2f476980a13e808106f80fe233e4e29be8002b46f1360215f90a6),(4,0x17907707607,0xa007e05d084e8057ef5b16981f6786058c1b6dc336012a7b78905002098f0083360821b06f9ceec0a),(4,0x617317217117,0x8011e7a32781cbcdd00c98a8c0080ffd66413327e000425a8536db46c3f668e5e13edd87a),(4,0x127027917717,0x9b6db983a56a06886c2f4c0f6395067d9c8e92e23a281fa0de43dd43d043a010387bc0013878a),(4,0x727627327227,0x205381a43b1d6768c944660c01d3dbd166140771073a66db03097de8e607cd90cd2003f1d105c9ec0000fd7ea),(4,0x237137037927,0x4043cfcdddb6d9a605b686a1c60413f903d10d804bcbd82160f5370364fb992302ec4a),(4,0x937737637337,0x60184f3ead182681ede271af98298004c7e4c46f8dab11b9038c9801142d816),(4,0x367267167067,0xdb6046c000ff7e26057078400edec0aa59fa426475862a1fb6088c59b002311fda),(4,0x77967767667,0x4419e83f4032c04a600a4f9808da00f55fea08c71fb80167f374a83fcc161087a42401d5fb686db60e),(4,0x677377277177,0x3009d9ec48db6a939fa368b0251d1d34c04d5bd04db363d45e00e657a1cd81ecbf6ae),(4,0x187087977777,0x60856815e846db64c8c19a3f7c60113ed01a2000043ff8db87e60ddd3a008de2),(4,0x787687387287,0x803fba39b0049c72029b0834e42db30d13506218a506ec28d70064da6a),(2,0x987887,0x7bd299d429d98746815a1b40c2f69a22)]),(3774088,[(4,0x930920910900,0x4c003fa7e887d6900b918faed840861199c004a4d1d18002947fa9c000443fa91eb983e2b0c20e501da7a32),(4,0x280180080960,0x740aa28198226c006befdb03fcc0fcf743f36da2180012b1fd0c3067fb4c621b000a81e26c0087fd82),(4,0x980880680380,0x1b6001aefda6c16337d0d50025797f7a6c01104f04d20d8e232a36d40930c3b67003fa643b628001032e856),(4,0x931921911901,0x208d48c2dfccd8b49b04db191b1fa2dc4600d3b425007f730629b581e31383a0c4c4f2036),(4,0x281181081961,0x8dabc8c0373de80540040e7b95b096935b11c400ff0800edb00099f905668208823a1d90bf46cc2034ed10db36),(4,0x981881681381,0x28631f739a118614d77d926ca00326e8010b76c7a80dffe0024d57908c8bd17dd874d4ecf80097ed28db0001a8fb2),(4,0x932922912902,0x83c9390c514092615fa4fe844dbe79b45a2974536db240da754091a86c3000362f26),(4,0x282182082962,0x1b00ef0c000b4fa08d378ce3f2d6c000827a60a06c001c2de0983353c000bcff0e0db008527b36a180344fbb43afb5006),(4,0x982882682382,0x6c1bde745030c68e9c434f5942d26000c0fc5506170fe80000a63e8e960f4c05dbd802),(4,0x933923913903,0xc80004faf46d83661ecd36c37fcdd0dec0578f60f9b01c9980032d6a126e072b4ee8266c02c8fbb11da),(4,0x283183083963,0x5008190be5d1aa306da0080d8a6120f5a81aa07202f45a0ee7c8016b771c01f1cf4831e),(4,0x983883683383,0xdbd36d012843d093098eec000805b1cb06007f78000c0f434c3d11d3d61d2fb55b014b1e92b6d92),(4,0x936926916906,0x1c4e016af44ac19ad600078ba81b232201f48819d1e10d19026c02c8ba3d436db14411c983137c000533f46),(4,0x286186086966,0x36d907a2700072fbe1984c1f80049afdcc8694bda32683f90000bca7ea54004afd111823456),(4,0x986886686386,0x3099cda8218866f3005fd5ed4db011b76d425c74d60120f000209e8c400d63e82ac023eec0069a68a615a0ed022),(4,0x307207107007,0x4600e2efff94131633ed1302e26e7ec808150c1843573a11b6d8b10d8d45b1a390673040db16),(4,0x17907707607,0x23bf436d0d9359b6000eabede9b68da0d36e6d8000a07cd3484ae00361e102ac3c6f600084378a),(4,0x617317217117,0x1b003b59fa6183bfffec19b008861fe790dda6c5f63a8355b6d5100547f800096bee60563f8000a2f416),(4,0x127027917717,0x4d8137dcd3c8002047ed9360f50fc0002d9d016014cf68159c517a7909110003ae34e6a0206eea0c5370e),(4,0x727627327227,0x60375be806c00c1e1ed19899bd4396db074db136dc3361c164c20a5b016381fe2e),(4,0x237137037927,0x147b9b6db36db14db609c7f3a02535008a2a69c6d82db60cfe0d29431907b800371f41a),(4,0x937737637337,0x600517eed6db24d81112d00c52806849401953690642188bfd07642d1a3a1d2805e5e86d8a),(4,0x367267167067,0x40005f8789000e8df34db0a9b8fa0c8db000b157f9183720c8ca1394800bbbfb36a3de),(4,0x77967767667,0x113ec0064c7dcb6c5c1ce609480b0175dae600671e8acdb58528cbbb67dd1550db00018bfd88c003a5f56),(4,0x677377277177,0x23201902be8d360582da83a20101a88033dd1d152010c1a80909711f39b78e5000820ff9a),(4,0x187087977777,0x6db352167314d07060599ed1500158fef5b6cda4198ad7b44118736843a62),(4,0x787687387287,0x360008d3dcd18fd3505a3a4e16001837bb300c95a878600f95f90c98903801b9bbfc9f7721b96),(2,0x987887,0x25005070adc83b0a9b6e0a0c001427c2)]),(3679880,[(4,0x930920910900,0x1b2bc6af6adb6f93640240a04cdb4736dba6d80040fed8c0a5fd92),(4,0x280180080960,0x3607083db9835b73ed996001f9dd10b6dbb3058c1e98236e1118047c750c1192),(4,0x980880680380,0xd0648aa9a81b6c002383fe984df868e2b5598324492f2136be51a869b027a0682d1421f8b03e00b1ed2016),(4,0x931921911901,0x186e4db03422e89440028af68478afbae8cc2180c5772082c0c12446fa3a106e800cd5efe16d8002d3fd6),(4,0x281181081961,0x4afd1b24db9662f08e8aa41b2404f5c86665db5e4346805f27428cb2698e),(4,0x981881681381,0x141fd19bb6c00fb3d4251854da0b5b60002a5fa3f9e67d7580016a9a210039d77fd7305b2e646db2),(4,0x932922912902,0x13f66008e18000527a0286df326c5236008095e28436cc6010f1a1d04a069ff000a7ebd56167ec5a),(4,0x282182082962,0x4d536ce0e00332750a661f24fd0124e2f0065ad2d0c19050c3e4d801146bd96c037ccf42a),(4,0x982882682382,0x400a415fd851170001f67c534d4280031bf00027d69af6385fc842860e43624737520d82),(4,0x933923913903,0x2cd30130bc81c200040fec50301b84d8269d90c79112e9224af80510f62904f9b21ae7200118e96e),(4,0x283183083963,0x1b00b15ea02adb7c8436e8d46b36dba36db393b541b002aeca036),(4,0x983883683383,0x130195ba2243003443f13600d65bdd6d1ee1f760110d8008b6efb6d9ebe1d87a8a002d98ea0a203040f47a),(4,0x936926916906,0x2e8c8686db15b003c0fda2c366e6c0e1074088d926cb06196b74003771f06),(4,0x286186086966,0x10d1829201ca02186fd2174e008796c406f2f2074d802e6fa591b56015a5d05350867b44d1d2),(4,0x986886686386,0x64c69b000254f169007f7615b6c12321cd464e86b087fdb7088019b16c09000e9ba83a),(4,0x307207107007,0x50db0e51adb081581bd7ec19b600757ede1805add08cc03f4bde2db00be768112323242ee0006b8fc2),(4,0x17907707607,0xda02eff4d15581b68f36c001157e9b2394b9d22a13a61b7a900bc5dd04a04087a32),(4,0x617317217117,0x61147cf936d5300911f66940db14c50120c10bd8a4600935a8511b00b9ba22),(4,0x127027917717,0x1b47552ca0c2803cdbd41d5003d13000545d836603c0737a3064b473f5b60017efb26041be0000b27c50095ff70e),(4,0x727627327227,0x60d4ee004067a3932aca06c9b000210be1402cdb000eb1a53480020a7aa6c111902c9c00300f4564d4f034bf7432),(4,0x237137037927,0x1297840edf837a9a3362d5e8a601debe824981d329b4450c112f9b0c9b0057079009b0010597da),(4,0x937737637337,0xdd3c800191fb16903015a7c000dbf424d4026c001837ab309fb21c9b1d578dd04c727b0d80c0a),(4,0x367267167067,0x30a7be00a66fe043600502df35002387b73613a45e806200685840ac805d06c3a461bb50c01ae3bf4d6),(4,0x77967767667,0x86c038213ff213e5f993180009ecfd0db00a3a9a026c01dcea1e6d58c181e9b4726c018f6b04a),(4,0x677377277177,0x287e4366cc00607f6843636d9b4345f4111b7a9b6440163dd832),(4,0x187087977777,0xc08ddb0f1b03e4efbc4c814c501b36c0118cfd08d130012f7b26456),(4,0x787687387287,0xdbc76c88f16c3cecdb6cdcc8210e9996439aa018a6190e1e),(2,0x987887,0x3600419e401604aaf70918018e1fc30394d8007576c22)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g13ok : ∀ e ∈ c10g13, c10valid e = true := c10good c10g13
abbrev c10g14 : List ExplicitEntry := [(3745416,[(4,0x930920910900,0x4ecc87a11d7ec006517b04c020de410db56a1b6ed8056b2f65b0004c1ee8253fb0002377b2),(4,0x280180080960,0x1876600e4be400e3093012fda820d3c74000087ff5283013fcda822d85ca8e83669c180c1c7b26),(4,0x980880680380,0xa00156bedd2404ffed05336c00278f99b6efd37c30002e67b3087a40b1900025ccfb2),(4,0x931921911901,0x2004e1e4002027f07b443d6e4373079b3e7ccd82387b62b0733dec91773e80001967c8906dca),(4,0x281181081961,0x20456f6d5b6debe50908484221f2bf6013309de009b2fd1a42e6e6e131de5e7650001ddbd92),(4,0x981881681381,0x30713a3a6d8084427924c37b3dea1c608ce3e406c46db64d82520b3b0a4c40bd694a4182),(4,0x932922912902,0x14205bc5f00011769ae3d13478901346fb742f1cc0153f0000db34973180000a61e04033ff6d174023f3802cdba113601809ff6ee),(4,0x282182082962,0x1b6000c3ff03606bd6d1d5044178026af507504cef7000069de294ee601f6dd875c0961176c0766c11717f5094c01400e98e),(4,0x982882682382,0x60455ec120c01beffdb26853b03f8b80070e32805e609858011a694a0106fe8e92065f8c4fee0c121d800e57ba032),(4,0x933923913903,0x1b00fa7d8b601669eed91b6718851f47540980ce6cc112780241b7024c182447fd02db6ce),(4,0x283183083963,0x60903635a8c09a70790046a3a0035f7e434c1097206cdb6f16d800577edfa6d91801f3f45a),(4,0x983883683383,0xdb000a8c3c85e7edb04db6dc8c957e8741264faf80180fb00761151e78886016df000443a398595d862),(4,0x936926916906,0x6d80cd8cff98d3ff80073ef95437ed82229761894003914f814014b78008a5a2a6cb0288004477f8a),(4,0x286186086966,0x14264011342cf348e098017a06db423d600e027c80b40ba8e0048834d736db33140e982a35c8fb043fbe00fdb416),(4,0x986886686386,0x184833982c70338010f1a229842b7c002d43c822001eefd33162a3ce090003a4770e4a0c011779058b80e00f5bc852),(4,0x307207107007,0x30061e9f68c50366a1e4bc20a5b022ff7bf520c017c3d9120c0309e7c1c9028399182),(4,0x17907707607,0x824519f66b68064a0304065a10c5f1c2056da9a1068e13039efc000517a5a9919bce541851fd98c0800041a7fbe),(4,0x617317217117,0x183016c65ff5b6c21b87f20779b438f1ce8402d0c00419a36019014bffb430acfa36ce6d80b8463d89b6daa),(4,0x127027917717,0x101f200136deccd8256c744323a0b7887d24d805252fb548c04fbd0d6c84b1b9d18886c0579ba356d92),(4,0x727627327227,0x280c64df20026da32306073d416964027003282130727e0004c4f3101d497fb24a1800e7dfe66d80081f7d2),(4,0x237137037927,0x36058834730773cdbb101e2be001cf3eadb6d53209b6fd9777736464bf5c2036),(4,0x937737637337,0x738d41936dbb73b6dd41eb6d4026d80227e9624f5803173683989ab603377279a),(4,0x367267167067,0xd800dbde420534b800955cf111b000ee09e4e86f511b628c1b7e886d550002b9f8a),(4,0x77967767667,0x6dd28c0a237a6f0ac126a0a88d98b36c0217e0003fda82aa1b6db602002abc7ff9e),(4,0x677377277177,0x36401edc8d08878f9c33741373ff8408c86573853664469d088db7e98a193c004457980c7b4000ef2f8a),(4,0x187087977777,0x203e39f668cdae8092812b587d032d96a63ea0488007237b8a00027efc4d800e27eab6de2),(4,0x787687387287,0x6db3f33c636310ff78028c1d12a40ea4134c4d836f77d12986e93dc08409637906350c0e27d04529a802),(2,0x987887,0x1b339d56989bc623036d0074248632f0f0008706c1a)]),(3716744,[(4,0x930920910900,0xdb001b03c96034ec0041bef936db136c000509f2849d90c5133f43629b6db358019b37d2),(4,0x280180080960,0xdb68b2126db387b1d2546d811302750c4618137ad02335b812c18018a2f86),(4,0x980880680380,0x65026e0c9bde80503cd7d1bc350894349aeb9b81403aff790525094c80006c3fd72e3ad1ba),(4,0x931921911901,0x8c08c54d2958660376e4334c2987b7eb1be13a21302620fba36003f67b729b6126d7c20b6d8018a37dc2),(4,0x281181081961,0x230740028de41c403ad35044c011ff40a081b64c1737618ad80acbdaa6cbce3f6004486),(4,0x981881681381,0x18a0dd1a9b004a6c0008d308019b001bc7b6416fdf0839f40871ec002288fc36fda6d00a483e8a981744b280de),(4,0x932922912902,0x48000a72bd8a400c77ed9364073b0df4090b39fa67080c0097b34e5e331f18002f7f40501e96d1a88c000fefb2),(4,0x282182082962,0x32c08b42e4847b60d909c608c7982402c81ec89b09ad393404d6217a8208006990f68e),(4,0x982882682382,0xcc1b711dec8e88a41b0113ead3cc21a1e001b5dd1930156160002b2d0821bd4804a5da313001befb2),(4,0x933923913903,0x30132da3536c440cf980136db850027ed31286cdb60c931682c33ce6d56d80107e7a2),(4,0x283183083963,0x1805287b4365bcc97b04c048f78000cf3460c1b000101fe93103d803756a0e4741bcdb2991dad9d8418293f00105af8a),(4,0x983883683383,0x60ddb587740bd81b3055e7d066a0c206c74149001c99e00036fd0cc6cffc8669b01edac000f67a426db36),(4,0x936926916906,0x102c93ed88c36e1311b31a7044b64000231bd1e6c002c5792db366db6ed6d92),(4,0x286186086966,0x3600cfcbda9b010237fe8e107ba81908c136db60a1b66cdb7c300307c3f9a),(4,0x986886686386,0x1140d6db05072fa026d9750c9ed02a369c80006f93c5c9923f88e8ab60608d721a88c12000299f8a),(4,0x307207107007,0x6c05f5a3df2c04530721098217fb00120dbc9b6c000a4fdba219429100581f21f26c01cec3ed9b0131f390d6),(4,0x17907707607,0x606375f6e886daa9a1ed5ff20e980fdedf4736db746c00fcdfbb9b6d083d2dc0001597ca),(4,0x617317217117,0x37306ab1ad01a36e102002ea5b12b6d8051a6bed10aa05dec961575f000213f62cdb70f2180874bda2),(4,0x127027917717,0xe5d1e5b0c5d803d1f706630c01421edb25b6001d3cfe9cc0949ed4d870970c06530806640e68e0a1811027d042),(4,0x727627327227,0x204006004c7eed3465660c3b02a6d834d8bc2d768cdc40227fb78c2b2e4192),(4,0x237137037927,0xe672cb7c00087ed25fa1801b8f7e10a07c6dba64c01120de8403599cc936d80094ff26dbf6),(4,0x937737637337,0x8c02eaf60e8d300a50c066c91ea387da63e6c05f95a4bb6c08b193faa60257f46aa41b2),(4,0x367267167067,0x412393000d6fe8eedb9610da920dab14000e59d04629f8f372e230028e7b9231049f4a6),(4,0x77967767667,0x6de1941c3101b68e8b326336c0013f7b64db04837a007fd4d0cbdd68004607c2),(4,0x677377277177,0x180bddee16dbf440cd73907e60ac1e6c9b6630dd36c0ca83d801419a),(4,0x187087977777,0x401bf47080d306c939818bd5d82537e8c039c6d1f98509e411303097439b0067c0f92),(4,0x787687387287,0x141b1779af345b002a8d7f2406e42c20c36d960993da128378fc0020cd400c0155e82ca38c0410d1811efa7a),(2,0x987887,0x46db35b1a97b800528f4148d8011b5fa36c39710f406)]),(3782280,[(4,0x930920910900,0x86000527f2ec026af6f50206e3d9fb788a97fb05b6db44d5fa7802e5ed19337049c812),(4,0x280180080960,0x6db1b6dc703fcdb00242bf82c4b95cc1b04db6dd36f536005dbec56db76),(4,0x980880680380,0x30329e418a0495f6211426022ee741083a18b241c0c01cdc7b0766db66506da2),(4,0x931921911901,0x141b23601366ef34906da1b00c2af66933870000a75e2d0601716c9039cf3479cd42c618cc000b9ff8a),(4,0x281181081961,0xd80107cfcd4842616ab9800c75e6ca36db721400ff3003b46001b0f90136df27115fcea1a6d0696785a5a),(4,0x981881681381,0x104b3b80240cd114800d434c41277b08f60ad3846db44647c000c47c121b349b609e68f0001c27a2),(4,0x932922912902,0x36045ff0014a23c91757c1aa822d2536c000208fd8800052fe6cc3000ea3e9400738f6cde6c02419a39187b79bb066),(4,0x282182082962,0x2600811ef45b6dc28180dba18db6e8c333098f080504e190daa0b9abf0000679e0e),(4,0x982882682382,0x177350000cf7f8d91ea28007e4ad2de6032779605b98c757b76400021a7932601c56698edb196d6fca026),(4,0x933923913903,0x1a6c4f46ccdb94c36421b609900001dcf9a906da323145ee00015cbcdb6000583fc2),(4,0x283183083963,0x6da84368026767b00c8d800095fecb6d9251a50cded807f7db64d83e8dc002be7a5a),(4,0x983883683383,0x3013af800279be442ade00542e8b6698a3000014f7c1086dd6c0463b81210dbc26dda),(4,0x936926916906,0xc8ea7c0171279031808e5ce68ac1b602cb7ce42421807dd78000d2bf09b02936d31434077e2f424a046e9419ee837f44a),(4,0x286186086966,0xa2346e0da02fd33bb094db664207b80246a24db6000b2f7f9a804f1d8c2000270d806),(4,0x986886686386,0x120135068c2005c9d08c800e13dc160dba6e0985a5d0640069b3aa04a6dda366a106c0ff0c0069461022),(4,0x307207107007,0x3501037ac1a73360a7407a726db624685821643d4da357f7476600c8d6869440f60002b80f3321507000d4fa22),(4,0x17907707607,0x141b64608af8e40120ded1801319f206232b2f3da233991cdb91b34c0eb1ec0019d6f112024abba22),(4,0x617317217117,0x1b031ab7d833001be7f5a419605174836cf1f77d158a0005c3f9920d4239c2d0188e9b6c02f27a85a),(4,0x127027917717,0x36013263ccdbb4515a200eb4cd401e47c8c191cc1ecf472c40a51e0016ce8f161b644f96ae846),(4,0x727627327227,0x46dbc1005856881a98609dedb78b6db14db05bd580024168421b0006e3f6c9b6ccc104a),(4,0x237137037927,0x1b03173edead8091d59f4226db3360ed7eb06a4051ee8233054bc7a011000122f82282af41a),(4,0x937737637337,0xc07adf7e6d8b9b626020a1840a91b0807a06500a9b668439368286da0a),(4,0x367267167067,0xbeae8d0d4034f27ed043982c0c0110f3686f63cd862da034db6de8cc03464db250d9094135a5a),(4,0x77967767667,0x581c0d8cef900b11c5d8005f3a1a9b702d7b50c45a2f80388fa86a60db7730aec3452b6879012),(4,0x677377277177,0x32ca68de9b0427a87a4566846c8e93690948036bba83a6d822f1576389be6),(4,0x187087977777,0x26c4db0009fbe111dfdd0030be9940268016a3c014486f248077168d88d3c13390f66d99ba1a1a80a45c3c018787fa),(4,0x787687387287,0x2830640952ed03b31190b800b36ea166d9a20051a8f51000198ffdcc2123d82943809aba1a2),(2,0x987887,0x4db88c084767a1a6c009abdc1b6c00c6c7c2)]),(3688072,[(4,0x300200100000,0xdb011b01b6f0e8948c7980012bff5360580fe00023e7aa6c02ca2fb1430d47c1ba05128e80959f27b880015cbdba),(4,0x10900600400,0xc1b6e6c0578d013600fc8d11d80c89800b65c80a6c56631d8466a01f0291ac0ac6115246b432275b0d9a),(4,0x410310210110,0x46db936a80171f606b00b981fef0007e47f2c31b721e00048ae9cd9000099bf312abc04115c85ab000a93c858436ede),(4,0x120020910610,0x4c1a37e800143be29b6c49c30790418006a35bd5955ec322330000b67d918002850f5356321b3e),(4,0x620420320220,0x807fafb6adb7a9b6000323f8547ff0060773b70e7cf6c88dcb48105414a6d00b405103000551d06e),(4,0x230130030920,0x236f0c077af4c4c270bc005abea108118d801181d82a6cc69d98000963282d34f6c374d0000b7bf26db86),(4,0x930630430330,0x1115e6d8da0d9b36e19b6dd186001733d0f04a4a7b0073100005707cb36dba),(4,0x340240140040,0x10c2e9f39ecc8d8a24d837775f6184011ab80010b6102227e7c015b5a10a0db468165bb0136c19c3da42),(4,0x60940640440,0x1001e87000379e92886d8a6db0030f98d15106f6a00038d7f93fd400289afa45c4c20a4c0876dfb91142a),(4,0x460360260160,0x1b37214b00df47454dc0a58f5a19b6db648db74b6d93f9b6f48057406),(4,0x180080960660,0x4a20234d0003d9fb24649172f4336db36480128700224e666c7033f1d049362b06d7053df982),(4,0x680480380280,0x50374ec42c02d9c0014a6829b6240167e00213ca0e540cb2e008c0d1dd831664173366d800bdcde498ead192),(4,0x101001980880,0x36c0001067a2802eeba43236a92d5d8c30cbf7434c36c8064dc87a6dba6656cbf80023f74b6),(4,0x601401301201,0x1b0025378991ab9b01242d4316ddb2301081fb9306b07d1834836ec9b36),(4,0x211111011901,0x3808bcb5cc0c9bb4bcbe83726080fddb1981e8ae862763da8129b6000968f3308c1da22),(4,0x911611411311,0x96b82beda7427241b7e6c082e78000c93f510003daf023aee6e52d6e00edbdda8619b517442),(4,0x321221121021,0x1b684696005f11d08630c86e96c06b6ce8b399441a6d1536db836001c77c923275878003cfd40146c0011d3f86),(4,0x31921621421,0x43000b9bfb24830a32f7c83330dd3d1f1b6dd040c0353becdcef9cdb072601f4790a286004c67ba),(4,0x431331231131,0x1d3cc2076c0280ded1a641ad314ba31430c7906b4062000054a7e1860e3c007759e4c8d4008035edef9a),(4,0x141041931631,0x61803445f8a80168ddf28fd7009a384006db04c2d257b70203736d89806b3f300a),(4,0x641441341241,0x4370040dbd48bb306000810f35b749b000302f928c089dbe41920d96600445a1260160780009fb446),(4,0x261161061941,0x338e027fe624db64db350c003813f54c02fe13c54dea460300da40e6d82),(4,0x961661461361,0x2184950f427c830d9a638408ca0ca0d7636805b409cb1fa0d1f439b73051be8c9b608e193d408c154f6500a),(4,0x381281181081,0x30da1b01105a033609343a32db8621a0c8e5c002f2e8cb0dffcc136000da7dc8dca),(4,0x981881681481,0x83fd09fa1e3a61b6fd15f9c0191ba84a600284f6ea600d863da9b624cf9fa398411e64cd9f44df376),(4,0x302202102002,0x18234ba1f9b00814fbdd36db336157a721da27779b8592ae7a0000a93eec406dfe00420f746d810e77d86a),(4,0x12902602402,0x36c0746ffa183b573466023ff6e5ec0b80f30502f87b90860025bde29b004fc74110d92),(4,0x412312212112,0x136368c1c8018b3f454db1757bfc83aa181a2f800cf6e8b4db6da2dba480315ff79191387a18a),(4,0x122022912612,0xcadc097ee411450bc825c800a433d4c0c95cc08810039939045ec0b0135d1d180000eabf4b03a19805595deb02a),(4,0x622422322222,0x3ebdec8a0c0221faf9469da00267f00020e7ec61931836d56b249c003e7da0e4c01cb7d0e60757e0012b9e4e),(4,0x232132032922,0x98e840e41a082026db74982032cd61a6248a9e30d688db0bb05694c8608e4a5a588dca),(4,0x932632432332,0x10d8066e9fb21eeb0026169891d98b603c00270fcd9366040d803a1b1f2cd91c995ec10800649a0a),(4,0x342242142042,0x3617fae6862fee6100002687d5283702673c00d4363d30fddc0081fa2080d777202c2c9f00957c20b312f96507a),(4,0x62942642442,0x60903db724629e6c9336db9b57e18e7aa0581f4008db148074a3d93ec857961a22),(4,0x462362262162,0x120db9360a487b2560126bdb7422bf415362c90c0c2072000fadf6a41b72236ae),(4,0x182082962662,0xc0089f306ec8d3400036fff930e70b50610a051797d0ca6d898624db3d1de2180b97ddb6c000452f36),(4,0x682482382282,0x1418040aec19b64052b4eca0466056ab282161b3599be342241b54506dbb36dea),(4,0x103003982882,0x6d815cc2ea146db3480f447a05654f8e8cd16938083dec15374f0013cdf2661556e8f8db70e),(4,0x603403303203,0xa0804ca49e85286ecd90428b99a02a0c0d0b04014401fef6e300308e86e9805dfdc81ad8008d3dca),(4,0x213113013903,0x79dcdcc38e0004c67aa980068b8f830013078b8a000d8180011a6e1460e1ef001a945eee205a7fb41ed8101aba802),(4,0x913613413313,0x62811a48e802f45d02d8660600c2ad2cc3911fb244eff007f7800103e886db94c432b61b86d9290e734096),(4,0x323223123023,0x220f114c00341d424f0524ab4c5303098311f40a0b3fb01650601085fe8a03f012875094566e984c0388eda802),(4,0x33923623423,0xb3f8156de43b76c131ac0049c6a1698254f002c3a78adb0002fa78a6e812c18e60853066a0331e9d4248d801414fc2),(4,0x433333233133,0x1832a019bc544b78000fef464c77a8301328afdcc3a4b8018e3ec2136dc941b22b94ded02a80167ea0091442),(4,0x143043933633,0x4afd1b64dbf7302e5f72981a6b800474d0d20f827d0d0d802ac5a52230018787b53603e9d6036),(4,0x643443343243,0x80b5ec004c7c20a302ec1a5a4c000b7ff0e48dfa76119b04fe73036030bc005a7b8126c440f79f1b0001bc7aa),(4,0x263163063943,0x183209700078404d02e27412300fc04972e88a0462060808cc2535f47646d8326d5c363600a61a82a),(4,0x963663463363,0x6c10b7b0004bbf0238145d8f40a081034ee3619b132cf0007acfc4c762da3604c59b68623f7456),(4,0x383283183083,0x8d849f863d1c2639a637907512720c000595e66424a4f80428d8b284f33662c378001eddf4581b7f9062),(4,0x983883683483,0x1b00ddc750b6c167fcc1b144ee70042dd02302c506848a06db80e25c0118f43a21800805e66d8207f35026),(4,0x304204104004,0x36d8002ad7ca8d14836402cbd1b65b6cd230ce2ad0880266f64a402908dfb736c009bbf82),(4,0x14904604404,0x9ade006233df88d9336db769080c4dc86500a4ccf6e7a042617d0629a68c97281d26db00d0fc81a),(4,0x414314214114,0x1b7660a1321c2236c230008609e6f36d8874bc01023b4d4db019cdb7c85abec1e2),(4,0x124024914614,0x6040611802819becd9a070a6dd36b0e4660cc00410d6034cbecbf206686265a84a),(4,0x624424324224,0x4d20e46e1262d776d8e66002bcfd39b600513ef12360032e79a6d2ee21dd0e14604006),(4,0x234134034924,0x1b6e942226c00815efc401112f7cc7d6d1db0033ed78a9b6e59062b01c750a6),(4,0x934634434334,0x80708d941e6db68e6004b07833749b0126b4f36c0ef9f5a0223704010323f26),(4,0x344244144044,0xa2f21b0443435cdbd360203d0136e16086af61ca6d47891da00085f7aa),(4,0x64944644444,0x4009bcd1f0a123802303dda08181896fd81874af001727d913474000338fb0322a6c0c76fb708006a943eae),(4,0x464364264164,0x307157c0009eba19b6ecc20cf8009eff4276982fa7b6e1e90140aa65694cd20c34873d6),(4,0x184084964664,0x6c0146ea0a901597e8e1c40011b8bc4db4480470e408db24281b6d4d85f2f3052),(4,0x684484384284,0xc9011c5187b21833097cbf62ce016018ef580562bbec00607a41805a43f921177804021a0101e17dba),(4,0x106006984884,0xcd010c18000a39e4cd800be9feedb6000470fc22167346c301313de24002943d546b1d812),(4,0x606406306206,0x2457b0609060017a0f546dbd1a2c00c8dc86e9b7037aec2f9042137cfe000f38f7ce46002930f33212888b5d81a),(4,0x216116016906,0xd83d66f750136c3d24b21b6446414f7d8001067d13042da8085bfcd1a806061810038005f4e6ae),(4,0x916616416316,0x2189d47ba31d8d8ef98ada81301104da85224bea0001aefb6010d5980261b50236dc2),(4,0x326226126026,0x6011d5f4d301a27d9a6c00dab78120f5141944cf3c2015b35529e72cc10c8db186c00a70ffa),(4,0x36926626426,0x10dc9ca55ee50526c02dfe7cb6c001f08f1640925e001137cd641c8517e904351069eb741ba51174326),(4,0x436336236136,0x1b6c17d4962808b6d59c8abb6e10024b1b800094feec5087a01e2a87a01406f9c0093ba399c264058002c87b14618040bffe6),(4,0x146046936636,0x1b600191d7e1b0b75e0000917c994b1cd9b6dca6c2225e6d0c3029f0002a2e84980f59b4029297b8000306f56),(4,0x646446346246,0x1813ff3f218897f6091804e7e1061b6dea46d991dfc026b68a9190c30600075cf37e),(4,0x266166066946,0x980a8bec0d811627dbb314d8e00273fa0d4b242d8001e874d62032465009b00815f66918002193d0366d182),(4,0x966666466366,0x5066dbd4990110c87e611cd6a1aa820229e1a11b3071187474c0649ac0c6c003227d2),(4,0x386286186086,0x12a680007e67f185df7600034ed0528ac860082c65029cf9e0207ce66c581b6824fd2e88200f87f769b0464c746581e37b16),(4,0x986886686486,0x860471de98503803230019d6f85843e5c00871d83a218058268260cf37cc5a0891f00089f486d402),(4,0x307207107007,0x302615a31a6d136d830083e8adb6c0015e7dda4c124736668e9d8414ec3c7b00466e84d0b660c00fefc852),(4,0x907707607407,0x83e0dc0050d5a29837fec2025abbff9a8440e4fdee8f5411b811bd66b9a00678e8c31a0cdfc85a872),(4,0x317217117017,0xb3fa18bb645267b829271e802d33f62a6067474543041c55569aa8dc09534644066b70018e7a30db01b28ae904a),(4,0x917717617417,0x362c8cffb86c1775c00204e85428be646c0c0dea02cd8026645e6db608c00c3843c1b6c0032af16),(4,0x327227127027,0xa0c0110ec7110a4c63000589698cc034f1ed1039e0f20c6200a3ffb086db568127de00a999792d8bee96c5a),(4,0x927727627427,0xdb707209f6c6102210c0094bf6023405eddaf43388614219b0adba014c3e569661c4cd41b2),(4,0x337237137037,0x6c01d998400306d8182c81e8cdc23cfbd06afa74326a18003d77dc30600216fd4c097f4ec3db07b0bd92),(4,0x937737637437,0x11b000eb8f35858bd800b57e8b436ab464e47ce00420d1199149b60a6f4ca004d866),(4,0x347247147047,0x21f5ed85360050bf9a31af906db111eb30c08285a32810d1260032af9100095ff36),(4,0x947747647447,0xc077d600093ed01db6e912065c0c025c7b2736014e87eeb6028a435811914468d134842),(4,0x367267167067,0x136c6196dc268d136ce5225a344088af7a9c00d96700030be8e4f937ee41ca9aa),(4,0x967767667467,0x8602c93aff5b200d5780d834c092c3b4166db769b34086c002787c18ff9b993681b6c069863c802),(4,0x377277177077,0xc5140e000f07a82ac304db74d0d801eee00027fd05236da261b350234e7ce8dba),(4,0x977777677477,0x3419f385800eb8741b520abcba1261bb36d5ec14e100a28001d277f1e21b6a91b1084074dae5022),(4,0x387287187087,0xdb004c96f8a3c35804f2b494db752003263e8566da9dab0f9b060c021d35f744305f3d024d9a),(4,0x887787687487,0x6002d5fb02301ddc69a9810c4bb8036e242d4fc8149b6e53f0b8048fb9c263b6df7cf612f68000195782),(1,0x987,0x36cd6376ca04368364e)]),(3753608,[(4,0x300200100000,0xd8b98000221f862f9e878b3deeec42600ccb00041ba7a6c07741a8288601176a18cdbd301551ba42),(4,0x10900600400,0x50038ff6dba80462580010b6849b6c1fd2dfb144105ee0036cd40926ca966bee8cb060e6c065db0805b6003a57aa),(4,0x410310210110,0x769732541b23a6d8001907a100837c026226fc4c27e70054fc000311d874c000d3bd9b0da3e4041000713fc2),(4,0x120020910610,0xa0c00124fbac6c31c0004f0fda4da1b21a6dca86006d9a84a315d86d08207801883426),(4,0x620420320220,0x4d8012f9bfa5867c0107fd159b6c20343bb094b19837291b6c0c0eafc001d39e6fccbfc70026ad400507ae),(4,0x230130030920,0x43fb00031bfc0c8c5855af370a6001a3fc9c8e41032ec018d09a19b03c1fd0a8c3836dca),(4,0x930630430330,0x6c203b8e934f7f3280312c68e1280004cdfba6c485b7b711ba257f46c930400c74f6),(4,0x340240140040,0x10ff800cffcc3fe700656f20a91801bdfb10c002fce6c4261816eefd428400030abc9886dd2d0063f7e5012),(4,0x60940640440,0x1b02c7f0000fc3ddb88fd8126c846c03c88f90122089ed99b6c37143ca03710dbd72002537bc6),(4,0x460360260160,0x6c808a1b07941b8e169a31c1800a3758010807b8abdf930028dff6943606c014568f16),(4,0x180080960660,0x1b01b047628d80f035efdcd800229de4b6dea23548c00b5379a9805c9d8328360001aefc2),(4,0x680480380280,0x10001e8ff46c2a3f78000d0bfd310d0db16debbb10f36003ec9e4a82728fc6430b395b457602a4fb06),(4,0x101001980880,0x36016617fc6c024470003c5d435a6008daf46186d9600859a5336ae8cd71209e741536db66600fd7ba6),(4,0x601401301201,0x506c050374b0b3fe02702f6e8c1b73650845000c19e8ee409f8ea0da26c00311878860025e93f62e),(4,0x211111011901,0x6db8200524e862f330f543073370016dbc8024625b0600495fc5140007d9fdad804839f66),(4,0x911611411311,0x7a4708c0011a648066c0fbb7a0a60c4cd3db04c014665f6a6db06c0654600127984129973270048cdd0cc4366),(4,0x321221121021,0x18550e004b5e821190129b09a2add429392af56b283988c04502cd8169dfa41918a),(4,0x31921621421,0x180ade790f7db60075cd1d0d01f6de9a2a897e669bdae41ab9ca612599a8029b06b454682d877cde2),(4,0x431331231131,0x31283f6c700120b0805240150b80062390d4db601d63d008801653000524f6839d5c017d9d11e6c040aadfa3982),(4,0x141041931631,0xc392e107bb6dd072236f4989fa810c2001837b2325a46c074dd40cc11fd1a32),(4,0x641441341241,0x13698402d21688004acff4148d321ea202b3dee821b4acc0de64f8c00124e926d8334f9edde),(4,0x261161061941,0x6c2cfe6001b11d35d809f7a3be44dbbc8364a5042558007daec0520a1a8c0020dc302cdb00332fda2),(4,0x961661461361,0x9c361b606db00042cf279b6ebd0d42c6286a39bf3d09380e9596503bb41a44f800403ec1246c07d3f9a1bb03852c000aaba52),(4,0x381281181081,0xdb64db668c00018b9ff100034c4f287f88004aff6a8fdde78ec27d65001b09ad7d82),(4,0x981881681481,0x2dc346cb6d80050ff64c08a5790c5800aa9a521fe7807c6e8aa24319c811814d41b9b01311afb2),(4,0x302202102002,0x6c05c46f46501db8f6c5cc20d05f606d8001ddfd59b00099bf2df9ce01089f2035304fcfb029b26),(4,0x12902602402,0x31972fecc9b310c00e7463a21b00212bf8a6c012da7dd90606e9f00034afea4cc27bea0ce),(4,0x412312212112,0x320b3600536abc5ce393006fee8c63ce7c200720c70e432236168aaba7a6db04152ba3ca002610740a),(4,0x122022912612,0x3872d0001b49fa336edfa4046b8d0d6db6d93600fc8fdb71a9dd0000449fccc35c9c00621747286dfa),(4,0x622422322222,0x36c0001757928870be6dd8c00025c7a9b23a30721acd02364a6808082e7439443600c4c9ff1b0158eda200a),(4,0x232132032922,0xc8e23042b33a0d36931391a2990d2af55cddd43011a834710a3a0009513ed23664f3f650228d86dac00226f432),(4,0x932632432332,0x1b6011cffeed81e72cd29263c88169393d1e6c0340f204884d35e00541643310668c9234c00b6d422),(4,0x342242142042,0x1f36903b080205076091457b150de2d018665940fd36dbc360f8ce001b1741a6219a76cb019303018d7a62),(4,0x62942642442,0x7f31a366f4e7700060efcb307b9ba39367165bd91d62bfaf9076db60ce52bc8026c0360bd82),(4,0x462362262162,0x12225a0ae82cc007117b26285b8037b3991b6c08c057e49e95017a83a414c04eba326903461e0034068d13ce4c00ea3456),(4,0x182082962662,0x428e012068840ebcf47221b7e6d800695f14850076a0082fdf90e4c0859a5320c037fb0e8c6),(4,0x682482382282,0x81ffed04abec0a5ec20a7998b6980974ff208e6c0f39b0002fdd384067b7314d80481da2286d82),(4,0x103003982882,0x10d9b60c0234b90d4d8a6cf8015936a0634ef0088bc0004b47c39b6a24c3600028dfb6a002edf6d0d9d07ba8376),(4,0x603403303203,0x100a943b084c0000c57c9cc328286d9cdaa687762f4088dd22001fee6063602727a11e),(4,0x213113013903,0x50d40636c00db25fea00474d10436d918af04819bf664239737205a00347e40b8b7a200a),(4,0x913613413313,0x10010a7415b008688f34c3c0da822c2b9b0062fd86a91df4604ffc3c80919b8e2702e8e001d9a79a86d8be),(4,0x323223123023,0x1863c00d7346500b9800413fb6113e98880a73300172bd41da28be000443e62312e8a4d9801beef79052ca97fa52),(4,0x33923623423,0x68644b1983f300b1a680c9c2941064ac001a574466dbe3023967a15d044b7b00026dbd082c8c9edca),(4,0x433333233133,0x6a7e0014c7e4db601c99c822607d9e001d47431b000545f7544425c3a1b4330231096829b6f4db06),(4,0x143043933633,0x1b01e8c1bdd33e41de8d536d0614c69a3246c1980c56c00f5ba536daa6da3d031f6c1e1062),(4,0x643443343243,0x2083dd1c8458019303a126db1762835f10d16236001835a09890e9c8126c828a6596929418a0ee3cc18e),(4,0x263163063943,0xdb1319e9cf62984b126a0c69c36179de13d2534dd231283efb4f42567802af1a0315e7218a),(4,0x963663463363,0x1b600259df7236d20a9852bbe0000d8be15916047eee129b36ad3003ea6e8630a4c3b149b6000106799b00da06fc2),(4,0x383283183083,0xc00758fb64c012d700025ed2d300c9b45330e123000fdbf8a000ca2fc446e0d80075f7b2),(4,0x983883683483,0xc80b7b411842c41a87a40bf9e004ca74e6da35ec3e8d4d202a19017cb682136db8581df1e866),(4,0x304204104004,0x300d8aba2c2d470000a93e0c54f7801e374794125cdb726ca6c10ec0336c00a06fb910dc009f9e9a22),(4,0x14904604404,0x22c0af1e98000a21a33d3649003299a2bb678616c024140e6db002693e53233443640ce),(4,0x414314214114,0x1073a368e86c049e7a82a6dbd76db54db910d84ceef507540285d1f902291a0a),(4,0x124024914614,0x201253a0181db68f92870783f7a700015334f6a01db7e85221b68a2101f164301a0212),(4,0x624424324224,0xdb60621c8f46f536f19821a6dcb60fe9a3a7241805ead7f26d0099f41a0a),(4,0x234134034924,0x1b01b593b0862d2f282d236d8461b7a38810cfb0011f5b16a86c8ad1e0012934d040d8006d0793314108cc7e813213bda0b6),(4,0x934634434334,0x7a0c132f6094140823235094549d19102b9980062ba7a6c1970f61d79b1b5d0c13c80d7f4c00316e841e2f00ae7a812),(4,0x344244144044,0xdb6c1cc01312f9a6a11db6d80033c7da500012d7fde128e80a6c181a2d8018b9a83a),(4,0x64944644444,0x8c0037a3e6a36db94a00d3fda861b709903c4638d424681a26db8206054f7b66e),(4,0x464364264164,0x1800b89a59b10d45c000f43a32235794074c024fb7fa5436d8286c39c53fb10c43663a002),(4,0x184084964664,0xd904a0064dad21236c0bb3aba72150df41a1000172f898171be000509a0b2b9739200303f6daa),(4,0x684484384284,0x3607fdd60a4db6cd36c3e8c3e826d44b1000f0bef1d08cff9aa6220673e5b64f619f900a),(4,0x106006984884,0x8b0b2d3543006bfe8aa6db141896324f03a2bd006c22df1f6e9357a000146fa3608ccf2a35a3a),(4,0x606406306206,0x10db030dba460d4808460005dcf75305ac23463606dff402401553dfa60150bdba),(4,0x216116016906,0x1b6e5b08ff4548c008c0ffa81ff4c01107d894436075d55dc3d4db74d803a2d0ca1b2),(4,0x916616416316,0x2d3d1b980e4cc000fd6b05a6d9a8a1b90c519778064cce7839b40cbb001f4fe503307c9e001207b77e4600d027ba19b00f825f86),(4,0x326226126026,0x28003dcacfa49c5e7a913f30303582b2876d0c0183c3d1086db3644386c3a6),(4,0x36926626426,0x1400b873c0002cad8e1040df1a6c730d85ce130044cfc58eab2000276782ca029b80dc1a2e846600016aff2),(4,0x436336236136,0x118f366aa16431829beda7b34dd30819014a39da000e48ff2648001f8d791b000a1ff2e),(4,0x146046936636,0x36d99852b06948865e00d3bb034cf5017cd56c02ecaf629b6535b9bd01920446dfa),(4,0x646446346246,0xc19cb90336a110c18a80098affdf1c0000e3fd0486cf0dd0ec46fc47f39c2),(4,0x266166066946,0x527d0003573e08dc2db00165778a81f68dca6d888dea6d11ace84b63001890da3a),(4,0x966666466366,0x40248fbe30134fd439215014801e8fe815f3058f80245d408d933f7c00253721afe6f1840c00472bf485dc0595a862),(4,0x386286186086,0x19cb4e3070268683b0e41198001cbbdd36cd403ddc86efcc8e59448f00273f992),(4,0x986886686486,0x180b97452007c3dfb4db0e5c25840018364e9b94d206ff615322360481bca016),(4,0x307207107007,0x2009ebded16d8c050fa19a80c3180301e1032500503d83a6c027edf7e9b6a9019e740260db6c1e),(4,0x907707607407,0x1b26df1c68cd91da1b59cc0e183048ea1ec03122e8c89b6c52221ba026db036d92),(4,0x317217117017,0xc93049dd0e0db004910f04c03e03da180a66f204a86053fe8a30ee8321cb8dc7cd88b07d18a),(4,0x917717617417,0x1206f4615601967a09203e000a48fa98101fe8094cba0af44b4c534f4db64e),(4,0x327227127027,0x360101f840a3413e01b29f444c4ce6c003d9e50393eb01c9f200c407eba387db003fa6d02b138cc206fc401c3dac00e),(4,0x927727627427,0xd8004d5ef496029866834d803ebbf54c052c3fb26e2cc4d800267d40d583d861eada208c01795a84a),(4,0x337237137037,0x1865095b3d563480d9b7ec24635062cc781b002177206480004a3e0980068ff686db46),(4,0x937737637437,0x400bcbb0c4dbb36c0004e1fa6a3d36db8236004b1a2a603ec00ce3b0287029ca016),(4,0x347247147047,0x9b600402f45b6006b57618a86db1b602b51ee86440016cfe8c2063b2ea682a8604143000ba0e8270303e64e),(4,0x947747647447,0xd80d7b74149a6f43966c8c8dba7981ad5ee0da51b4fb1290415ec002f9d1020db611a396507a),(4,0x367267167067,0x9ab095fd1db301262d29b09236d1d10c016dba0ac2d1e60e5905ef5c001547604230021dc7f2),(4,0x967767667467,0x308e424679b0e1886d840081bf4344826392e8a694034d9d3b9800a66e84ec1ad3002c0e4356),(4,0x377277177077,0x10362317dd1b281036ea12204ebf9044db15b6dd26c002cb3e020086b1f60e),(4,0x977777677477,0xda86e6114b006c5cd1983c97b63914b67a0184808d955c3cdb29b30708688b006beec1a),(4,0x387287187087,0xa0d81b654fea2d05200a763f7040121d940c11a1be87817ce028dd501108000e4be26db76),(4,0x887787687487,0x139dedaa38bf32736d6f6c1a49401bcc3414d9401375d90df26e9ac00557d81210fde),(1,0x987,0x21404203056e00042da5a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g14ok : ∀ e ∈ c10g14, c10valid e = true := c10good c10g14
abbrev c10g15 : List ExplicitEntry := [(3819144,[(4,0x300200100000,0x36db38c77d0c510fdcd1230009f6f7421801b8cf8881cd7f0012b5fea6da9d80b79875096),(4,0x10900600400,0xd822bdd1244dc87010922e92d120510c0a1724015b6463c17ce58b1b80c479b26c00963dda),(4,0x410310210110,0x102115fde1811976099b1e4fdfd03ac314107d189811c1f70480d603fa22140005a8e8d7c10020c6),(4,0x120020910610,0x28004cdeed50b840002b77e9911a1700618f442360005d5eae1c43983510a5f9da0a50c0002e4f4302962e504a),(4,0x620420320220,0x11b60e249e9c6c07bbf354d9a9603a71b600526792a1ba040dbc4d8424cf300b306c03e41d832),(4,0x230130030920,0x1b6461059f904445cb21a9813e77db0640078e3ec5036e9003a407c88d00b7f4743a),(4,0x930630430330,0x1b270b9f28000560fa4c1dc2072bc0b225ea08daf51761936c0fa7474683a006366c28813607b6ae),(4,0x340240140040,0x10826d926c00c5f2834b7e79ea2df3490043dc1f4f6428c4d80079f80003f5fc975068daa),(4,0x60940640440,0x4ba1c864da8a536cc0254181c4b6e8e8c8a640010b4fa9898dd800843d25140db6c878be017eb0002cae896),(4,0x460360260160,0x38088096a0ca00109f8b5354cfb28044b8c80016d0f7490602fd34013d9ccd343910fd146db26),(4,0x180080960660,0x1b6f520dbc7200080b7aa6dd100091dec6843daae9e9b441489a81191ca),(4,0x680480380280,0x4604eecf4d30384fe8210503cf88c02c4bdc3da831f7e86c100011a1fe8a8be025b1a3a80594c870e),(4,0x101001980880,0x23686dba49d790828d56da0adb44d811fc3db1b600db3dbf4db0002d5fcb6dba6),(4,0x601401301201,0x143430983c0090584109b6d91b0030eff93603e28bffc801fde9e93000dd3ec610c44f68e),(4,0x211111011901,0x30052c7b56d801447b04db4300e4cca04502909d40cd80959eed300aab8002b2e816d856efdc81a),(4,0x911611411311,0x1007dc7ca0751b60e1b0f30604b190dbf4c15d7e0014c7e867d1b000506fea21b00011dff5202),(4,0x321221121021,0x11b4580e9fa09360dab3b4350036ae8ca6c08e4dd8b48c029effb14436c56c001207b2),(4,0x31921621421,0x881dcd3321e1b026b3e8ecd822638006c0d40ca00d53c002bbd094d9c0479ab4028eb9821fdc800450be8a0c103a),(4,0x431331231131,0x6c00155fb2409c24bedc260085fd066ce90e6103a6d9a03308efcc99821e7c0046b308089a2),(4,0x141041931631,0x2052f60093b5092302e6ea00cda0eebff50236c00175df6cc0a9ae9418300ed6bd405a6d81800ff6500a),(4,0x641441341241,0x1b00c9bd9adb010ee3000090347736d91b729b012bbf44a60d41a6c0c69de946db2),(4,0x261161061941,0xc0e5d94022058129b7030c00493e88f6b2c073600ba50fd2984362f60568d90df2),(4,0x961661461361,0x4601effddbc1159d14f301127b228609b00255bfd900e6f46c99401e4b0c2074d92),(4,0x381281181081,0x18878c43005d9bd99a1fc27a0116be00e6bd088860491f2066d802312f07122e400cd6e906c0066078a),(4,0x981881681481,0x330d9360007b5fb7e9a421c4010a3da34e12ac2bd869b097267d8432366613e5fdd2),(4,0x302202102002,0x2803c4fd1eb602eadd40510014e3edc384e820bc436dc1be7425c2d1c9b000aa5f8a),(4,0x12902602402,0xd0cae8cc1a2600227f60cdb8480106799a13eb400690de66db44c569f0042ce80368a5bfa0a),(4,0x412312212112,0x2104302f47a4db6fd3221b6fd143f21b328dd1a651b15a321c2ba2183358ed07a),(4,0x122022912612,0x608e1801aee8ec860295fb0616cf300032efb408007c3841ace04006cea0a6c046d3bfcc44539658003a67a01b6ce),(4,0x622422322222,0x6108db000f1bd193436008bb6831228275779a209a9a80311b0b45f3e80314be7a6a),(4,0x232132032922,0x30c83d065066bf3a73086f96c3c9f414db023075b16b096374384be96021fb40100020cfaa),(4,0x932632432332,0xa0db6dcc3000837c1a8002301f654af618000b4bfe64c07c2f36808d4324c0a176c0007385f04db7ee),(4,0x342242142042,0x3aeb0067be8030d836c0a9d98000abb470b57ec00a4ff7443600035e7e203209ec1a6da845deec61b20c234cc2096),(4,0x62942642442,0x86fcd047a03dc8638df798ba1bc23d4fa432a1b10c2eff43086db1446d954052757a22),(4,0x462362262162,0x21da173e6579668cc46e43b4f6948953466940d806c5ed59b6dbc36d8a),(4,0x182082962662,0x40068fc000641a31b6c9e232b314ca055012bb6a0098203ff2838680e01e8f4a4906db1000445f2e),(4,0x682482382282,0xe97208e542e860ae62f20282002c47e9009b64a63bc69a31200a71e8d716cfb0c8819283ee1e),(4,0x103003982882,0xdbb6db65119bb00b07d804db6e6011169eda6dde22a),(4,0x603403303203,0xa00010bff4d800b50be5368ebbc360546daa6c00b57f1231e1aaec0191b6c001935f2201653001de69072),(4,0x213113013903,0x36003293dcc0cfbedd3cd8341f7424df90009ac67b240d1a321b566473762e6e82002a4fb936daa),(4,0x913613413313,0x21a2600bdda02a1850e2b447a06c92103fa69b404b190694a163730009034746c093cd8f96),(4,0x323223123023,0x53ffa364a1059b002681fa6d800be9f49b340ec190d53c71d0001b31f4f36db536dbe6),(4,0x33923623423,0x133201265d3dcc1787c001838f2204c0bc000a21eed63b2a7281a103d6fee589a4d8646082139046),(4,0x433333233133,0x1e2fdb53666e3e004d2be89736c01eeda7baa1b601cb2e92a6dea0ed1ac0cd36de88c636faf422),(4,0x143043933633,0x529c80015dbf5e6011f3fdd36db991b26df321808bdec9f1860775e2e891aefb60002477ca),(4,0x643443343243,0x8622d7fe8047b2e8fd9b1198f7d03e18002e83426641a000e87fa4613e0600145e9ecd802c0fb93084fa192),(4,0x263163063943,0x306d1f00182ae6a400a57a0b8503281130025a3c9cc43f5b009ff378a4db7c2007cdc82a),(4,0x963663463363,0x122690b650526dd26c3d383f6023868c9841a0d8536c000e70f547f8730df3b5ba53062cfe836),(4,0x383283183083,0x3481c01eb13f8365ed2b444d90cfa927602ed037e8c6180f17681160bf461022644f90d44600566f8a),(4,0x983883683483,0x1b004fd841c6dda6c4c529cc000c1b46f58a7d3c03a5afea462400711057156d2060db64e),(4,0x304204104004,0x16008ab9064b61ddccc000620d3d86df808bb414db6ca6db6183001a2ffecd857308e8036e170885a12),(4,0x14904604404,0x1184e00c41a726456c3653600407ea6180603f72f936db080154cbf04e0c101babc60419a81a),(4,0x414314214114,0x11b3580d2d800497d1b26c0275f6e1d9103218f4f4db14836f90a435e7931db609acf7a12),(4,0x124024914614,0x2813b60aa0ea0ed25ec1126700000e9bf21c9990c590e02d800de5d20188c00434f64db61fb147d24d98775c00028df6ae),(4,0x624424324224,0x1380acab7680c8659ae669b0006a3fe4c39325984029847e4d043ae70001f77e5348288d92),(4,0x234134034924,0x3129ef6e6c009693edcd8085deda0100380fd824823dfa00a9bba2b30f7fa116539aa),(4,0x934634434334,0x34326ccc20430605210a116d800833d839400bb22e815b6049e5a82a619674236d92),(4,0x344244144044,0x181b7f8000aa9f891b3de4ad05230f04be8336cd9181ddb21cad00cfd0760ca004cfa859b02f1df901a),(4,0x64944644444,0x7e67005297ee1601fdf40b230201bd86d8a6c270ef20f312c6d1ba681849354600029be98a326),(4,0x464364264164,0x1606040bf7e6c641c00768be88323f6da1b6cd361bfc17b75907df0068baf830ac1e00ed37f84001f9cf9a),(4,0x184084964664,0x201d71ee08dbb4c8c8288cd42520d80243c3d9a84dab58043345778109e103236682b3000254e8a6),(4,0x684484384284,0x8e97200007caf948016bf7ba42f3c8646df26c0612a6a1c6d800196fa33167cbcc821b2746f6743a),(4,0x106006984884,0x36f4d80469a8326d800fe2fd13689b670b35a879009c3d3123086c3e8edb600191f8a),(4,0x606406306206,0x180b9ffe8910c029ef20c88d80218ff82c6bffa80b08665006e76c354106f803ea3dc1180303dde0e),(4,0x216116016906,0x6db0cafb192063c43e4db6f0c0c5db9408f102ec9e0028c69070c014478012d67a3cdb274246a0e92c1aa),(4,0x916616416316,0x60deb6c02575bf931226e00344ed05986ed332d8436da804a0c5ec1022),(4,0x326226126026,0x1b1867ec001aeed2d6020e7a3366c58e0bd09c430c541fb494db005c4c0004cfa418100b00110ec0a6c0d569d2846f9e),(4,0x36926626426,0x60b61f908585121720a8c85f40007067e9b609495f4e7380dcecb42680af3ed1207936436ce0fb7c0a5753dc2),(4,0x436336236136,0x81343eccdb500cdc0cf86e8a506ef91825ddf306a90604c3688c40a037b4608f5a842),(4,0x146046936636,0x24cd828d3430c0002d6f74c0b2721b451b6c912f680001fb7f941d80570b5a8722c0e514d2d180b575036),(4,0x646446346246,0x18349b402769b74b6016edb41091768f0d811c3b1a8c001c5bf36c0d64c0039d741a),(4,0x266166066946,0x1b6c2b0b3bd841008285ed91003c80d400db1b8f5c7604cc35abca00237c990e2e00b22d08c3d49e826),(4,0x966666466366,0x3602245dd124003c6f14da80ee20d8e24001d5db128c4730003d57de8e418dbacec1a46d89b6dfa),(4,0x386286186086,0x2603e8bbd126c022a8f92795d4db4844a3d0001347d59b045318002b67202c7fb9da6c044e6a0e9be79ba),(4,0x986886686486,0x4c007a22f65b6f1cdb385e99d400d80f9a6610228083cf6f0db2226d99b001837b76),(4,0x307207107007,0x980072f3e8a0d598823fed81b027a5f6119b6ad80294c0008bba15cd920db002e7e7b2),(4,0x907707607407,0x1b03481a311b041efce8ec41a0072f99d1b966c03b39f768a373507610e8db01c91d8f6),(4,0x317217117017,0x15dee0012a79b60a15b7b6e97c1e40969034430008c3e6646090a7a190893e88e),(4,0x917717617417,0x482c2c006cda3a4032d6c7287627b3300247ff4cdb0023e789b487a9b62b6d80254c9e2e),(4,0x327227127027,0x6130ad04c0968f6a88c99d06f61ac46c5c8d54c291324d8611b54f3bcf456),(4,0x927727627427,0x136e921a6db64641f19fc001e8f4553010fdd3cdb76f302add8002a168c1a3fd822),(4,0x337237137037,0x241a7fb4d1e871374c214b00275d1b180128e8a881ff9dee0db674db78b6d3ec595a3a),(4,0x937737637437,0x9b72902736dbac60de34119210da8b9361bb088b2180011dfd421412),(4,0x347247147047,0x6c04ebc8326dbc6808339fa0c40d8ab00040fa526c2e79a21e7677746a88ac0c21c00925a32),(4,0x947747647447,0xa012f3abde08608bdee5302f4ded997f3a36db3086c4c18427210a6d9a29cf90e4daee0dcd8be),(4,0x367267167067,0x80003a2fb5b6c029759fc8860118f8006ca1e2d378c7ecf98a45058c50d0d94b4e00557790f1077c0181f21ce),(4,0x967767667467,0x16c390e56c0293e844509d41a1b01f163a5a425a36230821013ea0f1ecaab7001f8d0946da35be39606a),(4,0x377277177077,0x1b7f400145ef058239eb4041c3bdb88602387a0c9b6cd6a1826c1b54fd11601d87b36),(4,0x977777677477,0x1b642ee6d07a906c92181be6e00074ba86b4428ce00103e8690a01186f0600010b7f2),(4,0x387287187087,0x34f7468b6c012f91ee8dfdcf1b6c1a5eda8424ca006c82d99103974033dd7436),(4,0x887787687487,0x100102bdbc6c87dd80138bd60a66c105c8d842004f8b60d320c0c5d3d6084100a2f06c32242306db2),(1,0x987,0x6016836c134dca)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g15ok : ∀ e ∈ c10g15, c10valid e = true := c10good c10g15
set_option maxRecDepth 50000 in
def c10rows : List ExplicitEntry := ((((c10g0 ++ c10g1) ++ (c10g2 ++ c10g3)) ++ ((c10g4 ++ c10g5) ++ (c10g6 ++ c10g7))) ++ (((c10g8 ++ c10g9) ++ (c10g10 ++ c10g11)) ++ ((c10g12 ++ c10g13) ++ (c10g14 ++ c10g15))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 19)
    (selected : c10mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0)
    (hrange : 6003210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6501110) : p ∈ ([] : List Nat) := by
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
      have hb₁ : 6003210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 6501110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6003210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 6501110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6003210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 6501110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6003210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 6501110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6003210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 6501110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6003210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 6501110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6003210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6501110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6003210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6501110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6003210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6501110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6003210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 6501110 := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using hcount) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H4_R1_H1_R1.H3 := CryptPrime.PacketNew.excluded
