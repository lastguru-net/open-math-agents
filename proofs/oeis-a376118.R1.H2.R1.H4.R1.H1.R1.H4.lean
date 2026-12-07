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
def c1pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (6501110 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6501110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1)))) : p ∈ ([] : List Nat) := by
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
def c2pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (6501110 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6501110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2)))) : p ∈ ([] : List Nat) := by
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
def c3pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (6501110 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6501110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3)))) : p ∈ ([] : List Nat) := by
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
def c4pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (6501110 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6501110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4)))) : p ∈ ([] : List Nat) := by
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
def c5pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (6501110 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6501110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5)))) : p ∈ ([] : List Nat) := by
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
def c6pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (6501110 ≤ (Nat.ofDigits 10 t)))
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
    (hrange : 6501110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6)))) : p ∈ ([] : List Nat) := by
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
def c7pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (6501110 ≤ (Nat.ofDigits 10 t)))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(3835392,[]),(3851776,[]),(3835520,[]),(3843712,[]),(3851904,[(1,0x0,0x8147bb56dbb6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(3850248,[]),(3838472,[]),(3839496,[]),(3847688,[]),(3838024,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(3834440,[]),(3850824,[]),(3835464,[]),(3851848,[(1,0x0,0xa0025a)]),(3842184,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(3850376,[(1,0x0,0x99b0206a)]),(3838600,[]),(3835016,[]),(3843208,[]),(3851400,[(1,0x0,0xc1bfbc809b74e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(3839624,[(1,0x0,0x4630d82)]),(3847816,[(1,0x0,0x4d8141a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
set_option maxRecDepth 50000 in
def c7rows : List ExplicitEntry := ((c7g0 ++ c7g1) ++ (c7g2 ++ (c7g3 ++ c7g4)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 13)
    (selected : c7mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0)
    (hrange : 6501110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=6) (cut:=7) (depth:=0)
    (prefMode:=c7pref) (by decide) c7rows (by decide +kernel) (goodAppend (goodAppend c7g0ok c7g1ok) (goodAppend c7g2ok (goodAppend c7g3ok c7g4ok))) hp hl selected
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
def c8pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (6501110 ≤ (Nat.ofDigits 10 t)))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(3835392,[]),(3851776,[(1,0x7,0x308fe6004acc2064dca)]),(3835520,[(1,0x7,0xd829d8fd0db06)]),(3843712,[(1,0x7,0x3010c1e64f5c874e)]),(3851904,[(4,0x4320,0xd91eb84b9bd826df160e54db04378983756c718f5a3d6),(3,0x765,0xdb96db34db604fbe8748c3c36043270a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(3850248,[(1,0x7,0x216f74b6d82)]),(3838472,[]),(3839496,[(1,0x7,0x268306dfa)]),(3847688,[(1,0x7,0xdbc40a13de2)]),(3838024,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(3834440,[]),(3850824,[(1,0x7,0x36f04ebec2a)]),(3835464,[(1,0x7,0xcc6bb485a)]),(3851848,[(4,0x4310,0x36d0a18a62c0336e110cdb70936a6df2),(3,0x765,0x4648a07a1a3c404d833d200fd24d80b6fa2a)]),(3842184,[(1,0x7,0x6db5141b2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(3850376,[(4,0x4210,0x1b6ab6cd36c094bf63649e4e36f4d36d826db1405f3a86a),(3,0x765,0x1b6c82d9f50c4d8960c12803c9ffa026da2)]),(3838600,[(1,0x7,0x36dd40346da3a)]),(3835016,[(1,0x7,0x1b7260edb99a)]),(3843208,[(1,0x7,0xc46399408427a)]),(3851400,[(4,0x4210,0x36c08d8b9b60b6dda411abd08d802987b26db60b6446),(3,0x765,0x9a1b709e5ab2b280928374dbd302a2ffd6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(3839624,[(4,0x3210,0x1ac08c3708c71b6d527a6ed1d8750a51f2),(3,0x765,0xc0623a81b218a60838d21ae8a006446)]),(3847816,[(4,0x3210,0x301c4f628436d8aa08f92b2d8e4db1b64b0c73e40a9c67d1aa),(3,0x765,0xa108078b8402909c6d114007673a0021ba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
set_option maxRecDepth 50000 in
def c8rows : List ExplicitEntry := ((c8g0 ++ c8g1) ++ (c8g2 ++ (c8g3 ++ c8g4)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 15)
    (selected : c8mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0)
    (hrange : 6501110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=7) (cut:=7) (depth:=1)
    (prefMode:=c8pref) (by decide) c8rows (by decide +kernel) (goodAppend (goodAppend c8g0ok c8g1ok) (goodAppend c8g2ok (goodAppend c8g3ok c8g4ok))) hp hl selected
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
def c9pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (6501110 ≤ (Nat.ofDigits 10 t)))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(3835392,[(1,0x87,0x6012907da6ae)]),(3851776,[(4,0x85848380,0x21468003047c04b5f6c136c0cbbdbf0660497384db6db26c936db34d8a),(4,0x47370786,0x60d1af7661d378000a81eae9b6eded83488bedd361bc96d1998773f4821361303e002383b008edbc0c9dfa1a),(4,0x87776757,0x140569f40360b84d41151994e3800839e8e30c89f9aa65832600103f41985934d2520074ddf86dbe6)]),(3835520,[(4,0x85838280,0x62b338014bf00c95b00005b2ff53003f6be84001b25e89b11357cf08771db0c911b28c705d60026b3985a),(4,0x37270786,0x1865af01cb6d7a2d8ec0ead844389f400cd4e7ba6f5e0149f3b4436da61fb88c53f5b1c88064c748abdb9b46),(4,0x87776757,0x18626937c1db68918cb1f721015b361d100128e0007fbf930dc3ca008abdb2081754f8fb2)]),(3843712,[(4,0x85838280,0xaab8147ba0c8dc054be25b666b598a4bde74861147d69ba0439c26c49b183beec32),(4,0x37270786,0x1b46c61a3a14003a6f41a506004c4fd8433b7af8006346c3a4c1cdb2280013c3e29812073744ce4600243b486),(4,0x87776757,0x36cebe15d824d801b1f7fd140162ae43c4a27e60000903f1260149b7ba4004707d1130dc4b6dc2)]),(3851904,[(4,0x40302000,0x186c7fe47da603617126d9456ae82e401d71e003cdbf845bfedb96a4f9b66b6064ef0f33063dec0012079a),(4,0x2806050,0x8bbc060cfa11cc376936616986d92d3466c23483e050c0f9ce54c0058cfb34330c9fe),(4,0x52423222,0x36d54dbb303d9d800b8fec52e01a36c00551c09b602939f66491d1b466daa737a0031ef26),(4,0x23038262,0x3601307e0a0497f62c20006593c4f28dffce9860c0cbdb023000983dd3001053000326f60c001edafb7e),(4,0x63534333,0x565edd2c07c9cea8003ce3fc1b6ed201118c0007fbe846c98a17e87a4628e2bbf76),(4,0x34240483,0x6c8de430005c4ee4800107fd998537e762008aff76cc1b66a009066c75dd88474d181b6002d9f06),(4,0x84645444,0x10d88c4746c12300a99df536c009fe5e6cd8013c3e64d926e96281ba),(4,0x45352505,0x400517e41b660263e3536005ae3f0bd3f98b8200e13c010bbd8807825ec99038d7000308f27ec9cbba326),(4,0x6856555,0x26db63608f878d1f67407140cf510809d82fbb6f2065a68cdb0184b4819a),(4,0x56463626,0x6c017c3f0d9a22678024bf4011b628d03336d800737f09e7ec278498111f07b16),(4,0x27078666,0x2188559575041401a76395e6d804e3df880c3f478fcc36db181207800e46f147dba83a36de2),(4,0x67574737,0x141b00309bc16c022b39dc84c06ef7646013bbfb4c4d087edf900a1fa3a40807e72e61e2),(2,0x8777,0x152f9ba54005c8fb544bf346fdb0a3e6bd92)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(3850248,[(4,0x85848180,0x89bb1500d8006d5d0d0ae5d0d4d84d0fef23cdb746d0cc1d93a936e0e3fa11e16),(4,0x47170786,0x6496bc012efe9cda12a56ee14436a6c12ecc00267e74cc036c07ad1bc1302867ee846d79c2),(4,0x87776757,0x36c632c00407c2445688a6db03185a2003c1ec59b03c2fde3e6db910daa)]),(3838472,[(1,0x87,0x360034ffe86081a06ef7a)]),(3839496,[(4,0x85838180,0x30807f6cc913601edde2ed86ebb6290b2dcc4db00a9fcad436c0d80224f56),(4,0x37170786,0x7eba002e0cbdca0d806b4e854db6c4c443b8008efb02cdb28fed981286dbbc4ffe01daba560e22e06),(4,0x87776757,0x19404ad933a8db00366f2622431817efb44c3d91ca61c7f3648249d6384d4006689fa2)]),(3847688,[(4,0x85838180,0xc081fe42836c99865ce466d83086f4db34d8120a9f8336c1e),(4,0x37170786,0x2019c7d2aa96f85385abab4b5b0098fdcaa055edd0600c3bf4650d851cf0070678a),(4,0x87776757,0x606d5f666d94ff3f3024d1164f003d37fa29805dc1e6f981050bdaa6c13888bc96309d7dca)]),(3838024,[(1,0x87,0x202983ec427f3dabe)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(3834440,[(1,0x87,0x6638d80cabda3e)]),(3850824,[(4,0x85848180,0x2d4744082982bbf686d077ed2536c447485013a8d6),(4,0x47170786,0x136e846a886c4db6d92215bd08a6c932846ec0043280a),(4,0x87776757,0x19625f612c4f878402a6e1661e8d05c9926aad4298c09d012)]),(3835464,[(4,0x85838180,0x61b123356674b62e85b408b058fed8a6041cea04a6accc02400a7ba842),(4,0x37170786,0x61450300bb9d83a6a356025f9d149b6f121960d49aaab4d96012),(4,0x87776757,0xc39cfd24db0454f60099b4244502d7ddd2930c61bc811b6dd3064bb609b4822)]),(3851848,[(4,0x40301000,0xc03700115bd861826d9a606cd30042ef868cf07fe506260591d04400e9e7c2),(4,0x1806050,0x30b50b426802017903b4db4769024da421a00b3bf4034dd04adca),(4,0x51413111,0x1b6ddbdb74cdbd6c107a1833368a6614899ba812),(4,0x13038161,0x501f11e720800c0f5035b6d92d9c86dd085126d4220def90566d8a),(4,0x63534333,0x6da43c6831203e8ec62db6d826db6c9060a7eb50d4a18c0823a42),(4,0x34140483,0x3020700892e4384cbb9dcc4c654fa2d120d141c34e08da368ab6db46),(4,0x84645444,0x81a52d29b012dfa122670d1b36d43b3018f6107181800ec018d804636dd2),(4,0x45351505,0x6db684d8aa03cbf841a16052283b11bb36c4e51b28002818a),(4,0x6856555,0x6db606d800ff79210d050022bf404ce2d3d1a6d9230274027ee),(4,0x56463616,0x4dcdba4db936d1a6462814c234de8e58180a19e504a),(4,0x17078666,0x8dda6a17ef45bc46db55b728c1801db7cad8081fa1933000c0b3fec0a),(4,0x67574737,0x412ab464404437246c7a95ec12200b0e7e84c974169b15005e7a32),(2,0x8777,0xe151a56c119421142f80573d04a9fcdaa)]),(3842184,[(4,0x85828180,0x310f4868741a62a539da880488016aea10ec5dc9dedd4006bbfe61fb65804e),(4,0x27170786,0x9a3eb001b2cef9a360c401c43000f1b453606e61fd150db7ccdb54c3a01360557ec1e),(4,0x87776757,0x36ecd8534fa1110db6ece077d7ba21940ea001bbac1015018368eca10e6e6dda)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(3850376,[(4,0x40201000,0x487732360bbdd720c936dd989773e405e23636c1a5c74f4c4223ac1060edb0049dc842),(4,0x1806050,0xa4ffb537e8a1f80841a809129b50345507940c6830a10e4192a03a878c2016),(4,0x51412111,0x236c611fb8014af60584300123bc56034f2d8e4d80341fd5a854d81b70699e5a3a),(4,0x12028161,0x8a46a0db181b58798049b6c20003a5f179b019cfed4db649a09a493406c0268e0816e),(4,0x62524222,0x4d9bb6c129edd11040dba5374e90000fd79a66114c00443ee6d164bd9b08e),(4,0x24140482,0x36443c1d43c4649185f65f40a61741a5b36c06000207f56603df8f836dba),(4,0x84645444,0x47f841ac809f6c00f9b4f4251e40dd940d8107a810ec000acfece6d8017b3ea9800849c20f6),(4,0x45251505,0xc02209e0b0a68f456506fc90301e4b61d3024b1c005cbd0cd863be418be6db6650dba),(4,0x6856555,0x3610d334336c51189030be709c95df740125ac0856e90421137480c1ba),(4,0x56462616,0x182aeca0410dd32ae332805437e93000f9fc4d8099fa019935d70021e74136d1e),(4,0x17078666,0xa37d1ca6c3d83cd19236c105243a314db609011dff66fc2cfe8e21442),(4,0x67574727,0x114b444db158deea06981e17ed075c73944111ea4ecd9a),(2,0x8777,0x26a2202a46de980e3f456)]),(3838600,[(4,0x85828180,0x1b6dcdb62982ef7db474226af83a253699184852300ac27d06d892a18004cda12),(4,0x27170786,0x400135bd08db3446e1004cdf7488da1b002927b26dbf36c00b2dfca),(4,0x87776757,0x21b6081019262a13801b3720cb6db666db11b04cc2add2)]),(3835016,[(4,0x85828180,0x13304953f4d4462688d350d01230009ffc0c0abef6d9984b068010dba),(4,0x27170786,0x6db10afbc90316db46ca0ef3031a34b36cd23669001be3fb2),(4,0x87776757,0x473e580bd0ed18274c6c3a23a2987a84a23a36369cfb0d64c009ffdcd8056f3f6e)]),(3843208,[(4,0x85828180,0x275ca06863a36e43e4d0e77cf8d9845b4446a23a30d17d1cd1320250306),(4,0x27170786,0x180ab5a036c035df7c930210da9f4a2800867dea88028df50a3393c0227344446c0992),(4,0x87776757,0x1a13ad8d1112936605537bcc4c373de8c488802201435b50544364b6db26)]),(3851400,[(4,0x40201000,0x41401d143353281b3610c0db6088c0306f13c636961000b2b200b5d5a12),(4,0x1806050,0xc773f4031742d60369c27c8b6a00b0a13cc9360373746a25de94e46d1f6c0cc5a792),(4,0x51412111,0x46d562ac1f3b7b600298f89861c73f90466f08837e90b60470c00509d128802292792d1996a27466),(4,0x12028161,0x9b7e4502c35a73b30c032768298220f981488000f7fe2f36f4c106a),(4,0x62524222,0x283d8031eca01300409ec9202b67801093f2a3650a43070f1b01136c515e7465b06fbe101a),(4,0x24140482,0x180909bf06c084ed43d9814521c8108600ce8f8210c0012f7e222a6105f1a36586597426),(4,0x84645444,0x50d566c8d404dad89f9a81a940f663e865003187b6ecc1f2743980236fca434f804bef507580611c802),(4,0x45251505,0x9b6f19b000463f6a406674e815b3a187308152a872000203f9321b768ae8ea166d82),(4,0x6856555,0x1d0369c1a1a314e50080fb1660ff0f4169b830110ba124c56d82),(4,0x56462616,0x46d13508982010c2012609802d5d431229f8024ed111ae720580c9d2),(4,0x17078666,0x1849da3ad2069b9061c8a1f4736c0157bdd2939e40dc058dd1111bb60cb3a81a),(4,0x67574727,0x2002027eab6026a2f92816479b1b6e98be1d83c276d98304dc0e75a326),(2,0x8777,0x10080f6fa22527406b740cc307412)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(3839624,[(4,0x30201000,0x1b626c05d1ac149b0088b44581b7369eec42d390db2d941130c0b4bec24359f007eda0a),(4,0x1806050,0xdb6060567f6199b94d9a4238c0043f741a6adf6d0898a),(4,0x51312111,0xa206ca568e40549d1d236ecc76436805c21b0323a60c1d3e828d86794ba22),(4,0x12028161,0x1a6c8c5b6747cc437063dcd143c6eca0b1a22da04481aa7a81b305c9c00b65a02),(4,0x62523222,0x36c57ffbd80300a97a236d2708d1e0a06cd30977b0de11b6ea6f5b0016ff8a),(4,0x23130382,0x812c10396dcb36d1b08fac0067fac04e980222cf250c0045ef2722db805c6d86440191ba87a),(4,0x83635333,0xdb6064819306113b1463e7be6c98117692d0c88c775e8e21ea),(4,0x35251505,0xdb7c477ec05186cd909b84c926c0e2de80a6ec8c57b83a842),(4,0x6856555,0x181e21d1dd81b0f404db6de848001442f9aa088610986a0088664dc2),(4,0x56362616,0xc0683ed4231b46cdd000a7bec635efec11001597f0d41808fc3d536c0221c2066),(4,0x17078666,0x23230409e404901ccae835172c8003c6f9421b73641680821ec08149fb80a),(4,0x67573727,0x30be628a793c8366e622a3d801b72cc023df485001d2ba311514f3410d9a),(2,0x8777,0x200a2b41325a2011a2)]),(3847816,[(4,0x30201000,0x1b60a02c8fa0ea0123bb0849b706d92992043fec03a7d153399be00258e8836da2),(4,0x1806050,0x383272c14657a4004c337fd0d03a7300ca2f415186d9d182006611db5b186c0d03a0a),(4,0x51312111,0x280214e86284240c3170819200aafdd212d9e5142867db74a6206179406aa2e059fd84a),(4,0x12028161,0x26c38dcee8e4c016afb2661cf7d0cd06c50c1f2802a61e504aa1a36db26),(4,0x62523222,0x481cd911bd72b9e0557a821bb610d0200146f8b9b6059c16a166d844c7f436),(4,0x23130382,0xdffb466d8005aef75b00d007a28c0c89fdb39be3a02177dd4019b64b604f8c7ea),(4,0x83635333,0x378e6e183448078da404e43669859160068fd82440084cdfa9b920133682e),(4,0x35251505,0x1b6d81b61ea91d3d986dbc0153f6800db07361c60374498fcd7434372300549d208c0ce5d842),(4,0x6856555,0xa01a5974098ba5fa0282ec18402218fdd865003986c1b6db079b600ad2fa1a8aec22),(4,0x56362616,0x6c6670fd00400fe9f372804187ea1e6d402140dbc36db16627f07430c326),(4,0x17078666,0x100cabb063005177d526e8d80a373e59bb1e2b68dfa9e0d584d80583d13992),(4,0x67573727,0x9b6a280a6004cdf634836480a94e883605ae594128800710f111a2),(2,0x8777,0x30d032d7a391b474c24a3b50968c721a2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
set_option maxRecDepth 50000 in
def c9rows : List ExplicitEntry := ((c9g0 ++ c9g1) ++ (c9g2 ++ (c9g3 ++ c9g4)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 17)
    (selected : c9mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0)
    (hrange : 6501110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=8) (cut:=7) (depth:=2)
    (prefMode:=c9pref) (by decide) c9rows (by decide +kernel) (goodAppend (goodAppend c9g0ok c9g1ok) (goodAppend c9g2ok (goodAppend c9g3ok c9g4ok))) hp hl selected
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
def c10pref (t : List ℕ) : Bool := decide (t.sum % 2 = 0 ∧ (6501110 ≤ (Nat.ofDigits 10 t)))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(3835392,[(4,0x986985983980,0xc003557b684601c6b29f366c0027be000078dea13532007c56f7f8a6049c560002383a80102d7743669000483fa32861700369f7442),(4,0x967957937907,0x481084f4ef00005eeca056db629b6dcb50d93dfc0036ab5064e43278d3610008de3286d80012a0bdcc4db02f000032af36),(4,0x587387087977,0x36007f0bbfc5917806cdb00019068c99804d0f8000527a80a034ff60004fae94e604e5bf437ef46c1a3bf45a550e01d2ee02218b549fc852),(4,0x987887787687,0x1b1dda1cc00018b7f0db6298075a6e0e237e93007372810674354c1ac07001156a06601c33e0004067a842)]),(3851776,[(4,0x950940930900,0x100b2e3d042011ceb0002f67c81d28072f3c001c2fd54300112792460303f00cac267aad90c219692a6f1161db413605fda2c0004686c2a),(4,0x480380080960,0x30864fc000d5b0c0858069930008139d2400487fbb400fdaf7ae6c0018b9f6a2022e0005453e8cd81eecb7c81b85bfed92),(4,0x980880680580,0x36c000208791a06c001e8ebd5906594c007b17ce1a36cd1855735361ccca22fc4c0d24737490006c8b7da),(4,0x953943933903,0x10db7ed4394c07db800b5b495817cef208e6c5695e1dec6c00daae8266c126bd19182416721ba),(4,0x483383083963,0x36003c43ec8c03c6dd0213038e73d926090466c1048da536d803408f55b616eefc000f83790536c045a8c5e6e),(4,0x983883683583,0x10ecc30037ce5ec882fad1f8000a36f92993c06a19000014f6f84612e82f7b20f43843001682beacca0f4da688780211b3406),(4,0x954944934904,0x6b5f436029264345b6db5080149614faa369d8600409df8536154cbff431c8c2458bd79b339fb00001b49fe2),(4,0x484384084964,0xa18003b6afe8c0f5980088b4b6c51bf9b3b6dba5800035df63600034fbf4447838187000106f21aa0c4a),(4,0x984884684584,0x23af20051875ed994028fae400009d83dd36d9e3d807b16a6df210d346d4c01bb8e000065bec980503eed3602436f64e),(4,0x955945935905,0x360b46999f70800ae6c001087a8127929b6e86fcdb01ea97be2c8004410bd5d85967003c4b0000605c20c66036f63030211b96),(4,0x485385085965,0xa000275f622000c247b68990cb8f9883413080519ffd35cdb37f7001ceb218ad8009637ba6c12a7c9d0c403ee7a72),(4,0x985885685585,0x402f01b6bebf0c8d536010d4a2f71ddb80168efea6c0411f62ee63327fbf4054c08838009274f3001937412),(4,0x956946936906,0x164750010a9f0000d21c81860c8a9e0e80c59fa001f4e60ecc27f0f46494062cac0063b790311b60989287b64db6000dc1ff6),(4,0x486386086966,0x221ed656986db1d5b1e000809f40214000a0d2fa9b6f930308f004056f75001c9700011a6c030803c4b17d92c826267d1a2),(4,0x986886686586,0x36daba34e9c780037be8a6338f30004147c1b2000e491bd136d9ac98acf4349be36df2),(4,0x507407307007,0xc40000240f4736c8e2c73d81b4c04d4a1ec61900643c536d8b6c06cf5f635230eca2c0016e2d41da8be6000429f26),(4,0x37907707607,0x5630c0080f820526c7e585c000340e908d8c600cf6e686d21c8c19a58be8dcd84b587b6e98339743b21045f060bca076),(4,0x637537437337,0x130013af811d9fa0d04141a251c000323f6f906bcf0013ffb866db6d92db78e6c1659f0001157aadb0443187609e),(4,0x347047937737,0x1b03659c0018e3d844b7f46297d71d82726cc4833b7434c022bd7da672e000b33edf61ba48017f56000105363d0ea347ae),(4,0x747647547447,0xdb8d07bb00023fe400c8552e0000545fcb0d8d6c000065bf609c347ae74037e5f4236c0143fdb266835030300004cfb0c98003aa6f46),(4,0x457357057947,0x6c21232ec0936ccc80ea3e9f4736c002e79f29b6de9886000d907f048431ed64c0040a67507392cc7b9d2),(4,0x957757657557,0x8327580132dd084605bb9aff240393f0007b5c000093bc1304a41ed1880000389f930d9b302c93ef88db86),(4,0x567467367067,0x1cc1c8c0bf4316047fce854d800159ffd40c3658001ba750a4db6c34ff9ada0b48005fa6fe481bb57db87cdb56),(4,0x77967767667,0x21801287db64fc6c00010bbd16c01f6de0000c77f06c07c3e000c9da872306066ebe0000441f74c3639864fdc2d93410bb9b2),(4,0x677577477377,0x1b60200b1fd080055f7494db60400b5b21f2a183832487d4c3000f932f8a14a18032cec6ad812cec001207326),(4,0x387087977777,0x1007823da8aef8016a95efd95539830e81c00020e728114dbc66caab21a51b6c02f38001e17a3d300b1be0005e37a3d036000fb27da),(4,0x787687587487,0x73179b781830001d3fdb1f7c700dde7a871b600021c6f37c60ce9a8e6cde836405017ce5230001d6af8243722c39056),(2,0x987887,0x286ce0771b1e283005e6b97e22e6f210e9e9ee16c00271f82)]),(3835520,[(4,0x950930920900,0x1b6c9a13d606000124bc136db93a19258e6d80443619550c001040fa480b24f1a6db62006ee9a80a),(4,0x380280080960,0x980000defe0db819dd2c87c940004a97fca1bf4c0294ec36298b089c0cc8b7dc001f8e920c813400004fcfda),(4,0x980880680580,0x26000227f64c009f631bc5cd8be6960014e53302614b1ed50b2ae6242003248f9de5065893c6000147bb082036e004a87a6a),(4,0x952932922902,0x143606d28e4300ee27526c8371c6c7a4c0acbb000224e14dbc08709342602d1bbda2),(4,0x382282082962,0x3601a96f6a30c00ebede4e2302c1c95fb5b62f9f3e86dd3609191f66400e7dfe6cc31e673dc6b0dcee418a),(4,0x982882682582,0x8d11aef9836c000acbcd9360dc61ce789b6f5317bae0011d737e08000b2cf9b36db0003d33ec90d9a),(4,0x953933923903,0x420790d300059dbce6c2060a8d7fde9b6c00007f7e14005a1379a6d00c7fa1c8145c990c546198419e0022e797d2),(4,0x383283083963,0x8600decd25d8bf43a00000a99e491b60b6dfbcd802bbb3d936000099fe5e227d6040756ccfb12802e6378000ff7ca),(4,0x983883683583,0x1002f45f6c8c007ebee93038b34e82d09f47c00203d0111ba6560c8c04ce2391290024ba5f41187cc75000001387ba),(4,0x955935925905,0x120c0183b7e940166671a46002573c846c00ea300034ecc094c01a70f00003b6f80503709b600d7ac3ed91b76),(4,0x385285085965,0x8c00b2790c732b0407440ff08603200f95b6d800c205ed198215460057370182831e0000fd2f0560df34025840db26),(4,0x985885685585,0x306f1b83d76c0040fbd9308fdf0001457b11b68db6432e37509300641ef930a61e00b663fe5b6d1e),(4,0x956936926906,0x2d46c00022bfd4db00bc3985b4d93a87c00128e90f6d80243f000299f63a4004d1f6c00012fde460339fe7c91801ceec000145fcb9bde7004412ffe2),(4,0x386286086966,0x4007a11ca460cd2b61ea40a9cf800304afe902b2fdb74db6ed6022ae8649b683ff30b00002d9ed76db76),(4,0x986886686586,0x6c0c0f81b601aa275801e60b38643d36c012d8e96381300b338dedb60001e2ff933cb840000a5ef74830e2f9957ba),(4,0x507307207007,0x67eb3c00b07d88230a95b9a385300edbdbac037dd8749b110d80d9bc001e5361136c00164faa07e180329d41f2),(4,0x27907707607,0x80004d6f703001183ba1360ba179821b6dbb4d8069393d9bb60306fe6e99698300283dcdcc1a8f8011c3dd2),(4,0x627527327227,0x4d41243600cbe71b248324e7fd7ce060100498003c71ca8a06d93200026a7e36d5ba0237efe),(4,0x237037927727,0x680005bdfb336dab9801a17e44452e6d8a635bda33201a34c00120753cd80853457da045de002f3fba6),(4,0x737637537337,0x4d94111027b769b601233c000362eb58374f36e9387600bf5e8402060002d979a6d8094a687c5992cc0177ba86a),(4,0x357257057937,0xdb635576e86eb0b36c8000167fe2283507821d2031d7507454ce7208180139ac0000e13c9936c1c86daa),(4,0x957757657557,0x11b783c6e000aa3d833420c17e8dc36160118fa0db2c49558010bbd46c01044fd514000a35cf466d9a),(4,0x567367267067,0x236610500acb8ffb02e6d06c22d80580b21e96a80bcaf506c731538ddc8f3011a9f0000fbffc336c0018f7b06),(4,0x77967767667,0x138ba83766ca02c72460014b79dc88c0032c17ab4013f8f819907bcc6c00044fcca8007869fb66c03cab27c1d91aa),(4,0x677577377277,0x218044dc20666c021ad5e28455e02139d1498990d839b600c61800227f018038d6000be9d88806bce00270d41a3641cdd07b06),(4,0x287087977777,0x46d8c53d55b1044979800a5cf79a084bd8296eb7626c5cbdab852619a8e7a85246df39e3b837000443a3a201e7f1a),(4,0x787687587387,0x6c0678d8720418ba1cb2e7e0614ff62f20c17d760022e1b089a0400018f788800048a79a6db6c85036dc2),(2,0x987887,0x36c00938af536db0002837c926c6dc2)]),(3843712,[(4,0x950930920900,0x906d80001b4fd1b603223dfa4577c8000e29fb34004be42f566d81e6336fc880b22d40000047fe0a04ffe0067cf7e66081b2),(4,0x380280080960,0x18c0da3f16712887405bf5bd922000032dfc2203000c23dd9b6de101ec305bfecbe4cd80207f600c16cb20001339f82),(4,0x980880680580,0x583302db800222ee4400425cee450df26dbc4c006992fa88098cf5076984413db04129bc02ea27db2),(4,0x952932922902,0x36d8001631fa9307ba3180003d4f729b6c13450ae6160058afc00a9dfe09b30f1ba0000ad3ff4e86daa8a000205c3feb6004319f9a),(4,0x382282082962,0xd8002659fe60120dec136a822f40191ba61854968dc36cd2d4ce47e241b8d03cc9d4192),(4,0x982882682582,0xc118d841628063a0efdbb2c37427e810823edd3992887270046ae60dd9b020fdf7a98faffb00007d6fc6),(4,0x953933923903,0x1b60084803ec8c36c0000b9fd9243b01c4e430000761f47300c7ff439536007332de86104a18000c3fa353830077a6f66c8e5e),(4,0x383283083963,0x42ec73c00bb787e91b019cffa08a850710ff001118d3090ae3282e3794005d3be604a8284976437698c22180064190da36c4341333016),(4,0x983883683583,0x19fec86c161b019cf960374405056f488c0d6f679842a0d5939a9b682ad2cf9924c02a6fc000317f11b00016177e2),(4,0x955935925905,0x35cd89b1b0044730000560e248719000fe5f800010ff8246b8199e3736c1a1e47b04c8c92004d51feb40f6f4712),(4,0x385285085965,0x4db04edb4000104fe581fe50d80027bafb486007e2efe6c39660113e4315836ff8000076df6e236850d412727bc712),(4,0x985885685585,0x6b0346ccd8001f26000051bfa98a3af0374665f646b56d4f1fd835b8996a7785ca91bceb6c81957370002679e06),(4,0x956936926906,0x4660c1d67adec140029f67be530451ec0000d8dfd186db0002627b3236c1b6c00a6f1e8d43150aad1ba6c833671742),(4,0x386286086966,0xc2beefa14606d5deda2641eec00671ed14c321b6ae6d01de94c0006387888db04dd022f95be268cc056877982),(4,0x986886686586,0x258000088bc0406fd3800273f6253600f9eafccc310b003c9736eac0553b60010bb30610db041f96bee849ae6a450c000236fb2),(4,0x507307207007,0x4364c576a4e05254db121f1e6c48a0600d78bf6ac4027ff74b6c02488afaaa82f365a8011b010a71e79a),(4,0x27907707607,0x141b27b6db2906db6966291f4723600bcb7eac98000871e26d8001e1bed9967db001a69c8460025678a),(4,0x627527327227,0x1b603a439062db30891b00971caf6db3676086619e0000384ff6db60007377c910c03ac8c00040af0181949800b87e46),(4,0x237037927727,0xcc111191ad8e3600d097d9b10c198b39d1000b8dc6a6d80003f67c2566b801bef131800138bf8146f016339bfb6),(4,0x737637537337,0x360017c3da3607a5773986430d399040047dd8000e8af126d80005c4fc26e11386600027b3cc2e3601fdf0002256f56),(4,0x357257057937,0x60287b6000191e61e645034ea780104ffcc01040c01bda9f27128c60e0000593c8c40d26aa9fc64360039b48f14c004e1e2616eff02da8a1fe2),(4,0x957757657557,0x236688fc9ccd186c00b47e0001499e01a77b14255d3ad10c036cf686db6c003bbfd226d58203e3462b198004ebf1a),(4,0x567367267067,0x26b3d3f956c002cd3e1cd0308010985f98506e984271f6a940dab3600dcde0001faf04517edb003372afcbe),(4,0x77967767667,0x8041fd18000b4ffcc606fb3c0050bb0d82460cc9c3be5224ab476b282dcc2958c0032ef0186edcdb0045767d8c002387b36),(4,0x677577377277,0xdb6d91b60024affea200cffc0023ff66db00a6064fe39b04fec20744010ff8001067e319368d56d8000547fa2),(4,0x287087977777,0xd800013efc930600122fb236ce001c20f711a50896001c04f8936db666d82d1de00063f72b230104300084fad86b9cd82),(4,0x787687587387,0x183003540179820470447dbc004446fa13603dc73095400087ef60e20013b3b5b12407e0008043cd970eb0027fe7631d79a2),(2,0x987887,0x2159cdb330b69e870c43007283fa360be5be76)]),(3851904,[(4,0x400300200000,0x6c5cb7001bef3710000805e29c6f7d794d80002b2f56db2f3dff0001aab9a1fd300007a87e3309e33000f3f90324e07c39d57ea),(4,0x20900600500,0xdb6c5b2355430002df3c4db64c393e0003707b18943000041e7b14124fa3b4259e17307e8c0159f21eb6dba),(4,0x520420320220,0x22e9f700312dca80596f00075bbf0cdb0356a9c00009fb81908c2a233813604611bdbc38a7b0e58800527ec4de048cade802),(4,0x230030920620,0x6006207da0800027f79a6c000c2a7fadb6c950c271865f7ccc00030fff445ee60000b2af45b60028afa6),(4,0x630530430330,0x7ecd8002e85fead980000d43c130472a53180578e24d838fea9f6c340bd8018e1efdd10d9801a0e780006c3cc25460de),(4,0x340240040930,0x7283803b1095fc6194cf00008c7cdccc3320002447e51cb37003e057e8db60859aeec23f360a3dcfda2436dd2),(4,0x940640540440,0xd8063963c5b023143bd8228192ea2ec09b00607e0000c1bf58801ecd1df436c000bf478a2360000fb3fa98015905fd6),(4,0x450350250050,0x1b6e0cfeb798001307f44aaf21b44400015ac78228de001913c050be40011f73c5237680060d800110ee02a823347b01b0ae),(4,0x60950650550,0x60b5dedd2db009a547cdc4664b05e732601a953e89b00414c00083780885086f9304d1772),(4,0x560460360260,0x18600088bdbb48307432ed792600f6be000bcf6f94d9f6dc000813df2a839c8f50976d404ce4bc6604d000278fb2141ca),(4,0x280080960660,0x6d80000bb7fca1b269b001e3dea98138051ba3d44008fa47b1b04617fd924144468c8a82fad2712),(4,0x680580480380,0x6c060c2fb045062e28008e730000fc6612b042ea6a0d1236d89b789b6002861faa80717f000338fdde),(4,0x202002980880,0xd814ebc00ad52799021cf00160730371f4f8017292f33113e700016d37f910c027ace0000ffdd25800268a43c110c0094fdfd24a1c007da3fd5e),(4,0x602502402302,0x6d03430d102aefaaa18050edb0c2877007e3b99374483669b00b8df4b300bf75818a),(4,0x322222022902,0x584700ea5e8786c05e021ed83309abe872d023b7f68cdb62a27ca006eae107fb283429c74e11427e00adb6c5a),(4,0x922622522422,0x1b007121800032dd18c36004b20cf04d80014bdee48ad80aa3914d2f8d33504311c3b0d8b3c64fcee78e46d8a),(4,0x432332232032,0xdb6d14366cd9c0f1d36188db6e98746fb76510f60c759bd688608463e43286a),(4,0x42932632532,0x8084f17b336c000b6fe2cd98a6c60004ad7473903616a8e0071c3619cd91e7836c5a8c28860081360923044e1f000138bea500c24d1aa),(4,0x542442342242,0x308a2c00b89cd4c580e19b609207da260046d3ed51806b0f800725d8958fd805bfc6a0e4ef9998088b456),(4,0x252052942642,0xd845f40df736d81617aafc9304d4f0011f67c461b266c061dfb6c0809b2bc000084ff9a401c7d73050d80783f00029be8ae),(4,0x652552452352,0x80893b5c410637c6b474f93a1b61a6b0739b6db44a4ff3940003941e09b0010f8f662180d0b98a),(4,0x362262062952,0x4e5249e60e60b979e09e1e874c33b7706d9a80dc2b21b8732e35600641c87eb0521775a),(4,0x962662562462,0x136636010b95107efb18931a66380148afb91a078000dacf7622008ed26a006c02fed800147be84c0866db6dda),(4,0x482382282082,0xa1ba66d8b3604a3e3dae97b78019774369b6db8360023d60001097c2322b831a0413f0b072cd1f2),(4,0x982882682582,0x2135cdd9b6d8a610b6a0001e7bfe4d80001913fd236000e8bd900285e824d80382e83d5a04380002583d92),(4,0x403303203003,0x2836d1b6db60e46db26d8013ffb066cd1686002a6fd181005f605fe69b686e05757b478e),(4,0x23903603503,0x8000f95e2d80a4f506e52839aa521b6682f6dbc4c2b698011c7c868db0158be000534381360313637fa360011c30000434f66),(4,0x523423323223,0x1b000f6afe26002ef40f7480259fd64628b66c00033cd8a5b00ea97b85b005a55ff26c03b0f8001091fa33fd1ba6),(4,0x233033923623,0x3d3688d19b6db6098605c54e0003bd1d00a6cd9b000050bf240317f60000bc3fc860d8000db47b34006c9bdba),(4,0x633533433333,0x1b004935f6090c8d5201564d57c8b334602591fd0880215b6fd9b6d9229bf00136df2b6dbd6),(4,0x343243043933,0x10863abffdec318be5b800a9980001d873a4db6e50d8a6d8002fabea2008aef0000d9b812615577700003abcc094602aa702),(4,0x943643543443,0x50521dc002ede8130af6e9b6c00016cbfd6c1270709e29b000af1fab0c001af7f60986eeb9ba26dd2),(4,0x453353253053,0x6c861b41fbd28a1fc00ce8e0001d21e090006d9ebc4c5a01c00004a1f9738473827790e18c39802bfded5230fca07e13500f663e16),(4,0x63953653553,0x180958bda24042ce606088d9336c1c5fae646db6cd323000264efa9b01e1721b2),(4,0x563463363263,0x2300e57ac781b60002cffbf4c0f43a842c6c9f00487e000191381080a0fbf9f5283004c64f46831a17b22a66028dd00048d07ca),(4,0x283083963663,0xd80001f67c09bad8683d0dabc2edf8008dbec9b6ca41087e536d800e4f6000059ff2d9779fc05fd023d99c180005857b2),(4,0x683583483383,0x62b809ab47ec7c130060ab00006bba3b36c49729dc06d8057f05e890198c73336e5cdb004e4f011b000921782),(4,0x204004983883,0x6db1987de701b04d89da7ea6da3b6d02913390c9e3103a353b98db60a8600092fee6db36),(4,0x604504404304,0x1b6db0ba8721b56c0d2e3d29b0af28c000737d2b003d1f4628c36f0851a3063cee6dbc26da2),(4,0x324224024904,0xd940a643e26c13cc043a1f0003bb7c4d01ea7c012efe3ee6033b274298023d7b6460ca7c00e96fe9271e8c48069f70f9be),(4,0x924624524424,0x4c0b67c83e06db136b76bb9983ed7d0c5944701537457f59b5026ed4e67e6c001fde0000649f6cd8003bbf918a343c003d1f9cbe),(4,0x434334234034,0x86db786d827859af844680e0b8fa3110095a8afc530b4bf60011ae7f95b0204f60003c80f160837c31b8eef606d8002017ea),(4,0x44934634534,0x36c07ba9fb6200a89b3f09b6cc89bc01e6d9ee98124b3011a764300793cb95288f54ebce8da314bb870001c97e96),(4,0x544444344244,0x68004e54682b6db0084bd929b6061762da226c1995de1031236ca7f1f00081f74a6d8269461e8a011a7aeb6),(4,0x254054944644,0xdb6dbb6db6db644c7cc10163df9621800140faacd825d000002e8fc4d80d1a8cfd5236c1e9800429782),(4,0x654554454354,0x6db0019f97fed370c9800041dbd0d98c1a5a304db600055de4d20dab90116deb3514e),(4,0x364264064954,0xd37a48424c73906098535dc002ceb302658f90dba6d80014cff54a36e000bb5cf66040c47d37b90576dd2),(4,0x964664564464,0xc030229ea10001927bc4c00ca7b08c04cdf000449ea18a2844f619100c83d0000828078a48475f5bc6ea02bf13f72),(4,0x484384284084,0x31dee3001e38ed4e40282781cc880821efc4369bbde0004887b55832057617e87e7336becf53cd80035cf75803d4fb66),(4,0x984884684584,0x600a508bf640b0df6fd9b29cfcd8848c5c40035e7000157fd026db7aa0573e6d5b212),(4,0x405305205005,0x30db9180017ce0000425f6e4c99da29b026db7a40ff5c0c0069affab50c00066afeb08bb9b789180a88c0021839c2),(4,0x25905605505,0x10dbc087a980e1b3af06d8030df800090a6c43880586b457a021834d536c5853dfc2d013f7b000578efca),(4,0x525425325225,0x6d80092ff069c29bb4302f400001957932f3f9c1e11c22c0008f274d03fc57e721b1a0732f627976c7a),(4,0x235035925625,0x2a070066fa2f50ca2d860c40011dfdb36c01c72ffb988e1f4471407f30000059d7cb593b1ac001ce3990228fbfdf2),(4,0x635535435335,0x21b50202c86edb009bc3db262921a00002f0fb1b6d8007b5ed13610e1af23b6db6cd0179f1ad8736da6fe581fe),(4,0x345245045935,0x600109dccb0addc016530000c0fad81fe50c437530f3b30005fff5b8c21c8014d08fe9b689b44ae7cce010c0058b8bf8e),(4,0x945645545445,0x2c000e046bc4db0dff7deb4d87a3c00b7f08000024d7eee1d87000031ebe92826fd2fe7c8346237860e2ac0048c712),(4,0x455355255055,0x1314c8a990c421926c00681c000227fbc23027e1b0000fa5d8d207f9860001e07ea6da26d8052bb9cd828d799a),(4,0x65955655555,0x3140583f9e00010971a46db4446de36db14d802f9394c36c0000a49e8a64c72d8009929a69b6d92),(4,0x565465365265,0x130016d0f70d811f63c2d36d88c0bc6af70c43600438fc5b6d8487e95df40ff2300025af8b345ec01589e06),(4,0x285085965665,0x9b66b6d682f1f71266ca8e504cfed8336c5330135031002387ddab33647a960354f99a),(4,0x685585485385,0x141fd1d104b4a4dfa3197346dce1e0d5c0022f1e64db7a580103da731ddb00ea39b17a1b6c46253d86dc01fe),(4,0x206006985885,0x829c02d6e556099a400b32fd88d80000f17c93059fa20436e530571f600057df128d83dd97dd2e),(4,0x606506406306,0x360023cfd443000115bdf26c29734e000101fd046c004ecbf83cdb0007cdecd9830c768478d360c5553c000b3a3ade60002bcfd2),(4,0x326226026906,0x1804fec009f7b0c56c01202bf49b6cc3abcc000030ff44d835840c000d079936db72a7a02af01b026dda),(4,0x926626526426,0x603052dff99010cd0f7c903ad5801742e851b6c92620e8f99801f0ec5ada0085fc74398336b800a88e6ed23bfd000079abe2e),(4,0x436336236036,0x8541d1f98a06890020e38000d1ae445c09c00d6bf9dd300008abc8d9c23a76352206ec3a4ffb80905a326),(4,0x46936636536,0x8db5141b00257ef7f38c5f203d7efaff6e7ebb000babdb766db60b923986230d1f1005085e86a4dd2),(4,0x546446346246,0xa1800df380004a4f45b0000860f84db00a1ed8000487f0260c00187fbc794300008bffcb6c24dcc9f1a30d9017fcb8db40e),(4,0x256056946646,0xd80125781403f33600023f9ce987caf6000091bfc646f110c0649fc2b6c24ecfc0f8a0c00a1c57f4cc10cafe856),(4,0x656556456356,0x36d120081639064db6ece31e5390c9cf02a191cee419e60659c9a5a4c18751c6e),(4,0x366266066956,0x36a822f39302679b00009fb99101d43c0080fee641859e17df826c0a75cd82008979dffbc9b226de2),(4,0x966666566466,0x1860015b43dd061378002edf629b61aa68c70001b47ac5036db366db1236c65d8bb8d36c00032df83000159793e),(4,0x486386286086,0x2a06ef91d199366cc437ae41b94f70227e8c9b1ed92ec3018f4b0000bf78520006bcc0000c1bc17b4a7e60e16),(4,0x986886686586,0x2837e605b7f6ce698ac18d2f0002fa72a860fd30035c3fc6618309bfa29b6dd2),(4,0x407307207007,0x18360000e9bf82e5d8000f9bdfb4b064b6c000641f6cd865801798c86cf80187dcd52303375b0001f02e2230249f004493f6ee),(4,0x907707607507,0x86006ca70000a22f7302c96f4a6db949776d1db1e477991893f8ff6a81036092afb8d6c006b27b2),(4,0x427327227027,0x430023afc0c0deaec32227e6049b2bd6980596f6d11a2d802e8e836004e8afe4c1ac9a3850c00ea3000254f60e),(4,0x927727627527,0xc004bb3d99b6001bbd3ed981b331e00003a5f579022b1f2221c02e8f5c66d800207f6889b2b4c50db70e),(4,0x437337237037,0x402bbc878611bb800d1035fc8808c67a1a84003b77fe09860ade0004a3a0b20109ac002a0723f086e16db00027b9e0e),(4,0x937737637537,0xd0e0f9b8000af1ca6d80253e0003fdd6836cf004c53d88375600de39936c092a18f06db001450cfe3a46a6d82),(4,0x447347247047,0x160c007d057c2c305fca066ca301502fd3530016b7b2980203f452c016f98004feee79b6d510db56),(4,0x947747647547,0x32eea00004560fc201caf9ca3aac8000c3f7ea685c02d3b800116fdacd0f30de00096384d800e44bd1364287010c00011f38d46db96),(4,0x457357257057,0x4dc61b54d8003c1efdd03daf8003917dbb28002cf9f4181346e00306d19981bee8e441095664a722),(4,0x957757657557,0x3600290cf820000c9bc16db4684f4990dd26c0cf9c5ec9b615ffbcd92402cf975fb3005dee0004b371a),(4,0x467367267067,0x46db64b6db00023e3e2d360022efd26060038760001313c539e721b00026b7b25b6cda6db000237d7ea315c80380d4df92),(4,0x967767667567,0xff6906a44da364b3b79da8315bf3030899b800326e807236a649f0007cf981280050a3dc330065f3d8246000240fe6),(4,0x477377277077,0x31a3a0001d6fd4e82eba8e863f39c01d9ce6640009c0f342001771e00007edeafb6c00335e1e69b099d429fe09ebe01e2b7b66),(4,0x977777677577,0x26ccd44260ba17e000a289f35b0015e33fa330c23a942e54c1805583fc6c38d600de5d86c3dd17ff3a),(4,0x487387287087,0x4d9746dd4032cf60e536c08c077377f2e46d800f17f01426c9c509f9b34d803c32f7c0c02d1da5a),(4,0x887787687587,0xa0c6015774140406f73e4c6a19c00207eb30f40fbd44360a860000b03e53616c23dc8028cca24760d9e),(1,0x987,0x4100009edbdcc0cedf00104627fa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(3850248,[(4,0x950940910900,0x6c01615800165b6296134ff0006f17e8982c468c497314c57000251ff04c1f61b869b7c992),(4,0x480180080960,0x4d9995bf00033039d10da39b6646c18f0bf4a306dcaa180084fc19b0003841e06d442),(4,0x980880680580,0x100bbdc005aecc2cf1cd238002a7f126dcf91800addcc31d00030ff1466978027d6c0130079efa90a00005fbed8200b20762),(4,0x951941911901,0x551ec3ab75e536c03119ec9a60871801eef7a86daa400bf9f6e1089363e85f000821980a859a00011ff82),(4,0x481181081961,0x61d35c0003263dc60da01a821f22400065beccc047feedc980029bfc0801126001fed1d10d72bb99831306),(4,0x981881681581,0x6d9f14223b042383804abe000207ef5d03024cf57c09b7490c00628b98000d10fa64c001647d0a1b2),(4,0x954944914904,0x3298a2fec046d5a724317d1d3901fa18240fb369ee0c06901ed536c00b5cdf2340c0096f77e2),(4,0x484184084964,0x2203723ca60267cc1b242c14b0b183001214c6097b6c1efcbd46d800b7bfa9b07773f88d82f23ec7a),(4,0x984884684584,0x1b022913628c4524c006a1f6a300eb1f6610dd2a0273bc00b63fc1a8280a8060d8a446cc60c0c54bd64306),(4,0x955945915905,0x1b61b61c9272b473600204fa53012b5e000264fd9db6e9b00fefb109f7805cfd0d82636c8e002f3f2188a060168e0f9a),(4,0x485185085965,0xd80be4c00128fb2286e481fe221d009887b14419daf95141b83600037bf766c75caf19b00140f82),(4,0x985885685585,0x460003e7f7840259f987a6c0864f6c930002dff6428df21c0b3f808ffa1136001763e6609a3e001579faa),(4,0x956946916906,0x141801cf3f4edb84d80ec5d3fe6082098006c35ce91b6a5eaa8701855fe0043fcd120402d1800434cfa11da),(4,0x486186086966,0x1b61f4938006c31a69b6262cbe44d8c1cb2140a7fbb672a46da91b7e9b435ea2b7436dd2),(4,0x986886686586,0xdb6aa280ff54f6252005f5750a2f74360cdb636d9200e7cf462cab9802ba1bf36),(4,0x507407107007,0x36010795ecf48365bff87ec533607eaae00012c696ed80911d010bc3804b5e6e8d8036325f4a42808a2a1a40c4dda),(4,0x17907707607,0x85fa000a13fe0da42936c00517e26db27a0d40f9ba9b26d93148ff91964761c2),(4,0x617517417117,0x36807c6b7c4c577c8386cbe97d1b05810b78017371e4c800511f898d9804a3ce52601af3000425c268002db5fda),(4,0x147047917717,0x4d8319d5d8571b46aa6c2f3376a144802dd7003daf0b10d89b6c1846990002a2ff9ac000032afd6),(4,0x747647547447,0x36c00c47808cd36edb65555f50a460d8c0f1700015e380c03ef6fda2413bce8c0a4cf60e),(4,0x457157057947,0xdb0005c9fa60e87ee99b1a4fd800811ec511b7291800ea5f17b040fcdbb36e936002497ba),(4,0x957757657557,0x36c001723e440871c2b20c8541f98b9b6d839901d0be6000103f2ac037ee4543600479f9a384c86d92),(4,0x567467167067,0x36d0c01446c126db6026b3a3b4506d811d00c1614e1428e7362b6d9a),(4,0x77967767667,0x1ad6c04623d8464db64cade02e03ce8400a4fe000910f22716a17785e6d800a1fee0600058eefe6),(4,0x677577477177,0x8181637470260000585fe19b0007771e2ed2594f31ea4db78a30944e60d9d20d161c6fb000bc9f02),(4,0x187087977777,0x3647957a4d82bdc87b110db70c0a06aad4797406236ecd9dc5bb8190527f842987472),(4,0x787687587487,0xc24d18015df7b186afb9523706db4056677a8732880f98ab88db7ef6e642dfc1ec02c1083daa),(2,0x987887,0x401c9607b4524461b68b01067d8a)]),(3838472,[(4,0x986985981980,0x46c349eef1b1ce3506f94c131a1d4d400854fe829b60014fd791b6db6c523600a6f37b989a7cc09e),(4,0x967957917907,0x1b00019e7eb6054cf001686de48c36d8db02e07a5a237ca58d6c7b3004e2ec09b6ae),(4,0x587187087977,0x2312c0d00e024d834c8c8fd0d80c001a5b434d8d5b40f98c1619edab1800340f136281ba),(4,0x987887787687,0x6c00d12dec6db003829ff49b0eb62f4a36853600099bd429bfd00033b70f648d80130eff330b07e41f2)]),(3839496,[(4,0x950930910900,0xb61f00ae0b8d8840af107bd24337fb5e65a689000c9d7aa600fac87c31727013a70be014939bd6),(4,0x380180080960,0xdb709b7acdb02c8bfb4f50c000c99f77cc5e9708664b462d3626b96000387688c1591801ae73a),(4,0x980880680580,0xa012bed8001d1779b6201459e34c00ff7b75a41ea6c01fd38000c11d86e80497286a06c9b2350bce344e86),(4,0x951931911901,0xd8036dcde4341c8003d43c910014c7d91366cd81afa17ecb0f3639fa483612e1bf45600529a02),(4,0x381181081961,0x40002a2fa141b60881344b00159fa8c831dbe4b8550c8519e7610016444bf141eb7d1b0180113f2a),(4,0x981881681581,0x140d5cf4a11126906488304d3ee4410000510f430131fb3730d800ddf3f8c09efedbb6),(4,0x953933913903,0xdb6c5615a1fd0891b240f35d0981b0b47eac596d00041e97808c3645bb91ec02481b6127de4d4116c013db7c2),(4,0x383183083963,0x30034f6000594d8c360bd9e0000e8be1d436011d37400480029335bc54c4986f000798e510c1028e000ec3dacd8414afedcb236db2),(4,0x983883683583,0x1b00150dfa18c046795cc530fa1cdd60343ec336400842e9368923002472fc3434f2f000abed8d6),(4,0x955935915905,0x1a66cc01d433dd360103fb706d05f33da69efc8107980113f0933c1a7a1b164cb08d590d5db640e39b86),(4,0x385185085965,0x12a6c01527c00049afb5360375a75136c5240c19876000977c2b2d26d8c79b60cc65c9f32),(4,0x985885685585,0x198e339b9b61f2effdecc360a001471e29a730030974336d48dc0c65b772),(4,0x956936916906,0xdb1f29641d084c1635361b94c021fb000240ed730407e69682060014cfe4506f9236de91b26),(4,0x386186086966,0x1b00355be198000fefa280203f301741b65400b75d1e49b68cc3028f5d3e230da2),(4,0x986886686586,0x4600465ec1d69136da28dae436d1910001b27f740d55efd9368d810671a),(4,0x507307107007,0xd801b17b210c00389fa64d934ec0cf3506f19b352d39e4462dd0000d277fb9413b0020ce62506db26),(4,0x17907707607,0x69758e6a9a6232c5d894c3000bbafaa6d800d2dea902879b0721b6e9886d0092ce70120d9a),(4,0x617517317117,0x2000187f9a5000b4efb7505b53003b8ba563e18f6e5a6f5434603a853d0f141801357432e08898173a),(4,0x137037917717,0x1022278fb1a3b139b862215542b74ad919b91b6d881d9bf3d6236d1c400061f782),(4,0x737637537337,0x6193e600131ec00c1b6e16c296773b5201b0041a75336008f17505237b6ed0630f50145a0a741c5c2d7000c4b6618e),(4,0x357157057937,0x605c9edc26aa321926c30cd1a40863e7bc00e157b93241a7003aa6ef36dca40045b0fdadb6c8103421f62),(4,0x957757657557,0x306dbf76cc6218360005e5f3307d0e608c3464000f9bdaa46e96c01010f8a),(4,0x567367167067,0x86d6713caf02c2e67003fee8f936004bb5e421b10120798226c00361f8a40706be7e98849ed8c518004e07ba),(4,0x77967767667,0xdb953c501d56c51b60056a33d1201410e13002193000815d875b70980225bdaa),(4,0x677577377177,0x4601dcf79430035f7d936db46c37b3c005857f336c00e39c000326e1362ac683d8cb6543affe8ab6dba6),(4,0x187087977777,0x6db0055ff53730658cde96db032cdf90081b0223a5c6f4857a2f00051eef1807b0b001f273a60808f460cc498f982),(4,0x787687587387,0x6c027f741180a2b00142f22201d7ed88358126c002ccf15b001bd4f6440020f2fb6060110f7a),(2,0x987887,0x1ad3bcc0c41e000ac73c93da551d3e336db26)]),(3847688,[(4,0x950930910900,0x1262b0c02a8fafb5b01bc7fb450c37251e14d99f91bcc8db14c63d6c36c6155d3db66e),(4,0x380180080960,0x300004617d09bbe0191361b2357340004acfa141b1736d989bf3081da50dba3605ba7c7ca),(4,0x980880680580,0xdb4e8df000f87e0305b97b27235c720f843f4d800403fd086dbe660851801d2f602900b973d816),(4,0x951931911901,0x136000196f99b403c6e0e54800a0f27b0393f0603e03e698278f354d8001e25e6932f2db9c630c412370003a5eb6),(4,0x381181081961,0x2002e36000267e84c56c026a287d1b01c8038587b8e8029a4ffc080085bdc3124041581d14edc17e39f74a),(4,0x981881681581,0xc30ed70a5f65805aa990d163497cc002383e0a1b066f877e6a6da366482f60d2e4c106760ab600302efa2),(4,0x953933913903,0x8ca655f308d8ba01ef9c002329d46d8d79807a1cc11a9d8603006bce001bcb21ab20061f7372c1821403741a),(4,0x383183083963,0xc3002e0c7c4266f8037bc7e3e6c007713c1edb6d1a72b6e1100529e000dd03e900c365edc2),(4,0x983883683583,0x506c550c00cb5ec528185169de6c850001a2c7d3b01f31469459c698e0cdf641fd321b86),(4,0x955935915905,0x8051bedb328000225bd90b99d86c421b7cfcc090a6c000120fc0d9c798f9cc9b6d8a0c0129afff2),(4,0x385185085965,0x6ec08805f9ec5a3111ece0001f8e4446c4481d21003e90f2a4602fee0010b3812987000986f31a06da2),(4,0x985885685585,0x436e1d36291080527f79b6c2e6fd4d8666009f77fcc2e19edb549f38802b743dea),(4,0x956936916906,0x20005b6faa9b64464ef1c7c44007c37bb620288bf704138c7e000449e2f987271c4619b1803a1e00026b702),(4,0x386186086966,0x39010983cd87a5001c4f8003e7f04914d000ec4f6500f7068f136850662cf4b8204d0000637fd36c43336dda),(4,0x986886686586,0x2087ca8222cc071336d891b6406487ce8863c4e6c000e7cea360779cc9300030bf54802abe16),(4,0x507307107007,0x7343a288f301458f7819bb36f74d94281e001008d60a48c1360223b75886e861ca7be84407c02b32b99618d23992),(4,0x17907707607,0x1180bf70010b6a0c4db6010de1f042000784fc1af4db06fdcf52cc2248364686cce8722),(4,0x617517317117,0x23a40cbce68d02d5630002cb6612b049b5800810fa99b043892e026cfbc3e6c3048c3072f8161406c00947d1fa),(4,0x137037917717,0x40477cc18db705633a51002ca977a26ce1201703fa699071e8dc86d3260ae89e56a000023d792),(4,0x737637537337,0x3005bb68c09857e6cd837cd8c086ffd00003fbe09600bacb00124b8546c000260f05042dd80099bd866661a2),(4,0x357157057937,0x6d9b10002057f1913f30194f320bcf400012b9fcb6001a9a79a7432497e2d1d314637e36),(4,0x957757657557,0x1bbfc0260f8000821ca100428f6ca6a4f335065b601b74f60843fc000c83da3c0011327b266c2386780009fb60cd8002f18fc6),(4,0x567367167067,0x9a30f2051e436d82621e300419ee616a89800b58660cd20d808c36e236d019a9bd291387004d0ffc4a00faff2a),(4,0x77967767667,0x1b6f4d8007e3db04581fa96a1ba617ebadec02010d46bf97cd9008d7afc6d00963d92),(4,0x677577377177,0x20022e31f02300a6bbb04986ddb07b5d0c9b0070ede4d93f1362d36d80067f7f93206003329f9a),(4,0x187087977777,0xe4bc0030e3dba43ebfcf19b136e5c0023ddd0e99003b789e4736000b9f3fcd4260d77d8a6dfa),(4,0x787687587387,0xdb010459fe4a60e8d15b9c3005cd80002edf64801f3f801832fe0c66d7003a5bb166c051be60cc695e2803ebe61d66c194ec3a),(2,0x987887,0x61825ae350609180ed6c7591aa)]),(3838024,[(4,0x986985981980,0x283008b1c0013eb44328360e2f13d835013360096399a6db6001e2be0b6c0125700022ad093a010818f282cde4200b90b6),(4,0x967957917907,0x301665f666895be87536003d37894184ab4a363d918171fd401b5803f152580743e8646d07cd69a02),(4,0x587187087977,0xae368e8d919d4300f77a05e01a43dbe7883408401763ec59b6e88c12d55a2a),(4,0x987887787687,0x303be69edb6cdd37e98005c4d8c6a0a80a455a836c8419d0003e34f136008ada1a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(3834440,[(4,0x986985981980,0xa0460153da429b0021071a72c30568001fdfb136029b6b50d5326060dfa),(4,0x967957917907,0xdb6d45416501b8a000d1fac04b088179072908274c7d822db6498b89694b01697a52),(4,0x587187087977,0x119075ae8170917494812b3583c509c50c4a25b029a7d0ccb0e60114ba40456aee80e),(4,0x987887787687,0x13007e17a34c06a02f6ce661530c6800923a81a0818966e9c809a8a45060ecec9b04c28dfa0de)]),(3850824,[(4,0x950940910900,0xdb6060e15f6e8bb7218b90184480ed3fdb711e39546f800c5fa32c0defd92),(4,0x480180080960,0xc835880720040014cfc930e736866c185bf40a27db481003f56d8848c01eb7f15b01306d06a),(4,0x980880680580,0x30a079e41464d54360e6cd4c09172808d80745b02cd904c900a),(4,0x951941911901,0x320ada7ec61b6dd923180fc3a1bba3a028f81ac1c91b8541087ee1a533261ff90373023ada42),(4,0x481181081961,0x407e53e886c07bbf41b0c18b0eafb40a7230005ade6334700cfba126db457ce90001f27422),(4,0x981881681581,0xc0238bdb0c00b58610538c8344037a841d1aa46dcac19368ab25d46a062812),(4,0x954944914904,0x81e86d004120e6d2046d8a74129ef4d21615579826d3012c0c37fc832),(4,0x484184084964,0x865364bd2d36006f51743bcd83d0dd3d1a6bcdb29b6c97ee8dba4c29eda2ad80a5f9c2),(4,0x984884684584,0x6db066464c07d5de43920db00146fe250d0b0284a62148e420c54f7a4a),(4,0x955945915905,0xc2ae6c013f68c99c3906ba2c8d8b91b002d6e42c21b4531a423d8a0ed673e6),(4,0x485185085965,0x286c14e6f00b51a039b4410c926511e88e007f9869063283a6112e5a82289f44852),(4,0x985885685585,0x30003e4d20d80152beacc0ec8ea049400113e104336465c3da0430a22ec213600ce074730db16),(4,0x956946916906,0x286a102743f5b4220bd809806ead439218e58281d894c1170d3c10300560ec02),(4,0x486186086966,0x30e48c0088bdfa880780dacfd25205e7b8788da2db6f4c02a4fd012),(4,0x986886686586,0x14355b6c1af7ba5b300bab083546dab4487eca0e32c128414210e38f386),(4,0x507407107007,0xa000222f508709b281ad8014c3dea600c47e41cc084ef6ecc89edc00495d2480490720ce),(4,0x17907707607,0x303461e8d880080f62d1860c664e9088046a18b06887606936c5506da2),(4,0x617517417117,0x28018993a0113eb611d4007f7db020b7cc017130831f313bb803b0ea106435324886d92),(4,0x147047917717,0x1803fba28bb7941aa1b6e4610269d8412c25268f0a0e292ace505a6a096d92),(4,0x747647547447,0x1b6008fbfd9a4021fc1a4a4db0536c52400a19e82040dda60eadf443f782c359b10e),(4,0x457157057947,0xda82730ed886c21482e869836262c9a73122f904a68af0095fd0c19b624643547a6be),(4,0x957757657557,0x236ed377b001db68e910136cd26001c9ffac20ef78e8066db7101b90bd8a),(4,0x567467167067,0x1940cdb061ceb404606a319b4851845ecf7299430601042),(4,0x77967767667,0x1b16e0ff7c6219a61a435b1872746234068d5204c6ed25211e89e56a0dc2),(4,0x677577477177,0x66191b001667c26db0a06f50427cc122c37e6e9a41c43281a),(4,0x187087977777,0x309f81c20830d92110e40047d5d2cc1786ed07adbc43c5da839b6e9803276d00b6dc2),(4,0x787687587487,0xb5bdb95b72982da6e8aec1b1b6253600f9f4550d8e092f45a60ccbd9b63d19edf2),(2,0x987887,0x1b702fde6ac9ab6db06)]),(3835464,[(4,0x950930910900,0x3600ffdb06506d92501bfd600b4cf41300e1bbaa01385fbe80549b34736c19868b0dca),(4,0x380180080960,0x3e7d1bf36c01beea1acd3e7f6ddbc251d4000b11a69b6da26d920536dd2),(4,0x980880680580,0x1b0402eca14cc14b536095f65a3c66c4ccb3604810d4096900a2c37d2da66566b072),(4,0x951931911901,0x80013d7d4c6a134769b7021344c56d1d1865b9a8129b2e9f0e88b6c01271a1a),(4,0x381181081961,0x205118c20436c930a92c01253a136d820bab00abb281846842618247d8004c2d8332843e),(4,0x981881681581,0xcad1f903580a382da024c03b132804a1800402fe4ced11801145a8026e5283601e646a0c3000eaf426),(4,0x953933913903,0xc0664db0221aa6323801655a2391b64db68013614d0d601493477caf1c0008e1e8f594d1c2),(4,0x383183083963,0x1834e9643a6db72e994156da27059a47e810d80819692981043d83034060044fa822),(4,0x983883683583,0x1001c9fb6a6c0183cf64935940d8391b28256c1f6b6000aef60dc80a0d791b18a397b041e7e0517a0a),(4,0x955935915905,0x60775e00124f6049b6d1280012cff476dda10db96cc2a7d02a903b3d3a013d77dbe6),(4,0x385185085965,0x802a1b6906c02892d3d30aa1e8c30277174343fef304a37401358f41660831d01cb7a02),(4,0x985885685585,0x361b8eda83b5b64cc04497c801608e0ea04c49dc013d5a85110ea6a6a1898017eea1c6e0ed4ec2007e),(4,0x956936916906,0xa001a6abd96db9418af212b6f5369c84002db3601c560d2c400266d856),(4,0x386186086966,0x21800db5f1102fd419b39364168a10dfa240db730d8084e7698980f4b688609b630006d9a22),(4,0x986886686586,0xc074fe00058ff8601693b0c9b01a1bd405c081d1181b6c188806d21e92d9192),(4,0x507307107007,0x3018bfbc36c004d3f93302000340241c32048acec613609b6f4c00bf79096),(4,0x17907707607,0x1c4b700814762c48af423e6d800531fd50dbe4d8051bec58b3be00905e8a9b42565ecd116d9806),(4,0x617517317117,0x46c527fff41e388e9408f56c362a0529cfca0a055a59a3e53a09d7d346c9118c021772c096),(4,0x137037917717,0xc362a181245fa0de315d096c129f7f20a8f5ee503f36dba46a905111c01d62ec5be),(4,0x737637537337,0x49082c000288f04992491e02a4f3a73012a7bc2105843a0836d9a),(4,0x357157057937,0x603f89f74edb6c9c4006c6d3920d89be36c2ac7c818009ece40cc37260098344710d2149b06),(4,0x957757657557,0xa5d6027d790636db04c47bf8015dbed97278080fec0931e6b39065b60030abdd10e8033dd75015b50cfe3a3a),(4,0x567367167067,0x301c5f000a13441f5cc008bb54034440a024dbc49db365094617dc19a),(4,0x77967767667,0x906de8389c02f9d1d9b5009d531d046db54c4437b02710dd23600b3fa6a503a2a),(4,0x677577377177,0x108220dba3e4600829a0afbe80681b2fef53626db37fdfcf94c866db76),(4,0x187087977777,0x160c4c99bd82560663b7501650600725f6e8c41d1692774118fd2d154c09aa6ec2d023f0fa0c6),(4,0x787687587387,0x7799000379fe28135af41a6032f34f0f9b609cdb031fb3d183260629874466001951a802),(2,0x987887,0x1647506c49b17c98d2fbf841846e5e)]),(3851848,[(4,0x400300100000,0x2300d6af2401236c19826a0ec11220abea1e8acd805ece9010c1309f4b600db36),(4,0x10900600500,0x6c58b2e8a36c0087f4870903400401ff76001fb6c22605c9168e85afba8629b6c6dba6),(4,0x510410310110,0x5e56013ed8404c86db6a9876b5a23601a03dba6138d741adb7a88e93fff58182),(4,0x130030910610,0x1b010189d00815473a54433bdb0a90cb0235b0b803ed2c90044633484401c29c200124e2f579006),(4,0x630530430330,0x19e68db448607cad6c1a6d4087086fa14c03a8360910e08ec6f4520260f6ee200019579ad9b2f1b941ce),(4,0x340140040930,0x65082a6b8061ff4339b6c6d923aae9c8bc6d88200515b0acc0146de41cd06dda),(4,0x940640540440,0x834070033ee886c86989b58c9009236d826c07586bf2ac000624fd9306233681d20395bd822),(4,0x450350150050,0x1050036e136c3ee49ea0e21b6f5236db9109691b9e8e2086d7941ce),(4,0x60950650550,0x36dc1b0008e1e29b6c4c09e483625215f218002def9180feec53504a120f619a),(4,0x560460360160,0x9b0031ed14c06e0e105a6d421069b4649802905edb9c677bb61d22060e56017d5a72),(4,0x180080960660,0x4845bc9a831b10e936d8200221d050a88d2421b00128fda2000735fc4d81120db16e),(4,0x680580480380,0x120d0663d1a2681b654c1a80ac076dc3015300191fbbb86ac2369e934d1df76184300a950fe6),(4,0x101001980880,0x23635b6001b172186d813165e84d36619b040001a27e19b7460a7f840a9b6e7de8ba02db6259e65a1a),(4,0x601501401301,0x6607a3274d922a5e9c6d800b23e4913f20828f3f21b5736038fefb51182),(4,0x311111011901,0xc48760084f080936d8a46c95a879ba7cc02492fd8295ec0018c7ec84315898ad84208e05cba2a),(4,0x911611511411,0x15968dd40086c3f2c1c9e8de98006dfed158141badb6dd98653f0027de107a8e9a0a),(4,0x431331131031,0x28616bcaf421b6ee46df1b6014b0bdd26c15b3001e36a1c4e1d80341d8866027edec2821452),(4,0x41931631531,0x303865ef8db1db10fe874d810356788ba394877b46e840c0df5f4566da266f45d73072),(4,0x541441341141,0x61800e52f2222ba387086331a5b41c2372982d9d1a261826d94e2c7e80240284a),(4,0x151051941641,0x625c572001b57c02777a526db25b60990ada0b236e9c0063d7fb91b4639263f601a20a),(4,0x651551451351,0x601b7e8c3a6be80536db6821b36fd9a60d443d300610f402),(4,0x361161061951,0x541df886d04138446250c0013af8b28be41992204699d29080025c7bb7326a),(4,0x961661561461,0x2604e95a83982178d358e1e5800d0b6196db60e646d958303fb13da06edb01e73ea04b6db2),(4,0x481381181081,0xdb336db148d4fa3dea04456d0031ffea1ca823cbb4d7600d2cbdba46024d61a83186426),(4,0x981881681581,0x8c01327b089b2c663e606458de6087c5f455ba07d5bc6a149817c9ed136ee6db4486d92),(4,0x403303103003,0x36db44dc65e82b60044b7bd630ccdb04db76b6009f77f49841f6c001d3e846d80019e7b2),(4,0x13903603503,0x36dcadb26614357d8adb4040ab1a80a219e239b0c0d826e6df689b200aa82f240f0ee75006),(4,0x513413313113,0x1b60022c7c1b6d130115bb01486088c02d50d20510c0d54721288f0c1202c001e2ec6a),(4,0x133033913613,0x30003f1d086d98e460003ef7dd3f59a229801fa3dca3e580135b58350eaf018bea1a4c001307b2),(4,0x633533433333,0x21b60a221cf936a1d9b7e9b0005e5f9646c150d8060f2cd016dba),(4,0x343143043933,0x251da01100825262456de836481c8372a1b287b236db60d007b87f746db46),(4,0x943643543443,0xd00079dac0aa83001b2ff49b00841a39a06ecd8012a68e1000882d011418011ac7c1b001067fa),(4,0x453353153053,0x36a0c3e8472058e3346291bf164746e98acbf6c8766ec005b6e8eb4e4d08ada12),(4,0x63953653553,0x50db25ef4e6c38a1ecdb00301fba5d064ed7d359b2a1470011aba69b00122f9a6c045fec31db001067d9e),(4,0x563463363163,0x4c0362d00d89f73a8726d99b6db0736d0db6a98a022d903d20508bb9b56),(4,0x183083963663,0xc00e77fd183e1e6d1cc0149e921a0e0213d60e4d90cd8ec2ea02c7ffb40628320c6b5d21408ddf82002),(4,0x683583483383,0x11176808bfefa18dbe4542e6c425ae8da260abc6001e1b604d867151ada4a30fe6f48c9ce),(4,0x104004983883,0x1863c01db3c80a890566dbb61af3a626db18588f6f9103daf80125741581877d60d6),(4,0x604504404304,0x108f5db25a202039e102bb60f3c7303b203103a81110f01ea43d097112106e0a6aeda5a),(4,0x314114014904,0x317258f7ef66c8b6004f2ba09983bcf02082cd94e7e6b0687ed68f5360b7f9760260bf7005ada02),(4,0x914614514414,0x86979835a2adb6f936d9609be66db6498287e88036d9ea14602527c85a),(4,0x434334134034,0x207374d4086a0790000d4fe49e0e3f7ec05506dbb53003f5e826d801b4e9ecd9034cdaf4532239c862),(4,0x44934634534,0x181421841ac8072d700134fa1210070b600368f4c36df26060e980128fa83a11dbe8e9103b0868f88c7500125b9a5a),(4,0x544444344144,0x58ffa628c107c3fcca04a00b1f982998213b4069fb9b00ae594062366e),(4,0x154054944644,0x400b7efeca60c707e500a50ccdb46aedec0a161380549c20734ed28016a980085dd8626dc2),(4,0x654554454354,0x23646c01bcb9034b4f08001c29d400c828893c0258c00109e98b08b89d31c342c05e7cd0c14f7dd2),(4,0x364164064954,0x36d8e5aed34232c1ce10d121fe6d12003826c6275c68d9981386ba5141a73f5a52),(4,0x964664564464,0x50604614b19d1d40b7fc002fef898026db506442447ad1926041ebe4151277e088117432),(4,0x484384184084,0x1811b7442c00030bfc66d8231bbc868cd0f016760299b3af68e8503018b8708356db2),(4,0x984884684584,0x1b00d325f7200950e869b60c344f3708a0c008147ebcb2bdb344098a78005bf94089c1a9b55a5a),(4,0x405305105005,0x11b6134a6ec2cc1463f50048db150d8001b7fdb9b6d821182d20f308261b40c9936c48024e746cde),(4,0x15905605505,0xa2b0818001207a1860034ef24d800f27fd1027bf906ae6d8a6ad13587000ee7a0520047f3dd2),(4,0x515415315115,0xc0165610007e773729a00146fd408db0690db1e5e6a16cdb256739a802639bbb0c0c4b0fe836),(4,0x135035915615,0x4f08d8bfa5f204991e32025bbc00419d429500254fa6a46fd283000cbcf33602b97b16),(4,0x635535435335,0x280581e872d4aef61b445fbd8023be96b6dbe4db016476d088dd9a9f432004734f86),(4,0x345145045935,0x3601683e8b086274aff509662ef3e505105cd780080fd25101158f90f1193cc1d3500065cd5010a0100b446),(4,0x945645545445,0x447a9e834663e6ed8a0007323f48d80114bcd31a0205b3b0c0054ff37236da1a005c3f46a),(4,0x455355155055,0x17bb02bc68c5fb48133606ecde41498361b005997509460d900d80092ff69b0009e3fedb202),(4,0x65955655555,0xa18a092094c600738d113119e6004c6742918c59ad1136003237d044115ed0680e453b01619c841941b46),(4,0x565465365165,0x44a78f31224ec2936cc64858013f6500be213b00cf7c809820662301a77d84106d8a),(4,0x185085965665,0x644236cc42021109b0a6d5fe4b4966c01336a06506c04c53ca0a4dba50c8000122bf8e),(4,0x685585485385,0x4001a07d560538e8c8f67815b32804c065de80707ebdb23600bd9de6c46001a03e4a6d92),(4,0x106006985885,0x3030270f1744090880c32cd009c4ae6ca6cc9858106e8f1c8165b00493cccdb56),(4,0x606506406306,0x21800f47ee08687803617413310f4d405630609002ab3f37236dd454c9d00c01837412),(4,0x316116016906,0x416cdf4211a39b003a13e01e1780009c3d51000cf358153000eb878b9b6000ddbe8f235ae8bd1d2),(4,0x916616516416,0x10c457800641d0c40aa2fbe74c00e1bfc1213eb6d1e388c8d80a4f4d43bcc86a6d82),(4,0x436336136036,0x193f61801956d8c2367865b698b097b4f32005bd9a46db64b2387c2084b15ce44301579f902a),(4,0x46936636536,0x307117b955f4700571fac16c61b19df69a83117df3549000f27c2004c007b0b4866d848817aa053b008f77472),(4,0x546446346146,0xa174637d5cdd02487b9b00849d18db6f1cc0eedf3034c3201e29ba43cd8178d8005bfd1ab02ad70007f7a822),(4,0x156056946646,0x123ed000ae27c0dd0626a0520d0456bef901a50103dbef4db16838efbf36de2),(4,0x656556456356,0x86dd36d800213f67a4e88db7446a4034c1313da22180bc73d82032cef46a),(4,0x366166066956,0xdbd26db72cc61138402a07e002edf60fe4018236249b6f532403827326),(4,0x966666566466,0x602d5f7646e126bb0095350010c016ae96a648156db5788609999ca0276d9a),(4,0x486386186086,0x613e0b496602bc7302b50db6d898378ca07443603ce24e813c6d057206a86001307e4506b066),(4,0x986886686586,0x28135d010afd099864c6c3180b2cae43d35800d01b280b30755a335b60e),(4,0x407307107007,0x3209c965d419a8007378402e2a6d801bf7218fb0bb9d009b6689c320023aed865b7412c42bf300b1181ba72),(4,0x907707607507,0xc19cb462c810936e5db6e9b0c61ee4da6095b005dce801028d3d09e),(4,0x417317117017,0xa0581336f188da8d066a0e9424147e5b474804169b603d7ac012ab24076),(4,0x917717617517,0x23981bb2de8d4dda46c111530938d3d618008cbfb336db3161ac0396f446),(4,0x437337137037,0x263a6b7a8099825b6dcbf20b0d7f36d8b6db668503a288dea),(4,0x937737637537,0xca9701042694201667d42d9b7608301b3a4d251997e7623c5436d16d82),(4,0x447347147047,0x1b40707bec38b05b2830c2baec21b01997ca0a6149346df91be48c026e8fecdcc780ba62),(4,0x947747647547,0x1b60528cf9077d03609b1a37ae84f2394e4079a473537698919e00493a82398011f8792),(4,0x457357157057,0x3684fefd6084b4fc0361680a6c1ff40742408021a3b8595cccd813ea69aa0bdd7d029b02c7c86ce),(4,0x957757657557,0x10c3436db24d9ccd9a2361a039913ec1a892edc002ead08808c6d40d30371e0024ae8c621b56),(4,0x467367167067,0x608023e4046db24c0c4b610691984de7a4a104c64076f7980998926f9c3340127af9007e),(4,0x967767667567,0x120dc81fbae0020869a8433307a95fb248c00539f99b429697cb019a288c6c734dca),(4,0x477377177077,0x224349f2209c2bcfddc819073fa016486310ed7080536c3d06b69cf6c0a2bd9a),(4,0x977777677577,0x1b20c5b6c1362800d01057d3414c359c3de136e92800d8bee42182),(4,0x487387187087,0x204dbc740b62ce23000463a5b3075d1a0adb54c245d15b642adb745a900306fa0c51b6d8a),(4,0x887787687587,0xc2051d4316022d57282d9b6008785f25b79a83042e8e74906e8e51ec2cd8766aeb012),(1,0x987,0x36cadd2fd0260140ec0a)]),(3842184,[(4,0x950920910900,0x28360008c7c89b470c18dee63e8e98493d8004d0e501326049afd89a29459a126f612c50f081d2366),(4,0x280180080960,0x36cd6c01953d8f4c02144f6a605e60004f5f144aaf6c00034ef56125746c9001fdf40a601acc4f66),(4,0x980880680580,0x1033886001565c85280f211b4097ee686a6c069a07b13031df200986375a79db20069ee8f4dbb4823b4ec1a),(4,0x951921911901,0x182ba27001f04e804c00a2f6153017f7d9b506d8062d5a1a6c0a9ce8dcc224f000d63fe2a06153001eef306ac1c09800b8da72),(4,0x281181081961,0x30044070005b390c8c14bdb16ca18018ffbd813aad00ca627f698798f181991b7c8805e4bb791b2d62f8004fcf462),(4,0x981881681581,0x4203c9e79a180207e86ccdcfe8c533aa29f40a9cf58ce88d016e0b70a4c0ad9ef4e0d92abd1a0a),(4,0x952922912902,0x2086f8d87cc114001cb3da39b54c074bed929187ee1da3332305191e2),(4,0x282182082962,0x228b40c0d7d8aa1be76c12137df3360ba96001a03681501a0748112e5d00121fd02902162d1f2),(4,0x982882682582,0x607cc0639e6cd20323ae7cdb6ea74d875a41b35b6f36e5cd8207cc001996e0a6c0a27eb03a),(4,0x955925915905,0x893506c0013efdd6db696ce36e8a986d6a9ceec3a02972e42136015752f350c002557aa6d837405da3040010427f2),(4,0x285185085965,0x143746d4813f62e81fe46700f73c26dea701927961022d80043e1e48bcae8c36d8198319f4e),(4,0x985885685585,0xd800332f848013ff721691b6c4c2a16007eb434db6884407080126c5ea6380f9f46d5e),(4,0x956926916906,0x19ad0b9b41c4b840001083dc3f8573f6db0b64b0036cca034e35319e428d849a81fb84351e87aec17d9d1ba),(4,0x286186086966,0x864a9e418d8643f7901a60b46bb8788100a362bec0261b000821e2cdb2461b6193dd1aa),(4,0x986886686586,0x2364b0c48f2fe81dd300e6d6fe762c004db60029a1e2920dcc007472f3616a9cd02146a),(4,0x507207107007,0x1318363601d87eed9180db67b40a10b0e520c1e0f2fc85081a3ff4e4db6f0803bcd1b36),(4,0x17907707607,0xc1ca3a71005c89a4a610e36183ec0a9bf61dcb06d82c5ce6c536d88db16),(4,0x617517217117,0x3a7e60001447ba43fc000f40fbadb6e6d8007e9f9626c1cc704d14db16608d8b76c03dad836),(4,0x127027917717,0x6bb80c1ba293c0542274666c0024978a40374ac0018b740631874014899a2246c5f572b90e4980139f1eeb64a3435a84a),(4,0x727627527227,0x436da3b6f1a62e909e9e6189cd2995d7a3176db647cfcdb32f8c721a2),(4,0x257157057927,0xdb230fb1a68804613d4111f39805d1c83b344e6afa327cdb62d06c003977da172f436ced80b5da81a),(4,0x957757657557,0xd06a33f430d3cb474240f001fee81302f89f43a6c0026a7b2316d9f4304800124f898e08600311c20a6),(4,0x567267167067,0x20523e3dc98406761bb9b0003be79246c9b6c0d7e7e1053728b558010ccf705a60100b6d04e85a3a),(4,0x77967767667,0x404b1b2810464ecb3f9f3310fcd030047edef50be7c04efbd87a86cfe4f5d048801028d812830465f21d2),(4,0x677577277177,0x15334000c26f664de26180ba77f6df81001b4fe000636d81427ef847a67b4a4c28aa6000821b06e310f61aa),(4,0x187087977777,0xe2180e8b000947609cc3f47690895b0400665064600f5bc802c474b800a4f9a3943d48de2),(4,0x787687587287,0x320f3320000285f864000b15fcc08115030c15000527a87101cfce8e88c0d682d24436095e4ce8c6),(2,0x987887,0x11ba0658351df408e60c57619a4ed7406)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(3850376,[(4,0x400200100000,0x100e4bfb631d6eea0498612d424c50a7e8e880294f66db48334c045c30004b7e84b26a),(4,0x10900600500,0x30a357800213f236010c3fb46641737443a0c00b33de221b7a6dca4056cf207c84046afc301aa),(4,0x510410210110,0x9c1ff9bee8eb05364c00a49a6a2830018d7ed893c7fa354c2064300054bec199b092c99d2094d064306180414002583d82),(4,0x120020910610,0x4d8004393ea6c263be0030787f260429f0005e97ed162b61ca61b20a6bc000517a01b00ac1ec111b6f8db0043ed7c2),(4,0x620520420220,0x1b01430bd0440cb2183231e475ed8b4300dfb5c812647a886035ae7e80726e4c32afd1b66),(4,0x240140040920,0x6d8002231f28c1bf4d845ffc00247da62800132cf2460147361f2c0fd7a0d860004c17d443007ccb4a6),(4,0x940640540440,0x426b00d2dd8326c0258efd9a650e36de27034f5b46ccc248347acc384fc002087898470e60b6),(4,0x450250150050,0x44c0c0117b90311bf4c04566844258c692a84c140c0000eb9f4cc500904818e806),(4,0x60950650550,0x1b7c140024168488a09a307f375011f3db6cc02aed41b12361ca38e82d114d805dd7dba),(4,0x560460260160,0x1b36c366a6c9370d3e07ba05d0d802308de0a60176f42486709cc7e414a80665fba5b014ffdc2),(4,0x180080960660,0x6c802c32e6a066005ccd090db7a3768b29c83608689f00f9b7dc186036d354da086dca),(4,0x680580480280,0x6db73363eea04980858d24d820160052fa1a46d459960fb00594de40ce98aadf004a45c8106ca700cde7204e),(4,0x101001980880,0x79bb00851c301c2000b467e2e46c5e68fc20036db06605fdce411b6c59b2db51a3236d5e),(4,0x601501401201,0x2605195d8060142600245d1523004518fd0d8020dd2128300ae9b983d6db6a89bdd0000463e030d8a),(4,0x211111011901,0xdb6cb041fea1e8c981ec3b365ef9700024ed019b433e6d14d412600461f647a037f23982),(4,0x911611511411,0x4d801ceef22648c36d82405eb7a5261b004906c4b21b6d9388dc13601b19f462),(4,0x421221121021,0x1b601141fe0b17b1f611360014bfb2055ad1526ecd8029cf41443280b80aa34a6),(4,0x41921621521,0xc0455ecd6c00f5df366c0409a7841bd0000fd978b0b5b681a18a07e890580d9b2824d9fab2e806),(4,0x541441241141,0x185002d49802cad8158213d18c01d17bc66c389f8034ee3e20805555d2d36dd100034ffaa),(4,0x151051941641,0x118029ec1fca00d5b68312000927dc89afa1b4442582c9c206e136d930ce9639fa),(4,0x651551451251,0x761ed91a0caa7fb046b001741ed8db01a386b2809cc5cd7a1bb6070955e8861fa5a532001567a2a),(4,0x261161061951,0x3867c01181841c1996a0dbc4c4547007116c52c209e909b724e55019c721b1801062c000641a4a),(4,0x961661561461,0xd80230f41ad0001af3daa699179f9b47918067abb1e58049f68c9418d1a9d25cdb36),(4,0x481281181081,0x309471d430db688c376a6db3a6101cfdfa86886008a4cf826da0f529800f1b90b6),(4,0x981881681581,0x11b56d80153dec536dc18dd16434440066eba11b07f91e92cdb32a7f0a046),(4,0x402202102002,0x1c09d000da7583cd802841f5534823b6002ed1f7a901f14d089b6d16db6c4c0312da42),(4,0x12902602502,0xc7ba202d5f0050bd04c90045aee8b304f81e40cce22677969e6d9b9830d1941c98053ac000cff2c046),(4,0x512412212112,0xc0903f7fe1000242af979ac209b24d8037fe80b64342297436d82c26dbc0038bff3e),(4,0x122022912612,0x181087cd8dbf4d8047cd8e34c5201d2ea02271e027fd1bc44682959f40180503f00051ba1a),(4,0x622522422222,0x320d280570ee6806c0a04e9091b00258f74544601d87a0af4da06fbb00010bef044361a8103c812c138bd14e),(4,0x242142042922,0x36d99b6f16dba236e136e5300251f60e6dbf518066596002),(4,0x942642542442,0x304bbd28c0d739da6db010dfb2011f8db046180a0df789940b6c640d2d2009dce00227f600e),(4,0x452252152052,0x1b04fd98002ad68c60097cbe54c297fd1c1b30dc3cd8032b70830c187e8ddb6013ad69c6dda),(4,0x62952652552,0x11b976c26eadd292002117f2140042ef00030e3fd50d801f6b000172e96b67bc4372069b00decc000aef4e660c0fc59e8ae),(4,0x562462262162,0x2690809c83358a0f4e3866ba802d8a622e0008b4d0536dab3003b57be49bd36dca),(4,0x182082962662,0xc1b4f43c36d511e9b873e05b40c983b6f6dcb6db57860db364098fba22),(4,0x682582482282,0x991de75a29b603aea8f66900ce7f66a0d606005fad2d04006929a48436c5cd80273fa389b19998ba6a),(4,0x104004982882,0x18064cfb26dba71577a027111c5c001a2fa1a6d818656fa0130214bd89b6000cf7e0e),(4,0x604504404204,0x11b0001117894224c901b26da0c1b14d800d77b084db0002cffb4c5d6d80061fa40c6c00f6bdb2),(4,0x214114014904,0x8d805f2ec236c03899fe09300019f7f561b7898332fa84a4f984374102a4ec5a),(4,0x914614514414,0xd8c2aa6000577d0c4d8a7ff8000452fd5b6c034b8d34db7698737ce56c0004acfa798debe40cc13fbdabe),(4,0x424224124024,0x1a0c000839f53601417b50f480007fef17441694f339a0e8dbd08600131fc249e68d8d91e0fcda5a),(4,0x44924624524,0x11b6d494f80ff76128206dbb110e90c60d800259bc0d804091a873360427720eb6000145792),(4,0x544444244144,0x60084b08016c8b797a3d2329098b0c093c17da4d609660618bdc1281741a3250004f7c00094da636dc2),(4,0x154054944644,0x2807b5c0003c1fb3c836d99b6da1b55d4fe805980edf7efc600c16643741cde01a7720c04304b45b4f6),(4,0x654554454254,0xc182d1bb900360410da0f736c001adff048206ee0042be869b6104bdd2ddb6003407dc2707f2cb50236daa),(4,0x264164064954,0x6026d630006f9d0434068c1a80089f4c36dc22309b365e9a236d1c802bc60020cf20614189ab4ec4a),(4,0x964664564464,0x6c02e3170810b086634ff69e33a18031cec037400963a28c32e9d009c80def5e9a1e13a356),(4,0x484284184084,0xdb0bea6db4d7a6e936cda0ce6e11080e13fd40d9b0014c3d8647a3374d81cedda63c8b4d41c2),(4,0x984884684584,0x241e3ada5185615a034089d7b030a5f3e864dd036306d08c03df5f7a91bd48d8a),(4,0x405205105005,0x1836d16da09a388d058c1801835ec4980074affa207f9b6e01004cdf40db566c06707d88c3262d3c862),(4,0x15905605505,0x1006dfecd281800cadf83140c0208760825fbc0051bfc9b60838c581e505246a420e8d523a39ea),(4,0x515415215115,0x46c0b465f2146db018365d4053015768f5b042e750266c004fff98e13c022b6000419a80380ff302c207b095b600409a12),(4,0x125025915615,0x6d8048bedd9b0028883c11001f268e8911d1c261137082546c517bb46430dba),(4,0x625525425225,0xd800ac9fe980f65c001b9348530368f9a2d97465c001463a2193604040893020348fc131e9a46fb881fe),(4,0x245145045925,0x7cd80653a3236ec81fe6293f0051ec86a3004fc8f62e21b4ea5308102002aafb042cd350e6800ae668ae),(4,0x945645545445,0x373b006858000c57625b6d8a616eda31360a3c7d93cc432f61c60038e4f74988c0d4182003663b026),(4,0x455255155055,0x8ab40027f3c88d8b0319b60afe9fadb6001aabde903fc7fb2180e70f7ee40df26ca747669612c01b3ff4c6),(4,0x65955655555,0x5000c036d0120a7bcc510e848fbfa85230c94e5342536e0db038249a42607b5ed0db633edb0012f7e82e),(4,0x565465265165,0x8033ae8d88c042978000bab40719cbc3d6c5fdf90add00024a1ee9b6ecd5d03fcc165346e16c00ba03f76),(4,0x185085965665,0x9b6eb60006f5f926db11f10e876c02f3fa04fe4161be5051000c5f0001206c0231cb9bc58661c2),(4,0x685585485285,0x608d1bbaed3a8226d8a0431f60d360e43d560f026d835366cc05a55e0012f973aca939d836dc01fe),(4,0x106006985885,0x6851ad0d876630c4600157b4060fc68c00407ff11977384c35abf479b6d936ed6de2),(4,0x606506406206,0x60030bc20e36000de37fba6da1002536000e2761510db1186dbc45b539081418002c0fea),(4,0x216116016906,0x9b0f9ddd8872836c143424d292360e873e843a7f46d0ff364153bd4049b453004c60bf988232),(4,0x916616516416,0x1aa8c876460213457929b08c33f305983139b009801c81a870dd7f99b9823a3de186b016),(4,0x426226126026,0x1800aa3a1e26dba10c49320fa156143a6de102eb0b4839936fc46de2),(4,0x46926626526,0x1b7403ed2cf43350cd36db1286299414c098f3072938518006a27da),(4,0x546446246146,0xd800ef0f0301a07080d3c3894b240369b6d14339ee86603f4bb08447e4c79c00132dfae),(4,0x156056946646,0x14308d755d8a7397c7434e4031a13080cc384c0f50f6e3a3747ec7c9c046a760d014e5bdf2),(4,0x656556456256,0xd80362e00047fd8632c000220bff66dcacc314c3f906d5cad3e00d03d12a6db8307a9e600017efd2),(4,0x266166066956,0xc439f902b20c098ce8e4c5010de3081b60a41801137d0db00130d7d11191b041ee),(4,0x966666566466,0x302007dbc460d8136e9bb0a91ac2d07f2db3a33661ba360144edf264000481f69b02e9457412),(4,0x486286186086,0x14363f956de85599d6e504be0802d61800fef435b191c9fcc5233b1f9de5033300d5b900730d8005a29fa6c592fbb50c6),(4,0x986886686586,0x30e6fe5051d89b0ddb500def3a1d4278e4021fe820801a9f472ca0008357e60400145ec2086),(4,0x407207107007,0x14af00c83082040b813bed1a81f62c86a900351f62cf27eb4e86ed81366e000648d1534036d47040358083e7dc2),(4,0x907707607507,0x980b93e83e446c5886dd2706e20ec1b2182bdac00273fa1930a5dda8627b07a99cf472),(4,0x417217117017,0x36db511c24062b694b00f4da2a040814fc970804500021e3df3c5406f14300c8fdca),(4,0x917717617517,0xd80c29bfe0a20f20e5d36e4c09e57b64c3e418008ffb0e283007c4efc36db710db66),(4,0x427227127027,0x4824008367ad42d220fcc8db000407f8b20074e6d031b0440de8b446c8d81198fdfee),(4,0x927727627527,0x4141d6c00c7ef760ecc5828c002ede4314000329f8628000d925fa4db34db6007337fb73762600b57799a),(4,0x447247147047,0x4430488d1d6000429fe1300ddb94164413008bdd80250c00dfbdb3a0941f0e903a60b76c866c8dda),(4,0x947747647547,0xf09e0056efbc1004d9e0012e34c66000829e42bb6044dd0928118a9b346fda300524e8a365026),(4,0x457257157057,0x69076db00470eb02b90479b926000676f8a3060584fb50a4fc041434278d2ee8e5d41a804ac9fda016),(4,0x957757657557,0xb0001475e46c065b1d4199271a4b36e119b5b0000d3ef45899dec001ad7a13364019524d883600347fb2),(4,0x467267167067,0x60bfd69023000623ee9c054d17a308d8a9b60cd98e7eca1a2506ee),(4,0x967767667567,0x22229c8606db7ac60d90c09d80711097963b48686c0a01005a226db20c1d2),(4,0x477277177077,0x800e91d19219a6dc102c7fc2026502612cf7a3b200ed1edb380418b04036),(4,0x977777677577,0xcaba1b2400bc6f7891021cc190c1f01365d11305da4f3620586d8001faf610e209e60f5c8d9c75697456),(4,0x487287187087,0x120d0c763f80188fa72712ab9d04d800b5bd1980fb5a636ca00e607b07b666c02efe7905a),(4,0x887787687587,0x1b6000e1c79b867fec0096f7ab186dca0746e59b6c0d80145f903a980205ef05316),(1,0x987,0x86fc819d1fd8a)]),(3838600,[(4,0x950920910900,0x10401b8047bb452800d343bfe9b70b00dbfd056c0065df05027e57a05a8600061fe4b6c788baf472),(4,0x280180080960,0x6d9dd1913d2569df840d922fe8dc1b157f58f709b004637ba36409063a0a6e00888de82a86f9e),(4,0x980880680580,0xf4860081399185aef800949940e85037e6c9b74dc8523653801faf44080013bbe288dc08ae),(4,0x951921911901,0x86db26c104a081b6267d83b000e04ca0e56050000d5f79246c136cc5de1da0a604e673fea),(4,0x281181081961,0x13d3d1aad02c977e104260a9878002a65a1a86c0048707a230db736df350c3525f6f8c3600248fb2),(4,0x981881681581,0xdb62cdb6ca6c012756f0304e4ed03260baa3800260f2815b008dda82b9b0041ba726d0b8a13a832),(4,0x952922912902,0x1b6c6040f841098510f6c8a7be01026a16850000607793a805b96c3c5b601781f60c6dda),(4,0x282182082962,0xd80290cf673a4db669be46c77b414906014a57a2130f4790e8d81493d8a),(4,0x982882682582,0x6c03febc84088086a646a08c80109682609b3747474278002f2bdcc12f73048db6fd600c666c12),(4,0x955925915905,0x63abbd868db466db66a8d0d87ed30001cb3f8c21c9f7a9340074a9342586dda),(4,0x285185085965,0x3a8f6e028c643c460dc0111af9eea800110f4451003fd366e1ca6a006c03b6e00087f464406995e66b0016cfa2),(4,0x985885685585,0x6db001a2f7ea800278fe22190ee67de08cbedb62cb01ba1430600237bfd19318c84f6ea012c660da2),(4,0x956926916906,0x36059f7d7a94027b98010a3a0da86c05b7e7508283002eb2fb6618018bfd05b430197ffb6498eff361e0b6f90dda),(4,0x286186086966,0x36ccc100fcf130faaba39300b4f9ca6c002e6783a36e880950ec36580cbc3a42),(4,0x986886686586,0x9d019d29cd527ed86a93f68001067b048d939922d1a3d5b030d1ed8a40009fbdcca44f9b06),(4,0x507207107007,0x18bfd643789b74922f3014b7c000de8d194648fd4f419ac18dad8f2814db6d110db43048e13d8a),(4,0x17907707607,0x9803ae5fe687b140b8202336f1f3093d5f484d8003b0f469bd6d81fe440f1282af530014af466),(4,0x617517217117,0x4442282b618c10d390d62a4b8003f67894264f68a6889008fce8c6dba106643f6db74e),(4,0x127027917717,0x1000a9bf44d85273f4b4db6dbb61b600e4ba81b36002f2fc9b729824f3a054d92),(4,0x727627527227,0x9b00fcbe8636811bdf618c49ad000374ff9e80e131a314a625806a37c831b081050d35201575f6831e24d5746a),(4,0x257157057927,0x1c1b6646dc20f9348000595be0d8142dc206591b689b94204387cfb04db10acdbc842),(4,0x957757657557,0x5030027b34520256febed50014f7d9980f9bda24d904011f3001db69e9b0002147d281999801a035057e),(4,0x567267167067,0x834a7c002f768463a05300fc819a6c33d2a74468db336005c9ef190603636a0ea6d8361b338c2b9a2),(4,0x77967767667,0x10db702051898030c7a87a61207b0d5fb03b09318d4d86dba414c08ff42118018ccf54db0008717f44c0026b7c2),(4,0x677577277177,0xd003c5d69c50c004307ab34161813472e2590db5499b402252c000963a39d80dc1e0400b26dca830000122f82),(4,0x187087977777,0xe0dc1910c300270f306a98bee5ec51883618298054a25f650db6088c03d9bbf48879e2),(4,0x787687587287,0xc84fb46e6c0001457ca40aebc00a7ba31b861f6dd1550d80bee0d8a20fe8cdc0818a1b36),(2,0x987887,0x1000577eea00923d009b6d870e949a839b040ce)]),(3835016,[(4,0x950920910900,0xa0d834c5dd086c01caafc96c153300474e6c9b7a88db66618e3fa0149f3a18008acef26),(4,0x280180080960,0x851e4808655d0009803d92400138fddb603698e40df28300633e3f88d80bfbec00037ff8b30db705000abded82),(4,0x980880680580,0x2d25643850c457f1a406e46076c380025fbe8148d82579ba626a1d28db0c227efa5b3976801e26bfc6c02d3f406),(4,0x951921911901,0x21b0078fbf2c40114a34fd46a1980003623ee6d922b6ec304280c0a89894ca0710c1233dba2591853b33f21ab603afda822),(4,0x281181081961,0x11a06787bfa0846db04d901579536804837489bbaa2e8b4809cd9c842d802fc9fe4c65679807404fd080084f3f96),(4,0x981881681581,0x906d898347f47213c7d818f4bd0561b864600b03940aa27e9e52cbf00044fa84091e4bffdd87a),(4,0x952922912902,0x1304f638ba315840ad7a133603fdff42a0238ba2d36c008e8f00b3fdb00cdb3e40dcc089bea03844fec04163da2),(4,0x282182082962,0x60d80274da0865af6dd3a81f40e6e123520cfe849b005dbc0006fb84028611d0d83286c42aad3684500013dcfb6),(4,0x982882682582,0x26c0db600187ded50b0398001ed7d881f30815c9539b53b36da38231a882f44a50c08787ff21192),(4,0x955925915905,0xc14a6c02c91bd8700088de9846ed1b84c12d2790128650b57bda004900031bff04950f20002ba2fa2),(4,0x285185085965,0x1337a0d550023737fc9b2120b70fd19002b9780006c6fc44300904fa21b00149f83c8c03827000559f602495d192),(4,0x985885685585,0x26002383e6cccbf8b000572f4670581efd9000d2bed1186c13366e4180005f3f69b6001df5fc506dea),(4,0x956926916906,0x436314d5c013f3cc58a3d8098f800315e8f36c07071e8047fb21b02dfbfd0a613372039e00db2d108d8683a7a02),(4,0x286186086966,0x14000798f535a03649605032a03908334089e2e439062ee7f7d06ec1b0009f95e298281ec0000648f61016613000214e102a),(4,0x986886686586,0x5010a4d1be6850c3c0048ba1a2180015d2f366073ef0001583ddcdb76ed1b2f06fcfa089301836089261a02),(4,0x507207107007,0x204578f6ac8c001157b74437e9b31fe699913d83cc10901aab0023be86621ea),(4,0x17907707607,0x188cbe01b7074126d22c3000786d3d36022a0f502309ffe7cca02aebcd8bf9820951fb366d80088380003fbe2603ac26b03a),(4,0x617517217117,0x340073d700027ed2d6c007d9f34c88e9e6e6c18803e805cd83db482d0c21f2db601909e9069e2),(4,0x127027917717,0x40003c6fa76629ea1943887fa182f82d6044580cf97d169ed8392b7a832613fb46c0d8041227ba),(4,0x727627527227,0x6d800c857b1437ab6db5086ccb75b369a988ff70017ce505a86d80027ffb424d6c36258de86db2),(4,0x257157057927,0x1013c800641c00080fe4166db75302dbf3b404c8d93a0f17c008934a1cd9e817a41b6f591b0004e3f56),(4,0x957757657557,0x980182df35b714bb7b06f4d9b4439e31ca0866c00cff7e84c002bfde08847d2e00a03b60cd46a),(4,0x567267167067,0x1430003b81e8db6ed36d82d1776c691a804460dbe2ec290bfe093d775044db00079bbc1400cb3a6a),(4,0x77967767667,0x1517013df000445c8093001397fab9b0d997f410c0033fbbe68abb980199af6c4614fcce40932084e803001757b96),(4,0x677577277177,0x9cbf00251e7260a0721c210d9d0045721e9b674d0b468e30c000fb5ec11f8e6c930224d24812d6600144da3a),(4,0x187087977777,0x2800bf0d304000e6fe10821982c0ad15086c20c18f625604ffe0014ffd0a5209f8e25d00186127e2),(4,0x787687587287,0x36db00007e3c4d00f3270029c7b0266db50888460862c74c491af354cf7809aba313605bbd650020a70fc000253782),(2,0x987887,0xa1b06db6ee10c06216a0210db2)]),(3843208,[(4,0x950920910900,0x115593a49b0106684e6c0339c9f3086dba8810371343141f249e60258e6ccd803afdc862),(4,0x280180080960,0x6c1a1e3f212fcc8a01e000d9b4e736d8240ef9839b9a00722bd893602497b166091ded8261b96),(4,0x980880680580,0x120c080f5084860058a63f910c074cfb0417a3b472b733795b0031187415b6c110c031327e29ba),(4,0x951921911901,0x142744ecd1b24c55bc6a0c050004e35e2d3012de6c901513437940d4db6c542093b675a02),(4,0x281181081961,0x655a3626c95886d1da30c0016cff9c283dd6c231000f7b17b11b0006fa3f48a239b6c60e4b5a3a),(4,0x981881681581,0x36db75001eb2b2835cdd00df133d40039ddcf9303ea1ef481bf009aeec2921b3797c0000fc789b6044b7b96),(4,0x952922912902,0x36c8d893d054049aac00474dc813323411845d88cd399e37d63800303ba088db0003ac782638e5e4319b0fd1aae94e),(4,0x282182082962,0x80012abc16db03cb48d05f236c9d187361ea42889f0003cee41c2180258d60545697081e34db2),(4,0x982882682582,0x9b6d82d80a6499e6c7183a114003d3ddf04d800b16ffc443000085de49b003588fd6d823714fd85a),(4,0x955925915905,0x236de1869ae881a8495d0cda866987853c0014fefc887b0d9d57a1136dc14180e37da62),(4,0x285185085965,0x21b00f0060003ae686a83081a2e897c8281082477d1aa2001613ecd85cdc0130745a6c0045fc000234f7769ca),(4,0x985885685585,0x17cf35306a678005e6f216f100c1b48119a6142fb0db36c000c3bfc4d812dec00094750d689036),(4,0x956926916906,0x2600014ffe5db623f7e3474306c9cc1bbf700043e3464c28336c93651a6fcf936da2),(4,0x286186086966,0x131f000b2dffaa0014bfbe46eae6e901d5bc0026f74b6602ceb4436c04bef000475f46a084fdb410db6950e600016cec22),(4,0x986886686586,0x6db600190efc10c1c5fb414cc32260004fff298009fda5ad9c919b418d436db009ced4161fe),(4,0x507207107007,0xf3253b46e88a0861318000503a7a6d208c400914d7f0c46005827b86460039f3e523862ccd7200f608a859404e),(4,0x17907707607,0x13430c4fa2d800085dd0aca0016a6fc0c5fa1b36d853e952d28db002e17fa49b431cb8f8004f7fc2),(4,0x617517217117,0x254d18a180c0184dd0a8c137429efb603f3b3615c1c9fb6d9b6db6098185dc5fa4c0048dffaa),(4,0x127027917717,0xa0d2dcce906c28fff4333642a11c0006c5d1deec077e1f5024833a32511680a6f96016e3f6d82),(4,0x727627527227,0x6c412fee878b6db0cb37cda1a63413cda280106e0402b8c1dbe4088a16dc005c074448d80ef46c4183cdb4b6),(4,0x257157057927,0x401abeda00200507f50f48c001312fa98092bec51f8e68f567e806085664394d80068ff71b8f9ca),(4,0x957757657557,0x3167fe00a177900321e700a2b60d0805a3226f5301bd1c00107f4e1807c40e874c0aafdb02001ec67ba),(4,0x567267167067,0x14043580881e6085b6c202a274b660283dc810402ed6e8a9915a9801586fb0539094d5a83268d1dc009bd6c5983167d82),(4,0x77967767667,0x6c01177b236001b7fa246004f343cd62d9ec012cbe817d318ba9600013f68c506db6acd83dd9d0162883c80000481e2e),(4,0x677577277177,0x8d4c2f4bc83848854f51fb0e46099fe2fa7269b85917bf4426621e80dc8e74e),(4,0x187087977777,0x1b6c8d807db80040fa226c01e0ba871188b9601142ec01c8db66601ac9ef93600cbcd419141abe),(4,0x787687587287,0x1b00336bdcc2394d3198510c103c7aa190e53699136c1303bb7b634fe66b07a),(2,0x987887,0x86db64b23746cd300bc25f43405006)]),(3851400,[(4,0x400200100000,0x13664127cb98aa180570734591b6a9b6df2dba0c7280049afc800c0144bc000d9b456),(4,0x10900600500,0x2800709e0005cdca0651b3afac001a5b4d4404deb0010b1b1e6c14be5fb6ec401883deac364b002c9ec1136db41788c01e25a316),(4,0x510410210110,0x30318fa18804d76505a980283fdf2485de82a7772e8a64d82ba2674e301d17b5661d0fe60df1b6dea),(4,0x120020910610,0x4008088f12479811e2e41d36001a11f646c0efc87b0eb6042ef62d0016668e98404f90e3600aa60fba),(4,0x620520420220,0x143036e6f626c05215d85a10db64840400a433e8099878f581b8f7cf43374d8008abccc11058008bda8316),(4,0x240140040920,0x84e32c0041ba3e044fc000344fc22140602fa6686602f773032506c7fff7000421f202a364e6db0005dcd092aed1a9b6dca),(4,0x940640540440,0x100c67e000a97e92a1b0022ef789b05276e0002b2d4004e9b21ba6294ae8e841d663001ddf4a4c007f7ed443061a0f47a),(4,0x450250150050,0x4dbb104700aef983100724708309b349984494d8b5b1cc707404c5a3bc01c7f87ea8c0119ffaa),(4,0x60950650550,0x2c13c7a6c79181577b7f969b86a1b708400298745a6dd280e87f9aa0217eb032),(4,0x560460260160,0x3090346c8c275f80001fb7826d98479f3636d809b24f44a4d920332f28359b601773efd96d82),(4,0x180080960660,0x60005cbfc4dba6d802481f2241b789b6d1a03de187e8d364566b941030db2),(4,0x680580480280,0x2ab3da032849e40065d0fdd8206d406eed34d424abe3e82fd360be277a838871eab73a0a6c010e78000c95a026c0001b4f9a),(4,0x101001980880,0x2810003ee1f0283630df3af63db418433ef6df0ddfc048af43e6d00015a5f750d931964f314db78e),(4,0x601501401201,0xc0071feadbc938ce0012e7d4159b6ca0a21802978fd33156a9dc14a8021e7d1e2609a07b376c07a9e6036),(4,0x211111011901,0xf3a5ff003c3be8d364c4c3eb68de12aaf001e2f42a800d3f9207a90001e4f3f898167ed0036c09aa8f422),(4,0x911611511411,0x21b68d80d5968ac7047e6263b539836d584300052abe8b603fc09bd5985b41d04407d9fb72e),(4,0x421221121021,0x11bc20124b4346b9e8026176df26643381e101a6017cf2069de73e53608a94feccda019160006666c22),(4,0x41921621521,0x20046ef6f5ec00166df14c2f7473b4800b5fbc93013d3ec046015f16500a6c092b8bf905b7e0001427f2),(4,0x541441241141,0x2001cb7ed4d8085660007e7684c4002bc75f86d90c2f3c0ee8498601b030005ada58c00b9a1c84aa05d0be00472b3dc21b1b00de6b03a),(4,0x151051941641,0x30023c574129be40000224fb4407a80986e0f47c9855f3800e98ec13ed80a519fca62975d066a09b46c6c42),(4,0x651551451251,0x1300864179b4cfa00e7cc0029d6a169b6111a1eb019b6bbaff000a6af41a421720df1a80c07e1a8139b6a46c0012877d2),(4,0x261161061951,0x6002a8c00288d88181326361da801e0f00030bed01100b2a0d2dcdb3f3818f280933fc0b2b9bf7a86006b4f72b6c019c1b7e2),(4,0x961661561461,0x1b6ed37b36004b069e99411b06002da1e488604997081b36500c3a0fbf4db21053a00304c37ca),(4,0x481281181081,0x1409c042164326c0b0657b863f190007b653fce8211291a416cd8214f8006ead4284006b3fb54c3b16d2ca1b16),(4,0x981881681581,0x685ec1275fee846b4f4005117b44da02f56d04d3839c326db93032df709b000ede3cd0b6efa6a),(4,0x402202102002,0x8182db6f936000c0fc08d8082c2bcdf231c87c6b08114029faf7cc37de766da2),(4,0x12902602502,0x26d8016ff2f9020c2c83dac14f9817d5b0cc602a1ac005cfa84a21b64d1ba66d8066f17b0448683e96a0d8a),(4,0x512412212112,0x460936bf682005ccf6a9b68b60104fdba6c02ccd20d583ec3eddf3657947a71b2633d720daa),(4,0x122022912612,0x30ad057b136c00b89a1b1019aaf46ac93bd03c8adea1ccc1823468db545080d4116906d80115bdb26),(4,0x622522422222,0x141b2226a8df979b1543d4811ea3a818800f0e3f68c3844372e),(4,0x242142042922,0x15570191f3000665be26c00642bfaa066a6003d66c0360c4df6a9801c5fb0f5b00329ca024c961f802010d3121b74e),(4,0x942642542442,0x1b000308f10c1406e77de8a83e4d1c34f776501b50c195cfa6826c049747b24c20003091ea6d807ba9f452),(4,0x452252152052,0x6db726150b9e26d80096dbc0db00007e1fa9016f3adfb42111d1934c0db13d87bb3fc80a),(4,0x62952652552,0x602b6d8002193508040d80004a4f14d806f1ee4d8132cbd008ac4750836dea4c568e16c09812f660010096c2a),(4,0x562462262162,0x6080fc003e9fb05b00f6b41484027707e40290db649b00329c0009634c586c001bf5fe26c40ec9b14d2021b000688faa),(4,0x182082962662,0x61bf502099c00524e7ac9c668dab4a0563c760510001670f050c2a957907661620c00533d38c4c6b001156500a),(4,0x682582482282,0x46d446000153fc90c002d439202280283197e9e6da100325780006c3f35412d67800920f06db0af5d97a5a),(4,0x104004982882,0x3b5fcd9346a9a37e98781c9f9d8036c052f6a00cc30a7b64fa34c3600379379310c01c9578984d8da327e),(4,0x604504404204,0x4640db3bfc842191fb709b6c8d80b391d43531072f8018fd79adb0002ce3f8980ba7da402a8300983dba),(4,0x214114014904,0x40001c2ff5191e43d4ca625801137a1f261b7c840028487ec6c9a985ae40510015cdedd3037f7e0002387a2),(4,0x914614514414,0x36c0001fafd261c9a1b080d0a001377b0000887410206d18c9d7400012c7b2db6693970792f001411ffa),(4,0x424224124024,0x6d800b81fd0d8091c80f0480400f37cb4098ce878e2181889fb74c011d3a2de9800463e885d41b822),(4,0x44924624524,0x1b6db6c601d01c00037dd0d0de3081d9b02273cbe09371418646e470f41a6c02d98fb226dba),(4,0x544444244144,0x8c00452be41ee3a336603876001b17d028221f6d839b4403a3361a27e6739730425cc1278e4001de7b06),(4,0x154054944644,0x8dc806c8a34258085190c5325e1e8d461b0001b7fe49a31aed489a1886c170cf9d219368808081f60001c847b2),(4,0x654554454254,0x11b3b601e45cf471e0af364d828c7b24c4304d80135bdf284187181804c7edb76),(4,0x264164064954,0x307751e4288dea85037c008d53df2859e596e0688680a9a86100ac3068c58002dbe8acdb6003104fd360020477ca),(4,0x964664564464,0x36d96246c74825236c14d88f71fa288db26160000557f81b60049078a2cb7c004212f336c00f07edb2),(4,0x484284184084,0xd849e80e10008c002b25f353002363e650dbc66d911aa09e3c833cdbe7edb014c5fa6a),(4,0x984884684584,0x186307469c41f7b0019ddb40536660fc6c3466c003f0fa518005753d9321911ba5d0a40260a7fc2),(4,0x405205105005,0x364fe19a36cf6c00d6afd6733036fbb0d89236afe3db109863bd7b470e436000792f2616e180332d418980a7ff416),(4,0x15905605505,0x4602d267dc18728e003b9e8053263fa1a520625b90648fa0600f7f940c9dcb51563037461b22972d41ca),(4,0x515415215115,0xdb00066d789bc10edbd2d360ead430002a7b44360db63682110018af9ed84ebf052905d25236d4d80586fbd6),(4,0x125025915615,0x94990e16c0893dc33046062f606c807ab2f494d83bfb17d8ad80207d1e2986353c0022dff020000384fa6),(4,0x625525425225,0xa2b9b602310967d8c53001e8578858ce8a8800407eddd8041bee1b0d01cda888af0026358fa6),(4,0x245145045925,0x20827b0000f7ef346516b0378e63c6ec00957c866618040416f44c300f6bdb7ab8364d822ace846db36),(4,0x945645545445,0x409a800268b0000c234066e536c42e075805d1a75626000a12682a41b6e96f7a8010150feeb6db84a20680273c9f07e),(4,0x455255155055,0x60608d1d086c000179f826cfb05d8000903b0d48dba0082f7de2221c6af30000bf74626a394c8400545f412),(4,0x65955655555,0x2866adc321ab1060051d8fb0e79b64196036bd1cc8ed860c0c45e437000c07c83b10d2f58e8f82c560196f346),(4,0x565465265165,0x3ac640000a23f9c5ac340009739f89b6f5d816ce0023fd40d38d0eb1d857200086d7e260de59a00101a),(4,0x185085965665,0x322bbca0351054b2d884c3259800b67d08081b64b10d997276005113fb343000b8649e82002b9f442),(4,0x685585485285,0x80574b4879b001ae1f93348380c832005eb3d435c9a0edd7c7d008c07e8ec252420699372008f74f8023506c02),(4,0x106006985885,0x706db26a1b6ef0a0006beea0a9800eefe4b6de920df3360046df7cf210a2f6da32),(4,0x606506406206,0x12002b883df3a0164fc853304d6c008135022270e006e6e405c906d8936a9ed81c8ba1a9b609ed306503a),(4,0x216116016906,0xc062beec6180069efba0818072cd08c20215341d87a61a07c018595eca08f91bc730005453e26c024b5e88e),(4,0x916616516416,0x30063efc000b0afe36c0050c8f9a6c68e4ba11436c000479fd393e874005469dfc460367674a4801b7fbf23000a7b782),(4,0x426226126026,0x4355a21c000f36d05edb1c4b7fa05236d4a86dcd58fd6801d5e84991ec37623210009737ea),(4,0x46926626526,0x180c6cf6e61127cfd0862100021a7c398020a6a04236111b4ab474c43ebd02615eefa386),(4,0x546446246146,0x6db06f530ca0b155e8f01e314d3d040c00016cfc986ecdc0052d4d804402ff3d43860e518368e5741608b46a16e),(4,0x156056946646,0x301443c81189ffc010fe909418adfb7ef4db7a8c41934f77411b6c936d9b8bcfa4ac0a2f99a),(4,0x656556456256,0x150b506db3a30273d06507a62057fb212768c004cdffd11b6d14091cbdbd130bd0ec0008f5b402601fe1a842),(4,0x266166066956,0x1814e0da80361b6090017cfb7e2300aee5ed536c0a97d9fd6dba65140b3affbd09d0039760017eb9006),(4,0x966666566466,0x34f7160019e74298023efa4238304c1905c5c9ca010c1b149d4300c256d800ec018bf000241f45a),(4,0x486286186086,0x28083a7edb7a33ce26a040e0dda30db08e306daa6d81287da2c005597b3461b786c00793e7b2),(4,0x986886686586,0x1faf6c000cf3e9b6c0004ebe291b073808e41841862b6de39b009ee9fa24067dc80000f43f823003f5edba),(4,0x407207107007,0x180800de846127bf00447dbc9c800b578000617eab6409fce03d019b44bcb90649323cdb8ec3a622b63000f0ef475833b7746a),(4,0x907707607507,0xc0230fbb371d4a5c00203f40240095ccf04407edb94dbe6081526976b3e80260019fe0000fefaa),(4,0x417217117017,0x117f21bd601968c000fd79822705c00d55e41a9000367df8b2005e1cfc05d1900501bd933011f2fbd50c00a12e782),(4,0x917717617517,0xc4e4fb0015cbf451a2a2f8005e7a32602453506159730933adcd31e7301997431537c8000bea4f15364d5ba7f4d306323db56),(4,0x427227127027,0x3cfe6f598007927c24800284fb169924601f0a13e0c044434448506a9e17cdb66e),(4,0x927727627527,0x1b007187fa90d8004e24fe53001935fcdb1354d80052e5a6a627c8e10299038759eec0336d4d8103bc001cd7416),(4,0x447247147047,0x36e54812c2bde834c207330001847419b6d536c15a91768cb4da2a18203ee802e1032cc1d2),(4,0x947747647547,0x11b60647ac81421f4b6db729b02b6f9402b60173360990118f800eb7f2a83626749800297b9066),(4,0x457257157057,0x4600820979886c000655e8e6c0076de8b93f899d2dc46c00074d7d9b6a87dee40001abef431cf60001c9fa2),(4,0x957757657557,0x160c02c0f682ad700aeda2aa1b008270fc88d800758f578887e5b721b31086084153d059883edc83286010b3466),(4,0x467267167067,0x18625dc000dfb444c066daec1a6d3b7a86008c3b1ad30023a3dc2183477835064600d8b9b2c6e95c83a),(4,0x967767667567,0xdb005f77e846c0189a7c9086e90db003c40be12b2d00539cea1c6db3c40fd0db15b6d8a),(4,0x477277177077,0x15029489f403040fcc54d893002237f2094ca18ca0d53706b0473d8088002c6f82),(4,0x977777677577,0x37bf200310d5a1997d0c98206db66900f25e000b6ce430506d39e8f2029b8235765b006de2),(4,0x487287187087,0xc1bee43d59099b026b19d1a600eafd9a46c094a5b280051bc00955ed9118001649fd346c5e1a00002cff76),(4,0x887787687587,0xa0087eea0cdb1e595cc93600d735026c344e8e5182827e18de8431ce1b3076d087c5edd2d80353af86),(1,0x987,0x452d002e36a0846dca)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(3839624,[(4,0x300200100000,0x308efce1a36d5369f014f747451d4d0001069e2fe46d040031de92918056fcfe4c06d56000983426),(4,0x10900600500,0x403e4f6ad80fb8fec1c8c028e7b92f3780079ff6cc48aec3606db5475d749662592ffdda),(4,0x510310210110,0x6a24d3f4db0007b779a43209f324d1aa24102e8e437208e0ed29cd813bdbd990256b0013f6d052),(4,0x120020910610,0x10334de4000064af565bc0811dc86a20a03ba2cf41300ae6f7290008c7c1cb2da36ddcc4d0340001d87dd30b22ca036),(4,0x620520320220,0x1b6d89abe8bb0610204158fc68088f53c1f094e8b4725c03e4d096d0316304027981befe104103e326b062),(4,0x230130030920,0x3602867611430ace1ecdf103f21d410768d18000905ee90123df409b0040e7eb21868185f416),(4,0x930630530330,0x181ea74029136009ab743f6600b7fb4636d12066ff9893000320fa27b43457a4933ee16003bf0fa852),(4,0x350250150050,0x6db6141b244b360ed11d0508766d9336c02343dc9b0a3c07a32),(4,0x60950650550,0x389e02dfd41d0e4f601340e6094d80125fc484235ce0d05101c02c00a16f422b0dc800020ffca0803967b15937f3003e05a2a),(4,0x560360260160,0xa3844b6503e11768c2fbd1692a6028390301b878a5f4000f3abccc0bb71c30094b000037dfb27660565d14e),(4,0x180080960660,0x6db2d3a3a791817763f4179400dd57ec5a04edb416327728e36daa4d8000953da860dd2),(4,0x680580380280,0x6008507b72178e6a0688b7e00176fd5a1b001ae278a63ef4f74c1607802567300b36d09b26),(4,0x101001980880,0x6d87c65ed2888980df9ba61b786dda21192021ba6c06efdd846c2e5c2036),(4,0x601501301201,0x306a2ba50c005c89a81a183069de7a0b656831cd1086d818de47a088cd1001d81d20a10d80ec67fa006),(4,0x211111011901,0xdb001247d83d191cb6e00072cd1d308cb5c860e603b9ad43dd0080e9be10027fff8640720600281d10c2683a02),(4,0x911611511311,0x1430022ddfa30118fb6ed90672011e7af4a4f3b9ba980204f66a001ed7b34d80072b3fa61b66),(4,0x321221121021,0x3618365d294c002c57b24011a73ea9c58e8dd33504300776c9ec936db74d4011ff8009fbfd2),(4,0x31921621521,0x1b6645fd18081a4e83443644c815360023a7e843b526250db2),(4,0x531331231131,0xdb000e79791b6004aff74d800109dea46c0b649fa09059fcccd82077182b32b21b7730001cdfd2),(4,0x151051931631,0x130224fac068048dee814d8078d2d8a2305be4b282126f0980523010986000266e409a365e3ec65042),(4,0x651551351251,0x130030c3f21010e3fa3d10a068085b5024c36628c076b30002e8d2054c01357b6f961bc6),(4,0x261161061951,0x3618a914e8914000f02fee936d0db628c7df9b0360107fc20245c9f6c56c46a0c87ee),(4,0x961661561361,0x437054797303311fe807b75f200590e960e3a2b26f8d801f9da5a61b10d12584183fb90dda),(4,0x381281181081,0x9801327ec205777e0008ff080942f3721b2806ba6d0d16a3306eded8028dba739b0320d18de0710e6d022),(4,0x981881681581,0x4340ef3017cf3c48d82b0009ecd1d3001637e4c0a3ac00275f474db602822),(4,0x302202102002,0x236001117b55b0064ebed22fdf3029b003fba843a03a8e428254d60b4d80f36d3940232fb06),(4,0x12902602502,0x36010e707991b7c941801a57280940a95fd20c666181b140a9b00641ec8c2d77376),(4,0x512312212112,0x498096db84c0221f7e6c0c917d0e9b6f16d6168410d322ee83ba5a),(4,0x122022912612,0x3603b2de4146c5addf8001539f373649b87d420d8011e97922346437a87e1c008e52ff6d0ff9f56fef452),(4,0x622522322222,0xc36db836c5130a05a7d03388281248308cee96a0ce304b27300131e696d436c1493b0c45f2b1a82a),(4,0x232132032922,0x160d99b468b3a42292660d950c5c6ff08396c0248fbb36d1986e89a80a21ba),(4,0x932632532332,0x4e44689000b0bbc92457a1b6d536d800c93df26c82739a4230166ce9ae00fc3742a),(4,0x352252152052,0xda8248f97282110bec02cfec0a10318195c000b976291a076cdb24560f385807d43b006),(4,0x62952652552,0x3413c001421ec61039b7794089898ffb0240b4f082d4d80336bddb3629b6dba51c39aa),(4,0x562362262162,0x21b44d963504580bf9c00145f300a1667400377ce8246b3e01223ac0488e5c99f1cd9b40b29ce040269f80037ef426),(4,0x182082962662,0xa0db805cfd203949bc286c14019e5e8230796b082536db6a100027afba),(4,0x682582382282,0x186d800212f4680093ce8071400629f432a8590d9b4db510d8103ace8966c0040fe004003004efb6),(4,0x103003982882,0x180533d1ab605107a3b726d5465adde00241b50d4d801feffd8c02bcda3a4c1bde500886007c9a52),(4,0x603503303203,0x6db82ec7400960f4a49020fb77a15600bdfd1931b6a0fd36dab3809c9fd2002860012a7ff6),(4,0x213113013903,0xd81b497b036ed88dbc3690b37a18b1052eb8019134140137ba5a6c0044b7b536de2),(4,0x913613513313,0xdb7a460051dfe6cc320a6604bc1a87a6db44603b8e1b454d857afefcdb609be3cea1ee),(4,0x323223123023,0x36d54c056cdde2f58300597f3f0800623fe9b6001d87a9b054eab494d8004cfee404613c00053fd0de),(4,0x33923623523,0x3602fa68a68a93430005a3da0752000a82d0db6c136c0644f8000ad9a3936c5cdb66db74e),(4,0x533333233133,0x8c4a3927435b584268000ba3e56c0162300026ad293017b9b402ecc0350dbd39057d43e107a),(4,0x153053933633,0x90611b9375065828adfa152717200a11b841cb00e9fdda60243b00096bd0c9a0185726f62c540c0833d04f306ebfa0a),(4,0x653553353253,0xb36ea08cdb04dccdf49446420bb5b800dbf5094d8040865028c3d5b66ad82da139147805bfc81a),(4,0x263163063953,0x2bce0402d1e9b1800705aba1d8618c025ed833688e7e180688db3195d8402d86de336002ecdfa5395a1a),(4,0x963663563363,0x8db130018bfc591802b3fb5247fa1b4c22d6f5004c05c8fb766db6c5410c741dda2a),(4,0x383283183083,0x9b0036f37fb21b6aa5805c8b3615b00e003e0cc00dc1e43d0ed580308ec0926c15b7ebb02b600871aa002),(4,0x983883683583,0x8003f6fa30d826db910021e3000362d806d06d80b0d2d42850001e99f669b01313d8b887ee),(4,0x305205105005,0x8c1bbd3deb6cb1697d0c8898059401abbf000224e43510db666dab36db0305b193d82),(4,0x15905605505,0x18025d9a588db70900db3db7368572b774e421f36c0bbfc2fe650c940469ded8a),(4,0x515315215115,0x981672fc8208db0003ed78a6c00077d7e0c3be4366e6719cdd3467bd009b603775a61b4018757a4a),(4,0x125025915615,0x306157f747ab6454c01277429b28f43219a6c08b7f6c4c32460083fd14f36c001fa7f061e1f9026c2a),(4,0x625525325225,0x241b194394745ac8335801833d0d936dd28d8011043c936c8c21b448dbd58605f0010ffaa),(4,0x235135035925,0xdaedff80030fd82600ebf7d926db12368db52b2ba375b6c0036cfa66c006cc7929ba),(4,0x935635535335,0x360120fdf1816ffbc66c003577fc6dca46c0723872815b14c1c00aefa219b989dacce8130db6daa),(4,0x355255155055,0xc93c819184874d0926d889bdc043cf20a9b600e326846c94970f4966c744be80cc100a),(4,0x65955655555,0x280023b8f26c0cff63136615539f1848a13f1d2d303e8ec48617e00166bdeae6d3c883639d1ba6),(4,0x565365265165,0x6c2c678e8436c536c94118bac180adaf6e1400ad85f6736042a5d503961a21802a235096),(4,0x185085965665,0xd43b283009bbe889b2583efd2000761c870941809fbea00a300681743b91800438fb40e84faa03a),(4,0x685585385285,0x8db148000428f2448de8d08c000463f6c9b2186e5e9b0060b95c81058fa0024fdfb2),(4,0x106006985885,0x6c00ef9fc1a8fa108824006db6000dfdf8e6c006037e0b05809742a6db1e0bd1a98015461022),(4,0x606506306206,0x18260f981da85808ffff68110af3c83136c38249d01cc50198179575c09736c82865a49b0098fd92),(4,0x216116016906,0x7eb506ddd9030012efdfa6d8843002144f06506d8001547e96b7324d86c5ab6835db6dca),(4,0x916616516316,0x100cabda18a94e60f432b0f3626286547b41000a3790746fde065cfec18db00a6f800251f72e),(4,0x326226126026,0xd81cdea069b6d93982e26004ecd89228e7b605262760eb305a543000841a1348305227e8490d8001dcfc2),(4,0x36926626526,0x4ecd85bc9a1a46d91b0f4b27601984b13a799215da364db761000833635e),(4,0x536336236136,0x28012b3a80b901825fa0255d79904605e3bf580d08241b00217f42a6d0077bc6846db16),(4,0x156056936636,0x1b0267d1cb36d1fc81607eda11b00036d7e5b60093b682824af80194f614f360414f7ab4832),(4,0x656556356256,0x44710c085bb0169800917fc7ed9400005fbf2a035a7b16432c02d40518ec0c8db46),(4,0x266166066956,0x2000a2f4b388d2eb4e4a10d41bd36c0018bfc1c880d89374db25b60575fb66),(4,0x966666566366,0x4240fd69267d8342001cb8fd041b23adb11838b791dcc1c8d0a07ce6b01980850da12),(4,0x386286186086,0x3a06025e0b4b483667b8efc82a90d844393a71b6d4d0e874db60200028f7e26c0bc3cfa06305dd7da2),(4,0x986886686586,0x9fb4604566dc83bb6000dfde498650b8009ddf6142837c99156bc007825e2edb6c1c8da074eabe1062c2a4b8000221f96),(4,0x307207107007,0x1e47b975054db37e4679d0a60ca55ee5261b0120735437de66988d9f9b040009ddfba),(4,0x907707607507,0xc1d63de08d474354db64da015c371a3b1c430165720a9ba6175780053df68a80cc1da52),(4,0x317217117017,0x6c185568fc50001069f69b6c82001f9ef66e1d7328256d018a8f7a42814df46e5418237ddeb4e6),(4,0x917717617517,0x46e9311d80014c7f6699408a00254d8a736cd6c400367b0461ba36d82),(4,0x327227127027,0x11b6e68643062400331d6ef4408dab202536b7bf36dbb4dbb7078ded82),(4,0x927727627527,0x4308b53bd859b6dba48da98c16f37298ca2e41f1121088c1ec3001d3ff2),(4,0x337237137037,0x60989e0027ab21d9b000a61f29b00394dfe3a36d9a9b6cd6f00e4fcd1d10d800603f04dbe6),(4,0x937737637537,0x28374802a277f098b877f606635f200c5fda880572f20e4c660f402f567336),(4,0x357257157057,0x11e9b628801747b5322a200254f6e56c0d8ffc2014761d14028ed9d863b6dbc6),(4,0x957757657557,0x202e79fb876110bcc99b0013af8118021ea7b3241bb608a46889b60022b7e241186da3a),(4,0x367267167067,0x40257f800248f8ba60981565a81a80ff4e60d99b6fc875f0051b90e9e2001e95f26d802c6c3ede),(4,0x967767667567,0x430135e61c300046dbb10b9d1bb36db34401deb68e6015e30c094818d9801bf72166d86c167422),(4,0x377277177077,0x361df85fdb642f3f6c56db0002fdf6330a9b1ab187f689b612fc9fb064db4213c6d02a),(4,0x977777677577,0xc0242bf20e90c5808c809db73c6a1b14db04f9ae746267de86d928210600a4fb0734852),(4,0x387287187087,0x20c93da23902fa17a0523600decbf0db8718072ff7b8580240e815431279eda00680061fa6a),(4,0x887787687587,0x30604625fa28815e35ec59b008cc4f0118047af72c2181159368897d39ea46029bc7b17b6c331d8fa0a),(1,0x987,0x300ccc347c618006def76)]),(3847816,[(4,0x300200100000,0x4c2d8003afb50276da3323b4034986989002417469b60cd63a13e3237800e18fc49b6d8a),(4,0x10900600500,0x286d2c84be40d17f7004a9c0002bbf2532180a2e9fa01101f3353858a270003f23426864089a23f50b4db536db000101fe4e),(4,0x510310210110,0x6112eded530db22364b20473a7800266d1530479990ccdb463502f4666d8002e5f56604b8aff36),(4,0x120020910610,0x36ddbda7e9b204b2ca390736d46caba7a7427a20c000a53a116d95f79ed0d3618701f409b22002),(4,0x620520320220,0x1a8e05d5a315836da210ff37302f7da3a6c0324f6c562576e8b4d823af8ffc3022a),(4,0x230130030920,0x400d9cafb32165d86c9360083c9fd1b6003a60f833066c5841e983600023d7a26093574536d00d562e8b6),(4,0x930630530330,0x18a0726c009677826c4cd9e6a126db34cc3179036c511804346),(4,0x350250150050,0x36db46aa9b0e14d8154cbf6a61b6d9c4600480be5605cfec7db36227d5d0c0cb05a),(4,0x60950650550,0x300b27e805c83689001117b7620829b706daa4600e52ec3c40338cc001f0fa1a),(4,0x560360260160,0x136d81d9efec29878b7080136c012a1ae855808c7000fc6506b1758f6006318bd96016f75056603cffa0436dfa),(4,0x180080960660,0x1003edbc0004c7b02442e4002587fbd6627ffc005f0e8e7f286e9680408c03a1c52fa000c81df29b01a8ef628004faf16),(4,0x680580380280,0x36e8d8056d60005c9d292331985b044dbf627f700159fdaa86d80013f78215e3417b6c2b042f402),(4,0x101001980880,0x18281c86e6db44db6a98026796f6c93b6209dd43a2d33697e8cc420913b06c0a),(4,0x601501301201,0x1b6019006a046c00425e0a12dcdb086c002d4783a4188ebd801bbe7478c31408000089ffc6daa),(4,0x211111011901,0x6d8d8e45cc0986e4c77474cae47c874d8005d07b26db3360039afb31020673dd99028d261a1a),(4,0x911611511311,0x9b016cc4d30d800709f89b2451bcd1b04484ffcd36c080b6e7f27b590c0015b5ec950d8a801d325fc6),(4,0x321221121021,0x23009767435b2be89800d163424db00299fbf370b7d356829b606dff3548e56db6050004f679a),(4,0x31921621521,0x30056274a320f74e7d8133600cbb3ecd9b00329f729b6082a179bb663e5b600297b4e61119fd82),(4,0x531331231131,0x10cc1250372e6d8b7242ca023608ff9074c4002ee1bdcc53d347884100f573dc863b6de2),(4,0x151051931631,0x3608715c000427a50809eba80a841ff20000c9bc146c01341793e5a55f357db6d9324cf74208436),(4,0x651551351251,0x6db31d67d7a04c2405b0c9b60058ad3e8db72cc011b5f450d800c8a7ba4008847d4d82066),(4,0x261161061951,0x23009344f064608eeae82f0b3fa0000503e61000234f06665c3f800638fd0db007a26000366d2536c0ac3fde096a1d182),(4,0x961661561361,0x11b6e4356e002d3d11aa06c65f4351404046fe83536a2cdb0002affc12083fe00747d2cc8bb8c00f6eba0a),(4,0x381281181081,0x9b1e694f200d402f93d8a2180e5f60005c9d10a18000e71f0c8d8000a13dc8085fce91185e866d83abd1bb6),(4,0x981881681581,0xc06e46001237d1050c01a99e8a4db17d8c9e8326003d087a24c0222e741e7700070bfc5cc1b0557a0a81313cc1ca),(4,0x302202102002,0x603223fdedc3600e6fa192f1b300007c49ecd80b03c00101f6c0a46f2e60b0db5e8254140d23f6),(4,0x12902602502,0x1b00e25bea61b00c93dd2706da08641af36bbd5e10393666db6e6d800110f9a),(4,0x512312212112,0x882f00393e8541abbe6d59b633e8cdb1cb65e62de9ee50d80de1ae84614626c3a4c055decd6c0ba0cf2026),(4,0x122022912612,0x1848591b0012d8f044a9c8006a44f4580fae721ac98013c7f800102b494db4530c5f7f90e4de2),(4,0x622522322222,0x6c11e4af6c0db7a8a63a0004cdee608ac004e1a83944fad40000c2fc1f901482e857080f9b606c10da60005dbc82a),(4,0x232132032922,0x6213ba1b434832615cb003fbd833d190160b63a1d9a686d8019d6f0489031401fd6ba1a),(4,0x932632532332,0x8646e046c813cdecf600a8000dd3e2b0c3162b27dc18900293c2015b014eb00131f50148d8407a49a0880241bdba),(4,0x352252152052,0x36e821b444746c00ec0faa6c83f28bc1a49b009fb081591c374297210983ec45a81a),(4,0x62952652552,0x200af6bc8188c03e9300034ec2077386e93ba2b01722b41620201beec2c0d69b600663bf2447ee0003c37f2),(4,0x562362262162,0xdb7212764001e9ff94da00af503634c326d4093a09e701a3b320ccdd2fa6a4e902653a52),(4,0x182082962662,0x6db706064df000a04e92f30a58b8011d574408b7f6e10c1b036d216cc1f0ef000320d42ccc096ce7992),(4,0x682582382282,0x236d0d82a4c68aa6f56db608803d970006e3d603302d25bdb940800518e836d8056df7056),(4,0x103003982882,0x840a674f0000abb4d583f0da83a803d37b7698085fec536df3430068168ad3308281b66),(4,0x603503303203,0x28041d8e82b04dfba5a6d82d593941c2020a5400170fedd88dbb340dc0a87442c1139a12),(4,0x213113013903,0x433646381fbb05623e4c03e1da226d83eafcd824ab770003b6f744c1a321141a11f39e87a),(4,0x913613513313,0x36c00076df9586c0072dfa210006a2bec60a17200043acf2448155c359601981c9e8e9e254f3a8788c00f27fdc2),(4,0x323223123023,0x18b4278000407fc6c30b419601a6d8143404a7fc0d3134c04336bcf993b64626db16),(4,0x33923623523,0x619d0e05d8961127a00014479a6d920a0df6a9a2ed5ff40be60266d1530c73a3fd8179b6dea),(4,0x533333233133,0x286007dfffc3606144e8c459b660c5955dc01fb6c30736c000babdbad806aae100b3041a2fb420f2d300360b416),(4,0x153053933633,0xd9a35d80064da59b002a2fda224001a53ea0afb14dfc00c0fa1da4c004d1fb10c0eb9edbadb600268bd82abd1b16),(4,0x653553353253,0x1b112323501173e90304d800782bea6151edefd36e48cc105b619300b33ddba3007e47462),(4,0x263163063953,0xd13a0a0636c00508df93894380aef50b6d801053a193002dbff9b667a26b5024db64beb76e81302fac6c02),(4,0x963663563363,0x50013211f17db6000779e688db6061b00df7c3c51f0f0013531ec4cde6c0c42d14c28af6005599be9e),(4,0x383283183083,0x21b6cd40d829a0a20011c3fc87cae874c8c8e9cd4312301a236f922802),(4,0x983883683583,0x1ddbd000534ffcdb34c103f030d290103fb0002d97c323641ea7605a6467e66d0020025c5fe9e),(4,0x305205105005,0xc5e97001a8688187dcf19b00fb3d850f53a0004e1fea6db458318fdf2639aaf3d5801495afe6),(4,0x15905605505,0x186000c95f0b6c0fe3ccfb4c7191c005e974f36c00317fb347cef0091bc000709a01b000497fd44604e657f930989a3a),(4,0x515315215115,0x80482d31b07fa747098b2fdd831b0ac7d6004d05ac1a983a8f40632423410f31960624c00df97fb625cd801e4da62),(4,0x125025915615,0x30d886004055ca0f4757b0d82167b729836ab000b93618c15ffbdab401775fb34d800ea3daa),(4,0x625525325225,0x36d9a0828c004bdd81b9b0189c6bf140342d252046dae8836dd07ba601080ef121073003fcafba),(4,0x235135035925,0x1c67d12d74388011879b670802c06e82d474f90c5108eb6c00996f364dda028d5e000266f92),(4,0x935635535335,0x100030c7b102acfdc2906048bed89313c027668c98294c0285da01200b1834c64db27cd1025c00982fa02),(4,0x355255155055,0x2860109c2f53600356ff4800cd9f81b740a9400416350f265004ec1a7d3800b7be804d8399b3000142ec02),(4,0x65955655555,0xa1b6d16db97230ed0496a0e6c04c1fdf26db92836ddc200070ef069aa),(4,0x565365265165,0x1a0413c99b41a90cea0fd0520004c1ec44001083db2a004a1d405b60977dc16fcc040ad43ccdc27c80a),(4,0x185085965665,0x86f89a9cc16d21cb6614e86a04d2015126c2a3f0f6d536d48a5721aa),(4,0x685585385285,0x2901b684edaf60f8d8f72d68c13604a33d80302eae7294001af30001846929801a2f80079db08843002e5cfd19606d92),(4,0x106006985885,0xd0009787440678d1da231260cdb35b00579d09268b0c00eb4fa6),(4,0x606506306206,0x40013f7b21dffca000627bf8b4c01440f3080246cb46621b6dc2db6d9d20468e9c3e),(4,0x216116016906,0x4e3e6e10daa981dd7800df7d24c0588d8362b673165d32c20e536d9430187e1fba),(4,0x916616516316,0xd02c86cc3efdc01917682941b689a0b70000b7cf278c36a40368f612c218045be86a11acf419a),(4,0x326226126026,0xb00461e6d9db002d02fab98009e934b303407000b99d8b5323758d297b04d84297800e471e6b12079d80a),(4,0x36926626526,0xd8c83cb4d1c10315ff35a738c1b6d990024313e0993883899b80003f23c19001d8618149de1c862e),(4,0x536336236136,0x6170db8001e8f4f50cc3d4a1b0030fd41d126b008879a2601c2780037afc52066cbd093602a2fec2c8df3e),(4,0x156056936636,0x4d8069e3dc2d5e18e100a233ac17fc20036da244de6e098d0dcf7a35200cfbb0ed0d8a),(4,0x656556356256,0x1b0005c5be044de000ee079b36a2880b397d1d9b6e4dbc4dba61e0fd0e6),(4,0x266166066956,0x27af60db74fc836f306d8086002e4f24c113fb786c006e0fea6dc80d8db4c540303b00292740a),(4,0x966666566366,0xaf18044fcc13038016a0ec61b1360a2bda21836428c7c0917e7080dc4065d3de9005db9a0a),(4,0x386286186086,0x6d811561d836c192fbdb46603632e415b092e06828428169d13465b02a0b0801236dcc1459e0070dcf82),(4,0x986886686586,0x4d142ae78b00a832f72b2980e00c5b721891c0a2ec708052800300ef91360f77abb0b685245f40980f0ba6a),(4,0x307207107007,0x18604007e41d917f4001d5cbd936c0030efea6c001885f2cd80c221a39145840e926a22cf368140f8027be000577d04e),(4,0x907707607507,0x1001acfee0c62ddcd530231f0006a1e86d800893d93302bfdef1608db80106680d31c628fd9ad8026b1fba),(4,0x317217117017,0x6c0ce3c8288d526db0246f800133f9b50c0b043d2161801557000185ec0a306dbf48029139bd92),(4,0x917717617517,0x740c0727e00173279b109b4bab594108804d3ae4048d15cbc368259b6c42000d0c7fd2018cfc000ae7a72506dfa),(4,0x327227127027,0x68862c6001a43e8314350c8c7b440f30e78300085b080911b17a180261bfa3320bf5834236d8a),(4,0x927727627527,0x50d800c1af336756336c32467b6004b8d15436ddcdb0033797e1b83791b8000ec341450005177580cc0163c7b2),(4,0x337237137037,0x180b0d741ac9733e000aafc5740ecd82a882d35489b6035035132bdca05440f6cbe41aa6de2),(4,0x937737637537,0x9ab1000285f44f3ed1fa4b6c7c6dacd86446f52360841014ee00d3c946a),(4,0x357257157057,0x3705130ed08e069cbde8a5400bc3a801853d30023eb50348607a78dd393fbcdb14d82df923840eb602aa7b96),(4,0x957757657557,0x6c10313d259b6dba33358040e696db404a561d0adb00216ef841f01e8d9100166db0ad06c002bb78a),(4,0x367267167067,0x36d805307de982f1bc0002aeff6208435643e501b2018b7a1a26d940d418d0d18d81863e804e0d80123e7dca027c18016b60002d3d25e),(4,0x967767667567,0xd9102cdb369a0216c9fe818842d6a7a2a602ea5747451c68c92ccd1ab62337df2),(4,0x377277177077,0x323eb3005a45ec0d4db748004cd3d82c0c1eb00038fe4058a0c0db6eda6db5099c86a21cdb3f04acf63de),(4,0x977777677577,0x4497500721801cbb00012a680c40c5aba308ceec6e003722d3936d860d789b04b4623986e9e9b0edc747086cf452),(4,0x387287187087,0x300d55e0006887a2c4775c00224d8a6804d87000509ca0b6c2bfd840a88e1a3736405fb60130114935006db0012a27a2),(4,0x887787687587,0x3702b7e6e9ea006a19835646030fd4fcac811320000d13ecdb2201a61b6ed2832611c6504a),(1,0x987,0x11b0480407a822)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
set_option maxRecDepth 50000 in
def c10rows : List ExplicitEntry := ((c10g0 ++ c10g1) ++ (c10g2 ++ (c10g3 ++ c10g4)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 19)
    (selected : c10mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0)
    (hrange : 6501110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7)))) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=9) (cut:=7) (depth:=3)
    (prefMode:=c10pref) (by decide) c10rows (by decide +kernel) (goodAppend (goodAppend c10g0ok c10g1ok) (goodAppend c10g2ok (goodAppend c10g3ok c10g4ok))) hp hl selected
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
      have hb₁ : 6501110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6501110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6501110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6501110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6501110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6501110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6501110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6501110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6501110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using hcount) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 2 = 0 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 6501110 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using hcount) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H4_R1_H1_R1.H4 := CryptPrime.PacketNew.excluded
