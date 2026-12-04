import research.Resolution.SignedUnitIndex

/-! Persistence of the unit-index term on an ordinary vertical face
of ordinate two through an arbitrary closed finite-chart step of a pure cover. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries IsLocalRing
variable {k k' : Type*} [Field k] [Field k']

/-- If the ordinary ordinate stays two, a unit-index term on the old
vertical face gives a unit-index term on the new vertical face. The argument
uses the actual coefficient at an arbitrary closed exceptional point. -/
theorem pure_ordinary_unit_index_persists (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] [CharP k' p]
    (F : MvPowerSeries (Fin 3) k) (M' F' : MvPowerSeries (Fin 3) k') (q : ℕ)
    (step : IsMixedPointSuccessor p 0 F M' F' q) (prep : IsPolyhedronPrepared p 0 F) (prep' : IsPolyhedronPrepared p M' F')
    (order : (p:ℕ∞) ≤ F.order) (D d : ℝ) (integral : ∃ N : ℕ, (p:ℝ)*D=N)
    (offset : ∃ h : ℤ, (p:ℝ)*(d+0)=h) (axis : ∀ x ∈ polyhedron p 0 F, d ≤ x 1)
    (total : ∀ x ∈ polyhedron p 0 F, D+d+0 ≤ x 0+x 1+x 2)
    (next : ∀ x ∈ polyhedron p M' F', D+(D+d+0-1)+0 ≤ x 0+x 1+x 2) :
    let Q := projectedRegion (polyhedron p 0 F) D d 0
    let A := sInf (Prod.fst '' Q)
    let E := D+d+0-1
    let R := projectedRegion (polyhedron p M' F') D E 0
    let A' := sInf (Prod.fst '' R)
    sInf (faceOrdinates Q A)=2 → sInf (faceOrdinates R A')=2 →
    ∀ i j : ℕ, (p:ℝ)*D-i=1 → coeff (spaceIndex i j 2) F ≠ 0 → (j:ℝ)-p*d=A →
      ∃ m : ℕ, coeff (spaceIndex i m 2) F' ≠ 0 ∧ (m:ℝ)-p*E=A' := by
  intro Q A E R A' beta beta' i j unit active abscissa
  have pos := (Fact.out : p.Prime).pos
  have front : 0 < (p:ℝ)*D-i := by rw [unit]; norm_num
  have oldpoint := coefficient_projected_point p pos 0 F D d 0 i j 2 front active
  have slice : ∃ x ∈ polyhedron p 0 F, x 0<D := by obtain ⟨x,hx,lt,_⟩ := oldpoint; exact ⟨x,hx,lt⟩
  let B := sInf ((fun u : ℝ × ℝ => u.1+u.2) '' Q)
  obtain ⟨ab,P,irr,hP,i₀,m₀,l,n,_,_,_,⟨lp,cap,_⟩,_,orderBound,gap⟩ :=
    mixed_point_ordinate_coefficient p 0 F M' F' _ step prep prep' (by simp) order D d 0 0
      (by simp) integral offset axis total slice next
  change A'=B-1 at ab
  change (n:ℝ) ≤ p*0+l*(B-A) at orderBound
  change B-A ≤ _ at gap
  rw [beta] at gap
  rw [beta',mul_zero,sub_zero] at cap
  simp only [mul_zero,zero_add] at orderBound
  have lpos : (0:ℝ)<l := by exact_mod_cast lp
  have below := (le_div_iff₀ lpos).mp cap
  have two : B-A=2 := le_antisymm gap (le_of_mul_le_mul_left ((mul_comm _ _).le.trans (below.trans orderBound)) lpos)
  let v := spaceIndex i j 2
  have deg : v.degree=i+j+2 := by rw [Finsupp.degree_eq_sum,Fin.sum_univ_three]; rfl
  have fit : p ≤ v.degree := Nat.cast_le.mp (order.trans (order_le active))
  let m := v.degree-p
  have balance : p+m=i+j+2 := by dsimp [m]; omega
  have back : (m:ℝ)-p*E=A' := by
    have realEq : (p:ℝ)+m=i+j+2 := by exact_mod_cast balance
    dsimp only [E]; linarith only [realEq,unit,abscissa,two,ab]
  obtain ⟨g,con⟩ := exists_exceptional_line_transform p F order
  let H := coeff (planeIndex i m) g
  have nz : H ≠ 0 := source_exceptional_coefficient_ne_zero p F g con v active fit
  have clean (di : p ∣ i) (dm : p ∣ m) : ¬ ∃ U : Polynomial k, U^p=H := by
    apply exceptional_slice_not_pth_power_of_row p F g con i m _ di dm nz
    intro w _
    by_contra hw
    exact (prep w hw) ∅ convex_empty (fun _ _ _ h => h) (by simp) (by simp)
  have nonneg (x) (hx : x ∈ polyhedron p 0 F) : 0 ≤ x 2 :=
    hx (Set.Ici 0) (convex_Ici _) (fun _ _ le h => h.trans le) (by simp) (fun v _ n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) 2
  obtain ⟨z,hz,least⟩ := projected_sum_witness p 0 F D d 0 (fun x hx => ⟨axis x hx,nonneg x hx⟩) slice
  have low : IsLeast ((fun u : ℝ × ℝ => u.1+u.2) '' Q) (z.1+z.2) :=
    ⟨⟨z,hz,rfl⟩,by rintro _ ⟨u,hu,rfl⟩; exact least u hu⟩
  have norm : (((p+m-i:ℕ):ℝ)-p*(d+0))/((p:ℝ)*D-i)=B := by
    rw [show p+m-i=j+2 by omega,Nat.cast_add,unit,div_one,add_zero]
    norm_num only [Nat.cast_ofNat]; linarith only [abscissa,two]
  have minB : IsLeast ((fun u : ℝ × ℝ => u.1+u.2) '' Q) B := by rw [show B=_ from low.csInf_eq]; exact low
  have size := full_face_degree_le_ordinate p pos 0 F g con D d 0 i m front nz axis total slice
    (norm.symm ▸ minB)
  change (H.natDegree:ℝ) ≤ p*0+((p:ℝ)*D-i)*_ at size
  rw [beta,unit] at size
  have Hcap : H.natDegree ≤ 2 := by exact_mod_cast (show (H.natDegree:ℝ) ≤ 2 by linarith only [size])
  have lin : subst (exceptionalVariables (k := k)) (0 : MvPowerSeries (Fin 3) k)=X 1^(p-1)*0 := by
    rw [← substAlgHom_apply (R := k) (exceptionalVariables_hasSubst (k := k)),map_zero,mul_zero]
  obtain ⟨P,irr,_,c,z,_,_,series⟩ := step.realizes_series 0 g lin con (fun t => polyhedron_subset_of_prepared p M' F' t prep')
  simp only [map_zero,zero_mul,add_zero] at series
  let I := Ideal.span {P}
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  let S := AdicCompletion (maximalIdeal (Localization.AtPrime I)) (Localization.AtPrime I)
  let : IsNoetherianRing S := Resolution.Lipman.isNoetherianRing_adicCompletion _
  let f := coeff (planeIndex i m) (pointSeriesEquiv c F')
  have bound (n : ℕ) (mem : f ∈ maximalIdeal S^n) : n ≤ 2 := by
    have result := completed_full_degree p g i m nz clean P irr irr.natDegree_pos z n (series ▸ mem)
    exact result.1.trans Hcap
  have fn : f ≠ 0 := by intro h; have := bound 3 (h ▸ Ideal.zero_mem _); omega
  obtain ⟨r,ord⟩ := finite_local_coefficient_order fn
  have rn := bound r ord.1
  have last := point_series_order_coefficient c F' i m r ord
  have hit := coefficient_projected_point p pos M' F' D E 0 i m r front last
  rw [unit,div_one,back,mul_zero,sub_zero,div_one] at hit
  have low := section_bddBelow_of_total D E 0 A' next
  have lower := csInf_le low (show (r:ℝ) ∈ faceOrdinates R A' from hit)
  rw [beta'] at lower
  have eq : r=2 := le_antisymm rn (by exact_mod_cast lower)
  exact ⟨m,eq ▸ last,back⟩

end Resolution.ArtinSchreier
