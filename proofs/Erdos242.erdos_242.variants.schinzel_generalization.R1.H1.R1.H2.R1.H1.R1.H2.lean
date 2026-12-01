import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1_H1_R1

private theorem from_product {n x y z : Nat} (hn : 0<n) (hx : 0<x) (hxy : x<y)
    (hyz : y<z) (h : 5*x*y*z=n*(x*y+x*z+y*z)) : ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧
      (5 : Rat) / n = 1 / (x : Rat) + 1 / (y : Rat) + 1 / (z : Rat) := by
  refine ⟨x,y,z,hx,hxy,hyz,?_⟩
  have inv (j : Nat) (hj : 0<j) (r : Rat) : r/(j : Rat)*j=r :=
    Rat.div_mul_cancel (a := r) (Rat.ne_of_gt (Rat.natCast_pos.mpr hj))
  have N := inv n hn 5
  have X := inv x hx 1
  have Y := inv y (by omega) 1
  have Z := inv z (by omega) 1
  have H := congrArg (fun t : Nat => (t : Rat)) h
  simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at H
  grind

/-- In both classes use 3n and 3t, with t the first integer above n/14. -/
private theorem sibling {n : Nat} (h : n%420=181 ∨ n%420=361) : ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧
      (5 : Rat) / n = 1 / (x : Rat) + 1 / (y : Rat) + 1 / (z : Rat) := by
  let t := n/14+1
  have hn : 0<n := by omega
  have hp : 3<t := by dsimp [t]; omega
  have lt : 3*t<3*n := by dsimp [t]; omega
  rcases h with h | h
  · have eq : n+1=14*t := by dsimp [t]; omega
    apply from_product (x := 3*t) (y := 3*n) (z := 3*n*t) hn (by omega) lt
    · simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1<t by omega)
        (show 0<3*n by omega)
    · grind
  · have eq : n+3=14*t := by dsimp [t]; omega
    apply from_product (x := 3*t) (y := 3*n) (z := n*t) hn (by omega) lt
    · simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hp hn
    · grind

theorem OMA.solution : OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1_H1_R1.H2 := by
  apply Filter.Eventually.of_forall
  intro n _ h _
  exact sibling h
