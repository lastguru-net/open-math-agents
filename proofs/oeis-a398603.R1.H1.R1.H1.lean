import OMAReductions.R_oeis_a398603_R1_H1_R1

-- Credit: @lastguru-net

/-! The endpoints and differences are the A093365 and A093366 data used by the
reduction. Each array gives a pair of positive square roots at every position,
starting from the endpoint. The identities are checked with exact arithmetic. -/

namespace OMA.P_oeis_a398603_R1_H1_R1_H1

open OMA.S_oeis_a398603

private def Checked (m d : ℕ) (ps : Array (ℕ × ℕ)) : Prop :=
  ∀ i : Fin ps.size, let p := ps[i]
    0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = m - d * i.val

private instance (m d : ℕ) (ps : Array (ℕ × ℕ)) : Decidable (Checked m d ps) := by
  unfold Checked
  infer_instance

private theorem checked_sound {m d : ℕ} {ps : Array (ℕ × ℕ)} (h : Checked m d ps) :
    ∀ i < ps.size, P2 (m - d * i) := by
  intro i hi
  let j : Fin ps.size := ⟨i, hi⟩
  exact ⟨ps[j].1, ps[j].2, h j⟩

private def pairs13 : Array (ℕ × ℕ) := #[
  (4, 47), (5, 46), (11, 44), (23, 38), (17, 40), (19, 38),
  (11, 40), (26, 31), (23, 32), (5, 38), (4, 37), (25, 26),
  (16, 31)]

set_option maxHeartbeats 0 in
private theorem checked13 : Checked 2225 84 pairs13 := by decide +kernel

private def pairs14 : Array (ℕ × ℕ) := #[
  (10, 47), (4, 47), (5, 46), (11, 44), (23, 38), (17, 40),
  (19, 38), (11, 40), (26, 31), (23, 32), (5, 38), (4, 37),
  (25, 26), (16, 31)]

set_option maxHeartbeats 0 in
private theorem checked14 : Checked 2309 84 pairs14 := by decide +kernel

private def pairs15 : Array (ℕ × ℕ) := #[
  (32, 37), (10, 47), (4, 47), (5, 46), (11, 44), (23, 38),
  (17, 40), (19, 38), (11, 40), (26, 31), (23, 32), (5, 38),
  (4, 37), (25, 26), (16, 31)]

set_option maxHeartbeats 0 in
private theorem checked15 : Checked 2393 84 pairs15 := by decide +kernel

private def pairs16 : Array (ℕ × ℕ) := #[
  (19, 46), (32, 37), (10, 47), (4, 47), (5, 46), (11, 44),
  (23, 38), (17, 40), (19, 38), (11, 40), (26, 31), (23, 32),
  (5, 38), (4, 37), (25, 26), (16, 31)]

set_option maxHeartbeats 0 in
private theorem checked16 : Checked 2477 84 pairs16 := by decide +kernel

private def pairs17 : Array (ℕ × ℕ) := #[
  (25, 44), (19, 46), (32, 37), (10, 47), (4, 47), (5, 46),
  (11, 44), (23, 38), (17, 40), (19, 38), (11, 40), (26, 31),
  (23, 32), (5, 38), (4, 37), (25, 26), (16, 31)]

set_option maxHeartbeats 0 in
private theorem checked17 : Checked 2561 84 pairs17 := by decide +kernel

private def pairs18 : Array (ℕ × ℕ) := #[
  (23, 46), (25, 44), (19, 46), (32, 37), (10, 47), (4, 47),
  (5, 46), (11, 44), (23, 38), (17, 40), (19, 38), (11, 40),
  (26, 31), (23, 32), (5, 38), (4, 37), (25, 26), (16, 31)]

set_option maxHeartbeats 0 in
private theorem checked18 : Checked 2645 84 pairs18 := by decide +kernel

private def pairs19 : Array (ℕ × ℕ) := #[
  (5, 52), (23, 46), (25, 44), (19, 46), (32, 37), (10, 47),
  (4, 47), (5, 46), (11, 44), (23, 38), (17, 40), (19, 38),
  (11, 40), (26, 31), (23, 32), (5, 38), (4, 37), (25, 26),
  (16, 31)]

set_option maxHeartbeats 0 in
private theorem checked19 : Checked 2729 84 pairs19 := by decide +kernel

private def pairs20 : Array (ℕ × ℕ) := #[
  (2, 53), (5, 52), (23, 46), (25, 44), (19, 46), (32, 37),
  (10, 47), (4, 47), (5, 46), (11, 44), (23, 38), (17, 40),
  (19, 38), (11, 40), (26, 31), (23, 32), (5, 38), (4, 37),
  (25, 26), (16, 31)]

set_option maxHeartbeats 0 in
private theorem checked20 : Checked 2813 84 pairs20 := by decide +kernel

private def pairs21 : Array (ℕ × ℕ) := #[
  (31, 44), (2, 53), (5, 52), (23, 46), (25, 44), (19, 46),
  (32, 37), (10, 47), (4, 47), (5, 46), (11, 44), (23, 38),
  (17, 40), (19, 38), (11, 40), (26, 31), (23, 32), (5, 38),
  (4, 37), (25, 26), (16, 31)]

set_option maxHeartbeats 0 in
private theorem checked21 : Checked 2897 84 pairs21 := by decide +kernel

private def pairs22 : Array (ℕ × ℕ) := #[
  (148, 223), (94, 245), (133, 220), (154, 199), (104, 223), (157, 182),
  (155, 176), (50, 223), (76, 209), (74, 203), (52, 203), (71, 190),
  (55, 188), (109, 154), (8, 181), (98, 143), (41, 160), (22, 155),
  (91, 116), (14, 137), (8, 127), (14, 115)]

set_option maxHeartbeats 0 in
private theorem checked22 : Checked 71633 2772 pairs22 := by decide +kernel

private def pairs23 : Array (ℕ × ℕ) := #[
  (59, 690), (52, 675), (126, 649), (33, 644), (38, 627), (235, 564),
  (63, 590), (84, 569), (107, 546), (312, 437), (105, 506), (28, 495),
  (291, 374), (51, 448), (63, 422), (40, 399), (110, 357), (224, 261),
  (18, 311), (63, 268), (150, 179), (117, 140), (74, 81)]

set_option maxHeartbeats 0 in
private theorem checked23 : Checked 479581 21252 pairs23 := by decide +kernel

private def pairs24 : Array (ℕ × ℕ) := #[
  (43, 814), (467, 652), (146, 775), (8, 775), (454, 611), (316, 677),
  (223, 698), (55, 716), (85, 698), (316, 611), (55, 670), (247, 608),
  (190, 611), (355, 512), (401, 454), (76, 583), (187, 538), (85, 544),
  (170, 503), (121, 496), (146, 467), (8, 467), (190, 401), (100, 407)]

set_option maxHeartbeats 0 in
private theorem checked24 : Checked 664445 21252 pairs24 := by decide +kernel

private def pairs25 : Array (ℕ × ℕ) := #[
  (289, 776), (43, 814), (467, 652), (146, 775), (8, 775), (454, 611),
  (316, 677), (223, 698), (55, 716), (85, 698), (316, 611), (55, 670),
  (247, 608), (190, 611), (355, 512), (401, 454), (76, 583), (187, 538),
  (85, 544), (170, 503), (121, 496), (146, 467), (8, 467), (190, 401),
  (100, 407)]

set_option maxHeartbeats 0 in
private theorem checked25 : Checked 685697 21252 pairs25 := by decide +kernel

private def pairs26 : Array (ℕ × ℕ) := #[
  (56, 1067), (140, 1039), (704, 749), (8, 1007), (547, 820), (151, 952),
  (176, 925), (71, 916), (77, 892), (308, 815), (133, 836), (41, 820),
  (539, 584), (28, 767), (188, 715), (217, 676), (280, 619), (199, 616),
  (28, 613), (143, 560), (32, 539), (55, 496), (56, 451), (148, 377),
  (77, 340), (8, 281)]

set_option maxHeartbeats 0 in
private theorem checked26 : Checked 1141625 42504 pairs26 := by decide +kernel

private def pairs27 : Array (ℕ × ℕ) := #[
  (473, 980), (56, 1067), (140, 1039), (704, 749), (8, 1007), (547, 820),
  (151, 952), (176, 925), (71, 916), (77, 892), (308, 815), (133, 836),
  (41, 820), (539, 584), (28, 767), (188, 715), (217, 676), (280, 619),
  (199, 616), (28, 613), (143, 560), (32, 539), (55, 496), (56, 451),
  (148, 377), (77, 340), (8, 281)]

set_option maxHeartbeats 0 in
private theorem checked27 : Checked 1184129 42504 pairs27 := by decide +kernel

private def pairs28 : Array (ℕ × ℕ) := #[
  (738, 1933), (304, 2031), (711, 1910), (349, 1992), (78, 2005), (232, 1977),
  (1086, 1649), (965, 1704), (186, 1933), (1145, 1548), (722, 1767), (531, 1816),
  (619, 1770), (87, 1856), (718, 1695), (272, 1803), (246, 1789), (216, 1775),
  (25, 1770), (925, 1488), (507, 1658), (1044, 1361), (74, 1695), (389, 1632),
  (45, 1658), (668, 1497), (186, 1609), (1011, 1240)]

set_option maxHeartbeats 0 in
private theorem checked28 : Checked 4281133 63756 pairs28 := by decide +kernel

private def pairs29 : Array (ℕ × ℕ) := #[
  (780, 1933), (738, 1933), (304, 2031), (711, 1910), (349, 1992), (78, 2005),
  (232, 1977), (1086, 1649), (965, 1704), (186, 1933), (1145, 1548), (722, 1767),
  (531, 1816), (619, 1770), (87, 1856), (718, 1695), (272, 1803), (246, 1789),
  (216, 1775), (25, 1770), (925, 1488), (507, 1658), (1044, 1361), (74, 1695),
  (389, 1632), (45, 1658), (668, 1497), (186, 1609), (1011, 1240)]

set_option maxHeartbeats 0 in
private theorem checked29 : Checked 4344889 63756 pairs29 := by decide +kernel

private def pairs30 : Array (ℕ × ℕ) := #[
  (106, 2097), (780, 1933), (738, 1933), (304, 2031), (711, 1910), (349, 1992),
  (78, 2005), (232, 1977), (1086, 1649), (965, 1704), (186, 1933), (1145, 1548),
  (722, 1767), (531, 1816), (619, 1770), (87, 1856), (718, 1695), (272, 1803),
  (246, 1789), (216, 1775), (25, 1770), (925, 1488), (507, 1658), (1044, 1361),
  (74, 1695), (389, 1632), (45, 1658), (668, 1497), (186, 1609), (1011, 1240)]

set_option maxHeartbeats 0 in
private theorem checked30 : Checked 4408645 63756 pairs30 := by decide +kernel

private def pairs31 : Array (ℕ × ℕ) := #[
  (1860, 4681), (3444, 3569), (2448, 4223), (2305, 4212), (112, 4719), (2304, 4025),
  (2169, 4004), (33, 4468), (335, 4368), (496, 4263), (364, 4185), (1001, 3984),
  (2532, 3113), (2760, 2777), (852, 3719), (1545, 3376), (1876, 3081), (1127, 3312),
  (1945, 2772), (924, 3137), (1080, 2959), (71, 3024), (1913, 2172), (1640, 2217),
  (649, 2532), (985, 2256), (831, 2144), (233, 2112), (945, 1688), (264, 1703),
  (100, 1479)]

set_option maxHeartbeats 0 in
private theorem checked31 : Checked 25371361 772464 pairs31 := by decide +kernel

private def pairs32 : Array (ℕ × ℕ) := #[
  (516, 5087), (1860, 4681), (3444, 3569), (2448, 4223), (2305, 4212), (112, 4719),
  (2304, 4025), (2169, 4004), (33, 4468), (335, 4368), (496, 4263), (364, 4185),
  (1001, 3984), (2532, 3113), (2760, 2777), (852, 3719), (1545, 3376), (1876, 3081),
  (1127, 3312), (1945, 2772), (924, 3137), (1080, 2959), (71, 3024), (1913, 2172),
  (1640, 2217), (649, 2532), (985, 2256), (831, 2144), (233, 2112), (945, 1688),
  (264, 1703), (100, 1479)]

set_option maxHeartbeats 0 in
private theorem checked32 : Checked 26143825 772464 pairs32 := by decide +kernel

private def pairs33 : Array (ℕ × ℕ) := #[
  (1692, 5521), (1087, 5598), (2595, 4996), (1395, 5378), (156, 5479), (1198, 5271),
  (77, 5328), (2059, 4830), (343, 5160), (1274, 4929), (2091, 4552), (1027, 4818),
  (2345, 4236), (758, 4695), (604, 4629), (581, 4542), (7, 4488), (2015, 3906),
  (923, 4200), (691, 4146), (84, 4103), (23, 4002), (2576, 2925), (2485, 2862),
  (1076, 3519), (1233, 3346), (1252, 3213), (1750, 2829), (1353, 2900), (946, 2919),
  (131, 2928), (362, 2763), (1041, 2420)]

set_option maxHeartbeats 0 in
private theorem checked33 : Checked 33344305 825132 pairs33 := by decide +kernel

private def pairs34 : Array (ℕ × ℕ) := #[
  (16383, 24172), (522, 28981), (10419, 26816), (183, 28550), (6969, 27460), (5517, 27562),
  (2019, 27812), (774, 27649), (185, 27432), (12645, 24086), (3907, 26688), (9607, 24954),
  (9201, 24856), (12678, 23005), (8716, 24525), (11423, 23118), (1380, 25505), (12261, 22126),
  (6320, 24237), (15625, 19254), (8807, 22908), (1546, 24237), (2691, 23876), (6070, 22977),
  (9799, 21360), (3258, 23003), (3604, 22677), (3126, 22471), (2295, 22292), (4365, 21694),
  (4988, 21267), (6318, 20609), (3756, 20929), (843, 20950)]

set_option maxHeartbeats 0 in
private theorem checked34 : Checked 852688273 12517428 pairs34 := by decide +kernel

private def pairs35 : Array (ℕ × ℕ) := #[
  (16621, 29360), (2368, 33281), (9923, 31460), (14872, 29017), (8564, 31061), (10231, 30140),
  (2816, 31307), (6793, 30280), (15053, 26672), (17204, 24839), (2084, 29725), (935, 29360),
  (17020, 23413), (4972, 28073), (6451, 27316), (5924, 26975), (6317, 26416), (14017, 22720),
  (5668, 25603), (1991, 25664), (11261, 22600), (1361, 24712), (10180, 21997), (5143, 23152),
  (2419, 23056), (1279, 22600), (4037, 21704), (13648, 16615), (1867, 20828), (8041, 18644),
  (2860, 19469), (88, 19031), (8440, 16307), (368, 17663), (7024, 15419)]

set_option maxHeartbeats 0 in
private theorem checked35 : Checked 1138267241 25034856 pairs35 := by decide +kernel

private def pairs36 : Array (ℕ × ℕ) := #[
  (26885, 48818), (448, 55501), (3031, 55190), (19009, 51656), (38147, 39358), (37648, 39515),
  (2159, 54302), (8396, 53455), (21746, 49291), (22627, 48632), (25322, 47015), (17812, 50089),
  (7315, 52414), (24244, 46771), (7087, 51958), (9980, 51233), (6821, 51502), (15124, 49445),
  (15566, 49049), (2023, 51172), (10, 50963), (8960, 49915), (8390, 49759), (18631, 46624),
  (19093, 46162), (800, 49693), (5863, 49094), (12215, 47644), (14179, 46826), (5717, 48328),
  (3185, 48298), (3713, 47996), (20779, 43130), (13744, 45581), (30217, 36442), (29972, 36295)]

set_option maxHeartbeats 0 in
private theorem checked36 : Checked 3106000349 25438644 pairs36 := by decide +kernel

private def pairs37 : Array (ℕ × ℕ) := #[
  (7807, 55412), (26885, 48818), (448, 55501), (3031, 55190), (19009, 51656), (38147, 39358),
  (37648, 39515), (2159, 54302), (8396, 53455), (21746, 49291), (22627, 48632), (25322, 47015),
  (17812, 50089), (7315, 52414), (24244, 46771), (7087, 51958), (9980, 51233), (6821, 51502),
  (15124, 49445), (15566, 49049), (2023, 51172), (10, 50963), (8960, 49915), (8390, 49759),
  (18631, 46624), (19093, 46162), (800, 49693), (5863, 49094), (12215, 47644), (14179, 46826),
  (5717, 48328), (3185, 48298), (3713, 47996), (20779, 43130), (13744, 45581), (30217, 36442),
  (29972, 36295)]

set_option maxHeartbeats 0 in
private theorem checked37 : Checked 3131438993 25438644 pairs37 := by decide +kernel

end OMA.P_oeis_a398603_R1_H1_R1_H1

open OMA.P_oeis_a398603_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a398603_R1_H1_R1.H1 := by
  intro n hn hN
  interval_cases n
  · exact ⟨2225, 84, rfl, rfl, by decide, by decide, checked_sound checked13⟩
  · exact ⟨2309, 84, rfl, rfl, by decide, by decide, checked_sound checked14⟩
  · exact ⟨2393, 84, rfl, rfl, by decide, by decide, checked_sound checked15⟩
  · exact ⟨2477, 84, rfl, rfl, by decide, by decide, checked_sound checked16⟩
  · exact ⟨2561, 84, rfl, rfl, by decide, by decide, checked_sound checked17⟩
  · exact ⟨2645, 84, rfl, rfl, by decide, by decide, checked_sound checked18⟩
  · exact ⟨2729, 84, rfl, rfl, by decide, by decide, checked_sound checked19⟩
  · exact ⟨2813, 84, rfl, rfl, by decide, by decide, checked_sound checked20⟩
  · exact ⟨2897, 84, rfl, rfl, by decide, by decide, checked_sound checked21⟩
  · exact ⟨71633, 2772, rfl, rfl, by decide, by decide, checked_sound checked22⟩
  · exact ⟨479581, 21252, rfl, rfl, by decide, by decide, checked_sound checked23⟩
  · exact ⟨664445, 21252, rfl, rfl, by decide, by decide, checked_sound checked24⟩
  · exact ⟨685697, 21252, rfl, rfl, by decide, by decide, checked_sound checked25⟩
  · exact ⟨1141625, 42504, rfl, rfl, by decide, by decide, checked_sound checked26⟩
  · exact ⟨1184129, 42504, rfl, rfl, by decide, by decide, checked_sound checked27⟩
  · exact ⟨4281133, 63756, rfl, rfl, by decide, by decide, checked_sound checked28⟩
  · exact ⟨4344889, 63756, rfl, rfl, by decide, by decide, checked_sound checked29⟩
  · exact ⟨4408645, 63756, rfl, rfl, by decide, by decide, checked_sound checked30⟩
  · exact ⟨25371361, 772464, rfl, rfl, by decide, by decide, checked_sound checked31⟩
  · exact ⟨26143825, 772464, rfl, rfl, by decide, by decide, checked_sound checked32⟩
  · exact ⟨33344305, 825132, rfl, rfl, by decide, by decide, checked_sound checked33⟩
  · exact ⟨852688273, 12517428, rfl, rfl, by decide, by decide, checked_sound checked34⟩
  · exact ⟨1138267241, 25034856, rfl, rfl, by decide, by decide, checked_sound checked35⟩
  · exact ⟨3106000349, 25438644, rfl, rfl, by decide, by decide, checked_sound checked36⟩
  · exact ⟨3131438993, 25438644, rfl, rfl, by decide, by decide, checked_sound checked37⟩
