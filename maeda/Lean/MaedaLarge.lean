import Std
/-! The recorded factor-degree types are inputs. This file verifies their
combinatorial certificate, not the modular matrices or Jordan's theorem. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

namespace MaedaLarge

def sums : List Nat → Nat
  | [] => 1
  | m :: ms =>
      let b := sums ms
      b ||| (b <<< m)

def common (d : Nat) (ls : List (List Nat)) : Nat :=
  ls.foldl (fun b cs => b &&& sums cs) ((1 <<< (d + 1)) - 1)

def smallPrime (n : Nat) : Bool :=
  2 ≤ n && n < 170 * 170 && (List.range (170)).all (fun a => a < 2 || n == a || n % a != 0)

def blockOK (d b : Nat) (ds : List Nat) : Bool :=
  ds.all (fun a => (List.range (d/b+1)).any (fun t => t > 0 && a%t == 0 && a/t ≤ b))

def classify (d : Nat) (rows : List (Nat × List Nat)) : Bool :=
  rows.all (fun (p, ds) => smallPrime p && ds.sum == d && ds.all (fun x => x > 0)) &&
  common d (rows.map Prod.snd) == (1 ||| (1 <<< d)) &&
  d < 35 * 35 &&
  (List.range 35).all (fun b => b ≤ 1 || d%b != 0 ||
    (rows.any (fun (_,ds) => !(blockOK d b ds)) &&
     rows.any (fun (_,ds) => !(blockOK d (d/b) ds)))) &&
  rows.any (fun (_, ds) => ds.any (fun x => x+3 ≤ d && smallPrime x &&
    (ds.filter (fun y => y%x == 0)).length == 1)) &&
  rows.any (fun (_, ds) => (d-ds.length)%2 == 1)

theorem k14002 : classify 1166 [(26003, [1, 1, 2, 5, 51, 281, 825]), (26017, [4, 4, 10, 62, 1086]), (26029, [1, 45, 77, 166, 274, 603])] = true := by
  decide +kernel

#print axioms k14002
theorem k14004 : classify 1167 [(26017, [1, 2, 7, 45, 81, 112, 124, 338, 457]), (26021, [1, 2, 4, 5, 6, 436, 713]), (26141, [4, 14, 15, 16, 30, 276, 368, 444])] = true := by
  decide +kernel

#print axioms k14004
theorem k14006 : classify 1166 [(26017, [3, 79, 517, 567]), (26041, [1, 41, 155, 228, 741])] = true := by
  decide +kernel

#print axioms k14006
theorem k14008 : classify 1167 [(26003, [2, 4, 4, 6, 1151]), (26029, [1, 2, 3, 7, 26, 32, 62, 127, 162, 190, 242, 313]), (26083, [1, 225, 304, 315, 322])] = true := by
  decide +kernel

#print axioms k14008
theorem k14010 : classify 1167 [(26003, [6, 9, 14, 47, 152, 161, 282, 496]), (26017, [24, 40, 40, 109, 368, 586]), (26021, [1, 6, 7, 169, 407, 577])] = true := by
  decide +kernel

#print axioms k14010
theorem k14012 : classify 1167 [(26003, [1, 32, 47, 502, 585]), (26017, [2, 5, 8, 183, 270, 277, 422]), (26041, [1, 26, 92, 208, 377, 463])] = true := by
  decide +kernel

#print axioms k14012
theorem k14014 : classify 1167 [(26003, [14, 36, 122, 216, 779]), (26017, [2, 2, 6, 30, 62, 154, 185, 245, 481]), (26083, [4, 6, 17, 21, 50, 224, 299, 546])] = true := by
  decide +kernel

#print axioms k14014
theorem k14016 : classify 1168 [(26017, [3, 5, 13, 14, 25, 73, 108, 149, 778]), (26021, [1, 3, 3, 4, 15, 28, 99, 290, 344, 381]), (26029, [3, 6, 8, 10, 28, 104, 380, 629]), (26041, [2, 2, 3, 3, 6, 8, 15, 28, 38, 213, 216, 634]), (26107, [17, 70, 74, 80, 94, 184, 235, 414])] = true := by
  decide +kernel

#print axioms k14016
theorem k14018 : classify 1167 [(26003, [1, 1, 1, 3, 36, 226, 899]), (26017, [4, 4, 363, 796]), (26021, [3, 6, 9, 13, 16, 48, 203, 280, 589])] = true := by
  decide +kernel

#print axioms k14018
theorem k14020 : classify 1168 [(26003, [7, 8, 16, 40, 178, 452, 467]), (26017, [1, 2, 126, 180, 859])] = true := by
  decide +kernel

#print axioms k14020
theorem k14022 : classify 1168 [(26003, [2, 3, 3, 4, 104, 223, 829]), (26021, [1, 152, 1015])] = true := by
  decide +kernel

#print axioms k14022
theorem k14024 : classify 1168 [(26003, [1, 18, 22, 22, 64, 262, 779]), (26017, [3, 9, 31, 46, 170, 401, 508]), (26029, [1, 1, 8, 61, 148, 949])] = true := by
  decide +kernel

#print axioms k14024
theorem k14026 : classify 1168 [(26003, [1, 3, 6, 21, 35, 35, 42, 152, 408, 465]), (26017, [1, 2, 5, 5, 258, 897]), (26021, [2, 2, 5, 7, 48, 49, 56, 84, 135, 780]), (26029, [1, 1, 4, 10, 18, 27, 71, 88, 188, 233, 527]), (26041, [1, 1, 2, 2, 2, 3, 5, 7, 25, 72, 72, 976])] = true := by
  decide +kernel

#print axioms k14026
theorem k14028 : classify 1169 [(26003, [1, 1, 1, 2, 11, 107, 238, 808]), (26017, [1, 59, 97, 199, 813]), (26107, [2, 2, 3, 15, 63, 70, 1014])] = true := by
  decide +kernel

#print axioms k14028
theorem k14030 : classify 1168 [(26003, [2, 3, 6, 6, 19, 21, 56, 58, 77, 143, 208, 569]), (26017, [1, 1, 2, 6, 7, 9, 56, 1086]), (26021, [1, 1, 2, 8, 50, 64, 135, 147, 306, 454]), (26083, [4, 6, 29, 57, 141, 163, 229, 261, 278]), (26099, [1, 2, 3, 5, 50, 408, 699])] = true := by
  decide +kernel

#print axioms k14030
theorem k14032 : classify 1169 [(26003, [1, 1, 2, 4, 25, 99, 144, 893]), (26017, [10, 20, 22, 52, 345, 720]), (26021, [1, 2, 7, 46, 118, 995])] = true := by
  decide +kernel

#print axioms k14032
theorem k14034 : classify 1169 [(26003, [1, 3, 3, 4, 18, 21, 147, 447, 525]), (26017, [9, 10, 14, 74, 230, 832]), (26041, [1, 3, 12, 13, 17, 25, 47, 133, 336, 582])] = true := by
  decide +kernel

#print axioms k14034
theorem k14036 : classify 1169 [(26017, [1, 1, 2, 3, 16, 28, 29, 1089]), (26021, [2, 3, 5, 64, 327, 768]), (26053, [8, 59, 429, 673])] = true := by
  decide +kernel

#print axioms k14036
theorem k14038 : classify 1169 [(26003, [11, 19, 24, 36, 1079]), (26021, [1, 1, 1, 16, 22, 22, 59, 104, 123, 233, 587]), (26053, [3, 12, 28, 79, 128, 919])] = true := by
  decide +kernel

#print axioms k14038
theorem k14040 : classify 1170 [(26003, [1, 2, 243, 440, 484]), (26017, [1, 10, 29, 32, 186, 304, 608]), (26021, [28, 216, 271, 655])] = true := by
  decide +kernel

#print axioms k14040
theorem k14042 : classify 1169 [(26003, [2, 3, 12, 27, 43, 47, 148, 887]), (26021, [1, 20, 43, 111, 336, 658]), (26029, [3, 3, 7, 11, 12, 1133])] = true := by
  decide +kernel

#print axioms k14042
theorem k14044 : classify 1170 [(26003, [2, 7, 37, 58, 61, 67, 80, 108, 147, 603]), (26041, [15, 19, 1136])] = true := by
  decide +kernel

#print axioms k14044
theorem k14046 : classify 1170 [(26003, [1, 3, 7, 9, 10, 10, 103, 1027]), (26021, [1, 1, 1, 4, 57, 317, 789]), (26029, [3, 6, 113, 177, 871]), (26119, [1, 1, 5, 9, 10, 29, 278, 837])] = true := by
  decide +kernel

#print axioms k14046
theorem k14048 : classify 1170 [(26003, [2, 6, 14, 58, 97, 375, 618]), (26029, [1, 2, 3, 3, 4, 18, 102, 1037]), (26099, [4, 11, 108, 147, 272, 285, 343])] = true := by
  decide +kernel

#print axioms k14048
theorem k14050 : classify 1170 [(26003, [7, 9, 17, 21, 23, 39, 40, 69, 86, 859]), (26017, [3, 4, 6, 75, 346, 736]), (26021, [1, 3, 7, 22, 102, 290, 745]), (26029, [4, 11, 36, 95, 162, 862])] = true := by
  decide +kernel

#print axioms k14050

theorem small_prime_product :
    let ps : List Nat := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163]
    ps.Nodup ∧ ps.all smallPrime = true ∧
      ps.all (fun p => 7 ≤ p && (p+1)*(p+1) ≤ 2*14000-8) = true ∧
      3*10^60 < 2*(ps.foldl (· * ·) 1) := by
  decide +kernel

#print axioms small_prime_product

end MaedaLarge
