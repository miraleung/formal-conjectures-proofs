/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module
public import Erdos1062.Ws43.Erdos1062ClosureChunk
import Erdos1062.Ws43.Erdos1062ClosureG0_c0
import Erdos1062.Ws43.Erdos1062ClosureG0_c1
import Erdos1062.Ws43.Erdos1062ClosureG0_c2
import Erdos1062.Ws43.Erdos1062ClosureG0_c3
import Erdos1062.Ws43.Erdos1062ClosureG0_c4
import Erdos1062.Ws43.Erdos1062ClosureG0_c5
import Erdos1062.Ws43.Erdos1062ClosureG0_c6
import Erdos1062.Ws43.Erdos1062ClosureG0_c7
import Erdos1062.Ws43.Erdos1062ClosureG0_c8
import Erdos1062.Ws43.Erdos1062ClosureG1_c0
import Erdos1062.Ws43.Erdos1062ClosureG1_c1
import Erdos1062.Ws43.Erdos1062ClosureG1_c2
import Erdos1062.Ws43.Erdos1062ClosureG1_c3
import Erdos1062.Ws43.Erdos1062ClosureG1_c4
import Erdos1062.Ws43.Erdos1062ClosureG1_c5
import Erdos1062.Ws43.Erdos1062ClosureG1_c6
import Erdos1062.Ws43.Erdos1062ClosureG2_c0
import Erdos1062.Ws43.Erdos1062ClosureG2_c1
import Erdos1062.Ws43.Erdos1062ClosureG2_c2
import Erdos1062.Ws43.Erdos1062ClosureG2_c3
import Erdos1062.Ws43.Erdos1062ClosureG2_c4
import Erdos1062.Ws43.Erdos1062ClosureG2_c5
import Erdos1062.Ws43.Erdos1062ClosureG2_c6
import Erdos1062.Ws43.Erdos1062ClosureG3_c0
import Erdos1062.Ws43.Erdos1062ClosureG3_c1
import Erdos1062.Ws43.Erdos1062ClosureG3_c2
import Erdos1062.Ws43.Erdos1062ClosureG4_c0
import Erdos1062.Ws43.Erdos1062ClosureG4_c1
import Erdos1062.Ws43.Erdos1062ClosureG4_c2
import Erdos1062.Ws43.Erdos1062ClosureG4_c3
import Erdos1062.Ws43.Erdos1062ClosureG4_c4
import Erdos1062.Ws43.Erdos1062ClosureG4_c5
import Erdos1062.Ws43.Erdos1062ClosureG4_c6
import Erdos1062.Ws43.Erdos1062ClosureG5_c0
import Erdos1062.Ws43.Erdos1062ClosureG5_c1
import Erdos1062.Ws43.Erdos1062ClosureG5_c2
import Erdos1062.Ws43.Erdos1062ClosureG6_c0
import Erdos1062.Ws43.Erdos1062ClosureG6_c1
import Erdos1062.Ws43.Erdos1062ClosureG6_c2
import Erdos1062.Ws43.Erdos1062ClosureG6_c3
import Erdos1062.Ws43.Erdos1062ClosureG6_c4
import Erdos1062.Ws43.Erdos1062ClosureG6_c5
import Erdos1062.Ws43.Erdos1062ClosureG6_c6
import Erdos1062.Ws43.Erdos1062ClosureG7_c0
import Erdos1062.Ws43.Erdos1062ClosureG7_c1
import Erdos1062.Ws43.Erdos1062ClosureG7_c2
import Erdos1062.Ws43.Erdos1062ClosureG8_c0
import Erdos1062.Ws43.Erdos1062ClosureG8_c1
import Erdos1062.Ws43.Erdos1062ClosureG8_c2
import Erdos1062.Ws43.Erdos1062ClosureG8_c3
import Erdos1062.Ws43.Erdos1062ClosureG8_c4
import Erdos1062.Ws43.Erdos1062ClosureG9_c0
import Erdos1062.Ws43.Erdos1062ClosureG9_c1
import Erdos1062.Ws43.Erdos1062ClosureG9_c2
import Erdos1062.Ws43.Erdos1062ClosureG10_c0
import Erdos1062.Ws43.Erdos1062ClosureG10_c1
import Erdos1062.Ws43.Erdos1062ClosureG10_c2
import Erdos1062.Ws43.Erdos1062ClosureG10_c3
import Erdos1062.Ws43.Erdos1062ClosureG11_c0
import Erdos1062.Ws43.Erdos1062ClosureG11_c1
import Erdos1062.Ws43.Erdos1062ClosureG11_c2
import Erdos1062.Ws43.Erdos1062ClosureG11_c3
import Erdos1062.Ws43.Erdos1062ClosureG12_c0
import Erdos1062.Ws43.Erdos1062ClosureG12_c1
import Erdos1062.Ws43.Erdos1062ClosureG13_c0
import Erdos1062.Ws43.Erdos1062ClosureG13_c1
import Erdos1062.Ws43.Erdos1062ClosureG13_c2
import Erdos1062.Ws43.Erdos1062ClosureG13_c3
import Erdos1062.Ws43.Erdos1062ClosureG14_c0
import Erdos1062.Ws43.Erdos1062ClosureG14_c1
import Erdos1062.Ws43.Erdos1062ClosureG14_c2
import Erdos1062.Ws43.Erdos1062ClosureG14_c3
import Erdos1062.Ws43.Erdos1062ClosureG15_c0
import Erdos1062.Ws43.Erdos1062ClosureG15_c1
import Erdos1062.Ws43.Erdos1062ClosureG16_c0
import Erdos1062.Ws43.Erdos1062ClosureG16_c1
import Erdos1062.Ws43.Erdos1062ClosureG16_c2
import Erdos1062.Ws43.Erdos1062ClosureG17_c0
import Erdos1062.Ws43.Erdos1062ClosureG17_c1
import Erdos1062.Ws43.Erdos1062ClosureG17_c2
import Erdos1062.Ws43.Erdos1062ClosureG18_c0
import Erdos1062.Ws43.Erdos1062ClosureG18_c1
import Erdos1062.Ws43.Erdos1062ClosureG19_c0
import Erdos1062.Ws43.Erdos1062ClosureG19_c1
import Erdos1062.Ws43.Erdos1062ClosureG20_c0
import Erdos1062.Ws43.Erdos1062ClosureG20_c1
import Erdos1062.Ws43.Erdos1062ClosureG21_c0
import Erdos1062.Ws43.Erdos1062ClosureG21_c1
import Erdos1062.Ws43.Erdos1062ClosureG22_c0
import Erdos1062.Ws43.Erdos1062ClosureG22_c1
import Erdos1062.Ws43.Erdos1062ClosureG23_c0
import Erdos1062.Ws43.Erdos1062ClosureG23_c1
import Erdos1062.Ws43.Erdos1062ClosureG24_c0
import Erdos1062.Ws43.Erdos1062ClosureG24_c1
import Erdos1062.Ws43.Erdos1062ClosureG25_c0
import Erdos1062.Ws43.Erdos1062ClosureG25_c1
import Erdos1062.Ws43.Erdos1062ClosureG26_c0
import Erdos1062.Ws43.Erdos1062ClosureG26_c1
import Erdos1062.Ws43.Erdos1062ClosureG27_c0
import Erdos1062.Ws43.Erdos1062ClosureG27_c1
import Erdos1062.Ws43.Erdos1062ClosureG28_c0
import Erdos1062.Ws43.Erdos1062ClosureG28_c1
import Erdos1062.Ws43.Erdos1062ClosureG29_c0
import Erdos1062.Ws43.Erdos1062ClosureG29_c1
import Erdos1062.Ws43.Erdos1062ClosureG30_c0
import Erdos1062.Ws43.Erdos1062ClosureG30_c1
import Erdos1062.Ws43.Erdos1062ClosureG31_c0
import Erdos1062.Ws43.Erdos1062ClosureG31_c1
import Erdos1062.Ws43.Erdos1062ClosureG32_c0
import Erdos1062.Ws43.Erdos1062ClosureG32_c1
import Erdos1062.Ws43.Erdos1062ClosureG33_c0
import Erdos1062.Ws43.Erdos1062ClosureG33_c1
import Erdos1062.Ws43.Erdos1062ClosureG34_c0
import Erdos1062.Ws43.Erdos1062ClosureG34_c1
import Erdos1062.Ws43.Erdos1062ClosureG35_c0
import Erdos1062.Ws43.Erdos1062ClosureG35_c1
import Erdos1062.Ws43.Erdos1062ClosureG35_c2
import Erdos1062.Ws43.Erdos1062ClosureG36_c0
import Erdos1062.Ws43.Erdos1062ClosureG36_c1
import Erdos1062.Ws43.Erdos1062ClosureG37_c0
import Erdos1062.Ws43.Erdos1062ClosureG37_c1
/-!
# Erdős Problem 1062 — Giant Closure Cells Assembly
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

def giantPairs : List (Nat × Nat) := [
  (40, 35), (39, 35), (40, 34), (40, 38), (40, 32), (40, 31), (40, 33), (39, 37),
  (39, 38), (40, 36), (41, 34), (41, 32), (39, 36), (41, 35), (41, 33), (41, 31),
  (47, 33), (47, 32), (40, 30), (45, 33), (45, 32), (45, 35), (45, 34), (42, 32),
  (42, 35), (42, 34), (42, 33), (44, 32), (44, 35), (44, 34), (43, 35), (43, 34),
  (44, 33), (43, 33), (43, 32), (40, 37), (41, 30), (41, 36)
]

private def giantSpecs_0 : List ChunkSpec := [
  (0, 3, 1252, giantData_0_0_s0, giantMyE_0_0_s0, giantNextE_0_0_s0),
  (3, 3, 1228, giantData_0_0_s1, giantMyE_0_0_s1, giantNextE_0_0_s1),
  (6, 1, 1210, giantData_0_0_s2, giantMyE_0_0_s2, giantNextE_0_0_s2),
  (7, 3, 1222, giantData_0_0_s3, giantMyE_0_0_s3, giantNextE_0_0_s3),
  (10, 1, 1210, giantData_0_0_s4, giantMyE_0_0_s4, giantNextE_0_0_s4),
  (11, 3, 1222, giantData_0_0_s5, giantMyE_0_0_s5, giantNextE_0_0_s5),
  (14, 1, 1206, giantData_0_0_s6, giantMyE_0_0_s6, giantNextE_0_0_s6),
  (15, 3, 1190, giantData_0_0_s7, giantMyE_0_0_s7, giantNextE_0_0_s7),
  (18, 1, 1480, giantData_0_0_s8, giantMyE_0_0_s8, giantNextE_0_0_s8),
  (19, 1, 2394, giantData_0_1_s0, giantMyE_0_1_s0, giantNextE_0_1_s0),
  (20, 3, 1494, giantData_0_1_s1, giantMyE_0_1_s1, giantNextE_0_1_s1),
  (23, 1, 2394, giantData_0_1_s2, giantMyE_0_1_s2, giantNextE_0_1_s2),
  (24, 3, 1494, giantData_0_1_s3, giantMyE_0_1_s3, giantNextE_0_1_s3),
  (27, 1, 2394, giantData_0_1_s4, giantMyE_0_1_s4, giantNextE_0_1_s4),
  (28, 2, 15, giantData_0_1_s5, giantMyE_0_1_s5, giantNextE_0_1_s5),
  (30, 1, 1478, giantData_0_2_s0, giantMyE_0_2_s0, giantNextE_0_2_s0),
  (31, 1, 2392, giantData_0_2_s1, giantMyE_0_2_s1, giantNextE_0_2_s1),
  (32, 2, 43, giantData_0_2_s2, giantMyE_0_2_s2, giantNextE_0_2_s2),
  (34, 1, 4626, giantData_0_2_s3, giantMyE_0_2_s3, giantNextE_0_2_s3),
  (35, 1, 6844, giantData_0_3_s0, giantMyE_0_3_s0, giantNextE_0_3_s0),
  (36, 2, 43, giantData_0_3_s1, giantMyE_0_3_s1, giantNextE_0_3_s1),
  (38, 1, 4626, giantData_0_4_s0, giantMyE_0_4_s0, giantNextE_0_4_s0),
  (39, 1, 6844, giantData_0_4_s1, giantMyE_0_4_s1, giantNextE_0_4_s1),
  (40, 1, 22, giantData_0_4_s2, giantMyE_0_4_s2, giantNextE_0_4_s2),
  (41, 1, 22, giantData_0_5_s0, giantMyE_0_5_s0, giantNextE_0_5_s0),
  (42, 1, 4626, giantData_0_5_s1, giantMyE_0_5_s1, giantNextE_0_5_s1),
  (43, 1, 6844, giantData_0_5_s2, giantMyE_0_5_s2, giantNextE_0_5_s2),
  (44, 2, 43, giantData_0_6_s0, giantMyE_0_6_s0, giantNextE_0_6_s0),
  (46, 1, 4618, giantData_0_6_s1, giantMyE_0_6_s1, giantNextE_0_6_s1),
  (47, 1, 6836, giantData_0_6_s2, giantMyE_0_6_s2, giantNextE_0_6_s2),
  (48, 3, 1494, giantData_0_7_s0, giantMyE_0_7_s0, giantNextE_0_7_s0),
  (51, 1, 2394, giantData_0_7_s1, giantMyE_0_7_s1, giantNextE_0_7_s1),
  (52, 3, 1494, giantData_0_7_s2, giantMyE_0_7_s2, giantNextE_0_7_s2),
  (55, 1, 2394, giantData_0_7_s3, giantMyE_0_7_s3, giantNextE_0_7_s3),
  (56, 3, 1494, giantData_0_7_s4, giantMyE_0_7_s4, giantNextE_0_7_s4),
  (59, 1, 2394, giantData_0_8_s0, giantMyE_0_8_s0, giantNextE_0_8_s0),
  (60, 3, 1492, giantData_0_8_s1, giantMyE_0_8_s1, giantNextE_0_8_s1),
  (63, 1, 2392, giantData_0_8_s2, giantMyE_0_8_s2, giantNextE_0_8_s2)
]

private theorem giantLen_0_ok : expandLenOk 40 35 6 64 = true := by
  decide +kernel

private theorem giantCont_0_ok :
    slicesChainOk 0 64 none
      (giantSpecs_0.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_0_ok :
    ∃ ts, checkDfs false (listGetD xBps 40 (0, 1)) (listGetD xBps (40 + 1) (0, 1))
      (listGetD yBps 35 (0, 1)) (listGetD yBps (35 + 1) (0, 1))
      (listGetD xInfos 40 []) (listGetD yInfos 35 []) ts = true := by
  refine exists_checkDfs_of_slices 40 35 6 64 giantSpecs_0
    giantLen_0_ok giantCont_0_ok ?_
  intro sp hsp
  simp only [giantSpecs_0, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_0_0_s0_ok
  · exact giantChunk_0_0_s1_ok
  · exact giantChunk_0_0_s2_ok
  · exact giantChunk_0_0_s3_ok
  · exact giantChunk_0_0_s4_ok
  · exact giantChunk_0_0_s5_ok
  · exact giantChunk_0_0_s6_ok
  · exact giantChunk_0_0_s7_ok
  · exact giantChunk_0_0_s8_ok
  · exact giantChunk_0_1_s0_ok
  · exact giantChunk_0_1_s1_ok
  · exact giantChunk_0_1_s2_ok
  · exact giantChunk_0_1_s3_ok
  · exact giantChunk_0_1_s4_ok
  · exact giantChunk_0_1_s5_ok
  · exact giantChunk_0_2_s0_ok
  · exact giantChunk_0_2_s1_ok
  · exact giantChunk_0_2_s2_ok
  · exact giantChunk_0_2_s3_ok
  · exact giantChunk_0_3_s0_ok
  · exact giantChunk_0_3_s1_ok
  · exact giantChunk_0_4_s0_ok
  · exact giantChunk_0_4_s1_ok
  · exact giantChunk_0_4_s2_ok
  · exact giantChunk_0_5_s0_ok
  · exact giantChunk_0_5_s1_ok
  · exact giantChunk_0_5_s2_ok
  · exact giantChunk_0_6_s0_ok
  · exact giantChunk_0_6_s1_ok
  · exact giantChunk_0_6_s2_ok
  · exact giantChunk_0_7_s0_ok
  · exact giantChunk_0_7_s1_ok
  · exact giantChunk_0_7_s2_ok
  · exact giantChunk_0_7_s3_ok
  · exact giantChunk_0_7_s4_ok
  · exact giantChunk_0_8_s0_ok
  · exact giantChunk_0_8_s1_ok
  · exact giantChunk_0_8_s2_ok

private def giantSpecs_1 : List ChunkSpec := [
  (0, 3, 2127, giantData_1_0_s0, giantMyE_1_0_s0, giantNextE_1_0_s0),
  (3, 2, 2085, giantData_1_0_s1, giantMyE_1_0_s1, giantNextE_1_0_s1),
  (5, 2, 2085, giantData_1_0_s2, giantMyE_1_0_s2, giantNextE_1_0_s2),
  (7, 2, 2056, giantData_1_0_s3, giantMyE_1_0_s3, giantNextE_1_0_s3),
  (9, 1, 2538, giantData_1_0_s4, giantMyE_1_0_s4, giantNextE_1_0_s4),
  (10, 1, 22, giantData_1_0_s5, giantMyE_1_0_s5, giantNextE_1_0_s5),
  (11, 1, 2538, giantData_1_1_s0, giantMyE_1_1_s0, giantNextE_1_1_s0),
  (12, 1, 22, giantData_1_1_s1, giantMyE_1_1_s1, giantNextE_1_1_s1),
  (13, 1, 2538, giantData_1_1_s2, giantMyE_1_1_s2, giantNextE_1_1_s2),
  (14, 1, 22, giantData_1_1_s3, giantMyE_1_1_s3, giantNextE_1_1_s3),
  (15, 1, 2534, giantData_1_1_s4, giantMyE_1_1_s4, giantNextE_1_1_s4),
  (16, 1, 43, giantData_1_1_s5, giantMyE_1_1_s5, giantNextE_1_1_s5),
  (17, 1, 8611, giantData_1_2_s0, giantMyE_1_2_s0, giantNextE_1_2_s0),
  (18, 1, 43, giantData_1_2_s1, giantMyE_1_2_s1, giantNextE_1_2_s1),
  (19, 1, 8611, giantData_1_3_s0, giantMyE_1_3_s0, giantNextE_1_3_s0),
  (20, 1, 43, giantData_1_3_s1, giantMyE_1_3_s1, giantNextE_1_3_s1),
  (21, 1, 8611, giantData_1_4_s0, giantMyE_1_4_s0, giantNextE_1_4_s0),
  (22, 1, 43, giantData_1_4_s1, giantMyE_1_4_s1, giantNextE_1_4_s1),
  (23, 1, 8595, giantData_1_5_s0, giantMyE_1_5_s0, giantNextE_1_5_s0),
  (24, 1, 22, giantData_1_5_s1, giantMyE_1_5_s1, giantNextE_1_5_s1),
  (25, 1, 2538, giantData_1_5_s2, giantMyE_1_5_s2, giantNextE_1_5_s2),
  (26, 1, 22, giantData_1_5_s3, giantMyE_1_5_s3, giantNextE_1_5_s3),
  (27, 1, 2538, giantData_1_6_s0, giantMyE_1_6_s0, giantNextE_1_6_s0),
  (28, 1, 22, giantData_1_6_s1, giantMyE_1_6_s1, giantNextE_1_6_s1),
  (29, 1, 2538, giantData_1_6_s2, giantMyE_1_6_s2, giantNextE_1_6_s2),
  (30, 1, 22, giantData_1_6_s3, giantMyE_1_6_s3, giantNextE_1_6_s3),
  (31, 1, 2534, giantData_1_6_s4, giantMyE_1_6_s4, giantNextE_1_6_s4)
]

private theorem giantLen_1_ok : expandLenOk 39 35 6 32 = true := by
  decide +kernel

private theorem giantCont_1_ok :
    slicesChainOk 0 32 none
      (giantSpecs_1.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_1_ok :
    ∃ ts, checkDfs false (listGetD xBps 39 (0, 1)) (listGetD xBps (39 + 1) (0, 1))
      (listGetD yBps 35 (0, 1)) (listGetD yBps (35 + 1) (0, 1))
      (listGetD xInfos 39 []) (listGetD yInfos 35 []) ts = true := by
  refine exists_checkDfs_of_slices 39 35 6 32 giantSpecs_1
    giantLen_1_ok giantCont_1_ok ?_
  intro sp hsp
  simp only [giantSpecs_1, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_1_0_s0_ok
  · exact giantChunk_1_0_s1_ok
  · exact giantChunk_1_0_s2_ok
  · exact giantChunk_1_0_s3_ok
  · exact giantChunk_1_0_s4_ok
  · exact giantChunk_1_0_s5_ok
  · exact giantChunk_1_1_s0_ok
  · exact giantChunk_1_1_s1_ok
  · exact giantChunk_1_1_s2_ok
  · exact giantChunk_1_1_s3_ok
  · exact giantChunk_1_1_s4_ok
  · exact giantChunk_1_1_s5_ok
  · exact giantChunk_1_2_s0_ok
  · exact giantChunk_1_2_s1_ok
  · exact giantChunk_1_3_s0_ok
  · exact giantChunk_1_3_s1_ok
  · exact giantChunk_1_4_s0_ok
  · exact giantChunk_1_4_s1_ok
  · exact giantChunk_1_5_s0_ok
  · exact giantChunk_1_5_s1_ok
  · exact giantChunk_1_5_s2_ok
  · exact giantChunk_1_5_s3_ok
  · exact giantChunk_1_6_s0_ok
  · exact giantChunk_1_6_s1_ok
  · exact giantChunk_1_6_s2_ok
  · exact giantChunk_1_6_s3_ok
  · exact giantChunk_1_6_s4_ok

private def giantSpecs_2 : List ChunkSpec := [
  (0, 7, 1334, giantData_2_0_s0, giantMyE_2_0_s0, giantNextE_2_0_s0),
  (7, 4, 1263, giantData_2_0_s1, giantMyE_2_0_s1, giantNextE_2_0_s1),
  (11, 4, 1263, giantData_2_0_s2, giantMyE_2_0_s2, giantNextE_2_0_s2),
  (15, 4, 1233, giantData_2_0_s3, giantMyE_2_0_s3, giantNextE_2_0_s3),
  (19, 1, 2400, giantData_2_0_s4, giantMyE_2_0_s4, giantNextE_2_0_s4),
  (20, 3, 40, giantData_2_0_s5, giantMyE_2_0_s5, giantNextE_2_0_s5),
  (23, 1, 2400, giantData_2_0_s6, giantMyE_2_0_s6, giantNextE_2_0_s6),
  (24, 3, 40, giantData_2_0_s7, giantMyE_2_0_s7, giantNextE_2_0_s7),
  (27, 1, 2400, giantData_2_1_s0, giantMyE_2_1_s0, giantNextE_2_1_s0),
  (28, 3, 40, giantData_2_1_s1, giantMyE_2_1_s1, giantNextE_2_1_s1),
  (31, 1, 2398, giantData_2_1_s2, giantMyE_2_1_s2, giantNextE_2_1_s2),
  (32, 3, 66, giantData_2_1_s3, giantMyE_2_1_s3, giantNextE_2_1_s3),
  (35, 1, 6862, giantData_2_2_s0, giantMyE_2_2_s0, giantNextE_2_2_s0),
  (36, 3, 66, giantData_2_2_s1, giantMyE_2_2_s1, giantNextE_2_2_s1),
  (39, 1, 6862, giantData_2_3_s0, giantMyE_2_3_s0, giantNextE_2_3_s0),
  (40, 3, 66, giantData_2_3_s1, giantMyE_2_3_s1, giantNextE_2_3_s1),
  (43, 1, 6862, giantData_2_4_s0, giantMyE_2_4_s0, giantNextE_2_4_s0),
  (44, 3, 66, giantData_2_4_s1, giantMyE_2_4_s1, giantNextE_2_4_s1),
  (47, 1, 6848, giantData_2_5_s0, giantMyE_2_5_s0, giantNextE_2_5_s0),
  (48, 3, 40, giantData_2_5_s1, giantMyE_2_5_s1, giantNextE_2_5_s1),
  (51, 1, 2400, giantData_2_5_s2, giantMyE_2_5_s2, giantNextE_2_5_s2),
  (52, 3, 40, giantData_2_5_s3, giantMyE_2_5_s3, giantNextE_2_5_s3),
  (55, 1, 2400, giantData_2_6_s0, giantMyE_2_6_s0, giantNextE_2_6_s0),
  (56, 3, 40, giantData_2_6_s1, giantMyE_2_6_s1, giantNextE_2_6_s1),
  (59, 1, 2400, giantData_2_6_s2, giantMyE_2_6_s2, giantNextE_2_6_s2),
  (60, 3, 40, giantData_2_6_s3, giantMyE_2_6_s3, giantNextE_2_6_s3),
  (63, 1, 2398, giantData_2_6_s4, giantMyE_2_6_s4, giantNextE_2_6_s4)
]

private theorem giantLen_2_ok : expandLenOk 40 34 6 64 = true := by
  decide +kernel

private theorem giantCont_2_ok :
    slicesChainOk 0 64 none
      (giantSpecs_2.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_2_ok :
    ∃ ts, checkDfs false (listGetD xBps 40 (0, 1)) (listGetD xBps (40 + 1) (0, 1))
      (listGetD yBps 34 (0, 1)) (listGetD yBps (34 + 1) (0, 1))
      (listGetD xInfos 40 []) (listGetD yInfos 34 []) ts = true := by
  refine exists_checkDfs_of_slices 40 34 6 64 giantSpecs_2
    giantLen_2_ok giantCont_2_ok ?_
  intro sp hsp
  simp only [giantSpecs_2, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_2_0_s0_ok
  · exact giantChunk_2_0_s1_ok
  · exact giantChunk_2_0_s2_ok
  · exact giantChunk_2_0_s3_ok
  · exact giantChunk_2_0_s4_ok
  · exact giantChunk_2_0_s5_ok
  · exact giantChunk_2_0_s6_ok
  · exact giantChunk_2_0_s7_ok
  · exact giantChunk_2_1_s0_ok
  · exact giantChunk_2_1_s1_ok
  · exact giantChunk_2_1_s2_ok
  · exact giantChunk_2_1_s3_ok
  · exact giantChunk_2_2_s0_ok
  · exact giantChunk_2_2_s1_ok
  · exact giantChunk_2_3_s0_ok
  · exact giantChunk_2_3_s1_ok
  · exact giantChunk_2_4_s0_ok
  · exact giantChunk_2_4_s1_ok
  · exact giantChunk_2_5_s0_ok
  · exact giantChunk_2_5_s1_ok
  · exact giantChunk_2_5_s2_ok
  · exact giantChunk_2_5_s3_ok
  · exact giantChunk_2_6_s0_ok
  · exact giantChunk_2_6_s1_ok
  · exact giantChunk_2_6_s2_ok
  · exact giantChunk_2_6_s3_ok
  · exact giantChunk_2_6_s4_ok

private def giantSpecs_3 : List ChunkSpec := [
  (0, 3, 2035, giantData_3_0_s0, giantMyE_3_0_s0, giantNextE_3_0_s0),
  (3, 1, 4559, giantData_3_0_s1, giantMyE_3_0_s1, giantNextE_3_0_s1),
  (4, 3, 2035, giantData_3_0_s2, giantMyE_3_0_s2, giantNextE_3_0_s2),
  (7, 1, 3829, giantData_3_1_s0, giantMyE_3_1_s0, giantNextE_3_1_s0),
  (8, 3, 1355, giantData_3_1_s1, giantMyE_3_1_s1, giantNextE_3_1_s1),
  (11, 1, 3299, giantData_3_1_s2, giantMyE_3_1_s2, giantNextE_3_1_s2),
  (12, 3, 1355, giantData_3_1_s3, giantMyE_3_1_s3, giantNextE_3_1_s3),
  (15, 1, 3263, giantData_3_2, giantMyE_3_2, giantNextE_3_2)
]

private theorem giantLen_3_ok : expandLenOk 40 38 6 16 = true := by
  decide +kernel

private theorem giantCont_3_ok :
    slicesChainOk 0 16 none
      (giantSpecs_3.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_3_ok :
    ∃ ts, checkDfs false (listGetD xBps 40 (0, 1)) (listGetD xBps (40 + 1) (0, 1))
      (listGetD yBps 38 (0, 1)) (listGetD yBps (38 + 1) (0, 1))
      (listGetD xInfos 40 []) (listGetD yInfos 38 []) ts = true := by
  refine exists_checkDfs_of_slices 40 38 6 16 giantSpecs_3
    giantLen_3_ok giantCont_3_ok ?_
  intro sp hsp
  simp only [giantSpecs_3, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_3_0_s0_ok
  · exact giantChunk_3_0_s1_ok
  · exact giantChunk_3_0_s2_ok
  · exact giantChunk_3_1_s0_ok
  · exact giantChunk_3_1_s1_ok
  · exact giantChunk_3_1_s2_ok
  · exact giantChunk_3_1_s3_ok
  · exact giantChunk_3_2_ok

private def giantSpecs_4 : List ChunkSpec := [
  (0, 3, 1165, giantData_4_0_s0, giantMyE_4_0_s0, giantNextE_4_0_s0),
  (3, 2, 1159, giantData_4_0_s1, giantMyE_4_0_s1, giantNextE_4_0_s1),
  (5, 2, 1159, giantData_4_0_s2, giantMyE_4_0_s2, giantNextE_4_0_s2),
  (7, 2, 1155, giantData_4_0_s3, giantMyE_4_0_s3, giantNextE_4_0_s3),
  (9, 2, 2389, giantData_4_0_s4, giantMyE_4_0_s4, giantNextE_4_0_s4),
  (11, 2, 2389, giantData_4_0_s5, giantMyE_4_0_s5, giantNextE_4_0_s5),
  (13, 2, 2389, giantData_4_1_s0, giantMyE_4_1_s0, giantNextE_4_1_s0),
  (15, 2, 2387, giantData_4_1_s1, giantMyE_4_1_s1, giantNextE_4_1_s1),
  (17, 2, 6831, giantData_4_2_s0, giantMyE_4_2_s0, giantNextE_4_2_s0),
  (19, 2, 6831, giantData_4_3_s0, giantMyE_4_3_s0, giantNextE_4_3_s0),
  (21, 2, 6831, giantData_4_4_s0, giantMyE_4_4_s0, giantNextE_4_4_s0),
  (23, 2, 6823, giantData_4_5_s0, giantMyE_4_5_s0, giantNextE_4_5_s0),
  (25, 2, 2389, giantData_4_5_s1, giantMyE_4_5_s1, giantNextE_4_5_s1),
  (27, 2, 2389, giantData_4_6_s0, giantMyE_4_6_s0, giantNextE_4_6_s0),
  (29, 2, 2389, giantData_4_6_s1, giantMyE_4_6_s1, giantNextE_4_6_s1),
  (31, 1, 2387, giantData_4_6_s2, giantMyE_4_6_s2, giantNextE_4_6_s2)
]

private theorem giantLen_4_ok : expandLenOk 40 32 6 32 = true := by
  decide +kernel

private theorem giantCont_4_ok :
    slicesChainOk 0 32 none
      (giantSpecs_4.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_4_ok :
    ∃ ts, checkDfs false (listGetD xBps 40 (0, 1)) (listGetD xBps (40 + 1) (0, 1))
      (listGetD yBps 32 (0, 1)) (listGetD yBps (32 + 1) (0, 1))
      (listGetD xInfos 40 []) (listGetD yInfos 32 []) ts = true := by
  refine exists_checkDfs_of_slices 40 32 6 32 giantSpecs_4
    giantLen_4_ok giantCont_4_ok ?_
  intro sp hsp
  simp only [giantSpecs_4, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_4_0_s0_ok
  · exact giantChunk_4_0_s1_ok
  · exact giantChunk_4_0_s2_ok
  · exact giantChunk_4_0_s3_ok
  · exact giantChunk_4_0_s4_ok
  · exact giantChunk_4_0_s5_ok
  · exact giantChunk_4_1_s0_ok
  · exact giantChunk_4_1_s1_ok
  · exact giantChunk_4_2_s0_ok
  · exact giantChunk_4_3_s0_ok
  · exact giantChunk_4_4_s0_ok
  · exact giantChunk_4_5_s0_ok
  · exact giantChunk_4_5_s1_ok
  · exact giantChunk_4_6_s0_ok
  · exact giantChunk_4_6_s1_ok
  · exact giantChunk_4_6_s2_ok

private def giantSpecs_5 : List ChunkSpec := [
  (0, 9, 2037, giantData_5_0_s0, giantMyE_5_0_s0, giantNextE_5_0_s0),
  (9, 4, 1833, giantData_5_0_s1, giantMyE_5_0_s1, giantNextE_5_0_s1),
  (13, 4, 1842, giantData_5_0_s2, giantMyE_5_0_s2, giantNextE_5_0_s2),
  (17, 1, 3820, giantData_5_0_s3, giantMyE_5_0_s3, giantNextE_5_0_s3),
  (18, 1, 12, giantData_5_0_s4, giantMyE_5_0_s4, giantNextE_5_0_s4),
  (19, 1, 3820, giantData_5_1_s0, giantMyE_5_1_s0, giantNextE_5_1_s0),
  (20, 1, 12, giantData_5_1_s1, giantMyE_5_1_s1, giantNextE_5_1_s1),
  (21, 1, 3820, giantData_5_1_s2, giantMyE_5_1_s2, giantNextE_5_1_s2),
  (22, 1, 12, giantData_5_1_s3, giantMyE_5_1_s3, giantNextE_5_1_s3),
  (23, 2, 3516, giantData_5_1_s4, giantMyE_5_1_s4, giantNextE_5_1_s4),
  (25, 4, 1833, giantData_5_2_s0, giantMyE_5_2_s0, giantNextE_5_2_s0),
  (29, 3, 1831, giantData_5_2_s1, giantMyE_5_2_s1, giantNextE_5_2_s1)
]

private theorem giantLen_5_ok : expandLenOk 40 31 6 32 = true := by
  decide +kernel

private theorem giantCont_5_ok :
    slicesChainOk 0 32 none
      (giantSpecs_5.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_5_ok :
    ∃ ts, checkDfs false (listGetD xBps 40 (0, 1)) (listGetD xBps (40 + 1) (0, 1))
      (listGetD yBps 31 (0, 1)) (listGetD yBps (31 + 1) (0, 1))
      (listGetD xInfos 40 []) (listGetD yInfos 31 []) ts = true := by
  refine exists_checkDfs_of_slices 40 31 6 32 giantSpecs_5
    giantLen_5_ok giantCont_5_ok ?_
  intro sp hsp
  simp only [giantSpecs_5, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_5_0_s0_ok
  · exact giantChunk_5_0_s1_ok
  · exact giantChunk_5_0_s2_ok
  · exact giantChunk_5_0_s3_ok
  · exact giantChunk_5_0_s4_ok
  · exact giantChunk_5_1_s0_ok
  · exact giantChunk_5_1_s1_ok
  · exact giantChunk_5_1_s2_ok
  · exact giantChunk_5_1_s3_ok
  · exact giantChunk_5_1_s4_ok
  · exact giantChunk_5_2_s0_ok
  · exact giantChunk_5_2_s1_ok

private def giantSpecs_6 : List ChunkSpec := [
  (0, 3, 1165, giantData_6_0_s0, giantMyE_6_0_s0, giantNextE_6_0_s0),
  (3, 2, 1159, giantData_6_0_s1, giantMyE_6_0_s1, giantNextE_6_0_s1),
  (5, 2, 1159, giantData_6_0_s2, giantMyE_6_0_s2, giantNextE_6_0_s2),
  (7, 2, 1155, giantData_6_0_s3, giantMyE_6_0_s3, giantNextE_6_0_s3),
  (9, 2, 2387, giantData_6_0_s4, giantMyE_6_0_s4, giantNextE_6_0_s4),
  (11, 2, 2387, giantData_6_0_s5, giantMyE_6_0_s5, giantNextE_6_0_s5),
  (13, 2, 2387, giantData_6_1_s0, giantMyE_6_1_s0, giantNextE_6_1_s0),
  (15, 2, 2385, giantData_6_1_s1, giantMyE_6_1_s1, giantNextE_6_1_s1),
  (17, 2, 6823, giantData_6_2_s0, giantMyE_6_2_s0, giantNextE_6_2_s0),
  (19, 2, 6823, giantData_6_3_s0, giantMyE_6_3_s0, giantNextE_6_3_s0),
  (21, 2, 6823, giantData_6_4_s0, giantMyE_6_4_s0, giantNextE_6_4_s0),
  (23, 2, 6815, giantData_6_5_s0, giantMyE_6_5_s0, giantNextE_6_5_s0),
  (25, 2, 2387, giantData_6_5_s1, giantMyE_6_5_s1, giantNextE_6_5_s1),
  (27, 2, 2387, giantData_6_6_s0, giantMyE_6_6_s0, giantNextE_6_6_s0),
  (29, 2, 2387, giantData_6_6_s1, giantMyE_6_6_s1, giantNextE_6_6_s1),
  (31, 1, 2385, giantData_6_6_s2, giantMyE_6_6_s2, giantNextE_6_6_s2)
]

private theorem giantLen_6_ok : expandLenOk 40 33 6 32 = true := by
  decide +kernel

private theorem giantCont_6_ok :
    slicesChainOk 0 32 none
      (giantSpecs_6.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_6_ok :
    ∃ ts, checkDfs false (listGetD xBps 40 (0, 1)) (listGetD xBps (40 + 1) (0, 1))
      (listGetD yBps 33 (0, 1)) (listGetD yBps (33 + 1) (0, 1))
      (listGetD xInfos 40 []) (listGetD yInfos 33 []) ts = true := by
  refine exists_checkDfs_of_slices 40 33 6 32 giantSpecs_6
    giantLen_6_ok giantCont_6_ok ?_
  intro sp hsp
  simp only [giantSpecs_6, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_6_0_s0_ok
  · exact giantChunk_6_0_s1_ok
  · exact giantChunk_6_0_s2_ok
  · exact giantChunk_6_0_s3_ok
  · exact giantChunk_6_0_s4_ok
  · exact giantChunk_6_0_s5_ok
  · exact giantChunk_6_1_s0_ok
  · exact giantChunk_6_1_s1_ok
  · exact giantChunk_6_2_s0_ok
  · exact giantChunk_6_3_s0_ok
  · exact giantChunk_6_4_s0_ok
  · exact giantChunk_6_5_s0_ok
  · exact giantChunk_6_5_s1_ok
  · exact giantChunk_6_6_s0_ok
  · exact giantChunk_6_6_s1_ok
  · exact giantChunk_6_6_s2_ok

private def giantSpecs_7 : List ChunkSpec := [
  (0, 3, 1837, giantData_7_0_s0, giantMyE_7_0_s0, giantNextE_7_0_s0),
  (3, 1, 6041, giantData_7_0_s1, giantMyE_7_0_s1, giantNextE_7_0_s1),
  (4, 3, 1857, giantData_7_0_s2, giantMyE_7_0_s2, giantNextE_7_0_s2),
  (7, 1, 5269, giantData_7_1_s0, giantMyE_7_1_s0, giantNextE_7_1_s0),
  (8, 3, 1589, giantData_7_1_s1, giantMyE_7_1_s1, giantNextE_7_1_s1),
  (11, 1, 4009, giantData_7_1_s2, giantMyE_7_1_s2, giantNextE_7_1_s2),
  (12, 1, 21, giantData_7_1_s3, giantMyE_7_1_s3, giantNextE_7_1_s3),
  (13, 2, 1569, giantData_7_2_s0, giantMyE_7_2_s0, giantNextE_7_2_s0),
  (15, 1, 3961, giantData_7_2_s1, giantMyE_7_2_s1, giantNextE_7_2_s1)
]

private theorem giantLen_7_ok : expandLenOk 39 37 6 16 = true := by
  decide +kernel

private theorem giantCont_7_ok :
    slicesChainOk 0 16 none
      (giantSpecs_7.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_7_ok :
    ∃ ts, checkDfs false (listGetD xBps 39 (0, 1)) (listGetD xBps (39 + 1) (0, 1))
      (listGetD yBps 37 (0, 1)) (listGetD yBps (37 + 1) (0, 1))
      (listGetD xInfos 39 []) (listGetD yInfos 37 []) ts = true := by
  refine exists_checkDfs_of_slices 39 37 6 16 giantSpecs_7
    giantLen_7_ok giantCont_7_ok ?_
  intro sp hsp
  simp only [giantSpecs_7, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_7_0_s0_ok
  · exact giantChunk_7_0_s1_ok
  · exact giantChunk_7_0_s2_ok
  · exact giantChunk_7_1_s0_ok
  · exact giantChunk_7_1_s1_ok
  · exact giantChunk_7_1_s2_ok
  · exact giantChunk_7_1_s3_ok
  · exact giantChunk_7_2_s0_ok
  · exact giantChunk_7_2_s1_ok

private def giantSpecs_8 : List ChunkSpec := [
  (0, 1, 73, giantData_8_0_s0, giantMyE_8_0_s0, giantNextE_8_0_s0),
  (1, 1, 3121, giantData_8_0_s1, giantMyE_8_0_s1, giantNextE_8_0_s1),
  (2, 1, 217, giantData_8_0_s2, giantMyE_8_0_s2, giantNextE_8_0_s2),
  (3, 1, 9117, giantData_8_1_s0, giantMyE_8_1_s0, giantNextE_8_1_s0),
  (4, 1, 73, giantData_8_1_s1, giantMyE_8_1_s1, giantNextE_8_1_s1),
  (5, 1, 3121, giantData_8_2_s0, giantMyE_8_2_s0, giantNextE_8_2_s0),
  (6, 1, 217, giantData_8_2_s1, giantMyE_8_2_s1, giantNextE_8_2_s1),
  (7, 1, 7657, giantData_8_2_s2, giantMyE_8_2_s2, giantNextE_8_2_s2),
  (8, 1, 37, giantData_8_2_s3, giantMyE_8_2_s3, giantNextE_8_2_s3),
  (9, 1, 2565, giantData_8_3_s0, giantMyE_8_3_s0, giantNextE_8_3_s0),
  (10, 1, 109, giantData_8_3_s1, giantMyE_8_3_s1, giantNextE_8_3_s1),
  (11, 1, 6597, giantData_8_3_s2, giantMyE_8_3_s2, giantNextE_8_3_s2),
  (12, 1, 37, giantData_8_3_s3, giantMyE_8_3_s3, giantNextE_8_3_s3),
  (13, 1, 2565, giantData_8_4_s0, giantMyE_8_4_s0, giantNextE_8_4_s0),
  (14, 1, 109, giantData_8_4_s1, giantMyE_8_4_s1, giantNextE_8_4_s1),
  (15, 1, 6527, giantData_8_4_s2, giantMyE_8_4_s2, giantNextE_8_4_s2)
]

private theorem giantLen_8_ok : expandLenOk 39 38 6 16 = true := by
  decide +kernel

private theorem giantCont_8_ok :
    slicesChainOk 0 16 none
      (giantSpecs_8.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_8_ok :
    ∃ ts, checkDfs false (listGetD xBps 39 (0, 1)) (listGetD xBps (39 + 1) (0, 1))
      (listGetD yBps 38 (0, 1)) (listGetD yBps (38 + 1) (0, 1))
      (listGetD xInfos 39 []) (listGetD yInfos 38 []) ts = true := by
  refine exists_checkDfs_of_slices 39 38 6 16 giantSpecs_8
    giantLen_8_ok giantCont_8_ok ?_
  intro sp hsp
  simp only [giantSpecs_8, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_8_0_s0_ok
  · exact giantChunk_8_0_s1_ok
  · exact giantChunk_8_0_s2_ok
  · exact giantChunk_8_1_s0_ok
  · exact giantChunk_8_1_s1_ok
  · exact giantChunk_8_2_s0_ok
  · exact giantChunk_8_2_s1_ok
  · exact giantChunk_8_2_s2_ok
  · exact giantChunk_8_2_s3_ok
  · exact giantChunk_8_3_s0_ok
  · exact giantChunk_8_3_s1_ok
  · exact giantChunk_8_3_s2_ok
  · exact giantChunk_8_3_s3_ok
  · exact giantChunk_8_4_s0_ok
  · exact giantChunk_8_4_s1_ok
  · exact giantChunk_8_4_s2_ok

private def giantSpecs_9 : List ChunkSpec := [
  (0, 3, 1252, giantData_9_0_s0, giantMyE_9_0_s0, giantNextE_9_0_s0),
  (3, 3, 1228, giantData_9_0_s1, giantMyE_9_0_s1, giantNextE_9_0_s1),
  (6, 1, 1210, giantData_9_0_s2, giantMyE_9_0_s2, giantNextE_9_0_s2),
  (7, 3, 1222, giantData_9_0_s3, giantMyE_9_0_s3, giantNextE_9_0_s3),
  (10, 1, 1210, giantData_9_0_s4, giantMyE_9_0_s4, giantNextE_9_0_s4),
  (11, 3, 1222, giantData_9_0_s5, giantMyE_9_0_s5, giantNextE_9_0_s5),
  (14, 1, 1206, giantData_9_0_s6, giantMyE_9_0_s6, giantNextE_9_0_s6),
  (15, 3, 1190, giantData_9_0_s7, giantMyE_9_0_s7, giantNextE_9_0_s7),
  (18, 1, 2412, giantData_9_1_s0, giantMyE_9_1_s0, giantNextE_9_1_s0),
  (19, 1, 2394, giantData_9_1_s1, giantMyE_9_1_s1, giantNextE_9_1_s1),
  (20, 2, 15, giantData_9_1_s2, giantMyE_9_1_s2, giantNextE_9_1_s2),
  (22, 1, 2412, giantData_9_1_s3, giantMyE_9_1_s3, giantNextE_9_1_s3),
  (23, 1, 2394, giantData_9_1_s4, giantMyE_9_1_s4, giantNextE_9_1_s4),
  (24, 2, 15, giantData_9_1_s5, giantMyE_9_1_s5, giantNextE_9_1_s5),
  (26, 1, 2412, giantData_9_2_s0, giantMyE_9_2_s0, giantNextE_9_2_s0),
  (27, 1, 2394, giantData_9_2_s1, giantMyE_9_2_s1, giantNextE_9_2_s1),
  (28, 2, 15, giantData_9_2_s2, giantMyE_9_2_s2, giantNextE_9_2_s2),
  (30, 1, 2410, giantData_9_2_s3, giantMyE_9_2_s3, giantNextE_9_2_s3),
  (31, 1, 2392, giantData_9_2_s4, giantMyE_9_2_s4, giantNextE_9_2_s4)
]

private theorem giantLen_9_ok : expandLenOk 40 36 6 32 = true := by
  decide +kernel

private theorem giantCont_9_ok :
    slicesChainOk 0 32 none
      (giantSpecs_9.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_9_ok :
    ∃ ts, checkDfs false (listGetD xBps 40 (0, 1)) (listGetD xBps (40 + 1) (0, 1))
      (listGetD yBps 36 (0, 1)) (listGetD yBps (36 + 1) (0, 1))
      (listGetD xInfos 40 []) (listGetD yInfos 36 []) ts = true := by
  refine exists_checkDfs_of_slices 40 36 6 32 giantSpecs_9
    giantLen_9_ok giantCont_9_ok ?_
  intro sp hsp
  simp only [giantSpecs_9, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_9_0_s0_ok
  · exact giantChunk_9_0_s1_ok
  · exact giantChunk_9_0_s2_ok
  · exact giantChunk_9_0_s3_ok
  · exact giantChunk_9_0_s4_ok
  · exact giantChunk_9_0_s5_ok
  · exact giantChunk_9_0_s6_ok
  · exact giantChunk_9_0_s7_ok
  · exact giantChunk_9_1_s0_ok
  · exact giantChunk_9_1_s1_ok
  · exact giantChunk_9_1_s2_ok
  · exact giantChunk_9_1_s3_ok
  · exact giantChunk_9_1_s4_ok
  · exact giantChunk_9_1_s5_ok
  · exact giantChunk_9_2_s0_ok
  · exact giantChunk_9_2_s1_ok
  · exact giantChunk_9_2_s2_ok
  · exact giantChunk_9_2_s3_ok
  · exact giantChunk_9_2_s4_ok

private def giantSpecs_10 : List ChunkSpec := [
  (0, 5, 1989, giantData_10_0_s0, giantMyE_10_0_s0, giantNextE_10_0_s0),
  (5, 2, 937, giantData_10_0_s1, giantMyE_10_0_s1, giantNextE_10_0_s1),
  (7, 2, 1481, giantData_10_0_s2, giantMyE_10_0_s2, giantNextE_10_0_s2),
  (9, 2, 1563, giantData_10_0_s3, giantMyE_10_0_s3, giantNextE_10_0_s3),
  (11, 2, 805, giantData_10_0_s4, giantMyE_10_0_s4, giantNextE_10_0_s4),
  (13, 2, 1563, giantData_10_0_s5, giantMyE_10_0_s5, giantNextE_10_0_s5),
  (15, 2, 1189, giantData_10_0_s6, giantMyE_10_0_s6, giantNextE_10_0_s6),
  (17, 2, 5529, giantData_10_1_s0, giantMyE_10_1_s0, giantNextE_10_1_s0),
  (19, 2, 2271, giantData_10_1_s1, giantMyE_10_1_s1, giantNextE_10_1_s1),
  (21, 2, 5529, giantData_10_2_s0, giantMyE_10_2_s0, giantNextE_10_2_s0),
  (23, 2, 2831, giantData_10_2_s1, giantMyE_10_2_s1, giantNextE_10_2_s1),
  (25, 2, 1563, giantData_10_2_s2, giantMyE_10_2_s2, giantNextE_10_2_s2),
  (27, 2, 805, giantData_10_2_s3, giantMyE_10_2_s3, giantNextE_10_2_s3),
  (29, 2, 1549, giantData_10_3_s0, giantMyE_10_3_s0, giantNextE_10_3_s0),
  (31, 1, 1189, giantData_10_3_s1, giantMyE_10_3_s1, giantNextE_10_3_s1)
]

private theorem giantLen_10_ok : expandLenOk 41 34 6 32 = true := by
  decide +kernel

private theorem giantCont_10_ok :
    slicesChainOk 0 32 none
      (giantSpecs_10.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_10_ok :
    ∃ ts, checkDfs false (listGetD xBps 41 (0, 1)) (listGetD xBps (41 + 1) (0, 1))
      (listGetD yBps 34 (0, 1)) (listGetD yBps (34 + 1) (0, 1))
      (listGetD xInfos 41 []) (listGetD yInfos 34 []) ts = true := by
  refine exists_checkDfs_of_slices 41 34 6 32 giantSpecs_10
    giantLen_10_ok giantCont_10_ok ?_
  intro sp hsp
  simp only [giantSpecs_10, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_10_0_s0_ok
  · exact giantChunk_10_0_s1_ok
  · exact giantChunk_10_0_s2_ok
  · exact giantChunk_10_0_s3_ok
  · exact giantChunk_10_0_s4_ok
  · exact giantChunk_10_0_s5_ok
  · exact giantChunk_10_0_s6_ok
  · exact giantChunk_10_1_s0_ok
  · exact giantChunk_10_1_s1_ok
  · exact giantChunk_10_2_s0_ok
  · exact giantChunk_10_2_s1_ok
  · exact giantChunk_10_2_s2_ok
  · exact giantChunk_10_2_s3_ok
  · exact giantChunk_10_3_s0_ok
  · exact giantChunk_10_3_s1_ok

private def giantSpecs_11 : List ChunkSpec := [
  (0, 5, 1963, giantData_11_0_s0, giantMyE_11_0_s0, giantNextE_11_0_s0),
  (5, 2, 937, giantData_11_0_s1, giantMyE_11_0_s1, giantNextE_11_0_s1),
  (7, 2, 1455, giantData_11_0_s2, giantMyE_11_0_s2, giantNextE_11_0_s2),
  (9, 2, 1565, giantData_11_0_s3, giantMyE_11_0_s3, giantNextE_11_0_s3),
  (11, 2, 779, giantData_11_0_s4, giantMyE_11_0_s4, giantNextE_11_0_s4),
  (13, 2, 1565, giantData_11_0_s5, giantMyE_11_0_s5, giantNextE_11_0_s5),
  (15, 2, 1163, giantData_11_0_s6, giantMyE_11_0_s6, giantNextE_11_0_s6),
  (17, 2, 5537, giantData_11_1_s0, giantMyE_11_1_s0, giantNextE_11_1_s0),
  (19, 2, 2245, giantData_11_1_s1, giantMyE_11_1_s1, giantNextE_11_1_s1),
  (21, 2, 5537, giantData_11_2_s0, giantMyE_11_2_s0, giantNextE_11_2_s0),
  (23, 2, 2805, giantData_11_2_s1, giantMyE_11_2_s1, giantNextE_11_2_s1),
  (25, 2, 1565, giantData_11_2_s2, giantMyE_11_2_s2, giantNextE_11_2_s2),
  (27, 2, 779, giantData_11_2_s3, giantMyE_11_2_s3, giantNextE_11_2_s3),
  (29, 2, 1551, giantData_11_3_s0, giantMyE_11_3_s0, giantNextE_11_3_s0),
  (31, 1, 1163, giantData_11_3_s1, giantMyE_11_3_s1, giantNextE_11_3_s1)
]

private theorem giantLen_11_ok : expandLenOk 41 32 6 32 = true := by
  decide +kernel

private theorem giantCont_11_ok :
    slicesChainOk 0 32 none
      (giantSpecs_11.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_11_ok :
    ∃ ts, checkDfs false (listGetD xBps 41 (0, 1)) (listGetD xBps (41 + 1) (0, 1))
      (listGetD yBps 32 (0, 1)) (listGetD yBps (32 + 1) (0, 1))
      (listGetD xInfos 41 []) (listGetD yInfos 32 []) ts = true := by
  refine exists_checkDfs_of_slices 41 32 6 32 giantSpecs_11
    giantLen_11_ok giantCont_11_ok ?_
  intro sp hsp
  simp only [giantSpecs_11, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_11_0_s0_ok
  · exact giantChunk_11_0_s1_ok
  · exact giantChunk_11_0_s2_ok
  · exact giantChunk_11_0_s3_ok
  · exact giantChunk_11_0_s4_ok
  · exact giantChunk_11_0_s5_ok
  · exact giantChunk_11_0_s6_ok
  · exact giantChunk_11_1_s0_ok
  · exact giantChunk_11_1_s1_ok
  · exact giantChunk_11_2_s0_ok
  · exact giantChunk_11_2_s1_ok
  · exact giantChunk_11_2_s2_ok
  · exact giantChunk_11_2_s3_ok
  · exact giantChunk_11_3_s0_ok
  · exact giantChunk_11_3_s1_ok

private def giantSpecs_12 : List ChunkSpec := [
  (0, 3, 2001, giantData_12_0_s0, giantMyE_12_0_s0, giantNextE_12_0_s0),
  (3, 2, 2001, giantData_12_0_s1, giantMyE_12_0_s1, giantNextE_12_0_s1),
  (5, 2, 2001, giantData_12_0_s2, giantMyE_12_0_s2, giantNextE_12_0_s2),
  (7, 2, 1993, giantData_12_0_s3, giantMyE_12_0_s3, giantNextE_12_0_s3),
  (9, 2, 2661, giantData_12_0_s4, giantMyE_12_0_s4, giantNextE_12_0_s4),
  (11, 2, 2661, giantData_12_1_s0, giantMyE_12_1_s0, giantNextE_12_1_s0),
  (13, 2, 2661, giantData_12_1_s1, giantMyE_12_1_s1, giantNextE_12_1_s1),
  (15, 1, 2657, giantData_12_1_s2, giantMyE_12_1_s2, giantNextE_12_1_s2)
]

private theorem giantLen_12_ok : expandLenOk 39 36 6 16 = true := by
  decide +kernel

private theorem giantCont_12_ok :
    slicesChainOk 0 16 none
      (giantSpecs_12.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_12_ok :
    ∃ ts, checkDfs false (listGetD xBps 39 (0, 1)) (listGetD xBps (39 + 1) (0, 1))
      (listGetD yBps 36 (0, 1)) (listGetD yBps (36 + 1) (0, 1))
      (listGetD xInfos 39 []) (listGetD yInfos 36 []) ts = true := by
  refine exists_checkDfs_of_slices 39 36 6 16 giantSpecs_12
    giantLen_12_ok giantCont_12_ok ?_
  intro sp hsp
  simp only [giantSpecs_12, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_12_0_s0_ok
  · exact giantChunk_12_0_s1_ok
  · exact giantChunk_12_0_s2_ok
  · exact giantChunk_12_0_s3_ok
  · exact giantChunk_12_0_s4_ok
  · exact giantChunk_12_1_s0_ok
  · exact giantChunk_12_1_s1_ok
  · exact giantChunk_12_1_s2_ok

private def giantSpecs_13 : List ChunkSpec := [
  (0, 5, 1989, giantData_13_0_s0, giantMyE_13_0_s0, giantNextE_13_0_s0),
  (5, 2, 937, giantData_13_0_s1, giantMyE_13_0_s1, giantNextE_13_0_s1),
  (7, 2, 1481, giantData_13_0_s2, giantMyE_13_0_s2, giantNextE_13_0_s2),
  (9, 2, 1563, giantData_13_0_s3, giantMyE_13_0_s3, giantNextE_13_0_s3),
  (11, 2, 805, giantData_13_0_s4, giantMyE_13_0_s4, giantNextE_13_0_s4),
  (13, 2, 1563, giantData_13_0_s5, giantMyE_13_0_s5, giantNextE_13_0_s5),
  (15, 2, 1189, giantData_13_0_s6, giantMyE_13_0_s6, giantNextE_13_0_s6),
  (17, 2, 5529, giantData_13_1_s0, giantMyE_13_1_s0, giantNextE_13_1_s0),
  (19, 2, 2271, giantData_13_1_s1, giantMyE_13_1_s1, giantNextE_13_1_s1),
  (21, 2, 5529, giantData_13_2_s0, giantMyE_13_2_s0, giantNextE_13_2_s0),
  (23, 2, 2831, giantData_13_2_s1, giantMyE_13_2_s1, giantNextE_13_2_s1),
  (25, 2, 1563, giantData_13_2_s2, giantMyE_13_2_s2, giantNextE_13_2_s2),
  (27, 2, 805, giantData_13_2_s3, giantMyE_13_2_s3, giantNextE_13_2_s3),
  (29, 2, 1549, giantData_13_3_s0, giantMyE_13_3_s0, giantNextE_13_3_s0),
  (31, 1, 1189, giantData_13_3_s1, giantMyE_13_3_s1, giantNextE_13_3_s1)
]

private theorem giantLen_13_ok : expandLenOk 41 35 6 32 = true := by
  decide +kernel

private theorem giantCont_13_ok :
    slicesChainOk 0 32 none
      (giantSpecs_13.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_13_ok :
    ∃ ts, checkDfs false (listGetD xBps 41 (0, 1)) (listGetD xBps (41 + 1) (0, 1))
      (listGetD yBps 35 (0, 1)) (listGetD yBps (35 + 1) (0, 1))
      (listGetD xInfos 41 []) (listGetD yInfos 35 []) ts = true := by
  refine exists_checkDfs_of_slices 41 35 6 32 giantSpecs_13
    giantLen_13_ok giantCont_13_ok ?_
  intro sp hsp
  simp only [giantSpecs_13, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_13_0_s0_ok
  · exact giantChunk_13_0_s1_ok
  · exact giantChunk_13_0_s2_ok
  · exact giantChunk_13_0_s3_ok
  · exact giantChunk_13_0_s4_ok
  · exact giantChunk_13_0_s5_ok
  · exact giantChunk_13_0_s6_ok
  · exact giantChunk_13_1_s0_ok
  · exact giantChunk_13_1_s1_ok
  · exact giantChunk_13_2_s0_ok
  · exact giantChunk_13_2_s1_ok
  · exact giantChunk_13_2_s2_ok
  · exact giantChunk_13_2_s3_ok
  · exact giantChunk_13_3_s0_ok
  · exact giantChunk_13_3_s1_ok

private def giantSpecs_14 : List ChunkSpec := [
  (0, 5, 1963, giantData_14_0_s0, giantMyE_14_0_s0, giantNextE_14_0_s0),
  (5, 2, 937, giantData_14_0_s1, giantMyE_14_0_s1, giantNextE_14_0_s1),
  (7, 2, 1455, giantData_14_0_s2, giantMyE_14_0_s2, giantNextE_14_0_s2),
  (9, 2, 1563, giantData_14_0_s3, giantMyE_14_0_s3, giantNextE_14_0_s3),
  (11, 2, 779, giantData_14_0_s4, giantMyE_14_0_s4, giantNextE_14_0_s4),
  (13, 2, 1563, giantData_14_0_s5, giantMyE_14_0_s5, giantNextE_14_0_s5),
  (15, 2, 1163, giantData_14_0_s6, giantMyE_14_0_s6, giantNextE_14_0_s6),
  (17, 2, 5529, giantData_14_1_s0, giantMyE_14_1_s0, giantNextE_14_1_s0),
  (19, 2, 2245, giantData_14_1_s1, giantMyE_14_1_s1, giantNextE_14_1_s1),
  (21, 2, 5529, giantData_14_2_s0, giantMyE_14_2_s0, giantNextE_14_2_s0),
  (23, 2, 2805, giantData_14_2_s1, giantMyE_14_2_s1, giantNextE_14_2_s1),
  (25, 2, 1563, giantData_14_2_s2, giantMyE_14_2_s2, giantNextE_14_2_s2),
  (27, 2, 779, giantData_14_2_s3, giantMyE_14_2_s3, giantNextE_14_2_s3),
  (29, 2, 1549, giantData_14_3_s0, giantMyE_14_3_s0, giantNextE_14_3_s0),
  (31, 1, 1163, giantData_14_3_s1, giantMyE_14_3_s1, giantNextE_14_3_s1)
]

private theorem giantLen_14_ok : expandLenOk 41 33 6 32 = true := by
  decide +kernel

private theorem giantCont_14_ok :
    slicesChainOk 0 32 none
      (giantSpecs_14.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_14_ok :
    ∃ ts, checkDfs false (listGetD xBps 41 (0, 1)) (listGetD xBps (41 + 1) (0, 1))
      (listGetD yBps 33 (0, 1)) (listGetD yBps (33 + 1) (0, 1))
      (listGetD xInfos 41 []) (listGetD yInfos 33 []) ts = true := by
  refine exists_checkDfs_of_slices 41 33 6 32 giantSpecs_14
    giantLen_14_ok giantCont_14_ok ?_
  intro sp hsp
  simp only [giantSpecs_14, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_14_0_s0_ok
  · exact giantChunk_14_0_s1_ok
  · exact giantChunk_14_0_s2_ok
  · exact giantChunk_14_0_s3_ok
  · exact giantChunk_14_0_s4_ok
  · exact giantChunk_14_0_s5_ok
  · exact giantChunk_14_0_s6_ok
  · exact giantChunk_14_1_s0_ok
  · exact giantChunk_14_1_s1_ok
  · exact giantChunk_14_2_s0_ok
  · exact giantChunk_14_2_s1_ok
  · exact giantChunk_14_2_s2_ok
  · exact giantChunk_14_2_s3_ok
  · exact giantChunk_14_3_s0_ok
  · exact giantChunk_14_3_s1_ok

private def giantSpecs_15 : List ChunkSpec := [
  (0, 7, 2078, giantData_15_0_s0, giantMyE_15_0_s0, giantNextE_15_0_s0),
  (7, 4, 1834, giantData_15_0_s1, giantMyE_15_0_s1, giantNextE_15_0_s1),
  (11, 4, 1583, giantData_15_0_s2, giantMyE_15_0_s2, giantNextE_15_0_s2),
  (15, 2, 790, giantData_15_0_s3, giantMyE_15_0_s3, giantNextE_15_0_s3),
  (17, 1, 3404, giantData_15_0_s4, giantMyE_15_0_s4, giantNextE_15_0_s4),
  (18, 3, 1384, giantData_15_0_s5, giantMyE_15_0_s5, giantNextE_15_0_s5),
  (21, 1, 3404, giantData_15_1_s0, giantMyE_15_1_s0, giantNextE_15_1_s0),
  (22, 3, 1499, giantData_15_1_s1, giantMyE_15_1_s1, giantNextE_15_1_s1),
  (25, 4, 1583, giantData_15_1_s2, giantMyE_15_1_s2, giantNextE_15_1_s2),
  (29, 3, 1581, giantData_15_1_s3, giantMyE_15_1_s3, giantNextE_15_1_s3)
]

private theorem giantLen_15_ok : expandLenOk 41 31 6 32 = true := by
  decide +kernel

private theorem giantCont_15_ok :
    slicesChainOk 0 32 none
      (giantSpecs_15.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_15_ok :
    ∃ ts, checkDfs false (listGetD xBps 41 (0, 1)) (listGetD xBps (41 + 1) (0, 1))
      (listGetD yBps 31 (0, 1)) (listGetD yBps (31 + 1) (0, 1))
      (listGetD xInfos 41 []) (listGetD yInfos 31 []) ts = true := by
  refine exists_checkDfs_of_slices 41 31 6 32 giantSpecs_15
    giantLen_15_ok giantCont_15_ok ?_
  intro sp hsp
  simp only [giantSpecs_15, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_15_0_s0_ok
  · exact giantChunk_15_0_s1_ok
  · exact giantChunk_15_0_s2_ok
  · exact giantChunk_15_0_s3_ok
  · exact giantChunk_15_0_s4_ok
  · exact giantChunk_15_0_s5_ok
  · exact giantChunk_15_1_s0_ok
  · exact giantChunk_15_1_s1_ok
  · exact giantChunk_15_1_s2_ok
  · exact giantChunk_15_1_s3_ok

private def giantSpecs_16 : List ChunkSpec := [
  (0, 1, 7425, giantData_16_0, giantMyE_16_0, giantNextE_16_0),
  (1, 1, 6961, giantData_16_1_s0, giantMyE_16_1_s0, giantNextE_16_1_s0),
  (2, 1, 553, giantData_16_1_s1, giantMyE_16_1_s1, giantNextE_16_1_s1),
  (3, 1, 553, giantData_16_2, giantMyE_16_2, giantNextE_16_2)
]

private theorem giantLen_16_ok : expandLenOk 47 33 6 4 = true := by
  decide +kernel

private theorem giantCont_16_ok :
    slicesChainOk 0 4 none
      (giantSpecs_16.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_16_ok :
    ∃ ts, checkDfs false (listGetD xBps 47 (0, 1)) (listGetD xBps (47 + 1) (0, 1))
      (listGetD yBps 33 (0, 1)) (listGetD yBps (33 + 1) (0, 1))
      (listGetD xInfos 47 []) (listGetD yInfos 33 []) ts = true := by
  refine exists_checkDfs_of_slices 47 33 6 4 giantSpecs_16
    giantLen_16_ok giantCont_16_ok ?_
  intro sp hsp
  simp only [giantSpecs_16, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl
  · exact giantChunk_16_0_ok
  · exact giantChunk_16_1_s0_ok
  · exact giantChunk_16_1_s1_ok
  · exact giantChunk_16_2_ok

private def giantSpecs_17 : List ChunkSpec := [
  (0, 1, 7425, giantData_17_0, giantMyE_17_0, giantNextE_17_0),
  (1, 1, 6961, giantData_17_1_s0, giantMyE_17_1_s0, giantNextE_17_1_s0),
  (2, 1, 553, giantData_17_1_s1, giantMyE_17_1_s1, giantNextE_17_1_s1),
  (3, 1, 551, giantData_17_2, giantMyE_17_2, giantNextE_17_2)
]

private theorem giantLen_17_ok : expandLenOk 47 32 6 4 = true := by
  decide +kernel

private theorem giantCont_17_ok :
    slicesChainOk 0 4 none
      (giantSpecs_17.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_17_ok :
    ∃ ts, checkDfs false (listGetD xBps 47 (0, 1)) (listGetD xBps (47 + 1) (0, 1))
      (listGetD yBps 32 (0, 1)) (listGetD yBps (32 + 1) (0, 1))
      (listGetD xInfos 47 []) (listGetD yInfos 32 []) ts = true := by
  refine exists_checkDfs_of_slices 47 32 6 4 giantSpecs_17
    giantLen_17_ok giantCont_17_ok ?_
  intro sp hsp
  simp only [giantSpecs_17, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl
  · exact giantChunk_17_0_ok
  · exact giantChunk_17_1_s0_ok
  · exact giantChunk_17_1_s1_ok
  · exact giantChunk_17_2_ok

private def giantSpecs_18 : List ChunkSpec := [
  (0, 3, 1855, giantData_18_0_s0, giantMyE_18_0_s0, giantNextE_18_0_s0),
  (3, 2, 1861, giantData_18_0_s1, giantMyE_18_0_s1, giantNextE_18_0_s1),
  (5, 2, 1861, giantData_18_0_s2, giantMyE_18_0_s2, giantNextE_18_0_s2),
  (7, 2, 1861, giantData_18_0_s3, giantMyE_18_0_s3, giantNextE_18_0_s3),
  (9, 2, 1861, giantData_18_1_s0, giantMyE_18_1_s0, giantNextE_18_1_s0),
  (11, 2, 1861, giantData_18_1_s1, giantMyE_18_1_s1, giantNextE_18_1_s1),
  (13, 2, 1861, giantData_18_1_s2, giantMyE_18_1_s2, giantNextE_18_1_s2),
  (15, 1, 1861, giantData_18_1_s3, giantMyE_18_1_s3, giantNextE_18_1_s3)
]

private theorem giantLen_18_ok : expandLenOk 40 30 6 16 = true := by
  decide +kernel

private theorem giantCont_18_ok :
    slicesChainOk 0 16 none
      (giantSpecs_18.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_18_ok :
    ∃ ts, checkDfs false (listGetD xBps 40 (0, 1)) (listGetD xBps (40 + 1) (0, 1))
      (listGetD yBps 30 (0, 1)) (listGetD yBps (30 + 1) (0, 1))
      (listGetD xInfos 40 []) (listGetD yInfos 30 []) ts = true := by
  refine exists_checkDfs_of_slices 40 30 6 16 giantSpecs_18
    giantLen_18_ok giantCont_18_ok ?_
  intro sp hsp
  simp only [giantSpecs_18, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_18_0_s0_ok
  · exact giantChunk_18_0_s1_ok
  · exact giantChunk_18_0_s2_ok
  · exact giantChunk_18_0_s3_ok
  · exact giantChunk_18_1_s0_ok
  · exact giantChunk_18_1_s1_ok
  · exact giantChunk_18_1_s2_ok
  · exact giantChunk_18_1_s3_ok

private def giantSpecs_19 : List ChunkSpec := [
  (0, 6, 2087, giantData_19_0_s0, giantMyE_19_0_s0, giantNextE_19_0_s0),
  (6, 2, 843, giantData_19_0_s1, giantMyE_19_0_s1, giantNextE_19_0_s1),
  (8, 1, 2349, giantData_19_0_s2, giantMyE_19_0_s2, giantNextE_19_0_s2),
  (9, 1, 2393, giantData_19_0_s3, giantMyE_19_0_s3, giantNextE_19_0_s3),
  (10, 1, 2349, giantData_19_1_s0, giantMyE_19_1_s0, giantNextE_19_1_s0),
  (11, 1, 3249, giantData_19_1_s1, giantMyE_19_1_s1, giantNextE_19_1_s1),
  (12, 4, 1465, giantData_19_1_s2, giantMyE_19_1_s2, giantNextE_19_1_s2)
]

private theorem giantLen_19_ok : expandLenOk 45 33 6 16 = true := by
  decide +kernel

private theorem giantCont_19_ok :
    slicesChainOk 0 16 none
      (giantSpecs_19.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_19_ok :
    ∃ ts, checkDfs false (listGetD xBps 45 (0, 1)) (listGetD xBps (45 + 1) (0, 1))
      (listGetD yBps 33 (0, 1)) (listGetD yBps (33 + 1) (0, 1))
      (listGetD xInfos 45 []) (listGetD yInfos 33 []) ts = true := by
  refine exists_checkDfs_of_slices 45 33 6 16 giantSpecs_19
    giantLen_19_ok giantCont_19_ok ?_
  intro sp hsp
  simp only [giantSpecs_19, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_19_0_s0_ok
  · exact giantChunk_19_0_s1_ok
  · exact giantChunk_19_0_s2_ok
  · exact giantChunk_19_0_s3_ok
  · exact giantChunk_19_1_s0_ok
  · exact giantChunk_19_1_s1_ok
  · exact giantChunk_19_1_s2_ok

private def giantSpecs_20 : List ChunkSpec := [
  (0, 6, 2087, giantData_20_0_s0, giantMyE_20_0_s0, giantNextE_20_0_s0),
  (6, 2, 843, giantData_20_0_s1, giantMyE_20_0_s1, giantNextE_20_0_s1),
  (8, 1, 2349, giantData_20_0_s2, giantMyE_20_0_s2, giantNextE_20_0_s2),
  (9, 1, 2393, giantData_20_0_s3, giantMyE_20_0_s3, giantNextE_20_0_s3),
  (10, 1, 2349, giantData_20_1_s0, giantMyE_20_1_s0, giantNextE_20_1_s0),
  (11, 1, 3249, giantData_20_1_s1, giantMyE_20_1_s1, giantNextE_20_1_s1),
  (12, 4, 1465, giantData_20_1_s2, giantMyE_20_1_s2, giantNextE_20_1_s2)
]

private theorem giantLen_20_ok : expandLenOk 45 32 6 16 = true := by
  decide +kernel

private theorem giantCont_20_ok :
    slicesChainOk 0 16 none
      (giantSpecs_20.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_20_ok :
    ∃ ts, checkDfs false (listGetD xBps 45 (0, 1)) (listGetD xBps (45 + 1) (0, 1))
      (listGetD yBps 32 (0, 1)) (listGetD yBps (32 + 1) (0, 1))
      (listGetD xInfos 45 []) (listGetD yInfos 32 []) ts = true := by
  refine exists_checkDfs_of_slices 45 32 6 16 giantSpecs_20
    giantLen_20_ok giantCont_20_ok ?_
  intro sp hsp
  simp only [giantSpecs_20, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_20_0_s0_ok
  · exact giantChunk_20_0_s1_ok
  · exact giantChunk_20_0_s2_ok
  · exact giantChunk_20_0_s3_ok
  · exact giantChunk_20_1_s0_ok
  · exact giantChunk_20_1_s1_ok
  · exact giantChunk_20_1_s2_ok

private def giantSpecs_21 : List ChunkSpec := [
  (0, 6, 2039, giantData_21_0_s0, giantMyE_21_0_s0, giantNextE_21_0_s0),
  (6, 2, 827, giantData_21_0_s1, giantMyE_21_0_s1, giantNextE_21_0_s1),
  (8, 1, 2325, giantData_21_0_s2, giantMyE_21_0_s2, giantNextE_21_0_s2),
  (9, 1, 2395, giantData_21_0_s3, giantMyE_21_0_s3, giantNextE_21_0_s3),
  (10, 1, 2325, giantData_21_1_s0, giantMyE_21_1_s0, giantNextE_21_1_s0),
  (11, 1, 3277, giantData_21_1_s1, giantMyE_21_1_s1, giantNextE_21_1_s1),
  (12, 4, 1433, giantData_21_1_s2, giantMyE_21_1_s2, giantNextE_21_1_s2)
]

private theorem giantLen_21_ok : expandLenOk 45 35 6 16 = true := by
  decide +kernel

private theorem giantCont_21_ok :
    slicesChainOk 0 16 none
      (giantSpecs_21.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_21_ok :
    ∃ ts, checkDfs false (listGetD xBps 45 (0, 1)) (listGetD xBps (45 + 1) (0, 1))
      (listGetD yBps 35 (0, 1)) (listGetD yBps (35 + 1) (0, 1))
      (listGetD xInfos 45 []) (listGetD yInfos 35 []) ts = true := by
  refine exists_checkDfs_of_slices 45 35 6 16 giantSpecs_21
    giantLen_21_ok giantCont_21_ok ?_
  intro sp hsp
  simp only [giantSpecs_21, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_21_0_s0_ok
  · exact giantChunk_21_0_s1_ok
  · exact giantChunk_21_0_s2_ok
  · exact giantChunk_21_0_s3_ok
  · exact giantChunk_21_1_s0_ok
  · exact giantChunk_21_1_s1_ok
  · exact giantChunk_21_1_s2_ok

private def giantSpecs_22 : List ChunkSpec := [
  (0, 6, 2039, giantData_22_0_s0, giantMyE_22_0_s0, giantNextE_22_0_s0),
  (6, 2, 827, giantData_22_0_s1, giantMyE_22_0_s1, giantNextE_22_0_s1),
  (8, 1, 2325, giantData_22_0_s2, giantMyE_22_0_s2, giantNextE_22_0_s2),
  (9, 1, 2395, giantData_22_0_s3, giantMyE_22_0_s3, giantNextE_22_0_s3),
  (10, 1, 2325, giantData_22_1_s0, giantMyE_22_1_s0, giantNextE_22_1_s0),
  (11, 1, 3277, giantData_22_1_s1, giantMyE_22_1_s1, giantNextE_22_1_s1),
  (12, 4, 1433, giantData_22_1_s2, giantMyE_22_1_s2, giantNextE_22_1_s2)
]

private theorem giantLen_22_ok : expandLenOk 45 34 6 16 = true := by
  decide +kernel

private theorem giantCont_22_ok :
    slicesChainOk 0 16 none
      (giantSpecs_22.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_22_ok :
    ∃ ts, checkDfs false (listGetD xBps 45 (0, 1)) (listGetD xBps (45 + 1) (0, 1))
      (listGetD yBps 34 (0, 1)) (listGetD yBps (34 + 1) (0, 1))
      (listGetD xInfos 45 []) (listGetD yInfos 34 []) ts = true := by
  refine exists_checkDfs_of_slices 45 34 6 16 giantSpecs_22
    giantLen_22_ok giantCont_22_ok ?_
  intro sp hsp
  simp only [giantSpecs_22, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_22_0_s0_ok
  · exact giantChunk_22_0_s1_ok
  · exact giantChunk_22_0_s2_ok
  · exact giantChunk_22_0_s3_ok
  · exact giantChunk_22_1_s0_ok
  · exact giantChunk_22_1_s1_ok
  · exact giantChunk_22_1_s2_ok

private def giantSpecs_23 : List ChunkSpec := [
  (0, 9, 2162, giantData_23_0_s0, giantMyE_23_0_s0, giantNextE_23_0_s0),
  (9, 6, 1867, giantData_23_0_s1, giantMyE_23_0_s1, giantNextE_23_0_s1),
  (15, 2, 362, giantData_23_0_s2, giantMyE_23_0_s2, giantNextE_23_0_s2),
  (17, 2, 2321, giantData_23_0_s3, giantMyE_23_0_s3, giantNextE_23_0_s3),
  (19, 2, 1453, giantData_23_1_s0, giantMyE_23_1_s0, giantNextE_23_1_s0),
  (21, 2, 2321, giantData_23_1_s1, giantMyE_23_1_s1, giantNextE_23_1_s1),
  (23, 2, 1720, giantData_23_1_s2, giantMyE_23_1_s2, giantNextE_23_1_s2),
  (25, 6, 1867, giantData_23_1_s3, giantMyE_23_1_s3, giantNextE_23_1_s3),
  (31, 1, 362, giantData_23_1_s4, giantMyE_23_1_s4, giantNextE_23_1_s4)
]

private theorem giantLen_23_ok : expandLenOk 42 32 6 32 = true := by
  decide +kernel

private theorem giantCont_23_ok :
    slicesChainOk 0 32 none
      (giantSpecs_23.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_23_ok :
    ∃ ts, checkDfs false (listGetD xBps 42 (0, 1)) (listGetD xBps (42 + 1) (0, 1))
      (listGetD yBps 32 (0, 1)) (listGetD yBps (32 + 1) (0, 1))
      (listGetD xInfos 42 []) (listGetD yInfos 32 []) ts = true := by
  refine exists_checkDfs_of_slices 42 32 6 32 giantSpecs_23
    giantLen_23_ok giantCont_23_ok ?_
  intro sp hsp
  simp only [giantSpecs_23, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_23_0_s0_ok
  · exact giantChunk_23_0_s1_ok
  · exact giantChunk_23_0_s2_ok
  · exact giantChunk_23_0_s3_ok
  · exact giantChunk_23_1_s0_ok
  · exact giantChunk_23_1_s1_ok
  · exact giantChunk_23_1_s2_ok
  · exact giantChunk_23_1_s3_ok
  · exact giantChunk_23_1_s4_ok

private def giantSpecs_24 : List ChunkSpec := [
  (0, 9, 2162, giantData_24_0_s0, giantMyE_24_0_s0, giantNextE_24_0_s0),
  (9, 6, 1867, giantData_24_0_s1, giantMyE_24_0_s1, giantNextE_24_0_s1),
  (15, 2, 362, giantData_24_0_s2, giantMyE_24_0_s2, giantNextE_24_0_s2),
  (17, 2, 2315, giantData_24_0_s3, giantMyE_24_0_s3, giantNextE_24_0_s3),
  (19, 2, 1453, giantData_24_1_s0, giantMyE_24_1_s0, giantNextE_24_1_s0),
  (21, 2, 2315, giantData_24_1_s1, giantMyE_24_1_s1, giantNextE_24_1_s1),
  (23, 2, 1720, giantData_24_1_s2, giantMyE_24_1_s2, giantNextE_24_1_s2),
  (25, 6, 1867, giantData_24_1_s3, giantMyE_24_1_s3, giantNextE_24_1_s3),
  (31, 1, 362, giantData_24_1_s4, giantMyE_24_1_s4, giantNextE_24_1_s4)
]

private theorem giantLen_24_ok : expandLenOk 42 35 6 32 = true := by
  decide +kernel

private theorem giantCont_24_ok :
    slicesChainOk 0 32 none
      (giantSpecs_24.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_24_ok :
    ∃ ts, checkDfs false (listGetD xBps 42 (0, 1)) (listGetD xBps (42 + 1) (0, 1))
      (listGetD yBps 35 (0, 1)) (listGetD yBps (35 + 1) (0, 1))
      (listGetD xInfos 42 []) (listGetD yInfos 35 []) ts = true := by
  refine exists_checkDfs_of_slices 42 35 6 32 giantSpecs_24
    giantLen_24_ok giantCont_24_ok ?_
  intro sp hsp
  simp only [giantSpecs_24, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_24_0_s0_ok
  · exact giantChunk_24_0_s1_ok
  · exact giantChunk_24_0_s2_ok
  · exact giantChunk_24_0_s3_ok
  · exact giantChunk_24_1_s0_ok
  · exact giantChunk_24_1_s1_ok
  · exact giantChunk_24_1_s2_ok
  · exact giantChunk_24_1_s3_ok
  · exact giantChunk_24_1_s4_ok

private def giantSpecs_25 : List ChunkSpec := [
  (0, 9, 2162, giantData_25_0_s0, giantMyE_25_0_s0, giantNextE_25_0_s0),
  (9, 6, 1867, giantData_25_0_s1, giantMyE_25_0_s1, giantNextE_25_0_s1),
  (15, 2, 362, giantData_25_0_s2, giantMyE_25_0_s2, giantNextE_25_0_s2),
  (17, 2, 2315, giantData_25_0_s3, giantMyE_25_0_s3, giantNextE_25_0_s3),
  (19, 2, 1453, giantData_25_1_s0, giantMyE_25_1_s0, giantNextE_25_1_s0),
  (21, 2, 2315, giantData_25_1_s1, giantMyE_25_1_s1, giantNextE_25_1_s1),
  (23, 2, 1720, giantData_25_1_s2, giantMyE_25_1_s2, giantNextE_25_1_s2),
  (25, 6, 1867, giantData_25_1_s3, giantMyE_25_1_s3, giantNextE_25_1_s3),
  (31, 1, 362, giantData_25_1_s4, giantMyE_25_1_s4, giantNextE_25_1_s4)
]

private theorem giantLen_25_ok : expandLenOk 42 34 6 32 = true := by
  decide +kernel

private theorem giantCont_25_ok :
    slicesChainOk 0 32 none
      (giantSpecs_25.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_25_ok :
    ∃ ts, checkDfs false (listGetD xBps 42 (0, 1)) (listGetD xBps (42 + 1) (0, 1))
      (listGetD yBps 34 (0, 1)) (listGetD yBps (34 + 1) (0, 1))
      (listGetD xInfos 42 []) (listGetD yInfos 34 []) ts = true := by
  refine exists_checkDfs_of_slices 42 34 6 32 giantSpecs_25
    giantLen_25_ok giantCont_25_ok ?_
  intro sp hsp
  simp only [giantSpecs_25, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_25_0_s0_ok
  · exact giantChunk_25_0_s1_ok
  · exact giantChunk_25_0_s2_ok
  · exact giantChunk_25_0_s3_ok
  · exact giantChunk_25_1_s0_ok
  · exact giantChunk_25_1_s1_ok
  · exact giantChunk_25_1_s2_ok
  · exact giantChunk_25_1_s3_ok
  · exact giantChunk_25_1_s4_ok

private def giantSpecs_26 : List ChunkSpec := [
  (0, 9, 2162, giantData_26_0_s0, giantMyE_26_0_s0, giantNextE_26_0_s0),
  (9, 6, 1867, giantData_26_0_s1, giantMyE_26_0_s1, giantNextE_26_0_s1),
  (15, 2, 362, giantData_26_0_s2, giantMyE_26_0_s2, giantNextE_26_0_s2),
  (17, 2, 2315, giantData_26_0_s3, giantMyE_26_0_s3, giantNextE_26_0_s3),
  (19, 2, 1453, giantData_26_1_s0, giantMyE_26_1_s0, giantNextE_26_1_s0),
  (21, 2, 2315, giantData_26_1_s1, giantMyE_26_1_s1, giantNextE_26_1_s1),
  (23, 2, 1720, giantData_26_1_s2, giantMyE_26_1_s2, giantNextE_26_1_s2),
  (25, 6, 1867, giantData_26_1_s3, giantMyE_26_1_s3, giantNextE_26_1_s3),
  (31, 1, 362, giantData_26_1_s4, giantMyE_26_1_s4, giantNextE_26_1_s4)
]

private theorem giantLen_26_ok : expandLenOk 42 33 6 32 = true := by
  decide +kernel

private theorem giantCont_26_ok :
    slicesChainOk 0 32 none
      (giantSpecs_26.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_26_ok :
    ∃ ts, checkDfs false (listGetD xBps 42 (0, 1)) (listGetD xBps (42 + 1) (0, 1))
      (listGetD yBps 33 (0, 1)) (listGetD yBps (33 + 1) (0, 1))
      (listGetD xInfos 42 []) (listGetD yInfos 33 []) ts = true := by
  refine exists_checkDfs_of_slices 42 33 6 32 giantSpecs_26
    giantLen_26_ok giantCont_26_ok ?_
  intro sp hsp
  simp only [giantSpecs_26, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_26_0_s0_ok
  · exact giantChunk_26_0_s1_ok
  · exact giantChunk_26_0_s2_ok
  · exact giantChunk_26_0_s3_ok
  · exact giantChunk_26_1_s0_ok
  · exact giantChunk_26_1_s1_ok
  · exact giantChunk_26_1_s2_ok
  · exact giantChunk_26_1_s3_ok
  · exact giantChunk_26_1_s4_ok

private def giantSpecs_27 : List ChunkSpec := [
  (0, 13, 1979, giantData_27_0_s0, giantMyE_27_0_s0, giantNextE_27_0_s0),
  (13, 4, 735, giantData_27_0_s1, giantMyE_27_0_s1, giantNextE_27_0_s1),
  (17, 2, 2349, giantData_27_0_s2, giantMyE_27_0_s2, giantNextE_27_0_s2),
  (19, 2, 2393, giantData_27_0_s3, giantMyE_27_0_s3, giantNextE_27_0_s3),
  (21, 2, 2349, giantData_27_1_s0, giantMyE_27_1_s0, giantNextE_27_1_s0),
  (23, 2, 3243, giantData_27_1_s1, giantMyE_27_1_s1, giantNextE_27_1_s1),
  (25, 7, 1357, giantData_27_1_s2, giantMyE_27_1_s2, giantNextE_27_1_s2)
]

private theorem giantLen_27_ok : expandLenOk 44 32 6 32 = true := by
  decide +kernel

private theorem giantCont_27_ok :
    slicesChainOk 0 32 none
      (giantSpecs_27.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_27_ok :
    ∃ ts, checkDfs false (listGetD xBps 44 (0, 1)) (listGetD xBps (44 + 1) (0, 1))
      (listGetD yBps 32 (0, 1)) (listGetD yBps (32 + 1) (0, 1))
      (listGetD xInfos 44 []) (listGetD yInfos 32 []) ts = true := by
  refine exists_checkDfs_of_slices 44 32 6 32 giantSpecs_27
    giantLen_27_ok giantCont_27_ok ?_
  intro sp hsp
  simp only [giantSpecs_27, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_27_0_s0_ok
  · exact giantChunk_27_0_s1_ok
  · exact giantChunk_27_0_s2_ok
  · exact giantChunk_27_0_s3_ok
  · exact giantChunk_27_1_s0_ok
  · exact giantChunk_27_1_s1_ok
  · exact giantChunk_27_1_s2_ok

private def giantSpecs_28 : List ChunkSpec := [
  (0, 13, 1931, giantData_28_0_s0, giantMyE_28_0_s0, giantNextE_28_0_s0),
  (13, 4, 719, giantData_28_0_s1, giantMyE_28_0_s1, giantNextE_28_0_s1),
  (17, 2, 2325, giantData_28_0_s2, giantMyE_28_0_s2, giantNextE_28_0_s2),
  (19, 2, 2395, giantData_28_0_s3, giantMyE_28_0_s3, giantNextE_28_0_s3),
  (21, 2, 2325, giantData_28_1_s0, giantMyE_28_1_s0, giantNextE_28_1_s0),
  (23, 2, 3271, giantData_28_1_s1, giantMyE_28_1_s1, giantNextE_28_1_s1),
  (25, 7, 1325, giantData_28_1_s2, giantMyE_28_1_s2, giantNextE_28_1_s2)
]

private theorem giantLen_28_ok : expandLenOk 44 35 6 32 = true := by
  decide +kernel

private theorem giantCont_28_ok :
    slicesChainOk 0 32 none
      (giantSpecs_28.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_28_ok :
    ∃ ts, checkDfs false (listGetD xBps 44 (0, 1)) (listGetD xBps (44 + 1) (0, 1))
      (listGetD yBps 35 (0, 1)) (listGetD yBps (35 + 1) (0, 1))
      (listGetD xInfos 44 []) (listGetD yInfos 35 []) ts = true := by
  refine exists_checkDfs_of_slices 44 35 6 32 giantSpecs_28
    giantLen_28_ok giantCont_28_ok ?_
  intro sp hsp
  simp only [giantSpecs_28, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_28_0_s0_ok
  · exact giantChunk_28_0_s1_ok
  · exact giantChunk_28_0_s2_ok
  · exact giantChunk_28_0_s3_ok
  · exact giantChunk_28_1_s0_ok
  · exact giantChunk_28_1_s1_ok
  · exact giantChunk_28_1_s2_ok

private def giantSpecs_29 : List ChunkSpec := [
  (0, 13, 1931, giantData_29_0_s0, giantMyE_29_0_s0, giantNextE_29_0_s0),
  (13, 4, 719, giantData_29_0_s1, giantMyE_29_0_s1, giantNextE_29_0_s1),
  (17, 2, 2325, giantData_29_0_s2, giantMyE_29_0_s2, giantNextE_29_0_s2),
  (19, 2, 2395, giantData_29_0_s3, giantMyE_29_0_s3, giantNextE_29_0_s3),
  (21, 2, 2325, giantData_29_1_s0, giantMyE_29_1_s0, giantNextE_29_1_s0),
  (23, 2, 3271, giantData_29_1_s1, giantMyE_29_1_s1, giantNextE_29_1_s1),
  (25, 7, 1325, giantData_29_1_s2, giantMyE_29_1_s2, giantNextE_29_1_s2)
]

private theorem giantLen_29_ok : expandLenOk 44 34 6 32 = true := by
  decide +kernel

private theorem giantCont_29_ok :
    slicesChainOk 0 32 none
      (giantSpecs_29.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_29_ok :
    ∃ ts, checkDfs false (listGetD xBps 44 (0, 1)) (listGetD xBps (44 + 1) (0, 1))
      (listGetD yBps 34 (0, 1)) (listGetD yBps (34 + 1) (0, 1))
      (listGetD xInfos 44 []) (listGetD yInfos 34 []) ts = true := by
  refine exists_checkDfs_of_slices 44 34 6 32 giantSpecs_29
    giantLen_29_ok giantCont_29_ok ?_
  intro sp hsp
  simp only [giantSpecs_29, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_29_0_s0_ok
  · exact giantChunk_29_0_s1_ok
  · exact giantChunk_29_0_s2_ok
  · exact giantChunk_29_0_s3_ok
  · exact giantChunk_29_1_s0_ok
  · exact giantChunk_29_1_s1_ok
  · exact giantChunk_29_1_s2_ok

private def giantSpecs_30 : List ChunkSpec := [
  (0, 13, 1919, giantData_30_0_s0, giantMyE_30_0_s0, giantNextE_30_0_s0),
  (13, 4, 715, giantData_30_0_s1, giantMyE_30_0_s1, giantNextE_30_0_s1),
  (17, 2, 2313, giantData_30_0_s2, giantMyE_30_0_s2, giantNextE_30_0_s2),
  (19, 2, 2389, giantData_30_0_s3, giantMyE_30_0_s3, giantNextE_30_0_s3),
  (21, 2, 2313, giantData_30_1_s0, giantMyE_30_1_s0, giantNextE_30_1_s0),
  (23, 2, 3265, giantData_30_1_s1, giantMyE_30_1_s1, giantNextE_30_1_s1),
  (25, 7, 1317, giantData_30_1_s2, giantMyE_30_1_s2, giantNextE_30_1_s2)
]

private theorem giantLen_30_ok : expandLenOk 43 35 6 32 = true := by
  decide +kernel

private theorem giantCont_30_ok :
    slicesChainOk 0 32 none
      (giantSpecs_30.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_30_ok :
    ∃ ts, checkDfs false (listGetD xBps 43 (0, 1)) (listGetD xBps (43 + 1) (0, 1))
      (listGetD yBps 35 (0, 1)) (listGetD yBps (35 + 1) (0, 1))
      (listGetD xInfos 43 []) (listGetD yInfos 35 []) ts = true := by
  refine exists_checkDfs_of_slices 43 35 6 32 giantSpecs_30
    giantLen_30_ok giantCont_30_ok ?_
  intro sp hsp
  simp only [giantSpecs_30, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_30_0_s0_ok
  · exact giantChunk_30_0_s1_ok
  · exact giantChunk_30_0_s2_ok
  · exact giantChunk_30_0_s3_ok
  · exact giantChunk_30_1_s0_ok
  · exact giantChunk_30_1_s1_ok
  · exact giantChunk_30_1_s2_ok

private def giantSpecs_31 : List ChunkSpec := [
  (0, 13, 1919, giantData_31_0_s0, giantMyE_31_0_s0, giantNextE_31_0_s0),
  (13, 4, 715, giantData_31_0_s1, giantMyE_31_0_s1, giantNextE_31_0_s1),
  (17, 2, 2313, giantData_31_0_s2, giantMyE_31_0_s2, giantNextE_31_0_s2),
  (19, 2, 2389, giantData_31_0_s3, giantMyE_31_0_s3, giantNextE_31_0_s3),
  (21, 2, 2313, giantData_31_1_s0, giantMyE_31_1_s0, giantNextE_31_1_s0),
  (23, 2, 3265, giantData_31_1_s1, giantMyE_31_1_s1, giantNextE_31_1_s1),
  (25, 7, 1317, giantData_31_1_s2, giantMyE_31_1_s2, giantNextE_31_1_s2)
]

private theorem giantLen_31_ok : expandLenOk 43 34 6 32 = true := by
  decide +kernel

private theorem giantCont_31_ok :
    slicesChainOk 0 32 none
      (giantSpecs_31.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_31_ok :
    ∃ ts, checkDfs false (listGetD xBps 43 (0, 1)) (listGetD xBps (43 + 1) (0, 1))
      (listGetD yBps 34 (0, 1)) (listGetD yBps (34 + 1) (0, 1))
      (listGetD xInfos 43 []) (listGetD yInfos 34 []) ts = true := by
  refine exists_checkDfs_of_slices 43 34 6 32 giantSpecs_31
    giantLen_31_ok giantCont_31_ok ?_
  intro sp hsp
  simp only [giantSpecs_31, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_31_0_s0_ok
  · exact giantChunk_31_0_s1_ok
  · exact giantChunk_31_0_s2_ok
  · exact giantChunk_31_0_s3_ok
  · exact giantChunk_31_1_s0_ok
  · exact giantChunk_31_1_s1_ok
  · exact giantChunk_31_1_s2_ok

private def giantSpecs_32 : List ChunkSpec := [
  (0, 13, 1931, giantData_32_0_s0, giantMyE_32_0_s0, giantNextE_32_0_s0),
  (13, 4, 719, giantData_32_0_s1, giantMyE_32_0_s1, giantNextE_32_0_s1),
  (17, 2, 2325, giantData_32_0_s2, giantMyE_32_0_s2, giantNextE_32_0_s2),
  (19, 2, 2369, giantData_32_0_s3, giantMyE_32_0_s3, giantNextE_32_0_s3),
  (21, 2, 2325, giantData_32_1_s0, giantMyE_32_1_s0, giantNextE_32_1_s0),
  (23, 2, 3219, giantData_32_1_s1, giantMyE_32_1_s1, giantNextE_32_1_s1),
  (25, 7, 1325, giantData_32_1_s2, giantMyE_32_1_s2, giantNextE_32_1_s2)
]

private theorem giantLen_32_ok : expandLenOk 44 33 6 32 = true := by
  decide +kernel

private theorem giantCont_32_ok :
    slicesChainOk 0 32 none
      (giantSpecs_32.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_32_ok :
    ∃ ts, checkDfs false (listGetD xBps 44 (0, 1)) (listGetD xBps (44 + 1) (0, 1))
      (listGetD yBps 33 (0, 1)) (listGetD yBps (33 + 1) (0, 1))
      (listGetD xInfos 44 []) (listGetD yInfos 33 []) ts = true := by
  refine exists_checkDfs_of_slices 44 33 6 32 giantSpecs_32
    giantLen_32_ok giantCont_32_ok ?_
  intro sp hsp
  simp only [giantSpecs_32, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_32_0_s0_ok
  · exact giantChunk_32_0_s1_ok
  · exact giantChunk_32_0_s2_ok
  · exact giantChunk_32_0_s3_ok
  · exact giantChunk_32_1_s0_ok
  · exact giantChunk_32_1_s1_ok
  · exact giantChunk_32_1_s2_ok

private def giantSpecs_33 : List ChunkSpec := [
  (0, 13, 1919, giantData_33_0_s0, giantMyE_33_0_s0, giantNextE_33_0_s0),
  (13, 4, 715, giantData_33_0_s1, giantMyE_33_0_s1, giantNextE_33_0_s1),
  (17, 2, 2319, giantData_33_0_s2, giantMyE_33_0_s2, giantNextE_33_0_s2),
  (19, 2, 2363, giantData_33_0_s3, giantMyE_33_0_s3, giantNextE_33_0_s3),
  (21, 2, 2319, giantData_33_1_s0, giantMyE_33_1_s0, giantNextE_33_1_s0),
  (23, 2, 3213, giantData_33_1_s1, giantMyE_33_1_s1, giantNextE_33_1_s1),
  (25, 7, 1317, giantData_33_1_s2, giantMyE_33_1_s2, giantNextE_33_1_s2)
]

private theorem giantLen_33_ok : expandLenOk 43 33 6 32 = true := by
  decide +kernel

private theorem giantCont_33_ok :
    slicesChainOk 0 32 none
      (giantSpecs_33.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_33_ok :
    ∃ ts, checkDfs false (listGetD xBps 43 (0, 1)) (listGetD xBps (43 + 1) (0, 1))
      (listGetD yBps 33 (0, 1)) (listGetD yBps (33 + 1) (0, 1))
      (listGetD xInfos 43 []) (listGetD yInfos 33 []) ts = true := by
  refine exists_checkDfs_of_slices 43 33 6 32 giantSpecs_33
    giantLen_33_ok giantCont_33_ok ?_
  intro sp hsp
  simp only [giantSpecs_33, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_33_0_s0_ok
  · exact giantChunk_33_0_s1_ok
  · exact giantChunk_33_0_s2_ok
  · exact giantChunk_33_0_s3_ok
  · exact giantChunk_33_1_s0_ok
  · exact giantChunk_33_1_s1_ok
  · exact giantChunk_33_1_s2_ok

private def giantSpecs_34 : List ChunkSpec := [
  (0, 13, 1919, giantData_34_0_s0, giantMyE_34_0_s0, giantNextE_34_0_s0),
  (13, 4, 715, giantData_34_0_s1, giantMyE_34_0_s1, giantNextE_34_0_s1),
  (17, 2, 2319, giantData_34_0_s2, giantMyE_34_0_s2, giantNextE_34_0_s2),
  (19, 2, 2363, giantData_34_0_s3, giantMyE_34_0_s3, giantNextE_34_0_s3),
  (21, 2, 2319, giantData_34_1_s0, giantMyE_34_1_s0, giantNextE_34_1_s0),
  (23, 2, 3213, giantData_34_1_s1, giantMyE_34_1_s1, giantNextE_34_1_s1),
  (25, 7, 1317, giantData_34_1_s2, giantMyE_34_1_s2, giantNextE_34_1_s2)
]

private theorem giantLen_34_ok : expandLenOk 43 32 6 32 = true := by
  decide +kernel

private theorem giantCont_34_ok :
    slicesChainOk 0 32 none
      (giantSpecs_34.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_34_ok :
    ∃ ts, checkDfs false (listGetD xBps 43 (0, 1)) (listGetD xBps (43 + 1) (0, 1))
      (listGetD yBps 32 (0, 1)) (listGetD yBps (32 + 1) (0, 1))
      (listGetD xInfos 43 []) (listGetD yInfos 32 []) ts = true := by
  refine exists_checkDfs_of_slices 43 32 6 32 giantSpecs_34
    giantLen_34_ok giantCont_34_ok ?_
  intro sp hsp
  simp only [giantSpecs_34, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_34_0_s0_ok
  · exact giantChunk_34_0_s1_ok
  · exact giantChunk_34_0_s2_ok
  · exact giantChunk_34_0_s3_ok
  · exact giantChunk_34_1_s0_ok
  · exact giantChunk_34_1_s1_ok
  · exact giantChunk_34_1_s2_ok

private def giantSpecs_35 : List ChunkSpec := [
  (0, 3, 1217, giantData_35_0_s0, giantMyE_35_0_s0, giantNextE_35_0_s0),
  (3, 1, 2927, giantData_35_0_s1, giantMyE_35_0_s1, giantNextE_35_0_s1),
  (4, 3, 1217, giantData_35_0_s2, giantMyE_35_0_s2, giantNextE_35_0_s2),
  (7, 1, 2541, giantData_35_1_s0, giantMyE_35_1_s0, giantNextE_35_1_s0),
  (8, 3, 774, giantData_35_1_s1, giantMyE_35_1_s1, giantNextE_35_1_s1),
  (11, 2, 1971, giantData_35_1_s2, giantMyE_35_1_s2, giantNextE_35_1_s2),
  (13, 2, 761, giantData_35_1_s3, giantMyE_35_1_s3, giantNextE_35_1_s3),
  (15, 1, 1934, giantData_35_2, giantMyE_35_2, giantNextE_35_2)
]

private theorem giantLen_35_ok : expandLenOk 40 37 6 16 = true := by
  decide +kernel

private theorem giantCont_35_ok :
    slicesChainOk 0 16 none
      (giantSpecs_35.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_35_ok :
    ∃ ts, checkDfs false (listGetD xBps 40 (0, 1)) (listGetD xBps (40 + 1) (0, 1))
      (listGetD yBps 37 (0, 1)) (listGetD yBps (37 + 1) (0, 1))
      (listGetD xInfos 40 []) (listGetD yInfos 37 []) ts = true := by
  refine exists_checkDfs_of_slices 40 37 6 16 giantSpecs_35
    giantLen_35_ok giantCont_35_ok ?_
  intro sp hsp
  simp only [giantSpecs_35, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_35_0_s0_ok
  · exact giantChunk_35_0_s1_ok
  · exact giantChunk_35_0_s2_ok
  · exact giantChunk_35_1_s0_ok
  · exact giantChunk_35_1_s1_ok
  · exact giantChunk_35_1_s2_ok
  · exact giantChunk_35_1_s3_ok
  · exact giantChunk_35_2_ok

private def giantSpecs_36 : List ChunkSpec := [
  (0, 3, 1633, giantData_36_0_s0, giantMyE_36_0_s0, giantNextE_36_0_s0),
  (3, 2, 1589, giantData_36_0_s1, giantMyE_36_0_s1, giantNextE_36_0_s1),
  (5, 2, 1633, giantData_36_0_s2, giantMyE_36_0_s2, giantNextE_36_0_s2),
  (7, 2, 1589, giantData_36_0_s3, giantMyE_36_0_s3, giantNextE_36_0_s3),
  (9, 2, 1633, giantData_36_1_s0, giantMyE_36_1_s0, giantNextE_36_1_s0),
  (11, 2, 1589, giantData_36_1_s1, giantMyE_36_1_s1, giantNextE_36_1_s1),
  (13, 2, 1633, giantData_36_1_s2, giantMyE_36_1_s2, giantNextE_36_1_s2),
  (15, 1, 1589, giantData_36_1_s3, giantMyE_36_1_s3, giantNextE_36_1_s3)
]

private theorem giantLen_36_ok : expandLenOk 41 30 6 16 = true := by
  decide +kernel

private theorem giantCont_36_ok :
    slicesChainOk 0 16 none
      (giantSpecs_36.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_36_ok :
    ∃ ts, checkDfs false (listGetD xBps 41 (0, 1)) (listGetD xBps (41 + 1) (0, 1))
      (listGetD yBps 30 (0, 1)) (listGetD yBps (30 + 1) (0, 1))
      (listGetD xInfos 41 []) (listGetD yInfos 30 []) ts = true := by
  refine exists_checkDfs_of_slices 41 30 6 16 giantSpecs_36
    giantLen_36_ok giantCont_36_ok ?_
  intro sp hsp
  simp only [giantSpecs_36, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_36_0_s0_ok
  · exact giantChunk_36_0_s1_ok
  · exact giantChunk_36_0_s2_ok
  · exact giantChunk_36_0_s3_ok
  · exact giantChunk_36_1_s0_ok
  · exact giantChunk_36_1_s1_ok
  · exact giantChunk_36_1_s2_ok
  · exact giantChunk_36_1_s3_ok

private def giantSpecs_37 : List ChunkSpec := [
  (0, 7, 1106, giantData_37_0_s0, giantMyE_37_0_s0, giantNextE_37_0_s0),
  (7, 7, 2184, giantData_37_0_s1, giantMyE_37_0_s1, giantNextE_37_0_s1),
  (14, 5, 1572, giantData_37_0_s2, giantMyE_37_0_s2, giantNextE_37_0_s2),
  (19, 4, 1615, giantData_37_0_s3, giantMyE_37_0_s3, giantNextE_37_0_s3),
  (23, 4, 857, giantData_37_0_s4, giantMyE_37_0_s4, giantNextE_37_0_s4),
  (27, 4, 1615, giantData_37_1_s0, giantMyE_37_1_s0, giantNextE_37_1_s0),
  (31, 1, 1202, giantData_37_1_s1, giantMyE_37_1_s1, giantNextE_37_1_s1)
]

private theorem giantLen_37_ok : expandLenOk 41 36 6 32 = true := by
  decide +kernel

private theorem giantCont_37_ok :
    slicesChainOk 0 32 none
      (giantSpecs_37.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_37_ok :
    ∃ ts, checkDfs false (listGetD xBps 41 (0, 1)) (listGetD xBps (41 + 1) (0, 1))
      (listGetD yBps 36 (0, 1)) (listGetD yBps (36 + 1) (0, 1))
      (listGetD xInfos 41 []) (listGetD yInfos 36 []) ts = true := by
  refine exists_checkDfs_of_slices 41 36 6 32 giantSpecs_37
    giantLen_37_ok giantCont_37_ok ?_
  intro sp hsp
  simp only [giantSpecs_37, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_37_0_s0_ok
  · exact giantChunk_37_0_s1_ok
  · exact giantChunk_37_0_s2_ok
  · exact giantChunk_37_0_s3_ok
  · exact giantChunk_37_0_s4_ok
  · exact giantChunk_37_1_s0_ok
  · exact giantChunk_37_1_s1_ok

theorem giantCells_ok : ∀ p ∈ giantPairs,
    ∃ ts, checkDfs false (listGetD xBps p.1 (0, 1)) (listGetD xBps (p.1 + 1) (0, 1))
      (listGetD yBps p.2 (0, 1)) (listGetD yBps (p.2 + 1) (0, 1))
      (listGetD xInfos p.1 []) (listGetD yInfos p.2 []) ts = true := by
  intro p hp
  simp only [giantPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl
  · exact giantCell_0_ok
  · exact giantCell_1_ok
  · exact giantCell_2_ok
  · exact giantCell_3_ok
  · exact giantCell_4_ok
  · exact giantCell_5_ok
  · exact giantCell_6_ok
  · exact giantCell_7_ok
  · exact giantCell_8_ok
  · exact giantCell_9_ok
  · exact giantCell_10_ok
  · exact giantCell_11_ok
  · exact giantCell_12_ok
  · exact giantCell_13_ok
  · exact giantCell_14_ok
  · exact giantCell_15_ok
  · exact giantCell_16_ok
  · exact giantCell_17_ok
  · exact giantCell_18_ok
  · exact giantCell_19_ok
  · exact giantCell_20_ok
  · exact giantCell_21_ok
  · exact giantCell_22_ok
  · exact giantCell_23_ok
  · exact giantCell_24_ok
  · exact giantCell_25_ok
  · exact giantCell_26_ok
  · exact giantCell_27_ok
  · exact giantCell_28_ok
  · exact giantCell_29_ok
  · exact giantCell_30_ok
  · exact giantCell_31_ok
  · exact giantCell_32_ok
  · exact giantCell_33_ok
  · exact giantCell_34_ok
  · exact giantCell_35_ok
  · exact giantCell_36_ok
  · exact giantCell_37_ok

end Erdos1062Closure
