/-
Copyright 2026 The Formal Conjectures Authors.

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
public import Erdos1062.Ws43.Erdos1062Closure0
public import Erdos1062.Ws43.Erdos1062Closure1
public import Erdos1062.Ws43.Erdos1062Closure2
public import Erdos1062.Ws43.Erdos1062Closure3
public import Erdos1062.Ws43.Erdos1062Closure4
public import Erdos1062.Ws43.Erdos1062Closure5
public import Erdos1062.Ws43.Erdos1062Closure6
public import Erdos1062.Ws43.Erdos1062Closure7

/-!
# Erdős Problem 1062 — Split Large Small-Shard Closure Cells & Header Index
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

def splitSmallPairs0 : List (Nat × Nat) := [(2, 1), (2, 3), (2, 68), (13, 20), (14, 4), (14, 20), (23, 19), (41, 37), (41, 38), (42, 30), (42, 31), (42, 36), (43, 30), (43, 31), (43, 36), (44, 30), (44, 31), (44, 36), (45, 30), (45, 31), (45, 36), (46, 30), (46, 31), (46, 32), (46, 33), (46, 34), (46, 35), (47, 31), (47, 34), (47, 35), (47, 36)]

private def splitSmallSpecs0_0 : List ChunkSpec := [
  (0, 26, 2122, splitS_6_4_2_s0_data, splitS_6_4_2_s0_myE, splitS_6_4_2_s0_nextE),
  (26, 6, 473, splitS_6_4_2_s1_data, splitS_6_4_2_s1_myE, splitS_6_4_2_s1_nextE)
]

private theorem splitSmallLen0_0_ok : expandLenOkE false 2 1 6 32 = true := by
  decide +kernel

private theorem splitSmallCont0_0_ok :
    slicesChainOk 0 32 none
      (splitSmallSpecs0_0.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_0_ok :
    ∃ ts, checkDfs false (listGetD xBps 2 (0, 1)) (listGetD xBps (2 + 1) (0, 1))
      (listGetD yBps 1 (0, 1)) (listGetD yBps (1 + 1) (0, 1))
      (listGetD xInfos 2 []) (listGetD yInfos 1 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 2 1 6 32 splitSmallSpecs0_0
    splitSmallLen0_0_ok splitSmallCont0_0_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_0, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  · exact splitS_6_4_2_s0_ok
  · exact splitS_6_4_2_s1_ok

private def splitSmallSpecs0_1 : List ChunkSpec := [
  (0, 12, 2168, splitS_1_5_2_s0_data, splitS_1_5_2_s0_myE, splitS_1_5_2_s0_nextE),
  (12, 4, 403, splitS_1_5_2_s1_data, splitS_1_5_2_s1_myE, splitS_1_5_2_s1_nextE)
]

private theorem splitSmallLen0_1_ok : expandLenOkE false 2 3 6 16 = true := by
  decide +kernel

private theorem splitSmallCont0_1_ok :
    slicesChainOk 0 16 none
      (splitSmallSpecs0_1.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_1_ok :
    ∃ ts, checkDfs false (listGetD xBps 2 (0, 1)) (listGetD xBps (2 + 1) (0, 1))
      (listGetD yBps 3 (0, 1)) (listGetD yBps (3 + 1) (0, 1))
      (listGetD xInfos 2 []) (listGetD yInfos 3 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 2 3 6 16 splitSmallSpecs0_1
    splitSmallLen0_1_ok splitSmallCont0_1_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_1, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  · exact splitS_1_5_2_s0_ok
  · exact splitS_1_5_2_s1_ok

private def splitSmallSpecs0_2 : List ChunkSpec := [
  (0, 22, 2154, splitS_6_4_0_s0_data, splitS_6_4_0_s0_myE, splitS_6_4_0_s0_nextE),
  (22, 10, 1146, splitS_6_4_0_s1_data, splitS_6_4_0_s1_myE, splitS_6_4_0_s1_nextE)
]

private theorem splitSmallLen0_2_ok : expandLenOkE false 2 68 6 32 = true := by
  decide +kernel

private theorem splitSmallCont0_2_ok :
    slicesChainOk 0 32 none
      (splitSmallSpecs0_2.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_2_ok :
    ∃ ts, checkDfs false (listGetD xBps 2 (0, 1)) (listGetD xBps (2 + 1) (0, 1))
      (listGetD yBps 68 (0, 1)) (listGetD yBps (68 + 1) (0, 1))
      (listGetD xInfos 2 []) (listGetD yInfos 68 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 2 68 6 32 splitSmallSpecs0_2
    splitSmallLen0_2_ok splitSmallCont0_2_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_2, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  · exact splitS_6_4_0_s0_ok
  · exact splitS_6_4_0_s1_ok

private def splitSmallSpecs0_3 : List ChunkSpec := [
  (0, 12, 2090, splitS_7_4_1_s0_data, splitS_7_4_1_s0_myE, splitS_7_4_1_s0_nextE),
  (12, 4, 1706, splitS_7_4_1_s1_data, splitS_7_4_1_s1_myE, splitS_7_4_1_s1_nextE)
]

private theorem splitSmallLen0_3_ok : expandLenOkE false 13 20 6 16 = true := by
  decide +kernel

private theorem splitSmallCont0_3_ok :
    slicesChainOk 0 16 none
      (splitSmallSpecs0_3.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_3_ok :
    ∃ ts, checkDfs false (listGetD xBps 13 (0, 1)) (listGetD xBps (13 + 1) (0, 1))
      (listGetD yBps 20 (0, 1)) (listGetD yBps (20 + 1) (0, 1))
      (listGetD xInfos 13 []) (listGetD yInfos 20 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 13 20 6 16 splitSmallSpecs0_3
    splitSmallLen0_3_ok splitSmallCont0_3_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_3, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  · exact splitS_7_4_1_s0_ok
  · exact splitS_7_4_1_s1_ok

private def splitSmallSpecs0_4 : List ChunkSpec := [
  (0, 48, 2002, splitS_1_5_0_s0_data, splitS_1_5_0_s0_myE, splitS_1_5_0_s0_nextE),
  (48, 16, 1202, splitS_1_5_0_s1_data, splitS_1_5_0_s1_myE, splitS_1_5_0_s1_nextE)
]

private theorem splitSmallLen0_4_ok : expandLenOkE false 14 4 6 64 = true := by
  decide +kernel

private theorem splitSmallCont0_4_ok :
    slicesChainOk 0 64 none
      (splitSmallSpecs0_4.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_4_ok :
    ∃ ts, checkDfs false (listGetD xBps 14 (0, 1)) (listGetD xBps (14 + 1) (0, 1))
      (listGetD yBps 4 (0, 1)) (listGetD yBps (4 + 1) (0, 1))
      (listGetD xInfos 14 []) (listGetD yInfos 4 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 14 4 6 64 splitSmallSpecs0_4
    splitSmallLen0_4_ok splitSmallCont0_4_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_4, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  · exact splitS_1_5_0_s0_ok
  · exact splitS_1_5_0_s1_ok

private def splitSmallSpecs0_5 : List ChunkSpec := [
  (0, 12, 2139, splitS_4_4_1_s0_data, splitS_4_4_1_s0_myE, splitS_4_4_1_s0_nextE),
  (12, 4, 662, splitS_4_4_1_s1_data, splitS_4_4_1_s1_myE, splitS_4_4_1_s1_nextE)
]

private theorem splitSmallLen0_5_ok : expandLenOkE false 14 20 6 16 = true := by
  decide +kernel

private theorem splitSmallCont0_5_ok :
    slicesChainOk 0 16 none
      (splitSmallSpecs0_5.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_5_ok :
    ∃ ts, checkDfs false (listGetD xBps 14 (0, 1)) (listGetD xBps (14 + 1) (0, 1))
      (listGetD yBps 20 (0, 1)) (listGetD yBps (20 + 1) (0, 1))
      (listGetD xInfos 14 []) (listGetD yInfos 20 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 14 20 6 16 splitSmallSpecs0_5
    splitSmallLen0_5_ok splitSmallCont0_5_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_5, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  · exact splitS_4_4_1_s0_ok
  · exact splitS_4_4_1_s1_ok

private def splitSmallSpecs0_6 : List ChunkSpec := [
  (0, 21, 2088, splitS_1_5_1_s0_data, splitS_1_5_1_s0_myE, splitS_1_5_1_s0_nextE),
  (21, 11, 827, splitS_1_5_1_s1_data, splitS_1_5_1_s1_myE, splitS_1_5_1_s1_nextE)
]

private theorem splitSmallLen0_6_ok : expandLenOkE false 23 19 6 32 = true := by
  decide +kernel

private theorem splitSmallCont0_6_ok :
    slicesChainOk 0 32 none
      (splitSmallSpecs0_6.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_6_ok :
    ∃ ts, checkDfs false (listGetD xBps 23 (0, 1)) (listGetD xBps (23 + 1) (0, 1))
      (listGetD yBps 19 (0, 1)) (listGetD yBps (19 + 1) (0, 1))
      (listGetD xInfos 23 []) (listGetD yInfos 19 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 23 19 6 32 splitSmallSpecs0_6
    splitSmallLen0_6_ok splitSmallCont0_6_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_6, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  · exact splitS_1_5_1_s0_ok
  · exact splitS_1_5_1_s1_ok

private def splitSmallSpecs0_7 : List ChunkSpec := [
  (0, 7, 1608, splitS_0_2_0_s0_data, splitS_0_2_0_s0_myE, splitS_0_2_0_s0_nextE),
  (7, 7, 1508, splitS_0_2_0_s1_data, splitS_0_2_0_s1_myE, splitS_0_2_0_s1_nextE),
  (14, 8, 2189, splitS_0_2_0_s2_data, splitS_0_2_0_s2_myE, splitS_0_2_0_s2_nextE),
  (22, 8, 1645, splitS_0_2_0_s3_data, splitS_0_2_0_s3_myE, splitS_0_2_0_s3_nextE),
  (30, 2, 1363, splitS_0_2_0_s4_data, splitS_0_2_0_s4_myE, splitS_0_2_0_s4_nextE)
]

private theorem splitSmallLen0_7_ok : expandLenOkE false 41 37 6 32 = true := by
  decide +kernel

private theorem splitSmallCont0_7_ok :
    slicesChainOk 0 32 none
      (splitSmallSpecs0_7.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_7_ok :
    ∃ ts, checkDfs false (listGetD xBps 41 (0, 1)) (listGetD xBps (41 + 1) (0, 1))
      (listGetD yBps 37 (0, 1)) (listGetD yBps (37 + 1) (0, 1))
      (listGetD xInfos 41 []) (listGetD yInfos 37 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 41 37 6 32 splitSmallSpecs0_7
    splitSmallLen0_7_ok splitSmallCont0_7_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_7, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl
  · exact splitS_0_2_0_s0_ok
  · exact splitS_0_2_0_s1_ok
  · exact splitS_0_2_0_s2_ok
  · exact splitS_0_2_0_s3_ok
  · exact splitS_0_2_0_s4_ok

private def splitSmallSpecs0_8 : List ChunkSpec := [
  (0, 7, 1296, splitS_6_3_0_s0_data, splitS_6_3_0_s0_myE, splitS_6_3_0_s0_nextE),
  (7, 7, 1332, splitS_6_3_0_s1_data, splitS_6_3_0_s1_myE, splitS_6_3_0_s1_nextE),
  (14, 8, 1967, splitS_6_3_0_s2_data, splitS_6_3_0_s2_myE, splitS_6_3_0_s2_nextE),
  (22, 8, 1553, splitS_6_3_0_s3_data, splitS_6_3_0_s3_myE, splitS_6_3_0_s3_nextE),
  (30, 2, 1361, splitS_6_3_0_s4_data, splitS_6_3_0_s4_myE, splitS_6_3_0_s4_nextE)
]

private theorem splitSmallLen0_8_ok : expandLenOkE false 41 38 6 32 = true := by
  decide +kernel

private theorem splitSmallCont0_8_ok :
    slicesChainOk 0 32 none
      (splitSmallSpecs0_8.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_8_ok :
    ∃ ts, checkDfs false (listGetD xBps 41 (0, 1)) (listGetD xBps (41 + 1) (0, 1))
      (listGetD yBps 38 (0, 1)) (listGetD yBps (38 + 1) (0, 1))
      (listGetD xInfos 41 []) (listGetD yInfos 38 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 41 38 6 32 splitSmallSpecs0_8
    splitSmallLen0_8_ok splitSmallCont0_8_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_8, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl
  · exact splitS_6_3_0_s0_ok
  · exact splitS_6_3_0_s1_ok
  · exact splitS_6_3_0_s2_ok
  · exact splitS_6_3_0_s3_ok
  · exact splitS_6_3_0_s4_ok

private def splitSmallSpecs0_9 : List ChunkSpec := [
  (0, 7, 2105, splitS_3_3_1_s0_data, splitS_3_3_1_s0_myE, splitS_3_3_1_s0_nextE),
  (7, 6, 1825, splitS_3_3_1_s1_data, splitS_3_3_1_s1_myE, splitS_3_3_1_s1_nextE),
  (13, 3, 1310, splitS_3_3_1_s2_data, splitS_3_3_1_s2_myE, splitS_3_3_1_s2_nextE)
]

private theorem splitSmallLen0_9_ok : expandLenOkE false 42 30 6 16 = true := by
  decide +kernel

private theorem splitSmallCont0_9_ok :
    slicesChainOk 0 16 none
      (splitSmallSpecs0_9.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_9_ok :
    ∃ ts, checkDfs false (listGetD xBps 42 (0, 1)) (listGetD xBps (42 + 1) (0, 1))
      (listGetD yBps 30 (0, 1)) (listGetD yBps (30 + 1) (0, 1))
      (listGetD xInfos 42 []) (listGetD yInfos 30 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 42 30 6 16 splitSmallSpecs0_9
    splitSmallLen0_9_ok splitSmallCont0_9_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_9, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl
  · exact splitS_3_3_1_s0_ok
  · exact splitS_3_3_1_s1_ok
  · exact splitS_3_3_1_s2_ok

private def splitSmallSpecs0_10 : List ChunkSpec := [
  (0, 17, 2037, splitS_3_3_0_s0_data, splitS_3_3_0_s0_myE, splitS_3_3_0_s0_nextE),
  (17, 2, 1679, splitS_3_3_0_s1_data, splitS_3_3_0_s1_myE, splitS_3_3_0_s1_nextE),
  (19, 2, 571, splitS_3_3_0_s2_data, splitS_3_3_0_s2_myE, splitS_3_3_0_s2_nextE),
  (21, 2, 1679, splitS_3_3_0_s3_data, splitS_3_3_0_s3_myE, splitS_3_3_0_s3_nextE),
  (23, 9, 1761, splitS_3_3_0_s4_data, splitS_3_3_0_s4_myE, splitS_3_3_0_s4_nextE)
]

private theorem splitSmallLen0_10_ok : expandLenOkE false 42 31 6 32 = true := by
  decide +kernel

private theorem splitSmallCont0_10_ok :
    slicesChainOk 0 32 none
      (splitSmallSpecs0_10.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_10_ok :
    ∃ ts, checkDfs false (listGetD xBps 42 (0, 1)) (listGetD xBps (42 + 1) (0, 1))
      (listGetD yBps 31 (0, 1)) (listGetD yBps (31 + 1) (0, 1))
      (listGetD xInfos 42 []) (listGetD yInfos 31 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 42 31 6 32 splitSmallSpecs0_10
    splitSmallLen0_10_ok splitSmallCont0_10_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_10, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl
  · exact splitS_3_3_0_s0_ok
  · exact splitS_3_3_0_s1_ok
  · exact splitS_3_3_0_s2_ok
  · exact splitS_3_3_0_s3_ok
  · exact splitS_3_3_0_s4_ok

private def splitSmallSpecs0_11 : List ChunkSpec := [
  (0, 9, 2162, splitS_5_4_1_s0_data, splitS_5_4_1_s0_myE, splitS_5_4_1_s0_nextE),
  (9, 6, 1867, splitS_5_4_1_s1_data, splitS_5_4_1_s1_myE, splitS_5_4_1_s1_nextE),
  (15, 1, 362, splitS_5_4_1_s2_data, splitS_5_4_1_s2_myE, splitS_5_4_1_s2_nextE)
]

private theorem splitSmallLen0_11_ok : expandLenOkE false 42 36 6 16 = true := by
  decide +kernel

private theorem splitSmallCont0_11_ok :
    slicesChainOk 0 16 none
      (splitSmallSpecs0_11.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_11_ok :
    ∃ ts, checkDfs false (listGetD xBps 42 (0, 1)) (listGetD xBps (42 + 1) (0, 1))
      (listGetD yBps 36 (0, 1)) (listGetD yBps (36 + 1) (0, 1))
      (listGetD xInfos 42 []) (listGetD yInfos 36 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 42 36 6 16 splitSmallSpecs0_11
    splitSmallLen0_11_ok splitSmallCont0_11_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_11, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl
  · exact splitS_5_4_1_s0_ok
  · exact splitS_5_4_1_s1_ok
  · exact splitS_5_4_1_s2_ok

private def splitSmallSpecs0_12 : List ChunkSpec := [
  (0, 9, 2109, splitS_2_4_1_s0_data, splitS_2_4_1_s0_myE, splitS_2_4_1_s0_nextE),
  (9, 7, 2108, splitS_2_4_1_s1_data, splitS_2_4_1_s1_myE, splitS_2_4_1_s1_nextE)
]

private theorem splitSmallLen0_12_ok : expandLenOkE false 43 30 6 16 = true := by
  decide +kernel

private theorem splitSmallCont0_12_ok :
    slicesChainOk 0 16 none
      (splitSmallSpecs0_12.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_12_ok :
    ∃ ts, checkDfs false (listGetD xBps 43 (0, 1)) (listGetD xBps (43 + 1) (0, 1))
      (listGetD yBps 30 (0, 1)) (listGetD yBps (30 + 1) (0, 1))
      (listGetD xInfos 43 []) (listGetD yInfos 30 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 43 30 6 16 splitSmallSpecs0_12
    splitSmallLen0_12_ok splitSmallCont0_12_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_12, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  · exact splitS_2_4_1_s0_ok
  · exact splitS_2_4_1_s1_ok

private def splitSmallSpecs0_13 : List ChunkSpec := [
  (0, 17, 1949, splitS_1_4_0_s0_data, splitS_1_4_0_s0_myE, splitS_1_4_0_s0_nextE),
  (17, 2, 1189, splitS_1_4_0_s1_data, splitS_1_4_0_s1_myE, splitS_1_4_0_s1_nextE),
  (19, 2, 1167, splitS_1_4_0_s2_data, splitS_1_4_0_s2_myE, splitS_1_4_0_s2_nextE),
  (21, 2, 1189, splitS_1_4_0_s3_data, splitS_1_4_0_s3_myE, splitS_1_4_0_s3_nextE),
  (23, 9, 2139, splitS_1_4_0_s4_data, splitS_1_4_0_s4_myE, splitS_1_4_0_s4_nextE)
]

private theorem splitSmallLen0_13_ok : expandLenOkE false 43 31 6 32 = true := by
  decide +kernel

private theorem splitSmallCont0_13_ok :
    slicesChainOk 0 32 none
      (splitSmallSpecs0_13.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_13_ok :
    ∃ ts, checkDfs false (listGetD xBps 43 (0, 1)) (listGetD xBps (43 + 1) (0, 1))
      (listGetD yBps 31 (0, 1)) (listGetD yBps (31 + 1) (0, 1))
      (listGetD xInfos 43 []) (listGetD yInfos 31 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 43 31 6 32 splitSmallSpecs0_13
    splitSmallLen0_13_ok splitSmallCont0_13_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_13, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl
  · exact splitS_1_4_0_s0_ok
  · exact splitS_1_4_0_s1_ok
  · exact splitS_1_4_0_s2_ok
  · exact splitS_1_4_0_s3_ok
  · exact splitS_1_4_0_s4_ok

private def splitSmallSpecs0_14 : List ChunkSpec := [
  (0, 13, 1919, splitS_2_4_2_s0_data, splitS_2_4_2_s0_myE, splitS_2_4_2_s0_nextE),
  (13, 3, 715, splitS_2_4_2_s1_data, splitS_2_4_2_s1_myE, splitS_2_4_2_s1_nextE)
]

private theorem splitSmallLen0_14_ok : expandLenOkE false 43 36 6 16 = true := by
  decide +kernel

private theorem splitSmallCont0_14_ok :
    slicesChainOk 0 16 none
      (splitSmallSpecs0_14.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_14_ok :
    ∃ ts, checkDfs false (listGetD xBps 43 (0, 1)) (listGetD xBps (43 + 1) (0, 1))
      (listGetD yBps 36 (0, 1)) (listGetD yBps (36 + 1) (0, 1))
      (listGetD xInfos 43 []) (listGetD yInfos 36 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 43 36 6 16 splitSmallSpecs0_14
    splitSmallLen0_14_ok splitSmallCont0_14_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_14, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  · exact splitS_2_4_2_s0_ok
  · exact splitS_2_4_2_s1_ok

private def splitSmallSpecs0_15 : List ChunkSpec := [
  (0, 9, 2149, splitS_4_4_0_s0_data, splitS_4_4_0_s0_myE, splitS_4_4_0_s0_nextE),
  (9, 7, 2148, splitS_4_4_0_s1_data, splitS_4_4_0_s1_myE, splitS_4_4_0_s1_nextE)
]

private theorem splitSmallLen0_15_ok : expandLenOkE false 44 30 6 16 = true := by
  decide +kernel

private theorem splitSmallCont0_15_ok :
    slicesChainOk 0 16 none
      (splitSmallSpecs0_15.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_15_ok :
    ∃ ts, checkDfs false (listGetD xBps 44 (0, 1)) (listGetD xBps (44 + 1) (0, 1))
      (listGetD yBps 30 (0, 1)) (listGetD yBps (30 + 1) (0, 1))
      (listGetD xInfos 44 []) (listGetD yInfos 30 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 44 30 6 16 splitSmallSpecs0_15
    splitSmallLen0_15_ok splitSmallCont0_15_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_15, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  · exact splitS_4_4_0_s0_ok
  · exact splitS_4_4_0_s1_ok

private def splitSmallSpecs0_16 : List ChunkSpec := [
  (0, 17, 2029, splitS_7_3_0_s0_data, splitS_7_3_0_s0_myE, splitS_7_3_0_s0_nextE),
  (17, 2, 1199, splitS_7_3_0_s1_data, splitS_7_3_0_s1_myE, splitS_7_3_0_s1_nextE),
  (19, 2, 1177, splitS_7_3_0_s2_data, splitS_7_3_0_s2_myE, splitS_7_3_0_s2_nextE),
  (21, 2, 1199, splitS_7_3_0_s3_data, splitS_7_3_0_s3_myE, splitS_7_3_0_s3_nextE),
  (23, 9, 2189, splitS_7_3_0_s4_data, splitS_7_3_0_s4_myE, splitS_7_3_0_s4_nextE)
]

private theorem splitSmallLen0_16_ok : expandLenOkE false 44 31 6 32 = true := by
  decide +kernel

private theorem splitSmallCont0_16_ok :
    slicesChainOk 0 32 none
      (splitSmallSpecs0_16.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_16_ok :
    ∃ ts, checkDfs false (listGetD xBps 44 (0, 1)) (listGetD xBps (44 + 1) (0, 1))
      (listGetD yBps 31 (0, 1)) (listGetD yBps (31 + 1) (0, 1))
      (listGetD xInfos 44 []) (listGetD yInfos 31 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 44 31 6 32 splitSmallSpecs0_16
    splitSmallLen0_16_ok splitSmallCont0_16_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_16, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl
  · exact splitS_7_3_0_s0_ok
  · exact splitS_7_3_0_s1_ok
  · exact splitS_7_3_0_s2_ok
  · exact splitS_7_3_0_s3_ok
  · exact splitS_7_3_0_s4_ok

private def splitSmallSpecs0_17 : List ChunkSpec := [
  (0, 13, 1931, splitS_7_4_2_s0_data, splitS_7_4_2_s0_myE, splitS_7_4_2_s0_nextE),
  (13, 3, 719, splitS_7_4_2_s1_data, splitS_7_4_2_s1_myE, splitS_7_4_2_s1_nextE)
]

private theorem splitSmallLen0_17_ok : expandLenOkE false 44 36 6 16 = true := by
  decide +kernel

private theorem splitSmallCont0_17_ok :
    slicesChainOk 0 16 none
      (splitSmallSpecs0_17.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_17_ok :
    ∃ ts, checkDfs false (listGetD xBps 44 (0, 1)) (listGetD xBps (44 + 1) (0, 1))
      (listGetD yBps 36 (0, 1)) (listGetD yBps (36 + 1) (0, 1))
      (listGetD xInfos 44 []) (listGetD yInfos 36 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 44 36 6 16 splitSmallSpecs0_17
    splitSmallLen0_17_ok splitSmallCont0_17_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_17, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  · exact splitS_7_4_2_s0_ok
  · exact splitS_7_4_2_s1_ok

private def splitSmallSpecs0_18 : List ChunkSpec := [
  (0, 4, 2149, splitS_3_4_0_s0_data, splitS_3_4_0_s0_myE, splitS_3_4_0_s0_nextE),
  (4, 4, 2149, splitS_3_4_0_s1_data, splitS_3_4_0_s1_myE, splitS_3_4_0_s1_nextE)
]

private theorem splitSmallLen0_18_ok : expandLenOkE false 45 30 6 8 = true := by
  decide +kernel

private theorem splitSmallCont0_18_ok :
    slicesChainOk 0 8 none
      (splitSmallSpecs0_18.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_18_ok :
    ∃ ts, checkDfs false (listGetD xBps 45 (0, 1)) (listGetD xBps (45 + 1) (0, 1))
      (listGetD yBps 30 (0, 1)) (listGetD yBps (30 + 1) (0, 1))
      (listGetD xInfos 45 []) (listGetD yInfos 30 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 45 30 6 8 splitSmallSpecs0_18
    splitSmallLen0_18_ok splitSmallCont0_18_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_18, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  · exact splitS_3_4_0_s0_ok
  · exact splitS_3_4_0_s1_ok

private def splitSmallSpecs0_19 : List ChunkSpec := [
  (0, 8, 2033, splitS_2_3_0_s0_data, splitS_2_3_0_s0_myE, splitS_2_3_0_s0_nextE),
  (8, 1, 1199, splitS_2_3_0_s1_data, splitS_2_3_0_s1_myE, splitS_2_3_0_s1_nextE),
  (9, 1, 1177, splitS_2_3_0_s2_data, splitS_2_3_0_s2_myE, splitS_2_3_0_s2_nextE),
  (10, 1, 1199, splitS_2_3_0_s3_data, splitS_2_3_0_s3_myE, splitS_2_3_0_s3_nextE),
  (11, 5, 2193, splitS_2_3_0_s4_data, splitS_2_3_0_s4_myE, splitS_2_3_0_s4_nextE)
]

private theorem splitSmallLen0_19_ok : expandLenOkE false 45 31 6 16 = true := by
  decide +kernel

private theorem splitSmallCont0_19_ok :
    slicesChainOk 0 16 none
      (splitSmallSpecs0_19.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_19_ok :
    ∃ ts, checkDfs false (listGetD xBps 45 (0, 1)) (listGetD xBps (45 + 1) (0, 1))
      (listGetD yBps 31 (0, 1)) (listGetD yBps (31 + 1) (0, 1))
      (listGetD xInfos 45 []) (listGetD yInfos 31 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 45 31 6 16 splitSmallSpecs0_19
    splitSmallLen0_19_ok splitSmallCont0_19_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_19, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl
  · exact splitS_2_3_0_s0_ok
  · exact splitS_2_3_0_s1_ok
  · exact splitS_2_3_0_s2_ok
  · exact splitS_2_3_0_s3_ok
  · exact splitS_2_3_0_s4_ok

private def splitSmallSpecs0_20 : List ChunkSpec := [
  (0, 6, 2039, splitS_6_4_1_s0_data, splitS_6_4_1_s0_myE, splitS_6_4_1_s0_nextE),
  (6, 2, 827, splitS_6_4_1_s1_data, splitS_6_4_1_s1_myE, splitS_6_4_1_s1_nextE)
]

private theorem splitSmallLen0_20_ok : expandLenOkE false 45 36 6 8 = true := by
  decide +kernel

private theorem splitSmallCont0_20_ok :
    slicesChainOk 0 8 none
      (splitSmallSpecs0_20.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_20_ok :
    ∃ ts, checkDfs false (listGetD xBps 45 (0, 1)) (listGetD xBps (45 + 1) (0, 1))
      (listGetD yBps 36 (0, 1)) (listGetD yBps (36 + 1) (0, 1))
      (listGetD xInfos 45 []) (listGetD yInfos 36 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 45 36 6 8 splitSmallSpecs0_20
    splitSmallLen0_20_ok splitSmallCont0_20_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_20, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  · exact splitS_6_4_1_s0_ok
  · exact splitS_6_4_1_s1_ok

private def splitSmallSpecs0_21 : List ChunkSpec := [
  (0, 1, 1162, splitS_0_3_1_s0_data, splitS_0_3_1_s0_myE, splitS_0_3_1_s0_nextE),
  (1, 1, 1135, splitS_0_3_1_s1_data, splitS_0_3_1_s1_myE, splitS_0_3_1_s1_nextE),
  (2, 1, 1169, splitS_0_3_1_s2_data, splitS_0_3_1_s2_myE, splitS_0_3_1_s2_nextE),
  (3, 1, 1135, splitS_0_3_1_s3_data, splitS_0_3_1_s3_myE, splitS_0_3_1_s3_nextE)
]

private theorem splitSmallLen0_21_ok : expandLenOkE false 46 30 6 4 = true := by
  decide +kernel

private theorem splitSmallCont0_21_ok :
    slicesChainOk 0 4 none
      (splitSmallSpecs0_21.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_21_ok :
    ∃ ts, checkDfs false (listGetD xBps 46 (0, 1)) (listGetD xBps (46 + 1) (0, 1))
      (listGetD yBps 30 (0, 1)) (listGetD yBps (30 + 1) (0, 1))
      (listGetD xInfos 46 []) (listGetD yInfos 30 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 46 30 6 4 splitSmallSpecs0_21
    splitSmallLen0_21_ok splitSmallCont0_21_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_21, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl
  · exact splitS_0_3_1_s0_ok
  · exact splitS_0_3_1_s1_ok
  · exact splitS_0_3_1_s2_ok
  · exact splitS_0_3_1_s3_ok

private def splitSmallSpecs0_22 : List ChunkSpec := [
  (0, 2, 1721, splitS_6_2_0_s0_data, splitS_6_2_0_s0_myE, splitS_6_2_0_s0_nextE),
  (2, 2, 1161, splitS_6_2_0_s1_data, splitS_6_2_0_s1_myE, splitS_6_2_0_s1_nextE),
  (4, 1, 2509, splitS_6_2_0_s2_data, splitS_6_2_0_s2_myE, splitS_6_2_0_s2_nextE),
  (5, 1, 2593, splitS_6_2_0_s3_data, splitS_6_2_0_s3_myE, splitS_6_2_0_s3_nextE),
  (6, 2, 1157, splitS_6_2_0_s4_data, splitS_6_2_0_s4_myE, splitS_6_2_0_s4_nextE)
]

private theorem splitSmallLen0_22_ok : expandLenOkE false 46 31 6 8 = true := by
  decide +kernel

private theorem splitSmallCont0_22_ok :
    slicesChainOk 0 8 none
      (splitSmallSpecs0_22.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_22_ok :
    ∃ ts, checkDfs false (listGetD xBps 46 (0, 1)) (listGetD xBps (46 + 1) (0, 1))
      (listGetD yBps 31 (0, 1)) (listGetD yBps (31 + 1) (0, 1))
      (listGetD xInfos 46 []) (listGetD yInfos 31 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 46 31 6 8 splitSmallSpecs0_22
    splitSmallLen0_22_ok splitSmallCont0_22_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_22, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl
  · exact splitS_6_2_0_s0_ok
  · exact splitS_6_2_0_s1_ok
  · exact splitS_6_2_0_s2_ok
  · exact splitS_6_2_0_s3_ok
  · exact splitS_6_2_0_s4_ok

private def splitSmallSpecs0_23 : List ChunkSpec := [
  (0, 4, 1277, splitS_2_4_0_s0_data, splitS_2_4_0_s0_myE, splitS_2_4_0_s0_nextE),
  (4, 1, 2373, splitS_2_4_0_s1_data, splitS_2_4_0_s1_myE, splitS_2_4_0_s1_nextE),
  (5, 1, 2417, splitS_2_4_0_s2_data, splitS_2_4_0_s2_myE, splitS_2_4_0_s2_nextE),
  (6, 2, 639, splitS_2_4_0_s3_data, splitS_2_4_0_s3_myE, splitS_2_4_0_s3_nextE)
]

private theorem splitSmallLen0_23_ok : expandLenOkE false 46 32 6 8 = true := by
  decide +kernel

private theorem splitSmallCont0_23_ok :
    slicesChainOk 0 8 none
      (splitSmallSpecs0_23.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_23_ok :
    ∃ ts, checkDfs false (listGetD xBps 46 (0, 1)) (listGetD xBps (46 + 1) (0, 1))
      (listGetD yBps 32 (0, 1)) (listGetD yBps (32 + 1) (0, 1))
      (listGetD xInfos 46 []) (listGetD yInfos 32 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 46 32 6 8 splitSmallSpecs0_23
    splitSmallLen0_23_ok splitSmallCont0_23_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_23, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl
  · exact splitS_2_4_0_s0_ok
  · exact splitS_2_4_0_s1_ok
  · exact splitS_2_4_0_s2_ok
  · exact splitS_2_4_0_s3_ok

private def splitSmallSpecs0_24 : List ChunkSpec := [
  (0, 4, 1245, splitS_7_4_0_s0_data, splitS_7_4_0_s0_myE, splitS_7_4_0_s0_nextE),
  (4, 1, 2349, splitS_7_4_0_s1_data, splitS_7_4_0_s1_myE, splitS_7_4_0_s1_nextE),
  (5, 1, 2393, splitS_7_4_0_s2_data, splitS_7_4_0_s2_myE, splitS_7_4_0_s2_nextE),
  (6, 2, 623, splitS_7_4_0_s3_data, splitS_7_4_0_s3_myE, splitS_7_4_0_s3_nextE)
]

private theorem splitSmallLen0_24_ok : expandLenOkE false 46 33 6 8 = true := by
  decide +kernel

private theorem splitSmallCont0_24_ok :
    slicesChainOk 0 8 none
      (splitSmallSpecs0_24.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_24_ok :
    ∃ ts, checkDfs false (listGetD xBps 46 (0, 1)) (listGetD xBps (46 + 1) (0, 1))
      (listGetD yBps 33 (0, 1)) (listGetD yBps (33 + 1) (0, 1))
      (listGetD xInfos 46 []) (listGetD yInfos 33 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 46 33 6 8 splitSmallSpecs0_24
    splitSmallLen0_24_ok splitSmallCont0_24_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_24, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl
  · exact splitS_7_4_0_s0_ok
  · exact splitS_7_4_0_s1_ok
  · exact splitS_7_4_0_s2_ok
  · exact splitS_7_4_0_s3_ok

private def splitSmallSpecs0_25 : List ChunkSpec := [
  (0, 4, 1213, splitS_6_3_1_s0_data, splitS_6_3_1_s0_myE, splitS_6_3_1_s0_nextE),
  (4, 1, 2325, splitS_6_3_1_s1_data, splitS_6_3_1_s1_myE, splitS_6_3_1_s1_nextE),
  (5, 1, 2395, splitS_6_3_1_s2_data, splitS_6_3_1_s2_myE, splitS_6_3_1_s2_nextE),
  (6, 2, 607, splitS_6_3_1_s3_data, splitS_6_3_1_s3_myE, splitS_6_3_1_s3_nextE)
]

private theorem splitSmallLen0_25_ok : expandLenOkE false 46 34 6 8 = true := by
  decide +kernel

private theorem splitSmallCont0_25_ok :
    slicesChainOk 0 8 none
      (splitSmallSpecs0_25.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_25_ok :
    ∃ ts, checkDfs false (listGetD xBps 46 (0, 1)) (listGetD xBps (46 + 1) (0, 1))
      (listGetD yBps 34 (0, 1)) (listGetD yBps (34 + 1) (0, 1))
      (listGetD xInfos 46 []) (listGetD yInfos 34 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 46 34 6 8 splitSmallSpecs0_25
    splitSmallLen0_25_ok splitSmallCont0_25_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_25, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl
  · exact splitS_6_3_1_s0_ok
  · exact splitS_6_3_1_s1_ok
  · exact splitS_6_3_1_s2_ok
  · exact splitS_6_3_1_s3_ok

private def splitSmallSpecs0_26 : List ChunkSpec := [
  (0, 4, 1213, splitS_1_4_1_s0_data, splitS_1_4_1_s0_myE, splitS_1_4_1_s0_nextE),
  (4, 1, 2325, splitS_1_4_1_s1_data, splitS_1_4_1_s1_myE, splitS_1_4_1_s1_nextE),
  (5, 1, 2395, splitS_1_4_1_s2_data, splitS_1_4_1_s2_myE, splitS_1_4_1_s2_nextE),
  (6, 2, 607, splitS_1_4_1_s3_data, splitS_1_4_1_s3_myE, splitS_1_4_1_s3_nextE)
]

private theorem splitSmallLen0_26_ok : expandLenOkE false 46 35 6 8 = true := by
  decide +kernel

private theorem splitSmallCont0_26_ok :
    slicesChainOk 0 8 none
      (splitSmallSpecs0_26.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_26_ok :
    ∃ ts, checkDfs false (listGetD xBps 46 (0, 1)) (listGetD xBps (46 + 1) (0, 1))
      (listGetD yBps 35 (0, 1)) (listGetD yBps (35 + 1) (0, 1))
      (listGetD xInfos 46 []) (listGetD yInfos 35 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 46 35 6 8 splitSmallSpecs0_26
    splitSmallLen0_26_ok splitSmallCont0_26_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_26, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl
  · exact splitS_1_4_1_s0_ok
  · exact splitS_1_4_1_s1_ok
  · exact splitS_1_4_1_s2_ok
  · exact splitS_1_4_1_s3_ok

private def splitSmallSpecs0_27 : List ChunkSpec := [
  (0, 1, 1105, splitS_4_3_1_s0_data, splitS_4_3_1_s0_myE, splitS_4_3_1_s0_nextE),
  (1, 1, 1505, splitS_4_3_1_s1_data, splitS_4_3_1_s1_myE, splitS_4_3_1_s1_nextE),
  (2, 1, 1117, splitS_4_3_1_s2_data, splitS_4_3_1_s2_myE, splitS_4_3_1_s2_nextE),
  (3, 1, 1495, splitS_4_3_1_s3_data, splitS_4_3_1_s3_myE, splitS_4_3_1_s3_nextE)
]

private theorem splitSmallLen0_27_ok : expandLenOkE false 47 31 6 4 = true := by
  decide +kernel

private theorem splitSmallCont0_27_ok :
    slicesChainOk 0 4 none
      (splitSmallSpecs0_27.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_27_ok :
    ∃ ts, checkDfs false (listGetD xBps 47 (0, 1)) (listGetD xBps (47 + 1) (0, 1))
      (listGetD yBps 31 (0, 1)) (listGetD yBps (31 + 1) (0, 1))
      (listGetD xInfos 47 []) (listGetD yInfos 31 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 47 31 6 4 splitSmallSpecs0_27
    splitSmallLen0_27_ok splitSmallCont0_27_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_27, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl
  · exact splitS_4_3_1_s0_ok
  · exact splitS_4_3_1_s1_ok
  · exact splitS_4_3_1_s2_ok
  · exact splitS_4_3_1_s3_ok

private def splitSmallSpecs0_28 : List ChunkSpec := [
  (0, 1, 4235, splitS_7_2_0_s0_data, splitS_7_2_0_s0_myE, splitS_7_2_0_s0_nextE),
  (1, 1, 3647, splitS_7_2_0_s1_data, splitS_7_2_0_s1_myE, splitS_7_2_0_s1_nextE),
  (2, 2, 509, splitS_7_2_0_s2_data, splitS_7_2_0_s2_myE, splitS_7_2_0_s2_nextE)
]

private theorem splitSmallLen0_28_ok : expandLenOkE false 47 34 6 4 = true := by
  decide +kernel

private theorem splitSmallCont0_28_ok :
    slicesChainOk 0 4 none
      (splitSmallSpecs0_28.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_28_ok :
    ∃ ts, checkDfs false (listGetD xBps 47 (0, 1)) (listGetD xBps (47 + 1) (0, 1))
      (listGetD yBps 34 (0, 1)) (listGetD yBps (34 + 1) (0, 1))
      (listGetD xInfos 47 []) (listGetD yInfos 34 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 47 34 6 4 splitSmallSpecs0_28
    splitSmallLen0_28_ok splitSmallCont0_28_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_28, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl
  · exact splitS_7_2_0_s0_ok
  · exact splitS_7_2_0_s1_ok
  · exact splitS_7_2_0_s2_ok

private def splitSmallSpecs0_29 : List ChunkSpec := [
  (0, 1, 4235, splitS_5_3_0_s0_data, splitS_5_3_0_s0_myE, splitS_5_3_0_s0_nextE),
  (1, 1, 3647, splitS_5_3_0_s1_data, splitS_5_3_0_s1_myE, splitS_5_3_0_s1_nextE),
  (2, 2, 509, splitS_5_3_0_s2_data, splitS_5_3_0_s2_myE, splitS_5_3_0_s2_nextE)
]

private theorem splitSmallLen0_29_ok : expandLenOkE false 47 35 6 4 = true := by
  decide +kernel

private theorem splitSmallCont0_29_ok :
    slicesChainOk 0 4 none
      (splitSmallSpecs0_29.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_29_ok :
    ∃ ts, checkDfs false (listGetD xBps 47 (0, 1)) (listGetD xBps (47 + 1) (0, 1))
      (listGetD yBps 35 (0, 1)) (listGetD yBps (35 + 1) (0, 1))
      (listGetD xInfos 47 []) (listGetD yInfos 35 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 47 35 6 4 splitSmallSpecs0_29
    splitSmallLen0_29_ok splitSmallCont0_29_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_29, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl
  · exact splitS_5_3_0_s0_ok
  · exact splitS_5_3_0_s1_ok
  · exact splitS_5_3_0_s2_ok

private def splitSmallSpecs0_30 : List ChunkSpec := [
  (0, 6, 2089, splitS_3_4_1_s0_data, splitS_3_4_1_s0_myE, splitS_3_4_1_s0_nextE),
  (6, 2, 1073, splitS_3_4_1_s1_data, splitS_3_4_1_s1_myE, splitS_3_4_1_s1_nextE)
]

private theorem splitSmallLen0_30_ok : expandLenOkE false 47 36 6 8 = true := by
  decide +kernel

private theorem splitSmallCont0_30_ok :
    slicesChainOk 0 8 none
      (splitSmallSpecs0_30.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell0_30_ok :
    ∃ ts, checkDfs false (listGetD xBps 47 (0, 1)) (listGetD xBps (47 + 1) (0, 1))
      (listGetD yBps 36 (0, 1)) (listGetD yBps (36 + 1) (0, 1))
      (listGetD xInfos 47 []) (listGetD yInfos 36 []) ts = true := by
  refine exists_checkDfs_of_slices_eps false 47 36 6 8 splitSmallSpecs0_30
    splitSmallLen0_30_ok splitSmallCont0_30_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs0_30, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  · exact splitS_3_4_1_s0_ok
  · exact splitS_3_4_1_s1_ok

theorem splitSmall0_ok : ∀ p ∈ splitSmallPairs0,
    ∃ ts, checkDfs false (listGetD xBps p.1 (0, 1)) (listGetD xBps (p.1 + 1) (0, 1))
      (listGetD yBps p.2 (0, 1)) (listGetD yBps (p.2 + 1) (0, 1))
      (listGetD xInfos p.1 []) (listGetD yInfos p.2 []) ts = true := by
  intro p hp
  simp only [splitSmallPairs0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact splitSmallCell0_0_ok
  · exact splitSmallCell0_1_ok
  · exact splitSmallCell0_2_ok
  · exact splitSmallCell0_3_ok
  · exact splitSmallCell0_4_ok
  · exact splitSmallCell0_5_ok
  · exact splitSmallCell0_6_ok
  · exact splitSmallCell0_7_ok
  · exact splitSmallCell0_8_ok
  · exact splitSmallCell0_9_ok
  · exact splitSmallCell0_10_ok
  · exact splitSmallCell0_11_ok
  · exact splitSmallCell0_12_ok
  · exact splitSmallCell0_13_ok
  · exact splitSmallCell0_14_ok
  · exact splitSmallCell0_15_ok
  · exact splitSmallCell0_16_ok
  · exact splitSmallCell0_17_ok
  · exact splitSmallCell0_18_ok
  · exact splitSmallCell0_19_ok
  · exact splitSmallCell0_20_ok
  · exact splitSmallCell0_21_ok
  · exact splitSmallCell0_22_ok
  · exact splitSmallCell0_23_ok
  · exact splitSmallCell0_24_ok
  · exact splitSmallCell0_25_ok
  · exact splitSmallCell0_26_ok
  · exact splitSmallCell0_27_ok
  · exact splitSmallCell0_28_ok
  · exact splitSmallCell0_29_ok
  · exact splitSmallCell0_30_ok

def splitSmallPairs1 : List (Nat × Nat) := [(47, 30), (47, 31), (47, 32), (47, 33), (47, 34), (47, 35)]

private def splitSmallSpecs1_0 : List ChunkSpec := [
  (0, 3, 1693, splitS_3_4_2_s0_data, splitS_3_4_2_s0_myE, splitS_3_4_2_s0_nextE),
  (3, 1, 553, splitS_3_4_2_s1_data, splitS_3_4_2_s1_myE, splitS_3_4_2_s1_nextE)
]

private theorem splitSmallLen1_0_ok : expandLenOkE true 47 30 6 4 = true := by
  decide +kernel

private theorem splitSmallCont1_0_ok :
    slicesChainOk 0 4 none
      (splitSmallSpecs1_0.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell1_0_ok :
    ∃ ts, checkDfs true (listGetD xBps 47 (0, 1)) (listGetD xBps (47 + 1) (0, 1))
      (listGetD yBps 30 (0, 1)) (listGetD yBps (30 + 1) (0, 1))
      (listGetD xInfos 47 []) (listGetD yInfos 30 []) ts = true := by
  refine exists_checkDfs_of_slices_eps true 47 30 6 4 splitSmallSpecs1_0
    splitSmallLen1_0_ok splitSmallCont1_0_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs1_0, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  · exact splitS_3_4_2_s0_ok
  · exact splitS_3_4_2_s1_ok

private def splitSmallSpecs1_1 : List ChunkSpec := [
  (0, 2, 1760, splitS_0_3_0_s0_data, splitS_0_3_0_s0_myE, splitS_0_3_0_s0_nextE),
  (2, 3, 1777, splitS_0_3_0_s1_data, splitS_0_3_0_s1_myE, splitS_0_3_0_s1_nextE),
  (5, 1, 1119, splitS_0_3_0_s2_data, splitS_0_3_0_s2_myE, splitS_0_3_0_s2_nextE),
  (6, 1, 1153, splitS_0_3_0_s3_data, splitS_0_3_0_s3_myE, splitS_0_3_0_s3_nextE),
  (7, 1, 1115, splitS_0_3_0_s4_data, splitS_0_3_0_s4_myE, splitS_0_3_0_s4_nextE)
]

private theorem splitSmallLen1_1_ok : expandLenOkE true 47 31 6 8 = true := by
  decide +kernel

private theorem splitSmallCont1_1_ok :
    slicesChainOk 0 8 none
      (splitSmallSpecs1_1.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell1_1_ok :
    ∃ ts, checkDfs true (listGetD xBps 47 (0, 1)) (listGetD xBps (47 + 1) (0, 1))
      (listGetD yBps 31 (0, 1)) (listGetD yBps (31 + 1) (0, 1))
      (listGetD xInfos 47 []) (listGetD yInfos 31 []) ts = true := by
  refine exists_checkDfs_of_slices_eps true 47 31 6 8 splitSmallSpecs1_1
    splitSmallLen1_1_ok splitSmallCont1_1_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs1_1, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl
  · exact splitS_0_3_0_s0_ok
  · exact splitS_0_3_0_s1_ok
  · exact splitS_0_3_0_s2_ok
  · exact splitS_0_3_0_s3_ok
  · exact splitS_0_3_0_s4_ok

private def splitSmallSpecs1_2 : List ChunkSpec := [
  (0, 2, 1665, splitS_4_3_0_s0_data, splitS_4_3_0_s0_myE, splitS_4_3_0_s0_nextE),
  (2, 2, 1105, splitS_4_3_0_s1_data, splitS_4_3_0_s1_myE, splitS_4_3_0_s1_nextE),
  (4, 1, 1125, splitS_4_3_0_s2_data, splitS_4_3_0_s2_myE, splitS_4_3_0_s2_nextE),
  (5, 2, 2191, splitS_4_3_0_s3_data, splitS_4_3_0_s3_myE, splitS_4_3_0_s3_nextE),
  (7, 1, 1075, splitS_4_3_0_s4_data, splitS_4_3_0_s4_myE, splitS_4_3_0_s4_nextE)
]

private theorem splitSmallLen1_2_ok : expandLenOkE true 47 32 6 8 = true := by
  decide +kernel

private theorem splitSmallCont1_2_ok :
    slicesChainOk 0 8 none
      (splitSmallSpecs1_2.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell1_2_ok :
    ∃ ts, checkDfs true (listGetD xBps 47 (0, 1)) (listGetD xBps (47 + 1) (0, 1))
      (listGetD yBps 32 (0, 1)) (listGetD yBps (32 + 1) (0, 1))
      (listGetD xInfos 47 []) (listGetD yInfos 32 []) ts = true := by
  refine exists_checkDfs_of_slices_eps true 47 32 6 8 splitSmallSpecs1_2
    splitSmallLen1_2_ok splitSmallCont1_2_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs1_2, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl
  · exact splitS_4_3_0_s0_ok
  · exact splitS_4_3_0_s1_ok
  · exact splitS_4_3_0_s2_ok
  · exact splitS_4_3_0_s3_ok
  · exact splitS_4_3_0_s4_ok

private def splitSmallSpecs1_3 : List ChunkSpec := [
  (0, 2, 1665, splitS_5_4_0_s0_data, splitS_5_4_0_s0_myE, splitS_5_4_0_s0_nextE),
  (2, 2, 1105, splitS_5_4_0_s1_data, splitS_5_4_0_s1_myE, splitS_5_4_0_s1_nextE),
  (4, 1, 1125, splitS_5_4_0_s2_data, splitS_5_4_0_s2_myE, splitS_5_4_0_s2_nextE),
  (5, 2, 2191, splitS_5_4_0_s3_data, splitS_5_4_0_s3_myE, splitS_5_4_0_s3_nextE),
  (7, 1, 1075, splitS_5_4_0_s4_data, splitS_5_4_0_s4_myE, splitS_5_4_0_s4_nextE)
]

private theorem splitSmallLen1_3_ok : expandLenOkE true 47 33 6 8 = true := by
  decide +kernel

private theorem splitSmallCont1_3_ok :
    slicesChainOk 0 8 none
      (splitSmallSpecs1_3.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell1_3_ok :
    ∃ ts, checkDfs true (listGetD xBps 47 (0, 1)) (listGetD xBps (47 + 1) (0, 1))
      (listGetD yBps 33 (0, 1)) (listGetD yBps (33 + 1) (0, 1))
      (listGetD xInfos 47 []) (listGetD yInfos 33 []) ts = true := by
  refine exists_checkDfs_of_slices_eps true 47 33 6 8 splitSmallSpecs1_3
    splitSmallLen1_3_ok splitSmallCont1_3_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs1_3, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl
  · exact splitS_5_4_0_s0_ok
  · exact splitS_5_4_0_s1_ok
  · exact splitS_5_4_0_s2_ok
  · exact splitS_5_4_0_s3_ok
  · exact splitS_5_4_0_s4_ok

private def splitSmallSpecs1_4 : List ChunkSpec := [
  (0, 6, 2089, splitS_5_5_0_s0_data, splitS_5_5_0_s0_myE, splitS_5_5_0_s0_nextE),
  (6, 2, 1073, splitS_5_5_0_s1_data, splitS_5_5_0_s1_myE, splitS_5_5_0_s1_nextE)
]

private theorem splitSmallLen1_4_ok : expandLenOkE true 47 34 6 8 = true := by
  decide +kernel

private theorem splitSmallCont1_4_ok :
    slicesChainOk 0 8 none
      (splitSmallSpecs1_4.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell1_4_ok :
    ∃ ts, checkDfs true (listGetD xBps 47 (0, 1)) (listGetD xBps (47 + 1) (0, 1))
      (listGetD yBps 34 (0, 1)) (listGetD yBps (34 + 1) (0, 1))
      (listGetD xInfos 47 []) (listGetD yInfos 34 []) ts = true := by
  refine exists_checkDfs_of_slices_eps true 47 34 6 8 splitSmallSpecs1_4
    splitSmallLen1_4_ok splitSmallCont1_4_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs1_4, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  · exact splitS_5_5_0_s0_ok
  · exact splitS_5_5_0_s1_ok

private def splitSmallSpecs1_5 : List ChunkSpec := [
  (0, 6, 2089, splitS_0_4_0_s0_data, splitS_0_4_0_s0_myE, splitS_0_4_0_s0_nextE),
  (6, 2, 1073, splitS_0_4_0_s1_data, splitS_0_4_0_s1_myE, splitS_0_4_0_s1_nextE)
]

private theorem splitSmallLen1_5_ok : expandLenOkE true 47 35 6 8 = true := by
  decide +kernel

private theorem splitSmallCont1_5_ok :
    slicesChainOk 0 8 none
      (splitSmallSpecs1_5.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

private theorem splitSmallCell1_5_ok :
    ∃ ts, checkDfs true (listGetD xBps 47 (0, 1)) (listGetD xBps (47 + 1) (0, 1))
      (listGetD yBps 35 (0, 1)) (listGetD yBps (35 + 1) (0, 1))
      (listGetD xInfos 47 []) (listGetD yInfos 35 []) ts = true := by
  refine exists_checkDfs_of_slices_eps true 47 35 6 8 splitSmallSpecs1_5
    splitSmallLen1_5_ok splitSmallCont1_5_ok ?_
  intro sp hsp
  simp only [splitSmallSpecs1_5, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  · exact splitS_0_4_0_s0_ok
  · exact splitS_0_4_0_s1_ok

theorem splitSmall1_ok : ∀ p ∈ splitSmallPairs1,
    ∃ ts, checkDfs true (listGetD xBps p.1 (0, 1)) (listGetD xBps (p.1 + 1) (0, 1))
      (listGetD yBps p.2 (0, 1)) (listGetD yBps (p.2 + 1) (0, 1))
      (listGetD xInfos p.1 []) (listGetD yInfos p.2 []) ts = true := by
  intro p hp
  simp only [splitSmallPairs1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact splitSmallCell1_0_ok
  · exact splitSmallCell1_1_ok
  · exact splitSmallCell1_2_ok
  · exact splitSmallCell1_3_ok
  · exact splitSmallCell1_4_ok
  · exact splitSmallCell1_5_ok

def cellHdr (c : Nat × Nat × Nat × Nat × List (List Nat)) : Nat × Nat × Nat :=
  (c.1, c.2.1, c.2.2.1)

def shard0Hdrs : List (Nat × Nat × Nat) := [(0, 42, 38), (0, 42, 40), (2, 34, 39), (2, 35, 39), (0, 7, 63), (0, 47, 52), (1, 23, 13), (0, 35, 59), (0, 43, 38), (0, 39, 53), (0, 23, 17), (1, 22, 17), (0, 40, 47), (0, 13, 4), (0, 18, 4), (2, 35, 40), (0, 47, 41), (0, 12, 37), (1, 0, 33), (0, 0, 3), (0, 10, 34), (0, 4, 1), (0, 41, 46), (0, 5, 67), (0, 36, 40), (0, 39, 40), (1, 23, 18), (0, 9, 34), (0, 20, 19), (0, 4, 2), (0, 13, 34), (0, 13, 35), (0, 14, 36), (1, 22, 16), (0, 21, 19), (0, 5, 4), (0, 11, 35), (1, 21, 15), (0, 3, 66), (0, 6, 32), (0, 6, 67), (0, 7, 36), (0, 8, 23), (0, 9, 21), (0, 9, 36), (0, 10, 36), (0, 11, 30), (0, 12, 27), (0, 14, 14), (0, 16, 7), (0, 21, 15), (0, 31, 41), (0, 36, 60), (0, 39, 44), (0, 40, 44), (0, 45, 0), (0, 46, 4)]
theorem shard0Hdrs_eq : shard0Cells.map cellHdr = shard0Hdrs := rfl

def shard1Hdrs : List (Nat × Nat × Nat) := [(0, 2, 67), (0, 15, 6), (0, 42, 39), (0, 45, 37), (0, 47, 67), (0, 35, 61), (1, 21, 16), (0, 13, 23), (0, 11, 33), (0, 21, 16), (0, 41, 39), (0, 4, 67), (2, 31, 38), (0, 17, 4), (1, 21, 18), (0, 1, 1), (0, 46, 38), (0, 5, 1), (2, 32, 39), (0, 21, 18), (2, 35, 38), (0, 0, 30), (0, 5, 0), (0, 19, 7), (0, 45, 67), (0, 0, 33), (0, 5, 2), (0, 46, 3), (0, 45, 40), (0, 44, 41), (0, 6, 30), (1, 20, 14), (0, 10, 35), (0, 43, 53), (0, 6, 37), (0, 42, 53), (1, 39, 67), (0, 1, 2), (0, 1, 65), (0, 3, 0), (0, 3, 67), (0, 6, 33), (0, 6, 68), (0, 7, 64), (0, 8, 28), (0, 9, 22), (0, 10, 20), (0, 11, 20), (0, 11, 31), (0, 12, 28), (0, 14, 15), (0, 17, 5), (0, 22, 14), (0, 32, 41), (0, 37, 41), (0, 39, 45), (0, 40, 45), (0, 45, 2), (0, 46, 39)]
theorem shard1Hdrs_eq : shard1Cells.map cellHdr = shard1Hdrs := rfl

def shard2Hdrs : List (Nat × Nat × Nat) := [(0, 14, 23), (0, 13, 19), (0, 12, 34), (0, 42, 43), (0, 1, 67), (0, 35, 41), (0, 40, 39), (0, 10, 33), (0, 40, 50), (0, 2, 4), (0, 4, 68), (0, 4, 62), (0, 41, 47), (0, 15, 4), (0, 19, 4), (0, 34, 41), (0, 47, 1), (0, 39, 48), (0, 42, 50), (0, 7, 65), (0, 22, 13), (0, 41, 50), (1, 4, 30), (1, 5, 30), (0, 37, 40), (0, 46, 1), (1, 23, 14), (0, 5, 34), (0, 11, 23), (0, 21, 13), (0, 36, 38), (0, 10, 37), (0, 42, 46), (0, 34, 61), (0, 39, 0), (0, 5, 37), (0, 36, 61), (0, 12, 32), (0, 0, 4), (0, 1, 4), (0, 2, 62), (0, 3, 2), (0, 4, 4), (0, 6, 35), (0, 7, 0), (0, 7, 66), (0, 8, 30), (0, 9, 23), (0, 10, 22), (0, 11, 22), (0, 11, 32), (0, 12, 29), (0, 14, 16), (0, 17, 6), (0, 22, 15), (0, 33, 41), (0, 38, 41), (0, 39, 46), (0, 40, 46), (0, 45, 3), (0, 46, 68)]
theorem shard2Hdrs_eq : shard2Cells.map cellHdr = shard2Hdrs := rfl

def shard3Hdrs : List (Nat × Nat × Nat) := [(0, 1, 66), (0, 14, 22), (0, 22, 19), (0, 12, 20), (0, 12, 33), (1, 20, 16), (0, 10, 32), (0, 40, 48), (0, 46, 37), (0, 41, 48), (0, 4, 63), (0, 41, 49), (0, 16, 4), (0, 19, 6), (0, 7, 3), (0, 40, 49), (0, 43, 52), (0, 14, 13), (0, 1, 3), (0, 11, 34), (0, 42, 44), (0, 41, 44), (0, 5, 64), (0, 42, 49), (0, 11, 21), (1, 4, 34), (0, 6, 34), (2, 31, 40), (0, 43, 39), (0, 37, 38), (0, 11, 37), (0, 4, 34), (1, 22, 15), (0, 12, 30), (0, 4, 37), (0, 9, 37), (1, 21, 14), (0, 3, 4), (0, 4, 36), (0, 6, 36), (0, 7, 4), (0, 7, 67), (0, 8, 31), (0, 9, 28), (0, 10, 23), (0, 11, 24), (0, 11, 36), (0, 13, 14), (0, 14, 17), (0, 17, 7), (0, 22, 16), (0, 34, 59), (0, 39, 3), (0, 39, 49), (0, 41, 28), (0, 45, 4), (0, 47, 0)]
theorem shard3Hdrs_eq : shard3Cells.map cellHdr = shard3Hdrs := rfl

def shard4Hdrs : List (Nat × Nat × Nat) := [(0, 14, 21), (0, 0, 67), (0, 39, 52), (0, 46, 36), (0, 42, 37), (0, 34, 58), (1, 23, 17), (0, 36, 39), (0, 20, 16), (0, 41, 40), (0, 5, 3), (0, 5, 65), (0, 4, 65), (0, 39, 50), (0, 12, 23), (0, 38, 39), (0, 40, 51), (0, 44, 52), (0, 47, 3), (1, 20, 13), (0, 22, 17), (0, 8, 32), (0, 41, 42), (0, 5, 62), (0, 42, 47), (0, 13, 22), (1, 23, 15), (0, 7, 34), (2, 32, 40), (0, 44, 39), (0, 41, 52), (0, 42, 45), (0, 6, 1), (1, 20, 15), (0, 44, 53), (0, 7, 37), (0, 10, 21), (0, 39, 67), (0, 0, 36), (0, 1, 62), (0, 2, 63), (0, 3, 62), (0, 5, 36), (0, 6, 62), (0, 7, 31), (0, 7, 68), (0, 8, 33), (0, 9, 29), (0, 10, 28), (0, 11, 25), (0, 12, 22), (0, 13, 15), (0, 14, 18), (0, 20, 14), (0, 23, 14), (0, 34, 60), (0, 39, 4), (0, 39, 51), (0, 41, 29), (0, 45, 39), (0, 47, 2)]
theorem shard4Hdrs_eq : shard4Cells.map cellHdr = shard4Hdrs := rfl

def shard5Hdrs : List (Nat × Nat × Nat) := [(0, 2, 0), (0, 38, 38), (0, 47, 53), (0, 42, 42), (0, 43, 37), (0, 12, 35), (0, 46, 53), (0, 35, 58), (0, 13, 21), (1, 21, 17), (0, 12, 21), (0, 4, 0), (0, 4, 66), (2, 33, 39), (0, 19, 5), (0, 39, 39), (0, 40, 52), (0, 18, 6), (0, 3, 1), (0, 6, 65), (1, 5, 34), (0, 45, 41), (0, 41, 45), (0, 5, 66), (0, 7, 30), (0, 38, 40), (1, 23, 16), (0, 8, 34), (0, 20, 13), (0, 44, 40), (0, 43, 41), (0, 5, 30), (1, 19, 7), (0, 8, 29), (0, 11, 27), (0, 14, 34), (0, 45, 1), (2, 0, 32), (2, 0, 34), (2, 0, 35), (2, 4, 31), (2, 4, 32), (2, 4, 33), (2, 4, 35), (2, 5, 31), (2, 5, 32), (2, 5, 33), (2, 5, 35), (2, 39, 1), (2, 39, 2), (0, 0, 0), (0, 0, 68), (0, 1, 63), (0, 2, 64), (0, 3, 63), (0, 6, 0), (0, 6, 63), (0, 7, 32), (0, 8, 20), (0, 8, 35), (0, 9, 30), (0, 10, 29), (0, 11, 26), (0, 12, 24), (0, 13, 16), (0, 15, 5), (0, 20, 15), (0, 23, 15), (0, 36, 41), (0, 39, 41), (0, 40, 41), (0, 41, 53), (0, 45, 68), (0, 47, 4)]
theorem shard5Hdrs_eq : shard5Cells.map cellHdr = shard5Hdrs := rfl

def shard6Hdrs : List (Nat × Nat × Nat) := [(0, 7, 62), (0, 15, 7), (0, 42, 41), (0, 44, 37), (0, 22, 18), (0, 1, 68), (0, 35, 60), (0, 44, 38), (0, 46, 67), (0, 23, 13), (1, 22, 13), (0, 39, 47), (2, 32, 38), (0, 18, 5), (0, 21, 17), (0, 13, 36), (0, 18, 7), (0, 3, 3), (1, 20, 17), (0, 47, 40), (0, 9, 31), (0, 41, 43), (0, 5, 63), (0, 42, 48), (0, 46, 41), (1, 19, 6), (0, 42, 52), (0, 20, 17), (0, 46, 40), (0, 40, 53), (0, 4, 30), (0, 7, 1), (1, 20, 18), (0, 14, 35), (0, 0, 37), (0, 8, 37), (0, 7, 2), (0, 2, 65), (0, 3, 64), (0, 6, 4), (0, 6, 64), (0, 7, 33), (0, 8, 21), (0, 8, 36), (0, 9, 33), (0, 10, 30), (0, 11, 28), (0, 12, 25), (0, 13, 17), (0, 16, 5), (0, 20, 18), (0, 23, 16), (0, 36, 58), (0, 39, 42), (0, 40, 42), (0, 42, 28), (0, 46, 0), (0, 47, 39)]
theorem shard6Hdrs_eq : shard6Cells.map cellHdr = shard6Hdrs := rfl

def shard7Hdrs : List (Nat × Nat × Nat) := [(0, 2, 2), (0, 12, 36), (0, 47, 37), (1, 22, 18), (0, 47, 30), (0, 47, 38), (2, 34, 40), (0, 37, 39), (0, 45, 52), (0, 45, 38), (0, 46, 52), (0, 4, 3), (0, 4, 64), (1, 0, 30), (0, 6, 3), (2, 33, 38), (0, 0, 1), (0, 9, 32), (2, 31, 39), (0, 13, 13), (1, 0, 31), (1, 21, 13), (0, 41, 41), (0, 3, 68), (0, 5, 68), (0, 40, 40), (0, 45, 53), (0, 42, 51), (0, 0, 31), (0, 43, 40), (0, 41, 51), (0, 14, 19), (2, 34, 38), (1, 22, 14), (2, 33, 40), (1, 39, 0), (0, 6, 2), (0, 12, 31), (2, 39, 68), (0, 0, 2), (0, 1, 0), (0, 1, 64), (0, 2, 66), (0, 3, 65), (0, 6, 31), (0, 6, 66), (0, 7, 35), (0, 8, 22), (0, 9, 20), (0, 9, 35), (0, 10, 31), (0, 11, 29), (0, 12, 26), (0, 13, 18), (0, 16, 6), (0, 21, 14), (0, 23, 18), (0, 36, 59), (0, 39, 43), (0, 40, 43), (0, 42, 29), (0, 46, 2), (0, 47, 68)]
theorem shard7Hdrs_eq : shard7Cells.map cellHdr = shard7Hdrs := rfl

def allCertHdrs : List (Nat × Nat × Nat) :=
  shard0Hdrs ++ shard1Hdrs ++ shard2Hdrs ++ shard3Hdrs ++
  shard4Hdrs ++ shard5Hdrs ++ shard6Hdrs ++ shard7Hdrs

end Erdos1062Closure
