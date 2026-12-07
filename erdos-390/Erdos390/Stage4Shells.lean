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

public import Mathlib
public import Erdos390.Stage4ShellsCertCheck
public import Erdos390.Stage4ShellsCert1
public import Erdos390.Stage4ShellsCert2
public import Erdos390.Stage4ShellsCert3
public import Erdos390.Stage4ShellsCert4
public import Erdos390.Stage4ShellsCert5
public import Erdos390.Stage4ShellsCert6
public import Erdos390.Stage4ShellsCert7
public import Erdos390.Stage4ShellsCert8
public import Erdos390.Stage4ShellsCert9
public import Erdos390.Stage4ShellsCert10
public import Erdos390.Stage4ShellsCert11
public import Erdos390.Stage4ShellsCert12
public import Erdos390.Stage4ShellsCert13
public import Erdos390.Stage4ShellsCert14
public import Erdos390.Stage4ShellsCert15

/-!
# Stage 4.2 Micro-Shell Covering Assembly (`Erdos390Stage4Shells`)

Assembles the 155 kernel-verified micro-shell certificates across `Erdos390Stage4ShellsCert1..15`
into `Stage4ShellsTargetStrict` via `Erdos390Stage4ShellsCertCheck.stage4_shells_of_cell_cover`.
-/

@[expose] public section

namespace Erdos390Stage4Shells

open Erdos390Stage4ShellsCore
open Erdos390Stage4ShellsBridge
open Erdos390Stage4ShellsCertDec
open Erdos390Stage4ShellsCertCheck

def chunk_0 : List CellCert := [Erdos390Stage4ShellsCert1.cell_0, Erdos390Stage4ShellsCert1.cell_1, Erdos390Stage4ShellsCert1.cell_2, Erdos390Stage4ShellsCert1.cell_3, Erdos390Stage4ShellsCert1.cell_4, Erdos390Stage4ShellsCert1.cell_5, Erdos390Stage4ShellsCert1.cell_6, Erdos390Stage4ShellsCert1.cell_7, Erdos390Stage4ShellsCert1.cell_8, Erdos390Stage4ShellsCert1.cell_9]

private lemma chunk_0_ok : ∀ c ∈ chunk_0, checkCell c = true := by
  intro c hc
  simp only [chunk_0, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Erdos390Stage4ShellsCert1.cell_0_ok
  · exact Erdos390Stage4ShellsCert1.cell_1_ok
  · exact Erdos390Stage4ShellsCert1.cell_2_ok
  · exact Erdos390Stage4ShellsCert1.cell_3_ok
  · exact Erdos390Stage4ShellsCert1.cell_4_ok
  · exact Erdos390Stage4ShellsCert1.cell_5_ok
  · exact Erdos390Stage4ShellsCert1.cell_6_ok
  · exact Erdos390Stage4ShellsCert1.cell_7_ok
  · exact Erdos390Stage4ShellsCert1.cell_8_ok
  · exact Erdos390Stage4ShellsCert1.cell_9_ok

def chunk_1 : List CellCert := [Erdos390Stage4ShellsCert1.cell_10, Erdos390Stage4ShellsCert2.cell_11, Erdos390Stage4ShellsCert2.cell_12, Erdos390Stage4ShellsCert2.cell_13, Erdos390Stage4ShellsCert2.cell_14, Erdos390Stage4ShellsCert2.cell_15, Erdos390Stage4ShellsCert2.cell_16, Erdos390Stage4ShellsCert2.cell_17, Erdos390Stage4ShellsCert2.cell_18, Erdos390Stage4ShellsCert2.cell_19]

private lemma chunk_1_ok : ∀ c ∈ chunk_1, checkCell c = true := by
  intro c hc
  simp only [chunk_1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Erdos390Stage4ShellsCert1.cell_10_ok
  · exact Erdos390Stage4ShellsCert2.cell_11_ok
  · exact Erdos390Stage4ShellsCert2.cell_12_ok
  · exact Erdos390Stage4ShellsCert2.cell_13_ok
  · exact Erdos390Stage4ShellsCert2.cell_14_ok
  · exact Erdos390Stage4ShellsCert2.cell_15_ok
  · exact Erdos390Stage4ShellsCert2.cell_16_ok
  · exact Erdos390Stage4ShellsCert2.cell_17_ok
  · exact Erdos390Stage4ShellsCert2.cell_18_ok
  · exact Erdos390Stage4ShellsCert2.cell_19_ok

def chunk_2 : List CellCert := [Erdos390Stage4ShellsCert2.cell_20, Erdos390Stage4ShellsCert2.cell_21, Erdos390Stage4ShellsCert3.cell_22, Erdos390Stage4ShellsCert3.cell_23, Erdos390Stage4ShellsCert3.cell_24, Erdos390Stage4ShellsCert3.cell_25, Erdos390Stage4ShellsCert3.cell_26, Erdos390Stage4ShellsCert3.cell_27, Erdos390Stage4ShellsCert3.cell_28, Erdos390Stage4ShellsCert3.cell_29]

private lemma chunk_2_ok : ∀ c ∈ chunk_2, checkCell c = true := by
  intro c hc
  simp only [chunk_2, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Erdos390Stage4ShellsCert2.cell_20_ok
  · exact Erdos390Stage4ShellsCert2.cell_21_ok
  · exact Erdos390Stage4ShellsCert3.cell_22_ok
  · exact Erdos390Stage4ShellsCert3.cell_23_ok
  · exact Erdos390Stage4ShellsCert3.cell_24_ok
  · exact Erdos390Stage4ShellsCert3.cell_25_ok
  · exact Erdos390Stage4ShellsCert3.cell_26_ok
  · exact Erdos390Stage4ShellsCert3.cell_27_ok
  · exact Erdos390Stage4ShellsCert3.cell_28_ok
  · exact Erdos390Stage4ShellsCert3.cell_29_ok

def chunk_3 : List CellCert := [Erdos390Stage4ShellsCert3.cell_30, Erdos390Stage4ShellsCert3.cell_31, Erdos390Stage4ShellsCert3.cell_32, Erdos390Stage4ShellsCert4.cell_33, Erdos390Stage4ShellsCert4.cell_34, Erdos390Stage4ShellsCert4.cell_35, Erdos390Stage4ShellsCert4.cell_36, Erdos390Stage4ShellsCert4.cell_37, Erdos390Stage4ShellsCert4.cell_38, Erdos390Stage4ShellsCert4.cell_39]

private lemma chunk_3_ok : ∀ c ∈ chunk_3, checkCell c = true := by
  intro c hc
  simp only [chunk_3, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Erdos390Stage4ShellsCert3.cell_30_ok
  · exact Erdos390Stage4ShellsCert3.cell_31_ok
  · exact Erdos390Stage4ShellsCert3.cell_32_ok
  · exact Erdos390Stage4ShellsCert4.cell_33_ok
  · exact Erdos390Stage4ShellsCert4.cell_34_ok
  · exact Erdos390Stage4ShellsCert4.cell_35_ok
  · exact Erdos390Stage4ShellsCert4.cell_36_ok
  · exact Erdos390Stage4ShellsCert4.cell_37_ok
  · exact Erdos390Stage4ShellsCert4.cell_38_ok
  · exact Erdos390Stage4ShellsCert4.cell_39_ok

def chunk_4 : List CellCert := [Erdos390Stage4ShellsCert4.cell_40, Erdos390Stage4ShellsCert4.cell_41, Erdos390Stage4ShellsCert4.cell_42, Erdos390Stage4ShellsCert4.cell_43, Erdos390Stage4ShellsCert5.cell_44, Erdos390Stage4ShellsCert5.cell_45, Erdos390Stage4ShellsCert5.cell_46, Erdos390Stage4ShellsCert5.cell_47, Erdos390Stage4ShellsCert5.cell_48, Erdos390Stage4ShellsCert5.cell_49]

private lemma chunk_4_ok : ∀ c ∈ chunk_4, checkCell c = true := by
  intro c hc
  simp only [chunk_4, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Erdos390Stage4ShellsCert4.cell_40_ok
  · exact Erdos390Stage4ShellsCert4.cell_41_ok
  · exact Erdos390Stage4ShellsCert4.cell_42_ok
  · exact Erdos390Stage4ShellsCert4.cell_43_ok
  · exact Erdos390Stage4ShellsCert5.cell_44_ok
  · exact Erdos390Stage4ShellsCert5.cell_45_ok
  · exact Erdos390Stage4ShellsCert5.cell_46_ok
  · exact Erdos390Stage4ShellsCert5.cell_47_ok
  · exact Erdos390Stage4ShellsCert5.cell_48_ok
  · exact Erdos390Stage4ShellsCert5.cell_49_ok

def chunk_5 : List CellCert := [Erdos390Stage4ShellsCert5.cell_50, Erdos390Stage4ShellsCert5.cell_51, Erdos390Stage4ShellsCert5.cell_52, Erdos390Stage4ShellsCert5.cell_53, Erdos390Stage4ShellsCert5.cell_54, Erdos390Stage4ShellsCert6.cell_55, Erdos390Stage4ShellsCert6.cell_56, Erdos390Stage4ShellsCert6.cell_57, Erdos390Stage4ShellsCert6.cell_58, Erdos390Stage4ShellsCert6.cell_59]

private lemma chunk_5_ok : ∀ c ∈ chunk_5, checkCell c = true := by
  intro c hc
  simp only [chunk_5, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Erdos390Stage4ShellsCert5.cell_50_ok
  · exact Erdos390Stage4ShellsCert5.cell_51_ok
  · exact Erdos390Stage4ShellsCert5.cell_52_ok
  · exact Erdos390Stage4ShellsCert5.cell_53_ok
  · exact Erdos390Stage4ShellsCert5.cell_54_ok
  · exact Erdos390Stage4ShellsCert6.cell_55_ok
  · exact Erdos390Stage4ShellsCert6.cell_56_ok
  · exact Erdos390Stage4ShellsCert6.cell_57_ok
  · exact Erdos390Stage4ShellsCert6.cell_58_ok
  · exact Erdos390Stage4ShellsCert6.cell_59_ok

def chunk_6 : List CellCert := [Erdos390Stage4ShellsCert6.cell_60, Erdos390Stage4ShellsCert6.cell_61, Erdos390Stage4ShellsCert6.cell_62, Erdos390Stage4ShellsCert6.cell_63, Erdos390Stage4ShellsCert6.cell_64, Erdos390Stage4ShellsCert7.cell_65, Erdos390Stage4ShellsCert7.cell_66, Erdos390Stage4ShellsCert7.cell_67, Erdos390Stage4ShellsCert7.cell_68, Erdos390Stage4ShellsCert7.cell_69]

private lemma chunk_6_ok : ∀ c ∈ chunk_6, checkCell c = true := by
  intro c hc
  simp only [chunk_6, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Erdos390Stage4ShellsCert6.cell_60_ok
  · exact Erdos390Stage4ShellsCert6.cell_61_ok
  · exact Erdos390Stage4ShellsCert6.cell_62_ok
  · exact Erdos390Stage4ShellsCert6.cell_63_ok
  · exact Erdos390Stage4ShellsCert6.cell_64_ok
  · exact Erdos390Stage4ShellsCert7.cell_65_ok
  · exact Erdos390Stage4ShellsCert7.cell_66_ok
  · exact Erdos390Stage4ShellsCert7.cell_67_ok
  · exact Erdos390Stage4ShellsCert7.cell_68_ok
  · exact Erdos390Stage4ShellsCert7.cell_69_ok

def chunk_7 : List CellCert := [Erdos390Stage4ShellsCert7.cell_70, Erdos390Stage4ShellsCert7.cell_71, Erdos390Stage4ShellsCert7.cell_72, Erdos390Stage4ShellsCert7.cell_73, Erdos390Stage4ShellsCert7.cell_74, Erdos390Stage4ShellsCert8.cell_75, Erdos390Stage4ShellsCert8.cell_76, Erdos390Stage4ShellsCert8.cell_77, Erdos390Stage4ShellsCert8.cell_78, Erdos390Stage4ShellsCert8.cell_79]

private lemma chunk_7_ok : ∀ c ∈ chunk_7, checkCell c = true := by
  intro c hc
  simp only [chunk_7, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Erdos390Stage4ShellsCert7.cell_70_ok
  · exact Erdos390Stage4ShellsCert7.cell_71_ok
  · exact Erdos390Stage4ShellsCert7.cell_72_ok
  · exact Erdos390Stage4ShellsCert7.cell_73_ok
  · exact Erdos390Stage4ShellsCert7.cell_74_ok
  · exact Erdos390Stage4ShellsCert8.cell_75_ok
  · exact Erdos390Stage4ShellsCert8.cell_76_ok
  · exact Erdos390Stage4ShellsCert8.cell_77_ok
  · exact Erdos390Stage4ShellsCert8.cell_78_ok
  · exact Erdos390Stage4ShellsCert8.cell_79_ok

def chunk_8 : List CellCert := [Erdos390Stage4ShellsCert8.cell_80, Erdos390Stage4ShellsCert8.cell_81, Erdos390Stage4ShellsCert8.cell_82, Erdos390Stage4ShellsCert8.cell_83, Erdos390Stage4ShellsCert8.cell_84, Erdos390Stage4ShellsCert9.cell_85, Erdos390Stage4ShellsCert9.cell_86, Erdos390Stage4ShellsCert9.cell_87, Erdos390Stage4ShellsCert9.cell_88, Erdos390Stage4ShellsCert9.cell_89]

private lemma chunk_8_ok : ∀ c ∈ chunk_8, checkCell c = true := by
  intro c hc
  simp only [chunk_8, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Erdos390Stage4ShellsCert8.cell_80_ok
  · exact Erdos390Stage4ShellsCert8.cell_81_ok
  · exact Erdos390Stage4ShellsCert8.cell_82_ok
  · exact Erdos390Stage4ShellsCert8.cell_83_ok
  · exact Erdos390Stage4ShellsCert8.cell_84_ok
  · exact Erdos390Stage4ShellsCert9.cell_85_ok
  · exact Erdos390Stage4ShellsCert9.cell_86_ok
  · exact Erdos390Stage4ShellsCert9.cell_87_ok
  · exact Erdos390Stage4ShellsCert9.cell_88_ok
  · exact Erdos390Stage4ShellsCert9.cell_89_ok

def chunk_9 : List CellCert := [Erdos390Stage4ShellsCert9.cell_90, Erdos390Stage4ShellsCert9.cell_91, Erdos390Stage4ShellsCert9.cell_92, Erdos390Stage4ShellsCert9.cell_93, Erdos390Stage4ShellsCert9.cell_94, Erdos390Stage4ShellsCert10.cell_95, Erdos390Stage4ShellsCert10.cell_96, Erdos390Stage4ShellsCert10.cell_97, Erdos390Stage4ShellsCert10.cell_98, Erdos390Stage4ShellsCert10.cell_99]

private lemma chunk_9_ok : ∀ c ∈ chunk_9, checkCell c = true := by
  intro c hc
  simp only [chunk_9, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Erdos390Stage4ShellsCert9.cell_90_ok
  · exact Erdos390Stage4ShellsCert9.cell_91_ok
  · exact Erdos390Stage4ShellsCert9.cell_92_ok
  · exact Erdos390Stage4ShellsCert9.cell_93_ok
  · exact Erdos390Stage4ShellsCert9.cell_94_ok
  · exact Erdos390Stage4ShellsCert10.cell_95_ok
  · exact Erdos390Stage4ShellsCert10.cell_96_ok
  · exact Erdos390Stage4ShellsCert10.cell_97_ok
  · exact Erdos390Stage4ShellsCert10.cell_98_ok
  · exact Erdos390Stage4ShellsCert10.cell_99_ok

def chunk_10 : List CellCert := [Erdos390Stage4ShellsCert10.cell_100, Erdos390Stage4ShellsCert10.cell_101, Erdos390Stage4ShellsCert10.cell_102, Erdos390Stage4ShellsCert10.cell_103, Erdos390Stage4ShellsCert10.cell_104, Erdos390Stage4ShellsCert11.cell_105, Erdos390Stage4ShellsCert11.cell_106, Erdos390Stage4ShellsCert11.cell_107, Erdos390Stage4ShellsCert11.cell_108, Erdos390Stage4ShellsCert11.cell_109]

private lemma chunk_10_ok : ∀ c ∈ chunk_10, checkCell c = true := by
  intro c hc
  simp only [chunk_10, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Erdos390Stage4ShellsCert10.cell_100_ok
  · exact Erdos390Stage4ShellsCert10.cell_101_ok
  · exact Erdos390Stage4ShellsCert10.cell_102_ok
  · exact Erdos390Stage4ShellsCert10.cell_103_ok
  · exact Erdos390Stage4ShellsCert10.cell_104_ok
  · exact Erdos390Stage4ShellsCert11.cell_105_ok
  · exact Erdos390Stage4ShellsCert11.cell_106_ok
  · exact Erdos390Stage4ShellsCert11.cell_107_ok
  · exact Erdos390Stage4ShellsCert11.cell_108_ok
  · exact Erdos390Stage4ShellsCert11.cell_109_ok

def chunk_11 : List CellCert := [Erdos390Stage4ShellsCert11.cell_110, Erdos390Stage4ShellsCert11.cell_111, Erdos390Stage4ShellsCert11.cell_112, Erdos390Stage4ShellsCert11.cell_113, Erdos390Stage4ShellsCert11.cell_114, Erdos390Stage4ShellsCert12.cell_115, Erdos390Stage4ShellsCert12.cell_116, Erdos390Stage4ShellsCert12.cell_117, Erdos390Stage4ShellsCert12.cell_118, Erdos390Stage4ShellsCert12.cell_119]

private lemma chunk_11_ok : ∀ c ∈ chunk_11, checkCell c = true := by
  intro c hc
  simp only [chunk_11, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Erdos390Stage4ShellsCert11.cell_110_ok
  · exact Erdos390Stage4ShellsCert11.cell_111_ok
  · exact Erdos390Stage4ShellsCert11.cell_112_ok
  · exact Erdos390Stage4ShellsCert11.cell_113_ok
  · exact Erdos390Stage4ShellsCert11.cell_114_ok
  · exact Erdos390Stage4ShellsCert12.cell_115_ok
  · exact Erdos390Stage4ShellsCert12.cell_116_ok
  · exact Erdos390Stage4ShellsCert12.cell_117_ok
  · exact Erdos390Stage4ShellsCert12.cell_118_ok
  · exact Erdos390Stage4ShellsCert12.cell_119_ok

def chunk_12 : List CellCert := [Erdos390Stage4ShellsCert12.cell_120, Erdos390Stage4ShellsCert12.cell_121, Erdos390Stage4ShellsCert12.cell_122, Erdos390Stage4ShellsCert12.cell_123, Erdos390Stage4ShellsCert12.cell_124, Erdos390Stage4ShellsCert13.cell_125, Erdos390Stage4ShellsCert13.cell_126, Erdos390Stage4ShellsCert13.cell_127, Erdos390Stage4ShellsCert13.cell_128, Erdos390Stage4ShellsCert13.cell_129]

private lemma chunk_12_ok : ∀ c ∈ chunk_12, checkCell c = true := by
  intro c hc
  simp only [chunk_12, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Erdos390Stage4ShellsCert12.cell_120_ok
  · exact Erdos390Stage4ShellsCert12.cell_121_ok
  · exact Erdos390Stage4ShellsCert12.cell_122_ok
  · exact Erdos390Stage4ShellsCert12.cell_123_ok
  · exact Erdos390Stage4ShellsCert12.cell_124_ok
  · exact Erdos390Stage4ShellsCert13.cell_125_ok
  · exact Erdos390Stage4ShellsCert13.cell_126_ok
  · exact Erdos390Stage4ShellsCert13.cell_127_ok
  · exact Erdos390Stage4ShellsCert13.cell_128_ok
  · exact Erdos390Stage4ShellsCert13.cell_129_ok

def chunk_13 : List CellCert := [Erdos390Stage4ShellsCert13.cell_130, Erdos390Stage4ShellsCert13.cell_131, Erdos390Stage4ShellsCert13.cell_132, Erdos390Stage4ShellsCert13.cell_133, Erdos390Stage4ShellsCert13.cell_134, Erdos390Stage4ShellsCert14.cell_135, Erdos390Stage4ShellsCert14.cell_136, Erdos390Stage4ShellsCert14.cell_137, Erdos390Stage4ShellsCert14.cell_138, Erdos390Stage4ShellsCert14.cell_139]

private lemma chunk_13_ok : ∀ c ∈ chunk_13, checkCell c = true := by
  intro c hc
  simp only [chunk_13, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Erdos390Stage4ShellsCert13.cell_130_ok
  · exact Erdos390Stage4ShellsCert13.cell_131_ok
  · exact Erdos390Stage4ShellsCert13.cell_132_ok
  · exact Erdos390Stage4ShellsCert13.cell_133_ok
  · exact Erdos390Stage4ShellsCert13.cell_134_ok
  · exact Erdos390Stage4ShellsCert14.cell_135_ok
  · exact Erdos390Stage4ShellsCert14.cell_136_ok
  · exact Erdos390Stage4ShellsCert14.cell_137_ok
  · exact Erdos390Stage4ShellsCert14.cell_138_ok
  · exact Erdos390Stage4ShellsCert14.cell_139_ok

def chunk_14 : List CellCert := [Erdos390Stage4ShellsCert14.cell_140, Erdos390Stage4ShellsCert14.cell_141, Erdos390Stage4ShellsCert14.cell_142, Erdos390Stage4ShellsCert14.cell_143, Erdos390Stage4ShellsCert14.cell_144, Erdos390Stage4ShellsCert15.cell_145, Erdos390Stage4ShellsCert15.cell_146, Erdos390Stage4ShellsCert15.cell_147, Erdos390Stage4ShellsCert15.cell_148, Erdos390Stage4ShellsCert15.cell_149]

private lemma chunk_14_ok : ∀ c ∈ chunk_14, checkCell c = true := by
  intro c hc
  simp only [chunk_14, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Erdos390Stage4ShellsCert14.cell_140_ok
  · exact Erdos390Stage4ShellsCert14.cell_141_ok
  · exact Erdos390Stage4ShellsCert14.cell_142_ok
  · exact Erdos390Stage4ShellsCert14.cell_143_ok
  · exact Erdos390Stage4ShellsCert14.cell_144_ok
  · exact Erdos390Stage4ShellsCert15.cell_145_ok
  · exact Erdos390Stage4ShellsCert15.cell_146_ok
  · exact Erdos390Stage4ShellsCert15.cell_147_ok
  · exact Erdos390Stage4ShellsCert15.cell_148_ok
  · exact Erdos390Stage4ShellsCert15.cell_149_ok

def chunk_15 : List CellCert := [Erdos390Stage4ShellsCert15.cell_150, Erdos390Stage4ShellsCert15.cell_151, Erdos390Stage4ShellsCert15.cell_152, Erdos390Stage4ShellsCert15.cell_153, Erdos390Stage4ShellsCert15.cell_154]

private lemma chunk_15_ok : ∀ c ∈ chunk_15, checkCell c = true := by
  intro c hc
  simp only [chunk_15, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact Erdos390Stage4ShellsCert15.cell_150_ok
  · exact Erdos390Stage4ShellsCert15.cell_151_ok
  · exact Erdos390Stage4ShellsCert15.cell_152_ok
  · exact Erdos390Stage4ShellsCert15.cell_153_ok
  · exact Erdos390Stage4ShellsCert15.cell_154_ok

def allCells : List CellCert := chunk_0 ++ chunk_1 ++ chunk_2 ++ chunk_3 ++ chunk_4 ++ chunk_5 ++ chunk_6 ++ chunk_7 ++ chunk_8 ++ chunk_9 ++ chunk_10 ++ chunk_11 ++ chunk_12 ++ chunk_13 ++ chunk_14 ++ chunk_15

private lemma allCells_cover : checkCover allCells = true := by decide +kernel

private lemma allCells_ok : ∀ c ∈ allCells, checkCell c = true := by
  intro c hc
  simp only [allCells, List.mem_append, or_assoc] at hc
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · exact chunk_0_ok c h0
  · exact chunk_1_ok c h1
  · exact chunk_2_ok c h2
  · exact chunk_3_ok c h3
  · exact chunk_4_ok c h4
  · exact chunk_5_ok c h5
  · exact chunk_6_ok c h6
  · exact chunk_7_ok c h7
  · exact chunk_8_ok c h8
  · exact chunk_9_ok c h9
  · exact chunk_10_ok c h10
  · exact chunk_11_ok c h11
  · exact chunk_12_ok c h12
  · exact chunk_13_ok c h13
  · exact chunk_14_ok c h14
  · exact chunk_15_ok c h15

/-- Complete Stage 4.2 micro-shell covering theorem discharging `Stage4ShellsTargetStrict`. -/
theorem stage4_shells : Stage4ShellsTargetStrict :=
  stage4_shells_of_cell_cover allCells allCells_cover allCells_ok

end Erdos390Stage4Shells
