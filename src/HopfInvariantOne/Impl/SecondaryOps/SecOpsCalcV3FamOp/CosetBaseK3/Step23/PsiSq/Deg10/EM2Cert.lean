import Mathlib.Data.Fin.Basic

/-!
# BitVec 64 Mod-2 Linear Algebra Certificate for `H^4_simp(emSimpSet 2; ℤ₂)`

Encodes the finite simplicial sets `EMCocycle 2 3` (`8` simplices), `EMCocycle 2 4` (`64` simplices),
and `EMCocycle 2 5` (`1024` simplices), together with the kernel-verified `BitVec 64` certificate
proving that every 4-cocycle annihilated by `zMask64` is a coboundary (`dim H^4 ≤ 1`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.EM2Cert

def bitAt (mask k : ℕ) : Bool := (mask >>> k) % 2 == 1

def pairIdx (m a b : ℕ) : Option ℕ :=
  if a < b then
    match m, a, b with
    | 3, 1, 2 => some 0 | 3, 1, 3 => some 1 | 3, 2, 3 => some 2
    | 4, 1, 2 => some 0 | 4, 1, 3 => some 1 | 4, 1, 4 => some 2
    | 4, 2, 3 => some 3 | 4, 2, 4 => some 4 | 4, 3, 4 => some 5
    | 5, 1, 2 => some 0 | 5, 1, 3 => some 1 | 5, 1, 4 => some 2 | 5, 1, 5 => some 3
    | 5, 2, 3 => some 4 | 5, 2, 4 => some 5 | 5, 2, 5 => some 6
    | 5, 3, 4 => some 7 | 5, 3, 5 => some 8 | 5, 4, 5 => some 9
    | _, _, _ => none
  else none

def edgeBool (m mask a b : ℕ) : Bool :=
  match pairIdx m a b with
  | some k => bitAt mask k
  | none => false

def triBool (m mask a b c : ℕ) : Bool :=
  xor (xor (edgeBool m mask b c) (edgeBool m mask a c)) (edgeBool m mask a b)

def liftIdx (i v : ℕ) : ℕ := if v < i then v else v + 1

def face4Idx (t : Fin 64) (i : Fin 5) : Fin 8 :=
  let l := liftIdx i.1
  let b0 := if triBool 4 t.1 (l 0) (l 1) (l 2) then 1 else 0
  let b1 := if triBool 4 t.1 (l 0) (l 1) (l 3) then 2 else 0
  let b2 := if triBool 4 t.1 (l 0) (l 2) (l 3) then 4 else 0
  ⟨b0 + b1 + b2, by dsimp [b0, b1, b2]; split_ifs <;> omega⟩

def face5Idx (s : Fin 1024) (i : Fin 6) : Fin 64 :=
  let l := liftIdx i.1
  let b0 := if triBool 5 s.1 (l 0) (l 1) (l 2) then 1 else 0
  let b1 := if triBool 5 s.1 (l 0) (l 1) (l 3) then 2 else 0
  let b2 := if triBool 5 s.1 (l 0) (l 1) (l 4) then 4 else 0
  let b3 := if triBool 5 s.1 (l 0) (l 2) (l 3) then 8 else 0
  let b4 := if triBool 5 s.1 (l 0) (l 2) (l 4) then 16 else 0
  let b5 := if triBool 5 s.1 (l 0) (l 3) (l 4) then 32 else 0
  ⟨b0 + b1 + b2 + b3 + b4 + b5, by dsimp [b0, b1, b2, b3, b4, b5]; split_ifs <;> omega⟩

def psiMasks : Fin 8 → BitVec 64
  | 0 => 1#64 | 1 => 517#64 | 2 => 513#64 | 3 => 8452#64
  | 4 => 256#64 | 5 => 0#64 | 6 => 8461#64 | 7 => 4869#64

def zMask64 : BitVec 64 := 8454#64

def chosenS5Arr : Array (Fin 1024) :=
  #[1, 2, 3, 4, 5, 6, 7, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25,
    32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 50, 51, 52, 53, 54, 55, 58, 59, 66,
    128, 129, 130, 131, 132, 134, 135, 136, 137, 138, 144, 150, 151, 152, 166, 167, 176, 184]

def d4LitsArr : Array (BitVec 64) :=
  #[130#64, 33554434#64, 1073741825#64, 4398046511120#64, 35184372088879#64, 2251799813685321#64,
    4503599627370633#64, 4503599627370512#64, 2251799813685267#64, 16777217#64, 2147483650#64,
    8796093026562#64, 17592186053134#64, 1125899906860046#64, 9007199254775810#64,
    9007199254745346#64, 1125899906851378#64, 65792#64, 131623#64, 134480130#64, 268960270#64,
    1099512677377#64, 140737490454530#64, 562949957616648#64, 18014398517872644#64,
    18014398509551620#64, 562949953560628#64, 140737488621668#64, 1099512160420#64, 1290#64,
    671091210#64, 2199291692300#64, 70369281051148#64, 281476050452480#64, 36028799166447616#64,
    70368811307048#64, 2199157514280#64, 537198614#64, 4294967552#64, 8589967360#64,
    17180001029#64, 34363933450#64, 85899347205#64, 576461027181332736#64, 1152922054362663168#64,
    1152921508901818624#64, 576460760893362432#64, 154618831184#64, 1099511627777#64,
    288300744895892996#64, 2305983746702049800#64, 2305844108725322256#64, 162129586585339908#64,
    4647714815446352904#64, 72057594037928192#64, 9295429630892709888#64]

def coeffArr : Array ℕ :=
  #[0, 72057594037927936, 0, 0, 72057594037928129, 75435504078864864, 481, 72057594037927937,
    0, 0, 72057594574798848, 138513350849, 0, 0, 75435503542067489, 138513400001, 131072,
    3377910041199072, 281685162901696, 3659384749212129, 72339069553606656, 3659313214783488,
    72057594650558657, 138563551425, 512, 72057594037927938, 281722207592449, 72339279201353920,
    75716978786091489, 281547723816961, 4, 72057594037928960, 274877906944, 688269213889,
    3379009552826848, 2199635886273, 75441001100394976, 75577341079109824, 79714593062912,
    53189949391041, 281474976710656, 3659382063808993, 72057594037928137, 72057594037929984,
    72057594037932032, 3377910040936944, 281688384651456, 75716768735166657, 8589934596,
    67371201, 75435504078930209, 449, 72057594037928001, 72057594037960704, 33685504,
    72057611217798144, 18014398509481984, 4503738174144705, 72902095473262593, 71057013391553,
    35459249995776, 74590868828324033, 9007216971482112, 54043334041796801]

def d4RowBV (s : Fin 1024) : BitVec 64 :=
  (1#64 <<< (face5Idx s 0).1) ^^^ (1#64 <<< (face5Idx s 1).1) ^^^
  (1#64 <<< (face5Idx s 2).1) ^^^ (1#64 <<< (face5Idx s 3).1) ^^^
  (1#64 <<< (face5Idx s 4).1) ^^^ (1#64 <<< (face5Idx s 5).1)

def qRowBV (t : Fin 64) : BitVec 64 :=
  psiMasks (face4Idx t 0) ^^^ psiMasks (face4Idx t 1) ^^^
  psiMasks (face4Idx t 2) ^^^ psiMasks (face4Idx t 3) ^^^
  psiMasks (face4Idx t 4)

def xorLits (c : ℕ) : ℕ → BitVec 64 → BitVec 64
  | 0, acc => acc
  | k + 1, acc =>
      xorLits c k (if bitAt c k then acc ^^^ d4LitsArr.getD k 0#64 else acc)

def rhsBV (t : Fin 64) : BitVec 64 :=
  let c := coeffArr.getD t.1 0
  xorLits c 56 (if bitAt c 56 then zMask64 else 0#64)

set_option maxRecDepth 2000 in
theorem d4_lits_eq : ∀ k : Fin 56,
    d4LitsArr.getD k.1 0#64 = d4RowBV (chosenS5Arr.getD k.1 0) := by
  decide

set_option maxRecDepth 2000 in
theorem cert_bv_eq : ∀ t : Fin 64, (1#64 <<< t.1) ^^^ qRowBV t = rhsBV t := by
  decide

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.EM2Cert
