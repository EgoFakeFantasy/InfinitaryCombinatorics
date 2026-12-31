import CantorLaver
import CategorySimultaneous
import OldSlaloms

/-! Prescribing a tail of infinitely many independent binary coordinates gives a null set. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

open YesMetaZFC.SetTheory.Combinatorics

/-- Freeze the bits on any infinite set, with an arbitrary prescribed
pattern. For precision k it suffices to freeze k positions. -/
theoremₛ frozen (hw : M.IsOmega w) (power : pow P w)
    (inf : InfiniteReal_d M w Y) (sub : M.MemberSubset X P)
    (constant : ∀ x, M.mem x X → Agree_d M Y b x) : Null_d pairs w P X := by
  obtain_dep ⟨g,hg⟩ := sp_infinite_omega_l pairs zf hw inf.1 (by
    intro small
    obtain_dep ⟨i,hi,bound⟩ := ZF.finite_nat_bound_l pairs zf hw small inf.1
    obtain_dep ⟨j,hj,ij⟩ := inf.2 i hi
    exact KP.mem_irrefl_d kp i (((hw.isOrdinal kp).mem hi).transitive j (bound j hj) i ij))
  refine ⟨sub,?_⟩
  intro k hk
  have kw := (hw.isOrdinal kp).transitive.memberSubset hk
  obtain_dep ⟨f,hf⟩ := trans Z (inc Z kw) (show card w Y from ⟨g,hg.1⟩)
  obtainₛ D,ran := ⟪ranₛ(f)⟫
  have dy : M.MemberSubset D Y := fun y h =>
    ((ran y).mp h).elim fun _ p => hf.1.output_mem_of_pairMember p
  have kd : card k D := by
    refine ⟨f,⟨hf.1.1,hf.1.2.1,?_⟩,hf.2⟩
    intro j hj
    obtain_dep ⟨y,_,jy⟩ := hf.1.2.2 j hj
    exact ⟨y,(ran y).mpr ⟨j,jy⟩,jy⟩
  have small : fin D := ⟨k,hk,small_range Z ((hw.isOrdinal kp).mem hk)
    (refl Z k) hf.1.1 hf.1.2.1 ran⟩
  obtain_dep ⟨m,hm,dm⟩ := ZF.finite_nat_bound_l pairs zf hw small (fun y h => inf.1 y (dy y h))
  obtain_dep ⟨C,t⟩ := tube Z P D b
  refine ⟨C,?_,light Z P (tube_bits Z hw power hm dm kd t),
    fun x hx => (t x).mpr ⟨sub x hx,trim dy (constant x hx)⟩⟩
  refine ⟨fun y hy => ((t y).mp hy).1,?_⟩
  intro y hy
  exact ⟨m,hm,fun z hz yz => (t z).mpr ⟨hz,link ((t y).mp hy).2 (trim dm yz)⟩⟩

/-- Agreement with a fixed pattern on a tail of an infinite set. -/
theoremₛ tail_agreement (hw : M.IsOmega w) (power : pow P w)
    (inf : InfiniteReal_d M w Y) (sub : M.MemberSubset X P)
    (fixed : ∀ x, M.mem x X → ∃ i, M.mem i w ∧
      ∀ j, M.mem j Y → M.mem i j → (M.mem j b ↔ M.mem j x)) : Null_d pairs w P X := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ f,fn,read := ⟪i ∈ w ↦ A ∈ Q | ∀ x, x ∈ A ↔ x ∈ P ∧
    ∀ j ∈ Y, i ∈ j → (j ∈ b ↔ j ∈ x)⟫ using pairs
  case total =>
    intro i _
    obtainₛ A,cut := ⟪x ∈ P | ∀ j ∈ Y, i ∈ j → (j ∈ b ↔ j ∈ x)⟫
    exact ⟨A,cut⟩
  case unique => exact fun _ _ A B a b => Z.1.eq_of_same_members A B (fun x => (a x).trans (b x).symm)
  case bound => exact fun _ A _ h => (pq A).mpr (fun x e => ((h x).mp e).1)
  obtainₛ I,ran := ⟪ranₛ(f)⟫
  apply countable_union Z hw power (small_range Z (hw.isOrdinal kp) (refl Z w) fn.1 fn.2.1 ran)
  · intro A ha
    obtain_dep ⟨i,ia⟩ := (ran A).mp ha
    obtain ⟨hi,law⟩ := (read i A).mp ia
    obtainₛ L,cut := ⟪j ∈ Y | i ∈ j⟫
    have large : InfiniteReal_d M w L := by
      refine ⟨fun j h => inf.1 j ((cut j).mp h).1,?_⟩
      intro n hn
      obtain_dep ⟨m,hm,im,nm⟩ := above_two Z hw hi hn
      obtain_dep ⟨j,hj,mj⟩ := inf.2 m hm
      have tj := ((hw.isOrdinal kp).mem (inf.1 j hj)).transitive
      exact ⟨j,(cut j).mpr ⟨hj,tj m mj i im⟩,tj m mj n nm⟩
    exact frozen Z hw power large (fun x h => ((law x).mp h).1)
      (b := b) (fun x h j hj => ((law x).mp h).2 j ((cut j).mp hj).1 ((cut j).mp hj).2)
  intro x hx
  obtain_dep ⟨i,hi,agree⟩ := fixed x hx
  obtain_dep ⟨A,_,ia⟩ := fn.2.2 i hi
  exact ⟨A,(ran A).mpr ⟨i,ia⟩,(((read i A).mp ia).2 x).mpr ⟨sub x hx,agree⟩⟩

end CantorMass
end InfinitaryCombinatorics.CountableSupport
