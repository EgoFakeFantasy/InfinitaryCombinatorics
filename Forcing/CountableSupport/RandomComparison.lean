import RandomOver
import RandomAbsolute

/-! Comparing old tests and reading a new test in a member-full extension. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomCode
open CantorMass
variable {w A B D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d f g h k l m n i j α β γ δ ν : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

variable {N : Structure.{u}} (C : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (all : ∀ a y, N.mem y (e a) ↔ ∃ t, M.mem t a ∧ e t = y)
include C inj all

theoremₛ image_partition (part : Partition_d pairs w J) :
    Partition_d (pairing C) (e w) (e J) := by
  refine ⟨image_function_l e inj all part.1,?_⟩
  intro x hx y hy
  obtain ⟨j,hj,rfl⟩ := (all w x).mp hx
  obtain ⟨k,hk,rfl⟩ := (all w y).mp hy
  obtain_dep ⟨i,hi,ki,ij⟩ := part.2 j hj k hk
  exact ⟨e i,(image_member_l e inj all).mpr hi,(image_member_l e inj all).mpr ki,
    (image_entry_iff_l e inj all (KP.exists_pair kp) C.1 i j J).mp ij⟩

theoremₛ often_iff (hw : M.IsOmega w) (nat : N.IsOmega (e w)) (alpha : Alphabet_d pairs w E) :
    Often_d (pairing C) (e w) (e E) (e J) (e g) (e j) (e x) ↔
      Often_d pairs w E J g j x := by
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) C.1
  have mem {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj all
  constructor
  · intro hit k hk
    obtain_dep ⟨y,hy,yk,yj,z,yz,yes⟩ := hit _ (mem.mpr hk)
    obtain ⟨i,hi,rfl⟩ := (all w y).mp hy
    obtain_dep ⟨a,v,av,ai,rfl⟩ := image_entry_pull_l kp C.1 e inj all yz
    have eq := inj ai
    subst a
    exact ⟨i,hi,fun h => yk (mem.mpr h),(edge i j J).mpr yj,v,av,
      (lit_iff Z C e inj all hw nat alpha hi).mp yes⟩
  intro hit y hy
  obtain ⟨k,hk,rfl⟩ := (all w y).mp hy
  obtain_dep ⟨i,hi,ik,ij,v,iv,yes⟩ := hit k hk
  exact ⟨e i,mem.mpr hi,fun h => ik (mem.mp h),(edge i j J).mp ij,e v,(edge i v g).mp iv,
    (lit_iff Z C e inj all hw nat alpha hi).mpr yes⟩

theoremₛ recurs_iff (hw : M.IsOmega w) (nat : N.IsOmega (e w)) (alpha : Alphabet_d pairs w E) :
    Recurs_d (pairing C) (e w) (e E) (e J) (e g) (e x) ↔ Recurs_d pairs w E J g x := by
  constructor
  · exact fun h j hj => (often_iff Z C e inj all hw nat alpha).mp
      (h (e j) ((image_member_l e inj all).mpr hj))
  intro h y hy
  obtain ⟨j,hj,rfl⟩ := (all w y).mp hy
  exact (often_iff Z C e inj all hw nat alpha).mpr (h j hj)

/-- A test name can be compared by its digits even if the model's
Cantor space has grown. -/
theoremₛ read_new {g' : N.Domain} (hw : M.IsOmega w) (nat : N.IsOmega (e w))
    (alpha : Alphabet_d pairs w E) (fn : N.IsSetFunctionFromTo (pairing C) g' (e w) (e w)) :
    Recurs_d (pairing C) (e w) (e E) (e J) g' (e x) ↔
      ∀ j, M.mem j w → ∀ k, M.mem k w → ∃ i, M.mem i w ∧ ¬ M.mem i k ∧ ent i j J ∧
        ∃ v, Entry_d N (e i) (e v) g' ∧ Lit_d pairs E i v x := by
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) C.1
  have mem {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj all
  constructor
  · intro hit j hj k hk
    obtain_dep ⟨y,hy,yk,yj,z,yz,yes⟩ := hit _ (mem.mpr hj) _ (mem.mpr hk)
    obtain ⟨i,hi,rfl⟩ := (all w y).mp hy
    obtain ⟨v,_,rfl⟩ := (all w z).mp (fn.output_mem_of_pairMember yz)
    exact ⟨i,hi,fun h => yk (mem.mpr h),(edge i j J).mpr yj,v,yz,
      (lit_iff Z C e inj all hw nat alpha hi).mp yes⟩
  intro hit y hy z hz
  obtain ⟨j,hj,rfl⟩ := (all w y).mp hy
  obtain ⟨k,hk,rfl⟩ := (all w z).mp hz
  obtain_dep ⟨i,hi,ik,ij,v,iv,yes⟩ := hit j hj k hk
  exact ⟨e i,mem.mpr hi,fun h => ik (mem.mp h),(edge i j J).mp ij,e v,iv,
    (lit_iff Z C e inj all hw nat alpha hi).mpr yes⟩

end RandomCode
end InfinitaryCombinatorics.CountableSupport
