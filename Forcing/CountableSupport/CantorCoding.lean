import CantorDyadic
import YesMetaZFC.SetTheory.Descriptive.Topology.Completion

/-! Read a bit pattern as the marked coordinates of a YesMetaZFC Cantor real. -/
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

open YesMetaZFC.SetTheory.Descriptive

section
variable (M : Structure.{u})

set_predicate Marked_d / marked_m (w a f x) in M :=
  ⟪∀ i, i ∈ x ↔ i ∈ w ∧ entry_sat_l(i,a,f)⟫

set_predicate Pull_d / pull_m (C w a X Y) in M :=
  ⟪∀ f, f ∈ Y ↔ f ∈ C ∧ ∃ x ∈ X, Marked_d(w,a,f,x)⟫
end

include Z in
theoremₛ mark (power : pow P w) (a f : M.Domain) :
    ∃ x, M.mem x P ∧ Marked_d M w a f x := by
  obtainₛ x,read := ⟪i ∈ w | entry_sat_l(i,a,f)⟫
  exact ⟨x,(power x).mpr (fun i h => ((read i).mp h).1),read⟩

include Z in
theoremₛ unique_mark (e : Marked_d M w a f x) (d : Marked_d M w a f y) : x = y :=
  Z.1.eq_of_same_members _ _ fun i => (e i).trans (d i).symm

theoremₛ code (alphabet : ∀ x, M.mem x D ↔ x = a ∨ x = b) (ne : a ≠ b)
    (space : M.IsFunctionSpace pairs C w D) (sub : M.MemberSubset x w) :
    ∃ f, M.mem f C ∧ Marked_d M w a f x := by
  obtainₛ f,fn,read := ⟪i ∈ w ↦ y ∈ D | (i ∈ x ∧ y = a) ∨ (i ∉ x ∧ y = b)⟫ using pairs
  case total =>
    intro i _
    by_cases h : M.mem i x
    · exact ⟨a,.inl ⟨h,rfl⟩⟩
    exact ⟨b,.inr ⟨h,rfl⟩⟩
  case unique =>
    rintro i _ u v (⟨h,rfl⟩ | ⟨h,rfl⟩) (⟨k,rfl⟩ | ⟨k,rfl⟩)
    · rfl
    · exact (k h).elim
    · exact (h k).elim
    rfl
  case bound =>
    intro _ y _ h
    exact (alphabet y).mpr (h.imp And.right And.right)
  refine ⟨f,(space f).mpr fn,?_⟩
  intro i
  exact ⟨fun h => ⟨sub i h,(read i a).mpr ⟨sub i h,.inl ⟨h,rfl⟩⟩⟩,fun e =>
    ((read i a).mp e.2).2.elim And.left fun h => (ne h.2).elim⟩

include Z in
theoremₛ pull_mem (pull : Pull_d M C w a X Y) (hf : M.mem f C)
    (e : Marked_d M w a f x) : M.mem f Y ↔ M.mem x X := by
  refine ⟨?_,fun h => (pull f).mpr ⟨hf,x,h,e⟩⟩
  intro h
  obtain_dep ⟨_,y,hy,d⟩ := (pull f).mp h
  exact unique_mark Z d e ▸ hy

theoremₛ pull_open (hw : M.IsOmega w) (power : pow P w) (space : M.IsFunctionSpace pairs C w D)
    (seq : Fseq_space_d pairs w D S) (op : Open_d M w P X) (pull : Pull_d M C w a X Y) :
    Descriptive.Open_d (M := M) S C Y := by
  refine ⟨fun f hf => ((pull f).mp hf).1,?_⟩
  intro f hf
  obtain_dep ⟨fc,x,hx,fx⟩ := (pull f).mp hf
  obtain_dep ⟨n,hn,inside⟩ := op.2 x hx
  have ff := (space f).mp fc
  obtain_dep ⟨s,fs,rest,_⟩ := ds_prefix_l pairs zf hw ff hn
  refine ⟨s,(seq s).mpr ⟨n,hn,fs⟩,(ds_restrict_iff_l pairs fs ff.1).mp rest,?_⟩
  intro g hg sg
  have h := (ds_agree_restrict_l pairs rest).mpr
    ((ds_restrict_iff_l pairs fs ((space g).mp hg).1).mpr sg)
  obtain_dep ⟨y,hy,gy⟩ := mark Z power a g
  refine (pull_mem Z pull hg gy).mpr (inside y hy ?_)
  intro i hi
  exact (fx i).trans ((and_congr Iff.rfl (h i a hi)).trans (gy i).symm)

end CantorMass
end InfinitaryCombinatorics.CountableSupport
