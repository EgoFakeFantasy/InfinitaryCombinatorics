import EDPromiseStep

/-! Simultaneous closure of all assigned countable sequences of promises in the prefix extension. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Eventual
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
variable (idx : Indices_d pairs w γ μ H F R) (filters : Available_d pairs w H A)
    (seed : Matrix.BaireRows_d pairs w γ S)
include idx filters seed

/-- The recursion takes place in the prefix extension. F is still
the checked set of ground lists. S and the ultrafilters may be new. -/
theoremₛ close (hw : M.IsOmega w) (om : ord μ) (gm : M.MemberSubset γ μ) :
    ∃ D, Closed_d pairs w μ R A S D := by
  let ρ := (((((Definable.nilEnv w).push w).push γ).push R).push A).push S
  let φ : BinarySchema 5 := {
    code := closedₛ grow_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel D g : φ.denote ρ D g ↔ Grow_d pairs w γ R A S D g :=
    readₛ grow_sat_l pairs Z.1 ((ρ.push D).push g)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have valid {D i} (run : M.IsRecursiveSequence pairs (φ.denote ρ) D i) :
      ∀ j g, ent j g D → func g w w := by
    intro j g jg
    obtain_dep ⟨U,_,ok⟩ := run.2 j ((run.1.2.2 j).mpr ⟨g,jg⟩) g jg
    exact ((rel U g).mp ok).1
  obtain_dep ⟨D,run⟩ := ZFC.transfinite_dependent_choice_l pairs Z hw om φ ρ (by
    intro i Q _ part
    obtain_dep ⟨g,ok⟩ := grow Z idx filters seed part.1 (valid part)
    exact ⟨g,(rel Q g).mpr ok⟩)
  obtainₛ Y,space := ⟪w ⟶ w⟫ using pairs
  have fn : func D μ Y := by
    refine ⟨run.1.2.1,run.1.2.2,fun i hi => ?_⟩
    obtain_dep ⟨g,ig⟩ := (run.1.2.2 i).mp hi
    exact ⟨g,(space g).mpr (valid run i g ig),ig⟩
  refine ⟨D,⟨⟨Y,fn⟩,valid run⟩,?_,?_⟩
  · intro v hv
    obtain_dep ⟨_,fs⟩ := seed.1
    obtain_dep ⟨i,g,key⟩ := fs.1.1 v hv
    have ig : ent i g S := ⟨v,key,hv⟩
    have hi := fs.input_mem_of_pairMember ig
    obtain_dep ⟨f,_,if'⟩ := fn.2.2 i (gm i hi)
    obtain_dep ⟨U,cut,ok⟩ := run.2 i (gm i hi) f if'
    have same := fs.1.2 i g f ig ((((rel U f).mp ok).2 i (run.restriction (gm i hi) cut).1).1 hi)
    subst f
    obtain_dep ⟨u,tag,hu⟩ := if'
    exact kpair_unique_l M Z.1 tag key ▸ hu
  intro h f i U g key hu ig n hn y hy no
  have hi := fn.input_mem_of_pairMember ig
  obtain_dep ⟨Q,cut,ok⟩ := run.2 i hi g ig
  obtain_dep ⟨B,hb,guard⟩ := (((rel Q g).mp ok).2 i
    (run.restriction hi cut).1).2 h f U key hu n hn y hy no
  refine ⟨B,hb,?_⟩
  rintro k hk ⟨j,x,kj,jx,ny⟩
  exact guard k hk ⟨j,x,kj,(cut.2 j x).mpr ⟨(idx.2.2 h f i key).2 k j kj,jx⟩,ny⟩

end Guardrail.Eventual
end InfinitaryCombinatorics.CountableSupport
