import Formalizations.CHBracket.RowReflection

/-!
# The κ-chain condition at the inaccessible length

An entire antichain lies in a strict prefix. Its cardinal bound
can depend on the antichain. The second theorem counts it there by
assigning distinct refinements from a small dense set.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Run
variable {κ : S.Domain} (P : Run S κ)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))

variable {D V A : S.Domain}

theorem antichain_prefix (lt : Inaccessible_d I κ) (h : P.Row κ D V)
    (few : P.ShortRows κ) (anti : Antichain_d S D V D A) :
    ∃ a C T, S.mem a κ ∧ P.Row a C T ∧ S.MemberSubset A C := by
  obtain ⟨a,ha,tall,close⟩ := reflecting_cut P.z P.hw P.first_regular.1 lt.2.1
    P.first_regular.2 (P.first_lt lt) (fun _ => P.reflect lt h few anti)
  obtain ⟨C,T,hc,ht⟩ := prefix_rows P.z P.it.1 h.1 ha
  have r : P.Row a C T := ⟨hc,ht⟩
  have link := P.linked r h (P.ordinal.transitive.memberSubset ha)
  refine ⟨a,C,T,ha,r,fun p pa => ?_⟩
  have hp := (anti.1 p pa).1
  obtain ⟨x,hx,rest⟩ := link.restrict p hp
  obtain ⟨α,B,k,b,xb⟩ := row_early P.z P.it.1 P.it.2.1 tall.1.1 hc ht (Tall_d.bound P.z tall) hx
  obtain ⟨β,j,B',R,E,b',hr,dense,response⟩ := close α k
  have eq := P.it.1.conditions.2.1.2 α B' B b' b
  subst B'
  obtain ⟨q,qe,qx⟩ := dense x xb
  have small := P.linked ⟨b,hr⟩ r (tall.1.1.transitive.memberSubset k)
  have hq := small.mem q qx.1
  have le := (small.order q x qx.1 xb).mpr qx.2.2
  obtain ⟨L,i,y,ya,yl,cmp⟩ := response q qe ⟨p,pa,splice_below P.z link hp rest hq le⟩
  obtain ⟨W,w⟩ := (P.it.1.relations.2.2 β).mp ((P.it.1.conditions.2.2 β).mpr ⟨L,i⟩)
  have hy := (P.linked ⟨i,w⟩ r (tall.1.1.transitive.memberSubset j)).mem y yl
  have same := anti.2 p y pa ya (splice_compatible P.z link (P.stable r).1.order
    (P.stable h).1.order hp hx rest hq le hy cmp)
  exact same.symm ▸ hy

theorem chain (count : CountableModels.SetForcing.Enumerated S)
    (lt : Inaccessible_d I κ) (h : P.Row κ D V) (anti : Antichain_d S D V D A) :
    SmallSet_d I κ A := by
  have z := ZFC.models_zf_l P.z
  have few := P.short_rows count lt
  obtain ⟨a,C,T,k,r,sub⟩ := P.antichain_prefix lt h few anti
  obtain ⟨E,g⟩ := few a k C T r.1 r.2
  have link := P.linked r h (P.ordinal.transitive.memberSubset k)
  let ρ := (Definable.nilEnv T).push T
  let φ : BinarySchema 1 := { code := closedₛ entry_m .newest (.bound 1) (.bound 2) }
  have read p q : φ.denote ρ p q ↔ Entry_d S q p T :=
    readₛ entry_sat_l S P.z.1 ((ρ.push p).push q) .newest (.bound 1) (.bound 2)
  obtain ⟨J,fn,law⟩ := ZFC.uniformize_formula_l I P.z φ ρ (X := A) (Y := E) (by
    intro p hp
    obtain ⟨q,m,_,t⟩ := g.2.2 p (sub p hp)
    exact ⟨q,m,(read p q).mpr t⟩)
  refine SmallSet_d.mono P.z g.2.1 ⟨J,fn,?_⟩
  intro p q x px qx
  have hp := fn.input_mem_of_pairMember px
  have hq := fn.input_mem_of_pairMember qx
  have hx := g.1 x (fn.output_mem_of_pairMember px)
  have xd := link.mem x hx
  exact anti.2 p q hp hq ⟨x,⟨xd,fun e => KP.mem_irrefl_d (ZF.modelsKP z) D (e ▸ xd),
    (link.order x p hx (sub p hp)).mpr ((read p x).mp (law p x px))⟩,
    (link.order x q hx (sub q hq)).mpr ((read q x).mp (law q x qx))⟩

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
