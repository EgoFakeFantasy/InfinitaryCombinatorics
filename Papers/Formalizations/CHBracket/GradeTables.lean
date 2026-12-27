import Formalizations.CHBracket.GradeBoxes

/-!
# Marked indices and the two tables for the numbered iteration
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

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette

variable (I : kpair_convention_l.Interpretation S) (K : S.Models KP) in
set_predicate EvenStage_d / evenStage_m (i) in S using I, K :=
  ⟪∃ x, oc_tag_sat_l[0] (x,i)⟫

def Marked (I : kpair_convention_l.Interpretation S) (κ E : S.Domain) :=
  ∀ i, S.mem i E ↔ S.mem i κ ∧ EvenStage_d I i

set_predicate Marks_d / marks_m (κ E) in S :=
  ⟪(∀ i ∈ E, i ∈ κ) ∧ (∀ i ∈ κ, (∀ x ∈ i, ∃ y ∈ i, x ∈ y) → i ∈ E)⟫

theorem marks_delta {n} (κ E : Term n) : (marks_m κ E).IsDelta0 :=
  .conj (.forallMem _ (.mem ..)) <| .forallMem _ <|
    .imp (.forallMem _ <| .existsMem _ (.mem ..)) (.mem ..)

include Z

theoremₛ marks (o : S.IsOrdinal κ) (v : Marked pairs κ E) : Marks_d (S := S) κ E := by
  refine ⟨fun _ h => ((v _).mp h).1,?_⟩
  intro i ik m
  refine (v _).mpr ⟨ik,?_⟩
  obtain ⟨γ,a | a⟩ := parity Z (o.mem ik)
  · exact ⟨γ,a⟩
  obtain ⟨_,_,_,r,_,one,_,_,add⟩ := a
  have s := (ZF.ordinalAddition_one_iff zf pairs one).mp add
  obtain ⟨y,yi,ry⟩ := m _ s.predecessor_mem
  rcases (s _).mp yi with yr | eq
  · exact (KP.mem_irrefl_d kp r (((o.mem ik).mem s.predecessor_mem).transitive _ yr _ ry)).elim
  exact (KP.mem_irrefl_d kp r ((eq _).mp ry)).elim

theoremₛ make_grades (ready : Ready_d pairs κ) (F G T b : S.Domain) :
    ∃ E M N, Light_d pairs κ E ∧ Light_d pairs κ M ∧ Light_d pairs κ N ∧
      Marked pairs κ E ∧ BoxTable (S := S) κ M (RawDuo_d pairs F G T) ∧
      BoxTable (S := S) κ N (RawGuard_d pairs F G T b) := by
  obtainₛ E, e := ⟪i ∈ κ | evenStage_sat_l(i)⟫ using pairs
  obtain ⟨W,w₀⟩ := box_space Z κ κ κ
  obtainₛ M, d := ⟪z ∈ W | ∃ i p q r, box_sat_l(z,i,p,q,r) ∧ rawDuo_sat_l(F,G,T,i,p,q,r)⟫ using pairs
  obtainₛ N, g := ⟪z ∈ W | ∃ i m p q, box_sat_l(z,i,m,p,q) ∧ rawGuard_sat_l(F,G,T,b,i,m,p,q)⟫ using pairs
  have space : Supported (S := S) κ κ κ W := fun z => (w₀ z).mp
  have md := box_table Z (f := RawDuo_d pairs F G T) ready space (fun z => (w₀ z).mpr) d
  have ng := box_table Z (f := RawGuard_d pairs F G T b) ready space (fun z => (w₀ z).mpr) g
  exact ⟨E,M,N,subset_light Z ready.1 (fun i h => ((e i).mp h).1),
    md.1,ng.1,e,md.2,ng.2⟩

end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
