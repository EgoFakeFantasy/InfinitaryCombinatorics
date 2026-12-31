import Formalizations.CHBracket.RowRepresentatives
import Formalizations.CHBracket.AlternatingHistory

/-!
# Simultaneous representatives for earlier rows

The collection and the union are sets in the ground. Below κ,
regularity bounds the union strictly below κ. At κ itself the same
construction gives a weak bound by κ.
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

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Chosen_d / chosen_m (κ F G i E) in S using I :=
  ⟪∃ B R, entry_sat_l(i,B,F) ∧ entry_sat_l(i,R,G) ∧ reps_sat_l(κ,B,R,E)⟫

namespace Run
variable {κ : S.Domain} (P : Run S κ)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))
variable {γ D V : S.Domain}

def ShortRows (γ : S.Domain) : Prop := ∀ i, S.mem i γ → FewAt_d I κ P.F P.G i

def Catalog (γ E : S.Domain) : Prop :=
  ∀ i B R, S.mem i γ → P.Row i B R → ∀ p, S.mem p B →
    ∃ q, S.mem q E ∧ S.mem q B ∧ Entry_d S p q R ∧ Entry_d S q p R

theorem index {i B R} (h : P.Row i B R) : S.mem i P.δ :=
  (P.it.1.conditions.2.2 i).mpr ⟨_,h.1⟩

theorem picked (h : P.Row γ D V) (few : P.ShortRows γ) :
    ∃ H E, S.CardinalLessOrEqual I H γ ∧ (∀ A, S.mem A H → SmallSet_d I κ A) ∧
      S.IsUnionOf E H ∧ S.MemberSubset E D ∧
      (∀ i B R, S.mem i γ → P.Row i B R → ∃ A, S.mem A H ∧ Reps_d I κ B R A) ∧
      P.Catalog γ E := by
  have z := ZFC.models_zf_l P.z
  have ord := P.it.1.conditions.1.mem (P.index h)
  obtain ⟨Q,pow⟩ := ZF.exists_powerSet z D
  let η := (((Definable.nilEnv κ).push κ).push P.F).push P.G
  let φ : BinarySchema 3 := {
    code := closedₛ chosen_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i A : φ.denote η i A ↔ Chosen_d I κ P.F P.G i A :=
    readₛ chosen_sat_l I P.z.1 ((η.push i).push A)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨G,fn,law⟩ := ZFC.uniformize_formula_l I P.z φ η (X := γ) (Y := Q) (by
    intro i hi
    obtain ⟨B,R,r⟩ := P.row (P.it.1.conditions.1.transitive _ (P.index h) _ hi)
    obtain ⟨A,f⟩ := few i hi B R r.1 r.2
    have link := P.linked r h (ord.transitive.memberSubset hi)
    exact ⟨A,(pow A).mpr (fun x t => link.mem x (f.1 x t)),(read i A).mpr ⟨B,R,r.1,r.2,f⟩⟩)
  obtain ⟨H,ran⟩ := ZF.exists_range_of_setFunction z I fn.1 fn.2.1
  obtain ⟨E,un⟩ := KP.exists_union (ZF.modelsKP z) H
  obtain ⟨id,b⟩ := ZF.exists_identityBijection z I γ
  have all : ∀ i B R, S.mem i γ → P.Row i B R → ∃ A, S.mem A H ∧ Reps_d I κ B R A := by
    intro i B R hi r
    obtain ⟨A,_,a⟩ := fn.2.2 i hi
    obtain ⟨C,T,c,t,g⟩ := (read i A).mp (law i A a)
    obtain ⟨rfl,rfl⟩ := P.unique r (show P.Row i C T from ⟨c,t⟩)
    exact ⟨A,(ran A).mpr ⟨i,a⟩,g⟩
  refine ⟨H,E,small_range P.z ord ⟨id,b.1⟩ fn.1 fn.2.1 ran,?_,un,?_,all,?_⟩
  · intro A t
    obtain ⟨i,u⟩ := (ran A).mp t
    obtain ⟨_,_,_,_,r⟩ := (read i A).mp (law i A u)
    exact r.2.1
  · intro x t
    obtain ⟨A,u,v⟩ := (un x).mp t
    obtain ⟨_,a⟩ := (ran A).mp u
    exact (pow A).mp (fn.output_mem_of_pairMember a) x v
  intro i B R hi r p hp
  obtain ⟨A,ha,g⟩ := all i B R hi r
  obtain ⟨q,qa,eq⟩ := g.2.2 p hp
  exact ⟨q,(un q).mpr ⟨A,ha,qa⟩,g.1 q qa,eq⟩

theorem small_catalog (lt : Inaccessible_d I κ) (h : P.Row γ D V) (i : S.mem γ κ)
    (few : P.ShortRows γ) : ∃ E, SmallSet_d I κ E ∧ P.Catalog γ E := by
  obtain ⟨H,E,u,s,r,_,_,c⟩ := P.picked h few
  exact ⟨E,SmallSet_d.union P.z lt ⟨γ,i,u⟩ r s,c⟩

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
