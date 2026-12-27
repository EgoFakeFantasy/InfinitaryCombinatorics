import Formalizations.CHBracket.RowInduction

/-!
# Reflection without a uniform bound on prefix densities

For each fixed earlier row use its own small set of representatives
to bound the stages of compatibility witnesses. This gives the
relation needed by the stationary-set argument in CountableSupport.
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

theorem first_regular : S.mem P.ω P.X ∧ S.IsRegularCardinal I P.X := by
  have z := ZFC.models_zf_l P.z
  obtain ⟨f,b⟩ := ZF.exists_identityBijection z I P.ω
  exact ⟨(P.one.2 _ (P.hw.isOrdinal (ZF.modelsKP z))).mpr ⟨f,b.1⟩,
    ZFC.hartogs_regular_l I P.z P.hw ⟨ZF.omega_cardinal_l I z P.hw,f,b.1⟩ P.one⟩

theorem early (lt : Inaccessible_d I κ) (h : P.Row κ D V) {p} (hp : S.mem p D) :
    ∃ i B, S.mem i κ ∧ Entry_d S i B P.F ∧ S.mem p B :=
  row_early P.z P.it.1 P.it.2.1 P.ordinal h.1 h.2
    (fun _ => regular_cut P.z lt.2.1 (P.omega_lt lt)) hp

theorem reflect (lt : Inaccessible_d I κ) (h : P.Row κ D V)
    (few : P.ShortRows κ) (anti : Antichain_d S D V D A) {α} (a : S.mem α κ) :
    ∃ β, S.mem β κ ∧ Reflect_d S P.F P.G D V A α β := by
  have z := ZFC.models_zf_l P.z
  obtain ⟨B,R,hb,hr⟩ := prefix_rows P.z P.it.1 h.1 a
  obtain ⟨E,r⟩ := few α a B R hb hr
  obtain ⟨μ,u,_,size,dense⟩ := Reps_d.basis P.z r
  let ρ := ((((Definable.nilEnv P.F).push P.F).push D).push V).push A
  let φ : BinarySchema 4 := {
    code := closedₛ witnessRow_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read q i : φ.denote ρ q i ↔ WitnessRow_d S P.F D V A q i :=
    readₛ witnessRow_sat_l S P.z.1 ((ρ.push q).push i)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨J,fn,law⟩ := ZFC.uniformize_formula_l I P.z φ ρ (X := E) (Y := κ) (by
    intro q _
    by_cases hit : ∃ p, S.mem p A ∧ Cmp_d S D V D q p
    · obtain ⟨p,pa,cmp⟩ := hit
      obtain ⟨i,C,hi,ic,pc⟩ := P.early lt h (anti.1 p pa).1
      exact ⟨i,hi,(read q i).mpr (fun _ => ⟨C,ic,p,pa,pc,cmp⟩)⟩
    exact ⟨α,a,(read q α).mpr (fun x => (hit x).elim)⟩)
  obtain ⟨X,ran⟩ := ZF.exists_range_of_setFunction z I fn.1 fn.2.1
  have sub : S.MemberSubset X κ := fun i hi =>
    ((ran i).mp hi).elim fun _ qi => fn.output_mem_of_pairMember qi
  obtain ⟨β,k,cut⟩ := regular_cut P.z lt.2.1 u sub
    (small_range P.z (P.ordinal.mem u) size fn.1 fn.2.1 ran)
  obtain ⟨C,T,hc,ht⟩ := prefix_rows P.z P.it.1 h.1 k
  refine ⟨β,k,B,R,E,hb,hr,?_,?_⟩
  · intro p hp
    obtain ⟨q,qp,qe⟩ := dense p hp
    exact ⟨q,qe,qp⟩
  intro q qe hit
  obtain ⟨i,_,qi⟩ := fn.2.2 q qe
  obtain ⟨B',ib,p,pa,px,cmp⟩ := (read q i).mp (law q i qi) hit
  obtain ⟨R',ir⟩ := (P.it.1.relations.2.2 i).mp ((P.it.1.conditions.2.2 i).mpr ⟨B',ib⟩)
  have link := P.linked ⟨ib,ir⟩ ⟨hc,ht⟩
    ((P.ordinal.mem k).transitive.memberSubset (cut i ((ran i).mpr ⟨q,qi⟩)))
  exact ⟨C,hc,p,pa,link.mem p px,cmp⟩

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
