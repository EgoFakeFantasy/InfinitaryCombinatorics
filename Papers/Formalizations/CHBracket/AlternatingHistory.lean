import Formalizations.CHBracket.AlternatingCoordinates
import Intermediate

/-!
# The full history over an arbitrary ground

All rows have the same empty condition. Their orders, restriction maps,
and countable supports are the ones constructed by the row recursion.
No external well-foundedness of the ordinal of stages is used.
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

structure Run (S : Structure.{1}) (κ : S.Domain) where
  z : S.Models ZFC
  ω : S.Domain
  X : S.Domain
  δ : S.Domain
  b : S.Domain
  F : S.Domain
  G : S.Domain
  hw : S.IsOmega ω
  one : S.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))) X ω
  next : S.SuccessorOf δ κ
  it : Row_iteration_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))) true ω b rule
    (env ω X) δ F G

include Z in
theoremₛ build {κ} (o : S.IsOrdinal κ) : Nonempty (Run S κ) := by
  obtainₛ ω, hw := ⟪ωₛ[S]⟫
  obtain ⟨X,one⟩ := ZF.exists_hartogsNumber zf pairs ω
  obtainₛ δ, next := ⟪succₛ(κ)⟫
  obtain ⟨r,p⟩ := proper_rule Z hw X
  obtain ⟨b,F,G,it,_⟩ := row_iteration_proper_exists_l Z hw (KP.successor_isOrdinal kp o next) r p
  exact ⟨⟨Z,ω,X,δ,b,F,G,hw,one,next,it⟩⟩

namespace Run
variable {κ : S.Domain} (P : Run S κ)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))

def Row (i B R : S.Domain) := Entry_d S i B P.F ∧ Entry_d S i R P.G

theorem row {i} (h : S.mem i P.δ) : ∃ B R, P.Row i B R := by
  obtain ⟨B,b⟩ := (P.it.1.conditions.2.2 i).mp h
  obtain ⟨R,r⟩ := (P.it.1.relations.2.2 i).mp h
  exact ⟨B,R,b,r⟩

theorem last : ∃ D V, P.Row κ D V := P.row P.next.predecessor_mem

include P in
theorem ordinal : S.IsOrdinal κ := P.it.1.conditions.1.mem P.next.predecessor_mem

theorem stable {i B R} (h : P.Row i B R) :
    Row_stage_d S i B R P.b ∧ Proper_d I P.ω B R B := by
  obtain ⟨r,p⟩ := proper_rule P.z P.hw P.X
  exact ⟨P.it.1.stages i B R h.1 h.2,row_iteration_proper_l P.z P.hw r p P.it i B R h.1 h.2⟩

theorem unique {i B R C T} (h : P.Row i B R) (g : P.Row i C T) : B = C ∧ R = T :=
  ⟨P.it.1.conditions.2.1.2 i B C h.1 g.1,P.it.1.relations.2.1.2 i R T h.2 g.2⟩

theorem linked {i j B R D V} (h : P.Row i B R) (g : P.Row j D V)
    (ij : S.MemberSubset i j) : Row_link_d I i B R D V :=
  P.it.1.links i j B R D V h.1 h.2 g.1 g.2 ij

theorem reads {cf D V} {U : S.Domain → Prop} (h : P.Row κ D V)
    (c : S.IsCofinality I cf κ) (large : S.mem P.ω cf) (gen : Generic_d S D V D U) :
    CountableSupport.Reads P.z P.ω κ P.F P.G P.b D V U := by
  obtain ⟨r,p⟩ := proper_rule P.z P.hw P.X
  exact read_reals P.z P.hw r p P.it c large h.1 h.2 gen

theorem successor_step {α β D V} (d : S.SuccessorOf β α) (h : P.Row β D V) :
    ∃ F G, S.IsRestrictionOf I F P.F β ∧ S.IsRestrictionOf I G P.G β ∧
      S.IsOrdinal β ∧ rule.denote (row_rule_env_l (env P.ω P.X) β F G P.b) D V := by
  have z := ZFC.models_zf_l P.z
  obtain ⟨F,G,f,g,i,r⟩ := row_iteration_step_l z P.hw
    (proper_rule P.z P.hw P.X).1 P.it h.1 h.2
  rcases r with ⟨_,a⟩ | lim
  · rw [row_rule_env_cons_l (env P.ω P.X) β F G P.b] at a
    exact ⟨F,G,f,g,i.1.conditions.1,a⟩
  · exact (successor_not_union_l (i.1.conditions.1.mem d.predecessor_mem) d lim.sup).elim

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
