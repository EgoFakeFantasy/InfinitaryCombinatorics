import Formalizations.CHBracket.ClauseAbsolute
import Formalizations.CHBracket.ColorSeed
import Formalizations.CHBracket.ShortGround
import Formalizations.CHBracket.LabelCells

/-!
# Building the table in the source and reading it in both models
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
open Cuts.Reflection Palette

namespace TransitiveModel
variable (M : TransitiveModel S)

theorem make_index (U B R N d Y F X C : M.X.Domain) (n : S.MemberSubset N.val U.val) :
    ∃ D : M.X.Domain, Index_d (S := S) U.val B.val R.val N.val d.val Y.val F.val X.val C.val D.val := by
  have K := ZFCMinus.models_kp_l M.theory
  have sep : Sep_schema_d M.X := M.separation
  obtain ⟨T,t⟩ := space K U B
  obtainₛ D, e := ⟪z ∈ T | ∃ j r p, box_sat_l(z,j,r,r,p) ∧
    clause_sat_l(B,R,N,d,Y,F,X,C,j,r,p)⟫ via sep
  refine ⟨D,(M.clause_index ..).mp ?_⟩
  intro j m r k p h
  exact encoded K t (P := Clause_d (S := M.X) B R N d Y F X C) e m (n _ k) h

theorem make_column (U B X k : M.X.Domain) :
    ∃ F : M.X.Domain, Cuts.Reflection.Column_d (S := S) U.val B.val X.val k.val F.val ∧
      ∀ i p, Rd_entry_d i p F.val → S.mem i U.val ∧ S.mem p B.val := by
  have K := ZFCMinus.models_kp_l M.theory
  have sep : Sep_schema_d M.X := M.separation
  obtain ⟨T,t⟩ := KP.kprod_exists_l K U B
  obtainₛ F, f := ⟪z ∈ T | ∃ i p, kpair0_sat_l(z,i,p) ∧ cell_sat_l(X,i,k,k,p)⟫ via sep
  have h : Table U B F (fun i p => Cell_d (S := M.X) X i k k p) := cut_table K t f
  refine ⟨F,(M.column ..).mp ?_,?_⟩
  · exact fun i m p n => (h.2 _ _).trans ((and_iff_right m).trans (and_iff_right n))
  intro i p a
  have u := (h.2 ⟨i,M.edge_key (F := F) a⟩ ⟨p,M.edge_val (F := F) a⟩).mp ((M.entry ..).mpr a)
  exact ⟨u.1,u.2.1⟩

end TransitiveModel

namespace Lifted
variable (T : Lifted S κ w) {d N Y k : S.Domain}
    (c : T.Paint d) (X : T.M₀.X.Domain)

theorem index_both (m : S.mem N κ) (y : S.mem Y κ) (F : T.M₀.X.Domain) :
    ∃ D : T.M₀.X.Domain,
      Index_d (S := S) κ T.ground.B T.ground.R N d Y F.val X.val c.A.val D.val ∧
      Index_d (S := S) T.κ₁ T.first.B T.first.R N d Y (T.A.j F).val (T.A.j X).val c.first
        (T.A.j D).val := by
  let I : T.M₀.X.Domain := ⟨_,T.W.small m⟩
  let B : T.M₀.X.Domain := ⟨_,T.W.small y⟩
  let a : T.M₀.X.Domain := ⟨_,T.W.small c.dk⟩
  obtain ⟨D,t⟩ := T.M₀.make_index T.W.K T.B T.R I a B F X c.A (T.W.ord.transitive.memberSubset m)
  have h := (T.j₁.clause_index T.W.K T.B T.R I a B F X c.A D).mp t
  have h₁ : (T.j₁.map I).val = N := T.A.fixes m
  have h₂ : (T.j₁.map B).val = Y := T.A.fixes y
  have h₃ : (T.j₁.map a).val = d := T.A.fixes c.dk
  rw [h₁,h₂,h₃] at h
  exact ⟨D,t,h⟩

theorem columns (m : S.mem k κ) :
    ∃ F : T.M₀.X.Domain,
      (∀ i p, Rd_entry_d i p F.val ↔ S.mem i κ ∧ T.ground.Has p ∧ Cell_d (S := S) X.val i k k p) ∧
      ∀ p, T.first.Has p → (Rd_entry_d κ p (T.A.j F).val ↔
        Cell_d (S := S) (T.A.j X).val κ k k p) := by
  let a : T.M₀.X.Domain := ⟨_,T.W.small m⟩
  obtain ⟨F,t,v⟩ := T.M₀.make_column T.W.K T.B X a
  have h := (T.j₁.column T.W.K T.B X a F).mp t
  have e : (T.j₁.map a).val = k := T.A.fixes m
  rw [e] at h
  refine ⟨F,?_,h _ T.move⟩
  intro i p
  constructor
  · intro q
    obtain ⟨l,b⟩ := v _ _ q
    exact ⟨l,b,(t _ l _ b).mp q⟩
  exact fun ⟨l,b,q⟩ => (t _ l _ b).mpr q

end Lifted

end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
