import Formalizations.CHBracket.LiftedSigma
import Formalizations.CHBracket.RelativePrepared

/-!
# Choosing the source after coding the actual iteration

The extra parameter is arbitrary in the hereditary size bound. The
chosen source contains this parameter, the inaccessible rank segment
and all three ordinal tables simultaneously.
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

variable {κ X Y A B R Q : S.Domain}
variable {D V E F G H L i j p q r a b : S.Domain}

include Z in
theoremₛ with_tables (r : Ready_d pairs κ) {w x} (hw : S.IsOmega w)
    (t : Light_d pairs κ x) (b : S.MemberSubset B κ)
    (u : GridSubset (S := S) κ R) (v : GridSubset (S := S) κ L) :
    ∃ W : Frame (S := S) κ, S.mem x W.U ∧ S.mem B W.U ∧ S.mem R W.U ∧ S.mem L W.U ∧
      OmegaClosed_d (S := S) W.U w ∧ ∃ V, V_d pairs κ V ∧ S.mem V W.U := by
  obtain ⟨h,_,d,V,a,c,get⟩ := r
  have eq := Z.1.eq_of_same_members d w (fun i => ⟨a.2 w hw.1 i,hw.2 d a.1 i⟩)
  subst d
  obtain ⟨Y,y,q⟩ := grid_code zf h R
  obtain ⟨T,m,p⟩ := grid_code zf h L
  obtain ⟨H,e,xy,xt,j⟩ := together Z h (subset_light Z h y) (subset_light Z h m)
  obtain ⟨J,f,hx,hb,k⟩ := together Z h t (subset_light Z h b)
  obtain ⟨I,n,ih,ij,l⟩ := together Z h (transitive_light Z h e j) (transitive_light Z h f k)
  obtain ⟨U,D,s,mV,mi,g,_⟩ := get I (transitive_light Z h n l)
  let W := loadFrame Z h s g
  have mh := W.down mi ih
  have mj := W.down mi ij
  exact ⟨W,W.down mj hx,W.down mj hb,W.decode u (W.down mh xy) q,
    W.decode v (W.down mh xt) p,s.2.2.2.2,V,c,mV⟩

namespace Run
variable (P : Run S κ)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))

theorem lift_codes (r : Ready_d I κ) (h : P.Row κ D V)
    (C : Presentation I κ D V P.F B R L F) {x} (t : Light_d I κ x) :
    ∃ T : Cuts.Lifted S κ P.ω, S.mem x T.W.U ∧
      T.ground.B = B ∧ T.ground.R = R ∧ T.ground.L = L ∧
      ∃ A, V_d I κ A ∧ S.mem A T.W.U := by
  obtain ⟨W,m,b,u,v,c,g⟩ := with_tables P.z r P.hw t C.sub (C.grids (z := P.z)).1 (C.grids (z := P.z)).2
  let T : Cuts.Lifted S κ P.ω :=
    ⟨W,W.single.power P.hw (W.single_meets P.hw c),
      W.double.power P.hw (W.double_meets P.hw c),P.hw,c,⟨_,b⟩,⟨_,u⟩,⟨_,v⟩,
      P.laws h C r.2.1,Cuts.tall P.z r.2.1 (P.omega_lt r.2.1),P.supports h C⟩
  exact ⟨T,m,rfl,rfl,rfl,g⟩

theorem lifted (r : Ready_d I κ) (h : P.Row κ D V) {x} (t : Light_d I κ x) :
    ∃ T : Cuts.Lifted S κ P.ω, ∃ F, S.mem x T.W.U ∧
      Presentation I κ D V P.F T.ground.B T.ground.R T.ground.L F ∧
      ∃ A, V_d I κ A ∧ S.mem A T.W.U := by
  obtain ⟨B,R,L,F,C⟩ := P.presentation r.2.1 h
  obtain ⟨T,m,rfl,rfl,rfl,u⟩ := P.lift_codes r h C t
  exact ⟨T,F,m,C,u⟩

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
