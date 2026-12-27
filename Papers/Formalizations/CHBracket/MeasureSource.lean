import Formalizations.CHBracket.MeasureExtension

/-!
# Keeping the short-sequence hypothesis when choosing a presentation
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

variable {κ X Y A B R C Q : S.Domain}

variable {D V E F G H L i j p q r a b : S.Domain}

include Z in
theoremₛ short_tables (h : StrongAt_d S κ) {x} (t : Light_d pairs κ x)
    (b : S.MemberSubset B κ) (u : GridSubset (S := S) κ R) (v : GridSubset (S := S) κ L) :
    ∃ W : Source (S := S) κ, S.mem x W.U ∧ S.mem B W.U ∧ S.mem R W.U ∧ S.mem L W.U ∧
      ∃ V, V_d pairs κ V ∧ S.mem V W.U := by
  obtain ⟨Y,y,q⟩ := grid_code zf h.1 R
  obtain ⟨T,m,p⟩ := grid_code zf h.1 L
  obtain ⟨H,e,xy,xt,j⟩ := together Z h.1 (subset_light Z h.1 y) (subset_light Z h.1 m)
  obtain ⟨J,f,hx,hb,k⟩ := together Z h.1 t (subset_light Z h.1 b)
  obtain ⟨I,n,ih,ij,l⟩ := together Z h.1 (transitive_light Z h.1 e j) (transitive_light Z h.1 f k)
  obtain ⟨V,c,W,mV,mi⟩ := with_rank Z h (transitive_light Z h.1 n l)
  have mh := W.down mi ih
  have mj := W.down mi ij
  exact ⟨W,W.down mj hx,W.down mj hb,W.decode u (W.down mh xy) q,
    W.decode v (W.down mh xt) p,V,c,mV⟩

namespace Run
variable (P : Run S κ)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))

theorem short_lift (r : StrongAt_d S κ) (h : P.Row κ D V)
    (C : Presentation I κ D V P.F B R L F) {x} (t : Light_d I κ x) :
    ∃ T : Cuts.Lifted S κ P.ω, S.mem x T.W.U ∧
      T.ground.B = B ∧ T.ground.R = R ∧ T.ground.L = L ∧
      Short_d S T.W.U κ ∧ ∃ A, V_d I κ A ∧ S.mem A T.W.U := by
  obtain ⟨W,m,b,u,v,g⟩ := short_tables P.z r t C.sub (C.grids (z := P.z)).1 (C.grids (z := P.z)).2
  have hi := inaccessible P.z r
  have c : OmegaClosed_d (S := S) W.U P.ω := W.short _ (P.omega_lt hi)
  let T : Cuts.Lifted S κ P.ω :=
    ⟨W.toFrame,W.single.power P.hw (W.single_meets P.hw c),
      W.double.power P.hw (W.double_meets P.hw c),P.hw,c,⟨_,b⟩,⟨_,u⟩,⟨_,v⟩,
      P.laws h C hi,Cuts.tall P.z hi (P.omega_lt hi),P.supports h C⟩
  exact ⟨T,m,rfl,rfl,rfl,W.short,g⟩

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
