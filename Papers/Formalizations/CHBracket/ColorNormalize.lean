import Formalizations.CHBracket.ColorGeneric
import Formalizations.CHBracket.LiftedRun
import Formalizations.CHBracket.ColorLaws

/-!
# Normalizing a colouring from the given generic extension

Choose a small table and locate it in a source containing the order
and all the cuts. The original colouring is recovered using precisely
the given generic. No bound on the rank of a name was assumed.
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

namespace Palette
open Object
variable {κ d B R L F D V b p q r f x y a n i j : S.Domain}
local notation "under" => YesMetaZFC.Model.Forcing.Internal.Below_d S D V D

variable (P : Run S κ) (h : P.Row κ D V) {U : S.Domain → Prop}
    (gen : Generic_d S D V D U)
    {e : S.Domain → (P.ext D V U).Domain} (m : P.Ground D V U e)
    {c : (P.ext D V U).Domain}
include h gen m

def Recovers (P : Run S κ) (e : S.Domain → (P.ext D V U).Domain)
    (m : P.Ground D V U e) (d A F : S.Domain) (c : (P.ext D V U).Domain) :=
  ∀ x y a, S.mem x κ → S.mem y κ → S.mem a d →
    (Edge_d (pairing m.zfc) c (e x) (e y) (e a) ↔
      ∃ q, Presentation.Image F U q ∧ Cell_d (S := S) A x y a q)

theorem normalize (r : Ready_d (pairing P.z) κ) (i : S.mem d P.ω) (choice : S.mem n d)
    (paint : Paint_d (pairing m.zfc) (e d) (e κ) c)
    (C : Presentation (pairing P.z) κ D V P.F B R L F) :
    ∃ A, Light_d (pairing P.z) κ A ∧ Valid_d (S := S) κ d B R A ∧ Recovers P e m d A F c := by
  obtain ⟨f,_,v⟩ := value_name_l c
  obtain ⟨p,g,w⟩ := localize P h gen m v paint
  have H : Default (S := S) κ d D V P.b f p n :=
    ⟨(P.stable h).1.order,w,(gen.proper _ g).1,choice,fun q t eq =>
      KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l P.z)) D (eq ▸ t)⟩
  obtain ⟨A,s,t⟩ := encode P.z κ d B D V P.b f p n F
  refine ⟨A,small P.z r (r.1.1.1 _ (P.omega_lt r.2.1) _ i) C.sub s,valid C H t,?_⟩
  intro x y a j k l
  rw [← shows_truth P h gen m v paint g n j k l]
  constructor
  · rintro ⟨p,u,o⟩
    obtain ⟨q,_,f⟩ := C.fn.2.2 _ (gen.proper _ u).1
    exact ⟨q,⟨p,u,f⟩,(read C H t j k l f).mpr o⟩
  rintro ⟨_,⟨p,u,f⟩,o⟩
  exact ⟨p,u,(read C H t j k l f).mp o⟩

theorem locate (r : Ready_d (pairing P.z) κ) (i : S.mem d P.ω) (choice : S.mem n d)
    (paint : Paint_d (pairing m.zfc) (e d) (e κ) c)
    {X} (t : Light_d (pairing P.z) κ X) :
    ∃ T : Cuts.Lifted S κ P.ω, ∃ A : T.M₀.X.Domain, ∃ F, S.mem X T.W.U ∧
      Presentation (pairing P.z) κ D V P.F T.ground.B T.ground.R T.ground.L F ∧
      Generic_d S T.ground.B T.ground.R T.ground.B (Presentation.Image F U) ∧
      Valid_d (S := S) κ d T.ground.B T.ground.R A.val ∧ Recovers P e m d A.val F c := by
  obtain ⟨B,R,L,F,C⟩ := P.presentation r.2.1 h
  obtain ⟨A,l,v,u⟩ := normalize P h gen m r i choice paint C
  obtain ⟨Y,y,a,x,b⟩ := together P.z r.1 l t
  obtain ⟨T,s,rfl,rfl,rfl,_⟩ := P.lift_codes r h C (transitive_light P.z r.1 y b)
  exact ⟨T,⟨A,T.W.down s a⟩,F,T.W.down s x,C,C.generic (z := P.z) (P.stable h).1.order gen,v,u⟩

end Palette
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
