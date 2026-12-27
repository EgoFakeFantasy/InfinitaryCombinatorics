import Formalizations.CHBracket.RowFactors

/-!
# Lifting a one-step preservation theorem through the factor isomorphism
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

variable {γ α β B R C T D V : S.Domain} {U : S.Domain → Prop}
local notation "cut" => (fun p => S.mem p B ∧ U p)
local notation "early" => P.ext B R (fun p => S.mem p B ∧ U p)
local notation "late" => P.ext D V U
variable {W X Y : S.Domain}

theorem carry (L : ∀ N : Structure.{1}, N.Models ZFC → N.Domain → N.Domain → Prop)
    (φ : Formula 1 2)
    (read : ∀ (N : Structure.{1}) (C : N.Models ZFC) (η : Env N 2),
      Formula.satisfies η φ ↔ L N C (η.bound 1) (η.bound 0))
    (step : ∀ (N : Structure.{1}) (C : N.Models ZFC) (η : Env N 3)
      (e : S.Domain → N.Domain) (H : N.Domain → Prop),
      Function.Injective e → (∀ a y, N.mem y (e a) ↔ ∃ x, S.mem x a ∧ e x = y) →
      N.IsOmega (e P.ω) → Factor C (e P.ω) η →
      Generic_d N (η.bound 1) (η.bound 2) (η.bound 1) H → L N C (e P.ω) (e W) →
      Cond_order_d N (η.bound 1) (η.bound 2) (η.bound 1) ∧
        Miller.CheckedAt C L (e P.ω) (e W) (η.bound 0) (η.bound 1) (η.bound 2) H)
    (s : S.SuccessorOf β α) (h : P.Row α B R) (l : P.Row β D V)
    (gen : Generic_d S D V D U)
    (prev : Miller.CheckedAt P.z L P.ω W P.b B R cut) :
    Miller.CheckedAt P.z L P.ω W P.b D V U := by
  obtain ⟨e,m,η,H,t,g,over⟩ := P.factors s h l gen
  obtain ⟨_,j,c,old⟩ := prev
  have z := ZFC.models_zf_l P.z
  have eq : j = e := by
    funext x
    obtain ⟨u,a,_⟩ := zf_check_l S z (P.stable h).1.base x
    exact qval_unique_l (c x u a) (m.checks x u a)
  subst j
  obtain ⟨O,Y,k,ck,after⟩ := step _ m.zfc η e H m.inj m.full m.nat t g old
  obtain ⟨q,w⟩ := g.inhabited
  have gt := g.upward q _ w (t.top m.zfc).1 ((t.top m.zfc).2 q (g.proper q w).1)
  obtain ⟨f,o⟩ := P.ground l gen
  refine ⟨o.zfc,f,o.checks,?_⟩
  let v : Fin 2 → S.Domain := Fin.cases W (fun _ => P.ω)
  have transport := over.formula_l f (fun a => k (e a))
    (fun a => (gval_check_map_l (P.stable l).1.order z gen (P.base l gen) f o.checks a _).mpr rfl)
    (fun a => (gval_check_map_l O (ZFC.models_zf_l m.zfc) g gt k ck (e a) _).mpr rfl)
    (fun _ _ _ => Gval_d.unique_l O (ZFC.models_zf_l m.zfc) g) φ v P.ω
  let left : Env late 2 := ⟨fun i => f (v i),fun _ => f P.ω⟩
  let right : Env (extension_l early (ZFC.models_zf_l m.zfc) (η.bound 1) (η.bound 2)
    (η.bound 1) H) 2 := ⟨fun i => k (e (v i)),fun _ => k (e P.ω)⟩
  exact (read _ o.zfc left).mp (transport.mpr ((read _ Y right).mpr after))

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
