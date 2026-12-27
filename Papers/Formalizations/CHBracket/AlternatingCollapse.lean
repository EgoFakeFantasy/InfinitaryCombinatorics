import Formalizations.CHBracket.AlternatingReal

/-!
# Collapse factors in the actual intermediate models

The collapse carrier is recomputed after adding the real. Its names
are interpreted in the prefix and the generic filter is a set of the
terminal extension.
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

theorem collapse_value (h : P.Row α B R) (g : Generic_d S B R B U)
    {e} (m : P.Ground B R U e) {Y w x y A L t}
    (hw : Check_d S P.b P.ω w) (hx : Check_d S P.b P.X x) (hy : Check_d S P.b Y y)
    (hn : Coll_names_d I B R B w x y A L t) {Q J}
    (vq : Qval_d S B R B U A Q) (vj : Qval_d S B R B U L J) :
    Coll_spec_d (pairing m.zfc) (e P.ω) (e P.X) (e Y) Q J := by
  obtain ⟨u,vu⟩ := name_value_l (R := R) (z := B) (U := U) hn.1.2.2
  let η := coll_names_env_l (M := P.ext B R U) (e P.ω) (e P.X) (e Y) Q J u
  let σ := coll_names_env_l (M := S) w x y A L t
  have vals : ∀ i, Qval_d S B R B U (σ.bound i) (η.bound i) :=
    Fin.cases vu (Fin.cases vq (Fin.cases vj (Fin.cases (m.checks Y y hy)
      (Fin.cases (m.checks P.X x hx) (Fin.cases (m.checks P.ω w hw) (fun i => Fin.elim0 i))))))
  have gb := P.base h g
  have b := g.proper P.b gb
  have sat := (forcing_closed_truth_l (ZFC.models_zf_l P.z) (P.stable h).1.order g
    coll_names_body_m coll_names_body_closed_l σ η vals).mp ⟨P.b,gb,hn.2.2 P.b b.1 b.2⟩
  exact ((coll_names_body_sat_l (pairing m.zfc) m.zfc.1 η).mp sat).1

theorem collapse_generic {Y} (h : P.Row α B R) (l : P.Row β C T) (fin : P.Row κ D V)
    (s : S.SuccessorOf β α) (before : S.MemberSubset β κ)
    (t : Row_coll_d I P.ω P.X Y α B R P.b C T)
    (gen : Generic_d S D V D U) {j} (pre : PrefixMap P.z B R D V U j)
    {e} (m : P.Ground B R cut e) :
    ∃ Q J H, Coll_spec_d (pairing pre.zfc) (e P.ω) (e P.X) (e Y) Q J ∧
      (late).MemberSubset H (j Q) ∧ Generic_d early Q J Q (fun q => j q ∈ H) := by
  obtain ⟨w,x,y,A,L,u,hw,hx,hy,hn,r⟩ := t
  have a := (P.stable h).1
  have O := a.order
  have link := P.linked h l (fun i hi => (s i).mpr (.inl hi))
  have gb := P.base h pre.generic
  have b := pre.generic.proper P.b gb
  have p := (collapse_names_closed_l O P.z P.hw a.base hw (below_refl_l O b.1 b.2) hn).1
  obtain ⟨k,g⟩ := prefix_model P.z (P.stable l).1.order (P.stable fin).1.order
    (P.linked l fin before) gen
  obtain ⟨Q,vq⟩ := name_value_l (R := R) (z := B) (U := cut) hn.1.1
  obtain ⟨J,vj⟩ := name_value_l (R := R) (z := B) (U := cut) hn.1.2.1
  obtain ⟨H,sub,filter⟩ := lift_generic P.z O (P.stable l).1.order link r p pre g vq vj
  exact ⟨Q,J,H,P.collapse_value h pre.generic m hw hx hy hn vq vj,sub,filter⟩

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
