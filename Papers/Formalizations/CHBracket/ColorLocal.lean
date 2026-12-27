import Formalizations.CHBracket.ColorReading

/-!
# A single condition on which the name reads as a colouring

Exclude both a conflicting pair of decisions and a cone on which
no decision is possible. The predicate quantifies over all vertices
inside the ground model, so one application of genericity suffices.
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

set_predicate Fault_d / fault_m (κ d D V b f p) in S :=
  ⟪∃ x ∈ κ, ∃ y ∈ κ,
    (∃ a ∈ d, ∃ n ∈ d, ¬ Formula.satisfies_extensionalEq_iff_eq(a,n) ∧
      sees_sat_l(D,V,b,f,p,x,y,a) ∧ sees_sat_l(D,V,b,f,p,x,y,n)) ∨
    ¬ (∃ q, YesMetaZFC.Model.Forcing.Internal.below_sat_l(D,V,D,q,p) ∧
      ∃ a ∈ d, sees_sat_l(D,V,b,f,q,x,y,a))⟫



variable (P : Run S κ) (h : P.Row κ D V) {U : S.Domain → Prop}
    (gen : Generic_d S D V D U)
    {e : S.Domain → (P.ext D V U).Domain} (m : P.Ground D V U e)
    {c : (P.ext D V U).Domain} (v : Qval_d S D V D U f c)
include h gen m v

theorem localize (paint : Paint_d (pairing m.zfc) (e d) (e κ) c) :
    ∃ p, U p ∧ Neg_d S D V D (Fault_d (S := S) κ d D V P.b f) p := by
  have O := (P.stable h).1.order
  let ρ := ((((((Definable.nilEnv D).push κ).push d).push D).push V).push P.b).push f
  let φ : UnarySchema 6 := {
    code := closedₛ fault_m (.bound 6) (.bound 5) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest }
  have defined : Defined_d S (Fault_d (S := S) κ d D V P.b f) :=
    ⟨6,φ,ρ,fun p => readₛ fault_sat_l P.z.1 (ρ.push p) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  rcases generic_decide_l O (ZFC.models_zf_l P.z) gen defined with
    ⟨p,g,x,i,y,j,w⟩ | ok
  · have em {a b} : e a ∈ e b ↔ S.mem a b := image_member_l e m.inj m.full
    have t := paint _ (em.mpr i) _ (em.mpr j)
    rcases w with ⟨a,l,n,k,ne,s,u⟩ | no
    · exact (ne (m.inj (t.2.2 _ (em.mpr l) _ (em.mpr k)
        ((sees_truth P h gen m v paint i j l).mp ⟨p,g,s⟩)
        ((sees_truth P h gen m v paint i j k).mp ⟨p,g,u⟩)))).elim
    obtain ⟨z,hz,r⟩ := t.1
    obtain ⟨a,k,rfl⟩ := (m.full d z).mp hz
    obtain ⟨q,l,u⟩ := (sees_truth P h gen m v paint i j k).mpr r
    obtain ⟨r,t,rp,rq⟩ := gen.directed p q g l
    have hr := gen.proper _ t
    exact (no ⟨r,⟨hr.1,hr.2,rp⟩,a,k,sees_lower O (gen.proper _ l).1 ⟨hr.1,hr.2,rq⟩ u⟩).elim
  exact ok

end Palette
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
