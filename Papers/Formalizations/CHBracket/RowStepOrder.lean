import Formalizations.CHBracket.RowStepCode
import Formalizations.CHBracket.ArbitraryGround
import Formalizations.CHBracket.AlternatingExtension

/-!
# Equality of successor codes implies comparison

First get mutual comparison in the ground coordinate. In every
generic containing it the traces now determine the same second
coordinate. Reflect the order assertion using countability of the
ground, without a separativity hypothesis on either factor.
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

variable {α B R E L A T W C V : S.Domain}

def Footprint (B R A L : S.Domain) : Prop :=
  ∀ U, Generic_d S B R B U → ∀ e, P.Ground B R U e →
    ∀ Q, Qval_d S B R B U A Q → ∀ a, a ∈ Q → (P.ext B R U).MemberSubset a (e L)

theorem step_order (count : CountableModels.SetForcing.Enumerated S)
    (h : P.Row α B R) (r : Reps_d I κ B R E)
    (step : Two_step_d S B R B P.b A T W C V)
    (ord : Cond_order_d S C V C) (nt : Name_d S B T)
    (l : P.Footprint B R A L) (x y c : S.Domain) (hx : S.mem x C) (hy : S.mem y C)
    (u : StepCode_d (S := S) B R P.b E L c x) (v : StepCode_d (S := S) B R P.b E L c y) :
    Entry_d S x y V := by
  obtain ⟨d,de,a,p,s,k,xp,pd,_,us⟩ := u
  obtain ⟨d',_,a',q,t,k',yq,_,dq,vt⟩ := v
  obtain ⟨rfl,rfl⟩ := kpair_injective_l S k k'
  obtain ⟨sw,pb,_⟩ := (two_step_mem_l step xp).mp hx
  obtain ⟨tw,qb,_⟩ := (two_step_mem_l step yq).mp hy
  have O := (P.stable h).1.order
  have pq := O.trans p d q pb.1 (r.1 d de) qb.1 pd dq
  have refl := ((two_step_le_l step hx hx xp xp).mp (ord.refl x hx)).2
  have z := ZFC.models_zf_l P.z
  have ns : Name_d S B s := ⟨W,sw,step.closed⟩
  have nv : Name_d S B t := ⟨W,tw,step.closed⟩
  have na : Name_d S B A := ⟨W,step.root,step.closed⟩
  refine (two_step_le_l step hx hy xp yq).mpr ⟨⟨pb.1,pb.2.1,pq⟩,?_⟩
  let ρ := rel_env_l S T s t
  have good : ∀ i, Name_d S B (ρ.bound i) := Fin.cases nv (Fin.cases ns (fun _ => nt))
  obtain ⟨f,onto⟩ := count
  apply forces_countable_l O z f onto (entry_m (.bound 1) (.bound 0) (.bound 2))
    (entry_m_freeClosed _ _ _ rfl rfl rfl) ρ good pb.1 pb.2.1
  intro U gen gp η val
  have gq := gen.upward p q gp qb.1 pq
  have gb := P.base h gen
  obtain ⟨e,m⟩ := P.ground h gen
  obtain ⟨Q,vq⟩ := name_value_l (R := R) (z := B) (U := U) na
  have fiber := two_step_fiber_l O z gen step gb vq
  have sub := l U gen e m Q vq
  have eq : η.bound 1 = η.bound 0 :=
    trace_agree P.z O gen gb r us vt e m.checks m.full (val 1) (val 0)
      (sub _ ((fiber _).mpr ⟨x,p,s,hx,gp,xp,val 1⟩))
      (sub _ ((fiber _).mpr ⟨y,q,t,hy,gq,yq,val 0⟩))
  apply (entry_sat_l (P.ext B R U) m.zfc.1 η (.bound 1) (.bound 0) (.bound 2)).mpr
  change Entry_d (P.ext B R U) (η.bound 1) (η.bound 0) (η.bound 2)
  rw [← eq]
  exact (rel_force_truth_l O z gen (val 1) (val 1) (val 2)).mp ⟨p,gp,refl⟩


theorem step_few (count : CountableModels.SetForcing.Enumerated S)
    (lt : Inaccessible_d I κ) (h : P.Row α B R) (few : Few_d I κ B R)
    (step : Two_step_d S B R B P.b A T W C V) (ord : Cond_order_d S C V C)
    (nt : Name_d S B T) (l : P.Footprint B R A L) (size : SmallSet_d I κ L) :
    Few_d I κ C V := by
  obtain ⟨E,r⟩ := few
  obtain ⟨X,b,all⟩ := step_codes P.z lt r size step
  let ρ := (((((Definable.nilEnv B).push B).push R).push P.b).push E).push L
  let φ : BinarySchema 5 := {
    code := closedₛ stepCode_m (.bound 6) (.bound 5) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest }
  have read c x : φ.denote ρ c x ↔ StepCode_d (S := S) B R P.b E L c x :=
    readₛ stepCode_sat_l P.z.1 ((ρ.push c).push x)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  exact representatives P.z P.ordinal b φ ρ _ read all (P.step_order count h r step ord nt l)

theorem change_order {D J H} (bij : S.IsSetBijectionFromTo I J C D)
    (edge : ∀ c d p q, Entry_d S c p J → Entry_d S d q J →
      (Entry_d S p q H ↔ Entry_d S c d V)) (few : Few_d I κ C V) : Few_d I κ D H := by
  have z := ZFC.models_zf_l P.z
  obtain ⟨E,r⟩ := few
  let ρ := (Definable.nilEnv J).push J
  let φ : BinarySchema 1 := { code := closedₛ entry_m (.bound 1) .newest (.bound 2) }
  have read x p : φ.denote ρ x p ↔ Entry_d S x p J :=
    readₛ entry_sat_l S P.z.1 ((ρ.push x).push p) (.bound 1) .newest (.bound 2)
  obtain ⟨F,fn,law⟩ := ZFC.uniformize_formula_l I P.z φ ρ (X := E) (Y := D) (by
    intro x hx
    obtain ⟨p,m,t⟩ := bij.1.1.2.2 x (r.1 x hx)
    exact ⟨p,m,(read _ _).mpr t⟩)
  obtain ⟨Q,ran⟩ := ZF.exists_range_of_setFunction z I fn.1 fn.2.1
  refine ⟨Q,?_,SmallSet_d.image P.z P.ordinal r.2.1 fn.1 fn.2.1 ran,fun p hp => ?_⟩
  · intro q hq
    obtain ⟨_,u⟩ := (ran q).mp hq
    exact fn.output_mem_of_pairMember u
  obtain ⟨x,hx,xp⟩ := bij.2 p hp
  obtain ⟨y,ye,xy,yx⟩ := r.2.2 x hx
  obtain ⟨q,_,out⟩ := fn.2.2 y ye
  have yq := (read y q).mp (law y q out)
  exact ⟨q,(ran q).mpr ⟨y,out⟩,(edge x y p q xp yq).mpr xy,(edge y x q p yq xp).mpr yx⟩

theorem next_few {β D H t} (count : CountableModels.SetForcing.Enumerated S)
    (lt : Inaccessible_d I κ) (h : P.Row α B R) (g : P.Row β D H) (few : Few_d I κ B R)
    (step : Row_next_d S α B R P.b A T t D H) (nt : Name_d S B T)
    (l : P.Footprint B R A L) (size : SmallSet_d I κ L) : Few_d I κ D H := by
  have z := ZFC.models_zf_l P.z
  obtain ⟨W,C,V,_,two,rep⟩ := step
  have rows := (P.stable h).1.rows
  have ord := row_repr_order_l z two rows rep (P.stable g).1.order
  obtain ⟨_,bij,_,edge⟩ := row_repr_map_l z two rows rep
  exact P.change_order bij edge (P.step_few count lt h few two ord nt l size)

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
