import Formalizations.CHBracket.RowStepOrder
import Formalizations.CHBracket.AlternatingCollapse

/-!
# Fixed old sets containing the elements of each new condition

Sacks trees are subsets of the old set of finite sequences. The
finite-sequence comparison uses the two models' internal ω. Collapse
conditions are subsets of the old Cartesian product, even after the
preceding Sacks step.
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

variable {α β B R D V A T t L Y : S.Domain}

theorem omega_lt (lt : Inaccessible_d I κ) : S.mem P.ω κ := by
  obtain ⟨w,h,m⟩ := lt.1
  have eq := P.z.1.eq_of_same_members w P.ω
    (fun x => ⟨h.2 _ P.hw.1 x,P.hw.2 _ h.1 x⟩)
  exact eq ▸ m

theorem first_lt (lt : Inaccessible_d I κ) : S.mem P.X κ :=
  SmallSet_d.first P.z lt (P.omega_lt lt) P.one

theorem tree_bound (h : P.Row α B R)
    (raw : names (Definable.nameSchema Sacks.formula) (Definable.nilEnv P.ω) B R P.b A T t)
    (seq : Fseq_space_d I P.ω P.ω L) : P.Footprint B R A L := by
  intro U gen e m Q vq
  have z := ZFC.models_zf_l P.z
  have zn := ZFC.models_zf_l m.zfc
  obtain ⟨nt,_,nu,_,_,_,_,_,force⟩ := (Definable.decode P.z Sacks.formula _ _ _ _ _ _ _).mp raw
  obtain ⟨J,vj⟩ := name_value_l (R := R) (z := B) (U := U) nt
  obtain ⟨u,vu⟩ := name_value_l (R := R) (z := B) (U := U) nu
  let η : Env (P.ext B R U) 3 := (((Definable.nilEnv Q).push J).push Q).push u
  let σ := (((Definable.nilEnv B).push T).push A).push t
  have vals : ∀ i, Qval_d S B R B U (σ.bound i) (η.bound i) :=
    Fin.cases vu (Fin.cases vq (Fin.cases vj (fun i => Fin.elim0 i)))
  have gb := P.base h gen
  have r := gen.proper _ gb
  have sat := (forcing_closed_truth_l z (P.stable h).1.order gen
    Sacks.formula.code.erase Sacks.formula.code.closed σ η vals).mp
      ⟨P.b,gb,force _ r.1 r.2⟩
  obtain ⟨w,H,_,hw,pos⟩ := Sacks.presents _ m.zfc η sat
  have eq := m.zfc.1.eq_of_same_members w (e P.ω)
    (fun x => ⟨hw.2 _ m.nat.1 x,m.nat.2 _ hw.1 x⟩)
  subst w
  have all := image_fseq_l z zn e m.inj m.full P.hw m.nat seq
  intro p hp a ha
  have ok := ((pos.cond p).mp hp).1
  have two := BinaryTree.two_nat m.zfc m.nat ok.1
  obtain ⟨n,hn,fn⟩ := (ok.2.1 a).mp (ok.2.2.1.1 a ha)
  refine (all a).mpr ⟨n,hn,fn.1,fn.2.1,fun i hi => ?_⟩
  obtain ⟨x,hx,ix⟩ := fn.2.2 i hi
  exact ⟨x,(m.nat.isOrdinal (ZF.modelsKP zn)).transitive H two x hx,ix⟩

theorem collapse_bound {w x y} (h : P.Row α B R) (hw : Check_d S P.b P.ω w)
    (hx : Check_d S P.b P.X x) (hy : Check_d S P.b Y y)
    (hn : Coll_names_d I B R B w x y A T t)
    (prod : S.IsCartesianProduct I L P.X Y) : P.Footprint B R A L := by
  intro U gen e m Q vq
  obtain ⟨J,vj⟩ := name_value_l (R := R) (z := B) (U := U) hn.1.2.1
  have pos := P.collapse_value h gen m hw hx hy hn vq vj
  have product := image_product_l (hEN := m.zfc.1)
    (hPN := KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l m.zfc))) e m.inj m.full prod
  intro p hp a ha
  have cp := (pos.1 p).mp hp
  obtain ⟨u,v,r⟩ := cp.1.1 a ha
  obtain ⟨i,j⟩ := cp.2.1 u v ⟨a,r,ha⟩
  exact (product a).mpr ⟨u,i,v,j,r⟩

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
