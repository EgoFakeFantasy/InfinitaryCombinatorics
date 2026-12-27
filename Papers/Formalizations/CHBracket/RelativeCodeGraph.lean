import Formalizations.CHBracket.RelativeInaccessible

/-!
# A well-founded relation on the cardinal coding a transitive set

The injection need not be onto. Unused indices are isolated. The inverse
on the actual range is a partial Mostowski collapse of the padded relation.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

section
variable (z : S.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)
include z

theorem inverse {T f} (j : S.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP z)) f T κ) :
    ∃ g, S.IsSetRelation J g ∧ ∀ a x, Rd_entry_d a x g ↔ Rd_entry_d x a f := by
  obtainₛ A, t := ⟪i ∈ κ | ∃ x, Rd_entry_d(x,i,f)⟫
  have b : S.IsSetBijectionFromTo J f T A := by
    refine ⟨⟨⟨j.1.1,j.1.2.1,?_⟩,j.2⟩,?_⟩
    · intro x m
      obtain ⟨i,u,e⟩ := j.1.2.2 x m
      exact ⟨_,(t i).mpr ⟨u,_,e⟩,e⟩
    intro i m
    obtain ⟨x,e⟩ := ((t _).mp m).2
    exact ⟨_,(j.1.2.1 x).mpr ⟨_,e⟩,e⟩
  obtain ⟨g,q,l⟩ := ZF.exists_inverseBijectionWithPairs z J b
  exact ⟨g,q.1.1.1.1,l⟩

theorem copy_relation (f κ : S.Domain) :
    ∃ R, GridSubset (S := S) κ R ∧
      ∀ i j, Rd_entry_d i j R ↔ S.mem i κ ∧ S.mem j κ ∧
        ∃ x y, Rd_entry_d x i f ∧ Rd_entry_d y j f ∧ S.mem x y := by
  obtainₛ R, r, t := ⟪i, j ∈ κ |
    ∃ x y, Rd_entry_d(x,i,f) ∧ Rd_entry_d(y,j,f) ∧ x ∈ y⟫ using J
  refine ⟨R,?_,t⟩
  intro p m
  obtain ⟨a,b,e⟩ := r.1 _ m
  have h := (t a b).mp ⟨p,e,m⟩
  exact ⟨a,h.1,b,h.2.1,e⟩

variable {T f R : S.Domain} (j : S.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP z)) f T κ)
  (r : ∀ i k, Rd_entry_d i k R ↔ S.mem i κ ∧ S.mem k κ ∧
    ∃ x y, Rd_entry_d x i f ∧ Rd_entry_d y k f ∧ S.mem x y)
include j r

theorem copy_wf : Wf_rel_d κ R := by
  intro Y _ e
  obtainₛ B, b := ⟪x ∈ T | ∃ i ∈ Y, Rd_entry_d(x,i,f)⟫
  by_cases p : ∃ x, S.mem x B
  · obtain ⟨x,t,m⟩ := KP.mem_minimal_exists_d (ZF.modelsKP z) p
    obtain ⟨_,i,k,d⟩ := (b x).mp t
    refine ⟨i,k,fun a u v => ?_⟩
    obtain ⟨_,_,w,y,l,q,s⟩ := (r a i).mp v
    have eq := j.2 y x i q d
    exact m w ((b w).mpr ⟨(j.1.2.1 _).mpr ⟨_,l⟩,_,u,l⟩) (eq ▸ s)
  obtain ⟨i,u⟩ := e
  refine ⟨i,u,fun a _ v => ?_⟩
  obtain ⟨_,_,_,y,_,q,_⟩ := (r a i).mp v
  exact p ⟨y,(b y).mpr ⟨(j.1.2.1 _).mpr ⟨_,q⟩,_,u,q⟩⟩

theorem copy_values (tr : S.TransitiveSet T) :
    ∀ x i, Rd_entry_d x i f → Wc_value_d κ R i x := by
  obtain ⟨g,gp,read⟩ := inverse z j
  have fn := fn0_of_function_l (ZF.modelsKP z) j.1
  have graph : Wc_graph_d κ R g := by
    refine ⟨gp,?_⟩
    intro a y e
    have d := (read _ _).mp e
    obtain ⟨m,t⟩ := fn.bound_l d
    refine ⟨t,?_,?_⟩
    · intro b _ h
      obtain ⟨_,_,x,_,l,_⟩ := (r _ _).mp h
      exact ⟨x,(read _ _).mpr l⟩
    intro x
    constructor
    · intro s
      obtain ⟨b,u,q⟩ := fn.2.1 x (tr _ m _ s)
      exact ⟨b,u,(r _ _).mpr ⟨u,t,_,_,q,d,s⟩,(read _ _).mpr q⟩
    rintro ⟨b,_,h,w⟩
    obtain ⟨_,_,v,u,q,k,s⟩ := (r _ _).mp h
    exact j.2 v x b q ((read _ _).mp w) ▸ j.2 u y a k d ▸ s
  exact fun _ _ h => ⟨g,graph,(read _ _).mpr h⟩

end
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
