import InfinitaryCombinatorics.InnerModel.Lists.PredicateCardinals
import YesMetaZFC.SetTheory.Card.Properties.LimitPower

/-! # Relative powers and strong limits in J[A]

Both the set of subsets and the maps comparing it to the height must
belong to the predicate universe. In particular this is not cardinal
comparison of the collection of its subsets in the ambient model.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}}

open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal

section
variable (p : M.Models KP)
local_alias "I" => kp_pair_l p

set_predicate PredicatePower / predicatePower_m (A a P) in M using p :=
  ⟪Ja_member_d(A,P) ∧ ∀ x, x ∈ P ↔ Ja_member_d(A,x) ∧ x ⊆ a⟫

set_predicate PredicateStrong / predicateStrong_m (A μ) in M using p,I :=
  ⟪∀ a ∈ μ, ∃ P, PredicatePower(A,a,P) ∧ ClassIndexed(A,μ,P) ∧ ¬ ClassIndexed(A,P,μ)⟫

set_predicate BoundedStrong / boundedStrong_m (μ) in M using p,I :=
  ⟪∀ i ∈ μ, ∀ A, BinaryOn(A,i) → PredicateStrong(A,μ)⟫

end

variable (Z : M.Models ZF) (A : M.Domain)
local_alias "k" => ZF.modelsKP Z
local_alias "N" => ja_model_l Z A
local_alias "W" => ja_model_zf_l Z A
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : N.Domain → M.Domain)
variable {a μ P : N.Domain}

theoremₛ predicatePower_iff :
    PredicatePower (M := M) A a.val P.val ↔ N.IsPowerSetOf P a := by
  constructor
  · intro h x
    refine ⟨fun m y n => ((h.2 _).mp m).2 y.val n,fun hxa => ?_⟩
    exact (h.2 x.val).mpr ⟨x.property,fun y m =>
      hxa ⟨y,x.property.transitive_l Z m⟩ m⟩
  intro h
  refine ⟨P.property,fun x => ⟨fun m => ?_,?_⟩⟩
  · have mem := P.property.transitive_l Z m
    exact ⟨mem,fun y n => (h ⟨x,mem⟩).mp m ⟨y,mem.transitive_l Z n⟩ n⟩
  rintro ⟨mem,sub⟩
  exact (h ⟨x,mem⟩).mpr (fun y m => sub y.val m)

/-- Only ambient cardinality is needed to certify that μ remains
a cardinal. The power comparisons themselves work in both directions. -/
theoremₛ predicateStrong_iff (card : M.IsCardinal (kp_pair_l k) μ.val) :
    PredicateStrong k A μ.val ↔ N.IsStrongLimitCardinal J μ := by
  have im := (ja_class_l Z A).inner_l
  constructor
  · intro h
    refine ⟨KP.kp_cardinal_reflect_l l k e im.inj im.full card,?_⟩
    intro a am P power
    obtain_dep ⟨p,hp,small,low⟩ := h a.val am
    have eq : p = P.val := Z.1.eq_of_same_members p P.val (fun x =>
      (hp.2 x).trans (((predicatePower_iff Z A).mpr power).2 x).symm)
    subst p
    refine ⟨(classIndexed_iff Z A (a := μ) (b := P)).mp small,fun eq => ?_⟩
    obtain_dep ⟨f,bj⟩ := eq.symm W J
    exact low ((classIndexed_iff Z A (a := P) (b := μ)).mpr ⟨f,bj.1⟩)
  intro h b bm
  let a : N.Domain := ⟨b,μ.property.transitive_l Z bm⟩
  obtainₛ P, power := ⟪𝒫(a)⟫ via W
  have lt := h.2 a bm P power
  exact ⟨P.val,(predicatePower_iff Z A).mpr power,(classIndexed_iff Z A).mpr lt.1,fun inc =>
    lt.2 (ZF.equinumerous_of_cardinalLessOrEqual W J lt.1
      ((classIndexed_iff Z A (a := P) (b := μ)).mp inc))⟩

include Z in
/-- Reflect membership in the full predicate hierarchy along a
transitive embedding with all ordinals in the image. -/
theoremₛ reflect_hierarchy {D : Structure.{u}} (zD : D.Models ZF) (j : D.Domain → M.Domain)
    (inj : Function.Injective j)
    (full : ∀ a y, M.mem y (j a) ↔ ∃ b, D.mem b a ∧ j b = y)
    (ord : ∀ β, M.IsOrdinal β → ∃ b, j b = β) {a x : D.Domain}
    (h : Ja_member_d (j a) (j x)) : Ja_member_d a x := by
  obtain_dep ⟨β,B,ob,lev,xb⟩ := h
  obtain_dep ⟨b,rfl⟩ := ord β ob
  obtain_dep ⟨Y,ly⟩ := ja_value_exists_l (ZF.models_kpi_l zD) a b
  have lev' := Ja_value_d.image_l (M := D) (N := M) j inj full ly
  have same := ja_value_unique_l (ZF.models_kpi_l Z) lev lev'
  exact ⟨b,Y,(KP.kp_ord_image_l (ZF.modelsKP zD) k j inj full).mpr ob,ly,
    (KP.kp_mem_image_l j inj full).mp (show M.mem (j x) (j Y) from same ▸ xb)⟩

/-- The full predicate universe sees the very same hierarchy. -/
theoremₛ predicate_universe (aa : Ja_member_d A A) (x : N.Domain) :
    Ja_member_d (M := N) ⟨A,aa⟩ x := by
  have im := (ja_class_l Z A).inner_l
  exact reflect_hierarchy Z W e im.inj im.full im.ord (a := ⟨A,aa⟩) (x := x) x.property

theoremₛ predicate_relation {i : N.Domain} (b : N.Domain)
    (rel : M.IsSetRelationOn (kp_pair_l k) b.val i.val) : N.IsSetRelationOn J b i := by
  have im := (ja_class_l Z A).inner_l
  constructor
  · intro p m
    obtain_dep ⟨x,y,t⟩ := rel.1 p.val m
    obtain ⟨xi,yi⟩ := rel.2 x y ⟨p.val,t,m⟩
    exact ⟨⟨x,i.property.transitive_l Z xi⟩,⟨y,i.property.transitive_l Z yi⟩,
      (KP.kp_code_image_l l k e im.inj im.full).mp t⟩
  intro x y h
  exact rel.2 x.val y.val (KP.kp_edge_image_l l k e im.inj im.full h)

end InfinitaryCombinatorics.DoddJensen.Guessing
