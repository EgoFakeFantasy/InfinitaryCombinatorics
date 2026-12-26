import InfinitaryCombinatorics.InnerModel.Lists.WeakDichotomy
import InfinitaryCombinatorics.InnerModel.CoreCoding
import InfinitaryCombinatorics.InnerModel.SuccessorCharts

/-! # A common tail of the two tables outside any small predicate universe

Take a single cutoff for a predicate. Above it no injection down to
the predecessor, and no surjection in the opposite direction, can be
in J[A]. The statement applies to the original charts, not replacements.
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

set_predicate OutsideRows / outsideRows_m (χ μ A F G) in M using p,I,p.1 :=
  ⟪∃ d ∈ μ, χ ∈ d ∧ PredicateHartogs(A,χ,d) ∧
    ∀ b ∈ μ, d ⊆ b →
      (∀ f, Formula.satisfies_orderedPairMem_iff(b,f,F) → ¬ Ja_member_d(A,f)) ∧
      (∀ g, Formula.satisfies_orderedPairMem_iff(b,g,G) → ¬ Ja_member_d(A,g))⟫

set_predicate AllOutside / allOutside_m (χ μ F G) in M using p,I,p.1 :=
  ⟪∀ i ∈ μ, ∀ A, BinaryOn(A,i) → OutsideRows(χ,μ,A,F,G)⟫

end

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {χ μ A b g f d H F G : M.Domain}

theoremₛ indexed_of_surjection (oc : M.IsOrdinal χ) (ob : M.IsOrdinal b)
    (fn : M.IsSetFunctionFromTo I g χ b) (onto : M.IsSetSurjectiveOnto I g χ b)
    (mem : Ja_member_d A g) : ClassIndexed k A χ b := by
  let N := ja_model_l Z A
  let W := ja_model_zf_l Z A
  let J := kp_pair_l (ZF.modelsKP W)
  let e := (Subtype.val : N.Domain → M.Domain)
  have j := (ja_class_l Z A).inner_l
  let c : N.Domain := ⟨χ,ja_member_ordinal_l Z A oc⟩
  let v : N.Domain := ⟨b,ja_member_ordinal_l Z A ob⟩
  let q : N.Domain := ⟨g,mem⟩
  have inner : Fn0_d c v q := by
    transferₛ from (fn0_of_function_l k fn) via
      (delta0_image_l (M := N) (N := M) e j.inj j.full) using [W.1]
  have surj : N.IsSetSurjectiveOnto J q c v := by
    intro y yv
    obtain_dep ⟨x,xc,xy⟩ := onto y.val yv
    let u : N.Domain := ⟨x,c.property.transitive_l Z xc⟩
    exact ⟨u,xc,(transportEntry (ZF.modelsKP W) k e j.inj j.full u y q).mpr xy⟩
  exact (classIndexed_iff Z A (a := c) (b := v)).mpr
    (ZFC.surjection_bound_l J (ja_model_zfc_l Z A)
      (fn0_function_l (ZF.modelsKP W) inner) surj)

theoremₛ outside_rows (co : M.IsOrdinal χ) (mo : M.IsOrdinal μ)
    (cm : M.mem χ μ) (limit : PredicateLimit k A μ)
    (rows : RegionCharts k χ μ H F G) : OutsideRows k χ μ A F G := by
  obtain_dep ⟨d,dm,cut⟩ := limit χ cm
  have cd : M.mem χ d := by
    let c : (ja_model_l Z A).Domain := ⟨χ,ja_member_ordinal_l Z A co⟩
    exact (cut.2 _ co).mpr ((classIndexed_iff Z A (a := c) (b := c)).mpr
      (ZF.exists_inclusionInjection (ja_model_zf_l Z A) _ (fun _ h => h)))
  refine ⟨d,dm,cd,cut,?_⟩
  intro b bm db
  have ob := mo.mem bm
  have no (h : ClassIndexed k A χ b) := KP.mem_irrefl_d k b (db b ((cut.2 b ob).mpr h))
  constructor
  · intro f bf mem
    exact no ⟨f,mem,rows.2.2.1 b f bf⟩
  intro g bg mem
  obtain_dep ⟨q,_,bq,fn,onto⟩ := chart_surjection k rows bm ⟨χ,db χ cd⟩
  have eq := rows.2.1.1.1.2 b g q bg bq
  exact no (indexed_of_surjection Z co ob fn onto (eq ▸ mem))

theoremₛ all_outside (co : M.IsOrdinal χ) (mo : M.IsOrdinal μ)
    (cm : M.mem χ μ) (bound : BoundedLimits k μ) (rows : RegionCharts k χ μ H F G) :
    AllOutside k χ μ F G :=
  fun i im A rel => outside_rows Z co mo cm (bound i im A rel) rows

end

end InfinitaryCombinatorics.DoddJensen.Guessing
