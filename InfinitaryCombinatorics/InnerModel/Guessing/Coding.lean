import InfinitaryCombinatorics.InnerModel.Guessing.Arithmetic
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Tuple

/-! # Counting definable families in the model

Use internal choice for each selection. A code may be nonunique, but
a single code must determine at most one member of the family.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {n : Nat} {w ρ X A B D : M.Domain}

theoremₛ choose_graph (φ : BinarySchema n) (env : Env M n) {P : M.Domain → M.Domain → Prop}
    (read : ∀ x y, φ.denote env x y ↔ P x y)
    (total : ∀ x, M.mem x X → ∃ y, P x y) :
    ∃ R f, M.IsSetFunctionFromTo I f X R ∧ ∀ x y, M.PairMember I x y f → P x y := by
  obtain_dep ⟨R,f,fn,pick⟩ := ZFC.collect_choice_l I C φ env X (by
    intro x h
    obtain_dep ⟨y,e⟩ := total x h
    exact ⟨y,(read x y).mpr e⟩)
  exact ⟨R,f,fn,fun x y e => (read x y).mp (pick x y e)⟩

theoremₛ choose_range (φ : BinarySchema n) (env : Env M n) {P : M.Domain → M.Domain → Prop}
    (read : ∀ x y, φ.denote env x y ↔ P x y)
    (ord : M.IsOrdinal ρ) (size : M.CardinalLessOrEqual I X ρ)
    (total : ∀ x, M.mem x X → ∃ y, P x y) :
    ∃ Y, M.CardinalLessOrEqual I Y ρ ∧ (∀ y, M.mem y Y → ∃ x, M.mem x X ∧ P x y) ∧
      ∀ x, M.mem x X → ∃ y, M.mem y Y ∧ P x y := by
  obtain_dep ⟨_,f,fn,pick⟩ := choose_graph C φ env read total
  obtainₛ Y, ran := ⟪ranₛ(f)⟫ via Z, fn
  refine ⟨Y,ZF.range_size_l I Z ord size fn ran,?_,?_⟩
  · intro y m
    obtain_dep ⟨x,xy⟩ := (ran y).mp m
    exact ⟨x,fn.input_mem_of_pairMember xy,pick x y xy⟩
  intro x h
  obtain_dep ⟨y,_,xy⟩ := fn.2.2 x h
  exact ⟨y,(ran y).mpr ⟨x,xy⟩,pick x y xy⟩

theoremₛ code_bound (φ : BinarySchema n) (env : Env M n) {P : M.Domain → M.Domain → Prop}
    (read : ∀ x p, φ.denote env x p ↔ P x p)
    (total : ∀ x, M.mem x X → ∃ p, P x p)
    (target : ∀ x p, P x p → M.mem p A)
    (det : ∀ x y p, P x p → P y p → x = y) :
    M.CardinalLessOrEqual I X A := by
  obtain_dep ⟨_,f,fn,pick⟩ := choose_graph C φ env read total
  refine ⟨f,⟨fn.1,fn.2.1,?_⟩,fun x y p xp yp => det x y p (pick x p xp) (pick y p yp)⟩
  intro x h
  obtain_dep ⟨p,_,xp⟩ := fn.2.2 x h
  exact ⟨p,target x p (pick x p xp),xp⟩

theoremₛ triple_bound (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w ρ)
    (sa : M.CardinalLessOrEqual I A ρ) (sb : M.CardinalLessOrEqual I B ρ)
    (sd : M.CardinalLessOrEqual I D ρ) (φ : BinarySchema n) (env : Env M n)
    {P : M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    (read : ∀ x p, φ.denote env x p ↔ ∃ a, M.mem a A ∧ ∃ b, M.mem b B ∧
      ∃ d, M.mem d D ∧ Rd_triple_d p a b d ∧ P x a b d)
    (total : ∀ x, M.mem x X → ∃ a, M.mem a A ∧ ∃ b, M.mem b B ∧
      ∃ d, M.mem d D ∧ P x a b d)
    (det : ∀ x y a b d, P x a b d → P y a b d → x = y) :
    M.CardinalLessOrEqual I X ρ := by
  obtainₛ V, bv := ⟪B × D⟫ using I via Z
  obtainₛ W, aw := ⟪A × V⟫ using I via Z
  have sv := ZF.infinite_product_l I Z hw inf sb sd bv
  have sw := ZF.infinite_product_l I Z hw inf sa sv aw
  refine transLE C (code_bound C φ env read ?_ ?_ ?_) sw
  · intro x h
    obtain_dep ⟨a,ha,b,hb,d,hd,q⟩ := total x h
    obtain_dep ⟨t,ht⟩ := I.total b d
    obtain_dep ⟨p,hp⟩ := I.total a t
    exact ⟨p,a,ha,b,hb,d,hd,⟨t,ht,hp⟩,q⟩
  · rintro x p ⟨a,ha,b,hb,d,hd,⟨t,ht,hp⟩,_⟩
    exact (aw p).mpr ⟨a,ha,t,(bv t).mpr ⟨b,hb,d,hd,ht⟩,hp⟩
  rintro x y p ⟨a,_,b,_,d,_,h,hx⟩ ⟨a',_,b',_,d',_,g,hy⟩
  obtain ⟨rfl,rfl,rfl⟩ := h.unique_l g
  exact det x y a b d hx hy

end InfinitaryCombinatorics.DoddJensen.Guessing
