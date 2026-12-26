import InfinitaryCombinatorics.InnerModel.Lists.NumberCut
import InfinitaryCombinatorics.InnerModel.CoreCofinality
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateModel
import YesMetaZFC.SetTheory.InnerModel.Recursion.Injection

/-! # Reading the actual cardinals of the full predicate universe

`J[A]` denotes the union of the predicate levels. The injection
quantifier ranges over that union. Restricting the quantifier to
`J_μ[A]` will require a separate cut argument.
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

set_predicate ClassIndexed / classIndexed_m (A a b) in M using p,I :=
  ⟪∃ f, Ja_member_d(A,f) ∧ Formula.satisfies_isInjectionFromTo_iff(f,b,a)⟫

set_predicate PredicateHartogs / predicateHartogs_m (A a t) in M using p,I,p.1 :=
  ⟪KP.ord0_sat_l(t) ∧ ∀ b, KP.ord0_sat_l(b) → (b ∈ t ↔ ClassIndexed(A,a,b))⟫

set_predicate PredicateLimit / predicateLimit_m (A μ) in M using p,I,p.1 :=
  ⟪∀ b ∈ μ, ∃ t ∈ μ, PredicateHartogs(A,b,t)⟫

end

section
variable (Z : M.Models ZF) (A : M.Domain)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "N" => ja_model_l Z A
local_alias "W" => ja_model_zf_l Z A
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : N.Domain → M.Domain)
variable {a b t μ : N.Domain}

theoremₛ classIndexed_iff :
    ClassIndexed k A a.val b.val ↔ N.CardinalLessOrEqual J b a := by
  have im := (ja_class_l Z A).inner_l
  constructor
  · rintro ⟨f,mem,ff⟩
    let g : N.Domain := ⟨f,mem⟩
    refine ⟨g,(co_inj0_iff_l l).mp ?_⟩
    transferₛ from ((co_inj0_iff_l k).mpr ff) via
      (delta0_image_l (M := N) (N := M) e im.inj im.full) using [W.1]
  rintro ⟨f,ff⟩
  exact ⟨f.val,f.property,KP.kp_injection_image_l l k e im.inj im.full ff⟩

theoremₛ predicateHartogs_iff :
    PredicateHartogs k A a.val t.val ↔ N.IsHartogsNumber J t a := by
  have im := (ja_class_l Z A).inner_l
  have ord := KP.kp_ord_image_l l k e im.inj im.full (a := t)
  constructor
  · rintro ⟨ot,h⟩
    exact ⟨ord.mpr ot, fun b ob => (h b.val ((KP.kp_ord_image_l l k e im.inj im.full).mp ob)).trans
      (classIndexed_iff Z A (a := a) (b := b))⟩
  rintro ⟨ot,h⟩
  refine ⟨ord.mp ot,fun x ox => ?_⟩
  let b : N.Domain := ⟨x,ja_member_ordinal_l Z A ox⟩
  exact (h b ((KP.kp_ord_image_l l k e im.inj im.full (a := b)).mpr ox)).trans
    (classIndexed_iff Z A (a := a) (b := b)).symm

theoremₛ predicateLimit_iff :
    PredicateLimit k A μ.val ↔ ∀ b, N.mem b μ → ∃ t, N.mem t μ ∧ N.IsHartogsNumber J t b := by
  constructor
  · intro h b bm
    obtain_dep ⟨r,rm,cut⟩ := h b.val bm
    let t : N.Domain := ⟨r,μ.property.transitive_l Z rm⟩
    exact ⟨t,rm,(predicateHartogs_iff Z A (a := b) (t := t)).mp cut⟩
  intro h a am
  let b : N.Domain := ⟨a,μ.property.transitive_l Z am⟩
  obtain_dep ⟨t,tm,cut⟩ := h b am
  exact ⟨t.val,tm,(predicateHartogs_iff Z A).mpr cut⟩

/-- Regularity descends independently of the computations in J[A].
An internal short cofinal set and its injection are also short and
cofinal in the ambient model. -/
theoremₛ predicate_regular (reg : M.IsRegularCardinal I μ.val) : N.IsRegularCardinal J μ := by
  have im := (ja_class_l Z A).inner_l
  have lim := (KP.kp_limit_image_l l k e im.inj im.full (a := μ)).mpr reg.isLimitOrdinal
  obtain_dep ⟨d,cf⟩ := ZF.cofinality_exists_l J W lim
  rcases KP.ordinal_trichotomy_l l cf.isCardinal.1 lim.1 with eq | lt | gt
  · exact eq ▸ cf
  · obtain_dep ⟨Y,co,_,inj⟩ := cofinalWitness J W cf
    have ext : M.IsCofinalSubset Y.val μ.val := by
      refine ⟨reg.isLimitOrdinal,fun x m => co.2.1 ⟨x,Y.property.transitive_l Z m⟩ m,
        fun x => ⟨fun xm => ?_,?_⟩⟩
      · obtain_dep ⟨y,hy,xy⟩ := (co.2.2 ⟨x,μ.property.transitive_l Z xm⟩).mp xm
        exact ⟨y.val,hy,xy⟩
      rintro ⟨y,hy,xy⟩
      exact reg.isCardinal.1.transitive y (co.2.1 ⟨y,Y.property.transitive_l Z hy⟩ hy) x xy
    obtain_dep ⟨_,low⟩ := cofinalIndex_le I Z reg ext
    exact (ZF.cardinal_not_le_member_l I Z reg.isCardinal (show M.mem d.val μ.val from lt)
      (ZF.exists_compositionInjection Z I low (KP.kp_injection_image_l l k e im.inj im.full inj))).elim
  obtain_dep ⟨_,s⟩ := cf.hasCofinalSequence
  exact (ZF.cardinal_not_le_member_l J W cf.isCardinal gt
    ⟨_,s.isSetInjectionFromTo W J⟩).elim

end

end InfinitaryCombinatorics.DoddJensen.Guessing
