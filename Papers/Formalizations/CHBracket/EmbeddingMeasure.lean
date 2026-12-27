import Formalizations.CHBracket.EmbeddingCompleteness

/-!
# Recovering weak amenability by power set preservation

Form the trace in the target by separation. It is a subset of the
critical point, so the source contains the very same set.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Embeddings
open YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport (pairing)
variable {S : Structure.{1}} {κ U D V J w A B a b c d e g h i j k m n p q r s t x y z : S.Domain}

namespace Arrow
variable (W : Arrow (S := S) κ)

theorem amenable (d : W.Derived D) : Amenable_d S κ W.U D := by
  intro r u seq sub
  let f : W.X.Domain := ⟨r,u⟩
  let g := W.j f
  let k := W.seed
  have base := ZFCMinus.models_kp_l W.target
  have sep : Sep_schema_d W.Y := separation W.target
  obtainₛ C, t := ⟪i ∈ k | ∃ A, link_sat_l(g,i,A) ∧ k ∈ A⟫ via sep
  have bound : S.MemberSubset C.val κ := by
    intro i m
    exact ((t ⟨i,W.trg _ C.property _ m⟩).mp m).1
  refine ⟨C.val,(W.powers _ bound).mpr C.property,fun i => ⟨?_,?_⟩⟩
  · intro h
    let a : W.Y.Domain := ⟨i,W.trg _ C.property _ h⟩
    obtain ⟨hi,b,v,hb⟩ := (t a).mp h
    obtain ⟨x,l,_,un⟩ := W.lookup f seq (i := a) hi hi
    exact ⟨hi,x.val,(W.large d x).mpr ⟨(W.subset x W.K).mp (sub _ hi _ l),(un b v).symm ▸ hb⟩,l⟩
  rintro ⟨m,y,hy,v⟩
  let a : W.Y.Domain := ⟨i,W.trg _ W.dest _ m⟩
  obtain ⟨x,l,b,_⟩ := W.lookup f seq (i := a) m m
  obtain ⟨_,_,unique⟩ := seq.2 _ m
  have eq : y = x.val := (unique _ v).symm.trans (unique _ l)
  exact (t a).mpr ⟨m,W.j x,b,((W.large d x).mp (eq ▸ hy)).2⟩

theorem measure (ord : S.IsOrdinal κ) : ∃ D, Measure_d S κ W.U D := by
  obtain ⟨D,d⟩ := W.derived
  exact ⟨D,W.internal d,W.filter d,W.complete ord d,W.amenable d,W.normal d⟩

end Arrow

theorem to_strong (Z : S.Models ZFC) (h : Gitman_d (pairing Z) κ) : StrongAt_d S κ := by
  obtain ⟨start,w,hw,all⟩ := h
  refine ⟨start,fun A sub => ?_⟩
  obtain ⟨U,V,J,src,t,r⟩ := all A sub
  obtain ⟨W,rfl,rfl,rfl⟩ := arrow Z hw src r
  obtain ⟨D,d⟩ := W.measure (cardinal (ZF.modelsKP (ZFC.models_zf_l Z)) start).1
  exact ⟨W.U,D,src,t,d⟩

theorem strong_of_embedding (Z : S.Models ZFC) (a : S.SatisfiesSentence hasEmbedding) :
    S.SatisfiesSentence hasStronglyRamsey := by
  obtain ⟨κ,k⟩ := (hasGitman_sat_l (pairing Z) Z.1 _).mp ((Object.at_env _ S.nonempty.some).mp a)
  exact (Object.at_env _ S.nonempty.some).mpr
    ((hasStrong_sat_l S Z.1 _).mpr ⟨κ,to_strong Z k⟩)

theorem derive_measure : Derives ZFC (Object.implies hasEmbedding hasStronglyRamsey) := by
  apply Object.LargeModels.complete (.zf .extensionality)
  intro N z
  exact (Object.implication_at _ _).mpr (strong_of_embedding z)

end Embeddings
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
