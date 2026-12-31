import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import YesMetaZFC.Model.SetTheory.Internal.Hereditary
import Formalizations.CHBracket.RelativeDiagonal
import Formalizations.CHBracket.AlternatingRule

/-!
# An internal elementary embedding with critical point κ

We use the full YesMetaZFC predicate for elementary maps between
membership structures, including all formula codes of the ambient
model. We do not assume a measure or a well-founded ambient model.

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
variable {S : Structure.{1}} {κ U D V J w A B X Y a b c d e g h i j k m n p q r s t x y z : S.Domain}

section
variable (I : kpair_convention_l.Interpretation S)

set_predicate Map_d / mapWitness_m (w κ U V J) in S using I :=
  ⟪Formula.satisfies_isTransitive_iff(V) ∧
    (∃ c R d T, smem_sat_l(c,U,R) ∧ smem_sat_l(d,V,T) ∧ smap_sat_l(w,c,d,U,V,J)) ∧
    (∀ a ∈ κ, rd_entry0_sat_l(a,a,J)) ∧ (∃ b, rd_entry0_sat_l(κ,b,J) ∧ κ ∈ b) ∧
    ∀ A, A ⊆ κ → (A ∈ U ↔ A ∈ V)⟫

set_predicate Gitman_d / gitman_m (κ) in S using I :=
  ⟪start_sat_l(κ) ∧ ∃ w, Formula.satisfies_isOmega_iff(w) ∧
    ∀ A, A ⊆ κ → ∃ U V J, source_sat_l(U,κ) ∧ A ∈ U ∧ Map_d(w,κ,U,V,J)⟫

set_predicate HasGitman_d / hasGitman_m () bound in S using I :=
  ⟪∃ κ, Gitman_d(κ)⟫

end

def hasEmbedding : Sentence := ⟨hasGitman_m,hasGitman_m_freeClosed⟩

/-- The functions and environments here may have nonstandard ground codes. -/
structure Arrow (κ : S.Domain) where
  zfc : S.Models ZFC
  U : S.Domain
  V : S.Domain
  J : S.Domain
  src : Source_d S U κ
  trg : S.TransitiveSet V
  dest : S.mem κ V
  j : {x // S.mem x U} → {x // S.mem x V}
  coded : CodedMap (S := S) j J
  elem : ElementaryIn (M := part S U ⟨κ,src.2.2.2.1⟩) (N := part S V ⟨κ,dest⟩) j
  fixes : ∀ i, S.mem i κ → Rd_entry_d i i J
  moves : ∃ b, Rd_entry_d κ b J ∧ S.mem κ b
  powers : ∀ A, S.MemberSubset A κ → (S.mem A U ↔ S.mem A V)

theorem arrow (Z : S.Models ZFC) (hw : S.IsOmega w) (src : Source_d S U κ)
    (a : Map_d (pairing Z) w κ U V J) :
    ∃ W : Arrow (S := S) κ, W.U = U ∧ W.V = V ∧ W.J = J := by
  obtain ⟨tr,⟨c,R,d,T,m,n,f⟩,fix,moves,power⟩ := a
  have zf := ZFC.models_zf_l Z
  let I := pairing Z
  obtain ⟨e,_,h⟩ := f.project_l I zf hw m.1 n.1
  have dest : S.mem κ V := by
    obtain ⟨b,v,u⟩ := moves
    exact tr b (f.1.1.output_mem_of_pairMember v) _ u
  have p : ∃ x, S.mem x U := ⟨_,src.2.2.2.1⟩
  have q : ∃ x, S.mem x V := ⟨_,dest⟩
  have elem : ElementaryIn (M := part S U p) (N := part S V q) e := by
    intro k φ hc ρ η he
    refine (smem_formula_l I m (part S U p).nonempty φ ρ).trans ?_
    refine Iff.trans ?_ (smem_formula_l I n (part S V q).nonempty φ η).symm
    apply smap_source_l I zf hw m.1 n.1 f φ hc
    intro i
    change S.PairMember I (ρ.bound i).val (η.bound i).val J
    rw [he i]
    exact h _
  exact ⟨⟨Z,U,V,J,src,tr,dest,e,⟨fn0_of_function_l (ZF.modelsKP zf) f.1.1,h⟩,
    elem,fix,moves,power⟩,rfl,rfl,rfl⟩

end Embeddings
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
