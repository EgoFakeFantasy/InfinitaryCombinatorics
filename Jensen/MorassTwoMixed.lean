import MorassTwoProducts

/-! # Internal common final factors

Equal-source directedness and the triangle law suffice for mixed
sources. The proof works directly with the three-component product
predicate, including the action on arrows. It also yields a ZF
derivation for arbitrary codes satisfying the upper-table laws.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate Common_d / morassTwoCommon_m (D U i j k a b f g) in M :=
  ⟪∃ r ∈ k, i ∈ r ∧ j ∈ r ∧ ∃ t p q, Leg_d(U,r,k,t) ∧ Leg_d(U,i,r,p) ∧ Leg_d(U,j,r,q) ∧
    Vertical_d(D,a,p,t,f) ∧ Vertical_d(D,b,q,t,g)⟫

theoremₛ Stages_d.mixed_aux (s : Stages_d D U H) (o : M.IsOrdinal H)
    (kH : M.mem k H) (l : M.IsLimitOrdinal k) (ij : M.mem i j)
    (x : Cell_d U i a A) (y : Cell_d U j b B) (hf : Leg_d U i k f) (hg : Leg_d U j k g) :
    Common_d D U i j k a b f g := by
  obtain ⟨c,C,z⟩ := s.1.cell kH
  have row := s.row kH z
  obtain ⟨p,h,ip,jh,ef⟩ := (row.triple ij hg.1 x).2 _ hf
  obtain ⟨r,rk,jr,t,u,q,rt,ju,jq,eh,eg⟩ := (row.limit l).1 j hg.1 _ _ _ _ y jh hg
  have rH := o.transitive _ kH _ rk
  obtain ⟨d,E,w⟩ := s.1.cell rH
  have level := s.row rH w
  obtain ⟨v,iv,pv⟩ := (level.triple ij jr x).1 _ _ ip ju
  have pe := (s.row (o.transitive _ kH _ hg.1) y).map x ip
  have oa := s.ord (o.transitive _ kH _ hf.1) x
  exact ⟨r,rk,iv.1,jr,t,v,q,rt,iv,jq,
    pv.assoc eh ef pe (level.map y ju) (level.map x iv) oa,eg⟩

theoremₛ Stages_d.mixed (s : Stages_d D U H) (Z : M.Models ZF) (o : M.IsOrdinal H)
    (kH : M.mem k H) (l : M.IsLimitOrdinal k)
    (x : Cell_d U i a A) (y : Cell_d U j b B) (hf : Leg_d U i k f) (hg : Leg_d U j k g) :
    Common_d D U i j k a b f g := by
  rcases l.1.compare_eq_l Z.1 hf.1 hg.1 with rfl|ij|ji
  · obtain ⟨rfl,rfl⟩ := s.1.eq (o.transitive _ kH _ hf.1) x y
    obtain ⟨_,_,w⟩ := s.1.cell kH
    obtain ⟨r,rk,ir,e⟩ := ((s.row kH w).limit l).1 _ hf.1 _ _ _ _ x hf hg
    exact ⟨r,rk,ir,ir,e⟩
  · exact s.mixed_aux o kH l ij x y hf hg
  obtain ⟨r,rk,jr,ir,t,q,p,rt,jq,ip,eg,ef⟩ := s.mixed_aux o kH l ji y x hg hf
  exact ⟨r,rk,ir,jr,t,p,q,rt,ip,jq,ef,eg⟩

set_predicate Mixed_d / morassTwoMixed_m () in M :=
  ⟪∀ D U H, Formula.satisfies_isOrdinal_iff(H) → Stages_d(D,U,H) →
    ∀ k ∈ H, Formula.satisfies_isLimitOrdinal_iff(k) →
      ∀ i j a b A B f g, Cell_d(U,i,a,A) → Cell_d(U,j,b,B) →
        Leg_d(U,i,k,f) → Leg_d(U,j,k,g) → Common_d(D,U,i,j,k,a,b,f,g)⟫

def mixed : Sentence := ⟨morassTwoMixed_m,morassTwoMixed_m_freeClosed⟩

theoremₛ mixed_models (Z : M.Models ZF) : M.SatisfiesSentence mixed := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoMixed_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro D U H o s k kH l i j a b A B p q x y hp hq
  exact s.mixed Z o kH l x y hp hq

theoremₛ mixed_derives : Derives ZF mixed :=
  of_models .extensionality fun _ => mixed_models

theoremₛ mixed_in_L_derives : Derives ZF (inL mixed) :=
  in_L _ fun _ h => mixed_models (lZF h)

end InfinitaryCombinatorics.Jensen.MorassTwo
