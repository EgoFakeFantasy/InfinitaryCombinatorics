import CategoryDoublePositive

/-! Category and eventual difference have the same bounds on both sides. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}
open InternalRelation WidthCoding

variable (M : Structure.{u}) in
set_predicate MissSet_d / missSet_m (w N g X) in M :=
  ⟪∀ f, f ∈ X ↔ f ∈ N ∧ ¬ Stem.matches_sat_l(w,f,g)⟫

theoremₛ miss_set (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (fg : M.IsSetFunctionFromTo pairs g w w) :
    ∃ X, Member_d M w S N X ∧ MissSet_d M w N g X := by
  obtainₛ X,test := ⟪f ∈ N | ¬ Stem.matches_sat_l(w,f,g)⟫
  refine ⟨X,⟨fun f hf => ((test f).mp hf).1,?_⟩,test⟩
  apply avoided Z hw space.1
  refine ⟨g,fg,fun f hf => ?_⟩
  apply Classical.byContradiction
  intro no
  apply ((test f).mp hf).2
  intro m hm
  apply Classical.byContradiction
  intro miss
  refine no ⟨m,hm,?_⟩
  intro i hi mi a b ia ib eq
  subst a
  exact miss ⟨i,hi,mi,b,fg.output_mem_of_pairMember ib,ia,ib⟩

variable {C : M.Domain → M.Domain → Prop}

/-- The forward implication is a Tukey reduction. For the reverse
implication below we use two successive choices of a matching function. -/
theoremₛ incidence_to_difference (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (diff : ∀ f g, C f g ↔ ¬ Stem.Matches_d M w f g) :
    (membership M w S N).Reduces (functions pairs w C) pairs := by
  obtain_dep ⟨D,mem⟩ := ideal Z w S N
  obtain_dep ⟨a,fa,id⟩ := identity_map Z (X := N) (Q := fun x => M.mem x N) (fun _ => Iff.rfl)
  have fns : M.IsFunctionSpace pairs N w w := space.2
  let ρ := ((Definable.nilEnv w).push w).push N
  let φ : BinarySchema 2 := {
    code := closedₛ missSet_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel g X : φ.denote ρ g X ↔ MissSet_d M w N g X :=
    readₛ missSet_sat_l M Z.1 ((ρ.push g).push X)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨b,fb,law⟩ := select_map Z φ ρ fns mem rel (fun _ => miss_set Z hw space)
  refine ⟨a,b,⟨fa.1,?_⟩,fb,?_⟩
  · intro f hf
    obtain_dep ⟨x,hx,fx⟩ := fa.2 f hf
    exact ⟨x,(fns x).mp hx,fx⟩
  intro f x g X hf _ fx gx no
  have eq := id f x fx
  subst x
  exact ((law g X gx) f).mpr ⟨hf,(diff f g).mp no⟩

/-- Equivalence for every ordinal size bound, including finite ones. -/
theoremₛ cover_iff_difference (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (diff : ∀ f g, C f g ↔ ¬ Stem.Matches_d M w f g) (ord : M.IsOrdinal k) :
    (membership M w S N).Upper pairs k ↔ (functions pairs w C).Upper pairs k := by
  refine ⟨?_,(incidence_to_difference Z hw space diff).upper Z ord⟩
  intro cover
  apply Classical.byContradiction
  intro no
  apply below_iff.mp (below_cov_of_matches Z hw space ord ?_) cover
  intro A size family
  obtain_dep ⟨q,fq,hits⟩ := (below_iff.mpr no) A size family
  exact ⟨q,fq,fun d hd => Classical.byContradiction fun bad =>
    hits d hd ((diff q d).mpr bad)⟩

theoremₛ non_iff_difference (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (diff : ∀ f g, C f g ↔ ¬ Stem.Matches_d M w f g) (ord : M.IsOrdinal k) :
    (membership M w S N).dual.Upper pairs k ↔ (functions pairs w C).dual.Upper pairs k := by
  refine ⟨(incidence_to_difference Z hw space diff).dual.upper Z ord,?_⟩
  rintro ⟨Q,size,sub,hit⟩
  have good : Hitting_d pairs w Q := by
    refine ⟨sub,fun d fd => ?_⟩
    obtain_dep ⟨q,hq,ok⟩ := hit d fd
    exact ⟨q,hq,Classical.byContradiction fun no => ok ((diff q d).mpr no)⟩
  obtain_dep ⟨X,cap,small,out⟩ := positive_of_hits Z hw space ord good size
  refine ⟨X,cap,small,fun Y hy => ?_⟩
  apply Classical.byContradiction
  intro none
  obtain ⟨R,dense,miss⟩ := hy.2
  exact out ⟨R,dense,fun x hx =>
    miss x (Classical.byContradiction fun bad => none ⟨x,hx,bad⟩)⟩

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
