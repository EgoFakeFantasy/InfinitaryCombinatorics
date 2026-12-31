import CategoryResponse
import CategoryExistence

/-! The additivity identity for category, including the lower bound. -/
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

/-- Choose a common pattern using cov(ℳ), then bound its many
response functions using 𝔟. The exceptional set for these two parameters
is a meager upper bound of the original family. -/
theoremₛ common_bound (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (bn : Values.UnbLeast_d pairs w b) (cv : Cov_d pairs w S N c)
    (kb : M.mem k b) (kc : M.mem k c) (size : M.CardinalLessOrEqual pairs A k)
    (all : ∀ X, M.mem X A → Member_d M w S N X) :
    ∃ Y, Member_d M w S N Y ∧ ∀ X, M.mem X A → M.MemberSubset X Y := by
  obtain_dep ⟨J,plan⟩ := schedule Z hw space.1
  have low : (membership M w S N).Minimum pairs c := InternalRelation.minimum_iff.mpr cv
  have ord := bn.1.1.mem kb
  obtain_dep ⟨p,hp,answers⟩ := common_pattern Z hw space plan ord (low.2.2 k kc) size all
  let ρ := ((((Definable.nilEnv w).push w).push N).push J).push p
  let φ : BinarySchema 4 := {
    code := closedₛ response_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel X h : φ.denote ρ X h ↔ Response_d M w N J p X h :=
    readₛ response_sat_l M Z.1 ((ρ.push X).push h)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := A) (Y := N) (by
    intro X hx
    obtain_dep ⟨h,hh,ok⟩ := answers X hx
    exact ⟨h,hh,(rel X h).mpr ok⟩)
  obtainₛ H,ran := ⟪ranₛ(F)⟫
  have bound : ∃ g, M.mem g N ∧ ∀ h, M.mem h H → LeStar M w h g := by
    apply Classical.byContradiction
    intro no
    apply bn.2.2 k kb H (small_range Z ord size fn.1 fn.2.1 ran)
    constructor
    · intro h hh
      obtain_dep ⟨X,xh⟩ := (ran h).mp hh
      exact (space.2 h).mp (fn.output_mem_of_pairMember xh)
    intro g fg
    apply Classical.byContradiction
    intro none
    exact no ⟨g,(space.2 g).mpr fg,fun h hh =>
      Classical.byContradiction fun bad => none ⟨h,hh,bad⟩⟩
  obtain_dep ⟨g,hg,le⟩ := bound
  obtain_dep ⟨Y,hy,ex⟩ := exceptional_set Z hw space plan hp hg
  refine ⟨Y,hy,fun X hx => ?_⟩
  obtain_dep ⟨h,xh⟩ := (fn.2.1 X).mp hx
  exact (rel X h).mp (law X h xh) g hg (le h ((ran h).mpr ⟨X,xh⟩)) Y ex

/-- add(ℳ) = min{𝔟, cov(ℳ)}. The disjunction identifies which upper
bound is attained, including when both are equal. -/
theoremₛ add_eq_min (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (ad : Add_d pairs w S N a) (bn : Values.UnbLeast_d pairs w b)
    (cv : Cov_d pairs w S N c) :
    (a = b ∨ M.mem a b) ∧ (a = c ∨ M.mem a c) ∧ (a = b ∨ a = c) := by
  have ab := add_le_b Z hw space ad bn
  have ac := add_le_cov Z hw space ad cv
  refine ⟨ab,ac,?_⟩
  rcases ab with eq | lt
  · exact .inl eq
  rcases ac with eq | lt'
  · exact .inr eq
  obtain_dep ⟨A,size,bad⟩ := ad.2.1
  obtain_dep ⟨Y,hy,upper⟩ := common_bound Z hw space bn cv lt lt' size bad.1
  obtain_dep ⟨X,hx,no⟩ := bad.2 Y hy
  exact (no (upper X hx)).elim

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
