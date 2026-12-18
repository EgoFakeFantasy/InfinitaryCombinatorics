import CategoryBudgets

/-! A dominating family and a matching family yield a nonmeager set. -/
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
open WidthCoding

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Hitting_d / hitting_m (w Q) in M using I :=
  ⟪(∀ q ∈ Q, Formula.satisfies_isFunctionFromTo_iff(q,w,w)) ∧
    ∀ d, Formula.satisfies_isFunctionFromTo_iff(d,w,w) → ∃ q ∈ Q, Stem.matches_sat_l(w,q,d)⟫

/-- Given an arbitrary proposed meager cover of the range, choose
the bound first. Only then choose the predictor that hits the code
at the previously fixed lengths. -/
theoremₛ product_positive (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (inf : M.IsInfiniteCardinal pairs w k) (dom : Values.DomFamily_d pairs w D)
    (hit : Hitting_d pairs w Q) (ds : M.CardinalLessOrEqual pairs D k)
    (qs : M.CardinalLessOrEqual pairs Q k) :
    ∃ X, M.CardinalLessOrEqual pairs X k ∧ Positive_d M w S N X := by
  obtain_dep ⟨J,plan⟩ := schedule Z hw space.1
  obtain_dep ⟨E,code⟩ := codes Z hw
  obtain_dep ⟨f,ff,fallbackMove⟩ := fallback Z hw space plan
  obtain_dep ⟨T,table,law⟩ := select_envelopes Z hw space ff dom.1
  obtainₛ W,prod := ⟪D × Q⟫ using pairs
  have size := ZF.infinite_product_l pairs zf hw inf ds qs prod
  let ρ := (((((Definable.nilEnv w).push w).push S).push J).push E).push T
  let φ : BinarySchema 5 := {
    code := closedₛ success_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel v x : φ.denote ρ v x ↔ Success_d pairs w S J E T v x :=
    readₛ success_sat_l pairs Z.1 ((ρ.push v).push x)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,read⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := W) (Y := N) (by
    intro v hv
    obtain_dep ⟨g,hg,q,hq,pair⟩ := (prod v).mp hv
    obtain_dep ⟨x,hx,ok⟩ := real_from_pair Z hw space plan code ff fallbackMove table law hg
      (dom.1 g hg) (hit.1 q hq) pair
    exact ⟨x,hx,(rel v x).mpr ok⟩)
  obtainₛ X,ran := ⟪ranₛ(F)⟫
  refine ⟨X,small_range Z inf.1.1 size fn.1 fn.2.1 ran,?_,?_⟩
  · intro x hx
    obtain_dep ⟨v,vx⟩ := (ran x).mp hx
    exact fn.output_mem_of_pairMember vx
  rintro ⟨R,dense,miss⟩
  obtain_dep ⟨h,hh,steps⟩ := guide Z hw space plan dense
  have fh := (space.2 h).mp hh
  obtain_dep ⟨g,hg,le⟩ := dom.2 h fh
  obtain_dep ⟨K,gK⟩ := (table.2.1 g).mp hg
  obtain_dep ⟨d,fd,enc⟩ := code_prefixes Z hw code (law g K gK).fn fh
  obtain_dep ⟨q,hq,often⟩ := hit.2 d fd
  obtain_dep ⟨v,vgq⟩ := (pairs).total g q
  obtain_dep ⟨x,vx⟩ := (fn.2.1 v).mp ((prod v).mpr ⟨g,hg,q,hq,vgq⟩)
  exact miss x ((ran x).mpr ⟨v,vx⟩)
    ((rel v x).mp (read v x vx) g q K vgq gK R h d fh steps le enc often)

theoremₛ cofinal_from_hits (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (inf : M.IsInfiniteCardinal pairs w k) (dom : Values.DomFamily_d pairs w D)
    (hit : Hitting_d pairs w Q) (ds : M.CardinalLessOrEqual pairs D k)
    (qs : M.CardinalLessOrEqual pairs Q k) :
    (inclusion M w S N).Upper pairs k := by
  obtain_dep ⟨X,size,pos⟩ := product_positive Z hw space inf dom hit ds qs
  exact product_base Z hw space inf pos dom size ds

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
