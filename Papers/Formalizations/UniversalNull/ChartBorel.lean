import Formalizations.UniversalNull.Decoding
import Formalizations.UniversalNull.Hulls
import GuardrailPacking

/-! Borel operations for the chart definition. The family of inverse images
is formed inside the same model, so its countability is internal. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}

variable {I J F R U : M.Domain}

theoremₛ pre_union (fn : M.IsSetFunctionFromTo pairs f P P)
    (un : M.IsUnionOf U F) (pre : Pre_d M P f U V)
    (fromX : ∀ Y, M.mem Y R → ∃ X, M.mem X F ∧ Pre_d M P f X Y)
    (toY : ∀ X, M.mem X F → ∃ Y, M.mem Y R ∧ Pre_d M P f X Y) :
    M.IsUnionOf V R := by
  intro x
  constructor
  · intro hx
    obtain_dep ⟨_,y,hy,xy⟩ := (pre x).mp hx
    obtain_dep ⟨X,hX,yX⟩ := (un y).mp hy
    obtain_dep ⟨Y,hY,read⟩ := toY X hX
    exact ⟨Y,hY,(read_pre Z fn read xy).mpr yX⟩
  rintro ⟨Y,hY,xY⟩
  obtain_dep ⟨X,hX,read⟩ := fromX Y hY
  obtain_dep ⟨_,y,yX,xy⟩ := (read x).mp xY
  exact (read_pre Z fn pre xy).mpr ((un y).mpr ⟨X,hX,yX⟩)

theoremₛ pre_borel (fn : M.IsSetFunctionFromTo pairs f P P) (uf : Uniform_d M w f)
    (bor : Borel_d pairs w P X) (pre : Pre_d M P f X Y) : Borel_d pairs w P Y := by
  refine ⟨fun x hx => ((pre x).mp hx).1,?_⟩
  intro I sig
  obtainₛ Q,py := ⟪𝒫(P)⟫
  obtainₛ J,cut := ⟪A ∈ Q | ∃ B ∈ I, pre_sat_l(P,f,A,B)⟫
  have get A (hA : M.mem A J) B (ab : Pre_d M P f A B) : M.mem B I := by
    obtain_dep ⟨_,C,hc,ac⟩ := (cut A).mp hA
    have eq := Z.1.eq_of_same_members C B fun x => (ac x).trans (ab x).symm
    exact eq ▸ hc
  apply get X _ Y pre
  apply bor.2
  refine ⟨?_,?_,?_⟩
  · intro A op
    obtain_dep ⟨B,ab⟩ := pre_exists Z P f A
    exact (cut A).mpr ⟨(py A).mpr op.1,B,sig.1 B (pre_open Z fn uf op ab),ab⟩
  · intro A hA B comp
    obtain_dep ⟨C,ac⟩ := pre_exists Z P f A
    obtain_dep ⟨D,bd⟩ := pre_exists Z P f B
    refine (cut B).mpr ⟨(py B).mpr (fun x hx => ((comp x).mp hx).1),D,
      sig.2.1 C (get A hA C ac) D ?_,bd⟩
    intro x
    constructor
    · intro hx
      obtain_dep ⟨hp,y,hy,xy⟩ := (bd x).mp hx
      exact ⟨hp,fun h => ((comp y).mp hy).2 ((read_pre Z fn ac xy).mp h)⟩
    rintro ⟨hp,out⟩
    obtain_dep ⟨y,hy,xy⟩ := fn.2.2 x hp
    exact (read_pre Z fn bd xy).mpr ((comp y).mpr ⟨hy,fun h => out ((read_pre Z fn ac xy).mpr h)⟩)
  intro F sub size U un
  obtain_dep ⟨R,b,fromX,toY⟩ := pre_family Z P f size
  obtain_dep ⟨V,uv⟩ := pre_exists Z P f U
  refine (cut U).mpr ⟨(py U).mpr ?_,V,sig.2.2 R ?_ b V (pre_union Z fn un uv fromX toY),uv⟩
  · intro x hx
    obtain_dep ⟨A,hA,xa⟩ := (un x).mp hx
    exact (py A).mp ((cut A).mp (sub A hA)).1 x xa
  intro B hb
  obtain_dep ⟨A,ha,ab⟩ := fromX B hb
  exact get A (sub A ha) B ab

theoremₛ borel_inter (hw : M.IsOmega w) (a : Borel_d pairs w P A)
    (b : Borel_d pairs w P B) (cut : ∀ x, M.mem x X ↔ M.mem x A ∧ M.mem x B) :
    Borel_d pairs w P X := by
  obtainₛ C,c := ⟪x ∈ P | x ∉ A⟫
  obtainₛ D,d := ⟪x ∈ P | x ∉ B⟫
  obtainₛ F,p := ⟪{C,D}⟫
  obtainₛ U,u := ⟪⋃F⟫
  have cnt := ZF.finite_countable_l pairs zf hw (Guardrail.finite_pair Z hw p)
  refine ⟨fun x hx => a.1 x ((cut x).mp hx).1,?_⟩
  intro I sig
  refine sig.2.1 U (sig.2.2 F ?_ cnt U u) X ?_
  · intro V hv
    rcases (p V).mp hv with rfl | rfl
    · exact sig.2.1 A (a.2 I sig) _ c
    · exact sig.2.1 B (b.2 I sig) _ d
  intro x
  rw [cut x]
  constructor
  · rintro ⟨xa,xb⟩
    refine ⟨a.1 x xa,?_⟩
    intro xu
    obtain_dep ⟨V,hv,xv⟩ := (u x).mp xu
    rcases (p V).mp hv with rfl | rfl
    · exact ((c x).mp xv).2 xa
    · exact ((d x).mp xv).2 xb
  rintro ⟨xp,no⟩
  exact ⟨Classical.byContradiction fun h => no ((u x).mpr
      ⟨C,(p C).mpr (.inl rfl),(c x).mpr ⟨xp,h⟩⟩),
    Classical.byContradiction fun h => no ((u x).mpr
      ⟨D,(p D).mpr (.inr rfl),(d x).mpr ⟨xp,h⟩⟩)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
