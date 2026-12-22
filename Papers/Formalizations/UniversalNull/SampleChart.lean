import Formalizations.UniversalNull.ChartBorel

/-! A topological embedding read by a separating forest is already a
chart with domain the whole Cantor space. This argument uses no assumption
that the range has positive Haar measure. -/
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

variable {R : M.Domain}

/-- The complement of the range is open. At a point outside it, the
point and its decode-encode image disagree at a finite level. -/
theoremₛ range_borel (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (fn : M.IsSetFunctionFromTo pairs f P P) (uf : Uniform_d M w f)
    (gn : M.IsSetFunctionFromTo pairs g P P) (ug : Uniform_d M w g)
    (inv : ∀ x y, ent x y f → ent y x g)
    (ran : ∀ y, M.mem y R ↔ ∃ x, ent x y f) : Borel_d pairs w P R := by
  have sub : M.MemberSubset R P := by
    intro y hy
    obtain_dep ⟨x,xy⟩ := (ran y).mp hy
    exact fn.output_mem_of_pairMember xy
  obtainₛ U,cut := ⟪y ∈ P | y ∉ R⟫
  suffices op : CantorMass.Open_d M w P U by
    refine ⟨sub,fun I s => s.2.1 U (s.1 U op) R ?_⟩
    intro y
    exact ⟨fun h => ⟨sub y h,fun e => ((cut y).mp e).2 h⟩,
      fun h => Classical.byContradiction fun out => h.2 ((cut y).mpr ⟨h.1,out⟩)⟩
  refine ⟨fun y hy => ((cut y).mp hy).1,?_⟩
  intro y hy
  obtain ⟨yp,out⟩ := (cut y).mp hy
  obtain_dep ⟨x,hx,yx⟩ := gn.2.2 y yp
  obtain_dep ⟨v,hv,xv⟩ := fn.2.2 x hx
  apply Classical.byContradiction
  intro none
  refine out ((ran y).mpr ⟨x,?_⟩)
  suffices e : v = y from e ▸ xv
  apply all_bits Z hw py hv yp
  intro n hn
  obtain_dep ⟨m,hm,mod⟩ := uf n hn
  obtain_dep ⟨i,hi,dec⟩ := ug m hm
  obtain_dep ⟨l,hl,il,nl⟩ := join_nat Z hw hi hn
  apply Classical.byContradiction
  intro ne
  refine none ⟨l,hl,?_⟩
  intro z hz yz
  refine (cut z).mpr ⟨hz,?_⟩
  intro hit
  obtain_dep ⟨u,uz⟩ := (ran z).mp hit
  exact ne (link (mod x v u z xv uz (dec y x z u yx (inv u z uz) (trim il yz))) (flip (trim nl yz)))

theoremₛ separating_chart (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (fn : M.IsSetFunctionFromTo pairs f P P) (uf : Uniform_d M w f)
    (sep : Separates_d M w f) : Chart_d pairs w P P f := by
  obtain_dep ⟨g,gn,ug,inv⟩ := decoder Z hw py fn sep
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  have top : CantorMass.Open_d M w P P := ⟨fun _ h => h,fun _ _ => ⟨o,ho,fun _ h _ => h⟩⟩
  have po := (py o).mpr (fun i hi => (empty i hi).elim)
  refine ⟨⟨top.1,fun I s => s.1 P top⟩,
    ⟨o,CantorMass.singleton Z hw py po (fun x hx => (empty x hx).elim),
      fun _ h no => (no h).elim⟩,⟨fn,?_⟩,
    fun _ _ bor pre => pre_borel Z fn uf bor pre,?_⟩
  · exact fun x u y xy uy => gn.1.2 y x u (inv x y xy) (inv u y uy)
  intro Y bor X im
  obtainₛ R,ran := ⟪ranₛ(f)⟫
  obtain_dep ⟨T,pre⟩ := pre_exists Z P g Y
  refine borel_inter Z hw (range_borel Z hw py fn uf gn ug inv ran) (pre_borel Z gn ug bor pre) ?_
  intro y
  rw [im y]
  constructor
  · rintro ⟨x,hx,xy⟩
    exact ⟨(ran y).mpr ⟨x,xy⟩,(read_pre Z gn pre (inv x y xy)).mpr hx⟩
  rintro ⟨yr,yt⟩
  obtain_dep ⟨x,xy⟩ := (ran y).mp yr
  exact ⟨x,(read_pre Z gn pre (inv x y xy)).mp yt,xy⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate SampleChart_d / sampleChart_m () bound in M using I :=
  ⟪∀ w P f, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    Formula.satisfies_isFunctionFromTo_iff(f,P,P) → uniform_sat_l(w,f) → separates_sat_l(w,f) →
    chart_sat_l(w,P,P,f)⟫

def sampleChart : Sentence := ⟨sampleChart_m,sampleChart_m_freeClosed⟩

theoremₛ derives_sampleChart : Derives ZFC sampleChart := by
  apply Values.derive_on_countable_grounds
  intro N z _ _ η
  let I := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  apply (sampleChart_sat_l I z.1 η).mpr
  exact fun _ _ _ hw py fn uf sep => separating_chart z hw py fn uf sep

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
