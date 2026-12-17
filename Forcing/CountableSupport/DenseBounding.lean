import SparseRefinement

/-! An internal proof of 𝔥 ≤ 𝔟 using dense open sets of almost sparse reals. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics
open YesMetaZFC.SetTheory.Combinatorics
variable {w X Y P N F p h s k b d α γ : M.Domain}


section
variable (I : kpair_convention_l.Interpretation M)
set_predicate AlmostSparse_d / almostSparse_m (w f X) in M using I :=
  ⟪sp_inf_sat_l(w,X) ∧ ∃ A, A ⊆ w ∧ sparse_sat_l(f,A) ∧ fe_subset_sat_l(w,X,A)⟫

private set_predicate SparseOpen_d / sparseOpen_m (w f D) in M using I :=
  ⟪∀ X, X ∈ D ↔ AlmostSparse_d(w,f,X)⟫
end

private theoremₛ almost_of_subset (hw : M.IsOmega w)
    (sub : M.MemberSubset X Y) : Fe_subset_d pairs w X Y := by
  obtain_dep ⟨o,empty,_⟩ := hw.1.1
  exact ⟨o,ZF.finite_empty_l pairs zf hw empty,fun x hx => .inl (sub x hx)⟩

theoremₛ sparse_open (hw : M.IsOmega w) {f D} (ff : M.IsSetFunctionFromTo pairs f w w)
    (read : ∀ X, M.mem X D ↔ AlmostSparse_d pairs w f X) : Sp_dense_d pairs w D := by
  refine ⟨fun X hx => ((read X).mp hx).1,?_,?_⟩
  · intro X big
    obtain_dep ⟨A,sub,inf,gap⟩ := sparse_refinement Z hw ff big
    exact ⟨A,(read A).mpr ⟨inf,A,inf.1,gap,almost_of_subset Z hw (fun _ h => h)⟩,
      almost_of_subset Z hw sub⟩
  intro X hx Y inf below
  obtain_dep ⟨_,A,sub,gap,le⟩ := (read X).mp hx
  exact (read Y).mpr ⟨inf,A,sub,gap,fe_subset_trans_l pairs zf hw below le⟩

/-- The second application of a later-point selector on X dominates
every increasing function for which X is almost sparse. -/
theoremₛ sparse_bound (hw : M.IsOmega w) (inf : Sp_inf_d pairs w X) :
    ∃ g, M.IsSetFunctionFromTo pairs g w w ∧ ∀ f, M.IsSetFunctionFromTo pairs f w w →
      Ev_incr_d pairs f → AlmostSparse_d pairs w f X → LeStar M w f g := by
  have ord := hw.isOrdinal kp
  obtain_dep ⟨q,fq,hit⟩ := later_point Z (Y := X) (w := w)
    ⟨inf.1,(infinite_iff Z hw inf.1).mp inf.2⟩
  obtain_dep ⟨g,fg,comp⟩ := ZF.exists_compositionFunction zf pairs fq fq
  refine ⟨g,fg,?_⟩
  rintro f ff inc ⟨_,A,_,gap,sub⟩
  obtain_dep ⟨n,hn,tail⟩ := (fe_subset_tail_l pairs zf hw inf.1).mp sub
  have inside x (hx : M.mem x X) (nx : M.mem n x) :=
    tail x hx (fun xn => KP.mem_irrefl_d kp x ((ord.mem (inf.1 x hx)).transitive n nx x xn))
  refine ⟨n,hn,?_⟩
  intro i hi ni a y ia iy
  obtain_dep ⟨_,x,ix,xy⟩ := (comp i y).mp iy
  obtain ⟨lt,hx⟩ := hit i x ix
  obtain ⟨more,hy⟩ := hit x y xy
  have nx := (ord.mem (inf.1 x hx)).transitive i lt n ni
  have ny := (ord.mem (inf.1 y hy)).transitive x more n nx
  obtain_dep ⟨b,_,xb⟩ := ff.2.2 x (inf.1 x hx)
  exact .inr ((ord.mem (inf.1 y hy)).transitive b
    ((gap x (inside x hx nx) y (inside y hy ny) more).2 b xb) a (inc i x a b lt ia xb))

/-- Produce a family with empty intersection of size at most 𝔟. -/
theoremₛ dense_from_unbounded (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (space : M.IsFunctionSpace pairs N w w) (bn : Values.UnbLeast_d pairs w b) :
    ∃ G, M.CardinalLessOrEqual pairs G b ∧ Sp_h_witness_d pairs w G := by
  obtain ⟨bc,hb⟩ := (b_number Z hw space b).mp bn
  obtain_dep ⟨F,sub,no,cap,inc⟩ := ev_incr_unbounded_l pairs Z hw space bc.1 hb
  let ρ := (Definable.nilEnv w).push w
  let φ : BinarySchema 1 := {
    code := closedₛ sparseOpen_m (.bound 2) (.bound 1) .newest }
  have rel f D : φ.denote ρ f D ↔ SparseOpen_d pairs w f D :=
    readₛ sparseOpen_sat_l pairs Z.1 ((ρ.push f).push D)
      (.bound 2) (.bound 1) .newest
  obtain_dep ⟨_,A,af,law⟩ := ZFC.collect_choice_l pairs Z φ ρ F (by
    intro f hf
    obtainₛ D, test := ⟪X ∈ P | AlmostSparse_d(w,f,X)⟫ using pairs
    exact ⟨D,(rel f D).mpr (fun X => (test X).trans
      ⟨fun hx => hx.2,fun hx => ⟨(power X).mpr hx.1.1,hx⟩⟩)⟩)
  obtainₛ G, ran := ⟪ranₛ(A)⟫
  have read f D (fd : M.PairMember pairs f D A) := (rel f D).mp (law f D fd)
  refine ⟨G,small_range Z bc.1 cap af.1 af.2.1 ran,?_,?_⟩
  · intro D hd
    obtain_dep ⟨f,fd⟩ := (ran D).mp hd
    exact sparse_open Z hw ((space f).mp (sub f (af.input_mem_of_pairMember fd))) (read f D fd)
  rintro ⟨X,inf,all⟩
  obtain_dep ⟨g,fg,bound⟩ := sparse_bound Z hw inf
  refine no ⟨g,(space g).mpr fg,?_⟩
  intro f hf
  obtain_dep ⟨D,_,fd⟩ := af.2.2 f hf
  exact (eventual Z hw f g).mp (bound f ((space f).mp (sub f hf)) (inc f hf)
    ((read f D fd X).mp (all D ((ran D).mpr ⟨f,fd⟩))))

theoremₛ h_le_b (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (space : M.IsFunctionSpace pairs N w w) (hn : HAt_d pairs w h)
    (bn : Values.UnbLeast_d pairs w b) : h = b ∨ M.mem h b := by
  rcases KP.ordinal_trichotomy_l kp hn.1.1 bn.1.1 with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  obtain_dep ⟨G,size,empty⟩ := dense_from_unbounded Z hw power space bn
  exact (hn.2.2 b gt G size (missed Z hw empty)).elim

end Characteristics

end InfinitaryCombinatorics.CountableSupport
