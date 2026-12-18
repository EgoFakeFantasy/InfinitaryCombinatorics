import CategoryWords

/-! An explicit Cohen projection for the two high-tail forcings. -/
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

open Stem Localization
variable {C₁ R₁ : BinarySchema 1}

variable (M : Structure.{u}) (R₁ : BinarySchema 1) in
set_predicate Paint_d / paint_m (w F h t i a) in M using R₁ :=
  ⟪(∃ x, entry_sat_l(i,x,t) ∧ entry_sat_l(a,x,h)) ∧
    ∀ v, kpair_sat_l(v,i,a) → ∀ f ∈ F, binary_pred_anchor_l(rowₛ[w],v,f,w)⟫

variable (M : Structure.{u}) (R₁ : BinarySchema 1) in
set_predicate Fill_d / fill_m (w F h t s n i a) in M using R₁ :=
  ⟪entry_sat_l(i,a,s) ∨ (¬ i ∈ n ∧ paint_sat_l(w,F,h,t,i,a))⟫

variable (M : Structure.{u}) in
set_predicate Projects_d / projects_m (S D h k q) in M :=
  ⟪∃ r F, kpair_sat_l(q,r,F) ∧ ∃ t ∈ S, entry_sat_l(k,t,D) ∧
      ∀ i x, entry_sat_l(i,x,t) → ∃ a, entry_sat_l(i,a,r) ∧ entry_sat_l(a,x,h)⟫

/-- A prescribed extension of the coloured stem can be lifted without
changing the promises. The choice of digits takes place internally. -/
theoremₛ lift_row (hw : M.IsOmega w) (space : Fseq_space_d pairs w w S)
    (pos : Order_d C₁ R₁ pairs w A T b) (side : HighSide pairs C₁ R₁ w)
    (col : Colors pairs w h) (dense : DenseRows_d M w S D)
    (hk : M.mem k w) (hp : M.mem p A) :
    ∃ q, M.mem q A ∧ Entry_d M q p T ∧ Projects_d M S D h k q := by
  have order := pos
  obtain_dep ⟨_,_,mem,_,edge,_⟩ := order
  obtain_dep ⟨_,s,F,ps,ok⟩ := (mem p).mp hp
  obtain_dep ⟨⟨n,hn,fs⟩,tail,_⟩ := side s F ok
  obtain_dep ⟨u,fu,comp⟩ := ZF.exists_compositionFunction zf pairs fs col.1
  obtain_dep ⟨t,ht,ut,kt⟩ := dense k hk u ((space u).mpr ⟨n,hn,fu⟩)
  obtain_dep ⟨m,hm,ft⟩ := (space t).mp ht
  have nm := longer Z fu ft ut
  let ρ := ((((((Definable.nilEnv w).push w).push F).push h).push t).push s).push n
  let φ : BinarySchema 6 := {
    code := closedₛ fill_m R₁ (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i a : φ.denote ρ i a ↔ Fill_d M R₁ w F h t s n i a :=
    readₛ fill_sat_l M R₁ Z.1 ((ρ.push i).push a)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨r,fr,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := m) (Y := w) (by
    intro i hi
    by_cases old : M.mem i n
    · obtain_dep ⟨a,ha,ia⟩ := fs.2.2 i old
      exact ⟨a,ha,(rel i a).mpr (.inl ia)⟩
    obtain_dep ⟨x,hx,ix⟩ := ft.2.2 i hi
    obtain_dep ⟨Y,inf,row⟩ := col.2 x hx
    obtain_dep ⟨l,hl,allow⟩ := tail i ((hw.isOrdinal kp).transitive m hm i hi)
    obtain_dep ⟨a,ay,la⟩ := inf.2 l hl
    have ha := inf.1 a ay
    exact ⟨a,ha,(rel i a).mpr (.inr ⟨old,⟨x,ix,row a ay⟩,allow a ha la⟩)⟩)
  obtain_dep ⟨q,qr⟩ := (pairs).total r F
  have hq := replace_stem Z hw pos side hp ps ⟨m,hm,fr⟩ qr
  refine ⟨q,hq,(edge q p).mpr ⟨hq,hp,r,F,s,F,qr,ps,?_,fun _ h => h,?_⟩,
    r,F,qr,t,ht,kt,?_⟩
  · apply graph_le Z fs
    intro i x ix
    have hi := fs.input_mem_of_pairMember ix
    obtain_dep ⟨a,ia⟩ := (fr.2.1 i).mp (nm i hi)
    exact fs.1.2 i a x (((rel i a).mp (law i a ia)).resolve_right fun h => h.1 hi) ix ▸ ia
  · intro v hv
    obtain_dep ⟨i,a,va⟩ := fr.1.1 v hv
    rcases (rel i a).mp (law i a ⟨v,va,hv⟩) with ⟨z,za,zs⟩ | ⟨_,_,legal⟩
    · exact .inl (kpair_unique_l M Z.1 za va ▸ zs)
    exact .inr (legal v va)
  intro i x ix
  obtain_dep ⟨a,ia⟩ := (fr.2.1 i).mp (ft.input_mem_of_pairMember ix)
  refine ⟨a,ia,?_⟩
  rcases (rel i a).mp (law i a ia) with old | ⟨_,⟨y,iy,ay⟩,_⟩
  · obtain_dep ⟨y,_,ay⟩ := col.1.2.2 a (fs.output_mem_of_pairMember old)
    have iy := (comp i y).mpr ⟨fs.input_mem_of_pairMember old,a,old,ay⟩
    exact ft.1.2 i y x (entry_le ut iy) ix ▸ ay
  exact ft.1.2 i y x iy ix ▸ ay

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
