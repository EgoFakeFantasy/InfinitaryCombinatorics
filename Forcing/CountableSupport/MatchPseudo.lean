import MatchTails
import CategoryMatching

/-! Every family smaller than the pseudointersection number has a common cofinal match. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory.Pseudo
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.FilterZF
variable {o : M.Domain}

variable (M : Structure.{u}) in
private set_predicate Row_d / row_m (w o J F X i r) in M :=
  ⟪∀ f ∈ F, (∀ j ∈ X, i ∈ j → Trial_d(w,o,J,f,o,j)) → Agrees_d(w,f,i,r)⟫

/-- At level i a single late trial works for all functions whose
finite errors are already past. Raise its cutoff beyond the length
of the previous word so splicing cannot erase any promised match. -/
private theoremₛ dense_row (hw : M.IsOmega w) (space : Fseq_space_d pairs w w S)
    (plan : Schedule pairs w S J) (big : Sp_inf_d pairs w X)
    (tail : Tail M w o J F X) (hf : M.mem f F) (hi : M.mem i w) (hs : M.mem s S) :
    ∃ r, M.mem r S ∧ M.MemberSubset s r ∧ Row_d M w o J F X i r := by
  obtain_dep ⟨n,hn,fs⟩ := (space s).mp hs
  obtain_dep ⟨k,hk,ik,nk⟩ := above_two Z hw hi hn
  obtain_dep ⟨b,hb,ok⟩ := tail f hf k hk
  obtain_dep ⟨d,hd,id',bd⟩ := above_two Z hw hi hb
  obtain_dep ⟨j,hj,dj⟩ := (Characteristics.infinite_iff Z hw big.1).mp big.2 d hd
  have ord := hw.isOrdinal kp
  have jt := (ord.mem (big.1 j hj)).transitive
  obtain_dep ⟨t,et,m,hm,om,km,_⟩ := ok j hj (jt d dj b bd)
  have ht := plan.1.output_mem_of_pairMember et
  obtain_dep ⟨r,hr,sp⟩ := splice Z hw space hs ht
  refine ⟨r,hr,sp.1,?_⟩
  intro g _ ready
  obtain_dep ⟨u,eu,a,_,oa,_,l,hl,al,x,hx,lx,gx⟩ := ready j hj (jt d dj i id')
  have eq := plan.1.1.2 j t u et eu
  subst u
  obtain_dep ⟨_,_,ft⟩ := (space t).mp ht
  have eq := ft.1.2 o a m oa om
  subst a
  have tr := (ord.mem hl).transitive
  have kl := tr m al k km
  refine ⟨l,hl,tr k kl i ik,x,hx,?_,gx⟩
  apply (sp.2.2 l x lx).resolve_right
  rintro ⟨y,ly⟩
  exact KP.mem_irrefl_d kp l (tr n (tr k kl n nk) l (fs.input_mem_of_pairMember ly))

/-- Realize the sequence of dense rows by the internal Baire
theorem. This is an actual matching real for the whole family. -/
theoremₛ common_match (hw : M.IsOmega w) (space : Fseq_space_d pairs w w S)
    (ho : M.mem o w) (plan : Schedule pairs w S J) (big : Sp_inf_d pairs w X)
    (tail : Tail M w o J F X) :
    ∃ g, M.IsSetFunctionFromTo pairs g w w ∧ ∀ f, M.mem f F → Stem.Matches_d M w g f := by
  by_cases some : ∃ f, M.mem f F
  · obtain_dep ⟨f,hf⟩ := some
    let ρ := (((((Definable.nilEnv w).push w).push o).push J).push F).push X
    let φ : BinarySchema 5 := {
      code := closedₛ row_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    have rel i r : φ.denote ρ i r ↔ Row_d M w o J F X i r :=
      readₛ row_sat_l M Z.1 ((ρ.push i).push r)
        (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
    obtain_dep ⟨R,_,rows⟩ := name_rows_l M kp (ZF.separates_l zf) φ ρ S w
    obtain_dep ⟨g,fg,meets⟩ := comeager Z hw space (R := R) (by
      intro i hi s hs
      obtain_dep ⟨r,hr,sr,ok⟩ := dense_row Z hw space plan big tail hf hi hs
      exact ⟨r,hr,sr,(rows i r).mpr ⟨hi,hr,(rel i r).mpr ok⟩⟩)
    refine ⟨g,fg,?_⟩
    intro y hy k hk
    obtain_dep ⟨b,hb,ready⟩ := tail y hy o ho
    obtain_dep ⟨i,hi,bi,ki⟩ := above_two Z hw hb hk
    obtain_dep ⟨r,_,ir,rg⟩ := meets i hi
    have ok := (rel i r).mp ((rows i r).mp ir).2.2
    have ord := hw.isOrdinal kp
    obtain_dep ⟨l,hl,il,x,hx,lx,yx⟩ := ok y hy (fun j hj ij =>
      ready j hj ((ord.mem (big.1 j hj)).transitive i ij b bi))
    exact ⟨l,hl,(ord.mem hl).transitive i il k ki,x,hx,entry_le rg lx,yx⟩
  obtainₛ g,id := ⟪w ↪ w⟫ using pairs via (fun _ h => h)
  exact ⟨g,id.1,fun f hf => (some ⟨f,hf⟩).elim⟩

theoremₛ below_p (hw : M.IsOmega w) (space : Fseq_space_d pairs w w S)
    (pn : Characteristics.PAt_d pairs w p) (inf : M.IsInfiniteCardinal pairs w κ)
    (lt : M.mem κ p) : MatchesAt_d pairs w κ := by
  intro F cap family
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨J,plan⟩ := schedule Z hw space
  obtain_dep ⟨X,big,tail⟩ := tails Z hw space empty ho plan pn inf lt cap family
  exact common_match Z hw space ho plan big tail

end BaireCategory.Pseudo

end InfinitaryCombinatorics.CountableSupport
