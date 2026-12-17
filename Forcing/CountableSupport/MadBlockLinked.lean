import MadBlockCone

/-! A countable cover of the positive decisions below the chosen condition. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Mad.Blocks
variable {w κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

section
variable (M : Structure.{u})

set_predicate Reports_d / reports_m (D V H u B a) in M :=
  ⟪∃ p ∈ B, entry_sat_l(p,u,V) ∧ shows_sat_l(D,V,H,p,a)⟫

private set_predicate Late_d / late_m (D V H A u L i n p) in M :=
  ⟪entry_sat_l(p,u,V) ∧ ∃ a ∈ A, shows_sat_l(D,V,H,p,a) ∧ ¬ gap_sat_l(L,i,n,a)⟫

end

/-- All possible positive decisions from a linked piece in the cone
have common gap bounds. If no common n exists, choose the contrary
conditions as one internal sequence. A linkedness witness first enters
the cone, then contradicts a decision of an endpoint there. -/
theoremₛ piece (hw : M.IsOmega w) (O : Cond_order_d M D V D)
    (linked : Frechet.Linked_d pairs w D V B) (hu : M.mem u D)
    (ready : ∀ p, M.mem p D → Entry_d M p u V → Ready_d pairs w A D V H p)
    (sub : M.MemberSubset Y A) (reports : ∀ a, M.mem a Y → Reports_d M D V H u B a) :
    Gaps_d pairs w A Y := by
  intro L la fin i hi
  apply Classical.byContradiction
  intro no
  let ρ := (((((((Definable.nilEnv w).push D).push V).push H).push A).push u).push L).push i
  let φ : BinarySchema 7 := {
    code := closedₛ late_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel n p : φ.denote ρ n p ↔ Late_d M D V H A u L i n p :=
    readₛ late_sat_l M Z.1 ((ρ.push n).push p)
      (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨J,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := B) (by
    intro n hn
    apply Classical.byContradiction
    intro none
    apply no
    refine ⟨n,hn,fun a ha => ?_⟩
    obtain_dep ⟨p,hp,pu,hit⟩ := reports a ha
    exact Classical.byContradiction fun bad =>
      none ⟨p,hp,(rel n p).mpr ⟨pu,a,sub a ha,hit,bad⟩⟩)
  obtain_dep ⟨q,hq,hit⟩ := linked.2 J fn
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨k,_,_,p,jp,r,hr,rp⟩ := hit q hq (O.refl q hq) o ho
  have pu := ((rel k p).mp (law k p jp)).1
  have ru := O.trans r p u hr.1 (linked.1 p (fn.output_mem_of_pairMember jp)) hu rp pu
  obtain_dep ⟨s,hs,sr,n,hn,ok⟩ := ready r hr.1 ru L la fin i hi
  have sq := O.trans s r q hs hr.1 hq sr hr.2.2
  obtain_dep ⟨l,hl,nl,v,jv,t,ht,tv⟩ := hit s hs sq n hn
  obtain_dep ⟨_,a,ha,⟨b,hb,vb,ab⟩,bad⟩ := (rel l v).mp (law l v jv)
  have tb := O.trans t v b ht.1 (linked.1 v (fn.output_mem_of_pairMember jv)) hb tv vb
  obtain_dep ⟨m,mn,im,ma,out⟩ := ok t ht.1 ht.2.2 a ha ⟨b,hb,tb,ab⟩
  exact bad ⟨m,((hw.isOrdinal kp).mem hl).transitive n nl m mn,im,ma,out⟩

variable (M : Structure.{u}) in
private set_predicate ReportSet_d / reportSet_m (D V H A u B Y) in M :=
  ⟪∀ a, a ∈ Y ↔ a ∈ A ∧ reports_sat_l(D,V,H,u,B,a)⟫

/-- There is a countable ground set covering every positive decision
in the cone. No external enumeration of the conditions occurs here. -/
theoremₛ reports_small (hw : M.IsOmega w) (O : Cond_order_d M D V D)
    (sigma : Frechet.Sigma_d pairs w D V) (hu : M.mem u D)
    (ready : ∀ p, M.mem p D → Entry_d M p u V → Ready_d pairs w A D V H p)
    (keep : Protected_d pairs w A) :
    ∃ S, M.CardinalLessOrEqual pairs S w ∧ ∀ a, M.mem a A → Reports_d M D V H u D a → M.mem a S := by
  obtain_dep ⟨C,count,cover,linked⟩ := sigma
  obtainₛ S,mem := ⟪a ∈ A | reports_sat_l(D,V,H,u,D,a)⟫
  refine ⟨S,?_,fun a ha hit => (mem a).mpr ⟨ha,hit⟩⟩
  obtainₛ P,py := ⟪𝒫(A)⟫
  obtainₛ F,fn,law := ⟪B ∈ C ↦ Y ∈ P | reportSet_sat_l(D,V,H,A,u,B,Y)⟫ using pairs
  case total =>
    intro B _
    obtainₛ Y,test := ⟪a ∈ A | reports_sat_l(D,V,H,u,B,a)⟫
    exact ⟨Y,test⟩
  case unique =>
    intro B _ X Y h g
    exact Z.1.eq_of_same_members X Y (fun a => (h a).trans (g a).symm)
  case bound =>
    intro B Y _ test
    exact (py Y).mpr (fun a ha => ((test a).mp ha).1)
  apply BlockSplitting.countable_cover Z hw count fn
  · intro B Y by'
    obtain ⟨hb,test⟩ := (law B Y).mp by'
    have sub : M.MemberSubset Y A := fun a ha => ((test a).mp ha).1
    exact keep Y sub (piece Z hw O (linked B hb) hu ready sub (fun a ha => ((test a).mp ha).2))
  intro a ha
  obtain_dep ⟨haA,p,hp,pu,hit⟩ := (mem a).mp ha
  obtain_dep ⟨B,hb,pb⟩ := cover p hp
  obtain_dep ⟨Y,_,by'⟩ := fn.2.2 B hb
  exact ⟨B,Y,by',(((law B Y).mp by').2 a).mpr ⟨haA,p,pb,pu,hit⟩⟩

end Mad.Blocks

end InfinitaryCombinatorics.CountableSupport
