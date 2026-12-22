import Formalizations.UniversalNull.ForestRowTrials

/-! Internal finite induction on the set of slots. The witnesses of
frequency are multiplied using a single product trial filter. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {I U J F G H K A S z B E Y W L Q : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
variable {N O C Z' E' J' I' L' Q' Y' v u : M.Domain}

variable (M : Structure.{u}) in
set_predicate PairHit_d / pairHit_m (F G i c f) in M :=
  ⟪∃ j k, kpair_sat_l(c,j,k) ∧ vote_sat_l(F,f,j) ∧
    ∃ a, entry_sat_l(i,a,f) ∧ vote_sat_l(G,a,k)⟫

theoremₛ add_slot (hw : M.IsOmega w) (space : M.IsFunctionSpace pairs X I T)
    (lab : LabelTrials_d pairs w T R J H L G) (old : RowTrials_d pairs w T R X K)
    (hi : M.mem i I) (fresh : ¬ M.mem i K)
    (ins : ∀ j, M.mem j E ↔ M.mem j K ∨ j = i) : RowTrials_d pairs w T R X E := by
  obtain_dep ⟨N,Q,O,F,trials,votes,freq⟩ := old
  obtainₛ C,prod := ⟪N × J⟫ using pairs
  obtain_dep ⟨D,W,tp,blocks,wide⟩ := product_trials Z hw trials lab.1 prod
  obtainₛ B,pow := ⟪𝒫(X)⟫
  obtainₛ A,fn,graph := ⟪c ∈ C ↦ Y ∈ B | ∀ f, f ∈ Y ↔ f ∈ X ∧ pairHit_sat_l(F,G,i,c,f)⟫ using pairs
  case total =>
    intro c _
    obtainₛ Y,cut := ⟪f ∈ X | pairHit_sat_l(F,G,i,c,f)⟫
    exact ⟨Y,cut⟩
  case unique => exact fun _ _ U V a b => Z.1.eq_of_same_members U V fun f => (a f).trans (b f).symm
  case bound => exact fun _ Y _ h => (pow Y).mpr (fun f hf => ((h f).mp hf).1)
  have read c (hc : M.mem c C) f (hf : M.mem f X) : Vote_d M A f c ↔ PairHit_d M F G i c f := by
    constructor
    · rintro ⟨Y,cy,fy⟩
      exact ((((graph c Y).mp cy).2 f).mp fy).2
    intro hit
    obtain_dep ⟨Y,_,cy⟩ := fn.2.2 c hc
    exact ⟨Y,cy,(((graph c Y).mp cy).2 f).mpr ⟨hf,hit⟩⟩
  refine ⟨C,D,W,A,tp,?_,?_⟩
  · intro c hc
    obtain_dep ⟨j,hj,k,hk,key⟩ := (prod c).mp hc
    obtain_dep ⟨U,choices,rule⟩ := votes j hj
    obtain_dep ⟨Y,base,test⟩ := lab.2.1 k hk
    obtain_dep ⟨V,choices',split⟩ := insert_choice Z choices base fresh ins
    refine ⟨V,choices',?_⟩
    intro f hf
    have ff := (space f).mp hf
    refine (read c hc f hf).trans (Iff.trans ?_ (split f).symm)
    constructor
    · rintro ⟨j',k',pair,hit,a,ia,ak⟩
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair key
      exact ⟨(rule f hf).mp hit,fun b ib =>
        (ff.1.2 i a b ia ib) ▸ (test a (ff.output_mem_of_pairMember ia)).mp ak⟩
    rintro ⟨good,ok⟩
    obtain_dep ⟨a,ha,ia⟩ := ff.2.2 i hi
    exact ⟨_,_,key,(rule f hf).mpr good,a,ia,(test a ha).mpr (ok a ia)⟩
  intro f hf
  obtain_dep ⟨a,ha,ia⟩ := ((space f).mp hf).2.2 i hi
  obtain_dep ⟨n,hn,first⟩ := freq f hf
  obtain_dep ⟨m,hm,second⟩ := lab.2.2 a ha
  apply positive_rectangle Z hw first second hn hm trials lab.1 blocks wide
  exact fun j hj hit k hk ak c key => (read c ((prod c).mpr ⟨j,hj,k,hk,key⟩) f hf).mpr
    ⟨j,k,key,hit,a,ia,ak⟩

theoremₛ row_trials (hw : M.IsOmega w) (hb : M.mem b T)
    (space : M.IsFunctionSpace pairs X I T) (fin : Finite_d pairs w I)
    (lab : LabelTrials_d pairs w T R J H L G) : RowTrials_d pairs w T R X I := by
  let ρ := (((((Definable.nilEnv w).push w).push T).push R).push X).push I
  let φ : UnarySchema 5 := {
    code := closedₛ partialTrials_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read K : φ.denote ρ K ↔ PartialTrials_d pairs w T R X I K :=
    readₛ partialTrials_sat_l pairs Z.1 (ρ.push K) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  suffices h : φ.denote ρ I from (read I).mp h (fun _ a => a)
  refine ZF.finite_ind_l pairs zf hw φ ρ ?_ ?_ I fin
  · exact fun K empty => (read K).mpr (fun _ => empty_trials Z X hb lab empty)
  intro K i E _ ih ins
  apply (read E).mpr
  intro sub
  have old := (read K).mp ih (fun j h => sub j ((ins j).mpr (.inl h)))
  by_cases hi : M.mem i K
  · have eq := Z.1.eq_of_same_members E K (fun j => (ins j).trans
      ⟨fun h => h.elim id (fun e => e.symm ▸ hi),Or.inl⟩)
    exact eq.symm ▸ old
  exact add_slot Z hw space lab old (sub i ((ins i).mpr (.inr rfl))) hi ins


end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
