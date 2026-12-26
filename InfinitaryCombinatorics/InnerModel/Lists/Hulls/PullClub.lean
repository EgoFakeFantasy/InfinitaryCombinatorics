import InfinitaryCombinatorics.InnerModel.Lists.Hulls.PullTable
import YesMetaZFC.SetTheory.Ord.SubsetRankImage

/-! # Normal reindexing preserves the short clubs and the exact cuts

Rank comparison, rather than cardinality alone, bounds the order type.
用秩比较控制原像的序型，并且逐积点核对截面。
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {P L g n o m : M.Domain}
variable {G' H' F' R' X' N' U' T' L' c' f h u v : M.Domain}

variable {S O Z' Q R₀ i' J : M.Domain}

variable {ν : M.Domain}

variable {Γ γ : M.Domain}

theoremₛ ShortClub.preimage (seq : M.IsCofinalOrdinalSequence I f μ μ)
    (norm : M.IsContinuousOrdinalSequence I f μ)
    (hw : M.IsOmega w) (wn : M.mem w ν) (cf : M.IsCofinality I ν γ)
    (gb : M.PairMember I γ β f) (club : ShortClub I χ β D)
    (pre : Ev_preimage_d I f D A) : ShortClub I χ γ A := by
  have og := seq.isLimitOrdinal.1.mem (seq.isSetFunctionFromTo.input_mem_of_pairMember gb)
  have ca := seq.preimage_club_l I Z norm hw wn cf gb club.1 pre
  haveₛ⟨τ,r,rank,le⟩ := club.2
  haveₛ⟨σ,s,small⟩ := or_subset_rank_l I Z og ca.1.1
  have sub := small.image_l I Z rank (f := f) (fun x h => (pre x).mp h)
    (fun _ _ _ _ a b => (seq.strict_l I Z a b).mp)
  exact ⟨ca,σ,s,small,fun i h => le i (sub i h)⟩

theoremₛ ShortClub.cut (club : ShortClub I χ γ A)
    (og : M.IsOrdinal γ) (xg : M.mem ξ γ) (acc : Oc_acc_d A ξ) :
    ∃ B, ShortClub I χ ξ B ∧ ∀ x, M.mem x B ↔ M.mem x A ∧ M.mem x ξ := by
  obtainₛ B,cut := ⟪x ∈ A | x ∈ ξ⟫
  have ox := og.mem xg
  refine ⟨B,club.trace C ox ?_ cut,cut⟩
  refine ⟨⟨fun x h => ((cut x).mp h).2,?_⟩,?_⟩
  · intro x xx ac
    refine (cut x).mpr ⟨club.1.1.2 x (og.transitive ξ xg x xx) ?_,xx⟩
    haveₛ⟨i,ix,ib⟩ := ac.1
    refine ⟨⟨i,ix,((cut i).mp ib).1⟩,?_⟩
    intro j jx
    haveₛ⟨a,ax,ja,ab⟩ := ac.2 j jx
    exact ⟨a,ax,ja,((cut a).mp ab).1⟩
  intro x xx
  haveₛ⟨y,yx,xy,ya⟩ := acc.2 x xx
  exact ⟨y,(cut y).mpr ⟨ya,yx⟩,xy⟩

/-- Choose the table once, before specifying the cofinality. -/
theoremₛ ExactOn.uniform (board : ExactOn I w χ μ Γ Q) (hw : M.IsOmega w)
    (oc : M.IsOrdinal χ) (reg : M.IsRegularCardinal I μ) :
    ∃ F, (∀ ξ, M.mem ξ μ → ∃ R, M.PairMember I ξ R F ∧ ListRow I χ ξ R) ∧
      ∀ γ, M.mem γ μ → ∀ ν, M.IsCofinality I ν γ → M.mem w ν →
        ∃ U, ShortClub I χ γ U ∧ ListTraces I F γ U := by
  haveₛ⟨f,seq,norm,sel⟩ := ZF.cf_normal_cofinal_l I Z reg board.1.1.1 board.1.2
  have fn := seq.isSetFunctionFromTo
  obtainₛ A,ran := ⟪ranₛ(f)⟫ via fn
  have sub := oc_normal_range_subset_l I Z seq norm ran board.1.1 sel
  haveₛ⟨_,qf⟩ := board.2.1
  haveₛ⟨_,F,ff,read⟩ := pull_table C χ μ f Q
  refine ⟨F,?_,?_⟩
  · intro ξ xm
    haveₛ⟨R,_,xr⟩ := ff.2.2 ξ xm
    exact ⟨R,xr,(read ξ R xr).small C oc fn board xm⟩
  intro γ gm ν cf wn
  haveₛ⟨β,_,gb⟩ := fn.2.2 γ gm
  haveₛ⟨D,club,tr⟩ := board.2.2.2 β (sub β ((ran β).mpr ⟨γ,gb⟩)) ν
    (seq.prefix_cf_l I Z norm cf gb) wn
  haveₛ⟨U,pre⟩ := ev_preimage_l I Z fn D
  have short := club.preimage C seq norm hw wn cf gb pre
  refine ⟨U,short,?_⟩
  intro ξ xg acc R xr
  have og := reg.isCardinal.1.mem gm
  haveₛ⟨δ,dm,xd⟩ := fn.2.2 ξ (reg.isCardinal.1.transitive γ gm ξ xg)
  haveₛ⟨P,_,dp⟩ := qf.2.2 δ dm
  haveₛ⟨T,tp,cut⟩ := tr δ ((seq.strict_l I Z xd gb).mp xg)
    (seq.acc_image_l I Z norm pre xd acc) P dp
  haveₛ⟨B,sb,bc⟩ := short.cut C og xg acc
  exact ⟨B,(read ξ R xr B).mpr ⟨sb,δ,P,xd,dp,T,tp,seq.preimage_cut_l I Z pre xd bc cut⟩,bc⟩

theoremₛ ExactOn.lists (board : ExactOn I w χ μ Γ Q) (hw : M.IsOmega w)
    (oc : M.IsOrdinal χ) (reg : M.IsRegularCardinal I μ) (wn : M.mem w ν) :
    ListLaw I χ μ ν := by
  haveₛ⟨F,rows,hit⟩ := board.uniform C hw oc reg
  refine ⟨F,fun ξ xm _ => rows ξ xm,?_⟩
  intro γ gm cf
  haveₛ⟨U,short,tr⟩ := hit γ gm ν cf wn
  exact ⟨U,short.1,short.2,tr⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
