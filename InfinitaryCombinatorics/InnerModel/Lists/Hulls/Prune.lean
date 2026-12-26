import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ExactLists
import InfinitaryCombinatorics.InnerModel.Lists.Weak

/-! # Pruning a simultaneous table to coherent families

Keep the old entries whose own cuts are on the table and add one good
club at each limit. The additional club need not itself have been listed.
All its cuts survive the pruning, since taking a cut twice is taking the
smaller cut. This uses a single table for all cofinalities.
每行保留其截面也在表中的条目，再加入一条合格的 club。截面的截面仍在原表中。
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


section
variable (I : kpair_convention_l.Interpretation M)

set_predicate PrunedRow / prunedRow_m (χ F γ P) in M using I :=
  ⟪(∃ B, B ∈ P) ∧ Formula.satisfies_cardinalLessOrEqual_iff(P,χ) ∧
    (∀ B ∈ P, ShortClub(χ,γ,B) ∧ ListTraces(F,γ,B)) ∧
    ∃ R, Formula.satisfies_orderedPairMem_iff(γ,R,F) ∧
      ∀ B ∈ R, ListTraces(F,γ,B) → B ∈ P⟫

end
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Width
open InfinitaryCombinatorics.Jensen.Square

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

variable {Γ γ τ σ : M.Domain}

theoremₛ ListTraces.cut (tr : ListTraces I F γ A) (og : M.IsOrdinal γ)
    (bg : M.mem β γ) (cut : ∀ x, M.mem x B ↔ M.mem x A ∧ M.mem x β) :
    ListTraces I F β B := by
  intro ξ xb acc P xp
  have ac : Oc_acc_d A ξ := by
    haveₛ⟨x,xx,h⟩ := acc.1
    exact ⟨⟨x,xx,((cut x).mp h).1⟩,fun y hy =>
      (acc.2 y hy).imp fun z e => ⟨e.1,e.2.1,((cut z).mp e.2.2).1⟩⟩
  haveₛ⟨D,dp,read⟩ := tr ξ (og.transitive β bg ξ xb) ac P xp
  refine ⟨D,dp,fun x => (read x).trans ?_⟩
  exact ⟨fun h => ⟨(cut x).mpr ⟨h.1,(og.mem bg).transitive ξ xb x h.2⟩,h.2⟩,
    fun h => ⟨((cut x).mp h.1).1,h.2⟩⟩

theoremₛ prune (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w χ)
    (old : M.PairMember I γ R F) (row : ListRow I χ γ R)
    (short : ShortClub I χ γ D) (tr : ListTraces I F γ D) :
    ∃ P, PrunedRow I χ F γ P := by
  obtainₛ B,read := ⟪A ∈ R | ListTraces(F,γ,A)⟫ using I
  haveₛ⟨_,i⟩ := ZF.exists_inclusionInjection Z I (show M.MemberSubset B R from fun _ h =>
    ((read _).mp h).1)
  haveₛ⟨_,j⟩ := row.1
  obtainₛ P,add := ⟪B ∪ {D}⟫
  refine ⟨P,⟨D,(add D).mpr (.inr rfl)⟩,
    ZF.infinite_insert_l I Z hw inf (ZF.exists_compositionInjection Z I i j) add,
    ?_,R,old,fun A ar t => (add A).mpr (.inl ((read A).mpr ⟨ar,t⟩))⟩
  intro A ap
  rcases (add A).mp ap with ab | rfl
  · obtain ⟨ar,t⟩ := (read A).mp ab
    exact ⟨row.2 A ar,t⟩
  exact ⟨short,tr⟩

theoremₛ ExactOn.prune (board : ExactOn I w χ μ Γ Q)
    (hw : M.IsOmega w) (wc : M.mem w χ) (inf : M.IsInfiniteCardinal I w χ)
    (reg : M.IsRegularCardinal I μ) (lim : Limits μ S) :
    ∃ F G T, M.IsSetFunctionFromTo I G S T ∧
      ∀ γ P, M.PairMember I γ P G → PrunedRow I χ F γ P := by
  haveₛ⟨F,rows,hit⟩ := board.uniform C hw inf.1.1 reg
  let φ : BinarySchema 2 := ⟨closedₛ prunedRow_m (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let η := (⟨fun _ => χ,fun _ => χ⟩ : Env M 1).push F
  have read γ P : φ.denote η γ P ↔ PrunedRow I χ F γ P := readₛ prunedRow_sat_l I Z.1 ..
  haveₛ⟨T,G,fn,pick⟩ := ZFC.collect_choice_l I C φ η S (by
    intro γ gs
    have gm := ((lim γ).mp gs).1
    have lg := (limit_iff reg.isCardinal.1 gm).mp ((lim γ).mp gs)
    haveₛ⟨R,gr,row⟩ := rows γ gm
    haveₛ⟨ν,cf⟩ := ZF.cofinality_exists_l I Z lg
    have good : ∃ D, ShortClub I χ γ D ∧ ListTraces I F γ D := by
      have ln := (cf.isRegularCardinal Z I).isLimitOrdinal
      rcases KP.ordinal_trichotomy_l k (hw.isOrdinal k) ln.1 with rfl | wn | nw
      · haveₛ⟨D,d,no⟩ := omega_short C hw wc inf.1 cf
        exact ⟨D,d,fun b bg ac => (no b bg ac).elim⟩
      · exact hit γ gm ν cf wn
      exact (KP.mem_irrefl_d k ν (ra_limit_omega_l Z hw ln _ nw)).elim
    haveₛ⟨D,d,tr⟩ := good
    haveₛ⟨P,h⟩ := InfinitaryCombinatorics.DoddJensen.Guessing.prune C hw inf gr row d tr
    exact ⟨P,(read γ P).mpr h⟩)
  exact ⟨F,G,T,fn,fun γ P h => (read γ P).mp (pick γ P h)⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
