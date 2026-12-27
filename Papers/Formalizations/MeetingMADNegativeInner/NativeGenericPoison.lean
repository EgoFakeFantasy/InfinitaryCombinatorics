import Formalizations.MeetingMADNegativeInner.NativeUniformPoison
import Formalizations.MeetingMADNegativeInner.NativePoisonHitImage
import Formalizations.MeetingMADNegativeInner.NativeActorTransfer
import Formalizations.MeetingMADNegativeInner.NativePacketGenericBudget
import Formalizations.MeetingMADNegativeInner.FiniteRamsey

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive
open Formalizations.MeetingMADNegativeGlobal

universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable {w A U K D S C R top h J : M.Domain}

/-- Permanent poisoning of each actual old finite menu in the very
weighted packet generic. The rank charge belongs to the particular
poison condition met by the filter, not a separately chosen tree. -/
theorem native_packet_menu_poison {N : Structure.{u}} (nz : N.Models ZFC)
    (hw : M.IsOmega w) (sel : NativeSelective pairs w A U)
    (fam : MadFamily_d pairs w A)
    (alphabet : PacketAlphabet_d pairs w D) (space : Fseq_space_d pairs w D S)
    (arity : M.IsSetFunctionFromTo pairs K w w)
    (hb : DyadicBudget_d pairs w h)
    (pos : PacketPoset_d pairs w A U K D S C R top)
    {G : M.Domain → Prop} (gen : Generic_d M C R C G)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (nat : N.IsOmega (e w))
    {g F : N.Domain} (branches : ∀ p, G p → PacketBranch_d (pairing nz) (e w) (e D) (e p) g)
    (grid : ∀ n k Q, Entry_d N n k (e K) → Entry_d N n Q g →
        ∃ f, N.IsSetBijectionFromTo (pairing nz) f k Q ∧
          (∀ i j x y, N.mem i j → Entry_d N i x f → Entry_d N j y f → N.mem x y) ∧
          ∀ a x p, KPair_d N p n a → (Entry_d N a x f ↔ Entry_d N p x F))
    (menu : PacketMenus.Menu_d pairs w K h J) :
    MenuPoison_d (pairing nz) (e w) (e h) (e A) F (e J) := by
  have ram := raw_hom_finite_of_selective Z hw sel.free.ultra sel.free.infinite sel.ramsey
  obtain_dep ⟨P,Lg,gf,graph,menus⟩ := native_menu_rows Z hw arity hb.1 menu
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨T,hT,t,a,tree,uniform,poison⟩ :=
    native_uniform_poison_dense Z hw sel fam ram alphabet space arity hb gf menus pos gen ho
  have branch := branches T hT
  obtain_dep ⟨L,l,f,table,hl,ft,map,bf⟩ :=
    packet_rank_budget_for_uniform Z nz hw space arity tree empty ho uniform e inj full nat branch
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) nz.1
  have mem {x y} : N.mem (e x) (e y) ↔ M.mem x y := image_member_l e inj full
  refine ⟨e a,mem.mpr poison.1,f,bf,e l,mem.mpr hl,?_⟩
  intro i hi late r d B entries
  obtain ⟨i₀,hi₀,rfl⟩ := (full w i).mp hi
  obtain ⟨r₀,hr₀,rfl⟩ := (full w r).mp (map.1.output_mem_of_pairMember entries.1)
  obtain_dep ⟨j,d₀,id₀,eq,rfl⟩ := image_entry_pull_l kp nz.1 e inj full entries.2.1
  have eq := inj eq
  subst j
  obtain_dep ⟨j,B₀,iB₀,eq,rfl⟩ := image_entry_pull_l kp nz.1 e inj full entries.2.2
  have eq := inj eq
  subst j
  have nl : ¬M.mem i₀ l := fun h => late (mem.mpr h)
  have ln : M.MemberSubset l i₀ := by
    rcases (hw.isOrdinal kp).compare_eq_l Z.1 hl hi₀ with eq | lt | gt
    · exact eq ▸ (fun _ h => h)
    · exact ((hw.isOrdinal kp).mem hi₀).transitive.memberSubset lt
    · exact (nl gt).elim
  obtain_dep ⟨x,hx,fx,rest⟩ := packet_checked_prefix Z nz hw space tree.1 e inj full branch hi₀
  have tx : M.MemberSubset t x := by
    rcases (tree.2.2.1 x hx).2 with xt | tx
    · have nl' := packet_domain_subset Z fx ft xt
      have eq := Z.1.eq_of_same_members i₀ l (fun i => ⟨nl' i,ln i⟩)
      subst i₀
      exact packet_same_domain_sub Z fx ft xt
    · exact tx
  have xr := (edge x r₀ L).mpr (map.2 (e i₀) hi (e x) (mem.mpr hx) rest (e r₀) entries.1)
  have rank : PacketRank_d pairs w A U K D T x r₀ :=
    (table.2 x r₀ xr).elim And.right (fun h => (h.1 tx).elim)
  obtain_dep ⟨j,hj,fj,k,ik,Row,row,card,minR⟩ := rank
  have eq := Z.1.eq_of_same_members j i₀ (fun i => (fj.2.1 i).trans (fx.2.1 i).symm)
  subst j
  obtain_dep ⟨Q,QD,iQ⟩ := branch.1.2.2 (e i₀) hi
  obtain ⟨q,qd,rfl⟩ := (full D Q).mp QD
  obtain_dep ⟨y,hy,ext⟩ := packet_checked_append Z nz hw space tree.1 e inj full branch hi₀ fx rest iQ qd
  have qR := (row q).mpr ⟨qd,y,hy,ext⟩
  obtain_dep ⟨Menus,_,iM⟩ := gf.2.2 i₀ hi₀
  have bM := (graph i₀ Menus iM B₀).mpr iB₀
  have node : NativeMenuNode_d pairs w A U K D T h Lg x i₀ k r₀ Row d₀ Menus :=
    ⟨hi₀,fx,ik,row,card,minR,id₀,iM⟩
  rcases poison.2 x hx tx i₀ k r₀ Row d₀ Menus node q qR B₀ bM with split | hit
  · exact Or.inr (image_row_split Z nz e inj full split)
  obtain_dep ⟨f',bij,inc,rowmap⟩ := grid (e i₀) (e k) (e q) ((edge i₀ k K).mp ik) iQ
  exact Or.inl (native_image_poison_hit Z nz e inj full nat card.1 (card.2 q qR).1 hit bij inc rowmap)

#print axioms native_packet_menu_poison
end Formalizations.MeetingMADNegativeInner