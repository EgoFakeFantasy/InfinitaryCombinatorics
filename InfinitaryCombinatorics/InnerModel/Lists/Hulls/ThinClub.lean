import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ThinMap
import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ThinCopy

/-! # The club predicate in a weak collapse

Fixing a club suffices to recover the actual predicate on the source.
逆坍塌固定一个 club，即可识别源层上的同一 club 滤子。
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
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {P L g n o m : M.Domain}
variable {G' H' F' R' X' N' U' T' L' c' f h u v : M.Domain}

variable {S O Z' Q R₀ i' J : M.Domain}

variable {γ α η θ τ ρ : M.Domain}

variable (hw : M.IsOmega w)
  (dst : ThinPair k w χ β P X A L G F) (col : ThinCopy k X A U N B b j)
include Z hw dst col

theoremₛ ThinCopy.club (wm : M.mem w μ) (reg : M.IsRegularCardinal I μ)
    (fil : Oc_club_filter_d μ P) (mu : M.mem μ U)
    (cd : Oc_club_d μ D) (du : M.MemberSubset D U) :
    Ja_value_d P b N ∧ Ra_cut_d P N B ∧ Rd_entry_d μ μ j ∧
      ∃ E, Oc_club_d μ E ∧ ∀ x, M.mem x E → Rd_entry_d x x j := by
  haveₛ⟨_,iso,inv⟩ := col.iso
  have tn := ja_value_trans_l K₀ col.level
  haveₛ⟨mm,E,ce,_,fixed⟩ := iso.club_l Z tn hw wm reg mu cd du
  have top := (inv _ _).mpr mm
  have fix x (xe : M.mem x E) := (inv x x).mpr (fixed x xe)
  have map := col.emb.delta_l Z ⟨b,col.ordinal,col.level⟩ (dst.order.trans_l Z)
    ⟨μ,col.emb.inject.1.input_mem_of_pairMember top⟩
  have trace : Ra_cut_d P N B := by
    constructor
    · intro x xb
      haveₛ⟨y,xy,ya⟩ := (col.pred _).mp xb
      exact ⟨col.sub x xb,(map.club_l Z hw wm reg fil ce top fix xy).mpr (dst.cut.1 _ ya).2⟩
    · intro x xn xp
      haveₛ⟨y,yx,xy⟩ := map.inject.1.2.2 x xn
      exact (col.pred _).mpr ⟨y,xy,dst.cut.2 _ yx ((map.club_l Z hw wm reg fil ce top fix xy).mp xp)⟩
  have full := ja_value_congr_l K₀ col.ordinal col.level fun x xn =>
    ((ra_cut_iff_l.mp trace) x).trans (and_iff_right xn)
  exact ⟨full,trace,top,E,ce,fix⟩

theoremₛ ThinCopy.compare (src : ThinPair k w χ ξ P N B L' G' F')
    (win : WindowHull (M := M) X G F s D p l U)
    (os : M.IsOrdinal s) (cs : M.mem χ s) (ol : M.IsOrdinal l)
    (cut : ∀ ⦃x y⦄, Rd_entry_d x y j → (M.mem x ξ ↔ M.mem y β)) (qp : Rd_entry_d q p j) :
    WindowMap k N G' F' s q X G F p l j := by
  haveₛ⟨V,hi,lo⟩ := win
  have fixed := col.fixed Z os.transitive lo.1
  have index := col.fixed Z ol.transitive (show M.MemberSubset l U from
    fun _ h => lo.2.2.1 _ (hi.1 _ h))
  refine src.windowMap Z hw dst col.emb (fixed _ cs) cut fixed index qp ?_
  intro W t y yw
  have sub := high_mono t hi (fun _ h => h) hi.2.1
  exact (col.onto.2 _ (lo.2.2.1 _ (sub _ yw))).imp fun _ h => h.2

end InfinitaryCombinatorics.DoddJensen.Guessing
