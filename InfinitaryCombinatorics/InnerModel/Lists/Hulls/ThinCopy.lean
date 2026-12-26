import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ThinPair

/-! # Recovering an initial segment in a weak collapse

The source numberings come from actual members of the hull. We use only
bounded elementarity of the inverse collapse to read them.
从壳内实际单射恢复坍塌层的编号，不假定逆坍塌有完整的 Σ₁ 初等性。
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

structure ThinCopy (k : M.Models KP) (X A U N B b j : M.Domain) : Prop where
  ordinal : M.IsOrdinal b
  level : Ja_value_d B b N
  sub : M.MemberSubset B N
  emb : Ra_fin_map_d k N B X A j
  onto : M.IsSetBijectionFromTo (kp_pair_l k) j N U
  iso : ∃ h, Mc_iso_d U N h ∧ ∀ x y, Rd_entry_d x y j ↔ Rd_entry_d y x h
  pred : ∀ x, M.mem x B ↔ ∃ y, Rd_entry_d x y j ∧ M.mem y A

include Z in
theoremₛ ThinGraph.collapse (hw : M.IsOmega w) (ord : Ra_ordered_d A X L)
    (graph : ThinGraph (M := M) χ β A X L G)
    (cl : Ra_tclosed_d X G U) (ne : ∃ x, M.mem x U) :
    ∃ N B b j, ThinCopy k X A U N B b j := by
  obtain ⟨⟨a,oa,lx⟩,γ,og,order⟩ := ord
  have weak := graph.weak Z ⟨⟨a,oa,lx⟩,γ,og,order⟩ cl
  have cond := weak.condensation_l Z oa lx og order hw cl.1
  haveₛ⟨N,B,h,j,⟨b,ob,ln⟩,bn,iso,emb,onto,inv,pred⟩ := cond.collapse_l Z hw ne cl.1
  exact ⟨N,B,b,j,ob,ln,bn,emb,onto,⟨h,iso,inv⟩,pred⟩

variable (col : ThinCopy k X A U N B b j)
include Z col

theoremₛ ThinCopy.fixed (tr : M.TransitiveSet s) (su : M.MemberSubset s U) :
    ∀ x, M.mem x s → Rd_entry_d x x j := by
  haveₛ⟨_,iso,inv⟩ := col.iso
  exact fun x xs => (inv _ _).mpr (iso.fixed_l Z (ja_value_trans_l K₀ col.level) su tr _ xs)

theoremₛ ThinCopy.segment (ox : M.IsOrdinal ξ) (bu : M.mem β U)
    (seg : ∀ x, M.mem x ξ ↔ M.mem x β ∧ M.mem x U) : Rd_entry_d ξ β j := by
  haveₛ⟨_,iso,inv⟩ := col.iso
  exact (inv _ _).mpr (iso.segment_l Z (ja_value_trans_l K₀ col.level) ox.transitive bu seg)

theoremₛ ThinCopy.local_numbers (tx : M.TransitiveSet X)
    (graph : ThinGraph (M := M) χ β A X L G) (cl : Ra_tclosed_d X G U)
    (cc : Rd_entry_d χ χ j) (ox : M.IsOrdinal ξ)
    (seg : ∀ x, M.mem x ξ ↔ M.mem x β ∧ M.mem x U) :
    M.MemberSubset ξ N ∧ Ra_local_size_d χ ξ N := by
  have map := col.emb.delta_l Z ⟨b,col.ordinal,col.level⟩ tx
    ⟨χ,col.emb.inject.1.input_mem_of_pairMember cc⟩
  have fixed := col.fixed Z ox.transitive (show M.MemberSubset ξ U from fun x h => ((seg x).mp h).2)
  refine ⟨fun x h => map.inject.1.input_mem_of_pairMember (fixed _ h),?_⟩
  intro x xξ
  obtain ⟨xb,xu⟩ := (seg x).mp xξ
  haveₛ⟨f,fu,inj⟩ := graph.number Z cl xb xu
  haveₛ⟨g,gn,gf⟩ := col.onto.2 _ fu
  have right := (co_inj0_iff_l k).mpr inj
  have xx := fixed x xξ
  refine ⟨g,gn,?_⟩
  transferₛ from right via map.delta using [xx,cc,gf,co_inj0_delta_l] reading co_inj0_sat_l

end InfinitaryCombinatorics.DoddJensen.Guessing
