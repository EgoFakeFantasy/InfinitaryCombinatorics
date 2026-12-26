import InfinitaryCombinatorics.InnerModel.Lists.Hulls.PowerRegister

/-! # The weak collapse fixes the bounded relation

Each member of the predicate is a pair of fixed ordinals. This identifies
the collapsed predicate even though the weak operation need not preserve
arbitrary existential formulas.
谓词的每个元素都是固定序数的有序对。只用有限映射即可认回原谓词。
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

variable {ν' η θ σ γ α τ ρ : M.Domain}
variable (site : PowerSite k w χ β s i A X)
include C site

theoremₛ PowerSite.predicate (col : ThinCopy k X A U N B b j)
    (iu : M.MemberSubset i U) : B = A := by
  have tn := ja_value_trans_l K₀ col.level
  have tx := site.trans C
  have cn := (ja_value_closed_l K₀ col.ordinal col.level).1
  have fixed := col.fixed Z (site.regular.1.1.mem site.ib).transitive iu
  have low x (xi : M.mem x i) := fixed x xi
  have pair z (za : M.mem z A) : Rd_entry_d z z j := by
    haveₛ⟨x,y,tag⟩ := site.rel.1 z za
    obtain ⟨xi,yi⟩ := site.rel.2 x y ⟨z,tag,za⟩
    haveₛ⟨c,R,sn⟩ := spred_exists_l I Z ⟨x,col.onto.1.1.input_mem_of_pairMember (fixed x xi)⟩ col.sub
    haveₛ⟨d,S,sx⟩ := spred_exists_l I Z ⟨A,site.ax C⟩ (tx _ (site.ax C))
    have f := col.emb.s0_l Z ⟨b,col.ordinal,col.level⟩ (ja_value_closed_l K₀ col.ordinal col.level) tx sn sx
    exact f.low_pair_l Z sn sx tn tx low cn xi yi tag
  apply Z.1.eq_of_same_members
  intro x
  refine (col.pred x).trans ⟨?_,fun xa => ⟨x,pair x xa,xa⟩⟩
  rintro ⟨y,xy,ya⟩
  exact (col.onto.1.2 y x y (pair y ya) xy) ▸ ya

theoremₛ PowerSite.thin (dst : ThinPair k w χ β A X A L G F)
    (win : WindowHull (M := M) X G F s χ p l U)
    (iu : M.MemberSubset i U) (anchor : M.mem β X → M.mem β U)
    (ox : M.IsOrdinal ξ) (cx : M.mem χ ξ)
    (seg : ∀ x, M.mem x ξ ↔ M.mem x β ∧ M.mem x U)
    (ol : M.IsOrdinal l) (lc : M.mem l χ)
    (row : Accepts I χ χ A s ξ O)
    (data : WindowData k X G F s χ p l)
    (trace : WindowTrace (M := M) X G F s χ p ξ l Y) : M.mem Y O := by
  have cl := win.closed
  haveₛ⟨N,B,b,j,col⟩ := dst.weak.collapse Z site.omega dst.order cl ⟨χ,((seg _).mp cx).2⟩
  have eq := site.predicate C col iu
  subst A
  have fix := col.fixed Z ox.transitive (show M.MemberSubset ξ U from fun _ h => ((seg _).mp h).2)
  have cc := fix χ cx
  have map := col.emb.delta_l Z ⟨b,col.ordinal,col.level⟩ (site.trans C)
    ⟨χ,col.onto.1.1.input_mem_of_pairMember cc⟩
  have cp : PowerCopy k X B β U N b j ξ :=
    ⟨col.ordinal,col.level,map,col.onto,fun _ _ _ _ a b => col.emb.member a b,fix,seg,anchor⟩
  haveₛ⟨xn,num⟩ := col.local_numbers Z (site.trans C) dst.weak cl cc ox seg
  haveₛ⟨W,step⟩ := ja_step_exists_l K₀ B N
  have cut : Ra_cut_d B N B := ⟨fun _ h => ⟨col.sub _ h,h⟩,fun _ _ h => h⟩
  haveₛ⟨L',G',F',src,gw,fw⟩ := thin_pair Z site.omega ⟨b,col.ordinal,col.level⟩ cut step ox xn cx num
  haveₛ⟨V,hi,lo⟩ := win
  haveₛ⟨q,qn,qp⟩ := col.onto.2 _ (lo.2.2.1 _ hi.2.1)
  have m := col.compare Z site.omega dst src ⟨V,hi,lo⟩ site.ordinal site.succ.predecessor_mem ol
    (cp.cut C) qp
  haveₛ⟨_,_,_,high⟩ := src.high
  exact cp.register C site ox cx ol lc row data trace step gw fw
    (fn0_function_l k src.weak.function) high.functions_l.1 qn m

end InfinitaryCombinatorics.DoddJensen.Guessing
