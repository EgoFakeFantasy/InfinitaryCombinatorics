import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ThinNumbers

/-! # One graph for weak condensation and initial segments

The components are bounded searches and a local numbering. No general Skolem
search is part of this graph.
将三个有界操作和局部编号配成一张图，不加入任意存在见证搜索。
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

variable {P L n o m : M.Domain}
variable {G' H' F' R' X' N' U' T' L' c' f h u v : M.Domain}

variable {S O Z' Q R₀ i' J : M.Domain}

variable {γ α η θ τ ρ : M.Domain}

/-- A pair of operations carried by one graph. -/
def Packed (X G : M.Domain) (D E : M.Domain → M.Domain → Prop) : Prop :=
  Fn0_d X X G ∧ ∀ x y, Rd_entry_d x y G →
    ∃ a, M.mem a X ∧ ∃ b, M.mem b X ∧ D x a ∧ E x b ∧ KPair_d M y a b

def ThinGraph (χ β A X L G : M.Domain) : Prop :=
  ∃ U V, Packed (M := M) X U (Ra_cut_d A) (Ra_pick_d X L) ∧
    Packed (M := M) X V (Ra_box_min_d A X L) (ThinNumber (M := M) χ β X L) ∧
    Ra_zip_d X U V G

theoremₛ ThinGraph.function (g : ThinGraph (M := M) χ β A X L G) : Fn0_d X X G := by
  haveₛ⟨_,_,_,_,zip⟩ := g
  exact zip.1

include Z in
theoremₛ packed_table (loc : Rd_local_d X Y) {D E : M.Domain → M.Domain → Prop}
    (left : ∃ F, M.mem F Y ∧ Fn0_d X X F ∧ ∀ x y, Rd_entry_d x y F → D x y)
    (right : ∃ G, M.mem G Y ∧ Fn0_d X X G ∧ ∀ x y, Rd_entry_d x y G → E x y) :
    ∃ H, M.mem H Y ∧ Packed (M := M) X H D E := by
  haveₛ⟨F,fy,hf,d⟩ := left
  haveₛ⟨G,gy,hg,e⟩ := right
  haveₛ⟨H,hy,h⟩ := loc.zip_l k fy gy hf hg
  refine ⟨H,hy,h.1,?_⟩
  intro x y xy
  haveₛ⟨a,ax,b,bx,xa,xb,tag⟩ := h.2 x y xy
  exact ⟨a,ax,b,bx,d x a xa,e x b xb,tag⟩

include Z in
theoremₛ thin_table (hw : M.IsOmega w) (ord : Ra_ordered_d A X L)
    (loc : Rd_local_d X Y) (ay : Rd_enclosed_d Y A) (ly : Rd_enclosed_d Y L)
    (cy : Rd_enclosed_d Y χ) (by' : Rd_enclosed_d Y β) (num : Ra_local_size_d χ β X) :
    ∃ G, M.mem G Y ∧ ThinGraph (M := M) χ β A X L G := by
  haveₛ⟨U,uy,left⟩ := packed_table Z loc (thin_cut_table Z ord loc ay) (thin_pick_table Z ord loc ly)
  haveₛ⟨V,vy,right⟩ := packed_table Z loc (thin_box_table Z ord loc hw ay ly)
    (thin_number_table Z ord loc ly cy by' num)
  haveₛ⟨G,gy,zip⟩ := loc.zip_l k uy vy left.1 right.1
  exact ⟨G,gy,U,V,left,right,zip⟩

variable (g : ThinGraph (M := M) χ β A X L G)
include g Z

theoremₛ ThinGraph.values (cl : Ra_tclosed_d X G H) (xh : M.mem x H) :
    (∃ a, M.mem a H ∧ Ra_cut_d A x a) ∧ (∃ b, M.mem b H ∧ Ra_pick_d X L x b) ∧
    (∃ c, M.mem c H ∧ Ra_box_min_d A X L x c) ∧
    (∃ d, M.mem d H ∧ ThinNumber (M := M) χ β X L x d) := by
  haveₛ⟨U,V,left,right,zip⟩ := g
  haveₛ⟨p,_,xp⟩ := zip.1.2.1 x (cl.1 x xh)
  haveₛ⟨u,_,v,_,xu,xv,tag⟩ := zip.2 x p xp
  obtain ⟨uh,vh⟩ := cl.2.1.unpair_l k (cl.2.2 x xh p xp) tag
  haveₛ⟨a,_,b,_,cut,pick,ab⟩ := left.2 x u xu
  haveₛ⟨c,_,d,_,box,num,cd⟩ := right.2 x v xv
  obtain ⟨ah,bh⟩ := cl.2.1.unpair_l k uh ab
  obtain ⟨ch,dh⟩ := cl.2.1.unpair_l k vh cd
  exact ⟨⟨a,ah,cut⟩,⟨b,bh,pick⟩,⟨c,ch,box⟩,⟨d,dh,num⟩⟩

theoremₛ ThinGraph.weak (ord : Ra_ordered_d A X L) (cl : Ra_tclosed_d X G H) :
    Ra_weak_step_d A X L H H := by
  refine ⟨fun _ h => h,?_,?_⟩
  · rintro z ⟨r,a,b,c,ah,bh,ch,op⟩
    exact cl.2.1 r a b c ah bh ch z op
  intro x xh y val
  haveₛ⟨⟨a,ah,cut⟩,⟨b,bh,pick⟩,⟨c,ch,box⟩,_⟩ := g.values Z cl xh
  rcases val with v | v | v
  · exact ra_cut_unique_l Z.1 cut v ▸ ah
  · exact least_member_unique Z ord pick v ▸ bh
  · exact least_box_unique Z ord box v ▸ ch

theoremₛ ThinGraph.number (cl : Ra_tclosed_d X G H) (xb : M.mem x β) (xh : M.mem x H) :
    ∃ f, M.mem f H ∧ M.IsSetInjectionFromTo I f x χ := by
  haveₛ⟨_,_,_,f,fh,v⟩ := g.values Z cl xh
  exact ⟨f,fh,(co_inj0_iff_l k).mp ((v.resolve_right (fun h => h.1 xb)).2.2.1)⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
