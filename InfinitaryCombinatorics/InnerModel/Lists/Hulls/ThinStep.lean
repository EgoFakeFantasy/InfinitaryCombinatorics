import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ThinRestrictions

/-! # Uniform small envelopes for one weak step

Use one internal bound on the ordinals already reached, then restrict its
numbering in parallel. Two additional rudimentary steps pair up the four answers.
先在正则截点下统一界定已达序数，再取限制图的最小者，最后分两步配对。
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

variable (oa : M.IsOrdinal a) (lx : Ja_value_d A a X) (cx : M.mem χ X)
  (hw : M.IsOmega w) (lim : M.IsLimitOrdinal χ)
include Z oa lx cx hw lim

variable (e : Extensional M) in
set_predicate ThinStep / thinStep_m (G D R) in M using e :=
  ⟪D ⊆ R ∧ (∀ y, rd_value_sat_l(D,y) → y ∈ R) ∧
    ∀ x ∈ D, ∀ y, rd_entry0_sat_l(x,y,G) → y ∈ R⟫

variable (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ X L)
    (cb : M.mem χ β) (bx : M.MemberSubset β X) (cut : RegularCut (M := M) X β)
    (num : Ra_local_size_d χ β X)
include og ord cb bx cut num

theoremₛ small_outputs (small : Ra_small_d k χ X D) :
    ∃ R, Ra_small_d k χ X R ∧ Ra_weak_step_d A X L D R ∧
      ∀ x, M.mem x D → ∀ y, ThinNumber (M := M) χ β X L x y → M.mem y R := by
  haveₛ⟨U,u,step⟩ := small.weak_step_l Z oa lx og ord hw lim cx
  haveₛ⟨b,bb,bound⟩ := bounded_small Z oa lx cb cut small
  haveₛ⟨f,fx,inj⟩ := num b bb
  haveₛ⟨V,v,first⟩ := small_first_injections Z oa lx cx hw lim og ord
    (bx _ bb) (cut.1.1.mem bb) fx ((co_inj0_iff_l k).mp inj)
  haveₛ⟨R,un,r⟩ := u.union_l via [v]
  have ur y (yu : M.mem y U) := (un y).mpr (.inl yu)
  refine ⟨R,r,⟨fun y yd => ur y (step.1 y yd),fun y val => ur y (step.2.1 y val),
    fun x xd y op => ur y (step.2.2 x xd y op)⟩,?_⟩
  rintro x xd y (⟨xb,p⟩ | ⟨_,rfl⟩)
  · exact (un y).mpr (.inr ((first y).mpr ⟨x,bound x xd xb,p⟩))
  exact ur y (step.1 y xd)

theoremₛ small_thin_step (graph : ThinGraph (M := M) χ β A X L G)
    (small : Ra_small_d k χ X D) :
    ∃ R, Ra_small_d k χ X R ∧ ThinStep (M := M) G D R := by
  haveₛ⟨T,t,weak,extra⟩ := small_outputs Z oa lx cx hw lim og ord cb bx cut num small
  haveₛ⟨W,sm,tw,one⟩ := small_expand Z oa lx cx hw lim t
  haveₛ⟨R,r,wr,two⟩ := small_expand Z oa lx cx hw lim sm
  have tr x (xt : M.mem x T) := wr x (tw x xt)
  refine ⟨R,r,fun x xd => tr x (weak.1 x xd),fun y val => tr y (weak.2.1 y val),?_⟩
  intro x xd y xy
  haveₛ⟨U,V,left,right,zip⟩ := graph
  haveₛ⟨p,_,q,_,xp,xq,tag⟩ := zip.2 x y xy
  haveₛ⟨a,_,b,_,ca,pb,ab⟩ := left.2 x p xp
  haveₛ⟨c,_,d,_,bc,nd,cd⟩ := right.2 x q xq
  have at' := weak.2.2 x xd a (.inl ca)
  have bt := weak.2.2 x xd b (.inr (.inl pb))
  have ct := weak.2.2 x xd c (.inr (.inr bc))
  have dt := extra x xd d nd
  have pw := one p ⟨.opair,a,b,a,at',bt,at',rd_opair_value_l Z.1 ab⟩
  have qw := one q ⟨.opair,c,d,c,ct,dt,ct,rd_opair_value_l Z.1 cd⟩
  exact two y ⟨.opair,p,q,p,pw,qw,pw,rd_opair_value_l Z.1 tag⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
