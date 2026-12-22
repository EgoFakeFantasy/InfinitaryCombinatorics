import Formalizations.UniversalNull.LocalCompression
import Formalizations.UniversalNull.PrefixRemainder

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion Samples
open RandomInput BooleanZF
open Prefix
variable {Φ Ψ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
open Support
variable (part : PositivePart_d M D V z I J) {Γ Γ₁ Γ₂ H₁ δ : M.Domain}

include hw py in
theoremₛ room_to_shrink (cu : Clopen_d M w P U) (ne : ∃ x, M.mem x U) (hd : M.mem d w) :
    ∃ n, M.mem n w ∧ M.mem d n ∧ ¬ Tiny_d pairs w n U := by
  obtain_dep ⟨x,hx⟩ := ne
  obtain_dep ⟨l,hl,dec⟩ := cu.2
  obtain_dep ⟨V,cyl⟩ := tube Z P l x
  have sub : M.MemberSubset V U := fun y h =>
    dec x hx y ((cyl _).mp h).1 ((cyl _).mp h).2
  apply Classical.byContradiction
  intro no
  apply tube_positive Z hw py hl cyl
  refine ⟨(clopen_tube hl cyl).1,?_⟩
  intro i hi
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 _ hd
  obtain_dep ⟨n,hn,jn,in'⟩ := join_nat Z hw hj hi
  have small : Tiny_d pairs w n U :=
    Classical.byContradiction fun h => no ⟨n,hn,jn _ sj.predecessor_mem,h⟩
  exact ⟨U,open_of_clopen cu,light Z P (soften Z small in' (fun _ h => h)),sub⟩

include hw py in
theoremₛ shrink_away (cu : Clopen_d M w P U) (hn : M.mem n w)
    (large : ¬ Tiny_d pairs w n U) (a : M.Domain) :
    ∃ A B, TwoParts_d M U A B ∧ Clopen_d M w P A ∧ Clopen_d M w P B ∧
      (∃ x, M.mem x A) ∧ Tiny_d pairs w n B ∧
      ∀ x, M.mem x A → ¬ Agree_d M n a x := by
  obtain_dep ⟨V,cyl⟩ := tube Z P n a
  obtainₛ A,off := ⟪x ∈ U | x ∉ V⟫
  obtainₛ B,cut := ⟪x ∈ U | x ∈ V⟫
  have cv := clopen_tube hn cyl
  have tiny := tube_bits Z hw py hn (fun _ h => h) (CantorMass.refl Z n) cyl
  refine ⟨A,B,⟨?_,fun x h k => ((off _).mp h).2 ((cut _).mp k).2⟩,
    clopen_diff Z hw cu cv off,clopen_inter Z hw cu cv cut,?_,
    soften Z tiny (fun _ h => h) (fun _ h => ((cut _).mp h).2),?_⟩
  · intro x
    rw [off,cut]
    exact ⟨fun h => Classical.byCases (fun yes => .inr ⟨h,yes⟩)
      (fun no => .inl ⟨h,no⟩),fun h => h.elim And.left And.left⟩
  · apply Classical.byContradiction
    intro no
    exact large (soften Z tiny (fun _ h => h) (fun x hx =>
      Classical.byContradiction fun out => no ⟨x,(off _).mpr ⟨hx,out⟩⟩))
  intro x hx ag
  exact ((off _).mp hx).2 ((cyl _).mpr ⟨cu.1 _ ((off _).mp hx).1,ag⟩)

include hw in
theoremₛ restore_compression (hn : M.mem n w) (dn : M.mem d n)
    (split : TwoParts_d M U A B) (cb : Clopen_d M w P B) (tiny : Tiny_d pairs w n B)
    (comp : CompressAt_d pairs w P D V Φ Ψ I Γ X i A n) :
    CompressAt_d pairs w P D V Φ Ψ I Γ X i U d := by
  obtain_dep ⟨m,hm,L,O,o,e,G,sm,lay,grid,kept,supp,run⟩ := comp
  obtain_dep ⟨Y,T,H,part,cy,ct,small,rest⟩ := kept
  obtainₛ W,un := ⟪T ∪ B⟫
  refine ⟨m,hm,L,O,o,e,G,sm,lay,grid,⟨Y,W,H,⟨?_,?_⟩,cy,clopen_union Z hw ct cb un,
    pair_cost Z hw hn dn small tiny (fun x => (un x).mp),rest⟩,?_,run⟩
  · intro x
    rw [split.1 x,part.1 x,un x,or_assoc]
  · intro x hx h
    exact ((un _).mp h).elim (part.2 _ hx) (split.2 _ ((part.1 _).mpr (.inl hx)))
  intro σ γ sg
  obtain ⟨edge,stay⟩ := supp _ _ sg
  exact ⟨edge,fun k hk x xp miss => stay _ hk _ xp fun h =>
    miss ⟨h.1,(split.1 _).mpr (.inl h.2)⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
