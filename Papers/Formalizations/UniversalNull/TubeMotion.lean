import Formalizations.UniversalNull.PrefixTailLimit
import Formalizations.UniversalNull.HalfTransport

/-! Tail bounds and exact pullback on a pair of data cylinders. -/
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
open Prefix RandomInput Forest Insertion

include hw py in
theoremₛ move_tube (hn : M.mem n w) (hm : M.mem m w)
    (source : Tube_d M P n a I) (target : Tube_d M P m b J) (fh : fn h P P)
    (go : ∀ x, M.mem x P → ∀ y, M.mem y P → Replaces_d pairs w P n a m b x y → ent x y h) :
    (∀ x y, M.mem x I → ent x y h → M.mem y J) ∧ TailMap_d M w I h := by
  have read x y (hx : M.mem x I) (xy : ent x y h) : Replaces_d pairs w P n a m b x y := by
    obtain ⟨xp,ax⟩ := (source _).mp hx
    obtain_dep ⟨u,hu,ux⟩ := strip Z hw py ax
    obtain_dep ⟨v,hv,uv⟩ := attach Z hw py hm b u
    have eq := fh.1.2 x v y (go x xp v hv ⟨u,hu,ux,uv⟩) xy
    exact ⟨u,hu,ux,eq ▸ uv⟩
  constructor
  · intro x y hx xy
    obtain_dep ⟨u,_,_,uy⟩ := read _ _ hx xy
    exact (target y).mpr ⟨fh.output_mem_of_pairMember xy,uy.1⟩
  intro i hi
  obtain_dep ⟨r,add,_⟩ := ZF.ordinalAddition_existsUnique zf pairs m ((hw.isOrdinal kp).mem hi)
  refine ⟨r,ZF.ordinalAddition_mem_omega zf pairs hw hm hi add,?_⟩
  intro x hx y hy eq u v xu yv
  obtain_dep ⟨t,ht,tx,tu⟩ := read _ _ hx xu
  obtain_dep ⟨s,hs,sy,sv⟩ := read _ _ hy yv
  exact tail_attach Z hw py hm hi add (fh.output_mem_of_pairMember xu)
    (fh.output_mem_of_pairMember yv) tu sv (tail_strip Z hw py hn hi ht hs tx sy eq)

include hw py in
theoremₛ move_tubes (hn : M.mem n w) (hm : M.mem m w)
    (source : Tube_d M P n a I) (target : Tube_d M P m b J) (twin : Twin_d pairs w P h l)
    (go : ∀ x, M.mem x P → ∀ y, M.mem y P → Replaces_d pairs w P n a m b x y → ent x y h) :
    Pre_d M P h J I ∧ TailMap_d M w I h ∧ TailMap_d M w J l := by
  obtain ⟨forward,one⟩ := move_tube Z hw py hn hm source target twin.1 go
  obtain ⟨back,two⟩ := move_tube Z hw py hm hn target source twin.2.1 (by
    rintro y hy x hx ⟨t,ht,ty,tx⟩
    exact (twin.2.2.1 x y).mp (go x hx y hy ⟨t,ht,tx,ty⟩))
  refine ⟨?_,one,two⟩
  intro x
  constructor
  · intro hx
    have xp := ((source x).mp hx).1
    obtain_dep ⟨y,_,xy⟩ := twin.1.2.2 x xp
    exact ⟨xp,y,forward _ _ hx xy,xy⟩
  rintro ⟨_,y,hy,xy⟩
  exact back _ _ hy ((twin.2.2.1 _ _).mp xy)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
