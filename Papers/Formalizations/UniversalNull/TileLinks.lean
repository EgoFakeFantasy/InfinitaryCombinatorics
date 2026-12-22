import Formalizations.UniversalNull.CellTiles
import Formalizations.UniversalNull.FreshTransport

/-! Pair the tiles of one box, after moving their keys to fresh
coordinates, with the tiles of the other box. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable {σ Q' : M.Domain} (hw : M.IsOmega w) (py : pow P w)
    (left : CellRow_d pairs w P E Q) (right : CellRow_d pairs w P E Q')
    (hN : M.mem N w)
    (src : TileRow_d pairs w P E Q N f) (dst : TileRow_d pairs w P E Q' N g)
    (sw : Swap_d pairs w σ)
    (away : ∀ k, M.mem k N → ∀ j, ent k j σ → ¬ M.mem j N)

variable (M : Structure.{u}) in
set_predicate TileLink_d / tileLink_m (f g σ x y) in M :=
  ⟪∃ c u k l n a, entry_sat_l(c,u,f) ∧ entry_sat_l(c,y,g) ∧ tile_sat_l(u,k,n,a) ∧
    entry_sat_l(k,l,σ) ∧ tile_sat_l(x,l,n,a)⟫

include hw hN src dst sw in
theoremₛ link_bounds :
    ∃ L, M.mem L w ∧ ∀ x y, TileLink_d M f g σ x y →
      (∃ k, M.mem k L ∧ ∃ n, M.mem n L ∧ ∃ a, M.mem a P ∧ Tile_d M x k n a) ∧
      (∃ k, M.mem k L ∧ ∃ n, M.mem n L ∧ ∃ a, M.mem a P ∧ Tile_d M y k n a) := by
  obtain_dep ⟨m,hm,rest⟩ := sw.2.2
  obtain_dep ⟨L,hL,nl,ml⟩ := join_nat Z hw hN hm
  refine ⟨L,hL,?_⟩
  rintro x y ⟨c,u,k,l,n,a,cu,cy,t,kl,s⟩
  obtain_dep ⟨_,_,k',hk,i,hi,b,hb,tu,_⟩ := src.2 c u cu
  obtain ⟨rfl,rfl,rfl⟩ := tile_unique t tu
  obtain_dep ⟨_,_,j,hj,r,hr,d,hd,ty,_⟩ := dst.2 c y cy
  have ll : M.mem l L := by
    by_cases h : M.mem l m
    · exact ml l h
    have eq := sw.1.1.2 l k l (sw.2.1 k l kl) (rest l (sw.1.output_mem_of_pairMember kl) h)
    exact eq ▸ nl k hk
  exact ⟨⟨l,ll,n,nl n hi,a,hb,s⟩,j,nl j hj,r,nl r hr,d,hd,ty⟩

include src away in
theoremₛ from_link (link : TileLink_d M f g σ x y) (inX : Covers_d M x l a) :
    ¬ M.mem l N ∧ ∃ c u k, ent c u f ∧ ent c y g ∧ ent k l σ ∧ Covers_d M u k a := by
  obtain_dep ⟨c,u,k,j,n,d,cu,cy,t,kj,s⟩ := link
  obtain ⟨rfl,ag⟩ := footprint s inX
  obtain_dep ⟨_,_,k',hk,_,_,_,_,tu,_⟩ := src.2 c u cu
  obtain ⟨rfl,_,_⟩ := tile_unique t tu
  exact ⟨away k hk _ kj,c,u,k,cu,cy,kj,n,d,t,ag⟩

include dst in
theoremₛ into_link (link : TileLink_d M f g σ x y) (inY : Covers_d M y l a) : M.mem l N := by
  obtain_dep ⟨c,_,_,_,_,_,_,cy,_⟩ := link
  obtain_dep ⟨_,_,k,hk,_,_,_,_,ty,_⟩ := dst.2 c y cy
  exact (footprint ty inY).1 ▸ hk

include src dst sw in
theoremₛ same_link (cu : ent c u f) (dv : ent c v f)
    (cy : ent c y g) (cz : ent c z g)
    (t : Tile_d M u k n a) (t' : Tile_d M v i m b)
    (kl : ent k l σ) (ij : ent i j σ)
    (s : Tile_d M x l n a) (s' : Tile_d M p j m b) : x = p ∧ y = z := by
  obtain_dep ⟨_,ff⟩ := src.1
  obtain_dep ⟨_,fg⟩ := dst.1
  obtain rfl := ff.1.2 c u v cu dv
  obtain ⟨rfl,rfl,rfl⟩ := tile_unique t t'
  obtain rfl := sw.1.1.2 k l j kl ij
  exact ⟨tile_eq Z s s',fg.1.2 c y z cy cz⟩

include hw py left hN src dst sw in
theoremₛ link_source_unique (ha : M.mem a P)
    (xy : TileLink_d M f g σ x y) (uv : TileLink_d M f g σ u v)
    (hx : Covers_d M x l a) (hu : Covers_d M u l a) : x = u ∧ y = v := by
  obtain_dep ⟨c,p,k,j,n,b,cp,cy,t,kj,s⟩ := xy
  obtain_dep ⟨d,q,i,r,m,e,dq,dv,t',ir,s'⟩ := uv
  obtain ⟨rfl,ag⟩ := footprint s hx
  obtain ⟨rfl,bg⟩ := footprint s' hu
  obtain rfl := sw.1.1.2 _ _ _ (sw.2.1 _ _ kj) (sw.2.1 _ _ ir)
  obtain rfl := tile_separates Z hw py left hN src cp dq ha ⟨n,b,t,ag⟩ ⟨m,e,t',bg⟩
  exact same_link Z src dst sw cp dq cy dv t t' kj ir s s'

include hw py right hN src dst sw in
theoremₛ link_target_unique (ha : M.mem a P)
    (xy : TileLink_d M f g σ x y) (uv : TileLink_d M f g σ u v)
    (hy : Covers_d M y l a) (hv : Covers_d M v l a) : y = v ∧ x = u := by
  obtain_dep ⟨c,p,k,j,n,b,cp,cy,t,kj,s⟩ := xy
  obtain_dep ⟨d,q,i,r,m,e,dq,dv,t',ir,s'⟩ := uv
  obtain rfl := tile_separates Z hw py right hN dst cy dv ha hy hv
  exact (same_link Z src dst sw cp dq cy dv t t' kj ir s s').symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
