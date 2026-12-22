import Formalizations.UniversalNull.TileLinks

/-! Every row correspondence extends to an involutory exchange after
the source keys have been moved off the original support. -/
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
include hw py left right hN src dst sw away

theoremₛ tile_matching :
    ∃ L H, M.mem L w ∧ Matching_d M P L H ∧
      ∀ x y, ent x y H ↔ TileLink_d M f g σ x y ∨ TileLink_d M f g σ y x := by
  obtain_dep ⟨L,hL,bound⟩ := link_bounds Z hw hN src dst sw
  obtainₛ A,lp := ⟪L × P⟫ using pairs
  obtainₛ B,la := ⟪L × A⟫ using pairs
  obtainₛ H,_rel,read := ⟪x,y ∈ B | tileLink_sat_l(f,g,σ,x,y) ∨ tileLink_sat_l(f,g,σ,y,x)⟫ using pairs
  have mem x (h : ∃ k, M.mem k L ∧ ∃ n, M.mem n L ∧ ∃ a, M.mem a P ∧ Tile_d M x k n a) :
      M.mem x B := by
    obtain_dep ⟨k,hk,n,hn,a,ha,v,xv,va⟩ := h
    exact (la x).mpr ⟨k,hk,v,(lp v).mpr ⟨n,hn,a,ha,va⟩,xv⟩
  have law x y : ent x y H ↔ TileLink_d M f g σ x y ∨ TileLink_d M f g σ y x := by
    refine (read x y).trans ⟨fun h => h.2.2,?_⟩
    rintro (xy|yx)
    · exact ⟨mem x (bound x y xy).1,mem y (bound x y xy).2,.inl xy⟩
    exact ⟨mem x (bound y x yx).2,mem y (bound y x yx).1,.inr yx⟩
  refine ⟨L,H,hL,⟨?_,?_⟩,law⟩
  · intro x y xy
    have hit := (law x y).mp xy
    refine ⟨(law y x).mpr hit.symm,?_⟩
    obtain_dep ⟨k,hk,n,hn,a,_,tx⟩ := hit.elim (fun h => (bound x y h).1) (fun h => (bound y x h).2)
    exact ⟨k,hk,n,hn,a,tx⟩
  intro x y u v k a ha xy uv hx hu
  rcases (law x y).mp xy with fwd|back <;> rcases (law u v).mp uv with fwd'|back'
  · exact link_source_unique Z hw py left hN src dst sw ha fwd fwd' hx hu
  · exact ((from_link Z src away fwd hx).1 (into_link Z dst back' hu)).elim
  · exact ((from_link Z src away fwd' hu).1 (into_link Z dst back hx)).elim
  exact link_target_unique Z hw py right hN src dst sw ha back back' hx hu

theoremₛ exchange_rows (space : prod X w P) (fam : Family_d pairs w P X F) :
    ∃ h, M.mem h F ∧
      (∀ c u v k j n a l m b, ent c u f → ent c v g → Tile_d M u k n a → ent k j σ →
        Tile_d M v l m b → Carries_d pairs w P h j n a l m b) ∧
      ∀ k j x, M.mem k N → ent k j σ → M.mem x P →
        (∀ c u, ent c u f → ¬ Covers_d M u k x) → Point_d M h j x j x := by
  obtain_dep ⟨L,H,hL,mat,law⟩ := tile_matching Z hw py left right hN src dst sw away
  obtain_dep ⟨h,hh,_,read⟩ := exchange_pieces Z hw py space hL mat fam
  refine ⟨h,hh,?_,?_⟩
  · intro c u v k j n a l m b cu cv tu kj tv x hx y hy rep
    obtain_dep ⟨_,_,l',hl,_,_,_,_,tv',_⟩ := dst.2 c v cv
    obtain ⟨rfl,_,_⟩ := tile_unique tv tv'
    obtain_dep ⟨d,da⟩ := (pairs).total n a
    obtain_dep ⟨p,pd⟩ := (pairs).total j d
    have tp : Tile_d M p j n a := ⟨d,pd,da⟩
    have pv := (law p v).mpr (.inl ⟨c,u,k,j,n,a,cu,cv,tu,kj,tp⟩)
    exact (read j x l y).mpr ⟨sw.1.output_mem_of_pairMember kj,hx,
      (hw.isOrdinal kp).transitive _ hN _ hl,hy,.inl ⟨p,v,pv,n,a,m,b,tp,tv,rep⟩⟩
  intro k j x hk kj hx out
  have hj := sw.1.output_mem_of_pairMember kj
  refine (read j x j x).mpr ⟨hj,hx,hj,hx,.inr ⟨?_,rfl,rfl⟩⟩
  intro u v uv hu
  rcases (law u v).mp uv with fwd|back
  · obtain_dep ⟨_,c,d,k',cd,_,kj',dx⟩ := from_link Z src away fwd hu
    obtain rfl := sw.1.1.2 _ _ _ (sw.2.1 _ _ kj) (sw.2.1 _ _ kj')
    exact out c d cd dx
  exact away k hk j kj (into_link Z dst back hu)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
