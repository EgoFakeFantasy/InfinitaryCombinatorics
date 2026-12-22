import Formalizations.UniversalNull.CorrectSquare
import Formalizations.UniversalNull.KeyGroup

/-! Equivariant projections support a coordinatewise action on the actual
relative product. Alignment is preserved in both directions, including
when a motion is nontrivial on the common factor. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {A B E F G H I J K L S U W Y z : M.Domain}

variable {C O N Q u v o : M.Domain}
variable {α β γ δ ε ζ η θ α' β' γ' δ' ε' ζ' : M.Domain}


section
variable (M : Structure.{u})
set_predicate Equivariant_d / equivariant_m (p α β) in M :=
  ⟪∀ x y i j, entry_sat_l(x,y,α) → entry_sat_l(x,i,p) → entry_sat_l(y,j,p) → entry_sat_l(i,j,β)⟫

set_predicate PairMotion_d / pairMotion_m (D α β γ) in M :=
  ⟪∀ x y, entry_sat_l(x,y,γ) ↔ x ∈ D ∧ y ∈ D ∧ coordinate_sat_l(α,β,x,y)⟫
end

theoremₛ aligned_motion (pr : Projection_d pairs H R U T p) (ps : Projection_d pairs A S U T q)
    (first : Aut_d M H R H α) (second : Aut_d M A S A β) (base : Aut_d M U T U δ)
    (ep : Equivariant_d M p α δ) (eq : Equivariant_d M q β δ)
    (hk : ent h k α) (ab : ent a b β) : Aligned_d M p q h a ↔ Aligned_d M p q k b := by
  obtain ⟨hh,kh⟩ := first.domain h k hk
  obtain ⟨ha,hb⟩ := second.domain a b ab
  constructor
  · rintro ⟨i,hi,ai⟩
    obtain_dep ⟨j,_,kj⟩ := pr.1.2.2 k kh
    obtain_dep ⟨l,_,bl⟩ := ps.1.2.2 b hb
    have jl := base.functional i j l (ep h k i j hk hi kj) (eq a b i l ab ai bl)
    exact ⟨j,kj,jl.symm ▸ bl⟩
  rintro ⟨i,ki,bi⟩
  obtain_dep ⟨j,_,hj⟩ := pr.1.2.2 h hh
  obtain_dep ⟨l,_,al⟩ := ps.1.2.2 a ha
  have jl := base.injective j l i (ep h k j i hk hj ki) (eq a b l i ab al bi)
  exact ⟨j,hj,jl.symm ▸ al⟩

theoremₛ grid_motion (pr : Projection_d pairs H R U T p) (ps : Projection_d pairs A S U T q)
    (grid : Grid_d M H R A S p q D V)
    (first : Aut_d M H R H α) (second : Aut_d M A S A β) (base : Aut_d M U T U δ)
    (ep : Equivariant_d M p α δ) (eq : Equivariant_d M q β δ) :
    ∃ γ, Aut_d M D V D γ ∧ PairMotion_d M D α β γ := by
  obtainₛ γ,rel,read := ⟪x,y ∈ D | coordinate_sat_l(α,β,x,y)⟫ using pairs
  refine ⟨γ,⟨rel.1,fun x y xy => ⟨((read x y).mp xy).1,((read x y).mp xy).2.1⟩,
    ?_,?_,?_,?_,?_,?_⟩,read⟩
  · intro x hx
    obtain_dep ⟨h,hh,a,ha,key,aligned⟩ := (grid.1 x).mp hx
    obtain_dep ⟨k,hk⟩ := first.total h hh
    obtain_dep ⟨b,ab⟩ := second.total a ha
    obtain_dep ⟨y,pair⟩ := (pairs).total k b
    have good := (aligned_motion Z pr ps first second base ep eq hk ab).mp aligned
    have hy := (grid.1 y).mpr ⟨k,(first.domain h k hk).2,b,(second.domain a b ab).2,pair,good⟩
    exact ⟨y,(read x y).mpr ⟨hx,hy,(coord key pair).mpr ⟨hk,ab⟩⟩⟩
  · intro y hy
    obtain_dep ⟨k,kh,b,hb,pair,aligned⟩ := (grid.1 y).mp hy
    obtain_dep ⟨h,hk⟩ := first.onto k kh
    obtain_dep ⟨a,ab⟩ := second.onto b hb
    obtain_dep ⟨x,key⟩ := (pairs).total h a
    have good := (aligned_motion Z pr ps first second base ep eq hk ab).mpr aligned
    have hx := (grid.1 x).mpr ⟨h,(first.domain h k hk).1,a,(second.domain a b ab).1,key,good⟩
    exact ⟨x,(read x y).mpr ⟨hx,hy,(coord key pair).mpr ⟨hk,ab⟩⟩⟩
  · intro x y v xy xv
    obtain_dep ⟨_,_,h,a,k,b,key,pair,hk,ab⟩ := (read x y).mp xy
    obtain_dep ⟨_,_,_,_,l,c,key',pair',hl,ac⟩ := (read x v).mp xv
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key' key
    have kl := first.functional _ k l hk hl
    have bc := second.functional _ b c ab ac
    subst l c
    exact kpair_unique_l M Z.1 pair pair'
  · intro x y v xv yv
    obtain_dep ⟨_,_,h,a,k,b,key,pair,hk,ab⟩ := (read x v).mp xv
    obtain_dep ⟨_,_,l,c,_,_,key',pair',lk,cb⟩ := (read y v).mp yv
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair' pair
    have hl := first.injective h l _ hk lk
    have ac := second.injective a c _ ab cb
    subst l c
    exact kpair_unique_l M Z.1 key key'
  · intro x y u v xu yv
    obtain_dep ⟨hx,hu,h,a,k,b,xk,uk,hk,ab⟩ := (read x u).mp xu
    obtain_dep ⟨hy,hv,l,c,m,d,yk,vk,lm,cd⟩ := (read y v).mp yv
    have le := (coord xk yk).trans ((and_congr (first.order h l k m hk lm)
      (second.order a c b d ab cd)).trans (coord uk vk).symm)
    exact ⟨fun e => (grid.2 u v).mpr ⟨hu,hv,le.mp ((grid.2 x y).mp e).2.2⟩,
      fun e => (grid.2 x y).mpr ⟨hx,hy,le.mpr ((grid.2 u v).mp e).2.2⟩⟩
  intro x y xy
  obtain ⟨hx,hy,_⟩ := (read x y).mp xy
  exact ⟨fun e => (proper Z hx e).elim,fun e => (proper Z hy e).elim⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
