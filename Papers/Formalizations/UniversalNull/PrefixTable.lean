import Formalizations.UniversalNull.PrefixAction

/-! A finite relation between cylinders records the whole spatial
bijection. The relation may list overlapping, redundant rules. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

variable (M : Structure.{u}) in
set_predicate Tile_d / tile_m (c k i a) in M :=
  ⟪∃ v, kpair_sat_l(c,k,v) ∧ kpair_sat_l(v,i,a)⟫

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Applies_d / applies_m (w P c d k x l y) in M using K₀ :=
  ⟪∃ i a j b, tile_sat_l(c,k,i,a) ∧ tile_sat_l(d,l,j,b) ∧ replaces_sat_l(w,P,i,a,j,b,x,y)⟫

set_predicate Sound_d / sound_m (w P f c d) in M using K₀ :=
  ⟪∀ k ∈ w, ∀ x ∈ P, ∀ l ∈ w, ∀ y ∈ P, Applies_d(w,P,c,d,k,x,l,y) →
    point_sat_l(f,k,x,l,y)⟫

set_predicate Table_d / table_m (w P N f T) in M using K₀ :=
  ⟪∀ k ∈ N, ∀ x ∈ P, ∀ l ∈ w, ∀ y ∈ P, point_sat_l(f,k,x,l,y) ↔
    ∃ c d, entry_sat_l(c,d,T) ∧ Applies_d(w,P,c,d,k,x,l,y)⟫
end

theoremₛ tile_unique (first : Tile_d M c k i a) (second : Tile_d M c l j b) :
    k = l ∧ i = j ∧ a = b := by
  obtain_dep ⟨r,cr,ra⟩ := first
  obtain_dep ⟨s,cs,sb⟩ := second
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M cr cs
  exact ⟨rfl,kpair_injective_l M ra sb⟩

theoremₛ table (hw : M.IsOmega w) (hN : M.mem N w)
    (pieces : Pieces_d pairs w P X N f)
    (pw : pow W N) (nw : M.IsCartesianProduct pairs I N W)
    (ni : M.IsCartesianProduct pairs J N I) (jj : M.IsCartesianProduct pairs K J J) :
    ∃ T, M.MemberSubset T K ∧ Table_d pairs w P N f T := by
  obtainₛ T,graph,read := ⟪c,d ∈ J | sound_sat_l(w,P,f,c,d)⟫ using pairs
  have wo := hw.isOrdinal kp
  have tile k i x (hk : M.mem k N) (hi : M.mem i N) :
      ∃ c, M.mem c J ∧ ∃ a, Tile_d M c k i a ∧ CantorMass.Agree_d M i a x := by
    obtain_dep ⟨a,_,ai,_,_,pa⟩ := decompose Z i x
    have aw := (pw a).mpr (fun v h => (wo.mem hN).transitive i hi v (ai v h))
    obtain_dep ⟨v,va⟩ := (pairs).total i a
    obtain_dep ⟨c,cv⟩ := (pairs).total k v
    exact ⟨c,(ni c).mpr ⟨k,hk,v,(nw v).mpr ⟨i,hi,a,aw,va⟩,cv⟩,a,⟨v,cv,va⟩,patch_on pa⟩
  refine ⟨T,?_,?_⟩
  · intro v hv
    obtain_dep ⟨c,d,pair⟩ := graph.1 v hv
    obtain ⟨hc,hd,_⟩ := (read c d).mp ⟨v,pair,hv⟩
    exact (jj v).mpr ⟨c,hc,d,hd,pair⟩
  intro k hk x hx l hl y hy
  constructor
  · intro xy
    obtain ⟨off,piece⟩ := pieces.2 k x l y xy
    have ln : M.mem l N := Classical.byContradiction fun h => h ((off (.inr h)).1 ▸ hk)
    obtain_dep ⟨i,hi,j,hj,⟨u,hu,ux,uy⟩,rule⟩ := piece hk
    obtain_dep ⟨c,hc,a,ca,ax⟩ := tile k i x hk hi
    obtain_dep ⟨d,hd,b,db,by'⟩ := tile l j y ln hj
    refine ⟨c,d,(read c d).mpr ⟨hc,hd,?_⟩,i,a,j,b,ca,db,u,hu,
      ⟨ax,ux.2⟩,⟨by',uy.2⟩⟩
    rintro k' _ t ht l' _ v hv ⟨i',a',j',b',ca',db',s,hs,st,sv⟩
    obtain ⟨rfl,rfl,rfl⟩ := tile_unique ca ca'
    obtain ⟨rfl,rfl,rfl⟩ := tile_unique db db'
    exact rule t ht v hv ⟨s,hs,⟨link (flip ax) st.1,st.2⟩,⟨link (flip by') sv.1,sv.2⟩⟩
  rintro ⟨c,d,cd,rule⟩
  exact ((read c d).mp cd).2.2 k (wo.transitive N hN k hk) x hx l hl y hy rule

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
