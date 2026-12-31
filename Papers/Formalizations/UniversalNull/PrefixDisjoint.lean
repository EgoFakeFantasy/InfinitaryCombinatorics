import Formalizations.UniversalNull.PrefixTargets
import Formalizations.UniversalNull.PrefixStabilizer

/-! Disjointness of sources and sufficiently deep target cylinders
gives a simultaneous involution, without choosing a partition of a leftover set. -/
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

theoremₛ footprint (ct : Tile_d M c k i a) (cx : Covers_d M c l x) :
    k = l ∧ CantorMass.Agree_d M i a x := by
  obtain_dep ⟨j,b,t,bx⟩ := cx
  obtain ⟨rfl,rfl,rfl⟩ := tile_unique ct t
  exact ⟨rfl,bx⟩

theoremₛ source (layout : Layout_d M P n N C) (hc : M.mem c C) (ct : Tile_d M c k i a) :
    M.mem k N ∧ M.mem i N ∧ M.MemberSubset n i := by
  obtain_dep ⟨l,hl,j,hj,b,t,nj⟩ := layout.1 c hc
  obtain ⟨rfl,rfl,rfl⟩ := tile_unique ct t
  exact ⟨hl,hj,nj⟩

theoremₛ arrow_unique (target : Targets_d pairs P n C E)
    (cd : Arrow_d M C E m c d) (ce : Arrow_d M C E m c e) : d = e := by
  obtain_dep ⟨_,k,i,a,y,ct,cy,dt⟩ := cd
  obtain_dep ⟨_,l,j,b,v,t,cv,et⟩ := ce
  obtain ⟨rfl,rfl,rfl⟩ := tile_unique ct t
  have eq := target.1.1.1.2 c y v cy cv
  subst v
  exact tile_eq Z dt et

theoremₛ clear (hw : M.IsOmega w) (hm : M.mem m w) (nm : M.MemberSubset N m)
    (layout : Layout_d M P n N C) (target : Targets_d pairs P n C E)
    (cd : Arrow_d M C E m c d) (dx : Covers_d M d k x)
    (he : M.mem e C) (ex : Covers_d M e k x) : False := by
  obtain_dep ⟨hc,l,i,a,y,ct,cy,dt⟩ := cd
  obtain ⟨rfl,yx⟩ := footprint dt dx
  obtain_dep ⟨j,b,et,bx⟩ := ex
  have jm := nm j (source layout he et).2.1
  exact (target.2 c hc l i a y ct cy).2 e he ⟨j,b,et,
    link bx (flip (trim (((hw.isOrdinal kp).mem hm).transitive.memberSubset jm) yx))⟩

theoremₛ disjoint (hw : M.IsOmega w) (hm : M.mem m w) (nm : M.MemberSubset N m)
    (layout : Layout_d M P n N C) (target : Targets_d pairs P n C E)
    (dist : ∀ c d x y, ent c x E → ent d y E → CantorMass.Agree_d M m x y → c = d)
    (read : ∀ c d, ent c d H ↔ Arrow_d M C E m c d ∨ Arrow_d M C E m d c)
    (suc : M.SuccessorOf B m) :
    Matching_d M P B H ∧ Within_d M n H := by
  have bound c d (cd : Arrow_d M C E m c d) :
      (∃ k, M.mem k B ∧ ∃ i, M.mem i B ∧ ∃ a, Tile_d M c k i a) ∧
      (∃ k, M.mem k B ∧ ∃ i, M.mem i B ∧ ∃ a, Tile_d M d k i a) := by
    obtain_dep ⟨hc,k,i,a,y,ct,_,dt⟩ := cd
    obtain ⟨kn,hi,_⟩ := source layout hc ct
    have kb := (suc k).mpr (.inl (nm k kn))
    exact ⟨⟨k,kb,i,(suc i).mpr (.inl (nm i hi)),a,ct⟩,k,kb,m,suc.predecessor_mem,y,dt⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro c d edge
    have cd := (read c d).mp edge
    refine ⟨(read d c).mpr cd.symm,?_⟩
    exact cd.elim (fun h => (bound c d h).1) (fun h => (bound d c h).2)
  · intro c d e r k x hx cd er cx ex
    rcases (read c d).mp cd with h | h <;> rcases (read e r).mp er with t | t
    · have eq := layout.2 c h.1 e t.1 k x hx cx ex
      subst e
      exact ⟨rfl,arrow_unique Z target h t⟩
    · exact (clear Z hw hm nm layout target t ex h.1 cx).elim
    · exact (clear Z hw hm nm layout target h cx t.1 ex).elim
    have eq : d = r := by
      obtain_dep ⟨_,_,_,_,y,_,dy,ct⟩ := h
      obtain_dep ⟨_,_,_,_,v,_,rv,et⟩ := t
      exact dist d r y v dy rv (link (footprint ct cx).2 (flip (footprint et ex).2))
    subst r
    exact ⟨arrow_unique Z target h t,rfl⟩
  have respect c d k i a l j b (cd : Arrow_d M C E m c d)
      (ct : Tile_d M c k i a) (dt : Tile_d M d l j b) :
      k = l ∧ M.MemberSubset n i ∧ M.MemberSubset n j ∧ CantorMass.Agree_d M n a b := by
    obtain_dep ⟨hc,k',i',a',y,t,cy,v⟩ := cd
    obtain ⟨rfl,rfl,rfl⟩ := tile_unique ct t
    obtain ⟨rfl,rfl,rfl⟩ := tile_unique v dt
    obtain ⟨_,hi,ni⟩ := source layout hc ct
    exact ⟨rfl,ni,fun s hs => ((hw.isOrdinal kp).mem hm).transitive i (nm i hi) s (ni s hs),
      (target.2 c hc k i a y ct cy).1⟩
  intro c d k i a l j b cd ct dt
  rcases (read c d).mp cd with h | h
  · exact respect c d k i a l j b h ct dt
  obtain ⟨eq,nj,ni,ba⟩ := respect d c l j b k i a h dt ct
  exact ⟨eq.symm,ni,nj,flip ba⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
